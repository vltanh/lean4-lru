// Equal byte budgets. The simulator holds tags, links, counters and history.
// Data frames are charged but not materialized. IDs and links are 1-based.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <memory>
#include <string>
#include <vector>
using namespace std;
using Key=uint64_t;
static Key mix(Key v) {
    v=(v^(v>>30))*0xbf58476d1ce4e5b9ULL;
    v=(v^(v>>27))*0x94d049bb133111ebULL;
    return v^(v>>31);
}
enum Method { TIMEOUT, TWO, ARC, S3, TINY, WINDOW, FULL, SCALE, LRU };
const char *names[]={"Timeout","LRU2","ARC","S3FIFO","TinyLFU","WTinyLFU","LRU2full","TimeoutScaled","LRU"};
struct Node {
    Key key;
    int link,prev,next,last,aux;
    uint8_t q,freq;
};
static_assert(sizeof(Node)==32 && sizeof(int)==4);
struct Queue { int first=0,last=0,n=0; };
int slots(Method m,int c,int unique) {
    if (m==FULL) return unique;
    if (m==ARC || m==TWO) return 2*c;
    if (m==S3) return c+c-c/10;
    return c;
}
long long bytes(Method m,int c,int unique) {
    // 4 KiB control page includes all scalar fields and array sentinels.
    return 4096LL + 4096LL*c + 40LL*slots(m,c,unique)
        + (m==TWO || m==FULL ? 4LL*c : 0)
        + (m==TINY || m==WINDOW ? 3LL*c : 0);
}
int capacity(Method m,long long budget,int unique) {
    int c=int(budget/4096);
    while (c>0 && bytes(m,c,unique)>budget) --c;
    return c;
}
struct Cache {
    Method m;
    int c,n,ptr=0,freelist=0,clock=0,p=0,h=0,age=0,ttl;
    Queue q[5];
    unique_ptr<Node[]> d;
    unique_ptr<int[]> bucket,heap;
    unique_ptr<uint8_t[]> sketch;
    Cache(Method policy,int cap,int unique):m(policy),c(cap),n(slots(m,c,unique)),
        ttl(m==SCALE ? int((102560LL*(c-1)+2048)/4096) : 102560),
        d(new Node[n+1]()),bucket(new int[2*n]()) {
        if (m==TWO || m==FULL) heap.reset(new int[c+1]());
        if (m==TINY || m==WINDOW) sketch.reset(new uint8_t[c*3]());
        assert(c>=2 && n>0);
    }
    int find(Key x) const {
        int i=bucket[mix(x)%(2*n)];
        while (i && d[i].key!=x) i=d[i].link;
        return i;
    }
    int create(Key x) {
        int i=freelist;
        if (i) freelist=d[i].link;
        else i=++ptr;
        assert(i<=n);
        int &b=bucket[mix(x)%(2*n)];
        d[i]={x,b,0,0,0,0,0,0};
        b=i;
        return i;
    }
    void unlink(int i) {
        Node &a=d[i];
        Queue &l=q[a.q];
        assert(i && a.q);
        if (a.prev) d[a.prev].next=a.next;
        else l.first=a.next;
        if (a.next) d[a.next].prev=a.prev;
        else l.last=a.prev;
        --l.n;
        a.q=0;
    }
    void drop(int i) {
        unlink(i);
        int *b=&bucket[mix(d[i].key)%(2*n)];
        while (*b!=i) b=&d[*b].link;
        *b=d[i].link;
        d[i].link=freelist;
        freelist=i;
    }
    void put(int i,int dest) {
        if (d[i].q) unlink(i);
        Queue &l=q[dest];
        if (l.last) d[l.last].next=i;
        else l.first=i;
        d[i].q=dest; d[i].prev=l.last; d[i].next=0;
        l.last=i; ++l.n;
    }
    bool timeout(int i,Key x) {
        bool hit=i;
        if (i && d[i].q==1) put(i,1);
        else if (q[1].n<c-1) put(i=create(x),1);
        else if (!q[2].n) put(i=create(x),2);
        else {
            int old=q[1].first;
            if (clock-1-d[old].last>=ttl) {
                if (i) put(old,2);
                else { drop(old); i=create(x); }
                put(i,1);
            } else if (!i) {
                drop(q[2].first);
                put(i=create(x),2);
            }
        }
        d[i].last=clock;
        return hit;
    }
    // The heap orders residents by second timestamp. A first touch
    // ranks below every second touch, with an oldest-first tie break.
    void sink(int j) {
        int i=heap[j];
        while (j*2<=h) {
            int a=j*2;
            if (a<h && d[heap[a+1]].aux<d[heap[a]].aux) ++a;
            if (d[i].aux<=d[heap[a]].aux) break;
            heap[j]=heap[a];
            d[heap[j]].prev=j;
            j=a;
        }
        heap[j]=i; d[i].prev=j;
    }
    bool two(int i,Key x) {
        // prev is the heap index while resident. Only ghosts use a list.
        if (i && d[i].q==1) {
            d[i].aux=d[i].last; d[i].last=clock; sink(d[i].prev);
            return true;
        }
        if (i) unlink(i);
        if (h==c) {
            if (m==TWO && q[2].n==c) drop(q[2].first);
            int v=heap[1]; d[v].q=0;
            put(v,2);
            heap[1]=heap[h--]; sink(1);
        }
        if (!i) i=create(x);
        d[i].q=1;
        d[i].aux=d[i].last ? d[i].last : clock-1000000000;
        d[i].last=clock;
        int j=++h;
        while (j>1 && d[heap[j/2]].aux>d[i].aux) {
            heap[j]=heap[j/2]; d[heap[j]].prev=j;
            j/=2;
        }
        heap[j]=i; d[i].prev=j;
        return false;
    }
    void replace(bool b2) {
        if (q[1].n && (q[1].n>p || (b2 && q[1].n==p))) put(q[1].first,3);
        else put(q[2].first,4);
    }
    bool arc(int i,Key x) {
        if (i && d[i].q<=2) { put(i,2); return true; }
        if (i) {
            bool b2=d[i].q==4;
            if (!b2) p=min(c,p+max(1,q[4].n/q[3].n));
            else p=max(0,p-max(1,q[3].n/q[4].n));
            replace(b2); put(i,2);
        } else {
            int l=q[1].n+q[3].n, total=l+q[2].n+q[4].n;
            if (l==c) {
                if (q[1].n==c) drop(q[1].first);
                else { drop(q[3].first); replace(false); }
            } else if (total>=c) {
                if (total==2*c) drop(q[4].first);
                replace(false);
            }
            put(create(x),1);
        }
        return false;
    }
    void evict_main() {
        while (true) {
            int v=q[2].first;
            assert(v);
            if (!d[v].freq) { drop(v); return; }
            --d[v].freq; put(v,2);
        }
    }
    bool fifo(int i,Key x) {
        if (i && d[i].q!=3) {
            if (d[i].freq<3) ++d[i].freq;
            return true;
        }
        int maincap=c-c/10;
        bool ghost=i;
        if (ghost) drop(i);
        while (q[1].n+q[2].n>=c) {
            if (q[2].n>maincap || !q[1].n) { evict_main(); break; }
            int v=q[1].first;
            if (d[v].freq>=2) {
                put(v,2); d[v].freq=0;
            } else {
                if (q[3].n==maincap) drop(q[3].first);
                put(v,3);
            }
        }
        put(create(x),ghost?2:1);
        return false;
    }
    // TinyLFU with a Bloom doorkeeper, conservative 4-row sketch and
    // periodic halving. Query-only calls do not update the sketch.
    int estimate(Key x,bool update) {
        Key a=mix(x+0x9e3779b97f4a7c15ULL), b=mix(x+0xd1b54a32d192ed03ULL)|1;
        bool seen=true;
        for (int r=0;r<3;++r) {
            int j=(a+r*b)%(8*c);
            auto &v=sketch[2*c+j/8];
            int bit=1<<(j%8);
            if (!(v&bit)) seen=false;
            if (update) v|=bit;
        }
        if (update && !seen) return 1;
        int idx[4],score=15;
        for (int r=0;r<4;++r) {
            int j=idx[r]=r*c+mix(x+(r+1)*0x94d049bb133111ebULL)%c;
            score=min(score,(sketch[j/2]>>(4*(j%2)))&15);
        }
        if (update && score<15) {
            for (int j:idx) {
                int shift=4*(j%2);
                if (((sketch[j/2]>>shift)&15)==score) sketch[j/2]+=1<<shift;
            }
        }
        return score+seen;
    }
    bool tiny(int i,Key x) {
        if (age==10*c) {
            for (int j=0;j<2*c;++j) sketch[j]=(sketch[j]>>1)&0x77;
            fill_n(sketch.get()+2*c,c,0);
            age/=2;
        }
        ++age; estimate(x,true);
        if (m==TINY) {
            if (i) {put(i,1); return true;}
            if (q[1].n==c) {
                int v=q[1].first;
                if (estimate(x,false)<=estimate(d[v].key,false)) return false;
                drop(v);
            }
            put(create(x),1); return false;
        }
        int win=max(1,c/100), maincap=c-win;
        if (i) {
            if (d[i].q==1) put(i,1);
            else {
                put(i,3);
                if (q[3].n>maincap*4/5) put(q[3].first,2);
            }
            return true;
        }
        if (q[1].n==win) {
            int a=q[1].first;
            if (q[2].n+q[3].n<maincap) put(a,2);
            else {
                int v=q[2].first;
                if (estimate(d[a].key,false)>estimate(d[v].key,false)) {
                    drop(v); put(a,2);
                } else drop(a);
            }
        }
        put(create(x),1); return false;
    }
    bool access(Key x) {
        ++clock;
        int i=find(x);
        switch (m) {
            case TIMEOUT: case SCALE: return timeout(i,x);
            case TWO: case FULL: return two(i,x);
            case ARC: return arc(i,x);
            case S3: return fifo(i,x);
            case TINY: case WINDOW: return tiny(i,x);
            case LRU:
                if (!i && q[1].n==c) drop(q[1].first);
                put(i?i:create(x),1);
                return i!=0;
        }
        abort();
    }
};
static_assert(sizeof(Cache)+sizeof(Node)+sizeof(int)<4096);

#ifndef UNIT
int main(int argc,char **argv) {
    if (argc!=5) return 2;
    ifstream file(argv[1],ios::binary|ios::ate);
    auto sz=file.tellg();
    if (sz<=0 || sz%8 || sz/8>=1000000000) return 3;
    vector<Key> tr(sz/8);
    file.seekg(0);
    if (!file.read((char*)tr.data(),sz)) return 4;
    int unique=stoi(argv[3]), mib=stoi(argv[4]);
    long long budget=mib*1048576LL;
    for (int a=0;a<=LRU;++a) {
        Method m=Method(a);
        int c=capacity(m,budget,unique);
        if (c<20) continue;
        assert(bytes(m,c,unique)<=budget && bytes(m,c+1,unique)>budget);
        Cache run(m,c,unique);
        int misses=0,post=0,reads=0,rm=0;
        for (Key k:tr) {
            bool read=(k>>63)==0;
            bool miss=!run.access(k&~(Key(1)<<63));
            misses+=miss;
            reads+=read; rm+=(read && miss);
            post+=(miss && size_t(run.clock)>tr.size()/10);
        }
        assert(misses>=unique);
        cout << argv[2] << ',' << mib << ',' << names[a] << ',' << c << ','
             << bytes(m,c,unique)-4096LL*c << ',' << budget-bytes(m,c,unique) << ','
             << (m==TIMEOUT||m==SCALE ? run.ttl : 0) << ',' << tr.size() << ','
             << misses << ',' << reads << ',' << rm << ',' << tr.size()-tr.size()/10
             << ',' << post << ',' << unique << endl;
    }
}
#endif

// Cross-check hit streams and validate all resident, ghost and heap invariants.
#define UNIT
#include "replay.cpp"
#include <deque>
#include <random>
#include <set>
#include <map>

static void validate(const Cache &s, const vector<int>& seen) {
    int live=0;
    vector<int> found(s.ptr+1);
    for (int q=1; q<5; q++) {
        int prev=0, len=0;
        for (int i=s.q[q].first; i; i=s.d[i].next) {
            const Node &v=s.d[i];
            assert(!found[i]++ && v.q==q && v.prev==prev && s.find(v.key)==i);
            assert(seen[v.key] && v.freq<=3);
            prev=i; ++len;
        }
        assert(prev==s.q[q].last && len==s.q[q].n);
        if (q==1 || (q==2 && s.m!=TWO && s.m!=FULL) || (q==3 && s.m==WINDOW))
            live+=len;
    }
    for (int j=1; j<=s.h; ++j) {
        int i=s.heap[j];
        const Node &v=s.d[i];
        assert(!found[i]++ && v.q==1 && s.find(v.key)==i && v.prev==j && seen[v.key]);
        if (j>1) assert(s.d[s.heap[j/2]].aux<=v.aux);
        ++live;
    }
    for (int i=s.freelist;i;i=s.d[i].link) assert(!found[i]++);
    for (int i=1;i<=s.ptr;++i) assert(found[i]==1);
    assert(live==min(s.c,int(count(seen.begin(),seen.end(),1))));
    if (s.m==S3) assert(s.q[3].n<=s.c-s.c/10);
    if (s.m==TWO) assert(s.q[2].n<=s.c);
    if (s.m==ARC) assert(0<=s.p && s.p<=s.c && s.q[1].n+s.q[3].n<=s.c);
    if (s.m==WINDOW) assert(s.q[1].n<=max(1,s.c/100) && s.q[3].n<=(s.c-max(1,s.c/100))*4/5);
}

// Reference core is a map. Find its oldest timestamp by linear search.
struct Stage {
    map<int,int> core;
    int spare=-1;
    bool step(int x,int t,int cap,int ttl) {
        bool core_hit=core.count(x), hit=core_hit || spare==x;
        if (core_hit || int(core.size())<cap-1) core[x]=t;
        else {
            auto v=min_element(core.begin(),core.end(),[](auto a,auto b){return a.second<b.second;});
            if (spare<0 || t-v->second<=ttl) spare=x;
            else {
                if (hit) spare=v->first;
                core.erase(v);
                core[x]=t;
            }
        }
        return hit;
    }
};

// Slow timestamp history with lexicographic ranking, independent of heap representation.
struct Rank {
    set<int> live;
    deque<int> ghosts;
    map<int,int> last,prior;
    bool step(int x, int t,int c,Method m) {
        bool hit=live.count(x);
        if (!hit) {
            auto g=find(ghosts.begin(),ghosts.end(),x);
            if (g!=ghosts.end()) ghosts.erase(g);
            if (int(live.size())==c) {
                auto key=[&](int i) {return make_pair(m==LRU?0:prior[i],last[i]);};
                int v=*min_element(live.begin(), live.end(),[&](int a,int b){return key(a)<key(b);});
                live.erase(v);
                if (m==TWO) {
                    ghosts.push_back(v);
                    if (int(ghosts.size())>c) {
                        last.erase(ghosts.front());
                        ghosts.pop_front();
                    }
                }
            }
            live.insert(x);
        }
        prior[x]=last[x]; last[x]=t;
        return hit;
    }
};

static void edge_cases() {
    Cache a(ARC,2,4);
    for (int x:{1,2,1,3}) a.access(x);
    assert(a.d[a.find(2)].q==3);
    assert(!a.access(2) && a.p==1 && a.d[a.find(1)].q==4);
    assert(!a.access(1) && a.p==0 && a.d[a.find(3)].q==3);
    Cache s(S3,20,30);
    for (int x=0;x<20;++x) s.access(x);
    assert(s.access(0) && s.access(0) && !s.access(20));
    assert(s.d[s.find(0)].q==2 && s.d[s.find(1)].q==3);
    assert(!s.access(1) && s.d[s.find(1)].q==2);
    Cache t(TINY,100,110);
    for (int x=0;x<100;++x) t.access(x);
    int candidate=100;
    while (candidate<110 && t.estimate(candidate,false)) ++candidate;
    assert(candidate<110 && !t.access(candidate) && !t.find(candidate));
    for (int j=0;j<18;++j) t.access(candidate);
    assert(t.find(candidate) && t.estimate(candidate,false)==16);
    Cache w(WINDOW,100,101);
    assert(!w.access(0) && !w.access(1) && w.d[w.find(0)].q==2);
    assert(w.access(0) && w.d[w.find(0)].q==3);
}

int main() {
    edge_cases();
    mt19937 gen(20261220);
    for (int c:{20,43,101,207}) {
        int u=3*c+2;
        for (int a=0;a<=LRU;++a) {
            Method m=Method(a);
            Cache s(m,c,u);
            if (m==TIMEOUT) s.ttl=c+3;
            Stage ref;
            Rank r;
            vector<int> seen(u);
            for (int j=1;j<=20000;++j) {
                int x=gen()%((j%7<3)?(c/2):u);
                seen[x]=1;
                bool hit=s.access(x);
                if (m==TIMEOUT || m==SCALE) assert(ref.step(x,j,c,s.ttl)==hit);
                if (m==TWO || m==FULL || m==LRU) assert(r.step(x,j,c,m)==hit);
                if (j%31==0 || j<=2*c || j==20000) validate(s,seen);
            }
        }
    }
    cout<<"Policy tests passed.\n";
}

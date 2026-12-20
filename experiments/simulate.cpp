// Illustrative cold-start stream. The mathematical bounds do not use this simulation.
// Build with c++ -std=c++17 -O3 simulate.cpp -o simulate
#include <algorithm>
#include <array>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <random>
#include <set>
#include <utility>
using namespace std;
constexpr int H=4096,R=32,N=H+R,T=102560,WT=5*H+R;
using tick=long long;
struct LRU {
    int k;
    array<tick,N> last{},second{};
    set<pair<tick,int>> cache;
    array<bool,N> in{};
    explicit LRU(int d):k(d){}
    tick rank(int i) const {
        if(k==1)return last[i];
        return second[i] ? second[i] : last[i]-(1LL<<60);
    }
    bool access(int i,tick t) {
        bool miss=!in[i];
        if (miss) {
            if (cache.size()==H+2) {
                in[cache.begin()->second]=false;
                cache.erase(cache.begin());
            }
            in[i]=true;
        } else cache.erase({rank(i),i});
        second[i]=last[i]; last[i]=t;
        cache.emplace(rank(i),i);
        return miss;
    }
};
struct Stage {
    int spare=-1;
    array<tick,N> last{};
    set<pair<tick,int>> core;
    bool access(int i,tick t){
        bool hit=last[i]!=0;
        bool miss=!hit && i!=spare;
        if(hit) core.erase({last[i],i});
        if(core.size()<H) {
            last[i]=t;
            core.emplace(t,i);
        } else if(spare<0) {
            spare=i;
        } else if(t-1-core.begin()->first>=T) {
            int v=core.begin()->second;
            core.erase(core.begin());
            if(i==spare) spare=v;
            last[v]=0;
            last[i]=t;
            core.emplace(t,i);
        } else spare=i;
        return miss;
    }
};
int main(int argc,char** argv){
    tick seed=argc>1?atoll(argv[1]):7241;
    tick warm=argc>2?atoll(argv[2]):5000000;
    tick count=argc>3?atoll(argv[3]):20000000;
    LRU one(1),two(2);Stage stage;
    mt19937_64 rng(seed);
    uniform_int_distribution<int> pick(0,WT-1);
    array<tick,3> z{};
    for(tick t=1;t<=warm+count;++t) {
        int u=pick(rng),i=u<H*5?u/5:H+u-H*5;
        bool m[]={one.access(i,t),two.access(i,t),stage.access(i,t)};
        if(t>warm)for(int j=0;j<3;++j)z[j]+=m[j];
    }
    printf("%lld,%lld,%lld,%lld,%lld,%lld\n",seed,warm,count,z[0],z[1],z[2]);
}

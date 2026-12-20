// SPC CSV on stdin. Output native 64-bit page keys with the write bit set for writes.
#include <cstdio>
#include <cstdint>
#include <cctype>
#include <cstring>
#include <cstdlib>
#include <unordered_set>
int main() {
    char buf[512];
    long long records=0, zero=0, bad=0, neg=0, refs=0, reads=0, a,l,n;
    std::unordered_set<uint64_t> keys;
    while (fgets(buf,sizeof(buf),stdin)) {
        ++records;
        char op;
        if (sscanf(buf,"%lld,%lld,%lld, %c,",&a,&l,&n,&op)!=4) {
            if (!strcmp(buf,"7,1\n") && records==3699195) { ++bad; continue; }
            return 2;
        }
        op=tolower(op);
        if (a<0 || a>=32768 || n<0 || (op!='w' && op!='r') || l>=(1LL<<48)) return 3;
        if (!n) {++zero;continue;}
        if (l<0) {++neg;continue;}
        for (long long page=l/8; page<=(l*512+n-1)/4096; ++page) {
            uint64_t key=(uint64_t(a)<<48)|uint64_t(page);
            keys.insert(key);
            ++refs;
            reads+=(op=='r');
            key|=uint64_t(op=='w')<<63;
            if (fwrite(&key,sizeof(key),1,stdout)!=1) return 4;
        }
    }
    fprintf(stderr,"%lld,%lld,%lld,%lld,%lld,%lld,%zu\n",records,zero,bad,neg,refs,reads,keys.size());
    return ferror(stdin)||fflush(stdout);
}

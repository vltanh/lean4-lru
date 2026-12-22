"""Minimal-state learner. Use n=None for a countable catalogue of
nonnegative integers, or specify n for the fixed catalogue range(n).
At request t only (unordered cache, code) is persistent. The absolute
request index supplies the schedule. Scratch calculations take no state
across requests. Labels, time indices and test phases are zero-based.
"""
from math import comb

def clock(t,n,m):
    """Return (cycle, length, colour, rank, observation index).
    Each cycle contains n*(m-1) tests. Cycles 4^d,...,4^(d+1)-1
    have d+1 observations per test, followed by one decision request.
    """
    assert t>=0 and 2<=m<n
    J=n*(m-1)
    d=1
    first=1
    while t>=3*first*J*(d+1):
        t-=3*first*J*(d+1)
        first*=4
        d+=1
    step,offset=divmod(t,d+1)
    c,b=divmod(step,J)
    colour,rank=divmod(b,m-1)
    return first+c,d,colour,rank,offset

def expanding_clock(t,m):
    """Cycle j uses m + floor(log2 j) colours. Skip dyadic epochs."""
    assert t>=0 and m>=2
    e=0
    first=1
    while True:
        modulus=m+e
        d=1+e//2
        J=modulus*(m-1)
        span=first*J*(d+1)
        if t<span:
            step,offset=divmod(t,d+1)
            cycle,b=divmod(step,J)
            colour,rank=divmod(b,m-1)
            return modulus, (first+cycle,d,colour,rank,offset)
        t-=span
        first*=2
        e+=1

def pack(core,spare):
    contents=frozenset(core)|{spare}
    return contents,sorted(contents).index(spare)

def decode(contents,code,n,m,colour):
    if code==m:
        large=[x for x in contents if x>=n]
        assert len(large)<=1
        spare=large[0] if large else (sum(contents)-colour)%n
        assert spare in contents
    else:
        spare=sorted(contents)[code]
    return contents-{spare},spare

def update(t,state,x,n,m):
    """Mandatory admission. No retained state apart from the returned pair."""
    contents,code=state
    if len(contents)<m:
        # The first full but possibly partial test may be executed from
        # its middle. All subsequent full cycles use the prescribed rule.
        return contents|{x},0
    if n is None:
        n,(_,d,c,j,offset)=expanding_clock(t,m)
    else:
        _,d,c,j,offset=clock(t,n,m)
    core,spare=decode(contents,code,n,m,c)
    large=max(core)>=n
    active=large or sum(core)%n==c
    victim=max(core) if large else sorted(core)[j]
    if offset==d and active and code!=m and x not in core:
        # A spare hit swaps roles. On a miss replace the tested page.
        if x==spare:spare=victim
        return pack(core-{victim}|{x},spare)
    if x not in core:spare=x
    new,normal=pack(core,spare)
    if offset<d and not large and active and (code==m or x==victim):
        return new,m
    return new,normal

if __name__=='__main__':
    from itertools import combinations,product
    total=0
    for n in range(3,8):
        for m in range(2,n):
            assert m*comb(n,m)==(n-m+1)*comb(n,m-1)
            for C in combinations(range(n),m):
                assert len({(sum(C)-r)%n for r in C})==m
            # A complete test in the second epoch, length two.
            J=n*(m-1)
            for C in combinations(range(n),m):
                C=frozenset(C)
                for z in range(m):
                    core,spare=decode(C,z,n,m,0)
                    j=0
                    v=min(core)
                    t=6*J+3*((sum(core)%n)*(m-1)+j)
                    assert clock(t,n,m)==(4,2,sum(core)%n,j,0)
                    for word in product(range(n),repeat=3):
                        state=(C,z)
                        for a,x in enumerate(word):
                            prev=state[0]
                            state=update(t+a,state,x,n,m)
                            new,code=state
                            assert len(new)==m and x in new and new<=prev|{x}
                            assert 0<=code<=m
                        x=word[-1]
                        H=core
                        y=spare
                        for r in word[:-1]:
                            if r not in H:y=r
                        if v not in word[:-1] and x not in H:
                            H=H-{v}|{x}
                            if x==y:y=v
                        elif x not in H:y=x
                        assert state==pack(H,y)
                        total+=1
    print('Decoding, test logic and admission checked on',total,'tests')

    t=0
    for cycle in range(1,128):
        n=3+cycle.bit_length()-1
        d=1+(cycle.bit_length()-1)//2
        for c in range(n):
            for j in range(2):
                for offset in range(d+1):
                    assert expanding_clock(t,3)==(n,(cycle,d,c,j,offset))
                    t+=1
    # At cycle 4, modulus 5, target 0 is observed. Changing a spare
    # from small to large and back must preserve the touched flag.
    t=2*3*2+2*2*4*2+3*2
    state=pack({0,1},2)
    for a,x in enumerate((0,1000003,4)):
        state=update(t+a,state,x,None,3)
        if a<2:assert state[1]==3
    assert state==pack({0,1},4)
    # An ineligible victim is removed even if touched.
    state=pack({0,999},2)
    for a,x in enumerate((999,1000003,4)):
        state=update(t+a,state,x,None,3)
    assert state==pack({0,4},1000003)
    print('Expanding schedule and large-label transitions checked')

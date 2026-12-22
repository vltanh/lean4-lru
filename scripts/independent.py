"""Second certificate for the rank lower bound and the two short examples.

Uses a different grid, a single Taylor enclosure for its mesh ratio,
directed decimal arithmetic, and recurrence for the binomial masses.
No imports from the other project files.
"""
from decimal import Decimal as D, getcontext, ROUND_FLOOR, ROUND_CEILING
from itertools import permutations, product
from math import prod

def short():
    def state(s, cap):
        # Rank by second position found in the whole prefix. Ties at
        # infinite age use the sole occurrence. Labels are small integers.
        cache = set()
        for t, a in enumerate(s):
            if a not in cache and len(cache) == cap:
                def rank(b):
                    r = [j for j in range(t) if s[j] == b]
                    return (0, r[0]) if len(r) == 1 else (1, r[-2])
                cache.remove(min(cache, key=rank))
            cache.add(a)
        return cache

    def obs(s):
        buf = list(s)
        for a in set(s):
            for j in [j for j in range(len(s)) if s[j] == a][:-2]:
                buf[j] = None
        return tuple(buf)

    w = (2,None,1,1,None,0,2,0)
    words = [s for s in product(range(3), repeat=8) if obs(s) == w]
    assert len(words) == 2 and all(state(s, 2) == {0,2} for s in words)
    nxt = [sum(prod(p[i] for i in s + (j,)) for s in words
               for p in permutations((1,2,3))) for j in range(3)]
    assert [25*v for v in nxt] == [t*sum(nxt) for t in (10,8,7)]
    u, v = ((0,1,1,a,2,2,3,0,3) for a in (2,3))
    # Exercise every prefix of length six on four pages.
    for p in product(range(4),repeat=6):
        assert obs(p+u)==obs(p+v)
        assert state(p+u,3)=={1,2,3} and state(p+v,3)=={0,2,3}
    print("Posterior verified. Collision preserved on 4096 common prefixes.")

def ranks():
    # All decimal constants here have terminating expansions. Every
    # product and quotient is rounded away from the required bound.
    ctx = getcontext()
    ctx.prec = 60
    ctx.Emin = -999999
    ctx.rounding = ROUND_FLOOR
    # Mesh 1/500 for t and 1/2500 for t/5. Bound exp(-1/2500) by
    # consecutive alternating partial sums of degrees 7 and 8.
    def ratio(d):
        from math import factorial
        den = factorial(d)*2500**d
        num = sum((-1)**i * (den//(factorial(i)*2500**i)) for i in range(d+1))
        return D(num)/den
    lo = ratio(7)
    ctx.rounding = ROUND_CEILING
    hi = ratio(8)
    def small(n, v):
        # Input is a lower probability for success. Evaluate the upper
        # bound on the lower tail at that exact parameter. 1-v is exact
        # because v has been snapped to a grid of 45 decimal places.
        ctx.rounding = ROUND_CEILING
        f = 1-v
        assert 0 < f < 1
        # Integer powering by repeated multiplication avoids any exp/log.
        power, base, count = D(1), f, n
        while count:
            if count%2:
                power *= base
            count //= 2
            base *= base
        mass = [power]
        for i in range(30):
            mass.append(mass[-1]*(n-i)*v/((i+1)*f))
        return mass
    q = D('1e-45')
    previous = lx = ux = D(1)
    p = D(0)
    for i in range(1,6001):
        ctx.rounding = ROUND_FLOOR
        lx *= lo
        # Use repeated multiplication for the fifth power.
        y = D(i)/2500
        c = (lx*(1+y)).quantize(q)
        h = (lx*lx*lx*lx*lx*(1+5*y)).quantize(q)
        ctx.rounding = ROUND_CEILING
        ux *= hi
        right = ux*(1+y)
        cold, hot = small(31,c), small(4096,h)
        # Cumulative masses of the hot variable in increasing order.
        for j in range(1,31):
            hot[j] += hot[j-1]
        fail = sum(cold[j]*hot[30-j] for j in range(31))
        ctx.rounding = ROUND_FLOOR
        assert previous > right
        p += (previous-right)*max(0,1-fail)
        previous = c
    protected = 32*p
    assert protected > D("14.928")
    print("Independent lower bound on protected cold pages =", protected)
    print("Independent miss rate lower bound =", (30+4*(protected-2))/20512)

if __name__ == "__main__":
    short()
    ranks()

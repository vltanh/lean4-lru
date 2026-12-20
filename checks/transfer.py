"""Exact finite checks for the LRU-K comparison. Python 3.10+, no packages."""
from itertools import permutations, product
from math import prod


def require(value, info):
    if not value:
        raise ValueError(info)


def top_set(w, m, k):
    # Find the K-th occurrences in a backward scan. Fill remaining positions
    # by count and earliest retained timestamp.
    counts, first, top = {}, {}, []
    for t in range(len(w) - 1, -1, -1):
        x = w[t]
        counts[x] = counts.get(x, 0) + 1
        first[x] = t
        if counts[x] == k:
            top.append(x)
            if len(top) == m:
                return set(top)
    remaining = sorted((x for x in counts if counts[x] < k),
                       key=lambda x: (counts[x], first[x]), reverse=True)
    return set((top + remaining)[:m])


def run(n, m, horizon, laws):
    ks = [1, 2, 3, 5, 9]
    # Columns per K are actual misses, top-set misses, post-update exclusions.
    sums = [[[0] * (3 * len(ks)) for _ in range(horizon + 1)] for _ in laws]
    words = [0]

    def visit(w, caches, tops, totals, masses):
        words[0] += 1
        for line, mass in zip(sums, masses):
            row = line[len(w)]
            for j, count in enumerate(totals):
                row[j] += mass * count
        if len(w) == horizon:
            return
        for x in range(n):
            v = w + (x,)
            new, nxt, scores = [], [], totals.copy()
            for i, k in enumerate(ks):
                c, t = caches[i].copy(), tops[i]
                # Forward implementation recomputes timestamps from the prefix.
                if x not in c:
                    scores[3*i] += 1
                    if len(c) == m:
                        def priority(y):
                            seen = [j for j, a in enumerate(w) if a == y]
                            return (min(k, len(seen)), seen[-k] if len(seen) >= k else seen[0])
                        c.remove(min(c, key=priority))
                    c.add(x)
                u = top_set(v, m, k)
                scores[3*i+1] += x not in t
                scores[3*i+2] += x not in u
                l, b, d = scores[3*i:3*i+3]
                require(l + len(u - c) <= b + d <= 2*b, (m,k,v,l,b,d))
                if k == 1:
                    require(c == u and l == b and d == 0, v)
                new.append(c)
                nxt.append(u)
            visit(v, new, nxt, scores, [a*p[x] for a,p in zip(masses,laws)])

    visit((), [set() for _ in ks], [set() for _ in ks], [0]*(3*len(ks)), [1]*len(laws))
    for law, line in zip(laws, sums):
        for length, row in enumerate(line):
            # All costs in a row have the same denominator sum(law)**length.
            require(row[1::3] == sorted(row[1::3], reverse=True), (length, law, row))
            for i, k in enumerate(ks):
                l,b,d = row[3*i:3*i+3]
                require(l <= b + d <= 2*b <= 2*row[0], (length,k,law,row))
    print(f"n={n}, m={m}, lengths 0..{horizon}: {words[0]} words, {len(laws)} laws, K={ks}.")
    return words[0]*len(ks)


def observation(w, k):
    return tuple(None if w[t+1:].count(x) >= k else x for t,x in enumerate(w))


def posterior():
    # Sum over all true words directly, independently of the formula for gaps.
    labels = range(3)
    for k in [1, 2, 3, 5]:
        obs = {}
        for w in product(labels, repeat=8):
            o = observation(w,k)
            scores = obs.setdefault(o, [0,0,0])
            for p in permutations((1,2,3)):
                a = prod(p[i] for i in w)
                for i in labels:
                    scores[i] += a*p[i]
        for o,scores in obs.items():
            w = tuple(i for i in o if i is not None)
            rank = top_set(w,2,k)
            lru = top_set(w,2,1)
            require(sum(scores[i] for i in rank) >= sum(scores[i] for i in lru), o)
        if k == 2:
            s = obs[(2,None,1,1,None,0,2,0)]
            require([25*x for x in s] == [a*sum(s) for a in (10,8,7)], s)
        print(f"K={k}: {len(obs)} observations of length 8, posterior comparison passed.")


if __name__ == "__main__":
    posterior()
    total = 0
    for m in [1,2,3]:
        total += run(3,m,8,[(1,1,1),(3,2,1),(32,4,1),(100,100,1)])
        total += run(4,m,7,[(1,1,1,1),(8,4,2,1),(10,10,1,1),(99,99,99,1)])
    print(f"Verified {total} word/capacity/history-length cases. All expected-cost checks passed.")

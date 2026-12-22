"""Independent finite checks of the return count and two expected-cost bounds."""

from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import prod


@lru_cache(None)
def offline(word, k):
    """Minimum cost for each reachable resident set at the end of the word."""
    if not word:
        return {frozenset(): 0}
    page, costs = word[-1], {}
    for cache, cost in offline(word[:-1], k).items():
        if page in cache:
            next_sets = [cache]
        elif len(cache) < k:
            next_sets = [cache | {page}]
        else:
            next_sets = [(cache - {victim}) | {page} for victim in cache]
        for new in next_sets:
            costs[new] = min(costs.get(new, len(word) + 1), cost + (page not in cache))
    return costs


def replay(word, k):
    """Chronological LRU with a direct scan for the patterns in Section 9.5."""
    cache = []
    cost = points = 0
    for i, page in enumerate(word):
        if page in cache:
            cache.remove(page)
        else:
            cost += 1
            if k == 2:
                if len(cache) < 2:
                    points += 1
                else:
                    b = word[i - 1]
                    a = i - 2
                    while word[a] == b:  # A second distinct label has already occurred.
                        a -= 1
                    left = a == 0 or word[a - 1] == b
                    right = i + 1 == len(word) or word[i + 1] == b
                    points += int(left and right)
        cache.insert(0, page)
        if len(cache) > k:
            cache.pop()
    return cost, points


def check():
    laws = [(1, 1, 1, 1), (100, 99, 21, 3), (512, 64, 8, 1),
            (1000, 100, 10, 1), (18, 7, 2, 1)]
    count = 0
    for k in (2, 3):
        for n in range(9):
            totals = [[0, 0] for _ in laws]
            for word in product(range(4), repeat=n):
                lru, points = replay(word, k)
                opt = min(offline(word, k).values())
                assert lru + points <= k * opt
                count += 1
                for p, row in zip(laws, totals):
                    weight = prod(p[i] for i in word)
                    row[0] += lru * weight
                    row[1] += opt * weight
            # The common probability denominator cancels on each side.
            for p, (lru, opt) in zip(laws, totals):
                if k == 2:
                    q = Fraction(sum(x*x for x in p), sum(p)**2)
                    assert lru <= (2 - q*q) * opt
                else:
                    mass = sum(p[2:])
                    t = sum(Fraction(mass, x + mass) for x in p[:2])
                    if t <= Fraction(1, 3):
                        assert lru * (1 - t) <= opt * (1 + t)
        offline.cache_clear()
    print(f"Checked {count:,} trace and capacity combinations and five exact laws.")


if __name__ == "__main__":
    check()

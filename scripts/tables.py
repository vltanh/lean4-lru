"""Read both appendix tables from the manuscript. Use only exact rationals."""
from fractions import Fraction as F
from pathlib import Path
import re


def check(ok, where):
    if not ok:
        raise ValueError(where)


def lower(t):
    check(t >= 0, "lower bound domain")
    return (1 + t / F(128)) ** 128


def upper(t):
    check(t < 128, "upper bound domain")
    return (1 - t / F(128)) ** (-128)


def P(x):
    return 1 + x / 2 + x**2 / 12


def rows(table, size):
    out = []
    for line in table.strip().splitlines():
        cells = [s.strip().strip("$") for s in line.strip().removesuffix("\\\\").split("&")]
        check(len(cells) == size, f"could not parse {line}")
        out.append(cells)
    check(len(out) == 7, "expected seven lines")
    return out


def crowding(table):
    prev = F(1, 2)
    for line in rows(table, 6):
        lo, hi, x = map(F, line[:3])
        loc = f"entropy interval [{lo}, {hi}]"
        check(prev == lo < hi and x > 0, loc)
        prev = hi
        a = F(7, 10) * hi
        b = {}
        for r, pair in enumerate(line[3:], start=2):
            if pair == "n/a":
                b[r] = F(1)
                continue
            check(pair.startswith("(") and pair.endswith(")"), loc)
            b[r], c = map(F, pair[1:-1].split(","))
            check(b[r] > 1 and c > 0, loc)
            check(b[r] <= lower(c * (1 - 1 / b[r])), loc + f" rank {r} chord")
            check(upper(a + c - 1) < r * c, loc + f" rank {r} entropy")
        t = b[4] * x
        mass = upper(-x) + upper(-b[2] * x) + upper(-b[3] * x) + upper(a - t) * (1 + 1 / t)
        check(mass <= 1, loc + " missing mass")
        w = min(P(x), F(3, 2) + x / 12)
        check(P(x) + (F(7, 10) * lo + F(123, 50)) * w <= 3 * (1 + lo), loc + " intercept")
        check(F(7, 10) * w <= 3, loc + " slope")
    check(prev == F(19, 10), "last entropy endpoint")
    for h in (F(19, 10), F(10, 3)):
        x = F(7, 10) * (1 + h)
        check(P(x) + (F(7, 10)*h + F(123, 50)) * (F(3, 2) + x/12) <= 3 * (1+h),
              f"quadratic at {h}")


def blocks(table):
    lines = rows(table, 8)
    cuts = [line[i:i+4] for i in (0, 4) for line in lines]
    prev = F(0)
    for j, (start, end, step, factor) in enumerate(cuts):
        u, m = F(start), F(factor)
        v = None if end == r"\infty" else F(end)
        loc = f"block interval [{start}, {end}]"
        check(prev == u and (v is None) == (j == 13) and (v is None or u < v), loc)
        prev = v
        if j == 0:
            check((u, v, step, m) == (0, 3, "n/a", 2), loc)
        else:
            d = F(step)
            check(d > 0 and 1 + d <= m * (1 - upper(-u*d)), loc + " block length")
        if j < 3:
            w = F(3, 2) + v/12
            check(m * w <= F(7, 2), loc + " slope")
            check(m * (P(v) + F(123, 50) * w) <= 16, loc + " intercept")
        elif v is not None:
            check(F(7, 6) <= m <= F(7, 4), loc + " slopes")
            check(m * (v + F(123, 25)) + (2*m - F(7, 2)) * (v - F(27, 25)) <= 16,
                  loc + " intercept")
        else:
            check(m == F(7, 6) and 6*m <= 16 and 3*m == F(7, 2), loc)


if __name__ == "__main__":
    tex = (Path(__file__).resolve().parents[1] / "docs" / "paper" / "main.tex").read_text(encoding="utf-8")
    appendix = tex.split(r"\label{sec:checks}", 1)[1].split(r"\section{", 1)[0]
    first, second = re.findall(r"\\midrule(.*?)\\bottomrule", appendix, re.S)
    check(F(17, 14)**51 * F(14, 3)**9 > 2**34, "binary entropy threshold")
    check(lower(F(7, 10)) >= 2, "log 2 upper bound")
    check(lower(F(27, 25)) > 2 + F(25, 27), "bound on the request scale")
    crowding(first)
    blocks(second)
    print("Passed exact arithmetic checks of entropy and block intervals from docs/paper/main.tex.")

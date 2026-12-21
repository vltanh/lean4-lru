# Learning and prediction in demand paging

[Read the paper](paper/main.pdf) · [AMS source](paper/main.tex) · [Lean 4](Lru.lean) · [Proof coverage](VERIFICATION.md) · [Checked statements](checks/axioms.txt) · [Numerical checks](checks/results.txt) · [Production traces](experiments/production)

How much accuracy can a cache lose because it must load every requested page? Under independent draws from a fixed finite distribution, suppose the top $m$ pages ranked by LRU-K predict at least 80% of requests correctly in expectation. **The actual cache must hit at least 64% in expectation.** For each $K\ge2$ this is the best universal guarantee from that prediction score alone.

At every positive horizon, write $H_K$ for the expected hit fraction of the demand cache and $R_J$ for that of a predictor freely selecting the highest-ranked seen pages using the last $J$ request times. For $1\le J\le K$, Theorem 1.1 gives

$$
H_K\ge R_K^2\ge R_J^2\ge H_1^2.
$$

For every fixed $K\ge2$ and $0\le r<1$, the infimum of $H_K$ over instances with $R_K\ge r$ equals $r^2$. A one-slot family with one frequent page and many individually rare pages proves sharpness. At one slot all demand policies agree. The best guarantee relative to ordinary LRU remains open.

Let $m$ be the number of page slots and $K$ the number of request times kept per page, including evicted pages. The cache admits every missed page. It evicts the resident with the oldest $K$th most recent request. Pages with incomplete histories lose first, by fewest requests and then earliest first request. Theorem 1.1 depends on that tie rule.

Write $L_K$ for the expected misses of LRU-K and $O_N$ for those of an optimal offline cache on the same $N$ requests. Let $h$ be the maximum Shannon entropy in bits after restricting and renormalizing the probabilities to any group of at most $m$ pages.

$$
L_K\le 2 L_1-L_1^2/N\le 2L_1\le 12(1+h)O_N \quad (N>0).
$$

Lemma 6.3 gives a further improvement by accounting for the initial fill. The optimal ordinary LRU coefficient of $1+h$ lies in $[1,6]$ and is exactly 1 on the class $m\le2$ or $h\le2/3$. The uniform law on $m+1$ pages shows why linear growth in $1+h$ is necessary for every $K$.

## Results by benchmark

| Question | Result | Paper |
| --- | --- | --- |
| Can LRU-2 minimize next-request misses after every visible history? | Eight requests give a conditional miss probability of $8/25$ against $7/25$ for a legal alternative. This example does not order their average costs. | Proposition 5.1 |
| Do the recorded timestamps reveal the full resident set? | For more pages than slots, exactly when $K=1$ or $m\le 2$. | Proposition 5.3 |
| How does longer history affect prediction? | The chance of meeting any fixed conditional hit-probability target never decreases. The result covers every increasing set reward. | Lemma 6.2 |
| What does enforcing admission cost? | At most two misses per prediction miss on every word, with an exact universal hit-rate curve in expectation and a stronger bound accounting for fill. | Theorem 1.1, Lemmas 6.1 and 6.3, Proposition 6.5 |
| How many control states let a cache learn the optimal online rate? | Exactly $m+1$ for $2\le m<n$, given the request number and unordered resident set. The learner also handles unknown countable catalogues. | Theorem 1.2, Corollary 3.3 |
| How long a history keeps the worst long-run loss bounded against the online optimum with one fewer slot? | Exactly $K=\Omega(\log m)$. For fixed $K$ the loss is asymptotic to $\alpha_K\log m$. | Theorem 1.3, Corollary 7.1 |
| Can a smaller cache win from empty? | On a specified two-level law, the expected miss ratio of LRU-2 to timeout exceeds 2.04 after 100 million requests and at every longer horizon. The limiting ratio exceeds 2.635. | Theorem 9.2 |
| What does full foresight buy at the same capacity? | A sharp order bound in subset entropy for ordinary LRU and every full-history LRU-K, with explicit finite-horizon constants. | Theorems 1.1 and 1.4 |

The counterexample addresses the sentence after Theorem 3.4 of [O’Neil, O’Neil and Weikum](https://doi.org/10.1145/300515.300518). Their restricted comparison with one fewer slot survives for competitors whose entire resident set is determined by the visible history. The ordinary LRU bound answers the first question in Section 6 of [Kumar, Levin, Naor and Panigrahi](https://doi.org/10.4230/LIPIcs.APPROX/RANDOM.2026.2).

## Verification

Lean checks the [ordinary LRU bounds](Lru/OrdinaryLRU.lean), the [three-page example](Lru/Counterexample.lean) and [amplification](Lru/Amplification.lean), [reconstruction](Lru/Reconstruction.lean) and the [finite memory lower bound](Lru/Filling.lean). The [ordinary LRU proof guide](ENTROPY.md) explains the finite argument.

**Theorem 1.1 is formalized end to end.** The Lean proof compares [prediction sets under the fixed law](Lru/Dominance.lean), accounts for the [actual demand cache](Lru/Charge.lean) and identifies the [one-stamp rule with ordinary LRU](Lru/Recency.lean). See the [hit-rate inequalities](Lru/HitRate.lean), [sharpness family](Lru/Frontier.lean), and [quadratic and entropy bounds](Lru/Transfer.lean). The [verification map](VERIFICATION.md) separates these results from the remaining paper arguments for the posterior interpretation, fixed-capacity sharpness, learning, history length and timeout.

## Synthetic experiment

The [six simulations](experiments/simulation.csv) use 4,096 pages of probability $5/20512$ each and 32 pages of probability $1/20512$ each. LRU-2 has 4,098 slots. The timeout policy has 4,096 core slots and one spare, with a timeout of 102,560 requests. This is a separate algorithm from the minimum-state learner. The pooled LRU-2 to timeout ratios were 2.01 in the shorter windows and 2.30 across three cold-start runs of 100 million requests. The mathematical guarantees concern expectations.

## Production traces

The [equal-budget replay](experiments/production) of five [UMass storage traces](https://traces.cs.umass.edu/docs/traces/storage/) covered 52,261,389 page references at nine budgets from 16 MiB through 8 GiB. We counted payload, directories, ghosts, heaps and sketches. Each trace and budget pair receives equal weight.

| Mean page miss rate | Timeout | Bounded LRU-2 | ARC | S3-FIFO | TinyLFU + LRU | W-TinyLFU | LRU |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 45 cases | 58.43% | 56.34% | 55.50% | 54.52% | 56.84% | **53.26%** | 56.75% |

Full-history LRU-2 fit 39 budgets and averaged 52.68% against 52.81% for timeout on the same cases. The fixed timeout helped against LRU-2 in some financial workloads. Its best gain over ordinary LRU was below 0.014 percentage points, and it could lose more than 40 points. The synthetic separation does not justify a general deployment recommendation. See the [individual counts and memory charges](experiments/production/results.csv).

## Reproduction

The [toolchain](lean-toolchain) pins Lean 4.19.0. With Elan installed, run the following at the repository root. Fetching the mathlib cache is optional.

```sh
lake exe cache get
make formal
```

The formal target builds all modules and runs the [axiom audit](checks/Audit.lean). See the [recorded output](checks/axioms.txt). The other targets run independently.

```sh
make check
make reproduce
make production-test
make production
make paper
```

- `make check` uses Python 3.10 or later and the standard library. Leave assertions enabled. [learner.py](checks/learner.py) implements both clocks and the control encoding. [verify.py](checks/verify.py) checks the posterior by exhaustive enumeration, tests reconstruction and evaluates the timeout estimates. [rank.py](checks/rank.py) encloses the rank integral using rational arithmetic and outward rounding. [independent.py](checks/independent.py) recomputes the short examples and the rank bound with a separate implementation. Decimal output is for readability.
- [returns.py](checks/returns.py) compares chronological LRU with dynamic programming over all legal offline cache sets for every four-page word of length zero through eight and capacities two and three. It also checks five distributions using exact integer weights.
- [transfer.py](checks/transfer.py) checks all hit-probability thresholds, the quadratic correction and the hit-rate inequalities across 475,290 combinations of words, capacities and history lengths. [tables.py](checks/tables.py) reads the 21 intervals in Appendix A directly from the manuscript and checks them with exact fractions. [paper.py](checks/paper.py) checks the two experiment tables against the archived results. All three run as part of `make check`.
- `make reproduce` compiles [simulate.cpp](experiments/simulate.cpp) with C++17, runs the six rows and compares the output to the CSV. The executable takes the seed, warm-up length and measured length as positional arguments. Counts were generated with GCC 14.2 and libstdc++. Implementations of `std::uniform_int_distribution` can differ between libraries. The same seeds are reused across windows.
- `make production-test` checks the production implementations and validates the committed CSVs offline. `make production` also downloads the five compressed traces, verifies SHA-256, reruns every comparison and checks both result files byte for byte. It requires bzip2. See the [benchmark instructions](experiments/production).
- `make paper` compiles the manuscript with Tectonic. The source uses the AMS `amsart` class. A standard TeX installation with the required packages can also build it with two passes of pdfLaTeX from the paper directory.

This research manuscript has not been independently peer reviewed.

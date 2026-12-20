# How much memory does optimal paging need?

[Read the AMS manuscript](paper/main.pdf) · [LaTeX source](paper/main.tex) · [Lean proofs](Lru.lean) · [Verification map](VERIFICATION.md) · [Numerical checks](checks/results.txt) · [Synthetic counts](experiments/simulation.csv) · [Production benchmark](experiments/production) · [LRU entropy proof](ENTROPY.md)

A cache with three slots can match a manager who already knows which pages are popular using a control variable with four possible settings. Three settings cannot always do this, even with randomized decisions. The rule observes the unordered resident set and request number separately. It learns over time from independent requests with a fixed distribution.

## Main results

| Question | Result | Manuscript |
| --- | --- | --- |
| How many control states are necessary? | Exactly $m+1$ for $m\ge 2$ slots with a larger catalogue. One rule covers unknown finite and countable catalogues. | Theorem 1.2 and Corollary 3.3 |
| Can LRU-2 minimize the next miss probability after every observed history? | An eight-request example gives 8/25 for LRU-2 versus 7/25 for a feasible competitor. It recurs after warm-up. | Proposition 5.1 |
| Can the last K timestamps of each page recover the entire LRU-K cache? | For any deterministic tie rule at infinite age and more pages than slots, exactly for K = 1 or at most two slots. | Proposition 5.2 |
| How long should the history be? | Against an optimal online cache with one fewer slot, the worst ratio is bounded exactly when K grows at least logarithmically in capacity. The paper gives the asymptotic constants. | Theorem 1.3 and Corollary 6.1 |
| Can a smaller cache do much better from empty? | On the specified workload the ratio of expected misses exceeds 2.04 for every horizon of at least 100 million requests and 2.635 in the limit. | Theorem 8.2 |
| How does ordinary LRU compare with full foresight? | At most $6(1+h)$ times the expected misses for every horizon, and at most $1+h$ times when $k\le 2$ or $h\le 2/3$ bit. | Theorem 1.4 |

Here $h$ is the largest Shannon entropy in bits of a group of at most $k$ pages after normalizing their probabilities. Both caches have $k$ slots. The [best universal coefficient](Lru/Constant.lean) multiplying $1+h$ is **between 1 and 6**. The exact value for unrestricted entropy remains open. It is **1** on the class $k\le 2$ or $h\le 2/3$. For [two slots](Lru/TwoSlots.lean) one can use the stronger factor $2-Q^2$, where $Q=\sum_i p_i^2$ is the probability that two independent requests agree. This refers to ordinary LRU with capacity two. LRU-2 is a separate policy that keeps two timestamps per page.

## What Lean verifies

Lean checks the exact three-page counterexample, unbounded conditional loss on three pages, and the full reconstruction classification. It also proves an explicit lower bound from an empty cache for every randomized controller within the full-state budget. The bound is positive at every horizon of at least $m+2$ requests. It counts all ordered distinct prefixes and all possible outside requests.

Lean proves [Theorem 1.4 including sharp order](ENTROPY.md) for every finite i.i.d. distribution, positive capacity and horizon including zero, with both caches starting empty. The [combined theorem](Lru/Constant.lean) bounds the expected misses of LRU by the smallest of three factors times the expected offline optimum. The factors are [the capacity $k$](Lru/Deterministic.lean), [$6(1+h)$](Lru/Six.lean) and [$16+\tfrac72 h\ln 2$](Lru/Leading.lean). At ten bits the bound drops from 54.59 to 40.26 after rounding. The offline cache may choose any legal eviction path using full foresight.

The [low-entropy proof](Lru/TwoThirds.lean) counts changes among requests to the less popular pages and bounds their combined mass using groups of three. The [band bound](Lru/Width.lean) uses only the most popular pages. The [lower example](Lru/Sharp.lean) gives a matching dependence on entropy for $k+1$ equally likely pages.

The learning upper bound, history-length asymptotics and timeout comparison have partial formal proofs. The [verification map](VERIFICATION.md) lists the precise hypotheses, remaining arguments and the correction to the warm-history proof.

## Scope

Demand paging requires admission on every miss and keeps the resident set unchanged on hits. The minimum-state learner counts all persistent information beyond the request number and unordered set. A time-homogeneous finite controller with no clock cannot be universally optimal. Convergence can be slow.

The counterexample addresses the sentence after Theorem 3.4 in [O’Neil, O’Neil and Weikum (1999)](https://doi.org/10.1145/300515.300518). The one-fewer-slot guarantee in their Theorem 3.9 survives for competitors whose entire set can be recovered from the censored history. The long-run separation allows a controller to use cache membership. The offline result addresses the first question in Section 6 of [Kumar, Levin, Naor and Panigrahi (2026)](https://doi.org/10.4230/LIPIcs.APPROX/RANDOM.2026.2).

The finite comparison uses 4,096 pages of probability 5/20,512 and 32 pages of probability 1/20,512. LRU-2 has 4,098 slots. The timeout policy has 4,096 core slots and one spare, with a timeout of 102,560 requests. It is a separate algorithm from the minimum-state learner. Measured pooled ratios were 2.01 over the shorter windows and 2.30 over three runs of 100 million requests from empty. The mathematical bounds compare expectations. The simulation uses synthetic independent draws.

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
python3 checks/returns.py
make reproduce
make production-test
make production
make paper
```

- `make check` uses Python 3.10 or later and the standard library. Leave assertions enabled. [learner.py](checks/learner.py) implements both clocks and the control encoding. [verify.py](checks/verify.py) checks the posterior by exhaustive enumeration, tests reconstruction and evaluates the timeout estimates. [rank.py](checks/rank.py) encloses the rank integral using rational arithmetic and outward rounding. [independent.py](checks/independent.py) recomputes the short examples and the rank bound with a separate implementation. Decimal output is for readability.
- [returns.py](checks/returns.py) compares chronological LRU with dynamic programming over all legal offline cache sets for every four-page word of length zero through eight and capacities two and three. It also checks five distributions using exact integer weights.
- `make reproduce` compiles [simulate.cpp](experiments/simulate.cpp) with C++17, runs the six rows and compares the output to the CSV. The executable takes the seed, warm-up length and measured length as positional arguments. Counts were generated with GCC 14.2 and libstdc++. Implementations of `std::uniform_int_distribution` can differ between libraries. The same seeds are reused across windows.
- `make production-test` checks the production implementations and validates the committed CSVs offline. `make production` also downloads the five compressed traces, verifies SHA-256, reruns every comparison and checks both result files byte for byte. It requires bzip2. See the [benchmark instructions](experiments/production).
- `make paper` compiles the manuscript with Tectonic. The source uses the AMS `amsart` class. A standard TeX installation with the required packages can also build it with two passes of pdfLaTeX from the paper directory.

This research manuscript has not been independently peer reviewed.

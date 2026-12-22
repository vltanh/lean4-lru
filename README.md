# Learning and prediction in demand paging, in Lean 4

[![Lean Action CI](https://github.com/vltanh/lean4-lru/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/vltanh/lean4-lru/actions/workflows/lean.yml?query=branch%3Amain)

A cache can predict the next request correctly and still miss. A predictor can change its whole set of pages at any time. A demand cache can load a page only when someone requests it.

How much can that restriction cost? If the top pages under LRU-$K$ predict at least a fraction $r$ of requests correctly in expectation, with $0\le r<1$, the cache hits on at least $r^2$ in expectation. For example, an 80% prediction rate guarantees a 64% hit rate. For every $K\ge2$, no larger guarantee follows from the prediction rate alone.

The library's [three-page example](#a-limit-of-conditional-optimality) shows where the classical LRU-$K$ optimality claim needs a qualification. For some request histories, another policy with the same information has a lower probability of missing the next request than LRU-2.

[Paper](docs/paper/main.pdf) · [LaTeX](docs/paper/main.tex) · [Results and proof scope](docs/results.md) · [Prior work](docs/prior-work.md) · [Lean statements](Palomar/Challenge.lean) · [Proofs](Palomar/Solution.lean)

![The square guarantee and the probabilities of consecutive draws of a frequent page A](docs/figures/square.svg)

*With one slot, a hit requires consecutive requests for the same page. If page $A$ has probability 80%, consecutive requests for $A$ account for 64% of all pairs. Spread the remaining probability over many rare pages and repeats within the orange square become unlikely. On suitable horizons the predictor approaches 80% accuracy.*

## Definitions

Requests are independent draws from a fixed positive distribution $p$ on $n$ pages. A cache starts empty with $m\ge1$ slots. It keeps the requested page, evicts a resident on a full miss and leaves the set unchanged on a hit.

Full-history **LRU-$K$** keeps the last $K$ request times for each page, including evicted pages. Among pages with complete records it evicts the one whose $K$th most recent request is oldest. Incomplete records lose first, ordered by fewest requests and then earliest first request. Ordinary LRU uses $K=1$.

Over $N$ requests, $L_K$ is the expected miss count and $H_K=1-L_K/N$ is the expected hit fraction for $N>0$. The predictor picks up to $m$ highest-ranked seen pages before each request. Its expected hit fraction is $R_K$. The offline cost $O_N$ averages the least number of misses achievable on each realized word under the same admission rule.

The **subset entropy** $h$ is the largest Shannon entropy in bits obtained by choosing at most $m$ pages and renormalizing their probabilities. A group of $m$ equally rare pages can have entropy $\log_2 m$ even when one other page accounts for almost all the requests.

## Results

The entry points below link to the library proofs. [Solution](Palomar/Solution.lean) exposes the corresponding statements in namespace `Paging`.

| Question | Result | Lean entry point |
| --- | --- | --- |
| What does a longer history buy? | For $1\le J\le K$, $H_K\ge R_K^2\ge R_J^2\ge H_1^2$. In particular $L_K\le2L_1-L_1^2/N$. | [`hit_chain`](Lru/HitRate.lean) |
| How sharp is the square? | Over finite laws, capacities and positive horizons, $\inf\{H_K:R_K\ge r\}=r^2$ for $K\ge2$ and $0\le r<1$. | [`exact_frontier`](Lru/Frontier.lean) |
| How much is foresight worth? | $L_1\le6(1+h)O_N$. The coefficient drops to one when $m\le2$ or $h\le2/3$. | [`ordinary_entropy`](Lru/OrdinaryLRU.lean) |
| Does the order persist for LRU-$K$? | $L_K\le12(1+h)O_N$ at every horizon. Uniform requests on $m+1$ pages attain this order. | [`full_history_entropy` and `full_history_lower`](Lru/Transfer.lean) |
| Can timestamps recover the cache? | With more pages than slots, reconstruction on all words holds exactly for $K=1$ or $m\le2$. | [`reconstruction_iff`](Lru/Reconstruction.lean) |
| Is LRU-2 conditionally optimal? | A legal competitor has lower miss probability at a visible history. The ratio can be arbitrarily large. | [`strict_counterexample`](Lru/Counterexample.lean) and [`arbitrary_factor`](Lru/Amplification.lean) |
| What memory does learning require? | With a clock and $2\le m<n$, the threshold is $m+1$ control settings per unordered cache. Lean proves the finite lower bound and estimates for the learner. | [`empty_lower`](Lru/Filling.lean) and [learner](Lru/Learning.lean) |

The finite proofs follow the manuscript’s suffix exchanges and block estimates. The [results guide](docs/results.md) identifies representation choices and distinguishes complete Lean theorems, estimates with analytic hypotheses, paper proofs and measurements. It covers the logarithmic history threshold against a smaller online cache, the timeout separation and [production trace replay](experiments/production/).

### A limit of conditional optimality

Assign the probabilities $(1,2,3)/6$ uniformly at random to labels $A,B,C$. Retain the last two occurrences of each label, leaving a dot at each erased position. The observation `C·BB·ACA` has exactly the completions `CABBAACA` and `CBBBAACA`. The conditional probabilities of the next request are $(10,8,7)/25$.

| Policy | Residents after either word | Misses on | Conditional miss probability |
| --- | --- | --- | --- |
| LRU-2 | $A,C$ | $B$ | $8/25$ |
| Keep $B$ once seen, use the other slot for the latest other page | $A,B$ | $C$ | $7/25$ |

The [Lean proof](Lru/Counterexample.lean) checks that both policies use only the visible history. The cost formula in [O'Neil, O'Neil and Weikum, Theorem 3.4](https://doi.org/10.1145/300515.300518) gives the probabilities in the table. The sentence after the theorem on page 104 says that LRU-$K$ minimizes this cost at every observation. At this observation, keeping $B$ lowers the miss probability by $1/25$.

This example leaves open how the policies compare on average. The square bound averages over all words for each fixed distribution.

## Proof outline

| Step | Argument |
| --- | --- |
| [Order the predictions](Lru/Dominance.lean) | Exchange labels in a suffix of each word. Pair the resulting words and compare their product probabilities. Every increasing reward of the predicted set improves in expectation with more history. |
| [Account for admission](Lru/Shield.lean) | The cache protects the first $m-1$ ranks. A potential pays for disagreements at the last slot. [A quadratic bound](Lru/Transfer.lean) retains the cost of filling the cache. |
| [Attain the frontier](Lru/Dust.lean) | Give a single page substantial mass and distribute the rest among many rare pages. The predictor can favor the frequent page while the single slot holds the last request. |
| [Compare to offline](docs/entropy.md) | Use expected distinct-page counts to price offline blocks. At the same time scale, bound the extra LRU misses caused by each less popular page. |
| [Bound memory](Lru/Decoder.lean) | Decode the popular core from a full configuration. Admission forces probability to spread across configurations, and decoding errors force excess misses. |

## Prior work

[Kumar, Levin, Naor and Panigrahi](https://doi.org/10.4230/LIPIcs.APPROX/RANDOM.2026.2) ask whether the LRU guarantee can grow linearly in subset entropy. The finite comparison gives this dependence from an empty cache.

[O'Neil, O'Neil and Weikum, Theorem 3.9](https://doi.org/10.1145/300515.300518) compare LRU-$K$ with a smaller cache whose contents are determined by the visible history. That comparison holds even though the [equal-capacity example](#a-limit-of-conditional-optimality) rules out pointwise optimality.

The [literature review](docs/prior-work.md) compares the models, guarantees and related Lean proofs, including CSLib Frontier's pathwise analysis.

## Verification

Use Elan, Python 3.10 or later and a C++17 compiler. [Lean](lean-toolchain) and [Mathlib](lake-manifest.json) are pinned to v4.37.1.

```sh
lake exe cache get
make formal
make comparator
make check production-test
```

The cache download is optional. `make formal` builds the library and comparison modules, checks the statement map and audits transitive axioms. Only [Challenge](Palomar/Challenge.lean) contains proof placeholders. [Solution](Palomar/Solution.lean) imports the library independently. [Comparator](Palomar/comparator.json) checks the matched theorems with Lean and NanoDa.

See the [verification guide](docs/verification.md) for proof dependencies, independent arithmetic checks, the synthetic replay and the paper build. The [metadata](Palomar/formalization.yaml) maps manuscript references to the `Paging` declarations.

## Layout

```text
Lru.lean        Library entry point
Lru/            Definitions and proofs
Palomar/        Challenge, Solution, Comparator and metadata
docs/           Manuscript, results, prior work and proof guides
experiments/    Simulators, trace replay and measurements
scripts/        Axiom audit, consistency checks and numerical checks
.github/        Continuous integration and manual preflight
```

The [directory guide](docs/layout.md) groups the Lean modules by argument.

## Credits

The-Anh Vu-Le maintains this repository. See [credits](docs/CREDITS.md) for development and review details.

## License

[Apache License 2.0](LICENSE)

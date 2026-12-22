# Results and proof scope

[Manuscript](paper/main.pdf) · [Definitions](../Lru/Defs.lean) · [Public statements](../Palomar/Challenge.lean) · [Proofs](../Palomar/Solution.lean) · [Verification guide](verification.md)

The tables identify which hypotheses each argument needs. Names in the **Comparison** column are in namespace `Paging` and appear in [Comparator](../Palomar/comparator.json). The library contains further results used by the manuscript. A paper proof may use a checked estimate without having a Lean proof of the entire conclusion.

## Prediction and admission

Fix an empty cache with $m\ge1$ slots, a positive probability vector on $n$ pages and an independent word of length $N$. Write $L_K$ for expected LRU-$K$ misses, $b_K$ for expected misses of the top-ranked set chosen before each request and $O_N$ for the expected minimum miss count over legal offline runs. For $N>0$, write $H_K=1-L_K/N$ and $R_K=1-b_K/N$. The history lengths satisfy $1\le J\le K$.

| Manuscript | Claim proved in Lean | Comparison |
| --- | --- | --- |
| Sections 1 and 6 | A suffix contains at least $K$ copies of a page exactly when its $K$th most recent timestamp crosses the cut. The implemented cache satisfies the priority rule. The predictor selects the smaller of capacity and the number of distinct pages seen. | `stamp_cut`, `realizes_rule`, `exact_size` |
| Lemma 6.1 | On every word, misses plus the terminal number of predicted pages absent from the cache are bounded by prediction misses before and after updating the ranks, added together. The latter count is at most the former. | `rank_comparison` |
| Section 6 | At $K=1$ the implemented cache has the ordinary reuse-distance cost in expectation. | `ordinary_actual` |
| Lemma 6.2 | For every increasing set reward, the expected reward of the top set is nondecreasing in history length. This includes the probability that its conditional hit probability reaches any specified threshold. | `dominance`, `hit_tail` |
| Lemma 6.3 | $L_K+D+C+(b_J-C)^2/T\le2b_J$. Here $D$ is the expected terminal reserve, $C$ the expected final occupancy and $T$ the expected number of requests starting with a full cache. At $T=0$ the fraction is zero. | `quadratic` |
| Theorem 1.1 | $H_K\ge R_K^2\ge R_J^2\ge H_1^2$ and $L_K\le 2L_1-L_1^2/N$ for $N>0$. | `hit_chain`, `ordinary_quadratic` |
| Theorem 1.1, sharpness | For $K\ge2$ and $0\le r<1$, the infimum of $H_K$ subject to $R_K\ge r$ is $r^2$ over laws, capacities and positive horizons. For each $c>r^2$, the same one-slot instance achieves $R_K>r$ and $H_K<c$ for every $K\ge2$. | `sharp_example`, `exact_frontier` |
| Theorem 1.1, upper bounds | At every horizon $L_K\le2L_1\le12(1+h)O_N$ and $L_K+C\le2\Phi(p,m)O_N$. In particular $L_K+C\le2(1+h)O_N$ if $m\le2$ or $h\le2/3$. | `full_history_entropy` |
| Theorem 1.1, lower example | Uniform requests on $m+1$ pages with $m\ge2$ and $N\ge(m+1)m^2$ give $h=\log_2 m$ and $(1+h)O_N/12\le L_1=L_K$. | `full_history_lower` |

[Dominance](../Lru/Dominance.lean) also proves `maximize` for equivariant predictors. The [proof guide](verification.md) explains suffix exchanges and the terminal reserve. The paper gives the following consequences and limitations.

| Manuscript | Paper argument |
| --- | --- |
| Corollary 6.4 | Under a uniform hidden assignment, LRU-$K$ costs at most twice any same-capacity demand policy whose cache is determined by the observation and independent randomness. Equivariance of the competitor gives the comparison at each fixed assignment. |
| Proposition 6.5 | For each fixed $m\ge1$ and $K\ge2$, the supremum of $L_K/b_K$ is two. This ratio compares the cache with its predictor. Whether $L_K\le L_1$ always holds is open. |
| Section 6, initialization | With $K=N+1$, a fixed priority among incomplete histories can retain a rare label for the rest of the horizon. No entropy bound uniform in $K$ holds for all such rules. |

## Ordinary LRU and offline paging

Let $h$ be the maximum entropy in bits of a renormalized nonempty subset of at most $m$ pages. Define $Q=\sum_i p_i^2$ and $G=\min\{m,6(1+h),16+\tfrac72 h\ln 2\}$. Theorem 1.4 gives $L_1\le\Phi(p,m)O_N$ from empty for all $N\ge0$.

| Regime | $\Phi(p,m)$ |
| --- | --- |
| $m=1$ or $n\le m$ | $1$ |
| $m=2<n$ | $2-Q^2$ |
| $3\le m<n$ and $h\le2/3$ | $1+h$ |
| $3\le m<n$ and $h>2/3$ | $G$ |

| Manuscript | Claim proved in Lean | Comparison |
| --- | --- | --- |
| Theorem 1.4 | The factor above is at most $G$, and at most $1+h$ for $m\le2$ or $h\le2/3$. | `ordinary_entropy` |
| Theorem 1.4, band width | For a most popular head of size $m$, let $B$ be the maximum number of head probabilities in $[u,2u)$ with $u>0$. Then $L_1\le2233(1+\ln B)O_N\le4466(1+h)O_N$. If $n<m$, the whole catalogue fits. | `ordinary_chain` |
| Sections 10 and 11 | The least coefficient of $(1+h)O_N$ is one on the union of the restricted regimes $m\le2$ or $h\le2/3$. A least universal coefficient exists in $[1,6]$. | `entropy_coefficients` |

The [finite proof](entropy.md) uses no stationary distribution. Additional statements in the library specify when a sharper bound applies.

* **Lemma 10.1.** Choose any $m-1$ fast pages. Let $M$ be the remaining mass and sum $s=\sum M/p_i$ and $t=\sum M/(p_i+M)$ over the fast pages. [`Split.compare`](../Lru/Comparison.lean) gives $L_1\le(1+h)O_N$ when $(2+h)s\le h$. [`Split.compare_tight`](../Lru/Tight.lean) suffices when $h\le1$ and $(2+h)t\le h$.
* **Section 11.** A violation needs $3\le m<n$, $2/3<h<m-1$ and failure of every applicable split test. See [`necessary_conditions`](../Lru/OrdinaryLRU.lean). The [uniform example](../Lru/Sharp.lean) determines the order of growth, leaving the best general coefficient open.
* **Appendix A.** The [entropy intervals](../Lru/Ranges.lean) and [block estimates](../Lru/Leading.lean) hold throughout each indicated range. [Exact rational checks](../scripts/tables.py) read the printed tables independently.
* **Appendix B.** The stationary rank argument, including the second-moment bound in Lemma B.1, is a paper proof. [`Entropy.compare`](../Lru/Entropy.lean) combines scalar hypotheses. The finite theorem concerns mandatory admission without prefetching.

## Learning and memory

The controller sees an unordered resident set and a request number supplied by a clock. It can also retain a control setting. For $2\le m<n$, Theorem 1.2 gives a threshold of $m+1$ settings per resident set for attaining the known-law long-run miss rate.

| Manuscript | Result | Scope |
| --- | --- | --- |
| Lemma 3.1 | For the $m-1$ most probable pages $H$ and outside mass $r_H$, the known-law optimum is $g_m(p)=r_H-\sum_{i\notin H}p_i^2/r_H$. | Paper exchange argument and rate calculation. |
| Lemma 3.2 and Theorem 1.2, upper bound | A deterministic learner with $m+1$ settings has miss probability $g_m(p)+O_p(t^{-\eta})$ for some law-dependent $\eta>0$. The empirical rate converges almost surely. | [Learning](../Lru/Learning.lean) proves decoding, drift under `Tests` and convergence from an epoch recurrence. The implementation of the tests, conversion to request time and almost-sure assertion are paper proofs. |
| Corollary 3.3 | The threshold persists for an unknown catalogue on the nonnegative integers, including infinite support. | Lean identifies a spare when it is the unique resident outside the eligible range. The schedule and convergence argument are in the paper. |
| Theorem 1.2, lower bound | For a mixture of assignments of two popularity levels, at most $m$ settings force strictly positive limiting inferior expected average excess, even with randomization and a clock. | [`empty_lower`](../Lru/Filling.lean) is in the comparison. It proves the finite sum over hot sets before division by the number of laws and the horizon. The limit is in the paper. |
| Corollary 4.1 | Without a clock, no time-homogeneous finite controller is universally optimal. | Paper proof by recurrent classes. |

[The finite lower bound](verification.md#memory-lower-bound-in-theorem-12) permits arbitrary finite storage while filling. It assumes that the number of full configurations is at most $m\binom{n}{m}$.

## Conditional information

A random permutation assigns known probabilities to the labels. The observation preserves the last $K$ occurrence positions of each page and masks earlier occurrences. This prior enters Section 5. The prediction theorem above holds for each fixed assignment.

| Manuscript | Claim proved in Lean | Comparison |
| --- | --- | --- |
| Proposition 5.1 | With weights $(1,2,3)$ and observation `C·BB·ACA`, the compatible words are `CABBAACA` and `CBBBAACA`. The posterior probabilities of $A,B,C$ are $(10,8,7)/25$. | `fiber`, `posterior` |
| Proposition 5.1 | Keeping $B$ once seen is legal and uses only visible history. Every two-slot LRU-2 rule misses with conditional probability $8/25$ against $7/25$ for this policy. | `pin_legal`, `strict_counterexample` |
| Section 5, amplification | With two slots and two timestamps, the ratio of unnormalized miss weights on compatible suffixes exceeds any prescribed positive factor. Cache outcomes allow an arbitrary prefix. | `amplified_fiber`, `arbitrary_factor` |
| Proposition 5.3 | For each deterministic rule on natural labels with positive capacity and history length, reconstruction holds exactly when $K=1$ or $m\le2$. The negative examples use $m+1$ labels. | `reconstruction_iff` |

For general $m,K\ge2$, [Families](../Lru/Families.lean) verifies the forced outcome. [Amplification](../Lru/Amplification.lean) proves the scalar ratio in `amplified_scores`. The paper identifies the corresponding likelihoods, constructs the general competitor and addresses recurrence. In Lemma 5.2 [Posterior](../Lru/Posterior.lean) proves ordering given visible counts and inclusions of allowed labels. The censored-word likelihood and the smaller-cache conclusion use paper arguments. The paper discusses relabeling for finite catalogues with $n>m$ and the error of randomized decoders.

## History length against a smaller online cache

For $m\ge2$ write $R_{m,K}$ for the supremum over all finite catalogues with $n>m$ and positive laws of the long-run LRU-$K$ miss rate divided by $g_{m-1}(p)$. This is a cost ratio. Let $F_K$ be the distribution function of a unit-rate gamma variable of shape $K$, $\alpha_K=\sup_{y>0}F_K(y)/y$ and $z>1$ the solution of $z-1-\ln z=\ln(m)/K$.

| Regime as $m$ grows | Theorem 1.3 and Corollary 7.1 |
| --- | --- |
| Fixed $K$ | $R_{m,K}\sim\alpha_K\ln m$ |
| $K\to\infty$ | $R_{m,K}\sim z$ |
| $K\to\infty$ and $K=o(\ln m)$ | $R_{m,K}\sim(\ln m)/K$ |
| General sequences | Bounded exactly for $K=\Omega(\ln m)$. Convergence to one holds exactly for $K/\ln m\to\infty$. |
| $K/\ln m\to\infty$ and $\ln K=o(\ln m)$ | $R_{m,K}-1\sim\sqrt{2\ln(m)/K}$ |

Section 8 derives the asymptotics for a uniformly hidden assignment with a smaller competitor that sees its unordered cache and last request times, without a designated spare. The ratio divides permutation-averaged rates, taking the infimum over the restricted competitors in the denominator. [History](../Lru/History.lean) proves insertion, summation, moment-based and scalar rate estimates. The probability representation, extreme-value argument, lower constructions and unordered-cache analysis are paper proofs.

## Timeout comparison and experiments

Section 9 assigns probability $5/20512$ to each of 4096 hot pages and $1/20512$ to each of 32 cold pages. Let $A_N$ denote expected LRU-2 misses with 4098 slots and $S_N$ expected misses of the 4097-slot policy with a spare and a timeout of 102560 requests.

| Evidence | Result | Scope |
| --- | --- | --- |
| Lemma 9.1 | A bound on the total time cold pages spend in the core gives a startup cost plus a linear term. | [Accounting](../Lru/Accounting.lean) proves the deterministic sum and potential estimates under the stochastic inputs of the paper. |
| Theorem 9.2 | $A_N>0.0039836N-256$ and $S_N<0.0015114N+43620$. The ratio exceeds $2.04$ for $N\ge10^8$ and its limit exceeds $2.635$. The limiting timeout rate is within $0.0051\%$ of the known-law rate. | [Numbers](../Lru/Numbers.lean) checks the arithmetic from stated bounds. The rank estimate $14.928$ comes from [interval calculations](../scripts/rank.py). The coupling and rate hypotheses come from the paper. |
| [Simulated draws](../experiments/simulation.csv) | Pooled LRU-2 to timeout miss ratios were $2.01$ after warm-up and $2.30$ from empty. | Same requests for each policy. These are finite sample ratios. |
| [Storage traces](../experiments/production/README.md) | With equal byte budgets, mean miss rates were 58.432% for fixed timeout, 56.335% for bounded LRU-2, 56.749% for LRU and 53.256% for W-TinyLFU. | Equal weight per trace and budget. Where full history fit, its paired mean was 52.683% against 52.808% for timeout. |

The trace comparison charges for metadata and includes policies that can reject admission. Its ranking depends on the traces and budget range.

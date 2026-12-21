# Proof audit and Lean 4 coverage

The [manuscript](paper/main.pdf) contains several distinct claims. The most direct entry points are [the counterexamples](Lru/Counterexample.lean), [the reconstruction theorem](Lru/Reconstruction.lean) and [the lower bound from empty](Lru/Filling.lean). Each theorem quantifies over its model assumptions. A successful build checks the implications in these files. The translation from the cited literature to that model, the historical priority of a result and the empirical relevance of its hypotheses need separate evaluation.

## How to reproduce the audit

With Elan installed, run from the repository root.

```sh
lake exe cache get
make formal
make check
```

The first command is optional. The pinned versions are Lean 4.19.0 and mathlib v4.19.0. The project build used local copies of the pinned dependencies and cached mathlib objects. [Audit.lean](checks/Audit.lean) traverses every theorem in the imported project modules and checks its transitive axiom dependencies. It fails on any axiom outside `propext`, `Classical.choice` and `Quot.sound`, including `sorryAx`. It also rejects user-defined project axioms. The [audit log](checks/axioms.txt) counts 1,203 declarations including compiler-generated helpers across 83 modules. The audit traverses shared dependencies once. The three lists at the end are evaluations of the actual cache algorithm. All proofs build without `sorry`, `admit` or `native_decide`.

## Theorem 1.1 and the cost of serving predictions

All four displayed conclusions of Theorem 1.1 have Lean proofs. In the namespace `Lru.Exchange`, `m` counts slots and `k` counts timestamps. A law on `Fin n` assigns positive probabilities summing to one. `actual` uses `Lru.play` from an empty cache, with the specified rule for incomplete histories and records for evicted pages. `predicted` uses the top set among seen pages. `hits` and `forecast` are expected hit fractions at a positive horizon.

| Paper statement | Checked entry point |
| --- | --- |
| $H_K\ge R_K^2\ge R_J^2\ge H_1^2$ and $L_K\le 2 L_1-L_1^2/N$ | [hit_chain and ordinary_quadratic](Lru/HitRate.lean) |
| $\inf\{H_K:R_K\ge r\}=r^2$ for each $K\ge 2$ and $0\le r<1$ | [exact_frontier and sharp_example](Lru/Frontier.lean) |
| Finite upper bounds including $L_K+C\le 2\Phi(p,m)O_N$, restricted constants and the uniform lower bound | [full_history_entropy and full_history_lower](Lru/Transfer.lean) |
| Stochastic ordering of conditional hit probabilities and comparison for every increasing set reward | [hit_tail, dominance and maximize](Lru/Dominance.lean) |
| Initial fill, terminal reserve and quadratic correction for every $1\le J\le K$ | [quadratic and transfer](Lru/Transfer.lean) |

1. [Rank.lean](Lru/Rank.lean) proves Lemma 6.1 for the actual implementation. The potential counts top-set pages missing from the cache.
2. [Exchange.lean](Lru/Exchange.lean) swaps two labels back to the first point in a backward scan where both have $K$ occurrences, or to the beginning. The swap is involutive and exchanges their ranks at every shorter history length. [Likelihood.lean](Lru/Likelihood.lean) compares product probabilities and [WordLaw.lean](Lru/WordLaw.lean) connects chronological words to `Price.avg`, which lists the newest page first.
3. [Improve.lean](Lru/Improve.lean) constructs a word-dependent involution. Its partner exchanges the highest-ranked missing and extra labels. Each improvement removes one disagreement and preserves equivariance. [Dominance.lean](Lru/Dominance.lean) sums gains over pairs to prove Lemma 6.2. `Predictor` requires a maximum-size set of seen pages and equivariance under these suffix exchanges. `Increasing` tests replacements within the catalogue. Applying this result to a threshold indicator concerns the conditional hit probability of a freely chosen set. Monotonicity of the demand hit rate in $K$ remains open.
4. [Shield.lean](Lru/Shield.lean) proves exact occupancy and protection of the first $m-1$ labels. A top-set entry or a hit prediction followed by an actual miss restores agreement. [Potential.lean](Lru/Potential.lean) uses the top set's probability as the reserve when the sets differ. [Charge.lean](Lru/Charge.lean) charges the exact miss probability while filling, then one minus the squared top-set probability.
5. [Recency.lean](Lru/Recency.lean) proves equality with the reuse-distance cost when $K=1$ and equal expected costs for uniform laws at all horizons. [Transfer.lean](Lru/Transfer.lean) telescopes a tangent bound valid at every real parameter. The optimized parameter gives Lemma 6.3, with zero correction when the expected full duration is zero. [Square.lean](Lru/Square.lean) uses the fact that expected occupancy plus expected full duration is at most the horizon.
6. [Dust.lean](Lru/Dust.lean) bounds the probability of a repeated rare label and the initial losses on the frequent label. [Frontier.lean](Lru/Frontier.lean) gives a finite example for any proposed improvement over the square, simultaneously for all $K\ge2$. The theorem `exact_frontier` identifies the greatest guaranteed lower bound over all capacities. The example uses one slot. It does not establish sharpness relative to ordinary LRU.

The separate argument for Lemma 5.2 uses [Posterior.lean](Lru/Posterior.lean). `prefer`, `pair` and `set_score` check the posterior comparison given the visible counts and inclusions between the allowed labels at gaps. Deriving that likelihood from censored words and the restricted-information corollary remain paper arguments. The fixed-law comparison in Theorem 1.1 has no such assumptions. The fixed-capacity supremum in Proposition 6.5 and the arbitrary-tie example also remain paper proofs.

## Conditional misses and reconstruction

**Model.** [Policy.lean](Lru/Policy.lean) gives chronological words, erase-in-place observations and the cut formulation of LRU-$K$ priority. If an evicted page has $K$ occurrences since some cut, every other resident must also have $K$ occurrences since that cut. This allows any resolution of infinite-age ties. [Existence.lean](Lru/Existence.lean) proves `stamp_cut` and implements `play`. The constructed `lru` satisfies the rule for every positive capacity and history length. This supplies an actual rule to which the universal proofs apply.

**Proposition 5.1.** Use $A=0,B=1,C=2$. The only words compatible with the observed eight requests are `CABBAACA` and `CBBBAACA`. The next-page probabilities, in that order of labels, are $(10,8,7)/25$. Both words leave LRU-2 with $AC$ and the policy retaining $B$ with $AB$.

- [Witness.lean](Lru/Witness.lean) proves `inverse_spec` by induction and computes the complete inverse in `fiber`. It checks the six assignments of weights $(1,2,3)$, both histories and the positive normalizer in `posterior`. The factor 6 in the denominator accounts for the extra request. The independent prior and the common length factors cancel. `pin_legal` proves that the competitor obeys demand paging on the three-page catalogue. `pin_visible` proves it uses only the observation.
- [Counterexample.lean](Lru/Counterexample.lean) proves `strict_counterexample` for every two-slot LRU-2 rule. The miss probabilities are exactly $8/25$ and $7/25$. The conclusion concerns the next request conditional on one observation. It does not assert a reversal of unconditional average costs.
- [Amplification.lean](Lru/Amplification.lean) proves the complete family of compatible three-page words without duplicates, the likelihood sum and both final sets. With one weight 1 and two weights $r>1$, the common normalization cancels in the ratio. `arbitrary_factor` proves that the same competitor can win by any prescribed factor. A warm prefix is allowed in the cache outcomes. Probabilities here sum over the suffix. All earlier requests are erased on this catalogue, so summing over unrestricted earlier requests gives a factor of one. This last probabilistic interpretation and almost-sure recurrence use ordinary probability arguments in the paper.
- For general $m,K\ge2$, `pointwise_run` in [Families.lean](Lru/Families.lean) establishes the forced LRU outcome. `amplified_scores` proves the unbounded ratio of the general scalar scores. The full identification of these scores with the permuted-law experiment and the competitor construction for larger catalogues remain paper arguments.

**Proposition 5.3.** [Reconstruction.lean](Lru/Reconstruction.lean) proves `reconstruction_iff` for all positive $m,K$ and every rule. Reconstruction holds exactly when $K=1$ or $m\le2$. Labels are natural numbers. The negative examples use only $m+1$ labels. Restricting to any catalogue that contains them is immediate, and renaming an arbitrary finite catalogue is left to the reader.

- `last_difference` isolates a common suffix in two different histories with equal observations. `sync_two` proves the stronger fact that any suffix in which two different labels each occur at least $K$ times synchronizes two-slot caches, even with different prefixes and different rules.
- `mix_observe`, `mix_left` and `mix_right` prove indistinguishability and different final caches after every common prefix, uniformly for $m\ge3,K\ge2$. The proof uses no favorable tie decision. The smallest displayed instance ends with $BCD$ versus $ACD$.
- **Correction.** An earlier request can make a page's $K$th age finite after warm-up. The original description used infinite age in that situation. The revised proof only compares timestamps across a cut. An older finite timestamp has exactly the priority needed. The conclusions are unchanged.

## Memory lower bound in Theorem 1.2

[**empty_lower**](Lru/Filling.lean) proves the finite inequality for an initially empty cache. Put $h=m-1$, $L=\binom nh$, $\lambda=b/a$, $\rho=(n-m)b$ and $w=n!b^m/(n-m)!$. For horizon $T=m+N+1$, the sum over the $L$ laws of expected excess misses above $T(n-m)b$ is at least

$$
Nw(a-b)\rho\lambda^2 b .
$$

The laws are normalized and assign $a>b>0$ to the $h$ hot pages and $b$ to the rest. The controller is a sequence of randomized transition kernels indexed by time, with one common initial law supported on empty configurations. Each transition admits the request, introduces no other page and uses all available capacity. At most $m\binom nm$ **full** configurations are allowed. The partial configuration space can have any finite size. In Lean, `excess` uses the equivalent difference between oracle hit mass $ha+b$ and resident hit mass.

1. [Paging.lean](Lru/Paging.lean) derives kernel domination and `spreadStep`. Every set of fewer than $n-m+1$ configurations misses the outcomes of at least one entire request from each predecessor. Its complement has probability at least $b$ under each law.
2. [Barrier.lean](Lru/Barrier.lean) proves saturation of the decoding partition at low error and the uniform unnormalized error floor $\lambda^2 b$. Removing a state from its winning class bounds the winning mass plus errors elsewhere. This replaces a bound that lost the square of the configuration count.
3. [Decoder.lean](Lru/Decoder.lean) uses every outside request. A wrong intersection estimate when the core is present forces a missing core at the next step. If a member is already missing, only its own request can restore it. Together these give $B_{t+1}\ge\rho e_t$.
4. [Lower.lean](Lru/Lower.lean) proves `full_lower`. [Initial.lean](Lru/Initial.lean) transfers it to any common component. [Filling.lean](Lru/Filling.lean) derives that component from the actual empty-start transition law. It sums the common weight $b^m$ of **every** ordered prefix of distinct requests and accounts for partial configurations. No initial overlap assumption remains in `empty_lower`.

Division by $LT$ and passage to the limiting inferior in the paper give a strictly positive constant. The identification of the known-law optimum for general popularity vectors and the separate recurrent-class proof for clockless controllers are outside this formalization.

## Ordinary LRU entropy theorem

**Theorem 1.4, including sharp order.** The [finite proof](ENTROPY.md) covers every positive finite distribution summing to one, every positive capacity and every horizon including zero. [Stream.lean](Lru/Stream.lean) defines independent sampling and LRU by distinct reuse distance. [Offline.lean](Lru/Offline.lean) minimizes over all legal demand-paging paths on each realized word. Both caches start empty. This formalization uses the demand model in Section 1. The comment in Appendix B about an extension of the upper bound to paid prefetching is outside the model.

- [OrdinaryLRU.lean](Lru/OrdinaryLRU.lean) unifies the results in `ordinary_entropy`, `uniform_comparison`, `entropy_coefficients` and `necessary_conditions`. These cover the piecewise factor, finite lower example, least coefficients and exclusions on a possible violation. All are included in the project axiom audit.
- [Constant.lean](Lru/Constant.lean) proves `ordinary_best` by combining [the capacity bound](Lru/Deterministic.lean), [ordinary_six](Lru/Six.lean) and [ordinary_leading](Lru/Leading.lean). The factor is $\min\{k,6(1+h),16+\tfrac72 h\ln 2\}$. These results take no moment, cost or stationarity hypotheses.
- [Credit.lean](Lru/Credit.lean) accounts for compulsory misses. [Crowding.lean](Lru/Crowding.lean) bounds the number of similarly probable pages. [Window.lean](Lru/Window.lean) and [Ranges.lean](Lru/Ranges.lean) prove the seven interval bounds for the coefficient 6. [Elastic.lean](Lru/Elastic.lean) varies the block length for the smaller slope. Lean verifies the rational inequalities for the entire intervals in both tables of Appendix A.
- [Comparison.lean](Lru/Comparison.lean) proves `Split.compare` for any partition into $k-1$ fast pages and a nonempty slow set. [Tight.lean](Lru/Tight.lean) gives the stronger `Split.compare_tight` for $0\le h\le1$. [Grouped.lean](Lru/Grouped.lean) applies the entropy bound to a page and two less probable pages together. [TwoThirds.lean](Lru/TwoThirds.lean) proves `ordinary_cases` for $k\le2$ or $h\le2/3$.
- [Returns.lean](Lru/Returns.lean) and [ReturnRate.lean](Lru/ReturnRate.lean) account for marked misses and their probabilities on finite words. [TwoSlots.lean](Lru/TwoSlots.lean) proves `two_collision` with factor $2-(\sum_i p_i^2)^2$ for capacity two. [Collision.lean](Lru/Collision.lean) gives the comparison with entropy. These proofs concern ordinary LRU.
- [Constant.lean](Lru/Constant.lean) proves `two_thirds_optimal` and `counterexample_region`. The least coefficient is 1 for $h\le2/3$. The unrestricted least coefficient exists in $[1,6]$. Its exact value is open.
- [Width.lean](Lru/Width.lean) proves `ordinary_chain` with the actual maximum number of head probabilities in a factor-two band. The earlier [ordinary_lru](Lru/Ordinary.lean) remains available.
- [Phases.lean](Lru/Phases.lean) constructs legal offline paths for the lower example. [Uniform.lean](Lru/Uniform.lean) bounds expected costs by a phase potential. [Sharp.lean](Lru/Sharp.lean) proves `uniform_entropy` and `ordinary_sharp` on $k+1$ equally likely pages for $k\ge 2$ and $N\ge(k+1)k^2$. The same example attains band width $k$ by `uniform_width`.
- This verifies the theorem by an independent finite argument. The stationarity and random-rank proof in Appendix B is a separate mathematical route. The earlier conditional lemma `Entropy.compare` remains available. The direct proof uses the block and scalar inequalities in [Entropy.lean](Lru/Entropy.lean) and establishes the remaining estimates in Section 10 and Appendix A directly.

## Proofs with remaining analytic inputs

| Manuscript | What Lean checks | What remains in the paper |
| --- | --- | --- |
| Section 3, upper bound | [Learning.lean](Lru/Learning.lean) counts the $m+1$ controls, recovers the spare by subtraction, handles the large-label case and proves the drift and epoch bounds. `epoch_limit` derives convergence from the scalar recurrence. | Deriving all `Tests` hypotheses from the timed implementation, the translation to request time, the countable schedule and almost-sure convergence. |
| Theorem 1.3 and Section 7 | [History.lean](Lru/History.lean) checks insertion, summation, the independent-draw envelope, the maximum bound given its moment estimate, global bounds on $z-1-\log z$ and the rate gap. | The Poisson representation, gamma moments, extreme-value and lower constructions, sharp asymptotics and their connection to the actual miss ratio. Section 8's reset analysis remains a paper proof. |
| Section 9 | [Numbers.lean](Lru/Numbers.lean) checks both powers of exponent 102560 by kernel reduction and the 32-term potential. [Accounting.lean](Lru/Accounting.lean) proves the round bounds, potential changes and telescoping estimates. `from_accounting` and `limiting_ratio` give the numerical comparisons from the stated inputs. | The stochastic one-step and residence-time estimates, coupling to a two-sided process and rank quadrature. Lean takes the rank lower bound $14.928$ as a hypothesis. |

## Independent numerical checks

Run `make check` to repeat all of the following checks. [transfer.py](checks/transfer.py) compares a chronological implementation of LRU-K to a backward scan, checks both deterministic inequalities and compares expected costs for four exact laws at each catalogue size. It tests the entire survival function of conditional prediction scores, the quadratic inequality including the terminal reserve and the square inequality for every pair of tested history lengths in order. It visits 475,290 combinations of words, capacities and history lengths, including empty words and histories longer than the trace. It separately enumerates all completions and assignments on three pages at length eight for four history lengths. This is finite testing.

[tables.py](checks/tables.py) parses both tables in Appendix A of the [source](paper/main.tex) and uses exact rational exponential bounds on 7 entropy and 14 block intervals. [paper.py](checks/paper.py) verifies the printed simulation counts, pooled ratios and production percentages against the CSVs. The source and the published PDF use the same tables.

Run `python3 checks/returns.py` for the two-slot return count and the improved split test. The script uses chronological lists and an offline dynamic program over resident sets. It checks 174,762 combinations of words on four pages through length eight and capacities two and three. It weights the same words under five i.i.d. laws and tests the bounds using rational arithmetic, applying the split test where its condition holds.

[Independent Python code](checks/independent.py) imports no project modules. It replays the eight-request example by enumerating all 6,561 words and tests both collision outcomes on all 4,096 four-page prefixes of length six. Lean proves the corresponding universal prefix statements.

For the expected number of protected cold pages, [rank.py](checks/rank.py) gives a lower bound above $14.92813$. The second implementation uses 6,000 intervals, bounds the mesh ratio by two alternating Taylor sums, propagates endpoints with directed decimal rounding and recomputes binomial masses by recurrence. It gives a lower bound above $14.93126$. The paper uses the weaker common threshold. Both computations depend on the probabilistic reduction in the manuscript. Neither relies on simulation. See the [run log](checks/results.txt).

## Production replay

The [benchmark](experiments/production) is empirical. Its code and measurements are separate from the Lean proofs. `make production-test` runs randomized invariants, differential tests against independent implementations of four policies, and an independent byte-budget check over 399 records. `make production` reruns the complete input pipeline with verified compressed files. The archived results were reproduced byte for byte.

The manuscript still awaits external peer review.

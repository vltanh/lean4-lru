# Verification and proof dependencies

[Results by manuscript statement](results.md) · [Definitions](../Lru/Defs.lean) · [Prior work](prior-work.md)

## Reproduce the proof checks

Elan reads the [toolchain](../lean-toolchain) and Lake uses the revisions in [the manifest](../lake-manifest.json). From the repository root, run

```sh
lake exe cache get
make formal
make comparator
```

The first command downloads cached Mathlib objects. The build can proceed from source without it. The project uses Lean and Mathlib v4.37.1.

[Challenge](../Palomar/Challenge.lean) states the comparison in terms of the model and imports only Mathlib. Its `by sorry` placeholders account for the corresponding warnings in the project build. [Solution](../Palomar/Solution.lean) imports [Lru](../Lru.lean) without importing Challenge. [Comparator](../Palomar/comparator.json) compares the targets and definitions, then checks the solution with NanoDa and Lean's kernel.

* [check_sync.py](../scripts/check_sync.py) checks the shared definitions, public theorem signatures, [metadata](../Palomar/formalization.yaml), manuscript labels, coverage of the result and module indexes, audit imports and local documentation links.
* [Audit.lean](../scripts/Audit.lean) traverses the declarations of the library and Solution, including private proofs and generated helpers. It rejects transitive dependencies on axioms outside `propext`, `Classical.choice` and `Quot.sound`. In particular, a proof placeholder would introduce `sorryAx`. The [report](../scripts/axioms.txt) includes selected signatures and evaluations of the cache.
* For an additional kernel check after building, run the following in Bash. It exports the named theorems and their dependencies to a fresh file under `build/`.

```bash
mkdir -p build
export_file=$(mktemp -p build solution.XXXXXXXX)
mapfile -t names < <(python3 -c 'import json; print(*json.load(open("Palomar/comparator.json"))["theorem_names"], sep="\n")')
lake env leanexport Palomar.Solution -- Quot Quot.mk Quot.lift Quot.ind "${names[@]}" > "$export_file" &&
  lake env con-ron --verified "$export_file"
```

## Correspondence with the manuscript

The main finite proofs follow Sections 5, 6 and 10 and Appendix A. The Lean representation uses finite sums, lists and explicit transition kernels. A word in the cache implementation runs in chronological order. A product expectation prefixes the newest draw. [WordLaw](../Lru/WordLaw.lean) relates them by reversal. Empty subsets contribute zero entropy, which leaves the maximum unchanged. The treatment of the initial fill and the scope of the long-run arguments are detailed below.

## Theorem 1.1 and the cost of serving predictions

In the namespace `Lru.Exchange`, `m` counts slots and `k` counts timestamps. A law on `Fin n` assigns positive probabilities summing to one. `actual` uses `Lru.play` from an empty cache, with the specified rule for incomplete histories and records for evicted pages. `predicted` uses the top set among seen pages. `hits` and `forecast` are expected hit fractions at a positive horizon.

| Paper statement | Checked entry point |
| --- | --- |
| $H_K\ge R_K^2\ge R_J^2\ge H_1^2$ and $L_K\le 2 L_1-L_1^2/N$ | [hit_chain and ordinary_quadratic](../Lru/HitRate.lean) |
| $\inf\{H_K:R_K\ge r\}=r^2$ for each $K\ge 2$ and $0\le r<1$ | [exact_frontier and sharp_example](../Lru/Frontier.lean) |
| Finite upper bounds including $L_K+C\le 2\Phi(p,m)O_N$, restricted constants and the uniform lower bound | [full_history_entropy and full_history_lower](../Lru/Transfer.lean) |
| Stochastic ordering of conditional hit probabilities and comparison for every increasing set reward | [hit_tail, dominance and maximize](../Lru/Dominance.lean) |
| Initial fill, terminal reserve and quadratic correction for every $1\le J\le K$ | [quadratic and transfer](../Lru/Transfer.lean) |

1. [Rank.lean](../Lru/Rank.lean) proves Lemma 6.1 for the actual implementation. The potential counts top-set pages missing from the cache.
2. [Exchange.lean](../Lru/Exchange.lean) swaps two labels back to the first point in a backward scan where both have $K$ occurrences, or to the beginning. The swap is involutive and exchanges their ranks at every shorter history length. [Likelihood.lean](../Lru/Likelihood.lean) compares product probabilities and [WordLaw.lean](../Lru/WordLaw.lean) connects chronological words to `Price.avg`, which lists the newest page first.
3. [Improve.lean](../Lru/Improve.lean) constructs a word-dependent involution. Its partner exchanges the highest-ranked missing and extra labels. Each improvement removes one disagreement and preserves equivariance. [Dominance.lean](../Lru/Dominance.lean) sums gains over pairs to prove Lemma 6.2. `Predictor` requires a maximum-size set of seen pages and equivariance under these suffix exchanges. `Increasing` tests replacements within the catalogue. Applying this result to a threshold indicator concerns the conditional hit probability of a freely chosen set. Monotonicity of the demand hit rate in $K$ remains open.
4. [Shield.lean](../Lru/Shield.lean) proves exact occupancy and protection of the first $m-1$ labels. A top-set entry or a hit prediction followed by an actual miss restores agreement. [Potential.lean](../Lru/Potential.lean) uses the top set's probability as the reserve when the sets differ. [Charge.lean](../Lru/Charge.lean) charges the exact miss probability while filling, then one minus the squared top-set probability.
5. [Recency.lean](../Lru/Recency.lean) proves equality with the reuse-distance cost when $K=1$ and equal expected costs for uniform laws at all horizons. [Transfer.lean](../Lru/Transfer.lean) telescopes a tangent bound valid at every real parameter. The optimized parameter gives Lemma 6.3, with zero correction when the expected full duration is zero. [Square.lean](../Lru/Square.lean) uses the fact that expected occupancy plus expected full duration is at most the horizon.
6. [Dust.lean](../Lru/Dust.lean) bounds the probability of a repeated rare label and the initial losses on the frequent label. [Frontier.lean](../Lru/Frontier.lean) gives a finite example for any proposed improvement over the square, simultaneously for all $K\ge2$. The theorem `exact_frontier` identifies the greatest guaranteed lower bound over all capacities. The example uses one slot. It does not establish sharpness relative to ordinary LRU.

The separate argument for Lemma 5.2 uses [Posterior.lean](../Lru/Posterior.lean). `prefer`, `pair` and `set_score` check the posterior comparison given the visible counts and inclusions between the allowed labels at gaps. Deriving that likelihood from censored words and the restricted-information corollary remain paper arguments. The fixed-law comparison in Theorem 1.1 has no such assumptions. The fixed-capacity supremum in Proposition 6.5 and the arbitrary-tie example also remain paper proofs.

## Conditional misses and reconstruction

**Model.** [Defs.lean](../Lru/Defs.lean) defines chronological words, erase-in-place observations and the cut formulation of LRU-$K$ priority. If an evicted page has $K$ occurrences since some cut, every other resident must also have $K$ occurrences since that cut. This allows any resolution of infinite-age ties. [Existence.lean](../Lru/Existence.lean) proves `stamp_cut` and verifies `play`. The constructed `lru` satisfies the rule for every positive capacity and history length.

**Proposition 5.1.** Use $A=0,B=1,C=2$. The only words compatible with the observed eight requests are `CABBAACA` and `CBBBAACA`. The next-page probabilities, in that order of labels, are $(10,8,7)/25$. Both words leave LRU-2 with $AC$ and the policy retaining $B$ with $AB$.

- [Witness.lean](../Lru/Witness.lean) proves `inverse_spec` by induction and computes the complete inverse in `fiber`. It checks the six assignments of weights $(1,2,3)$, both histories and the positive normalizer in `posterior`. The factor 6 in the denominator accounts for the extra request. The equal prior weights and common length factors cancel. `pin_legal` proves that the competitor obeys demand paging on the three-page catalogue. `pin_visible` proves it uses only the observation.
- [Counterexample.lean](../Lru/Counterexample.lean) proves `strict_counterexample` for every two-slot LRU-2 rule. The miss probabilities are exactly $8/25$ and $7/25$. The conclusion concerns the next request conditional on one observation. It does not assert a reversal of unconditional average costs.
- [Amplification.lean](../Lru/Amplification.lean) proves the complete family of compatible three-page words without duplicates, the likelihood sum and both final sets. With one weight 1 and two weights $r>1$, the common normalization cancels in the ratio. `arbitrary_factor` proves that the same competitor can win by any prescribed factor. A warm prefix is allowed in the cache outcomes. Probabilities here sum over the suffix. All earlier requests are erased on this catalogue, so summing over unrestricted earlier requests gives a factor of one. This last probabilistic interpretation and almost-sure recurrence use ordinary probability arguments in the paper.
- For general $m,K\ge2$, `pointwise_run` in [Families.lean](../Lru/Families.lean) establishes the forced LRU outcome. [`amplified_scores`](../Lru/Amplification.lean) proves the unbounded ratio of the general scalar scores. The full identification of these scores with the permuted-law experiment and the competitor construction for larger catalogues remain paper arguments.

**Proposition 5.3.** [Reconstruction.lean](../Lru/Reconstruction.lean) proves `reconstruction_iff` for all positive $m,K$ and every rule. Reconstruction holds exactly when $K=1$ or $m\le2$. Labels are natural numbers. The negative examples use only $m+1$ labels. The paper interprets these examples on finite catalogues by relabeling.

- `last_difference` isolates a common suffix in two different histories with equal observations. `sync_two` proves the stronger fact that any suffix in which two different labels each occur at least $K$ times synchronizes two-slot caches, even with different prefixes and different rules.
- `mix_observe`, `mix_left` and `mix_right` prove indistinguishability and different final caches after every common prefix, uniformly for $m\ge3,K\ge2$. The proof uses no favorable tie decision. The smallest displayed instance ends with $BCD$ versus $ACD$.

## Memory lower bound in Theorem 1.2

[**empty_lower**](../Lru/Filling.lean) proves the finite inequality for an initially empty cache. Put $h=m-1$, $L=\binom nh$, $\lambda=b/a$, $\rho=(n-m)b$ and $w=n!b^m/(n-m)!$. For horizon $T=m+N+1$, the sum over the $L$ laws of expected excess misses above $T(n-m)b$ is at least

$$
Nw(a-b)\rho\lambda^2 b .
$$

The laws are normalized and assign $a>b>0$ to the $h$ hot pages and $b$ to the rest. The controller is a sequence of randomized transition kernels indexed by time, with one common initial law supported on empty configurations. Each transition admits the request, introduces no other page and uses all available capacity. At most $m\binom nm$ **full** configurations are allowed. The partial configuration space can have any finite size. In Lean, `excess` uses the equivalent difference between oracle hit mass $ha+b$ and resident hit mass.

1. [Paging.lean](../Lru/Paging.lean) derives kernel domination and `spreadStep`. Every set of fewer than $n-m+1$ configurations misses the outcomes of at least one entire request from each predecessor. Its complement has probability at least $b$ under each law.
2. [Barrier.lean](../Lru/Barrier.lean) proves saturation of the decoding partition at low error and the uniform unnormalized error floor $\lambda^2 b$. Removing a state from its winning class bounds the winning mass plus errors elsewhere.
3. [Decoder.lean](../Lru/Decoder.lean) uses every outside request. A wrong intersection estimate when the core is present forces a missing core at the next step. If a member is already missing, only its own request can restore it. Together these give $B_{t+1}\ge\rho e_t$.
4. [Lower.lean](../Lru/Lower.lean) proves `full_lower`. [Initial.lean](../Lru/Initial.lean) transfers it to any common component. [Filling.lean](../Lru/Filling.lean) derives that component from the actual empty-start transition law. It sums the common weight $b^m$ of **every** ordered prefix of distinct requests and accounts for partial configurations.

Division by $LT$ and passage to the limiting inferior in the paper give a strictly positive constant. The identification of the known-law optimum for general popularity vectors and the separate recurrent-class proof for clockless controllers are outside this formalization.

## Ordinary LRU entropy theorem

**Theorem 1.4, including sharp order.** The [finite proof](entropy.md) covers every positive finite distribution summing to one, every positive capacity and every horizon including zero. [Defs.lean](../Lru/Defs.lean) defines product expectations, the distinct reuse distance cost and legal offline paths. [Offline.lean](../Lru/Offline.lean) proves that a legal path attains the minimum on each realized word. Both caches start empty. This formalization uses the demand model in Section 1. The comment in Appendix B about an extension of the upper bound to paid prefetching is outside the model.

- [OrdinaryLRU.lean](../Lru/OrdinaryLRU.lean) unifies the results in `ordinary_entropy`, `uniform_comparison`, `entropy_coefficients` and `necessary_conditions`. These cover the piecewise factor, finite lower example, least coefficients and exclusions on a possible violation.
- [Constant.lean](../Lru/Constant.lean) proves `ordinary_best` by combining [the capacity bound](../Lru/Deterministic.lean), [ordinary_six](../Lru/Six.lean) and [ordinary_leading](../Lru/Leading.lean). The factor is $\min\{k,6(1+h),16+\tfrac72 h\ln 2\}$. These results take no moment, cost or stationarity hypotheses.
- [Credit.lean](../Lru/Credit.lean) accounts for compulsory misses. [Crowding.lean](../Lru/Crowding.lean) bounds the number of similarly probable pages. [Window.lean](../Lru/Window.lean) and [Ranges.lean](../Lru/Ranges.lean) prove the interval bounds for the coefficient 6. [Elastic.lean](../Lru/Elastic.lean) varies the block length for the smaller slope. Lean verifies the rational inequalities for the entire intervals in both tables of Appendix A.
- [Comparison.lean](../Lru/Comparison.lean) proves `Split.compare` for any partition into $k-1$ fast pages and a nonempty slow set. [Tight.lean](../Lru/Tight.lean) gives the stronger `Split.compare_tight` for $0\le h\le1$. [Grouped.lean](../Lru/Grouped.lean) applies the entropy bound to a page and two less probable pages together. [TwoThirds.lean](../Lru/TwoThirds.lean) proves `ordinary_cases` for $k\le2$ or $h\le2/3$.
- [Returns.lean](../Lru/Returns.lean) and [ReturnRate.lean](../Lru/ReturnRate.lean) account for marked misses and their probabilities on finite words. [TwoSlots.lean](../Lru/TwoSlots.lean) proves `two_collision` with factor $2-(\sum_i p_i^2)^2$ for capacity two. [Collision.lean](../Lru/Collision.lean) gives the comparison with entropy. These proofs concern ordinary LRU.
- [Constant.lean](../Lru/Constant.lean) proves `two_thirds_optimal` and `counterexample_region`. The least coefficient is 1 for $h\le2/3$. The unrestricted least coefficient exists in $[1,6]$. Its exact value is open.
- [Width.lean](../Lru/Width.lean) proves `ordinary_chain` with the actual maximum number of head probabilities in a factor-two band.
- [Phases.lean](../Lru/Phases.lean) constructs legal offline paths for the lower example. [Uniform.lean](../Lru/Uniform.lean) bounds expected costs by a phase potential. [Sharp.lean](../Lru/Sharp.lean) proves `uniform_entropy` and `ordinary_sharp` on $k+1$ equally likely pages for $k\ge 2$ and $N\ge(k+1)k^2$. The same example attains band width $k$ by `uniform_width`.
- Appendix B uses stationary random ranks. [Entropy.lean](../Lru/Entropy.lean) proves `Entropy.compare` from scalar hypotheses. The finite proof uses the block and scalar inequalities of that module with the estimates of Section 10 and Appendix A.

## Proofs with remaining analytic inputs

| Manuscript | What Lean checks | What remains in the paper |
| --- | --- | --- |
| Section 3, upper bound | [Learning.lean](../Lru/Learning.lean) counts the $m+1$ controls, recovers the spare by subtraction, identifies the spare when one resident is outside the eligible range and proves the drift and epoch bounds. `epoch_limit` derives convergence from the scalar recurrence. | Deriving all `Tests` hypotheses from the timed implementation, the translation to request time, the countable schedule and almost-sure convergence. |
| Theorem 1.3 and Section 7 | [History.lean](../Lru/History.lean) checks insertion, summation, the independent-draw envelope, the maximum bound given its moment estimate, global bounds on $z-1-\log z$ and the rate gap. | The Poisson representation, gamma moments, extreme-value and lower constructions, sharp asymptotics and their connection to the actual miss ratio. Section 8's reset analysis remains a paper proof. |
| Section 9 | [Numbers.lean](../Lru/Numbers.lean) checks the powers of exponent 102560 by kernel reduction and evaluates the potential at 32. [Accounting.lean](../Lru/Accounting.lean) proves the round bounds, potential changes and telescoping estimates. `from_accounting` and `limiting_ratio` give the numerical comparisons from the stated inputs. | The stochastic one-step and residence-time estimates, coupling to a two-sided process and rank quadrature. Lean takes the rank lower bound $14.928$ as a hypothesis. |

## Independent numerical checks

Run `make check` with Python 3.10 or later. The [recorded output](../scripts/results.txt) reports the finite ranges and numerical bounds.

| Check | Method |
| --- | --- |
| [Learner](../scripts/learner.py) | Enumerate test logic, decoding and admission, including the expanding schedule. |
| [Conditional example](../scripts/verify.py) and [independent calculation](../scripts/independent.py) | Enumerate compatible words and assignments, evaluate the posterior and test cache outcomes under common prefixes. |
| [Transfer](../scripts/transfer.py) | Compare chronological and backward scans, evaluate hit thresholds under rational laws and test the quadratic inequality with its terminal reserve. |
| [Returns](../scripts/returns.py) | Compare chronological LRU against an offline dynamic program over resident sets and check the split inequalities where applicable. |
| [Rank](../scripts/rank.py) and [independent intervals](../scripts/independent.py) | Bound the expected number of protected cold pages from below by more than $14.92813$ and $14.93126$ respectively. The independent calculation uses Taylor sums, directed decimal rounding and binomial recurrences. The proof in [Numbers](../Lru/Numbers.lean) takes $14.928$ as input. |
| [Appendix tables](../scripts/tables.py) and [reported measurements](../scripts/paper.py) | Read the [TeX source](paper/main.tex), bound exponential terms by exact rationals and check reported percentages and simulation counts against the CSVs. |

## Replays and paper build

| Command | Inputs and output |
| --- | --- |
| `make reproduce` | A C++17 compiler builds the [simulator](../experiments/simulate.cpp). The target compares seeded output with [simulation.csv](../experiments/simulation.csv). |
| `make production-test` | Run policy invariants and differential tests. Validate the archived trace summaries and memory accounting locally. |
| `make production` | Download compressed traces, check their hashes and repeat the [production replay](../experiments/production/README.md). This requires network access and bzip2. |
| `make paper` | Tectonic compiles [the manuscript](paper/main.tex) to `build/paper/main.pdf`. The [reading copy](paper/main.pdf) lives beside the source. |

[Continuous integration](../.github/workflows/lean.yml) runs the proof checks, arithmetic checks, local trace tests and a PDF build. The [manual Palomar preflight](../.github/workflows/palomar_preflight.yml) operates on a commit available to GitHub.

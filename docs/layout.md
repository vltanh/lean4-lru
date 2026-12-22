# Repository layout

Import [Lru](../Lru.lean) for the proof library. For a statement and its hypotheses, start with [the results guide](results.md) and follow the corresponding declaration in [Solution](../Palomar/Solution.lean).

## Library

| Argument | Lean modules |
| --- | --- |
| Model, cuts and implementation | [Defs](../Lru/Defs.lean), [Policy](../Lru/Policy.lean), [Existence](../Lru/Existence.lean) |
| Visible histories and conditional misses | [Witness](../Lru/Witness.lean), [Posterior](../Lru/Posterior.lean), [Counterexample](../Lru/Counterexample.lean), [Amplification](../Lru/Amplification.lean), [Families](../Lru/Families.lean), [Reconstruction](../Lru/Reconstruction.lean) |
| Learning and the finite lower bound | [Learning](../Lru/Learning.lean), [Paging](../Lru/Paging.lean), [Barrier](../Lru/Barrier.lean), [Decoder](../Lru/Decoder.lean), [Lower](../Lru/Lower.lean), [Initial](../Lru/Initial.lean), [Filling](../Lru/Filling.lean) |
| Ranking and stochastic order | [Rank](../Lru/Rank.lean), [Exchange](../Lru/Exchange.lean), [Likelihood](../Lru/Likelihood.lean), [WordLaw](../Lru/WordLaw.lean), [Improve](../Lru/Improve.lean), [Dominance](../Lru/Dominance.lean) |
| The square bound and its sharpness | [Shield](../Lru/Shield.lean), [Potential](../Lru/Potential.lean), [Charge](../Lru/Charge.lean), [Recency](../Lru/Recency.lean), [Transfer](../Lru/Transfer.lean), [Square](../Lru/Square.lean), [HitRate](../Lru/HitRate.lean), [Dust](../Lru/Dust.lean), [Frontier](../Lru/Frontier.lean) |
| Product expectations and legal offline runs | [Stream](../Lru/Stream.lean), [Offline](../Lru/Offline.lean), [Block](../Lru/Block.lean), [Deterministic](../Lru/Deterministic.lean), [Credit](../Lru/Credit.lean), [Horizon](../Lru/Horizon.lean) |
| Slow requests and the split tests | [Slow](../Lru/Slow.lean), [Projected](../Lru/Projected.lean), [Races](../Lru/Races.lean), [Wait](../Lru/Wait.lean), [Comparison](../Lru/Comparison.lean), [Tight](../Lru/Tight.lean), [Sparse](../Lru/Sparse.lean), [Grouped](../Lru/Grouped.lean), [TwoThirds](../Lru/TwoThirds.lean) |
| Return patterns with two slots | [Returns](../Lru/Returns.lean), [ReturnRate](../Lru/ReturnRate.lean), [TwoSlots](../Lru/TwoSlots.lean), [Collision](../Lru/Collision.lean) |
| Pricing individual tail pages | [Gate](../Lru/Gate.lean), [Smooth](../Lru/Smooth.lean), [Flux](../Lru/Flux.lean), [Envelope](../Lru/Envelope.lean), [Boundary](../Lru/Boundary.lean), [Chord](../Lru/Chord.lean), [Insertion](../Lru/Insertion.lean), [InsertPrice](../Lru/InsertPrice.lean), [Price](../Lru/Price.lean) |
| Entropy estimates and interval bounds | [Entropy](../Lru/Entropy.lean), [Affine](../Lru/Affine.lean), [Crowding](../Lru/Crowding.lean), [Window](../Lru/Window.lean), [Ranges](../Lru/Ranges.lean), [Elastic](../Lru/Elastic.lean), [Six](../Lru/Six.lean), [Leading](../Lru/Leading.lean) |
| Ordinary LRU, coefficients and width | [Bands](../Lru/Bands.lean), [Location](../Lru/Location.lean), [Scales](../Lru/Scales.lean), [Crossing](../Lru/Crossing.lean), [Telescope](../Lru/Telescope.lean), [Direct](../Lru/Direct.lean), [Ordinary](../Lru/Ordinary.lean), [Constant](../Lru/Constant.lean), [OrdinaryLRU](../Lru/OrdinaryLRU.lean), [Width](../Lru/Width.lean) |
| Uniform lower example | [Phases](../Lru/Phases.lean), [Uniform](../Lru/Uniform.lean), [Sharp](../Lru/Sharp.lean) |
| History length and timeout estimates | [History](../Lru/History.lean), [Accounting](../Lru/Accounting.lean), [Numbers](../Lru/Numbers.lean) |

## Comparison and verification

| Path | Contents |
| --- | --- |
| [Palomar/Challenge.lean](../Palomar/Challenge.lean) | Definitions and theorem targets, independent of the proof library |
| [Palomar/Solution.lean](../Palomar/Solution.lean) | Proofs from the library in namespace `Paging` |
| [Palomar/comparator.json](../Palomar/comparator.json) | Module names, named theorems, allowed axioms and kernel settings |
| [Palomar/formalization.yaml](../Palomar/formalization.yaml) | Sources, proof scope and correspondence with the manuscript |
| [scripts/](../scripts/) | [Axiom audit](../scripts/Audit.lean), [statement checks](../scripts/check_sync.py), exact enumeration, quadrature and table checks |
| [Makefile](../Makefile) | Entry points for verification, simulations, replay and the manuscript build |
| [.github/workflows/](../.github/workflows/) | Build checks and manual preflight |

## Manuscript and experiments

| Path | Contents |
| --- | --- |
| [docs/figures/](figures/) | [Square guarantee and one-slot example](figures/square.svg) |
| [docs/paper/](paper/) | [Manuscript](paper/main.pdf) and [LaTeX source](paper/main.tex) |
| [docs/results.md](results.md) | Results by benchmark, including hypotheses supplied by paper proofs |
| [docs/prior-work.md](prior-work.md) | Literature and related formalizations |
| [docs/verification.md](verification.md) | Dependencies, kernel checks, arithmetic and reproduction commands |
| [docs/entropy.md](entropy.md) | Proof of the ordinary LRU bound, including the split criteria and constants |
| [docs/CREDITS.md](CREDITS.md) | Maintenance and review details |
| [experiments/](../experiments/) | [Synthetic workload](../experiments/simulate.cpp) and [recorded misses](../experiments/simulation.csv) |
| [experiments/production/](../experiments/production/) | Storage traces, policy code, checksums, budget model and replay results |

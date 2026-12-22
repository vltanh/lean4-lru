module

public meta import Lean.Elab.Command
public meta import Lru.Witness
import all Lru
import all Lru.Accounting
import all Lru.Affine
import all Lru.Amplification
import all Lru.Bands
import all Lru.Barrier
import all Lru.Block
import all Lru.Boundary
import all Lru.Charge
import all Lru.Chord
import all Lru.Collision
import all Lru.Comparison
import all Lru.Constant
import all Lru.Counterexample
import all Lru.Credit
import all Lru.Crossing
import all Lru.Crowding
import all Lru.Decoder
import all Lru.Defs
import all Lru.Deterministic
import all Lru.Direct
import all Lru.Dominance
import all Lru.Dust
import all Lru.Elastic
import all Lru.Entropy
import all Lru.Envelope
import all Lru.Exchange
import all Lru.Existence
import all Lru.Families
import all Lru.Filling
import all Lru.Flux
import all Lru.Frontier
import all Lru.Gate
import all Lru.Grouped
import all Lru.History
import all Lru.HitRate
import all Lru.Horizon
import all Lru.Improve
import all Lru.Initial
import all Lru.InsertPrice
import all Lru.Insertion
import all Lru.Leading
import all Lru.Learning
import all Lru.Likelihood
import all Lru.Location
import all Lru.Lower
import all Lru.Numbers
import all Lru.Offline
import all Lru.Ordinary
import all Lru.OrdinaryLRU
import all Lru.Paging
import all Lru.Phases
import all Lru.Policy
import all Lru.Posterior
import all Lru.Potential
import all Lru.Price
import all Lru.Projected
import all Lru.Races
import all Lru.Ranges
import all Lru.Rank
import all Lru.Recency
import all Lru.Reconstruction
import all Lru.ReturnRate
import all Lru.Returns
import all Lru.Scales
import all Lru.Sharp
import all Lru.Shield
import all Lru.Six
import all Lru.Slow
import all Lru.Smooth
import all Lru.Sparse
import all Lru.Square
import all Lru.Stream
import all Lru.Telescope
import all Lru.Tight
import all Lru.Transfer
import all Lru.TwoSlots
import all Lru.TwoThirds
import all Lru.Uniform
import all Lru.Wait
import all Lru.Width
import all Lru.Window
import all Lru.Witness
import all Lru.WordLaw
import all Palomar.Solution

/-! Check the transitive axioms of library and solution declarations, including
private proofs and generated helpers. Report the statements used in the guide. -/

open Lean Elab Command

elab "#auditPaging" : command => do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : Nat := 0
  for m in env.header.moduleNames, data in env.header.moduleData do
    if (`Lru).isPrefixOf m || m == `Palomar.Solution then
      for name in data.constNames do
        let axioms ← liftCoreM <| collectAxioms name
        let unexpected := axioms.filter (!allowed.contains ·)
        unless unexpected.isEmpty do
          throwError "Unexpected axioms in {name}: {unexpected}"
        checked := checked + 1
  if checked == 0 then throwError "Empty audit"
  logInfo m!"Checked {checked} declarations in Lru and Palomar.Solution."

#auditPaging

#print axioms Lru.reconstruction_iff
#print axioms Lru.Witness.strict_counterexample
#print axioms Lru.Witness.arbitrary_factor
#print axioms Lru.Barrier.full_lower
#print axioms Lru.Barrier.lower_from_component
#print axioms Lru.Barrier.empty_lower
#print axioms Lru.Learning.epoch_limit
#print axioms Lru.History.maximum
#print axioms Lru.Entropy.compare
#print axioms Lru.Numbers.from_accounting
#print axioms Lru.Numbers.timeout_ledger

#print axioms Lru.Price.ordinary_lru
#print axioms Lru.Price.ordinary_eight
#print axioms Lru.Price.ordinary_six
#print axioms Lru.Price.ordinary_leading
#print axioms Lru.Price.ordinary_best
#print axioms Lru.Price.elastic_block
#print axioms Lru.Price.entropy_band
#print axioms Lru.Price.det_bound
#print axioms Lru.Price.ordinary_affine
#print axioms Lru.Price.ordinary_sparse
#print axioms Lru.Price.two_collision
#print axioms Lru.Price.Two.entropy_collision
#print axioms Lru.Price.ordinary_two
#print axioms Lru.Price.Split.compare_tight
#print axioms Lru.Price.ordinary_cases
#print axioms Lru.Price.two_thirds_optimal
#print axioms Lru.Price.counterexample_region
#print axioms Lru.Price.Split.compare
#print axioms Lru.Price.sparse_optimal
#print axioms Lru.Price.optimal_valid
#print axioms Lru.Price.constant_bounds
#print axioms Lru.Price.by_bands
#print axioms Lru.Price.ordinary_chain
#print axioms Lru.Price.uniform_width
#print axioms Lru.Price.ordinary_sharp
#print axioms Lru.Price.uniform_entropy
#print axioms Lru.Price.ordinary_entropy
#print axioms Lru.Price.uniform_comparison
#print axioms Lru.Price.entropy_coefficients
#print axioms Lru.Price.necessary_conditions
#print axioms Lru.Rank.rank_comparison
#print axioms Lru.Rank.twice
#print axioms Lru.Posterior.set_score

#print axioms Lru.Exchange.invol
#print axioms Lru.Exchange.in_top
#print axioms Lru.Exchange.likelihood
#print axioms Lru.Exchange.maximize
#print axioms Lru.Exchange.dominance
#print axioms Lru.Exchange.hit_tail
#print axioms Lru.Exchange.monotone_predictions
#print axioms Lru.Exchange.ordinary_path
#print axioms Lru.Exchange.uniform_actual
#print axioms Lru.Exchange.charge_step
#print axioms Lru.Exchange.quadratic
#print axioms Lru.Exchange.transfer
#print axioms Lru.Exchange.full_history_entropy
#print axioms Lru.Exchange.full_history_lower
#print axioms Lru.Exchange.hit_square
#print axioms Lru.Exchange.ordinary_square
#print axioms Lru.Exchange.sharp_example
#print axioms Lru.Exchange.exact_frontier
#print axioms Lru.Exchange.hit_chain
#print axioms Lru.Exchange.ordinary_quadratic

#print Lru.Exchange.Predictor
#print Lru.Exchange.Increasing
#print Lru.Exchange.guarantees
#check @Lru.Exchange.invol
#check @Lru.Exchange.in_top
#check @Lru.Exchange.likelihood
#check @Lru.Exchange.maximize
#check @Lru.Exchange.dominance
#check @Lru.Exchange.hit_tail
#check @Lru.Exchange.monotone_predictions
#check @Lru.Exchange.ordinary_path
#check @Lru.Exchange.uniform_actual
#check @Lru.Exchange.charge_step
#check @Lru.Exchange.quadratic
#check @Lru.Exchange.transfer
#check @Lru.Exchange.full_history_entropy
#check @Lru.Exchange.full_history_lower
#check @Lru.Exchange.hit_square
#check @Lru.Exchange.ordinary_square
#check @Lru.Exchange.sharp_example
#check @Lru.Exchange.exact_frontier
#check @Lru.Exchange.hit_chain
#check @Lru.Exchange.ordinary_quadratic

#check @Lru.Rank.rank_comparison
#check @Lru.Rank.twice
#check @Lru.Posterior.set_score
#check @Lru.Price.ordinary_entropy
#print Lru.Price.entropyFactor
#print Lru.Price.generalFactor
#check @Lru.Price.uniform_comparison
#check Lru.Price.entropy_coefficients
#check @Lru.Price.necessary_conditions
#check @Lru.Price.ordinary_best
#check @Lru.Price.ordinary_six
#check @Lru.Price.ordinary_leading
#check @Lru.Price.ordinary_affine
#check @Lru.Price.ordinary_sparse
#check @Lru.Price.two_collision
#check @Lru.Price.Two.entropy_collision
#check @Lru.Price.ordinary_two
#check @Lru.Price.Split.compare_tight
#check @Lru.Price.ordinary_cases
#check @Lru.Price.two_thirds_optimal
#check @Lru.Price.counterexample_region
#check @Lru.Price.Split.compare
#check @Lru.Price.sparse_optimal
#check @Lru.Price.optimal_valid
#check @Lru.Price.constant_bounds
#check @Lru.Price.ordinary_chain
#check @Lru.Price.ordinary_sharp

#eval (List.range 3).filter fun x => decide (x ∈ Lru.play 2 2 Lru.Witness.left)
#eval (List.range 4).filter fun x => decide (x ∈ Lru.play 3 2 [0,1,1,2,2,2,3,0,3])
#eval (List.range 4).filter fun x => decide (x ∈ Lru.play 3 2 [0,1,1,3,2,2,3,0,3])

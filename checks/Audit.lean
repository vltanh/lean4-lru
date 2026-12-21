import Lru
import Lean

/-! Check the transitive axiom dependencies of all theorems in project
modules, including private declarations and generated auxiliaries. -/
open Lean in
run_cmd do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  -- Traverse shared dependencies just once, using the same kernel
  -- environment and traversal as Lean.collectAxioms.
  let mut graph : CollectAxioms.State := {}
  let mut count := 0
  let mut modules := 0
  for (name, data) in env.header.moduleNames.zip env.header.moduleData do
    if (`Lru).isPrefixOf name then
      modules := modules + 1
      for ci in data.constants do
        if ci.isTheorem then
          count := count + 1
          let (_, next) := ((CollectAxioms.collect ci.name).run env).run graph
          graph := next
          for a in graph.axioms do
            unless allowed.contains a do
              throwError "Unexpected axiom {a} in {ci.name}"
        -- The compiler creates internal implementation constants (e.g. _elambda).
        -- They are still rejected above if any proof depends on them.
        if !ci.name.isInternal then
          if let .axiomInfo _ := ci then
            throwError "Project axiom {ci.name}"
  if count == 0 then throwError "Empty audit"
  logInfo m!"Checked {count} theorem declarations including auxiliaries in {modules} project modules."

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

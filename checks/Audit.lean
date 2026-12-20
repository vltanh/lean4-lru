import Lru
import Lean

/-! Check the transitive axiom dependencies of all theorems in project
modules, including private declarations and generated auxiliaries. -/
open Lean in
run_cmd do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count := 0
  let mut modules := 0
  for (name, data) in env.header.moduleNames.zip env.header.moduleData do
    if (`Lru).isPrefixOf name then
      modules := modules + 1
      for ci in data.constants do
        if ci.isTheorem then
          count := count + 1
          for a in ← collectAxioms ci.name do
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
#print axioms Lru.Price.by_bands
#print axioms Lru.Price.ordinary_chain
#print axioms Lru.Price.uniform_width
#print axioms Lru.Price.ordinary_sharp
#print axioms Lru.Price.uniform_entropy
#check @Lru.Price.ordinary_lru
#check @Lru.Price.ordinary_chain
#check @Lru.Price.ordinary_sharp

#eval (List.range 3).filter fun x => decide (x ∈ Lru.play 2 2 Lru.Witness.left)
#eval (List.range 4).filter fun x => decide (x ∈ Lru.play 3 2 [0,1,1,2,2,2,3,0,3])
#eval (List.range 4).filter fun x => decide (x ∈ Lru.play 3 2 [0,1,1,3,2,2,3,0,3])

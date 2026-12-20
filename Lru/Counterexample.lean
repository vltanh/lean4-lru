import Lru.Amplification

namespace Lru.Witness
noncomputable section

def missWeight (n : ℕ → ℝ) (c : Cache) : ℝ :=
  (if 0 ∈ c then 0 else n 0) + (if 1 ∈ c then 0 else n 1) +
  (if 2 ∈ c then 0 else n 2)

/-- Both policies are functions of the censored history. For the
specified observation the exact conditional costs are 8/25 and 7/25. -/
theorem strict_counterexample (R : Rule 2 2) :
    Recoverable R ∧ (∀ u v, observe 2 u = observe 2 v → pin u = pin v) ∧
    (∃ w, Legal w ∧ observe 2 w = obs) ∧
    ∀ w, Legal w ∧ observe 2 w = obs →
      missWeight (fun i => (numerator i : ℝ)/denominator) (R.run w) = 8/25 ∧
      missWeight (fun i => (numerator i : ℝ)/denominator) (pin w) = 7/25 := by
  refine ⟨recover_two R (by decide),fun _ _ e => pin_visible (by decide) e,
    ⟨left,(fiber _).mpr (Or.inl rfl)⟩,?_⟩
  intro w hw
  obtain ⟨hl,hp⟩ := outcomes R [] w hw
  simp only [List.nil_append] at hl hp
  obtain ⟨pd,_,b,c,_⟩ := posterior
  have hb : (25:ℝ)*numerator 1 = 8*denominator := by exact_mod_cast b
  have hc : (25:ℝ)*numerator 2 = 7*denominator := by exact_mod_cast c
  have pos : (0:ℝ) < denominator := by exact_mod_cast pd
  simp [missWeight,hl,hp]
  constructor <;> field_simp <;> linarith

def joint (r : ℝ) (s x : ℕ) :=
  wt 1 r r x * total s 1 r r + wt r 1 r x * total s r 1 r +
    wt r r 1 x * total s r r 1

theorem nonempty_gap (n : ℕ) : ∃ v, v ∈ gaps n := by
  induction n with
  | zero => exact ⟨base, by simp [gaps]⟩
  | succ n ih =>
    obtain ⟨x,hx⟩ := ih
    exact ⟨0::x, by simp [gaps,hx]⟩

/-- A single fixed competitor beats LRU-2 by any prescribed conditional
factor. Denominators cancel since the observation and prior coincide.
The final-set comparison holds even after any warm prefix. -/
theorem arbitrary_factor (R : Rule 2 2) (M : ℝ) (h : 0 < M) :
    ∃ (r : ℝ) (s : ℕ), 1 < r ∧
    (∃ w, Legal w ∧ observe 2 w = some 2 :: tailObs s) ∧
    ∀ w, Legal w ∧ observe 2 w = some 2 :: tailObs s → ∀ p,
      0 < missWeight (joint r s) (pin (p ++ w)) ∧
      M * missWeight (joint r s) (pin (p ++ w)) <
        missWeight (joint r s) (R.run (p ++ w)) := by
  obtain ⟨r,s,hr,gap⟩ := unbounded_three M h
  obtain ⟨v,hv⟩ := nonempty_gap s
  refine ⟨r,s,hr,⟨2::v,(amplified_fiber s _).mpr (List.mem_map.mpr ⟨v,hv,rfl⟩)⟩,?_⟩
  intro w hw p
  obtain ⟨hl,hp⟩ := amplified_outcomes R s p w hw
  have rp : 0 < r := by linarith
  simp [missWeight,joint,hp,hl,wt]
  exact ⟨by simp only [likelihood_formula]; positivity,gap⟩
end
end Lru.Witness

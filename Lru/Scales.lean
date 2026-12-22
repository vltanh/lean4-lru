module

public import Lru.Block

@[expose] public section

namespace Lru.Price
noncomputable section
open Finset Real Filter Topology
variable {I : Type} [DecidableEq I] [Fintype I]

variable {p : I → ℝ} (hp : ∀ i, 0 < p i) {H : Finset I} {θ : ℝ}
omit [DecidableEq I] in
include hp in
theorem missing_bound (pt : 0 < θ) (hk : 0 < H.card) {u : ℝ} (pu : 0 < u)
    (low : ∀ i ∈ H, u ≤ p i*θ) :
    ∑ i ∈ H, y p θ i ≤ exp (nats p H.card) * (1+1/u) * exp (-u) := by
  let f (i : I) := p i*θ
  let c := exp (nats p H.card)
  have mass (s : Finset I) (sub : s ⊆ H) (x : ℝ) (px : 0 ≤ x) (le : ∀ i ∈ s, f i ≤ x) :
      ∑ i ∈ s, f i ≤ c*x := by
    have e := mass_bound hp s (card_le_card sub) (show 0 ≤ x/θ by positivity)
      (fun i hi => (le_div_iff₀ pt).mpr (le i hi))
    unfold f
    rw [← sum_mul]
    have q := mul_le_mul_of_nonneg_right e pt.le
    rwa [mul_assoc,div_mul_cancel₀ _ pt.ne'] at q
  obtain ⟨j,hj,ub⟩ := H.exists_max_image f (card_pos.mp hk)
  have hc : 0 < c := exp_pos _
  have w := decay_from f H hc.le pu.le low mass (low _ hj) ub
  have z := mul_le_mul_of_nonneg_right (mass H (Subset.refl _) _ (pu.le.trans (low _ hj)) ub)
    (exp_pos (-f j)).le
  apply le_of_mul_le_mul_left _ pu
  rw [mul_sum]
  apply (sum_le_sum (s:=H) (f:=fun i => u*y p θ i) (g:=fun i => f i*exp (-f i)) (fun i hi =>
    by rw [show y p θ i = exp (-f i) by simp [f,y]]
       exact mul_le_mul_of_nonneg_right (low i hi) (exp_pos _).le)).trans
  change _ ≤ u*(c*(1+1/u)*exp (-u))
  rw [show u*(c*(1+1/u)*exp (-u))=c*((u+1)*exp (-u)) by field_simp]
  linarith only [w,z,mul_pos hc (exp_pos (-f j))]

omit [DecidableEq I] in
include hp in
theorem binary_value {i j : I} (ne : i ≠ j) {k : ℕ} (hk : 2 ≤ k) :
    let r := p j/p i
    log (1+r) + (r/(1+r)) * log (1/r) ≤ nats p k := by
  classical
  intro r
  have pi := hp i
  have pj := hp j
  have pr : 0 < r := div_pos pj pi
  have ub := (div_le_iff₀ (log_pos (by norm_num : (1:ℝ)<2))).mp
    (entropy_le p (show ({i,j} : Finset I).card ≤ k by simpa [ne] using hk))
  change (∑ v ∈ ({i,j} : Finset I), (p v/∑ l ∈ ({i,j} : Finset I), p l)*
    (-log (p v/∑ l ∈ ({i,j} : Finset I), p l))) ≤ nats p k at ub
  simp only [sum_insert (show i ∉ ({j}:Finset I) by simp [ne]),sum_singleton] at ub
  have x : p i/(p i+p j)= 1/(1+r) := by unfold r;field_simp
  have z : p j/(p i+p j)= r/(1+r) := by unfold r;field_simp
  rw [x,z,log_div one_ne_zero (by positivity),log_div pr.ne' (by positivity),log_one] at ub
  apply le_trans _ ub
  rw [one_div,log_inv]
  exact le_of_eq (by field_simp;ring)

omit [DecidableEq I] in
include hp in
theorem binary_exact {i j : I} (ne : i ≠ j) {k : ℕ} (hk : 2 ≤ k) (le : p j ≤ p i) :
    let r := p j/p i
    r * (log 2 + log (1/r)/(1+r)) ≤ nats p k := by
  intro r
  have pr : 0 < r := div_pos (hp j) (hp i)
  have lr : r ≤ 1 := (div_le_one (hp i)).mpr le
  have b : r*log 2 ≤ log (1+r) := by
    rw [le_log_iff_exp_le (by positivity)]
    have a := exp_chord pr.le lr (log 2)
    rw [exp_log (by norm_num : (0:ℝ)<2)] at a
    linarith
  apply le_trans _ (binary_value hp ne hk)
  change _ ≤ log (1+r) + r/(1+r) * log (1/r)
  rw [mul_add]
  exact add_le_add b (le_of_eq (by ring))

omit [DecidableEq I] in
include hp in
theorem binary_entropy {i j : I} (ne : i ≠ j) {k : ℕ} (hk : 2 ≤ k) (le : p j ≤ p i) :
    let r := p j/p i
    r * (log 2 + log (1/r)/2) ≤ nats p k := by
  intro r
  have pr : 0 < r := div_pos (hp j) (hp i)
  have lr : r ≤ 1 := (div_le_one (hp i)).mpr le
  have m : 0 ≤ log (1/r) := log_nonneg ((one_le_div pr).mpr lr)
  apply le_trans _ (binary_exact hp ne hk le)
  exact mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (div_le_div_of_nonneg_left m (by positivity : 0 < 1+r) (by linarith))) pr.le
end
end Lru.Price

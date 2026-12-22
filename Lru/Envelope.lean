module

public import Lru.Width

@[expose] public section

namespace Lru.Price
noncomputable section
open Finset Real Filter Topology
variable {I : Type} [DecidableEq I] [Fintype I]

/-! A bound on cumulative mass obtained directly from Shannon entropy.
The cutoff can be shifted by any nonnegative amount. -/
def nats (p : I → ℝ) (k : ℕ) := subsetEntropy p k * log 2
omit [DecidableEq I] in
theorem nats_nn (p : I → ℝ) (k : ℕ) : 0 ≤ nats p k :=
  mul_nonneg (entropy_nn p k) (log_pos (by norm_num : (1:ℝ)<2)).le

variable {p : I → ℝ} {k : ℕ} (hp : ∀ i, 0 < p i)
omit [DecidableEq I] in
include hp in
theorem mass_bound (s : Finset I) (le : s.card ≤ k)
    {x : ℝ} (px : 0 ≤ x) (hi : ∀ i ∈ s, p i ≤ x) :
    ∑ i ∈ s, p i ≤ exp (nats p k)*x := by
  rcases s.eq_empty_or_nonempty with rfl|ne
  · rw [sum_empty]; positivity
  have pos := (hp ne.choose).trans_le (hi _ ne.choose_spec)
  let z := ∑ i ∈ s, p i
  let q (i : I) := p i / z
  have pz : 0 < z := sum_pos (fun i _ => hp _) ne
  have norm : ∑ i ∈ s, q i = 1 := by
    unfold q
    simp only [div_eq_mul_inv,← sum_mul]
    exact mul_inv_cancel₀ pz.ne'
  have e : log (z/x) ≤ ∑ i ∈ s, q i*(-log (q i)) := by
    calc
      _ = ∑ i ∈ s, q i * log (z/x) := by rw [← sum_mul,norm,one_mul]
      _ ≤ _ := by
        apply sum_le_sum
        intro i h
        apply mul_le_mul_of_nonneg_left _ (div_pos (hp i) pz).le
        rw [← log_inv]
        exact log_le_log (by positivity) (by
          unfold q;rw [inv_div];exact div_le_div_of_nonneg_left pz.le (hp i) (hi i h))
  have v := (div_le_iff₀ (log_pos (by norm_num : (1:ℝ)<2))).mp (entropy_le p le)
  have u : log (z/x) ≤ nats p k := e.trans v
  exact (div_le_iff₀ pos).mp ((log_le_iff_le_exp (by positivity)).mp u)

def excessTime (a x : ℝ) := max (x-a) 0

theorem exp_floor {x : ℝ} (px : 0 ≤ x) : (1+x/128)^128 ≤ exp x := by
  have w := pow_le_pow_left₀ (show 0 ≤ x/128+1 by positivity) (add_one_le_exp (x/128)) 128
  rwa [← exp_natCast_mul,show (↑(128:ℕ):ℝ)*(x/128) = x by norm_num;ring,add_comm (x/128)] at w
theorem log_two_ub : log 2 ≤ 7/10 :=
  (log_le_iff_le_exp (by norm_num : (0:ℝ)<2)).mpr ((show (2:ℝ)≤ (1+(7/10)/128)^128 by norm_num).trans
    (exp_floor (by norm_num : (0:ℝ)≤7/10)))

omit [DecidableEq I] [Fintype I] in
theorem decay_from (w : I → ℝ) (s : Finset I) {u c : ℝ} (pc : 0 ≤ c) (pu : 0 ≤ u)
    (low : ∀ i ∈ s, u ≤ w i)
    (mass : ∀ v ⊆ s, ∀ a : ℝ, 0 ≤ a → (∀ i ∈ v, w i ≤ a) → ∑ i ∈ v, w i ≤ c*a)
    {m : ℝ} (pm : u ≤ m) (ub : ∀ i ∈ s, w i ≤ m) :
    ∑ i ∈ s, w i * exp (-w i) ≤
      (∑ i ∈ s, w i)*exp (-m) + c*((u+1)*exp (-u)-(m+1)*exp (-m)) := by
  classical
  induction s using Finset.strongInductionOn generalizing m with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|ne
    · have h := mul_le_mul_of_nonneg_right (add_one_le_exp (m-u)) (exp_pos (-m)).le
      rw [← exp_add,show m-u+ -m= -u by ring] at h
      simp only [sum_empty,zero_mul,zero_add]
      apply mul_nonneg pc
      linarith [mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg pm)) pu]
    obtain ⟨j,hj,mx⟩ := s.exists_max_image w ne
    have g := ih _ (erase_ssubset hj) (fun i hi => low i (mem_erase.mp hi).2)
      (fun v sub => mass v (sub.trans (erase_subset _ _))) (low j hj)
      (fun i h => mx i (mem_erase.mp h).2)
    have a : ∑ i ∈ s, w i * exp (-w i) ≤
        (∑ i ∈ s, w i)*exp (-w j) + c*((u+1)*exp (-u)-(w j+1)*exp (-w j)) := by
      rw [← sum_erase_add _ _ hj,← sum_erase_add _ w hj]
      linarith only [g]
    have b := mass s (Subset.refl _) _ (pu.trans (low j hj)) mx
    have h := mul_le_mul_of_nonneg_right (add_one_le_exp (m-w j)) (exp_pos (-m)).le
    rw [← exp_add,show (m-w j)+ -m = -w j by ring] at h
    have z := mul_le_mul_of_nonneg_right b (sub_nonneg.mpr (exp_le_exp.mpr (neg_le_neg (ub j hj))))
    linarith only [a,z,mul_le_mul_of_nonneg_left h pc]

omit [DecidableEq I] in
include hp in
theorem charge_sum (H : Finset I) {t : ℝ} (pt : 0 < t) :
    let a := nats p H.card
    ∑ i ∈ H, (excessTime a (p i*t)) * exp (-(excessTime a (p i*t))) ≤ exp a := by
  classical
  intro a
  let y (i : I) := excessTime a (p i*t)
  have pos (i : I) : 0 ≤ y i := le_max_right _ _
  have mass (v : Finset I) (sub : v ⊆ H) (m : ℝ) (pm : 0 ≤ m) (ub : ∀ i ∈ v, y i ≤ m) :
      ∑ i ∈ v, y i ≤ exp a*m := by
    have pa : 0 ≤ a := nats_nn p _
    by_cases z : a+m=0
    · exact le_trans (sum_nonpos (fun i hi => (ub i hi).trans (by linarith))) (by positivity)
    have am : 0 < a+m := lt_of_le_of_ne (add_nonneg pa pm) (Ne.symm z)
    have l (i : I) (hi : i ∈ v) : p i*t ≤ a+m := by
      have h : p i*t-a ≤ y i := le_max_left _ _
      linarith [ub i hi]
    have b := mass_bound hp v (card_le_card sub) (show 0 ≤ (a+m)/t by positivity)
      (fun i hi => (le_div_iff₀ pt).mpr (l i hi))
    have e (i : I) (hi : i ∈ v) : y i*(a+m) ≤ p i*t*m := by
      unfold y excessTime
      rw [max_mul_of_nonneg _ _ am.le]
      exact max_le (by nlinarith [mul_le_mul_of_nonneg_left (l i hi) pa])
        (by rw [zero_mul];exact mul_nonneg (mul_pos (hp _) pt).le pm)
    have f := sum_le_sum e
    rw [← sum_mul,← sum_mul,← sum_mul] at f
    apply le_of_mul_le_mul_right _ am
    apply f.trans
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right b pt.le) pm
    rw [mul_assoc (exp _),div_mul_cancel₀ _ pt.ne'] at h
    unfold a at *
    linarith only [h]
  rcases H.eq_empty_or_nonempty with rfl|ne
  · rw [sum_empty];positivity
  obtain ⟨j,hj,ub⟩ := H.exists_max_image y ne
  have w := decay_from y H (exp_pos a).le (le_refl 0) (fun i _ => pos i) mass (pos j) ub
  rw [neg_zero,exp_zero] at w
  apply w.trans
  linarith only [mul_le_mul_of_nonneg_right (mass H (Subset.refl _) _ (pos j) ub)
    (exp_pos (-y j)).le, mul_pos (exp_pos a) (exp_pos (-y j))]

end
end Lru.Price

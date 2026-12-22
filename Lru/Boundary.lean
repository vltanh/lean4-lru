module

public import Lru.Flux

@[expose] public section

namespace Lru.Price
noncomputable section
open Finset Real Filter Topology
variable {I : Type} [DecidableEq I] [Fintype I]

theorem rising {x z : ℝ} {f : ℝ → ℝ} (le : x ≤ z)
    (ct : ContinuousOn f (Set.Icc x z))
    (der : ∀ t, x < t → t < z → ∃ v, HasDerivAt f v t ∧ 0 ≤ v) : f x ≤ f z := by
  have m := monotoneOn_of_deriv_nonneg (convex_Icc x z) ct
    (by rw [interior_Icc];exact fun t ht => (der t ht.1 ht.2).choose_spec.1.differentiableAt.differentiableWithinAt)
    (by rw [interior_Icc];intro t ht;obtain ⟨v,d,n⟩ := der t ht.1 ht.2; rw [d.deriv];exact n)
  exact m (Set.left_mem_Icc.mpr le) (Set.right_mem_Icc.mpr le) le

def toll (a x : ℝ) := excessTime a x * exp (-excessTime a x) / exp a

theorem penalty_price {a x : ℝ} (pa : 0 ≤ a) :
    penalty a x ≤ toll a x * (exp x-1) := by
  rcases le_or_gt x a with h|h
  · simp [penalty,toll,excessTime,max_eq_right (sub_nonpos.mpr h)]
  let w := excessTime a x
  have e : w = x-a := max_eq_left (by linarith)
  have pw : 0 ≤ w := le_max_right _ _
  have u : (1-exp (-w))*exp a ≤ exp (-w)*(exp x-1) := by
    rw [mul_sub,← exp_add,show -w+x=a by linarith]
    linarith only [mul_le_mul_of_nonneg_left (one_le_exp pa) (exp_pos (-w)).le]
  unfold penalty toll
  rw [div_mul_eq_mul_div,le_div_iff₀ (exp_pos _)]
  linarith only [mul_le_mul_of_nonneg_left u pw]

theorem shape (a x : ℝ) : x + slope a x ≤ a+73/50+penalty a x := by
  let w := excessTime a x
  have l : x-a ≤ w := le_max_left _ _
  have b : (100:ℝ)/23 ≤ exp (3/2) :=
    le_trans (by norm_num) (exp_floor (by norm_num : (0:ℝ) ≤ 3/2))
  have g := mul_le_mul_of_nonneg_left b (exp_pos (w-3/2)).le
  rw [← exp_add,sub_add_cancel] at g
  have h : 2*w-1 ≤ (23/50)*exp w := by linarith only [g,add_one_le_exp (w-3/2)]
  have m := mul_le_mul_of_nonneg_right h (exp_pos (-w)).le
  rw [mul_assoc,← exp_add,add_neg_cancel,exp_zero] at m
  unfold penalty slope
  unfold w at *
  linarith only [l,m]

theorem penalty_nn (a x : ℝ) : 0 ≤ penalty a x := by
  have u : 0 ≤ excessTime a x := le_max_right _ _
  exact mul_nonneg u (sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr u)))

variable {p : I → ℝ} (hp : ∀ i, 0 < p i) (u : Finset I) (k : ℕ) {t : ℝ}
def reserve (p : I → ℝ) (u : Finset I) (k : ℕ) (a t : ℝ) (i : I) :=
  penalty a (p i*t) * flow p u k t i
def drift (p : I → ℝ) (u : Finset I) (k : ℕ) (a t : ℝ) (i : I) :=
  slope a (p i*t)*p i*flow p u k t i + penalty a (p i*t)*changeRate p u k t i

theorem dReserve (a t : ℝ) (i : I) :
    HasDerivAt (fun t => reserve p u k a t i) (drift p u k a t i) t := by
  have d : HasDerivAt (fun t => p i*t) (p i) t := by simpa using (hasDerivAt_id' t).const_mul (p i)
  exact ((dPenalty a _).comp t d).mul (derive p t (diff (gate u k) i) univ ∅)

include hp in
theorem one_flux (pt : 0 < t) (i : I) {a : ℝ} (pa : 0 ≤ a) :
    t*(p i^2*flow p u k t i)+drift p u k a t i ≤
      (a+73/50)*(p i*flow p u k t i)+toll a (p i*t)*rate p u k t := by
  have pi := hp i
  have pf := flow_pos p hp u k pt.le i
  have z : 0 ≤ excessTime a (p i*t) := le_max_right _ _
  have m := shape a (p i*t)
  have h : penalty a (p i*t) * (changeRate p u k t i + p i*flow p u k t i)
      ≤ toll a (p i*t)*rate p u k t := by
    have nn : 0 ≤ toll a (p i*t) := by unfold toll; positivity
    rcases le_total (changeRate p u k t i + p i*flow p u k t i) 0 with low|high
    · exact (mul_nonpos_of_nonneg_of_nonpos (penalty_nn _ _) low).trans
        (mul_nonneg nn (rate_pos hp u k pt.le))
    apply (mul_le_mul_of_nonneg_right (penalty_price pa) high).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (flux hp u k pt i) nn
  unfold drift
  linarith only [h,mul_le_mul_of_nonneg_right m (mul_nonneg pi.le pf)]

def bank (p : I → ℝ) (H u : Finset I) (t : ℝ) :=
  (nats p H.card+123/50)*D p u H.card t - ∑ i ∈ H, reserve p u H.card (nats p H.card) t i
def speed (p : I → ℝ) (H u : Finset I) (t : ℝ) :=
  (nats p H.card+123/50)*rate p u H.card t - ∑ i ∈ H, drift p u H.card (nats p H.card) t i

theorem dBank (H : Finset I) (t : ℝ) : HasDerivAt (bank p H u) (speed p H u t) t := by
  have d : HasDerivAt (D p u H.card) (rate p u H.card t) t := derive ..
  exact (d.const_mul _).sub (HasDerivAt.fun_sum (fun i _ => dReserve u H.card _ t i))

include hp in
theorem speed_ge (H : Finset I) (pt : 0 < t) :
    t*G p H u H.card t ≤ speed p H u t := by
  let a := nats p H.card
  have h := sum_le_sum (s:=H) (fun i _ => one_flux hp u H.card pt i (nats_nn p H.card))
  rw [sum_add_distrib,← mul_sum,sum_add_distrib,← mul_sum,← sum_mul] at h
  have f : ∑ i ∈ H, p i*flow p u H.card t i ≤ rate p u H.card t := by
    rw [rate_eq]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ =>
      mul_nonneg (hp _).le (flow_pos p hp u _ pt.le _)
  have b : ∑ i ∈ H, toll a (p i*t) ≤ 1 := by
    unfold toll
    simp only [div_eq_mul_inv,← sum_mul]
    rw [← div_eq_mul_inv]
    rw [div_le_iff₀ (exp_pos _),one_mul]
    exact charge_sum hp H pt
  unfold G speed
  unfold a at b
  linarith only [h,mul_le_mul_of_nonneg_left f (by linarith [nats_nn p H.card] :
      0 ≤ nats p H.card+73/50),mul_le_mul_of_nonneg_right b (rate_pos hp u H.card pt.le)]

include hp in
theorem bank_le (H : Finset I) (pt : 0 ≤ t) :
    bank p H u t ≤ (nats p H.card+123/50)*D p u H.card t := by
  apply sub_le_self
  apply sum_nonneg
  intro i _
  exact mul_nonneg (penalty_nn _ _) (flow_pos p hp u H.card pt i)

theorem bank_zero (H : Finset I) (hk : 0 < H.card) : bank p H u 0 = 0 := by
  have h := nats_nn p H.card
  simp [bank,D,E,zeroB,gate,hk.ne',reserve,penalty,excessTime,h]

end
end Lru.Price

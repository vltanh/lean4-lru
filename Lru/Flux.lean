module

public import Lru.Envelope

@[expose] public section

namespace Lru.Price
noncomputable section
open Finset Real Filter Topology
variable {I : Type} [DecidableEq I] [Fintype I]

def rate (p : I → ℝ) (u : Finset I) (k : ℕ) (t : ℝ) :=
  E p t (gen p univ (gate u k))
def changeRate (p : I → ℝ) (u : Finset I) (k : ℕ) (t : ℝ) (i : I) :=
  E p t (gen p univ (diff (gate u k) i))

theorem rate_eq (p : I → ℝ) (u : Finset I) (k : ℕ) (t : ℝ) :
    rate p u k t = ∑ i, p i * flow p u k t i := by
  unfold rate E gen flow diff
  simp only [E,sumB,mulB]

variable {p : I → ℝ} (hp : ∀ i, 0 < p i) (u : Finset I) (k : ℕ) {t : ℝ}
include hp in
theorem rate_pos (ht : 0 ≤ t) : 0 ≤ rate p u k t := by
  rw [rate_eq]
  exact sum_nonneg fun i _ => mul_nonneg (hp _).le (flow_pos p hp u k ht _)

/- Switching one missing label on turns every upward transition into
the boundary into an upward transition across it. -/
include hp in
theorem flux (ht : 0 < t) (i : I) :
    (exp (p i*t)-1) * (changeRate p u k t i + p i * flow p u k t i) ≤ rate p u k t := by
  let f := gate u k
  let g := gen p univ f
  have ng (s : Finset I) : 0 ≤ g s := sum_nonneg fun j _ =>
    mul_nonneg (hp j).le (sub_nonneg.mpr (gate_mono u k (subset_insert j s)))
  have h (s : Finset I) :
      gen p univ (diff f i) s + p i * diff f i s ≤
      (if i ∈ s then 0 else g (insert i s)) := by
    have e : gen p univ (diff f i) s = g (insert i s) - g s := by
      unfold g gen diff
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro j _
      rw [insert_comm i j]
      ring
    rw [e]
    by_cases a : i ∈ s
    · simp [diff,insert_eq_of_mem a,a]
    rw [ite_eq_right a]
    have y : p i * diff f i s ≤ g s :=
      single_le_sum (f:=fun j => p j * diff f j s)
        (fun j _ => mul_nonneg (hp j).le (sub_nonneg.mpr (gate_mono u k (subset_insert j s))))
        (mem_univ _)
    linarith
  let v := univ.erase i
  have w := monoB p t (fun s => gen p univ (diff f i) s - (-p i)*diff f i s)
    (fun s => if i ∈ s then 0 else g (insert i s)) univ ∅ hp ht.le
    (fun s => by simpa using h s)
  rw [subB,mulB,neg_mul,sub_neg_eq_add] at w
  have m := mask p (fun s => g (insert i s)) t i
  rw [shift] at m
  have w' : changeRate p u k t i + p i * flow p u k t i ≤ y p t i * B p t v g {i} :=
    w.trans m.le
  have pt : 0 ≤ exp (p i*t)-1 := sub_nonneg.mpr (one_le_exp (by have := hp i; positivity))
  apply (mul_le_mul_of_nonneg_left w' pt).trans
  change _ ≤ E p t g
  rw [single _ _ _ i,← mul_assoc,sub_mul,one_mul]
  have e : exp (p i*t) * y p t i = 1 := by unfold y;rw [← exp_add];ring_nf;simp
  rw [e]
  have b : 0 ≤ B p t v g ∅ :=
    (constB p t v ∅ 0).symm.le.trans (monoB p t _ g v ∅ hp ht.le ng)
  exact le_add_of_nonneg_left (mul_nonneg (y01 p hp ht.le i).1.le b)

def penalty (a x : ℝ) := excessTime a x * (1-exp (-excessTime a x))
def slope (a x : ℝ) := 1-exp (-excessTime a x) + excessTime a x * exp (-excessTime a x)

theorem dPenalty (a x : ℝ) : HasDerivAt (penalty a) (slope a x) x := by
  rcases lt_trichotomy x a with l|rfl|g
  · rw [show slope a x = 0 by simp [slope,excessTime,max_eq_right (sub_nonpos.mpr l.le)]]
    apply (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds l] with u hu
    simp [penalty,excessTime,max_eq_right (show u-a ≤ 0 by linarith)]
  · rw [show slope x x=0 by simp [slope,excessTime],hasDerivAt_iff_tendsto_slope_zero]
    have l : Tendsto (fun h : ℝ => 1-exp (-max h 0)) (𝓝[≠] 0) (𝓝 0) := by
      have c : Continuous (fun h : ℝ => 1-exp (-max h 0)) := by fun_prop
      simpa using ((c.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=({0}ᶜ : Set ℝ))))
    apply l.congr'
    filter_upwards [self_mem_nhdsWithin] with u hu
    simp only [penalty,excessTime,add_sub_cancel_left,sub_self,max_self,zero_mul,sub_zero,smul_eq_mul]
    rcases le_or_gt u 0 with h|h
    · simp [max_eq_right h]
    rw [max_eq_left h.le]
    field_simp
  · have d := (hasDerivAt_id' x).sub_const a
    have r := d.mul (d.neg.exp.const_sub 1)
    rw [show slope a x = 1 * (1-exp (-(x-a))) + (x-a)* -(exp (-(x-a)) * -1) from by
      simp [slope,excessTime,max_eq_left (show 0 ≤ x-a by linarith)]]
    apply r.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds g] with u hu
    simp [penalty,excessTime,max_eq_left (show 0 ≤ u-a by linarith)]
end
end Lru.Price

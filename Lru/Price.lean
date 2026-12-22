module

public import Lru.Location

@[expose] public section

namespace Lru.Price
noncomputable section
open Finset Real Filter Topology
variable {I : Type} [DecidableEq I] [Fintype I]

theorem pade {x : ℝ} (px : 0 ≤ x) :
    x ≤ (1+x/2+x^2/12)*occ x := by
  have d2 (z : ℝ) (hz : 0 ≤ z) : 2 ≤ (2-2*z+z*z)*exp z := by
    have e := rising (f:=fun t => (2-2*t+t*t)*exp t) hz (by fun_prop) (by
      intro t _ _
      have a := hasDerivAt_id' t
      refine ⟨_,(((a.const_mul 2).const_sub 2).add (a.mul a)).mul a.exp,?_⟩
      simp only [Pi.add_apply, Pi.mul_apply]
      linarith only [mul_nonneg (sq_nonneg t) (exp_pos t).le])
    simpa using e
  have d1 (z : ℝ) (hz : 0 ≤ z) : 6+2*z ≤ (6-4*z+z*z)*exp z := by
    have e := rising (f:=fun t => (6-4*t+t*t)*exp t-2*t) hz (by fun_prop) (by
      intro t pt _
      have a := hasDerivAt_id' t
      refine ⟨_,((((a.const_mul 4).const_sub 6).add (a.mul a)).mul a.exp).sub (a.const_mul 2),?_⟩
      simp only [Pi.add_apply, Pi.mul_apply]
      linarith only [d2 t pt.le])
    simp only [mul_zero,sub_zero,add_zero,exp_zero,mul_one] at e
    linarith
  have e := rising (f:=fun t => (12-6*t+t*t)*exp t-(6*t+t*t)) px (by fun_prop) (by
    intro t pt _
    have a := hasDerivAt_id' t
    refine ⟨_,((((a.const_mul 6).const_sub 12).add (a.mul a)).mul a.exp).sub
      ((a.const_mul 6).add (a.mul a)),?_⟩
    simp only [Pi.add_apply, Pi.mul_apply]
    linarith only [d1 t pt.le])
  simp only [mul_zero,sub_zero,add_zero,exp_zero,mul_one] at e
  apply le_of_mul_le_mul_right _ (exp_pos x)
  rw [mul_assoc,occ_scale]
  linarith only [e]

theorem scalar_price {x h a : ℝ} (px : 0 < x) (ph : 0 ≤ h) (pa : 0 ≤ a) (ab : a ≤ 7/10*h)
    (xh : x ≤ 3/2*h) (xs : h ≤ 3/4 → x ≤ 7/5*h) :
    x + (a+123/50)*min x (capRate x) ≤ (7/2+4*h)*occ x := by
  have pos := (occ_pos px).le
  have c : 0 ≤ a+123/50 := by linarith
  have z := pade px.le
  by_cases small : h ≤ 3/4
  · have u : x ≤ (1+59/100*x)*occ x := z.trans (mul_le_mul_of_nonneg_right
      (by nlinarith [xs small]) pos)
    have w : (a+173/50)*(1+59/100*x) ≤ 7/2+4*h := by
      nlinarith [mul_le_mul_of_nonneg_right (show a ≤ 21/40 by linarith) px.le,xs small]
    linarith only [mul_le_mul_of_nonneg_right w pos,
      mul_le_mul_of_nonneg_left u (show 0 ≤ a+173/50 by linarith),
      mul_le_mul_of_nonneg_left (min_le_left x (capRate x)) c]
  have g := mul_le_mul_of_nonneg_left (min_le_right x (capRate x)) c
  by_cases med : h ≤ 3
  · have u : capRate x ≤ (3/2+x/12)*occ x := by
      unfold capRate
      rw [← le_sub_iff_add_le',div_le_iff₀ px]
      linarith only [z]
    have w : 1+x/2+x^2/12+(a+123/50)*(3/2+x/12) ≤ 7/2+4*h := by
      have xx := pow_le_pow_left₀ px.le xh 2
      have ax := mul_le_mul ab xh px.le (show 0 ≤ 7/10*h by positivity)
      linarith only [xx,ax,ab,xh,not_le.mp small,
        mul_nonneg (sub_nonneg.mpr med) (sub_nonneg.mpr (not_le.mp small).le)]
    linarith only [g,z,mul_le_mul_of_nonneg_left u c,mul_le_mul_of_nonneg_right w pos]
  have w : 1+x+(a+123/50)*2 ≤ 7/2+4*h := by linarith
  have u : x ≤ (1+x)*occ x := Lru.Entropy.exponential_price x
  linarith only [g,u,mul_le_mul_of_nonneg_left (cap_le px) c,mul_le_mul_of_nonneg_right w pos]

variable {p : I → ℝ} (hp : ∀ i, 0 < p i) (hn : ∑ i, p i = 1)
    {H : Finset I} {θ : ℝ} (hk : 2 ≤ H.card) (pt : 0 < θ)
    (bal : ∑ i ∈ H, y p θ i = F p H θ)
    (order : ∀ i ∈ H, ∀ j ∉ H, p j ≤ p i)
def bill (p : I → ℝ) (k : ℕ) (x : ℝ) := (nats p k+123/50)*min x (capRate x)
include hp hk pt bal order in
theorem total_price : (∑ j ∈ Hᶜ, (p j*θ + bill p H.card (p j*θ))) ≤
    (7/2+4*subsetEntropy p H.card)*F p H θ := by
  unfold F
  rw [mul_sum]
  apply sum_le_sum
  intro j hj
  have h := mem_compl.mp hj
  have e := locations hp hk pt bal h (fun i hi => order i hi j h)
  have u := entropy_nn p H.card
  have b := scalar_price (mul_pos (hp j) pt) u (nats_nn p H.card)
    (by unfold nats;rw [mul_comm]; exact mul_le_mul_of_nonneg_right log_two_ub u) e.1 e.2
  simpa [y,occ,bill] using b
end
end Lru.Price

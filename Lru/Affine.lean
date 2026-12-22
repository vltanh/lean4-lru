module

public import Lru.Direct

@[expose] public section

namespace Lru.Price
noncomputable section
open Finset Real Filter Topology
variable {I : Type} [DecidableEq I] [Fintype I]


/- A second bound for large entropy. The two terms in the price of a
tail insertion can be bounded together. -/
theorem joint {x c : ℝ} (px : 0 < x) (hc : 2 ≤ c) :
    x + c*min x (capRate x) ≤ (x+2*c)*occ x := by
  have u := rising (f:=fun t => exp t-t-t*t/2) px.le (by fun_prop) (by
    intro t _ _
    have g := hasDerivAt_id' t
    refine ⟨_,(g.exp.sub g).sub ((g.mul g).div_const 2),?_⟩
    linarith only [add_one_le_exp t])
  simp only [exp_zero,sub_zero,zero_mul,zero_div] at u
  apply le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (min_le_right _ _) (by linarith : 0 ≤ c)))
  apply le_of_mul_le_mul_right _ px
  unfold capRate
  rw [add_mul,mul_assoc c,add_mul,div_mul_cancel₀ _ px.ne']
  apply le_of_mul_le_mul_right _ (exp_pos x)
  have m := congrArg (fun z => z * (x*x+c*x+c)) (occ_scale x)
  linarith only [m,mul_le_mul_of_nonneg_left u (by linarith : 0 ≤ c),
    mul_le_mul_of_nonneg_right hc (mul_self_nonneg x)]

variable {p : I → ℝ} (hp : ∀ i, 0 < p i) (hn : ∑ i, p i = 1)
    {H : Finset I} {θ : ℝ}
include hp in
theorem log_location (hk : 0 < H.card) (pt : 0 < θ)
    (bal : ∑ i ∈ H, y p θ i = F p H θ)
    {j : I} (hj : j ∉ H) (le : ∀ i ∈ H, p j ≤ p i) :
    p j*θ ≤ nats p H.card + 27/25 := by
  let x := p j*θ
  let a := nats p H.card
  have pa : 0 ≤ a := nats_nn _ _
  have px : 0 < x := mul_pos (hp _) pt
  have f : occ x ≤ ∑ i ∈ H, y p θ i := by
    rw [bal];simpa [occ,x,y] using piece hp pt hj
  have g := f.trans (missing_bound hp pt hk px
    (fun i hi => mul_le_mul_of_nonneg_right (le i hi) pt.le))
  have e := mul_le_mul_of_nonneg_right g (exp_pos x).le
  rw [occ_scale,mul_assoc _ (exp _),← exp_add,neg_add_cancel,exp_zero,mul_one] at e
  by_contra! h
  have lx : 27/25 ≤ x := le_trans (le_add_of_nonneg_left pa) h.le
  have c : 2 + 1/(27/25) ≤ exp (27/25) :=
    le_trans (by norm_num) (exp_floor (by norm_num : (0:ℝ) ≤ 27/25))
  have lo := exp_lt_exp.mpr h
  rw [exp_add] at lo
  change exp a * _ < exp x at lo
  change exp x-1 ≤ exp a * _ at e
  linarith only [lo,e,one_le_exp pa,mul_le_mul_of_nonneg_left c (exp_pos a).le,
    mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by norm_num) lx) (exp_pos a).le]

include hp hn in
theorem ordinary_affine {k : ℕ} (hk : 0 < k) (n : ℕ) :
    avg p n (LRU k) ≤ (13+6*(subsetEntropy p k*log 2))*avg p n (OPT hk) := by
  change _ ≤ (13+6*nats p k)*_
  have nn := nats_nn p k
  by_cases room : Fintype.card I ≤ k
  · rw [show LRU k = distinct (I:=I) from funext (fit room)]
    exact (av_mono p n _ _ hp (compulsory hk)).trans
      (le_mul_of_one_le_left (off_nn hp hn hk n) (by linarith))
  obtain ⟨H,_,hc,old⟩ := top p univ k (by rw [card_univ];omega)
  subst k
  have order (i : I) (hi : i ∈ H) (j : I) (hj : j ∉ H) := old i hi j (mem_univ _) hj
  obtain ⟨θ,hθ,bal⟩ := balance hp hn H hk (by omega)
  have pt : 0 < θ := by linarith
  have r : totalBill p H θ ≤ (6+3*nats p H.card)*F p H θ := by
    unfold totalBill F
    rw [mul_sum]
    apply sum_le_sum
    intro j hj
    have h := mem_compl.mp hj
    have e := log_location hp hk pt bal h (fun i hi => order i hi j h)
    have px := mul_pos (hp j) pt
    apply (joint px (show 2 ≤ nats p H.card + 123/50 by linarith)).trans
    rw [show 1-y p θ j = occ (p j*θ) by simp [y,occ]]
    exact mul_le_mul_of_nonneg_right (by linarith) (occ_pos px).le
  have d := compare_total hp hn n hk pt bal order (by linarith : 0 ≤ 6+3*nats p H.card) r
  linarith only [d]
end
end Lru.Price

module

public import Lru.Ranges
public import Lru.Deterministic
public import Lru.Sparse

@[expose] public section

namespace Lru.Price
noncomputable section
open Finset Real Filter Topology
variable {I : Type} [DecidableEq I] [Fintype I]

variable {p : I → ℝ} (hp : ∀ i, 0 < p i) (hn : ∑ i, p i = 1)
    {H : Finset I} {θ : ℝ} {j : I}
include hp in
theorem large_price (hk : 4 ≤ H.card) (pt : 0 < θ)
    (bal : ∑ i ∈ H, y p θ i = F p H θ) (hj : j ∉ H) (order : ∀ i ∈ H, p j ≤ p i)
    (lo : 19/10 ≤ subsetEntropy p H.card) :
    unitBill (nats p H.card) (p j*θ) ≤ 3*(1+subsetEntropy p H.card)*occ (p j*θ) := by
  let x := p j*θ
  let a := nats p H.card
  let h := subsetEntropy p H.card
  have px : 0 < x := mul_pos (hp _) pt
  have pa : 0 ≤ a := nats_nn _ _
  have ph : 19/10 ≤ h := lo
  have ha : a ≤ 7/10*h := by
    unfold a nats;rw [mul_comm]; exact mul_le_mul_of_nonneg_right log_two_ub (entropy_nn _ _)
  have pk : 0 < H.card := by omega
  by_cases big : 10/3 ≤ h
  · have b : x ≤ a+27/25 := log_location hp pk pt bal hj order
    apply (joint px (show 2 ≤ a+123/50 by linarith)).trans
    change _ ≤ 3*(1+h)*occ x
    exact mul_le_mul_of_nonneg_right (by linarith only [ha,b,big]) (occ_pos px).le
  let X := 7/10*(1+h)
  have low : x ≤ X := by
    have f : occ x ≤ ∑ i ∈ H, y p θ i := by
      rw [bal];simpa [occ,x,y] using piece hp pt hj
    have g := f.trans (missing_bound hp pt pk px (fun i hi => mul_le_mul_of_nonneg_right (order i hi) pt.le))
    have e := mul_le_mul_of_nonneg_right g (exp_pos x).le
    rw [occ_scale,mul_assoc _ (exp _),← exp_add,neg_add_cancel,exp_zero,mul_one] at e
    change exp x-1 ≤ exp a*(1+1/x) at e
    by_contra! gt
    have r := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) (show 2 ≤ x by unfold X at gt;linarith only [ph,gt])
    have z : 2 ≤ exp (7/10*h) := (log_le_iff_le_exp (by norm_num : (0:ℝ)<2)).mp
      (by linarith only [ph,log_two_ub])
    have c : 2 ≤ exp (7/10) := (log_le_iff_le_exp (by norm_num : (0:ℝ)<2)).mp log_two_ub
    have l := exp_lt_exp.mpr gt
    rw [show X = 7/10*h+7/10 by unfold X;ring,exp_add] at l
    linarith only [z,l,e,mul_le_mul_of_nonneg_left r (exp_pos a).le,exp_le_exp.mpr ha,
      mul_le_mul_of_nonneg_left c (exp_pos (7/10*h)).le]
  change unitBill a x ≤ 3*(1+h)*occ x
  apply price_poly px low pa
  apply le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith : 0 ≤ a+123/50)))
  have v : 0 ≤ 3/2+X/12 := by linarith only [px,low]
  have w := mul_le_mul_of_nonneg_right ha v
  unfold poly X at *
  linarith only [w,ph,mul_nonneg (sub_nonneg.mpr ph) (sub_nonneg.mpr (not_le.mp big).le)]

include hp in
theorem all_prices (hk : 4 ≤ H.card) (pt : 0 < θ)
    (bal : ∑ i ∈ H, y p θ i = F p H θ) (hj : j ∉ H) (order : ∀ i ∈ H, p j ≤ p i)
    (lo : 1/2 ≤ subsetEntropy p H.card) :
    unitBill (nats p H.card) (p j*θ) ≤ 3*(1+subsetEntropy p H.card)*occ (p j*θ) := by
  by_cases a0 : subsetEntropy p H.card ≤ 61/100
  · exact test_price hp hk pt bal hj order range1 (by linarith) a0
  by_cases a1 : subsetEntropy p H.card ≤ 81/100
  · exact test_price hp hk pt bal hj order range2 (by linarith) a1
  by_cases a2 : subsetEntropy p H.card ≤ 96/100
  · exact test_price hp hk pt bal hj order range3 (by linarith) a2
  by_cases a3 : subsetEntropy p H.card ≤ 118/100
  · exact test_price hp hk pt bal hj order range4 (by linarith) a3
  by_cases a4 : subsetEntropy p H.card ≤ 145/100
  · exact test_price hp hk pt bal hj order range5 (by linarith) a4
  by_cases a5 : subsetEntropy p H.card ≤ 177/100
  · exact test_price hp hk pt bal hj order range6 (by linarith) a5
  by_cases a6 : subsetEntropy p H.card ≤ 190/100
  · exact test_price hp hk pt bal hj order range7 (by linarith) a6
  exact large_price hp hk pt bal hj order (by linarith)

include hp hn in
theorem ordinary_six {k : ℕ} (hk : 0 < k) (n : ℕ) :
    avg p n (LRU k) ≤ 6*(1+subsetEntropy p k)*avg p n (OPT hk) := by
  have nn := entropy_nn p k
  have on := off_nn hp hn hk n
  by_cases few : k ≤ 3
  · exact (det_bound hp hk n).trans
      (mul_le_mul_of_nonneg_right (by linarith [show (k:ℝ) ≤ 3 by exact_mod_cast few]) on)
  by_cases small : subsetEntropy p k ≤ 1/2
  · exact (ordinary_sparse hp hn hk n small).trans
      (mul_le_mul_of_nonneg_right (by linarith) on)
  by_cases room : Fintype.card I ≤ k
  · rw [show LRU k = distinct (I:=I) from funext (fit room)]
    exact (av_mono p n _ _ hp (compulsory hk)).trans
      (le_mul_of_one_le_left on (by linarith))
  obtain ⟨H,_,hc,old⟩ := top p univ k (by rw [card_univ];omega)
  subst k
  have order (i : I) (hi : i ∈ H) (j : I) (hj : j ∉ H) := old i hi j (mem_univ _) hj
  obtain ⟨θ,hθ,bal⟩ := balance hp hn H hk (by omega)
  have pt : 0 < θ := by linarith
  have r : totalBill p H θ ≤ (3*(1+subsetEntropy p H.card))*F p H θ := by
    unfold totalBill F
    rw [mul_sum]
    apply sum_le_sum
    intro j hj
    have h := mem_compl.mp hj
    simpa [occ,y,bill,unitBill] using
      all_prices hp (by omega : 4 ≤ H.card) pt bal h (fun i hi => order i hi j h) (not_le.mp small).le
  have d := compare_credit hp hn n hk pt bal order (by linarith : 3/2 ≤ 3*(1+subsetEntropy p H.card)) r
  linarith only [d]
end
end Lru.Price

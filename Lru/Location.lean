module

public import Lru.Scales

@[expose] public section

namespace Lru.Price
noncomputable section
open Finset Real Filter Topology
variable {I : Type} [DecidableEq I] [Fintype I]

theorem occ_order {x z : ℝ} (le : x ≤ z) : occ x ≤ occ z :=
  sub_le_sub_left (exp_le_exp.mpr (neg_le_neg le)) _
theorem occ_chord {r : ℝ} (pr : 0 ≤ r) (lr : r ≤ 1) (x : ℝ) : r*occ x ≤ occ (r*x) := by
  have h := exp_chord pr lr (-x)
  rw [mul_neg] at h
  unfold occ; linarith

variable {p : I → ℝ} (hp : ∀ i, 0 < p i) {H : Finset I} {θ : ℝ}
include hp in
theorem location (hk : 2 ≤ H.card) (pt : 0 < θ) (bal : ∑ i ∈ H, y p θ i = F p H θ)
    {j : I} (hj : j ∉ H) (le : ∀ i ∈ H, p j ≤ p i) {c b : ℝ}
    (cb : 7/5 ≤ c) (big : 1+b*(1+1/c) ≤ exp c)
    (bound : (subsetEntropy p H.card ≤ 1 → exp (nats p H.card) ≤ b) ∧
      (1 < subsetEntropy p H.card → 2 ≤ b)) :
    p j*θ ≤ c*subsetEntropy p H.card := by
  let h := subsetEntropy p H.card
  let a := nats p H.card
  let x := p j*θ
  have pc : 0 < c := by linarith
  have pl : 0 < log 2 := log_pos (by norm_num)
  have ha : a = h*log 2 := rfl
  have px : 0 < x := mul_pos (hp j) pt
  have nn : 0 ≤ h := entropy_nn _ _
  obtain ⟨i,hi,lo⟩ := H.exists_min_image p (card_pos.mp (by omega))
  let u := p i*θ
  let r := p j/p i
  have pi := hp i
  have pr : 0 < r := div_pos (hp j) pi
  have lr : r ≤ 1 := (div_le_one pi).mpr (le i hi)
  have ur : x = r*u := by unfold x r u;field_simp
  have hu : x ≤ u := mul_le_mul_of_nonneg_right (le i hi) pt.le
  have e : r*(log 2 + log (1/r)/2) ≤ a :=
    binary_entropy (i:=i) (j:=j) hp (fun h => hj (h ▸ hi)) hk (le i hi)
  have nz := log_nonneg ((one_le_div pr).mpr lr)
  have rh : r ≤ h := by
    apply le_of_mul_le_mul_right _ pl
    linarith only [ha,e,mul_nonneg pr.le nz]
  apply le_of_not_gt; intro z
  change c*h < x at z
  have uc : c < u := by
    apply lt_of_mul_lt_mul_left _ pr.le
    linarith [mul_le_mul_of_nonneg_left rh pc.le]
  have q : exp a * exp (-u) ≤ b * min h 1 * exp (-c) := by
    rcases le_or_gt h 1 with small|large
    · have bb : exp a ≤ b := bound.1 small
      have w : log (1/r) ≤ u-c := by
        apply le_of_mul_le_mul_right _ (show 0 < r * log 2 from mul_pos pr pl)
        have m := mul_le_mul_of_nonneg_right (show log 2 ≤ c/2 by linarith [log_two_ub])
          (mul_nonneg pr.le nz)
        unfold a nats at e
        change r * _ ≤ h * log 2 at e
        linarith only [m,mul_le_mul_of_nonneg_left e pc.le,
          mul_lt_mul_of_pos_right (show c*h < r*u by rwa [← ur]) pl]
      rw [one_div,log_inv] at w
      have v : exp (-u) ≤ r*exp (-c) := by
        conv_rhs => lhs;rw [← exp_log pr]
        rw [← exp_add]
        exact exp_le_exp.mpr (by linarith)
      rw [min_eq_left small,mul_assoc]
      exact mul_le_mul bb (v.trans (mul_le_mul_of_nonneg_right rh (exp_pos _).le))
        (exp_pos _).le ((exp_pos _).le.trans bb)
    · have bb : 2 ≤ b := bound.2 large
      rw [min_eq_right large.le,mul_one]
      apply le_trans _ (mul_le_mul_of_nonneg_right bb (exp_pos _).le)
      rw [← exp_add,show (2:ℝ)*exp (-c)=exp (log 2+ -c) by rw [exp_add,exp_log (by norm_num : (0:ℝ)<2)]]
      apply exp_le_exp.mpr
      linarith only [ha,z,hu,mul_nonneg (sub_nonneg.mpr large.le)
        (show 0 ≤ c-log 2 by linarith [log_two_ub])]
  have g : occ x ≤ ∑ v ∈ H, y p θ v := by
    rw [bal];simpa [occ,x,y] using piece hp pt hj
  have m := missing_bound hp pt (show 0 < H.card by omega) (pc.trans uc)
    (fun l hl => mul_le_mul_of_nonneg_right (lo l hl) pt.le)
  have y : 1+1/u ≤ 1+1/c := by
    linarith [one_div_le_one_div_of_le pc uc.le]
  have s : occ x ≤ min h 1 * occ c := by
    apply (g.trans m).trans
    change exp a * (1+1/u) * exp (-u) ≤ _
    rw [mul_right_comm]
    have pu := pc.trans uc
    apply (mul_le_mul q y (by positivity) ((by positivity : 0 ≤ exp a*exp (-u)).trans q)).trans
    have l := mul_le_mul_of_nonneg_right big (exp_pos (-c)).le
    rw [← exp_add,add_neg_cancel,exp_zero] at l
    unfold occ
    linarith only [mul_le_mul_of_nonneg_left l (le_min nn zero_le_one)]
  have d := s.trans (occ_chord (le_min nn zero_le_one) (min_le_right h 1) c)
  have hh : min h 1*c < x := by linarith [mul_le_mul_of_nonneg_right (min_le_left h 1) pc.le]
  exact (not_le.mpr (sub_lt_sub_left (exp_lt_exp.mpr (neg_lt_neg hh)) 1)) d

include hp in
theorem locations (hk : 2 ≤ H.card) (pt : 0 < θ) (bal : ∑ i ∈ H, y p θ i = F p H θ)
    {j : I} (hj : j ∉ H) (le : ∀ i ∈ H, p j ≤ p i) :
    p j*θ ≤ 3/2*subsetEntropy p H.card ∧
    (subsetEntropy p H.card ≤ 3/4 → p j*θ ≤ 7/5*subsetEntropy p H.card) := by
  have q (h : subsetEntropy p H.card ≤ 1) : exp (nats p H.card) ≤ 1+subsetEntropy p H.card := by
    have a := exp_chord (entropy_nn p H.card) h (log 2)
    rw [exp_log (by norm_num : (0:ℝ)<2)] at a
    unfold nats;linarith
  constructor
  · apply location hp hk pt bal hj le (b:=2) (by norm_num)
    · exact le_trans (by norm_num) (exp_floor (by norm_num : (0:ℝ) ≤ 3/2))
    exact ⟨fun h => by linarith [q h],fun _ => le_rfl⟩
  intro h
  apply location hp hk pt bal hj le (b:=7/4) (by norm_num)
  · exact le_trans (by norm_num) (exp_floor (by norm_num : (0:ℝ) ≤ 7/5))
  exact ⟨fun a => by linarith [q a],fun a => by linarith⟩
end
end Lru.Price

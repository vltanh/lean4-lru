module

public import Lru.Boundary

@[expose] public section

namespace Lru.Price
noncomputable section
open Finset Real Filter Topology
variable {I : Type} [DecidableEq I] [Fintype I]

def occ (x : ℝ) := 1-exp (-x)
theorem occ_nn {x : ℝ} (px : 0 ≤ x) : 0 ≤ occ x :=
  sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))
theorem occ_pos {x : ℝ} (px : 0 < x) : 0 < occ x :=
  sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
theorem occ_le (x : ℝ) : occ x ≤ x := by unfold occ;linarith [add_one_le_exp (-x)]
theorem occ_scale (x : ℝ) : occ x * exp x = exp x - 1 := by
  unfold occ;rw [sub_mul,one_mul,← exp_add,neg_add_cancel,exp_zero]

theorem exp_chord {r : ℝ} (pr : 0 ≤ r) (lr : r ≤ 1) (x : ℝ) :
    exp (r*x) ≤ (1-r)+r*exp x := by
  have f (a : ℝ) : (a-r*x+1)*exp (r*x) ≤ exp a := by
    have e := mul_le_mul_of_nonneg_right (add_one_le_exp (a-r*x)) (exp_pos (r*x)).le
    rwa [← exp_add,sub_add_cancel] at e
  have g := f 0
  rw [exp_zero] at g
  linarith only [mul_le_mul_of_nonneg_left g (sub_nonneg.mpr lr),
    mul_le_mul_of_nonneg_left (f x) pr]

theorem quad_chord {r x : ℝ} (pr : 0 ≤ r) (lr : r ≤ 1) (px : 0 ≤ x) :
    occ (r*x) ≤ r*x - r*r*(x-occ x) := by
  have h := rising (f:=fun z => r*z-r*r*(z-occ z)-occ (r*z)) px
    (by unfold occ;fun_prop) (by
      intro t _ _
      have g := hasDerivAt_id' t
      have u := g.const_mul r
      refine ⟨_, (u.sub ((g.sub (g.neg.exp.const_sub 1)).const_mul (r*r))).sub
        (u.neg.exp.const_sub 1),?_⟩
      have c := exp_chord pr lr (-t)
      rw [mul_neg] at c
      simp only [Pi.neg_apply]
      linarith only [mul_le_mul_of_nonneg_left c pr])
  have z : occ 0 = 0 := by simp [occ]
  simp only [mul_zero,z,sub_self] at h
  linarith

variable {q θ t : ℝ}
def slopeQ (q θ : ℝ) := (q*θ-occ (q*θ))/(θ*θ)
theorem slope_nn (q θ : ℝ) : 0 ≤ slopeQ q θ :=
  div_nonneg (sub_nonneg.mpr (occ_le _)) (mul_self_nonneg _)
theorem slope_eq (q : ℝ) (pt : 0 < θ) :
    q-slopeQ q θ * θ = occ (q*θ)/θ := by unfold slopeQ;field_simp;ring

theorem before_cut (pq : 0 < q) (pt : 0 < t) (le : t ≤ θ) :
    occ (q*t) ≤ (q-slopeQ q θ*t)*t := by
  have ht := pt.trans_le le
  have h := quad_chord (show 0 ≤ t/θ by positivity) ((div_le_one ht).mpr le) (mul_pos pq ht).le
  rw [show t/θ*(q*θ)=q*t by field_simp] at h
  apply h.trans_eq
  unfold slopeQ
  field_simp

theorem after_cut (pt : 0 < θ) (le : θ ≤ t) (q : ℝ) :
    occ (q*t) ≤ occ (q*θ)/θ*t := by
  have ht := pt.trans_le le
  have a := exp_chord (show 0 ≤ θ/t by positivity) ((div_le_one ht).mpr le) (-(q*t))
  rw [show θ/t * -(q*t) = -(q*θ) by field_simp] at a
  unfold occ
  rw [div_mul_eq_mul_div,le_div_iff₀ pt]
  field_simp at a
  linarith

variable {p : I → ℝ} {H u : Finset I} {j : I}
theorem early_prob (hp : ∀ i, 0 < p i) (ht : 0 < θ)
    (bal : ∑ i ∈ H, y p θ i = F p H θ) (sub : H ⊆ u) (hj : j ∉ u)
    (small : ∀ i ∈ u, p j ≤ p i) (pt : 0 ≤ t) (le : t ≤ θ) :
    D p u H.card t ≤ exp (p j*t)/(exp (p j*θ)-1) := by
  let x := p j*θ
  let w := F p H θ
  have pw : 0 < w := by
    apply (occ_pos (mul_pos (hp j) ht)).trans_le
    simpa [occ,y] using piece (H:=H) hp ht (fun h => hj (sub h))
  have cnt : (((u \ H).card:ℝ)+1)*occ x ≤ w := by
    have nj : j ∉ u \ H := fun h => hj (mem_sdiff.mp h).1
    have sub' : insert j (u \ H) ⊆ Hᶜ := by
      intro i hi
      rcases mem_insert.mp hi with rfl|h
      · exact mem_compl.mpr fun h => hj (sub h)
      exact mem_compl.mpr (mem_sdiff.mp h).2
    have a : ∑ _i ∈ insert j (u \ H), occ x ≤ w := by
      apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub'
        (f:=fun i => 1-y p θ i) (fun i _ _ => sub_nonneg.mpr (y01 p hp ht.le i).2))
      apply sum_le_sum
      intro i hi
      have pi : p j ≤ p i := by
        rcases mem_insert.mp hi with rfl|h
        · exact le_rfl
        exact small i (mem_sdiff.mp h).1
      apply sub_le_sub_left
      exact exp_le_exp.mpr (by unfold x;linarith [mul_le_mul_of_nonneg_right pi ht.le])
    rw [sum_const,nsmul_eq_mul,card_insert_of_notMem nj] at a
    push_cast at a
    exact a
  have m : exp (x-p j*t)*w ≤ ∑ i ∈ H, y p t i := by
    unfold w
    rw [← bal,mul_sum]
    apply sum_le_sum
    intro i hi
    unfold y x
    rw [← exp_add]
    exact exp_le_exp.mpr (by
      linarith [mul_le_mul_of_nonneg_right (small i (sub hi)) (sub_nonneg.mpr le)])
  have z := (mul_le_mul_of_nonneg_right m (D01 p hp u H.card pt).1).trans
    (crossing hp sub pt)
  have px : 0 < x := mul_pos (hp _) ht
  have a := (mul_le_mul_of_nonneg_right z (occ_nn px.le)).trans cnt
  rw [le_div_iff₀ (sub_pos.mpr (one_lt_exp_iff.mpr px))]
  apply le_of_mul_le_mul_right _ pw
  have e := mul_le_mul_of_nonneg_left a (exp_pos (p j*t)).le
  rw [← mul_assoc,← mul_assoc,← mul_assoc,← exp_add,add_sub_cancel] at e
  change D _ _ _ _ * (exp x-1)*w ≤ _
  rw [← occ_scale x]
  linarith only [e]
end
end Lru.Price

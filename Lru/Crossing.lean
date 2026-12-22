module

public import Lru.Telescope

@[expose] public section

namespace Lru.Price
noncomputable section
open Finset Real Filter Topology
variable {I : Type} [DecidableEq I] [Fintype I]

def F (p : I → ℝ) (H : Finset I) (θ : ℝ) := ∑ i ∈ Hᶜ, (1-y p θ i)

variable {p : I → ℝ} {H u : Finset I} {θ : ℝ}
theorem crossing (hp : ∀ i, 0 < p i) (sub : H ⊆ u) {t : ℝ} (ht : 0 ≤ t) :
    (∑ i ∈ H, y p t i) * D p u H.card t ≤ ((u \ H).card:ℝ) + 1 := by
  let f := gate u (H.card-1)
  let g (i : I) (s : Finset I) := if i ∈ s then (0:ℝ) else f s
  have one (i : I) : y p t i * D p u H.card t ≤ E p t (g i) := by
    unfold g
    rw [mask]
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    have a (s : Finset I) : gate u H.card (insert i s) ≤ f s := by
      have e : insert i s ∩ u ⊆ insert i (s ∩ u) := by
        intro j hj
        simp at hj ⊢
        tauto
      have b := (card_le_card e).trans (card_insert_le i (s ∩ u))
      unfold f gate
      split_ifs <;> norm_num; omega
    have l := monoB p t (fun s => gate u H.card (insert i s)) f (univ.erase i) ∅ hp ht a
    rw [shift] at l
    have b := monoB p t (gate u H.card) f (univ.erase i) ∅ hp ht
      (fun s => (gate_mono u H.card (subset_insert i s)).trans (a s))
    have c := y01 p hp ht i
    unfold D
    rw [single _ _ _ i]
    change B p t _ _ {i} ≤ _ at l
    linarith [mul_le_mul_of_nonneg_left b c.1.le, mul_le_mul_of_nonneg_left l (sub_nonneg.mpr c.2)]
  have cost (s : Finset I) : ∑ i ∈ H, g i s ≤ ((u \ H).card:ℝ) + 1 := by
    by_cases h : H.card-1 ≤ (s ∩ u).card
    · have c : (H \ s).card ≤ (u \ H).card + 1 := by
        have inc : H \ s ⊆ u \ (s ∩ u) := by
          intro i hi
          obtain ⟨m,n⟩ := mem_sdiff.mp hi
          exact mem_sdiff.mpr ⟨sub m,fun x => n (mem_inter.mp x).1⟩
        apply (card_le_card inc).trans
        rw [card_sdiff_of_subset inter_subset_right,card_sdiff_of_subset sub]
        omega
      have e : H.filter (fun i => i ∉ s) = H \ s := by ext; simp
      simp only [g,f,gate,ite_eq_left h]
      have z (i : I) : (if i ∈ s then (0:ℝ) else 1) = if i ∉ s then 1 else 0 := by split_ifs <;> simp_all
      simp_rw [z]
      rw [← sum_filter,e,sum_const,nsmul_eq_mul,mul_one]
      exact_mod_cast c
    simp only [g,f,gate,ite_eq_right h,ite_self,sum_const_zero]
    positivity
  rw [sum_mul]
  apply le_trans (sum_le_sum (fun i _ => one i))
  unfold E
  rw [← sumB]
  exact (monoB p t _ _ _ _ hp ht cost).trans (constB ..).le

theorem piece (hp : ∀ i, 0 < p i) (ht : 0 < θ) {i : I} (hi : i ∉ H) :
    1-y p θ i ≤ F p H θ :=
  single_le_sum (f:=fun j => 1-y p θ j)
    (fun j _ => sub_nonneg.mpr (y01 p hp ht.le j).2) (mem_compl.mpr hi)

theorem priceD (hp : ∀ i, 0 < p i) (ht : 0 < θ)
    (bal : ∑ i ∈ H, y p θ i = F p H θ) (sub : H ⊆ u)
    {j : I} (hj : j ∉ u) (small : ∀ i ∈ u, p j ≤ p i)
    (big : 1 < p j*θ) :
    p j * D p u H.card (θ/2) ≤ 2/θ := by
  let d := D p u H.card (θ/2)
  let w := F p H θ
  have pw : 1/2 ≤ w := by
    apply le_trans _ (piece hp ht (fun h => hj (sub h)))
    unfold y
    rw [neg_mul, exp_neg,inv_eq_one_div]
    have r := add_one_le_exp (p j*θ)
    have t : 1/exp (p j*θ) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have cnt : ((u \ H).card:ℝ)+1 ≤ 2*w := by
    have nj : j ∉ u \ H := fun h => hj (mem_sdiff.mp h).1
    have a : ∑ i ∈ insert j (u \ H), (1/2:ℝ) ≤ w := by
      have sub' : insert j (u \ H) ⊆ Hᶜ := by
        intro i hi
        rcases mem_insert.mp hi with rfl|h
        · exact mem_compl.mpr fun h => hj (sub h)
        exact mem_compl.mpr (mem_sdiff.mp h).2
      apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub'
        (f:=fun i => 1-y p θ i) (fun i _ _ => sub_nonneg.mpr (y01 p hp ht.le i).2))
      apply sum_le_sum
      intro i hi
      have pi : p j ≤ p i := by
        rcases mem_insert.mp hi with rfl|h
        · exact le_rfl
        exact small i (mem_sdiff.mp h).1
      have r := mul_le_mul_of_nonneg_right pi ht.le
      unfold y
      rw [neg_mul,exp_neg,inv_eq_one_div]
      have t : 1/exp (p i*θ) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num)
        (by linarith [add_one_le_exp (p i*θ)])
      linarith
    rw [sum_const,nsmul_eq_mul,card_insert_of_notMem nj] at a
    push_cast at a
    linarith
  have m : (p j*θ)*w ≤ ∑ i ∈ H, y p (θ/2) i := by
    unfold w
    rw [← bal,mul_sum]
    apply sum_le_sum
    intro i hi
    have e : p j*θ ≤ exp (p i*θ/2) := by
      have a := mul_le_mul_of_nonneg_right (small i (sub hi)) ht.le
      have c := mul_le_mul_of_nonneg_right (show 2 ≤ exp 1 by linarith [add_one_le_exp 1])
        (exp_pos (p i*θ/2-1)).le
      rw [← exp_add,show 1+(p i*θ/2-1)=p i*θ/2 by ring] at c
      linarith [add_one_le_exp (p i*θ/2-1)]
    apply le_trans (mul_le_mul_of_nonneg_right e (exp_pos _).le)
    unfold y
    rw [← exp_add,show p i*θ/2 + -p i*θ = -p i*(θ/2) by ring]
  have z := (mul_le_mul_of_nonneg_right m (D01 p hp u H.card (by positivity)).1).trans
    (crossing hp sub (by positivity))
  rw [le_div_iff₀ ht]
  apply le_of_mul_le_mul_right _ (show 0 < w by linarith)
  linarith
end
end Lru.Price

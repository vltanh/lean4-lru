module

public import Lru.Crossing

@[expose] public section

namespace Lru.Price
noncomputable section
open Finset Real Filter Topology
variable {I : Type} [DecidableEq I] [Fintype I]

variable {p : I → ℝ} {H u : Finset I} {j : I} {θ b : ℝ}
def pay (p : I → ℝ) (H u : Finset I) (s : Finset I) :=
  ∑ i ∈ H, p i ^ 2 * (if i ∈ s then 0 else gate u H.card s)
def inc (p : I → ℝ) (H u : Finset I) (j : I) (s : Finset I) :=
  pay p H (insert j u) s - pay p H u s

omit [Fintype I] in
theorem inc_eq (sub : H ⊆ u) (hj : j ∉ u) (s : Finset I) :
    inc p H u j s = if j ∈ s then ∑ i ∈ H, p i ^ 2 * diff (gate u H.card) i s else 0 := by
  unfold inc pay
  rw [← sum_sub_distrib]
  split
  next h =>
    have e : s ∩ insert j u = insert j (s ∩ u) := by ext a; by_cases z : a = j <;> simp_all
    apply sum_congr rfl
    intro i hi
    rw [diff_spec u _ i s (sub hi)]
    by_cases r : i ∈ s
    · simp [r]
    simp only [gate,e,card_insert_of_notMem (show j ∉ s ∩ u by simp [hj]),r,
      not_false_eq_true,true_and,ite_false]
    split_ifs <;> first | omega | ring
  next h =>
    have e : s ∩ insert j u = s ∩ u := by
      ext x; by_cases z : x = j <;> simp_all
    exact sum_eq_zero fun i _ => by simp [gate,e]

theorem inc_smooth (p : I → ℝ) (sub : H ⊆ u) (hj : j ∉ u) (t : ℝ) :
    E p t (inc p H u j) = (1-y p t j) * G p H u H.card t := by
  have free (s : Finset I) :
      (∑ i ∈ H, p i ^ 2 * diff (gate u H.card) i (insert j s)) =
        ∑ i ∈ H, p i ^ 2 * diff (gate u H.card) i s := by
    apply sum_congr rfl
    intro i _
    simp only [diff,insert_comm i j,outside_gate u _ _ hj]
  rw [funext (inc_eq (p:=p) sub hj), independent _ _ _ _ free]
  unfold E G flow
  simp only [E,sumB,mulB]

theorem Vsub (p : I → ℝ) (f g : Pay I) (n : ℕ) (s : Finset I) :
    V p (fun a => f a - g a) n s = V p f n s - V p g n s := by
  unfold V
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro r hr; clear hr
  induction r generalizing s with
  | zero => rfl
  | succ r ih => simp only [walks,P,ih,mul_sub,sum_sub_distrib]

theorem one_price (hp : ∀ i, 0 < p i) (hn : ∑ i, p i = 1) (ht : 0 < θ)
    (bal : ∑ i ∈ H, y p θ i = F p H θ) (hb : 1 ≤ b) (group : Bands p H b)
    (sub : H ⊆ u) (hj : j ∉ u) (small : ∀ i ∈ u, p j ≤ p i) (n : ℕ) :
    θ * V p (inc p H u j) n ∅ ≤ 16*(L b+2)*(1-y p θ j) := by
  have pj := hp j
  have h := Lpos hb
  have cc : 0 < L b + 2 := by linarith
  have hf (s : Finset I) : 0 ≤ inc p H u j s := by
    rw [inc_eq sub hj]
    split
    · exact sum_nonneg fun i _ => mul_nonneg (sq_nonneg _)
        (sub_nonneg.mpr (gate_mono u H.card (subset_insert i s)))
    exact le_rfl
  have hz : inc p H u j univ = 0 := by simp [inc,pay]
  have nn (t : ℝ) (ht : 0 ≤ t) : 0 ≤ G p H u H.card t :=
    sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (flow_pos p hp u H.card ht _)
  have lo (t : ℝ) (h : 0 < t) : E p t (inc p H u j) ≤ p j*(t*G p H u H.card t) := by
    rw [inc_smooth _ sub hj,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (nn t h.le)
    unfold y
    linarith [add_one_le_exp (-p j*t)]
  have pt : 0 < θ/2 := by positivity
  let a := 1-y p θ j
  have na : 0 ≤ a := sub_nonneg.mpr (y01 p hp ht.le j).2
  have base : p j*θ ≤ (1+p j*θ)*a := by
    unfold a y; rw [neg_mul]; exact Lru.Entropy.exponential_price _
  by_cases big : 1 < p j*θ
  · have hi (t : ℝ) (h : θ/2 ≤ t) : E p t (inc p H u j) ≤ 2/θ*(t*G p H u H.card t) := by
      rw [inc_smooth _ sub hj,← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (nn t (pt.le.trans h))
      rw [div_mul_eq_mul_div,le_div_iff₀ ht]
      linarith [mul_pos ht (y01 p hp (pt.le.trans h) j).1]
    have r := integral_bound hp hn hb group hf hz n pt pj (show 0 < 2/θ by positivity) lo hi
    have cr := priceD hp ht bal sub hj small big
    apply (mul_le_mul_of_nonneg_left r ht.le).trans
    have t : θ*(p j * D p u H.card (θ/2)+2/θ) ≤ 8*a := by
      have t1 : 1/2 ≤ a := by
        by_contra! ha
        have hhh := base.trans_lt (mul_lt_mul_of_pos_left ha (show 0 < 1+p j*θ by linarith))
        linarith only [hhh,big]
      have t2 := (le_div_iff₀ ht).mp cr
      rw [mul_add,mul_div_cancel₀ _ ht.ne']
      linarith
    change _ ≤ _ * a
    linarith only [mul_le_mul_of_nonneg_left t cc.le]
  have r := integral_bound hp hn hb group hf hz n pt pj pj lo (fun t h => lo t (pt.trans_le h))
  apply (mul_le_mul_of_nonneg_left r ht.le).trans
  have t : θ*(p j*D p u H.card (θ/2)+p j) ≤ 8*a := by
    have x := mul_le_mul_of_nonneg_left (D01 p hp u H.card pt.le).2 pj.le
    have hhh := base.trans (mul_le_mul_of_nonneg_right (show 1+p j*θ ≤ 2 by linarith) na)
    apply le_trans (mul_le_mul_of_nonneg_left (add_le_add x (le_refl (p j))) ht.le)
    linarith only [hhh,na]
  change _ ≤ _ * a
  linarith only [mul_le_mul_of_nonneg_left t cc.le]

theorem heads (hp : ∀ i, 0 < p i) (hn : ∑ i, p i = 1) (ht : 0 < θ)
    (bal : ∑ i ∈ H, y p θ i = F p H θ) (hb : 1 ≤ b) (group : Bands p H b)
    (order : ∀ i ∈ H, ∀ j ∉ H, p j ≤ p i)
    (n : ℕ) (u : Finset I) (sub : H ⊆ u) :
    θ * V p (pay p H u) n ∅ ≤ 16*(L b+2)*∑ i ∈ u \ H, (1-y p θ i) := by
  induction u using Finset.strongInductionOn with
  | _ u ih =>
    rcases (u \ H).eq_empty_or_nonempty with he | ne
    · have e : u = H := Subset.antisymm (sdiff_eq_empty_iff_subset.mp he) sub
      have z (s : Finset I) : pay p H u s = 0 := by
        apply sum_eq_zero
        intro i hi
        by_cases h : i ∈ s
        · simp [h]
        have lt : (s ∩ u).card < H.card := by
          rw [e]
          exact card_lt_card ⟨inter_subset_right,fun b => h (mem_inter.mp (b hi)).1⟩
        simp [gate,not_le.mpr lt]
      have zz (r : ℕ) (s : Finset I) : walks p (pay p H u) r s = 0 := by
        induction r generalizing s with
        | zero => exact z s
        | succ r h => simp [walks,P,h]
      simp [V,zz,he]
    obtain ⟨j,hj,hmin⟩ := (u \ H).exists_min_image p ne
    obtain ⟨ju,jh⟩ := mem_sdiff.mp hj
    have sub' : H ⊆ u.erase j := fun i hi =>
      mem_erase.mpr ⟨fun h => jh (h ▸ hi),sub hi⟩
    have a := ih _ (erase_ssubset ju) sub'
    have sm (i : I) (hi : i ∈ u.erase j) : p j ≤ p i := by
      by_cases x : i ∈ H
      · exact order i x j jh
      exact hmin i (mem_sdiff.mpr ⟨(mem_erase.mp hi).2,x⟩)
    have c := one_price hp hn ht bal hb group sub' (notMem_erase j _) sm n
    unfold inc at c
    rw [Vsub,insert_erase ju] at c
    have ee : u.erase j \ H = (u \ H).erase j := by ext; simp; tauto
    rw [ee] at a
    rw [← sum_erase_add _ _ hj]
    linarith
end
end Lru.Price

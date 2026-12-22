module

public import Lru.Square

@[expose] public section

/-!
One frequent label and many individually rare labels. The estimates
are simultaneous for every K ≥ 2, even when K exceeds the horizon.
-/
namespace Lru.Exchange.Dust
noncomputable section
open Finset Rank Price
open scoped Classical
variable {n k : ℕ} {p : Fin n → ℝ} {a : Fin n} {δ : ℝ} {w : Word}

def clean (x : ℕ) (w : Word) := ∀ y : ℕ, y ≠ x → w.count y < 2
def bad (x : ℕ) (w : Word) : ℝ := if clean x w then 0 else 1
def credit (x : ℕ) (w : Word) : ℝ := min 2 (w.count x : ℝ)

theorem bound_step (x i : ℕ) (w : Word) :
    bad x (w ++ [i]) ≤ bad x w + (if i ∈ w.toFinset.erase x then 1 else 0) := by
  by_cases h : clean x w
  · by_cases e : i ∈ w.toFinset.erase x
    · simp [bad,h,e]; split <;> norm_num
    have next : clean x (w ++ [i]) := by
      intro y ne
      by_cases eq : i = y
      · subst i
        have o : y ∉ w := fun z => e (mem_erase.mpr ⟨ne,List.mem_toFinset.mpr z⟩)
        simp [List.count_eq_zero_of_not_mem o]
      simpa [eq] using h _ ne
    simp [bad,h,e,next]
  rw [bad,bad,ite_eq_right h]
  split_ifs <;> norm_num

theorem small (hd : 0 ≤ δ) (tail : ∀ i ≠ a, p i ≤ δ)
    (hw : w.toFinset ⊆ range n) : score p (w.toFinset.erase a.val) ≤ (w.length : ℝ) * δ := by
  apply le_trans (b := ∑ _i ∈ w.toFinset.erase a.val, δ)
  · apply sum_le_sum
    intro i hi
    obtain ⟨ne,seen⟩ := mem_erase.mp hi
    rw [extend,dite_eq_left (mem_range.mp (hw seen))]
    exact tail _ (fun e => ne (congrArg Fin.val e))
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
    ((card_le_card (erase_subset _ _)).trans (List.toFinset_card_le _))) hd

theorem mean_length (hn : ∑ i, p i = 1) (t : ℕ) :
    mean p t (fun w => (w.length : ℝ)) = t := by
  induction t with
  | zero => simp [mean,avg,chron]
  | succ t ih =>
    rw [mean_step]
    simp only [List.length_append,List.length_singleton,← sum_mul,hn,one_mul,
      Nat.cast_add,Nat.cast_one,mean_add,mean_const hn,ih]

theorem bad_bound (hp : ∀ i, 0 < p i) (hn : ∑ i, p i = 1) (hd : 0 ≤ δ)
    (tail : ∀ i ≠ a, p i ≤ δ) (t : ℕ) :
    mean p t (bad a.val) ≤ δ * t^2 := by
  induction t with
  | zero => simp [mean,avg,chron,bad,clean]
  | succ t ih =>
    rw [mean_step]
    apply le_trans (b := mean p t (fun w => bad a.val w + δ * (w.length:ℝ)))
    · apply mean_valid hp
      intro w hw
      have h := sum_le_sum (s:=univ) fun i _ =>
        mul_le_mul_of_nonneg_left (bound_step a.val i.val w) (hp i).le
      apply h.trans
      simp only [mul_add,sum_add_distrib,← sum_mul,hn,one_mul]
      apply add_le_add_right
      let c := w.toFinset.erase a.val
      have e (i : Fin n) : p i * (if i.val ∈ c then (1:ℝ) else 0) =
          if i.val ∈ c then extend p i.val else 0 := by split <;> simp
      change (∑ i, p i * (if i.val ∈ c then (1:ℝ) else 0)) ≤ _
      simp only [e]
      rw [Fin.sum_univ_eq_sum_range (fun i => if i ∈ c then extend p i else 0),sum_ite_mem,
          inter_eq_right.mpr ((erase_subset _ _).trans hw),mul_comm]
      exact small hd tail hw
    rw [mean_add,mean_mul,mean_length hn]
    push_cast
    nlinarith only [ih,hd,mul_nonneg hd (Nat.cast_nonneg (α:=ℝ) t)]

theorem chosen (hk : 2 ≤ k) {x : ℕ} (h : clean x w) (two : 2 ≤ w.count x) :
    x ∈ top 1 k w := by
  have sx := List.count_pos_iff.mp (show 0 < w.count x by omega)
  by_contra out
  have ne : (ahead k w x).Nonempty :=
    card_pos.mp (by by_contra! z; exact out (mem_top.mpr ⟨sx,by omega⟩))
  obtain ⟨y,hy⟩ := ne
  have lt := (mem_ahead.mp hy).2
  have d : y ≠ x := by rintro rfl; exact lt_irrefl _ lt
  have cy := h y d
  simp only [key,Prod.Lex.lt_iff,ofLex_toLex,stamp_zero w (show w.count y < k by omega)] at lt
  omega

theorem predict_step (hp : ∀ i, 0 < p i) (hn : ∑ i, p i = 1)
    (hk : 2 ≤ k) (a : Fin n) (w : Word) :
    1 - score p (top 1 k w) + credit a.val w ≤
      1 - p a + bad a.val w + ∑ i, p i * credit a.val (w ++ [i.val]) := by
  have pa : p a ≤ 1 := by
    rw [← hn]
    exact single_le_sum (f:=p) (fun i _ => (hp i).le) (mem_univ a)
  have lo := score_nn hp (top 1 k w)
  have bn : 0 ≤ bad a.val w := by unfold bad; split <;> norm_num
  by_cases two : 2 ≤ w.count a.val
  · have const (i : Fin n) : credit a.val (w ++ [i.val]) = credit a.val w := by
      have b : (2:ℝ) ≤ w.count a.val := by exact_mod_cast two
      simp only [credit,List.count_append,Nat.cast_add,min_eq_left b]
      exact min_eq_left (b.trans (le_add_of_nonneg_right (Nat.cast_nonneg _)))
    simp only [const,← sum_mul,hn,one_mul]
    by_cases h : clean a.val w
    · have z := single_le_sum (f:=extend p) (fun i _ => (extend_pos hp i).le) (chosen hk h two)
      rw [extend_val] at z
      unfold score at *
      linarith
    rw [bad,ite_eq_right h]; linarith
  have e (i : Fin n) : credit a.val (w ++ [i.val]) =
      credit a.val w + if i = a then 1 else 0 := by
    have b : (w.count a.val:ℝ) ≤ 1 := by exact_mod_cast (show w.count a.val ≤ 1 by omega)
    by_cases eq : i = a
    · subst i; simp [credit,min_eq_right (by linarith : (w.count a.val:ℝ) ≤ 2),
        min_eq_right (by linarith : (w.count a.val:ℝ)+1 ≤ 2)]
    simp [credit,eq,Fin.val_inj]
  simp only [e,mul_add,sum_add_distrib,← sum_mul,hn,one_mul,mul_ite,mul_one,mul_zero,
    sum_ite_eq',mem_univ,ite_true]
  linarith

theorem forecast_bound (hp : ∀ i, 0 < p i) (hn : ∑ i, p i = 1)
    (hd : 0 ≤ δ) (tail : ∀ i ≠ a, p i ≤ δ) (hk : 2 ≤ k) (t : ℕ) :
    predicted p 1 k t ≤ (1 - p a) * t + 2 + δ * t^3 := by
  have z : mean p t (credit a.val) ≤ 2 := by
    rw [← mean_const hn t 2]
    exact mean_mono hp t (fun w => min_le_left ..)
  suffices predicted p 1 k t ≤ (1-p a)*t + mean p t (credit a.val) + δ*t^3 by linarith
  clear z
  induction t with
  | zero => simp [predicted,mean,avg,chron,before,total,credit]
  | succ t ih =>
    have h := mean_mono hp t (predict_step hp hn hk a)
    rw [mean_add,mean_add,mean_add,mean_const hn,← mean_step p t (credit a.val)] at h
    rw [predicted_step hn]
    push_cast
    have pos := Nat.cast_nonneg (α:=ℝ) t
    linarith only [h,ih,bad_bound hp hn hd tail t,hd,mul_nonneg hd pos,
      mul_nonneg hd (sq_nonneg (t:ℝ))]

end
end Lru.Exchange.Dust

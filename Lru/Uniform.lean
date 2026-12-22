module

public import Lru.Phases

@[expose] public section

namespace Lru.Price
noncomputable section
open Finset Real Filter Topology
variable {I : Type} [DecidableEq I] [Fintype I]

variable {k : ℕ} (hk : 0 < k) (size : Fintype.card I = k+1)
theorem gap_full (i : I) (s : Finset I) (hi : i ∉ s) (le : k ≤ s.card)
    (w : List I) (hw : i ∈ w) : gap k i s w = 1 := by
  induction w generalizing s with
  | nil => simp at hw
  | cons x w ih =>
    by_cases h : x=i
    · simp [gap,h,hi,gate,le]
    rw [gap,ite_eq_right h]
    exact ih _ (by simp [hi,Ne.symm h]) (le.trans (card_le_card (subset_insert ..)))
      ((List.mem_cons.mp hw).resolve_left (Ne.symm h))

include size in
theorem omitted (w : List I) (s : Finset I) (hs : s.card ≤ k) :
    ∃ i, i ∉ s ∧ (i ∈ w → gap k i s w = 1) := by
  induction w generalizing s with
  | nil =>
    obtain ⟨i,_,h⟩ := exists_mem_notMem_of_card_lt_card
      (s:=s) (t:=univ) (by rw [card_univ,size];omega)
    exact ⟨i,h,by simp⟩
  | cons x w ih =>
    rcases hs.eq_or_lt with e|e
    · obtain ⟨i,_,h⟩ := exists_mem_notMem_of_card_lt_card
        (s:=s) (t:=univ) (by rw [card_univ,size];omega)
      exact ⟨i,h,gap_full _ _ h e.ge _⟩
    obtain ⟨i,hi,g⟩ := ih (insert x s) ((card_insert_le ..).trans e)
    rw [mem_insert,not_or] at hi
    refine ⟨i,hi.2,fun mem => ?_⟩
    rw [gap,ite_eq_right (Ne.symm hi.1)]
    exact g ((List.mem_cons.mp mem).resolve_left hi.1)

theorem gap_nn (i : I) (s : Finset I) (w : List I) : 0 ≤ gap k i s w := by
  induction w generalizing s with
  | nil => exact le_rfl
  | cons x w ih =>
    rw [gap]
    split
    · unfold gate; split_ifs <;> norm_num
    exact ih _

include size in
theorem one_absent (w : List I) :
    1 ≤ ∑ x, (LRU k (x::w) - LRU k w) := by
  obtain ⟨i,_,h⟩ := omitted size w ∅ (by simp)
  have e (x : I) : LRU k (x::w) - LRU k w =
      (if x ∈ w then (0:ℝ) else 1)+gap k x ∅ w := by
    unfold LRU distinct
    rw [again,List.toFinset_cons]
    by_cases hx : x ∈ w
    · rw [insert_eq_of_mem (List.mem_toFinset.mpr hx),ite_eq_left hx];ring
    rw [card_insert_of_notMem (by simpa using hx),ite_eq_right hx];push_cast;ring
  simp_rw [e]
  apply le_trans _ (single_le_sum (f:=fun x => (if x ∈ w then (0:ℝ) else 1)+gap k x ∅ w)
    (fun x _ => add_nonneg (by split <;> norm_num) (gap_nn ..)) (mem_univ i))
  split
  next hi => rw [h hi,zero_add]
  exact le_add_of_nonneg_right (gap_nn ..)

include hk size in
theorem one_debt (w : List I) : ∑ x, (debt k (x::w)-debt k w) ≤ 2 := by
  apply le_trans (sum_le_sum (s:=univ) (fun x _ => sub_le_iff_le_add'.mpr (debt_step hk w x)))
  let a : ℝ := 2/((k+1-(phase k w).card:ℕ):ℝ)
  have h (x : I) : (if x ∈ phase k w then (0:ℝ) else a) =
      if x ∈ (phase k w)ᶜ then a else 0 := by by_cases h : x ∈ phase k w <;> simp [h]
  change (∑ x, if x ∈ phase k w then (0:ℝ) else a) ≤ 2
  simp_rw [h]
  have e : univ.filter (fun x => x ∈ (phase k w)ᶜ) = (phase k w)ᶜ := by ext; simp
  rw [← sum_filter,e,sum_const,nsmul_eq_mul,card_compl,size]
  have pos : 0 < k+1-(phase k w).card := by have := phase_cap hk w; omega
  unfold a
  rw [mul_div_cancel₀ _ (by positivity)]

omit [DecidableEq I] [Fintype I] in
theorem upos (k : ℕ) (i : I) : 0 < uniform k i := by unfold uniform; positivity
omit [DecidableEq I] in
include size in
theorem unorm : ∑ i : I, uniform k i = 1 := by
  simp only [uniform,sum_const,card_univ,nsmul_eq_mul,size,Nat.cast_add,Nat.cast_one]
  rw [mul_div_cancel₀ _ (by positivity)]

omit [DecidableEq I] in
include size in
theorem uniform_step (n : ℕ) (f : List I → ℝ) :
    ((k:ℝ)+1)*(avg (uniform k) (n+1) f-avg (uniform k) n f) =
      avg (uniform k) n (fun w => ∑ x,(f (x::w)-f w)) := by
  have a (w : List I) : ∑ x, (f (x::w)-f w) =
      (∑ x,f (x::w))+(-((k:ℝ)+1))*f w := by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,size]
    push_cast;ring
  simp only [a,av_add,av_sum,av_mul]
  rw [avg,mul_sub,mul_sum,neg_mul,← sub_eq_add_neg]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [← mul_assoc,uniform,mul_div_cancel₀ _ (by positivity),one_mul]

include hk size in
theorem uniform_cost (n : ℕ) :
    (n:ℝ) ≤ ((k:ℝ)+1)*avg (uniform k) n (LRU (I:=I) k) ∧
    ((k:ℝ)+1)*avg (uniform k) n (debt (I:=I) k) ≤ 2*n := by
  induction n with
  | zero => simp [avg,LRU,distinct,again,debt,phase,turns,potential]
  | succ n ih =>
    have a := av_mono (uniform k) n _ _ (upos k) (one_absent size)
    have b := av_mono (uniform k) n _ _ (upos k) (one_debt hk size)
    rw [av_const _ _ (unorm size),← uniform_step size n (LRU k)] at a
    rw [av_const _ _ (unorm size),← uniform_step size n (debt k)] at b
    push_cast
    constructor <;> linarith

include hk size in
theorem uniform_offline (n : ℕ) :
    ((k:ℝ)+1)*(log k*avg (uniform k) n (OPT (I:=I) hk)) ≤
      ((k:ℝ)+1)*((k:ℝ)*log k)+2*n := by
  have pos : 0 ≤ log k := log_nonneg (by exact_mod_cast hk)
  have le (w : List I) : log k*OPT hk w ≤ (k:ℝ)*log k+debt k w := by
    unfold debt
    linarith [mul_le_mul_of_nonneg_left (phase_price hk size w) pos,pot_nn (phase_cap hk w)]
  have h := av_mono (uniform k) n _ _ (upos k) le
  rw [av_mul,av_add,av_const _ _ (unorm size)] at h
  apply (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (k:ℝ)+1)).trans
  rw [mul_add]
  exact add_le_add le_rfl (uniform_cost hk size n).2

end
end Lru.Price

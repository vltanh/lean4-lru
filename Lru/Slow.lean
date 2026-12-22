module

public import Lru.Projected

@[expose] public section

namespace Lru.Price
noncomputable section
open Finset Real Filter Topology
variable {I : Type} [DecidableEq I] [Fintype I]
namespace Split
variable (S : Finset I)

variable {k : ℕ} (size : (Sᶜ).card+1=k)
def extra : List I → ℝ
  | [] => 0
  | x::w => extra w + if x ∈ S then 0 else doubleHit S x w

include size in
theorem tiny_set {i x : I} (hi : i ∉ S) (hx : x ∈ S) {s : Finset I}
    (free : i ∉ s) (sub : s ⊆ insert x Sᶜ) :
    gate univ k s = 0 := by
  have d := card_le_card (insert_subset (mem_insert_of_mem (mem_compl.mpr hi)) sub)
  rw [card_insert_of_notMem free,card_insert_of_notMem (by simp [hx])] at d
  simp [gate,show ¬ k ≤ s.card by omega]

include size in
theorem one_left {i x : I} (hi : i ∉ S) (hx : x ∈ S) (w : List I)
    (s : Finset I) (sub : s ⊆ insert x Sᶜ) :
    gap k i s w ≤ found (S.erase x) i w := by
  unfold found
  induction w generalizing s with
  | nil => exact le_rfl
  | cons j w ih =>
    rw [gap,race]
    by_cases e : j=i
    · rw [ite_eq_left e,ite_eq_left e]
      split
      · exact le_rfl
      next f => rw [tiny_set S size hi hx f sub]
    rw [ite_eq_right e,ite_eq_right e]
    split
    · exact gap_le ..
    next h =>
      apply ih _ (insert_subset _ sub)
      by_cases a : j=x
      · simp [a]
      exact mem_insert_of_mem (mem_compl.mpr (fun b => h (mem_erase.mpr ⟨a,b⟩)))

include size in
theorem fast_gap {i : I} (hi : i ∉ S) (w : List I) (s : Finset I) (sub : s ⊆ Sᶜ) :
    gap k i s w ≤ doubleHit S i w := by
  unfold doubleHit
  induction w generalizing s with
  | nil => exact le_rfl
  | cons j w ih =>
    rw [gap,race]
    by_cases e : j=i
    · have lt : ¬ k ≤ s.card := by have := card_le_card sub;omega
      simp [e,gate,lt]
    rw [ite_eq_right e,ite_eq_right e]
    split
    next h => exact one_left S size hi h _ _ (insert_subset (mem_insert_self _ _) (sub.trans (subset_insert _ _)))
    next h => exact ih _ (insert_subset (mem_compl.mpr h) sub)

include size in
theorem slow_hit {i : I} (w : List I) (h : last S w=some i)
    (s : Finset I) (sub : s ⊆ Sᶜ) : i ∈ w ∧ gap k i s w = 0 := by
  induction w generalizing s with
  | nil => simp [last] at h
  | cons j w ih =>
    by_cases hj : j ∈ S
    · have e : j=i := by simpa [last,hj] using h
      have lt : ¬ k ≤ s.card := by have := card_le_card sub;omega
      simp [e,gap,gate,lt]
    have m := ih (by simpa [last,hj] using h) _ (insert_subset (mem_compl.mpr hj) sub)
    refine ⟨List.mem_cons_of_mem _ m.1,?_⟩
    by_cases e : j=i
    · have lt : ¬ k ≤ s.card := by have := card_le_card sub;omega
      simp [e,gap,gate,lt]
    rw [gap,ite_eq_right e];exact m.2

include size in
theorem upper (w : List I) : LRU k w ≤ base S w + extra S w := by
  induction w with
  | nil => simp [LRU,distinct,again,base,extra]
  | cons x w ih =>
    rw [base,extra,charge]
    by_cases h : x ∈ S
    · rw [ite_eq_left h,ite_eq_left h]
      split
      next a =>
        obtain ⟨b,c⟩ := slow_hit S size w a ∅ (empty_subset _)
        have e : LRU k (x::w) = LRU k w := by
          simp [LRU,distinct,again,c,insert_eq_of_mem (List.mem_toFinset.mpr b)]
        simpa [e] using ih
      linarith only [ih,next_le k x w]
    rw [ite_eq_right h,ite_eq_right h]
    have v : LRU k (x::w) = LRU k w + (if x ∈ w then 0 else 1) + gap k x ∅ w := by
      unfold LRU distinct
      rw [again,List.toFinset_cons]
      by_cases hx : x ∈ w
      · rw [insert_eq_of_mem (List.mem_toFinset.mpr hx),ite_eq_left hx];ring
      rw [card_insert_of_notMem (by simpa using hx),ite_eq_right hx];push_cast;ring
    linarith only [v,ih,fast_gap S size h w ∅ (empty_subset _)]

end Split
end
end Lru.Price

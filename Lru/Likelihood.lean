module

public import Lru.Exchange
public import Lru.OrdinaryLRU

@[expose] public section

/-!
Probability comparison for the suffix exchange. No prior on label
assignments is needed. The word probability is the product under a fixed law.
-/
namespace Lru.Exchange
noncomputable section
open Finset Equiv Rank
variable {k a b i : ℕ} {w : Word} {q : ℕ → ℝ}

def mass (q : ℕ → ℝ) (w : Word) : ℝ := (w.map q).prod

@[simp] theorem cons_mass (q : ℕ → ℝ) (i : ℕ) (w : Word) :
    mass q (i::w) = q i * mass q w := by simp [mass]

theorem mass_nn (hp : ∀ x, 0 < q x) (w : Word) : 0 ≤ mass q w := by
  induction w with
  | nil => simp [mass]
  | cons i w ih => rw [cons_mass]; exact mul_nonneg (hp i).le ih

theorem all_swapped (h : ¬(k ≤ w.count a ∧ k ≤ w.count b)) :
    exchange k a b w = w.map (swap a b) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    have hh : ¬(k ≤ w.count a ∧ k ≤ w.count b) := by
      simp only [List.count_cons] at h
      omega
    rw [exchange,switch,ite_eq_right hh,List.map_cons,ih hh]

theorem split_mass (ne : a ≠ b) (q : ℕ → ℝ) (w : Word) :
    mass q w = q a ^ w.count a * q b ^ w.count b *
      mass q (w.filter fun i => i != a && i != b) := by
  induction w with
  | nil => simp [mass]
  | cons i w ih =>
    rw [cons_mass,ih]
    by_cases e : i = a
    · subst i; simp [ne,pow_succ]; ring
    by_cases f : i = b
    · subst i; simp [ne.symm,pow_succ]; ring
    simp [e,f]
    ring

theorem weight_map (hp : ∀ x, 0 < q x) (pq : q b ≤ q a) (ne : a ≠ b)
    (cnt : w.count b ≤ w.count a) : mass q (w.map (swap a b)) ≤ mass q w := by
  have mid : mass (q ∘ swap a b) (w.filter fun i => i != a && i != b) =
      mass q (w.filter fun i => i != a && i != b) := by
    unfold mass
    congr 1
    apply List.map_congr_left
    intro i hi
    simp only [List.mem_filter, Bool.and_eq_true,bne_iff_ne] at hi
    simp [swap_apply_of_ne_of_ne hi.2.1 hi.2.2]
  rw [show mass q (w.map (swap a b)) = mass (q ∘ swap a b) w by simp [mass],
    split_mass ne (q ∘ swap a b),split_mass ne q w,mid]
  simp only [Function.comp_apply,swap_apply_left,swap_apply_right]
  apply mul_le_mul_of_nonneg_right _ (mass_nn hp _)
  have u := pow_le_pow_left₀ (hp b).le pq (w.count a - w.count b)
  conv_lhs => lhs; rw [← Nat.add_sub_of_le cnt,pow_add]
  conv_rhs => lhs; rw [← Nat.add_sub_of_le cnt,pow_add]
  convert mul_le_mul_of_nonneg_left u
    (mul_nonneg (pow_nonneg (hp a).le (w.count b)) (pow_nonneg (hp b).le (w.count b))) using 1 <;> ring

theorem ordered_count (hk : 0 < k) (lt : key k (i::w) b < key k (i::w) a)
    (h : ¬(k ≤ w.count a ∧ k ≤ w.count b)) : (i::w).count b ≤ (i::w).count a := by
  by_contra! rev
  have le := Prod.Lex.monotone_fst _ _ lt.le
  change stamp k b (i::w) ≤ stamp k a (i::w) at le
  by_cases bs : k ≤ (i::w).count b
  · have ac := (positive hk).mp (lt_of_lt_of_le ((positive hk).mpr bs) le)
    have bt : k ≤ w.count b := by
      have t : k < (i::w).count b := lt_of_le_of_lt ac rev
      rw [List.count_cons] at t
      split at t <;> omega
    have at' : w.count a < k := by omega
    rw [stamp,stamp,ite_eq_left bs,ite_eq_left ac,stamp_zero w at'] at le
    have := (positive hk).mpr bt
    omega
  simp only [key,Prod.Lex.lt_iff,ofLex_toLex,stamp_zero (i::w) (lt_of_not_ge bs),
    stamp_zero (i::w) (show (i::w).count a < k by omega)] at lt
  omega

/-- If the higher ranked page is at least as popular, its advantage in
the switched part of the history can only decrease the word probability. -/
theorem likelihood (hk : 0 < k) (hp : ∀ x, 0 < q x) (pq : q b ≤ q a)
    (lt : key k w b < key k w a) : mass q (exchange k a b w) ≤ mass q w := by
  have ne : a ≠ b := by rintro rfl; exact lt_irrefl _ lt
  induction w with
  | nil => exact le_rfl
  | cons i w ih =>
    by_cases h : k ≤ w.count a ∧ k ≤ w.count b
    · rw [exchange,switch,ite_eq_left h,cons_mass,cons_mass]
      apply mul_le_mul_of_nonneg_left _ (hp i).le
      apply ih
      have u := (positive hk).mpr h.1
      have v := (positive hk).mpr h.2
      have d : stamp k b w ≠ stamp k a w := fun e => ne (unique_stamp hk u e.symm)
      have le := Prod.Lex.monotone_fst _ _ lt.le
      change stamp k b (i::w) ≤ stamp k a (i::w) at le
      rw [stamp,stamp,ite_eq_left (show k ≤ (i::w).count b by rw [List.count_cons]; omega),
        ite_eq_left (show k ≤ (i::w).count a by rw [List.count_cons]; omega)] at le
      exact Prod.Lex.lt_iff.mpr (Or.inl (show stamp k b w < stamp k a w by omega))
    rw [exchange,switch,ite_eq_right h,all_swapped h,← List.map_cons]
    exact weight_map hp pq ne (ordered_count hk lt h)

end
end Lru.Exchange

import Lru.Barrier
import Mathlib.Data.Fintype.Powerset

/-! Derive the information barrier from demand admission, including
randomized control updates and an externally supplied clock. -/
namespace Lru.Barrier
noncomputable section
open Finset
variable {H S X : Type} [Fintype H] [Fintype S] [Fintype X]
variable [Nonempty H] [Nonempty S] [DecidableEq X]

structure Demand (S X : Type) [Fintype S] [DecidableEq X]
    (c : S → Finset X) where
  T : S → X → S → ℝ
  nn (s x z) : 0 ≤ T s x z
  normalized (s x) : ∑ z, T s x z = 1
  admission (s x z) : 0 < T s x z → x ∈ c z
  only (s x z) : 0 < T s x z → c z ⊆ insert x (c s)

variable {c : S → Finset X} {law : H → X → ℝ} {P Q : H → S → ℝ}
variable {m : ℕ} {a b : ℝ}

def kernel (D : Demand S X c) (law : H → X → ℝ) (i : H) (s z : S) :=
  ∑ x, law i x * D.T s x z

omit [Fintype H] [Nonempty H] [Nonempty S] in
theorem mkStep (D : Demand S X c) (pos : ∀ i s, 0 ≤ P i s)
    (lo : ∀ i x, b ≤ law i x) (hi : ∀ i x, law i x ≤ a) (pb : 0 < b) (pa : 0 < a)
    (norm : ∀ i, ∑ x, law i x = 1)
    (update : ∀ i z, Q i z = ∑ s, P i s * kernel D law i s z) :
    Step P Q (kernel D law) (b/a) where
  pos := pos
  nn := by
    intro i s z
    exact sum_nonneg fun x _ => mul_nonneg (pb.le.trans (lo i x)) (D.nn _ _ _)
  row := by
    intro i s
    unfold kernel
    rw [sum_comm]
    simp only [← mul_sum,D.normalized,mul_one,norm]
  flow := update
  common := by
    intro i j s z
    unfold kernel
    rw [mul_sum]
    apply sum_le_sum
    intro x _
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (D.nn ..)
    calc
      _ ≤ b/a * a := mul_le_mul_of_nonneg_left (hi _ _) (by positivity)
      _ = b := div_mul_cancel₀ b pa.ne'
      _ ≤ _ := lo _ _

omit [Nonempty S] [Nonempty H] [Fintype H] in
theorem kernel_lower (D : Demand S X c) (lo : ∀ i x, b ≤ law i x) (pb : 0 < b)
    (i : H) (s z : S) (x : X) : b * D.T s x z ≤ kernel D law i s z := by
  apply le_trans (mul_le_mul_of_nonneg_right (lo i x) (D.nn s x z))
  exact single_le_sum (f:=fun y => law i y * D.T s y z)
    (fun y _ => mul_nonneg (pb.le.trans (lo _ _)) (D.nn ..)) (mem_univ x)

open scoped Classical
/- Whatever the current configuration, fewer than d successor states
cannot receive positive flow from all of one hit and all outside labels.
One entire request distribution must miss the target set. -/
omit [Nonempty H] [Fintype H] [Nonempty S] in
theorem spreadStep (D : Demand S X c) (hm : 0 < m) (size : ∀ s, (c s).card = m)
    (lo : ∀ i x, b ≤ law i x) (pb : 0 < b)
    (st : Step P Q (kernel D law) (b/a)) (norm : ∀ i, ∑ s, P i s = 1) :
    Spread Q (Fintype.card X - m + 1) b := by
  intro i A small
  have escape (s : S) : ∃ x, ∀ z ∈ A, D.T s x z = 0 := by
    by_contra! bad
    choose f hf hn using bad
    have pos (x : X) : 0 < D.T s x (f x) := lt_of_le_of_ne (D.nn ..) (Ne.symm (hn x))
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (c s).card by rw [size]; exact hm)
    let G := insert v (c s)ᶜ
    have cardG : G.card = Fintype.card X - m + 1 := by
      unfold G; rw [card_insert_of_not_mem (by simp [hv]),card_compl,size]
    apply (not_le.mpr small)
    rw [← cardG]
    apply card_le_card_of_injOn f (fun x _ => hf x)
    intro x hx y hy same
    by_cases heq : x = y
    · exact heq
    have cx : x ∈ c s := by
      have h := D.admission _ _ _ (pos x)
      rw [same] at h
      exact (mem_insert.mp (D.only _ _ _ (pos y) h)).resolve_left heq
    have cy : y ∈ c s := by
      have h := D.admission _ _ _ (pos y)
      rw [← same] at h
      exact (mem_insert.mp (D.only _ _ _ (pos x) h)).resolve_left (Ne.symm heq)
    simp [G,cx,cy] at hx hy
    exact hx.trans hy.symm
  have row (s : S) : b ≤ ∑ z ∈ Aᶜ, kernel D law i s z := by
    obtain ⟨x,hx⟩ := escape s
    have eq : ∑ z ∈ Aᶜ, D.T s x z = 1 := by
      apply Eq.trans _ (D.normalized s x)
      exact sum_subset (subset_univ _) (fun z _ hz => hx z (by simpa using hz))
    calc
      _ = ∑ z ∈ Aᶜ, b * D.T s x z := by rw [← mul_sum,eq,mul_one]
      _ ≤ _ := sum_le_sum fun z _ => kernel_lower D lo pb i s z x
  simp only [st.flow]
  rw [sum_comm]
  calc
    _ = ∑ s, P i s * b := by rw [← sum_mul,norm,one_mul]
    _ ≤ _ := sum_le_sum fun s _ => by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (row s) (st.pos i s)

theorem counting (n h : ℕ) (hn : h+1 < n) :
    (h+1) * n.choose (h+1) = n.choose h * (n-(h+1)+1) := by
  cases n with
  | zero => omega
  | succ n =>
    rw [mul_comm,← Nat.succ_mul_choose_eq, mul_comm,Nat.choose_mul_succ_eq]
    congr 1
    omega
end
end Lru.Barrier


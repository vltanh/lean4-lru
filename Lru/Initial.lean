import Lru.Lower
namespace Lru.Barrier
open Finset
noncomputable section
variable {H S X : Type} [Fintype H] [Fintype S] [Fintype X]
variable [Nonempty H] [DecidableEq X]
variable {c : S → Finset X}

/-- Evolution of a full cache started independently of the hot set. -/
def chain (D : ℕ → Demand S X c) (law : H → X → ℝ) (μ : S → ℝ) :
    ℕ → H → S → ℝ
  | 0, _, s => μ s
  | t+1, i, z => ∑ s, chain D law μ t i s * kernel (D t) law i s z

/-- The true process may still be partially empty. R is its unconditioned
mass on the full configurations only, starting at request m. Extra mass
arriving from a fill is nonnegative. A prescribed prefix of m distinct
requests supplies the common component of weight b^m. -/
theorem lower_from_component
    (h : ℕ) (a b : ℝ) (ab : b < a) (pb : 0 < b) (ub : b ≤ 1)
    (law : H → X → ℝ) (core : H → Finset X)
    (pages : ∀ i x, law i x = if x ∈ core i then a else b)
    (lawNorm : ∀ i, ∑ x, law i x = 1)
    (head : ∀ i, (core i).card = h) (inj : Function.Injective core)
    (full : ∀ s, (c s).card = h+1) (room : h+1 < Fintype.card X)
    (many : 2 ≤ Fintype.card H) (allHeads : Fintype.card H = (Fintype.card X).choose h)
    (storage : Fintype.card S ≤ (h+1) * (Fintype.card X).choose (h+1))
    (D : ℕ → Demand S X c) (μ : S → ℝ) (μpos : ∀ s, 0 ≤ μ s) (μnorm : ∑ s, μ s = 1)
    (R : ℕ → H → S → ℝ) (weight : ℝ) (hw : 0 ≤ weight)
    (initial : ∀ i s, weight * μ s ≤ R 0 i s)
    (flow : ∀ t i z, ∑ s, R t i s * kernel (D t) law i s z ≤ R (t+1) i z)
    (N : ℕ) :
    weight * ((N:ℝ) * (outside (Fintype.card X) (h+1) b * ((b/a)^2 * b)) * (a-b)) ≤
      ∑ t ∈ range (N+1), excess h a b law c (R t) := by
  let P := chain D law μ
  have lo (i x) : b ≤ law i x := by rw [pages]; split <;> linarith
  have hi (i x) : law i x ≤ a := by rw [pages]; split <;> linarith
  have upd (t i z) : P (t+1) i z = ∑ s, P t i s * kernel (D t) law i s z := rfl
  have nn (t i s) : 0 ≤ P t i s := by
    induction t generalizing s with
    | zero => exact μpos s
    | succ t ih =>
      rw [upd]
      exact sum_nonneg fun z _ => mul_nonneg (ih z) (sum_nonneg fun x _ =>
        mul_nonneg (pb.le.trans (lo i x)) ((D t).nn ..))
  have st (t) := mkStep (D t) (nn t) lo hi pb (pb.trans ab) lawNorm (upd t)
  have norm (t i) : ∑ s, P t i s = 1 := by
    induction t with
    | zero => exact μnorm
    | succ t ih =>
      simp only [upd]
      rw [sum_comm]
      simp only [← mul_sum,(st t).row,mul_one,ih]
  have dom (t i s) : weight * P t i s ≤ R t i s := by
    induction t generalizing s with
    | zero => exact initial i s
    | succ t ih =>
      apply le_trans _ (flow t i s)
      rw [upd,mul_sum]
      apply sum_le_sum
      intro z _
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (ih z) ((st t).nn ..)
  have f := full_lower h a b ab pb ub law core c pages lawNorm head inj full room
    many allHeads storage D P nn norm (fun _ _ _ => rfl) upd N
  apply le_trans (mul_le_mul_of_nonneg_left f (by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro t _
  let L (i : H) (s : S) := R t i s - weight*P t i s
  have pos (i s) : 0 ≤ L i s := sub_nonneg.mpr (dom t i s)
  have cost := miss_cost h a b ab law core c pages head full L pos
  have q : 0 ≤ missing core c L :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (pos ..) (bad_nn ..)
  have r := (mul_nonneg (sub_nonneg.mpr ab.le) q).trans cost
  have eq : excess h a b law c L =
      excess h a b law c (R t) - weight*excess h a b law c (P t) := by
    simp only [excess,L,sub_mul,mul_assoc,sum_sub_distrib,mul_sum]
  exact sub_nonneg.mp (eq ▸ r)
end
end Lru.Barrier

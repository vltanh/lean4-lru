import Lru.Decoder

namespace Lru.Barrier
noncomputable section
open Finset
variable {H S X : Type} [Fintype H] [Fintype S] [Fintype X]
variable [Nonempty H] [Nonempty S] [DecidableEq X]

/-- Difference of expected miss probabilities, summed over the laws.
A protected h-set and one temporary page attain hit mass h*a + b. -/
def excess (h : ℕ) (a b : ℝ) (law : H → X → ℝ) (c : S → Finset X)
    (P : H → S → ℝ) :=
  ∑ s, ∑ i, P i s * ((h:ℝ)*a + b - ∑ x ∈ c s, law i x)

omit [Nonempty H] [Nonempty S] [Fintype X] in
theorem miss_cost (h : ℕ) (a b : ℝ) (ab : b < a) (law : H → X → ℝ)
    (core : H → Finset X) (c : S → Finset X)
    (pages : ∀ i x, law i x = if x ∈ core i then a else b)
    (head : ∀ i, (core i).card = h) (full : ∀ s, (c s).card = h+1)
    (P : H → S → ℝ) (nn : ∀ i s, 0 ≤ P i s) :
    (a-b) * missing core c P ≤ excess h a b law c P := by
  unfold missing excess
  rw [mul_sum]
  apply sum_le_sum
  intro s _
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (nn i s)
  let G := (c s).filter (fun x => x ∈ core i)
  have sub : G ⊆ core i := fun _ hx => (mem_filter.mp hx).2
  have eq : (∑ x ∈ c s, law i x) = ((h:ℝ)+1)*b + (G.card:ℝ)*(a-b) := by
    calc
      _ = ∑ x ∈ c s, (b + if x ∈ core i then a-b else 0) := by
        apply sum_congr rfl
        intro x _
        rw [pages]; split <;> ring
      _ = _ := by
        rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
          full,Nat.cast_add,Nat.cast_one]
  rw [eq,bad]
  split
  next good =>
    have hc : G.card ≤ h := (card_le_card sub).trans (head i).le
    have r : (G.card:ℝ) ≤ h := by exact_mod_cast hc
    nlinarith [mul_nonneg (sub_nonneg.mpr r) (sub_nonneg.mpr ab.le)]
  next lost =>
    have hc : G.card < h := by
      rw [← head i]
      apply card_lt_card
      refine ⟨sub,?_⟩
      exact fun inc => lost (inc.trans (filter_subset ..))
    have r : (G.card:ℝ)+1 ≤ h := by exact_mod_cast hc
    nlinarith [mul_nonneg (sub_nonneg.mpr r) (sub_nonneg.mpr ab.le)]

omit [Nonempty S] in
theorem start_error (P : H → S → ℝ) (norm : ∀ i, ∑ s, P i s = 1)
    (same : ∀ i j s, P i s = P j s) (many : 2 ≤ Fintype.card H) : 1 ≤ err P := by
  let j : H := Classical.arbitrary H
  have e : (∑ s, P (winning P s) s) = 1 := by
    rw [← norm j]
    exact sum_congr rfl (fun s _ => same _ _ _)
  unfold err loss
  rw [sum_sub_distrib,e,sum_comm]
  simp only [norm,sum_const,card_univ,nsmul_eq_mul,mul_one]
  have r : (2:ℝ) ≤ Fintype.card H := by exact_mod_cast many
  linarith

theorem accumulate (B : ℕ → ℝ) (w : ℝ) (nn : ∀ t, 0 ≤ B t)
    (bound : ∀ t, w ≤ B (t+1)) (N : ℕ) :
    (N:ℝ)*w ≤ ∑ t ∈ range (N+1), B t := by
  have s := sum_le_sum (s:=range N) (fun t _ => bound t)
  rw [sum_const,card_range,nsmul_eq_mul] at s
  rw [sum_range_succ']
  exact s.trans (le_add_of_nonneg_right (nn _))

omit [Nonempty S] in
/-- Finite-horizon necessity, starting with a full set and common
initial distribution. h=m-1. Configurations include the residents.
P is the time-indexed distribution induced by the supplied transitions. -/
theorem full_lower (h : ℕ) (a b : ℝ) (ab : b < a) (pb : 0 < b) (ub : b ≤ 1)
    (law : H → X → ℝ) (core : H → Finset X) (c : S → Finset X)
    (pages : ∀ i x, law i x = if x ∈ core i then a else b)
    (lawNorm : ∀ i, ∑ x, law i x = 1)
    (head : ∀ i, (core i).card = h) (inj : Function.Injective core)
    (full : ∀ s, (c s).card = h+1) (room : h+1 < Fintype.card X)
    (many : 2 ≤ Fintype.card H) (allHeads : Fintype.card H = (Fintype.card X).choose h)
    (storage : Fintype.card S ≤ (h+1) * (Fintype.card X).choose (h+1))
    (D : ℕ → Demand S X c) (P : ℕ → H → S → ℝ)
    (nn : ∀ t i s, 0 ≤ P t i s) (norm : ∀ t i, ∑ s, P t i s = 1)
    (same : ∀ i j s, P 0 i s = P 0 j s)
    (update : ∀ t i z, P (t+1) i z = ∑ s, P t i s * kernel (D t) law i s z)
    (N : ℕ) :
    (N:ℝ) * (outside (Fintype.card X) (h+1) b * ((b/a)^2 * b)) * (a-b) ≤
      ∑ t ∈ range (N+1), excess h a b law c (P t) := by
  have pa := pb.trans ab
  have lo (i x) : b ≤ law i x := by rw [pages]; split <;> linarith
  have hi (i x) : law i x ≤ a := by rw [pages]; split <;> linarith
  have st (t) := mkStep (D t) (nn t) lo hi pb pa lawNorm (update t)
  have spread (t) := spreadStep (D t) (Nat.succ_pos h) full lo pb (st t) (norm t)
  have pl : 0 < b/a := by positivity
  have ul : b/a ≤ 1 := (div_le_one pa).mpr ab.le
  have cap : Fintype.card S ≤ Fintype.card H * (Fintype.card X - (h+1) + 1) := by
    rw [allHeads, ← counting _ _ room]; exact storage
  have init : (b/a) * b ≤ err (P 0) := by
    exact (mul_le_of_le_one_left pb.le ul).trans (ub.trans (start_error _ (norm 0) same many))
  have bar := barrier st pl ul pb cap spread init
  let B (t : ℕ) := missing core c (P t)
  have nnB (t) : 0 ≤ B t :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (nn ..) (bad_nn ..)
  have po : 0 ≤ outside (Fintype.card X) (h+1) b := by unfold outside; positivity
  have pair (t) := (mul_le_mul_of_nonneg_left (bar t) po).trans
    (decoder (D t) core inj (fun i => by rw [head]) full (Nat.succ_pos _) lo pb (st t))
  apply le_trans (mul_le_mul_of_nonneg_right (accumulate B _ nnB pair N) (sub_nonneg.mpr ab.le))
  rw [mul_comm _ (a-b),mul_sum (range (N+1)) B]
  exact sum_le_sum fun t _ => miss_cost h a b ab law core c pages head full (P t) (nn t)
end
end Lru.Barrier

module

public import Lru.Window

@[expose] public section

namespace Lru.Price
noncomputable section
open Finset Real Filter Topology
variable {I : Type} [DecidableEq I] [Fintype I]

/- The multiplier is 2 at the original cut. If all head probabilities are
large on the scale set by θ, a shorter block gives a better multiplier. -/
variable {p : I → ℝ} (hp : ∀ i, 0 < p i) (hn : ∑ i, p i = 1)
    {H : Finset I} {θ : ℝ}
def leftCost (p : I → ℝ) (H : Finset I) (hk : 0 < H.card) (n : ℕ) :=
  avg p n (OPT hk) - min (H.card:ℝ) (avg p n (OPT hk))/3

include hp hn in
theorem elastic_block (hk : 0 < H.card) (n : ℕ)
    (pt : 0 < θ) (bal : ∑ i ∈ H, y p θ i = F p H θ)
    {u d m : ℝ} (pu : 0 < u) (pd : 0 < d) (pm : 0 < m)
    (low : ∀ i ∈ H, u ≤ p i*θ)
    (good : 1+d ≤ m*(1-upperExp (-(u*d)))) :
    (n:ℝ)*F p H θ ≤ m*θ*leftCost p H hk n := by
  let z := exp (-(u*d))
  let t := (1+d)*θ
  have pz : 0 < z := exp_pos _
  have lz : z ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
  have c : 1+d ≤ m*(1-z) :=
    good.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left
      (upper_exp (by linarith only [mul_pos pu pd])) _) pm.le)
  have b : ∑ i ∈ H, y p t i ≤ z*F p H θ := by
    rw [← bal,mul_sum]
    apply sum_le_sum
    intro i hi
    unfold z y t
    rw [← exp_add]
    exact exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right (low i hi) pd.le])
  have a : F p H θ ≤ ∑ i ∈ Hᶜ, (1-y p t i) := by
    apply sum_le_sum
    intro i _
    exact sub_le_sub_left (exp_le_exp.mpr (by
      unfold t;linarith only [mul_pos (mul_pos (hp i) pd) pt])) _
  have v : (1-z)*F p H θ + H.card ≤ ∑ i, (1-y p t i) := by
    rw [← sum_add_sum_compl H,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one]
    linarith only [a,b]
  have l : (1-z)*F p H θ ≤ H.card := by
    have f : F p H θ ≤ H.card := by
      rw [← bal]; exact (sum_le_sum (s:=H) (fun i _ => (y01 p hp pt.le i).2)).trans (by simp)
    exact (mul_le_of_le_one_left (by rw [← bal];exact sum_nonneg fun i _ => (y01 p hp pt.le i).1.le)
      (by linarith : 1-z ≤ 1)).trans f
  have g : (n:ℝ)*((1-z)*F p H θ) ≤ (1+d)*θ*leftCost p H hk n :=
    interpolate hp hn hk n (by positivity) l v
  have nn : 0 ≤ (n:ℝ)*F p H θ := by
    rw [← bal];exact mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun i _ => (y01 p hp pt.le i).1.le)
  apply le_of_mul_le_mul_left _ (show 0 < 1+d by linarith)
  linarith only [mul_le_mul_of_nonneg_right c nn,mul_le_mul_of_nonneg_left g pm.le]

include hp hn in
theorem compare_multiplier (hk : 0 < H.card) (n : ℕ)
    (pt : 0 < θ) (bal : ∑ i ∈ H, y p θ i = F p H θ)
    (order : ∀ i ∈ H, ∀ j ∉ H, p j ≤ p i)
    {m C : ℝ} (pm : 0 < m) (pc : 3 ≤ C)
    (block : (n:ℝ)*F p H θ ≤ m*θ*leftCost p H hk n)
    (price : ∀ j ∉ H, m * unitBill (nats p H.card) (p j*θ) ≤ C * occ (p j*θ)) :
    avg p n (LRU H.card) ≤ C * avg p n (OPT hk) := by
  have g : m*totalBill p H θ ≤ C*F p H θ := by
    unfold totalBill F
    rw [mul_sum,mul_sum]
    exact sum_le_sum fun j hj => by
      simpa [unitBill,occ,y,bill] using price j (mem_compl.mp hj)
  have a := lru_credit hp hn n hk pt bal order
  have d : avg p n (firstHead H) ≤ min (H.card:ℝ) (avg p n (OPT hk)) := by
    apply le_min
    · rw [← av_const p n hn (H.card:ℝ)]
      exact av_mono p n _ _ hp fun w => Nat.cast_le.mpr (card_le_card inter_subset_right)
    exact av_mono p n _ _ hp fun w =>
      le_trans (Nat.cast_le.mpr (card_le_card inter_subset_left)) (compulsory hk w)
  have h := le_min (Nat.cast_nonneg (α:=ℝ) H.card) (off_nn hp hn hk n)
  apply le_of_mul_le_mul_left _ (mul_pos pm pt)
  unfold leftCost at block
  linarith only [mul_le_mul_of_nonneg_left a pm.le,
    mul_le_mul_of_nonneg_left block (show 0 ≤ C by linarith),
    mul_le_mul_of_nonneg_left g (Nat.cast_nonneg (α:=ℝ) n),
    mul_le_mul_of_nonneg_left d (mul_pos pm pt).le,
    mul_le_mul_of_nonneg_right pc (mul_nonneg (mul_pos pm pt).le h)]
end
end Lru.Price

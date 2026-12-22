module

public import Lru.Uniform

@[expose] public section

namespace Lru.Price
noncomputable section
open Finset Real Filter Topology
variable {I : Type} [DecidableEq I] [Fintype I]

variable {k : ℕ} (hk : 0 < k) (size : Fintype.card I = k+1)

omit [DecidableEq I] [Fintype I] in
theorem uniform_bits (k : ℕ) (s : Finset I) : bits (uniform k) s = log s.card / log 2 := by
  rcases s.eq_empty_or_nonempty with rfl|ne
  · simp [bits]
  let x : ℝ := 1/((k:ℝ)+1)
  have px : 0 < x := by unfold x; positivity
  have ps : 0 < (s.card:ℝ) := by exact_mod_cast card_pos.mpr ne
  have e : x / (s.card * x) = (s.card:ℝ)⁻¹ := by
    rw [div_eq_iff (by positivity),← mul_assoc,inv_mul_cancel₀ ps.ne',one_mul]
  unfold bits
  change (∑ _i ∈ s, (x / ∑ _j ∈ s, x)*(-log (x / ∑ _j ∈ s, x)))/log 2 = _
  simp only [sum_const,nsmul_eq_mul,e,log_inv,neg_neg,← mul_assoc,mul_inv_cancel₀ ps.ne',one_mul]

omit [DecidableEq I] in
include size in
theorem uniform_entropy : subsetEntropy (I:=I) (uniform k) k = log k / log 2 := by
  classical
  obtain ⟨s,_,h⟩ := exists_subset_card_eq
    (s:= (univ : Finset I)) (n:=k) (by rw [card_univ,size];omega)
  apply le_antisymm
  · apply Finset.sup'_le
    intro t ht
    have le : t.card ≤ k := (mem_filter.mp ht).2
    rw [uniform_bits]
    apply div_le_div_of_nonneg_right _ (log_pos (by norm_num : (1:ℝ)<2)).le
    by_cases z : t.card = 0
    · rw [z,Nat.cast_zero,log_zero]
      by_cases e : k=0
      · simp [e]
      exact log_nonneg (by exact_mod_cast (show 1 ≤ k by omega))
    exact log_le_log (by positivity) (by exact_mod_cast le)
  · simpa only [uniform_bits,h] using entropy_le (uniform k) h.le

include hk size in
theorem log_lower (n : ℕ) (big : (k+1)*k^2 ≤ n) :
    log k * avg (uniform k) n (OPT (I:=I) hk) ≤ 3*avg (uniform k) n (LRU (I:=I) k) := by
  have a := uniform_offline hk size n
  have y : ((k:ℝ)+1)*k^2 ≤ n := by exact_mod_cast big
  have pk : 0 < (k:ℝ) := by exact_mod_cast hk
  have h : log k ≤ (k:ℝ) := by linarith [log_le_sub_one_of_pos pk]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (k:ℝ)+1)
  linarith only [a,y,(uniform_cost hk size n).1,
    mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ ((k:ℝ)+1)*k)]

include size in
/-- On the uniform law the loss grows linearly with subset entropy.
This is a finite bound for every sufficiently long horizon. -/
theorem ordinary_sharp (two : 2 ≤ k) (n : ℕ) (big : (k+1)*k^2 ≤ n) :
    (1+subsetEntropy (I:=I) (uniform k) k)*avg (uniform k) n
      (OPT (I:=I) (show 0 < k from lt_of_lt_of_le (by decide : 0 < 2) two)) ≤ 12*avg (uniform k) n (LRU (I:=I) k) := by
  have hk : 0 < k := by omega
  have l : 1/2 ≤ log 2 := by
    have e := log_le_sub_one_of_pos (show 0 < (2:ℝ)⁻¹ by norm_num)
    rw [log_inv] at e;linarith
  have j : log 2 ≤ log k := log_le_log (by norm_num) (by exact_mod_cast two)
  have e : 1+log k / log 2 ≤ 4*log k := by
    have t : log k / log 2 ≤ 2*log k := (div_le_iff₀ (by linarith : 0 < log 2)).mpr
      (by linarith [mul_le_mul_of_nonneg_left l (show 0 ≤ log k by linarith)])
    linarith
  rw [uniform_entropy size]
  exact (mul_le_mul_of_nonneg_right e (off_nn (upos k) (unorm size) hk n)).trans
    (by linarith only [log_lower hk size n big])
end
end Lru.Price

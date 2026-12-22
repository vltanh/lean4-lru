module

public import Lru.Numbers

@[expose] public section

/-! Expected counts can be used without treating dependent replacement
events as independent. All horizon bounds below are deterministic
inequalities on the indicated expectations. -/
namespace Lru.Numbers
noncomputable section
open Finset

/-- Costs of arbitrarily many successive attempts. r i is the chance
that round i starts. Truncation needs no assumption on the stopping time. -/
theorem rounds (r cost : ℕ → ℝ) (p l : ℝ) (hp : 0 < p) (hl : 0 ≤ l)
    (one : r 0 ≤ 1) (pos : ∀ i, 0 ≤ r i)
    (fail : ∀ i, r (i+1) ≤ (1-p)*r i)
    (wait : ∀ i, cost i ≤ r i*l) (n : ℕ) :
    ∑ i ∈ range n, cost i ≤ l/p := by
  rw [le_div_iff₀ hp,sum_mul]
  have f (i) : cost i*p ≤ (r i-r (i+1))*l := by
    linarith [mul_le_mul_of_nonneg_right (fail i) hl,
      mul_le_mul_of_nonneg_right (wait i) hp.le]
  apply le_trans (sum_le_sum (fun i _ => f i))
  rw [← sum_mul,sum_range_sub']
  exact mul_le_of_le_one_left hl (by linarith [pos n])

theorem cold_drop (i : ℕ) (hi : i < 32) :
    (((i:ℝ)+1)*5 / (((i:ℝ)+1)*5 + (32-((i:ℝ)+1)))) * (V (i+1)-V i) = 1 := by
  have hn : (i:ℝ)+1 ≤ 32 := by exact_mod_cast hi
  have pos : 0 < ((i:ℝ)+1)*5 + (32-((i:ℝ)+1)) := by linarith
  rw [V]
  field_simp
  ring

theorem increment (i : ℕ) (hi : i < 32) :
    1 ≤ V (i+1)-V i ∧ V (i+1)-V i ≤ 36/5 := by
  have hn : (i:ℝ)+1 ≤ 32 := by exact_mod_cast hi
  have nn : (0:ℝ) ≤ i := by positivity
  rw [V,add_sub_cancel_left]
  have hd : 0 < 5*((i:ℝ)+1) := by positivity
  constructor
  · exact le_add_of_nonneg_right (div_nonneg (by linarith) hd.le)
  have l : (32 - ((i:ℝ)+1))/(5*((i:ℝ)+1)) ≤ 31/5 :=
    (div_le_iff₀ hd).mpr (by linarith)
  linarith

theorem dominates (i : ℕ) (hi : i ≤ 32) : (i:ℝ) ≤ V i := by
  induction i with
  | zero => simp [V]
  | succ i ih =>
    push_cast
    linarith [ih (by omega),(increment i hi).1]

/-- v is expected potential, H and C count hot and cold removals.
I accounts for the first fill, since the process starts empty. -/
theorem timeout_ledger (N : ℕ) (v H C I : ℕ → ℝ) (B visits S : ℝ)
    (start : v 0 = 0) (fill : ∑ t ∈ range N, I t ≤ V 32)
    (endCount : B ≤ v N)
    (budget : ∑ t ∈ range N, H t ≤ (N:ℝ)*4096*(5/20512)*z)
    (step : ∀ t < N, C t ≤ v t-v (t+1)+I t+(36/5)*H t)
    (length : visits ≤ W * ((∑ t ∈ range N, C t)+B))
    (miss : S ≤ 4097 + (N:ℝ)*(31/20512) + (4/20512)*visits) :
    S < 0.0015114*N + 43620 := by
  have p : 0 < w := by linarith [powers.1]
  have a := duration.1
  have ww : 0 ≤ W := by
    have wl : 0 ≤ 1-w := by linarith [powers.2.1]
    unfold W; positivity
  have count := sum_le_sum (s:=range N) (fun t ht => step t (mem_range.mp ht))
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_range_sub',start] at count
  have cap : (∑ t ∈ range N,C t)+B ≤ V 32 + (36/5)*((N:ℝ)*4096*(5/20512)*z) := by
    linarith
  apply timeout (by positivity)
  unfold eps
  linarith [mul_le_mul_of_nonneg_left cap ww]

/-- Transfer from the stationary protected rank count P to a cold start.
Z counts cold labels without two observed requests. -/
theorem cold_start (N : ℕ) (h : 0 < N) (P : ℝ) (rank : 14.928 ≤ P)
    (m Z : ℕ → ℝ) (wait : ∑ t ∈ range N, Z t ≤ 32*(2*20512))
    (step : ∀ t < N, 30/20512+(4/20512)*(P-Z t-2) ≤ m t) :
    0.0039836*N - 256 < ∑ t ∈ range N,m t := by
  have l : ∀ t ∈ range N, 30/20512+(4/20512)*(P-2)-(4/20512)*Z t ≤ m t := by
    intro t ht
    linarith [step t (mem_range.mp ht)]
  have u := sum_le_sum l
  rw [sum_sub_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul] at u
  apply lruCost (by exact_mod_cast h) rank
  linarith
end
end Lru.Numbers

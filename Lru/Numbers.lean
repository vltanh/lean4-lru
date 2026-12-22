module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Lru.Numbers
noncomputable section

set_option exponentiation.threshold 120000 in
theorem integer_powers :
    (67371 * 20512^102560 ≤ (10^7 : ℕ) * 20511^102560) ∧
    ((10^7 : ℕ) * 20511^102560 ≤ 67372 * 20512^102560) ∧
    ((10^15 : ℕ) * 20507^102560 ≤ 13846 * 20512^102560) := by decide +kernel

def w : ℝ := (20511 / 20512 : ℝ)^102560
def z : ℝ := (20507 / 20512 : ℝ)^102560

theorem powers :
    0.0067371 ≤ w ∧ w ≤ 0.0067372 ∧ z ≤ 0.000000000013846 := by
  obtain ⟨f,g,h⟩ := integer_powers
  have cf := Nat.cast_le (α:=ℝ) |>.mpr f
  have cg := Nat.cast_le (α:=ℝ) |>.mpr g
  have ch := Nat.cast_le (α:=ℝ) |>.mpr h
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at cf cg ch
  unfold w z
  rw [div_pow,div_pow]
  have hd : 0 < (20512:ℝ)^102560 := by positivity
  generalize (20512:ℝ)^102560 = d at hd cf cg ch ⊢
  generalize (20511:ℝ)^102560 = x at cf cg ⊢
  generalize (20507:ℝ)^102560 = y at ch ⊢
  refine ⟨(le_div_iff₀ hd).mpr ?_, (div_le_iff₀ hd).mpr ?_, (div_le_iff₀ hd).mpr ?_⟩
  all_goals linarith only [cf, cg, ch]


def A := 1 - 31*w - 4096*z
def W := ((1-w)*20512 + w*20512/37)/(w*A*(36/37))
def V : ℕ → ℝ
  | 0 => 0
  | n+1 => V n + (1 + (32 - ((n:ℝ)+1)) / (5*((n:ℝ)+1)))
def eps := W * (36/5) * 4096 * (5/20512) * z

theorem potential : V 32 < 51.575 := by norm_num [V]

theorem duration : 0 < A ∧ W < 3929360 := by
  obtain ⟨f,g,h⟩ := powers
  have ha : 0.7911467 < A := by unfold A; linarith
  have pw : 0 < w := by linarith
  have pa : 0 < A := by linarith
  refine ⟨pa, (div_lt_iff₀ (by positivity : 0 < w*A*(36/37))).mpr ?_⟩
  linarith [mul_le_mul f ha.le (by norm_num) pw.le]

theorem cold_rate : eps < 0.000392 := by
  have pz : 0 ≤ z := by unfold z; positivity
  have h := mul_le_mul duration.2.le powers.2.2 pz (by norm_num)
  unfold eps
  linarith

/-- The timeout bound, including initialization, with the exact two powers
and all 32 terms of the potential discharged in Lean. -/
theorem timeout {N cost : ℝ} (n : 0 ≤ N)
    (accounting : cost ≤ 4097 + (4/20512)*W*V 32 + N*(31/20512 + (4/20512)*eps)) :
    cost < 0.0015114*N + 43620 := by
  have pw : 0 < w := by linarith [powers.1]
  have pa := duration.1
  have wn : 0 ≤ W := by
    have wl : 0 ≤ 1-w := by linarith [powers.2.1]
    unfold W; positivity
  have hv := mul_le_mul_of_nonneg_left potential.le wn
  linarith [duration.2,mul_le_mul_of_nonneg_left cold_rate.le n]

theorem near_oracle :
    (31/20512 + (4/20512)*eps) < (1+0.000051)*(31/20512) := by
  linarith [cold_rate]

/-- Turning an expected rank count into the cold-start lower bound. -/
theorem lruCost {N ctr cost : ℝ} (n : 0 < N) (rank : 14.928 ≤ ctr)
    (accounting : N * (30/20512 + (4/20512)*(ctr-2)) - (4/20512)*32*(2*20512) ≤ cost) :
    0.0039836*N - 256 < cost := by
  linarith [mul_le_mul_of_nonneg_left rank n.le]

theorem finite_ratio {N L S : ℝ} (big : 100000000 ≤ N)
    (lower : 0.0039836*N - 256 ≤ L) (upper : S ≤ 0.0015114*N + 43620) :
    2.04*S < L := by linarith

theorem limiting_ratio {L S : ℝ} (lower : 0.0039836 ≤ L) (upper : S ≤ 0.0015114) :
    2.635*S < L := by linarith

theorem from_accounting {N L S ctr : ℝ} (big : 100000000 ≤ N) (rank : 14.928 ≤ ctr)
    (lru : N * (30/20512 + (4/20512)*(ctr-2)) - (4/20512)*32*(2*20512) ≤ L)
    (spare : S ≤ 4097 + (4/20512)*W*V 32 + N*(31/20512 + (4/20512)*eps)) :
    2.04*S < L :=
  finite_ratio big (lruCost (by linarith) rank lru).le (timeout (by linarith) spare).le
end
end Lru.Numbers

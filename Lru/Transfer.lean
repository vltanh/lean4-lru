module

public import Lru.Charge

@[expose] public section

/-!
Full-history LRU-K from empty caches. Every quantity below is defined on the
original product law. No prediction estimate, stationarity or numerical
certificate is assumed.
-/
namespace Lru.Exchange
noncomputable section
open Finset Rank Price
variable {m k j n : ℕ} {p : Fin n → ℝ}

theorem duration_nn (hp : ∀ i, 0 < p i) (hn : ∑ i, p i = 1) (m t : ℕ) :
    0 ≤ duration p m t := by
  apply sum_nonneg
  intro i _
  rw [← mean_const hn i 0]
  exact mean_mono hp i (fun w => by unfold full; split <;> norm_num)

theorem cold_nn (hp : ∀ i, 0 < p i) (hn : ∑ i, p i = 1) (m t : ℕ) :
    0 ≤ cold p m t := by
  rw [← mean_const hn t 0]
  exact mean_mono hp t (fun w => Nat.cast_nonneg _)

theorem toll_line (p : Fin n → ℝ) (m j : ℕ) (r : ℝ) (w : Word) :
    toll p m (top m j w) ≤
      2*(1-r) * (1 - score p (top m j w)) +
      (2*r-1) * initial p m (top m j w) + r^2 * full m w := by
  simp only [toll,initial,full,exact_size,le_min_iff,le_refl,true_and]
  split
  · nlinarith only [sq_nonneg (1-score p (top m j w)-r)]
  exact le_of_eq (by ring)

/-- A tangent bound valid for every real parameter, with no division. -/
theorem tangent (hm : 0 < m) (hj : 0 < j) (le : j ≤ k) (hp : ∀ i, 0 < p i)
    (hn : ∑ i, p i = 1) (t : ℕ) (r : ℝ) :
    actual p m k t + mean p t (reserve p m k) ≤
      2*(1-r) * predicted p m j t + (2*r-1) * cold p m t + r^2 * duration p m t := by
  induction t with
  | zero =>
    simp [actual,predicted,cold,duration,slots,mean,avg,chron,misses,before,total,reserve,Rank.top]
  | succ t ih =>
    have z := mean_mono hp t (toll_line p m j r)
    rw [mean_add,mean_add,mean_mul,mean_mul,mean_mul] at z
    have s := charge_step hm hj le hp hn t
    rw [predicted_step hn,cold_step hn m j,show duration p m (t+1) =
        duration p m t + mean p t (full m) by rw [duration,duration,sum_range_succ]]
    linarith only [s,ih,z]

/-- The quadratic correction also holds for every shorter ranked
predictor. Division by zero is zero in Lean. -/
theorem quadratic (hm : 0 < m) (hj : 0 < j) (le : j ≤ k) (hp : ∀ i, 0 < p i)
    (hn : ∑ i, p i = 1) (t : ℕ) :
    actual p m k t + mean p t (reserve p m k) + cold p m t +
      (predicted p m j t - cold p m t)^2 / duration p m t ≤ 2 * predicted p m j t := by
  by_cases h : duration p m t = 0
  · rw [h,div_zero]
    linarith only [tangent hm hj le hp hn t 0]
  have a := tangent hm hj le hp hn t ((predicted p m j t - cold p m t) / duration p m t)
  have eq (x y d : ℝ) (hd : d ≠ 0) :
      2*(1-(x-y)/d)*x + (2*((x-y)/d)-1)*y + ((x-y)/d)^2*d =
        2*x-y-(x-y)^2/d := by field_simp; ring
  rw [eq _ _ _ h] at a
  linarith only [a]

/-- Stronger than the factor-two comparison. Retain the full cold-start
credit, the quadratic correction and the terminal reserve. -/
theorem transfer (hm : 0 < m) (hk : 0 < k) (hp : ∀ i, 0 < p i)
    (hn : ∑ i, p i = 1) (t : ℕ) :
    let L := avg p t (LRU m)
    actual p m k t + mean p t (reserve p m k) + cold p m t +
      (L - cold p m t)^2 / duration p m t ≤ 2 * L := by
  simpa only [ordinary_mean] using quadratic hm (by decide : 0 < 1) hk hp hn t

theorem twice_ordinary (hm : 0 < m) (hk : 0 < k) (hp : ∀ i, 0 < p i)
    (hn : ∑ i, p i = 1) (t : ℕ) :
    actual p m k t + cold p m t ≤ 2 * avg p t (LRU m) := by
  have z := tangent hm (by decide : 0 < 1) hk hp hn t 0
  rw [ordinary_mean] at z
  have v : 0 ≤ mean p t (reserve p m k) := by
    rw [← mean_const hn t 0]
    exact mean_mono hp t (reserve_nn hp m k)
  linarith only [z,v]

/-- Theorem 1.1, including the instance-sensitive entropy factor from the
ordinary LRU theorem and the coefficient-one regime for ordinary LRU. -/
theorem full_history_entropy (hp : ∀ i, 0 < p i) (hn : ∑ i, p i = 1)
    (hm : 0 < m) (hk : 0 < k) (t : ℕ) :
    let L := avg p t (LRU m)
    let O := avg p t (OPT hm)
    let h := subsetEntropy p m
    actual p m k t ≤ 2 * L ∧
    actual p m k t + cold p m t ≤ 2 * entropyFactor p m * O ∧
    2 * L ≤ 12 * (1+h) * O ∧
    ((m ≤ 2 ∨ h ≤ 2/3) → actual p m k t + cold p m t ≤ 2 * (1+h) * O) := by
  obtain ⟨u,v,_⟩ := ordinary_entropy hp hn hm t
  have b := twice_ordinary hm hk hp hn t
  have d := cold_nn hp hn m t
  have z := off_nn hp hn hm t
  have lim : entropyFactor p m ≤ 6 * (1 + subsetEntropy p m) :=
    v.trans ((min_le_right ..).trans (min_le_left ..))
  refine ⟨by linarith only [b,d],by linarith only [b,u],?_,?_⟩
  · linarith only [u,mul_le_mul_of_nonneg_right lim z]
  intro h
  linarith only [b,ordinary_cases hp hn hm t h]

/-- Matching logarithmic order, simultaneously for all history lengths. -/
theorem full_history_lower (two : 2 ≤ m) (hk : 0 < k) (t : ℕ) (long : (m+1)*m^2 ≤ t) :
    let p : Fin (m+1) → ℝ := uniform m
    let O := avg p t (OPT (show 0 < m by omega))
    let L := avg p t (LRU m)
    subsetEntropy p m = Real.log m / Real.log 2 ∧
      L = actual p m k t ∧ (1 + subsetEntropy p m) * O ≤ 12 * actual p m k t := by
  have size : Fintype.card (Fin (m+1)) = m+1 := Fintype.card_fin _
  have e := uniform_actual (show 0 < m by omega) hk (unorm size)
    (r := 1/((m:ℝ)+1)) (fun _ => rfl) t
  obtain ⟨h,l,_⟩ := uniform_comparison size two t long
  exact ⟨h,e.symm,l.trans_eq (congrArg (fun x => 12*x) e.symm)⟩

end
end Lru.Exchange

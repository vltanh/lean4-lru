module

public import Lru.Frontier

@[expose] public section

/-! The complete hit-rate comparison in Theorem 1.1. -/
namespace Lru.Exchange
noncomputable section
open Finset Rank Price
variable {m k j n t : ℕ} {p : Fin n → ℝ}

theorem forecast_nn (hp : ∀ i, 0 < p i) (hn : ∑ i, p i = 1)
    (m k : ℕ) (ht : 0 < t) : 0 ≤ forecast p m k t := by
  rw [forecast,sub_nonneg,div_le_iff₀ (by positivity : (0:ℝ) < t),one_mul]
  clear ht
  induction t with
  | zero => simp [predicted,mean,avg,chron,before,total]
  | succ t ih =>
    have b : mean p t (fun w => 1 - score p (top m k w)) ≤ 1 := by
      rw [mean_sub,mean_const hn]
      apply sub_le_self
      rw [← mean_const hn t 0]
      exact mean_mono hp t (fun w => score_nn hp _)
    rw [predicted_step hn,Nat.cast_succ]
    exact add_le_add ih b

theorem prediction_squares (hp : ∀ i, 0 < p i) (hn : ∑ i, p i = 1)
    (m : ℕ) (hj : 0 < j) (le : j ≤ k) (ht : 0 < t) :
    forecast p m j t ^ 2 ≤ forecast p m k t ^ 2 := by
  apply pow_le_pow_left₀ (forecast_nn hp hn m j ht)
  exact sub_le_sub_left (div_le_div_of_nonneg_right (monotone_predictions hp hn hj le m t)
    (Nat.cast_nonneg _)) _

/-- H_K ≥ R_K² ≥ R_J² ≥ H_1². The comparison uses a single fixed law,
the actual demand implementation, and a common finite positive horizon. -/
theorem hit_chain (hp : ∀ i, 0 < p i) (hn : ∑ i, p i = 1)
    (hm : 0 < m) (hj : 0 < j) (le : j ≤ k) (ht : 0 < t) :
    hits p m k t ≥ forecast p m k t ^ 2 ∧
    forecast p m k t ^ 2 ≥ forecast p m j t ^ 2 ∧
    forecast p m j t ^ 2 ≥ hits p m 1 t ^ 2 := by
  refine ⟨hit_square hm (hj.trans_le le) le_rfl hp hn ht,
    prediction_squares hp hn m hj le ht,?_⟩
  have same : hits p m 1 t = forecast p m 1 t := by
    rw [hits,forecast,ordinary_actual p hm,ordinary_mean]
  rw [same]
  exact prediction_squares hp hn m (by decide : 0 < 1) hj ht

/-- The unconditional correction expressed in misses instead of hits. -/
theorem ordinary_quadratic (hp : ∀ i, 0 < p i) (hn : ∑ i, p i = 1)
    (hm : 0 < m) (hk : 0 < k) (ht : 0 < t) :
    let L := avg p t (LRU m)
    actual p m k t ≤ 2 * L - L^2 / t := by
  have h := global_tangent hm (by decide : 0 < 1) hk hp hn t (avg p t (LRU m) / t)
  rw [ordinary_mean] at h
  apply h.trans_eq
  have pos : 0 < (t:ℝ) := by exact_mod_cast ht
  field_simp
  ring

end
end Lru.Exchange

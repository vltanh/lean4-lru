import Lru.Transfer

/-! A hit-rate formulation of the transfer, at every finite horizon. -/
namespace Lru.Exchange
noncomputable section
open Finset Rank Price
variable {m k j n : ℕ} {p : Fin n → ℝ}

theorem cold_duration (hp : ∀ i, 0 < p i) (hn : ∑ i, p i = 1) (m t : ℕ) :
    cold p m t + duration p m t ≤ (t:ℝ) := by
  induction t with
  | zero => simp [cold,mean,avg,slots,chron,duration]
  | succ t ih =>
    have c : mean p t (fun w => initial p m (top m 1 w)) + mean p t (full m) ≤ 1 := by
      rw [← mean_add,← mean_const hn t 1]
      apply mean_mono hp
      intro w
      simp only [initial,full,exact_size,le_min_iff,le_refl,true_and]
      split
      · norm_num
      linarith only [score_nn hp (top m 1 w)]
    rw [cold_step hn m 1,show duration p m (t+1) =
        duration p m t + mean p t (full m) by rw [duration,duration,sum_range_succ]]
    push_cast
    linarith only [ih,c]

theorem global_tangent (hm : 0 < m) (hj : 0 < j) (le : j ≤ k) (hp : ∀ i, 0 < p i)
    (hn : ∑ i, p i = 1) (t : ℕ) (r : ℝ) :
    actual p m k t ≤ 2*(1-r)*predicted p m j t + r^2*t := by
  have h := tangent hm hj le hp hn t r
  have v : 0 ≤ mean p t (reserve p m k) := by
    rw [← mean_const hn t 0]
    exact mean_mono hp t (reserve_nn hp m k)
  linarith only [h,v,mul_nonneg (sq_nonneg (1-r)) (cold_nn hp hn m t),
    mul_le_mul_of_nonneg_left (cold_duration hp hn m t) (sq_nonneg r)]

def hits (p : Fin n → ℝ) (m k t : ℕ) := 1 - actual p m k t / t
def forecast (p : Fin n → ℝ) (m k t : ℕ) := 1 - predicted p m k t / t

/-- Every shorter predictor, including the K-stamp predictor itself,
gives a lower bound after squaring its expected hit fraction. -/
theorem hit_square (hm : 0 < m) (hj : 0 < j) (le : j ≤ k) (hp : ∀ i, 0 < p i)
    (hn : ∑ i, p i = 1) {t : ℕ} (ht : 0 < t) :
    forecast p m j t ^ 2 ≤ hits p m k t := by
  have pos : (0 : ℝ) < t := by exact_mod_cast ht
  have h := global_tangent hm hj le hp hn t (predicted p m j t / t)
  unfold forecast hits
  have eq (x y z : ℝ) (hz : 0 < z) :
      (1-x/z)^2 ≤ 1-y/z ↔ y ≤ 2*(1-x/z)*x+(x/z)^2*z := by
    have id : 1-y/z-(1-x/z)^2 = (2*(1-x/z)*x+(x/z)^2*z-y)/z := by
      field_simp
      ring
    rw [← sub_nonneg,id,le_div_iff₀ hz,zero_mul,sub_nonneg]
  exact (eq _ _ _ pos).mpr h

theorem ordinary_square (hm : 0 < m) (hk : 0 < k) (hp : ∀ i, 0 < p i)
    (hn : ∑ i, p i = 1) {t : ℕ} (ht : 0 < t) :
    (1 - avg p t (LRU m) / t)^2 ≤ hits p m k t := by
  simpa only [forecast,ordinary_mean] using hit_square hm (by decide : 0 < 1) hk hp hn ht

end
end Lru.Exchange

import Lru.Dust

/-!
The square is the exact universal hit guarantee against the ranked
predictor at every threshold below one. Sharpness uses capacity one.
It does not settle the best comparison between the two demand policies.
-/
namespace Lru.Exchange
noncomputable section
open Finset Rank Price
variable {n k : ℕ} {p : Fin n → ℝ} {a : Fin n} {δ : ℝ}

theorem last_score (hk : 0 < k) (p : Fin n → ℝ) (i : Fin n) (w : Word) :
    score p (play 1 k (w ++ [i.val])) = p i := by
  have e : {i.val} = play 1 k (w ++ [i.val]) :=
    eq_of_subset_of_card_le (singleton_subset_iff.mpr ((lru (by decide) hk).admission w _))
      (by rw [card_singleton]; exact play_bound (by decide) _ _)
  rw [← e,score,sum_singleton,extend_val]

theorem collision_bound (hp : ∀ i, 0 < p i) (hn : ∑ i, p i = 1)
    (hd : 0 ≤ δ) (tail : ∀ i ≠ a, p i ≤ δ) (hk : 0 < k) {t : ℕ} (ht : 0 < t) :
    hits p 1 k t ≤ (p a)^2 + δ := by
  have c : (∑ i, p i * p i) ≤ (p a)^2 + δ := by
    apply le_trans (b := ∑ i, ((if i = a then (p a)^2 else 0) + p i * δ))
    · apply sum_le_sum
      intro i _
      by_cases e : i = a
      · subst i; simp [sq,mul_nonneg (hp a).le hd]
      rw [if_neg e,zero_add]
      exact mul_le_mul_of_nonneg_left (tail _ e) (hp i).le
    simp [sum_add_distrib,← sum_mul,hn]
  have step (s : ℕ) : 1 - (p a)^2 - δ ≤ mean p s (fun w => 1 - score p (play 1 k w)) := by
    rw [mean_sub,mean_const hn]
    cases s with
    | zero =>
      simp [mean,avg,chron,play,score]
      linarith [sq_nonneg (p a)]
    | succ s =>
      rw [mean_step]
      simp only [last_score hk,mean_const hn]
      linarith
  have u (s : ℕ) : s * (1 - (p a)^2 - δ) ≤ actual p 1 k s := by
    induction s with
    | zero => simp [actual,mean,avg,chron,misses,total]
    | succ s ih =>
      rw [actual_recur (by decide) hk hn]
      push_cast
      linarith only [ih,step s]
  rw [hits,sub_le_comm,le_div_iff₀ (by positivity : (0:ℝ) < t)]
  linarith only [u t]

/-- Realize an arbitrarily small gap above any specified prediction
threshold, simultaneously for all history lengths at least two. -/
theorem sharp_example {r c : ℝ} (hr : 0 ≤ r) (lt : r < 1) (hc : r^2 < c) :
    ∃ (n : ℕ) (p : Fin n → ℝ) (t : ℕ), (∀ i, 0 < p i) ∧ (∑ i, p i = 1) ∧ 0 < t ∧
      ∀ k : ℕ, 2 ≤ k → r < forecast p 1 k t ∧ hits p 1 k t < c := by
  have root : r < Real.sqrt c := by
    by_contra! h
    nlinarith [Real.sq_sqrt (show 0 ≤ c by nlinarith),Real.sqrt_nonneg c]
  obtain ⟨u,ru,up⟩ := exists_between (lt_min lt root)
  obtain ⟨u1,uc⟩ := lt_min_iff.mp up
  have pu : 0 < u := hr.trans_lt ru
  have gap : 0 < c-u^2 := by
    nlinarith [Real.sq_sqrt (show 0 ≤ c by nlinarith)]
  obtain ⟨t,large⟩ := exists_nat_gt (3/(u-r))
  have diff : 0 < u-r := sub_pos.mpr ru
  have ht : (0:ℝ) < t := lt_trans (by positivity) large
  have room := (div_lt_iff₀ diff).mp large
  obtain ⟨d,huge⟩ := exists_nat_gt (max ((1-u)/(c-u^2)) ((1-u)*t^3))
  obtain ⟨hd,td⟩ := max_lt_iff.mp huge
  have dust : 0 < 1-u := sub_pos.mpr u1
  have pos : (0:ℝ) < d := lt_trans (by positivity) hd
  let δ := (1-u)/d
  have tiny : δ < c-u^2 := (div_lt_iff₀ pos).mpr (by linarith [(div_lt_iff₀ gap).mp hd])
  have rare : δ*t^3 < 1 := by
    unfold δ
    rw [div_mul_eq_mul_div,div_lt_iff₀ pos,one_mul]
    exact td
  have dp : 0 < δ := by unfold δ; positivity
  let p : Fin (d+1) → ℝ := fun i => if i = 0 then u else δ
  have norm : ∑ i, p i = 1 := by
    rw [Fin.sum_univ_succ]
    simp [p,δ]
    field_simp
  have hp : ∀ i, 0 < p i := by intro i; unfold p; split <;> assumption
  have tail : ∀ i ≠ (0 : Fin (d+1)), p i ≤ δ := by intro i h; simp [p,h]
  have h0 : p 0 = u := by simp [p]
  have time : 0 < t := by exact_mod_cast ht
  refine ⟨_,p,t,hp,norm,time,?_⟩
  intro k hk
  constructor
  · have b := Dust.forecast_bound hp norm dp.le tail hk t
    rw [h0] at b
    rw [forecast,lt_sub_comm,div_lt_iff₀ ht]
    linarith only [b,room,rare]
  have h := collision_bound hp norm dp.le tail (by omega : 0 < k) time
  rw [h0] at h
  linarith

def guarantees (k : ℕ) (r : ℝ) : Set ℝ :=
  {c | ∀ (n : ℕ) (p : Fin n → ℝ) (m t : ℕ), (∀ i, 0 < p i) → (∑ i, p i = 1) →
    0 < m → 0 < t → r ≤ forecast p m k t → c ≤ hits p m k t}

/-- Exact minimax curve, with capacity allowed to vary. -/
theorem exact_frontier (hk : 2 ≤ k) {r : ℝ} (hr : 0 ≤ r) (lt : r < 1) :
    IsGreatest (guarantees k r) (r^2) := by
  constructor
  · intro n p m t hp hn hm ht h
    exact (pow_le_pow_left₀ hr h 2).trans
      (hit_square hm (by omega : 0 < k) le_rfl hp hn ht)
  intro c g
  by_contra! high
  obtain ⟨n,p,t,hp,hn,ht,h⟩ := sharp_example hr lt high
  exact not_le_of_gt (h k hk).2 (g n p 1 t hp hn (by decide) ht (h k hk).1.le)

end
end Lru.Exchange

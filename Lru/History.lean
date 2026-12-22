module

public import Lru.Barrier

@[expose] public section

/-! Rank insertion, the gamma envelope, and the transition scale.
No use of an asymptotic characteristic-time approximation. -/
namespace Lru.History
open Finset Real
noncomputable section

def I (z : ℝ) := z - 1 - log z

/-- The per-insertion cost. F is the probability that the new age
is at most the current boundary age t. -/
theorem insertion {p q F M t α : ℝ}
    (hq : 0 ≤ q) (pq : q ≤ p) (ht : 0 ≤ t) (ha : 0 ≤ α)
    (cdf : F ≤ α * (q*t)) (boundary : p*t ≤ M) :
    (p-q)*F ≤ q*(α*M) := by
  apply le_trans (mul_le_mul_of_nonneg_left cdf (sub_nonneg.mpr pq))
  have h : (p-q)*t ≤ M := by linarith [mul_nonneg hq ht]
  linarith [mul_le_mul_of_nonneg_left h (mul_nonneg hq ha)]

theorem insert_sum {A : Type} (s : Finset A) (q loss : A → ℝ) (α M : ℝ)
    (cost : ∀ i ∈ s, loss i ≤ q i * (α*M)) :
    (∑ i ∈ s, q i) + (∑ i ∈ s, loss i) ≤ (∑ i ∈ s, q i)*(1 + α*M) := by
  rw [mul_add,mul_one,Finset.sum_mul]
  exact add_le_add_right (sum_le_sum cost) _

/-- Maximizing over thresholds can be bounded by integrating the
pointwise positive part with an independent gamma draw G. -/
theorem envelope {M y G : ℝ} (hm : 0 ≤ M) (hg : 0 < G) :
    (if G ≤ y then max (M/y-1) 0 else 0) ≤ max (M/G-1) 0 := by
  split
  next h => exact max_le_max (by linarith [div_le_div_of_nonneg_left hm hg h]) le_rfl
  exact le_max_right ..

/-- The gamma moment and Jensen inequality reduce to the displayed
moment inequality. Here Y represents the mean maximum, s the head size. -/
theorem maximum {k : ℕ} {Y z s : ℝ} (hs : 0 < s) (hz : 1 < z)
    (root : (k:ℝ)*I z = log s)
    (moment : exp ((1-1/z)*Y) ≤ s*(1/(1-(1-1/z)))^k) :
    Y ≤ k*z := by
  have zp : 0 < z := by linarith
  have hp : 0 < 1-1/z := sub_pos.mpr ((div_lt_one zp).mpr (by simpa using hz))
  rw [sub_sub_cancel,one_div,one_div,inv_inv] at moment
  have h := log_le_log (exp_pos _) moment
  rw [log_exp,log_mul hs.ne' (by positivity),log_pow,← root] at h
  have eq : (1-1/z)*(k*z) = (k:ℝ)*I z + (k:ℝ)*log z := by
    unfold I; field_simp; ring
  apply le_of_mul_le_mul_left _ hp
  rw [eq,one_div]; exact h

/-- A global enclosure, valid even at the transition K comparable to log m. -/
theorem shape {z : ℝ} (hz : 1 ≤ z) :
    0 ≤ I z ∧ 1 + I z ≤ z ∧ 1 + √(I z) ≤ z ∧ z ≤ (1+√(I z))^2 := by
  have zp : 0 < z := by linarith
  have nn : 0 ≤ I z := by unfold I; linarith [log_le_sub_one_of_pos zp]
  have lo : 1 + I z ≤ z := by unfold I; linarith [log_nonneg hz]
  have sqlo : I z ≤ (z-1)^2 := by
    have h := log_le_sub_one_of_pos (inv_pos.mpr zp)
    rw [log_inv] at h
    have u : z⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hz
    have v : I z ≤ z + z⁻¹ - 2 := by unfold I; linarith
    have e : (z+z⁻¹-2)*z = (z-1)^2 := by field_simp; ring
    nlinarith
  have q := Real.sqrt_pos.mpr zp
  have sr := Real.sq_sqrt zp.le
  have h := log_le_sub_one_of_pos q
  have r : log z = 2 * log (√z) := by
    have t := Real.log_pow (√z) 2
    rw [sr] at t
    simpa using t
  have u : (√z-1)^2 ≤ I z := by unfold I; linarith
  have v : √z ≤ 1 + √(I z) := by
    have f := Real.sq_sqrt nn
    nlinarith [Real.sqrt_nonneg (I z)]
  exact ⟨nn,lo,by nlinarith [Real.sq_sqrt nn],by nlinarith⟩

theorem bounded_iff (z : ℕ → ℝ) (hz : ∀ m, 1 ≤ z m) :
    (∃ C, ∀ m, z m ≤ C) ↔ ∃ C, ∀ m, I (z m) ≤ C := by
  constructor
  · rintro ⟨C,h⟩
    exact ⟨C,fun m => by linarith [(shape (hz m)).2.1,h m]⟩
  rintro ⟨C,h⟩
  refine ⟨(1+√C)^2,fun m => ?_⟩
  exact (shape (hz m)).2.2.2.trans
    (pow_le_pow_left₀ (by positivity) (by linarith [Real.sqrt_le_sqrt (h m)]) 2)

/-- Exact cancellation of the two scale factors in the large-deviation
argument, and the explicit gap needed by the subsequence construction. -/
theorem rate_gap {z e : ℝ} (hz : 0 < z) (he : 0 < e) (ee : e < 1)
    (above : 1+e ≤ (1-e)*z) :
    e^2/(1+e)*I z ≤ I z - I ((1-e)*z) := by
  have p : 0 < 1-e := by linarith
  have h : 1 ≤ z := by nlinarith
  have l := log_le_sub_one_of_pos (inv_pos.mpr p)
  rw [log_inv] at l
  have d : (1-e)⁻¹ ≤ z/(1+e) := by
    rw [inv_eq_one_div,div_le_div_iff₀ p (by linarith)]
    linarith
  have r : e^2/(1+e)*I z ≤ e^2/(1+e)*z :=
    mul_le_mul_of_nonneg_left (by linarith [(shape h).2.1]) (by positivity)
  apply r.trans
  unfold I
  rw [log_mul p.ne' hz.ne']
  have eq : (1-e)⁻¹ - 1 = e*(1-e)⁻¹ := by field_simp; ring
  have eq' : e*z-e*(z/(1+e)) = e^2/(1+e)*z := by field_simp; ring
  linarith [mul_le_mul_of_nonneg_left d he.le]
end
end Lru.History

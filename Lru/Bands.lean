import Lru.Gate
namespace Lru.Price
noncomputable section
open Finset Real Filter Topology
variable {I : Type} [DecidableEq I] [Fintype I]

def Bands (p : I → ℝ) (H : Finset I) (b : ℝ) :=
  ∀ v : Finset I, v ⊆ H → ∀ a : ℝ, 0 < a →
    (∀ i ∈ v, a ≤ p i ∧ p i < 2*a) → (v.card:ℝ) ≤ b
variable {p : I → ℝ} {H : Finset I} {b : ℝ}
omit [Fintype I] [DecidableEq I] in
theorem inverse_sum (hb : 1 ≤ b) (group : Bands p H b)
    (v : Finset I) (sub : v ⊆ H) (a : ℝ) (pa : 0 < a) (low : ∀ i ∈ v, a ≤ p i) :
    ∑ i ∈ v, a/p i ≤ 2*b := by
  classical
  induction v using Finset.strongInductionOn generalizing a with
  | _ v ih =>
    rcases v.eq_empty_or_nonempty with he | ne
    · rw [he,sum_empty]; linarith
    obtain ⟨j,hj,hmin⟩ := v.exists_min_image p ne
    have pj := pa.trans_le (low j hj)
    let l := v.filter (fun i => p i < 2*p j)
    let r := v.filter (fun i => ¬p i < 2*p j)
    have g := group l ((filter_subset ..).trans sub) _ pj (fun i hi =>
      ⟨hmin i (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩)
    have ss : r ⊂ v := ⟨filter_subset ..,fun inc =>
      (mem_filter.mp (inc hj)).2 (by linarith)⟩
    have prev := ih r ss (ss.1.trans sub) (2*p j) (by positivity)
      (fun i hi => not_lt.mp (mem_filter.mp hi).2)
    have sm : ∑ i ∈ l, a/p i ≤ b := by
      calc
        _ ≤ ∑ _i ∈ l, (1:ℝ) := sum_le_sum fun i hi => by
          have h := low i (mem_filter.mp hi).1
          exact (div_le_one (pa.trans_le h)).mpr h
        _ ≤ b := by simpa using g
    have bg : 2 * ∑ i ∈ r, a/p i ≤ 2*b := by
      rw [mul_sum]; apply le_trans _ prev
      apply sum_le_sum
      intro i hi
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith [low j hj]) (pa.trans_le (low i (ss.1 hi))).le
    have eq : (∑ i ∈ l, a/p i) + ∑ i ∈ r, a/p i = ∑ i ∈ v, a/p i :=
      sum_filter_add_sum_filter_not ..
    linarith

omit [Fintype I] [DecidableEq I] in
theorem tail_bound (hb : 1 ≤ b) (group : Bands p H b)
    {q θ : ℝ} (pq : 0 < q) (pt : 0 < θ) (low : ∀ i ∈ H, q ≤ p i)
    (le : 1-exp (-(q*θ)) ≤ ∑ i ∈ H, y p θ i) :
    q*θ ≤ 4*(1+log b)*(1-exp (-(q*θ))) := by
  apply Lru.Entropy.tail_charge (by positivity) hb
  intro h
  apply le.trans
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (inverse_sum hb group H (Subset.refl _) q pq low) (exp_pos _).le)
  rw [sum_mul]
  apply sum_le_sum
  intro i hi
  have pi := pq.trans_le (low i hi)
  rw [div_mul_eq_mul_div,le_div_iff₀ pi]
  have u : p i ≤ q * exp ((p i - q)*θ) := by
    have r := mul_le_mul_of_nonneg_left (add_one_le_exp ((p i-q)*θ)) pq.le
    linarith [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr (low i hi))]
  apply le_trans (mul_le_mul_of_nonneg_left u (exp_pos _).le)
  rw [mul_left_comm,← exp_add,show -p i*θ+(p i-q)*θ = -(q*θ) by ring]

def L (b : ℝ) := 4*(5+log b)

theorem Lpos (hb : 1 ≤ b) : 4 ≤ L b := by unfold L; linarith [log_nonneg hb]

theorem fast {x : ℝ} (hb : 1 ≤ b) (hx : L b < x) :
    x^2 ≤ (1/b)*(1/x)*(exp (x/2)-1) := by
  have px : 0 < x := by linarith [Lpos hb]
  have pb : 0 < b := by linarith
  have a : x ≤ 12*exp (x/12-1) := by linarith [add_one_le_exp (x/12-1)]
  have c := pow_le_pow_left₀ px.le a 3
  rw [mul_pow,← exp_nat_mul,show (↑(3:ℕ):ℝ)*(x/12-1) = x/4-3 by push_cast;ring] at c
  have d : b ≤ exp (x/4-5) := (log_le_iff_le_exp pb).mp (by unfold L at hx;linarith)
  have e := mul_le_mul c d pb.le (by positivity)
  rw [mul_assoc,← exp_add,show x/4-3+(x/4-5)=x/2-8 by ring,exp_sub] at e
  have h8 : 1920 ≤ exp 8 := by
    have z := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/16+1) (add_one_le_exp (1/16:ℝ)) 128
    rw [← exp_nat_mul,show (↑(128:ℕ):ℝ)*(1/16) = 8 by norm_num] at z
    exact le_trans (by norm_num) z
  have f : x^3*b*1920 ≤ 12^3*exp (x/2) := by
    rw [← mul_div_assoc] at e
    exact (mul_le_mul_of_nonneg_left h8 (by positivity)).trans ((le_div_iff₀ (exp_pos 8)).mp e)
  have g : 10 ≤ exp (x/2) := by
    unfold L at hx;linarith [log_nonneg hb,add_one_le_exp (x/2)]
  field_simp
  rw [le_div_iff₀ (by positivity)]
  linarith

def G (p : I → ℝ) (H u : Finset I) (k : ℕ) (t : ℝ) :=
  ∑ i ∈ H, p i ^ 2 * flow p u k t i

theorem boundG (hp : ∀ i, 0 < p i) (hb : 1 ≤ b) (group : Bands p H b)
    (u : Finset I) (k : ℕ) {t : ℝ} (ht : 0 < t) :
    t*G p H u k t ≤ L b * (∑ i, p i * flow p u k t i) +
      2 * (D p u k t - D p u k (t/2))/t := by
  let d := D p u k t - D p u k (t/2)
  have nd : 0 ≤ d := sub_nonneg.mpr (Dmono p hp u k (by positivity) (by linarith))
  have pb : 0 < b := by linarith
  have l := Lpos hb
  let v := H.filter (fun i => L b < p i*t)
  have iv := inverse_sum hb group v (filter_subset ..) (1/t) (by positivity)
    (fun i hi => (div_le_iff₀ ht).mpr (by linarith [(mem_filter.mp hi).2]))
  let z (i : I) := L b * (p i * flow p u k t i)
  let w (i : I) := (1/b*d) * ((1/t)/p i)
  have one (i : I) (hi : i ∈ H) :
      t*(p i^2 * flow p u k t i) ≤ z i + (if L b < p i*t then w i else 0)/t := by
    have nn := flow_pos p hp u k ht.le i
    have pi := hp i
    unfold z
    split
    next high =>
      apply le_add_of_nonneg_of_le (mul_nonneg (by linarith) (by positivity))
      rw [le_div_iff₀ ht]
      have c := mul_le_mul_of_nonneg_right (fast hb high) nn
      rw [mul_assoc _ (exp _ - 1)] at c
      have e := c.trans (mul_le_mul_of_nonneg_left (half p hp u k ht.le i) (by positivity))
      unfold w d
      convert e using 1 <;> ring
    next h =>
      rw [zero_div,add_zero]
      linarith [mul_le_mul_of_nonneg_right (le_of_not_gt h) (mul_nonneg pi.le nn)]
  have a := sum_le_sum one
  have sd (g : I → ℝ) : ∑ i ∈ H, g i / t = (∑ i ∈ H, g i)/t := by simp only [div_eq_mul_inv, sum_mul]
  rw [sum_add_distrib,sd,← sum_filter] at a
  unfold G
  rw [mul_sum]
  apply a.trans
  apply add_le_add
  · rw [mul_sum]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ =>
      mul_nonneg (by linarith) (mul_nonneg (hp i).le (flow_pos p hp u k ht.le i))
  apply div_le_div_of_nonneg_right _ ht.le
  change ∑ i ∈ v, w i ≤ 2 * d
  unfold w
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left iv (by positivity : 0 ≤ 1/b*d)).trans
    (by field_simp; rw [div_le_iff₀ pb]; linarith)
end
end Lru.Price

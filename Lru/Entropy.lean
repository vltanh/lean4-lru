module

public import Lru.Barrier

@[expose] public section

/-! Deterministic and analytic parts of the subset-entropy comparison.
The probabilistic inputs are kept explicit: the age-rank moment and
the concentration bound enter as inequalities, not as axioms. -/
namespace Lru.Entropy
open Real Finset
noncomputable section

/-- Doubled-time distinct-page bound, written in terms of the individual
probabilities of absence y = exp(-p θ). -/
theorem block {I : Type} (head tail : Finset I) (y : I → ℝ) (q : ℝ)
    (unit : ∀ i, 0 ≤ y i ∧ y i ≤ 1)
    (high : ∀ i ∈ head, y i ≤ q) (low : ∀ i ∈ tail, q ≤ y i)
    (bal : ∑ i ∈ head, y i = ∑ i ∈ tail, (1-y i)) :
    (∑ i ∈ tail, (1-y i)) ≤
    (∑ i ∈ head, (1-y i ^ 2)) + (∑ i ∈ tail, (1-y i ^ 2)) - (head.card:ℝ) := by
  have h := sum_le_sum (s:=head) (f:=fun i => 1 - y i + (1-q)*y i)
      (g:=fun i => 1-y i^2) (fun i hi => by
        linarith [mul_le_mul_of_nonneg_right (high i hi) (unit i).1])
  have t := sum_le_sum (s:=tail) (f:=fun i => (1-y i) + q*(1-y i))
      (g:=fun i => 1-y i^2) (fun i hi => by
        linarith [mul_le_mul_of_nonneg_right (low i hi) (sub_nonneg.mpr (unit i).2)])
  rw [sum_add_distrib,← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,bal] at h
  rw [sum_add_distrib,← mul_sum] at t
  linarith

/-- A distribution on B labels with largest normalized weight ≤ 2/B
has entropy at least log(B/2), in natural units. -/
theorem spread {I : Type} (s : Finset I) (p : I → ℝ) (B : ℝ) (bp : 0 < B)
    (pos : ∀ i ∈ s, 0 < p i) (norm : ∑ i ∈ s, p i = 1)
    (small : ∀ i ∈ s, p i ≤ 2/B) :
    log B - log 2 ≤ ∑ i ∈ s, p i * (-log (p i)) := by
  have h : (∑ i ∈ s, p i * (log B - log 2)) = log B - log 2 := by
    rw [← sum_mul,norm,one_mul]
  rw [← h]
  apply sum_le_sum
  intro i hi
  have r := log_le_log (pos i hi) (small i hi)
  rw [log_div (by norm_num) bp.ne'] at r
  exact mul_le_mul_of_nonneg_left (by linarith) (pos i hi).le

theorem exponential_price (x : ℝ) : x ≤ (1+x) * (1-exp (-x)) := by
  have e := mul_le_mul_of_nonneg_right (add_one_le_exp x) (exp_pos (-x)).le
  rw [← exp_add,add_neg_cancel,exp_zero] at e
  linarith

theorem tail_charge {x B : ℝ} (x0 : 0 ≤ x) (hb : 1 ≤ B)
    (grouping : 1 ≤ x → 1-exp (-x) ≤ 2*B*exp (-x)) :
    x ≤ 4 * (1+log B) * (1-exp (-x)) := by
  have p : 0 < B := by linarith
  have l := log_nonneg hb
  have s : 0 ≤ 1-exp (-x) := sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))
  apply le_trans (exponential_price x)
  apply mul_le_mul_of_nonneg_right _ s
  by_cases h : 1 ≤ x
  · have c := mul_le_mul_of_nonneg_right (grouping h) (exp_pos x).le
    rw [mul_assoc (2*B),sub_mul,← exp_add,neg_add_cancel,exp_zero] at c
    have le : exp x ≤ 3*B := by linarith
    have f := log_le_log (exp_pos x) le
    rw [log_exp,log_mul (by norm_num) p.ne'] at f
    linarith [log_le_sub_one_of_pos (show (0:ℝ)<3 by norm_num)]
  linarith

/-- Normalized probability bound at a too-early eviction boundary.
mu is the mean number of head ages beyond half the characteristic time. -/
theorem early {x F mu p : ℝ} (x4 : 4 < x) (f : 1-exp (-x) ≤ F)
    (mean : exp (x/2)*F ≤ mu) (cheb : p*mu ≤ 4) (pn : 0 ≤ p) :
    p ≤ 8 * exp (-(x/2)) := by
  have q := exponential_price x
  have sn : 0 ≤ 1-exp (-x) := sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))
  have half : (1:ℝ)/2 ≤ F := by nlinarith
  have a := mul_le_mul_of_nonneg_left half (exp_pos (x/2)).le
  have b := mul_le_mul_of_nonneg_left (a.trans mean) pn
  rw [exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _)]
  linarith

theorem head_charge {x M W p : ℝ} (x0 : 0 ≤ x) (m0 : 0 ≤ M)
    (small : W ≤ M*x)
    (large : 4 < x → W ≤ M*(2+x*√p))
    (pr : 4 < x → p ≤ 8*exp (-(x/2))) :
    W ≤ 18*M*(1-exp (-x)) := by
  have s : 0 ≤ 1-exp (-x) := sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))
  have e := exponential_price x
  by_cases h : 4 < x
  · have hp : √p ≤ 3*exp (-(x/4)) := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity, (pr h).trans ?_⟩
      rw [mul_pow, sq (exp _), ← exp_add, show -(x/4) + -(x/4) = -(x/2) by ring]
      linarith [exp_pos (-(x/2))]
    have r := mul_le_mul_of_nonneg_left hp x0
    have g := mul_le_mul_of_nonneg_right (add_one_le_exp (x/4)) (exp_pos (-(x/4))).le
    rw [← exp_add, add_neg_cancel,exp_zero] at g
    have b : x*√p ≤ 12 := by linarith [exp_pos (-(x/4))]
    have c : 14 ≤ 18*(1-exp (-x)) := by nlinarith
    apply (large h).trans
    rw [mul_comm 18, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) m0
  apply small.trans
  rw [mul_comm 18,mul_assoc]
  exact mul_le_mul_of_nonneg_left (e.trans (mul_le_mul_of_nonneg_right (by linarith) s)) m0

/-- A finite-horizon reduction. W and x are already scaled by θ.
The constant includes the compulsory misses at initialization. -/
theorem compare {I : Type} (s : Finset I) (x W : I → ℝ) (b M θ N cost opt : ℝ)
    (hb : 0 ≤ b) (hm : 0 ≤ M) (pt : 0 < θ) (nn : 0 ≤ N)
    (lru : (cost-opt)*θ ≤ N * ∑ i ∈ s, (W i+x i))
    (offline : N * (∑ i ∈ s, (1-exp (-x i))) ≤ 6*θ*opt)
    (head : ∀ i ∈ s, W i ≤ 18*M*b*(1-exp (-x i)))
    (tail : ∀ i ∈ s, x i ≤ 4*b*(1-exp (-x i))) :
    cost ≤ (1+6*(18*M+4)*b)*opt := by
  have f : (∑ i ∈ s, (W i+x i)) ≤ ((18*M+4)*b) * ∑ i ∈ s,(1-exp (-x i)) := by
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    linarith [head i hi,tail i hi]
  have u := lru.trans (mul_le_mul_of_nonneg_left f nn)
  have v := mul_le_mul_of_nonneg_left offline (show 0 ≤ (18*M+4)*b by positivity)
  apply le_of_mul_le_mul_right _ pt
  linarith
end
end Lru.Entropy

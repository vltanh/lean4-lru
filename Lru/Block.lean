module

public import Lru.Insertion

@[expose] public section

namespace Lru.Price
noncomputable section
open Finset Real Filter Topology
variable {I : Type} [DecidableEq I] [Fintype I]

/-! A block lower bound with no loss at short horizons or at nonintegral times. -/
theorem concave_steps {v : ℝ} (pv : 0 ≤ v) (lv : v ≤ 1) {n d : ℕ} (h : n ≤ d) :
    (n:ℝ)*(1-v^d) ≤ (d:ℝ)*(1-v^n) := by
  have e : (n:ℝ)*v^n*(1-v) ≤ 1-v^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have w := pow_le_pow_of_le_one pv lv (Nat.le_succ n)
      have m := mul_le_mul_of_nonneg_right w (sub_nonneg.mpr lv)
      push_cast
      rw [pow_succ] at m
      rw [pow_succ]
      linarith only [ih (by omega),mul_le_mul_of_nonneg_left m (Nat.cast_nonneg n),m]
  induction d, h using Nat.le_induction with
  | base => exact le_rfl
  | succ d h ih =>
    have a := mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one pv lv h) (sub_nonneg.mpr lv)
    rw [pow_succ];push_cast
    linarith only [ih,e,mul_le_mul_of_nonneg_left a (Nat.cast_nonneg n)]

variable {p : I → ℝ} (hp : ∀ i, 0 < p i) (hn : ∑ i, p i = 1)
include hn in
theorem observed (n : ℕ) : avg p n distinct = ∑ i, (1-(1-p i)^n) := by
  have e : distinct = fun w : List I => ∑ i, seen i w := by
    funext w
    have h : univ.filter (fun i => i ∈ w) = w.toFinset := by ext; simp
    simp only [distinct,seen,← sum_filter,h,sum_const,nsmul_eq_mul,mul_one]
  rw [e,av_sum]
  simp only [av_seen hn]

include hp hn in
theorem block_exact {k : ℕ} (hk : 0 < k) (n d : ℕ) :
    (n:ℝ)*(avg p d distinct - k) ≤ d*avg p n (OPT hk) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have z := off_nn hp hn hk n
    by_cases step : d=0
    · simp [step,avg,distinct]
      ; nlinarith [Nat.cast_nonneg (α:=ℝ) k,Nat.cast_nonneg (α:=ℝ) n]
    by_cases h : n ≤ d
    · have a : (n:ℝ)*avg p d distinct ≤ d*avg p n distinct := by
        rw [observed hn,observed hn,mul_sum,mul_sum]
        apply sum_le_sum
        intro i _
        have r : p i ≤ 1 := (single_le_sum (f:=p) (fun i _ => (hp i).le) (mem_univ i)).trans hn.le
        exact concave_steps (sub_nonneg.mpr r) (by linarith [hp i]) h
      exact (mul_le_mul_of_nonneg_left (sub_le_self _ (Nat.cast_nonneg _)) (Nat.cast_nonneg _)).trans
        (a.trans (mul_le_mul_of_nonneg_left (av_mono p n _ _ hp (compulsory hk)) (Nat.cast_nonneg _)))
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge h)
    have w := ih m (by omega)
    have v := block_avg hp hn hk d m
    push_cast
    linarith only [w,mul_le_mul_of_nonneg_left v (Nat.cast_nonneg (α:=ℝ) d)]

include hp hn in
theorem real_block {k : ℕ} (hk : 0 < k) (n : ℕ) {t : ℝ} (pt : 0 ≤ t) :
    (n:ℝ)*((∑ i, (1-y p t i))-k) ≤ t*avg p n (OPT hk) := by
  let d := ⌊t⌋₊
  let r := t-(d:ℝ)
  have a : 0 ≤ r := sub_nonneg.mpr (Nat.floor_le pt)
  have b : r ≤ 1 := by unfold r d; linarith [Nat.lt_floor_add_one t]
  have e : (∑ i, (1-y p t i)) ≤ (1-r)*avg p d distinct + r*avg p (d+1) distinct := by
    rw [observed hn,observed hn,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    have pi := hp i
    have u : p i ≤ 1 := (single_le_sum (f:=p) (fun i _ => (hp i).le) (mem_univ i)).trans hn.le
    have m := pow_le_pow_left₀ (sub_nonneg.mpr u) (show 1-p i ≤ exp (-p i) by
      linarith [add_one_le_exp (-p i)]) d
    have q := mul_le_mul m (show 1-p i*r ≤ exp (-p i*r) by linarith [add_one_le_exp (-p i*r)])
      (sub_nonneg.mpr ((mul_le_of_le_one_left a u).trans b)) (by positivity)
    rw [← exp_natCast_mul,← exp_add,show (d:ℝ)* -p i + -p i*r = -p i*t by unfold r;ring] at q
    rw [pow_succ]
    unfold y; linarith only [q]
  have w := block_exact hp hn hk n (d+1)
  push_cast at w
  have eq : t = (d:ℝ)+r := by unfold r;ring
  linarith only [mul_le_mul_of_nonneg_left (block_exact hp hn hk n d) (sub_nonneg.mpr b),
    mul_le_mul_of_nonneg_left w a, mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α:=ℝ) n),
    congrArg (fun s : ℝ => s*avg p n (OPT hk)) eq]

include hp hn in
theorem price_offline {H : Finset I} (hk : 0 < H.card) (n : ℕ)
    (order : ∀ i ∈ H, ∀ j ∉ H, p j ≤ p i)
    {θ : ℝ} (pt : 0 < θ) (bal : ∑ i ∈ H, y p θ i = F p H θ) :
    (n:ℝ)*F p H θ ≤ 2*θ*avg p n (OPT hk) := by
  obtain ⟨a,ha,hmin⟩ := H.exists_min_image p (card_pos.mp hk)
  have dec (i j : I) (le : p j ≤ p i) : y p θ i ≤ y p θ j :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg le) pt.le)
  have e := Lru.Entropy.block H Hᶜ (y p θ) (y p θ a)
    (fun i => ⟨(y01 p hp pt.le i).1.le,(y01 p hp pt.le i).2⟩)
    (fun i hi => dec i a (hmin i hi))
    (fun j hj => dec a j (order a ha j (mem_compl.mp hj))) bal
  have v := real_block hp hn hk n (show 0 ≤ 2*θ by positivity)
  apply le_trans _ v
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have h (i : I) : y p (2*θ) i = y p θ i ^ 2 := by
    unfold y; rw [sq,← exp_add];congr 1;ring
  simp only [h]
  rw [← sum_add_sum_compl H]
  exact e
end
end Lru.Price

module

public import Lru.Barrier
public import Mathlib.Data.Fintype.Option

@[expose] public section

/-! Core learning. We use the expectation operator of a test on the
finite set C of possible cores. No independence between different
tests is needed for the cycle induction. -/
namespace Lru.Learning
noncomputable section
open Finset
variable {A C : Type} [Fintype C] [DecidableEq C]

theorem control_count (m : ℕ) : Fintype.card (Option (Fin m)) = m+1 := by simp

/-- During an active test, subtraction recovers the spare from the known
colour and the current unordered set. Take G to be the additive group
of residues modulo n. -/
theorem recover_spare {G : Type} [AddCommGroup G] [DecidableEq G]
    (s : Finset G) (x : G) (hx : x ∈ s) :
    (∑ i ∈ s, i) - (∑ i ∈ s.erase x, i) = x := by
  rw [sum_erase_eq_sub (f:=fun i => i) hx, sub_sub_cancel]

theorem unique_spare {G : Type} [AddCommGroup G] [DecidableEq G]
    (s : Finset G) (x y : G) (hx : x ∈ s) (hy : y ∈ s)
    (eq : (∑ i ∈ s.erase x, i) = ∑ i ∈ s.erase y, i) : x = y := by
  have a := recover_spare s x hx
  rw [eq,recover_spare s y hy] at a
  exact a.symm

theorem large_spare (s : Finset ℕ) (x n : ℕ) (hx : x ∈ s)
    (eligible : ∀ i ∈ s.erase x, i < n) (y : ℕ) (hy : y ∈ s) (large : n ≤ y) :
    y = x ∧ x ∈ s := by
  refine ⟨?_,hx⟩
  by_contra ne
  exact (not_lt.mpr large) (eligible y (mem_erase.mpr ⟨ne,hy⟩))

def E (T : A → C → C → ℝ) (d : C → ℝ) : List A → C → ℝ
  | [], x => d x
  | a::w, x => ∑ y, T a x y * E T d w y

/-- r is the probability that this test replaces a core member.
q is the fraction of outside mass belonging to the more popular tier.
g and l are expected admissions and removals in this tier. -/
structure Tests (T : A → C → C → ℝ) (d q : C → ℝ) (r : A → C → ℝ) (ε : ℝ) : Prop where
  pos (a x y) : 0 ≤ T a x y
  norm (a x) : ∑ y, T a x y = 1
  stay (a x) : T a x x = 1 - r a x
  change (a x) : 0 ≤ r a x
  share (x) : 0 ≤ q x
  balance (a x) : ∃ g l : ℝ, g = r a x * q x ∧ l ≤ ε ∧
      (∑ y, T a x y * d y) = d x + l - g

variable {T : A → C → C → ℝ} {d q : C → ℝ} {r : A → C → ℝ} {ε : ℝ}

omit [DecidableEq C] in
theorem crude (tests : Tests T d q r ε) (w : List A) (x : C) :
    E T d w x ≤ d x + w.length * ε := by
  induction w generalizing x with
  | nil => simp [E]
  | cons a w ih =>
    rw [E]
    obtain ⟨g,l,hg,hl,eq⟩ := tests.balance a x
    have p : 0 ≤ g := hg ▸ mul_nonneg (tests.change a x) (tests.share x)
    apply le_trans (sum_le_sum (s:=univ)
      (fun y _ => mul_le_mul_of_nonneg_left (ih y) (tests.pos a x y)))
    simp only [mul_add,sum_add_distrib,← sum_mul,tests.norm,eq,List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith

/-- The anchor is a scheduled test for a low page of the initial core.
Earlier replacements and later tests are both charged. In particular
there is no conditioning on having an unchanged core for the full cycle. -/
theorem cycle (tests : Tests T d q r ε) (w : List A) (x : C)
    (u : ℝ) (uq : u ≤ q x) (hit : ∃ a ∈ w, u ≤ r a x * q x) :
    E T d w x ≤ d x + w.length * ε - u := by
  induction w with
  | nil => simp at hit
  | cons a w ih =>
    obtain ⟨g,l,hg,hl,eq⟩ := tests.balance a x
    obtain ⟨t,ht,hu⟩ := hit
    rw [E]
    rcases List.mem_cons.mp ht with e | ht
    · subst t
      apply le_trans (sum_le_sum (s:=univ) fun y _ =>
        mul_le_mul_of_nonneg_left (crude tests w y) (tests.pos a x y))
      simp only [mul_add,sum_add_distrib,← sum_mul,tests.norm,eq,List.length_cons,Nat.cast_add,Nat.cast_one]
      linarith
    have point (y : C) : E T d w y ≤ d y + w.length * ε - if y = x then u else 0 := by
      by_cases e : y = x
      · subst y; rw [ite_eq_left rfl]; exact ih ⟨t,ht,hu⟩
      rw [ite_eq_right e,sub_zero]
      exact crude tests w y
    apply le_trans (sum_le_sum (s:=univ) fun y _ =>
      mul_le_mul_of_nonneg_left (point y) (tests.pos a x y))
    simp only [mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,← sum_mul,tests.norm,eq,
      List.length_cons,Nat.cast_add,Nat.cast_one,mul_ite,mul_zero]
    rw [Fintype.sum_ite_eq',tests.stay]
    linarith [mul_le_mul_of_nonneg_left uq (tests.change a x)]

theorem drift (tests : Tests T d q r ε) (w : List A) (x : C)
    (α : ℝ) (ha : 0 ≤ α) (hit : 0 < d x → ∃ a ∈ w, α*d x ≤ r a x * q x) :
    E T d w x ≤ (1-α)*d x + w.length * ε := by
  by_cases p : 0 < d x
  · obtain ⟨a,h,e⟩ := hit p
    have le : r a x ≤ 1 := by have := tests.pos a x x; rw [tests.stay] at this; linarith
    have uq := e.trans (mul_le_of_le_one_left (tests.share x) le)
    linarith [cycle tests w x (α*d x) uq ⟨a,h,e⟩]
  linarith [crude tests w x,mul_nonpos_of_nonneg_of_nonpos ha (le_of_not_gt p)]

/-- Explicit estimate over a block of cycles. -/
theorem iterate (f : ℕ → ℝ) (a b : ℝ) (pa : 0 < a) (ua : a ≤ 1)
    (pb : 0 ≤ b) (step : ∀ i, f (i+1) ≤ (1-a)*f i+b) (n : ℕ) :
    f n ≤ (1-a)^n*f 0 + b/a := by
  induction n with
  | zero => simp [div_nonneg pb pa.le]
  | succ n ih =>
    apply le_trans (step n)
    have h := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr ua)
    rw [pow_succ]
    have eq : a * (b/a) = b := mul_div_cancel₀ b pa.ne'
    linarith

theorem exponential (a : ℝ) (ha : a ≤ 1) (n : ℕ) :
    (1-a)^n ≤ Real.exp (-(n:ℝ)*a) := by
  have h : 1-a ≤ Real.exp (-a) := by linarith [Real.add_one_le_exp (-a)]
  rw [neg_mul, ← mul_neg, Real.exp_natCast_mul]
  exact pow_le_pow_left₀ (sub_nonneg.mpr ha) h n

/-- The one-step Poisson equation of the spare chain, written in
probability units. A frozen spare stays with probability 1-r, and
otherwise has conditional mean popularity μ. -/
theorem spare_potential (r μ p : ℝ) (pr : 0 < r) :
    (μ-p)/r - ((1-r)*((μ-p)/r) + r*((μ-μ)/r)) = (r-p) - (r-μ) := by
  field_simp; ring


/-- On an epoch with at least 4^j cycles and a fixed test length, both
terms decay geometrically in j. For D=j+1 absorb one factor into c,J. -/
theorem epoch (f : ℕ → ℝ) (h c J u v : ℝ) (j n : ℕ)
    (pj : 0 ≤ J) (pc : 0 < c) (uc : c ≤ 1) (pu : 0 ≤ u)
    (pv : 1/2 ≤ v) (uv : v ≤ 1) (pn : 4^j ≤ n) (f0 : 0 ≤ f 0) (fh : f 0 ≤ h)
    (step : ∀ i, f (i+1) ≤ (1-c*v^j)*f i + J*u^j) :
    f n ≤ h * (Real.exp (-c))^j + (J/c)*(u/v)^j := by
  have vp : 0 < v := by linarith
  have α : c*v^j ≤ 1 :=
    (mul_le_of_le_one_left (pow_nonneg vp.le _) uc).trans (pow_le_one₀ vp.le uv)
  have bound := iterate f (c*v^j) (J*u^j) (by positivity) α (by positivity) step n
  have many : (j:ℝ) ≤ (n:ℝ)*v^j := by
    calc
      _ ≤ (2:ℝ)^j := by exact_mod_cast (Nat.lt_two_pow_self (n:=j)).le
      _ ≤ (4*v)^j := pow_le_pow_left₀ (by norm_num) (by linarith) _
      _ ≤ _ := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast pn) (by positivity)
  have ex : (1-c*v^j)^n ≤ (Real.exp (-c))^j := by
    apply (exponential _ α _).trans
    rw [← Real.exp_natCast_mul,Real.exp_le_exp]
    linarith [mul_le_mul_of_nonneg_right many pc.le]
  apply bound.trans
  rw [show J*u^j/(c*v^j) = J/c*(u/v)^j by rw [div_pow]; field_simp]
  apply add_le_add_left
  rw [mul_comm h]
  exact mul_le_mul ex fh f0 (by positivity)

open Filter Topology in
theorem epoch_limit (f : ℕ → ℕ → ℝ) (h c J u v : ℝ)
    (pj : 0 ≤ J) (pc : 0 < c) (uc : c ≤ 1) (pu : 0 ≤ u)
    (pv : 1/2 ≤ v) (uv : v ≤ 1) (gap : u < v)
    (nn : ∀ j i, 0 ≤ f j i) (fh : ∀ j, f j 0 ≤ h)
    (step : ∀ j i, f j (i+1) ≤ (1-c*v^j)*f j i + J*u^j) :
    Tendsto (fun j => f j (4^j)) atTop (𝓝 0) := by
  have vp : 0 < v := by linarith
  have r := tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos (-c)).le
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos pc))
  have s := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg pu vp.le)
    ((div_lt_one vp).mpr gap)
  have ub := (r.const_mul h).add (s.const_mul (J/c))
  rw [mul_zero,mul_zero,add_zero] at ub
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ub
    (fun j => nn _ _) (fun j => epoch _ h c J u v j _ pj pc uc pu pv uv le_rfl
      (nn _ _) (fh j) (step j))
end
end Lru.Learning

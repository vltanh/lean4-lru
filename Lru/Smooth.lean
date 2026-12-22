module

public import Lru.Entropy
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

/-! A finite Bernoulli transform. We differentiate only finite sums. -/
namespace Lru.Price
noncomputable section
open Finset Real Filter Topology
variable {I : Type} [DecidableEq I]
abbrev Pay (I : Type) := Finset I → ℝ

def y (p : I → ℝ) (t : ℝ) (i : I) := exp (-(p i)*t)
def mix (p : I → ℝ) (t : ℝ) (f : Pay I) : List I → Pay I
  | [], s => f s
  | i::w, s => y p t i * mix p t f w s + (1-y p t i) * mix p t f w (insert i s)

variable (p : I → ℝ) (t : ℝ) (f g : Pay I) (u s : Finset I)
theorem perm {l w : List I} (e : l.Perm w) : mix p t f l = mix p t f w := by
  induction e with
  | nil => rfl
  | cons _ _ ih => funext a; simp only [mix,ih]
  | swap i j l => funext a; simp only [mix,insert_comm j i]; ring
  | trans _ _ i j => exact i.trans j

def B (p : I → ℝ) (t : ℝ) (u : Finset I) (f : Pay I) := mix p t f u.toList
@[simp] theorem emp : B p t ∅ f s = f s := by simp [B,mix]
theorem splitB {i : I} (h : i ∉ u) :
    B p t (insert i u) f s = y p t i * B p t u f s + (1-y p t i) * B p t u f (insert i s) := by
  have e : (insert i u).toList.Perm (i::u.toList) := by
    exact Finset.toList_insert h
  unfold B
  rw [perm p t f e,mix]

omit [DecidableEq I] in
theorem y01 (hp : ∀ i, 0 < p i) {t : ℝ} (ht : 0 ≤ t) (i : I) :
    0 < y p t i ∧ y p t i ≤ 1 :=
  ⟨exp_pos _,exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hp i).le) ht)⟩

theorem monoB (hp : ∀ i, 0 < p i) (ht : 0 ≤ t) (le : ∀ a, f a ≤ g a) :
    B p t u f s ≤ B p t u g s := by
  induction u using Finset.induction_on generalizing s with
  | empty => simpa using le s
  | @insert i u hi ih =>
    rw [splitB p t f _ _ hi,splitB p t g _ _ hi]
    have hy := y01 p hp ht i
    exact add_le_add (mul_le_mul_of_nonneg_left (ih _) hy.1.le)
      (mul_le_mul_of_nonneg_left (ih _) (sub_nonneg.mpr hy.2))

theorem constB (a : ℝ) : B p t u (fun _ => a) s = a := by
  induction u using Finset.induction_on generalizing s with
  | empty => simp
  | @insert i u hi ih => rw [splitB _ _ _ _ _ hi,ih,ih]; ring
theorem subB : B p t u (fun a => f a-g a) s = B p t u f s - B p t u g s := by
  induction u using Finset.induction_on generalizing s with
  | empty => simp
  | @insert i u hi ih =>
    rw [splitB _ _ _ _ _ hi,splitB _ _ f _ _ hi,splitB _ _ g _ _ hi,ih,ih]; ring
theorem mulB (a : ℝ) : B p t u (fun z => a*f z) s = a * B p t u f s := by
  induction u using Finset.induction_on generalizing s with
  | empty => simp
  | @insert i u hi ih =>
    rw [splitB _ _ _ _ _ hi,splitB _ _ f _ _ hi,ih,ih]; ring
theorem sumB {J : Type} (w : Finset J) (F : J → Pay I) :
    B p t u (fun z => ∑ j ∈ w, F j z) s = ∑ j ∈ w, B p t u (F j) s := by
  induction u using Finset.induction_on generalizing s with
  | empty => simp
  | @insert i u hi ih =>
    rw [splitB _ _ _ _ _ hi,ih,ih,mul_sum,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun j _ => (splitB _ _ _ _ _ hi).symm

theorem zeroB : B p 0 u f s = f s := by
  induction u using Finset.induction_on generalizing s with
  | empty => simp
  | @insert i u hi ih => rw [splitB _ _ _ _ _ hi,ih]; simp [y]

theorem shift (i : I) : B p t u (fun z => f (insert i z)) s = B p t u f (insert i s) := by
  induction u using Finset.induction_on generalizing s with
  | empty => simp
  | @insert j u hj ih =>
    rw [splitB _ _ _ _ _ hj,splitB _ _ f _ _ hj,ih,ih,insert_comm i j]

def gen (p : I → ℝ) (u : Finset I) (f : Pay I) (s : Finset I) :=
  ∑ i ∈ u, p i * (f (insert i s)-f s)

theorem derive :
    HasDerivAt (fun r => B p r u f s) (B p t u (gen p u f) s) t := by
  induction u using Finset.induction_on generalizing s with
  | empty => simp [gen,hasDerivAt_const]
  | @insert i u hi ih =>
    have h : HasDerivAt (fun r => y p r i) (y p t i * -p i) t := by
      simpa [y] using ((hasDerivAt_id' t).const_mul (-p i)).exp
    have d := (h.mul (ih s)).add ((h.const_sub 1).mul (ih (insert i s)))
    have e (z : Finset I) :
        B p t u (gen p (insert i u) f) z =
        p i * (B p t u f (insert i z) - B p t u f z) + B p t u (gen p u f) z := by
      unfold gen
      rw [sumB, sum_insert hi, mulB, subB, shift, sumB]
    simp only [splitB p _ _ u _ hi]
    rw [e,e,insert_idem]
    convert d using 1
    ring


theorem tendB (hp : ∀ i, 0 < p i) :
    Tendsto (fun r => B p r u f s) atTop (𝓝 (f (u ∪ s))) := by
  induction u using Finset.induction_on generalizing s with
  | empty => simp
  | @insert i u hi ih =>
    have a : Tendsto (fun r => y p r i) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr (hp i)))
    have r := (a.mul (ih s)).add ((tendsto_const_nhds (x:=(1:ℝ)) |>.sub a).mul (ih (insert i s)))
    simpa only [splitB p _ _ u _ hi,zero_mul,zero_add,sub_zero,one_mul,insert_union,union_insert] using r

theorem incB (hp : ∀ i, 0 < p i) (hf : Monotone f)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    B p a u f s ≤ B p b u f s := by
  induction u using Finset.induction_on generalizing s with
  | empty => simp
  | @insert i u hi ih =>
    rw [splitB _ _ _ _ _ hi,splitB _ _ _ _ _ hi]
    have h : B p b u f s ≤ B p b u f (insert i s) := by
      rw [← shift]
      exact monoB _ _ _ _ _ _ hp (ha.trans hab) fun z => hf (subset_insert i z)
    have e : y p b i ≤ y p a i := exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left hab (neg_nonpos.mpr (hp i).le))
    have hy := y01 p hp ha i
    linarith [mul_nonneg (sub_nonneg.mpr e) (sub_nonneg.mpr h),
      mul_le_mul_of_nonneg_left (ih s) hy.1.le,
      mul_le_mul_of_nonneg_left (ih (insert i s)) (sub_nonneg.mpr hy.2)]

variable [Fintype I]
def E (p : I → ℝ) (t : ℝ) (f : Pay I) := B p t univ f ∅
def P (p : I → ℝ) (f : Pay I) (s : Finset I) := ∑ i, p i * f (insert i s)
theorem single (i : I) :
    E p t f = y p t i * B p t (univ.erase i) f ∅ +
      (1-y p t i) * B p t (univ.erase i) f {i} := by
  unfold E
  conv_lhs => rw [← insert_erase (mem_univ i),splitB _ _ _ _ _ (notMem_erase _ _)]
  rfl
theorem Ederiv (hn : ∑ i, p i = 1) :
    HasDerivAt (fun r => E p r f) (E p t (fun s => P p f s - f s)) t := by
  have eq : gen p univ f = fun s => P p f s - f s := by
    funext s
    simp only [gen,P,mul_sub,sum_sub_distrib,← sum_mul,hn,one_mul]
  rw [← eq]
  exact derive ..

def walks (p : I → ℝ) (f : Pay I) : ℕ → Pay I
  | 0 => f
  | n+1 => P p (walks p f n)

def V (p : I → ℝ) (f : Pay I) (n : ℕ) (s : Finset I) :=
  ∑ j ∈ range n, walks p f j s

theorem Vderiv (hn : ∑ i, p i = 1) (n : ℕ) :
    HasDerivAt (fun r => E p r (V p f n)) (E p t (walks p f n) - E p t f) t := by
  have eq : (fun s => P p (V p f n) s - V p f n s) =
      fun s => walks p f n s - f s := by
    funext s
    unfold P V
    simp only [mul_sum]
    rw [sum_comm]
    have q := sum_range_sub (fun j => walks p f j s) n
    rw [sum_sub_distrib] at q
    simpa only [walks,P] using q
  have d := Ederiv p t (V p f n) hn
  rw [eq] at d
  unfold E at *
  rwa [subB] at d

theorem Vzero (hp : ∀ i, 0 < p i) (hz : f univ = 0) (n : ℕ) :
    Tendsto (fun r => E p r (V p f n)) atTop (𝓝 0) := by
  have h (j : ℕ) : walks p f j univ = 0 := by
    induction j with
    | zero => exact hz
    | succ j ih => simp [walks,P,ih]
  have r := tendB p (V p f n) univ ∅ hp
  simpa [E,V,h] using r

theorem walkpos (hp : ∀ i, 0 < p i) (hf : ∀ s, 0 ≤ f s) (n : ℕ) (s : Finset I) :
    0 ≤ walks p f n s := by
  induction n generalizing s with
  | zero => exact hf s
  | succ n ih => exact sum_nonneg fun i _ => mul_nonneg (hp i).le (ih _)

theorem Enonneg (hp : ∀ i, 0 < p i) (ht : 0 ≤ t) (hf : ∀ s, 0 ≤ f s) :
    0 ≤ E p t f := by
  exact (constB p t univ ∅ 0).symm.le.trans (monoB p t _ f _ _ hp ht hf)

end
end Lru.Price

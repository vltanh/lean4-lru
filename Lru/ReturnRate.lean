module

public import Lru.Returns

@[expose] public section

namespace Lru.Price.Two
noncomputable section
open Finset
open scoped Classical
variable {I : Type} [DecidableEq I] [Fintype I]

def reward (p : I → ℝ) (w : List I) : ℝ := ∑ i, p i * bonus i w
def charge (p : I → ℝ) (w : List I) : ℝ := ∑ x, p x * step x w
def gain (p : I → ℝ) (w : List I) : ℝ := ∑ x, p x * reward p (x::w)
def pairs (p : I → ℝ) (b : I) := ∑ a, p a * (if a=b then 0 else 1-p b-p a)
def rate (p : I → ℝ) (b : I) := pairs p b / (1-p b)

variable {p : I → ℝ} (hp : ∀ i, 0 < p i) (hn : ∑ i, p i = 1)

omit [DecidableEq I] in
include hp hn in
theorem unit (i : I) : p i ≤ 1 := by
  rw [← hn]
  exact single_le_sum (f:=p) (fun j _ => (hp j).le) (mem_univ i)

include hp hn in
theorem two_le {a b : I} (ne : a ≠ b) : p a + p b ≤ 1 := by
  have h := sum_le_sum_of_subset_of_nonneg (f:=p) (subset_univ ({a,b}:Finset I))
    (fun i _ _ => (hp i).le)
  simpa [ne,hn] using h

include hp hn in
theorem bounded (b : I) : 0 ≤ pairs p b ∧ pairs p b ≤ (1-p b)^2 := by
  have h : pairs p b + ∑ i ∈ univ.erase b, p i ^ 2 = (1-p b)^2 := by
    unfold pairs
    rw [← sum_erase_add _ _ (mem_univ b),ite_eq_left rfl,mul_zero,add_zero,← sum_add_distrib]
    have t : ∑ i ∈ univ.erase b, p i = 1-p b :=
      eq_sub_of_add_eq ((sum_erase_add _ _ (mem_univ b)).trans hn)
    calc
      _ = ∑ i ∈ univ.erase b, p i*(1-p b) := sum_congr rfl (fun i hi => by
        rw [ite_eq_right (mem_erase.mp hi).1];ring)
      _ = _ := by rw [← sum_mul,t,sq]
  constructor
  · apply sum_nonneg
    intro i _
    apply mul_nonneg (hp i).le
    split
    · exact le_rfl
    next ne => linarith only [two_le hp hn ne]
  exact le_of_add_le_of_nonneg_left h.le (sum_nonneg fun _ _ => sq_nonneg _)

include hp hn in
theorem refund_le (w : List I) : reward p w ≤ pending w := by
  calc
    _ ≤ ∑ i, p i * pending w := sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (bonus_le i w) (hp i).le
    _ = _ := by rw [← sum_mul,hn,one_mul]

include hn in
theorem initial (b : I) : charge p [b] = 1-p b ∧ gain p [b] = 1-p b := by
  have e : ∑ i, p i*(if i ≠ b then (1:ℝ) else 0) = 1-p b := by
    rw [← sum_erase_add _ _ (mem_univ b)]
    simp only [ne_eq,not_true_eq_false,ite_false,mul_zero,add_zero]
    refine (sum_congr rfl (g:=p) (fun i hi => by simp [(mem_erase.mp hi).1])).trans ?_
    exact eq_sub_of_add_eq ((sum_erase_add _ _ (mem_univ b)).trans hn)
  constructor
  · simpa [charge,step,outside,other] using e
  unfold gain
  apply Eq.trans _ e
  apply sum_congr rfl
  intro i _
  by_cases h : i=b <;> simp [h,reward,bonus,back,other,pending,marked,outside,safe,ready,hn]

include hn in
theorem fixed {a b : I} (ne : a ≠ b) (w : List I) :
    charge p (b::a::w) = 1-p b-p a := by
  have t (i : I) : p i*step i (b::a::w) =
      p i - (if i=b then p i else 0) - (if i=a then p i else 0) := by
    by_cases h : i=b
    · simp [h,step,outside,Ne.symm ne]
    by_cases g : i=a
    · simp [g,step,outside,other,ne]
    simp [step,outside,other,ne,h,g,Ne.symm g]
  unfold charge
  simp only [t,sum_sub_distrib,hn,sum_ite_eq',mem_univ,ite_true]

theorem repeat_eq (p : I → ℝ) (b : I) (w : List I) :
    charge p (b::b::w) = charge p (b::w) ∧ gain p (b::b::w) = gain p (b::w) := by
  have h (x : I) : outside x (b::b::w) = outside x (b::w) := by
    simp [outside, other]
  have s : safe (b::b::w) = safe (b::w) := by simp [safe, ready]
  have a (i : I) : back i (b::b::w) = back i (b::w) := by simp [back, other]
  constructor
  · unfold charge
    apply sum_congr rfl
    intro x _
    by_cases hx : outside x (b::w) <;> simp [step, h, hx]
  unfold gain reward
  apply sum_congr rfl
  intro x _
  apply congrArg (p x * ·)
  apply sum_congr rfl
  intro i _
  by_cases hi : back i (b::w) <;> by_cases hx : outside x (b::w) <;>
    by_cases hs : safe (b::w) <;> simp [bonus, pending, marked, a, s, h, hi, hx, hs]

theorem return_eq (p : I → ℝ) {a b : I} (ne : a ≠ b) (w : List I) :
    gain p (b::a::w) = (if starts b w then p b else 0)*charge p (b::a::w) := by
  unfold gain charge
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  have eq : reward p (x::b::a::w) = p b*(if starts b w then step x (b::a::w) else 0) := by
    unfold reward
    have v (i : I) : p i * bonus i (x::b::a::w) =
        if i=b then p i*(if starts b w then step x (b::a::w) else 0) else 0 := by
      by_cases h : i=b <;> by_cases g : starts b w <;>
        simp [bonus,back,other,ne,h,pending,marked,safe,ready,g,step]
    simp only [v,sum_ite_eq',mem_univ,ite_true]
  rw [eq]
  split <;> ring

include hp hn in
theorem gain_fixed {a b : I} (ne : a ≠ b) (n : ℕ) :
    (p b)^2*(1-p b-p a) ≤ avg p n (fun w => gain p (b::a::w)) := by
  have l := two_le hp hn ne
  have z : 0 ≤ 1-p b-p a := by linarith
  have m : p b ≤ avg p n (fun w => if starts b w then p b / p b else 0) := by
    cases n with
    | zero => simpa [avg,starts,(hp b).ne'] using unit hp hn b
    | succ n =>
      rw [avg]
      apply le_of_eq
      symm
      rw [sum_eq_single_of_mem b (mem_univ _)]
      · simp [starts,(hp b).ne',av_const p n hn]
      intro i _ h
      simp [starts,h,av_const p n hn]
  have t : (fun w => gain p (b::a::w)) = fun w =>
      (p b*(1-p b-p a))*(if starts b w then p b / p b else 0) := by
    funext w
    rw [return_eq p ne,fixed hn ne,div_self (hp b).ne'];split <;> ring
  rw [t,av_mul]
  exact (show (p b)^2*(1-p b-p a)=p b*(1-p b-p a)*p b by ring).le.trans
    (mul_le_mul_of_nonneg_left m (mul_nonneg (hp b).le z))

include hp hn in
theorem history (b : I) (lt : p b < 1) (n : ℕ) {d : ℝ} (ld : d ≤ 1) :
    d * avg p n (fun w => charge p (b::w)) + ((p b)^2-d)*rate p b ≤
      avg p n (fun w => gain p (b::w)) := by
  have pos := hp b
  have e : (1-p b)*rate p b = pairs p b := mul_div_cancel₀ _ (sub_pos.mpr lt).ne'
  induction n with
  | zero =>
    rw [avg,avg,(initial hn b).1,(initial hn b).2]
    have h : rate p b ≤ 1-p b := (div_le_iff₀ (sub_pos.mpr lt)).mpr (by
      simpa [sq] using (bounded hp hn b).2)
    have z := div_nonneg (bounded hp hn b).1 (sub_pos.mpr lt).le
    change 0 ≤ rate p b at z
    have u : (p b)^2 ≤ 1 := by nlinarith
    linarith only [mul_nonneg (sub_nonneg.mpr ld) (sub_nonneg.mpr h),
      mul_le_mul_of_nonneg_right u z]
  | succ n ih =>
    have one (a : I) :
        d * avg p n (fun w => charge p (b::a::w)) +
          (if a=b then ((p b)^2-d)*rate p b else 0) +
          ((p b)^2-d)*(if a=b then 0 else 1-p b-p a) ≤
          avg p n (fun w => gain p (b::a::w)) := by
      by_cases ne : a=b
      · subst a
        simp only [ite_true,mul_zero,add_zero,(repeat_eq p b _).1,(repeat_eq p b _).2]
        exact ih
      simp only [ite_eq_right ne,add_zero,fixed hn ne,av_const p n hn]
      linarith only [gain_fixed hp hn ne n]
    have g := sum_le_sum (s:=univ) (fun a _ => mul_le_mul_of_nonneg_left (one a) (hp a).le)
    simp only [mul_add,sum_add_distrib,mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true] at g
    rw [avg,avg]
    have u : (∑ a, p a * (d * avg p n (fun w => charge p (b::a::w)))) =
        d * ∑ a, p a * avg p n (fun w => charge p (b::a::w)) := by
      rw [mul_sum];exact sum_congr rfl fun _ _ => by ring
    have v : (∑ a, if a=b then 0 else p a*(((p b)^2-d)*(1-p b-p a))) =
        ((p b)^2-d)*pairs p b := by
      unfold pairs;rw [mul_sum];apply sum_congr rfl
      intro a _; split <;> ring
    rw [u,v] at g
    linarith only [g,congrArg (fun t => ((p b)^2-d)*t) e]
end
end Lru.Price.Two

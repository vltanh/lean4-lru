module

public import Lru.Wait

@[expose] public section

namespace Lru.Price
noncomputable section
open Finset Real Filter Topology
variable {I : Type} [DecidableEq I] [Fintype I]
namespace Split
variable (S : Finset I)

variable {p : I → ℝ} (hp : ∀ i, 0 < p i) (hn : ∑ i, p i = 1)
omit [DecidableEq I] in
include hn in
theorem advance (n : ℕ) (f : List I → ℝ) (g : I → List I → ℝ)
    (step : ∀ i w, f (i::w)=f w+g i w) :
    avg p (n+1) f = avg p n f + ∑ i, p i*avg p n (g i) := by
  rw [avg];simp only [step,av_add,mul_add,sum_add_distrib,← sum_mul,hn,one_mul]

include hp hn in
theorem extra_cost (n : ℕ) : avg p n (extra S) ≤ n*changes p S*factor p S := by
  induction n with
  | zero => simp [avg,extra]
  | succ n ih =>
    rw [advance hn n _ (fun i w => if i ∈ S then 0 else doubleHit S i w)
      (fun i w => by rw [extra])]
    have step : (∑ i, p i*avg p n (fun w => if i ∈ S then 0 else doubleHit S i w)) ≤
        changes p S * factor p S := by
      rw [← sum_add_sum_compl S]
      rw [sum_eq_zero (s:=S) (by intro i hi;simp [hi,av_const p n hn]),zero_add]
      unfold factor;rw [mul_sum]
      apply sum_le_sum
      intro i hi
      simp only [ite_eq_right (mem_compl.mp hi)]
      apply (mul_le_mul_of_nonneg_left (double_cost S hp hn (mem_compl.mp hi) n) (hp i).le).trans
      rw [mul_div_cancel₀ _ (hp i).ne',mul_one_div]
    push_cast; linarith only [step,ih]

include hp hn in
theorem bad_step (n : ℕ) :
    (∑ y, p y*avg p n (fun w => if y ∈ S then bad S y w else 0)) ≤
      changes p S * factor p S + ∑ i ∈ Sᶜ, mass p S * avg p n (blind S i) := by
  rw [← sum_add_sum_compl S,sum_eq_zero (s:=Sᶜ) (by
    intro i hi;simp [mem_compl.mp hi,av_const p n hn]),add_zero]
  have bd : (∑ i ∈ Sᶜ, mass p S * avg p n (blind S i)) =
      ∑ y ∈ S, p y * ∑ i ∈ Sᶜ, avg p n (blind S i) := by
    rw [← mul_sum,← sum_mul];rfl
  unfold changes
  rw [bd,sum_mul,← sum_add_distrib]
  apply sum_le_sum
  intro y hy
  simp only [ite_eq_left hy,bad,av_sum,loss,av_add,sum_add_distrib,mul_add]
  apply add_le_add_left
  unfold factor
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro i hi
  apply (mul_le_mul_of_nonneg_left (near_cost S hp hn hy (mem_compl.mp hi) n) (hp y).le).trans
  exact le_of_eq (by ring)

def scale (p : I → ℝ) (A : Finset I) := mass p A * factor p A
include hp in
theorem scale_nn : 0 ≤ scale p S :=
  mul_nonneg (mass_nn S hp) (sum_nonneg fun i _ => (one_div_pos.mpr (hp i)).le)

include hp hn in
theorem base_step (pos : 0 < mass p S) (n : ℕ) :
    changes p S*factor p S + (∑ i ∈ Sᶜ, mass p S * avg p n (cold i)) ≤
      scale p S * ∑ i, p i*avg p n (charge S i) := by
  rw [← sum_add_sum_compl S,mul_add]
  apply add_le_add
  · have t : changes p S / mass p S ≤ ∑ i ∈ S, p i*avg p n (charge S i) := by
      unfold changes;rw [div_eq_mul_inv,sum_mul]
      apply sum_le_sum
      intro i hi
      rw [mul_assoc,← div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (change_cost S hp hn pos hi n) (hp i).le
    apply le_trans _ (mul_le_mul_of_nonneg_left t (scale_nn S hp))
    unfold scale;exact le_of_eq (by field_simp)
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  have v : mass p S ≤ scale p S * p i := by
    have a : 1/p i ≤ factor p S := single_le_sum (f:=fun i => 1/p i)
      (fun j _ => (one_div_pos.mpr (hp j)).le) hi
    have b := (div_le_iff₀ (hp i)).mp a
    unfold scale;rw [mul_assoc];exact le_mul_of_one_le_right pos.le b
  rw [show charge S i = cold i by funext w;simp [charge,cold,mem_compl.mp hi],← mul_assoc]
  apply mul_le_mul_of_nonneg_right v
  rw [← av_const p n hn 0]
  apply av_mono p n _ _ hp
  intro w; unfold cold;split <;> norm_num

include hp hn in
theorem both_costs (pos : 0 < mass p S) (n : ℕ) :
    n*changes p S*factor p S ≤ scale p S * avg p n (base S) ∧
    avg p n (discount S) + (∑ i ∈ Sᶜ, avg p n (blind S i)) ≤ scale p S * avg p n (base S) := by
  induction n with
  | zero => simp [avg,base,discount,blind]
  | succ n ih =>
    rw [advance hn n _ (charge S) (fun i w => by rw [base]),
      advance hn n _ (fun i w => if i ∈ S then bad S i w else 0) (fun i w => by rw [discount])]
    have b := base_step S hp hn pos n
    have d := bad_step S hp hn n
    have recu := sum_congr (s₁:=Sᶜ) rfl (fun i _ => blind_rec S hn i n)
    simp only [sum_add_distrib] at recu
    have z : 0 ≤ ∑ i ∈ Sᶜ, mass p S * avg p n (cold i) := sum_nonneg fun i _ =>
      mul_nonneg pos.le (by rw [← av_const p n hn 0]
                            apply av_mono p n _ _ hp
                            intro w; unfold cold;split <;> norm_num)
    push_cast
    constructor
    · linarith only [b,z,ih.1]
    · linarith only [b,d,recu,ih.2]

include hp hn in
theorem compare {k : ℕ} (size : (Sᶜ).card+1=k) (hk : 0 < k)
    (pos : 0 < mass p S) (n : ℕ) {r : ℝ} (pr : 0 ≤ r)
    (bound : (2+r)*(mass p S * factor p S) ≤ r) :
    avg p n (LRU k) ≤ (1+r)*avg p n (OPT hk) := by
  have a := av_mono p n _ _ hp (upper S size)
  have b := av_mono p n _ _ hp (lower S size hk)
  rw [av_add] at a b
  obtain ⟨e,d⟩ := both_costs S hp hn pos n
  have z : 0 ≤ ∑ i ∈ Sᶜ, avg p n (blind S i) := sum_nonneg fun i _ => by
    rw [← av_const p n hn 0];exact av_mono p n _ _ hp (blind_nn S i)
  have m := mul_le_mul_of_nonneg_right bound (show 0 ≤ avg p n (base S) by
    rw [← av_const p n hn 0]
    apply av_mono p n _ _ hp
    intro w
    induction w with
    | nil => exact le_rfl
    | cons i w ih =>
      rw [base];exact add_nonneg ih (by unfold charge; split_ifs <;> norm_num))
  have x := extra_cost S hp hn n
  unfold scale at e d
  linarith only [a,b,d,e,x,m,z,mul_le_mul_of_nonneg_left b pr,
    mul_le_mul_of_nonneg_left d pr,mul_nonneg pr z]

end Split
end
end Lru.Price

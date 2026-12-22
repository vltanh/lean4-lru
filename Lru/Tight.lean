module

public import Lru.Sparse

@[expose] public section

namespace Lru.Price.Split
noncomputable section
open Finset
variable {I : Type} [DecidableEq I] [Fintype I] (S : Finset I)
variable {p : I → ℝ} (hp : ∀ i, 0 < p i) (hn : ∑ i, p i = 1)

def weights (p : I → ℝ) (A : Finset I) := ∑ i ∈ Aᶜ, 1/(p i + mass p A)

include hp hn in
theorem race_tight {i : I} (hi : i ∉ S) (f : I → List I → ℝ) {c : ℝ} (pc : 0 ≤ c)
    (bound : ∀ m, ∑ x ∈ S, p x * avg p m (f x) ≤ c) (n : ℕ) :
    avg p n (race S i f) ≤ c/(p i+mass p S) := by
  have pi := hp i
  have ps := mass_nn S hp
  apply stop (insert i S) hp hn _ _ (by rw [race];positivity) _ _ n
  · intro x hx w
    simp only [mem_insert,not_or] at hx
    rw [race,ite_eq_right hx.1,ite_eq_right hx.2]
  intro m
  rw [sum_insert hi,show (fun w => race S i f (i::w))=(fun _ => (0:ℝ)) by funext; simp [race],
    av_const p m hn,mul_zero,zero_add]
  have e : ∑ x ∈ S, p x * avg p m (fun w => race S i f (x::w)) =
      ∑ x ∈ S, p x * avg p m (f x) := by
    apply sum_congr rfl
    intro x hx
    have ne : x ≠ i := by rintro rfl;contradiction
    simp [race,hx,ne]
  rw [e]
  apply (bound m).trans
  rw [mass,sum_insert hi]
  exact le_of_eq (mul_div_cancel₀ _ (show p i + mass p S ≠ 0 by positivity)).symm

include hp hn in
theorem double_tight {i : I} (hi : i ∉ S) (n : ℕ) :
    avg p n (doubleHit S i) ≤ (changes p S / p i)/(p i + mass p S) := by
  apply race_tight S hp hn hi _ (div_nonneg (changes_nn S hp) (hp i).le) _ n
  intro m
  unfold changes
  simp only [div_eq_mul_inv,sum_mul]
  apply sum_le_sum
  intro x _
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (found_cost _ hp hn (fun e => hi (mem_erase.mp e).2) m) (hp _).le

include hp hn in
theorem near_tight {y i : I} (hy : y ∈ S) (hi : i ∉ S) (n : ℕ) :
    avg p n (near S y i) ≤ mass p (S.erase y)/(p i + mass p S) := by
  apply race_tight S hp hn hi _ (mass_nn _ hp) _ n
  intro m
  rw [← sum_erase_add _ _ hy]
  simp only [av_const p m hn,ite_true,mul_zero,add_zero]
  exact le_of_eq (sum_congr rfl (fun x hx => by simp [(mem_erase.mp hx).1]))

include hp hn in
theorem tighter_extra (n : ℕ) : avg p n (extra S) ≤ n*changes p S*weights p S := by
  induction n with
  | zero => simp [avg,extra]
  | succ n ih =>
    rw [advance hn n _ (fun i w => if i ∈ S then 0 else doubleHit S i w)
      (fun i w => by rw [extra])]
    have step : (∑ i, p i*avg p n (fun w => if i ∈ S then 0 else doubleHit S i w)) ≤
        changes p S * weights p S := by
      rw [← sum_add_sum_compl S]
      rw [sum_eq_zero (s:=S) (by intro i hi;simp [hi,av_const p n hn]),zero_add]
      unfold weights;rw [mul_sum]
      apply sum_le_sum
      intro i hi
      simp only [ite_eq_right (mem_compl.mp hi)]
      apply (mul_le_mul_of_nonneg_left (double_tight S hp hn (mem_compl.mp hi) n) (hp i).le).trans
      rw [← mul_div_assoc,mul_div_cancel₀ _ (hp i).ne',mul_one_div]
    push_cast; linarith only [step,ih]

include hp hn in
theorem tighter_bad (n : ℕ) :
    (∑ y, p y*avg p n (fun w => if y ∈ S then bad S y w else 0)) ≤
      changes p S * weights p S + ∑ i ∈ Sᶜ, mass p S * avg p n (blind S i) := by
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
  unfold weights
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro i hi
  apply (mul_le_mul_of_nonneg_left (near_tight S hp hn hy (mem_compl.mp hi) n) (hp y).le).trans
  exact le_of_eq (by ring)


include hp hn in
theorem compare_tight {k : ℕ} (size : (Sᶜ).card+1=k) (hk : 0 < k)
    (pos : 0 < mass p S) (n : ℕ) {h : ℝ} (ph : 0 ≤ h) (lh : h ≤ 1)
    (bound : (2+h)*(mass p S * weights p S) ≤ h) :
    avg p n (LRU k) ≤ (1+h)*avg p n (OPT hk) := by
  have u (i : I) (hi : i ∈ Sᶜ) : (1+h)*mass p S ≤ h*p i := by
    have t : 1/(p i+mass p S) ≤ weights p S :=
      single_le_sum (f:=fun j => 1/(p j+mass p S))
        (fun j _ => (one_div_pos.mpr (add_pos (hp j) pos)).le) hi
    have m := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left t pos.le)
      (show 0 ≤ 2+h by linarith)).trans bound
    rw [mul_one_div,← mul_div_assoc,div_le_iff₀ (add_pos (hp i) pos)] at m
    linarith only [m,mul_le_mul_of_nonneg_right lh pos.le]
  have t (m : ℕ) :
      (2+h)*(changes p S * weights p S) +
        (1+h)*(∑ i ∈ Sᶜ, mass p S * avg p m (cold i)) ≤
        h * ∑ i, p i*avg p m (charge S i) := by
    rw [← sum_add_sum_compl S,mul_add]
    apply add_le_add
    · have l : changes p S / mass p S ≤ ∑ i ∈ S, p i*avg p m (charge S i) := by
        unfold changes;rw [div_eq_mul_inv,sum_mul]
        apply sum_le_sum
        intro i hi
        rw [mul_assoc,← div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left (change_cost S hp hn pos hi m) (hp i).le
      apply le_trans _ (mul_le_mul_of_nonneg_left l ph)
      rw [← mul_div_assoc,le_div_iff₀ pos]
      linarith only [mul_le_mul_of_nonneg_right bound (changes_nn S hp)]
    rw [mul_sum,mul_sum]
    apply sum_le_sum
    intro i hi
    rw [show charge S i = cold i by funext w;simp [charge,cold,mem_compl.mp hi],← mul_assoc,← mul_assoc]
    apply mul_le_mul_of_nonneg_right (u i hi)
    rw [← av_const p m hn 0]
    apply av_mono p m _ _ hp
    intro w; unfold cold;split <;> norm_num
  have all : n*changes p S*weights p S + (1+h)*(avg p n (discount S) +
      ∑ i ∈ Sᶜ, avg p n (blind S i)) ≤ h*avg p n (base S) := by
    induction n with
    | zero => simp [avg,base,discount,blind]
    | succ m ih =>
      rw [advance hn m (base S) (charge S) (fun i w => by rw [base]),
        advance hn m (discount S) (fun i w => if i ∈ S then bad S i w else 0) (fun i w => by rw [discount])]
      have recu := sum_congr (s₁:=Sᶜ) rfl (fun i _ => blind_rec S hn i m)
      simp only [sum_add_distrib] at recu
      push_cast
      linarith only [ih,t m,mul_le_mul_of_nonneg_left (tighter_bad S hp hn m)
        (show 0 ≤ 1+h by linarith),congrArg (fun x => (1+h)*x) recu]
  have a := av_mono p n _ _ hp (upper S size)
  have b := av_mono p n _ _ hp (lower S size hk)
  rw [av_add] at a b
  have z : 0 ≤ ∑ i ∈ Sᶜ, avg p n (blind S i) := sum_nonneg fun i _ => by
    rw [← av_const p n hn 0];exact av_mono p n _ _ hp (blind_nn S i)
  have l : 0 ≤ 1+h := by linarith
  linarith only [a,mul_le_mul_of_nonneg_left b l,all,tighter_extra S hp hn n,mul_nonneg l z]

end
end Lru.Price.Split

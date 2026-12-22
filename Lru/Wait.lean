module

public import Lru.Slow

@[expose] public section

namespace Lru.Price
noncomputable section
open Finset Real Filter Topology
variable {I : Type} [DecidableEq I] [Fintype I]
namespace Split
variable (S : Finset I)

def mass (p : I → ℝ) (A : Finset I) := ∑ i ∈ A, p i
def changes (p : I → ℝ) (A : Finset I) := ∑ i ∈ A, p i*mass p (A.erase i)
def factor (p : I → ℝ) (A : Finset I) := ∑ i ∈ Aᶜ, 1/p i
variable {p : I → ℝ} (hp : ∀ i, 0 < p i) (hn : ∑ i, p i = 1)
omit [Fintype I] [DecidableEq I] in
include hp in
theorem mass_nn : 0 ≤ mass p S := sum_nonneg fun i _ => (hp i).le
omit [Fintype I] in
include hp in
theorem changes_nn : 0 ≤ changes p S := sum_nonneg fun _ _ => mul_nonneg (hp _).le (mass_nn _ hp)

include hp hn in
theorem stop (f : List I → ℝ) (c : ℝ) (init : f [] ≤ c)
    (skip : ∀ x ∉ S, ∀ w, f (x::w)=f w)
    (hit : ∀ m, ∑ x ∈ S, p x * avg p m (fun w => f (x::w)) ≤ mass p S*c)
    (n : ℕ) : avg p n f ≤ c := by
  induction n with
  | zero => exact init
  | succ n ih =>
    rw [avg,← sum_add_sum_compl S]
    have b : ∑ x ∈ Sᶜ, p x*avg p n (fun w => f (x::w)) ≤ ∑ x ∈ Sᶜ, p x*c := by
      apply sum_le_sum
      intro x hx
      rw [funext (skip _ (mem_compl.mp hx))]
      exact mul_le_mul_of_nonneg_left ih (hp x).le
    apply (add_le_add (hit n) b).trans
    unfold mass
    rw [← sum_mul,← add_mul,sum_add_sum_compl,hn,one_mul]

include hp hn in
theorem race_cost {i : I} (hi : i ∉ S) (f : I → List I → ℝ) {c : ℝ} (pc : 0 ≤ c)
    (bound : ∀ m, ∑ x ∈ S, p x * avg p m (f x) ≤ c) (n : ℕ) :
    avg p n (race S i f) ≤ c/p i := by
  have pi := hp i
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
  have v : p i ≤ mass p (insert i S) := single_le_sum (f:=p)
    (fun j _ => (hp j).le) (mem_insert_self _ _)
  apply le_trans _ (mul_le_mul_of_nonneg_right v (show 0 ≤ c/p i by positivity))
  rw [mul_div_cancel₀ _ pi.ne']

include hp hn in
theorem found_cost {i : I} (hi : i ∉ S) (n : ℕ) :
    avg p n (found S i) ≤ mass p S / p i := by
  apply race_cost S hp hn hi _ (mass_nn S hp) _ n
  intro m
  simp only [av_const p m hn,mul_one,mass,le_refl]

include hp hn in
theorem double_cost {i : I} (hi : i ∉ S) (n : ℕ) :
    avg p n (doubleHit S i) ≤ (changes p S / p i)/p i := by
  apply race_cost S hp hn hi _ (div_nonneg (changes_nn S hp) (hp i).le) _ n
  intro m
  unfold changes
  simp only [div_eq_mul_inv,sum_mul]
  apply sum_le_sum
  intro x _
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (found_cost _ hp hn (fun e => hi (mem_erase.mp e).2) m) (hp _).le

include hp hn in
theorem near_cost {y i : I} (hy : y ∈ S) (hi : i ∉ S) (n : ℕ) :
    avg p n (near S y i) ≤ mass p (S.erase y)/p i := by
  apply race_cost S hp hn hi _ (mass_nn _ hp) _ n
  intro m
  rw [← sum_erase_add _ _ hy]
  simp only [av_const p m hn,ite_true,mul_zero,add_zero]
  exact le_of_eq (sum_congr rfl (fun x hx => by simp [(mem_erase.mp hx).1]))

include hn in
theorem blind_rec (i : I) (n : ℕ) :
    avg p (n+1) (blind S i) + mass p S * avg p n (blind S i) =
      avg p n (blind S i) + mass p S * avg p n (cold i) := by
  have a : mass p S + mass p Sᶜ = 1 := (sum_add_sum_compl _ _).trans hn
  rw [avg,← sum_add_sum_compl S]
  have e : (∑ x ∈ S, p x*avg p n (fun w => blind S i (x::w))) = mass p S*avg p n (cold i) := by
    unfold mass;rw [sum_mul];exact sum_congr rfl fun x hx => by simp [blind,hx]
  have d : (∑ x ∈ Sᶜ, p x*avg p n (fun w => blind S i (x::w))) = mass p Sᶜ*avg p n (blind S i) := by
    unfold mass;rw [sum_mul];exact sum_congr rfl fun x hx => by simp [blind,mem_compl.mp hx]
  rw [e,d]
  linarith only [congrArg (fun x : ℝ => x * avg p n (blind S i)) a]

include hp hn in
theorem change_cost (pos : 0 < mass p S) {y : I} (hy : y ∈ S) (n : ℕ) :
    mass p (S.erase y)/mass p S ≤ avg p n (charge S y) := by
  let f (w : List I) : ℝ := if last S w = some y then 1 else 0
  have h : avg p n f ≤ p y/mass p S := by
    apply stop S hp hn _ _ (by simpa [f,last] using div_nonneg (hp y).le pos.le)
      (fun x hx w => by simp [f,last,hx]) _ n
    intro m
    rw [← sum_erase_add _ _ hy,mul_div_cancel₀ _ pos.ne']
    have z : ∑ x ∈ S.erase y, p x * avg p m (fun w => f (x::w)) = 0 := by
      apply sum_eq_zero
      intro x hx
      simp [f,last,(mem_erase.mp hx).2,(mem_erase.mp hx).1,av_const p m hn]
    rw [z];simp [f,last,hy,av_const p m hn]
  have a : (fun w => charge S y w + f w) = fun _ => (1:ℝ) := by
    funext w;unfold charge f;rw [ite_eq_left hy];split <;> norm_num
  have e := congrArg (avg p n) a
  rw [av_add,av_const p n hn] at e
  have z : mass p (S.erase y)/mass p S + p y/mass p S = 1 := by
    rw [← add_div,show mass p (S.erase y)+p y = mass p S from sum_erase_add _ _ hy,div_self pos.ne']
  linarith

end Split
end
end Lru.Price

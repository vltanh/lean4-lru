module

public import Lru.Races

@[expose] public section

namespace Lru.Price
noncomputable section
open Finset Real Filter Topology
variable {I : Type} [DecidableEq I] [Fintype I]
namespace Split
variable (S : Finset I)

/-- Charge first references to fast pages and changes in the slow subsequence. -/
def charge (x : I) (w : List I) : ℝ :=
  if x ∈ S then (if last S w = some x then 0 else 1)
  else if x ∈ w then 0 else 1

def base : List I → ℝ
  | [] => 0
  | x::w => base w + charge S x w

def discount : List I → ℝ
  | [] => 0
  | x::w => discount w + if x ∈ S then bad S x w else 0

def claim (w : List I) (c : Finset I) : Prop :=
  (∃ y ∈ S, y ∈ c ∧ last S w ≠ some y) ∧
  ∀ i ∈ Sᶜ, i ∈ past S w ∧ (i ∈ c ∨ i ∈ front S w)

open scoped Classical in
def token (w : List I) (c : Finset I) : ℝ := if claim S w c then 1 else 0

theorem tok_bounds (w : List I) (c : Finset I) : 0 ≤ token S w c ∧ token S w c ≤ 1 := by
  unfold token;split <;> norm_num

variable {k m : ℕ} {w : List I} {c : Finset I}
omit [Fintype I] in
theorem run_mem (r : Run k w c m) {i : I} (h : i ∈ c) : i ∈ w := by
  induction r with
  | start => simp at h
  | hit _ _ ih => exact List.mem_cons_of_mem _ (ih h)
  | fill _ _ _ ih => exact List.mem_cons.mpr ((mem_insert.mp h).imp_right ih)
  | evict _ _ _ _ ih =>
    exact List.mem_cons.mpr ((mem_insert.mp h).imp_right (fun hx => ih (mem_erase.mp hx).2))

theorem slow_zero (size : (Sᶜ).card+1=k) {x : I} (hx : x ∈ S)
    (inc : x ∈ c) (cap : c.card ≤ k) : token S (x::w) c = 0 := by
  classical
  apply ite_eq_right
  rintro ⟨⟨y,hy,hc,g⟩,rest⟩
  have ne : y ≠ x := by rintro rfl;simp [last,hy] at g
  have sub : insert y (insert x Sᶜ) ⊆ c := by
    apply insert_subset hc
    apply insert_subset inc
    intro i hi
    simpa [front,hx] using (rest i hi).2
  have u := (card_le_card sub).trans cap
  rw [card_insert_of_notMem (by simp [hy,ne]),card_insert_of_notMem (by simp [hx])] at u
  omega

theorem miss_bound (size : (Sᶜ).card+1=k) {x : I} (inc : x ∈ c) (cap : c.card ≤ k) :
    charge S x w + token S (x::w) c ≤ 1 + (if x ∈ S then bad S x w else 0) := by
  by_cases hx : x ∈ S
  · have a : charge S x w ≤ 1 := by unfold charge;split_ifs <;> norm_num
    rw [slow_zero S size hx inc cap,ite_eq_left hx]
    linarith [bad_nn S x w]
  rw [charge,ite_eq_right hx,ite_eq_right hx]
  by_cases h : x ∈ w
  · rw [ite_eq_left h];linarith [(tok_bounds S (x::w) c).2]
  have nt : ¬claim S (x::w) c := by
    intro a
    have b := (a.2 x (mem_compl.mpr hx)).1
    rw [past,ite_eq_right hx] at b
    exact h (past_mem S _ b)
  simp [h,token,nt]

theorem hit_bound (size : (Sᶜ).card+1=k) {x : I} (r : Run k w c m) (inc : x ∈ c) :
    charge S x w + token S (x::w) c ≤ token S w c + (if x ∈ S then bad S x w else 0) := by
  classical
  have pw := (tok_bounds S w c).1
  have m := run_mem r inc
  by_cases hx : x ∈ S
  · rw [slow_zero S size hx inc r.cap,charge,ite_eq_left hx,ite_eq_left hx]
    by_cases l : last S w = some x
    · rw [ite_eq_left l];linarith [bad_nn S x w]
    rw [ite_eq_right l]
    by_cases e : claim S w c
    · rw [token,ite_eq_left e];linarith [bad_nn S x w]
    have a : 1 ≤ bad S x w := by
      by_contra! d
      apply e
      refine ⟨⟨x,hx,inc,l⟩,?_⟩
      intro i hi
      have g : ¬ (i ∉ front S w ∨ i ∉ past S w) := fun h =>
        not_le.mpr d ((missing S hx (mem_compl.mp hi) w m l h).trans
          (single_le_sum (f:=fun j => loss S x j w) (fun j _ => loss_nn S x j w) hi))
      push Not at g
      exact ⟨g.2,Or.inr g.1⟩
    linarith
  rw [charge,ite_eq_right hx,ite_eq_right hx,ite_eq_left m,zero_add,add_zero]
  by_cases g : claim S (x::w) c
  · have e : claim S w c := by
      refine ⟨by simpa [last,hx] using g.1,?_⟩
      intro i hi
      have a := g.2 i hi
      simp only [past,front,ite_eq_right hx,mem_insert] at a
      exact ⟨a.1,a.2.elim Or.inl (fun v =>
        v.elim (fun t => Or.inl (t.symm ▸ inc)) Or.inr)⟩
    simp [token,g,e]
  simpa [token,g] using pw

theorem lower_run (size : (Sᶜ).card+1=k) (r : Run k w c m) :
    base S w + token S w c ≤ m + discount S w := by
  induction r with
  | start => simp [base,token,claim,discount]
  | @hit w c m i a hi ih =>
    rw [base,discount]
    linarith only [ih,hit_bound S size a hi]
  | @fill w c m i a hi h ih =>
    rw [base,discount];push_cast
    have b := miss_bound S (w:=w) size (mem_insert_self i c) (a.fill hi h).cap
    linarith only [b,ih,(tok_bounds S w c).1]
  | @evict w c m i j a hi h hj ih =>
    rw [base,discount];push_cast
    have b := miss_bound S (w:=w) size (mem_insert_self i (c.erase j)) (a.evict hi h hj).cap
    linarith only [b,ih,(tok_bounds S w c).1]

theorem lower (size : (Sᶜ).card+1=k) (hk : 0 < k) (w : List I) :
    base S w ≤ OPT hk w + discount S w := by
  obtain ⟨m,c,r,e⟩ := optimal hk w
  rw [← e]
  linarith only [lower_run S size r,(tok_bounds S w c).1]

end Split
end
end Lru.Price

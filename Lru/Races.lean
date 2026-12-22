module

public import Lru.Direct

@[expose] public section

namespace Lru.Price
noncomputable section
open Finset Real Filter Topology
variable {I : Type} [DecidableEq I] [Fintype I]

namespace Split
variable (S : Finset I)
/-! The fast labels are the complement of S. Words run backwards.
The first three functions record the latest slow request, the labels
after it and the labels strictly before it. -/
def last : List I → Option I
  | [] => none
  | x::w => if x ∈ S then some x else last w
def front : List I → Finset I
  | [] => ∅
  | x::w => if x ∈ S then ∅ else insert x (front w)
def past : List I → Finset I
  | [] => ∅
  | x::w => if x ∈ S then w.toFinset else past w

/-- Reward at the first label in S, unless i occurs first. -/
def race (i : I) (f : I → List I → ℝ) : List I → ℝ
  | [] => 0
  | x::w => if x=i then 0 else if x ∈ S then f x w else race i f w

def found (i : I) := race S i (fun _ _ => 1)
def doubleHit (i : I) := race S i (fun x => found (S.erase x) i)
def near (y i : I) := race S i (fun x _ => if x=y then 0 else 1)
def cold (i : I) (w : List I) : ℝ := if i ∈ w then 0 else 1
def blind (i : I) : List I → ℝ
  | [] => 0
  | x::w => if x ∈ S then cold i w else blind i w
def loss (y i : I) (w : List I) := near S y i w + blind S i w
def bad (y : I) (w : List I) := ∑ i ∈ Sᶜ, loss S y i w

omit [Fintype I] in
theorem race_nn (i : I) (f : I → List I → ℝ) (h : ∀ j w, 0 ≤ f j w) (w : List I) :
    0 ≤ race S i f w := by
  induction w with
  | nil => exact le_rfl
  | cons x w ih =>
    rw [race];split_ifs
    · exact le_rfl
    · exact h _ _
    · exact ih

omit [Fintype I] in
theorem found_nn (i : I) (w : List I) : 0 ≤ found S i w :=
  race_nn S i _ (fun _ _ => zero_le_one) w

omit [Fintype I] in
theorem blind_nn (i : I) (w : List I) : 0 ≤ blind S i w := by
  induction w with
  | nil => exact le_rfl
  | cons x w ih =>
    rw [blind];split
    · unfold cold;split <;> norm_num
    exact ih

omit [Fintype I] in
theorem loss_nn (y i : I) (w : List I) : 0 ≤ loss S y i w :=
  add_nonneg (race_nn S i (fun x _ => if x=y then 0 else 1)
    (fun _ _ => by split <;> norm_num) _) (blind_nn S i w)

theorem bad_nn (y : I) (w : List I) : 0 ≤ bad S y w :=
  sum_nonneg (fun i _ => loss_nn S y i w)

omit [Fintype I] in
theorem missing {y i : I} (hy : y ∈ S) (hi : i ∉ S) (w : List I)
    (hw : y ∈ w) (ne : last S w ≠ some y)
    (abs : i ∉ front S w ∨ i ∉ past S w) : 1 ≤ loss S y i w := by
  have n : 0 ≤ near S y i w := race_nn S i (fun x _ => if x=y then 0 else 1) (fun _ _ => by split <;> norm_num) _
  have b := blind_nn S i w
  unfold loss
  rcases abs with v|v
  · apply le_add_of_le_of_nonneg _ b
    clear n b
    unfold near
    induction w with
    | nil => simp at hw
    | cons x w ih =>
      by_cases hx : x ∈ S
      · have h : x ≠ y := by simpa [last,hx] using ne
        have g : x ≠ i := fun he => hi (he ▸ hx)
        simp [race,hx,h,g]
      have h : y ≠ x := by rintro rfl;contradiction
      have g : i ≠ x := by simp [front,hx] at v;exact v.1
      rw [race,ite_eq_right (Ne.symm g),ite_eq_right hx]
      exact ih ((List.mem_cons.mp hw).resolve_left h) (by simpa [last,hx] using ne)
        (by simp [front,hx] at v;exact v.2)
  · apply le_add_of_nonneg_of_le n
    clear b n
    induction w with
    | nil => simp at hw
    | cons x w ih =>
      by_cases hx : x ∈ S
      · have a : i ∉ w := by simpa [past,hx] using v
        simp [blind,hx,cold,a]
      have h : y ≠ x := by rintro rfl;contradiction
      rw [blind,ite_eq_right hx]
      exact ih ((List.mem_cons.mp hw).resolve_left h) (by simpa [last,hx] using ne)
        (by simpa [past,hx] using v)

omit [Fintype I] in
theorem past_mem (w : List I) {i : I} (h : i ∈ past S w) : i ∈ w := by
  induction w with
  | nil => simp [past] at h
  | cons x w ih =>
    apply List.mem_cons_of_mem
    by_cases hx : x ∈ S
    · simpa [past,hx] using h
    exact ih (by simpa [past,hx] using h)

end Split
end
end Lru.Price

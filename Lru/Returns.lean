module

public import Lru.Deterministic
public import Lru.Comparison

@[expose] public section

/-! For two slots a miss surrounded by returns leaves one unit of slack
in the deterministic competitive bound. Words are newest first. -/
namespace Lru.Price.Two
noncomputable section
open Finset
open scoped Classical
variable {I : Type} [DecidableEq I]

def other (b : I) : List I → Option I
  | [] => none
  | a::v => if a=b then other b v else some a

def starts (b : I) : List I → Prop
  | [] => True
  | a::_ => a=b

def ready (b : I) : List I → Prop
  | [] => True
  | a::v => if a=b then ready b v else starts b v

def outside (x : I) : List I → Prop
  | [] => True
  | b::w => x ≠ b ∧ other b w ≠ some x

def safe : List I → Prop
  | [] => True
  | b::w => ready b w

def marked : List I → Prop
  | [] => False
  | x::w => outside x w ∧ safe w

/-- A first or second distinct page earns the unit unconditionally.
Later marked misses earn it if the next request returns or the word ends. -/
def back (i : I) : List I → Prop
  | [] => True
  | b::w => i=b ∨ other b w = none

def step (x : I) (w : List I) : ℝ := if outside x w then 1 else 0
def pending (w : List I) : ℝ := if marked w then 1 else 0
def bonus (i : I) : List I → ℝ
  | [] => 0
  | x::w => if back i w then pending (x::w) else 0
def bill : List I → ℝ
  | [] => 0
  | x::w => bill w + step x w + bonus x w

theorem no_other {b : I} {w : List I} (e : other b w = none) :
    ∀ i ∈ w, i=b := by
  induction w with
  | nil => simp
  | cons a v ih =>
    by_cases h : a=b
    · simp only [other,ite_eq_left h] at e
      exact fun i hi => (List.mem_cons.mp hi).elim (fun g => g.trans h) (ih e i)
    simp [other,h] at e

theorem other_second {b x : I} {w : List I} (e : other b w = some x) :
    x ∈ w ∧ ∀ s : Finset I, s ⊆ {b} → ∀ [Fintype I], gap 2 x s w = 0 := by
  induction w with
  | nil => simp [other] at e
  | cons a v ih =>
    by_cases h : a=b
    · rw [other,ite_eq_left h] at e
      refine ⟨List.mem_cons_of_mem _ (ih e).1,?_⟩
      intro s sub inst
      rw [gap]
      split
      · have z := card_le_card sub
        rw [card_singleton] at z
        simp [gate,show ¬2 ≤ s.card by omega]
      exact (ih e).2 _ (insert_subset (by simp [h]) sub)
    have g : a=x := by simpa [other,h] using e
    subst x
    refine ⟨List.mem_cons_self ..,?_⟩
    intro s sub inst
    have z := card_le_card sub
    rw [card_singleton] at z
    simp [gap,gate,show ¬2 ≤ s.card by omega]

theorem upper [Fintype I] (x : I) (w : List I) :
    LRU 2 (x::w) ≤ LRU 2 w + step x w := by
  unfold step
  split
  · exact next_le ..
  next h =>
    cases w with
    | nil => simp [outside] at h
    | cons b w =>
      have g : x ∈ b::w ∧ gap 2 x ∅ (b::w)=0 := by
        by_cases e : x=b
        · simp [e,gap,gate]
        have a : other b w = some x := by simpa [outside,e] using h
        obtain ⟨m,z⟩ := other_second a
        exact ⟨List.mem_cons_of_mem _ m, by rw [gap,ite_eq_right (Ne.symm e)];exact z _ (by simp)⟩
      unfold LRU distinct
      rw [again,List.toFinset_cons,insert_eq_of_mem (List.mem_toFinset.mpr g.1),g.2,zero_add,add_zero]

variable {w : List I} {c : Finset I} {m : ℕ} {x : I}

theorem latest {v : List I} {b : I} (r : Run 2 (b::v) c m) : b ∈ c := by
  cases r with
  | hit _ h => exact h
  | fill => simp
  | evict => simp

theorem bonus_le (x : I) (w : List I) : bonus x w ≤ pending w := by
  cases w with
  | nil => simp [bonus,pending,marked]
  | cons a v => rw [bonus];split <;> unfold pending <;> split <;> norm_num

theorem special (r : Run 2 w c m) (hx : x ∈ c) (g : outside x w) :
    bonus x w = 0 := by
  cases w with
  | nil => rfl
  | cons b v =>
    obtain ⟨ne,no⟩ := (show x ≠ b ∧ other b v ≠ some x from g)
    rw [bonus,ite_eq_right]
    cases v with
    | nil => exact (ne (by simpa using Split.run_mem r hx)).elim
    | cons a u =>
      have t := (List.mem_cons.mp (Split.run_mem r hx)).resolve_left ne
      have xa : x ≠ a := by
        rintro rfl
        simp [other,ne] at no
      exact fun h => h.elim xa (fun e => xa (no_other e x (by simpa [xa] using t)))

/- If the last run started by returning to the previous distinct page,
an offline discrepancy costs two units. Otherwise it costs one. -/
def reserve (w : List I) : ℝ := if safe w then 2 else 1

def covers (w : List I) (c : Finset I) (m : ℕ) :=
  bill w + pending w ≤ 2*(m:ℝ) ∧
  ∀ i ∈ c, outside i w → bill w + reserve w ≤ 2*(m:ℝ)

theorem new_miss (r : Run 2 (x::w) c (m+1)) (h : bill w + pending w ≤ 2*(m:ℝ)) :
    covers (x::w) c (m+1) := by
  have prior := bonus_le x w
  have base : bill (x::w) ≤ 2*(m:ℝ) + step x w := by rw [bill];linarith
  constructor
  · push_cast
    have t : step x w ≤ 1 := by unfold step;split <;> norm_num
    have z : pending (x::w) ≤ 1 := by unfold pending;split <;> norm_num
    linarith
  intro i hi g
  push_cast
  by_cases ex : outside x w
  · have ns : ¬safe (x::w) := by
      have v := (List.mem_cons.mp (Split.run_mem r hi)).resolve_left g.1
      cases w with
      | nil => simp at v
      | cons b w =>
        obtain ⟨ne,no⟩ := (show x ≠ b ∧ other b w ≠ some x from ex)
        cases w with
        | nil =>
          have eb : i=b := by simpa using v
          have ng : other x [b] ≠ some i := g.2
          simp [eb,other,Ne.symm ne] at ng
        | cons a u =>
          have nx : a ≠ x := by rintro rfl;simp [other,ne] at no
          simp [safe,ready,Ne.symm ne,starts,nx]
    rw [reserve,ite_eq_right ns]
    rw [step,ite_eq_left ex] at base
    linarith
  rw [step,ite_eq_right ex] at base
  unfold reserve;split <;> linarith

theorem cover_run (r : Run 2 w c m) : covers w c m := by
  induction r with
  | start => simp [covers,bill,pending,marked]
  | fill r nx lt ih => exact new_miss (r.fill nx lt) ih.1
  | evict r nx eq hj ih => exact new_miss (r.evict nx eq hj) ih.1
  | @hit v d n i r hi ih =>
    have b := bonus_le i v
    constructor
    · rw [bill]
      by_cases ex : outside i v
      · rw [special r hi ex,step,ite_eq_left ex]
        have t := ih.2 i hi ex
        unfold reserve at t
        simp only [pending,marked,ex,true_and]
        split <;> split at t <;> first | contradiction | linarith
      simp [step,pending,marked,ex]
      linarith [ih.1]
    intro j hj g
    have ne : j ≠ i := g.1
    cases v with
    | nil => exact (List.not_mem_nil (Split.run_mem r hi)).elim
    | cons a u =>
      by_cases e : i=a
      · subst a
        have gj : outside j (i::u) := by simpa [outside,other] using g
        have z := ih.2 j hj gj
        have q : bonus i (i::u) = 0 := by
          by_cases h : back i u
          · cases u with
            | nil => exact (ne (by simpa using Split.run_mem r hj)).elim
            | cons y t =>
              rcases (show i=y ∨ other y t=none from h) with eq|none
              · simp [bonus,pending,marked,outside,eq]
              have jt := (List.mem_cons.mp (Split.run_mem r hj)).resolve_left ne
              have jy : j=y := (List.mem_cons.mp jt).elim id (no_other none j)
              subst y
              simp [outside,other,ne] at gj
          rw [bonus,ite_eq_right h]
        rw [bill,q,step,ite_eq_right (by simp [outside]),add_zero,add_zero]
        simpa [reserve,safe,ready] using! z
      have ja : j ≠ a := by
        have ng : other i (a::u) ≠ some j := g.2
        intro t
        simp [other,Ne.symm e,t] at ng
      have sz := (card_le_card (show insert j ({i,a}:Finset I) ⊆ d from
        insert_subset hj (insert_subset hi (singleton_subset_iff.mpr (latest r))))).trans r.cap
      simp [ne,ja,e] at sz

theorem path [Fintype I] (hk : 0 < 2) (w : List I) :
    bill w + pending w ≤ 2*OPT hk w := by
  obtain ⟨m,c,r,e⟩ := optimal hk w
  rw [← e]; exact (cover_run r).1

end
end Lru.Price.Two

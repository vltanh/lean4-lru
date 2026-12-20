import Lru.Reconstruction

namespace Lru.Witness
/-- The catalogue is A=0, B=1, C=2. -/
def Legal (w : Word) : Prop := ∀ x ∈ w, x ∈ [0,1,2]
def other (w : Word) : Cache :=
  List.reverseRecOn (motive := fun _ => Cache) w ∅
    (fun _ x s => if x = 1 then s else {x})
def pin (w : Word) : Cache :=
  if 1 ∈ w then insert 1 (other w) else w.toFinset

theorem other_snoc (w : Word) (a : ℕ) :
    other (w ++ [a]) = if a = 1 then other w else {a} :=
  List.reverseRecOn_concat _ _ _ _

theorem other_spec (w : Word) :
    (other w = ∅ ∧ ∀ x ∈ w, x = 1) ∨
    ∃ x, x ≠ 1 ∧ x ∈ w ∧ other w = {x} := by
  induction w using List.reverseRecOn with
  | nil => simp [other]
  | append_singleton w a ih =>
    rw [other_snoc]
    by_cases e : a = 1
    · subst a
      rcases ih with ⟨he,hw⟩ | ⟨x,hx,hm,h⟩
      · left; simp [he]; intro y hy; exact hy.elim (hw y) id
      · exact Or.inr ⟨x,hx,by simp [hm],by simp [h]⟩
    exact Or.inr ⟨a,e,by simp,by simp [e]⟩

theorem other_reset (p q u : Word) (f : ∃ a ∈ u, a ≠ 1) :
    other (p ++ u) = other (q ++ u) := by
  induction u using List.reverseRecOn with
  | nil => simp at f
  | append_singleton u a ih =>
    rw [← List.append_assoc, ← List.append_assoc, other_snoc, other_snoc]
    by_cases e : a = 1
    · subst a
      obtain ⟨b,hb,hne⟩ := f
      simp [hne] at hb
      simpa using ih ⟨b,hb,hne⟩
    simp [e]

theorem pin_visible {u v : Word} {k : ℕ} (hk : 0 < k)
    (h : observe k u = observe k v) : pin u = pin v := by
  by_cases e : u = v
  · rw [e]
  have same := seen_equal hk h
  have b : 1 ∈ u ↔ 1 ∈ v := by rw [← List.mem_toFinset,← List.mem_toFinset,same]
  simp only [pin,b,same]
  obtain ⟨p,q,s,x,y,rfl,rfl,ne,hx,hy⟩ := last_difference u v h e
  have d : ∃ a ∈ s, a ≠ 1 := by
    by_cases f : x = 1
    · exact ⟨y,List.count_pos_iff.mp (by omega),by omega⟩
    exact ⟨x,List.count_pos_iff.mp (by omega),f⟩
  rw [other_reset p q s d]

theorem pin_subset (w : Word) : pin w ⊆ w.toFinset := by
  unfold pin
  split
  next h =>
    rcases other_spec w with ⟨h',_⟩|⟨x,_,hx,h'⟩
    · simp [h',h]
    · rw [h']; intro y hy; simp at hy ⊢; rcases hy with rfl|rfl <;> assumption
  exact Finset.Subset.refl _

theorem pin_card (w : Word) (leg : Legal w) :
    (pin w).card = min 2 w.toFinset.card := by
  unfold pin
  split
  next h =>
    rcases other_spec w with ⟨h',hw⟩|⟨x,hx,hm,h'⟩
    · have t : w.toFinset = {1} := by
        ext x
        simp only [List.mem_toFinset, Finset.mem_singleton]
        exact ⟨hw x, fun e => e.symm ▸ h⟩
      simp [h',t]
    · have hs : ({1,x} : Cache) ⊆ w.toFinset := by
        intro y hy; simp at hy ⊢; rcases hy with rfl|rfl <;> assumption
      have hc := Finset.card_le_card hs
      rw [Finset.card_pair (Ne.symm hx)] at hc
      rw [h', Finset.card_pair (Ne.symm hx), min_eq_left hc]
  next h =>
    have sub : w.toFinset ⊆ ({0,2} : Cache) := by
      intro x hx
      have hh := List.mem_toFinset.mp hx
      have := leg x hh
      simp at this ⊢
      rcases this with e|e|e
      · exact Or.inl e
      · subst x; contradiction
      · exact Or.inr e
    have hc := Finset.card_le_card sub
    rw [Finset.card_pair (by decide)] at hc
    exact (min_eq_right hc).symm

/-- Mandatory admission, no extra reads, preservation on hits, and full
use of available capacity. Together these force exactly one victim on a
full miss. -/
theorem pin_legal (w : Word) (a : ℕ) (leg : Legal (w ++ [a])) :
    a ∈ pin (w ++ [a]) ∧ pin (w ++ [a]) ⊆ insert a (pin w) ∧
    (a ∈ pin w → pin (w ++ [a]) = pin w) ∧
    (pin (w ++ [a])).card = min 2 (w ++ [a]).toFinset.card := by
  refine ⟨?_,?_,?_,pin_card _ leg⟩
  · by_cases e : a = 1 <;> by_cases h : 1 ∈ w <;> simp [pin,other_snoc,e,h] ; split <;> simp
  · by_cases h : 1 ∈ w
    · by_cases e : a = 1
      · subst a; simp [pin,h,other_snoc]
      simp [pin,h,other_snoc,e]
      intro v hv; simp at hv ⊢; rcases hv with rfl|rfl <;> simp
    have f := pin_subset (w ++ [a])
    have e : (w ++ [a]).toFinset = insert a (pin w) := by ext; simp [pin,h,or_comm]
    rw [e] at f
    exact f
  intro ha
  by_cases h : 1 ∈ w
  · by_cases e : a = 1
    · subst a; simp [pin,h,other_snoc]
    have mem : a ∈ other w := by simpa [pin,h,e] using ha
    rcases other_spec w with ⟨h',_⟩|⟨x,_,_,h'⟩
    · simp [h'] at mem
    · simp [h'] at mem
      subst x; simp [pin,h,other_snoc,e,h']
  have hm : a ∈ w := by simpa [pin,h] using ha
  have ne : 1 ≠ a := by intro e; subst a; contradiction
  ext x
  simp [pin,h,ne]
  exact fun e => e.symm ▸ hm

def obs : List (Option ℕ) := [some 2,none,some 1,some 1,none,some 0,some 2,some 0]
def left : Word := [2,0,1,1,0,0,2,0]
def right : Word := [2,1,1,1,0,0,2,0]

/-- Invert an observation by branching only at erased positions. -/
def inverse (k : ℕ) : List (Option ℕ) → List Word
  | [] => [[]]
  | o::os => (inverse k os).flatMap fun w =>
    [0,1,2].filterMap fun x =>
      if (if k ≤ w.count x then none else some x) = o then some (x::w) else none

theorem inverse_spec (k : ℕ) (os : List (Option ℕ)) (w : Word) :
    w ∈ inverse k os ↔ Legal w ∧ observe k w = os := by
  induction os generalizing w with
  | nil => cases w <;> simp [inverse,Legal,observe]
  | cons o os ih =>
    simp only [inverse,List.mem_flatMap,List.mem_filterMap,ih]
    constructor
    · rintro ⟨v,⟨hv,e⟩,x,hx,r⟩
      by_cases f : (if k ≤ v.count x then none else some x) = o
      · rw [if_pos f,Option.some.injEq] at r
        subst w
        refine ⟨?_,by simp [observe,f,e]⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl|hy
        · exact hx
        exact hv y hy
      rw [if_neg f] at r
      contradiction
    · rintro ⟨hw,eq⟩
      cases w with
      | nil => contradiction
      | cons x v =>
        simp only [observe,List.cons.injEq] at eq
        exact ⟨v,⟨fun y hy => hw y (List.mem_cons_of_mem _ hy),eq.2⟩,x,
          hw x (List.mem_cons_self ..),by rw [if_pos eq.1]⟩

theorem fiber (w : Word) : Legal w ∧ observe 2 w = obs ↔ w = left ∨ w = right := by
  rw [← inverse_spec]
  have h : inverse 2 obs = [left,right] := by decide
  simp [h]

theorem outcomes (R : Rule 2 2) (p w : Word) (h : Legal w ∧ observe 2 w = obs) :
    R.run (p ++ w) = {2,0} ∧ pin (p ++ w) = {1,0} := by
  have f (q : Word) : R.run (q ++ [0,0,2,0]) = {2,0} := by
    have t := pointwise_run 0 0 R q
    have z : guards 0 = ∅ := by simp [guards]
    simpa [blocks,z,List.replicate_succ] using t
  have g (q : Word) : pin (q ++ [1] ++ [0] ++ [0] ++ [2] ++ [0]) = {1,0} := by
    rw [pin, if_pos (by simp), other_snoc]; simp
  have t (q : Word) : R.run (q ++ [1,0,0,2,0]) = {2,0} ∧ pin (q ++ [1,0,0,2,0]) = {1,0} :=
    ⟨by have e := f (q ++ [1]); rw [List.append_assoc] at e; exact e, by simpa [List.append_assoc] using g q⟩
  rcases (fiber w).mp h with e|e
  · subst w; have z := t (p ++ [2,0,1]); rw [List.append_assoc] at z; exact z
  · subst w; have z := t (p ++ [2,1,1]); rw [List.append_assoc] at z; exact z

/-- Multiply all page probabilities by 6. The common prior factor and
the common length factor cancel. -/
def weight (law : Word) (x : ℕ) := law[x]?.getD 0
def likelihood (law w : Word) := (w.map (weight law)).prod
def mass (law : Word) := ((inverse 2 obs).map (likelihood law)).sum
def laws : List Word := [[1,2,3],[1,3,2],[2,1,3],[2,3,1],[3,1,2],[3,2,1]]
def numerator (x : ℕ) :=
  (laws.map (fun law => mass law * weight law x)).sum
def denominator := 6 * (laws.map mass).sum

theorem posterior :
    0 < denominator ∧
    5 * numerator 0 = 2 * denominator ∧
    25 * numerator 1 = 8 * denominator ∧
    25 * numerator 2 = 7 * denominator ∧
    numerator 2 < numerator 1 := by decide

end Lru.Witness

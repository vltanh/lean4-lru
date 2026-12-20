import Mathlib.Data.Finset.Powerset

/-! Chronological traces. A cut witnesses a strict difference in backward
K-distance without assigning a numeric value to infinite distance. -/
namespace Lru
abbrev Word := List ℕ
abbrev Cache := Finset ℕ

/-- The erase-in-place observation, with the most recent request at the right. -/
def observe (k : ℕ) : Word → List (Option ℕ)
  | [] => []
  | x :: xs => (if k ≤ xs.count x then none else some x) :: observe k xs

@[simp] theorem obs_length (k : ℕ) (w : Word) : (observe k w).length = w.length := by
  induction w <;> simp_all [observe]

/-- Exactly the part of the demand rule used below. Priority says that
if an evicted page has K references since a cut, then so do all the other
residents. This applies to every way of breaking infinite-age ties. -/
structure Rule (m k : ℕ) where
  run : Word → Cache
  empty : run [] = ∅
  bound (w) : (run w).card ≤ m
  admission (w x) : x ∈ run (w ++ [x])
  hit (w x) : x ∈ run w → run (w ++ [x]) = run w
  only (w x) : run (w ++ [x]) ⊆ insert x (run w)
  full (w x y) : y ∈ run w → y ∉ run (w ++ [x]) → (run w).card = m
  priority (p u : Word) (x y z : ℕ) :
    y ∈ run (p ++ u) → y ∉ run ((p ++ u) ++ [x]) →
    z ∈ run (p ++ u) → k ≤ u.count y → k ≤ u.count z

variable {m k : ℕ}

def Covered (k : ℕ) (u : Word) (G : Cache) :=
  ∀ y, k ≤ u.count y → y ∈ G

def Exact (k : ℕ) (u : Word) (G : Cache) :=
  ∀ y, k ≤ u.count y ↔ y ∈ G

theorem Rule.stay (R : Rule m k) (p u : Word) (G : Cache)
    (small : G.card < m) (cover : Covered k u G)
    (x y : ℕ) (freq : k ≤ u.count y) (mem : y ∈ R.run (p ++ u)) :
    y ∈ R.run ((p ++ u) ++ [x]) := by
  by_contra lost
  have sub : R.run (p ++ u) ⊆ G := fun z hz =>
    cover z (R.priority p u x y z mem lost hz freq)
  have := Finset.card_le_card sub
  rw [R.full _ x y mem lost] at this
  omega

/-- Protection holds at every cut and for any preceding requests. -/
theorem Rule.shield (R : Rule m k) (hk : 0 < k) (p u : Word) (G : Cache)
    (small : G.card < m) (cover : Covered k u G)
    (y : ℕ) (freq : k ≤ u.count y) : y ∈ R.run (p ++ u) := by
  induction u using List.reverseRecOn with
  | nil => simp at freq; omega
  | append_singleton u x ih =>
    rw [← List.append_assoc]
    by_cases e : x = y
    · subst x; exact R.admission _ _
    have c : Covered k u G := by
      intro a ha
      apply cover a
      rw [List.count_append]; omega
    rw [List.count_append, List.count_singleton, if_neg (by simpa using e)] at freq
    exact R.stay p u G small c x y (by omega) (ih c (by omega))

/-- A full protected set and the next distinct request force the entire set. -/
theorem Rule.force (R : Rule m k) (hk : 0 < k) (p u : Word) (G : Cache)
    (size : G.card + 1 = m) (cut : Exact k u G)
    (x : ℕ) (fresh : x ∉ G) :
    R.run ((p ++ u) ++ [x]) = insert x G := by
  have small : G.card < m := by omega
  have c : Covered k u G := fun y hy => (cut y).mp hy
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro y hy
    rcases Finset.mem_insert.mp hy with h | h
    · subst y; exact R.admission _ _
    have f := (cut y).mpr h
    exact R.stay p u G small c x y f (R.shield hk p u G small c y f)
  · rw [Finset.card_insert_of_not_mem fresh, size]
    apply R.bound

theorem Rule.repeat_hit (R : Rule m k) (w : Word) (x j : ℕ)
    (mem : x ∈ R.run w) : R.run (w ++ List.replicate j x) = R.run w := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [List.replicate_succ', ← List.append_assoc, R.hit _ _ (by rw [ih]; exact mem), ih]

/-- Equal counts above the threshold allow an arbitrary common prefix. -/
theorem prepend_observe (p u v : Word) (eq : observe k u = observe k v)
    (same : ∀ x, min k (u.count x) = min k (v.count x)) :
    observe k (p ++ u) = observe k (p ++ v) := by
  induction p with
  | nil => exact eq
  | cons a p ih =>
    have := same a
    have iff : k ≤ (p ++ u).count a ↔ k ≤ (p ++ v).count a := by
      rw [List.count_append, List.count_append]; omega
    simp only [List.cons_append, observe, iff, ih]

/-- A difference in the original data disappears only if two distinct
labels already have K requests in the common suffix. -/
theorem last_difference (u v : Word) (h : observe k u = observe k v) (ne : u ≠ v) :
    ∃ (p q s : Word) (x y : ℕ), u = p ++ s ∧ v = q ++ s ∧
      x ≠ y ∧ k ≤ s.count x ∧ k ≤ s.count y := by
  induction u generalizing v with
  | nil => cases v <;> simp_all [observe]
  | cons a u ih =>
    cases v with
    | nil => simp [observe] at h
    | cons b v =>
      simp only [observe, List.cons.injEq] at h
      by_cases e : u = v
      · subst v
        refine ⟨[a], [b], u, a, b, rfl, rfl, ?_, ?_, ?_⟩
        · intro h'; subst b; exact ne rfl
        · by_contra bad
          by_cases f : k ≤ u.count b <;> simp_all [bad]
        · by_contra bad
          by_cases f : k ≤ u.count a <;> simp_all [bad]
      obtain ⟨p,q,s,x,y,rfl,rfl,e',hx,hy⟩ := ih v h.2 e
      exact ⟨a::p,b::q,s,x,y,rfl,rfl,e',hx,hy⟩

/-- Find the shortest suffix where any page has reached K. -/
theorem first_cut (u : Word) (hk : 0 < k) (ex : ∃ a, k ≤ u.count a) :
    ∃ (p v : Word) (y : ℕ), u = p ++ v ∧ Exact k v {y} := by
  induction u with
  | nil => obtain ⟨a, ha⟩ := ex; simp at ha; omega
  | cons a u ih =>
    by_cases c : ∃ b, k ≤ u.count b
    · obtain ⟨p,v,y,rfl,e⟩ := ih c
      exact ⟨a::p,v,y,rfl,e⟩
    push_neg at c
    obtain ⟨b,hb⟩ := ex
    rw [List.count_cons] at hb
    have ab : a = b := by
      by_contra ne
      simp [ne] at hb
      exact (not_le.mpr (c b)) hb
    subst b
    refine ⟨[], a::u, a, rfl, ?_⟩
    intro y
    by_cases e : a = y
    · subst y; simpa [List.count_cons] using hb
    · simp [List.count_cons, e, Ne.symm e, not_le.mpr (c y)]

/-- Two saturated labels in a common suffix synchronize any pair of
two-slot runs, even with different initial histories or tie rules. -/
theorem sync_two (R T : Rule 2 k) (hk : 0 < k) (p q u : Word)
    (two : ∃ x y, x ≠ y ∧ k ≤ u.count x ∧ k ≤ u.count y) :
    R.run (p ++ u) = T.run (q ++ u) := by
  induction u using List.reverseRecOn with
  | nil => obtain ⟨x,y,_,hx,_⟩ := two; simp at hx; omega
  | append_singleton u a ih =>
    obtain ⟨x,y,ne,hx,hy⟩ := two
    simp only [List.count_append, List.count_singleton] at hx hy
    obtain ⟨b, hb, ba⟩ : ∃ b, k ≤ u.count b ∧ b ≠ a := by
      by_cases e : a = x
      · subst x; exact ⟨y, by simpa [ne] using hy, Ne.symm ne⟩
      · exact ⟨x, by simpa [e] using hx, Ne.symm e⟩
    obtain ⟨d,v,z,eu,cut⟩ := first_cut u hk ⟨b,hb⟩
    rw [← List.append_assoc, ← List.append_assoc]
    by_cases e : a = z
    · subst z
      have hz : k ≤ u.count a := by
        rw [eu, List.count_append]
        have := (cut a).mpr (by simp)
        omega
      have same := ih ⟨b,a,ba,hb,hz⟩
      have mem : a ∈ R.run (p ++ u) := by
        rw [eu, ← List.append_assoc]
        exact R.shield hk _ _ {a} (by simp) (fun i hi => (cut i).mp hi) _ ((cut a).mpr (by simp))
      rw [R.hit _ a mem, T.hit _ a (same ▸ mem), same]
    · rw [eu, ← List.append_assoc p, ← List.append_assoc q,
          R.force hk _ _ _ (by simp) cut a (by simpa using e),
          T.force hk _ _ _ (by simp) cut a (by simpa using e)]

def Recoverable (R : Rule m k) : Prop :=
  ∀ u v, observe k u = observe k v → R.run u = R.run v

theorem recover_two (R : Rule 2 k) (hk : 0 < k) : Recoverable R := by
  intro u v eq
  by_cases e : u = v
  · rw [e]
  obtain ⟨p,q,s,x,y,rfl,rfl,ne,hx,hy⟩ := last_difference u v eq e
  exact sync_two R R hk p q s ⟨x,y,ne,hx,hy⟩

end Lru

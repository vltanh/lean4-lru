module

public import Lru.Existence

@[expose] public section

namespace Lru
variable {m k : ℕ}

theorem Rule.seen (R : Rule m k) (w : Word) : R.run w ⊆ w.toFinset := by
  induction w using List.reverseRecOn with
  | nil => simp [R.empty]
  | append_singleton w a ih =>
    intro b hb
    rcases Finset.mem_insert.mp (R.only w a hb) with e|e
    · subst b; simp
    have := List.mem_toFinset.mp (ih e)
    simp [this]

theorem Rule.fits (R : Rule m 1) (p u : Word) (fits : u.toFinset.card ≤ m) :
    u.toFinset ⊆ R.run (p ++ u) := by
  induction u using List.reverseRecOn with
  | nil => simp
  | append_singleton u a ih =>
    have t : (u ++ [a]).toFinset = insert a u.toFinset := by ext; simp
    rw [t] at fits ⊢
    rw [← List.append_assoc]
    by_cases ha : a ∈ u.toFinset
    · rw [Finset.insert_eq_of_mem ha] at fits ⊢
      rw [R.hit _ _ (ih fits ha)]
      exact ih fits
    rw [Finset.card_insert_of_notMem ha] at fits
    have cut : Exact 1 u u.toFinset := by
      intro y
      exact List.count_pos_iff.trans List.mem_toFinset.symm
    intro b hb
    rcases Finset.mem_insert.mp hb with e|e
    · subst b; apply R.admission
    exact R.stay p u u.toFinset (by omega) (fun y hy => (cut y).mp hy)
      a b ((cut b).mpr e) (ih (by omega) e)

theorem obs_seen (w : Word) (hk : 0 < k) (a : ℕ) :
    some a ∈ observe k w ↔ a ∈ w := by
  induction w with
  | nil => simp [observe]
  | cons x w ih =>
    simp only [observe,List.mem_cons,ih]
    split
    next f =>
      have hx : x ∈ w := List.count_pos_iff.mp (lt_of_lt_of_le hk f)
      by_cases h : a = x <;> simp_all
    simp

theorem seen_equal {u v : Word} (hk : 0 < k) (eq : observe k u = observe k v) :
    u.toFinset = v.toFinset := by
  ext a
  rw [List.mem_toFinset,List.mem_toFinset,← obs_seen _ hk,← obs_seen _ hk,eq]

theorem obs_drop (w : Word) (i : ℕ) :
    observe k (w.drop i) = (observe k w).drop i := by
  induction i generalizing w with
  | zero => simp
  | succ i ih => cases w <;> simp [observe,ih]

theorem suffix_size (hm : 0 < m) (u : Word) (many : m ≤ u.toFinset.card) :
    ∃ i, (u.drop i).toFinset.card = m := by
  induction u with
  | nil => simp at many; omega
  | cons a u ih =>
    by_cases f : m ≤ u.toFinset.card
    · obtain ⟨i,eq⟩ := ih f
      exact ⟨i+1,by simpa using eq⟩
    refine ⟨0,?_⟩
    have : (a::u).toFinset.card ≤ u.toFinset.card+1 := by
      rw [List.toFinset_cons]; apply Finset.card_insert_le
    simp only [List.drop_zero]; omega

theorem recover_lru (R : Rule m 1) (hm : 0 < m) : Recoverable R := by
  intro u v h
  have eq := seen_equal (by decide) h
  by_cases c : m ≤ u.toFinset.card
  · obtain ⟨i,hi⟩ := suffix_size hm u c
    have ed : (u.drop i).toFinset = (v.drop i).toFinset :=
      seen_equal (k:=1) (by decide) (by rw [obs_drop,obs_drop,h])
    have f (w : Word) (x : (w.drop i).toFinset.card = m) :
        (w.drop i).toFinset = R.run w := by
      have inc := R.fits (w.take i) (w.drop i) (le_of_eq x)
      rw [List.take_append_drop] at inc
      apply Finset.eq_of_subset_of_card_le inc
      rw [x]; exact R.bound w
    rw [← f u hi,← f v (ed ▸ hi),ed]
  have f (w : Word) (x : w.toFinset.card ≤ m) : R.run w = w.toFinset :=
    Finset.Subset.antisymm (R.seen w) (R.fits [] w x)
  rw [f u (by omega), f v (by rw [← eq];omega), eq]

theorem recover_single (R : Rule 1 k) (hk : 0 < k) : Recoverable R := by
  intro u v h
  by_cases ne : u = v
  · rw [ne]
  obtain ⟨p,q,s,x,_,rfl,rfl,_,hx,_⟩ := last_difference u v h ne
  cases s using List.reverseRecOn with
  | nil => simp at hx; omega
  | append_singleton s a =>
    have f (w : Word) : {a} = R.run (w ++ [a]) := by
      apply Finset.eq_of_subset_of_card_le
      · exact Finset.singleton_subset_iff.mpr (R.admission _ _)
      · rw [Finset.card_singleton]; apply R.bound
    rw [← List.append_assoc,← List.append_assoc,← f,← f]

/-- Full dichotomy for arbitrary positive capacity and history length. -/
theorem reconstruction_iff (R : Rule m k) (hm : 0 < m) (hk : 0 < k) :
    Recoverable R ↔ k = 1 ∨ m ≤ 2 := by
  constructor
  · intro h
    by_contra bad
    obtain ⟨l,hl⟩ : ∃ l, m = l+3 := ⟨m-3,by omega⟩
    obtain ⟨j,hj⟩ : ∃ j, k = j+2 := ⟨k-2,by omega⟩
    subst m; subst k
    exact not_recoverable _ _ R h
  rintro (rfl|h)
  · exact recover_lru R hm
  rcases show m = 1 ∨ m = 2 by omega with e|e
  · subst m; exact recover_single R hk
  · subst m; exact recover_two R hk
end Lru

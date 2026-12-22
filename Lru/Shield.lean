module

public import Lru.Dominance

@[expose] public section

/-!
The first m-1 seen pages in the ranking are resident. A request entering
the top m from outside reconciles the predictor and the demand cache.
-/
namespace Lru.Exchange
open Finset Rank
variable {m k x y z : ℕ} {w : Word}

theorem fill (hm : 0 < m) (hk : 0 < k) (w : Word) :
    (play m k w).card = min m w.toFinset.card := by
  induction w using List.reverseRecOn with
  | nil => simp [play]
  | append_singleton w i ih =>
    have sub : play m k w ⊆ w.toFinset := fun _ h => List.mem_toFinset.mpr (play_seen hm hk h)
    rw [play_step,step, List.toFinset_append,List.toFinset_cons,List.toFinset_nil,
      show w.toFinset ∪ insert i ∅ = insert i w.toFinset by ext; simp]
    by_cases h : i ∈ play m k w
    · rw [ite_eq_left h,insert_eq_of_mem (sub h),ih]
    rw [ite_eq_right h]
    split
    next full =>
      rw [card_insert_of_notMem (fun e => h (mem_erase.mp e).2),
        card_erase_of_mem (victim_spec k w _ full.2).1]
      have := card_le_card (subset_insert i w.toFinset)
      omega
    next small =>
      have l : (play m k w).card < m := by
        by_contra! g
        exact small ⟨by omega,card_pos.mp (by omega)⟩
      have eq := eq_of_subset_of_card_le sub (by omega)
      rw [eq] at h ⊢
      rw [card_insert_of_notMem h]
      omega

theorem victim_min {s : Cache} (h : s.Nonempty) (z : ℕ) (hz : z ∈ s) :
    key k w (victim k w s h) ≤ key k w z := by
  obtain ⟨u,_,e⟩ := mem_image.mp ((s.image (key k w)).min'_mem (h.image _))
  have ve : victim k w s h = u := by unfold victim; rw [← e]; rfl
  rw [ve,e]
  exact min'_le _ _ (mem_image_of_mem _ hz)

theorem shield (hm : 0 < m) (hk : 0 < k) (w : Word) :
    top (m-1) k w ⊆ play m k w := by
  induction w using List.reverseRecOn with
  | nil => simp [top]
  | append_singleton w i ih =>
    intro x hx
    by_cases e : x = i
    · subst x; exact (lru hm hk).admission w i
    have tx := old hk hx e
    have px := ih tx
    rw [play_step,step]
    split
    · exact px
    split
    next full =>
      refine mem_insert_of_mem (mem_erase.mpr ⟨?_,px⟩)
      intro eq
      have sub : (play m k w).erase x ⊆ ahead k w x := by
        intro y hy
        obtain ⟨ne,py⟩ := mem_erase.mp hy
        have le := victim_min (k:=k) (w:=w) full.2 y py
        rw [← eq] at le
        exact mem_ahead.mpr ⟨play_seen hm hk py,
          lt_of_le_of_ne le (fun e => ne (congrArg label e.symm))⟩
      have a := card_le_card sub
      rw [card_erase_of_mem px,full.1] at a
      exact not_le_of_gt (mem_top.mp tx).2 a
    exact mem_insert_of_mem px

theorem nested {m' : ℕ} (l : m' ≤ m) (k : ℕ) (w : Word) : top m' k w ⊆ top m k w := by
  intro i hi
  exact mem_top.mpr ⟨(mem_top.mp hi).1,lt_of_lt_of_le (mem_top.mp hi).2 l⟩

theorem one_missing (hm : 0 < m) (hk : 0 < k) (w : Word) :
    (top m k w \ play m k w).card ≤ 1 := by
  have sub : top m k w \ play m k w ⊆ top m k w \ top (m-1) k w := by
    intro i hi
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp hi).1,
      fun h => (mem_sdiff.mp hi).2 (shield hm hk w h)⟩
  apply (card_le_card sub).trans
  have h := card_sdiff_add_card_inter (top m k w) (top (m-1) k w)
  rw [inter_eq_right.mpr (nested (Nat.sub_le m 1) k w),exact_size,exact_size] at h
  omega

theorem fixed_top (hk : 0 < k)
    (h : x ∈ top m k (w ++ [x]) → x ∈ top m k w) :
    top m k (w ++ [x]) = top m k w := by
  apply eq_of_subset_of_card_le
  · intro y hy
    by_cases e : y = x
    · subst y; exact h hy
    exact old hk hy e
  rw [exact_size,exact_size]
  exact min_le_min le_rfl (card_le_card (by intro i hi; simp only [List.mem_toFinset] at *
                                            exact List.mem_append_left _ hi))

theorem promoted (hk : 0 < k) (out : x ∉ top m k w)
    (inX : x ∈ top m k (w ++ [x])) (inY : y ∈ top m k (w ++ [x])) (ne : y ≠ x) :
    y ∈ top (m-1) k w := by
  have ty := old hk inY ne
  have sy := (mem_top.mp ty).1
  have sub : insert x (insert y (ahead k w y)) ⊆ top m k (w ++ [x]) := by
    refine insert_subset inX (insert_subset inY ?_)
    intro z hz
    obtain ⟨sz,lt⟩ := mem_ahead.mp hz
    have nx : z ≠ x := by
      rintro rfl
      exact not_lt_of_ge (above ty sz out).le lt
    by_contra zz
    have a := above inY (List.mem_append_left [x] sz) zz
    rw [fixed hk sz nx,fixed hk sy ne] at a
    exact not_lt_of_ge a.le lt
  have nx : x ∉ insert y (ahead k w y) := by
    intro h
    rcases mem_insert.mp h with e|h
    · exact ne e.symm
    exact not_lt_of_ge (above ty (mem_ahead.mp h).1 out).le (mem_ahead.mp h).2
  have c := (card_le_card sub).trans size
  rw [card_insert_of_notMem nx,card_insert_of_notMem (by simp : y ∉ ahead k w y)] at c
  exact mem_top.mpr ⟨sy,by omega⟩

theorem reset (hm : 0 < m) (hk : 0 < k) (out : x ∉ top m k w)
    (hit : x ∈ top m k (w ++ [x])) : top m k (w ++ [x]) ⊆ play m k (w ++ [x]) := by
  intro y hy
  by_cases ne : y = x
  · subst y; exact (lru hm hk).admission w _
  have py := shield hm hk w (promoted hk out hit hy ne)
  rw [play_step,step]
  split
  · exact py
  next miss =>
    split
    next full =>
      exact mem_insert_of_mem (mem_erase.mpr
        ⟨fun e => safe hm hk miss full.1 full.2 hit (e ▸ hy),py⟩)
    exact mem_insert_of_mem py

theorem repair (hm : 0 < m) (hk : 0 < k) (hit : x ∈ top m k w)
    (miss : x ∉ play m k w) : top m k (w ++ [x]) ⊆ play m k (w ++ [x]) := by
  have h := one hm hk w x
  rw [cost,ite_eq_right miss,cost,ite_eq_left hit,cost,ite_eq_left (keep hk hit)] at h
  have := one_missing hm hk w
  exact sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))

end Lru.Exchange

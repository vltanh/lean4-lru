module

public import Lru.Rank

@[expose] public section

/-!
A pathwise involution for comparing full-history rankings. Exchange two labels
back to the first point where both have been seen K times, scanning backwards.
The operation exchanges their ranks at *every* shorter history length.
-/
namespace Lru.Exchange
open Finset Equiv Rank

variable {m k j a b x y : ℕ} {w : Word}

theorem positive (hk : 0 < k) : 0 < stamp k x w ↔ k ≤ w.count x := by
  simpa using (stamp_cut (x := x) [] w hk)

theorem unique_stamp (hk : 0 < k) (pos : 0 < stamp k x w)
    (eq : stamp k x w = stamp k y w) : x = y := by
  induction w with
  | nil => simp [stamp] at pos
  | cons i w ih =>
    have hx := (positive hk).mp pos
    have hy := (positive hk).mp (eq ▸ pos : 0 < stamp k y (i::w))
    rw [stamp, stamp, ite_eq_left hx, ite_eq_left hy] at eq
    have e : stamp k x w = stamp k y w := by omega
    by_cases h : 0 < stamp k x w
    · exact ih h e
    have nx := mt (positive hk).mpr h
    have ny : ¬ k ≤ w.count y := by rw [← positive hk, ← e]; exact h
    by_contra ne
    by_cases z : i = x
    · rw [List.count_cons_of_ne (z ▸ ne : i ≠ y)] at hy
      contradiction
    rw [List.count_cons_of_ne z] at hx
    contradiction

theorem above (inA : a ∈ top m k w) (seen : b ∈ w) (outB : b ∉ top m k w) :
    key k w b < key k w a := by
  by_contra! h
  apply outB
  refine mem_top.mpr ⟨seen,lt_of_le_of_lt (card_le_card ?_) (mem_top.mp inA).2⟩
  intro z hz
  obtain ⟨sz,lt⟩ := mem_ahead.mp hz
  exact mem_ahead.mpr ⟨sz,lt_of_le_of_lt h lt⟩

theorem exact_size (m k : ℕ) (w : Word) :
    (top m k w).card = min m w.toFinset.card := by
  have sub : top m k w ⊆ w.toFinset := fun _ h => List.mem_toFinset.mpr (mem_top.mp h).1
  apply le_antisymm (le_min size (card_le_card sub))
  by_cases h : w.toFinset ⊆ top m k w
  · exact (min_le_right _ _).trans (card_le_card h)
  have ne := sdiff_nonempty.mpr h
  obtain ⟨z,hz,g⟩ := (w.toFinset \ top m k w).exists_max_image (key k w) ne
  obtain ⟨mem,out⟩ := mem_sdiff.mp hz
  have lo : m ≤ (ahead k w z).card :=
    le_of_not_gt fun a => out (mem_top.mpr ⟨List.mem_toFinset.mp mem,a⟩)
  refine (min_le_left _ _).trans (lo.trans (card_le_card ?_))
  intro i hi
  obtain ⟨si,lt⟩ := mem_ahead.mp hi
  exact by_contra fun o => (not_le_of_gt lt) (g i (mem_sdiff.mpr ⟨List.mem_toFinset.mpr si,o⟩))

def switch (k a b : ℕ) (w : Word) (i : ℕ) : ℕ :=
  if k ≤ w.count a ∧ k ≤ w.count b then i else swap a b i

def exchange (k a b : ℕ) : Word → Word
  | [] => []
  | i::w => switch k a b w i :: exchange k a b w

@[simp] theorem len (k a b : ℕ) (w : Word) : (exchange k a b w).length = w.length := by
  induction w <;> simp_all [exchange]

theorem head_test (i : ℕ) (h : w.count x < k) :
    switch k a b w i = swap a b x ↔ i = x := by
  unfold switch
  split
  next both =>
    rw [swap_apply_of_ne_of_ne (show x ≠ a by rintro rfl; omega)
      (show x ≠ b by rintro rfl; omega)]
  exact (swap a b).injective.eq_iff

theorem retained (hj : j ≤ k) (a b x : ℕ) (w : Word) :
    j ≤ (exchange k a b w).count (swap a b x) ↔ j ≤ w.count x := by
  induction w generalizing j with
  | nil => simp [exchange]
  | cons i w ih =>
    simp only [exchange, List.count_cons, beq_iff_eq]
    by_cases h : j ≤ w.count x
    · have := (ih hj).mpr h
      omega
    simp only [head_test i (by omega : w.count x < k)]
    have := ih (show j-1 ≤ k by omega)
    split <;> have := ih hj <;> omega

theorem seen (hk : 0 < k) :
    swap a b x ∈ exchange k a b w ↔ x ∈ w := by
  rw [← List.count_pos_iff, ← List.count_pos_iff]
  exact retained hk a b x w

theorem invol (k a b : ℕ) (w : Word) : exchange k a b (exchange k a b w) = w := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    have ea := retained (le_refl k) a b a w
    have eb := retained (le_refl k) a b b w
    simp only [swap_apply_left,swap_apply_right] at ea eb
    simp only [exchange,ih,switch,ea,eb]
    by_cases h : k ≤ w.count a ∧ k ≤ w.count b
    · rw [ite_eq_left h, ite_eq_left ⟨h.2,h.1⟩]
    rw [ite_eq_right h, ite_eq_right (mt And.symm h), swap_apply_self]

theorem time_eq (hj : j ≤ k) (a b x : ℕ) (w : Word) :
    stamp j (swap a b x) (exchange k a b w) = stamp j x w := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    have e := retained hj a b x (i::w)
    rw [exchange] at e ⊢
    simp only [stamp, e, ih]

theorem first_eq (h : w.count x < k) (a b : ℕ) :
    (exchange k a b w).idxOf (swap a b x) = w.idxOf x := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    have l : w.count x < k := by rw [List.count_cons] at h; omega
    rw [exchange,List.idxOf_cons,List.idxOf_cons,ih l]
    by_cases e : i = x
    · simp [e,(head_test (a:=a) (b:=b) x l).mpr rfl]
    have u := mt (head_test (a:=a) (b:=b) i l).mp e
    rw [show (switch k a b w i == swap a b x) = false from beq_eq_false_iff_ne.mpr u,
      show (i == x) = false from beq_eq_false_iff_ne.mpr e]

theorem count_eq (hj : j ≤ k) (a b x : ℕ) (w : Word) :
    min j ((exchange k a b w).count (swap a b x)) = min j (w.count x) := by
  have e := retained hj a b x w
  have f := retained (show min j (w.count x) ≤ k by omega) a b x w
  have g := retained (show min j ((exchange k a b w).count (swap a b x)) ≤ k by omega) a b x w
  omega

theorem order (hj : 0 < j) (le : j ≤ k) (hx : x ∈ w) (_hy : y ∈ w) :
    key j (exchange k a b w) (swap a b x) < key j (exchange k a b w) (swap a b y) ↔
    key j w x < key j w y := by
  by_cases ne : x = y
  · simp [ne]
  simp only [key,Prod.Lex.lt_iff,ofLex_toLex,time_eq le,count_eq le]
  by_cases eq : stamp j x w = stamp j y w
  · have z : w.count x < j := lt_of_not_ge fun e => ne (unique_stamp hj ((positive hj).mpr e) eq)
    have u : w.count y < j := lt_of_not_ge fun e =>
      (Ne.symm ne) (unique_stamp hj ((positive hj).mpr e) eq.symm)
    rw [first_eq (z.trans_le le),first_eq (u.trans_le le)]
    simp only [List.idxOf_inj hx,ne,false_and,or_false]
  simp [eq]

theorem image_of_iff {s t : Cache} (h : ∀ x, swap a b x ∈ t ↔ x ∈ s) :
    t = s.image (swap a b) := by
  ext x
  have e := h (swap a b x)
  rw [swap_apply_self] at e
  rw [e,mem_image]
  exact ⟨fun hx => ⟨_,hx,swap_apply_self ..⟩,by rintro ⟨y,hy,rfl⟩; simpa⟩

theorem in_top (hj : 0 < j) (le : j ≤ k) :
    swap a b x ∈ top m j (exchange k a b w) ↔ x ∈ top m j w := by
  have hk := hj.trans_le le
  rw [mem_top, mem_top, seen hk]
  refine and_congr_right fun hx => ?_
  have eq : ahead j (exchange k a b w) (swap a b x) = (ahead j w x).image (swap a b) := by
    apply image_of_iff
    intro z
    rw [mem_ahead,mem_ahead,seen hk]
    exact and_congr_right fun hz => order hj le hx hz
  rw [eq, card_image_of_injective _ (swap a b).injective]

end Lru.Exchange

import Lru.Families
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Finset.Max

/-! A realization of the rule, so that the abstract collision results
are not vacuous. The tie among residents with insufficient history may
be resolved arbitrarily. -/
namespace Lru
def stamp (k x : ℕ) : Word → ℕ
  | [] => 0
  | a :: u => stamp k x u + if k ≤ (a :: u).count x then 1 else 0

variable {m k x : ℕ}
theorem stamp_zero (u : Word) (h : u.count x < k) : stamp k x u = 0 := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    rw [stamp, if_neg (not_le.mpr h), ih]
    · rw [List.count_cons] at h; omega

theorem stamp_cut (p u : Word) (hk : 0 < k) :
    p.length < stamp k x (p ++ u) ↔ k ≤ u.count x := by
  induction p with
  | nil =>
    simp only [List.nil_append, List.length_nil]
    by_cases h : k ≤ u.count x
    · cases u with
      | nil => simp at h; omega
      | cons a u => simp [stamp,h]
    rw [stamp_zero _ (lt_of_not_ge h)]; simp [h]
  | cons a p ih =>
    simp only [List.cons_append,List.length_cons,stamp]
    by_cases h : k ≤ u.count x
    · have hh : k ≤ (a::(p ++ u)).count x := by
        rw [List.count_cons, List.count_append]; omega
      rw [if_pos hh]; omega
    split <;> omega

/-- Primary key is the Kth timestamp, or zero when absent. Secondary
keys implement fewest requests and then the earliest first occurrence.
The last component simply carries the victim label. -/
abbrev Key := ℕ ×ₗ (ℕ ×ₗ (ℕ ×ₗ ℕ))
def key (k : ℕ) (w : Word) (x : ℕ) : Key :=
  toLex (stamp k x w, toLex (min k (w.count x), toLex (w.idxOf x, x)))
def label (e : Key) := (ofLex (ofLex (ofLex e).2).2).2
def victim (k : ℕ) (w : Word) (c : Cache) (h : c.Nonempty) : ℕ :=
  label ((c.image (key k w)).min' (h.image _))
theorem victim_spec (k : ℕ) (w : Word) (c : Cache) (h : c.Nonempty) :
    victim k w c h ∈ c ∧ ∀ y ∈ c, stamp k (victim k w c h) w ≤ stamp k y w := by
  obtain ⟨x,hx,he⟩ := Finset.mem_image.mp
    ((c.image (key k w)).min'_mem (h.image _))
  unfold victim
  rw [← he]
  refine ⟨hx,?_⟩
  intro y hy
  have le := (c.image (key k w)).min'_le _ (Finset.mem_image_of_mem (key k w) hy)
  rw [← he] at le
  exact Prod.Lex.monotone_fst _ _ le

def step (m k : ℕ) (w : Word) (c : Cache) (x : ℕ) : Cache :=
  if x ∈ c then c
  else if h : c.card = m ∧ c.Nonempty then
    insert x (c.erase (victim k w c h.2))
  else insert x c

def play (m k : ℕ) (w : Word) : Cache :=
  List.reverseRecOn (motive := fun _ => Cache) w ∅ (fun v y s => step m k v s y)

@[simp] theorem play_step (w : Word) : play m k (w ++ [x]) = step m k w (play m k w) x :=
  List.reverseRecOn_concat _ _ _ _

theorem play_bound (hm : 0 < m) (k : ℕ) (w : Word) : (play m k w).card ≤ m := by
  induction w using List.reverseRecOn with
  | nil => simp [play]
  | append_singleton w y ih =>
    rw [play_step,step]
    split
    · exact ih
    split
    next h =>
      have hc := (victim_spec k w _ h.2).1
      apply le_trans (Finset.card_insert_le _ _)
      rw [Finset.card_erase_of_mem hc, h.1]; omega
    next h =>
      have ne : (play m k w).card ≠ m := by
        intro e
        exact h ⟨e, Finset.card_pos.mp (by omega)⟩
      exact le_trans (Finset.card_insert_le _ _) (by omega)

theorem play_loss {w : Word} {y : ℕ} (hh : y ∈ play m k w) (lost : y ∉ play m k (w ++ [x])) :
    (play m k w).card = m ∧ ∀ z ∈ play m k w, stamp k y w ≤ stamp k z w := by
  rw [play_step,step] at lost
  split at lost
  · contradiction
  split at lost
  next h =>
    have hs := victim_spec k w _ h.2
    have e : y = victim k w _ h.2 := by
      by_contra e
      exact lost (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨e,hh⟩))
    subst y
    exact ⟨h.1,hs.2⟩
  exact False.elim (lost (Finset.mem_insert_of_mem hh))

def lru (hm : 0 < m) (hk : 0 < k) : Rule m k where
  run := play m k
  empty := by simp [play]
  bound := play_bound hm k
  admission := by
    intro w y
    rw [play_step,step]
    split
    · assumption
    split <;> exact Finset.mem_insert_self _ _
  hit := by intro w y hy; rw [play_step,step, if_pos hy]
  only := by
    intro w y
    rw [play_step,step]
    split
    · exact Finset.subset_insert _ _
    split
    · intro v hv; simp only [Finset.mem_insert, Finset.mem_erase] at hv ⊢; exact hv.imp_right And.right
    exact Finset.Subset.refl _
  full := by intro w a b h l; exact (play_loss h l).1
  priority := by
    intro p u a b c h l z f
    exact (stamp_cut p u hk).mp (lt_of_lt_of_le ((stamp_cut p u hk).mpr f)
      ((play_loss h l).2 c z))

theorem genuine_failure (j l : ℕ) :
    ∃ R : Rule (l+3) (j+2), ¬ Recoverable R :=
  ⟨lru (by omega) (by omega), not_recoverable _ _ _⟩
end Lru

module

public import Lru.WordLaw

@[expose] public section

/-!
Improvement of an equivariant prediction set by one exchange. The two
selected labels are the highest ranked missing page and highest ranked
extra page. Neither choice uses the page probabilities.
-/
namespace Lru.Exchange
noncomputable section
open Finset Equiv Rank

variable {k m n a b x : ℕ} {w : Word} {F : Word → Cache}

/-- A predictor takes as many seen pages as fit and respects the suffix
exchanges. This includes every shorter-history top set. -/
structure Predictor (m k : ℕ) (F : Word → Cache) : Prop where
  subset : ∀ w, F w ⊆ w.toFinset
  card : ∀ w, (F w).card = min m w.toFinset.card
  equiv : ∀ a b w x, swap a b x ∈ F (exchange k a b w) ↔ x ∈ F w

theorem ranked {j : ℕ} (hj : 0 < j) (le : j ≤ k) (m : ℕ) :
    Predictor m k (top m j) where
  subset _ _ h := List.mem_toFinset.mpr (mem_top.mp h).1
  card := exact_size m j
  equiv _ _ _ _ := in_top hj le

def best (k : ℕ) (w : Word) (s : Cache) : ℕ :=
  if h : s.Nonempty then (s.exists_max_image (key k w) h).choose else 0

theorem best_spec {s : Cache} (ne : s.Nonempty) (k : ℕ) (w : Word) :
    best k w s ∈ s ∧ ∀ i ∈ s, key k w i ≤ key k w (best k w s) := by
  rw [best,dite_eq_left ne]
  exact (s.exists_max_image (key k w) ne).choose_spec

theorem best_eq {s v : Cache} (hk : 0 < k) (ne : s.Nonempty) (sub : s ⊆ w.toFinset)
    (eq : ∀ i, swap a b i ∈ v ↔ i ∈ s) :
    best k (exchange k a b w) v = swap a b (best k w s) := by
  let z := best k (exchange k a b w) v
  obtain ⟨h,g⟩ := best_spec ne k w
  have hit := (eq _).mpr h
  obtain ⟨(hz : z ∈ v),l⟩ := best_spec (show v.Nonempty from ⟨_,hit⟩) k (exchange k a b w)
  have u := (eq (swap a b z)).mp (by simpa)
  have e := g _ u
  have bound : key k (exchange k a b w) z ≤ key k (exchange k a b w) (swap a b (best k w s)) := by
    have r := (order (a:=a) (b:=b) hk (le_refl k)
      (List.mem_toFinset.mp (sub h)) (List.mem_toFinset.mp (sub u))).not.mpr (not_lt.mpr e)
    rw [swap_apply_self] at r
    exact le_of_not_gt r
  exact congrArg label (le_antisymm bound (l _ hit))

def missing (m k : ℕ) (F : Word → Cache) (w : Word) := top m k w \ F w
def extra (m k : ℕ) (F : Word → Cache) (w : Word) := F w \ top m k w

theorem extra_ne (hf : Predictor m k F) (ne : (missing m k F w).Nonempty) :
    (extra m k F w).Nonempty := by
  rw [← card_pos,extra,card_sdiff_comm ((hf.card w).trans (exact_size m k w).symm)]
  exact card_pos.mpr ne

theorem missing_eq (hk : 0 < k) (hf : Predictor m k F) (a b : ℕ) (w : Word) (i : ℕ) :
    swap a b i ∈ missing m k F (exchange k a b w) ↔ i ∈ missing m k F w := by
  rw [missing,missing,mem_sdiff,mem_sdiff,hf.equiv,in_top hk (le_refl k)]

theorem extra_eq (hk : 0 < k) (hf : Predictor m k F) (a b : ℕ) (w : Word) (i : ℕ) :
    swap a b i ∈ extra m k F (exchange k a b w) ↔ i ∈ extra m k F w := by
  rw [extra,extra,mem_sdiff,mem_sdiff,hf.equiv,in_top hk (le_refl k)]

def enter (m k : ℕ) (F : Word → Cache) (w : Word) := best k w (missing m k F w)
def leave (m k : ℕ) (F : Word → Cache) (w : Word) := best k w (extra m k F w)

theorem enter_eq (hk : 0 < k) (hf : Predictor m k F) (ne : (missing m k F w).Nonempty) (a b : ℕ) :
    enter m k F (exchange k a b w) = swap a b (enter m k F w) :=
  best_eq hk ne (fun _ h => (ranked hk le_rfl m).subset w (mem_sdiff.mp h).1)
    (missing_eq hk hf a b w)

theorem leave_eq (hk : 0 < k) (hf : Predictor m k F) (ne : (missing m k F w).Nonempty) (a b : ℕ) :
    leave m k F (exchange k a b w) = swap a b (leave m k F w) :=
  best_eq hk (extra_ne hf ne) (fun _ h => hf.subset w (mem_sdiff.mp h).1)
    (extra_eq hk hf a b w)

theorem missing_ne (hk : 0 < k) (hf : Predictor m k F) (a b : ℕ) (w : Word) :
    (missing m k F (exchange k a b w)).Nonempty ↔ (missing m k F w).Nonempty := by
  rw [image_of_iff (missing_eq hk hf a b w),image_nonempty]

def improve (m k : ℕ) (F : Word → Cache) (w : Word) : Cache :=
  if (missing m k F w).Nonempty then insert (enter m k F w) ((F w).erase (leave m k F w))
  else F w

theorem enter_mem (ne : (missing m k F w).Nonempty) :
    enter m k F w ∈ top m k w ∧ enter m k F w ∉ F w :=
  mem_sdiff.mp (best_spec ne k w).1

theorem leave_mem (hf : Predictor m k F) (ne : (missing m k F w).Nonempty) :
    leave m k F w ∈ F w ∧ leave m k F w ∉ top m k w :=
  mem_sdiff.mp (best_spec (extra_ne hf ne) k w).1

theorem improve_ok (hk : 0 < k) (hf : Predictor m k F) : Predictor m k (improve m k F) where
  subset w := by
    rw [improve]
    split
    next h =>
      exact insert_subset ((ranked hk le_rfl m).subset w (enter_mem h).1)
        (Subset.trans (erase_subset ..) (hf.subset w))
    exact hf.subset w
  card w := by
    rw [improve]
    split
    next h =>
      have out : enter m k F w ∉ (F w).erase (leave m k F w) :=
        fun e => (enter_mem h).2 (mem_erase.mp e).2
      have pos := card_pos.mpr (show (F w).Nonempty from ⟨_,(leave_mem hf h).1⟩)
      rw [card_insert_of_notMem out,card_erase_of_mem (leave_mem hf h).1,← hf.card w]
      omega
    exact hf.card w
  equiv a b w i := by
    simp only [improve,missing_ne hk hf]
    split
    next ne =>
      rw [enter_eq hk hf ne,leave_eq hk hf ne,mem_insert,mem_insert,mem_erase,mem_erase,
        hf.equiv,(swap a b).injective.eq_iff,Ne,Ne,(swap a b).injective.eq_iff]
    exact hf.equiv a b w i

theorem progress (hf : Predictor m k F) (w : Word) :
    (missing m k (improve m k F) w).card = (missing m k F w).card - 1 := by
  by_cases h : (missing m k F w).Nonempty
  · have eq : missing m k (improve m k F) w = (missing m k F w).erase (enter m k F w) := by
      ext i
      rw [missing,improve,ite_eq_left h,mem_sdiff,mem_insert,mem_erase,mem_erase,missing,mem_sdiff]
      have : i ∈ top m k w → i ≠ leave m k F w :=
        fun e s => (leave_mem hf h).2 (s ▸ e)
      tauto
    rw [eq,card_erase_of_mem (show enter m k F w ∈ missing m k F w from (best_spec h k w).1)]
  have eq : improve m k F w = F w := ite_eq_right h
  have z := not_nonempty_iff_eq_empty.mp h
  unfold missing at z ⊢
  simp [eq,z]

def partner (m k : ℕ) (F : Word → Cache) (w : Word) : Word :=
  if (missing m k F w).Nonempty then exchange k (enter m k F w) (leave m k F w) w else w

theorem partner_invol (hk : 0 < k) (hf : Predictor m k F) (w : Word) :
    partner m k F (partner m k F w) = w := by
  by_cases h : (missing m k F w).Nonempty
  · rw [partner,partner,ite_eq_left h,ite_eq_left ((missing_ne hk hf _ _ w).mpr h),enter_eq hk hf h,
      leave_eq hk hf h,swap_apply_left,swap_apply_right]
    have comm (x y : ℕ) (u : Word) : exchange k y x u = exchange k x y u := by
      induction u with
      | nil => rfl
      | cons i u ih =>
        rw [exchange,exchange,ih,switch,switch,swap_comm x y]
        simp only [and_comm]
    rw [comm (enter m k F w) (leave m k F w),invol]
  simp [partner,h]

theorem partner_legal {t : ℕ} (hk : 0 < k) (hf : Predictor m k F) (hw : w ∈ words n t) :
    partner m k F w ∈ words n t := by
  rw [partner]
  split
  next ne =>
    exact legal_exchange hk ((legal.mp hw).2 _ (mem_top.mp (enter_mem ne).1).1)
      ((legal.mp hw).2 _ (List.mem_toFinset.mp (hf.subset w (leave_mem hf ne).1))) hw
  exact hw

theorem partner_set (hf : Predictor m k F) (w : Word) : F (partner m k F w) = improve m k F w := by
  rw [partner,improve]
  split
  next h =>
    let a := enter m k F w
    let b := leave m k F w
    have na : a ∉ F w := (enter_mem h).2
    have ib : b ∈ F w := (leave_mem hf h).1
    have ne : a ≠ b := by rintro e; exact na (e.symm ▸ ib)
    change F (exchange k a b w) = insert a ((F w).erase b)
    ext i
    have e := hf.equiv a b w (swap a b i)
    rw [swap_apply_self] at e
    rw [e,mem_insert,mem_erase]
    by_cases x : i = a
    · simp [x,ib]
    by_cases y : i = b
    · simp [y,na,ne.symm]
    simp [x,y,swap_apply_of_ne_of_ne x y]
  rfl

end
end Lru.Exchange

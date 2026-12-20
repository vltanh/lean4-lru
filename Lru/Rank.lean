import Lru.Existence

/-!
Deterministic comparison of the actual demand cache Lru.play and the
best m seen pages by Lru.key. Words have chronological order.
-/
namespace Lru.Rank
open Finset

variable {m k x y : ℕ} {w : Word}

def ahead (k : ℕ) (w : Word) (y : ℕ) : Cache :=
  w.toFinset.filter fun z => key k w y < key k w z

def top (m k : ℕ) (w : Word) : Cache :=
  w.toFinset.filter fun y => (ahead k w y).card < m

@[simp] theorem mem_top : y ∈ top m k w ↔ y ∈ w ∧ (ahead k w y).card < m := by
  simp [top]

@[simp] theorem mem_ahead : x ∈ ahead k w y ↔ x ∈ w ∧ key k w y < key k w x := by
  simp [ahead]

theorem stamped (k x y : ℕ) (w : Word) : stamp k y w ≤ stamp k y (w ++ [x]) := by
  induction w with
  | nil => exact Nat.zero_le _
  | cons a w ih =>
    rw [List.cons_append,stamp,stamp]
    apply Nat.add_le_add ih
    have e : (a :: (w ++ [x])).count y = (a :: w).count y + [x].count y :=
      by rw [← List.cons_append, List.count_append]
    split <;> split <;> omega

theorem fixed (hk : 0 < k) (hy : y ∈ w) (hne : y ≠ x) :
    key k (w ++ [x]) y = key k w y := by
  have h : stamp k y (w ++ [x]) = stamp k y w := by
    clear hy
    induction w with
    | nil => simp [stamp, Ne.symm hne, Nat.not_le.mpr hk]
    | cons a w ih =>
      rw [List.cons_append,stamp,ih,stamp]
      have e : (a :: (w ++ [x])).count y = (a :: w).count y + [x].count y :=
        by rw [← List.cons_append, List.count_append]
      simp [e, Ne.symm hne]
  simp [key,h,List.count_append,Ne.symm hne,List.idxOf_append_of_mem hy]

theorem rises (k : ℕ) (hx : x ∈ w) : key k w x ≤ key k (w ++ [x]) x := by
  simp only [key, Prod.Lex.le_iff', ofLex_toLex, List.idxOf_append_of_mem hx,
    List.count_append]
  exact ⟨stamped _ _ _ _, fun _ => ⟨min_le_min_left _ (Nat.le_add_right _ _),
    fun _ => by simp⟩⟩

theorem keep (hk : 0 < k) (hx : x ∈ top m k w) : x ∈ top m k (w ++ [x]) := by
  obtain ⟨seen,rank⟩ := mem_top.mp hx
  refine mem_top.mpr ⟨by simp, lt_of_le_of_lt (card_le_card ?_) rank⟩
  intro z hz
  obtain ⟨zw,lt⟩ := mem_ahead.mp hz
  have ne : z ≠ x := by rintro rfl; exact lt_irrefl _ lt
  have s : z ∈ w := by simpa [ne] using zw
  rw [fixed hk s ne] at lt
  exact mem_ahead.mpr ⟨s,lt_of_le_of_lt (rises k seen) lt⟩

theorem old (hk : 0 < k) (hy : y ∈ top m k (w ++ [x])) (ne : y ≠ x) :
    y ∈ top m k w := by
  obtain ⟨seen,rank⟩ := mem_top.mp hy
  have s : y ∈ w := by simpa [ne] using seen
  refine mem_top.mpr ⟨s,lt_of_le_of_lt (card_le_card ?_) rank⟩
  intro z hz
  obtain ⟨zw,lt⟩ := mem_ahead.mp hz
  refine mem_ahead.mpr ⟨List.mem_append_left _ zw, ?_⟩
  rw [fixed hk s ne]
  by_cases e : z = x
  · subst z; exact lt_of_lt_of_le lt (rises k zw)
  rw [fixed hk zw e]
  exact lt

theorem size : (top m k w).card ≤ m := by
  by_cases ne : (top m k w).Nonempty
  · obtain ⟨a,ha,eq⟩ := mem_image.mp
      (((top m k w).image (key k w)).min'_mem (ne.image _))
    have sub : (top m k w).erase a ⊆ ahead k w a := by
      intro z hz
      obtain ⟨diff,mem⟩ := mem_erase.mp hz
      refine mem_ahead.mpr ⟨(mem_top.mp mem).1,lt_of_le_of_ne ?_ ?_⟩
      · rw [eq]; exact min'_le _ _ (mem_image_of_mem _ mem)
      · intro h
        exact diff (congrArg label h.symm)
    have b := card_le_card sub
    rw [card_erase_of_mem ha] at b
    have := (mem_top.mp ha).2
    omega
  · simp [not_nonempty_iff_eq_empty.mp ne]

theorem play_seen (hm : 0 < m) (hk : 0 < k) (h : y ∈ play m k w) : y ∈ w := by
  induction w using List.reverseRecOn with
  | nil => simp [play] at h
  | append_singleton w z ih =>
    rcases mem_insert.mp ((lru hm hk).only w z h) with e|e
    · simp [e]
    exact List.mem_append_left _ (ih e)


/-- If the new request ends up in the top set, a full-cache miss
cannot evict any other member of that set. -/
theorem safe (hm : 0 < m) (hk : 0 < k) (miss : x ∉ play m k w)
    (full : (play m k w).card = m) (ne : (play m k w).Nonempty)
    (hx : x ∈ top m k (w ++ [x])) :
    victim k w (play m k w) ne ∉ top m k (w ++ [x]) := by
  intro h
  let c := play m k w
  let v := victim k w c ne
  have hv : v ∈ c ∧ ∀ z ∈ c, key k w v ≤ key k w z := by
    obtain ⟨a,ha,e⟩ := mem_image.mp ((c.image (key k w)).min'_mem (ne.image _))
    have eq : v = a := by unfold v victim; rw [← e]; rfl
    rw [eq]
    exact ⟨ha,fun z hz => e ▸ min'_le _ _ (mem_image_of_mem (key k w) hz)⟩
  have sub : insert x c ⊆ top m k (w ++ [x]) := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact hx
    have sz := play_seen hm hk hz
    have sv := play_seen hm hk hv.1
    have ez : z ≠ x := fun eq => miss (eq ▸ hz)
    have ev : v ≠ x := fun eq => miss (eq ▸ hv.1)
    have lt : key k (w ++ [x]) v ≤ key k (w ++ [x]) z := by
      rw [fixed hk sz ez, fixed hk sv ev]
      exact hv.2 _ hz
    have bound : (ahead k (w ++ [x]) v).card < m := (mem_top.mp h).2
    refine mem_top.mpr ⟨List.mem_append_left _ sz, lt_of_le_of_lt (card_le_card ?_) bound⟩
    intro j hj
    obtain ⟨js,jr⟩ := mem_ahead.mp hj
    exact mem_ahead.mpr ⟨js,lt_of_le_of_lt lt jr⟩
  have b := le_trans (card_le_card sub) size
  unfold c at b
  rw [card_insert_of_not_mem miss,full] at b
  omega

def cost (c : Cache) (x : ℕ) : ℕ := if x ∈ c then 0 else 1

theorem one (hm : 0 < m) (hk : 0 < k) (w : Word) (x : ℕ) :
    cost (play m k w) x + (top m k (w ++ [x]) \ play m k (w ++ [x])).card ≤
    cost (top m k w) x + cost (top m k (w ++ [x])) x + (top m k w \ play m k w).card := by
  let d := (top m k w \ play m k w).erase x
  let f := top m k (w ++ [x]) \ play m k (w ++ [x])
  have paid : cost (play m k w) x + d.card ≤
      cost (top m k w) x + (top m k w \ play m k w).card := by
    have le : d.card ≤ (top m k w \ play m k w).card := card_le_card (erase_subset _ _)
    unfold cost
    by_cases c : x ∈ play m k w
    · rw [if_pos c]; omega
    by_cases t : x ∈ top m k w
    · have lt := card_lt_card (erase_ssubset (mem_sdiff.mpr ⟨t,c⟩))
      unfold d
      rw [if_neg c, if_pos t]; omega
    rw [if_neg c, if_neg t]; omega
  have common (z : ℕ) (h : z ∈ f) : z ∈ d ∨ (z ∈ play m k w ∧ z ∉ play m k (w ++ [x])) := by
    obtain ⟨a,b⟩ := mem_sdiff.mp h
    have ne : z ≠ x := by rintro rfl; exact b ((lru hm hk).admission w _)
    by_cases c : z ∈ play m k w
    · exact Or.inr ⟨c,b⟩
    exact Or.inl (mem_erase.mpr ⟨ne,mem_sdiff.mpr ⟨old hk a ne,c⟩⟩)
  have gain : f.card ≤ d.card + cost (top m k (w ++ [x])) x := by
    by_cases sub : f ⊆ d
    · exact le_trans (card_le_card sub) (Nat.le_add_right _ _)
    obtain ⟨a,ha,na⟩ := not_subset.mp sub
    have loss := (common a ha).resolve_left na
    have out : x ∉ play m k w := by
      intro h
      have e : play m k (w ++ [x]) = play m k w := (lru hm hk).hit w x h
      exact loss.2 (e.symm ▸ loss.1)
    have full := (play_loss loss.1 loss.2).1
    have ne : (play m k w).Nonempty := ⟨a,loss.1⟩
    let v := victim k w (play m k w) ne
    have only (z : ℕ) (hz : z ∈ f) (nz : z ∉ d) : z = v := by
      obtain ⟨b,bt⟩ := (common z hz).resolve_left nz
      rw [play_step,step, if_neg out, dif_pos ⟨full,ne⟩] at bt
      by_contra h
      exact bt (mem_insert_of_mem (mem_erase.mpr ⟨h,b⟩))
    have no : x ∉ top m k (w ++ [x]) := by
      intro inside
      have av := only a ha na
      apply safe hm hk out full ne inside
      change v ∈ top m k (w ++ [x])
      rw [← av]
      exact (mem_sdiff.mp ha).1
    have more : f ⊆ insert v d := by
      intro z hz
      by_cases h : z ∈ d
      · exact mem_insert_of_mem h
      exact mem_insert.mpr (.inl (only z hz h))
    rw [cost, if_neg no]
    exact le_trans (card_le_card more) (card_insert_le _ _)
  unfold f at gain
  omega

/-- The two predictors are evaluated immediately before and after the request. -/
def total (g : Word → ℕ → ℕ) (w : Word) : ℕ :=
  List.reverseRecOn (motive := fun _ => ℕ) w 0 fun u z n => n + g u z

@[simp] theorem total_snoc (g : Word → ℕ → ℕ) (w : Word) (x : ℕ) :
    total g (w ++ [x]) = total g w + g w x := List.reverseRecOn_concat _ _ _ _

def misses (m k : ℕ) := total fun w x => cost (play m k w) x
def before (m k : ℕ) := total fun w x => cost (top m k w) x
def afterRank (m k : ℕ) := total fun w x => cost (top m k (w ++ [x])) x

theorem rank_comparison (hm : 0 < m) (hk : 0 < k) (w : Word) :
    misses m k w + (top m k w \ play m k w).card ≤ before m k w + afterRank m k w ∧
    afterRank m k w ≤ before m k w := by
  unfold misses before afterRank
  induction w using List.reverseRecOn with
  | nil => simp [top,total]
  | append_singleton w x ih =>
    simp only [total_snoc]
    have step := one hm hk w x
    have mono : cost (top m k (w ++ [x])) x ≤ cost (top m k w) x := by
      unfold cost
      by_cases h : x ∈ top m k w
      · rw [if_pos h,if_pos (keep hk h)]
      rw [if_neg h]; split <;> omega
    constructor <;> omega

theorem twice (hm : 0 < m) (hk : 0 < k) (w : Word) : misses m k w ≤ 2 * before m k w := by
  have h := rank_comparison hm hk w
  omega

end Lru.Rank

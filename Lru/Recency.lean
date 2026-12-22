module

public import Lru.Potential

@[expose] public section

/-!
Identify the chronological one-stamp predictor and demand cache with
the newest-first gap definition of ordinary LRU in the entropy proof.
-/
namespace Lru.Exchange
noncomputable section
open Finset Rank Price
variable {n m k x y : ℕ} {p : Fin n → ℝ} {w : Word}

theorem newest (ne : y ≠ x) (w : Word) : key 1 (w ++ [x]) y < key 1 (w ++ [x]) x := by
  have h := (stamp_cut (x:=x) w [x] (by decide : 0 < 1)).mpr (by simp)
  have u := mt (stamp_cut (x:=y) w [x] (by decide : 0 < 1)).mp
    (show ¬1 ≤ [x].count y by simp [ne.symm])
  exact Prod.Lex.lt_iff.mpr (Or.inl (lt_of_le_of_lt (le_of_not_gt u) h))

theorem none_ahead (w : Word) (x : ℕ) : ahead 1 (w ++ [x]) x = ∅ := by
  apply not_nonempty_iff_eq_empty.mp
  rintro ⟨i,hi⟩
  have l := (mem_ahead.mp hi).2
  have ne : i ≠ x := by rintro rfl; exact lt_irrefl _ l
  exact not_lt_of_ge (newest ne w).le l

theorem ahead_step (hy : y ∈ w) (ne : y ≠ x) :
    ahead 1 (w ++ [x]) y = insert x (ahead 1 w y) := by
  ext z
  by_cases e : z = x
  · subst z; simp [newest ne w]
  rw [mem_ahead,mem_insert,mem_ahead,fixed (by decide) hy ne]
  by_cases hz : z ∈ w
  · rw [fixed (by decide) hz e]; simp [hz,e]
  simp [hz,e]

theorem in_chron {v : List (Fin n)} {i : Fin n} : i.val ∈ chron v ↔ i ∈ v := by
  simp [chron, Fin.val_inj]

theorem gap_ahead (m : ℕ) (i : Fin n) (v : List (Fin n)) (hi : i ∈ v)
    (s : Finset (Fin n)) (out : i ∉ s) :
    gap m i s v =
      if m ≤ ((s.image Fin.val) ∪ ahead 1 (chron v) i.val).card then 1 else 0 := by
  induction v generalizing s with
  | nil => simp at hi
  | cons j v ih =>
    rw [gap,chron_cons]
    by_cases eq : j = i
    · subst j
      simp [out,gate,none_ahead,card_image_of_injective _ Fin.val_injective]
    have u := (List.mem_cons.mp hi).resolve_left (Ne.symm eq)
    have ij : i.val ≠ j.val := fun e => eq (Fin.ext e.symm)
    rw [ite_eq_right eq,ih u _ (by simp [out,Ne.symm eq]),ahead_step (in_chron.mpr u) ij]
    have e : (insert j s).image Fin.val ∪ ahead 1 (chron v) i.val =
        s.image Fin.val ∪ insert j.val (ahead 1 (chron v) i.val) := by
      rw [image_insert]; ext; simp
    rw [e]

theorem ordinary_path (m : ℕ) (v : List (Fin n)) :
    (before m 1 (chron v) : ℝ) = LRU m v := by
  unfold before
  induction v with
  | nil => simp [chron,total,LRU,distinct,again]
  | cons i v ih =>
    rw [chron_cons,total_snoc,Nat.cast_add,ih]
    unfold LRU distinct
    rw [again,List.toFinset_cons]
    by_cases h : i ∈ v
    · rw [insert_eq_of_mem (List.mem_toFinset.mpr h),gap_ahead m i v h ∅ (by simp)]
      by_cases l : (ahead 1 (chron v) i.val).card < m
      · simp [cost,h,in_chron,l,not_le.mpr l]
      simp [cost,h,in_chron,l,le_of_not_gt l]; ring
    rw [gap_first m i ∅ v h,card_insert_of_notMem (by simpa using h)]
    simp [cost,in_chron,h]; ring

theorem ordinary_mean (p : Fin n → ℝ) (m t : ℕ) :
    predicted p m 1 t = avg p t (LRU m) := by
  unfold predicted mean
  simp_rw [ordinary_path]

theorem ordinary_cache (hm : 0 < m) (w : Word) : top m 1 w = play m 1 w := by
  induction w using List.reverseRecOn with
  | nil => simp [play,Rank.top]
  | append_singleton w x ih =>
    have inside : x ∈ top m 1 (w ++ [x]) := by simp [none_ahead,hm]
    by_cases h : x ∈ top m 1 w
    · have e : play m 1 (w ++ [x]) = play m 1 w :=
        (lru hm (by decide : 0 < 1)).hit w x (ih ▸ h)
      rw [e,fixed_top (by decide) (fun _ => h),ih]
    exact eq_of_subset_of_card_le (reset hm (by decide) h inside)
      (by rw [fill hm (by decide),exact_size])

theorem ordinary_actual (p : Fin n → ℝ) (hm : 0 < m) (t : ℕ) :
    actual p m 1 t = avg p t (LRU m) := by
  rw [← ordinary_mean]
  unfold actual predicted misses before
  simp_rw [ordinary_cache hm]

theorem actual_recur (hm : 0 < m) (hk : 0 < k) (hn : ∑ i, p i = 1) (t : ℕ) :
    actual p m k (t+1) = actual p m k t + mean p t (fun w => 1 - score p (play m k w)) := by
  unfold actual misses
  rw [total_step hn]
  congr 1
  apply mean_eq
  intro w hw
  exact cost_mean hn (Subset.trans (fun _ h => List.mem_toFinset.mpr (play_seen hm hk h)) hw)

theorem flat_score {r : ℝ} (const : ∀ i, p i = r) {c : Cache} (sub : c ⊆ range n) :
    score p c = c.card * r := by
  unfold score
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_congr rfl
  intro i hi
  rw [extend,dite_eq_left (mem_range.mp (sub hi)),const]

/-- Every history length has exactly the same expected demand cost for
uniform requests, including the initial fill. -/
theorem uniform_actual (hm : 0 < m) (hk : 0 < k) (hn : ∑ i, p i = 1)
    {r : ℝ} (const : ∀ i, p i = r) (t : ℕ) :
    actual p m k t = avg p t (LRU m) := by
  rw [← ordinary_mean]
  induction t with
  | zero => simp [actual,predicted,mean,avg,chron,misses,before,total]
  | succ t ih =>
    rw [actual_recur hm hk hn,predicted_step hn,ih]
    congr 1
    apply mean_eq
    intro w hw
    rw [flat_score const (Subset.trans (show play m k w ⊆ w.toFinset from
        fun _ h => List.mem_toFinset.mpr (play_seen hm hk h)) hw),
      flat_score const (Subset.trans ((ranked (by decide : 0 < 1) le_rfl m).subset w) hw),
      fill hm hk,exact_size]

end
end Lru.Exchange

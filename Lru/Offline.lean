import Lru.Stream
namespace Lru.Price
noncomputable section
open Finset Real Filter Topology
variable {I : Type} [DecidableEq I] [Fintype I]

/-- All legal pager paths, with newest request on the left. The existential
choice of victim can use the entire word. -/
inductive Run (k : ℕ) : List I → Finset I → ℕ → Prop
  | start : Run k [] ∅ 0
  | hit {w c m i} : Run k w c m → i ∈ c → Run k (i::w) c m
  | fill {w c m i} : Run k w c m → i ∉ c → c.card < k → Run k (i::w) (insert i c) (m+1)
  | evict {w c m i j} : Run k w c m → i ∉ c → c.card = k → j ∈ c →
      Run k (i::w) (insert i (c.erase j)) (m+1)

variable {k : ℕ} {w z : List I} {c : Finset I} {m : ℕ}
omit [Fintype I] in
theorem Run.cap (r : Run k w c m) : c.card ≤ k := by
  induction r with
  | start => simp
  | hit _ _ ih => exact ih
  | fill _ _ h _ => exact (card_insert_le ..).trans h
  | evict _ _ h hj _ =>
    apply (card_insert_le ..).trans
    have := card_pos.mpr ⟨_,hj⟩
    rw [card_erase_of_mem hj]; omega

omit [Fintype I] in
theorem exists_run (hk : 0 < k) (w : List I) : ∃ m, ∃ c, Run k w c m := by
  induction w with
  | nil => exact ⟨0,∅,.start⟩
  | cons i w ih =>
    obtain ⟨m,c,r⟩ := ih
    by_cases h : i ∈ c
    · exact ⟨_,_,r.hit h⟩
    rcases r.cap.eq_or_lt with e | e
    · obtain ⟨j,hj⟩ := card_pos.mp (hk.trans_eq e.symm)
      exact ⟨_,_,r.evict h e hj⟩
    exact ⟨_,_,r.fill h e⟩

open Classical in
def OPT (hk : 0 < k) (w : List I) : ℝ := (Nat.find (exists_run hk w) : ℝ)

theorem optimal (hk : 0 < k) (w : List I) :
    ∃ m c, Run k w c m ∧ (m:ℝ) = OPT hk w := by
  classical
  obtain ⟨c,hc⟩ := Nat.find_spec (exists_run hk w)
  exact ⟨_,c,hc,rfl⟩

theorem best (hk : 0 < k) (r : Run k w c m) : OPT hk w ≤ (m:ℝ) := by
  classical
  exact Nat.cast_le.mpr (Nat.find_min' (exists_run hk w) ⟨c,r⟩)

omit [Fintype I] in
theorem cut_run (r : Run k (w ++ z) c m) :
    ∃ n a, Run k z a n ∧ n ≤ m ∧ (w.toFinset ∪ c).card + n ≤ a.card + m := by
  induction w generalizing c m with
  | nil => exact ⟨m,c,r,le_rfl,by simp⟩
  | cons i w ih =>
    rw [List.cons_append] at r
    cases r with
    | @hit w' b m i' prev h =>
      obtain ⟨n,a,g,e,d⟩ := ih prev
      refine ⟨n,a,g,e,?_⟩
      rw [List.toFinset_cons,insert_union,insert_eq_of_mem (mem_union_right _ h)]
      exact d
    | @fill w' b m i' prev _ _ =>
      obtain ⟨n,a,g,e,d⟩ := ih prev
      refine ⟨n,a,g,by omega,?_⟩
      rw [List.toFinset_cons,insert_union,union_insert,insert_idem]
      have := card_insert_le i (w.toFinset ∪ b)
      omega
    | @evict w' b m i' j prev _ _ _ =>
      obtain ⟨n,a,g,e,d⟩ := ih prev
      refine ⟨n,a,g,by omega,?_⟩
      rw [List.toFinset_cons,insert_union,union_insert,insert_idem]
      have := card_insert_le i (w.toFinset ∪ b.erase j)
      have h := card_le_card (union_subset_union (Subset.refl w.toFinset) (erase_subset j b))
      omega

theorem compulsory (hk : 0 < k) (w : List I) : distinct w ≤ OPT hk w := by
  obtain ⟨m,c,r,eq⟩ := optimal hk w
  obtain ⟨n,a,g,_,d⟩ := cut_run (w:=w) (z:=[]) (by simpa using r : Run k (w++[]) c m)
  cases g
  simp at d
  rw [← eq]
  exact Nat.cast_le.mpr ((card_le_card (subset_union_left ..)).trans d)

theorem block_pay (hk : 0 < k) (w z : List I) :
    distinct w + OPT hk z ≤ OPT hk (w++z) + k := by
  obtain ⟨m,c,r,eq⟩ := optimal hk (w++z)
  obtain ⟨n,a,g,_,d⟩ := cut_run r
  have h := card_le_card (show w.toFinset ⊆ w.toFinset ∪ c from subset_union_left)
  have t := g.cap
  have e : w.toFinset.card + n ≤ m+k := by omega
  rw [← eq]
  apply le_trans (add_le_add le_rfl (best hk g))
  unfold distinct
  exact_mod_cast e

variable {p : I → ℝ} (hp : ∀ i, 0 < p i) (hn : ∑ i, p i = 1)
include hp hn in
theorem block_avg (hk : 0 < k) (n m : ℕ) :
    avg p n distinct + avg p m (OPT hk) ≤ avg p (n+m) (OPT hk) + k := by
  have h (w : List I) := av_mono p m (fun z => distinct w + OPT hk z) (fun z => OPT hk (w++z)+k) hp (block_pay hk w)
  simp only [av_add,av_const p m hn] at h
  have g := av_mono p n _ _ hp h
  rw [concat p n]
  simpa only [av_add,av_const p n hn] using g

include hp hn in
theorem distinct_avg (n m : ℕ) :
    avg p (n+m) distinct ≤ avg p n distinct + avg p m distinct := by
  have le (w z : List I) : distinct (w++z) ≤ distinct w + distinct z := by
    unfold distinct
    rw [List.toFinset_append]
    exact_mod_cast card_union_le _ _
  have h (w : List I) := av_mono p m _ _ hp (le w)
  simp only [av_add,av_const p m hn] at h
  rw [concat p n]
  simpa only [av_add,av_const p n hn] using av_mono p n _ _ hp h

include hp hn in
theorem dist_mono : Monotone (fun n => avg p n distinct) := by
  apply monotone_nat_of_le_succ
  intro n
  have e (i : I) (w : List I) : distinct w ≤ distinct (i::w) := by
    unfold distinct; rw [List.toFinset_cons]
    exact Nat.cast_le.mpr (card_le_card (subset_insert ..))
  rw [avg]
  calc
    _ = ∑ i, p i * avg p n distinct := by rw [← sum_mul,hn,one_mul]
    _ ≤ _ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (av_mono p n _ _ hp (e i)) (hp i).le

end
end Lru.Price

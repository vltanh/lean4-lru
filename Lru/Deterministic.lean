module

public import Lru.Projected

@[expose] public section

namespace Lru.Price
noncomputable section
open Finset Real Filter Topology
variable {I : Type} [DecidableEq I] [Fintype I]

/- Each interval starting at an offline miss and ending before the next one
touches at most k distinct pages. Each pays for at most one LRU miss. -/
def fresh (k : ℕ) (c : Finset I) (w : List I) (i : I) : Prop :=
  i ∈ w ∧ ∀ s ⊆ c, gap k i s w = 0

variable {k m : ℕ} {c : Finset I} {w : List I} {i : I}
theorem new_fresh (hi : i ∈ c) (cap : c.card ≤ k) : fresh k c (i::w) i := by
  refine ⟨by simp,?_⟩
  intro s sub
  rw [gap,ite_eq_left rfl]
  split
  · rfl
  next h =>
    have a := (card_lt_card (show s ⊂ c from ⟨sub,fun r => h (r hi)⟩)).trans_le cap
    simp [gate,a]

theorem keep_fresh {x : I} (hi : i ∈ c) (cap : c.card ≤ k) (fr : fresh k c w x) :
    fresh k c (i::w) x := by
  by_cases h : i=x
  · subst x;exact new_fresh hi cap
  refine ⟨List.mem_cons_of_mem _ fr.1,?_⟩
  intro s sub
  rw [gap,ite_eq_right h]
  exact fr.2 _ (insert_subset hi sub)

theorem det_path (r : Run k w c m) (hk : 0 < k) :
    LRU k w ≤ k*(m:ℝ) ∧
    (m ≠ 0 → ∃ s ⊆ c, (∀ i ∈ s, fresh k c w i) ∧ LRU k w+k ≤ k*(m:ℝ)+s.card) := by
  have miss {v : List I} {b : Finset I} {z : ℕ} {x : I}
      (u : LRU k v ≤ k*(z:ℝ)) (hx : x ∈ b) (cap : b.card ≤ k) :
      LRU k (x::v) ≤ k*((z+1:ℕ):ℝ) ∧
      (z+1 ≠ 0 → ∃ s ⊆ b, (∀ i ∈ s, fresh k b (x::v) i) ∧
        LRU k (x::v)+k ≤ k*((z+1:ℕ):ℝ)+s.card) := by
    have g := next_le k x v
    have ph : (1:ℝ) ≤ k := by exact_mod_cast hk
    constructor
    · push_cast;linarith
    intro _
    refine ⟨{x},singleton_subset_iff.mpr hx,?_,?_⟩
    · simp only [mem_singleton];rintro i rfl;exact new_fresh hx cap
    simp only [card_singleton];push_cast;linarith
  induction r with
  | start => simp [LRU,distinct,again]
  | fill a hx hl ih => exact miss ih.1 (mem_insert_self ..) (a.fill hx hl).cap
  | evict a hx hl hj ih => exact miss ih.1 (mem_insert_self ..) (a.evict hx hl hj).cap
  | @hit v b z x a hx ih =>
    have nz : z ≠ 0 := by
      intro e
      have p := (card_pos.mpr (show v.toFinset.Nonempty from ⟨x,List.mem_toFinset.mpr
        (Split.run_mem a hx)⟩))
      have l := le_trans (compulsory hk v) (best hk a)
      rw [e,Nat.cast_zero] at l
      exact not_le.mpr (Nat.cast_pos.mpr p) l
    obtain ⟨s,sub,f,u⟩ := ih.2 nz
    have t := insert_subset hx sub
    have h : LRU k (x::v)+k ≤ k*(z:ℝ)+(insert x s).card := by
      by_cases xs : x ∈ s
      · obtain ⟨mem,good⟩ := f x xs
        rw [insert_eq_of_mem xs,show LRU k (x::v) = LRU k v by
          simp [LRU,again,distinct,mem,good ∅ (empty_subset _)]]
        exact u
      rw [card_insert_of_notMem xs]
      push_cast;linarith [next_le k x v]
    constructor
    · have l : ((insert x s).card:ℝ) ≤ k := Nat.cast_le.mpr ((card_le_card t).trans a.cap)
      linarith
    intro _
    refine ⟨_,t,?_,h⟩
    intro j hj
    rcases mem_insert.mp hj with rfl|g
    · exact new_fresh hx a.cap
    exact keep_fresh hx a.cap (f j g)

theorem det_bound {p : I → ℝ} (hp : ∀ i, 0 < p i) (hk : 0 < k) (n : ℕ) :
    avg p n (LRU k) ≤ k*avg p n (OPT hk) := by
  rw [← av_mul]
  apply av_mono _ _ _ _ hp
  intro w
  obtain ⟨m,c,r,e⟩ := optimal hk w
  rw [← e]
  exact (det_path r hk).1
end
end Lru.Price

import Lru.Policy

namespace Lru
noncomputable section

/-- The guards are arbitrary distinct pages numbered 4 or higher. -/
def guards (l : ℕ) : Cache := (Finset.range l).image (fun x => x + 4)
theorem guards_size (l : ℕ) : (guards l).card = l := by
  rw [guards, Finset.card_image_of_injective _ (by intro a b h; simp at h; exact h)]
  simp
theorem guards_low {i : ℕ} (l : ℕ) (hi : i < 4) : i ∉ guards l := by
  simp only [guards, Finset.mem_image, Finset.mem_range]
  rintro ⟨x,_,hx⟩
  omega

def blocks (k : ℕ) (s : Cache) : Word :=
  s.toList.flatMap (fun a => List.replicate k a)

theorem blocks_in {s : Cache} {y : ℕ} (k : ℕ) (h : y ∈ s) :
    k ≤ (blocks k s).count y := by
  suffices ∀ w : Word, y ∈ w →
      k ≤ (w.flatMap (fun a => List.replicate k a)).count y from
    this s.toList (by simpa using h)
  intro w
  induction w with
  | nil => simp
  | cons x w ih =>
    intro mem
    rw [List.flatMap_cons,List.count_append]
    rcases List.mem_cons.mp mem with e|e
    · subst x; simp
    · have := ih e; omega

theorem blocks_out {s : Cache} {y : ℕ} (k : ℕ) (h : y ∉ s) :
    (blocks k s).count y = 0 := by
  apply List.count_eq_zero.mpr
  simp only [blocks, List.mem_flatMap, Finset.mem_toList, List.mem_replicate]
  rintro ⟨x,hx,_,rfl⟩
  exact h hx

/-- Labels A,B,C,D are 0,1,2,3. The two histories differ at exactly
one position, the argument x. l counts guards, K = j+2. -/
def mix (j l x : ℕ) : Word :=
  List.replicate (j+1) 0 ++ List.replicate (j+2) 1 ++
  blocks (j+2) (guards l) ++ [x] ++ List.replicate (j+2) 2 ++
  List.replicate (j+1) 3 ++ [0] ++ [3]

theorem mix_observe (j l : ℕ) (p : Word) :
    observe (j+2) (p ++ mix j l 2) = observe (j+2) (p ++ mix j l 3) := by
  let u := List.replicate (j+2) 2 ++ List.replicate (j+1) 3 ++ [0] ++ [3]
  let q := p ++ List.replicate (j+1) 0 ++ List.replicate (j+2) 1 ++ blocks (j+2) (guards l)
  have eq : observe (j+2) (q ++ 2::u) = observe (j+2) (q ++ 3::u) := by
    have hc : j+2 ≤ u.count 2 := by simp [u, List.count_replicate, List.count_singleton]
    have hd : j+2 ≤ u.count 3 := by simp [u, List.count_replicate, List.count_singleton]
    apply prepend_observe
    · simp only [observe, if_pos hc, if_pos hd]
    intro x
    by_cases h : 2 = x
    · subst x; simp [List.count_cons]; omega
    by_cases h' : 3 = x
    · subst x; simp [List.count_cons]; omega
    simp [List.count_cons,h,h']
  simpa only [mix,q,u,List.append_assoc,List.cons_append,List.nil_append] using eq

theorem mix_left (j l : ℕ) (R : Rule (l+3) (j+2)) (p : Word) :
    R.run (p ++ mix j l 2) = insert 3 (insert 1 (insert 2 (guards l))) := by
  let u := List.replicate (j+2) 1 ++ blocks (j+2) (guards l) ++ [2] ++
    List.replicate (j+2) 2 ++ List.replicate (j+1) 3 ++ [0]
  have cut : Exact (j+2) u (insert 1 (insert 2 (guards l))) := by
    intro x
    by_cases g : x ∈ guards l
    · have := blocks_in (j+2) g
      simp only [u, List.count_append,Finset.mem_insert, g, or_true, iff_true]; omega
    simp only [u, List.count_append, blocks_out _ g, List.count_replicate,
      List.count_singleton, beq_iff_eq, Finset.mem_insert, g]
    split_ifs <;> simp_all only [or_false, or_true, true_or, iff_false, iff_true] <;> omega
  have hc : (insert 1 (insert 2 (guards l))).card + 1 = l+3 := by
    rw [Finset.card_insert_of_not_mem (by simp [guards_low (i:=1) l (by decide)]),
      Finset.card_insert_of_not_mem (guards_low l (by decide)), guards_size]
  have f := R.force (by omega) (p ++ List.replicate (j+1) 0) u _ hc cut 3
    (by simp [guards_low (i:=3) l (by decide)])
  simpa only [mix,u,List.append_assoc] using f

theorem mix_right (j l : ℕ) (R : Rule (l+3) (j+2)) (p : Word) :
    R.run (p ++ mix j l 3) = insert 0 (insert 3 (insert 2 (guards l))) := by
  let u := blocks (j+2) (guards l) ++ [3] ++ List.replicate (j+2) 2 ++ List.replicate (j+1) 3
  have cut : Exact (j+2) u (insert 3 (insert 2 (guards l))) := by
    intro x
    by_cases g : x ∈ guards l
    · have := blocks_in (j+2) g
      simp only [u, List.count_append,Finset.mem_insert, g, or_true, iff_true]; omega
    simp only [u, List.count_append, blocks_out _ g, List.count_replicate,
      List.count_singleton, beq_iff_eq, Finset.mem_insert, g]
    split_ifs <;> simp_all only [or_false, or_true, true_or, iff_false, iff_true] <;> omega
  have hc : (insert 3 (insert 2 (guards l))).card + 1 = l+3 := by
    rw [Finset.card_insert_of_not_mem (by simp [guards_low (i:=3) l (by decide)]),
      Finset.card_insert_of_not_mem (guards_low l (by decide)), guards_size]
  let q := p ++ List.replicate (j+1) 0 ++ List.replicate (j+2) 1
  have f := R.force (by omega) q u _ hc cut 0 (by simp [guards_low (i:=0) l (by decide)])
  have hh := R.hit ((q ++ u) ++ [0]) 3 (by rw [f]; simp)
  rw [f] at hh
  simpa only [mix,u,q,List.append_assoc] using hh

theorem not_recoverable (j l : ℕ) (R : Rule (l+3) (j+2)) : ¬ Recoverable R := by
  intro h
  have eq := h _ _ (mix_observe j l [])
  rw [mix_left, mix_right] at eq
  have f : 0 ∈ insert 3 (insert 1 (insert 2 (guards l))) := by rw [eq]; simp
  simp [guards_low (i:=0) l (by decide)] at f

/-- General pointwise obstruction. The middle word can contain *any*
number of arbitrary requests. Only the last cut is used. -/
theorem pointwise_run (j l : ℕ) (R : Rule (l+2) (j+2)) (p : Word) :
    R.run (p ++ blocks (j+2) (guards l) ++ List.replicate (j+2) 0 ++ [2] ++ [0]) =
    insert 2 (insert 0 (guards l)) := by
  let u := blocks (j+2) (guards l) ++ List.replicate (j+2) 0
  have cut : Exact (j+2) u (insert 0 (guards l)) := by
    intro x
    by_cases g : x ∈ guards l
    · have := blocks_in (j+2) g
      simp only [u,List.count_append,Finset.mem_insert,g,or_true,iff_true]; omega
    simp only [u,List.count_append,blocks_out _ g,List.count_replicate,beq_iff_eq,
      Finset.mem_insert,g]
    split_ifs <;> simp_all only [or_false, or_true, true_or, iff_false, iff_true] <;> omega
  have hc : (insert 0 (guards l)).card + 1 = l+2 := by
    rw [Finset.card_insert_of_not_mem (guards_low l (by decide)), guards_size]
  have f := R.force (by omega) p u _ hc cut 2 (by simp [guards_low (i:=2) l (by decide)])
  have hh := R.hit ((p ++ u) ++ [2]) 0 (by rw [f]; simp)
  rw [f] at hh
  simpa only [u,List.append_assoc] using hh
end
end Lru

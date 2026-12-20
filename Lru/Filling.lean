import Lru.Initial

/-! An empty start. Sum all ordered distinct prefixes, retaining their
common subprobability mass even when the controller randomizes. -/
namespace Lru.Barrier
open Finset
noncomputable section
variable {H S X : Type} [Fintype H] [Fintype S] [Fintype X] [DecidableEq X]
variable {m : ℕ} {c : S → Finset X}

structure Filling (m : ℕ) (c : S → Finset X) extends Demand S X c where
  fill (s x z) : 0 < T s x z → (c z).card = min m (insert x (c s)).card

def mass (n t : ℕ) (b : ℝ) := (n.descFactorial t : ℝ)*b^t

/- Subprobability common to every hidden law. Only the probability
floor b is needed. At t=m it is supported entirely on full caches. -/
omit [Fintype H] in
theorem distinct_fill (D : ℕ → Filling m c) (law : H → X → ℝ)
    (b : ℝ) (pb : 0 < b) (lo : ∀ i x, b ≤ law i x)
    (μ : S → ℝ) (nn : ∀ s, 0 ≤ μ s) (norm : ∑ s, μ s = 1)
    (start : ∀ s, 0 < μ s → (c s).card = 0)
    (t : ℕ) (ht : t ≤ m) :
    ∃ f : S → ℝ, (∀ s, 0 ≤ f s) ∧ (∑ s, f s) = mass (Fintype.card X) t b ∧
      (∀ s, 0 < f s → (c s).card = t) ∧
      (∀ i s, f s ≤ chain (fun j => (D j).toDemand) law μ t i s) := by
  induction t with
  | zero => exact ⟨μ,nn,by simp [norm,mass],start, fun i s => le_rfl⟩
  | succ t ih =>
    obtain ⟨f,hf,tot,supp,dom⟩ := ih (by omega)
    let K (s z : S) := ∑ x ∈ (c s)ᶜ, b * (D t).T s x z
    have kp (s z : S) : 0 ≤ K s z :=
      sum_nonneg fun x _ => mul_nonneg pb.le ((D t).nn ..)
    refine ⟨fun z => ∑ s, f s * K s z,fun z =>
      sum_nonneg fun s _ => mul_nonneg (hf _) (kp ..),?_,?_,?_⟩
    · rw [sum_comm]
      calc
        _ = ∑ s, f s * (((Fintype.card X - t : ℕ) : ℝ)*b) := by
          apply sum_congr rfl
          intro s _
          rw [← mul_sum]
          rcases (hf s).eq_or_lt with e | e
          · rw [← e,zero_mul,zero_mul]
          unfold K
          rw [sum_comm]
          simp only [← mul_sum,(D t).normalized,mul_one,sum_const,nsmul_eq_mul,
            Finset.card_compl,supp s e]
        _ = _ := by
          rw [← sum_mul,tot]
          simp only [mass,Nat.descFactorial_succ,Nat.cast_mul,pow_succ]
          ring
    · intro z hz
      by_contra ne
      refine (ne_of_gt hz) (sum_eq_zero ?_)
      intro s _
      rcases (hf s).eq_or_lt with e | e
      · rw [← e,zero_mul]
      apply mul_eq_zero_of_right
      apply sum_eq_zero
      intro x hx
      have nx := mem_compl.mp hx
      apply mul_eq_zero_of_right
      apply le_antisymm _ ((D t).nn ..)
      by_contra! pos
      apply ne
      rw [(D t).fill _ _ _ pos,card_insert_of_not_mem nx,supp s e,min_eq_right ht]
    · intro i z
      rw [chain]
      apply sum_le_sum
      intro s _
      refine mul_le_mul (dom i s) ?_ (kp ..) ((hf s).trans (dom i s))
      apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (c s)ᶜ)
        (fun x _ _ => mul_nonneg (pb.le.trans (lo i x)) ((D t).nn s x z)))
      exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (lo i x) ((D t).nn ..)

abbrev Full (m : ℕ) (c : S → Finset X) := {s : S // (c s).card = m}

def restrict (D : Filling m c) : Demand (Full m c) X (fun s => c s.val) where
  T s x z := D.T s x z
  nn s x z := D.nn s x z
  normalized := by
    intro s x
    have e := Fintype.sum_subtype_add_sum_subtype (fun z => (c z).card = m) (D.T s x)
    have zer : (∑ z : {z : S // ¬(c z).card = m}, D.T s x z) = 0 := by
      apply sum_eq_zero
      intro z _
      apply le_antisymm _ (D.nn ..)
      by_contra! p
      apply z.property
      rw [D.fill _ _ _ p,min_eq_left]
      exact s.property.ge.trans (card_le_card (subset_insert x (c s.val)))
    rw [zer,add_zero,D.normalized] at e
    exact e
  admission s x z := D.admission s x z
  only s x z := D.only s x z

omit [Fintype X] [DecidableEq X] in
theorem full_part (m : ℕ) (c : S → Finset X) (f : S → ℝ) (nn : ∀ s, 0 ≤ f s) :
    (∑ s : Full m c, f s) ≤ ∑ s, f s := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun s => (c s).card = m) f]
  exact le_add_of_nonneg_right (sum_nonneg fun s _ => nn _)


omit [Fintype X] [DecidableEq X] in
theorem full_sum (m : ℕ) (c : S → Finset X) (f : S → ℝ) (nn : ∀ s, 0 ≤ f s)
    (supp : ∀ s, 0 < f s → (c s).card = m) :
    (∑ s : Full m c, f s) = ∑ s, f s := by
  have e := Fintype.sum_subtype_add_sum_subtype (fun z => (c z).card = m) f
  have zer : (∑ s : {s : S // ¬(c s).card = m}, f s) = 0 := by
    apply sum_eq_zero
    intro s _
    exact le_antisymm (not_lt.mp (fun lt => s.property (supp s lt))) (nn _)
  rw [zer,add_zero] at e
  exact e

theorem mass_pos {n t : ℕ} (ht : t ≤ n) {b : ℝ} (pb : 0 < b) : 0 < mass n t b := by
  have hp : 0 < n.descFactorial t := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Nat.descFactorial_succ]
      exact Nat.mul_pos (by omega) (ih (by omega))
  unfold mass
  positivity

omit [Fintype S] [Fintype X] [Fintype H] in
theorem slack (h : ℕ) (a b : ℝ) (ab : b < a) (pb : 0 < b)
    (law : H → X → ℝ) (core : H → Finset X)
    (pages : ∀ i x, law i x = if x ∈ core i then a else b)
    (head : ∀ i, (core i).card = h) (cap : ∀ s, (c s).card ≤ h+1)
    (s : S) (i : H) :
    0 ≤ (h:ℝ)*a + b - ∑ x ∈ c s, law i x := by
  let G := (c s).filter (fun x => x ∈ core i)
  have sub : G ⊆ core i := fun _ hx => (mem_filter.mp hx).2
  have two : (∑ x ∈ c s, law i x) = ((c s).card:ℝ)*b + (G.card:ℝ)*(a-b) := by
    calc
      _ = ∑ x ∈ c s, (b + if x ∈ core i then a-b else 0) := by
        apply sum_congr rfl
        intro x _
        rw [pages]; split <;> ring
      _ = _ := by
        rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  rw [two]
  have x : (G.card:ℝ) ≤ h := by exact_mod_cast (card_le_card sub).trans (head i).le
  have y : ((c s).card:ℝ) ≤ h+1 := by exact_mod_cast cap s
  linarith [mul_le_mul_of_nonneg_right x (sub_nonneg.mpr ab.le),
    mul_le_mul_of_nonneg_right y pb.le]

omit [Fintype H] in
theorem chain_pos (D : ℕ → Filling m c) (law : H → X → ℝ)
    (lo : ∀ i x, 0 ≤ law i x) (μ : S → ℝ) (nn : ∀ s, 0 ≤ μ s)
    (t : ℕ) (i : H) (s : S) :
    0 ≤ chain (fun j => (D j).toDemand) law μ t i s := by
  induction t generalizing s with
  | zero => exact nn _
  | succ t ih =>
    exact sum_nonneg fun y _ => mul_nonneg (ih y)
      (sum_nonneg fun x _ => mul_nonneg (lo ..) ((D t).nn ..))


/-- Quantitative lower bound from empty, allowing arbitrary partial
configurations. Only full configurations count toward the cap.
For m = h+1 the horizon is m+N+1. The left factor counts every ordered
distinct prefix, rather than selecting one particular prefix. -/
theorem empty_lower [Nonempty H]
    (h : ℕ) (a b : ℝ) (ab : b < a) (pb : 0 < b) (ub : b ≤ 1)
    (law : H → X → ℝ) (core : H → Finset X)
    (pages : ∀ i x, law i x = if x ∈ core i then a else b)
    (lawNorm : ∀ i, ∑ x, law i x = 1)
    (head : ∀ i, (core i).card = h) (inj : Function.Injective core)
    (cap : ∀ s, (c s).card ≤ h+1) (room : h+1 < Fintype.card X)
    (many : 2 ≤ Fintype.card H) (allHeads : Fintype.card H = (Fintype.card X).choose h)
    (storage : Fintype.card (Full (h+1) c) ≤ (h+1) * (Fintype.card X).choose (h+1))
    (D : ℕ → Filling (h+1) c) (μ : S → ℝ) (nn : ∀ s, 0 ≤ μ s)
    (norm : ∑ s, μ s = 1) (start : ∀ s, 0 < μ s → (c s).card = 0) (N : ℕ) :
    mass (Fintype.card X) (h+1) b *
      ((N:ℝ) * (outside (Fintype.card X) (h+1) b * ((b/a)^2 * b)) * (a-b)) ≤
      ∑ t ∈ range (h+1+(N+1)),
        excess h a b law c (chain (fun j => (D j).toDemand) law μ t) := by
  have lo (i x) : b ≤ law i x := by rw [pages]; split <;> linarith
  obtain ⟨f,hf,tot,supp,dom⟩ := distinct_fill D law b pb lo μ nn norm start (h+1) le_rfl
  let F := Full (h+1) c
  let w := mass (Fintype.card X) (h+1) b
  have pw : 0 < w := mass_pos room.le pb
  have tot' : (∑ s : F, f s) = w := (full_sum (h+1) c f hf supp).trans tot
  let ν (s : F) := w⁻¹ * f s
  have nv : ∀ s, 0 ≤ ν s := fun s => mul_nonneg (inv_nonneg.mpr pw.le) (hf _)
  have nv1 : ∑ s, ν s = 1 := by
    unfold ν
    rw [← mul_sum,tot',inv_mul_cancel₀ pw.ne']
  let P := chain (fun j => (D j).toDemand) law μ
  have np (t i s) : 0 ≤ P t i s :=
    chain_pos D law (fun i x => pb.le.trans (lo i x)) μ nn t i s
  let R (t : ℕ) (i : H) (s : F) := P (h+1+t) i s
  let d (t : ℕ) := restrict (D (h+1+t))
  have init (i : H) (s : F) : w * ν s ≤ R 0 i s := by
    unfold ν
    rw [← mul_assoc,mul_inv_cancel₀ pw.ne',one_mul]
    exact dom i s
  have flow (t : ℕ) (i : H) (z : F) :
      ∑ s, R t i s * kernel (d t) law i s z ≤ R (t+1) i z := by
    let g (s : S) := P (h+1+t) i s * kernel (D (h+1+t)).toDemand law i s z
    have ng : ∀ s, 0 ≤ g s := fun s => mul_nonneg (np ..)
      (sum_nonneg fun x _ => mul_nonneg (pb.le.trans (lo i x)) ((D _).nn ..))
    exact full_part (h+1) c g ng
  have result := lower_from_component (c:=fun s : Full (h+1) c => c s.val)
    h a b ab pb ub law core pages lawNorm head inj (fun s => s.property) room
    many allHeads storage d ν nv nv1 R w pw.le init flow N
  have cost (t : ℕ) (s : S) :
      0 ≤ ∑ i, P t i s * ((h:ℝ)*a + b - ∑ x ∈ c s, law i x) :=
    sum_nonneg fun i _ => mul_nonneg (np ..) (slack h a b ab pb law core pages head cap s i)
  apply le_trans result
  rw [sum_range_add _ (h+1) (N+1)]
  refine le_trans ?_ (le_add_of_nonneg_left (sum_nonneg fun t _ =>
    sum_nonneg fun s _ => cost t s))
  apply sum_le_sum
  intro t _
  exact full_part (h+1) c _ (cost (h+1+t))
end
end Lru.Barrier

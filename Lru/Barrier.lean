module

public import Lru.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Data.Fintype.Prod

@[expose] public section

/-! A time-inhomogeneous finite-state learning lower bound. No stationarity,
irreducibility, convergence of laws or deterministic decisions are assumed.
H indexes the hidden laws, S the full configurations. -/
namespace Lru.Barrier
noncomputable section
open Finset
variable {H S : Type} [Fintype H] [Fintype S] [Nonempty H] [Nonempty S]
variable {P Q : H → S → ℝ} {K : H → S → S → ℝ} {δ lam : ℝ} {d : ℕ}

def loss (P : H → S → ℝ) (s : S) (h : H) := (∑ i, P i s) - P h s

def winning (P : H → S → ℝ) (s : S) : H :=
  (univ.exists_max_image (fun h => P h s) univ_nonempty).choose

omit [Fintype S] [Nonempty S] in
theorem best (P : H → S → ℝ) (s : S) (h : H) : P h s ≤ P (winning P s) s :=
  (univ.exists_max_image (fun i => P i s) univ_nonempty).choose_spec.2 h (mem_univ h)

def err (P : H → S → ℝ) := ∑ s, loss P s (winning P s)

structure Step (P Q : H → S → ℝ) (K : H → S → S → ℝ) (lam : ℝ) : Prop where
  pos (h s) : 0 ≤ P h s
  nn (h s z) : 0 ≤ K h s z
  row (h s) : ∑ z, K h s z = 1
  flow (h z) : Q h z = ∑ s, P h s * K h s z
  common (i j s z) : lam * K i s z ≤ K j s z

omit [Fintype S] [Nonempty H] [Nonempty S] in
theorem loss_nonneg (pos : ∀ h s, 0 ≤ P h s) (s : S) (j : H) : 0 ≤ loss P s j :=
  sub_nonneg.mpr (single_le_sum (f:=fun h => P h s) (fun i _ => pos i s) (mem_univ j))

def edge (P : H → S → ℝ) (K : H → S → S → ℝ) (s z : S) (h : H) :=
  (∑ i, P i s * K i s z) - P h s * K h s z

omit [Nonempty S] in
theorem split_error (st : Step P Q K lam) :
    err Q = ∑ s, ∑ z, edge P K s z (winning Q z) := by
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  unfold loss edge
  rw [sum_sub_distrib,sum_comm,st.flow]
  simp only [st.flow]

omit [Nonempty S] in
theorem decay (st : Step P Q K lam) (pl : 0 ≤ lam) :
    lam * err P ≤ err Q := by
  classical
  let r : H := Classical.arbitrary H
  rw [split_error st, err, mul_sum]
  apply sum_le_sum
  intro s _
  calc
    _ = ∑ z, lam * K r s z * loss P s (winning P s) := by
      rw [← sum_mul, ← mul_sum, st.row, mul_one]
    _ ≤ ∑ z, edge P K s z (winning Q z) := by
      apply sum_le_sum
      intro z _
      let j := winning Q z
      have hl : loss P s (winning P s) ≤ loss P s j :=
        sub_le_sub_left (best _ _ _) _
      apply le_trans (mul_le_mul_of_nonneg_left hl (mul_nonneg pl (st.nn r s z)))
      change _ ≤ edge P K s z j
      unfold loss edge
      rw [← sum_erase_eq_sub (f:=fun i => P i s) (mem_univ j),
          ← sum_erase_eq_sub (f:=fun i => P i s * K i s z) (mem_univ j),mul_sum]
      apply sum_le_sum
      intro i _
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (st.common r i s z) (st.pos i s)

open scoped Classical

/-- Every collection of fewer than d states misses mass at least δ
under every law. For paging this holds with δ=b regardless of the
number of configurations or how finely the controller randomizes. -/
def Spread (P : H → S → ℝ) (d : ℕ) (δ : ℝ) :=
  ∀ i (G : Finset S), G.card < d → δ ≤ ∑ s ∈ Gᶜ, P i s

omit [Nonempty S] [Fintype S] in
theorem local_loss (pos : ∀ i s, 0 ≤ P i s) (s : S) (j : H) (ne : j ≠ winning P s) :
    P j s ≤ loss P s (winning P s) := by
  unfold loss
  rw [← sum_erase_eq_sub (f:=fun i => P i s) (mem_univ (winning P s))]
  exact single_le_sum (f:=fun i => P i s) (fun i _ => pos i s)
    (mem_erase.mpr ⟨ne,mem_univ _⟩)

omit [Nonempty S] in
/-- Low error forces exactly d states decoded to each hypothesis.
Removing one of them controls its winning mass plus errors elsewhere. -/
theorem saturated (pos : ∀ i s, 0 ≤ P i s) (capacity : Fintype.card S ≤ Fintype.card H * d)
    (spread : Spread P d δ) (low : err P < δ) (s : S) :
    δ ≤ P (winning P s) s + (err P - loss P s (winning P s)) := by
  let A (i : H) := univ.filter (fun z => winning P z = i)
  let L (z : S) := loss P z (winning P z)
  have off (i : H) (z : S) (hz : z ∉ A i) : P i z ≤ L z :=
    local_loss pos z i (fun e => hz (mem_filter.mpr ⟨mem_univ z,e.symm⟩))
  have large (i : H) : d ≤ (A i).card := by
    by_contra! lt
    apply (not_le.mpr low)
    apply le_trans (spread i (A i) lt)
    apply le_trans (sum_le_sum (fun z hz => off i z (mem_compl.mp hz)))
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun z _ _ => loss_nonneg pos z _)
  have total : ∑ i, (A i).card = Fintype.card S := by
    simpa [A] using sum_fiberwise univ (winning P) (fun _ => (1:ℕ))
  have eq (i : H) : (A i).card = d := by
    apply le_antisymm _ (large i)
    by_contra! gt
    have h := sum_lt_sum (s:=univ) (f:=fun _ => d) (g:=fun j => (A j).card)
      (fun j _ => large j) ⟨i,mem_univ _,gt⟩
    rw [total,sum_const,card_univ,smul_eq_mul] at h
    omega
  let i := winning P s
  have mem : s ∈ A i := mem_filter.mpr ⟨mem_univ s,rfl⟩
  have lt : ((A i).erase s).card < d := by
    rw [card_erase_of_mem mem,← eq i]
    exact Nat.sub_lt (card_pos.mpr ⟨s,mem⟩) (by decide)
  apply le_trans (spread i _ lt)
  have ins : ((A i).erase s)ᶜ = insert s (A i)ᶜ := by
    ext z
    simp
  rw [ins,sum_insert (by simpa using mem)]
  apply add_le_add le_rfl
  rw [err,← sum_erase_eq_sub (f:=L) (mem_univ s)]
  apply le_trans (sum_le_sum (fun z hz => off i z (mem_compl.mp hz)))
  apply sum_le_sum_of_subset_of_nonneg _ (fun z _ _ => loss_nonneg pos z _)
  intro z hz
  exact mem_erase.mpr ⟨fun e => mem_compl.mp hz (e.symm ▸ mem),mem_univ _⟩

omit [Nonempty S] in
theorem no_gain (st : Step P Q K lam) (pl : 0 < lam) (ul : lam ≤ 1)
    (pd : 0 < δ) (capacity : Fintype.card S ≤ Fintype.card H * d)
    (spread : Spread P d δ) (low : err P < lam * δ) : err P ≤ err Q := by
  rw [split_error st]
  apply sum_le_sum
  intro s _
  let h := winning P s
  have own : δ ≤ P h s + (err P - loss P s h) := saturated st.pos capacity spread
    (lt_of_lt_of_le low (mul_le_of_le_one_left pd.le ul)) s
  calc
    loss P s h = ∑ z, edge P K s z h := by
      unfold edge loss
      rw [sum_sub_distrib,sum_comm,← mul_sum,st.row,mul_one]
      simp only [← mul_sum,st.row,mul_one]
    _ ≤ _ := by
      apply sum_le_sum
      intro z _
      let j := winning Q z
      apply sub_le_sub_left
      change P j s * K j s z ≤ P h s * K h s z
      by_cases e : j = h
      · exact le_of_eq (by rw [e])
      have a : P j s ≤ lam * P h s :=
        by
          have o : 0 ≤ err P - loss P s h := sub_nonneg.mpr
            (single_le_sum (f:=fun z => loss P z (winning P z))
              (fun z _ => loss_nonneg st.pos z _) (mem_univ s))
          have u : P j s ≤ loss P s h := local_loss st.pos s j e
          linarith [mul_le_mul_of_nonneg_left own pl.le, mul_le_of_le_one_left o ul]
      calc
        _ ≤ (lam * P h s) * K j s z := mul_le_mul_of_nonneg_right a (st.nn _ _ _)
        _ = P h s * (lam * K j s z) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (st.common _ _ _ _) (st.pos _ _)

omit [Nonempty S] in
theorem barrier {p : ℕ → H → S → ℝ} {kern : ℕ → H → S → S → ℝ}
    (step : ∀ t, Step (p t) (p (t+1)) (kern t) lam)
    (pl : 0 < lam) (ul : lam ≤ 1) (pd : 0 < δ)
    (capacity : Fintype.card S ≤ Fintype.card H * d)
    (spread : ∀ t, Spread (p (t+1)) d δ) (init : lam * δ ≤ err (p 0)) (t : ℕ) :
    lam^2 * δ ≤ err (p t) := by
  induction t with
  | zero =>
    rw [sq,mul_assoc]
    exact (mul_le_of_le_one_left (mul_nonneg pl.le pd.le) ul).trans init
  | succ t ih =>
    by_cases low : err (p t) < lam * δ
    · cases t with
      | zero => exact False.elim ((not_le.mpr low) init)
      | succ i => exact ih.trans (no_gain (step _) pl ul pd capacity (spread i) low)
    rw [sq,mul_assoc]
    exact (mul_le_mul_of_nonneg_left (le_of_not_gt low) pl.le).trans (decay (step t) pl.le)
end
end Lru.Barrier


module

public import Lru.Paging

@[expose] public section

namespace Lru.Barrier
noncomputable section
open Finset
variable {H S X : Type} [Fintype H] [Fintype S] [Fintype X]
variable [Nonempty H] [Nonempty S] [DecidableEq X]
variable {c : S → Finset X} {law : H → X → ℝ} {P Q : H → S → ℝ}
variable {m : ℕ} {a b : ℝ}

def bad (core : H → Finset X) (c : S → Finset X) (i : H) (s : S) : ℝ :=
  if core i ⊆ c s then 0 else 1

def missing (core : H → Finset X) (c : S → Finset X) (P : H → S → ℝ) :=
  ∑ s, ∑ i, P i s * bad core c i s

omit [Fintype H] [Nonempty H] [Fintype X] [Fintype S] [Nonempty S] in
theorem bad_nn (core : H → Finset X) (i : H) (s : S) : 0 ≤ bad core c i s := by
  unfold bad; split <;> simp

omit [Fintype H] [Fintype X] [Fintype S] [Nonempty S] in
theorem unique_core (core : H → Finset X) (inj : Function.Injective core)
    (hcore : ∀ i, (core i).card + 1 = m) (size : ∀ s, (c s).card = m)
    (s z : S) (x : X) (out : x ∉ c s) (arr : x ∈ c z) :
    ∃ j, ∀ i, core i ⊆ c s → core i ⊆ c z → i = j := by
  have smaller : (c s ∩ c z).card < m := by
    rw [← size z]
    apply card_lt_card
    refine ⟨inter_subset_right, ?_⟩
    intro h
    exact out (mem_inter.mp (h arr)).1
  have ident (i) (h : core i ⊆ c s) (g : core i ⊆ c z) : core i = c s ∩ c z :=
    eq_of_subset_of_card_le (subset_inter h g) (by have := hcore i; omega)
  by_cases ex : ∃ i, core i = c s ∩ c z
  · obtain ⟨j,hj⟩ := ex
    exact ⟨j,fun i h g => inj ((ident i h g).trans hj.symm)⟩
  exact ⟨Classical.arbitrary H,fun i h g => (ex ⟨i,ident i h g⟩).elim⟩

omit [Nonempty S] [Fintype H] [Nonempty H] in
/-- A cache already missing a member of the core cannot repair this
defect unless that very page is requested. -/
theorem persist (D : Demand S X c) (core : H → Finset X)
    (hm : 0 < m) (lo : ∀ i x, b ≤ law i x) (pb : 0 < b)
    (i : H) (s : S) (lost : ¬core i ⊆ c s) :
    outside (Fintype.card X) m b ≤ ∑ z, kernel D law i s z * bad core c i z := by
  obtain ⟨y,hy,ny⟩ := not_subset.mp lost
  simp only [kernel,sum_mul]
  rw [sum_comm]
  calc
    _ ≤ ∑ _x ∈ univ.erase y, b := by
      rw [sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ _),card_univ]
      have h : Fintype.card X - m ≤ Fintype.card X - 1 := by omega
      unfold outside
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) pb.le
    _ ≤ ∑ x ∈ univ.erase y, ∑ z, law i x * D.T s x z * bad core c i z := by
      apply sum_le_sum
      intro x hx
      apply le_trans (lo i x)
      calc
        _ = ∑ z, law i x * D.T s x z := by rw [← mul_sum,D.normalized,mul_one]
        _ ≤ _ := by
          apply sum_le_sum
          intro z _
          rcases (D.nn s x z).eq_or_lt with e|p
          · rw [← e,mul_zero,zero_mul]
          have ne : ¬core i ⊆ c z := by
            intro sub
            have eq := (mem_insert.mp (D.only s x z p (sub hy))).resolve_right ny
            exact (mem_erase.mp hx).1 eq.symm
          simp [bad,ne]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun x _ _ =>
      sum_nonneg fun z _ => mul_nonneg
        (mul_nonneg (pb.le.trans (lo ..)) (D.nn ..)) (bad_nn ..)

omit [Nonempty S] in
/-- Charge decoder errors to the next missing-core mass alone.
Sum over every possible outside label. -/
theorem decoder (D : Demand S X c) (core : H → Finset X) (inj : Function.Injective core)
    (hcore : ∀ i, (core i).card + 1 = m) (size : ∀ s, (c s).card = m)
    (hm : 0 < m) (lo : ∀ i x, b ≤ law i x) (pb : 0 < b)
    (st : Step P Q (kernel D law) (b/a)) :
    outside (Fintype.card X) m b * err P ≤ missing core c Q := by
  classical
  let K := kernel D law
  let U (s z : S) := ∑ x ∈ (c s)ᶜ, b * D.T s x z
  have un (s : S) : ∑ z, U s z = outside (Fintype.card X) m b := by
    unfold U; rw [sum_comm]
    simp only [← mul_sum,D.normalized,mul_one,sum_const,nsmul_eq_mul,card_compl,size,outside]
  have pos (s z : S) : 0 ≤ U s z :=
    sum_nonneg fun _ _ => mul_nonneg pb.le (D.nn ..)
  have sub (s z : S) (i : H) : U s z ≤ K i s z := by
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (c s)ᶜ)
      (fun x _ _ => mul_nonneg (pb.le.trans (lo i x)) (D.nn s x z)))
    exact sum_le_sum fun _ _ => mul_le_mul_of_nonneg_right (lo ..) (D.nn ..)
  have decomp : missing core c Q =
      ∑ s, ∑ z, ∑ i, P i s * K i s z * bad core c i z := by
    rw [sum_comm]
    apply sum_congr rfl
    intro z _
    rw [sum_comm]
    simp only [st.flow, sum_mul, K]
  unfold err
  rw [decomp,mul_sum]
  apply sum_le_sum
  intro s _
  let g (z : S) (i : H) := P i s *
    (if core i ⊆ c s then K i s z * bad core c i z else U s z)
  have gn (z : S) (i : H) : 0 ≤ g z i := by
    apply mul_nonneg (st.pos ..)
    split
    · exact mul_nonneg (st.nn ..) (bad_nn ..)
    exact pos ..
  apply le_trans (b:=∑ z, ∑ i, g z i)
  · rw [← un s,sum_mul]
    apply sum_le_sum
    intro z _
    rw [mul_comm]
    by_cases nz : ∃ x ∈ (c s)ᶜ, 0 < D.T s x z
    · obtain ⟨x,hx,h⟩ := nz
      obtain ⟨j,unique⟩ := unique_core core inj hcore size s z x (mem_compl.mp hx)
        (D.admission _ _ _ h)
      apply le_trans (mul_le_mul_of_nonneg_right (sub_le_sub_left (best P s j) (∑ i,P i s)) (pos s z))
      rw [← sum_erase_eq_sub (f:=fun i => P i s) (mem_univ j),sum_mul]
      apply le_trans _ (sum_le_sum_of_subset_of_nonneg (erase_subset j univ)
        (f:=g z) (fun i _ _ => gn z i))
      apply sum_le_sum
      intro i hi
      apply mul_le_mul_of_nonneg_left _ (st.pos ..)
      split
      next good =>
        have lost : ¬core i ⊆ c z := fun e => (mem_erase.mp hi).1 (unique i good e)
        simp only [bad,ite_eq_right lost,mul_one]
        exact sub ..
      exact le_rfl
    push Not at nz
    have z0 : U s z = 0 := sum_eq_zero fun x hx => by
      rw [le_antisymm (nz x hx) (D.nn ..),mul_zero]
    rw [z0,mul_zero]
    exact sum_nonneg fun i _ => gn z i
  rw [sum_comm,sum_comm (f:=fun z i => P i s * K i s z * bad core c i z)]
  apply sum_le_sum
  intro i _
  by_cases good : core i ⊆ c s
  · simp only [g,ite_eq_left good,mul_assoc,le_refl]
  simp only [g,ite_eq_right good,mul_assoc,← mul_sum,un]
  exact mul_le_mul_of_nonneg_left (persist D core hm lo pb i s good) (st.pos i s)

end
end Lru.Barrier

import Lru.Smooth
namespace Lru.Price
noncomputable section
open Finset Real Filter Topology
variable {I : Type} [DecidableEq I] [Fintype I]

def gate (u : Finset I) (k : ℕ) (s : Finset I) : ℝ := if k ≤ (s ∩ u).card then 1 else 0
def diff (f : Pay I) (i : I) (s : Finset I) := f (insert i s) - f s

variable (p : I → ℝ) (hp : ∀ i, 0 < p i) (u : Finset I) (k : ℕ) (f : Pay I)
omit [Fintype I] in
theorem gate_mono : Monotone (gate u k) := by
  intro a b h
  have := card_le_card (inter_subset_inter h (le_refl u))
  unfold gate
  split_ifs <;> norm_num
  omega

omit [Fintype I] in
theorem outside_gate (s : Finset I) {i : I} (hi : i ∉ u) :
    gate u k (insert i s) = gate u k s := by
  have e : insert i s ∩ u = s ∩ u := by
    ext j
    by_cases h : j = i <;> simp_all
  rw [gate,e,gate]

omit [Fintype I] in
theorem diff_spec (i : I) (s : Finset I) (hi : i ∈ u) :
    diff (gate u k) i s = if i ∉ s ∧ (s ∩ u).card+1 = k then 1 else 0 := by
  by_cases h : i ∈ s
  · simp [diff,h]
  have e : insert i s ∩ u = insert i (s ∩ u) := by ext z; by_cases hz : z = i <;> simp_all
  simp only [diff,gate,e,h,not_false_eq_true,true_and,card_insert_of_not_mem (show i ∉ s ∩ u by simp [h])]
  split_ifs <;> first | omega | norm_num

def D (p : I → ℝ) (u : Finset I) (k : ℕ) (t : ℝ) := E p t (gate u k)
def flow (p : I → ℝ) (u : Finset I) (k : ℕ) (t : ℝ) (i : I) :=
  E p t (diff (gate u k) i)

theorem Dderiv (t : ℝ) :
    HasDerivAt (D p u k) (∑ i, p i * flow p u k t i) t := by
  have e := derive p t (gate u k) univ ∅
  unfold gen at e
  rw [sumB] at e
  simp only [mulB] at e
  exact e

include hp in
theorem flow_pos {t : ℝ} (ht : 0 ≤ t) (i : I) : 0 ≤ flow p u k t i :=
  Enonneg p t _ hp ht fun _ => sub_nonneg.mpr (gate_mono u k (subset_insert _ _))

include hp in
theorem Dmono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : D p u k a ≤ D p u k b :=
  incB p _ _ _ hp (gate_mono u k) ha hab

include hp in
theorem D01 {t : ℝ} (ht : 0 ≤ t) : 0 ≤ D p u k t ∧ D p u k t ≤ 1 := by
  refine ⟨Enonneg p t _ hp ht (fun s => by unfold gate; split <;> norm_num),?_⟩
  exact (monoB p t (gate u k) (fun _ => 1) univ ∅ hp ht
    (fun _ => by unfold gate; split <;> norm_num)).trans (constB ..).le

theorem flow_eq (t : ℝ) (i : I) :
    flow p u k t i = y p t i * (B p t (univ.erase i) (gate u k) {i} -
      B p t (univ.erase i) (gate u k) ∅) := by
  unfold flow diff
  rw [single _ _ _ i,subB,subB,shift,shift]
  simp

include hp in
/-- Change one clock from half time to full time. The other clocks
can only increase the probability of crossing the boundary. -/
theorem half {t : ℝ} (ht : 0 ≤ t) (i : I) :
    (exp (p i*t/2)-1) * flow p u k t i ≤ D p u k t-D p u k (t/2) := by
  let z := univ.erase i
  have hp' : 0 ≤ t/2 := by linarith
  have le (s : Finset I) := incB p (gate u k) z s hp (gate_mono ..) hp' (show t/2 ≤ t by linarith)
  have h := y01 p hp hp' i
  have e : exp (p i*t/2) * y p t i = y p (t/2) i := by
    unfold y; rw [← exp_add]; congr 1; ring
  unfold D
  rw [single _ t _ i,single _ (t/2) _ i,flow_eq,← mul_assoc,sub_mul,e,one_mul]
  dsimp [z] at le
  linarith only [mul_le_mul_of_nonneg_left (le ∅) h.1.le,
    mul_le_mul_of_nonneg_left (le {i}) (sub_nonneg.mpr h.2)]

/- Excluding one coordinate in the transform ensures it is absent. -/
omit [Fintype I] in
theorem without (g : Pay I) (t : ℝ) {i : I} (hi : i ∉ u)
    (eq : ∀ s, i ∉ s → f s = g s) (s : Finset I) (hs : i ∉ s) :
    B p t u f s = B p t u g s := by
  induction u using Finset.induction_on generalizing s with
  | empty => simpa using eq s hs
  | @insert j a hj ih =>
    have h := not_or.mp (mt mem_insert.mpr hi)
    rw [splitB _ _ _ _ _ hj,splitB _ _ g _ _ hj,ih h.2 s hs,
      ih h.2 _ (by simp [h.1,hs])]

theorem mask (t : ℝ) (i : I) :
    E p t (fun s => if i ∈ s then 0 else f s) =
      y p t i * B p t (univ.erase i) f ∅ := by
  rw [single _ _ _ i,without _ _ _ f t (not_mem_erase i _) (fun s h => if_neg h) _ (by simp)]
  have e : B p t (univ.erase i) (fun s => if i ∈ s then 0 else f s) {i} = 0 := by
    rw [show ({i} : Finset I) = insert i ∅ from rfl,← shift]
    simp only [mem_insert_self,if_true,constB]
  rw [e,mul_zero,add_zero]

theorem independent (t : ℝ) (i : I) (ignore : ∀ s, f (insert i s) = f s) :
    E p t (fun s => if i ∈ s then f s else 0) = (1-y p t i)*E p t f := by
  rw [single _ _ _ i,single _ _ f i,without _ _ _ (fun _ => 0) t (not_mem_erase i _)
    (fun s h => if_neg h) _ (by simp),constB]
  simp only [show ({i} : Finset I) = insert i ∅ from rfl,← shift,mem_insert_self,if_true,ignore]
  ring

end
end Lru.Price

import Lru.Six
import Lru.Leading
import Lru.TwoThirds
namespace Lru.Price
noncomputable section
open Finset Real Filter Topology
variable {I : Type} [DecidableEq I] [Fintype I]


/-- All constants valid simultaneously for the entropy values in a given set. -/
def valid (E : Set ℝ) : Set ℝ := {C | ∀ (J : Type) [DecidableEq J] [Fintype J]
    (p : J → ℝ), (∀ i, 0 < p i) → ∑ i, p i = 1 → ∀ (k : ℕ) (hk : 0 < k) (n : ℕ),
    subsetEntropy p k ∈ E →
    avg p n (LRU k) ≤ C*(1+subsetEntropy p k)*avg p n (OPT hk)}

theorem unavoidable {E : Set ℝ} (zero : 0 ∈ E) {C : ℝ} (ok : C ∈ valid E) : 1 ≤ C := by
  have hk : 0 < 1 := Nat.one_pos
  have size : Fintype.card (Fin 2) = 1+1 := by simp
  have he : subsetEntropy (I:=Fin 2) (uniform 1) 1 = 0 := by simp [uniform_entropy size]
  have single (i : Fin 2) : OPT hk [i] = 1 := by
    apply le_antisymm
    · simpa using best hk (Run.fill (i:=i) Run.start (by simp) (by simp))
    · simpa [distinct] using compulsory hk [i]
  have paid (i : Fin 2) : LRU 1 [i] = 1 := by simp [LRU,distinct,again,gap]
  have a := ok (Fin 2) (uniform 1) (upos 1) (unorm size) 1 hk 1 (he.symm ▸ zero)
  simpa only [avg,paid,single,he,mul_one,add_zero,unorm size] using a

theorem sparse_optimal : IsLeast (valid (Set.Iic (1/2))) 1 := by
  constructor
  · intro J eq ft p hp hn k hk n h
    rw [one_mul]
    exact ordinary_sparse hp hn hk n h
  · exact fun _ h => unavoidable (by norm_num : (0:ℝ) ∈ Set.Iic (1/2)) h

/-- The old half-bit class is contained in the two-thirds-bit class. -/
theorem two_thirds_optimal : IsLeast (valid (Set.Iic (2/3))) 1 := by
  constructor
  · intro J eq ft p hp hn k hk n h
    rw [one_mul]
    exact ordinary_cases hp hn hk n (Or.inr h)
  · exact fun _ h => unavoidable (by norm_num : (0:ℝ) ∈ Set.Iic (2/3)) h

/-- Necessary conditions for any violation of the coefficient-one bound. -/
theorem counterexample_region {p : I → ℝ} (hp : ∀ i, 0 < p i) (hn : ∑ i, p i = 1)
    {k : ℕ} (hk : 0 < k) (n : ℕ)
    (violation : (1+subsetEntropy p k)*avg p n (OPT hk) < avg p n (LRU k)) :
    3 ≤ k ∧ k < Fintype.card I ∧ 2/3 < subsetEntropy p k ∧ 1+subsetEntropy p k < k := by
  have a : ¬(k ≤ 2 ∨ subsetEntropy p k ≤ 2/3) :=
    fun h => not_lt_of_ge (ordinary_cases hp hn hk n h) violation
  push_neg at a
  refine ⟨by omega,?_,a.2,?_⟩
  · by_contra! small
    rw [show LRU k = distinct (I:=I) from funext (fit small)] at violation
    exact not_lt_of_ge ((av_mono p n _ _ hp (compulsory hk)).trans
      (le_mul_of_one_le_left (off_nn hp hn hk n) (by linarith [a.2]))) violation
  by_contra! h
  exact not_lt_of_ge ((det_bound hp hk n).trans
    (mul_le_mul_of_nonneg_right h (off_nn hp hn hk n))) violation

theorem eight_valid : 8 ∈ valid Set.univ := by
  intro J eq ft p hp hn k hk n _
  exact ordinary_eight hp hn hk n

theorem six_valid : 6 ∈ valid Set.univ := by
  intro J eq ft p hp hn k hk n _
  exact ordinary_six hp hn hk n

/-- Combine the pathwise competitive bound and both entropy estimates. -/
theorem ordinary_best {p : I → ℝ} (hp : ∀ i, 0 < p i) (hn : ∑ i, p i = 1)
    {k : ℕ} (hk : 0 < k) (n : ℕ) :
    avg p n (LRU k) ≤
      min (k:ℝ) (min (6*(1+subsetEntropy p k)) (16+7/2*(subsetEntropy p k*log 2))) *
      avg p n (OPT hk) := by
  have nn := off_nn hp hn hk n
  rw [min_mul_of_nonneg _ _ nn,min_mul_of_nonneg _ _ nn]
  exact le_min (det_bound hp hk n) (le_min (ordinary_six hp hn hk n) (ordinary_leading hp hn hk n))

noncomputable def optimalConstant := sInf (valid Set.univ)

theorem constant_bounds : optimalConstant ∈ Set.Icc 1 6 := by
  have b : 1 ∈ lowerBounds (valid Set.univ) := fun _ => unavoidable (Set.mem_univ _)
  exact ⟨le_csInf ⟨6,six_valid⟩ b,csInf_le ⟨1,b⟩ six_valid⟩

theorem optimal_valid : IsLeast (valid Set.univ) optimalConstant := by
  have b : 1 ∈ lowerBounds (valid Set.univ) := fun _ => unavoidable (Set.mem_univ _)
  constructor
  · intro J eq ft p hp hn k hk n h
    have pos := off_nn hp hn hk n
    have en := entropy_nn p k
    apply le_of_forall_pos_le_add
    intro ε e
    have pc : 0 < (1+subsetEntropy p k)*avg p n (OPT hk)+1 := by positivity
    obtain ⟨c,hc,m⟩ := exists_lt_of_csInf_lt (show (valid Set.univ).Nonempty from ⟨6,six_valid⟩)
      (show optimalConstant < optimalConstant + ε/((1+subsetEntropy p k)*avg p n (OPT hk)+1)
        by exact lt_add_of_pos_right _ (div_pos e pc))
    have d := (lt_div_iff₀ pc).mp (sub_lt_iff_lt_add'.mpr m)
    have l : optimalConstant ≤ c := csInf_le ⟨1,b⟩ hc
    linarith only [d,l,hc J p hp hn k hk n h]
  · exact fun _ h => csInf_le ⟨1,b⟩ h
end
end Lru.Price

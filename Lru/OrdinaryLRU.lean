module

public import Lru.Constant

@[expose] public section

/-!
# Ordinary LRU under independent requests

Costs use the demand
cache, product law and subset entropy in bits.
The cost inequalities are meaningful even at horizon zero.
-/
namespace Lru.Price
noncomputable section
open Finset Real

variable {I : Type} [DecidableEq I] [Fintype I] {p : I → ℝ} {k : ℕ}

/-- A single finite-horizon estimate, its universal bound, and the class
where a coefficient of one suffices. Both policies start empty. -/
theorem ordinary_entropy (hp : ∀ i, 0 < p i) (hn : ∑ i, p i = 1)
    (hk : 0 < k) (N : ℕ) :
    avg p N (LRU k) ≤ entropyFactor p k * avg p N (OPT hk) ∧
    entropyFactor p k ≤ generalFactor k (subsetEntropy p k) ∧
    ((k ≤ 2 ∨ subsetEntropy p k ≤ 2/3) → entropyFactor p k ≤ 1 + subsetEntropy p k) := by
  have he := entropy_nn p k
  have ha : 0 ≤ subsetEntropy p k * log 2 := nats_nn p k
  have pos : (1:ℝ) ≤ k := by exact_mod_cast hk
  unfold entropyFactor
  split
  next easy =>
    refine ⟨?_, le_min pos (le_min (by linarith) (by linarith)), fun _ => by linarith⟩
    rw [one_mul]
    rcases easy with rfl | room
    · exact av_mono p N _ _ hp one_slot
    rw [show LRU k = distinct (I:=I) from funext (fit room)]
    exact av_mono p N _ _ hp (compulsory hk)
  next other =>
    split
    next two =>
      subst k
      have q : 2 - (Two.square p)^2 ≤ 2 := sub_le_self _ (sq_nonneg _)
      refine ⟨two_collision hp hn hk N, ?_, ?_⟩
      · apply le_min
        · simpa using q
        exact le_min (by linarith) (by linarith)
      intro _
      linarith only [Two.entropy_collision hp hn (le_refl 2)]
    next large =>
      have big : 3 ≤ k := by omega
      split
      next small =>
        have three : (3:ℝ) ≤ k := by exact_mod_cast big
        exact ⟨ordinary_cases hp hn hk N (Or.inr small),
          le_min (by linarith) (le_min (by linarith) (by linarith)), fun _ => le_rfl⟩
      next high =>
        refine ⟨ordinary_best hp hn hk N, le_rfl, ?_⟩
        rintro (small | small)
        · omega
        exact (high small).elim

/-- Sharp order on k+1 equally likely labels. No claim is made that the
constant 12 in this lower example, or 6 in the upper bound, is optimal. -/
theorem uniform_comparison (size : Fintype.card I = k+1)
    (two : 2 ≤ k) (N : ℕ) (long : (k+1)*k^2 ≤ N) :
    let p : I → ℝ := uniform k
    let O := avg p N (OPT (show 0 < k by omega))
    let L := avg p N (LRU k)
    subsetEntropy p k = log k / log 2 ∧
    (1 + subsetEntropy p k) * O ≤ 12 * L ∧
    L ≤ entropyFactor p k * O := by
  exact ⟨uniform_entropy size, ordinary_sharp size two N long,
    (ordinary_entropy (upos k) (unorm size) (by omega : 0 < k) N).1⟩

/-- Separate the exact restricted coefficient from the bounds on the
unrestricted optimum. -/
theorem entropy_coefficients :
    IsLeast restrictedCoefficients 1 ∧
    IsLeast (valid Set.univ) optimalConstant ∧ optimalConstant ∈ Set.Icc 1 6 := by
  refine ⟨⟨?_, ?_⟩, optimal_valid, constant_bounds⟩
  · intro J eq ft p hp hn k hk N cases
    rw [one_mul]
    exact ordinary_cases hp hn hk N cases
  · intro C ok
    apply two_thirds_optimal.2
    intro J eq ft p hp hn k hk N low
    exact ok J p hp hn k hk N (Or.inr low)

/-- Any counterexample must fail the two distribution tests on every split.
The stronger test applies when the entropy is at most one bit. -/
theorem necessary_conditions (hp : ∀ i, 0 < p i) (hn : ∑ i, p i = 1)
    (hk : 0 < k) (N : ℕ)
    (violation : (1+subsetEntropy p k)*avg p N (OPT hk) < avg p N (LRU k)) :
    let h := subsetEntropy p k
    3 ≤ k ∧ k < Fintype.card I ∧ 2/3 < h ∧ 1+h < k ∧
    ∀ S : Finset I, (Sᶜ).card+1 = k →
      h < (2+h)*(Split.mass p S * Split.factor p S) ∧
      (h ≤ 1 → h < (2+h)*(Split.mass p S * Split.weights p S)) := by
  obtain ⟨big, room, low, high⟩ := counterexample_region hp hn hk N violation
  refine ⟨big, room, low, high, ?_⟩
  intro S size
  have ne : S.Nonempty := by
    rw [card_compl] at size
    exact card_pos.mp (by omega)
  have pos : 0 < Split.mass p S := sum_pos (fun i _ => hp i) ne
  have a := entropy_nn p k
  exact ⟨lt_of_not_ge fun b => not_lt_of_ge (Split.compare S hp hn size hk pos N a b) violation,
    fun u => lt_of_not_ge fun b => not_lt_of_ge
      (Split.compare_tight S hp hn size hk pos N a u b) violation⟩

end
end Lru.Price

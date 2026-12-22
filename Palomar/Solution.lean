module

public import Lru

public section

namespace Paging
open Lru Lru.Rank Lru.Price Lru.Exchange Finset Real
variable {m k j n t x : ℕ} {p : Fin n → ℝ} {U : Cache → ℝ}

/-- A cut locates the Kth most recent request. -/
theorem stamp_cut (p u : Word) (hk : 0 < k) :
    p.length < stamp k x (p ++ u) ↔ k ≤ u.count x :=
  Lru.stamp_cut p u hk

/-- The chronological implementation satisfies the cut priority rule. -/
theorem realizes_rule (hm : 0 < m) (hk : 0 < k) :
    ∃ R : Rule m k, R.run = play m k :=
  ⟨lru hm hk, rfl⟩

/-- The predictor fills all available slots up to the number of seen labels. -/
theorem exact_size (m k : ℕ) (w : Word) :
    (top m k w).card = min m w.toFinset.card :=
  Lru.Exchange.exact_size m k w

/-- The pathwise charge includes the final set discrepancy. -/
theorem rank_comparison (hm : 0 < m) (hk : 0 < k) (w : Word) :
    misses m k w + (top m k w \ play m k w).card ≤ before m k w + afterRank m k w ∧
    afterRank m k w ≤ before m k w :=
  Lru.Rank.rank_comparison hm hk w

/-- One timestamp gives the ordinary reuse distance cost in expectation. -/
theorem ordinary_actual (p : Fin n → ℝ) (hm : 0 < m) (t : ℕ) :
    actual p m 1 t = avg p t (LRU m) :=
  Lru.Exchange.ordinary_actual p hm t

/-- Longer histories improve every increasing set reward in expectation. -/
theorem dominance (hp : ∀ i, 0 < p i) (hj : 0 < j) (le : j ≤ k)
    (m t : ℕ) (up : Increasing p U) :
    mean p t (fun w => U (top m j w)) ≤ mean p t (fun w => U (top m k w)) :=
  Lru.Exchange.dominance hp hj le m t up

/-- The conditional hit probability meets each threshold at least as often. -/
theorem hit_tail (hp : ∀ i, 0 < p i) (hj : 0 < j) (le : j ≤ k)
    (m t : ℕ) (r : ℝ) :
    mean p t (fun w => if r ≤ score p (top m j w) then 1 else 0) ≤
    mean p t (fun w => if r ≤ score p (top m k w) then 1 else 0) :=
  Lru.Exchange.hit_tail hp hj le m t r

/-- The fill correction uses zero for the quotient at zero full duration. -/
theorem quadratic (hm : 0 < m) (hj : 0 < j) (le : j ≤ k) (hp : ∀ i, 0 < p i)
    (hn : ∑ i, p i = 1) (t : ℕ) :
    actual p m k t + mean p t (reserve p m k) + cold p m t +
      (predicted p m j t - cold p m t)^2 / duration p m t ≤ 2 * predicted p m j t :=
  Lru.Exchange.quadratic hm hj le hp hn t

/-- Expected hit fractions satisfy the square comparison. -/
theorem hit_chain (hp : ∀ i, 0 < p i) (hn : ∑ i, p i = 1)
    (hm : 0 < m) (hj : 0 < j) (le : j ≤ k) (ht : 0 < t) :
    hits p m k t ≥ forecast p m k t ^ 2 ∧
    forecast p m k t ^ 2 ≥ forecast p m j t ^ 2 ∧
    forecast p m j t ^ 2 ≥ hits p m 1 t ^ 2 :=
  Lru.Exchange.hit_chain hp hn hm hj le ht

/-- The square comparison in expected misses retains a quadratic saving. -/
theorem ordinary_quadratic (hp : ∀ i, 0 < p i) (hn : ∑ i, p i = 1)
    (hm : 0 < m) (hk : 0 < k) (ht : 0 < t) :
    let L := avg p t (LRU m)
    actual p m k t ≤ 2 * L - L^2 / t :=
  Lru.Exchange.ordinary_quadratic hp hn hm hk ht

/-- A single one-slot law and horizon witness sharpness for every K at least two. -/
theorem sharp_example {r c : ℝ} (hr : 0 ≤ r) (lt : r < 1) (hc : r^2 < c) :
    ∃ (n : ℕ) (p : Fin n → ℝ) (t : ℕ), (∀ i, 0 < p i) ∧ (∑ i, p i = 1) ∧ 0 < t ∧
      ∀ k : ℕ, 2 ≤ k → r < forecast p 1 k t ∧ hits p 1 k t < c :=
  Lru.Exchange.sharp_example hr lt hc

/-- The greatest universal guarantee at prediction level r is r squared. -/
theorem exact_frontier (hk : 2 ≤ k) {r : ℝ} (hr : 0 ≤ r) (lt : r < 1) :
    IsGreatest (guarantees k r) (r^2) :=
  Lru.Exchange.exact_frontier hk hr lt

/-- The ordinary LRU factor transfers with a credit for the initial fill. -/
theorem full_history_entropy (hp : ∀ i, 0 < p i) (hn : ∑ i, p i = 1)
    (hm : 0 < m) (hk : 0 < k) (t : ℕ) :
    let L := avg p t (LRU m)
    let O := avg p t (OPT hm)
    let h := subsetEntropy p m
    actual p m k t ≤ 2 * L ∧
    actual p m k t + cold p m t ≤ 2 * entropyFactor p m * O ∧
    2 * L ≤ 12 * (1+h) * O ∧
    ((m ≤ 2 ∨ h ≤ 2/3) → actual p m k t + cold p m t ≤ 2 * (1+h) * O) :=
  Lru.Exchange.full_history_entropy hp hn hm hk t

/-- Uniform requests on one more page than fits attain logarithmic order. -/
theorem full_history_lower (two : 2 ≤ m) (hk : 0 < k) (t : ℕ) (long : (m+1)*m^2 ≤ t) :
    let p : Fin (m+1) → ℝ := uniform m
    let O := avg p t (OPT (show 0 < m from lt_of_lt_of_le (by decide : 0 < 2) two))
    let L := avg p t (LRU m)
    subsetEntropy p m = Real.log m / Real.log 2 ∧
      L = actual p m k t ∧ (1 + subsetEntropy p m) * O ≤ 12 * actual p m k t :=
  Lru.Exchange.full_history_lower two hk t long

section
variable {I : Type} [DecidableEq I] [Fintype I] {p : I → ℝ}

/-- The piecewise entropy factor bounds ordinary LRU from empty. -/
theorem ordinary_entropy (hp : ∀ i, 0 < p i) (hn : ∑ i, p i = 1)
    (hk : 0 < k) (N : ℕ) :
    avg p N (LRU k) ≤ entropyFactor p k * avg p N (OPT hk) ∧
    entropyFactor p k ≤ generalFactor k (subsetEntropy p k) ∧
    ((k ≤ 2 ∨ subsetEntropy p k ≤ 2/3) → entropyFactor p k ≤ 1 + subsetEntropy p k) :=
  Lru.Price.ordinary_entropy hp hn hk N

/-- A most popular head of size equal to capacity gives the band width bound. -/
theorem ordinary_chain (hp : ∀ i, 0 < p i) (hn : ∑ i, p i = 1) (H : Finset I) (hk : 0 < H.card)
    (order : ∀ i ∈ H, ∀ j ∉ H, p j ≤ p i) (n : ℕ) :
    avg p n (LRU H.card) ≤ 2233*(1+log (width p H))*avg p n (OPT hk) ∧
    2233*(1+log (width p H))*avg p n (OPT hk) ≤
      4466*(1+subsetEntropy p H.card)*avg p n (OPT hk) :=
  Lru.Price.ordinary_chain hp hn H hk order n

/-- The restricted coefficient is one. The unrestricted minimum lies in [1,6]. -/
theorem entropy_coefficients :
    IsLeast restrictedCoefficients 1 ∧
    IsLeast (valid Set.univ) optimalConstant ∧ optimalConstant ∈ Set.Icc 1 6 :=
  Lru.Price.entropy_coefficients

end

open Lru.Witness

/-- Exactly the stated capacities and history lengths permit reconstruction on all words. -/
theorem reconstruction_iff (R : Rule m k) (hm : 0 < m) (hk : 0 < k) :
    Recoverable R ↔ k = 1 ∨ m ≤ 2 :=
  Lru.reconstruction_iff R hm hk

/-- On the example catalogue pin satisfies demand admission and capacity. -/
theorem pin_legal (w : Word) (a : ℕ) (leg : Legal (w ++ [a])) :
    a ∈ pin (w ++ [a]) ∧ pin (w ++ [a]) ⊆ insert a (pin w) ∧
    (a ∈ pin w → pin (w ++ [a]) = pin w) ∧
    (pin (w ++ [a])).card = min 2 (w ++ [a]).toFinset.card :=
  Lru.Witness.pin_legal w a leg

/-- The observation determines the displayed pair of possible histories. -/
theorem fiber (w : Word) : Legal w ∧ observe 2 w = obs ↔ w = left ∨ w = right :=
  Lru.Witness.fiber w

/-- The likelihood denominator is positive and the posterior weights are explicit. -/
theorem posterior :
    0 < denominator ∧
    5 * numerator 0 = 2 * denominator ∧
    25 * numerator 1 = 8 * denominator ∧
    25 * numerator 2 = 7 * denominator ∧
    numerator 2 < numerator 1 :=
  Lru.Witness.posterior

/-- At the specified observation the conditional miss costs are 8/25 and 7/25. -/
theorem strict_counterexample (R : Rule 2 2) :
    Recoverable R ∧ (∀ u v, observe 2 u = observe 2 v → pin u = pin v) ∧
    (∃ w, Legal w ∧ observe 2 w = obs) ∧
    ∀ w, Legal w ∧ observe 2 w = obs →
      missWeight (fun i => (numerator i : ℝ)/denominator) (R.run w) = 8/25 ∧
      missWeight (fun i => (numerator i : ℝ)/denominator) (pin w) = 7/25 :=
  Lru.Witness.strict_counterexample R

/-- The gap construction enumerates the compatible histories. -/
theorem amplified_fiber (n : ℕ) (w : Word) :
    Legal w ∧ observe 2 w = some 2 :: tailObs n ↔ w ∈ (gaps n).map (2::·) :=
  Lru.Witness.amplified_fiber n w

/-- The ratio of unnormalized conditional costs is unbounded. -/
theorem arbitrary_factor (R : Rule 2 2) (M : ℝ) (h : 0 < M) :
    ∃ (r : ℝ) (s : ℕ), 1 < r ∧
    (∃ w, Legal w ∧ observe 2 w = some 2 :: tailObs s) ∧
    ∀ w, Legal w ∧ observe 2 w = some 2 :: tailObs s → ∀ p,
      0 < missWeight (joint r s) (pin (p ++ w)) ∧
      M * missWeight (joint r s) (pin (p ++ w)) <
        missWeight (joint r s) (R.run (p ++ w)) :=
  Lru.Witness.arbitrary_factor R M h

section
open Lru.Barrier
variable {H S X : Type} [Fintype H] [Fintype S] [Fintype X] [DecidableEq X]
variable {c : S → Finset X}

/-- The finite lower bound sums excess cost over all hot sets from empty. -/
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
        excess h a b law c (chain (fun j => (D j).toDemand) law μ t) :=
  Lru.Barrier.empty_lower h a b ab pb ub law core pages lawNorm head inj cap room many allHeads storage D μ nn norm start N

end
end Paging

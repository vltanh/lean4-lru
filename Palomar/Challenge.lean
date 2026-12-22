module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Prod.Lex.Basic

/-!
# Learning and prediction in demand paging

A predictor can choose the highest ranked seen pages afresh. The cache has
to admit each request and may load only that page. Both start empty.
Theorem 1.1 gives a lower bound on the expected cache hit fraction
equal to the square of the expected prediction hit fraction.
Sharpness ranges over capacities and horizons.
Theorem 1.4 compares ordinary LRU with the best legal run on each input.

The observation experiment uses a uniform prior over assignments of weights.
The memory bound sums excess costs over hot sets for a common randomized
controller. Each comparison below specifies which information is available.
-/

@[expose] public section
namespace Lru
open Finset

/-! ## Chronological words and the ranking rule

A positive stamp is the position of the Kth most recent request, counting
from one. Incomplete records rank first by count and then by first position.
The minimum key selects the victim. The record survives eviction. -/

abbrev Word := List ℕ
abbrev Cache := Finset ℕ
/-- The erase-in-place observation, with the most recent request at the right. -/
def observe (k : ℕ) : Word → List (Option ℕ)
  | [] => []
  | x :: xs => (if k ≤ xs.count x then none else some x) :: observe k xs
/-- Exactly the part of the demand rule used below. Priority says that
if an evicted page has K references since a cut, then so do all the other
residents. This applies to every way of breaking infinite-age ties. -/
structure Rule (m k : ℕ) where
  run : Word → Cache
  empty : run [] = ∅
  bound (w) : (run w).card ≤ m
  admission (w x) : x ∈ run (w ++ [x])
  hit (w x) : x ∈ run w → run (w ++ [x]) = run w
  only (w x) : run (w ++ [x]) ⊆ insert x (run w)
  full (w x y) : y ∈ run w → y ∉ run (w ++ [x]) → (run w).card = m
  priority (p u : Word) (x y z : ℕ) :
    y ∈ run (p ++ u) → y ∉ run ((p ++ u) ++ [x]) →
    z ∈ run (p ++ u) → k ≤ u.count y → k ≤ u.count z
variable {m k : ℕ}
def Recoverable (R : Rule m k) : Prop :=
  ∀ u v, observe k u = observe k v → R.run u = R.run v

def stamp (k x : ℕ) : Word → ℕ
  | [] => 0
  | a :: u => stamp k x u + if k ≤ (a :: u).count x then 1 else 0
/-- Primary key is the Kth timestamp, or zero when absent. Secondary
keys implement fewest requests and then the earliest first occurrence.
The last component carries the victim label. -/
abbrev Key := ℕ ×ₗ (ℕ ×ₗ (ℕ ×ₗ ℕ))
def key (k : ℕ) (w : Word) (x : ℕ) : Key :=
  toLex (stamp k x w, toLex (min k (w.count x), toLex (w.idxOf x, x)))
def label (e : Key) := (ofLex (ofLex (ofLex e).2).2).2
def victim (k : ℕ) (w : Word) (c : Cache) (h : c.Nonempty) : ℕ :=
  label ((c.image (key k w)).min' (h.image _))
def step (m k : ℕ) (w : Word) (c : Cache) (x : ℕ) : Cache :=
  if x ∈ c then c
  else if h : c.card = m ∧ c.Nonempty then
    insert x (c.erase (victim k w c h.2))
  else insert x c
def play (m k : ℕ) (w : Word) : Cache :=
  List.reverseRecOn (motive := fun _ => Cache) w ∅ (fun v y s => step m k v s y)

namespace Rank
def ahead (k : ℕ) (w : Word) (y : ℕ) : Cache :=
  w.toFinset.filter fun z => key k w y < key k w z
def top (m k : ℕ) (w : Word) : Cache :=
  w.toFinset.filter fun y => (ahead k w y).card < m
def cost (c : Cache) (x : ℕ) : ℕ := if x ∈ c then 0 else 1
/-- The two predictors are evaluated immediately before and after the request. -/
def total (g : Word → ℕ → ℕ) (w : Word) : ℕ :=
  List.reverseRecOn (motive := fun _ => ℕ) w 0 fun u z n => n + g u z
def misses (m k : ℕ) := total fun w x => cost (play m k w) x
def before (m k : ℕ) := total fun w x => cost (top m k w) x
def afterRank (m k : ℕ) := total fun w x => cost (top m k (w ++ [x])) x
end Rank

/-! ## Expected cost and the offline comparator

Here lists put the most recent request first. The reuse distance test
charges a repeat when at least k distinct other pages have intervened.
A run can choose a victim with knowledge of the whole word. -/

noncomputable section
namespace Price
open Real
variable {I : Type} [DecidableEq I] [Fintype I]
/-- Words are newest first. Averaging with replacement, one i.i.d. request at a time. -/
def avg (p : I → ℝ) : ℕ → (List I → ℝ) → ℝ
  | 0,f => f []
  | n+1,f => ∑ i, p i * avg p n (fun w => f (i::w))
def gate (u : Finset I) (k : ℕ) (s : Finset I) : ℝ := if k ≤ (s ∩ u).card then 1 else 0
/-- A repeat miss means at least k different other labels between
this occurrence and its previous one. The accumulator holds those labels. -/
def gap (k : ℕ) (i : I) (s : Finset I) : List I → ℝ
  | [] => 0
  | x::w => if x=i then (if i ∈ s then 0 else gate univ k s) else gap k i (insert x s) w
def again (k : ℕ) : List I → ℝ
  | [] => 0
  | x::w => gap k x ∅ w + again k w
def distinct (w : List I) := (w.toFinset.card : ℝ)
def LRU (k : ℕ) (w : List I) := distinct w + again k w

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
    rw [card_erase_of_mem hj, Nat.sub_add_cancel this, h]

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

/-! ## Entropy in bits and the width of a popularity band -/

/-- Normalized Shannon entropy of the probabilities restricted to a
subset, measured in bits. The empty subset contributes zero. -/
def bits (p : I → ℝ) (v : Finset I) :=
  let q := fun i => p i / ∑ j ∈ v, p j
  (∑ i ∈ v, q i * (-log (q i))) / log 2
def choices (I : Type) [Fintype I] (k : ℕ) : Finset (Finset I) :=
  univ.powerset.filter (fun s => s.card ≤ k)
theorem allowed (I : Type) [Fintype I] (k : ℕ) : (choices I k).Nonempty :=
  ⟨∅,by simp [choices]⟩
def subsetEntropy (p : I → ℝ) (k : ℕ) :=
  (choices I k).sup' (allowed I k) (bits p)
def uniform (k : ℕ) (_i : I) : ℝ := 1/((k:ℝ)+1)
namespace Two
def square (p : I → ℝ) := ∑ i, p i ^ 2
end Two
/-- The general upper bound, with entropy in bits. -/
def generalFactor (k : ℕ) (h : ℝ) : ℝ :=
  min (k : ℝ) (min (6*(1+h)) (16+7/2*(h*log 2)))
/-- The factor Φ in the main theorem. Read the cases in order. -/
def entropyFactor (p : I → ℝ) (k : ℕ) : ℝ :=
  if k = 1 ∨ Fintype.card I ≤ k then 1
  else if k = 2 then 2 - (Two.square p)^2
  else if subsetEntropy p k ≤ 2/3 then 1 + subsetEntropy p k
  else generalFactor k (subsetEntropy p k)
/-- Constants valid on the union of the small-capacity and low-entropy cases. -/
def restrictedCoefficients : Set ℝ := {C | ∀ (J : Type) [DecidableEq J] [Fintype J]
    (p : J → ℝ), (∀ i, 0 < p i) → ∑ i, p i = 1 → ∀ (k : ℕ) (hk : 0 < k) (N : ℕ),
    (k ≤ 2 ∨ subsetEntropy p k ≤ 2/3) →
    avg p N (LRU k) ≤ C*(1+subsetEntropy p k)*avg p N (OPT hk)}
/-- All constants valid simultaneously for the entropy values in a given set. -/
def valid (E : Set ℝ) : Set ℝ := {C | ∀ (J : Type) [DecidableEq J] [Fintype J]
    (p : J → ℝ), (∀ i, 0 < p i) → ∑ i, p i = 1 → ∀ (k : ℕ) (hk : 0 < k) (n : ℕ),
    subsetEntropy p k ∈ E →
    avg p n (LRU k) ≤ C*(1+subsetEntropy p k)*avg p n (OPT hk)}
noncomputable def optimalConstant := sInf (valid Set.univ)
/- Maximize over subsets fitting in a half-open interval [a,2a).
This is the same as maximizing the number of labels in the interval. -/
open scoped Classical in
def groups (p : I → ℝ) (H : Finset I) :=
  H.powerset.filter (fun s => ∃ a : ℝ, 0 < a ∧ ∀ i ∈ s, a ≤ p i ∧ p i < 2*a)
omit [DecidableEq I] [Fintype I] in
theorem groups_ne (p : I → ℝ) (H : Finset I) : (groups p H).Nonempty := by
  classical
  exact ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),1,one_pos,by simp⟩⟩
def width (p : I → ℝ) (H : Finset I) : ℝ :=
  (groups p H).sup' (groups_ne p H) (fun s => (s.card : ℝ))
end Price

/-! ## Prediction, misses, occupancy and hit fractions

The map chron restores chronological order. Scores use extend only on
labels from the finite catalogue. The terminal reserve is the predictor's
probability mass when its set differs from the resident set. -/

namespace Exchange
open Rank Price
variable {n : ℕ}
def extend (p : Fin n → ℝ) (x : ℕ) : ℝ := if h : x < n then p ⟨x,h⟩ else 1
def chron (w : List (Fin n)) : Word := (w.map Fin.val).reverse
def mean (p : Fin n → ℝ) (t : ℕ) (f : Word → ℝ) := avg p t fun w => f (chron w)
/-- Replacing a page by one at least as probable cannot lower this utility. -/
def Increasing (p : Fin n → ℝ) (U : Cache → ℝ) : Prop :=
  ∀ (s : Cache) (a b : ℕ), s ⊆ range n → a < n → a ∉ s → b ∈ s → extend p b ≤ extend p a →
    U s ≤ U (insert a (s.erase b))
def score (p : Fin n → ℝ) (c : Cache) := ∑ i ∈ c, extend p i
def reserve (p : Fin n → ℝ) (m k : ℕ) (w : Word) : ℝ :=
  if top m k w ⊆ play m k w then 0 else score p (top m k w)
def actual (p : Fin n → ℝ) (m k t : ℕ) := mean p t fun w => (misses m k w : ℝ)
def predicted (p : Fin n → ℝ) (m k t : ℕ) := mean p t fun w => (before m k w : ℝ)
def slots (m : ℕ) (w : Word) := min m w.toFinset.card
def full (m : ℕ) (w : Word) : ℝ := if m ≤ w.toFinset.card then 1 else 0
def cold (p : Fin n → ℝ) (m t : ℕ) := mean p t fun w => (slots m w : ℝ)
def duration (p : Fin n → ℝ) (m t : ℕ) := ∑ i ∈ range t, mean p i (full m)
def hits (p : Fin n → ℝ) (m k t : ℕ) := 1 - actual p m k t / t
def forecast (p : Fin n → ℝ) (m k t : ℕ) := 1 - predicted p m k t / t
def guarantees (k : ℕ) (r : ℝ) : Set ℝ :=
  {c | ∀ (n : ℕ) (p : Fin n → ℝ) (m t : ℕ), (∀ i, 0 < p i) → (∑ i, p i = 1) →
    0 < m → 0 < t → r ≤ forecast p m k t → c ≤ hits p m k t}
end Exchange

/-! ## Erased positions and conditional likelihoods

The labels are 0, 1 and 2. The policy pin keeps page 1 once seen.
Each assignment of weights 1, 2 and 3 has the same prior. An extra factor
of 6 normalizes the next draw. The family joint uses weights 1, r and r. -/

namespace Witness
/-- The catalogue is A=0, B=1, C=2. -/
def Legal (w : Word) : Prop := ∀ x ∈ w, x ∈ [0,1,2]
def other (w : Word) : Cache :=
  List.reverseRecOn (motive := fun _ => Cache) w ∅
    (fun _ x s => if x = 1 then s else {x})
def pin (w : Word) : Cache :=
  if 1 ∈ w then insert 1 (other w) else w.toFinset
def obs : List (Option ℕ) := [some 2,none,some 1,some 1,none,some 0,some 2,some 0]
def left : Word := [2,0,1,1,0,0,2,0]
def right : Word := [2,1,1,1,0,0,2,0]
/-- Invert an observation by branching only at erased positions. -/
def inverse (k : ℕ) : List (Option ℕ) → List Word
  | [] => [[]]
  | o::os => (inverse k os).flatMap fun w =>
    [0,1,2].filterMap fun x =>
      if (if k ≤ w.count x then none else some x) = o then some (x::w) else none
/-- Multiply all page probabilities by 6. The common prior factor and
the common length factor cancel. -/
def weight (law : Word) (x : ℕ) := law[x]?.getD 0
def likelihood (law w : Word) := (w.map (weight law)).prod
def mass (law : Word) := ((inverse 2 obs).map (likelihood law)).sum
def laws : List Word := [[1,2,3],[1,3,2],[2,1,3],[2,3,1],[3,1,2],[3,2,1]]
def numerator (x : ℕ) :=
  (laws.map (fun law => mass law * weight law x)).sum
def denominator := 6 * (laws.map mass).sum
def base : Word := [1,1,0,0,2,0]
def gaps : ℕ → List Word
  | 0 => [base]
  | n+1 => (gaps n).map (0 :: ·) ++ (gaps n).map (1 :: ·)
def tailObs (n : ℕ) : List (Option ℕ) :=
  List.replicate n none ++ [some 1,some 1,none,some 0,some 2,some 0]
def wt (a b c : ℝ) (x : ℕ) := if x=0 then a else if x=1 then b else c
def pr (a b c : ℝ) (w : Word) := (w.map (wt a b c)).prod
def total (n : ℕ) (a b c : ℝ) := (((gaps n).map (2::·)).map (pr a b c)).sum
def missWeight (n : ℕ → ℝ) (c : Cache) : ℝ :=
  (if 0 ∈ c then 0 else n 0) + (if 1 ∈ c then 0 else n 1) +
  (if 2 ∈ c then 0 else n 2)
def joint (r : ℝ) (s x : ℕ) :=
  wt 1 r r x * total s 1 r r + wt r 1 r x * total s r 1 r +
    wt r r 1 x * total s r r 1
end Witness

/-! ## Finite control with an external clock

S is the state space and c reads its resident set. The transition law
may depend on the time and request. Only states with a full cache count
toward the storage bound. The hidden index H selects the hot pages in X. -/

namespace Barrier
variable {H S X : Type} [Fintype H] [Fintype S] [Fintype X] [DecidableEq X]
variable {c : S → Finset X}
structure Demand (S X : Type) [Fintype S] [DecidableEq X]
    (c : S → Finset X) where
  T : S → X → S → ℝ
  nn (s x z) : 0 ≤ T s x z
  normalized (s x) : ∑ z, T s x z = 1
  admission (s x z) : 0 < T s x z → x ∈ c z
  only (s x z) : 0 < T s x z → c z ⊆ insert x (c s)
def kernel (D : Demand S X c) (law : H → X → ℝ) (i : H) (s z : S) :=
  ∑ x, law i x * D.T s x z
structure Filling (m : ℕ) (c : S → Finset X) extends Demand S X c where
  fill (s x z) : 0 < T s x z → (c z).card = min m (insert x (c s)).card
def mass (n t : ℕ) (b : ℝ) := (n.descFactorial t : ℝ)*b^t
abbrev Full (m : ℕ) (c : S → Finset X) := {s : S // (c s).card = m}
def outside (n m : ℕ) (b : ℝ) := ((n-m : ℕ) : ℝ) * b
/-- Difference of expected miss probabilities, summed over the laws.
A protected h-set and one temporary page attain hit mass h*a + b. -/
def excess (h : ℕ) (a b : ℝ) (law : H → X → ℝ) (c : S → Finset X)
    (P : H → S → ℝ) :=
  ∑ s, ∑ i, P i s * ((h:ℝ)*a + b - ∑ x ∈ c s, law i x)
/-- Evolution of a full cache started independently of the hot set. -/
def chain (D : ℕ → Demand S X c) (law : H → X → ℝ) (μ : S → ℝ) :
    ℕ → H → S → ℝ
  | 0, _, s => μ s
  | t+1, i, z => ∑ s, chain D law μ t i s * kernel (D t) law i s z
end Barrier
end
end Lru

namespace Paging
open Lru Lru.Rank Lru.Price Lru.Exchange Finset Real
variable {m k j n t x : ℕ} {p : Fin n → ℝ} {U : Cache → ℝ}

/-- A cut locates the Kth most recent request. -/
theorem stamp_cut (p u : Word) (hk : 0 < k) :
    p.length < stamp k x (p ++ u) ↔ k ≤ u.count x := by sorry

/-- The chronological implementation satisfies the cut priority rule. -/
theorem realizes_rule (hm : 0 < m) (hk : 0 < k) :
    ∃ R : Rule m k, R.run = play m k := by sorry

/-- The predictor fills all available slots up to the number of seen labels. -/
theorem exact_size (m k : ℕ) (w : Word) :
    (top m k w).card = min m w.toFinset.card := by sorry

/-- The pathwise charge includes the final set discrepancy. -/
theorem rank_comparison (hm : 0 < m) (hk : 0 < k) (w : Word) :
    misses m k w + (top m k w \ play m k w).card ≤ before m k w + afterRank m k w ∧
    afterRank m k w ≤ before m k w := by sorry

/-- One timestamp gives the ordinary reuse distance cost in expectation. -/
theorem ordinary_actual (p : Fin n → ℝ) (hm : 0 < m) (t : ℕ) :
    actual p m 1 t = avg p t (LRU m) := by sorry

/-- Longer histories improve every increasing set reward in expectation. -/
theorem dominance (hp : ∀ i, 0 < p i) (hj : 0 < j) (le : j ≤ k)
    (m t : ℕ) (up : Increasing p U) :
    mean p t (fun w => U (top m j w)) ≤ mean p t (fun w => U (top m k w)) := by sorry

/-- The conditional hit probability meets each threshold at least as often. -/
theorem hit_tail (hp : ∀ i, 0 < p i) (hj : 0 < j) (le : j ≤ k)
    (m t : ℕ) (r : ℝ) :
    mean p t (fun w => if r ≤ score p (top m j w) then 1 else 0) ≤
    mean p t (fun w => if r ≤ score p (top m k w) then 1 else 0) := by sorry

/-- The fill correction uses zero for the quotient at zero full duration. -/
theorem quadratic (hm : 0 < m) (hj : 0 < j) (le : j ≤ k) (hp : ∀ i, 0 < p i)
    (hn : ∑ i, p i = 1) (t : ℕ) :
    actual p m k t + mean p t (reserve p m k) + cold p m t +
      (predicted p m j t - cold p m t)^2 / duration p m t ≤ 2 * predicted p m j t := by sorry

/-- Expected hit fractions satisfy the square comparison. -/
theorem hit_chain (hp : ∀ i, 0 < p i) (hn : ∑ i, p i = 1)
    (hm : 0 < m) (hj : 0 < j) (le : j ≤ k) (ht : 0 < t) :
    hits p m k t ≥ forecast p m k t ^ 2 ∧
    forecast p m k t ^ 2 ≥ forecast p m j t ^ 2 ∧
    forecast p m j t ^ 2 ≥ hits p m 1 t ^ 2 := by sorry

/-- The square comparison in expected misses retains a quadratic saving. -/
theorem ordinary_quadratic (hp : ∀ i, 0 < p i) (hn : ∑ i, p i = 1)
    (hm : 0 < m) (hk : 0 < k) (ht : 0 < t) :
    let L := avg p t (LRU m)
    actual p m k t ≤ 2 * L - L^2 / t := by sorry

/-- A single one-slot law and horizon witness sharpness for every K at least two. -/
theorem sharp_example {r c : ℝ} (hr : 0 ≤ r) (lt : r < 1) (hc : r^2 < c) :
    ∃ (n : ℕ) (p : Fin n → ℝ) (t : ℕ), (∀ i, 0 < p i) ∧ (∑ i, p i = 1) ∧ 0 < t ∧
      ∀ k : ℕ, 2 ≤ k → r < forecast p 1 k t ∧ hits p 1 k t < c := by sorry

/-- The greatest universal guarantee at prediction level r is r squared. -/
theorem exact_frontier (hk : 2 ≤ k) {r : ℝ} (hr : 0 ≤ r) (lt : r < 1) :
    IsGreatest (guarantees k r) (r^2) := by sorry

/-- The ordinary LRU factor transfers with a credit for the initial fill. -/
theorem full_history_entropy (hp : ∀ i, 0 < p i) (hn : ∑ i, p i = 1)
    (hm : 0 < m) (hk : 0 < k) (t : ℕ) :
    let L := avg p t (LRU m)
    let O := avg p t (OPT hm)
    let h := subsetEntropy p m
    actual p m k t ≤ 2 * L ∧
    actual p m k t + cold p m t ≤ 2 * entropyFactor p m * O ∧
    2 * L ≤ 12 * (1+h) * O ∧
    ((m ≤ 2 ∨ h ≤ 2/3) → actual p m k t + cold p m t ≤ 2 * (1+h) * O) := by sorry

/-- Uniform requests on one more page than fits attain logarithmic order. -/
theorem full_history_lower (two : 2 ≤ m) (hk : 0 < k) (t : ℕ) (long : (m+1)*m^2 ≤ t) :
    let p : Fin (m+1) → ℝ := uniform m
    let O := avg p t (OPT (show 0 < m from lt_of_lt_of_le (by decide : 0 < 2) two))
    let L := avg p t (LRU m)
    subsetEntropy p m = Real.log m / Real.log 2 ∧
      L = actual p m k t ∧ (1 + subsetEntropy p m) * O ≤ 12 * actual p m k t := by sorry

section
variable {I : Type} [DecidableEq I] [Fintype I] {p : I → ℝ}

/-- The piecewise entropy factor bounds ordinary LRU from empty. -/
theorem ordinary_entropy (hp : ∀ i, 0 < p i) (hn : ∑ i, p i = 1)
    (hk : 0 < k) (N : ℕ) :
    avg p N (LRU k) ≤ entropyFactor p k * avg p N (OPT hk) ∧
    entropyFactor p k ≤ generalFactor k (subsetEntropy p k) ∧
    ((k ≤ 2 ∨ subsetEntropy p k ≤ 2/3) → entropyFactor p k ≤ 1 + subsetEntropy p k) := by sorry

/-- A most popular head of size equal to capacity gives the band width bound. -/
theorem ordinary_chain (hp : ∀ i, 0 < p i) (hn : ∑ i, p i = 1) (H : Finset I) (hk : 0 < H.card)
    (order : ∀ i ∈ H, ∀ j ∉ H, p j ≤ p i) (n : ℕ) :
    avg p n (LRU H.card) ≤ 2233*(1+log (width p H))*avg p n (OPT hk) ∧
    2233*(1+log (width p H))*avg p n (OPT hk) ≤
      4466*(1+subsetEntropy p H.card)*avg p n (OPT hk) := by sorry

/-- The restricted coefficient is one. The unrestricted minimum lies in [1,6]. -/
theorem entropy_coefficients :
    IsLeast restrictedCoefficients 1 ∧
    IsLeast (valid Set.univ) optimalConstant ∧ optimalConstant ∈ Set.Icc 1 6 := by sorry

end

open Lru.Witness

/-- Exactly the stated capacities and history lengths permit reconstruction on all words. -/
theorem reconstruction_iff (R : Rule m k) (hm : 0 < m) (hk : 0 < k) :
    Recoverable R ↔ k = 1 ∨ m ≤ 2 := by sorry

/-- On the example catalogue pin satisfies demand admission and capacity. -/
theorem pin_legal (w : Word) (a : ℕ) (leg : Legal (w ++ [a])) :
    a ∈ pin (w ++ [a]) ∧ pin (w ++ [a]) ⊆ insert a (pin w) ∧
    (a ∈ pin w → pin (w ++ [a]) = pin w) ∧
    (pin (w ++ [a])).card = min 2 (w ++ [a]).toFinset.card := by sorry

/-- The observation determines the displayed pair of possible histories. -/
theorem fiber (w : Word) : Legal w ∧ observe 2 w = obs ↔ w = left ∨ w = right := by sorry

/-- The likelihood denominator is positive and the posterior weights are explicit. -/
theorem posterior :
    0 < denominator ∧
    5 * numerator 0 = 2 * denominator ∧
    25 * numerator 1 = 8 * denominator ∧
    25 * numerator 2 = 7 * denominator ∧
    numerator 2 < numerator 1 := by sorry

/-- At the specified observation the conditional miss costs are 8/25 and 7/25. -/
theorem strict_counterexample (R : Rule 2 2) :
    Recoverable R ∧ (∀ u v, observe 2 u = observe 2 v → pin u = pin v) ∧
    (∃ w, Legal w ∧ observe 2 w = obs) ∧
    ∀ w, Legal w ∧ observe 2 w = obs →
      missWeight (fun i => (numerator i : ℝ)/denominator) (R.run w) = 8/25 ∧
      missWeight (fun i => (numerator i : ℝ)/denominator) (pin w) = 7/25 := by sorry

/-- The gap construction enumerates the compatible histories. -/
theorem amplified_fiber (n : ℕ) (w : Word) :
    Legal w ∧ observe 2 w = some 2 :: tailObs n ↔ w ∈ (gaps n).map (2::·) := by sorry

/-- The ratio of unnormalized conditional costs is unbounded. -/
theorem arbitrary_factor (R : Rule 2 2) (M : ℝ) (h : 0 < M) :
    ∃ (r : ℝ) (s : ℕ), 1 < r ∧
    (∃ w, Legal w ∧ observe 2 w = some 2 :: tailObs s) ∧
    ∀ w, Legal w ∧ observe 2 w = some 2 :: tailObs s → ∀ p,
      0 < missWeight (joint r s) (pin (p ++ w)) ∧
      M * missWeight (joint r s) (pin (p ++ w)) <
        missWeight (joint r s) (R.run (p ++ w)) := by sorry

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
        excess h a b law c (chain (fun j => (D j).toDemand) law μ t) := by sorry

end
end Paging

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

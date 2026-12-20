import Lru.Sharp
namespace Lru.Price
noncomputable section
open Finset Real
variable {I : Type}

/- Maximize over subsets fitting in a half-open interval [a,2a).
This is the same as maximizing the number of labels in the interval. -/
open scoped Classical in
def groups (p : I → ℝ) (H : Finset I) :=
  H.powerset.filter (fun s => ∃ a : ℝ, 0 < a ∧ ∀ i ∈ s, a ≤ p i ∧ p i < 2*a)

theorem groups_ne (p : I → ℝ) (H : Finset I) : (groups p H).Nonempty := by
  classical
  exact ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),1,one_pos,by simp⟩⟩

def width (p : I → ℝ) (H : Finset I) : ℝ :=
  (groups p H).sup' (groups_ne p H) (fun s => (s.card : ℝ))

theorem width_spec (p : I → ℝ) (H : Finset I) (b : ℝ) :
    width p H ≤ b ↔ Bands p H b := by
  classical
  constructor
  · intro h s sub a pa hs
    exact le_trans (le_sup' (f:=fun v : Finset I => (v.card:ℝ))
      (show s ∈ groups p H from mem_filter.mpr ⟨mem_powerset.mpr sub,a,pa,hs⟩)) h
  · intro h
    apply Finset.sup'_le
    intro s hs
    obtain ⟨sub,a,pa,small⟩ := mem_filter.mp hs
    exact h s (mem_powerset.mp sub) a pa small

theorem uniform_width (k : ℕ) (H : Finset I) : width (uniform k) H = H.card := by
  apply le_antisymm
  · rw [width_spec]
    intro s sub _ _ _
    exact_mod_cast card_le_card sub
  · have e := (width_spec (uniform k) H _).mp le_rfl
    exact e H (Subset.refl _) _ (show 0 < 1/((k:ℝ)+1) by positivity)
      (fun i _ => ⟨le_rfl,by change uniform k i < 2 * uniform k i; linarith [upos k i]⟩)

variable [DecidableEq I] [Fintype I]
variable {p : I → ℝ} (hp : ∀ i, 0 < p i) (hn : ∑ i, p i = 1)
include hp hn in
/-- The manuscript's chained bound for the exact band maximum on any
top k pages, including ties and the case where all pages fit. -/
theorem ordinary_chain (H : Finset I) (hk : 0 < H.card)
    (order : ∀ i ∈ H, ∀ j ∉ H, p j ≤ p i) (n : ℕ) :
    avg p n (LRU H.card) ≤ 2233*(1+log (width p H))*avg p n (OPT hk) ∧
    2233*(1+log (width p H))*avg p n (OPT hk) ≤
      4466*(1+subsetEntropy p H.card)*avg p n (OPT hk) := by
  have spec := (width_spec p H _).mp le_rfl
  have lb : 1 ≤ width p H := by
    obtain ⟨i,hi⟩ := card_pos.mp hk
    have m := spec {i} (singleton_subset_iff.mpr hi) (p i) (hp i) (by
      intro j hj
      rw [mem_singleton.mp hj]
      exact ⟨le_rfl,by linarith [hp i]⟩)
    simpa using m
  have e := log_nonneg lb
  have z := off_nn hp hn hk n
  constructor
  · by_cases room : H.card < Fintype.card I
    · apply (by_bands hp hn H hk room order lb spec n).trans
      apply mul_le_mul_of_nonneg_right _ z
      unfold A L
      linarith
    rw [show LRU H.card = distinct (I:=I) from funext (fit (le_of_not_gt room))]
    exact (av_mono p n _ _ hp (compulsory hk)).trans
      (le_mul_of_one_le_left z (by linarith))
  · have ub := (width_spec p H _).mpr (entropy_bands hp H)
    have w := log_le_log (by linarith : 0 < width p H) ub
    rw [log_mul (by norm_num) (exp_pos _).ne',log_exp] at w
    apply mul_le_mul_of_nonneg_right _ z
    linarith [entropy_nn p H.card,log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
end
end Lru.Price

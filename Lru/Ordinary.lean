import Lru.Horizon
namespace Lru.Price
noncomputable section
open Finset Real Filter Topology
variable {I : Type} [DecidableEq I] [Fintype I]

/-! End-to-end finite-horizon bounds. Costs use the distinct-reuse-distance
definition of LRU, with demand paging from an empty cache. -/

variable {p : I → ℝ} (hp : ∀ i, 0 < p i) (hn : ∑ i, p i = 1)
include hp hn in
theorem by_bands (H : Finset I) (hk : 0 < H.card) (room : H.card < Fintype.card I)
    (order : ∀ i ∈ H, ∀ j ∉ H, p j ≤ p i)
    {b : ℝ} (hb : 1 ≤ b) (group : Bands p H b) (n : ℕ) :
    avg p n (LRU H.card) ≤ (1+6*A b)*avg p n (OPT hk) := by
  obtain ⟨θ,hθ,bal⟩ := balance hp hn H hk room
  have pt : 0 < θ := by linarith
  let d := ⌈2*θ⌉₊
  have hd : 2*θ ≤ (d:ℝ) := Nat.le_ceil _
  have pd : 0 < d := by exact_mod_cast (show 0 < (d:ℝ) by linarith)
  have ub : (d:ℝ) ≤ 3*θ := by
    have h : (d:ℝ) < 2*θ+1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have fx : 0 ≤ F p H θ :=
    sum_nonneg fun i _ => sub_nonneg.mpr (y01 p hp pt.le i).2
  have h := horizon hp hn hk pd fx (long_block hp hn hk order pt bal d hd) n
  have t : (n:ℝ) * F p H θ ≤ 6*θ*avg p n (OPT hk) := h.trans
    (mul_le_mul_of_nonneg_right (by linarith) (off_nn hp hn hk n))
  have v := repeat_cost n hp hn pt bal hb group order
  have w := av_mono p n _ _ hp (compulsory hk)
  unfold LRU
  rw [av_add]
  apply le_of_mul_le_mul_left _ pt
  linarith only [v,mul_le_mul_of_nonneg_left w pt.le,mul_le_mul_of_nonneg_left t (An hb)]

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

omit [DecidableEq I] in
theorem entropy_le (p : I → ℝ) {k : ℕ} {s : Finset I} (le : s.card ≤ k) :
    bits p s ≤ subsetEntropy p k := by
  classical
  exact le_sup' (f:=bits p) (by simp [choices,le] : s ∈ choices I k)

omit [DecidableEq I] in
theorem entropy_nn (p : I → ℝ) (k : ℕ) : 0 ≤ subsetEntropy p k := by
  simpa [bits] using entropy_le p (s:=∅) (k:=k) (by simp)

omit [Fintype I] [DecidableEq I] in
theorem top (p : I → ℝ) (U : Finset I) (k : ℕ) (h : k ≤ U.card) :
    ∃ H ⊆ U, H.card = k ∧ ∀ i ∈ H, ∀ j ∈ U, j ∉ H → p j ≤ p i := by
  classical
  induction k generalizing U with
  | zero => exact ⟨∅,empty_subset _,rfl,by simp⟩
  | succ k ih =>
    obtain ⟨x,hx,hm⟩ := U.exists_max_image p (card_pos.mp (by omega))
    obtain ⟨H,hs,hc,o⟩ := ih (U.erase x) (by rw [card_erase_of_mem hx]; omega)
    have nn : x ∉ H := fun h => (mem_erase.mp (hs h)).1 rfl
    refine ⟨insert x H,insert_subset hx (hs.trans (erase_subset _ _)),
      by rw [card_insert_of_not_mem nn,hc],?_⟩
    intro i hi j hj out
    obtain ⟨ne,n⟩ := not_or.mp (mt mem_insert.mpr out)
    rcases mem_insert.mp hi with rfl|hi
    · exact hm j hj
    exact o i hi j (mem_erase.mpr ⟨ne,hj⟩) n

omit [DecidableEq I] in
include hp in
theorem entropy_bands (H : Finset I) :
    Bands p H (2*exp (subsetEntropy p H.card)) := by
  intro s sub a ha hs
  rcases s.eq_empty_or_nonempty with rfl|ne
  · simp; positivity
  let z := ∑ i ∈ s, p i
  let q (i : I) := p i / z
  have ps : 0 < (s.card:ℝ) := by exact_mod_cast card_pos.mpr ne
  have pz : 0 < z := sum_pos (fun i _ => hp _) ne
  have norm : ∑ i ∈ s, q i = 1 := by
    unfold q
    simp only [div_eq_mul_inv,← sum_mul]
    exact mul_inv_cancel₀ pz.ne'
  have bound (i : I) (hi : i ∈ s) : q i ≤ 2/s.card := by
    have l : (s.card:ℝ)*a ≤ z := by
      simpa using sum_le_sum (s:=s) (f:=fun _ => a) (g:=p) (fun j hj => (hs j hj).1)
    exact (div_le_div_iff₀ pz ps).mpr (by
      linarith [mul_le_mul_of_nonneg_right (hs i hi).2.le ps.le])
  have e := Lru.Entropy.spread s q _ ps
    (fun i _ => div_pos (hp _) pz) norm bound
  have g := entropy_le p (card_le_card sub)
  have l2 : 0 < log 2 := log_pos (by norm_num)
  have e1 : log (s.card:ℝ) - log 2 ≤ subsetEntropy p H.card * log 2 :=
    e.trans ((div_le_iff₀ l2).mp g)
  rw [← log_le_log_iff ps (by positivity),log_mul (by norm_num) (exp_pos _).ne',log_exp]
  linarith [mul_le_mul_of_nonneg_left (show log 2 ≤ 1 by
    linarith [log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]) (entropy_nn p H.card)]

theorem fit {k : ℕ} (room : Fintype.card I ≤ k) (w : List I) :
    LRU k w = distinct w := by
  have z (i : I) (s : Finset I) (v : List I) : gap k i s v = 0 := by
    induction v generalizing s with
    | nil => rfl
    | cons x v ih =>
      rw [gap]
      split
      · split
        · rfl
        next h =>
          have lt := (card_lt_card (show s ⊂ univ from
            ⟨subset_univ _,fun sub => h (sub (mem_univ _))⟩)).trans_le
            (by simpa using room : (univ : Finset I).card ≤ k)
          simp [gate,not_le.mpr lt]
      exact ih _
  have e : again k w = 0 := by induction w <;> simp_all [again]
  simp [LRU,e]

/- The ordinary LRU entropy theorem. Both sides use the exact finite
i.i.d. expectation, and OPT may choose every eviction with full foresight.
No concentration, distributional, or accounting premise is required. -/
include hp hn in
theorem ordinary_lru {k : ℕ} (hk : 0 < k) (n : ℕ) :
    avg p n (LRU k) ≤ 2641*(1+subsetEntropy p k)*avg p n (OPT hk) := by
  have nn := entropy_nn p k
  have on := off_nn hp hn hk n
  by_cases room : Fintype.card I ≤ k
  · rw [show LRU k = distinct (I:=I) from funext (fit room)]
    exact (av_mono p n _ _ hp (compulsory hk)).trans
      (le_mul_of_one_le_left on (by linarith))
  obtain ⟨H,_,hc,order⟩ := top p univ k (by rw [card_univ];omega)
  subst k
  have hb : 1 ≤ 2*exp (subsetEntropy p H.card) := by linarith [add_one_le_exp (subsetEntropy p H.card)]
  have a := by_bands hp hn H hk (lt_of_not_ge room)
    (fun i hi j hj => order i hi j (mem_univ _) hj) hb (entropy_bands hp H) n
  apply a.trans
  apply mul_le_mul_of_nonneg_right _ on
  unfold A L
  rw [log_mul (by norm_num) (exp_pos _).ne',log_exp]
  linarith [log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
end
end Lru.Price

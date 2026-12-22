module

public import Lru.Price

@[expose] public section

namespace Lru.Price
noncomputable section
open Finset Real Filter Topology
variable {I : Type} [DecidableEq I] [Fintype I]

variable {p : I → ℝ} {H : Finset I} {θ : ℝ}
theorem heads_total (hp : ∀ i, 0 < p i) (hn : ∑ i, p i = 1) (ht : 0 < θ)
    (bal : ∑ i ∈ H, y p θ i = F p H θ) (hk : 0 < H.card)
    (order : ∀ i ∈ H, ∀ j ∉ H, p j ≤ p i)
    (n : ℕ) (u : Finset I) (sub : H ⊆ u) :
    θ * V p (pay p H u) n ∅ ≤ ∑ i ∈ u \ H, bill p H.card (p i*θ) := by
  induction u using Finset.strongInductionOn with
  | _ u ih =>
    rcases (u \ H).eq_empty_or_nonempty with he | ne
    · have e : u = H := Subset.antisymm (sdiff_eq_empty_iff_subset.mp he) sub
      have z (s : Finset I) : pay p H u s = 0 := by
        apply sum_eq_zero
        intro i hi
        by_cases h : i ∈ s
        · simp [h]
        have lt : (s ∩ u).card < H.card := by
          rw [e]
          exact card_lt_card ⟨inter_subset_right,fun b => h (mem_inter.mp (b hi)).1⟩
        simp [gate,not_le.mpr lt]
      have zz (r : ℕ) (s : Finset I) : walks p (pay p H u) r s = 0 := by
        induction r generalizing s with
        | zero => exact z s
        | succ r h => simp [walks,P,h]
      simp [V,zz,he]
    obtain ⟨j,hj,hmin⟩ := (u \ H).exists_min_image p ne
    obtain ⟨ju,jh⟩ := mem_sdiff.mp hj
    have sub' : H ⊆ u.erase j := fun i hi =>
      mem_erase.mpr ⟨fun h => jh (h ▸ hi),sub hi⟩
    have a := ih _ (erase_ssubset ju) sub'
    have sm (i : I) (hi : i ∈ u.erase j) : p j ≤ p i := by
      by_cases x : i ∈ H
      · exact order i x j jh
      exact hmin i (mem_sdiff.mpr ⟨(mem_erase.mp hi).2,x⟩)
    have c := one_exact hp hn hk ht bal sub' (notMem_erase j _) sm n
    unfold inc at c
    rw [Vsub,insert_erase ju] at c
    have ee : u.erase j \ H = (u \ H).erase j := by ext; simp; tauto
    rw [ee] at a
    rw [← sum_erase_add _ _ hj]
    unfold bill at *
    linarith


def totalBill (p : I → ℝ) (H : Finset I) (θ : ℝ) :=
  ∑ j ∈ Hᶜ, (p j*θ + bill p H.card (p j*θ))

theorem repeat_total (n : ℕ) (hp : ∀ i, 0 < p i) (hn : ∑ i, p i = 1) (ht : 0 < θ)
    (bal : ∑ i ∈ H, y p θ i = F p H θ) (hk : 0 < H.card)
    (order : ∀ i ∈ H, ∀ j ∉ H, p j ≤ p i) :
    θ * avg p n (again H.card) ≤ (n:ℝ)*totalBill p H θ := by
  induction n with
  | zero => simp [avg,again]
  | succ n ih =>
    have low : θ * (∑ j ∈ Hᶜ, p j * avg p n (gap H.card j ∅)) ≤ ∑ j ∈ Hᶜ, p j*θ := by
      rw [mul_sum]
      apply sum_le_sum
      intro j _
      have m := av_mono p n (gap H.card j ∅) (fun _ => 1) hp (gap_le _ _ _)
      rw [av_const p n hn] at m
      apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left m (hp j).le) ht.le)
      rw [mul_one,mul_comm θ]
    have high := heads_total hp hn ht bal hk order n univ (subset_univ _)
    rw [← head_step p n hn] at high
    have e : univ \ H = Hᶜ := by ext; simp
    rw [e] at high
    rw [avg]
    simp only [again,av_add,mul_add,sum_add_distrib,← sum_mul,hn,one_mul]
    rw [← sum_add_sum_compl H (fun i => p i * avg p n (gap H.card i ∅))]
    push_cast
    simp only [totalBill,sum_add_distrib] at ih ⊢
    linarith only [ih,low,high]

theorem gap_first (k : ℕ) (i : I) (s : Finset I) (w : List I) (h : i ∉ w) :
    gap k i s w = 0 := by
  induction w generalizing s with
  | nil => rfl
  | cons x w ih =>
    obtain ⟨e,g⟩ := not_or.mp (mt List.mem_cons.mpr h)
    rw [gap,ite_eq_right (Ne.symm e)]
    exact ih _ g

theorem next_le (k : ℕ) (i : I) (w : List I) :
    LRU k (i::w) ≤ LRU k w+1 := by
  unfold LRU distinct
  rw [again,List.toFinset_cons]
  by_cases h : i ∈ w
  · rw [insert_eq_of_mem (List.mem_toFinset.mpr h)]
    linarith [gap_le k i ∅ w]
  rw [card_insert_of_notMem (by simpa using h),gap_first k i ∅ w h]
  push_cast; linarith

omit [Fintype I] in
theorem singleton_run {w : List I} {c : Finset I} {m : ℕ} (r : Run 1 w c m)
    (i : I) (h : i ∈ c) : ∃ z, w=i::z := by
  cases r with
  | start => simp at h
  | @hit w c m x a hx =>
    have eq : i=x := card_le_one.mp a.cap i h x hx
    exact ⟨w,by rw [eq]⟩
  | @fill w c m x a hx hl =>
    have eq : c = ∅ := card_eq_zero.mp (by omega)
    simp [eq] at h
    exact ⟨w,by rw [h]⟩
  | @evict w c m x j a hx hc hj =>
    have eq : c.erase j = ∅ := card_eq_zero.mp (by rw [card_erase_of_mem hj,hc])
    simp [eq] at h
    exact ⟨w,by rw [h]⟩

theorem one_slot (w : List I) : LRU 1 w ≤ OPT (by decide : 0 < 1) w := by
  obtain ⟨m,c,r,e⟩ := optimal (by decide : 0 < 1) w
  rw [← e]
  clear e
  induction r with
  | start => simp [LRU,distinct,again]
  | @hit w c m i a hi ih =>
    obtain ⟨z,rfl⟩ := singleton_run a i hi
    rw [show LRU 1 (i::i::z) = LRU 1 (i::z) by simp [LRU,distinct,again,gap,gate]]
    exact ih
  | @fill w c m i a hi h ih =>
    push_cast; exact (next_le 1 i w).trans (by linarith)
  | @evict w c m i j a hi h hj ih =>
    push_cast; exact (next_le 1 i w).trans (by linarith)

variable (hp : ∀ i, 0 < p i) (hn : ∑ i, p i = 1)
include hp hn in
theorem compare_total (n : ℕ) (hk : 0 < H.card) (ht : 0 < θ)
    (bal : ∑ i ∈ H, y p θ i = F p H θ)
    (order : ∀ i ∈ H, ∀ j ∉ H, p j ≤ p i) {R : ℝ} (pr : 0 ≤ R)
    (price : totalBill p H θ ≤ R*F p H θ) :
    avg p n (LRU H.card) ≤ (1+2*R)*avg p n (OPT hk) := by
  have a := repeat_total n hp hn ht bal hk order
  have b := price_offline hp hn hk n order ht bal
  have w := av_mono p n _ _ hp (compulsory hk)
  unfold LRU
  rw [av_add]
  apply le_of_mul_le_mul_left _ ht
  linarith only [a,mul_le_mul_of_nonneg_left w ht.le,mul_le_mul_of_nonneg_left b pr,
    mul_le_mul_of_nonneg_left price (Nat.cast_nonneg (α:=ℝ) n)]

include hp hn in
theorem ordinary_eight {k : ℕ} (hk : 0 < k) (n : ℕ) :
    avg p n (LRU k) ≤ 8*(1+subsetEntropy p k)*avg p n (OPT hk) := by
  have nn := entropy_nn p k
  have on := off_nn hp hn hk n
  have w : avg p n (OPT hk) ≤ 8*(1+subsetEntropy p k)*avg p n (OPT hk) :=
    le_mul_of_one_le_left on (by linarith)
  by_cases one : k=1
  · subst k;exact (av_mono p n _ _ hp one_slot).trans w
  by_cases room : Fintype.card I ≤ k
  · rw [show LRU k = distinct (I:=I) from funext (fit room)]
    exact (av_mono p n _ _ hp (compulsory hk)).trans w
  obtain ⟨H,_,hc,old⟩ := top p univ k (by rw [card_univ];omega)
  subst k
  have order (i : I) (hi : i ∈ H) (j : I) (hj : j ∉ H) := old i hi j (mem_univ _) hj
  obtain ⟨θ,hθ,bal⟩ := balance hp hn H hk (by omega)
  have pt : 0 < θ := by linarith
  have r := total_price hp (show 2 ≤ H.card by omega) pt bal order
  have d := compare_total hp hn n hk pt bal order (by linarith : 0 ≤ 7/2+4*subsetEntropy p H.card) r
  linarith only [d]
end
end Lru.Price

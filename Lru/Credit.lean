module

public import Lru.Direct

@[expose] public section

namespace Lru.Price
noncomputable section
open Finset Real Filter Topology
variable {I : Type} [DecidableEq I] [Fintype I]

variable {p : I → ℝ} (hp : ∀ i, 0 < p i) (hn : ∑ i, p i = 1)
variable {k : ℕ} (hk : 0 < k)

include hp hn hk in
theorem credit_block (n d : ℕ) {b : ℝ}
    (bd : b ≤ avg p d distinct - k) (cap : b ≤ 2*(k:ℝ)) :
    (n:ℝ)*b + d*(min (k:ℝ) (avg p n (OPT hk))/3) ≤ d*avg p n (OPT hk) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have z := off_nn hp hn hk n
    have e := av_mono p n _ _ hp (compulsory hk)
    have nk : 0 ≤ (k:ℝ) := Nat.cast_nonneg _
    have nd : 0 ≤ (d:ℝ) := Nat.cast_nonneg _
    have nn : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
    by_cases step : d=0
    · subst d;rw [avg,dist_nil] at bd
      simp only [Nat.cast_zero,zero_mul,add_zero]
      exact mul_nonpos_of_nonneg_of_nonpos nn (by linarith)
    by_cases h : n ≤ d
    · have a : (n:ℝ)*avg p d distinct ≤ d*avg p n distinct := by
        rw [observed hn,observed hn,mul_sum,mul_sum]
        apply sum_le_sum
        intro i _
        have r : p i ≤ 1 := (single_le_sum (f:=p) (fun i _ => (hp i).le) (mem_univ i)).trans hn.le
        exact concave_steps (sub_nonneg.mpr r) (by linarith [hp i]) h
      linarith only [mul_le_mul_of_nonneg_left (show 3*b ≤ 2*avg p d distinct by linarith) nn,
        a,mul_le_mul_of_nonneg_left e nd,mul_le_mul_of_nonneg_left (min_le_right (k:ℝ) (avg p n (OPT hk))) nd]
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge h)
    have v := block_avg hp hn hk d m
    have dt := dist_mono hp hn (show d ≤ d+m by omega)
    have pres := mul_le_mul_of_nonneg_left (min_le_left (k:ℝ) (avg p (d+m) (OPT hk))) nd
    have w : (m:ℝ)*b + d*((k:ℝ)/3) ≤ d*avg p m (OPT hk) ∨
        (m:ℝ)*b ≤ d*(2*(k:ℝ)/3) := by
      have t := ih m (by omega)
      rcases le_total (k:ℝ) (avg p m (OPT hk)) with g|g
      · left; rwa [min_eq_left g] at t
      right;rw [min_eq_right g] at t
      linarith only [t,mul_le_mul_of_nonneg_left g nd]
    push_cast
    rcases w with w|w
    · linarith only [w,pres,mul_le_mul_of_nonneg_left bd nd,mul_le_mul_of_nonneg_left v nd]
    · linarith only [w,pres,mul_le_mul_of_nonneg_left bd nd,mul_le_mul_of_nonneg_left (dt.trans e) nd]

include hp hn hk in
theorem interpolate (n : ℕ) {t : ℝ} (pt : 0 ≤ t) {w : ℝ} (small : w ≤ k)
    (lower : w + k ≤ ∑ i, (1-y p t i)) :
    n*w ≤ t*(avg p n (OPT hk)-min (k:ℝ) (avg p n (OPT hk))/3) := by
  let d := ⌊t⌋₊
  let r := t-(d:ℝ)
  have a : 0 ≤ r := sub_nonneg.mpr (Nat.floor_le pt)
  have b : r ≤ 1 := by unfold r d; linarith [Nat.lt_floor_add_one t]
  have e : (∑ i, (1-y p t i)) ≤ (1-r)*avg p d distinct + r*avg p (d+1) distinct := by
    rw [observed hn,observed hn,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    have pi := hp i
    have u : p i ≤ 1 := (single_le_sum (f:=p) (fun i _ => (hp i).le) (mem_univ i)).trans hn.le
    have m := pow_le_pow_left₀ (sub_nonneg.mpr u) (show 1-p i ≤ exp (-p i) by
      linarith [add_one_le_exp (-p i)]) d
    have q := mul_le_mul m (show 1-p i*r ≤ exp (-p i*r) by linarith [add_one_le_exp (-p i*r)])
      (sub_nonneg.mpr ((mul_le_of_le_one_left a u).trans b)) (by positivity)
    rw [← exp_natCast_mul,← exp_add,show (d:ℝ)* -p i + -p i*r = -p i*t by unfold r;ring] at q
    rw [pow_succ]
    unfold y; linarith only [q]
  let cost := avg p n (OPT hk)-min (k:ℝ) (avg p n (OPT hk))/3
  have m (l : ℕ) {b : ℝ} (bd : b ≤ avg p l distinct - k) (cap : b ≤ 2*(k:ℝ)) :
      (n:ℝ)*b ≤ l*cost := by
    unfold cost
    linarith only [credit_block hp hn hk n l bd cap]
  have eq : t = (d:ℝ)+r := by unfold r;ring
  have nk : (1:ℝ) ≤ k := by exact_mod_cast hk
  by_cases large : 2*(k:ℝ) ≤ avg p d distinct
  · have v := m d (show w ≤ avg p d distinct - k by linarith) (by linarith)
    have z : 0 ≤ cost := by
      unfold cost
      linarith only [off_nn hp hn hk n,min_le_right (k:ℝ) (avg p n (OPT hk))]
    exact v.trans (mul_le_mul_of_nonneg_right (Nat.floor_le pt) z)
  have le : avg p (d+1) distinct ≤ avg p d distinct + 1 := by
    have y : avg p 1 distinct = 1 := by simpa [avg,distinct] using hn
    exact (distinct_avg hp hn d 1).trans (by rw [y])
  have l := m d le_rfl (by linarith)
  have u := m (d+1) le_rfl (by linarith)
  push_cast at u
  change _ ≤ t*cost
  linarith only [mul_le_mul_of_nonneg_left l (sub_nonneg.mpr b),
    mul_le_mul_of_nonneg_left u a,mul_le_mul_of_nonneg_left (lower.trans e) (Nat.cast_nonneg (α:=ℝ) n),
    congrArg (fun s : ℝ => s*cost) eq]

include hp hn in
theorem credit_offline {H : Finset I} (hk : 0 < H.card) (n : ℕ)
    (order : ∀ i ∈ H, ∀ j ∉ H, p j ≤ p i)
    {θ : ℝ} (pt : 0 < θ) (bal : ∑ i ∈ H, y p θ i = F p H θ) :
    (n:ℝ)*F p H θ ≤ 2*θ*(avg p n (OPT hk)-min (H.card:ℝ) (avg p n (OPT hk))/3) := by
  obtain ⟨a,ha,hmin⟩ := H.exists_min_image p (card_pos.mp hk)
  have dec (i j : I) (le : p j ≤ p i) : y p θ i ≤ y p θ j :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg le) pt.le)
  have e := Lru.Entropy.block H Hᶜ (y p θ) (y p θ a)
    (fun i => ⟨(y01 p hp pt.le i).1.le,(y01 p hp pt.le i).2⟩)
    (fun i hi => dec i a (hmin i hi))
    (fun j hj => dec a j (order a ha j (mem_compl.mp hj))) bal
  apply interpolate hp hn hk n (show 0 ≤ 2*θ by positivity)
  · rw [← bal]
    exact (sum_le_sum (s:=H) (fun i _ => (y01 p hp pt.le i).2)).trans (by simp)
  have h (i : I) : y p (2*θ) i = y p θ i ^ 2 := by
    unfold y; rw [sq,← exp_add];congr 1;ring
  simp only [h]
  rw [← sum_add_sum_compl H]
  exact le_sub_iff_add_le.mp e

def firstHead (H : Finset I) (w : List I) := ((w.toFinset ∩ H).card : ℝ)

theorem with_first (H : Finset I) (w : List I) (i : I) :
    LRU H.card (i::w) + firstHead H w ≤ firstHead H (i::w) + LRU H.card w +
      if i ∈ H then gap H.card i ∅ w else 1 := by
  by_cases hi : i ∈ H
  · have e : insert i w.toFinset ∩ H = insert i (w.toFinset ∩ H) := by
      ext j;by_cases hj : j=i <;> simp [hj,hi]
    unfold firstHead LRU distinct
    rw [ite_eq_left hi,again,List.toFinset_cons,e]
    by_cases a : i ∈ w
    · rw [insert_eq_of_mem (List.mem_toFinset.mpr a),
        insert_eq_of_mem (mem_inter.mpr ⟨List.mem_toFinset.mpr a,hi⟩)]
      linarith
    rw [card_insert_of_notMem (by simp [a]),card_insert_of_notMem (by simp [a])]
    push_cast;linarith
  have e : firstHead H (i::w) = firstHead H w := by
    unfold firstHead;rw [List.toFinset_cons]
    congr 2
    ext j;by_cases hj : j=i <;> simp [hj,hi]
  rw [e,ite_eq_right hi]
  linarith [next_le H.card i w]

variable {H : Finset I} {θ : ℝ}
include hp hn in
theorem lru_credit (n : ℕ) (hk : 0 < H.card) (ht : 0 < θ)
    (bal : ∑ i ∈ H, y p θ i = F p H θ)
    (order : ∀ i ∈ H, ∀ j ∉ H, p j ≤ p i) :
    θ*avg p n (LRU H.card) ≤ θ*avg p n (firstHead H) + n*totalBill p H θ := by
  induction n with
  | zero => simp [avg,LRU,distinct,firstHead,again]
  | succ n ih =>
    let cost (i : I) (w : List I) := if i ∈ H then gap H.card i ∅ w else 1
    have a (i : I) := av_mono p n (fun w => LRU H.card (i::w)+firstHead H w)
      (fun w => firstHead H (i::w) + LRU H.card w + cost i w) hp (fun w => with_first H w i)
    have b := sum_le_sum (s:=univ) (fun i _ => mul_le_mul_of_nonneg_left (a i) (hp i).le)
    simp only [av_add,mul_add,sum_add_distrib,← sum_mul,hn,one_mul] at b
    have high := heads_total hp hn ht bal hk order n univ (subset_univ _)
    rw [← head_step p n hn,show univ \ H = Hᶜ by ext; simp] at high
    have price : θ * (∑ i, p i * avg p n (cost i)) ≤ totalBill p H θ := by
      rw [← sum_add_sum_compl H,mul_add]
      unfold totalBill;rw [sum_add_distrib,add_comm _ (∑ _i ∈ Hᶜ, bill _ _ _)]
      apply add_le_add
      · apply le_trans _ high
        apply le_of_eq;congr 1
        exact sum_congr rfl fun i hi => by simp [cost,hi]
      rw [mul_sum]
      exact le_of_eq (sum_congr rfl fun i hi => by simp [cost,mem_compl.mp hi,av_const p n hn,mul_comm])
    rw [avg,avg];push_cast
    linarith only [ih,price,mul_le_mul_of_nonneg_left b ht.le]

include hp hn in
theorem compare_credit (n : ℕ) (hk : 0 < H.card) (ht : 0 < θ)
    (bal : ∑ i ∈ H, y p θ i = F p H θ)
    (order : ∀ i ∈ H, ∀ j ∉ H, p j ≤ p i) {R : ℝ} (pr : 3/2 ≤ R)
    (price : totalBill p H θ ≤ R*F p H θ) :
    avg p n (LRU H.card) ≤ (2*R)*avg p n (OPT hk) := by
  have a := lru_credit hp hn n hk ht bal order
  have b := credit_offline hp hn hk n order ht bal
  have d : avg p n (firstHead H) ≤ min (H.card:ℝ) (avg p n (OPT hk)) := by
    apply le_min
    · rw [← av_const p n hn (H.card:ℝ)]
      exact av_mono p n _ _ hp fun w => Nat.cast_le.mpr (card_le_card inter_subset_right)
    exact av_mono p n _ _ hp fun w =>
      le_trans (Nat.cast_le.mpr (card_le_card inter_subset_left)) (compulsory hk w)
  have h := le_min (Nat.cast_nonneg (α:=ℝ) H.card) (off_nn hp hn hk n)
  apply le_of_mul_le_mul_left _ ht
  linarith only [a,mul_le_mul_of_nonneg_left b (show 0 ≤ R by linarith),
    mul_le_mul_of_nonneg_left price (Nat.cast_nonneg (α:=ℝ) n),
    mul_le_mul_of_nonneg_left d ht.le,mul_le_mul_of_nonneg_right pr (mul_nonneg ht.le h)]
end
end Lru.Price

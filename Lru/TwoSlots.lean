module

public import Lru.Collision

@[expose] public section

namespace Lru.Price.Two
noncomputable section
open Finset
open scoped Classical
variable {I : Type} [DecidableEq I] [Fintype I]
variable {p : I → ℝ} (hp : ∀ i, 0 < p i) (hn : ∑ i, p i = 1)

include hn in
theorem pair_formula (b : I) : pairs p b = 1-square p-2*p b+2*p b^2 := by
  have q (a : I) : p a*(if a=b then 0 else 1-p b-p a) =
      p a*(1-p b) - p a^2 - (if a=b then p b*(1-2*p b) else 0) := by
    by_cases h : a=b <;> simp [h] <;> ring
  unfold pairs square
  simp only [q,sum_sub_distrib,← sum_mul,hn,sum_ite_eq',mem_univ,ite_true]
  ring

omit [DecidableEq I] in
include hp hn in
theorem moments {z : I} (top : ∀ i, p i ≤ p z) :
    0 ≤ square p ∧ square p ≤ p z ∧ (square p)^2 ≤ ∑ i, p i^3 := by
  refine ⟨sum_nonneg (fun i _ => sq_nonneg _),?_,?_⟩
  · calc
      _ ≤ ∑ i, p i*p z := sum_le_sum (fun i _ => by
        rw [sq]; exact mul_le_mul_of_nonneg_left (top i) (hp i).le)
      _ = _ := by rw [← sum_mul,hn,one_mul]
  have u (i : I) : 0 ≤ p i^3 - 2*square p*p i^2 + (square p)^2*p i := by
    linarith only [mul_nonneg (hp i).le (sq_nonneg (p i-square p))]
  have v := sum_nonneg (s:=univ) (fun i _ => u i)
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,hn] at v
  change 0 ≤ _ - 2*square p*square p + _ at v
  linarith

include hp hn in
theorem total_rate {z : I} (top : ∀ i, p i ≤ p z) (lt : ∀ i, p i < 1) :
    (square p)^2 * ∑ i, p i*rate p i ≤
      (2-(square p)^2) * ∑ i, p i*(p i^2*rate p i) := by
  have prod : (1-p z)*rate p z = pairs p z := mul_div_cancel₀ _ (sub_pos.mpr (lt z)).ne'
  have pos : 0 ≤ rate p z := div_nonneg (bounded hp hn z).1 (sub_pos.mpr (lt z)).le
  have both (i : I) (ne : i ≠ z) :
      rate p z ≤ rate p i ∧ rate p i ≤ 2*(1-p z-p i) := by
    have l : p i^2 + p z^2 ≤ square p := by
      have h := sum_le_sum_of_subset_of_nonneg (f:=fun j => p j ^ 2)
        (subset_univ ({i,z}:Finset I)) (fun j _ _ => sq_nonneg _)
      simpa [ne,square] using h
    have u : 0 ≤ (1-p i-p z)^2+square p-p i^2-p z^2 := by linarith [sq_nonneg (1-p i-p z)]
    unfold rate
    rw [div_le_div_iff₀ (sub_pos.mpr (lt z)) (sub_pos.mpr (lt i)),
        div_le_iff₀ (sub_pos.mpr (lt i)),pair_formula hn,pair_formula hn]
    constructor
    · linarith only [mul_nonneg (sub_nonneg.mpr (top i)) u]
    linarith only [u]
  have a : ∑ i, p i*rate p i ≤ (2-p z)*rate p z := by
    have h (i : I) : p i*rate p i ≤ (if i=z then p z*rate p z else 0) +
        2*(p i*(if i=z then 0 else 1-p z-p i)) := by
      by_cases e : i=z
      · simp [e]
      rw [ite_eq_right e,ite_eq_right e,zero_add]
      linarith only [mul_le_mul_of_nonneg_left (both i e).2 (hp i).le]
    have g := sum_le_sum (s:=univ) (fun i _ => h i)
    rw [sum_add_distrib,← mul_sum,sum_ite_eq',ite_eq_left (mem_univ z)] at g
    unfold pairs at prod
    linarith only [g,prod]
  obtain ⟨nn,le,cube⟩ := moments hp hn top
  have b : (square p)^2*rate p z ≤ ∑ i, p i*(p i^2*rate p i) := by
    apply (mul_le_mul_of_nonneg_right cube pos).trans
    rw [sum_mul]
    apply sum_le_sum
    intro i _
    have r : rate p z ≤ rate p i := by
      by_cases e : i=z
      · exact e ▸ le_rfl
      exact (both i e).1
    rw [← mul_assoc,← pow_succ']
    exact mul_le_mul_of_nonneg_left r (pow_nonneg (hp i).le _)
  have small : (square p)^2 ≤ p z := by nlinarith [lt z]
  linarith only [mul_le_mul_of_nonneg_left a (sq_nonneg (square p)),
    mul_le_mul_of_nonneg_left b (show 0 ≤ 2-(square p)^2 by linarith [lt z]),
    mul_le_mul_of_nonneg_right small (mul_nonneg (sq_nonneg (square p)) pos)]

include hp hn in
theorem average_step {z : I} (top : ∀ i, p i ≤ p z) (lt : ∀ i, p i < 1) (n : ℕ) :
    (square p)^2*avg p n (charge p) ≤ (2-(square p)^2)*avg p n (gain p) := by
  obtain ⟨nn,le,_⟩ := moments hp hn top
  let s := (square p)^2
  have small : s ≤ 1 := by unfold s;nlinarith [lt z]
  have pos : 0 < 2-s := by linarith
  cases n with
  | zero =>
    have a : charge p [] = 1 := by simp [charge,step,outside,hn]
    have b : gain p [] = 1 := by simp [gain,reward,bonus,back,pending,marked,safe,outside,hn]
    rw [avg,avg,a,b]
    change s*1 ≤ (2-s)*1
    linarith
  | succ n =>
    have e (i : I) :
        s * (p i * avg p n (fun w => charge p (i::w))) +
        (2-s)*(p i*(p i^2*rate p i)) - s*(p i*rate p i) ≤
        (2-s)*(p i*avg p n (fun w => gain p (i::w))) := by
      have a := history hp hn i (lt i) n ((div_le_iff₀ pos).mpr
        (by linarith : s ≤ 1*(2-s)))
      have b := mul_le_mul_of_nonneg_left a pos.le
      rw [mul_add,← mul_assoc,mul_div_cancel₀ _ pos.ne',← mul_assoc (2-s),mul_sub,
        mul_div_cancel₀ _ pos.ne'] at b
      linarith only [mul_le_mul_of_nonneg_left b (hp i).le]
    have m := sum_le_sum (s:=univ) (fun i _ => e i)
    rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,← mul_sum] at m
    rw [avg,avg]
    unfold s at m
    linarith only [m,total_rate hp hn top lt]

include hp hn in
theorem compare_two {z : I} (top : ∀ i, p i ≤ p z) (lt : ∀ i, p i < 1)
    (hk : 0 < 2) (n : ℕ) :
    avg p n (LRU 2) ≤ (2-(square p)^2)*avg p n (OPT hk) := by
  obtain ⟨nn,le,_⟩ := moments hp hn top
  have pos : 0 ≤ 2-(square p)^2 := by nlinarith [lt z]
  have t (m : ℕ) :
      2 * avg p m (LRU 2) ≤ (2-(square p)^2)*(avg p m bill + avg p m (reward p)) := by
    induction m with
    | zero => simp [avg,LRU,distinct,again,bill,reward,bonus]
    | succ m ih =>
      have l : avg p (m+1) (LRU 2) ≤ avg p m (LRU 2) + avg p m (charge p) := by
        rw [avg];unfold charge;rw [av_sum]
        simp only [av_mul]
        have u := sum_le_sum (s:=univ) (fun i _ => mul_le_mul_of_nonneg_left
          (av_mono p m _ _ hp (upper i)) (hp i).le)
        simp only [av_add,mul_add,sum_add_distrib,← sum_mul,hn,one_mul] at u
        exact u
      have e : avg p (m+1) bill = avg p m bill + (avg p m (charge p)+avg p m (reward p)) := by
        rw [avg];unfold charge reward;rw [av_sum,av_sum]
        simp only [bill,av_add,av_mul,mul_add,sum_add_distrib,← sum_mul,hn,one_mul]
        ring
      have g : avg p (m+1) (reward p) = avg p m (gain p) := by
        rw [avg];unfold gain;rw [av_sum];simp only [av_mul]
      rw [e,g]
      linarith only [l,ih,average_step hp hn top lt m]
  have b := av_mono p n (fun w => bill w + reward p w) (fun w => 2*OPT hk w) hp
    (fun w => (add_le_add le_rfl (refund_le hp hn w)).trans (path hk w))
  rw [av_add,av_mul] at b
  linarith only [t n,mul_le_mul_of_nonneg_left b pos]

end
end Lru.Price.Two

namespace Lru.Price
open Finset Two
variable {I : Type} [DecidableEq I] [Fintype I]

theorem two_collision {p : I → ℝ} (hp : ∀ i, 0 < p i) (hn : ∑ i, p i = 1)
    (hk : 0 < 2) (n : ℕ) :
    avg p n (LRU 2) ≤ (2-(square p)^2)*avg p n (OPT hk) := by
  have ne : (univ : Finset I).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h,sum_empty] at hn
    norm_num at hn
  obtain ⟨z,_,mz⟩ := exists_max_image univ p ne
  have top (i : I) : p i ≤ p z := mz i (mem_univ i)
  by_cases fit' : Fintype.card I ≤ 2
  · rw [show LRU 2 = distinct (I:=I) from funext (fit fit')]
    obtain ⟨nn,le,_⟩ := moments hp hn top
    exact (av_mono p n _ _ hp (compulsory hk)).trans
      (le_mul_of_one_le_left (off_nn hp hn hk n) (by nlinarith [unit hp hn z]))
  have lt (i : I) : p i < 1 := by
    have e : 0 < (univ.erase i).card := by rw [card_erase_of_mem (mem_univ i),card_univ];omega
    obtain ⟨j,hj⟩ := card_pos.mp e
    linarith only [hp j,two_le hp hn (mem_erase.mp hj).1]
  exact compare_two hp hn top lt hk n

theorem ordinary_two {p : I → ℝ} (hp : ∀ i, 0 < p i) (hn : ∑ i, p i = 1)
    (hk : 0 < 2) (n : ℕ) :
    avg p n (LRU 2) ≤ (1+subsetEntropy p 2)*avg p n (OPT hk) := by
  apply (two_collision hp hn hk n).trans
  exact mul_le_mul_of_nonneg_right (by linarith only [entropy_collision hp hn (le_refl 2)])
    (off_nn hp hn hk n)
end Lru.Price

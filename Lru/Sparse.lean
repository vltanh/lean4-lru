module

public import Lru.Comparison
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

namespace Lru.Price
noncomputable section
open Finset Real Filter Topology
variable {I : Type} [DecidableEq I] [Fintype I]


variable {p : I → ℝ} (hp : ∀ i, 0 < p i) (hn : ∑ i, p i = 1)

omit [DecidableEq I] in
include hp in
theorem separated {i j : I} (ne : i ≠ j) {k : ℕ} (hk : 2 ≤ k) (le : p j ≤ p i)
    (small : subsetEntropy p k ≤ 1/2) : p j ≤ subsetEntropy p k/4 * p i := by
  let r := p j / p i
  let h := subsetEntropy p k
  have pr : 0 < r := div_pos (hp j) (hp i)
  have lr : r ≤ 1 := (div_le_one (hp i)).mpr le
  have pl := log_pos (show (1:ℝ)<2 by norm_num)
  have a : log (1+r) + (r/(1+r)) * log (1/r) ≤ h*log 2 := binary_value hp ne hk
  have lo : (1/6)*log 2 < log (1+1/8) := by
    have e := log_lt_log (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ)<(1+1/8)^6)
    rw [log_pow] at e
    push_cast at e;linarith
  have lt : r < 1/8 := by
    by_contra! leq
    let f (t : ℝ) := log (1+t)-t/(1+t)*log t
    have m : f (1/8) ≤ f r := by
      have d (t : ℝ) (pt : 0 < t) : HasDerivAt f (-log t / (1+t)^2) t := by
        have g := hasDerivAt_id' t
        have u := g.const_add 1
        have q : 1+t ≠ 0 := by positivity
        have l := (u.log q).sub ((g.div u q).mul (g.log pt.ne'))
        convert l using 1
        simp only [Pi.div_apply]
        field_simp;ring
      apply rising leq
      · intro t ht;exact (d t (by linarith [ht.1])).continuousAt.continuousWithinAt
      intro t pt tr
      have g : 0 < t := by linarith
      exact ⟨_,d t g,div_nonneg (neg_nonneg.mpr (log_nonpos g.le (tr.le.trans lr))) (sq_nonneg _)⟩
    unfold f at m
    have e : log (1/8) = -3*log 2 := by
      rw [one_div,log_inv,show (8:ℝ)=2^3 by norm_num,log_pow]
      push_cast;ring
    rw [e] at m
    rw [one_div,log_inv] at a
    linarith only [m,lo,a,mul_le_mul_of_nonneg_right (show h ≤ 1/2 from small) pl.le]
  have b : (4/3)*r*log 2 ≤ log (1+r) := by
    have d := exp_chord (show 0 ≤ 8*r by positivity) (by linarith) (log (1+1/8))
    rw [exp_log (by norm_num : (0:ℝ)<1+1/8)] at d
    have t : 8*r*log (1+1/8) ≤ log (1+r) :=
      (le_log_iff_exp_le (by positivity)).mpr (by linarith)
    linarith only [t,mul_lt_mul_of_pos_left lo pr]
  have c : 3*log 2 ≤ log (1/r) := by
    rw [show (3:ℝ)*log 2=log (2^3) by rw [log_pow];norm_num]
    exact log_le_log (by norm_num) ((le_div_iff₀ pr).mpr (by linarith))
  have m : (8/3)*log 2 ≤ log (1/r)/(1+r) :=
    (le_div_iff₀ (by positivity)).mpr (by linarith only [c,mul_le_mul_of_nonneg_right lt.le pl.le])
  apply (div_le_iff₀ (hp i)).mp
  change r ≤ h/4
  apply le_of_mul_le_mul_right _ pl
  rw [div_mul_eq_mul_div r (1+r)] at a
  have w := mul_le_mul_of_nonneg_left m pr.le
  rw [← mul_div_assoc] at w
  linarith only [a,b,w]

omit [Fintype I] in
theorem geometric (s : Finset I) (f : I → ℝ) {r : ℝ} (nn : 0 ≤ r) (pos : ∀ i, 0 < f i)
    (sep : ∀ i j, i ≠ j → f j ≤ f i → f j ≤ r*f i)
    {v : ℝ} (pv : 0 ≤ v) (mx : ∀ i ∈ s, f i ≤ v) : (1-r)*∑ i ∈ s, f i ≤ v := by
  induction s using Finset.strongInductionOn generalizing v with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|ne
    · simpa using pv
    obtain ⟨i,hi,g⟩ := s.exists_max_image f ne
    have m := ih _ (erase_ssubset hi) (mul_nonneg nn pv) (by
      intro j hj
      obtain ⟨x,y⟩ := mem_erase.mp hj
      exact (sep i j (Ne.symm x) (g j y)).trans (mul_le_mul_of_nonneg_left (mx i hi) nn))
    by_cases h : r ≤ 1
    · rw [← sum_erase_add _ _ hi]
      linarith only [m,mul_le_mul_of_nonneg_left (mx i hi) (sub_nonneg.mpr h)]
    · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_ge h))
        (sum_nonneg (fun j _ => (pos j).le))).trans pv


open Split

/- Coefficient one for sufficiently small subset entropy. -/
include hp hn in
theorem ordinary_sparse {k : ℕ} (hk : 0 < k) (n : ℕ) (small : subsetEntropy p k ≤ 1/2) :
    avg p n (LRU k) ≤ (1+subsetEntropy p k)*avg p n (OPT hk) := by
  have nn := entropy_nn p k
  have w : avg p n (OPT hk) ≤ (1+subsetEntropy p k)*avg p n (OPT hk) :=
    le_mul_of_one_le_left (off_nn hp hn hk n) (by linarith)
  by_cases one : k=1
  · subst k;exact (av_mono p n _ _ hp one_slot).trans w
  by_cases room : Fintype.card I ≤ k
  · rw [show LRU k = distinct (I:=I) from funext (fit room)]
    exact (av_mono p n _ _ hp (compulsory hk)).trans w
  obtain ⟨A,_,ca,old⟩ := top p univ (k-1) (by rw [card_univ];omega)
  let S := Aᶜ
  have sc : Sᶜ = A := compl_compl _
  obtain ⟨z,hz,mx⟩ := S.exists_max_image p (card_pos.mp (by unfold S;rw [card_compl];omega))
  have pos : 0 < mass p S := sum_pos (fun i _ => hp i) ⟨z,hz⟩
  let r := subsetEntropy p k/4
  have pr : 0 ≤ r := by unfold r;positivity
  have qr : r ≤ 1/8 := by unfold r;linarith
  have sep (i j : I) (ne : i ≠ j) (e : p j ≤ p i) : p j ≤ r*p i :=
    separated hp ne (by omega : 2 ≤ k) e small
  have gm : (1-r)*mass p S ≤ p z := geometric S p pr hp sep (hp z).le mx
  have gf : (1-r)*factor p S ≤ r/p z := by
    apply geometric Sᶜ (fun i => 1/p i) pr (fun i => one_div_pos.mpr (hp i)) _
      (div_nonneg pr (hp z).le)
    · intro i hi
      rw [sc] at hi
      have out := mem_compl.mp hz
      rw [div_le_div_iff₀ (hp i) (hp z),one_mul]
      exact sep i z (fun e => out (e ▸ hi)) (old i hi z (mem_univ _) out)
    · intro i j ne e
      rw [div_le_div_iff₀ (hp j) (hp i),one_mul,one_mul] at e
      rw [← mul_div_assoc,div_le_div_iff₀ (hp j) (hp i),one_mul,mul_one]
      exact sep j i (Ne.symm ne) e
  let s := mass p S * factor p S
  have ns : 0 ≤ s := mul_nonneg pos.le (sum_nonneg fun i _ => (one_div_pos.mpr (hp i)).le)
  have b : (1-r)^2*s ≤ r := by
    have m := mul_le_mul gm gf
      (mul_nonneg (show 0 ≤ 1-r by linarith) (show 0 ≤ factor p S from
        sum_nonneg fun i _ => (one_div_pos.mpr (hp i)).le)) (hp z).le
    rw [mul_div_cancel₀ _ (hp z).ne'] at m
    unfold s
    linarith only [m]
  have lo : 49/64 ≤ (1-r)^2 := by nlinarith
  have d : (2+subsetEntropy p k)*s ≤ subsetEntropy p k := by
    have t := mul_le_mul_of_nonneg_right lo ns
    have g := mul_le_mul_of_nonneg_right small ns
    have e : subsetEntropy p k = 4*r := by unfold r;ring
    linarith only [t,g,b,ns,e]
  exact Split.compare S hp hn (by rw [sc];omega) hk pos n nn d

end
end Lru.Price

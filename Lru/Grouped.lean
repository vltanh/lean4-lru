module

public import Lru.Tight

@[expose] public section

namespace Lru.Price
noncomputable section
open Finset Real
variable {I : Type} [DecidableEq I] [Fintype I]

/-- For up to two thirds of a bit the smaller-to-larger ratio is at most
9/28 times the entropy bound. -/
theorem small_ratio {h r : ℝ} (pr : 0 < r) (lr : r ≤ 1) (low : h ≤ 2/3)
    (a : log (1+r)+r/(1+r)*log (1/r) ≤ h*log 2) : r ≤ (9/28)*h := by
  let q := (3:ℝ)/14
  have pq : 0 < q := by unfold q;norm_num
  have pl := log_pos (show (1:ℝ)<2 by norm_num)
  have lo : (2/3)*log 2 < log (1+q)+q/(1+q)*log (1/q) := by
    have e := log_lt_log (show (0:ℝ)<2^34 by positivity)
      (show (2:ℝ)^34 < (1+q)^51*(1/q)^9 by unfold q;norm_num)
    rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow] at e
    rw [show q/(1+q)=3/17 by unfold q;norm_num]
    push_cast at e;linarith only [e]
  have lt : r < q := by
    by_contra! leq
    let f (t : ℝ) := log (1+t)-t/(1+t)*log t
    have m : f q ≤ f r := by
      have d (t : ℝ) (pt : 0 < t) : HasDerivAt f (-log t / (1+t)^2) t := by
        have g := hasDerivAt_id' t
        have u := g.const_add 1
        have v : 1+t ≠ 0 := by positivity
        have l := (u.log v).sub ((g.div u v).mul (g.log pt.ne'))
        convert l using 1
        simp only [Pi.div_apply]
        field_simp;ring
      apply rising leq
      · intro t ht; exact (d t (pq.trans_le ht.1)).continuousAt.continuousWithinAt
      intro t pt tr
      have g := pq.trans pt
      exact ⟨_,d t g,div_nonneg (neg_nonneg.mpr (log_nonpos g.le (tr.le.trans lr))) (sq_nonneg _)⟩
    unfold f at m
    rw [one_div,log_inv] at lo a
    linarith only [m,lo,a,mul_le_mul_of_nonneg_right low pl.le]
  have b : (r/q)*log (1+q) ≤ log (1+r) := by
    have d := exp_chord (div_nonneg pr.le pq.le) ((div_le_one pq).mpr lt.le) (log (1+q))
    rw [exp_log (by positivity)] at d
    apply (le_log_iff_exp_le (by positivity)).mpr
    linarith only [d,div_mul_cancel₀ r pq.ne']
  have c : log (1/q)/(1+q) ≤ log (1/r)/(1+r) := by
    have e : 1 ≤ 1/q := (one_le_div pq).mpr (by unfold q;norm_num)
    exact (div_le_div_of_nonneg_left (log_nonneg e) (by positivity : 0 < 1+r)
      (by linarith : 1+r ≤ 1+q)).trans (div_le_div_of_nonneg_right
        (log_le_log (by positivity) (one_div_le_one_div_of_le pr lt.le)) (by positivity))
  have m := mul_le_mul_of_nonneg_left c pr.le
  rw [← mul_div_assoc,← mul_div_assoc] at m
  rw [div_mul_eq_mul_div] at a
  have e := mul_le_mul_of_nonneg_left lo.le (div_nonneg pr.le pq.le)
  rw [mul_add,← mul_assoc (r/q) (q/(1+q)),show r/q*(q/(1+q))=r/(1+q) by field_simp,
      div_mul_eq_mul_div r (1+q)] at e
  apply le_of_mul_le_mul_right _ pl
  rw [show r/q = 14/3*r by unfold q;ring] at b e
  linarith only [a,b,m,e]

variable {p : I → ℝ} (hp : ∀ i, 0 < p i)
include hp in
theorem group_binary {k : ℕ} (i : I) (s : Finset I) (ne : i ∉ s) (pop : s.Nonempty)
    (size : s.card+1 ≤ k) :
    let r := (∑ j ∈ s, p j)/p i
    log (1+r) + r/(1+r)*log (1/r) ≤ nats p k := by
  intro r
  let m := ∑ j ∈ s, p j
  let v := p i + m
  have pm : 0 < m := sum_pos (fun j _ => hp j) pop
  have pi := hp i
  have pv : 0 < v := add_pos pi pm
  have pr : 0 < r := div_pos pm pi
  have l := (div_le_iff₀ (log_pos (by norm_num : (1:ℝ)<2))).mp
    (entropy_le p (show (insert i s).card ≤ k by rwa [card_insert_of_notMem ne]))
  simp only [sum_insert ne] at l
  change p i/v*(-log (p i/v)) + (∑ j ∈ s, p j/v*(-log (p j/v))) ≤ nats p k at l
  have z : m/v*(-log (m/v)) ≤ ∑ j ∈ s, p j/v*(-log (p j/v)) := by
    have e : m/v = ∑ j ∈ s, p j/v := by simp only [m,div_eq_mul_inv,sum_mul]
    conv_lhs => lhs;rw [e]
    rw [sum_mul]
    apply sum_le_sum
    intro j hj
    have e : p j ≤ m := single_le_sum (f:=p) (fun a _ => (hp a).le) hj
    exact mul_le_mul_of_nonneg_left (neg_le_neg (log_le_log (div_pos (hp j) pv)
      (div_le_div_of_nonneg_right e pv.le))) (div_pos (hp j) pv).le
  apply le_trans _ ((add_le_add le_rfl z).trans l)
  have a : p i/v = 1/(1+r) := by change p i/(p i+m) = 1/(1+m/p i);field_simp
  have b : m/v = r/(1+r) := by change m/(p i+m) = (m/p i)/(1+m/p i);field_simp
  rw [a,b,log_div one_ne_zero (by positivity),log_div pr.ne' (by positivity),log_one,
    one_div,log_inv]
  exact le_of_eq (by field_simp;ring)

open Split
include hp in
theorem slow_mass {k : ℕ} (hk : 3 ≤ k) (low : subsetEntropy p k ≤ 2/3)
    {i : I} {S : Finset I} (hi : i ∉ S) (big : ∀ j ∈ S, p j ≤ p i) :
    let d := 9/28 * subsetEntropy p k
    (1-d^2)*mass p S ≤ d*p i := by
  intro d
  have pd : 0 ≤ d := mul_nonneg (by norm_num) (entropy_nn p k)
  have ld : d ≤ 3/14 := by unfold d;linarith
  have pi := hp i
  have sep (a b : I) (ne : a ≠ b) (e : p b ≤ p a) : p b ≤ d*p a :=
    (div_le_iff₀ (hp a)).mp (small_ratio (div_pos (hp b) (hp a)) ((div_le_one (hp a)).mpr e)
      low (binary_value hp ne (by omega : 2 ≤ k)))
  rcases S.eq_empty_or_nonempty with rfl|ns
  · simpa [mass] using mul_nonneg pd pi.le
  obtain ⟨j,hj,mx⟩ := S.exists_max_image p ns
  have sj := sep i j (by rintro rfl;contradiction) (big j hj)
  rw [mass,← sum_erase_add _ _ hj]
  rcases (S.erase j).eq_empty_or_nonempty with e|ne
  · rw [e,sum_empty,zero_add]
    linarith only [sj,mul_nonneg (sq_nonneg d) (hp j).le]
  obtain ⟨l,hl,my⟩ := (S.erase j).exists_max_image p ne
  obtain ⟨lj,ls⟩ := mem_erase.mp hl
  have sl := sep j l lj.symm (mx l ls)
  have v : p j+p l ≤ d*p i := by
    have e := group_binary hp i {j,l} (by simp;constructor <;> rintro rfl <;> contradiction)
      (by simp) (show ({j,l} : Finset I).card+1 ≤ k by simpa [lj.symm] using hk)
    simp only [sum_insert (by simp [lj.symm] : j ∉ ({l}:Finset I)),sum_singleton] at e
    have u : p j+p l ≤ p i := by
      linarith only [sj,sl,mul_le_mul_of_nonneg_right ld pi.le,
        mul_le_mul_of_nonneg_right ld (hp j).le,pi]
    exact (div_le_iff₀ pi).mp (small_ratio (div_pos (add_pos (hp j) (hp l)) pi)
      ((div_le_one pi).mpr u) low e)
  have g := geometric (S.erase j) p pd hp sep (hp l).le my
  linarith only [mul_le_mul_of_nonneg_left g (show 0 ≤ 1+d by linarith),
    mul_le_mul_of_nonneg_left sl pd,v]

end
end Lru.Price

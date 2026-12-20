import Lru.ReturnRate
import Lru.Sparse

namespace Lru.Price.Two
noncomputable section
open Finset Real
variable {I : Type} [DecidableEq I] [Fintype I]

/-- A quadratic lower bound for the binary entropy in bits. -/
theorem binary_quad {r : ℝ} (pr : 0 < r) (lr : r ≤ 1) :
    4*r/(1+r)^2 * log 2 ≤ log (1+r) + (r/(1+r))*log (1/r) := by
  have aux (t : ℝ) (pt : 0 < t) (lt : t ≤ 1) :
      0 ≤ (1-t^2)*log (1+t) + t^2*log t := by
    let f (x : ℝ) := (1/x - x)/2 + log x
    have d (x : ℝ) (px : 0 < x) : HasDerivAt (fun u => -f u) ((1-x)^2/(2*x^2)) x := by
      have e := hasDerivAt_id' x
      have g := (((((hasDerivAt_const x (1:ℝ)).div e px.ne').sub e).div_const 2).add (e.log px.ne')).neg
      convert g using 1
      field_simp;ring
    have m : -f t ≤ -f 1 := by
      apply rising lt
      · intro x hx
        exact (d x (pt.trans_le hx.1)).continuousAt.continuousWithinAt
      intro x a _
      have pos := pt.trans a
      exact ⟨_,d x pos,by positivity⟩
    have a := log_le_sub_one_of_pos (show 0 < (1+t)⁻¹ by positivity)
    rw [log_inv] at a
    have b : t/2 ≤ log (1+t) := by
      have u : (1+t)⁻¹ ≤ 1-t/2 := by
        rw [inv_eq_one_div,div_le_iff₀ (by positivity)]
        nlinarith
      linarith
    have z := mul_le_mul_of_nonneg_left b (show 0 ≤ 1-t^2 by nlinarith)
    simp only [f,log_one,div_one,sub_self,zero_div,add_zero,neg_zero,neg_nonpos] at m
    have k := mul_nonneg (sq_nonneg t) m
    rw [show t^2*((1/t-t)/2+log t) = (1-t^2)*(t/2)+t^2*log t by field_simp;ring] at k
    linarith
  let g (x : ℝ) := (1+x)*log x - ((1+x)^2/x)*log (1+x)
  have der (x : ℝ) (px : 0 < x) :
      HasDerivAt g (((1-x^2)*log (1+x)+x^2*log x)/x^2) x := by
    have e := hasDerivAt_id' x
    have u := e.const_add 1
    have a := (u.mul (e.log px.ne')).sub (((u.pow 2).div e px.ne').mul
      (u.log (by positivity)))
    convert a using 1
    field_simp;ring
  have t : g r ≤ g 1 := by
    apply rising lr
    · intro x hx
      exact (der x (pr.trans_le hx.1)).continuousAt.continuousWithinAt
    intro x a b
    have pos := pr.trans a
    exact ⟨_,der x pos,div_nonneg (aux x pos b.le) (sq_nonneg _)⟩
  unfold g at t
  rw [log_one,show (1:ℝ)+1=2 by norm_num] at t
  rw [one_div,log_inv]
  field_simp at t ⊢
  rw [div_le_iff₀ pr] at t
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right t (by positivity : 0 ≤ 1+r)]

omit [DecidableEq I] [Fintype I] in
theorem separated_mass {p : I → ℝ} (hp : ∀ i, 0 < p i) {δ : ℝ} (pd : 0 ≤ δ) (ld : δ ≤ 1)
    (sep : ∀ i j, i ≠ j → p j ≤ p i → (1+δ)*p j ≤ (1-δ)*p i)
    (s : Finset I) :
    δ*(∑ i ∈ s, p i)^2 ≤ ∑ i ∈ s, (p i)^2 := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|ne
    · simp
    obtain ⟨i,hi,mx⟩ := s.exists_max_image p ne
    let r := (1-δ)/(1+δ)
    have den : 0 < 1+δ := by linarith
    have h : 0 ≤ r := div_nonneg (sub_nonneg.mpr ld) den.le
    have z (u v : I) (ne : u ≠ v) (e : p v ≤ p u) : p v ≤ r*p u := by
      unfold r
      rw [div_mul_eq_mul_div,le_div_iff₀ den,mul_comm (p v)]
      exact sep u v ne e
    have a := geometric (s.erase i) p h hp z (mul_nonneg h (hp i).le)
      (fun j hj => z i j (mem_erase.mp hj).1.symm (mx _ (mem_erase.mp hj).2))
    have t : (2*δ)*(∑ j ∈ s.erase i, p j) ≤ (1-δ)*p i := by
      unfold r at a
      have e : 1-(1-δ)/(1+δ) = (2*δ)/(1+δ) := by field_simp;ring
      rw [e,div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_div_iff_of_pos_right den] at a
      exact a
    rw [← sum_erase_add _ _ hi,← sum_erase_add _ (fun j => p j ^ 2) hi]
    linarith only [ih _ (erase_ssubset hi),mul_le_mul_of_nonneg_right t (hp i).le]

omit [DecidableEq I] in
theorem entropy_collision {p : I → ℝ} (hp : ∀ i, 0 < p i) (hn : ∑ i, p i = 1)
    {k : ℕ} (hk : 2 ≤ k) :
    1 - (square p)^2 ≤ subsetEntropy p k := by
  let h := subsetEntropy p k
  by_cases l : 1 ≤ h
  · exact (sub_le_self _ (sq_nonneg _)).trans l
  let δ := √(1-h)
  have pd : 0 ≤ δ := sqrt_nonneg _
  have eq : δ^2 = 1-h := sq_sqrt (by linarith)
  have ld : δ ≤ 1 := by nlinarith only [eq,show 0 ≤ h from entropy_nn p k]
  have a := separated_mass hp pd ld (fun i j ne le => by
    let r := p j/p i
    have pr : 0 < r := div_pos (hp j) (hp i)
    have lr : r ≤ 1 := (div_le_one (hp i)).mpr le
    have e : 4*r/(1+r)^2 ≤ h := by
      apply le_of_mul_le_mul_right _ (log_pos (by norm_num : (1:ℝ)<2))
      exact (binary_quad pr lr).trans (binary_value hp ne hk)
    have u := (div_le_iff₀ (by positivity : 0 < (1+r)^2)).mp e
    have z : δ*(1+r) ≤ 1-r := by
      have y : (δ*(1+r))^2 ≤ (1-r)^2 := by
        rw [mul_pow,eq];linarith only [u]
      nlinarith only [y,sub_nonneg.mpr lr,sq_nonneg (δ*(1+r)-(1-r))]
    have q : (1+δ)*r ≤ 1-δ := by linarith
    unfold r at q
    rwa [← mul_div_assoc,div_le_iff₀ (hp i)] at q) univ
  rw [hn,one_pow,mul_one] at a
  change δ ≤ square p at a
  change _ ≤ h
  linarith only [eq,pow_le_pow_left₀ pd a 2]

end
end Lru.Price.Two

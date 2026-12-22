module

public import Lru.Grouped
public import Lru.TwoSlots

@[expose] public section

namespace Lru.Price
noncomputable section
open Finset Real Split
variable {I : Type} [DecidableEq I] [Fintype I]

theorem grouped_cost {d x m f : ℝ} (pd : 0 ≤ d) (ld : d ≤ 3/14)
    (px : 0 < x) (pm : 0 < m) (pf : 0 ≤ f)
    (massle : (1-d^2)*m ≤ d*x) (fac : (1-d)*f ≤ d/x) :
    m*(f+1/(x+m)) ≤ (7/6)*d := by
  have prod : (1-d)*(1-d^2)*(m*f) ≤ d^2 := by
    have a := mul_le_mul massle fac
      (mul_nonneg (by linarith) pf) (mul_nonneg pd px.le)
    rw [show d*x*(d/x)=d^2 by field_simp] at a
    linarith only [a]
  have front : m*f ≤ 27/20*d^2 := by
    have low : 20/27 ≤ (1-d)*(1-d^2) := by
      have z := mul_le_mul (show 11/14 ≤ 1-d by linarith)
        (show 187/196 ≤ 1-d^2 by nlinarith) (by nlinarith) (by linarith)
      linarith
    linarith only [prod,mul_le_mul_of_nonneg_right low (mul_nonneg pm.le pf)]
  have back : m/(x+m) ≤ d - 16/25*d^2 := by
    rw [div_le_iff₀ (by positivity)]
    have a : (1-d^2+d)*m ≤ d*(x+m) := by linarith only [massle]
    have b : 16/25*(1-d^2+d) ≤ 1-d := by nlinarith
    have c : (1-d^2+d)*m ≤ (1-d^2+d)*((d - 16/25*d^2)*(x+m)) := by
      linarith only [a,mul_le_mul_of_nonneg_right b (mul_nonneg (sq_nonneg d) (add_pos px pm).le)]
    exact le_of_mul_le_mul_left c (by nlinarith)
  rw [mul_add,mul_one_div]
  linarith only [front,back,mul_le_mul_of_nonneg_right ld pd,pd]

/-- The two-slot result covers all entropies. For larger caches use
the binary entropy of a page versus a group of two other pages. -/
theorem ordinary_cases {p : I → ℝ} (hp : ∀ i, 0 < p i) (hn : ∑ i, p i = 1)
    {k : ℕ} (hk : 0 < k) (n : ℕ) (cases : k ≤ 2 ∨ subsetEntropy p k ≤ 2/3) :
    avg p n (LRU k) ≤ (1+subsetEntropy p k)*avg p n (OPT hk) := by
  have nn := entropy_nn p k
  have w : avg p n (OPT hk) ≤ (1+subsetEntropy p k)*avg p n (OPT hk) :=
    le_mul_of_one_le_left (off_nn hp hn hk n) (by linarith)
  by_cases one : k = 1
  · subst k; exact (av_mono p n _ _ hp one_slot).trans w
  by_cases two : k = 2
  · subst k; exact ordinary_two hp hn hk n
  by_cases room : Fintype.card I ≤ k
  · rw [show LRU k = distinct (I:=I) from funext (fit room)]
    exact (av_mono p n _ _ hp (compulsory hk)).trans w
  have big : 3 ≤ k := by omega
  have low := cases.resolve_left (by omega)
  obtain ⟨A,_,ca,old⟩ := top p univ (k-1) (by rw [card_univ];omega)
  let S := Aᶜ
  have sc : Sᶜ = A := compl_compl _
  obtain ⟨i,hi,mi⟩ := A.exists_min_image p (card_pos.mp (by omega))
  have pm : 0 < mass p S := sum_pos (fun j _ => hp j)
    (card_pos.mp (by unfold S;rw [card_compl];omega))
  let d := 9/28*subsetEntropy p k
  have pd : 0 ≤ d := mul_nonneg (by norm_num) nn
  have ld : d ≤ 3/14 := by unfold d;linarith
  have sep (a b : I) (ne : a ≠ b) (e : p b ≤ p a) : p b ≤ d*p a :=
    (div_le_iff₀ (hp a)).mp (small_ratio (div_pos (hp b) (hp a)) ((div_le_one (hp a)).mpr e)
      low (binary_value hp ne (by omega : 2 ≤ k)))
  have sm : (1-d^2)*mass p S ≤ d*p i :=
    slow_mass hp big low (by simp [S,hi]) (fun j hj => old i hi j (mem_univ _) (mem_compl.mp hj))
  let f := ∑ j ∈ A.erase i, 1/(p j+mass p S)
  have pf : 0 ≤ f := sum_nonneg fun j _ => (one_div_pos.mpr (add_pos (hp j) pm)).le
  have fac : (1-d)*f ≤ d/p i := by
    have g : (1-d)*∑ j ∈ A.erase i, 1/p j ≤ d/p i := by
      apply geometric (A.erase i) (fun j => 1/p j) pd (fun j => one_div_pos.mpr (hp j)) _ (div_nonneg pd (hp i).le)
      · intro j hj
        obtain ⟨ne,mem⟩ := mem_erase.mp hj
        rw [div_le_div_iff₀ (hp j) (hp i),one_mul]
        exact sep j i ne (mi _ mem)
      · intro a b ne e
        rw [div_le_div_iff₀ (hp b) (hp a),one_mul,one_mul] at e
        rw [← mul_div_assoc,div_le_div_iff₀ (hp b) (hp a),one_mul,mul_one]
        exact sep b a ne.symm e
    exact le_trans (mul_le_mul_of_nonneg_left (sum_le_sum (fun j _ =>
      one_div_le_one_div_of_le (hp j) (le_add_of_nonneg_right pm.le))) (by linarith)) g
  apply compare_tight S hp hn (by rw [sc];omega) hk pm n nn (by linarith)
  have t := grouped_cost pd ld (hp i) pm pf sm fac
  have e : weights p S = f+1/(p i+mass p S) := by
    unfold weights f;rw [sc,sum_erase_add _ _ hi]
  rw [e]
  have u : (7/6)*d = 3/8*subsetEntropy p k := by unfold d;ring
  rw [u] at t
  linarith only [mul_le_mul_of_nonneg_left t (show 0 ≤ 2+subsetEntropy p k by linarith),
    mul_le_mul_of_nonneg_right low nn]

end
end Lru.Price

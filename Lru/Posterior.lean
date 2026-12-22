module

public import Lru.Constant

@[expose] public section

/-!
The likelihood of the visible labels and the independent choices at
the gaps. The posterior comparison below takes visible counts and
allowed label sets at the gaps as its inputs.
-/
noncomputable section
namespace Lru.Posterior
open Finset Equiv

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
variable (c : I → ℕ) (G : J → Finset I)

def weight (q : I → ℝ) :=
  (∏ i, q i ^ c i) * ∏ j, ∑ i ∈ G j, q i

theorem prefer (a b : I) (ne : a ≠ b) (counts : c b ≤ c a)
    (gaps : ∀ j, b ∈ G j → a ∈ G j) (q : I → ℝ)
    (pos : ∀ i, 0 < q i) (h : q b ≤ q a) :
    weight c G (q ∘ swap a b) ≤ weight c G q := by
  let r := q ∘ swap a b
  have ra : r a = q b := by simp [r]
  have rb : r b = q a := by simp [r]
  have same (i) (ha : i ≠ a) (hb : i ≠ b) : r i = q i := by
    simp [r,swap_apply_of_ne_of_ne ha hb]
  have powle : q b ^ c a * q a ^ c b ≤ q a ^ c a * q b ^ c b := by
    have h1 := pow_le_pow_left₀ (pos b).le h (c a - c b)
    conv_lhs => lhs; rw [← Nat.add_sub_of_le counts, pow_add]
    conv_rhs => lhs; rw [← Nat.add_sub_of_le counts, pow_add]
    convert mul_le_mul_of_nonneg_left h1
      (mul_nonneg (pow_nonneg (pos a).le (c b)) (pow_nonneg (pos b).le (c b))) using 1 <;> ring
  have main : (∏ i, r i ^ c i) ≤ ∏ i, q i ^ c i := by
    have split (f : I → ℝ) : (∏ i, f i ^ c i) =
        (f a ^ c a * f b ^ c b) * ∏ i ∈ (univ.erase a).erase b, f i ^ c i := by
      rw [← mul_prod_erase _ _ (mem_univ a),← mul_prod_erase _ _ (mem_erase.mpr
        ⟨ne.symm,mem_univ b⟩ : b ∈ univ.erase a),mul_assoc]
    have eq : (∏ i ∈ (univ.erase a).erase b, r i ^ c i) =
        ∏ i ∈ (univ.erase a).erase b, q i ^ c i := by
      apply prod_congr rfl
      intro i hi
      simp at hi
      rw [same i hi.2 hi.1]
    rw [split r,split q,eq,ra,rb]
    exact mul_le_mul_of_nonneg_right powle
      (prod_nonneg fun i _ => pow_nonneg (pos i).le _)
  have each (j : J) : ∑ i ∈ G j, r i ≤ ∑ i ∈ G j, q i := by
    by_cases hb : b ∈ G j
    · have eq : (∑ i ∈ ((G j).erase a).erase b, r i) =
          ∑ i ∈ ((G j).erase a).erase b, q i := by
        apply sum_congr rfl
        intro i hi
        exact same i (mem_erase.mp (mem_erase.mp hi).2).1 (mem_erase.mp hi).1
      have e : b ∈ (G j).erase a := mem_erase.mpr ⟨ne.symm,hb⟩
      rw [← add_sum_erase _ r (gaps j hb),← add_sum_erase _ q (gaps j hb),
        ← add_sum_erase _ r e,← add_sum_erase _ q e,eq,ra,rb,add_left_comm]
    apply sum_le_sum
    intro i hi
    by_cases ha : i = a
    · subst i; rwa [ra]
    rw [same i ha (fun e => hb (e ▸ hi))]
  have rn (j : J) : 0 ≤ ∑ i ∈ G j, r i := sum_nonneg fun i _ => (pos _).le
  exact mul_le_mul main (prod_le_prod₀ (fun j _ => rn j) (fun j _ => each j))
    (prod_nonneg fun j _ => rn j) (prod_nonneg fun i _ => pow_nonneg (pos i).le _)

variable [Fintype (Perm I)] (p : I → ℝ)

def score (a : I) := ∑ σ : Perm I, weight c G (p ∘ σ) * p (σ a)

/-- The unnormalized posterior weight of the higher ranked label is larger. -/
theorem pair (hp : ∀ i, 0 < p i) (a b : I) (ne : a ≠ b) (counts : c b ≤ c a)
    (gaps : ∀ j, b ∈ G j → a ∈ G j) : score c G p b ≤ score c G p a := by
  let τ : Perm (Perm I) := {
    toFun := fun σ => (swap a b).trans σ
    invFun := fun σ => (swap a b).trans σ
    left_inv := by intro σ; ext i; simp
    right_inv := by intro σ; ext i; simp }
  let d (σ : Perm I) := weight c G (p ∘ σ) * (p (σ a) - p (σ b))
  have forward (σ : Perm I) (h : p (σ b) ≤ p (σ a)) : 0 ≤ d σ + d (τ σ) := by
    have r := prefer c G a b ne counts gaps (p ∘ σ) (fun _ => hp _) h
    have e : p ∘ τ σ = (p ∘ σ) ∘ swap a b := rfl
    have e1 : τ σ a = σ b := by simp [τ]
    have e2 : τ σ b = σ a := by simp [τ]
    unfold d
    rw [e,e1,e2]
    nlinarith [mul_nonneg (sub_nonneg.mpr r) (sub_nonneg.mpr h)]
  have g : 0 ≤ ∑ σ, (d σ + d (τ σ)) := by
    apply sum_nonneg
    intro σ _
    rcases le_total (p (σ b)) (p (σ a)) with h | h
    · exact forward σ h
    have e : τ (τ σ) = σ := by ext i; simp [τ]
    rw [add_comm] -- use the involution at the swapped assignment
    simpa only [e] using forward (τ σ) (by simpa [τ] using h)
  rw [sum_add_distrib,Equiv.sum_comp τ d] at g
  have h : 0 ≤ ∑ σ, d σ := by linarith
  simp only [d,mul_sub,sum_sub_distrib] at h
  exact sub_nonneg.mp h

/-- Compare the top set with any equally large set of observed pages.
The comparison is before dividing by the common positive normalizer. -/
theorem set_score (hp : ∀ i, 0 < p i) (T S : Finset I) (sz : T.card = S.card)
    (counts : ∀ a ∈ T, ∀ b ∈ S, b ∉ T → c b ≤ c a)
    (gaps : ∀ a ∈ T, ∀ b ∈ S, b ∉ T → ∀ j, b ∈ G j → a ∈ G j) :
    ∑ i ∈ S, score c G p i ≤ ∑ i ∈ T, score c G p i := by
  let f := score c G p
  let U := S ∩ T
  have us : U ⊆ S := inter_subset_left
  have ut : U ⊆ T := inter_subset_right
  have eq : (S \ U).card = (T \ U).card := by rw [card_sdiff_of_subset us,card_sdiff_of_subset ut,sz]
  rw [← sum_sdiff (f:=f) us,← sum_sdiff (f:=f) ut]
  apply add_le_add_left
  by_cases ne : (S \ U).Nonempty
  · obtain ⟨b,hb,high⟩ := exists_max_image (S \ U) f ne
    obtain ⟨bs,bu⟩ := mem_sdiff.mp hb
    have bt : b ∉ T := fun h => bu (mem_inter.mpr ⟨bs,h⟩)
    apply le_trans (sum_le_card_nsmul _ f _ high)
    rw [eq]
    apply card_nsmul_le_sum
    intro a ha
    have at' := (mem_sdiff.mp ha).1
    have diff : a ≠ b := by rintro rfl; exact bt at'
    exact pair c G p hp a b diff (counts a at' b bs bt) (gaps a at' b bs bt)
  · have e := not_nonempty_iff_eq_empty.mp ne
    rw [e,card_empty] at eq
    simp [e,card_eq_zero.mp eq.symm]

end Lru.Posterior

module

public import Lru.Bands
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

namespace Lru.Price
noncomputable section
open Finset Real Filter Topology
variable {I : Type} [DecidableEq I] [Fintype I]

/-- Sum a charge on all dyadic intervals below or above a cut.
There is no limit exchange over the distribution of requests. -/
theorem halves {v d : ℝ → ℝ} {r s T : ℝ} (pt : 0 < T) (pr : 0 ≤ r) (ps : 0 ≤ s)
    (dn : ∀ t, 0 ≤ t → 0 ≤ d t ∧ d t ≤ 2)
    (cont : ContinuousAt v 0) (lim : Tendsto v atTop (𝓝 0))
    (lo : ∀ a, 0 < a → a ≤ T → v a - v (2*a) ≤ r*(d (2*a)-d a))
    (hi : ∀ a, T ≤ a → v a - v (2*a) ≤ s*(d (2*a)-d a)) :
    v 0 ≤ r*d T + 2*s := by
  let a (n : ℕ) := T * (1/2:ℝ)^n
  let z (n : ℕ) := T * (2:ℝ)^n
  have ap (n : ℕ) : 0 < a n := by unfold a; positivity
  have ub (n : ℕ) : a n ≤ T := mul_le_of_le_one_right pt.le
    (pow_le_one₀ (by norm_num) (by norm_num))
  have lb (n : ℕ) : T ≤ z n := le_mul_of_one_le_right pt.le (one_le_pow₀ (by norm_num))
  have l (n : ℕ) : v (a n) - v T ≤ r*(d T - d (a n)) := by
    induction n with
    | zero => simp [a]
    | succ n ih =>
      have h := lo _ (ap (n+1)) (ub (n+1))
      rw [show 2*a (n+1)=a n by unfold a; rw [pow_succ]; ring] at h
      linarith
  have h (n : ℕ) : v T - v (z n) ≤ s*(d (z n)-d T) := by
    induction n with
    | zero => simp [z]
    | succ n ih =>
      have k := hi _ (lb n)
      rw [show 2*z n=z (n+1) by unfold z; rw [pow_succ]; ring] at k
      linarith
  have ta : Tendsto a atTop (𝓝 0) := by
    simpa [a] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul T
  have tz : Tendsto z atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).const_mul_atTop pt
  have c := (cont.tendsto.comp ta).sub (lim.comp tz)
  rw [sub_zero] at c
  refine le_of_tendsto c (Eventually.of_forall fun n => ?_)
  change v (a n) - v (z n) ≤ _
  linarith [l n,h n,mul_nonneg pr (dn _ (ap n).le).1,
    mul_nonneg ps (dn _ pt.le).1,mul_le_mul_of_nonneg_left (dn _ (pt.le.trans (lb n))).2 ps]

variable {p : I → ℝ} {H u : Finset I} {k : ℕ} {b r : ℝ} {f : Pay I}
theorem dyadic (hp : ∀ i, 0 < p i) (hn : ∑ i, p i = 1)
    (hb : 1 ≤ b) (group : Bands p H b) (hf : ∀ s, 0 ≤ f s) (n : ℕ)
    {a : ℝ} (ha : 0 < a) (pr : 0 ≤ r)
    (charge : ∀ t, a ≤ t → E p t f ≤ r*(t*G p H u k t)) :
    E p a (V p f n) - E p (2*a) (V p f n) ≤
      r*(L b+2)*((D p u k (2*a)+D p u k (2*a/2))-(D p u k a+D p u k (a/2))) := by
  let z := D p u k
  let F (t : ℝ) := E p t (V p f n) + r*L b * z t
  let C := r * (2 * (z (2*a)-z (a/2)))
  have fd (t : ℝ) : HasDerivAt F
      ((E p t (walks p f n)-E p t f)+r*L b*(∑ i, p i * flow p u k t i)) t :=
    (Vderiv p t f hn n).add ((Dderiv p u k t).const_mul _)
  have de : Differentiable ℝ F := fun t => (fd t).differentiableAt
  have e1 := Dmono p hp u k (a:=a/2) (b:=a) (by positivity) (by linarith)
  have e2 := Dmono p hp u k (a:=a) (b:=2*a) ha.le (by linarith)
  have low (t : ℝ) (h : t ∈ interior (Set.Icc a (2*a))) : -C/a ≤ deriv F t := by
    obtain ⟨h1,h2⟩ := Set.mem_Icc.mp (interior_subset h)
    have ht := ha.trans_le h1
    have h3 := Dmono p hp u k ht.le h2
    have h4 := Dmono p hp u k (a:=a/2) (b:=t/2) (by positivity) (by linarith)
    have price : 2 * (z t-z (t/2))/t ≤ 2 * (z (2*a)-z (a/2))/a :=
      (div_le_div_of_nonneg_right (by unfold z; linarith) ht.le).trans
        (div_le_div_of_nonneg_left (by unfold z; linarith) ha h1)
    have m := (charge t h1).trans (mul_le_mul_of_nonneg_left
      ((boundG hp hb group u k ht).trans (add_le_add le_rfl price)) pr)
    have e := Enonneg p t _ hp ht.le (walkpos p f hp hf n)
    rw [(fd t).deriv]
    unfold C
    dsimp [z] at *
    simp only [div_eq_mul_inv] at m ⊢
    linarith only [m,e]
  have m := (convex_Icc a (2*a)).mul_sub_le_image_sub_of_le_deriv de.continuous.continuousOn
    de.differentiableOn low a (by simp; linarith) (2*a) (by simp; linarith) (by linarith)
  rw [show 2*a-a=a by ring,div_mul_cancel₀ _ ha.ne'] at m
  unfold C F z at m
  rw [show 2*a/2=a by ring]
  linarith only [m,mul_nonneg (mul_nonneg pr (show 0 ≤ L b by linarith [Lpos hb]))
    (sub_nonneg.mpr e1)]

/-- The expected total contribution of all possible previous positions. -/
theorem integral_bound (hp : ∀ i, 0 < p i) (hn : ∑ i, p i = 1)
    (hb : 1 ≤ b) (group : Bands p H b) (hf : ∀ s, 0 ≤ f s) (hz : f univ = 0)
    (n : ℕ) {T q r : ℝ} (pt : 0 < T) (pq : 0 < q) (pr : 0 < r)
    (lo : ∀ t, 0 < t → E p t f ≤ q*(t*G p H u k t))
    (hi : ∀ t, T ≤ t → E p t f ≤ r*(t*G p H u k t)) :
    V p f n ∅ ≤ 2*(L b+2)*(q*D p u k T+r) := by
  have h := Lpos hb
  let d (t : ℝ) := D p u k t + D p u k (t/2)
  have dm (t : ℝ) (ht : 0 ≤ t) : 0 ≤ d t ∧ d t ≤ 2 := by
    have v := D01 p hp u k ht
    have w := D01 p hp u k (show 0 ≤ t/2 by positivity)
    unfold d; constructor <;> linarith
  have z := halves (v:=fun t => E p t (V p f n)) pt
    (show 0 ≤ q*(L b +2) by nlinarith)
    (show 0 ≤ r*(L b +2) by nlinarith) dm (Vderiv p 0 f hn n).continuousAt
    (Vzero p f hp hz n)
    (fun a ha _ => dyadic hp hn hb group hf n ha pq.le (fun t h => lo t (ha.trans_le h)))
    (fun a ha => dyadic hp hn hb group hf n (pt.trans_le ha) pr.le (fun t h => hi t (ha.trans h)))
  simp only [E,zeroB] at z
  have h' := Dmono p hp u k (a:=T/2) (b:=T) (by positivity) (by linarith)
  unfold d at z
  linarith [mul_le_mul_of_nonneg_left h' (show 0 ≤ q*(L b +2) by nlinarith)]
end
end Lru.Price

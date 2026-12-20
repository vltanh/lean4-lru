import Lru.Chord
namespace Lru.Price
noncomputable section
open Finset Real Filter Topology
variable {I : Type} [DecidableEq I] [Fintype I]

variable {p : I → ℝ} {H u : Finset I} {j : I} {θ : ℝ}
def capRate (x : ℝ) := occ x + (x-occ x)/x

theorem cap_le {x : ℝ} (px : 0 < x) : capRate x ≤ 2*occ x := by
  unfold capRate
  rw [← le_sub_iff_add_le',div_le_iff₀ px]
  unfold occ
  linarith [Lru.Entropy.exponential_price x]

theorem one_exact (hp : ∀ i, 0 < p i) (hn : ∑ i, p i = 1)
    (hk : 0 < H.card) (ht : 0 < θ) (bal : ∑ i ∈ H, y p θ i = F p H θ)
    (sub : H ⊆ u) (hj : j ∉ u) (small : ∀ i ∈ u, p j ≤ p i) (n : ℕ) :
    θ * V p (inc p H u j) n ∅ ≤ (nats p H.card+123/50)*min (p j*θ) (capRate (p j*θ)) := by
  let q := p j
  let C := nats p H.card + 123/50
  let g := inc p H u j
  let v (t : ℝ) := E p t (V p g n)
  let dv (t : ℝ) := E p t (walks p g n)-E p t g
  let w := bank p H u
  let b := slopeQ q θ
  let r := occ (q*θ)/θ
  have pq : 0 < q := hp j
  have px := mul_pos pq ht
  have pb : 0 ≤ b := slope_nn _ _
  have pc : 0 < C := by unfold C;linarith [nats_nn p H.card]
  have pr : 0 < r := div_pos (occ_pos px) ht
  have r0 : q-b*θ=r := slope_eq q ht
  have hf (s : Finset I) : 0 ≤ g s := by
    unfold g
    rw [inc_eq sub hj]
    split
    · exact sum_nonneg fun i _ => mul_nonneg (sq_nonneg _)
        (sub_nonneg.mpr (gate_mono u H.card (subset_insert i s)))
    exact le_rfl
  have hz : g univ = 0 := by simp [g,inc,pay]
  have vd (t : ℝ) : HasDerivAt v (dv t) t := Vderiv p t g hn n
  have wd (t : ℝ) : HasDerivAt w (speed p H u t) t := dBank u H t
  have dvv : Differentiable ℝ v := fun t => (vd t).differentiableAt
  have dww : Differentiable ℝ w := fun t => (wd t).differentiableAt
  have base (t a : ℝ) (pt : 0 < t) (charge : occ (q*t) ≤ a*t) :
      0 ≤ dv t + a*speed p H u t := by
    have pa : 0 ≤ a := nonneg_of_mul_nonneg_left
      ((occ_nn (mul_pos pq pt).le).trans charge) pt
    have nn : 0 ≤ G p H u H.card t :=
      sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (flow_pos p hp u H.card pt.le i)
    have e : E p t g = occ (q*t)*G p H u H.card t := by
      simp [g,inc_smooth _ sub hj,q,occ,y]
    unfold dv
    rw [e]
    linarith only [Enonneg p t _ hp pt.le (walkpos p g hp hf n),
      mul_le_mul_of_nonneg_right charge nn,mul_le_mul_of_nonneg_left (speed_ge hp u H pt) pa]
  have late : v θ + r*w θ ≤ r*C := by
    have lim := (Vzero p g hp hz n).add_const (r*C)
    rw [zero_add] at lim
    apply ge_of_tendsto lim
    filter_upwards [eventually_ge_atTop θ] with z h
    have e := rising (f:=fun t => v t+r*w t) h
      (dvv.continuous.add (continuous_const.mul dww.continuous)).continuousOn (by
        intro t lt _;exact ⟨_,(vd t).add ((wd t).const_mul _),
          base t r (ht.trans lt) (after_cut ht lt.le q)⟩)
    have m : w z ≤ C := (bank_le hp u H (ht.le.trans h)).trans
      (mul_le_of_le_one_right pc.le (D01 p hp u H.card (ht.le.trans h)).2)
    exact e.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left m pr.le))
  let A := exp (q*θ)-1
  have pa : 0 < A := sub_pos.mpr (one_lt_exp_iff.mpr px)
  let z := b*C / (A*q)
  have early := rising (f:=fun t => v t+(q-b*t)*w t + z*exp (q*t)) ht.le
    (by have := dvv.continuous;have := dww.continuous;fun_prop) (by
      intro t pt lt
      have d := hasDerivAt_id' t
      refine ⟨_,((vd t).add ((((d.const_mul b).const_sub q).mul (wd t)))).add
        (((d.const_mul q).exp).const_mul z),?_⟩
      have e : w t ≤ C * (exp (q*t)/A) := (bank_le hp u H pt.le).trans
        (mul_le_mul_of_nonneg_left (early_prob hp ht bal sub hj small pt.le lt.le) pc.le)
      have x : b*(C*(exp (q*t)/A)) = z*(exp (q*t)*q) := by unfold z;field_simp;ring
      linarith only [base t _ pt (before_cut pq pt lt.le),mul_le_mul_of_nonneg_left e pb,x])
  have init : v 0 = V p (inc p H u j) n ∅ := zeroB ..
  have start : w 0 = 0 := bank_zero u H hk
  dsimp only at early
  rw [start,mul_zero,mul_zero,exp_zero,mul_one,r0,init] at early
  have coeff : θ*(r*C+z*(exp (q*θ)-1)) = C*capRate (q*θ) := by
    change θ*(r*C+z*A)=_
    unfold z b slopeQ r capRate
    field_simp;ring
  change θ*_ ≤ C*min (q*θ) (capRate (q*θ))
  rw [mul_min_of_nonneg _ _ pc.le]
  refine le_min ?_ ?_
  · have always : v 0 ≤ q*C := by
      have lim := (Vzero p g hp hz n).add_const (q*C)
      rw [zero_add] at lim
      apply ge_of_tendsto lim
      filter_upwards [eventually_ge_atTop (0:ℝ)] with y hy
      have e := rising (f:=fun t => v t+q*w t) hy
        (dvv.continuous.add (continuous_const.mul dww.continuous)).continuousOn (by
          intro t lt _;exact ⟨_,(vd t).add ((wd t).const_mul _),base t q lt (occ_le _)⟩)
      have m : w y ≤ C := (bank_le hp u H hy).trans
        (mul_le_of_le_one_right pc.le (D01 p hp u H.card hy).2)
      dsimp only at e
      rw [start,mul_zero,add_zero] at e
      exact e.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left m pq.le))
    rw [← init]
    linarith only [mul_le_mul_of_nonneg_left always ht.le]
  rw [← coeff]
  exact mul_le_mul_of_nonneg_left (by linarith only [early,late]) ht.le
end
end Lru.Price

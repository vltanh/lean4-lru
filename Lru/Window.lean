module

public import Lru.Crowding
public import Lru.Affine

@[expose] public section

namespace Lru.Price
noncomputable section
open Finset Real Filter Topology
variable {I : Type} [DecidableEq I] [Fintype I]

/- Rational witnesses for the bounds on the two least likely head pages
and the remaining pages. -/
def upperExp (x : ℝ) := 1/(1-x/128)^128
theorem upper_exp {x : ℝ} (lt : x < 128) : exp x ≤ upperExp x := by
  have p : 0 < 1-x/128 := by linarith
  have h := pow_le_pow_left₀ p.le
    (show 1-x/128 ≤ exp (-x/128) by linarith [add_one_le_exp (-x/128)]) 128
  rw [← exp_natCast_mul,show (↑(128:ℕ):ℝ)*(-x/128) = -x by norm_num;ring,exp_neg,← one_div] at h
  unfold upperExp
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact (le_div_iff₀ (exp_pos x)).mp h

theorem space_cert {m a b : ℝ} (c : ℝ) (pb : 1 < b) (pc : 0 < c)
    (eb : b ≤ (1+c*(1-1/b)/128)^128)
    (lt : a+c-1 < 128) (ec : upperExp (a+c-1) < m*c) : spacing m a b := by
  have u : 0 ≤ 1-1/b := sub_nonneg.mpr ((div_le_one (by linarith only [pb])).mpr pb.le)
  exact Or.inr ⟨pb,c,pc,eb.trans (exp_floor (mul_nonneg pc.le u)),(upper_exp lt).trans_lt ec⟩

def poly (x : ℝ) := 1+x/2+x^2/12
def unitBill (a x : ℝ) := x+(a+123/50)*min x (capRate x)

theorem price_poly {x X a h : ℝ} (px : 0 < x) (le : x ≤ X) (pa : 0 ≤ a)
    (cert : poly X + (a+123/50)*min (poly X) (3/2+X/12) ≤ 3*(1+h)) :
    unitBill a x ≤ 3*(1+h)*occ x := by
  have u := pade px.le
  have g : x ≤ poly X * occ x := u.trans (mul_le_mul_of_nonneg_right
    (by unfold poly;linarith only [le,pow_le_pow_left₀ px.le le 2]) (occ_pos px).le)
  have d : capRate x ≤ (3/2+x/12)*occ x := by
    unfold capRate;rw [← le_sub_iff_add_le',div_le_iff₀ px];linarith only [u]
  have b : min x (capRate x) ≤ min (poly X) (3/2+X/12) * occ x := by
    rw [min_mul_of_nonneg _ _ (occ_pos px).le]
    exact min_le_min g (d.trans (mul_le_mul_of_nonneg_right (by linarith) (occ_pos px).le))
  apply le_trans _ (mul_le_mul_of_nonneg_right cert (occ_pos px).le)
  rw [add_mul,mul_assoc]
  exact add_le_add g (mul_le_mul_of_nonneg_left b (by linarith))

structure Window (l h X b c d : ℝ) : Prop where
  px : 0 < X
  high : 7/10*h < 128
  b2 : spacing 2 (7/10*h) b
  b3 : spacing 3 (7/10*h) c
  b4 : spacing 4 (7/10*h) d
  cost : upperExp (-X)+upperExp (-(b*X))+upperExp (-(c*X))+
    upperExp (7/10*h)*(1+1/(d*X))*upperExp (-(d*X)) ≤ 1
  price : poly X + (7/10*l+123/50)*min (poly X) (3/2+X/12) ≤ 3*(1+l)
  slope : 7/10 * min (poly X) (3/2+X/12) ≤ 3

variable {p : I → ℝ} (hp : ∀ i, 0 < p i) {H : Finset I} {θ : ℝ} {j : I}
include hp in
theorem test_price (hk : 4 ≤ H.card) (pt : 0 < θ)
    (bal : ∑ i ∈ H, y p θ i = F p H θ) (hj : j ∉ H) (order : ∀ i ∈ H, p j ≤ p i)
    {l h X b c d : ℝ} (bounds : Window l h X b c d)
    (lo : l ≤ subsetEntropy p H.card) (hi : subsetEntropy p H.card ≤ h) :
    unitBill (nats p H.card) (p j*θ) ≤ 3*(1+subsetEntropy p H.card)*occ (p j*θ) := by
  obtain ⟨px,high,b2,b3,b4,cost,price,slope⟩ := bounds
  have e : nats p H.card ≤ 7/10*subsetEntropy p H.card := by
    unfold nats;rw [mul_comm]; exact mul_le_mul_of_nonneg_right log_two_ub (entropy_nn _ _)
  have pb := spacing_pos b2
  have pc := spacing_pos b3
  have pd := spacing_pos b4
  have u := tail_window hp hk pt bal hj order (by linarith only [e,hi] : nats p H.card ≤ 7/10*h)
    b2 b3 b4 px (by
      have b0 : -(b*X)<128 := by linarith only [mul_pos pb px]
      have c0 : -(c*X)<128 := by linarith only [mul_pos pc px]
      have d0 : -(d*X)<128 := by linarith only [mul_pos pd px]
      have y := upper_exp high
      apply le_trans _ cost
      exact add_le_add (add_le_add (add_le_add (upper_exp (by linarith only [px])) (upper_exp b0)) (upper_exp c0))
        (mul_le_mul (mul_le_mul_of_nonneg_right y (by positivity)) (upper_exp d0)
          (exp_pos _).le (mul_nonneg ((exp_pos _).le.trans y) (by positivity))))
  apply price_poly (mul_pos (hp _) pt) u (nats_nn _ _)
  have nn : 0 ≤ min (poly X) (3/2+X/12) := le_min (by unfold poly;positivity) (by positivity)
  linarith only [price,mul_le_mul_of_nonneg_right e nn,
    mul_le_mul_of_nonneg_right slope (sub_nonneg.mpr lo)]

end
end Lru.Price

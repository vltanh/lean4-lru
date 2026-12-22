module

public import Lru.Credit

@[expose] public section

namespace Lru.Price
noncomputable section
open Finset Real Filter Topology
variable {I : Type} [DecidableEq I] [Fintype I]

theorem chord_log {b c x : ℝ} (pb : 1 < b) (lb : 1 ≤ x) (ub : x ≤ b)
    (e : b ≤ exp (c*(1-1/b))) : log x ≤ c*(1-1/x) := by
  have px : 0 < x := by linarith
  have pp : 0 < b := by linarith
  let t := (1-1/x)/(1-1/b)
  have pd : 0 < 1-1/b := sub_pos.mpr ((div_lt_one pp).mpr pb)
  have nn : 0 ≤ t := div_nonneg (sub_nonneg.mpr ((div_le_one px).mpr lb)) pd.le
  have le : t ≤ 1 := (div_le_one pd).mpr (sub_le_sub_left (one_div_le_one_div_of_le px ub) _)
  have et : t*(1-1/b)=1-1/x := div_mul_cancel₀ _ pd.ne'
  have h := exp_chord nn le (-log b)
  rw [exp_neg,exp_log pp,← one_div,mul_neg,exp_neg] at h
  have l : (exp (t*log b))⁻¹ ≤ 1/x := by linarith
  rw [← inv_eq_one_div,inv_le_inv₀ (exp_pos _) px] at l
  have d := (log_le_iff_le_exp px).mpr l
  linarith only [d, mul_le_mul_of_nonneg_left ((log_le_iff_le_exp pp).mpr e) nn,
    congrArg (fun z => c*z) et]

variable {p : I → ℝ} (hp : ∀ i, 0 < p i)
omit [DecidableEq I] in
include hp in
theorem entropy_band {s : Finset I} {k : ℕ} (le : s.card ≤ k) (ne : s.Nonempty)
    {q b c : ℝ} (pq : 0 < q) (pb : 1 < b) (pc : 0 < c)
    (e : b ≤ exp (c*(1-1/b))) (lo : ∀ i ∈ s, q ≤ p i) (up : ∀ i ∈ s, p i ≤ b*q) :
    (s.card:ℝ)*c ≤ exp (nats p k+c-1) := by
  let z := ∑ i ∈ s, p i
  have pz : 0 < z := sum_pos (fun i _ => hp i) ne
  let m := (s.card:ℝ)
  have pm : 0 < m := Nat.cast_pos.mpr (card_pos.mpr ne)
  have ub := (div_le_iff₀ (log_pos (by norm_num : (1:ℝ)<2))).mp (entropy_le p le)
  change (∑ i ∈ s, p i/z*(-log (p i/z))) ≤ nats p k at ub
  have term (i : I) (hi : i ∈ s) :
      p i/z*log (z/q) - c*(p i/z - q/z) ≤ p i/z*(-log (p i/z)) := by
    have pi := hp i
    have g := chord_log pb ((one_le_div pq).mpr (lo i hi)) ((div_le_iff₀ pq).mpr (up i hi)) e
    have a := mul_le_mul_of_nonneg_left g (div_pos pi pz).le
    rw [log_div pi.ne' pq.ne'] at a
    rw [log_div pz.ne' pq.ne',log_div pi.ne' pz.ne']
    have d : p i/z * (1/(p i/q)) = q/z := by field_simp
    linarith only [a,congrArg (fun x => c*x) d]
  have h := (sum_le_sum term).trans ub
  have n : ∑ i ∈ s, p i/z = 1 := by
    simp only [div_eq_mul_inv,← sum_mul];exact mul_inv_cancel₀ pz.ne'
  rw [sum_sub_distrib,← sum_mul,← mul_sum,sum_sub_distrib,n,sum_const,nsmul_eq_mul,one_mul] at h
  have l := log_le_sub_one_of_pos (show 0 < m*c/(z/q) by positivity)
  rw [log_div (by positivity) (by positivity)] at l
  have d : m*c/(z/q)=c*(m*(q/z)) := by field_simp
  rw [d] at l
  apply (log_le_iff_le_exp (show 0 < m*c by positivity)).mp
  unfold m at *
  linarith only [l,h]

omit [DecidableEq I] in
include hp in
theorem missing_part {H : Finset I} {θ : ℝ} {k : ℕ} (size : H.card ≤ k) (pt : 0 < θ) (hk : 0 < H.card) {u : ℝ} (pu : 0 < u)
    (low : ∀ i ∈ H, u ≤ p i*θ) :
    ∑ i ∈ H, y p θ i ≤ exp (nats p k) * (1+1/u) * exp (-u) := by
  let f (i : I) := p i*θ
  let c := exp (nats p k)
  have mass (s : Finset I) (sub : s ⊆ H) (x : ℝ) (px : 0 ≤ x) (le : ∀ i ∈ s, f i ≤ x) :
      ∑ i ∈ s, f i ≤ c*x := by
    have e := mass_bound hp s ((card_le_card sub).trans size) (show 0 ≤ x/θ by positivity)
      (fun i hi => (le_div_iff₀ pt).mpr (le i hi))
    unfold f
    rw [← sum_mul]
    have q := mul_le_mul_of_nonneg_right e pt.le
    rwa [mul_assoc,div_mul_cancel₀ _ pt.ne'] at q
  obtain ⟨j,hj,ub⟩ := H.exists_max_image f (card_pos.mp hk)
  have hc : 0 < c := exp_pos _
  have w := decay_from f H hc.le pu.le low mass (low _ hj) ub
  have z := mul_le_mul_of_nonneg_right (mass H (Subset.refl _) _ (pu.le.trans (low _ hj)) ub)
    (exp_pos (-f j)).le
  apply le_of_mul_le_mul_left _ pu
  rw [mul_sum]
  apply (sum_le_sum (s:=H) (f:=fun i => u*y p θ i) (g:=fun i => f i*exp (-f i)) (fun i hi =>
    by rw [show y p θ i = exp (-f i) by simp [f,y]]
       exact mul_le_mul_of_nonneg_right (low i hi) (exp_pos _).le)).trans
  change _ ≤ u*(c*(1+1/u)*exp (-u))
  rw [show u*(c*(1+1/u)*exp (-u))=c*((u+1)*exp (-u)) by field_simp]
  linarith only [w,z,mul_pos hc (exp_pos (-f j))]

/-- A pair of scalar inequalities excludes m probabilities within factor b.
The alternative b=1 uses just the ordering, without an exclusion. -/
def spacing (m a b : ℝ) : Prop :=
  b=1 ∨ (1 < b ∧ ∃ c : ℝ, 0 < c ∧ b ≤ exp (c*(1-1/b)) ∧ exp (a+c-1) < m*c)

theorem spacing_pos {m a b : ℝ} (e : spacing m a b) : 0 < b := by
  rcases e with rfl | ⟨h,_⟩ <;> linarith

omit [DecidableEq I] in
include hp in
theorem separated_top {s : Finset I} {k : ℕ} (le : s.card ≤ k) {q a b v : ℝ}
    (pq : 0 < q) (lo : ∀ i ∈ s, q ≤ p i) (up : ∀ i ∈ s, p i ≤ v)
    (base : q ≤ v) (bound : nats p k ≤ a) (cert : spacing s.card a b) :
    b*q ≤ v := by
  rcases cert with rfl|⟨pb,c,pc,eb,ec⟩
  · simpa using base
  by_contra! h
  have nz : s.Nonempty := by
    apply card_pos.mp
    exact Nat.cast_pos (α:=ℝ) |>.mp (pos_of_mul_pos_left ((exp_pos _).trans ec) pc.le)
  have d := entropy_band hp le nz pq pb pc eb lo (fun i hi => (up i hi).trans h.le)
  exact (not_le.mpr ec) (d.trans (exp_le_exp.mpr (by linarith)))

variable {H : Finset I} {θ : ℝ} {j : I}
include hp in
theorem tail_window (hk : 4 ≤ H.card) (pt : 0 < θ)
    (bal : ∑ i ∈ H, y p θ i = F p H θ) (hj : j ∉ H) (order : ∀ i ∈ H, p j ≤ p i)
    {a b c d X : ℝ} (bound : nats p H.card ≤ a)
    (b2 : spacing 2 a b) (b3 : spacing 3 a c) (b4 : spacing 4 a d)
    (px : 0 < X)
    (cost : exp (-X)+exp (-(b*X))+exp (-(c*X))+exp a*(1+1/(d*X))*exp (-(d*X)) ≤ 1) :
    p j*θ ≤ X := by
  by_contra! h
  obtain ⟨l,hl,ml⟩ := H.exists_min_image p (card_pos.mp (by omega))
  have cl := card_erase_of_mem hl
  obtain ⟨r,hr,mr⟩ := (H.erase l).exists_min_image p (card_pos.mp (by omega))
  have cr := card_erase_of_mem hr
  have ir := (mem_erase.mp hr).2
  have lr := (mem_erase.mp hr).1
  have jl : j ≠ l := by rintro rfl; contradiction
  have jr : j ≠ r := by rintro rfl; contradiction
  have vb : b*p j ≤ p l := by
    have n : (insert j ({l}:Finset I)).card = 2 := by simp [jl]
    apply separated_top hp (show (insert j ({l}:Finset I)).card ≤ H.card by omega)
      (hp j) _ _ (order _ hl) bound (by rw [n];norm_num;exact b2)
    · simp [order l hl]
    · simp [order l hl]
  have vc : c*p j ≤ p r := by
    have n : (insert j ({r,l}:Finset I)).card = 3 := by simp [jl,jr,lr]
    apply separated_top hp (show (insert j ({r,l}:Finset I)).card ≤ H.card by omega)
      (hp j) _ _ (order _ ir) bound (by rw [n];norm_num;exact b3)
    · simp [order l hl,order r ir]
    · simp [order r ir,ml r ir]
  have vd (i : I) (hi : i ∈ (H.erase l).erase r) : d*p j ≤ p i := by
    obtain ⟨nr,ii⟩ := mem_erase.mp hi
    obtain ⟨nl,im⟩ := mem_erase.mp ii
    have ji : j ≠ i := by rintro rfl;contradiction
    have n : (insert j ({i,r,l}:Finset I)).card = 4 := by simp [ji,jr,jl,nr,nl,lr]
    apply separated_top hp (show (insert j ({i,r,l}:Finset I)).card ≤ H.card by omega)
      (hp j) _ _ (order _ im) bound (by rw [n];norm_num;exact b4)
    · simp [order l hl,order r ir,order i im]
    · simp [order i im,ml i im,mr i ii]
  have low (t : ℝ) (pos : 0 < t) (i : I) (le : t*p j ≤ p i) : t*X ≤ p i*θ := by
    linarith only [mul_le_mul_of_nonneg_left h.le pos.le,mul_le_mul_of_nonneg_right le pt.le]
  have p4 := spacing_pos b4
  have m := missing_part hp (show ((H.erase l).erase r).card ≤ H.card by omega)
    pt (by omega) (mul_pos p4 px) (fun i hi => low d p4 i (vd i hi))
  have u : occ (p j*θ) ≤ ∑ i ∈ H, y p θ i := by
    rw [bal];simpa [occ,y] using piece hp pt hj
  rw [← sum_erase_add _ _ hl,← sum_erase_add _ _ hr] at u
  have gl : y p θ l ≤ exp (-(b*X)) := exp_le_exp.mpr (by linarith [low b (spacing_pos b2) l vb])
  have gr : y p θ r ≤ exp (-(c*X)) := exp_le_exp.mpr (by linarith [low c (spacing_pos b3) r vc])
  have q := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (exp_le_exp.mpr bound)
     (show 0 ≤ 1+1/(d*X) by positivity)) (exp_pos (-(d*X))).le
  unfold occ at u
  linarith only [u,m,gl,gr,q,cost,exp_lt_exp.mpr (neg_lt_neg h)]

end
end Lru.Price

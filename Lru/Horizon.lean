module

public import Lru.Offline

@[expose] public section

namespace Lru.Price
noncomputable section
open Finset Real Filter Topology
variable {I : Type} [DecidableEq I] [Fintype I]

variable {p : I → ℝ} (hp : ∀ i, 0 < p i) (hn : ∑ i, p i = 1)
def seen (i : I) (w : List I) : ℝ := if i ∈ w then 1 else 0

include hn in
theorem av_seen (i : I) (n : ℕ) : avg p n (seen i) = 1-(1-p i)^n := by
  induction n with
  | zero => simp [avg,seen]
  | succ n ih =>
    have a (j : I) : avg p n (fun w => seen i (j::w)) =
        if j=i then 1 else 1-(1-p i)^n := by
      by_cases h : j=i
      · subst j;simpa [seen] using av_const p n hn 1
      simpa [seen,h,Ne.symm h] using! ih
    rw [avg,← sum_erase_add _ _ (mem_univ i)]
    have b : (∑ j ∈ univ.erase i, p j * avg p n (fun w => seen i (j::w))) =
        ∑ j ∈ univ.erase i, p j * (1-(1-p i)^n) :=
      sum_congr rfl fun j hj => by rw [a,ite_eq_right (mem_erase.mp hj).1]
    rw [b,← sum_mul,sum_erase_eq_sub (mem_univ i),hn,a,ite_eq_left rfl,pow_succ]
    ring

include hp hn in
theorem distinct_lower (d : ℕ) {θ : ℝ} (ht : θ ≤ d) :
    ∑ i, (1-y p θ i) ≤ avg p d distinct := by
  have e : distinct = fun w : List I => ∑ i, seen i w := by
    funext w
    have h : univ.filter (fun i => i ∈ w) = w.toFinset := by ext; simp
    simp only [distinct,seen,← sum_filter,h,sum_const,nsmul_eq_mul,mul_one]
  rw [e,av_sum]
  apply sum_le_sum
  intro i _
  rw [av_seen hn]
  apply sub_le_sub_left
  have r : p i ≤ 1 := (single_le_sum (f:=p) (fun i _ => (hp i).le) (mem_univ i)).trans hn.le
  apply (pow_le_pow_left₀ (sub_nonneg.mpr r) (show 1-p i ≤ exp (-p i) by
    linarith [add_one_le_exp (-p i)]) d).trans
  rw [← exp_natCast_mul,mul_comm]
  exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left ht (neg_nonpos.mpr (hp i).le))

include hp hn in
theorem balance (H : Finset I) (hk : 0 < H.card) (room : H.card < Fintype.card I) :
    ∃ θ : ℝ, 1 ≤ θ ∧ ∑ i ∈ H, y p θ i = F p H θ := by
  let g (t : ℝ) := ∑ i, (1-y p t i)
  have lim : Tendsto g atTop (𝓝 (Fintype.card I : ℝ)) := by
    have a (i : I) : Tendsto (fun t => 1-y p t i) atTop (𝓝 1) := by
      have v : Tendsto (fun t => y p t i) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr (hp i)))
      simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub v
    simpa [g] using tendsto_finsetSum univ (fun i _ => a i)
  have small : g 1 ≤ (H.card:ℝ) := by
    have h : g 1 ≤ ∑ i, p i := sum_le_sum fun i _ => by
      unfold y; rw [mul_one]; linarith [add_one_le_exp (-p i)]
    exact h.trans (hn.le.trans (by exact_mod_cast hk))
  obtain ⟨T,big,hT⟩ := ((lim.eventually_const_le
    (show (H.card:ℝ) < Fintype.card I by exact_mod_cast room)).and (eventually_ge_atTop 1)).exists
  have cg : Continuous g := by
    unfold g y
    exact continuous_finsetSum _ fun i _ => continuous_const.sub
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  obtain ⟨t,ht,eq⟩ := intermediate_value_Icc hT cg.continuousOn
    (show (H.card:ℝ) ∈ Set.Icc (g 1) (g T) from ⟨small,big⟩)
  refine ⟨t,ht.1,?_⟩
  unfold g at eq
  rw [← sum_add_sum_compl H,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one] at eq
  unfold F; linarith

include hp hn in
theorem long_block {H : Finset I} (hk : 0 < H.card)
    (order : ∀ i ∈ H, ∀ j ∉ H, p j ≤ p i)
    {θ : ℝ} (pt : 0 < θ) (bal : ∑ i ∈ H, y p θ i = F p H θ)
    (d : ℕ) (hd : 2*θ ≤ d) :
    F p H θ + H.card ≤ avg p d distinct := by
  obtain ⟨a,ha,hmin⟩ := H.exists_min_image p (card_pos.mp hk)
  have dec (i j : I) (le : p j ≤ p i) : y p θ i ≤ y p θ j :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg le) pt.le)
  have e := Lru.Entropy.block H Hᶜ (y p θ) (y p θ a)
    (fun i => ⟨(y01 p hp pt.le i).1.le,(y01 p hp pt.le i).2⟩)
    (fun i hi => dec i a (hmin i hi))
    (fun j hj => dec a j (order a ha j (mem_compl.mp hj))) bal
  have t := distinct_lower hp hn d hd
  have h (i : I) : y p (2*θ) i = y p θ i ^ 2 := by
    unfold y; rw [sq,← exp_add];congr 1;ring
  simp only [h] at t
  rw [← sum_add_sum_compl H] at t
  unfold F;linarith

include hp hn in
theorem off_nn {k : ℕ} (hk : 0 < k) (n : ℕ) : 0 ≤ avg p n (OPT hk) := by
  rw [← av_const p n hn 0]
  exact av_mono p n _ _ hp fun w => (show 0 ≤ distinct w by unfold distinct; positivity).trans
    (compulsory hk w)

include hp hn in
theorem horizon {k : ℕ} (hk : 0 < k) {d : ℕ} (pd : 0 < d) {x : ℝ} (px : 0 ≤ x)
    (long : x + (k:ℝ) ≤ avg p d distinct) (n : ℕ) :
    (n:ℝ)*x ≤ 2*d*avg p n (OPT hk) := by
  have non := off_nn hp hn hk n
  have pd' : 0 < (d:ℝ) := by exact_mod_cast pd
  by_cases big : d ≤ n
  · have h (i r : ℕ) : (i:ℝ)*x ≤ avg p (r+d*i) (OPT hk) := by
      induction i with
      | zero => simpa using off_nn hp hn hk r
      | succ i ih =>
        rw [show r+d*(i+1)=d+(r+d*i) by ring]
        push_cast
        linarith [block_avg hp hn hk d (r+d*i)]
    have w := h (n/d) (n%d)
    rw [Nat.mod_add_div] at w
    have q : (1:ℝ) ≤ (n/d:ℕ) := by exact_mod_cast Nat.div_pos big pd
    have t : (n:ℝ) < d*((n/d:ℕ):ℝ)+d := by
      have g := Nat.lt_mul_div_succ n pd
      rw [Nat.mul_add,Nat.mul_one] at g;exact_mod_cast g
    have u : (n:ℝ) ≤ 2*d*(n/d:ℕ) := by linarith [mul_le_mul_of_nonneg_left q pd'.le]
    apply (mul_le_mul_of_nonneg_right u px).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left w (by positivity)
  by_cases nz : n=0
  · subst n;simpa using mul_nonneg (show (0:ℝ) ≤ 2*d by positivity) non
  have pn : 0 < n := by omega
  have h (i : ℕ) : avg p (n*i) distinct ≤ (i:ℝ)*avg p n (OPT hk) := by
    induction i with
    | zero => simp [avg,distinct]
    | succ i ih =>
      rw [Nat.mul_succ]
      push_cast
      linarith [distinct_avg hp hn (n*i) n,av_mono p n _ _ hp (compulsory hk)]
  have l := (dist_mono hp hn (Nat.lt_mul_div_succ d pn).le).trans (h _)
  have v : (n:ℝ)*((d/n:ℕ)+1:ℝ) ≤ 2*d := by
    have e : (n:ℝ)*(d/n:ℕ) ≤ d := by exact_mod_cast Nat.mul_div_le d n
    have u : (n:ℝ) ≤ d := by exact_mod_cast le_of_not_ge big
    linarith
  have c : x ≤ ((d/n:ℕ)+1:ℝ)*avg p n (OPT hk) := by
    push_cast at l;linarith [Nat.cast_nonneg (α:=ℝ) k]
  apply (mul_le_mul_of_nonneg_left c (by positivity : 0 ≤ (n:ℝ))).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right v non
end
end Lru.Price

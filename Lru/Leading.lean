module

public import Lru.Elastic

@[expose] public section

namespace Lru.Price
noncomputable section
open Finset Real Filter Topology
variable {I : Type} [DecidableEq I] [Fintype I]

theorem moderate_bound {m x u a : ℝ} (px : 0 < x) (pa : 0 ≤ a) (pm : 0 < m) (low : x ≤ u)
    (slope : m*(3/2+u/12) ≤ 7/2) (offset : m*(poly u+123/50*(3/2+u/12)) ≤ 16) :
    m*unitBill a x ≤ (16+7/2*a)*occ x := by
  have z := pade px.le
  have p : x ≤ poly u * occ x := z.trans (mul_le_mul_of_nonneg_right
    (by unfold poly;linarith only [low,pow_le_pow_left₀ px.le low 2]) (occ_pos px).le)
  have d : capRate x ≤ (3/2+x/12)*occ x := by
    unfold capRate;rw [← le_sub_iff_add_le',div_le_iff₀ px];linarith only [z]
  have b : min x (capRate x) ≤ (3/2+u/12)*occ x := (min_le_right _ _).trans
    (d.trans (mul_le_mul_of_nonneg_right (by linarith) (occ_pos px).le))
  have g : m*(poly u+(a+123/50)*(3/2+u/12)) ≤ 16+7/2*a :=
    by linarith only [offset,mul_le_mul_of_nonneg_right slope pa]
  apply le_trans _ (mul_le_mul_of_nonneg_right g (occ_pos px).le)
  rw [mul_assoc,add_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (add_le_add p
    (mul_le_mul_of_nonneg_left b (by positivity))) pm.le

theorem linear_bound {m x u a : ℝ} (px : 0 < x) (pa : 0 ≤ a) (pm : 0 < m) (low : x ≤ u)
    (cap : x ≤ a+27/25) (ma : 7/6 ≤ m) (mb : m ≤ 7/4)
    (check : m*(u+123/25)+(2*m-7/2)*(u-27/25) ≤ 16) :
    m*unitBill a x ≤ (16+7/2*a)*occ x := by
  have w : m*(x+2*(a+123/50)) ≤ 16+7/2*a := by
    linarith only [check,mul_le_mul_of_nonneg_left low (show 0 ≤ 3*m-7/2 by linarith),
      mul_le_mul_of_nonpos_left cap (show 2*m-7/2 ≤ 0 by linarith)]
  apply (mul_le_mul_of_nonneg_left (joint px (by linarith : 2 ≤ a+123/50)) pm.le).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right w (occ_pos px).le

variable {p : I → ℝ} (hp : ∀ i, 0 < p i) (hn : ∑ i, p i = 1)
    {H : Finset I} {θ : ℝ}

include hp hn in
theorem use_cut (hk : 0 < H.card) (n : ℕ)
    (pt : 0 < θ) (bal : ∑ i ∈ H, y p θ i = F p H θ)
    (order : ∀ i ∈ H, ∀ j ∉ H, p j ≤ p i)
    {v u : ℝ} (head : ∀ i ∈ H, v ≤ p i*θ) (tail : ∀ i ∉ H, p i*θ ≤ v)
    {d m : ℝ} (pu : 0 < u) (pd : 0 < d) (pm : 0 < m)
    (lo : u ≤ v)
    (good : 1+d ≤ m*(1-upperExp (-(u*d))))
    (ok : ∀ x : ℝ, 0 < x → x ≤ v → x ≤ nats p H.card+27/25 →
        m*unitBill (nats p H.card) x ≤ (16+7/2*nats p H.card)*occ x) :
    avg p n (LRU H.card) ≤ (16+7/2*nats p H.card)*avg p n (OPT hk) := by
  have b := elastic_block hp hn hk n pt bal pu pd pm (fun i hi => lo.trans (head i hi)) good
  apply compare_multiplier hp hn hk n pt bal order pm (by linarith [nats_nn p H.card]) b
  exact fun i hi => ok _ (mul_pos (hp i) pt) (tail i hi)
    (log_location hp hk pt bal hi (fun j hj => order j hj i hi))

include hp hn in
theorem ordinary_leading {k : ℕ} (hk : 0 < k) (n : ℕ) :
    avg p n (LRU k) ≤ (16+7/2*(subsetEntropy p k*log 2))*avg p n (OPT hk) := by
  change _ ≤ (16+7/2*nats p k)*_
  have pa := nats_nn p k
  by_cases room : Fintype.card I ≤ k
  · rw [show LRU k = distinct (I:=I) from funext (fit room)]
    exact (av_mono p n _ _ hp (compulsory hk)).trans
      (le_mul_of_one_le_left (off_nn hp hn hk n) (by linarith))
  obtain ⟨H,_,hc,old⟩ := top p univ k (by rw [card_univ];omega)
  subst k
  have order (i : I) (hi : i ∈ H) (j : I) (hj : j ∉ H) := old i hi j (mem_univ _) hj
  obtain ⟨θ,hθ,bal⟩ := balance hp hn H hk (by omega)
  have pt : 0 < θ := by linarith
  obtain ⟨z,hz,least⟩ := H.exists_min_image p (card_pos.mp hk)
  let v := p z*θ
  have head (i : I) (hi : i ∈ H) : v ≤ p i*θ := mul_le_mul_of_nonneg_right (least i hi) pt.le
  have tail (i : I) (hi : i ∉ H) : p i*θ ≤ v := mul_le_mul_of_nonneg_right (order z hz i hi) pt.le
  rcases le_total v (300/100) with start|rStart
  · apply compare_multiplier hp hn hk n pt bal order (by norm_num : (0:ℝ)<2) (by linarith)
      (credit_offline hp hn hk n order pt bal)
    exact fun i hi => moderate_bound (mul_pos (hp i) pt) pa (by norm_num)
      ((tail i hi).trans start) (by norm_num) (by norm_num [poly])
  rcases le_total v (355/100) with t0|r0
  · apply use_cut hp hn hk n pt bal order head tail (u:=300/100) (d:=1/2) (m:=1936/1000)
      (by norm_num) (by norm_num) (by norm_num) rStart (by norm_num [upperExp])
    intro x px le cap
    exact moderate_bound px pa (by norm_num) (le.trans t0) (by norm_num) (by norm_num [poly])
  rcases le_total v (395/100) with t1|r1
  · apply use_cut hp hn hk n pt bal order head tail (u:=355/100) (d:=1/2) (m:=1811/1000)
      (by norm_num) (by norm_num) (by norm_num) r0 (by norm_num [upperExp])
    intro x px le cap
    exact moderate_bound px pa (by norm_num) (le.trans t1) (by norm_num) (by norm_num [poly])
  rcases le_total v (425/100) with t2|r2
  · apply use_cut hp hn hk n pt bal order head tail (u:=395/100) (d:=1/2) (m:=1746/1000)
      (by norm_num) (by norm_num) (by norm_num) r1 (by norm_num [upperExp])
    intro x px le cap
    exact linear_bound px pa (by norm_num) (le.trans t2) cap (by norm_num) (by norm_num) (by norm_num)
  rcases le_total v (460/100) with t3|r3
  · apply use_cut hp hn hk n pt bal order head tail (u:=425/100) (d:=1/2) (m:=1708/1000)
      (by norm_num) (by norm_num) (by norm_num) r2 (by norm_num [upperExp])
    intro x px le cap
    exact linear_bound px pa (by norm_num) (le.trans t3) cap (by norm_num) (by norm_num) (by norm_num)
  rcases le_total v (500/100) with t4|r4
  · apply use_cut hp hn hk n pt bal order head tail (u:=460/100) (d:=1/2) (m:=1671/1000)
      (by norm_num) (by norm_num) (by norm_num) r3 (by norm_num [upperExp])
    intro x px le cap
    exact linear_bound px pa (by norm_num) (le.trans t4) cap (by norm_num) (by norm_num) (by norm_num)
  rcases le_total v (540/100) with t5|r5
  · apply use_cut hp hn hk n pt bal order head tail (u:=500/100) (d:=1/2) (m:=1638/1000)
      (by norm_num) (by norm_num) (by norm_num) r4 (by norm_num [upperExp])
    intro x px le cap
    exact linear_bound px pa (by norm_num) (le.trans t5) cap (by norm_num) (by norm_num) (by norm_num)
  rcases le_total v (595/100) with t6|r6
  · apply use_cut hp hn hk n pt bal order head tail (u:=540/100) (d:=1/3) (m:=1602/1000)
      (by norm_num) (by norm_num) (by norm_num) r5 (by norm_num [upperExp])
    intro x px le cap
    exact linear_bound px pa (by norm_num) (le.trans t6) cap (by norm_num) (by norm_num) (by norm_num)
  rcases le_total v (690/100) with t7|r7
  · apply use_cut hp hn hk n pt bal order head tail (u:=595/100) (d:=1/3) (m:=1550/1000)
      (by norm_num) (by norm_num) (by norm_num) r6 (by norm_num [upperExp])
    intro x px le cap
    exact linear_bound px pa (by norm_num) (le.trans t7) cap (by norm_num) (by norm_num) (by norm_num)
  rcases le_total v (845/100) with t8|r8
  · apply use_cut hp hn hk n pt bal order head tail (u:=690/100) (d:=1/3) (m:=1486/1000)
      (by norm_num) (by norm_num) (by norm_num) r7 (by norm_num [upperExp])
    intro x px le cap
    exact linear_bound px pa (by norm_num) (le.trans t8) cap (by norm_num) (by norm_num) (by norm_num)
  rcases le_total v (1085/100) with t9|r9
  · apply use_cut hp hn hk n pt bal order head tail (u:=845/100) (d:=1/3) (m:=1421/1000)
      (by norm_num) (by norm_num) (by norm_num) r8 (by norm_num [upperExp])
    intro x px le cap
    exact linear_bound px pa (by norm_num) (le.trans t9) cap (by norm_num) (by norm_num) (by norm_num)
  rcases le_total v (1615/100) with t10|r10
  · apply use_cut hp hn hk n pt bal order head tail (u:=1085/100) (d:=1/4) (m:=1342/1000)
      (by norm_num) (by norm_num) (by norm_num) r9 (by norm_num [upperExp])
    intro x px le cap
    exact linear_bound px pa (by norm_num) (le.trans t10) cap (by norm_num) (by norm_num) (by norm_num)
  rcases le_total v (3420/100) with t11|r11
  · apply use_cut hp hn hk n pt bal order head tail (u:=1615/100) (d:=1/5) (m:=1252/1000)
      (by norm_num) (by norm_num) (by norm_num) r10 (by norm_num [upperExp])
    intro x px le cap
    exact linear_bound px pa (by norm_num) (le.trans t11) cap (by norm_num) (by norm_num) (by norm_num)
  apply use_cut hp hn hk n pt bal order head tail (u:=3420/100) (d:=1/10) (m:=7/6)
    (by norm_num) (by norm_num) (by norm_num) r11 (by norm_num [upperExp])
  intro x px _ cap
  apply (mul_le_mul_of_nonneg_left (joint px (show 2 ≤ nats p H.card+123/50 by linarith))
    (show (0:ℝ) ≤ 7/6 by norm_num)).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith only [cap]) (occ_pos px).le
end
end Lru.Price

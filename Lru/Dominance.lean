import Lru.Improve

/-!
Stochastic dominance for the ranked prediction sets at each fixed time.
The utility need not be additive. This result is for predictions, not
stochastic dominance of the actual demand-cache miss counts.
-/
namespace Lru.Exchange
noncomputable section
open Finset Equiv Rank Price
variable {k m n j : ℕ} {p : Fin n → ℝ} {F : Word → Cache} {U : Cache → ℝ}

/-- Replacing a page by one at least as probable cannot lower this utility. -/
def Increasing (p : Fin n → ℝ) (U : Cache → ℝ) : Prop :=
  ∀ (s : Cache) (a b : ℕ), s ⊆ range n → a < n → a ∉ s → b ∈ s → extend p b ≤ extend p a →
    U s ≤ U (insert a (s.erase b))

theorem oriented (hk : 0 < k) (hp : ∀ i, 0 < p i) (hf : Predictor m k F)
    (up : Increasing p U) (w : Word) (hw : w.toFinset ⊆ range n) (lt : U (improve m k F w) < U (F w)) :
    mass (extend p) w ≤ mass (extend p) (partner m k F w) := by
  rw [improve] at lt
  split at lt
  next h =>
    have valid := Subset.trans (hf.subset w) hw
    have ha := mem_range.mp (hw (List.mem_toFinset.mpr (mem_top.mp (enter_mem h).1).1))
    have low := lt_of_not_ge (mt (up _ _ _ valid ha (enter_mem h).2 (leave_mem hf h).1)
      (not_le_of_gt lt))
    let v := partner m k F w
    have hv : (missing m k F v).Nonempty := by
      unfold v
      rw [partner,if_pos h]
      exact (missing_ne hk hf _ _ w).mpr h
    have high : extend p (leave m k F v) ≤ extend p (enter m k F v) := by
      unfold v
      rw [partner,if_pos h,leave_eq hk hf h,enter_eq hk hf h,swap_apply_left,swap_apply_right]
      exact low.le
    have ord := above (enter_mem hv).1
      (List.mem_toFinset.mp (hf.subset v (leave_mem hf hv).1)) (leave_mem hf hv).2
    have z : mass (extend p) (partner m k F v) ≤ mass (extend p) v := by
      rw [partner,if_pos hv]
      exact likelihood hk (extend_pos hp) high ord
    unfold v at z
    rwa [partner_invol hk hf] at z
  exact (lt_irrefl _ lt).elim

theorem pair_gain (hk : 0 < k) (hp : ∀ i, 0 < p i) (hf : Predictor m k F)
    (up : Increasing p U) {t : ℕ} (w : Word) (hw : w ∈ words n t) :
    let v := partner m k F w
    mass (extend p) w * U (F w) + mass (extend p) v * U (F v) ≤
    mass (extend p) w * U (improve m k F w) + mass (extend p) v * U (improve m k F v) := by
  let v := partner m k F w
  have e : improve m k F v = F w := by
    rw [← partner_set hf]
    unfold v
    rw [partner_invol hk hf]
  have d : improve m k F w = F v := (partner_set hf w).symm
  change mass (extend p) w * U (F w) + mass (extend p) v * U (F v) ≤
    mass (extend p) w * U (improve m k F w) + mass (extend p) v * U (improve m k F v)
  rw [e,d]
  have sub {u : Word} (h : u ∈ words n t) : u.toFinset ⊆ range n :=
    fun _ z => mem_range.mpr ((legal.mp h).2 _ (List.mem_toFinset.mp z))
  rcases lt_trichotomy (U (F v)) (U (F w)) with l|l|l
  · have h : mass (extend p) w ≤ mass (extend p) v :=
      oriented hk hp hf up w (sub hw) (d.symm ▸ l)
    nlinarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr l.le)]
  · rw [l]
  · have h := oriented hk hp hf up v (sub (partner_legal hk hf hw)) (e.symm ▸ l)
    have ev : partner m k F v = w := partner_invol hk hf w
    rw [ev] at h
    nlinarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr l.le)]

theorem step_gain (hk : 0 < k) (hp : ∀ i, 0 < p i) (hf : Predictor m k F)
    (up : Increasing p U) (t : ℕ) :
    mean p t (fun w => U (F w)) ≤ mean p t (fun w => U (improve m k F w)) := by
  have re (G : Word → Cache) : (∑ w ∈ words n t, mass (extend p) (partner m k F w) *
      U (G (partner m k F w))) = ∑ w ∈ words n t, mass (extend p) w * U (G w) := by
    exact sum_nbij' (partner m k F) (partner m k F)
      (fun _ h => partner_legal hk hf h) (fun _ h => partner_legal hk hf h)
      (fun _ _ => partner_invol hk hf _) (fun _ _ => partner_invol hk hf _) (fun _ _ => rfl)
  have g := sum_le_sum (s := words n t) (fun w h => pair_gain hk hp hf up w h)
  rw [sum_add_distrib,sum_add_distrib,re F,re (improve m k F)] at g
  rw [expand,expand]
  linarith only [g]

theorem maximize (hk : 0 < k) (hp : ∀ i, 0 < p i) (hf : Predictor m k F)
    (up : Increasing p U) (t : ℕ) :
    mean p t (fun w => U (F w)) ≤ mean p t (fun w => U (top m k w)) := by
  suffices ∀ d : ℕ, ∀ G : Word → Cache, Predictor m k G → (∀ w, (missing m k G w).card ≤ d) →
      mean p t (fun w => U (G w)) ≤ mean p t (fun w => U (top m k w)) from
    this m F hf (fun w => (card_le_card (sdiff_subset : missing m k F w ⊆ top m k w)).trans size)
  intro d
  induction d with
  | zero =>
    intro G hg h
    have eq : top m k = G := by
      funext w
      exact eq_of_subset_of_card_le
        (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (Nat.eq_zero_of_le_zero (h w))))
        (by rw [hg.card,exact_size])
    rw [eq]
  | succ d ih =>
    intro G hg h
    apply (step_gain hk hp hg up t).trans
    apply ih _ (improve_ok hk hg)
    intro w
    rw [progress hg]
    exact Nat.sub_le_iff_le_add.mpr (h w)

/-- All increasing set rewards improve with the history length. -/
theorem dominance (hp : ∀ i, 0 < p i) (hj : 0 < j) (le : j ≤ k)
    (m t : ℕ) (up : Increasing p U) :
    mean p t (fun w => U (top m j w)) ≤ mean p t (fun w => U (top m k w)) :=
  maximize (hj.trans_le le) hp (ranked hj le m) up t

def score (p : Fin n → ℝ) (c : Cache) := ∑ i ∈ c, extend p i

theorem score_inc (p : Fin n → ℝ) : Increasing p (score p) := by
  intro s a b _ _ ha hb le
  unfold score
  rw [sum_insert (fun e => ha (mem_erase.mp e).2 : a ∉ s.erase b)]
  exact (add_sum_erase _ _ hb).symm.le.trans (add_le_add_right le _)

theorem compose {g : ℝ → ℝ} (up : Increasing p U) (hg : Monotone g) :
    Increasing p (fun c => g (U c)) :=
  fun s a b v w ha hb h => hg (up s a b v w ha hb h)

/-- First-order stochastic dominance of the conditional hit probability. -/
theorem hit_tail (hp : ∀ i, 0 < p i) (hj : 0 < j) (le : j ≤ k)
    (m t : ℕ) (r : ℝ) :
    mean p t (fun w => if r ≤ score p (top m j w) then 1 else 0) ≤
    mean p t (fun w => if r ≤ score p (top m k w) then 1 else 0) := by
  have h : Monotone (fun x : ℝ => if r ≤ x then (1:ℝ) else 0) := by
    intro x y xy
    dsimp only
    split_ifs <;> linarith
  exact dominance hp hj le m t (compose (score_inc p) h)

end
end Lru.Exchange

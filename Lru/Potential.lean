import Lru.Shield

/-!
A state-dependent charge. When the cache and the predictor disagree,
reserve the current hit probability of the predictor. This yields a
quadratic miss bound instead of charging two for every prediction miss.
-/
namespace Lru.Exchange
noncomputable section
open Finset Rank Price
variable {m k n x : ℕ} {p : Fin n → ℝ} {w : Word} {c : Cache}

theorem score_nn (hp : ∀ i, 0 < p i) (c : Cache) : 0 ≤ score p c :=
  sum_nonneg fun i _ => (extend_pos hp i).le

theorem score_le (hp : ∀ i, 0 < p i) (hn : ∑ i, p i = 1)
    (sub : c ⊆ range n) : score p c ≤ 1 := by
  apply (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => (extend_pos hp i).le)).trans
  rw [sum_range]
  simpa using hn.le

theorem cost_mean (hn : ∑ i, p i = 1) (sub : c ⊆ range n) :
    (∑ i, p i * (cost c i.val : ℝ)) = 1 - score p c := by
  have eq (i : Fin n) : p i * (cost c i.val : ℝ) =
      p i - (if i.val ∈ c then extend p i.val else 0) := by
    by_cases h : i.val ∈ c <;> simp [h,cost]
  simp only [eq,sum_sub_distrib,hn]
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun x => if x ∈ c then extend p x else 0),
    sum_ite_mem,inter_eq_right.mpr sub]
  rfl

def reserve (p : Fin n → ℝ) (m k : ℕ) (w : Word) : ℝ :=
  if top m k w ⊆ play m k w then 0 else score p (top m k w)

theorem reserve_nn (hp : ∀ i, 0 < p i) (m k : ℕ) (w : Word) :
    0 ≤ reserve p m k w := by
  rw [reserve]; split
  · exact le_rfl
  exact score_nn hp _

theorem cap_next (hm : 0 < m) (hk : 0 < k) (hp : ∀ i, 0 < p i) (w : Word) (x : ℕ) :
    reserve p m k (w ++ [x]) ≤ score p (top m k w) := by
  rw [reserve]
  split
  · exact score_nn hp _
  next bad =>
    rw [fixed_top hk (fun hx => by_contra fun outside => bad (reset hm hk outside hx))]

theorem local_bound (hm : 0 < m) (hk : 0 < k) (hp : ∀ i, 0 < p i)
    (hn : ∑ i, p i = 1) (hw : w.toFinset ⊆ range n) :
    (∑ i, p i * ((cost (play m k w) i.val : ℝ) + reserve p m k (w ++ [i.val]))) ≤
      reserve p m k w + (1 - score p (top m k w)^2) := by
  let s := score p (top m k w)
  have sub := Subset.trans ((ranked hk le_rfl m).subset w) hw
  have lo : 0 ≤ s := score_nn hp _
  have hi : s ≤ 1 := score_le hp hn sub
  have base := cost_mean hn sub
  by_cases same : top m k w ⊆ play m k w
  · apply le_trans (b := ∑ i, p i * ((cost (top m k w) i.val : ℝ) * (1+s)))
    · apply sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (hp i).le
      have next := cap_next hm hk hp w i.val
      by_cases h : i.val ∈ top m k w
      · have eq : play m k (w ++ [i.val]) = play m k w := (lru hm hk).hit w _ (same h)
        simp [reserve,eq,fixed_top hk (fun _ => h),same,cost,h,same h]
      rw [cost,cost,if_neg h]
      split <;> push_cast <;> unfold s at * <;> linarith
    simp only [← mul_assoc,← sum_mul,base,reserve,if_pos same]
    unfold s
    exact le_of_eq (by ring)
  apply le_trans (b := ∑ i, p i * (1 + (cost (top m k w) i.val : ℝ) * s))
  · apply sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (hp i).le
    have next : reserve p m k (w ++ [i.val]) ≤ s := cap_next hm hk hp w i.val
    by_cases h : i.val ∈ top m k w
    · by_cases hit : i.val ∈ play m k w
      · simp only [cost,if_pos h,if_pos hit,Nat.cast_zero]; linarith
      rw [reserve,if_pos (repair hm hk h hit)]
      simp [cost,h,hit]
    rw [cost,cost,if_neg h]
    split <;> push_cast <;> linarith
  simp only [mul_add,mul_one,← mul_assoc,sum_add_distrib,← sum_mul,hn,base,reserve,if_neg same]
  unfold s
  exact le_of_eq (by ring)

def actual (p : Fin n → ℝ) (m k t : ℕ) := mean p t fun w => (misses m k w : ℝ)
def predicted (p : Fin n → ℝ) (m k t : ℕ) := mean p t fun w => (before m k w : ℝ)

theorem total_step (hn : ∑ i, p i = 1) (f : Word → ℕ → ℕ) (t : ℕ) :
    mean p (t+1) (fun w => (total f w : ℝ)) =
      mean p t (fun w => (total f w : ℝ)) +
      mean p t (fun w => ∑ i, p i * (f w i.val : ℝ)) := by
  rw [mean_step]
  simp only [total_snoc,Nat.cast_add,mul_add,sum_add_distrib,← sum_mul,hn,one_mul,mean_add]

theorem mean_valid (hp : ∀ i, 0 < p i) (t : ℕ) {f g : Word → ℝ}
    (h : ∀ w, w.toFinset ⊆ range n → f w ≤ g w) : mean p t f ≤ mean p t g :=
  av_mono p t _ _ hp fun u => h _ (valid u)

theorem mean_eq (p : Fin n → ℝ) (t : ℕ) {f g : Word → ℝ}
    (h : ∀ w, w.toFinset ⊆ range n → f w = g w) : mean p t f = mean p t g := by
  unfold mean
  exact congrArg _ (funext fun u => h _ (valid u))

theorem predicted_step (hn : ∑ i, p i = 1) (m k t : ℕ) :
    predicted p m k (t+1) = predicted p m k t +
      mean p t (fun w => 1 - score p (top m k w)) := by
  unfold predicted before
  rw [total_step hn]
  congr 1
  apply mean_eq
  intro w hw
  exact cost_mean hn (Subset.trans (fun _ h => List.mem_toFinset.mpr (mem_top.mp h).1) hw)

theorem actual_step (hm : 0 < m) (hk : 0 < k) (hp : ∀ i, 0 < p i)
    (hn : ∑ i, p i = 1) (t : ℕ) :
    actual p m k (t+1) + mean p (t+1) (reserve p m k) ≤
      actual p m k t + mean p t (reserve p m k) +
      mean p t (fun w => 1 - score p (top m k w)^2) := by
  unfold actual misses
  rw [total_step hn,mean_step p t (reserve p m k),add_assoc,add_assoc]
  apply add_le_add_left
  rw [← mean_add,← mean_add]
  apply mean_valid hp
  intro w hw
  simpa only [mul_add,sum_add_distrib] using local_bound hm hk hp hn hw

end
end Lru.Exchange

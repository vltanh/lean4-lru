import Lru.Recency

/-!
Only requests after the cache is full incur the quadratic charge. The
cold part is exactly the expected occupancy at the final time.
-/
namespace Lru.Exchange
noncomputable section
open Finset Rank Price
variable {m k j n : ℕ} {p : Fin n → ℝ} {w : Word}

def slots (m : ℕ) (w : Word) := min m w.toFinset.card
def full (m : ℕ) (w : Word) : ℝ := if m ≤ w.toFinset.card then 1 else 0
def cold (p : Fin n → ℝ) (m t : ℕ) := mean p t fun w => (slots m w : ℝ)
def duration (p : Fin n → ℝ) (m t : ℕ) := ∑ i ∈ range t, mean p i (full m)

/-- Charge the predictor's conditional miss probability before filling
the cache and one minus the squared hit probability thereafter. -/
def toll (p : Fin n → ℝ) (m : ℕ) (s : Cache) : ℝ :=
  if m ≤ s.card then 1 - score p s ^ 2 else 1 - score p s

def initial (p : Fin n → ℝ) (m : ℕ) (s : Cache) : ℝ :=
  if m ≤ s.card then 0 else 1 - score p s

theorem below {s : Cache} (l : w.toFinset.card < m) (sub : s ⊆ w.toFinset)
    (size : s.card = slots m w) : s = w.toFinset :=
  eq_of_subset_of_card_le sub (by rw [size,slots,min_eq_right l.le])

theorem top_below (l : w.toFinset.card < m) (k : ℕ) : top m k w = w.toFinset :=
  below l (fun _ h => List.mem_toFinset.mpr (mem_top.mp h).1) (exact_size m k w)

theorem cache_below (l : w.toFinset.card < m) (hm : 0 < m) (hk : 0 < k) :
    play m k w = w.toFinset :=
  below l (fun _ h => List.mem_toFinset.mpr (play_seen hm hk h)) (fill hm hk w)

theorem cold_step (hn : ∑ i, p i = 1) (m k t : ℕ) :
    cold p m (t+1) = cold p m t + mean p t (fun w => initial p m (top m k w)) := by
  unfold cold
  rw [mean_step,← mean_add]
  apply mean_eq
  intro w hw
  have h (x : ℕ) : (slots m (w ++ [x]) : ℝ) =
      (slots m w : ℝ) + if m ≤ w.toFinset.card then 0 else (cost w.toFinset x : ℝ) := by
    have e : (w ++ [x]).toFinset = insert x w.toFinset := by ext; simp [or_comm]
    unfold slots cost
    rw [e]
    by_cases inW : x ∈ w.toFinset
    · simp [inW,insert_eq_of_mem inW]
    rw [card_insert_of_not_mem inW,if_neg inW]
    split
    next filled => rw [min_eq_left (by omega),min_eq_left filled,add_zero]
    next low =>
      rw [min_eq_right (by omega),min_eq_right (by omega)]
      push_cast; rfl
  simp only [h,mul_add,sum_add_distrib,← sum_mul,hn,one_mul]
  by_cases l : m ≤ w.toFinset.card
  · simp [l,initial,exact_size]
  rw [top_below (lt_of_not_ge l)]
  simp only [l,if_false,initial,cost_mean hn hw]

theorem charge_inc (hp : ∀ i, 0 < p i) (m : ℕ) :
    Increasing p (fun c => -toll p m c) := by
  intro s a b sub valid out inn le
  have hs := score_inc p s a b sub valid out inn le
  have eq : (insert a (s.erase b)).card = s.card := by
    rw [card_insert_of_not_mem (fun e => out (mem_erase.mp e).2),card_erase_of_mem inn]
    have := card_pos.mpr (show s.Nonempty from ⟨_,inn⟩)
    omega
  simp only [toll,eq]
  split
  · nlinarith only [hs,score_nn hp s]
  linarith

theorem charge_local (hm : 0 < m) (hk : 0 < k) (hp : ∀ i, 0 < p i)
    (hn : ∑ i, p i = 1) (hw : w.toFinset ⊆ range n) :
    (∑ i, p i * ((cost (play m k w) i.val : ℝ) + reserve p m k (w ++ [i.val]))) ≤
      reserve p m k w + toll p m (top m k w) := by
  by_cases h : m ≤ w.toFinset.card
  · rw [toll,if_pos (by rw [exact_size]; omega)]
    exact local_bound hm hk hp hn hw
  have l := lt_of_not_ge h
  have eq : top m k w = play m k w := (top_below l k).trans (cache_below l hm hk).symm
  have z (i : Fin n) : reserve p m k (w ++ [i.val]) = 0 := by
    by_cases hit : i.val ∈ top m k w
    · have e : play m k (w ++ [i.val]) = play m k w := (lru hm hk).hit w _ (show i.val ∈ play m k w from eq ▸ hit)
      rw [reserve,fixed_top hk (fun _ => hit),e,eq,if_pos (Subset.refl _)]
    have inside : i.val ∈ top m k (w ++ [i.val]) := by
      have c : (w ++ [i.val]).toFinset.card ≤ m := by
        rw [show (w ++ [i.val]).toFinset = insert i.val w.toFinset by ext; simp [or_comm]]
        exact (card_insert_le ..).trans l
      have u : top m k (w ++ [i.val]) = (w ++ [i.val]).toFinset :=
        eq_of_subset_of_card_le ((ranked hk le_rfl m).subset _) (by rw [exact_size,min_eq_right c])
      simp [u]
    rw [reserve,if_pos (reset hm hk hit inside)]
  simp only [z,add_zero]
  have sub : top m k w ⊆ play m k w := by rw [eq]
  rw [reserve,if_pos sub,zero_add,
      top_below l k,cache_below l hm hk,toll,if_neg h,cost_mean hn hw]

theorem mean_const (hn : ∑ i, p i = 1) (t : ℕ) (c : ℝ) :
    mean p t (fun _ => c) = c := av_const p t hn _

theorem mean_mul (p : Fin n → ℝ) (t : ℕ) (c : ℝ) (f : Word → ℝ) :
    mean p t (fun w => c * f w) = c * mean p t f := av_mul p t _ _

theorem mean_neg (p : Fin n → ℝ) (t : ℕ) (f : Word → ℝ) :
    mean p t (fun w => -f w) = -mean p t f := by
  simpa using mean_mul p t (-1) f

theorem mean_sub (p : Fin n → ℝ) (t : ℕ) (f g : Word → ℝ) :
    mean p t (fun w => f w - g w) = mean p t f - mean p t g := by
  simp only [sub_eq_add_neg,mean_add,mean_neg]

theorem monotone_predictions (hp : ∀ i, 0 < p i) (hn : ∑ i, p i = 1)
    (hj : 0 < j) (le : j ≤ k) (m t : ℕ) : predicted p m k t ≤ predicted p m j t := by
  induction t with
  | zero => simp [predicted,mean,avg,chron,before,total]
  | succ t ih =>
    rw [predicted_step hn,predicted_step hn,mean_sub,mean_sub]
    exact add_le_add ih (sub_le_sub_left (dominance hp hj le m t (score_inc p)) _)

theorem charge_step (hm : 0 < m) (hj : 0 < j) (le : j ≤ k) (hp : ∀ i, 0 < p i)
    (hn : ∑ i, p i = 1) (t : ℕ) :
    actual p m k (t+1) + mean p (t+1) (reserve p m k) ≤
      actual p m k t + mean p t (reserve p m k) +
      mean p t (fun w => toll p m (top m j w)) := by
  have d := dominance hp hj le m t (charge_inc hp m)
  rw [mean_neg,mean_neg,neg_le_neg_iff] at d
  apply le_trans _ (add_le_add_left d _)
  unfold actual misses
  rw [total_step hn,mean_step p t (reserve p m k),add_assoc,add_assoc]
  apply add_le_add_left
  rw [← mean_add,← mean_add]
  apply mean_valid hp
  intro w hw
  simpa only [mul_add,sum_add_distrib] using charge_local hm (hj.trans_le le) hp hn hw

end
end Lru.Exchange

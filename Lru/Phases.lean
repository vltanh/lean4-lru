module

public import Lru.Ordinary

@[expose] public section

namespace Lru.Price
noncomputable section
open Finset Real Filter Topology
variable {I : Type} [DecidableEq I] [Fintype I]

/-! A pathwise upper bound for the clairvoyant pager on k+1 labels. -/
def phase (k : ℕ) : List I → Finset I
  | [] => ∅
  | x::w => if k < (insert x (phase k w)).card then {x} else insert x (phase k w)
def turns (k : ℕ) : List I → ℕ
  | [] => 0
  | x::w => turns k w + if k < (insert x (phase k w)).card then 1 else 0

variable {k : ℕ} (hk : 0 < k) (size : Fintype.card I = k+1)
omit [Fintype I] in
include hk in
theorem phase_cap (w : List I) : (phase k w).card ≤ k := by
  cases w with
  | nil => simp [phase]
  | cons x w => rw [phase]; split
                · rw [card_singleton]; exact hk
                · omega

include hk size in
theorem spare (w : List I) : ∃ e, e ∉ phase k w := by
  have h : (phase k w).card < (univ : Finset I).card := by
    rw [card_univ,size];exact (phase_cap hk w).trans_lt (by omega)
  obtain ⟨x,_,hx⟩ := exists_mem_notMem_of_card_lt_card h
  exact ⟨x,hx⟩

include size in
theorem serve {w : List I} {m z : ℕ} {c : Finset I} (e x : I) (ne : x ≠ e)
    (r : Run k w c m) (credit : m + (if e ∈ c then 1 else 0) ≤ z+c.card) :
    ∃ a u, Run k (x::w) a u ∧ u + (if e ∈ a then 1 else 0) ≤ z+a.card := by
  by_cases h : x ∈ c
  · exact ⟨_,_,r.hit h,credit⟩
  rcases r.cap.eq_or_lt with eq|lt
  · have mem : e ∈ c := by
      by_contra g
      have t := card_le_univ (insert x (insert e c))
      rw [card_insert_of_notMem (by simp [h,ne]),card_insert_of_notMem g,eq,size] at t
      omega
    refine ⟨_,_,r.evict h eq mem,?_⟩
    rw [ite_eq_left mem] at credit
    rw [card_insert_of_notMem (by simp [h]),card_erase_of_mem mem,ite_eq_right (by simp [Ne.symm ne])]
    have := card_pos.mpr ⟨e,mem⟩
    omega
  refine ⟨_,_,r.fill h lt,?_⟩
  rw [card_insert_of_notMem h]
  simp only [mem_insert,Ne.symm ne,false_or]
  omega

include hk size in
/-- For any page excluded from this phase, a legal cache can pay for
all completed phases and its current deficit from the target set. -/
theorem track (w : List I) (e : I) (he : e ∉ phase k w) :
    ∃ c m, Run k w c m ∧ m + (if e ∈ c then 1 else 0) ≤ turns k w + c.card := by
  induction w generalizing e with
  | nil => exact ⟨_,_,Run.start,by simp [turns]⟩
  | cons x w ih =>
    rw [phase] at he
    rw [turns]
    split
    next h =>
      rw [ite_eq_left h,mem_singleton] at he
      obtain ⟨a,ha⟩ := spare hk size w
      obtain ⟨c,m,r,d⟩ := ih a ha
      apply serve size e x (Ne.symm he) r
      split_ifs <;> omega
    next h =>
      rw [ite_eq_right h,mem_insert,not_or] at he
      obtain ⟨c,m,r,d⟩ := ih e he.2
      exact serve size e x (Ne.symm he.1) r d

include hk size in
theorem phase_price (w : List I) : OPT hk w ≤ (k:ℝ)+turns k w := by
  obtain ⟨e,he⟩ := spare hk size w
  obtain ⟨c,m,r,h⟩ := track hk size w e he
  have := r.cap
  apply (best hk r).trans
  exact_mod_cast (show m ≤ k+turns k w by omega)

def potential (k r : ℕ) : ℝ := log ((k:ℝ)+1) - log (((k+1-r:ℕ):ℝ))
def debt (k : ℕ) (w : List I) :=
  (turns k w:ℝ)*log k + potential k (phase k w).card

theorem pot_nn {r : ℕ} (le : r ≤ k) : 0 ≤ potential k r := by
  have h : 0 < k+1-r := by omega
  apply sub_nonneg.mpr
  exact log_le_log (by exact_mod_cast h) (by exact_mod_cast Nat.sub_le (k+1) r)

theorem pot_step {r : ℕ} (lt : r < k) :
    potential k (r+1) - potential k r ≤ 2/((k+1-r:ℕ):ℝ) := by
  have p : (1:ℝ) ≤ (↑(k-r:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ k-r by omega)
  have ep : 0 < (↑(k-r:ℕ):ℝ) := by linarith
  have e : ((k+1-r:ℕ):ℝ) = ((k-r:ℕ):ℝ)+1 := by exact_mod_cast (show k+1-r=k-r+1 by omega)
  unfold potential
  rw [e,show k+1-(r+1)=k-r by omega]
  let x := ((k-r:ℕ):ℝ)
  have d := log_le_sub_one_of_pos (show 0 < (x+1)/x by unfold x;positivity)
  rw [log_div (by unfold x;positivity) ep.ne'] at d
  have q : (x+1)/x-1 ≤ 2/(x+1) := by
    rw [div_sub_one ep.ne',add_sub_cancel_left]
    exact (div_le_div_iff₀ ep (by unfold x;positivity)).mpr (by unfold x;linarith)
  dsimp [x] at d q
  linarith

omit [Fintype I] in
include hk in
theorem debt_step (w : List I) (x : I) :
    debt k (x::w) ≤ debt k w + if x ∈ phase k w then 0 else 2/((k+1-(phase k w).card:ℕ):ℝ) := by
  have h := phase_cap hk w
  by_cases hx : x ∈ phase k w
  · simp [debt,phase,turns,insert_eq_of_mem hx,hx,not_lt.mpr h]
  unfold debt
  rw [turns,phase,card_insert_of_notMem hx,ite_eq_right hx]
  rcases h.eq_or_lt with e|l
  · rw [e,ite_eq_left (by omega),ite_eq_left (by omega),card_singleton]
    unfold potential
    rw [Nat.add_sub_cancel,Nat.add_sub_cancel_left]
    push_cast
    rw [log_one]
    linarith
  rw [ite_eq_right (by omega),ite_eq_right (by omega),card_insert_of_notMem hx]
  push_cast
  linarith [pot_step l]
end
end Lru.Price

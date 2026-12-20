import Lru.InsertPrice
namespace Lru.Price
noncomputable section
open Finset Real Filter Topology
variable {I : Type} [DecidableEq I] [Fintype I]

/-- Words are newest first. Averaging with replacement, one i.i.d. request at a time. -/
def avg (p : I → ℝ) : ℕ → (List I → ℝ) → ℝ
  | 0,f => f []
  | n+1,f => ∑ i, p i * avg p n (fun w => f (i::w))

variable (p : I → ℝ) (n : ℕ) (f g : List I → ℝ)
omit [DecidableEq I] in
theorem av_add : avg p n (fun w => f w + g w) = avg p n f + avg p n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp only [avg,ih,mul_add,sum_add_distrib]

omit [DecidableEq I] in
theorem av_mul (a : ℝ) : avg p n (fun w => a * f w) = a * avg p n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [avg,ih,mul_sum]
    exact sum_congr rfl fun i _ => by ring

omit [DecidableEq I] in
theorem av_sum {J : Type} (s : Finset J) (F : J → List I → ℝ) :
    avg p n (fun w => ∑ i ∈ s, F i w) = ∑ i ∈ s, avg p n (F i) := by
  induction n generalizing F with
  | zero => rfl
  | succ n ih =>
    simp only [avg,ih,mul_sum]
    rw [sum_comm]

omit [DecidableEq I] in
theorem av_mono (hp : ∀ i, 0 < p i) (h : ∀ w, f w ≤ g w) : avg p n f ≤ avg p n g := by
  induction n generalizing f g with
  | zero => exact h _
  | succ n ih =>
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ih _ _ (fun w => h (i::w))) (hp i).le

omit [DecidableEq I] in
theorem av_const (hn : ∑ i, p i = 1) (x : ℝ) : avg p n (fun _ => x) = x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [avg];simp only [ih,← sum_mul,hn,one_mul]

omit [DecidableEq I] in
theorem concat (m : ℕ) :
    avg p (n+m) f = avg p n (fun w => avg p m (fun z => f (w++z))) := by
  induction n generalizing f with
  | zero => simp [avg]
  | succ n ih => simp only [Nat.succ_add,avg,ih,List.cons_append]

/-- A repeat miss means at least k different other labels between
this occurrence and its previous one. The accumulator holds those labels. -/
def gap (k : ℕ) (i : I) (s : Finset I) : List I → ℝ
  | [] => 0
  | x::w => if x=i then (if i ∈ s then 0 else gate univ k s) else gap k i (insert x s) w

def again (k : ℕ) : List I → ℝ
  | [] => 0
  | x::w => gap k x ∅ w + again k w

def distinct (w : List I) := (w.toFinset.card : ℝ)
def LRU (k : ℕ) (w : List I) := distinct w + again k w

omit [Fintype I] in
theorem dist_nil : distinct ([] : List I) = 0 := by simp [distinct]

theorem gap_zero (k : ℕ) (i : I) (s : Finset I) (h : i ∈ s) (w : List I) : gap k i s w = 0 := by
  induction w generalizing s with
  | nil => rfl
  | cons x w ih =>
    rw [gap]
    split
    · simp [h]
    exact ih _ (mem_insert_of_mem h)

theorem gap_le (k : ℕ) (i : I) (s : Finset I) (w : List I) : gap k i s w ≤ 1 := by
  induction w generalizing s with
  | nil => simp [gap]
  | cons x w ih =>
    rw [gap]
    split
    · unfold gate;split_ifs <;> norm_num
    exact ih _

theorem gap_step (hn : ∑ i, p i = 1) (k : ℕ) (i : I) (s : Finset I) :
    avg p (n+1) (gap k i s) =
      p i*(if i ∈ s then 0 else gate univ k s) + ∑ x, p x * avg p n (gap k i (insert x s)) := by
  rw [avg]
  have eq (x : I) : (fun w => gap k i s (x::w)) =
      fun w => (if x=i then (if i ∈ s then 0 else gate univ k s) else 0) + gap k i (insert x s) w := by
    funext w
    by_cases e : x=i
    · subst x; simp [gap,gap_zero]
    simp [gap,e]
  simp only [eq,av_add,av_const p n hn,mul_add,sum_add_distrib,mul_ite,mul_zero,sum_ite_eq',
    mem_univ,if_true]

theorem Vstep (f : Pay I) (s : Finset I) : V p f (n+1) s = f s + P p (V p f n) s := by
  unfold V P
  rw [sum_range_succ',add_comm]
  simp only [walks,P,mul_sum]
  rw [sum_comm]

theorem head_step (hn : ∑ i, p i = 1) (H s : Finset I) :
    ∑ i ∈ H, p i * avg p n (gap H.card i s) = V p (pay p H univ) n s := by
  induction n generalizing s with
  | zero => simp [V,avg,gap]
  | succ n ih =>
    simp only [gap_step p n hn,mul_add,sum_add_distrib,Vstep,P,← ih]
    apply congrArg₂ (· + ·)
    · apply sum_congr rfl
      intro i _
      rw [sq,mul_assoc]
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

def A (b : ℝ) := 16*(L b+2)+L b
theorem An {b : ℝ} (hb : 1 ≤ b) : 0 ≤ A b := by unfold A;linarith [Lpos hb]

variable {p}
theorem repeat_cost (hp : ∀ i, 0 < p i) (hn : ∑ i, p i = 1)
    {H : Finset I} {b θ : ℝ} (ht : 0 < θ) (bal : ∑ i ∈ H, y p θ i = F p H θ)
    (hb : 1 ≤ b) (group : Bands p H b)
    (order : ∀ i ∈ H, ∀ j ∉ H, p j ≤ p i) :
    θ * avg p n (again H.card) ≤ (n:ℝ)*A b*F p H θ := by
  induction n with
  | zero => simp [avg,again]
  | succ n ih =>
    have low : θ * (∑ j ∈ Hᶜ, p j * avg p n (gap H.card j ∅)) ≤ L b*F p H θ := by
      unfold F
      rw [mul_sum,mul_sum]
      apply sum_le_sum
      intro j hj
      have out := mem_compl.mp hj
      have z := tail_bound hb group (hp j) ht (fun i hi => order i hi j out)
        (by rw [bal]; simpa [y] using piece hp ht out)
      have m := av_mono p n (gap H.card j ∅) (fun _ => 1) hp (gap_le _ _ _)
      rw [av_const p n hn] at m
      apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left m (hp j).le) ht.le)
      rw [mul_one,mul_comm θ]
      apply z.trans
      rw [show y p θ j = exp (-(p j*θ)) by simp [y]]
      exact mul_le_mul_of_nonneg_right (by unfold L; linarith)
        (sub_nonneg.mpr (exp_le_one_iff.mpr (by nlinarith [hp j])))
    have high := heads hp hn ht bal hb group order n univ (subset_univ _)
    rw [← head_step p n hn] at high
    have e : univ \ H = Hᶜ := by ext; simp
    rw [e] at high
    change _ ≤ 16*(L b+2)*F p H θ at high
    rw [avg]
    simp only [again,av_add,mul_add,sum_add_distrib,← sum_mul,hn,one_mul]
    rw [← sum_add_sum_compl H (fun i => p i * avg p n (gap H.card i ∅))]
    push_cast
    unfold A at *
    linarith

end
end Lru.Price

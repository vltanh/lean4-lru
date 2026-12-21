import Lru.Likelihood

/-! The fixed i.i.d. law on chronological words, identified with Price.avg. -/
namespace Lru.Exchange
noncomputable section
open Finset Equiv Rank Price
variable {n t k a b : ℕ} {w : Word} {p : Fin n → ℝ}

def words (n : ℕ) : ℕ → Finset Word
  | 0 => {[]}
  | t+1 => ((range n) ×ˢ words n t).image fun z => z.2 ++ [z.1]

theorem legal : w ∈ words n t ↔ w.length = t ∧ ∀ x ∈ w, x < n := by
  induction t generalizing w with
  | zero =>
    simp only [words,mem_singleton,List.length_eq_zero_iff]
    exact ⟨by rintro rfl; simp, And.left⟩
  | succ t ih =>
    rw [words,mem_image]
    constructor
    · rintro ⟨⟨i,u⟩,mem,rfl⟩
      obtain ⟨hi,hu⟩ := mem_product.mp mem
      obtain ⟨l,v⟩ := ih.mp hu
      simp only [List.length_append,l,List.length_singleton,List.mem_append,List.mem_singleton]
      exact ⟨trivial,fun x h => h.elim (v x) (fun e => e.symm ▸ mem_range.mp hi)⟩
    · induction w using List.reverseRecOn with
      | nil => simp
      | append_singleton u i _ =>
        rintro ⟨l,v⟩
        simp only [List.length_append,List.length_singleton,Nat.add_right_cancel_iff] at l
        exact ⟨(i,u),mem_product.mpr ⟨mem_range.mpr (v i (by simp)),
          ih.mpr ⟨l,fun x hx => v x (List.mem_append_left _ hx)⟩⟩,rfl⟩

theorem legal_exchange (hk : 0 < k) (ha : a < n) (hb : b < n)
    (hw : w ∈ words n t) : exchange k a b w ∈ words n t := by
  obtain ⟨l,v⟩ := legal.mp hw
  refine legal.mpr ⟨(len ..).trans l,fun x hx => ?_⟩
  have h := (seen (a:=a) (b:=b) (w:=w) (x:=swap a b x) hk).mp (by simpa)
  have := v _ h
  rw [swap_apply_def] at this
  split_ifs at this <;> omega

theorem reindex (hk : 0 < k) (ha : a < n) (hb : b < n) (t : ℕ) (f : Word → ℝ) :
    ∑ w ∈ words n t, f w = ∑ w ∈ words n t, f (exchange k a b w) := by
  symm
  exact sum_nbij' (exchange k a b) (exchange k a b)
    (fun _ => legal_exchange hk ha hb) (fun _ => legal_exchange hk ha hb)
    (fun _ _ => invol ..) (fun _ _ => invol ..) (fun _ _ => rfl)

def extend (p : Fin n → ℝ) (x : ℕ) : ℝ := if h : x < n then p ⟨x,h⟩ else 1

@[simp] theorem extend_val (p : Fin n → ℝ) (i : Fin n) : extend p i.val = p i := by
  simp [extend]

theorem extend_pos (hp : ∀ i, 0 < p i) (x : ℕ) : 0 < extend p x := by
  unfold extend
  split
  · exact hp _
  exact zero_lt_one

def chron (w : List (Fin n)) : Word := (w.map Fin.val).reverse

@[simp] theorem chron_cons (i : Fin n) (w : List (Fin n)) :
    chron (i::w) = chron w ++ [i.val] := by simp [chron]

theorem valid (u : List (Fin n)) : (chron u).toFinset ⊆ range n := by
  intro x hx
  simp [chron] at hx
  obtain ⟨i,_,rfl⟩ := hx
  exact mem_range.mpr i.isLt

def mean (p : Fin n → ℝ) (t : ℕ) (f : Word → ℝ) := avg p t fun w => f (chron w)

theorem expand (p : Fin n → ℝ) (t : ℕ) (f : Word → ℝ) :
    mean p t f = ∑ w ∈ words n t, mass (extend p) w * f w := by
  induction t generalizing f with
  | zero => simp [mean,avg,chron,words,mass]
  | succ t ih =>
    have inj (x : ℕ × Word) (_ : x ∈ (range n) ×ˢ words n t)
        (y : ℕ × Word) (_ : y ∈ (range n) ×ˢ words n t)
        (h : x.2 ++ [x.1] = y.2 ++ [y.1]) : x = y := by
      obtain ⟨u,v⟩ := List.append_inj' h rfl
      exact Prod.ext (by simpa using v) u
    rw [words,sum_image inj,sum_product,sum_range]
    unfold mean
    rw [avg]
    apply sum_congr rfl
    intro i _
    simp only [chron_cons]
    have h := ih (fun w => f (w ++ [i.val]))
    unfold mean at h
    rw [h,mul_sum]
    apply sum_congr rfl
    intro w _
    simp only [mass,List.map_append,List.prod_append,List.map_singleton,List.prod_singleton,
      extend_val]
    ring

theorem mean_add (p : Fin n → ℝ) (t : ℕ) (f g : Word → ℝ) :
    mean p t (fun w => f w + g w) = mean p t f + mean p t g :=
  av_add p t _ _

theorem mean_mono (hp : ∀ i, 0 < p i) (t : ℕ) {f g : Word → ℝ}
    (h : ∀ w, f w ≤ g w) : mean p t f ≤ mean p t g :=
  av_mono p t _ _ hp (fun w => h (chron w))

theorem mean_step (p : Fin n → ℝ) (t : ℕ) (f : Word → ℝ) :
    mean p (t+1) f = mean p t (fun w => ∑ i, p i * f (w ++ [i.val])) := by
  unfold mean
  rw [avg]
  simp only [chron_cons,av_sum,av_mul]

end
end Lru.Exchange

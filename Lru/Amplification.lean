import Lru.Witness
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A variable-length observation family. The calculations use weights
rather than probabilities, since the normalization cancels. -/
namespace Lru.Witness
noncomputable section

def base : Word := [1,1,0,0,2,0]
def gaps : ℕ → List Word
  | 0 => [base]
  | n+1 => (gaps n).map (0 :: ·) ++ (gaps n).map (1 :: ·)
def tailObs (n : ℕ) : List (Option ℕ) :=
  List.replicate n none ++ [some 1,some 1,none,some 0,some 2,some 0]

theorem unique_gaps (n : ℕ) : (gaps n).Nodup := by
  induction n with
  | zero => simp [gaps]
  | succ n ih =>
    have inj (a : ℕ) : Function.Injective (fun v : Word => a :: v) := by
      intro x y h; exact (List.cons.inj h).2
    refine List.Nodup.append (ih.map (inj 0)) (ih.map (inj 1)) ?_
    rw [List.disjoint_left]
    intro v h h'
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp h
    obtain ⟨t,_,e⟩ := List.mem_map.mp h'
    simp at e

theorem shape (n : ℕ) {w : Word} (hw : w ∈ gaps n) :
    (∃ p, w = p ++ base) ∧ 2 ≤ w.count 0 ∧ 2 ≤ w.count 1 ∧ w.count 2 = 1 := by
  induction n generalizing w with
  | zero =>
    simp [gaps] at hw
    subst w
    exact ⟨⟨[],rfl⟩,by decide⟩
  | succ n ih =>
    simp only [gaps,List.mem_append,List.mem_map] at hw
    rcases hw with ⟨v,hv,rfl⟩|⟨v,hv,rfl⟩
    · obtain ⟨⟨p,rfl⟩,a,b,c⟩ := ih hv
      refine ⟨⟨0::p,rfl⟩,?_⟩
      simp [List.count_cons] at a b c ⊢; omega
    · obtain ⟨⟨p,rfl⟩,a,b,c⟩ := ih hv
      refine ⟨⟨1::p,rfl⟩,?_⟩
      simp only [List.count_cons,beq_iff_eq]; split_ifs <;> omega

theorem gaps_spec (n : ℕ) (w : Word) :
    Legal w ∧ observe 2 w = tailObs n ↔ w ∈ gaps n := by
  induction n generalizing w with
  | zero =>
    rw [← inverse_spec]
    have f : inverse 2 (tailObs 0) = gaps 0 := by decide
    rw [f]
  | succ n ih =>
    have e : tailObs (n+1) = none :: tailObs n := by simp [tailObs,List.replicate_succ]
    rw [e]
    cases w with
    | nil => simp [observe,gaps]
    | cons a w =>
      have leg : Legal (a::w) ↔ a ∈ [0,1,2] ∧ Legal w :=
        ⟨fun h => ⟨h a (by simp),fun y hy => h y (by simp [hy])⟩,
         fun ⟨f,g⟩ y hy => (List.mem_cons.mp hy).elim (fun e' => e'.symm ▸ f) (g y)⟩
      simp only [leg,observe,List.cons.injEq,gaps,List.mem_append,List.mem_map]
      constructor
      · rintro ⟨⟨ha,hw⟩,he,eq⟩
        have mem := (ih w).mp ⟨hw,eq⟩
        have c := (shape n mem).2.2.2
        simp at ha
        rcases ha with e'|e'|e'
        · subst a; exact Or.inl ⟨w,mem,rfl,rfl⟩
        · subst a; exact Or.inr ⟨w,mem,rfl,rfl⟩
        · subst a; simp [c] at he
      rintro (⟨v,hv,rfl,rfl⟩|⟨v,hv,rfl,rfl⟩)
      · obtain ⟨hw,eq⟩ := (ih v).mpr hv
        exact ⟨⟨by simp,hw⟩,if_pos (shape n hv).2.1,eq⟩
      · obtain ⟨hw,eq⟩ := (ih v).mpr hv
        exact ⟨⟨by simp,hw⟩,if_pos (shape n hv).2.2.1,eq⟩

theorem amplified_fiber (n : ℕ) (w : Word) :
    Legal w ∧ observe 2 w = some 2 :: tailObs n ↔ w ∈ (gaps n).map (2::·) := by
  cases w with
  | nil => simp [observe]
  | cons a w =>
    simp only [observe,List.cons.injEq,List.mem_map]
    constructor
    · rintro ⟨hl,h,eq⟩
      split at h
      · contradiction
      cases h
      exact ⟨w,(gaps_spec n w).mp ⟨fun y hy => hl y (by simp [hy]),eq⟩,rfl,rfl⟩
    rintro ⟨v,hv,e,rfl⟩
    subst a
    obtain ⟨f,g⟩ := (gaps_spec n v).mpr hv
    refine ⟨?_,by simp [(shape n hv).2.2.2],g⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · simp
    exact f y hy

theorem amplified_outcomes (R : Rule 2 2) (n : ℕ) (p w : Word)
    (hw : Legal w ∧ observe 2 w = some 2 :: tailObs n) :
    R.run (p ++ w) = {2,0} ∧ pin (p ++ w) = {1,0} := by
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ((amplified_fiber n w).mp hw)
  obtain ⟨q,rfl⟩ := (shape n hv).1
  have f := pointwise_run 0 0 R (p ++ [2] ++ q ++ [1,1])
  have z : guards 0 = ∅ := by simp [guards]
  constructor
  · simpa only [base,z,blocks,Finset.toList_empty,List.flatMap_nil,List.replicate_succ,
        List.replicate_zero,List.append_assoc,List.cons_append,List.nil_append] using f
  have g (u : Word) : pin (u ++ [1] ++ [1] ++ [0] ++ [0] ++ [2] ++ [0]) = {1,0} := by
    rw [pin,if_pos (by simp),other_snoc]; simp
  have m := g (p ++ [2] ++ q)
  rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc,List.append_assoc,List.append_assoc,List.append_assoc] at m
  exact m

def wt (a b c : ℝ) (x : ℕ) := if x=0 then a else if x=1 then b else c
def pr (a b c : ℝ) (w : Word) := (w.map (wt a b c)).prod
def total (n : ℕ) (a b c : ℝ) := (((gaps n).map (2::·)).map (pr a b c)).sum

theorem likelihood_formula (n : ℕ) (a b c : ℝ) :
    total n a b c = (a*b*c)^2 * a * (a+b)^n := by
  induction n with
  | zero => simp [total,gaps,pr,wt,base]; ring
  | succ n ih =>
    have f (v : Word) : pr a b c (2::0::v) = a * pr a b c (2::v) := by
      simp [pr,wt]; ring
    have g (v : Word) : pr a b c (2::1::v) = b * pr a b c (2::v) := by
      simp [pr,wt]; ring
    have scale (x : ℝ) (l : List ℝ) : (l.map (x*·)).sum = x*l.sum := by
      induction l <;> simp_all only [List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,
        mul_zero,mul_add]
    have step : total (n+1) a b c = a * total n a b c + b * total n a b c := by
      unfold total
      rw [← scale,← scale]
      simp [gaps, Function.comp_def,f,g]
    rw [step,ih,pow_succ]
    ring

/-- For m high weights r and a single weight 1, factor out the common
visible powers. A is the total allowed gap weight if C is light and D
is that weight otherwise. -/
def scoreB (l s : ℕ) (r : ℝ) :=
  r*r*(((l:ℝ)+2)*r)^s + (2*r + (l:ℝ)*r*r)*(((l:ℝ)+1)*r+1)^s
def scoreC (l s : ℕ) (r : ℝ) :=
  r*(((l:ℝ)+2)*r)^s + r*(((l:ℝ)+1)*r+1)*(((l:ℝ)+1)*r+1)^s

theorem amplified_scores (l : ℕ) (M : ℝ) (hm : 0 < M) :
    ∃ (r : ℝ) (s : ℕ), 1 < r ∧ 0 < scoreC l s r ∧ M * scoreC l s r < scoreB l s r := by
  let r := 2*M+2
  let A := ((l:ℝ)+2)*r
  let D := ((l:ℝ)+1)*r+1
  have hr : 1 < r := by unfold r; linarith
  have rp : 0 < r := by linarith
  have ap : 0 < A := by unfold A; positivity
  have dp : 0 < D := by unfold D; positivity
  have lt : D/A < 1 := (div_lt_one ap).mpr (by unfold D A; linarith)
  obtain ⟨s,hs⟩ := exists_pow_lt_of_lt_one (one_div_pos.mpr dp) lt
  rw [div_pow,div_lt_div_iff₀ (pow_pos ap s) dp] at hs
  refine ⟨r,s,hr,by unfold scoreC; positivity,?_⟩
  change M * (r*A^s+r*D*D^s) < r*r*A^s+(2*r+(l:ℝ)*r*r)*D^s
  have e : 0 ≤ (2*r+(l:ℝ)*r*r)*D^s := by positivity
  have gap : 0 < (r-2*M)*r*A^s := by
    have : 0 < r-2*M := by unfold r; linarith
    positivity
  linarith [mul_lt_mul_of_pos_left hs (show 0 < M*r by positivity)]

/-- A genuine unbounded family on three pages, with the unnormalized
probabilities summed over the three possible positions of the light page. -/
theorem unbounded_three (M : ℝ) (hm : 0 < M) :
    ∃ (r : ℝ) (s : ℕ), 1 < r ∧
    M * (r * total s 1 r r + r * total s r 1 r + total s r r 1) <
    r * total s 1 r r + total s r 1 r + r * total s r r 1 := by
  obtain ⟨r,s,hr,_,h⟩ := amplified_scores 0 M hm
  refine ⟨r,s,hr,?_⟩
  simp only [likelihood_formula,show 1+r=r+1 by ring,show r+r=2*r by ring]
  simp only [scoreB,scoreC,Nat.cast_zero,zero_add,one_mul,zero_mul,add_zero] at h
  have e := mul_lt_mul_of_pos_left h (pow_pos (show 0 < r by linarith) 4)
  linarith only [e]
end
end Lru.Witness

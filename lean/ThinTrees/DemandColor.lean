module

public import Mathlib

@[expose] public section

/-! # Fixing cluster colors by conditional expectation -/

noncomputable section
namespace ThinTrees.Site.Demand.Paint
open Finset

variable {α β : Type} [DecidableEq α] (J : Finset β) (x y : β → α)

def score (S : Finset α) (f : α → Bool) (i : β) : ℝ :=
  if x i ∈ S ∨ y i ∈ S then 1/2 else if f (x i) ≠ f (y i) then 1 else 0

def value (S : Finset α) (f : α → Bool) := ∑ i ∈ J, score x y S f i

def choose (S : Finset α) (f : α → Bool) (a : α) : Bool :=
  decide (value J x y (S.erase a) (Function.update f a false) ≤
    value J x y (S.erase a) (Function.update f a true))

/-- The order of the uncolored labels is arbitrary. At each step
compare the two possible conditional expectations. -/
inductive Run : Finset α → (α → Bool) → (α → Bool) → Prop
  | done (f : α → Bool) : Run ∅ f f
  | step {S : Finset α} {f g : α → Bool} (a : α) (ha : a ∈ S)
      (tail : Run (S.erase a) (Function.update f a (choose J x y S f a)) g) : Run S f g

end ThinTrees.Site.Demand.Paint
end

namespace ThinTrees.Site.Demand.Paint
open Finset

variable {α β : Type} [DecidableEq α] (J : Finset β) (x y : β → α)

/-- Twice the conditional score, evaluated entirely over the naturals. -/
def score2 (S : Finset α) (f : α → Bool) (i : β) : ℕ :=
  if x i ∈ S ∨ y i ∈ S then 1 else if f (x i) ≠ f (y i) then 2 else 0

def value2 (S : Finset α) (f : α → Bool) := ∑ i ∈ J, score2 x y S f i

def nextColor (S : Finset α) (f : α → Bool) (a : α) : Bool :=
  decide (value2 J x y (S.erase a) (Function.update f a false) ≤
    value2 J x y (S.erase a) (Function.update f a true))

def paint : List α → (α → Bool) → (α → Bool)
  | [],f => f
  | a :: l,f => paint l (Function.update f a (nextColor J x y (a::l).toFinset f a))

theorem value2_exact (S : Finset α) (f : α → Bool) :
    (value2 J x y S f : ℝ) = 2 * value J x y S f := by
  rw [value2,value,Nat.cast_sum,mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [score2,score]
  split_ifs <;> norm_num

theorem value2_size (S : Finset α) (f : α → Bool) : value2 J x y S f ≤ J.card * 2 := by
  apply sum_le_card_nsmul _ _ 2
  intro i _
  unfold score2
  split_ifs <;> decide

theorem nextColor_eq (S : Finset α) (f : α → Bool) (a : α) :
    nextColor J x y S f a = choose J x y S f a := by
  rw [nextColor,choose,decide_eq_decide]
  rw [← Nat.cast_le (α := ℝ),value2_exact,value2_exact]
  exact mul_le_mul_iff_right₀ (by norm_num)

theorem paint_spec (l : List α) (hl : l.Nodup) (f : α → Bool) :
    Run J x y l.toFinset f (paint J x y l f) := by
  induction l generalizing f with
  | nil => exact .done _
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.nodup_cons.mp hl
    rw [paint,nextColor_eq]
    refine .step a (by simp) ?_
    rw [List.toFinset_cons,erase_insert (by simpa using ha)]
    exact ih hl _

lemma run_exists (S : Finset α) (f : α → Bool) : ∃ g, Run J x y S f g :=
  ⟨paint J x y S.toList f, by simpa using paint_spec J x y S.toList S.nodup_toList f⟩

lemma average {S : Finset α} {a : α} (ha : a ∈ S) (f : α → Bool)
    (h : ∀ i ∈ J, x i ≠ y i) :
    value J x y (S.erase a) (Function.update f a false) +
    value J x y (S.erase a) (Function.update f a true) = 2 * value J x y S f := by
  unfold value
  rw [← sum_add_distrib,mul_sum]
  refine sum_congr rfl fun i hi ↦ ?_
  by_cases hx : x i = a
  · have hy : y i ≠ a := hx ▸ (h i hi).symm
    by_cases hp : y i ∈ S <;> cases hf : f (y i) <;>
      norm_num [score,ha,hx,hy,hp,hf,Function.update_of_ne hy]
  by_cases hy : y i = a
  · by_cases hp : x i ∈ S <;> cases hf : f (x i) <;>
      norm_num [score,ha,hx,hy,hp,hf,Function.update_of_ne hx]
  simp [score,hx,hy]; split_ifs <;> norm_num

lemma increasing {S : Finset α} {a : α} (ha : a ∈ S) (f : α → Bool)
    (h : ∀ i ∈ J, x i ≠ y i) :
    value J x y S f ≤ value J x y (S.erase a) (Function.update f a (choose J x y S f a)) := by
  have hh := average J x y ha f h
  unfold choose
  by_cases hle : value J x y (S.erase a) (Function.update f a false) ≤
      value J x y (S.erase a) (Function.update f a true)
  · rw [decide_eq_true hle]
    linarith
  rw [decide_eq_false hle]
  linarith

lemma Run.bound {S : Finset α} {f g : α → Bool} (h : ∀ i ∈ J, x i ≠ y i)
    (run : Run J x y S f g) : value J x y S f ≤ value J x y ∅ g := by
  induction run with
  | done => exact le_rfl
  | step a ha tail ih => exact (increasing J x y ha _ h).trans ih

theorem bipartition [Fintype α] (h : ∀ i ∈ J, x i ≠ y i) :
    ∃ f : α → Bool, Run J x y univ (fun _ ↦ false) f ∧
      J.card ≤ 2 * (J.filter fun i ↦ f (x i) ≠ f (y i)).card := by
  obtain ⟨f,hf⟩ := run_exists J x y univ (fun _ ↦ false)
  have hb := Run.bound J x y h hf
  have h1 : (J.card:ℝ) * (1/2) ≤ ((J.filter fun i ↦ f (x i) ≠ f (y i)).card : ℝ) := by
    simpa only [value,score,mem_univ,notMem_empty,or_true,or_false,ite_true,ite_false,
      sum_const,nsmul_eq_mul,sum_boole] using hb
  have h2 : (J.card:ℝ) ≤ 2 * ((J.filter fun i ↦ f (x i) ≠ f (y i)).card : ℝ) := by linarith
  exact ⟨f,hf,by exact_mod_cast h2⟩

end ThinTrees.Site.Demand.Paint

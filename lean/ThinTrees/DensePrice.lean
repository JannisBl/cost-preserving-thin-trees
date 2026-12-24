module

public import ThinTrees.DenseLP

@[expose] public section

/-! # Capped primal and edge prices from a dense dual LP

An equality gives two inequalities and a one-sided constraint gives one
inequality and a zero row. Edge caps get their own block of rows. The
corresponding nonnegative dual multipliers are the prizes used in §1.
The dense LP maximizes the negative of the given signed cost.
-/

noncomputable section
namespace ThinTrees.CostLP.Table
open Matrix Finset Marginal
open scoped Classical

variable {m : ℕ} (T : Table m) (b c : QVector m)

abbrev Rows := (T.RowId × Bool) ⊕ Fin m
abbrev Cols := Fin m ⊕ T.Aux

def orient : Sense → Bool → ℚ
  | .eq, false | .le, false => 1
  | .eq, true | .ge, true => -1
  | _, _ => 0

def matrix : Matrix T.Rows T.Cols ℚ :=
  Matrix.of <| Sum.elim
    (fun i => let r := T.row i.1
              let a := orient r.sense i.2
              Sum.elim (fun e => if e ∈ r.edges then -a else 0)
                (fun j => if j ∈ r.aux then a else 0))
    (fun e => Sum.elim (fun i => if i = e then 1 else 0) (fun _ => 0))

def bounds : T.Rows → ℚ :=
  Sum.elim (fun i => orient (T.row i.1).sense i.2 * (T.row i.1).rhs) b

def prices : T.Cols → ℚ := Sum.elim (-c) (fun _ => 0)

def edgePart {α : Type} (u : T.Cols → α) : Fin m → α := fun e => u (.inl e)
def auxPart {α : Type} (u : T.Cols → α) : T.Aux → α := fun j => u (.inr j)
def capPart {α : Type} (u : T.Rows → α) : Fin m → α := fun e => u (.inr e)

lemma sum_ind {α : Type} [Fintype α] [DecidableEq α] (s : Finset α) (x : α → ℝ) (w : ℚ) :
    ∑ i, ((if i ∈ s then w else 0 : ℚ) : ℝ) * x i = (w : ℝ) * ∑ i ∈ s, x i := by
  simp [apply_ite (fun a : ℚ => (a : ℝ)),ite_mul,mul_sum]

lemma signed_row (x : T.Cols → ℝ) (k : T.RowId × Bool) :
    (T.matrix.map (fun v => (v:ℝ)) *ᵥ x) (.inl k) =
      (orient (T.row k.1).sense k.2 : ℝ) *
        ((∑ j ∈ (T.row k.1).aux, T.auxPart x j) - ∑ i ∈ (T.row k.1).edges, T.edgePart x i) := by
  simp only [mulVec,dotProduct,Fintype.sum_sum_type,map_apply,matrix,of_apply,Sum.elim_inl,
    Sum.elim_inr,sum_ind,edgePart,auxPart,Rat.cast_neg]
  ring

lemma cap_row (x : T.Cols → ℝ) (e : Fin m) :
    (T.matrix.map (fun v => (v:ℝ)) *ᵥ x) (.inr e) = T.edgePart x e := by
  simp [mulVec,dotProduct,Fintype.sum_sum_type,matrix,apply_ite (fun a : ℚ => (a : ℝ)),ite_mul,edgePart]

lemma cost_row (x : T.Cols → ℝ) :
    (fun j => ((T.prices c j):ℝ)) ⬝ᵥ x = -cost (real c) (T.edgePart x) := by
  simp [dotProduct,prices,Fintype.sum_sum_type,cost,real,edgePart]

lemma rows_iff (x : T.Cols → ℝ) (i : T.RowId) :
    (∀ k, (T.matrix.map (fun v => (v:ℝ)) *ᵥ x) (.inl (i,k)) ≤ (T.bounds b (.inl (i,k)):ℝ)) ↔
      (T.row i).holds (T.edgePart x) (T.auxPart x) := by
  rw [Bool.forall_bool]
  simp only [signed_row,bounds,Sum.elim_inl,Row.holds]
  cases (T.row i).sense <;> simp [orient,Sense.holds] <;> constructor <;> intro h <;>
    first | (constructor <;> linarith) | linarith

lemma feasible (x : T.Cols → ℝ) :
    DenseLP.Feasible T.matrix (T.bounds b) x ↔
      (∀ i, (T.row i).holds (T.edgePart x) (T.auxPart x)) ∧
      ∀ e, T.edgePart x e ≤ real b e := by
  change (∀ i, (T.matrix.map (fun v => (v:ℝ)) *ᵥ x) i ≤ (T.bounds b i:ℝ)) ↔ _
  constructor
  · intro h
    refine ⟨fun i => (T.rows_iff b x i).mp (fun k => h _),fun e => ?_⟩
    rw [← cap_row]
    exact h (.inr e)
  rintro ⟨h,hb⟩ (⟨i,k⟩|e)
  · exact (T.rows_iff b x i).mpr (h i) k
  rw [cap_row]
  exact hb e

lemma objective (x : T.Cols → ℝ) :
    DenseLP.obj (T.prices c) x = -cost (real c) (T.edgePart x) :=
  T.cost_row c x

lemma bounded (hc : IsCompact {y | T.projects y})
    (he : ∃ y, T.projects y ∧ ∀ i, y i ≤ real b i) :
    (∃ x, DenseLP.Feasible T.matrix (T.bounds b) x) ∧
    ∃ M : ℝ, ∀ x, DenseLP.Feasible T.matrix (T.bounds b) x → DenseLP.obj (T.prices c) x ≤ M := by
  obtain ⟨y,⟨z,hz⟩,hy⟩ := he
  have ht : Continuous (cost (real c)) := by unfold cost; fun_prop
  obtain ⟨u,_,hu⟩ := hc.exists_isMinOn (show {x | T.projects x}.Nonempty from ⟨y,z,hz⟩)
    ht.continuousOn
  refine ⟨⟨Sum.elim y z,(T.feasible _ _).mpr ⟨hz,hy⟩⟩,-cost (real c) u,fun x hx => ?_⟩
  rw [T.objective]
  exact neg_le_neg (hu (show T.projects (T.edgePart x) from
    ⟨_,((T.feasible b x).mp hx).1⟩))

/-- Evaluate the dual combination of the rows on any real vector. -/
lemma multiplier {w : T.Rows → ℚ}
    (hd : ∀ j, ∑ i, w i * T.matrix i j = T.prices c j) (x : T.Cols → ℝ) :
    DenseLP.obj (T.prices c) x =
      ∑ i, (T.matrix.map (fun v => (v:ℝ)) *ᵥ x) i * (w i:ℝ) := by
  unfold DenseLP.obj
  simp only [← hd,Rat.cast_sum,Rat.cast_mul,mulVec,dotProduct,map_apply,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- Releasing the cap rows on a comparison point pays exactly the
corresponding signed sum against their multipliers. -/
lemma price_bound {w : T.Rows → ℚ} {u : T.Cols → ℚ}
    (hw : ∀ i, 0 ≤ w i) (hd : ∀ j, ∑ i, w i * T.matrix i j = T.prices c j)
    (he : DenseLP.obj (T.prices c) (DenseLP.cast u) = DenseLP.obj (T.bounds b) (DenseLP.cast w))
    (x : EdgeVec m) (hx : T.projects x) :
    cost (real c) (real (T.edgePart u)) ≤ cost (real c) x +
      cost (real (T.capPart w)) x - cost (real (T.capPart w)) (real b) := by
  obtain ⟨y,hy⟩ := hx
  let z : T.Cols → ℝ := Sum.elim x y
  let lhs := T.matrix.map (fun v => (v:ℝ)) *ᵥ z
  have hs :
      (∑ k : T.RowId × Bool, lhs (.inl k) * (w (.inl k):ℝ)) ≤
      ∑ k : T.RowId × Bool, (T.bounds b (.inl k):ℝ) * (w (.inl k):ℝ) :=
    sum_le_sum fun k _ => mul_le_mul_of_nonneg_right
      ((T.rows_iff b z k.1).mpr (hy _) k.2) (by exact_mod_cast hw _)
  have hv := T.multiplier c hd z
  rw [T.objective,Fintype.sum_sum_type] at hv
  have hv' : -cost (real c) x =
      (∑ k : T.RowId × Bool, lhs (.inl k) * (w (.inl k):ℝ)) + cost (real (T.capPart w)) x := by
    refine hv.trans (congrArg (_ + ·) ?_)
    exact sum_congr rfl fun i _ => by rw [T.cap_row]; exact mul_comm _ _
  have h' : -cost (real c) (real (T.edgePart u)) =
      (∑ k : T.RowId × Bool, (T.bounds b (.inl k):ℝ) * (w (.inl k):ℝ)) +
        cost (real (T.capPart w)) (real b) := by
    rw [T.objective,DenseLP.obj,Fintype.sum_sum_type] at he
    refine he.trans (congrArg (_ + ·) ?_)
    exact sum_congr rfl fun i _ => mul_comm _ _
  linarith only [hv',h',hs]

variable {f : ℕ → ℕ} (S : DenseLP.Solver f)

def run : QVector m × QVector m :=
  let z := S.run T.matrix (T.bounds b) (T.prices c)
  (T.edgePart z.1,T.capPart z.2)

theorem run_spec (hc : IsCompact {y | T.projects y})
    (he : ∃ y, T.projects y ∧ ∀ i, y i ≤ real b i) :
    TableSolution T b c (T.run b c S).1 (T.run b c S).2 := by
  obtain ⟨hf,hm⟩ := T.bounded b c hc he
  obtain ⟨hp,hs,hd,h⟩ := S.spec T.matrix (T.bounds b) (T.prices c) hf hm
  obtain ⟨hp',hb'⟩ := (T.feasible b _).mp hp
  refine ⟨⟨_,hp'⟩,fun i => ?_,fun i => hs (.inr i),T.price_bound b c hs hd h⟩
  exact Rat.cast_le (K := ℝ) |>.mp (hb' i)


lemma neg_width (x : ℚ) : DenseLP.width (-x) = DenseLP.width x := by simp [DenseLP.width]

lemma orient_width (s : Sense) (k : Bool) : DenseLP.width (orient s k) ≤ 1 := by
  cases s <;> cases k <;> decide

lemma unit_entries (i : T.Rows) (j : T.Cols) : DenseLP.width (T.matrix i j) ≤ 1 := by
  rcases i with (k|e) <;> cases j <;> simp only [matrix,of_apply,Sum.elim_inr,Sum.elim_inl]
  · split
    · rw [neg_width]; exact orient_width _ _
    decide
  · split
    · exact orient_width _ _
    decide
  · split <;> decide
  decide

lemma rhs_width (s : Sense) (k : Bool) (a : ℤ) :
    DenseLP.width (orient s k * a) ≤ max a.natAbs.size 1 := by
  have hz : DenseLP.width 0 ≤ max a.natAbs.size 1 :=
    le_trans (by decide : DenseLP.width 0 ≤ 1) (le_max_right _ _)
  have he : DenseLP.width a = max a.natAbs.size 1 := by
    simp [DenseLP.width]
  cases s <;> cases k <;> simp [orient,neg_width,he,hz]

/-- Doubling each row increases the dimension by at most a factor of two.
The following estimate also includes any missing sign and zero rows. -/
theorem dense_size :
    let s := 2*T.length b c + 2
    Fintype.card T.Rows ≤ s ∧ Fintype.card T.Cols ≤ s ∧
      (∀ i j, DenseLP.width (T.matrix i j) ≤ s) ∧
      (∀ i, DenseLP.width (T.bounds b i) ≤ s) ∧
      ∀ j, DenseLP.width (T.prices c j) ≤ s := by
  let R := Fintype.card T.RowId+m+2
  let C := m+Fintype.card T.Aux+2
  let L := 2*(T.rhsBits+Marginal.bits b+Marginal.bits c+1)+2
  have hr : 0 < R := Nat.succ_pos _
  have hc : 0 < C := Nat.succ_pos _
  have hl : 0 < L := Nat.succ_pos _
  have hr' : R ≤ T.length b c :=
    (Nat.le_mul_of_pos_right _ hc).trans (Nat.le_mul_of_pos_right _ hl)
  have hc' : C ≤ T.length b c :=
    (Nat.le_mul_of_pos_left _ hr).trans (Nat.le_mul_of_pos_right _ hl)
  have hl' : L ≤ T.length b c := Nat.le_mul_of_pos_left _ (Nat.mul_pos hr hc)
  dsimp only [R] at hr'
  dsimp only [C] at hc'
  dsimp only [L] at hl'
  refine ⟨?_,?_,fun i j => (T.unit_entries i j).trans (by omega),?_,?_⟩
  · simp only [Rows,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
    omega
  · simp only [Cols,Fintype.card_sum,Fintype.card_fin]; omega
  · rintro (⟨i,k⟩|e)
    · have h : (T.row i).rhs.natAbs.size ≤ T.rhsBits :=
        Finset.le_sup (f := fun j => (T.row j).rhs.natAbs.size) (mem_univ i)
      exact (rhs_width _ _ (T.row i).rhs).trans (by omega)
    have h : DenseLP.width (b e) ≤ Marginal.bits b :=
      Finset.le_sup (f := fun i => DenseLP.width (b i)) (mem_univ e)
    exact h.trans (by omega)
  rintro (e|j)
  · have h : DenseLP.width (c e) ≤ Marginal.bits c :=
      Finset.le_sup (f := fun i => DenseLP.width (c i)) (mem_univ e)
    change DenseLP.width (-c e) ≤ _
    rw [neg_width]
    exact h.trans (by omega)
  exact (by decide : DenseLP.width 0 ≤ 1).trans (by omega)

theorem run_width :
    Marginal.bits (T.run b c S).1 ≤ f (2*T.length b c+2) ∧
    Marginal.bits (T.run b c S).2 ≤ f (2*T.length b c+2) := by
  obtain ⟨hi,hj,ha,hb,hc⟩ := T.dense_size b c
  obtain ⟨hx,hw⟩ := S.width T.matrix (T.bounds b) (T.prices c) _ hi hj ha hb hc
  exact ⟨Finset.sup_le fun e _ => hx (.inl e),Finset.sup_le fun e _ => hw (.inr e)⟩

end ThinTrees.CostLP.Table

namespace ThinTrees.DenseLP
open CostLP

/-- The LP solver is used once. Read just the edge columns and the dual
multipliers of the coordinate bounds. -/
def Solver.table {f : ℕ → ℕ} (S : Solver f) :
    TableSolver (fun s => f (2*s+2)) where
  poly := S.poly.comp (.add (.mul (.const 2) .id) (.const 2))
  solve T b c := T.run b c S
  correct T b c := T.run_spec b c S
  width T b c _ := T.run_width b c S

end ThinTrees.DenseLP

module

public import ThinTrees.CostTimeBuild

@[expose] public section

/-! # Compiling a product into the rows of an explicit rational LP

A row has coefficient +1 on its listed auxiliary columns, -1 on its
listed edge columns and zero elsewhere. The three senses permit the
normalizing equation, nonnegativity and the vertex caps without extra
variables. A tautology occupies each disabled support or zero-label row.
-/

namespace ThinTrees.CostLP
open Finset Decomposition Marginal

inductive Sense where
  | eq | le | ge

def Sense.holds : Sense → ℝ → ℝ → Prop
  | .eq => Eq
  | .le => (· ≤ ·)
  | .ge => (· ≥ ·)

structure Row (m : ℕ) (α : Type) where
  sense : Sense
  aux : Finset α
  edges : Finset (Fin m)
  rhs : ℤ

structure Table (m : ℕ) where
  Aux : Type
  RowId : Type
  [vars : Fintype Aux]
  [rows : Fintype RowId]
  row : RowId → Row m Aux

attribute [instance] Table.vars Table.rows

variable {n m : ℕ} {α β : Type}

def Row.holds (R : Row m α) (x : EdgeVec m) (y : α → ℝ) :=
  R.sense.holds (∑ j ∈ R.aux, y j) ((∑ i ∈ R.edges, x i) + R.rhs)

def Table.projects (T : Table m) (x : EdgeVec m) := ∃ y : T.Aux → ℝ, ∀ i, (T.row i).holds x y

def Row.rename (R : Row m α) (f : α ↪ β) (D : Label m) : Row m β :=
  ⟨R.sense,R.aux.map f,R.edges ∩ D,R.rhs⟩

theorem Row.rename_iff (R : Row m α) (f : α ↪ β) (D : Label m)
    (x : EdgeVec m) (y : β → ℝ) :
    (R.rename f D).holds x y ↔ R.holds (mask D x) (y ∘ f) := by
  simp only [Row.holds,Row.rename,sum_map,Function.comp_apply,mask,← sum_filter,filter_mem_eq_inter]

namespace Table

abbrev Slot (n m : ℕ) := Fin n × Fin m × Fin n
abbrev Index (n m : ℕ) :=
  Slot n m ⊕ Slot n m ⊕ (Fin n × Fin m) ⊕ (Fin n × Fin n) ⊕ Unit ⊕ Fin m

def sites (r : Fin n) (e : Fin m) : Fin n ↪ Slot n m :=
  ⟨fun v => (r,e,v),fun _ _ h => (Prod.mk.inj (Prod.mk.inj h).2).2⟩

def links (r v : Fin n) (m : ℕ) : Fin m ↪ Slot n m :=
  ⟨fun e => (r,e,v),fun _ _ h => (Prod.mk.inj (Prod.mk.inj h).2).1⟩

@[simp] theorem sites_apply (r : Fin n) (e : Fin m) (v) : sites r e v = (r,e,v) := rfl
@[simp] theorem links_apply (r v : Fin n) (e : Fin m) : links r v m e = (r,e,v) := rfl

def leafRow (G : Graph n m) (Z : Label m) : Index n m → Row m (Slot n m)
  | .inl j => ⟨.ge,{j},∅,0⟩
  | .inr (.inl (r,e,v)) =>
    ⟨.eq,if v ≠ r ∧ (v = G.src e ∨ v = G.dst e) then ∅ else {(r,e,v)},∅,0⟩
  | .inr (.inr (.inl (r,e))) => ⟨.eq,univ.map (sites r e),{e},0⟩
  | .inr (.inr (.inr (.inl (r,v)))) => ⟨.le,univ.map (links r v m),∅,1⟩
  | .inr (.inr (.inr (.inr (.inl _)))) => ⟨.eq,∅,univ,1-(n:ℤ)⟩
  | .inr (.inr (.inr (.inr (.inr e)))) => ⟨.eq,∅,if e ∈ Z then {e} else ∅,0⟩

def leaf (G : Graph n m) (Z : Label m) : Table m where
  Aux := Slot n m
  RowId := Index n m
  row := leafRow G Z

theorem leaf_iff (G : Graph n m) (Z : Label m) (x : EdgeVec m) :
    (leaf G Z).projects x ↔ Spanning G x ∧ ∀ i ∈ Z, x i = 0 := by
  change (∃ y : Slot n m → ℝ, ∀ i, (leafRow G Z i).holds x y) ↔ _
  constructor
  · rintro ⟨y,hy⟩
    refine ⟨⟨?_,fun r => ⟨fun e v => y (r,e,v),?_,?_,?_,?_⟩⟩,?_⟩
    · have h := hy (.inr (.inr (.inr (.inr (.inl ())))))
      simp [leafRow,Row.holds,Sense.holds] at h
      linarith
    · intro e v
      simpa [leafRow,Row.holds,Sense.holds] using hy (.inl (r,e,v))
    · intro e v h
      unfold target at h
      simpa [leafRow,Row.holds,Sense.holds,h] using hy (.inr (.inl (r,e,v)))
    · intro e
      simpa [leafRow,Row.holds,Sense.holds] using hy (.inr (.inr (.inl (r,e))))
    · intro v
      simpa [leafRow,Row.holds,Sense.holds] using hy (.inr (.inr (.inr (.inl (r,v)))))
    · intro e h
      simpa [leafRow,Row.holds,Sense.holds,h,eq_comm] using
        hy (.inr (.inr (.inr (.inr (.inr e)))))
  rintro ⟨⟨hs,h⟩,hz⟩
  choose y hy using h
  refine ⟨fun i => y i.1 i.2.1 i.2.2,?_⟩
  rintro (⟨r,e,v⟩|⟨r,e,v⟩|⟨r,e⟩|⟨r,v⟩|_|e)
  · simpa [leafRow,Row.holds,Sense.holds] using (hy r).nn e v
  · by_cases h : target G r e v
    · unfold target at h
      simp [leafRow,Row.holds,Sense.holds,h]
    have he := (hy r).support e v h
    unfold target at h
    simp [leafRow,Row.holds,Sense.holds,h,he]
  · simpa [leafRow,Row.holds,Sense.holds] using (hy r).mass e
  · simpa [leafRow,Row.holds,Sense.holds] using (hy r).cap v
  · simp [leafRow,Row.holds,Sense.holds]; linarith
  · by_cases h : e ∈ Z
    · simp [leafRow,Row.holds,Sense.holds,h,hz e h]
    simp [leafRow,Row.holds,Sense.holds,h]

def join (D : Label m) (L R : Table m) : Table m where
  Aux := L.Aux ⊕ R.Aux
  RowId := L.RowId ⊕ R.RowId
  row := Sum.elim (fun i => (L.row i).rename Function.Embedding.inl D)
    (fun j => (R.row j).rename Function.Embedding.inr Dᶜ)

theorem join_iff (D : Label m) (L R : Table m) (x : EdgeVec m) :
    (join D L R).projects x ↔ L.projects (mask D x) ∧ R.projects (mask Dᶜ x) := by
  constructor
  · rintro ⟨y,hy⟩
    exact ⟨⟨fun i => y (.inl i),fun i =>
        (Row.rename_iff _ Function.Embedding.inl D x y).mp (hy (.inl i))⟩,
      ⟨fun j => y (.inr j),fun j =>
        (Row.rename_iff _ Function.Embedding.inr Dᶜ x y).mp (hy (.inr j))⟩⟩
  rintro ⟨⟨l,hl⟩,⟨r,hr⟩⟩
  refine ⟨Sum.elim l r,?_⟩
  rintro (i|j)
  · exact (Row.rename_iff _ Function.Embedding.inl D x (Sum.elim l r)).mpr (hl i)
  exact (Row.rename_iff _ Function.Embedding.inr Dᶜ x (Sum.elim l r)).mpr (hr j)

end Table

namespace Formulation

def table : Formulation m → Table m
  | .leaf _ G Z => Table.leaf G Z
  | .split A L R => .join A L.table R.table

theorem table_exact (P : Formulation m) (x : EdgeVec m) :
    P.table.projects x ↔ P.projects x := by
  induction P generalizing x with
  | leaf => exact Table.leaf_iff _ _ _
  | split D L R hl hr => rw [table,Table.join_iff,hl,hr,projects]

theorem table_dimensions (P : Formulation m) :
    Fintype.card P.table.Aux = P.auxCount ∧ Fintype.card P.table.RowId = P.rows := by
  induction P with
  | leaf n G Z =>
    change Fintype.card (Table.Slot n m) = n*n*m ∧
      Fintype.card (Table.Index n m) = rowBound n m
    simp [Table.Slot,Table.Index,rowBound,Fintype.card_prod,Fintype.card_sum]
    ring_nf
    trivial
  | split D L R hl hr =>
    change Fintype.card (L.table.Aux ⊕ R.table.Aux) = L.auxCount + R.auxCount ∧
      Fintype.card (L.table.RowId ⊕ R.table.RowId) = L.rows + R.rows
    rw [Fintype.card_sum,Fintype.card_sum,hl.1,hl.2,hr.1,hr.2]
    exact ⟨rfl,rfl⟩

theorem rhs_bound (P : Formulation m) (i : P.table.RowId) :
    (P.table.row i).rhs.natAbs ≤ P.maxOrder + 1 := by
  induction P with
  | leaf n G Z =>
    change Table.Index n m at i
    change (Table.leafRow G Z i).rhs.natAbs ≤ n+1
    rcases i with (_|⟨_,_,_⟩|⟨_,_⟩|⟨_,_⟩|_|_) <;> simp only [Table.leafRow] <;> omega
  | split D L R hl hr =>
    change L.table.RowId ⊕ R.table.RowId at i
    rw [maxOrder]
    cases i with
    | inl i => exact (hl i).trans (Nat.add_le_add_right (le_max_left _ _) _)
    | inr j => exact (hr j).trans (Nat.add_le_add_right (le_max_right _ _) _)

end Formulation
end ThinTrees.CostLP

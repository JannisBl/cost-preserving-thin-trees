module

public import ThinTrees.IntegerPowers

@[expose] public section

/-! # An explicit sparse integer LP for each test in Section 2.4

Both sides of a row are lists of unit coefficients, with an optional
constant one on the right. Repeated columns are allowed. Nonnegativity
is part of the standard form. Multiplying each link row by two removes
the halves. Deleted links have vacuous rows and zero cost.
-/

namespace ThinTrees.Site.Demand
open Finset

structure Row (V : Type) where
  left : List V
  right : List V
  eq : Bool
  one : Bool := false

structure Table (V R : Type) where
  rows : R → Row V
  price : V → ℕ

namespace Table
variable {V R : Type} [Fintype V]

def Fits (T : Table V R) (x : V → ℝ) :=
  (∀ v, 0 ≤ x v) ∧ ∀ i, let r := T.rows i
    let l := (r.left.map x).sum
    let u := (r.right.map x).sum + if r.one then 1 else 0
    if r.eq then l = u else l ≤ u

def value (T : Table V R) (x : V → ℚ) := ∑ v, (T.price v:ℚ)*x v
def objective (T : Table V R) (x : V → ℝ) := ∑ v, (T.price v:ℝ)*x v

theorem cast (T : Table V R) (x : V → ℚ) :
    (T.value x:ℝ) = T.objective (fun v => (x v:ℝ)) := by simp [value,objective]

/-- A standard LP interface, with no hypothesis about demands or cuts.
All costs are nonnegative so a feasible program is bounded below. -/
structure Solver where
  run {V R : Type} [Fintype V] [Fintype R] : Table V R → Option (V → ℚ)
  spec {V R : Type} [Fintype V] [Fintype R] (T : Table V R) :
    match run T with
    | none => ∀ y, ¬ T.Fits y
    | some x => T.Fits (fun v => (x v:ℝ)) ∧
        ∀ y, T.Fits y → (T.value x:ℝ) ≤ T.objective y

end Table

abbrev Col (r e : ℕ) := (Fin r × Fin r) ⊕ Fin e ⊕ Fin r
abbrev Idx (r e : ℕ) := Fin r ⊕ (Fin r × Fin r) ⊕ (Fin r × Fin r × Fin r) ⊕ Fin r ⊕ Fin e ⊕ Unit

variable {n m N t : ℕ} {P : Site n m}
local notation "V" => Fin (P.rank+1)
local notation "C" => Col (P.rank+1) P.ne
local notation "R" => Idx (P.rank+1) P.ne

def unpack (x : C → ℝ) : Metric P where
  d i j := x (.inl (i,j))
  z e := x (.inr (.inl e))
  p i := x (.inr (.inr i))

def pack (L : Metric P) : C → ℝ :=
  Sum.elim (fun ij => L.d ij.1 ij.2) (Sum.elim L.z L.p)

theorem pack_spec (L : Metric P) : unpack (pack L) = L := rfl

def instanceLP (M : Demand P N) (A : Tails P t) (D : Finset V) : Table C R where
  price := Sum.elim (fun _ => 0) (Sum.elim (fun e => if e ∈ Metric.live P D then 1 else 0)
    (fun i => if i ∈ Dᶜ then t else 0))
  rows := Sum.elim (fun i => ⟨[.inl (i,i)],[],true,false⟩)
    (Sum.elim (fun ij => ⟨[.inl ij],[.inl (ij.2,ij.1)],true,false⟩)
    (Sum.elim (fun ijk => ⟨[.inl (ijk.1,ijk.2.2)],
      [.inl (ijk.1,ijk.2.1),.inl ijk.2],false,false⟩)
    (Sum.elim (fun i => if D.Nonempty then ⟨[.inr (.inr i)],[],true,false⟩ else ⟨[],[],true,false⟩)
    (Sum.elim (fun e =>
      if e ∈ Metric.live P D then
        let i := P.H.src e
        let j := P.H.dst e
        ⟨[.inl (i,j),.inl (i,j)],[.inr (.inl e),.inr (.inl e),.inr (.inr i),.inr (.inr j)],false,false⟩
      else ⟨[],[],true,false⟩)
      (fun _ => ⟨List.ofFn (fun i => .inl (M.term A D i true,M.term A D i false)),[],true,true⟩)))))

variable (M : Demand P N) (A : Tails P t) (D : Finset (Fin (P.rank+1)))

theorem instance_fits (x : C → ℝ) :
    (instanceLP M A D).Fits x ↔
      (unpack x).Feasible D ∧ (unpack x).length D M A = 1 := by
  constructor
  · rintro ⟨hn,h⟩
    refine ⟨⟨fun i j => hn _,fun i => ?_,fun i j => ?_,fun i j k => ?_,
      fun e => hn _,fun i => hn _,fun hd i => ?_,fun e he => ?_⟩,?_⟩
    · simpa [instanceLP,unpack] using h (.inl i)
    · simpa [instanceLP,unpack] using h (.inr (.inl (i,j)))
    · simpa [instanceLP,unpack] using h (.inr (.inr (.inl (i,j,k))))
    · simpa [instanceLP,unpack,hd] using h (.inr (.inr (.inr (.inl i))))
    · have hh := h (.inr (.inr (.inr (.inr (.inl e)))))
      simp [instanceLP,he] at hh
      simp only [unpack]; linarith only [hh]
    · simpa [instanceLP,unpack,Metric.length,List.sum_ofFn,Function.comp_def] using
        h (.inr (.inr (.inr (.inr (.inr ())))))
  · rintro ⟨hf,hl⟩
    constructor
    · rintro (⟨i,j⟩|e|i)
      · exact hf.nonneg i j
      · exact hf.znn e
      · exact hf.pnn i
    rintro (i|⟨i,j⟩|⟨i,j,k⟩|i|e|u)
    · simpa [instanceLP,unpack] using hf.diag i
    · simpa [instanceLP,unpack] using hf.symm i j
    · simpa [instanceLP,unpack] using hf.tri i j k
    · by_cases hd : D.Nonempty
      · simpa [instanceLP,unpack,hd] using hf.deletion hd i
      simp [instanceLP,hd]
    · by_cases he : e ∈ Metric.live P D
      · simp [instanceLP,he]
        have hh := hf.link e he
        simp only [unpack] at hh
        linarith only [hh]
      simp [instanceLP,he]
    · simpa [instanceLP,unpack,Metric.length,List.sum_ofFn,Function.comp_def] using hl

theorem instance_cost (x : C → ℝ) :
    (instanceLP M A D).objective x = (unpack x).cost D t := by
  simp only [Table.objective,Fintype.sum_sum_type,instanceLP,Sum.elim_inl,Sum.elim_inr,
    Nat.cast_zero,zero_mul,sum_const_zero,zero_add,Metric.cost,unpack]
  simp [ite_mul, mul_sum]
  rw [show Dᶜ = univ.filter (fun i => i ∉ D) by ext; simp,sum_filter]
  simp

theorem table_size :
    let T := instanceLP M A D
    let r := P.rank+1
    Fintype.card C = r*r + (P.ne+r) ∧
    Fintype.card R = r + (r*r + (r*(r*r) + (r + (P.ne+1)))) ∧
    (∀ v, T.price v ≤ t+1) ∧
    (∀ i, (T.rows i).left.length + (T.rows i).right.length ≤ N+6) := by
  refine ⟨by simp [Col],by simp [Idx],?_,?_⟩
  · rintro (ij|e|i) <;> simp [instanceLP] <;> split <;> omega
  · rintro (i|ij|ijk|i|e|u) <;> simp [instanceLP] <;> split <;> simp

end ThinTrees.Site.Demand

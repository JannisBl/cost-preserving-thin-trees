module

public import ThinTrees.RuntimeEntropySelected

@[expose] public section

/-! # A terminal program shared across all sign decisions

Rows and matrix entries store one affine table per coefficient.
The objective, initial point and active mask use the same table
format. Reading a selected subset instantiates the binary SDP. -/

namespace ThinTrees.RuntimeRetained
open Midpoint Midpoint.SDP Midpoint.SDP.Ellipsoid RuntimeTerminal
open RuntimeEllipsoid (vector indicator)
open ThinTrees.Runtime (maskOf)
open Marginal
open Turing.MultiTapeTM ComputableInPolyTime

abbrev Coeff := Entry × List Entry
abbrev encCoeff := encProd encEntry (encList encEntry)
abbrev Tables := List Coeff × List (List Coeff) × List ℕ
abbrev encTables := encProd (encList encCoeff)
  (encProd (encList (encList encCoeff)) (encList encUnary))
abbrev Description := Tables × List Entry × List Entry × List Entry × ℚ × List ℕ
abbrev encDescription := encProd encTables (encProd (encList encEntry)
  (encProd (encList encEntry) (encProd (encList encEntry) (encProd encRat (encList encUnary)))))

def read (s : List Bool) (p : Coeff) : Entry :=
  (value (indicator s) p.1,p.2.map (value (indicator s)))

def realize (s : List Bool) (p : Tables) : ProgramData :=
  (p.1.map (read s),p.2.1.map (fun row => row.map (read s)),p.2.2)

def params (p : Description) (s : List Bool) (δ : ℚ) : Input :=
  (realize s p.1,p.2.1.map (value (indicator s)),p.2.2.1.map (value (indicator s)),
    p.2.2.2.1.map (fun t => decide (value (indicator s) t = 1)),p.2.2.2.2.1,δ)

section Time
variable {X : Type} {enc : X ↪ List Bool} {s : X → List Bool}
    (hs : ComputableInPolyTime s enc encBits)
include hs

theorem read_time {p : X → Coeff} (hp : ComputableInPolyTime p enc encCoeff) :
    ComputableInPolyTime (fun i => read (s i) (p i)) enc encEntry := by
  have h := RuntimeEllipsoid.indicator_time.comp hs
  exact (value_time h hp.fst').prod (mapWithInput (f := fun i => value (indicator (s i)))
    hp.snd' (value_time (h.comp (fst _ _)) (snd _ _)))

theorem realize_time {p : X → Tables} (hp : ComputableInPolyTime p enc encTables) :
    ComputableInPolyTime (fun i => realize (s i) (p i)) enc encProgram := by
  have hr := mapWithInput (f := fun i => read (s i)) hp.fst'
    (read_time (hs.comp (fst _ _)) (snd _ _))
  have hu := hs.comp (fst enc (encList encCoeff))
  have hb := mapWithInput (f := fun i row => row.map (read (s i))) hp.snd'.fst'
    (mapWithInput (f := fun i : X × List Coeff => read (s i.1)) (snd enc (encList encCoeff))
      (read_time (hu.comp (fst _ _)) (snd _ _)))
  exact hr.prod (hb.prod hp.snd'.snd')

theorem params_time {p : X → Description} {δ : X → ℚ}
    (hp : ComputableInPolyTime p enc encDescription)
    (hδ : ComputableInPolyTime δ enc encRat) :
    ComputableInPolyTime (fun i => params (p i) (s i) (δ i)) enc encInput := by
  have h := value_time ((RuntimeEllipsoid.indicator_time.comp hs).comp (fst enc encEntry))
    (snd enc encEntry)
  have ha := mapWithInput (f := fun i => value (indicator (s i))) hp.snd'.fst' h
  have hb := mapWithInput (f := fun i => value (indicator (s i))) hp.snd'.snd'.fst' h
  have hc := mapWithInput (f := fun i t => decide (value (indicator (s i)) t = 1))
    hp.snd'.snd'.snd'.fst' (rat_eq' h (const 1))
  exact (realize_time hs hp.fst').prod (ha.prod (hb.prod
    (((bits_encList_polyTime encBool).2.comp hc).prod (hp.snd'.snd'.snd'.snd'.fst'.prod hδ))))

end Time

noncomputable section
variable {n : ℕ} {O : Label n} {G D : Type}
    (e : Fin (Fintype.card (Coord O)) ≃ Coord O) (u : V O ≃ Fin (Fintype.card (V O)))
    (R : Program (V O) ↥O G D) (g : V O)

def affine (F : Label n → (Coord O → ℚ) → ℚ) : Coeff :=
  (sample (fun s => F s 0),List.ofFn fun i => sample fun s => F s 0 - F s (Pi.single (e i) 1))

theorem read_eq (s : Label n) (F : Label n → (Coord O → ℚ) → ℚ)
    (hf : ∀ x, Split fun t => F t x) :
    read (maskOf s) (affine e F) = coefficients e (F s) := by
  have h (i : Fin (Fintype.card (Coord O))) :=
    value_sample s ((hf 0).sub (hf (Pi.single (e i) 1)))
  simp only [read,affine,value_sample s (hf 0),List.map_ofFn,Function.comp_def,h]
  rfl

def tables : Tables :=
  (Finset.univ.toList.map fun i : Scalar (V O) ↥O => affine e (fun s => scalar (signs O s) i),
   List.ofFn fun i => List.ofFn fun j =>
     affine e (fun s x => matrixQ R (signs O s) g x (u.symm i) (u.symm j)),
   Finset.univ.toList.map fun i => (u i).val)

def price (i : Coord O) (s : Label n) := prices R (signs O s) i
def initial (i : Coord O) (s : Label n) := start (signs O s) i
def enabled (i : Coord O) (s : Label n) : ℚ := if RuntimeTerminal.active (signs O s) i then 1 else 0

theorem price_split (i : Coord O) : Split (price R i) := by
  cases i with
  | inr t => exact Split.fixed _
  | inl a =>
    apply Split.one a.val
    intro s t he
    by_cases h : a.val ∈ t <;> simp [price,prices,signs,he,h]

theorem initial_split (i : Coord O) : Split (initial i) := by
  cases i with
  | inr t => exact Split.fixed _
  | inl a =>
    apply Split.one a.val
    intro s t he
    by_cases h : a.val ∈ t <;> simp [initial,start,rationalCenter,signs,he,h]

theorem enabled_split (i : Coord O) : Split (enabled i) := by
  cases i with
  | inr t => exact Split.fixed (n := n) (enabled (O := O) (.inr t) ∅)
  | inl a =>
    apply Split.one a.val
    intro s t he
    by_cases h : a.val ∈ t <;> simp [enabled,RuntimeTerminal.active,signs,he,h]

def address (i : Fin n) : ℕ :=
  if h : i ∈ O then (e.symm (.inl ⟨i,h⟩)).val else Fintype.card (Coord O)

def data (c : ℚ) : Description :=
  (tables e u R g,List.ofFn fun i => sample (price R (e i)),
    List.ofFn fun i => sample (initial (e i)),List.ofFn fun i => sample (enabled (e i)),
    c,List.ofFn (address e))

variable {c ε : ℚ} (hc : (c : ℝ) = R.C) (hε : (ε : ℝ) = R.ε)
include hc hε

theorem tables_eq (s : Label n) :
    realize (maskOf s) (tables e u R g) = program e u R (signs O s) g := by
  have hr (i : Scalar (V O) ↥O) :=
    read_eq e s (fun t => scalar (signs O t) i) (scalar_split i)
  have hb (i j : V O) :=
    read_eq e s (fun t x => matrixQ R (signs O t) g x i j)
      (fun x => matrix_split R g hc hε x i j)
  simp only [realize,tables,program,rows,block,List.map_map,List.map_ofFn,Function.comp_def,hr,hb]

theorem params_eq (s : Label n) (δ : ℚ) :
    params (data e u R g c) (maskOf s) δ = request e u R (signs O s) g c δ := by
  have h₁ (i : Coord O) := value_sample s (price_split R i)
  have h₂ (i : Coord O) := value_sample s (initial_split i)
  have h₃ (i : Coord O) :
      decide (value (indicator (maskOf s)) (sample (enabled i)) = 1) = RuntimeTerminal.active (signs O s) i := by
    rw [value_sample s (enabled_split i),enabled]
    cases RuntimeTerminal.active (signs O s) i <;> simp
  simp only [params,data,tables_eq e u R g hc hε,request,List.map_ofFn,Function.comp_def,h₁,h₂,h₃]
  rfl

end
end ThinTrees.RuntimeRetained

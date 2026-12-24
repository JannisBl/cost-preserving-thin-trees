module

public import ThinTrees.RuntimeEntropyOrder
public import ThinTrees.ThresholdScan

@[expose] public section

/-! # Sparse arithmetic expressions for explicit threshold rows

A monomial reads the target, center and test vector from the dynamic
input. The coefficients and variable addresses belong to the explicit
row description. -/

namespace ThinTrees.RuntimeThreshold
open Turing.MultiTapeTM ComputableInPolyTime
open DenseLP.Binary (encVec)

abbrev Atom := Bool × Bool × ℕ
abbrev Term := ℚ × List Atom
abbrev Expr := List Term
abbrev encAtom := encProd encBool (encProd encBool encUnary)
abbrev encTerm := encProd encRat (encList encAtom)
abbrev encExpr := encList encTerm

def arg (b : ℚ) (x y : List ℚ) (p : Atom) :=
  if p.1 then b else if p.2.1 then x.getD p.2.2 0 else y.getD p.2.2 0

def mon (b : ℚ) (x y : List ℚ) (t : Term) :=
  t.1 * (t.2.map (arg b x y)).prod

def val (b : ℚ) (x y : List ℚ) (a : Expr) := (a.map (mon b x y)).sum

section Time
variable {X : Type} {enc : X ↪ List Bool} {b : X → ℚ} {x y : X → List ℚ}
    (hb : ComputableInPolyTime b enc encRat) (hx : ComputableInPolyTime x enc encVec)
    (hy : ComputableInPolyTime y enc encVec)
include hb hx hy

theorem mon_time {t : X → Term} (ht : ComputableInPolyTime t enc encTerm) :
    ComputableInPolyTime (fun i => mon (b i) (x i) (y i) (t i)) enc encRat := by
  have hp := fst enc encAtom
  have hq := snd enc encAtom
  refine rat_mul' ht.fst' (rat_prod.comp (mapWithInput
    (f := fun i => arg (b i) (x i) (y i)) ht.snd' ?_))
  exact hq.fst'.ite (hb.comp hp) (hq.snd'.fst'.ite
    (listGetDWithInput (hx.comp hp) hq.snd'.snd' 0)
    (listGetDWithInput (hy.comp hp) hq.snd'.snd' 0))

theorem val_time {a : X → Expr} (ha : ComputableInPolyTime a enc encExpr) :
    ComputableInPolyTime (fun i => val (b i) (x i) (y i) (a i)) enc encRat := by
  have hp := fst enc encTerm
  exact rat_sum.comp (mapWithInput (f := fun i => mon (b i) (x i) (y i)) ha
    (mon_time (hb.comp hp) (hx.comp hp) (hy.comp hp) (snd _ _)))

end Time

def lit (q : ℚ) : Expr := [(q,[])]
def variableAt (p : Atom) : Expr := [(1,[p])]
def times (a c : Expr) : Expr :=
  a.flatMap fun t => c.map fun u => (t.1 * u.1,t.2 ++ u.2)
def minus (a c : Expr) := a ++ times (lit (-1)) c

noncomputable def total {ι : Type} (s : Finset ι) (f : ι → Expr) : Expr :=
  s.toList.flatMap f

variable (b : ℚ) (x y : List ℚ)

@[simp] theorem val_lit (q : ℚ) : val b x y (lit q) = q := by simp [val,lit,mon]

@[simp] theorem val_variableAt (p : Atom) : val b x y (variableAt p) = arg b x y p := by
  simp [val,variableAt,mon]

@[simp] theorem val_append (a c : Expr) : val b x y (a ++ c) = val b x y a + val b x y c := by
  simp [val]

@[simp] theorem val_times (a c : Expr) : val b x y (times a c) = val b x y a * val b x y c := by
  have h (t : Term) : val b x y (c.map fun u => (t.1 * u.1,t.2 ++ u.2)) =
      mon b x y t * val b x y c := by
    induction c with
    | nil => simp [val]
    | cons u c ih =>
      simp only [val,List.map_cons,List.sum_cons] at ih ⊢
      rw [ih,mul_add]
      simp only [mon,List.map_append,List.prod_append]
      ring
  induction a with
  | nil => simp [times,val]
  | cons t a ih =>
    rw [times,List.flatMap_cons,val_append,h,← times,ih]
    simp [val,add_mul]

@[simp] theorem val_minus (a c : Expr) : val b x y (minus a c) = val b x y a - val b x y c := by
  simp [minus,sub_eq_add_neg]

@[simp] theorem val_total {ι : Type} (s : Finset ι) (f : ι → Expr) :
    val b x y (total s f) = ∑ i ∈ s, val b x y (f i) := by
  have h (l : List ι) : val b x y (l.flatMap f) = (l.map fun i => val b x y (f i)).sum := by
    induction l with
    | nil => simp [val]
    | cons i l ih => simp only [List.flatMap_cons,val_append,ih,List.map_cons,List.sum_cons]
  rw [total,h,Finset.sum_map_toList]

end ThinTrees.RuntimeThreshold

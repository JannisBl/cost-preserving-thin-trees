module

public import ThinTrees.RuntimeFace
public import ThinTrees.RuntimeDeletionBalls
public import ThinTrees.RuntimeDeletionMetric

@[expose] public section

/-! # The state of a refinement attempt

Keep the ordered vertices and edges of each quotient, the vertex bags,
a map back to original edge labels, and the numerator and denominator
of the current strength. Quotient indices are unary. Strengths and the
original point are binary. -/

namespace ThinTrees.Runtime.ExecSites
open Turing.MultiTapeTM
open Deletion (encIds)
open Deletion.Orient (Quotient encQuotient)
open Deletion.Visit (Bags encBags Out encOut)
open DenseLP.Binary (encVec)
open Marginal Refined

abbrev Rate := ℕ × ℕ
abbrev encRate := encProd encNat encNat
abbrev Cell := (Quotient × Bags) × List ℕ × Rate
abbrev encCell := encProd (encProd encQuotient encBags) (encProd encIds encRate)
abbrev encFamily := encList encCell
abbrev Trial := Point × ℕ × List Cell × Face.Trees
abbrev encTrial := encProd encPoint (encProd encUnary (encProd encFamily Face.encTrees))
abbrev Mean := List (List ℚ)
abbrev encMean := encList encVec
abbrev Report := Out × Mean × List ℚ
abbrev encReport := encProd encOut (encProd encMean encVec)

variable {n m t : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}

def rate (p : Site.DenseSearch.Price) : Rate := (p.num,p.den)

def cell (P : Site n m) (r : Site.DenseSearch.Price) : Cell :=
  ((graph P.H,Deletion.Visit.bags P),List.ofFn (fun e => (P.label e).val),rate r)

def family (A : Refined T) (v : Refined.Prices A) :=
  List.ofFn fun i => cell (A.site i) (v.atSite i)

def order (P : Pool T) : LeafLP.Order P.Edge where
  elems := List.ofFn (finSigmaFinEquiv (n := P.ne)).symm
  nodup := List.nodup_ofFn.mpr (Equiv.injective _)
  all := fun e => List.mem_ofFn.mpr ((finSigmaFinEquiv (n := P.ne)).symm.surjective e)

def address (P : Pool T) (e : P.Edge) := (e.1.val,e.2.val)

def ends (P : Pool T) (e : P.Edge) :=
  ((Form.Prices.src P e).val,(Form.Prices.dst P e).val)


abbrev Signed := Point × ℕ × ℕ × List (GraphData × List ℕ) × Mean
abbrev encSigned := encProd encPoint (encProd encUnary (encProd encUnary
  (encProd (encList (encProd encGraphData (encList encNat))) encMean)))

def signed {n m t b : ℕ} {G : Graph (n+1) m} {z : QVector m} {T : Pack G (real z) t}
    (Q : Bundle T b) (L : Matrix (Fin n) (Fin n) ℚ) : Signed :=
  (point G z,t,b,List.ofFn (fun i => (graph (Q.H i),List.ofFn
    (fun e => (Q.label ⟨i,e⟩).val))),Deletion.Metric.table L)

def penalty {P : Pool T} (H : History P) (e : P.Edge) : ℚ :=
  let j := ticks n t (Fintype.card P.Edge)
  (j:ℚ)⁻¹ * (∑ i ∈ Finset.range j, (H i).penalty e)

def Sound (A : Refined T) (r : Report) : Prop :=
  (r.1 = [] ∧ ∃ H : History A.pool, ValidHistory H (rounds A.pool) ∧
    r.2 = (Deletion.Metric.table (exactMean H),(order A.pool).elems.map (penalty H))) ∨
  (r.1 = Deletion.Visit.stopped ∧ ¬ Favorable t) ∨
  ∃ (i : Fin A.q), ∃ U W, r.1 = Deletion.Visit.found i.val
    (Deletion.Round.ids U) (Deletion.Round.ids W) ∧ (A.site i).Test t (tau t) U W

def Good (run : Trial → Report) : Prop :=
  ∀ {n m t} {G : Graph (n+1) m} {z : QVector m} {T : Pack G (real z) t}
    (A : Refined T) (v : Refined.Prices A), 0 < n → Gate t → real z ∈ G.poly →
    Sound A (run (point G z,t,family A v,Face.trees T))

end ThinTrees.Runtime.ExecSites

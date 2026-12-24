module

public import ThinTrees.ExecTemplateOrder
public import ThinTrees.RuntimePresentation

@[expose] public section

/-! # Reading program parameters in order

Each lookup reads either the original label or an ordinal in the
ordered active set. The latter is used to address the rational chart. -/

namespace ThinTrees.ExecTemplate
open ThinTrees.Runtime Runtime.Halving Runtime.PrizeWalk RuntimeThreshold Marginal
open Midpoint Midpoint.Program RuntimeEntropy.ChartOrder
open RuntimeEllipsoid (vector)

def ids (x : Form) := Augmentation.edges x.1.1
def count (x : Form) := (ids x).length
def grids (x : Form) := x.2.2.1.length
def bins (x : Form) := x.2.2.2.1.length
def eps (x : Form) := x.2.2.2.2.1
def coeff (x : Form) := x.2.2.2.2.2
def path (x : Form) := x.2.1
def prize (x : Form) (i : ℕ) := x.1.2.getD i 0
def scale (x : Form) (j : ℕ) := (x.2.2.2.1.getD j (0,0)).2
def value (x : Form) (a : ℕ) := (x.2.2.1.getD a ((0,0),0)).2
def label (x : Form) (i : ℕ) := (ids x).getD i 0
def idx (x : Form) (k : ℕ) := (ids x).idxOf k
def owner (x : Form) (a : ℕ) := idx x (x.2.2.1.getD a ((0,0),0)).1.1
def endpoint (x : Form) (t : Token) :=
  if t.2 then count x + idx x t.1 else idx x t.1

abbrev Vid (O : Label m) := ↥O × Bool

variable {m : ℕ} {O : Label m} {G D : Type} [Fintype G] [Fintype D]
    {R : Program (Vid O) ↥O G D} {x : Form} {e : Index ↥O} {g : Index G} {d : Index D}

structure Data (R : Program (Vid O) ↥O G D) (x : Form) (e : Index ↥O) (g : Index G)
    (d : Index D) : Prop where
  labels : ids x = List.ofFn (fun i => (e.symm i).val.val)
  ng : grids x = Fintype.card G
  nd : bins x = Fintype.card D
  he : eps x = Threshold.repr R.ε
  hc : coeff x = Threshold.repr R.C
  hs : (path x).Nodup
  hp : ∀ t, t ∈ path x ↔ ∃ ij ∈ R.path, PrizePath.edge ij = t
  pp : ∀ i, prize x (e i).val = Threshold.repr (R.p i)
  tt : ∀ j, scale x (d j).val = Threshold.repr (R.t j)
  qq : ∀ a, value x (g a).val = Threshold.repr (R.q a)
  who : ∀ a, owner x (g a).val = (e (R.edge a)).val
  hl : ∀ i, R.left i = (i,false)
  hr : ∀ i, R.right i = (i,true)

namespace Data
variable (h : Data R x e g d)
include h

lemma size : count x = Fintype.card ↥O := by rw [count,h.labels,List.length_ofFn]

lemma label_eq (i : ↥O) : label x (e i).val = i.val.val := by
  rw [label,h.labels,lookup,Equiv.symm_apply_apply]

lemma idx_eq (i : ↥O) : idx x i.val.val = (e i).val := by
  have hd : (ids x).Nodup := by
    rw [h.labels,List.nodup_ofFn]
    exact fun j k he => e.symm.injective (Subtype.ext (Fin.ext he))
  have hb : (e i).val < (ids x).length := by rw [h.labels,List.length_ofFn]; exact (e i).isLt
  have ha : (ids x)[(e i).val] = i.val.val := by
    rw [← List.getD_eq_getElem _ 0 hb]
    exact h.label_eq _
  rw [idx,← ha,hd.idxOf_getElem]

lemma endpoint_eq (i : Vid O) : endpoint x (token (Active.embed i)) = (vertex e i).val := by
  rcases i with ⟨i,_|_⟩ <;>
    simp only [endpoint,token,Active.embed,h.idx_eq,h.size,Bool.false_eq_true,↓reduceIte,
      vertex_left,vertex_right]

end Data
end ThinTrees.ExecTemplate

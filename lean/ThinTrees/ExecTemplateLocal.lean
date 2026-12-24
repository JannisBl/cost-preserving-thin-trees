module

public import ThinTrees.ExecTemplateExpr

@[expose] public section

/-! # Identifying all local row expressions -/

namespace ThinTrees.ExecTemplate
open ThinTrees.Runtime Runtime.Halving RuntimeThreshold Marginal
open Midpoint Midpoint.Program RuntimeEntropy.ChartOrder
open RuntimeEllipsoid (vector)

variable {m : ℕ} {O : Label m} {G D : Type} [Fintype G] [Fintype D]
    {R : Program (Vid O) ↥O G D} {x : Form} {e : Index ↥O} {g : Index G} {d : Index D}


def inst (x : Form) (e : Index ↥O) (g : Index G) (d : Index D) :
    Threshold.Row ↥O G D → Template
  | .nn i j => makeNn x (vertex e i).val (vertex e j).val
  | .tri i j k => makeTri x (vertex e i).val (vertex e j).val (vertex e k).val
  | .diameter i j => makeDiameter x (vertex e i).val (vertex e j).val
  | .lower w => makeLower x (e w).val
  | .prize w => makePrize x (e w).val
  | .edge w => makeEdge x (e w).val
  | .subN a i j => makeSubN x (g a).val (vertex e i).val (vertex e j).val
  | .subT a i j k => makeSubT x (g a).val (vertex e i).val (vertex e j).val (vertex e k).val
  | .resN a i j => makeResN x (g a).val (vertex e i).val (vertex e j).val
  | .resT a i j k => makeResT x (g a).val (vertex e i).val (vertex e j).val (vertex e k).val
  | .uLo a => makeULo x (g a).val
  | .uHi a => makeUHi x (g a).val
  | .cLo a => makeCLo x (g a).val
  | .cHi a => makeCHi x (g a).val
  | .qc a => makeQc x (g a).val
  | .psi a => makePsi x (g a).val
  | .own a => makeOwn x (g a).val
  | .bessel a => makeBessel x (g a).val
  | .tangent a b w => makeTangent x (g a).val (g b).val (e w).val
  | .psd l => makePsd x (d l).val
  | .kernel l i j => makeKernel x (d l).val (vertex e i).val (vertex e j).val
  | .score l w => makeScore x (d l).val (e w).val
  | .target => makeTarget x

lemma repr_one : Threshold.repr 1 = 1 := by simpa using repr_rat 1
lemma repr_neg_one : Threshold.repr (-1) = -1 := by simpa using repr_rat (-1)

namespace Data
variable (h : Data R x e g d)
include h

lemma gap_eq (i : ↥O) : gap x (e i).val =
    proj (chart e g d).symm Chart.Nidx 0 (R.left i) (R.right i) := by
  rw [gap,h.hl,h.hr,← h.N_eq,vertex_left,vertex_right,h.size]

lemma dist_eq (a : G) (i : ↥O) : dist x (g a).val (e i).val =
    proj (chart e g d).symm (Chart.Didx a) 0 (R.left i) (R.right i) := by
  rw [dist,h.hl,h.hr,← h.B_eq,vertex_left,vertex_right,h.size]

lemma cross_eq (l : D) (i : ↥O) : cross x (d l).val (e i).val =
    proj (chart e g d).symm (Chart.Kidx l) 1 (R.left i) (R.right i) := by
  rw [cross,h.hl,h.hr,← h.K_eq,vertex_left,vertex_right,h.size]

set_option maxHeartbeats 1200000 in
lemma local_eq (r : Threshold.Row ↥O G D) (hp : ∀ l, r ≠ .psd l)
    (hb : ∀ a, r ≠ .bessel a) (ht : r ≠ .target) :
    inst x e g d r = template (chart e g d).symm R r := by
  cases r
  case psd => exact (hp _ rfl).elim
  case bessel => exact (hb _ rfl).elim
  case target => exact (ht rfl).elim
  all_goals
    simp only [inst,makeNn,makeTri,makeDiameter,makeLower,makePrize,makeEdge,makeSubN,makeSubT,makeResN,makeResT,makeULo,makeUHi,makeCLo,makeCHi,makeQc,makePsi,makeOwn,makeTangent,makeKernel,makeScore,
      fixed,dynamicRow,ownExpr,tangentExpr,scoreExpr,template,choice,line,compile,radial,field,
      Z,psi,A,sq,rvar,h.N_eq,h.B_eq,h.K_eq,h.s_eq,h.v_eq,h.u_eq,h.rv_eq,h.zv_eq,
      h.who,h.gap_eq,h.dist_eq,h.cross_eq,h.label_eq,h.qq,h.he,h.pp,h.tt,
      Ne,Fin.val_inj,(vertex e).injective.eq_iff,e.injective.eq_iff,
      Bool.false_eq_true,Finset.mem_singleton,Finset.notMem_empty,signs,↓reduceIte,
      repr_one,repr_neg_one]

end Data
end ThinTrees.ExecTemplate

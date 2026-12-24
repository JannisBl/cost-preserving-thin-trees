module

public import ThinTrees.ExecSigningOrder

@[expose] public section

/-! # Building the simultaneous signing request from quotient graphs -/

namespace ThinTrees.ExecSigning
open ThinTrees.Runtime RuntimeDet Marginal Frame.Elimination
open Discrepancy.SigningData (Row Raw)
open ExecTerminal (order_list)
open Turing.MultiTapeTM

abbrev Input := ExecSites.Signed × Face.Trees
abbrev encInput := encProd ExecSites.encSigned Face.encTrees

variable (P : DenseLP.Machine)

def localValue (b : ℕ) (l : Sites) (e i : Address) : ℚ × ℚ :=
  let g := (l.getD e.1 default).1
  let q := weights P (g,b)
  let M := lap (dim g) g q
  if i.1 = e.1 then coord P g M (q.getD e.2 0) e.2 i.2 else (0,0)

def joint (g : GraphData) (a : Mat) (b : ℕ) (l : Sites) (e : Address) : Row :=
  let label := min g.2.length ((l.getD e.1 default).2.getD e.2 0)
  block P g a 1 label ++ (cols l).map (localValue P b l e)

def generate (x : Input) : Repacking.Request :=
  let p := x.1.1
  let l := x.1.2.2.2.1
  let b := x.1.2.2.1
  let a := augment p.1 x.2 x.1.2.2.2.2
  (p,x.1.2.1,(List.range l.length).map (reindex l),
    b,(rows l).map (joint P p.1 a b l))

variable {n m t b : ℕ} {G : Graph (n+1) m} {z : QVector m} {T : Pack G (real z) t}
  (Q : Bundle T b) {L : Square n}

def pair (x : Frame.Expr) := (x.a,x.r)

lemma localValue_eq (hb : 1 ≤ b) (e : Q.Edge) (i : Q.Coord) :
    localValue P b (sites Q) (addr e) (addr i) = pair (Q.second hb e i).scale := by
  rcases e with ⟨j,e⟩
  rcases i with ⟨k,i⟩
  by_cases he : k = j
  · subst k
    have hn := Q.vertex_le hb j
    have ha := Frame.weights_pos (Q.packed j) hb
    simp only [localValue,addr,sites,lookup,weights_eq P hn (Q.packed j) hb,
      dim_eq hn,lap_eq,↓reduceIte,↓reduceDIte,coord,line_eq P ha,inner_eq,quadratic_eq,
      Bundle.second,pair,Frame.Expr.scale,Frame.expression,Frame.coeff,Frame.Elimination.pivot]
  · simp only [localValue,addr,Fin.val_inj,he,↓reduceIte,↓reduceDIte,Bundle.second,pair,Frame.Expr.scale,
      Frame.Expr.zero,zero_div]

variable {Q} (h : Q.Controls (castM L)) (ht : 0 < t) (hb : 1 ≤ b)

theorem joint_eq (e : Q.Edge) :
    joint P (graph G) (pack (Bundle.augmented T L)) b (sites Q) (addr e) =
    (coordinates Q).elems.map (fun i => pair (Bundle.request h ht hb e i)) := by
  have hl : min (graph G).2.length (((sites Q).getD (addr e).1 default).2.getD (addr e).2 0)
      = (Q.label e).val := by
    simp only [graph,sites,addr,List.length_ofFn,lookup]
    exact min_eq_right (Q.label e).isLt.le
  simp only [joint,hl]
  rw [block_eq P (Bundle.augmented_pos h ht),cols_eq Q hb,coordinates,
    LeafLP.Order.sum_map,List.map_map]
  congr 1
  · rw [LeafLP.Order.fin,← List.ofFn_eq_map]
    simp only [Bundle.request,Discrepancy.simultaneous,Sum.elim_inl,pair,
      Frame.Expr.scale,Bundle.first,one_div]
  · exact List.map_congr_left fun i _ => localValue_eq P Q hb e i

noncomputable def data (h : Q.Controls (castM L)) (ht : 0 < t) (hb : 1 ≤ b) : Raw :=
  (b,(order Q.ne).elems.map fun e =>
    (coordinates Q).elems.map fun i => pair (Bundle.request h ht hb e i))

noncomputable def request (h : Q.Controls (castM L)) (ht : 0 < t) (hb : 1 ≤ b) :
    Repacking.Request :=
  (point G z,t,List.ofFn (table Q),data h ht hb)

theorem generate_eq :
    generate P (ExecSites.signed Q L,Face.trees T) = request h ht hb := by
  change (point G z,t,(List.range (sites Q).length).map (reindex (sites Q)),b,
    (rows (sites Q)).map (joint P (graph G) (augment (graph G) (Face.trees T) (pack L))
      b (sites Q))) = _
  rw [rows_eq,augment_eq,List.map_map,show (sites Q).length = Q.q from List.length_ofFn,
    tabulate_eq]
  simp only [reindex_eq,Function.comp_def,joint_eq P h ht hb,request,data]

end ThinTrees.ExecSigning

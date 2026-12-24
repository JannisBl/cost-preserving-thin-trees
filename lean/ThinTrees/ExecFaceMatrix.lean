module

public import ThinTrees.ExecFaceBound

@[expose] public section

/-! # Rational weighted triangle responses from the ordered pair lists -/

namespace ThinTrees.Runtime.Centers
open Turing.MultiTapeTM ComputableInPolyTime
open Deletion.Metric (Table encTable table coord coord_time read read_time)
open Form Refined Marked.Instance
open LeafLP (encPair)

abbrev Requests := List (List Arc)
abbrev encRequests := encList encArcs

def triangle (a : Arc) (i j : ℕ) : ℚ :=
  let p := fun u v => coord u v i * coord u v j
  p a.1.1.2 a.2.1.2 - p a.1.1.2 a.1.2.1 - p a.2.1.2 a.2.2.1

def contribution (t i j : ℕ) (ar : List Arc) :=
  (ar.map fun a => rationalFactor t ar.length * triangle a i j).sum

def response (n t : ℕ) (r : Requests) : Table :=
  (List.range n).map fun i => (List.range n).map fun j =>
    (r.map (contribution t i j)).sum

theorem triangle_time : ComputableInPolyTime (fun p => triangle p.2 p.1.1 p.1.2)
    (encProd encPair encArc) encRat := by
  have h := fst encPair encArc
  have g := snd encPair encArc
  have hi := g.fst'.fst'.snd'
  have hj := g.snd'.fst'.snd'
  have pairTime {u v} (hu : ComputableInPolyTime u (encProd encPair encArc) encUnary)
      (hv : ComputableInPolyTime v (encProd encPair encArc) encUnary) :=
    rat_mul' (coord_time hu hv h.fst') (coord_time hu hv h.snd')
  exact rat_sub' (rat_sub' (pairTime hi hj) (pairTime hi g.fst'.snd'.fst'))
    (pairTime hj g.snd'.snd'.fst')

theorem contribution_time : ComputableInPolyTime
    (fun p => contribution p.1.1 p.1.2.1 p.1.2.2 p.2)
    (encProd (encProd encUnary encPair) encArcs) encRat := by
  have h := fst (encProd encUnary encPair) encArcs
  have l := snd (encProd encUnary encPair) encArcs
  have hp := (Deletion.factor_time h.fst' l.length_list').prod h.snd'
  have z := fst (encProd encRat encPair) encArc
  have y := snd (encProd encRat encPair) encArc
  exact rat_sum.comp (mapWith (rat_mul' z.fst' (triangle_time.comp (z.snd'.prod y))) hp l)

theorem response_time :
    ComputableInPolyTime (fun p => response p.1.1 p.1.2 p.2)
    (encProd encPair encRequests) encTable := by
  have hn := (fst encPair encRequests).fst'
  have h := fst (encProd encPair encRequests) encUnary
  have i := snd (encProd encPair encRequests) encUnary
  have k := fst (encProd (encProd encPair encRequests) encUnary) encUnary
  have j := snd (encProd (encProd encPair encRequests) encUnary) encUnary
  have p := k.fst'.fst'.snd'.prod (k.snd'.prod j)
  unfold response
  apply listTabulate hn
  apply listTabulate (hn.comp h)
  have v := mapWith contribution_time p k.fst'.snd'
  exact rat_sum.comp v

noncomputable section
variable {I : Type} {q n : ℕ} {M : Marked.Instance I (Fin q) (Vertex n)}

def matchesOn [Fintype I] [DecidableEq I] (L : Selection M)
    (s : ∀ f, Fin (L.S f).card ≃ ↥(L.S f)) (e : I → Mark) : Requests :=
  List.ofFn fun f => List.ofFn fun j => (e (s f j).val,e (L.g f (s f j).val))

theorem triangle_eq (a : Chart M) (u v : I) (i j : Fin n) :
    triangle (a.e u,a.e v) i.val j.val =
      triQ (M.x u) (M.x v) (M.y u) (M.y v) i j := by
  simp only [triangle,a.x,a.y,Deletion.Metric.coord,Deletion.Metric.unit,triQ,pairQ,
    Matrix.sub_apply,Matrix.vecMulVec,Matrix.of_apply,Form.Prices.coord,Form.Prices.unitQ,Fin.ext_iff,Fin.val_succ]

theorem response_eq [Fintype I] [DecidableEq I] (a : Chart M) (L : Selection M)
    (s : ∀ f, Fin (L.S f).card ≃ ↥(L.S f)) (t : ℕ) :
    response n t (matchesOn L s a.e) = table (weighted t L) := by
  simp only [response,matchesOn,table,tabulate_eq,List.map_ofFn,List.sum_ofFn,
    Function.comp_def,contribution,List.length_ofFn,triangle_eq,weighted]

  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  refine Finset.sum_congr rfl fun f _ => ?_
  let w := fun u => rationalFactor t (L.S f).card *
    triQ (M.x u) (M.x (L.g f u)) (M.y u) (M.y (L.g f u)) i j
  exact ((s f).sum_comp (fun u => w u.val)).trans (Finset.sum_coe_sort _ w)

end
end ThinTrees.Runtime.Centers

module

public import ThinTrees.ExecFacePrizes
public import ThinTrees.ExecPanel

@[expose] public section

/-! # Assemble all rational blocks for a row in panel order -/

namespace ThinTrees.Runtime.Centers
open Turing.MultiTapeTM ComputableInPolyTime
open Deletion.Metric (Table encTable table coord_time read_time)
open DenseLP.Binary (encVec)
open Form Refined

def penalize (t : ℕ) (X : Table) (o : Offer) :=
  let c := Deletion.Metric.coord o.1.1 o.1.2
  (List.range X.length).map fun i => (List.range X.length).map fun j =>
    Deletion.Metric.read X i j - ((up t 1 12 : ℚ) * (1 - o.2)) * (c i * c j)

def rowBlocks (t : ℕ) (ends : List Address) (X : Table) (cost : List ℚ) : Series.Family :=
  X :: (ends.zip cost).map (penalize t X)

theorem penalize_time : ComputableInPolyTime (fun p => penalize p.1.1 p.1.2 p.2)
    (encProd (encProd encUnary encTable) encOffer) encTable := by
  let e := encProd (encProd encUnary encTable) encOffer
  have hn := (fst (encProd encUnary encTable) encOffer).snd'.length_list'
  have hi := fst e encUnary
  have h := fst (encProd e encUnary) encUnary
  have j := snd (encProd e encUnary) encUnary
  have k := rat_natCast.comp (unary_to_binary.comp ((Deletion.up_time 1 12).comp h.fst'.fst'.fst'))
  have a := h.fst'.snd'
  have ci := coord_time a.fst'.fst' a.fst'.snd' h.snd'
  have cj := coord_time a.fst'.fst' a.fst'.snd' j
  have hy := rat_sub' (read_time h.fst'.fst'.snd' h.snd' j)
    (rat_mul' (rat_mul' k (rat_sub' (const 1) a.snd')) (rat_mul' ci cj))
  unfold penalize
  apply listTabulate hn
  apply listTabulate (hn.comp hi)
  exact hy

theorem rowBlocks_time : ComputableInPolyTime (fun p => rowBlocks p.1.1 p.1.2 p.2.1 p.2.2)
    (encProd (encProd encUnary Deletion.encPairs) (encProd encTable encVec)) Series.encFamily := by
  have h := fst (encProd encUnary Deletion.encPairs) (encProd encTable encVec)
  have z := snd (encProd encUnary Deletion.encPairs) (encProd encTable encVec)
  have l := (zip LeafLP.encPair encRat).comp (h.snd'.prod z.snd')
  exact z.fst'.cons' (mapWith penalize_time (h.fst'.prod z.fst') l)

noncomputable section
variable {n m t : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}
    {P : Pool T} (U : LeafLP.Order P.Edge) (r : Row P)

def ends (P : Pool T) (e : P.Edge) : Address :=
  ((Prices.src P e).val,(Prices.dst P e).val)

theorem unit_eq (u : Vertex n) (i : Fin n) :
    Deletion.Metric.unit u.val i.val = Frame.unitAt ℚ u i := by
  cases u using Fin.cases with
  | zero => simp [Deletion.Metric.unit,Frame.unitAt]
  | succ j => by_cases hj : i = j <;>
      simp [Deletion.Metric.unit,Frame.unitAt,eq_comm,hj,Fin.val_inj]

theorem coord_eq (e : P.Edge) (i : Fin n) :
    Deletion.Metric.coord (ends P e).1 (ends P e).2 i.val = Frame.edge G ℚ (P.label e) i := by
  simp only [ends,Deletion.Metric.coord,unit_eq]
  rfl

theorem penalize_eq (e : P.Edge) :
    penalize t (table r.form) (ends P e,r.penalty e) = table (r.blocks (some e)) := by
  simp only [penalize,table,List.length_ofFn,tabulate_eq,Deletion.Metric.read,lookup,coord_eq]
  rfl

theorem rowBlocks_eq :
    rowBlocks t (U.elems.map (ends P)) (table r.form) (U.elems.map r.penalty) =
      Series.pack U r.blocks := by
  simp only [rowBlocks,List.zip_map',List.map_map,Function.comp_def,penalize_eq,
    Series.pack,Series.labels,List.map_cons]
  rfl

end
end ThinTrees.Runtime.Centers

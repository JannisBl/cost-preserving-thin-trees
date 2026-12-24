module

public import ThinTrees.ExecFaceBlocks

@[expose] public section

/-! # Attach the prizes, produce the row blocks and perform the rational guard -/

namespace ThinTrees.Runtime.Centers
open Turing.MultiTapeTM ComputableInPolyTime
open Deletion.Metric (Table encTable table Block encBlock)
open DenseLP.Binary (encVec)
open Series (Family encFamily)
open Form Refined

abbrev Result := List ℚ × Family × Bool
abbrev encResult := encProd encVec (encProd encFamily encBool)

def product (u v : Family) :=
  ((u.zip v).map fun p => payoff p.1 p.2).sum

def acceptRow (n : ℕ) (u v : Family) :=
  decide ((1:ℚ)/(10*(n+1:ℚ)^2) ≤ product u v)

def endpointsOf (p : Panel) :=
  p.1.2.2.2.map fun z => (z.1,z.2.1)

def family (p : Panel) :=
  p.1.2.2.1 :: p.1.2.2.2.map fun z => z.2.2

def row (p : Panel) (X : Table) : Result :=
  let c := rewards p
  let v := rowBlocks p.1.2.1 (endpointsOf p) X c
  (c,v,acceptRow p.1.1 (family p) v)

theorem product_time : ComputableInPolyTime (fun p => product p.1 p.2)
    (encProd encFamily encFamily) encRat :=
  rat_sum.comp ((ComputableInPolyTime.map payoff_time).comp (zip encTable encTable))

theorem acceptRow_time : ComputableInPolyTime (fun p => acceptRow p.1 p.2.1 p.2.2)
    (encProd encUnary (encProd encFamily encFamily)) encBool := by
  have n := fst encUnary (encProd encFamily encFamily)
  have k := rat_add' (rat_natCast.comp (unary_to_binary.comp n)) (const 1)
  have d := rat_mul' (const 10) (rat_pow' k (const 2))
  exact rat_le' (rat_div' (const 1) d) (product_time.comp (snd _ _))

theorem endpointsOf_time : ComputableInPolyTime endpointsOf encPanel Deletion.encPairs := by
  have h := (fst Deletion.Metric.encInput Deletion.encPairs).snd'.snd'.snd'
  have z := id' (encIn := encBlock)
  exact (ComputableInPolyTime.map (z.fst'.prod z.snd'.fst')).comp h

theorem family_time : ComputableInPolyTime family encPanel encFamily := by
  have h := (fst Deletion.Metric.encInput Deletion.encPairs).snd'.snd'
  have z := id' (encIn := encBlock)
  exact h.fst'.cons' ((ComputableInPolyTime.map z.snd'.snd').comp h.snd')

theorem row_time : ComputableInPolyTime (fun p => row p.1 p.2)
    (encProd encPanel encTable) encResult := by
  have h := fst encPanel encTable
  have c := rewards_time.comp h
  have b := rowBlocks_time.comp
    ((h.fst'.snd'.fst'.prod (endpointsOf_time.comp h)).prod ((snd encPanel encTable).prod c))
  have ok := acceptRow_time.comp (h.fst'.fst'.prod ((family_time.comp h).prod b))
  exact c.prod (b.prod ok)

noncomputable section
variable {n m t : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}
    {P : Pool T} (U : LeafLP.Order P.Edge) (R : Refined.Panel P)

theorem product_eq (r : Row P) :
    product (Series.pack U R) (Series.pack U r.blocks) = productTrace R r := by
  classical
  have h : U.elems.toFinset = Finset.univ := by ext; simp [U.all]
  have hp (X Y : QMat n) : payoff (table X) (table Y) = (X * Y).trace := by
    simp only [payoff,table,List.length_ofFn,tabulate_eq,Deletion.Metric.read,lookup,
      List.sum_ofFn,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
  rw [product,Series.pack,Series.pack,List.zip_map']
  simp only [List.map_map,Function.comp_def,hp,
    Series.labels,List.map_cons,List.sum_cons,productTrace,Fintype.sum_option,
    ← List.sum_toFinset _ U.nodup,h]

theorem acceptRow_eq (r : Row P) :
    acceptRow n (Series.pack U R) (Series.pack U r.blocks) = accept R r := by
  rw [acceptRow,product_eq,accept]

theorem family_eq : family (panel U (tapeData R)) = Series.pack U R := by
  simp only [family,panel,Deletion.Metric.data,List.map_map,Function.comp_def,
    Series.pack,Series.labels,List.map_cons]

theorem endpointsOf_eq : endpointsOf (panel U (tapeData R)) = U.elems.map (ends P) := by
  simp only [endpointsOf,panel,Deletion.Metric.data,List.map_map,Function.comp_def]
  rfl

theorem row_eq (X : QMat n) :
    row (panel U (tapeData R)) (table X) =
      (U.elems.map (prizes R),Series.pack U (rowQ R X).blocks,accept R (rowQ R X)) := by
  rw [row,rewards_eq,endpointsOf_eq,family_eq]
  have hb : rowBlocks t (U.elems.map (ends P)) (table X) (U.elems.map (prizes R)) =
      Series.pack U (rowQ R X).blocks := rowBlocks_eq U (rowQ R X)
  change (_,rowBlocks t _ _ _,acceptRow n _ (rowBlocks t _ _ _)) = _
  rw [hb,acceptRow_eq]

end
end ThinTrees.Runtime.Centers

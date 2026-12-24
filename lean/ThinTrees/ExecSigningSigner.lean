module

public import ThinTrees.ExecSigningQuery

@[expose] public section

/-! # Correctness of signing for two explicitly ordered finite sets

A site-edge index and a frame coordinate are numbered separately. Only the
specification of the signing function mentions abstract types.
The executable request and the pullback both use the list order. -/

namespace ThinTrees.ExecSigning
open ThinTrees.Runtime RuntimeDet Marginal Frame.Elimination Discrepancy
open Discrepancy.SigningData (Numbering matrices numbered readSign vectors outer_vectors)
open ExecTerminal (orderEquiv order_list)

noncomputable section

variable (S : PolySigning)

def bridge (u v : Numbering) : MatrixSigning where
  run E D _ _ H e := readSign (S.run (matrices (numbered (u E) (v D) H))) (u E e)
  correct E D _ _ H hs hr := (SigningData.Correct.forNumbering (u E) (v D) S.correct H hs hr).2

variable {E D : Type} [Fintype E] [Fintype D]

open scoped Classical in
def extend (a : LeafLP.Order E) : Numbering :=
  fun A _ => if h : E = A then by
    subst A
    exact (orderEquiv a).symm
  else Fintype.equivFin A

lemma extend_self (a : LeafLP.Order E) : extend a E = (orderEquiv a).symm := by
  simp [extend]

variable {n m t b q : ℕ} {G : Graph (n+1) m} {z : QVector m} {T : Pack G (real z) t}
  (Q : Bundle T b) {L : Square n}

def signer : MatrixSigning := bridge S (extend (order Q.ne)) (extend (coordinates Q))

variable {Q} (h : Q.Controls (castM L)) (ht : 0 < t) (hb : 1 ≤ b)

theorem approximate_eq :
    SigningData.approximate (data h ht hb) =
      vectors (orderEquiv (order Q.ne)).symm (orderEquiv (coordinates Q)).symm
        (query (Bundle.request h ht hb) b) := by
  simp only [SigningData.approximate,data,← order_list,List.map_ofFn,
    Function.comp_def,List.length_ofFn,vectors]
  rfl

theorem select_eq (i : Fin Q.q) :
    Repacking.select (S.signRaw (data h ht hb)) (table Q i) =
      Repacking.item Q (Bundle.chosen h ht hb ((signer S Q).signer _ _)) i := by
  simp only [Repacking.select,table,List.map_ofFn,Function.comp_def,
    PolySigning.signRaw,PolySigning.signVectors,approximate_eq,outer_vectors,
    Repacking.item,maskOf]
  congr 2
  apply congrArg List.ofFn
  funext e
  apply Bool.eq_iff_iff.mpr
  simp only [Bundle.selected,Bundle.chosen,signer,MatrixSigning.signer,
    Finset.mem_filter,Finset.mem_univ,decide_eq_true_eq,true_and,bridge,extend_self,
    readSign]

theorem signed_eq (U : CostLP.IntegerCut.EK.UniformProgram)
    (o : Q.Solvers q) (ho : ∀ i, (o i).partition = none) (hz : real z ∈ G.poly) :
    Repacking.signed U S (request h ht hb) =
      List.ofFn fun j => maskOf ((Bundle.repackPlan h ht hb
        ((signer S Q).signer _ _) o j).run
          (((TightSearch.oracle m).build (n+1) G z).1.test Finset.univ)) := by
  simp only [Repacking.signed,request,List.map_ofFn,Function.comp_def,select_eq]
  exact Repacking.run_eq U Q o _ hz hb ho

end
end ThinTrees.ExecSigning

module

public import ThinTrees.RuntimeRepack
public import ThinTrees.RuntimeSigningQuery

@[expose] public section

/-! # From a joint rational signing query to the new packing

Each local edge comes with its original label and its row index in
the single simultaneous signing request. Pull the positive mask back
along these indices before computing the largest common packing.
-/

namespace ThinTrees.Runtime.Repacking
open Turing.MultiTapeTM ComputableInPolyTime
open Discrepancy Frame.Elimination Marginal CostLP.IntegerCut.EK
open SigningData (Raw encRaw raw Numbering)

abbrev Table := GraphData × List ℕ × List ℕ
abbrev encTable := encProd encGraphData (encProd (encList encNat) (encList encNat))
abbrev Request := Point × ℕ × List Table × Raw
abbrev encSigned := encProd encPoint (encProd encUnary (encProd (encList encTable) encRaw))

def select (w : List Bool) (a : Table) : Item :=
  (a.1,a.2.1,a.2.2.map fun i => w.getD i false)

variable (U : UniformProgram) (S : PolySigning)

def signed (p : Request) := run U (p.1,p.2.1,p.2.2.1.map (select (S.signRaw p.2.2.2)))

theorem select_time : ComputableInPolyTime (fun p : List Bool × Table => select p.1 p.2)
    (encProd encBits encTable) encItem := by
  have ha := snd encBits encTable
  have hx := fst (encProd encBits encTable) encNat
  have hi := snd (encProd encBits encTable) encNat
  unfold select
  refine ha.fst'.prod (ha.snd'.fst'.prod ?_)
  apply mapToBitsWithInput ha.snd'.snd'
  exact listGetD_binary false hx.fst' hi

theorem signed_time : ComputableInPolyTime (signed U S) encSigned (encList encBits) := by
  have hp := id' (encIn := encSigned)
  have hw := S.signRawTime.comp hp.snd'.snd'.snd'
  have hi := mapWith select_time hw hp.snd'.snd'.fst'
  have h := (run_time U).comp (hp.fst'.prod (hp.snd'.fst'.prod hi))
  unfold signed
  simpa only [Function.comp_def,id_eq] using h

variable {n m b t q : ℕ} {G : Graph (n+1) m} {z : QVector m} {T : Pack G (real z) t}
  (order : Numbering) (Q : Bundle T b)

def table (i : Fin Q.q) : Table :=
  (graph (Q.H i),List.ofFn fun e => (Q.label ⟨i,e⟩).val,
    List.ofFn fun e => (order Q.Edge ⟨i,e⟩).val)

theorem select_eq (plus : Finset Q.Edge) (i : Fin Q.q) :
    select (SigningData.mask order plus) (table order Q i) = item Q plus i := by
  simp only [select,SigningData.mask,table,List.map_ofFn,Function.comp_def,lookup,
    Equiv.symm_apply_apply,item,maskOf]
  congr 2
  apply congrArg List.ofFn
  funext e
  apply Bool.eq_iff_iff.mpr
  simp [Bundle.selected]

variable {Q} {L : Matrix (Fin n) (Fin n) ℚ}
  (h : Q.Controls (castM L)) (ht : 0 < t) (hb : 1 ≤ b)

noncomputable def request (h : Q.Controls (castM L)) (ht : 0 < t) (hb : 1 ≤ b) : Request :=
  (point G z,t,List.ofFn (table order Q),raw order (Bundle.request h ht hb) b)

theorem signed_eq (o : Q.Solvers q) (ho : ∀ i, (o i).partition = none)
    (hz : real z ∈ G.poly) :
    signed U S (request order h ht hb) =
      List.ofFn fun j => maskOf ((Bundle.repackPlan h ht hb
        ((S.matrixSigningAt order).signer _ _) o j).run
          (((TightSearch.oracle m).build (n+1) G z).1.test Finset.univ)) := by
  simp only [signed,request,S.chosen_eq,List.map_ofFn,Function.comp_def,select_eq]
  exact run_eq U Q o _ hz hb ho

theorem signed_repack :
    RunsInPolyTime encSigned (encList encBits) (signed U S) ∧
    ∀ (order : Numbering) {n m b t} (G : Graph (n+1) m) (z : QVector m),
      real z ∈ G.poly → ∀ {T : Pack G (real z) t} {Q : Bundle T b}
        {L : Matrix (Fin n) (Fin n) ℚ} (h : Q.Controls (castM L)) (ht : 0 < t) (hb : 1 ≤ b)
        {K : ℝ}, 0 ≤ K → b ≤ t → (t:ℝ) - K*(t:ℝ)^(7/8:ℝ) ≤ b →
        (2300+K)*rate t ≤ 1/4 →
        ∃ r, 0 < r ∧ 2*r ≤ t ∧ (1/2-(2300+K)*rate t)*t ≤ r ∧
          ∃ A : Pack G (real z) r,
            signed U S (request order h ht hb) = List.ofFn (fun j => maskOf (A j).val) ∧
            ∀ s, A.load s ≤ (1/2+(2300+K)*rate t)*T.load s := by
  refine ⟨runs_iff.mpr (signed_time U S),?_⟩
  intro order n m b t G z hz T Q L h ht hb K hK hbt hl hs
  have hi := (CostLP.built (TightSearch.oracle m) (Nat.succ_pos _) hz le_rfl).formulation.independence
    (Nat.succ_pos _) hz
  obtain ⟨hr,hr',hr'',_,_,A,ha,hload⟩ :=
    Bundle.repack_spec h ht hb ((S.matrixSigningAt order).signer _ _) (solvers Q)
      hi hK hbt hl hs
  refine ⟨_,hr,hr',hr'',A,?_,hload⟩
  rw [signed_eq U S order h ht hb (solvers Q) (fun _ => rfl) hz]
  simp only [ha]

end ThinTrees.Runtime.Repacking

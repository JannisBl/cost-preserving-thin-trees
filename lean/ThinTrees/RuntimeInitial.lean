module

public import ThinTrees.RuntimeInitialLocal
public import ThinTrees.RuntimeLayout

@[expose] public section

/-! # Polynomial time for the complete initial face packing

The only input is the graph and its rational point. The binary
machine constructs the product, generates its labelled edge copies,
solves all transfer problems, and completes the resulting unions of
labels into face bases.
-/

namespace ThinTrees.Runtime.InitialPacking
open Turing.MultiTapeTM ComputableInPolyTime
open Marginal Finset FaceAlgorithm CostLP.IntegerCut CostLP.IntegerCut.EK LayoutData

abbrev Data := Point × List Factor × List (List Copies.Key)
abbrev encData := encProd encPoint (encProd encFactors (encList Copies.encKeys))

def process (p : Data) :=
  let m := p.1.2.length
  let C := 2*m*(p.1.1.1-1)
  (List.range p.2.1.length).map fun i =>
    let d := p.2.1.getD i ((0,[]),[])
    (d.2,localSolve (d.1,m,C,m,p.2.2.getD i []))

variable (U : UniformProgram)

def run (p : Point) := assemble U (p,process (p,tables U p,generate U p))

theorem process_time : ComputableInPolyTime process encData encRows := by
  have hx := fst encData encUnary
  have hi := snd encData encUnary
  have hd := listGetDWithInput hx.snd'.fst' hi ((0,[]),[])
  have hl := listGetDWithInput hx.snd'.snd' hi []
  have hm := hx.fst'.snd'.length_list'
  have hb := unary_to_binary.comp hm
  have hc := binary_mul' (binary_mul' (const 2) hb) (binary_sub' hx.fst'.fst'.fst' (const 1))
  have h := localSolve_time.comp (hd.fst'.prod (hb.prod (hc.prod (hm.prod hl))))
  unfold process
  apply listTabulate (id' (encIn := encData)).snd'.fst'.length_list'
  exact hd.snd'.prod h

theorem run_time : ComputableInPolyTime (run U) encPoint (encList encBits) := by
  have ht := tables_time U
  have hg := runs_iff.mp (generate_time U)
  have hp := process_time.comp (id'.prod (ht.prod hg))
  have h := (assemble_time U).comp (id'.prod hp)
  unfold run
  simpa only [Function.comp_def,id_eq] using h

variable {n m q : ℕ} {G : Graph (n+1) m} {z : QVector m}

lemma process_eq (P : Product G (real z)) (o : Initial.Solvers P q)
    (ho : ∀ i, (o i).partition = none) (hz : real z ∈ G.poly) :
    process (point G z,localData P,Copies.prepare (Copies.inputs P)) =
      List.ofFn (row P o) := by
  simp only [process,localData,List.length_ofFn,tabulate_eq,lookup]
  apply congrArg List.ofFn
  funext i
  obtain ⟨_,T,hT,_⟩ := convexHull_nonempty_iff.mp ⟨_,P.feasible i⟩
  have hc (e : Fin (P.ne i)) : Initial.cap P i e ≤ 2*m*n :=
    (single_le_sum (f := Initial.cap P i) (fun _ _ => Nat.zero_le _)
      (mem_univ e)).trans (Initial.cap_le P hz i)
  have hd : ∀ k (p : Fin (P.nv i) → Fin (k+1)), Function.Surjective p →
      m*k ≤ ∑ e ∈ (P.H i).crossing p, Initial.cap P i e := by
    simpa only [Initial.cap,capacity_eq hz] using P.capacity i
  have he := localSolve_eq (P.H i) _ (o i) ⟨T,hT⟩ (ho i)
    ((Copies.initial_records P hz).2.1 i) hc hd
  have hm : (point G z).2.length = m := List.length_ofFn
  rw [hm]
  exact congrArg (Prod.mk _) he

abbrev prepared (G : Graph (n+1) m) (z : QVector m) (hz : real z ∈ G.poly) :=
  FaceAlgorithm.prepare edmondsKarp G z hz

theorem run_eq (hz : real z ∈ G.poly) (o : Initial.Solvers (prepared G z hz) q)
    (ho : ∀ i, (o i).partition = none) :
    run U (point G z) = List.ofFn fun j => maskOf
      ((Initial.plan (prepared G z hz) o j).run
        (((TightSearch.oracle m).build (n+1) G z).1.test univ)) := by
  rw [run,tables_eq U G z hz,generate_eq U G z hz,process_eq _ o ho hz,assemble_eq U _ o hz]

def queries (n m : ℕ) := MoveSearch.SFM.queries (m+((m+2*m*n)*m).size+1)

noncomputable def solvers (P : Product G (real z)) : Initial.Solvers P (queries n m) :=
  fun i => by
    have h := Rank.exact_minimizer (P.ne i) ((m+2*m*n)*P.ne i)
    have hd := Initial.ne_le P i
    have hl : MoveSearch.SFM.queries (P.ne i+((m+2*m*n)*P.ne i).size+1) ≤ queries n m :=
      MoveSearch.SFM.queries_poly.mono (Nat.succ_le_succ (Nat.add_le_add hd
        (Nat.size_le_size (Nat.mul_le_mul_left _ hd))))
    exact ⟨_,⟨h.correct,fun f hs hv => (h.calls f hs hv).trans hl⟩,none⟩

theorem initial_packing :
    RunsInPolyTime encPoint (encList encBits) (run U) ∧
    ∀ {n m} (G : Graph (n+1) m) (z : QVector m), real z ∈ G.poly →
      ∃ T : Pack G (real z) m, run U (point G z) = List.ofFn (fun j => maskOf (T j).val) ∧
        ∀ e, T.usage e ≤ copies (real z) e := by
  refine ⟨runs_iff.mpr (run_time U),?_⟩
  intro n m G z hz
  let P := prepared G z hz
  have ht := (CostLP.built (TightSearch.oracle m) (Nat.succ_pos _) hz le_rfl).formulation.independence
    (Nat.succ_pos _) hz
  refine ⟨Initial.pack P (solvers P) hz ht,run_eq U hz (solvers P) (fun _ => rfl),?_⟩
  intro e
  rw [← capacity_eq hz]
  exact Initial.used P (solvers P) hz ht e

end ThinTrees.Runtime.InitialPacking

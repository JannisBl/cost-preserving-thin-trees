module

public import ThinTrees.RuntimePacking

@[expose] public section

/-! # From quotient packings to face bases

Retain the original edge index next to every local column. For the
j-th output take the union of the labels of the j-th trees in all
quotients, then run the face independence greedy scan on that union.
-/

namespace ThinTrees.Runtime.InitialPacking
open Turing.MultiTapeTM ComputableInPolyTime
open Marginal Finset FaceAlgorithm CostLP.IntegerCut.EK
open PackingAlgorithm (Optimizer Family)

abbrev Row := List ℕ × List (List Bool)
abbrev encRow := encProd (encList encNat) (encList encBits)
abbrev encRows := encList encRow
abbrev encPair := encProd encUnary encUnary

def localSolve (x : Transfer.Input) :=
  if x.1.1 = 0 then List.replicate x.2.2.2.1 (List.replicate x.1.2.length false)
  else Transfer.solve x

def uses (p : (ℕ × ℕ) × Row) : Bool :=
  let s := p.2.2.getD p.1.1 []
  (List.range p.2.1.length).any fun i => s.getD i false && decide (p.2.1.getD i 0 = p.1.2)

def merge (r : List Row) (m j : ℕ) :=
  (List.range m).map fun e => r.any fun row => uses ((j,e),row)

variable (U : UniformProgram)

def assemble (p : Point × List Row) :=
  let m := p.1.2.length
  (List.range m).map fun j => Rank.greedy (TightSearch.independent U) (p.1,merge p.2 m j)

theorem localSolve_time : ComputableInPolyTime localSolve Transfer.encInput (encList encBits) := by
  have hp := id' (encIn := Transfer.encInput)
  have hz := (bitsReplicate false).comp hp.fst'.snd'.length_list'
  exact ite_decide (hp.fst'.fst'.decide_eq' (const 0))
    (ComputableInPolyTime.replicate hp.snd'.snd'.snd'.fst' hz) Transfer.solve_time

theorem uses_time : ComputableInPolyTime uses (encProd encPair encRow) encBool := by
  have hi := snd (encProd encPair encRow) encUnary
  have hp := fst (encProd encPair encRow) encUnary
  have hs := listGetDWithInput hp.snd'.snd' hp.fst'.fst' []
  have he := listGetDWithInput hp.snd'.fst' hi 0
  unfold uses
  apply anyWithInput (unary_range' (snd encPair encRow).fst'.length_list')
  exact bool_and' (bitsGetDWithInput hs hi false)
    (he.decide_eq' (unary_to_binary.comp hp.fst'.snd'))

theorem merge_time : ComputableInPolyTime (fun p : List Row × ℕ × ℕ => merge p.1 p.2.1 p.2.2)
    (encProd encRows encPair) encBits := by
  have hp := fst (encProd encRows encPair) encUnary
  have he := snd (encProd encRows encPair) encUnary
  unfold merge
  apply mapToBitsWithInput (unary_range' (snd encRows encPair).fst')
  exact anyWith uses_time (hp.snd'.snd'.prod he) hp.fst'

theorem assemble_time : ComputableInPolyTime (assemble U) (encProd encPoint encRows)
    (encList encBits) := by
  have hp := fst (encProd encPoint encRows) encUnary
  have hj := snd (encProd encPoint encRows) encUnary
  have hl := merge_time.comp (hp.snd'.prod (hp.fst'.snd'.length_list'.prod hj))
  unfold assemble
  apply listTabulate (fst encPoint encRows).snd'.length_list'
  exact (Rank.greedy_time (TightSearch.independent_time U)).comp (hp.fst'.prod hl)

variable {n m r d q C : ℕ}

theorem localSolve_eq (H : Graph r d) (c : Fin d → ℕ) (o : Optimizer d m C q)
    (hg : H.trees.Nonempty) (ho : o.partition = none)
    {l : List Copies.Key} (hl : Copies.Represents l
      (univ : Finset (PackingAlgorithm.Copies.Edge c))) (hc : ∀ i, c i ≤ C)
    (h : ∀ k (p : Fin r → Fin (k+1)), Function.Surjective p →
      m*k ≤ ∑ e ∈ H.crossing p, c e) :
    localSolve (graph H,m,C,m,l) = List.ofFn fun j => maskOf ((Initial.solve o c H).1 j) := by
  cases r with
  | zero =>
    simp [localSolve,Initial.solve,graph,PackingAlgorithm.empty,maskOf,List.ofFn_const]
  | succ r =>
    have hh := Transfer.solve_eq o hg hl le_rfl hc ((PackingAlgorithm.criterion hg).mpr h)
    simp only [localSolve,show (graph H).1 = r+1 from rfl,Nat.succ_ne_zero,↓reduceIte,
      Initial.solve,PackingAlgorithm.compute,ho]
    exact hh

variable {G : Graph (n+1) m} {z : QVector m} (P : Product G (real z)) (o : Initial.Solvers P q)

def row (i : Fin P.q) : Row :=
  (List.ofFn fun e => (P.label ⟨i,e⟩).val,List.ofFn fun j => maskOf ((Initial.part P o i).1 j))

theorem uses_eq (j e : Fin m) (i : Fin P.q) :
    uses ((j.val,e.val),row P o i) = true ↔
      ∃ f ∈ (Initial.part P o i).1 j, P.label ⟨i,f⟩ = e := by
  simp only [uses,row,List.length_ofFn,lookup,List.any_eq_true,List.mem_range,Bool.and_eq_true]
  constructor
  · rintro ⟨u,hu,ha,hb⟩
    let f : Fin (P.ne i) := ⟨u,hu⟩
    rw [show u = f.val from rfl,mask_lookup,decide_eq_true_eq] at ha
    have hb := of_decide_eq_true hb
    rw [show u = f.val from rfl,lookup] at hb
    exact ⟨f,ha,Fin.ext hb⟩
  rintro ⟨f,hf,rfl⟩
  exact ⟨f.val,f.isLt,by rw [mask_lookup,decide_eq_true hf],decide_eq_true (lookup _ _ _)⟩

theorem merge_eq (j : Fin m) :
    merge (List.ofFn (row P o)) m j.val = maskOf (Initial.labels P o j) := by
  rw [merge,tabulate_eq,maskOf]
  apply congrArg List.ofFn
  funext e
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true,List.mem_ofFn,decide_eq_true_eq,Initial.labels,mem_map]
  constructor
  · rintro ⟨_,⟨i,rfl⟩,h⟩
    obtain ⟨f,hf,he⟩ := (uses_eq P o j e i).mp h
    exact ⟨⟨i,f⟩,mem_sigma.mpr ⟨mem_univ _,hf⟩,he⟩
  rintro ⟨⟨i,f⟩,hf,he⟩
  exact ⟨_,⟨i,rfl⟩,(uses_eq P o j e i).mpr ⟨f,(mem_sigma.mp hf).2,he⟩⟩

theorem assemble_eq (hz : real z ∈ G.poly) :
    assemble U (point G z,List.ofFn (row P o)) =
      List.ofFn fun j => maskOf ((Initial.plan P o j).run
        (((TightSearch.oracle m).build (n+1) G z).1.test univ)) := by
  simp only [assemble,point,List.length_ofFn,tabulate_eq,merge_eq]
  apply congrArg List.ofFn
  funext j
  exact Rank.greedy_eq _ (TightSearch.independent_eq U G z (Nat.succ_pos _) hz)
    (Initial.labels P o j)

end ThinTrees.Runtime.InitialPacking

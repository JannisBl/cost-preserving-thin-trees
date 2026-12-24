module

public import ThinTrees.RuntimeRepackSearch

@[expose] public section

/-! # Repacking from a signed bundle

After finding the common size, extract the quotient trees and merge
their local labels. Greedy face completion uses the same point for
each output. A bundle may repeat a global label in several quotients.
-/

namespace ThinTrees.Runtime.Repacking
open Turing.MultiTapeTM ComputableInPolyTime
open Marginal Finset CostLP.IntegerCut.EK InitialPacking

abbrev encRequest := encProd encPoint encInput

variable (U : UniformProgram)

def run (p : Point × Input) :=
  (List.range (largest p.2)).map fun j =>
    Rank.greedy (TightSearch.independent U) (p.1,merge (rows p.2) p.1.2.length j)

theorem run_time : ComputableInPolyTime (run U) encRequest (encList encBits) := by
  have hp := fst encRequest encUnary
  have hj := snd encRequest encUnary
  have hm := hp.fst'.snd'.length_list'
  have hl := merge_time.comp ((rows_time.comp hp.snd').prod (hm.prod hj))
  have h := (Rank.greedy_time (TightSearch.independent_time U)).comp (hp.fst'.prod hl)
  unfold run
  apply listTabulate (largest_time.comp (snd encPoint encInput))
  exact h

variable {n m b t q r : ℕ} {G : Graph (n+1) m} {z : QVector m} {T : Pack G (real z) t}
  (Q : Bundle T b) (o : Q.Solvers q) (plus : Finset Q.Edge)

theorem uses_eq (j : Fin r) (e : Fin m) (i : Fin Q.q) :
    uses ((j.val,e.val),treeRow Q o plus r i) = true ↔
      ∃ f ∈ Q.quotientTrees o plus r i j, Q.label ⟨i,f⟩ = e := by
  simp only [uses,treeRow,List.length_ofFn,lookup,List.any_eq_true,List.mem_range,Bool.and_eq_true]
  constructor
  · rintro ⟨u,hu,ha,hb⟩
    let f : Fin (Q.ne i) := ⟨u,hu⟩
    rw [show u = f.val from rfl,mask_lookup,decide_eq_true_eq] at ha
    have hb := of_decide_eq_true hb
    rw [show u = f.val from rfl,lookup] at hb
    exact ⟨f,ha,Fin.ext hb⟩
  rintro ⟨f,hf,rfl⟩
  exact ⟨f.val,f.isLt,by rw [mask_lookup,decide_eq_true hf],decide_eq_true (lookup _ _ _)⟩

theorem merge_eq (j : Fin r) :
    merge (List.ofFn (treeRow Q o plus r)) m j.val =
      maskOf (Q.labels fun i => Q.quotientTrees o plus r i j) := by
  rw [merge,tabulate_eq,maskOf]
  apply congrArg List.ofFn
  funext e
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true,List.mem_ofFn,decide_eq_true_eq,Bundle.labels,mem_image]
  constructor
  · rintro ⟨_,⟨i,rfl⟩,h⟩
    obtain ⟨f,hf,he⟩ := (uses_eq Q o plus j e i).mp h
    exact ⟨⟨i,f⟩,mem_sigma.mpr ⟨mem_univ _,hf⟩,he⟩
  rintro ⟨⟨i,f⟩,hf,he⟩
  exact ⟨_,⟨i,rfl⟩,(uses_eq Q o plus j e i).mpr ⟨f,(mem_sigma.mp hf).2,he⟩⟩

theorem run_eq (hz : real z ∈ G.poly) (hb : 1 ≤ b) (ho : ∀ i, (o i).partition = none) :
    run U (point G z,data Q plus) =
      List.ofFn fun j => maskOf ((Q.assemble o plus (Q.largest o plus) j).run
        (((TightSearch.oracle m).build (n+1) G z).1.test univ)) := by
  simp only [run,point,List.length_ofFn,largest_eq Q o plus hb,rows_eq Q o plus hb ho,
    tabulate_eq,merge_eq]
  apply congrArg List.ofFn
  funext j
  exact Rank.greedy_eq _ (TightSearch.independent_eq U G z (Nat.succ_pos _) hz)
    (Q.labels fun i => Q.quotientTrees o plus _ i j)

def queries (m t : ℕ) :=
  MoveSearch.SFM.queries (m*t+((t+1)*(m*t)).size+1)

noncomputable def solvers (Q : Bundle T b) : Q.Solvers (queries m t) :=
  fun i => by
    have h := Rank.exact_minimizer (Q.ne i) ((t+1)*Q.ne i)
    have hd := Q.quotient_le i
    have hl : MoveSearch.SFM.queries (Q.ne i+((t+1)*Q.ne i).size+1) ≤ queries m t :=
      MoveSearch.SFM.queries_poly.mono (Nat.succ_le_succ (Nat.add_le_add hd
        (Nat.size_le_size (Nat.mul_le_mul_left _ hd))))
    exact ⟨_,⟨h.correct,fun f hs hv => (h.calls f hs hv).trans hl⟩,none⟩

theorem repack :
    RunsInPolyTime encRequest (encList encBits) (run U) ∧
    ∀ {n m b t} (G : Graph (n+1) m) (z : QVector m), real z ∈ G.poly →
      ∀ {T : Pack G (real z) t} (Q : Bundle T b) (plus : Finset Q.Edge), 1 ≤ b →
        ∃ r, r ≤ t/2 ∧ Q.Supports plus r ∧ (∀ u, u ≤ t/2 → Q.Supports plus u → u ≤ r) ∧
          ∃ A : Pack G (real z) r,
            run U (point G z,data Q plus) = List.ofFn (fun j => maskOf (A j).val) ∧
            ∀ s, A.load s ≤ ∑ e ∈ plus, Bundle.cutWeight G s (Q.label e) := by
  refine ⟨runs_iff.mpr (run_time U),?_⟩
  intro n m b t G z hz T Q plus hb
  let o := solvers Q
  have hz' : Q.Supports plus 0 := fun _ _ _ _ => by simp
  obtain ⟨_,hr,hs⟩ := Q.largest_spec o plus hb (Nat.zero_le _) hz'
  refine ⟨Q.largest o plus,hr,hs,fun u hu h => (Q.largest_spec o plus hb hu h).1,?_⟩
  have ht := (CostLP.built (TightSearch.oracle m) (Nat.succ_pos _) hz le_rfl).formulation.independence
    (Nat.succ_pos _) hz
  have hv := (Q.trees_spec o plus hb (hr.trans (Nat.div_le_self _ _)) hs).1
  obtain ⟨A,ha,hl⟩ := Q.assemble_spec o plus ht hv
  exact ⟨A,by rw [run_eq U Q o plus hz hb (fun _ => rfl)]; simp only [ha],hl⟩

end ThinTrees.Runtime.Repacking

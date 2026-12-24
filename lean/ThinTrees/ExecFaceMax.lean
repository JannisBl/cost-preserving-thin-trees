module

public import ThinTrees.ExecFaceVisit

@[expose] public section

/-! # Compare the gains of all candidate matrices and zero -/

namespace ThinTrees.Runtime.Centers
open Turing.MultiTapeTM ComputableInPolyTime
open Deletion.Metric (Table encTable table read read_time)
open Form Refined

def payoff (A X : Table) :=
  ((List.range A.length).map fun i =>
    ((List.range A.length).map fun j => read A i j * read X j i).sum).sum

def zero (A : Table) := List.replicate A.length (List.replicate A.length (0:ℚ))

def best (A : Table) (v : List Table) :=
  (peaks (zero A :: v) (payoff A)).headD []

def plus (L X : Table) :=
  (List.range L.length).map fun i =>
    (List.range L.length).map fun j => read L i j + read X i j

theorem payoff_time : ComputableInPolyTime (fun p => payoff p.1 p.2)
    (encProd encTable encTable) encRat := by
  have hn := (fst encTable encTable).length_list'
  have h := fst (encProd encTable encTable) encUnary
  have k := fst (encProd (encProd encTable encTable) encUnary) encUnary
  have j := snd (encProd (encProd encTable encTable) encUnary) encUnary
  have z := rat_mul' (read_time k.fst'.fst' k.snd' j) (read_time k.fst'.snd' j k.snd')
  unfold payoff
  apply rat_sum.comp
  apply listTabulate hn
  apply rat_sum.comp
  apply listTabulate (hn.comp h)
  exact z

theorem plus_time : ComputableInPolyTime (fun p => plus p.1 p.2)
    (encProd encTable encTable) encTable := by
  have hn := (fst encTable encTable).length_list'
  have h := fst (encProd encTable encTable) encUnary
  have k := fst (encProd (encProd encTable encTable) encUnary) encUnary
  have j := snd (encProd (encProd encTable encTable) encUnary) encUnary
  have z := rat_add' (read_time k.fst'.fst' k.snd' j) (read_time k.fst'.snd' k.snd' j)
  unfold plus
  apply listTabulate hn
  apply listTabulate (hn.comp h)
  exact z

theorem zero_time : ComputableInPolyTime zero encTable encTable := by
  have hn := (id' (encIn := encTable)).length_list'
  exact replicate hn (replicate hn (const 0))

theorem best_time : ComputableInPolyTime (fun p => best p.1 p.2)
    (encProd encTable (encList encTable)) encTable := by
  have h := fst encTable (encList encTable)
  have l := (zero_time.comp h).cons' (snd encTable (encList encTable))
  exact (headD [] (encA := encTable)).comp (peaks_time (v := payoff) l h payoff_time)

noncomputable section
variable {n m t : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}
  {P : Pool T} (R : Refined.Panel P)

theorem plus_eq (U V : QMat n) : plus (table U) (table V) = table (U + V) := by
  simp only [plus,table,List.length_ofFn,tabulate_eq,Deletion.Metric.read,lookup]
  rfl

theorem zero_eq (U : QMat n) : zero (table U) = table (0 : QMat n) := by
  apply List.ext_getElem (by simp [zero,table])
  intro i hi hi'
  apply List.ext_getElem (by simp [zero,table])
  intros
  simp [zero,table]

theorem payoff_eq (U : QMat n) :
    payoff (table (totalQ R)) (table U) = gainQ R U := by
  simp only [payoff,table,List.length_ofFn,tabulate_eq,Deletion.Metric.read,lookup,
    List.sum_ofFn,gainQ,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]

theorem best_spec {q : ℕ} (X : Fin q → QMat n) :
    ∃ W : QMat n,
      best (table (totalQ R)) (List.ofFn fun j => table (X j)) = table W ∧
      (W = 0 ∨ ∃ j, X j = W) ∧ gainQ R 0 ≤ gainQ R W ∧ ∀ j, gainQ R (X j) ≤ gainQ R W := by
  let v := List.ofFn fun j => table (X j)
  let A := table (totalQ R)
  have he : zero A = table (0 : QMat n) := zero_eq _
  have hp := pick_peak (zero A :: v) (payoff A) [] (by simp)
  have hw : best A v = table (0 : QMat n) ∨ ∃ j, table (X j) = best A v := by
    have mem : best A v ∈ zero A :: v := hp.1
    simpa only [he,List.mem_cons,v,List.mem_ofFn] using mem
  obtain ⟨W,hW,hm⟩ : ∃ W : QMat n, best A v = table W ∧ (W = 0 ∨ ∃ j, X j = W) := by
    rcases hw with h|⟨j,h⟩
    · exact ⟨0,h,.inl rfl⟩
    exact ⟨X j,h.symm,.inr ⟨j,rfl⟩⟩
  have hh : ∀ Y ∈ zero A :: v, payoff A Y ≤ payoff A (best A v) := hp.2
  rw [hW,he] at hh
  refine ⟨W,hW,hm,?_,fun j => ?_⟩
  · rw [← payoff_eq,← payoff_eq]
    exact hh _ List.mem_cons_self
  rw [← payoff_eq,← payoff_eq]
  exact hh _ (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨j,rfl⟩))

end
end ThinTrees.Runtime.Centers

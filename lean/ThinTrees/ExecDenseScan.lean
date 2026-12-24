module

public import ThinTrees.ExecDenseProbe

@[expose] public section

/-! # Inclusion-minimal dense subsets by successive exclusions -/

namespace ThinTrees.Runtime.ExecSites.Dense
open Turing.MultiTapeTM ComputableInPolyTime
open CostLP.IntegerCut CostLP.IntegerCut.EK
open Deletion.Orient (Quotient encQuotient)

variable (U : UniformProgram)

def step (x : Job) (s : List Bool) (i : ℕ) :=
  let t := Forest.erase s i
  if probe U (x,t) then t else s

def shrink (x : Probe) := (List.range x.1.1.1).foldl (step U x.1) x.2

theorem step_time : ComputableInPolyTime (fun p => step U p.1.1 p.1.2 p.2)
    (encProd encProbe encUnary) encBits := by
  have h := fst encProbe encUnary
  have ht := Forest.erase_time h.snd' (snd _ _)
  exact ((probe_time U).comp (h.fst'.prod ht)).ite ht h.snd'

lemma step_size (x : Job) (s : List Bool) (i : ℕ) :
    (step U x s i).length = s.length := by
  simp only [step]
  split <;> simp [Forest.erase]

theorem shrink_time : ComputableInPolyTime (shrink U) encProbe encBits := by
  have h := fst encJob encBits
  have hs := snd encJob encBits
  refine foldlWith_inv (step := step U) h (unary_range' h.fst'.fst') hs (step_time U)
    (fun p s => s.length = p.2.length) (fun _ => rfl)
    (fun _ _ _ _ he => (step_size _ _ _ _).trans he)
    hs.polyBounded_length (fun _ _ he => he.le)

variable {n m : ℕ} (G : Graph n m) (a b : ℕ) (S : Finset (Fin n))

theorem scan_eq (l : List (Fin n)) :
    (l.map Fin.val).foldl (step U (graph G,a,b)) (maskOf S) =
      maskOf (Site.DenseSearch.scan edmondsKarp G a b l S).1 := by
  induction l generalizing S with
  | nil => rfl
  | cons v l ih =>
    rw [List.map_cons,List.foldl_cons,Site.DenseSearch.scan]
    simp only [step,Forest.erase_eq,probe_eq]
    split <;> exact ih _

theorem shrink_eq :
    shrink U ((graph G,a,b),maskOf S) =
      maskOf (Site.DenseSearch.search edmondsKarp G a b S).1 := by
  have h := scan_eq U G a b S (List.finRange n)
  have he : (List.finRange n).map Fin.val = List.range n := by
    apply List.ext_getElem (by simp)
    intro i hi hi'
    simp
  rw [he] at h
  exact h

end ThinTrees.Runtime.ExecSites.Dense

module

public import ThinTrees.RuntimeDeletionPartitionTime
public import ThinTrees.RuntimeDeletionOrient

@[expose] public section

/-! # From a quotient to the demand test, §2.4

Compute the maximum forest union on the quotient, then orient each
record toward the least vertex in its component. Thus the input of
the complete separation subroutine only needs the unary vertex and
forest counts, the labelled quotient edges and the marked record pairs.
-/

namespace ThinTrees.Runtime.Deletion

open Site Finset DenseLP Turing.MultiTapeTM ComputableInPolyTime
open Orient (Quotient encQuotient)

abbrev Args := Quotient × ℕ × List (ℕ × ℕ)
abbrev encArgs := encProd encQuotient (encProd encUnary encPairs)

def color (parts : List (List Bool)) (e : ℕ) :=
  Transfer.first parts.length (fun i => (parts.getD i []).getD e false)

def partition (g : Quotient) (t : ℕ) :=
  (List.range g.2.length).map (color (Partition.solve (g,t)))

def assign (x : Args) : Input :=
  (x.1.1,x.2.1,x.1.2,Orient.tails x.1 (partition x.1 x.2.1),x.2.2)

def separate (B : Machine) (x : Args) := Round.check B (assign x)

theorem color_time :
    ComputableInPolyTime (fun p : List (List Bool) × ℕ => color p.1 p.2)
      (encProd (encList encBits) encUnary) encUnary := by
  let e := encProd (encList encBits) encUnary
  have hp := fst e encUnary
  have hi := snd e encUnary
  have ht := bitsGetDWithInput (listGetDWithInput hp.fst' hi []) hp.snd' false
  have hs := filterWith ht id' (range.comp (fst (encList encBits) encUnary).length_list')
  exact (headD 0).comp hs

theorem assign_time : ComputableInPolyTime assign encArgs encInput := by
  have hx := id' (encIn := encArgs)
  have hg := hx.fst'
  have ht := hx.snd'.fst'
  have hp := Partition.solve_time.comp ((Orient.binary_time.comp hg).prod ht)
  have hc := mapWith color_time hp (range.comp hg.snd'.length_list')
  exact hg.fst'.prod (ht.prod (hg.snd'.prod ((Orient.tails_time hg hc).prod hx.snd'.snd')))

theorem separate_time (B : Machine) :
    ComputableInPolyTime (separate B) encArgs Round.encShores := (Round.check_time B).comp assign_time

section Spec

variable {n m N t : ℕ} {P : Site n m}
  (M : Demand P N) (ht : 0 < t) (hg : P.H.trees.Nonempty) (hs : P.Sparse t)

def args (M : Demand P N) (t : ℕ) : Args :=
  (graph P.H,t,List.ofFn fun i => ((M.record (i,true)).val,(M.record (i,false)).val))

def forests (ht : 0 < t) (hg : P.H.trees.Nonempty) (hs : P.Sparse t) :=
  Site.partition (Partition.optimizer P.ne t) ht hg hs

theorem partition_spec :
    partition (graph P.H) t = Orient.labels (forests ht hg hs) := by
  have hm : (graph P.H).2.length = P.ne := List.length_ofFn
  rw [partition,hm,Partition.solve_eq hg ht,tabulate_eq]
  apply congrArg List.ofFn
  funext e
  rw [color,List.length_ofFn]
  apply Transfer.first_eq _ (Site.colors_exist (Partition.optimizer P.ne t) ht hg hs e)
  intro i
  simp only [lookup,mask_lookup,decide_eq_true_eq,mem_filter,mem_univ,true_and]

theorem assign_spec : assign (args M t) = input M (forests ht hg hs).rooted := by
  simp only [assign,args,partition_spec ht hg hs,Orient.tails_eq]
  rfl

variable {G : Graph (n+1) m}

theorem separate_spec (B : Machine) (hc : P.Compatible G) (hN : 0 < N)
    (hl : Demand.SmallLoss t) (hu : (tau t:ℝ) ≤ t) (hk : (kappa t:ℝ) ≤ 2 * Real.sqrt t)
    (ht : 0 < t) (hg : P.H.trees.Nonempty) (hs : P.Sparse t) :
    (separate B (args M t) = [] ∧ M.Passes (forests ht hg hs).rooted ∧ M.Certificate G t) ∨
    ∃ U W, separate B (args M t) = [(Round.ids U,Round.ids W)] ∧ P.Test t (tau t) U W := by
  rw [separate,assign_spec M ht hg hs]
  exact Round.check_spec B M _ hc hN hl hu hk

end Spec

theorem on_refined (B : Machine) : ∀ᶠ t : ℕ in Filter.atTop,
    ∀ {n m N : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}
      (A : Refined T) (i : Fin A.q), 0 < N → ∀ M : Demand (A.site i) N,
    (separate B (args M t) = [] ∧ M.Certificate G t) ∨
    ∃ U W, separate B (args M t) = [(Round.ids U,Round.ids W)] ∧ (A.site i).Test t (tau t) U W := by
  filter_upwards [Round.all_large B,tau_small] with t h ht
  intro n m N G x T A i hN M
  have hg := A.site_connected i ht.1 ht.2
  have hs := (A.ready i).sparse
  rw [separate,assign_spec M ht.1 hg hs]
  exact (h (A.ready i).compat hN M (forests ht.1 hg hs).rooted).imp_left
    (fun hh => ⟨hh.1,hh.2.2⟩)

end ThinTrees.Runtime.Deletion

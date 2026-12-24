module

public import ThinTrees.RuntimeFeasibility

@[expose] public section

/-! # Legal move search

Enumerate ordered pairs in the increasing order of free coordinates.
A diagonal pair tests a singleton. Each candidate requires the two
child feasibility checks with the same doubled denominator.
-/

namespace ThinTrees.Runtime.Rank
open Turing.MultiTapeTM ComputableInPolyTime
open Marginal Finset CostLP.IntegerCut.EK MoveSearch
open TightSearch (oracle)

abbrev State := Fit × List Bool × List Bool
abbrev encState := encProd encFit (encProd encBits encBits)
abbrev Choice := ℕ × ℕ
abbrev encChoice := encProd encUnary encUnary
abbrev encStep := encProd encState encChoice
abbrev Weights := List ℕ × List Bool × List Bool
abbrev encWeights := encProd (encList encNat) (encProd encBits encBits)

def weights (x : Weights) := (List.range x.1.length).map fun i =>
  2 * (x.1.getD i 0 + if x.2.1.getD i false then 1 else 0) +
    if x.2.2.getD i false then 1 else 0

def pairs (O : List Bool) :=
  let l := Augmentation.edges O
  l.product l

def fixed (p : State) (t : Choice) (side : Bool) :=
  if side then Augmentation.proposal p.2.2 t.2
  else if t.1 = t.2 then p.2.2 else Augmentation.proposal p.2.2 t.1

def child (p : State) (t : Choice) (side : Bool) : Fit :=
  let O := Runtime.Forest.erase (Runtime.Forest.erase p.2.1 t.1) t.2
  (p.1.1,2*p.1.2.1,weights (p.1.2.2,fixed p t side,O))

variable (U : UniformProgram)

def pass (p : State) (t : Choice) :=
  feasible U (child p t false) && feasible U (child p t true)

def find (p : State) := (pairs p.2.1).find? (pass U p)

theorem weights_time : ComputableInPolyTime weights encWeights (encList encNat) := by
  have hx := fst encWeights encUnary
  have hi := snd encWeights encUnary
  have hr := (bitsGetDWithInput hx.snd'.fst' hi false).ite
    (const (encOut := encNat) 1) (const 0)
  have ho := (bitsGetDWithInput hx.snd'.snd' hi false).ite
    (const (encOut := encNat) 1) (const 0)
  unfold weights
  apply listTabulate (fst (encList encNat) (encProd encBits encBits)).length_list'
  exact binary_add' (binary_mul' (const 2)
    (binary_add' (listGetDWithInput hx.fst' hi 0) hr)) ho

theorem pairs_time : ComputableInPolyTime pairs encBits (encList encChoice) := by
  unfold pairs List.product
  apply flatMapWithInput Augmentation.edges_time
  exact mapWith (id' (encIn := encChoice)) (snd encBits encUnary)
    (Augmentation.edges_time.comp (fst encBits encUnary))

theorem fixed_time (side : Bool) :
    ComputableInPolyTime (fun p : State × Choice => fixed p.1 p.2 side) encStep encBits := by
  have hx := (fst encState encChoice).snd'.snd'
  have ht := snd encState encChoice
  cases side <;> simp only [fixed,Bool.false_eq_true,↓reduceIte]
  · exact ite_decide (ht.fst'.decide_eq' ht.snd') hx
      (Augmentation.proposal_time.comp (hx.prod ht.fst'))
  exact Augmentation.proposal_time.comp (hx.prod ht.snd')

theorem child_time (side : Bool) :
    ComputableInPolyTime (fun p : State × Choice => child p.1 p.2 side) encStep encFit := by
  have hx := fst encState encChoice
  have ht := snd encState encChoice
  have ho := Runtime.Forest.erase_time (Runtime.Forest.erase_time hx.snd'.fst' ht.fst') ht.snd'
  have hw := weights_time.comp (hx.fst'.snd'.snd'.prod ((fixed_time side).prod ho))
  exact hx.fst'.fst'.prod ((binary_mul' (const 2) hx.fst'.snd'.fst').prod hw)

theorem pass_time : ComputableInPolyTime (fun p : State × Choice => pass U p.1 p.2)
    encStep encBool :=
  bool_and' ((feasible_time U).comp (child_time false)) ((feasible_time U).comp (child_time true))

theorem find_time : ComputableInPolyTime (find U) encState (encSilentOption encChoice) :=
  findWithInput (pairs_time.comp (snd encFit (encProd encBits encBits)).fst') (pass_time U)

variable {n m : ℕ} {G : Graph n m} {z : QVector m}

def state (G : Graph n m) (z : QVector m) (k : ℕ) (a : Fin m → ℕ) (O R : Label m) : State :=
  ((point G z,k,List.ofFn a),maskOf O,maskOf R)

def choice (t : Trial m) : Choice := (t.1.val,t.2.val)

lemma weights_eq (a : Fin m → ℕ) (O R : Label m) :
    weights (List.ofFn a,maskOf R,maskOf O) = List.ofFn (counts a R O) := by
  simp only [weights,List.length_ofFn,tabulate_eq,lookup,mask_lookup,decide_eq_true_eq]
  rfl

lemma pairs_eq (O : Label m) : pairs (maskOf O) = (candidates O).map choice := by
  change pairs (maskOf O) = ((MoveSearch.order O).product (MoveSearch.order O)).map choice
  simp only [pairs,Augmentation.edges_mask,MoveSearch.order,List.product,
    List.flatMap_map,List.map_flatMap,List.map_map,Function.comp_def,choice]

lemma pass_eq (hn : 0 < n) (hz : real z ∈ G.poly) (k : ℕ) (a : Fin m → ℕ)
    (O R : Label m) (t : Trial m) :
    pass U (state G z k a O R) (choice t) =
      (MoveSearch.test (SFM.minimize m (2*k*m).size) k a O R t).run
        (((oracle m).build n G z).1.test univ) := by
  by_cases h : t.1 = t.2 <;>
    simp only [pass,child,fixed,state,choice,Fin.val_inj,h,Runtime.Forest.erase_eq,
      Augmentation.proposal_mask,weights_eq,feasible_eq U hn hz,test,Plan.run_bind,
      Plan.run,left,right,rest,Bool.false_eq_true,↓reduceIte]

lemma scan_eq (hn : 0 < n) (hz : real z ∈ G.poly) (k : ℕ) (a : Fin m → ℕ)
    (O R : Label m) (l : List (Trial m)) :
    (l.map choice).find? (pass U (state G z k a O R)) = Option.map choice
      ((scan (MoveSearch.test (SFM.minimize m (2*k*m).size) k a O R) l).run
        (((oracle m).build n G z).1.test univ)) := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    simp only [List.map_cons,List.find?_cons,pass_eq U hn hz,scan,Plan.run_bind]
    split
    · rename_i hh; rw [ite_eq_left hh]; rfl
    · rename_i hh; rw [ite_eq_right (Bool.eq_false_iff.mp hh)]; exact ih

theorem find_eq (hn : 0 < n) (hz : real z ∈ G.poly) (k : ℕ) (a : Fin m → ℕ)
    (O R : Label m) :
    find U (state G z k a O R) = Option.map choice
      ((search (SFM.minimize m (2*k*m).size) k a O R).run
        (((oracle m).build n G z).1.test univ)) := by
  simp only [find,state,pairs_eq,search]
  exact scan_eq U hn hz k a O R _

theorem legal_move :
    RunsInPolyTime encState (encSilentOption encChoice) (find U) ∧
    ∀ {n m} (G : Graph n m) (z : QVector m), 0 < n → real z ∈ G.poly →
      ∀ (k : ℕ) (a : Fin m → ℕ) (O R : Label m), O.Nonempty → Disjoint O R →
        fits (G.faceBases (real z)) (2*k) (counts a R O) →
        ∃ t, find U (state G z k a O R) = some (choice t) ∧ Legal (G.faceBases (real z)) k a O R t := by
  refine ⟨runs_iff.mpr (find_time U),?_⟩
  intro n m G z hn hz k a O R ho hd hv
  have h := G.mem_face hz
  rw [G.face_hull] at h
  obtain ⟨_,T,hT,_⟩ := convexHull_nonempty_iff.mp ⟨_,h⟩
  have hi := (CostLP.built (oracle m) hn hz le_rfl).formulation.independence hn hz
  obtain ⟨t,ht,hl⟩ := (find_move hi ⟨T,hT⟩ (G.face_exchange _)
    (exact_minimizer m _) hd hv ho).1
  exact ⟨t,by rw [find_eq U hn hz,ht]; rfl,hl⟩

end ThinTrees.Runtime.Rank

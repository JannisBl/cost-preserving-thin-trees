module

public import ThinTrees.RuntimeInitialLocal
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

@[expose] public section

/-! # The largest common packing after signing

Write one explicit copy for every selected edge. Scan the common
packing sizes from half the current number of trees downwards, using
the capacitated feasibility machine independently in each quotient.
-/

namespace ThinTrees.Runtime.Repacking
open Turing.MultiTapeTM ComputableInPolyTime
open Marginal Finset

abbrev Item := GraphData × List ℕ × List Bool
abbrev encItem := encProd encGraphData (encProd (encList encNat) encBits)
abbrev Input := ℕ × List Item
abbrev encInput := encProd encUnary (encList encItem)
abbrev encPair := encProd encUnary encUnary

def keys (s : List Bool) := (Augmentation.edges s).map fun e => (e,0)

def job (t r : ℕ) (l : Item) : Transfer.Input := (l.1,t,1,r,keys l.2.2)

def check (x : Input) (r : ℕ) :=
  x.2.all fun l => Rank.packFeasible (Transfer.initial (job x.1 r l))

def scan (x : Input) (k : ℕ) :=
  (((List.range (k+1)).reverse).filter (check x)).headD 0

def largest (x : Input) := scan x (x.1/2)

def result (t r : ℕ) (l : Item) : InitialPacking.Row :=
  (l.2.1,Transfer.solve (job t r l))

def rows (x : Input) := x.2.map (result x.1 (largest x))

theorem keys_time : ComputableInPolyTime keys encBits Copies.encKeys :=
  (ComputableInPolyTime.map (unary_to_binary.prod (const 0))).comp Augmentation.edges_time

theorem job_time : ComputableInPolyTime (fun p : (ℕ × ℕ) × Item =>
    job p.1.1 p.1.2 p.2) (encProd encPair encItem) Transfer.encInput := by
  have hx := fst encPair encItem
  have hl := snd encPair encItem
  exact hl.fst'.prod ((unary_to_binary.comp hx.fst').prod
    ((const 1).prod (hx.snd'.prod (keys_time.comp hl.snd'.snd'))))

theorem check_time : ComputableInPolyTime (fun p : Input × ℕ => check p.1 p.2)
    (encProd encInput encUnary) encBool := by
  have hx := fst encInput encUnary
  have hr := snd encInput encUnary
  have h := Rank.packFeasible_time.comp (Transfer.initial_time.comp job_time)
  have ha := allWith h (hx.fst'.prod hr) hx.snd'
  dsimp only [Function.comp_def] at ha
  unfold check
  with_reducible exact ha

theorem largest_time : ComputableInPolyTime largest encInput encUnary := by
  have hn := unary_succ.comp ((unary_div_const 2).comp (fst encUnary (encList encItem)))
  have hh := (listReverse encUnary).comp (unary_range' hn)
  exact (headD 0).comp (filterWithInput (test := check) hh check_time)

theorem rows_time : ComputableInPolyTime rows encInput InitialPacking.encRows := by
  have hr := (snd encPair encItem).snd'.fst'.prod (Transfer.solve_time.comp job_time)
  exact mapWith hr ((fst encUnary (encList encItem)).prod largest_time)
    (snd encUnary (encList encItem))

variable {n m b t q r : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}
  (Q : Bundle T b) (o : Q.Solvers q) (plus : Finset Q.Edge)

def item (i : Fin Q.q) : Item :=
  (graph (Q.H i),List.ofFn (fun e => (Q.label ⟨i,e⟩).val),maskOf (Q.selected plus i))

def data : Input := (t,List.ofFn (item Q plus))

theorem keys_eq (S : Label m) : Copies.Represents (keys (maskOf S))
    (univ : Finset (PackingAlgorithm.Copies.Edge (mark S))) := by
  constructor
  · rw [card_univ,PackingAlgorithm.Copies.records]
    simp [keys,Augmentation.edges_mask,mark]
  intro a
  simp only [keys,Augmentation.edges_mask,List.mem_map,mem_sort,mem_univ,true_and]
  constructor
  · rintro ⟨_,⟨e,he,rfl⟩,rfl⟩
    exact ⟨⟨e,⟨0,by simp [mark,he]⟩⟩,rfl⟩
  rintro ⟨⟨e,j⟩,rfl⟩
  have hj := j.isLt
  have he : e ∈ S := by by_contra h; simp [mark,h] at hj
  have h0 : j.val = 0 := by simp only [mark,he,↓reduceIte] at hj; omega
  exact ⟨e.val,⟨e,he,rfl⟩,by simp [Copies.key,h0]⟩

theorem check_eq (hb : 1 ≤ b) (hr : r ≤ t) :
    check (data Q plus) r = Q.packTest o plus r := by
  apply Bool.eq_iff_iff.mpr
  rw [Q.packTest_iff o plus hb hr,← Q.cap_iff plus hb]
  simp only [check,data,List.all_eq_true,List.mem_ofFn,forall_exists_index,forall_apply_eq_imp_iff]
  apply forall_congr'
  intro i
  unfold job item
  rw [Transfer.initial_eq (Q.H i) (keys_eq (Q.selected plus i))]
  exact Rank.packing_feasibility.2 _ (Q.connected hb i) _ _ hr (Q.unit_cap plus i)

theorem scan_eq (hb : 1 ≤ b) (k : ℕ) (hk : k ≤ t) :
    scan (data Q plus) k = Nat.findGreatest (fun r => Q.packTest o plus r = true) k := by
  induction k with
  | zero =>
    change (([0].filter (check (data Q plus))).headD 0) = 0
    rw [List.filter_cons]
    split <;> rfl
  | succ k ih =>
    unfold scan
    rw [Nat.findGreatest_succ,List.range_succ,List.reverse_append,List.reverse_singleton,
      List.singleton_append,List.filter_cons,check_eq Q o plus hb hk]
    split
    · rfl
    exact ih (by omega)

theorem largest_eq (hb : 1 ≤ b) : largest (data Q plus) = Q.largest o plus :=
  scan_eq Q o plus hb _ (Nat.div_le_self _ _)

theorem supported (hb : 1 ≤ b) :
    Q.largest o plus ≤ t ∧ Q.Supports plus (Q.largest o plus) := by
  have h : Q.Supports plus 0 := fun _ _ _ _ => by simp
  obtain ⟨_,hl,hs⟩ := Q.largest_spec o plus hb (Nat.zero_le _) h
  exact ⟨hl.trans (Nat.div_le_self _ _),hs⟩

def treeRow (r : ℕ) (i : Fin Q.q) : InitialPacking.Row :=
  (List.ofFn (fun e => (Q.label ⟨i,e⟩).val),
    List.ofFn fun j => maskOf (Q.quotientTrees o plus r i j))

theorem rows_eq (hb : 1 ≤ b) (ho : ∀ i, (o i).partition = none) :
    rows (data Q plus) = List.ofFn (treeRow Q o plus (Q.largest o plus)) := by
  obtain ⟨hr,hs⟩ := supported Q o plus hb
  rw [rows,largest_eq Q o plus hb]
  simp only [data,List.map_ofFn,Function.comp_def]
  apply congrArg List.ofFn
  funext i
  have he := Transfer.solve_eq (o i) (Q.connected hb i) (keys_eq (Q.selected plus i)) hr
    (Q.unit_cap plus i) ((Q.cap_iff plus hb).mpr hs i)
  simp only [result,item,job,treeRow,Bundle.quotientTrees,PackingAlgorithm.compute,ho]
  exact congrArg (Prod.mk _) he

end ThinTrees.Runtime.Repacking

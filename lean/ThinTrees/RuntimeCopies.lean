module

public import ThinTrees.RuntimeForest
public import ThinTrees.ForestCopies
public import ThinTrees.SigningTimeInitial
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary

@[expose] public section

/-! # Explicit copies in the initial packing

The label table of a quotient maps local edge numbers to original edge
numbers. Clear each denominator separately by integer division. Only
the resulting multiplicity is converted to a unary counter, with the
global bound on the total number of records as a cutoff. A candidate
forest is a list of pairs of binary indices.
-/

namespace ThinTrees.Runtime.Copies
open Turing.MultiTapeTM ComputableInPolyTime
open PackingAlgorithm.Copies Marginal Finset FaceAlgorithm

abbrev Key := ℕ × ℕ
abbrev encKey := encProd encNat encNat
abbrev encKeys := encList encKey
abbrev Material := List ℚ × List ℕ
abbrev encMaterial := encProd (encList encRat) (encList encNat)

def count (v : List ℚ) (i : ℕ) :=
  let q := v.getD i 0
  min (2*v.length*v.length) (2*v.length*q.num.natAbs/q.den)

def expand (p : Material) :=
  (List.range p.2.length).flatMap fun e =>
    (List.range (count p.1 (p.2.getD e 0))).map fun j => (e,j)

def project (p : GraphData × List Key) :=
  (List.range p.1.2.length).map fun e => p.2.any fun a => decide (a.1 = e)

def check (p : GraphData × List Key) :=
  decide (pop (project p) = p.2.length) && Runtime.Forest.check (p.1,project p)

theorem count_time : ComputableInPolyTime (fun p : List ℚ × ℕ => count p.1 p.2)
    (encProd (encList encRat) encNat) encUnary := by
  have hv := fst (encList encRat) encNat
  have hi := snd (encList encRat) encNat
  have hq := listGetD_binary (encA := encRat) 0 hv hi
  have hm := length_list' hv
  have ha := unary_mul' (const 2) hm
  exact binary_min_unary' (unary_mul' ha hm)
    (binary_div' (binary_mul' (unary_to_binary.comp ha)
      (intBin_natAbs.comp (rat_num.comp hq))) (rat_den.comp hq))

theorem expand_time : ComputableInPolyTime expand encMaterial encKeys := by
  have hx := fst encMaterial encUnary
  have hi := snd encMaterial encUnary
  have hc := count_time.comp (hx.fst'.prod (listGetDWithInput hx.snd' hi 0))
  unfold expand
  apply flatMapWithInput (unary_range' (snd (encList encRat) (encList encNat)).length_list')
  apply listTabulate hc
  exact (unary_to_binary.comp (hi.comp (fst _ encUnary))).prod
    (unary_to_binary.comp (snd _ encUnary))

theorem project_time : ComputableInPolyTime project (encProd encGraphData encKeys) encBits := by
  have hp := fst (encProd encGraphData encKeys) encUnary
  have hi := snd (encProd encGraphData encKeys) encUnary
  unfold project
  apply mapToBitsWithInput (unary_range' (fst encGraphData encKeys).snd'.length_list')
  apply anyWithInput hp.snd'
  exact (snd _ encKey).fst'.decide_eq' (unary_to_binary.comp (hi.comp (fst _ encKey)))

theorem check_time : ComputableInPolyTime check (encProd encGraphData encKeys) encBool :=
  bool_and' ((pop_time.comp project_time).decide_eq'
    (unary_to_binary.comp (snd encGraphData encKeys).length_list'))
    (Runtime.Forest.check_time.comp ((fst encGraphData encKeys).prod project_time))

variable {n m : ℕ} {G : Graph (n+1) m} {z : QVector m} {c : Fin m → ℕ}

def key (a : Edge c) : Key := (a.1.val,a.2.val)

theorem key_injective : Function.Injective (key (c := c)) := by
  rintro ⟨i,j⟩ ⟨e,k⟩ h
  obtain rfl : i = e := Fin.ext (congrArg Prod.fst h)
  obtain rfl : j = k := Fin.ext (congrArg Prod.snd h)
  rfl

def Represents (l : List Key) (I : Finset (Edge c)) : Prop :=
  l.length = I.card ∧ ∀ a, a ∈ l ↔ ∃ d ∈ I, key d = a

theorem Represents.canonical (I : Finset (Edge c)) : Represents (I.toList.map key) I := by
  simp [Represents]

theorem Represents.nodup {l : List Key} {I : Finset (Edge c)}
    (h : Represents l I) : l.Nodup := by
  have he : l.toFinset = I.image key := by
    ext a
    simp only [List.mem_toFinset,h.2,mem_image]
  exact (Multiset.toFinset_card_eq_card_iff_nodup (m := ↑l)).mp
    (by change l.toFinset.card = l.length; rw [he,card_image_of_injective _ key_injective,h.1])

theorem project_eq {l : List Key} {I : Finset (Edge c)} (h : Represents l I) :
    project (graph G,l) = maskOf (I.image Sigma.fst) := by
  simp only [project,graph,List.length_ofFn,tabulate_eq,maskOf]
  apply congrArg List.ofFn
  funext i
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true,decide_eq_true_eq,h.2,mem_image]
  constructor
  · rintro ⟨a,⟨d,hd,rfl⟩,he⟩
    exact ⟨d,hd,Fin.ext he⟩
  rintro ⟨d,hd,rfl⟩
  exact ⟨key d,⟨d,hd,rfl⟩,rfl⟩

theorem check_eq {l : List Key} {I : Finset (Edge c)}
    (hg : G.trees.Nonempty) (h : Represents l I) :
    check (graph G,l) = acyclic (CostLP.acyclic G) I := by
  obtain ⟨T,hT⟩ := hg
  have hn : n ≤ m := (Frame.tree_card G hT).symm.le.trans (by simpa using card_le_univ T)
  simp only [check,project_eq (G := G) h,pop_mask,h.1,acyclic,
    Runtime.Forest.check_eq G _ (Nat.succ_le_succ hn)]

theorem copy_oracle :
    RunsInPolyTime (encProd encGraphData encKeys) encBool check ∧
    ∀ {n m} (G : Graph (n+1) m) {c : Fin m → ℕ} (I : Finset (Edge c)) (l : List Key),
      G.trees.Nonempty → Represents l I →
      (check (graph G,l) = true ↔ PackingAlgorithm.Copies.Forest G I) :=
  ⟨runs_iff.mpr check_time,fun {_ _} G {_} _ _ hg h => by rw [check_eq hg h,acyclic_iff]⟩

lemma count_eq (hz : real z ∈ G.poly) (e : Fin m) :
    count (List.ofFn z) e.val = capacity z e := by
  have hn : n ≤ m := Nat.le_of_succ_le_succ (order_bound hz)
  have hc := (single_le_sum (f := copies (real z)) (fun _ _ => Nat.zero_le _)
    (mem_univ e)).trans (G.total_copies hz)
  have he : capacity z e ≤ 2*m*m := by
    rw [capacity_eq hz]
    exact hc.trans (Nat.mul_le_mul_left _ hn)
  simp only [count,lookup,List.length_ofFn]
  exact min_eq_right he

def material {d : ℕ} (z : QVector m) (labels : Fin d → Fin m) : Material :=
  (List.ofFn z,List.ofFn (fun i => (labels i).val))

theorem expand_eq {d : ℕ} (hz : real z ∈ G.poly) (labels : Fin d → Fin m) :
    Represents (expand (material z labels))
      (univ : Finset (Edge (fun i => capacity z (labels i)))) := by
  constructor
  · simp only [expand,material,List.length_ofFn,List.length_flatMap,
       tabulate_eq,lookup,count_eq hz,
      List.sum_ofFn,card_univ,records]
  intro a
  simp only [expand,material,List.length_ofFn,List.mem_flatMap,List.mem_map,List.mem_range,
    mem_univ,true_and]
  constructor
  · rintro ⟨i,hi,j,hj,rfl⟩
    let e : Fin d := ⟨i,hi⟩
    rw [show i = e.val from rfl,lookup,count_eq hz] at hj
    exact ⟨⟨e,⟨j,hj⟩⟩,rfl⟩
  rintro ⟨⟨e,j⟩,rfl⟩
  refine ⟨e.val,e.isLt,j.val,?_,rfl⟩
  rw [lookup,count_eq hz]
  exact j.isLt

def prepare (p : List ℚ × List (List ℕ)) := p.2.map fun l => expand (p.1,l)

def inputs (P : Product G (real z)) :=
  (List.ofFn z,List.ofFn fun i => List.ofFn fun e => (P.label ⟨i,e⟩).val)

theorem prepare_time : ComputableInPolyTime prepare
    (encProd (encList encRat) (encList (encList encNat))) (encList encKeys) :=
  mapWith expand_time (fst _ _) (snd _ _)

theorem initial_records (P : Product G (real z)) (hz : real z ∈ G.poly) :
    RunsInPolyTime (encProd (encList encRat) (encList (encList encNat))) (encList encKeys)
      prepare ∧
    (∀ i : Fin P.q, Represents ((prepare (inputs P)).getD i.val [])
      (univ : Finset (Edge (Initial.cap P i)))) ∧
    (prepare (inputs P)).flatten.length ≤ 2*m*n := by
  refine ⟨runs_iff.mpr prepare_time,?_,?_⟩
  · intro i
    simp only [prepare,inputs,List.map_ofFn,Function.comp_def,lookup]
    exact expand_eq hz (fun e => P.label ⟨i,e⟩)
  simp only [prepare,inputs,List.map_ofFn,Function.comp_def,List.length_flatten,List.sum_ofFn]
  refine le_trans (Finset.sum_le_sum ?_) (Initial.copy_count P hz)
  intro i _
  exact ((expand_eq hz (fun e => P.label ⟨i,e⟩)).1.trans
    (card_univ.trans (records _))).le

end ThinTrees.Runtime.Copies

module

public import ThinTrees.RuntimeCopies
public import ThinTrees.RuntimeTransfer

@[expose] public section

/-! # Packing spanning trees on the explicit copy list

Recover the capacities from the list of labelled copies, transfer
exactly one unit for every record, and run a greedy forest extraction
in each final part. The part count is unary, since we write down all
of the output trees.
-/

namespace ThinTrees.Runtime.Transfer
open Turing.MultiTapeTM ComputableInPolyTime
open Rank Finset UnionRank PackingAlgorithm
open ThinTrees.Runtime.Copies (Key encKeys encKey Represents key)

abbrev Input := GraphData × ℕ × ℕ × ℕ × List Key
abbrev encInput := encProd encGraphData (encProd encNat (encProd encNat
  (encProd encUnary encKeys)))

def counts (g : GraphData) (l : List Key) :=
  (List.range g.2.length).map fun e => (l.filter fun d => decide (d.1 = e)).length

def initial (p : Input) : Packing :=
  (p.1,p.2.1,p.2.2.1,List.replicate p.2.2.2.1 (List.replicate p.1.2.length false),
    counts p.1 p.2.2.2.2)

def solve (p : Input) :=
  if p.2.2.2.1 = 0 then []
  else
    let x := step^[p.2.2.2.2.length] (initial p)
    x.2.2.2.1.map fun I => Rank.greedy forest ((p.1,[]),I)

theorem counts_time :
    ComputableInPolyTime (fun p : GraphData × List Key => counts p.1 p.2)
      (encProd encGraphData encKeys) (encList encNat) := by
  have hp := fst (encProd encGraphData encKeys) encUnary
  have hi := snd (encProd encGraphData encKeys) encUnary
  unfold counts
  apply listTabulate (fst encGraphData encKeys).snd'.length_list'
  apply unary_to_binary.comp
  apply length_list'
  apply filterWithInput hp.snd'
  exact (snd _ encKey).fst'.decide_eq' (unary_to_binary.comp (hi.comp (fst _ encKey)))

theorem initial_time : ComputableInPolyTime initial encInput encPacking := by
  have hp := id' (encIn := encInput)
  have hk := hp.snd'.snd'.snd'
  have h0 := (bitsReplicate false).comp hp.fst'.snd'.length_list'
  exact hp.fst'.prod (hp.snd'.fst'.prod (hp.snd'.snd'.fst'.prod
    ((ComputableInPolyTime.replicate hk.fst' h0).prod
      (counts_time.comp (hp.fst'.prod hk.snd')))))

theorem solve_time : ComputableInPolyTime solve encInput (encList encBits) := by
  have hp := id' (encIn := encInput)
  have hk := hp.snd'.snd'.snd'
  have h := iterate_of_bounded_growth (growth := 0) hk.snd'.length_list'
    initial_time step_time step_le
  have hz := hp.fst'.prod (const (encOut := encList encRat) [])
  have he := mapWith (greedy_time forest_time) hz h.snd'.snd'.snd'.fst'
  unfold solve
  simpa only [Function.comp_def,id_eq] using
    ite_decide (hk.fst'.decide_eq' (const 0)) (const []) he

variable {n m b R C q : ℕ} {H : Graph (n+1) m} {c : Fin m → ℕ} {l : List Key}

lemma counts_eq (H : Graph (n+1) m)
    (hl : Represents l (univ : Finset (PackingAlgorithm.Copies.Edge c))) :
    counts (graph H) l = List.ofFn c := by
  simp only [counts,graph,List.length_ofFn,tabulate_eq]
  apply congrArg List.ofFn
  funext i
  have he : (l.filter fun d => decide (d.1 = i.val)).toFinset =
      univ.image (fun j : Fin (c i) => (i.val,j.val)) := by
    ext a
    simp only [List.mem_toFinset,List.mem_filter,hl.2,mem_univ,true_and,decide_eq_true_eq,mem_image]
    constructor
    · rintro ⟨⟨⟨e,j⟩,rfl⟩,hh⟩
      obtain rfl : e = i := Fin.ext hh
      exact ⟨j,rfl⟩
    rintro ⟨j,rfl⟩
    exact ⟨⟨⟨i,j⟩,rfl⟩,rfl⟩
  rw [← List.toFinset_card_of_nodup (hl.nodup.filter _),he,
    card_image_of_injective _ (by intro x y h; exact Fin.ext (congrArg Prod.snd h)),
    card_univ,Fintype.card_fin]

lemma initial_eq (H : Graph (n+1) m)
    (hl : Represents l (univ : Finset (PackingAlgorithm.Copies.Edge c))) :
    initial (graph H,R,C,b,l) = instanceOf H R C (empty m b) c := by
  simp only [initial,counts_eq H hl,instanceOf]
  simp [graph,empty,maskOf,List.ofFn_const]

theorem solve_eq (o : Optimizer m R C q) (hg : H.trees.Nonempty)
    (hl : Represents l (univ : Finset (PackingAlgorithm.Copies.Edge c)))
    (hb : b ≤ R) (hc : ∀ i, c i ≤ C) (h : Good H.trees (empty m b) c n) :
    solve (graph H,R,C,b,l) = List.ofFn fun i => maskOf ((byTransfer o H b c).1 i) := by
  have hk := hl.1.trans (card_univ.trans (PackingAlgorithm.Copies.records c))
  by_cases hz : b = 0
  · subst b; simp [solve]
  simp only [solve,hz,↓reduceIte,initial_eq H hl,hk,byTransfer]
  rw [fill_eq o hg hb (Nat.pos_of_ne_zero hz) _ hc rfl h]
  simp only [List.map_ofFn,Function.comp_def,extract_eq hg]

theorem packing :
    RunsInPolyTime encInput (encList encBits) solve ∧
    ∀ {n m b R C} (H : Graph (n+1) m) (c : Fin m → ℕ) (l : List Key),
      H.trees.Nonempty → Represents l (univ : Finset (PackingAlgorithm.Copies.Edge c)) →
      b ≤ R → (∀ i, c i ≤ C) →
      (∀ k (p : Fin (n+1) → Fin (k+1)), Function.Surjective p →
        b*k ≤ ∑ e ∈ H.crossing p, c e) →
      ∃ V : Family m b, solve (graph H,R,C,b,l) = List.ofFn (fun i => maskOf (V i)) ∧
        Valid H c V := by
  refine ⟨runs_iff.mpr solve_time,?_⟩
  intro n m b R C H c l hg hl hb hc hp
  let o : Optimizer m R C (MoveSearch.SFM.queries (m+((R+C)*m).size+1)) :=
    ⟨_,exact_minimizer m _,none⟩
  have h := (criterion hg).mpr hp
  exact ⟨_,solve_eq o hg hl hb hc h,(byTransfer_spec o hg hb hc h).1⟩

end ThinTrees.Runtime.Transfer

module

public import ThinTrees.RuntimeIndependence
public import ThinTrees.RuntimeAugment
public import ThinTrees.SigningTimeRank
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary

@[expose] public section

/-! # Rank and the two submodular value oracles

Greedy rank starts the augmentation scan at the empty set. For the
move objective it uses the face independence machine. The capacitated
packing objective uses a scan in each assigned forest and sums the
capacities outside the proposed set.
-/

namespace ThinTrees.Runtime.Rank
open Turing.MultiTapeTM ComputableInPolyTime
open Marginal Finset CostLP.IntegerCut.EK

abbrev encQuery := encProd encPoint encBits

def greedy (test : Point × List Bool → Bool) (p : Point × List Bool) :=
  augment test (p.1,p.2,List.replicate p.2.length false)

def readRank (test : Point × List Bool → Bool) (p : Point × List Bool) := pop (greedy test p)

def weighted (inside : Bool) (p : List ℕ × List Bool) :=
  ((List.range p.2.length).map fun i =>
    if p.2.getD i false = inside then p.1.getD i 0 else 0).sum

theorem greedy_time {test : Point × List Bool → Bool}
    (ht : ComputableInPolyTime test encQuery encBool) :
    ComputableInPolyTime (greedy test) encQuery encBits := by
  have hs := snd encPoint encBits
  exact (augment_time ht).comp
    ((fst _ _).prod (hs.prod ((bitsReplicate false).comp (length_bits.comp hs))))

theorem readRank_time {test : Point × List Bool → Bool}
    (ht : ComputableInPolyTime test encQuery encBool) :
    ComputableInPolyTime (readRank test) encQuery encNat :=
  pop_time.comp (greedy_time ht)

theorem weighted_time (inside : Bool) : ComputableInPolyTime (weighted inside)
    (encProd (encList encNat) encBits) encNat := by
  have hp := fst (encProd (encList encNat) encBits) encUnary
  have hi := snd (encProd (encList encNat) encBits) encUnary
  unfold weighted
  apply binary_sum.comp
  apply listTabulate (length_bits.comp (snd _ _))
  exact ite_decide ((bitsGetDWithInput hp.snd' hi false).decide_eq' (const inside))
    (listGetDWithInput hp.fst' hi 0) (const 0)

variable {n m b : ℕ} {G : Graph n m} {z : QVector m}

theorem grow_eq (f : Label m → Bool) (l : List (Fin m)) (I : Label m) :
    CostLP.grow f l I = (MoveSearch.greedy l I).run f := by
  induction l generalizing I with
  | nil => rfl
  | cons e l ih => simp only [CostLP.grow,MoveSearch.greedy,MoveSearch.Plan.run,ih]

theorem greedy_eq (p : Point) {test : Point × List Bool → Bool} {f : Label m → Bool}
    (ht : ∀ I, test (p,maskOf I) = f I) (S : Label m) :
    greedy test (p,maskOf S) = maskOf ((MoveSearch.greedy (MoveSearch.order S) ∅).run f) := by
  have h0 : List.replicate m false = maskOf (∅ : Label m) := by
    simp [maskOf,List.ofFn_const]
  simp only [greedy,mask_length,h0,augment_eq p ht,CostLP.augment,grow_eq,MoveSearch.order]

theorem readRank_eq (p : Point) {test : Point × List Bool → Bool} {f : Label m → Bool}
    (ht : ∀ I, test (p,maskOf I) = f I) (S : Label m) :
    readRank test (p,maskOf S) = (MoveSearch.rank S).run f := by
  simp only [readRank,greedy_eq p ht,pop_mask,MoveSearch.rank,MoveSearch.Plan.run_bind,MoveSearch.Plan.run]

theorem weighted_inside (v : Fin m → ℕ) (S : Label m) :
    weighted true (List.ofFn v,maskOf S) = ∑ i ∈ S, v i := by
  simp only [weighted,mask_length,tabulate_eq,List.sum_ofFn,mask_lookup,lookup,
    decide_eq_true_eq,← sum_filter,filter_mem_eq_inter,univ_inter]

theorem weighted_outside (v : Fin m → ℕ) (S : Label m) :
    weighted false (List.ofFn v,maskOf S) = UnionRank.outside v S := by
  simp only [weighted,mask_length,tabulate_eq,List.sum_ofFn,mask_lookup,lookup,
    decide_eq_false_iff_not,ite_not,UnionRank.outside]

section Move
open TightSearch

abbrev Move := Point × ℕ × List ℕ × List Bool
abbrev encMove := encProd encPoint (encProd encNat (encProd (encList encNat) encBits))

variable (U : UniformProgram)

def move (p : Move) : ℤ :=
  ↑(p.2.1 * readRank (independent U) (p.1,p.2.2.2)) - (weighted true p.2.2 : ℤ)

theorem move_time : ComputableInPolyTime (move U) encMove encIntBin := by
  have hp := id' (encIn := encMove)
  have hr := (readRank_time (independent_time U)).comp (hp.fst'.prod hp.snd'.snd'.snd')
  exact intBin_sub' (intBin_natCast.comp (binary_mul' hp.snd'.fst' hr))
    (intBin_natCast.comp ((weighted_time true).comp hp.snd'.snd'))

theorem face_rank (hn : 0 < n) (hz : real z ∈ G.poly) (S : Label m) :
    readRank (independent U) (point G z,maskOf S) = baseRank (G.faceBases (real z)) S := by
  have h := G.mem_face hz
  rw [G.face_hull] at h
  obtain ⟨_,T,hT,_⟩ := convexHull_nonempty_iff.mp ⟨_,h⟩
  have ht : MoveSearch.Correct (G.faceBases (real z))
      (fun I => independent U (point G z,maskOf I)) := independent_iff U G z hn hz
  exact (readRank_eq _ (test := independent U) (fun _ => rfl) S).trans
    (MoveSearch.rank_correct ht ⟨T,hT⟩ (G.face_exchange _) S)

theorem move_oracle :
    RunsInPolyTime encMove encIntBin (move U) ∧
    ∀ {n m} (G : Graph n m) (z : QVector m), 0 < n → real z ∈ G.poly →
      ∀ (k : ℕ) (v : Fin m → ℕ) (S : Label m),
        move U (point G z,k,List.ofFn v,maskOf S) =
          MoveSearch.value (((oracle m).build n G z).1.test univ) k v S := by
  refine ⟨runs_iff.mpr (move_time U),?_⟩
  intro n m G z hn hz k v S
  simp only [move,weighted_inside,readRank_eq _ (independent_eq U G z hn hz),
    MoveSearch.value,MoveSearch.objective,MoveSearch.Plan.run_bind,MoveSearch.Plan.run,Nat.cast_mul,Nat.cast_sum]

end Move

section Packing

abbrev PackQuery := GraphData × List (List Bool) × List ℕ × List Bool
abbrev encPack := encProd encGraphData (encProd (encList encBits)
  (encProd (encList encNat) encBits))

def forest (p : Point × List Bool) := Runtime.Forest.check (p.1.1,p.2)

def packValue (p : PackQuery) : ℤ :=
  ↑(((p.2.1.map fun I =>
    readRank forest ((p.1,[]),I.zipWith (· || ·) p.2.2.2)).sum) + weighted false p.2.2)

theorem forest_time : ComputableInPolyTime forest encQuery encBool :=
  Runtime.Forest.check_time.comp ((fst encPoint encBits).fst'.prod (snd _ _))

theorem packValue_time : ComputableInPolyTime packValue encPack encIntBin := by
  have hp := id' (encIn := encPack)
  have hx := fst encPack encBits
  have hi := snd encPack encBits
  have hs := bitsZipWithInput (· || ·) hi hx.snd'.snd'.snd'
  have hz := hx.fst'.prod (const (encOut := encList encRat) [])
  unfold packValue
  apply intBin_natCast.comp
  refine binary_add' ?_ ((weighted_time false).comp hp.snd'.snd')
  apply binary_sum.comp
  apply mapWithInput hp.snd'.fst'
  exact (readRank_time forest_time).comp (hz.prod hs)

lemma mask_or (I S : Label m) :
    (maskOf I).zipWith (· || ·) (maskOf S) = maskOf (I ∪ S) := by
  apply List.ext_getElem (by simp)
  intros
  simp [maskOf]

lemma extract_eq {H : Graph (n+1) m} (hg : H.trees.Nonempty) (S : Label m) :
    greedy forest ((graph H,[]),maskOf S) = maskOf (PackingAlgorithm.extract H S) := by
  obtain ⟨T,hT⟩ := hg
  have hn : n ≤ m := (Frame.tree_card H hT).symm.le.trans (by simpa using card_le_univ T)
  exact greedy_eq (graph H,[]) (test := forest) (f := CostLP.acyclic H)
    (fun I => Runtime.Forest.check_eq H I (Nat.succ_le_succ hn)) S

theorem packing_oracle :
    RunsInPolyTime encPack encIntBin packValue ∧
    ∀ {n m b} (H : Graph (n+1) m), H.trees.Nonempty →
      ∀ (U : PackingAlgorithm.Family m b) (c : Fin m → ℕ) (S : Label m),
        packValue (graph H,List.ofFn (fun i => maskOf (U i)),List.ofFn c,maskOf S) =
          PackingAlgorithm.objective H U c S := by
  refine ⟨runs_iff.mpr packValue_time,?_⟩
  intro n m b H hg U c S
  simp only [packValue,List.map_ofFn,Function.comp_def,List.sum_ofFn,mask_or,readRank,
    extract_eq hg,pop_mask,weighted_outside,PackingAlgorithm.objective]

end Packing
end ThinTrees.Runtime.Rank

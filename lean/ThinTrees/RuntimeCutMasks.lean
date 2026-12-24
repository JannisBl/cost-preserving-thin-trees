module

public import ThinTrees.RuntimeCutQuery
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat.Sum

@[expose] public section

/-! # Exact tightness tests and colexicographic comparisons

We represent a shore by its bit mask, with the least vertex first. This
makes the binary value of the mask an order embedding for the colex order
used by the selection rule. All objective comparisons are exact.
-/

namespace ThinTrees.Runtime
open Turing.MultiTapeTM ComputableInPolyTime Marginal
open Finset

variable {n m : ℕ}

def maskOf (s : Finset (Fin n)) : List Bool := List.ofFn fun i => decide (i ∈ s)

def pop (s : List Bool) : ℕ :=
  ((List.range s.length).map fun i => if s.getD i false then 1 else 0).sum

def score (s : List Bool) : ℕ :=
  ((List.range s.length).map fun i => if s.getD i false then 2^i else 0).sum

def internal (g : List (ℕ × ℕ)) (s : List Bool) (i : ℕ) :=
  let e := g.getD i (0,0)
  s.getD e.1 false && s.getD e.2 false

def mass (x : Point) (s : List Bool) : ℚ :=
  ((List.range x.2.length).map fun i =>
    if internal x.1.2 s i then x.2.getD i 0 else 0).sum

def eligible (x : Point) (s : List Bool) : Bool :=
  decide (2 ≤ pop s) && decide (pop s < x.1.1) &&
    decide (mass x s = (pop s : ℚ) - 1)

theorem pop_time : ComputableInPolyTime pop encBits encNat := by
  have h := bitsGetDWithInput (fst encBits encUnary) (snd encBits encUnary) false
  unfold pop
  refine binary_sum.comp ?_
  apply listTabulate length_bits
  exact h.ite (const 1) (const 0)

theorem score_time : ComputableInPolyTime score encBits encNat := by
  have hi := snd encBits encUnary
  have h := bitsGetDWithInput (fst encBits encUnary) hi false
  unfold score
  refine binary_sum.comp ?_
  apply listTabulate length_bits
  exact h.ite (binary_two_pow.comp hi) (const 0)

theorem internal_time {α : Type} {ei : α ↪ List Bool} {g : α → List (ℕ × ℕ)}
    {s : α → List Bool} {i : α → ℕ}
    (hg : ComputableInPolyTime g ei (encList (encProd encNat encNat)))
    (hs : ComputableInPolyTime s ei encBits)
    (hi : ComputableInPolyTime i ei encUnary) :
    ComputableInPolyTime (fun x => internal (g x) (s x) (i x)) ei encBool := by
  have he := listGetDWithInput hg hi (0,0)
  exact bool_and' (listGetD_binary false hs he.fst') (listGetD_binary false hs he.snd')

theorem mass_time : ComputableInPolyTime (fun p : Point × List Bool => mass p.1 p.2)
    (encProd encPoint encBits) encRat := by
  have hx := fst encPoint encBits
  have hp := fst (encProd encPoint encBits) encUnary
  have hi := snd (encProd encPoint encBits) encUnary
  have hw := listGetDWithInput (hx.snd'.comp hp) hi 0
  have hh := internal_time (hx.fst'.snd'.comp hp) ((snd encPoint encBits).comp hp) hi
  unfold mass
  refine rat_sum.comp ?_
  apply listTabulate hx.snd'.length_list'
  exact hh.ite hw (const 0)

theorem eligible_time : ComputableInPolyTime (fun p : Point × List Bool => eligible p.1 p.2)
    (encProd encPoint encBits) encBool := by
  have hn := (fst encPoint encBits).fst'.fst'
  have ha := pop_time.comp (snd encPoint encBits)
  exact bool_and' (bool_and' (binary_le' (const 2) ha) (binary_lt' ha hn))
    (rat_eq' mass_time (rat_sub' (rat_natCast.comp ha) (const 1)))

@[simp] theorem mask_length (s : Finset (Fin n)) : (maskOf s).length = n := by
  simp [maskOf]

@[simp] theorem mask_lookup (s : Finset (Fin n)) (i : Fin n) :
    (maskOf s).getD i.val false = decide (i ∈ s) := lookup _ _ _

@[simp] theorem pop_mask (s : Finset (Fin n)) : pop (maskOf s) = s.card := by
  simp only [pop,mask_length,tabulate_eq,List.sum_ofFn,mask_lookup,decide_eq_true_eq,
    sum_boole,filter_mem_eq_inter,univ_inter,Nat.cast_id]

theorem score_mask (s : Finset (Fin n)) : score (maskOf s) = ∑ i ∈ s.image Fin.val, 2^i := by
  rw [sum_image Fin.val_injective.injOn]
  simp only [score,mask_length,tabulate_eq,List.sum_ofFn,mask_lookup,decide_eq_true_eq,
    ← sum_filter,filter_mem_eq_inter,univ_inter]

theorem score_le (s t : Finset (Fin n)) :
    score (maskOf s) ≤ score (maskOf t) ↔ toColex s ≤ toColex t := by
  rw [score_mask,score_mask,geomSum_le_geomSum_iff_toColex_le_toColex le_rfl,
    Colex.toColex_image_le_toColex_image Fin.val_strictMono]

theorem internal_mask (G : Graph n m) (s : Finset (Fin n)) (e : Fin m) :
    internal (graph G).2 (maskOf s) e.val = true ↔ e ∈ G.inside s := by
  simp only [internal,graph,lookup,mask_lookup,Bool.and_eq_true,decide_eq_true_eq,Graph.mem_inside]

theorem mass_mask (G : Graph n m) (x : QVector m) (s : Finset (Fin n)) :
    mass (point G x) (maskOf s) = ∑ e ∈ G.inside s, x e := by
  simp only [mass,point,List.length_ofFn,tabulate_eq,List.sum_ofFn,lookup,internal_mask,
    ← sum_filter,filter_mem_eq_inter,univ_inter]

theorem eligible_mask (G : Graph n m) (x : QVector m) (s : Finset (Fin n)) :
    eligible (point G x) (maskOf s) = true ↔
      2 ≤ s.card ∧ s.card < n ∧ ∑ e ∈ G.inside s, x e = (s.card : ℚ) - 1 := by
  simp only [eligible,Bool.and_eq_true,decide_eq_true_eq,pop_mask,mass_mask,and_assoc]
  rfl

end ThinTrees.Runtime

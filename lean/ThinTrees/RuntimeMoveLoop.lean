module

public import ThinTrees.RuntimeMoveScore

@[expose] public section

/-! # Adaptive choice of signs

The only mutable data are the free and positive masks. Each decision
uses a fresh pair search and evaluates both child scores. An unsuccessful
search is a fixed point. The two masks keep their original lengths even
on inputs outside the promise. -/

namespace ThinTrees.Runtime.Decision
open Marginal MoveSearch CostLP.IntegerCut.EK
open Turing.MultiTapeTM ComputableInPolyTime

abbrev Context := Scores × Rank.Fit
abbrev encContext := encProd encScores Rank.encFit
abbrev Job := Context × Masks
abbrev encJob := encProd encContext encMasks

variable (U : UniformProgram) (P : DenseLP.Machine)

def select (x : Job) (t : Rank.Choice) : Masks :=
  let w := Runtime.Forest.erase (Runtime.Forest.erase x.2.1 t.1) t.2
  let l := Rank.fixed (x.1.2,x.2) t false
  let r := Rank.fixed (x.1.2,x.2) t true
  (w, if score P x.1.1 (w,r) ≤ score P x.1.1 (w,l) then l else r)

def step (a : Context) (s : Masks) : Masks :=
  (Rank.find U (a.2,s)).elim s (select P (a,s))

def start (a : Context) : Masks :=
  (a.1.1.2,List.replicate a.1.1.2.length false)

def run (a : Context) :=
  ((step U P a)^[(Augmentation.edges a.1.1.2).length] (start a)).2

theorem select_time :
    ComputableInPolyTime (fun p : Job × Rank.Choice => select P p.1 p.2)
      (encProd encJob Rank.encChoice) encMasks := by
  have hx := fst encJob Rank.encChoice
  have ht := snd encJob Rank.encChoice
  have hw := Runtime.Forest.erase_time (Runtime.Forest.erase_time hx.snd'.fst' ht.fst') ht.snd'
  have hf := (hx.fst'.snd'.prod hx.snd').prod ht
  have hl := (Rank.fixed_time false).comp hf
  have hr := (Rank.fixed_time true).comp hf
  have h := score_time P
  have hs := rat_le' (h.comp (hx.fst'.fst'.prod (hw.prod hr)))
    (h.comp (hx.fst'.fst'.prod (hw.prod hl)))
  exact hw.prod (ite_decide hs hl hr)

theorem step_time : ComputableInPolyTime (fun p : Job => step U P p.1 p.2) encJob encMasks := by
  have ha := fst encContext encMasks
  have hs := snd encContext encMasks
  exact optionElimWithInput (body := select P) ((Rank.find_time U).comp (ha.snd'.prod hs))
    hs (select_time P)

lemma step_size (a : Context) (s : Masks) :
    (encMasks (step U P a s)).length ≤ (encMasks s).length + 0 := by
  unfold step
  cases Rank.find U (a.2,s) with
  | none => simp
  | some t =>
    simp only [Option.elim_some,select,Rank.fixed,Bool.false_eq_true,↓reduceIte]
    split_ifs <;> simp [Runtime.Forest.erase,Augmentation.proposal]

theorem run_time : RunsInPolyTime encContext encBits (run U P) := by
  have ho := (fst encScores Rank.encFit).fst'.snd'
  have hn := (Augmentation.edges_time.comp ho).length_list'
  have hs := ho.prod ((bitsReplicate false).comp (length_bits.comp ho))
  exact runs_iff.mpr (iterateWith_of_bounded_growth (step := step U P) id' hn hs
    (step_time U P) (growth := fun _ => 0) (.const 0) (step_size U P)).snd'

variable {n m : ℕ} {G : Graph (n+1) m} {z : QVector m} {d : Scores} {est : Estimate m}

lemma select_eq (h : Good P d est) (k : ℕ) (a : Fin m → ℕ)
    (W R : Label m) (t : Trial m) :
    select P ((d,point G z,k,List.ofFn a),maskOf W,maskOf R) (Rank.choice t) =
      (maskOf (rest W t),maskOf (selected est W R t)) := by
  unfold Good at h
  by_cases he : t.1 = t.2 <;>
    simp only [select,Rank.fixed,Rank.choice,Fin.val_inj,he,Runtime.Forest.erase_eq,
      Augmentation.proposal_mask,rest,left,right,selected,Bool.false_eq_true,↓reduceIte,h]
  all_goals split <;> rfl

def context (G : Graph (n+1) m) (z : QVector m) (d : Scores) (k : ℕ)
    (a : Fin m → ℕ) : Context := (d,point G z,k,List.ofFn a)

theorem iterate_eq (hz : real z ∈ G.poly) (h : Good P d est) (k : ℕ)
    (a : Fin m → ℕ) (j : ℕ) (W R : Label m) :
    ((step U P (context G z d k a))^[j] (maskOf W,maskOf R)).2 =
      maskOf ((sign (SFM.minimize m (2*k*m).size) k a est j W R).run
        (fun I => TightSearch.independent U (point G z,maskOf I))) := by
  have ho : (fun I : Label m => TightSearch.independent U (point G z,maskOf I)) =
      ((TightSearch.oracle m).build (n+1) G z).1.test Finset.univ :=
    funext (TightSearch.independent_eq U G z (by omega) hz)
  rw [ho]
  induction j generalizing W R with
  | zero => rfl
  | succ j ih =>
    rw [sign]
    by_cases hw : W = ∅
    · subst W
      have hs : step U P (context G z d k a) (maskOf (∅ : Label m),maskOf R) = (maskOf (∅ : Label m),maskOf R) := by
        simp [step,Rank.find,Rank.pairs,Augmentation.edges_mask,List.product]
      rw [Function.iterate_fixed hs]
      simp [Plan.run]
    rw [ite_eq_right hw,Plan.run_bind]
    let test := (search (SFM.minimize m (2*k*m).size) k a W R).run
      (((TightSearch.oracle m).build (n+1) G z).1.test Finset.univ)
    have hfind : Rank.find U ((context G z d k a).2,maskOf W,maskOf R) =
        test.map Rank.choice := Rank.find_eq U (by omega) hz k a W R
    cases ht : test with
    | none =>
      have hs : step U P (context G z d k a) (maskOf W,maskOf R) = (maskOf W,maskOf R) := by
        rw [step,hfind,ht]; rfl
      rw [Function.iterate_fixed hs]
      unfold test at ht
      rw [ht]
      rfl
    | some t =>
      rw [Function.iterate_succ_apply,step,hfind,ht,Option.map_some,Option.elim_some]
      unfold test at ht
      rw [ht]
      unfold context
      rw [select_eq P h k a W R t (G := G) (z := z)]
      exact ih _ _

theorem run_eq (hz : real z ∈ G.poly) (h : Good P d est) (k : ℕ)
    (a : Fin m → ℕ) (O : Label m) (hd : d.1.2 = maskOf O) :
    run U P (context G z d k a) =
      maskOf ((sign ((PrizeAlgorithm.libraryOracles m).searcher k) k a est O.card O ∅).run
        (fun I => TightSearch.independent U (point G z,maskOf I))) := by
  have hm : (context G z d k a).1.1.2 = maskOf O := hd
  rw [run,start,hm,Augmentation.edges_mask,List.length_map,Finset.length_sort,mask_length,
      ← show maskOf (∅ : Label m) = List.replicate m false by simp [maskOf]]
  exact iterate_eq U P hz h k a _ _ _

end ThinTrees.Runtime.Decision

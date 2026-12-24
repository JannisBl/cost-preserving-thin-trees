module

public import ThinTrees.ExecOracleMoves

@[expose] public section

/-! # The adaptive sign decisions for a general independence oracle -/

namespace ThinTrees.ExecOracle
open ThinTrees.Runtime Runtime.Decision Marginal MoveSearch
open Turing.MultiTapeTM ComputableInPolyTime

variable (P : DenseLP.Machine)

def step (o : Test) (a : Context) (s : Masks) : Masks :=
  (find o (a.2,s)).elim s (select P (a,s))

def run (o : Test) (a : Context) :=
  ((step P o a)^[(Augmentation.edges a.1.1.2).length] (start a)).2

theorem step_time : Relative (fun o (p : Job) => step P o p.1 p.2) encJob encMasks := by
  have ha := fst encContext encMasks
  have hs := snd encContext encMasks
  have hf := find_time.pre (ha.snd'.prod hs)
  have h := (Relative.pure (id' (encIn := encJob))).prod hf
  have hp := fst encJob (encSilentOption Rank.encChoice)
  have ht := fst (encProd encJob (encSilentOption Rank.encChoice)) Rank.encChoice
  exact h.post (optionElimWithInput (body := fun p : Job × Option Rank.Choice => select P p.1) (snd _ _)
    hp.snd' ((select_time P).comp (ht.fst'.prod (snd _ _))))

lemma step_size (o : Test) (a : Context) (s : Masks) :
    (encMasks (step P o a s)).length ≤ (encMasks s).length := by
  unfold step
  cases find o (a.2,s) with
  | none => simp
  | some t =>
    simp only [Option.elim_some,select,Rank.fixed,Bool.false_eq_true,↓reduceIte]
    split_ifs <;> simp [Runtime.Forest.erase,Augmentation.proposal]

theorem run_time : Relative (run P) encContext encBits := by
  have ho := (fst encScores Rank.encFit).fst'.snd'
  have hn := (Augmentation.edges_time.comp ho).length_list'
  have hs := ho.prod ((bitsReplicate false).comp (length_bits.comp ho))
  exact (Relative.nonincreasing (step := step P) hn hs (step_time P) (step_size P)).snd'

variable {m : ℕ} {d : Scores} {est : Estimate m} {o : Test} {f : Label m → Bool}

lemma select_eq (pt : Point) (h : Good P d est) (k : ℕ) (a : Fin m → ℕ)
    (W R : Label m) (t : Trial m) :
    select P ((d,pt,k,List.ofFn a),maskOf W,maskOf R) (Rank.choice t) =
      (maskOf (rest W t),maskOf (selected est W R t)) := by
  unfold Good at h
  by_cases he : t.1 = t.2 <;>
    simp only [select,Rank.fixed,Rank.choice,Fin.val_inj,he,Runtime.Forest.erase_eq,
      Augmentation.proposal_mask,rest,left,right,selected,Bool.false_eq_true,↓reduceIte,h]
  all_goals split <;> rfl

def context (pt : Point) (d : Scores) (k : ℕ) (a : Fin m → ℕ) : Context := (d,pt,k,List.ofFn a)

theorem iterate_eq (pt : Point) (ho : ∀ I, o (maskOf I) = f I)
    (h : Good P d est) (k : ℕ) (a : Fin m → ℕ) (j : ℕ) (W R : Label m) :
    ((step P o (context pt d k a))^[j] (maskOf W,maskOf R)).2 =
      maskOf ((sign (SFM.minimize m (2*k*m).size) k a est j W R).run f) := by
  induction j generalizing W R with
  | zero => rfl
  | succ j ih =>
    rw [sign]
    by_cases hw : W = ∅
    · subst W
      have hs : step P o (context pt d k a) (maskOf (∅ : Label m),maskOf R) =
          (maskOf (∅ : Label m),maskOf R) := by
        simp [step,find,Rank.pairs,Augmentation.edges_mask,List.product]
      rw [Function.iterate_fixed hs]
      simp [Plan.run]
    rw [ite_eq_right hw,Plan.run_bind]
    let test := (search (SFM.minimize m (2*k*m).size) k a W R).run f
    have hfind : find o ((context pt d k a).2,maskOf W,maskOf R) =
        test.map Rank.choice := find_eq ho pt k a W R
    cases ht : test with
    | none =>
      have hs : step P o (context pt d k a) (maskOf W,maskOf R) = (maskOf W,maskOf R) := by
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
      rw [select_eq P pt h k a W R t]
      exact ih _ _

theorem run_eq (pt : Point) (ho : ∀ I, o (maskOf I) = f I)
    (h : Good P d est) (k : ℕ) (a : Fin m → ℕ) (O : Label m) (hd : d.1.2 = maskOf O) :
    run P o (context pt d k a) =
      maskOf ((sign ((PrizeAlgorithm.libraryOracles m).searcher k) k a est O.card O ∅).run f) := by
  have hm : (context pt d k a).1.1.2 = maskOf O := hd
  rw [run,start,hm,Augmentation.edges_mask,List.length_map,Finset.length_sort,mask_length,
      ← show maskOf (∅ : Label m) = List.replicate m false by simp [maskOf]]
  exact iterate_eq P pt ho h k a _ _ _

end ThinTrees.ExecOracle

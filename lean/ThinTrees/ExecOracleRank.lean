module

public import ThinTrees.ExecOracleSFM
public import ThinTrees.ExecOracleGreedy

@[expose] public section

/-! # Greedy rank and integer feasibility for arbitrary matroids -/

namespace ThinTrees.ExecOracle
open ThinTrees.Runtime Runtime.Rank Turing.MultiTapeTM ComputableInPolyTime
open Marginal MoveSearch

def independence (o : Test) (p : Point × Word) := o p.2

def move (o : Test) (p : Move) : ℤ :=
  ↑(p.2.1 * readRank (independence o) (p.1,p.2.2.2)) - (weighted true p.2.2 : ℤ)

def feasible (o : Test) (x : Fit) :=
  decide (0 ≤ minValue x.2.2.length (x.2.1*x.2.2.length)
    (fun s => move o (x.1,x.2.1,x.2.2,s)))

theorem augment_time : Relative (fun o => augment (independence o)) encAugment encBits := by
  have hs := snd encPoint (encProd encBits encBits)
  have hp := fst (encProd encAugment encBits) encUnary
  have hb := accept_time.pre ((hp.fst'.fst'.prod hp.snd').prod (snd _ _))
  refine Relative.foldWith (step := fun o x => Augmentation.accept (independence o) x.1)
    (Augmentation.edges_time.comp hs.fst') hs.snd' hb hs.snd'.polyBounded_length ?_
  intro o x i _
  have h (l : List ℕ) (z : Word) :
      (l.foldl (Augmentation.accept (independence o) x.1) z).length = z.length := by
    induction l generalizing z with
    | nil => rfl
    | cons a l ih => rw [List.foldl_cons,ih,Augmentation.accept_length]
  exact (h _ _).le

theorem rank_time : Relative (fun o => readRank (independence o)) encQuery encNat := by
  have hs := snd encPoint encBits
  exact (augment_time.pre ((fst _ _).prod
    (hs.prod ((bitsReplicate false).comp (length_bits.comp hs))))).post pop_time

theorem move_time : Relative move encMove encIntBin := by
  have hp := id' (encIn := encMove)
  have hr := rank_time.pre (hp.fst'.prod hp.snd'.snd'.snd')
  have hv := (Relative.pure hp).prod hr
  have hx := fst encMove encNat
  exact hv.post (intBin_sub' (intBin_natCast.comp (binary_mul' hx.snd'.fst' (snd _ _)))
    (intBin_natCast.comp ((weighted_time true).comp hx.snd'.snd')))

theorem feasible_time : Relative feasible encFit encBool := by
  have hp := id' (encIn := encFit)
  have hm := hp.snd'.snd'.length_list'
  have h := fst encFit encBits
  have hf := move_time.pre
    (h.fst'.prod (h.snd'.fst'.prod (h.snd'.snd'.prod (snd encFit encBits))))
  have hv := minValue_time (X := Fit) (ex := encFit)
    (f := fun o x s => move o (x.1,x.2.1,x.2.2,s))
    hm (binary_mul' hp.snd'.fst' (unary_to_binary.comp hm)) hf
  exact hv.post (intBin_le' (const 0) id')

variable {m : ℕ} {o : Test} {f : Label m → Bool} (h : ∀ I, o (maskOf I) = f I)

include h in
theorem move_eq (pt : Point) (k : ℕ) (v : Fin m → ℕ) (S : Label m) :
    move o (pt,k,List.ofFn v,maskOf S) = MoveSearch.value f k v S := by
  have hh : ∀ I, independence o (pt,maskOf I) = f I := h
  simp only [move,weighted_inside,readRank_eq _ hh,MoveSearch.value,MoveSearch.objective,
    MoveSearch.Plan.run_bind,MoveSearch.Plan.run,Nat.cast_mul,Nat.cast_sum]

include h in
theorem feasible_eq (pt : Point) (k : ℕ) (v : Fin m → ℕ) :
    feasible o (pt,k,List.ofFn v) =
      (MoveSearch.feasible (SFM.minimize m (k*m).size) k v).run f := by
  have hh := minValue_eq (k*m) (f := fun s => move o (pt,k,List.ofFn v,s))
    (move_eq h pt k v)
  simp only [feasible,List.length_ofFn,hh,MoveSearch.feasible,nonnegative,
    Plan.run_translate,Plan.run_bind,Plan.run,value]
  rfl

end ThinTrees.ExecOracle

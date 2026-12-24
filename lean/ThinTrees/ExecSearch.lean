module

public import ThinTrees.ExecSearchScan

@[expose] public section

/-! # A relative polynomial-time prize algorithm

The face procedure is called on x. The prize algorithm then works
with d, which need only be dominated by x. Any Boolean oracle on
words may be supplied. On masks of the expected length the oracle
must test independence in the specified matroid. -/

namespace ThinTrees.Runtime.ExecSearch
open Turing.MultiTapeTM ComputableInPolyTime DenseLP.Binary
open Marginal PrizeAlgorithm ExecOracle RuntimeMarginal

def run (f : Reduction.Face) (inc : Increment) (o : Test) (u : Instance) :=
  solve inc o (u.1,f (u.1.1.1.1,u.2))

variable {f : Reduction.Face} {inc : Increment}

theorem run_time (hf : RunsInPolyTime encPoint encBits f) (hi : Relative inc encRequest encBits) :
    Relative (run f inc) encInstance encBits := by
  have h := fst encJob encVec
  have ht := (runs_iff.mp hf).comp (h.fst'.fst'.fst'.prod (snd _ _))
  exact (solve_time hi).pre (h.prod ht)

def width (u : Instance) := u.1.1.2.length

theorem width_time : ComputableInPolyTime width encInstance encUnary :=
  (fst encJob encVec).fst'.snd'.length_list'

variable {Cf : ℝ} {Λ n m : ℕ} {D : Reduction.Components Cf Λ}

theorem width_input (G : Graph n m) (x d p : QVector m) (η : ℚ) :
    width (input G x d p η) = m := List.length_ofFn

/-- Exact input size, including the unary allowance for reciprocal accuracy. -/
theorem input_length (G : Graph n m) (x d p : QVector m) (η : ℚ) :
    (encInstance (input G x d p η)).length =
      16 * (encGraphData (graph G)).length + 8 * (encVec (List.ofFn d)).length +
      4 * (encVec (List.ofFn p)).length + (encVec (List.ofFn x)).length +
      4 * (encRat η).length + 2 * ⌈η⁻¹⌉₊ + 17 := by
  simp only [input,encInstance,encJob,encSignedInput,point,encPoint,encVec,
    length_encProd,encUnary_apply,List.length_replicate]
  omega

theorem agreement (hf : Reduction.FaceAgreement D f) (hi : Implements D.half inc)
    (G : Graph (n+1) m) (x d p : QVector m) (η : ℚ) (o : Test)
    (hx : real x ∈ G.poly) (he : 0 < η) :
    run f inc o (input G x d p η) =
      maskOf (((D.half m).solve (D.tree n m G) x d p η).run (fun I => o (maskOf I))) := by
  have ht : f (point G x) = maskOf ((D.tree n m G).run x) := (hf G x hx).trans
    (Reduction.unpack_eq (fun n m G z _ => (D.tree n m G).run z) G x x)
  have hw := (walk_spec G (by omega) ((D.tree n m G).spec _ hx).1.1.1).1
  change solve inc o (((point G d,List.ofFn p),η,⌈η⁻¹⌉₊),f (point G x)) = _
  rw [ht]
  exact solve_eq hi hw he (Nat.le_ceil _) d p o

theorem run_spec (hf : Reduction.FaceAgreement D f) (hi : Implements D.half inc)
    (hcf : 0 < Cf) (hΛ : 1 ≤ Λ) {G : Graph (n+1) m} {x d p : QVector m} {η : ℚ}
    {B : Set (Label m)} {o : Test} (hx : real x ∈ G.poly)
    (ht : MoveSearch.Correct B (fun I => o (maskOf I))) (hb : B.Nonempty) (hex : HasExchange B)
    (hd : ∀ i, 0 ≤ real d i) (hdx : ∀ i, real d i ≤ real x i) (hind : real d ∈ independencePoly B)
    (hp : ∀ i, 0 ≤ real p i) (he : 0 < η) (hu : η < 1) :
    ∃ I ∈ independentSets B, run f inc o (input G x d p η) = maskOf I ∧
      (1-(η:ℝ))*cost (real p) (real d) ≤ cost (real p) (incidence I) ∧
      G.Thin (constant Cf Λ / (η:ℝ)^20) (real x) I := by
  obtain ⟨_,hI,hp',hc⟩ := (D.half m).solve_spec (D.tree n m G) (by omega) hcf hΛ hx ht hb hex
    hd hdx hind hp (η := η) (by exact_mod_cast he) (by exact_mod_cast hu)
  exact ⟨_,hI,agreement hf hi G x d p η o hx he,hp',hc⟩

end ThinTrees.Runtime.ExecSearch

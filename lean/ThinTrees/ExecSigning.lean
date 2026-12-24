module

public import ThinTrees.ExecSigningTime
public import ThinTrees.ExecSigningSigner
public import ThinTrees.ExecOuterData

@[expose] public section

/-! # A deterministic round from the completed auxiliary form

Generate the entire radical table, apply one simultaneous signing, and
transfer the resulting positive mask back to the local graphs. The output
is a subpacking on every valid candidate. On large instances the size and
load estimates follow from the simultaneous repacking theorem. -/

namespace ThinTrees.ExecSigning
open ThinTrees.Runtime Marginal Discrepancy FaceAlgorithm
open CostLP.IntegerCut.EK
open Turing.MultiTapeTM ComputableInPolyTime

variable (P : DenseLP.Machine) (U : UniformProgram) (S : PolySigning)

def rotate (x : Input) : Face.Trees := Repacking.signed U S (generate P x)

theorem rotate_time : ComputableInPolyTime (rotate P U S) encInput Face.encTrees :=
  (Repacking.signed_time U S).comp (generate_time P)

theorem machine : RunsInPolyTime encInput Face.encTrees (rotate P U S) :=
  runs_iff.mpr (rotate_time P U S)

variable {n m t : ℕ} {G : Graph (n+1) m} {z : QVector m} {T : Pack G (real z) t}
  {width : ℕ → ℕ}

noncomputable def tools (hz : real z ∈ G.poly) (M : MatrixSigning) :
    Tools G (real z) (fun i => Repacking.queries i i) where
  sign := M.signer
  minimize r d hd := by
    have h := Rank.exact_minimizer d ((r+1)*d)
    have hm : d ≤ (n+m+r)*(n+m+r) := hd.trans (Nat.mul_le_mul (by omega) (by omega))
    have hl : MoveSearch.SFM.queries (d+((r+1)*d).size+1) ≤ Repacking.queries (n+m+r) (n+m+r) :=
      MoveSearch.SFM.queries_poly.mono (Nat.succ_le_succ (Nat.add_le_add hm
        (Nat.size_le_size (Nat.mul_le_mul (by omega) hm))))
    exact ⟨_,⟨h.correct,fun f hs hv => (h.calls f hs hv).trans hl⟩,none⟩
  test := ((TightSearch.oracle m).build (n+1) G z).1.test Finset.univ
  ok := (CostLP.built (TightSearch.oracle m) (Nat.succ_pos _) hz le_rfl).formulation.independence
    (Nat.succ_pos _) hz

theorem candidate_eq (hz : real z ∈ G.poly) (C : Candidate T width) :
    rotate P U S (ExecSites.signed C.Q C.L,Face.trees T) =
      Face.trees (C.result (tools hz (signer S C.Q))).pack := by
  let O := tools hz (signer S C.Q)
  unfold rotate
  rw [generate_eq P C.control C.ht C.hb]
  exact signed_eq S C.control C.ht C.hb U (C.solvers O) (fun _ => rfl) hz

theorem candidate (hz : real z ∈ G.poly) (C : Candidate T width) :
    ∃ V : Pack.Subpacking T,
      rotate P U S (ExecSites.signed C.Q C.L,Face.trees T) = Face.trees V.pack ∧
      ∀ K : ℝ, 0 ≤ K → (t:ℝ) - K*(t:ℝ)^(7/8:ℝ) ≤ C.b →
        (2300+K)*rate t ≤ 1/4 → Runtime.Outer.Progress (2300+K) V := by
  let O := tools hz (signer S C.Q)
  refine ⟨C.result O,candidate_eq P U S hz C,?_⟩
  intro K hK hl hs
  obtain ⟨hr,hu,hb,_,_,A,ha,hload⟩ := Bundle.repack_spec C.control C.ht C.hb
    (O.sign _ _) (C.solvers O) O.ok hK C.hbt hl hs
  refine ⟨(2300+K)*rate t,hr,hu,mul_nonneg (by linarith) (rate_nonneg t),hs,le_rfl,hb,?_⟩
  change ∀ s, (C.trees O).load s ≤ _
  rw [C.trees_eq O ha]
  exact hload

end ThinTrees.ExecSigning

module

public import ThinTrees.ExecTerminalOracle

@[expose] public section

/-! # The uniform ellipsoid run for supplied row and pivot orders -/

noncomputable section
namespace ThinTrees.ExecTerminal
open RuntimeTerminal RuntimeEllipsoid Midpoint Midpoint.SDP Midpoint.SDP.Ellipsoid
open Matrix Optimization.Symmetric

variable (M : DenseLP.Machine)
variable {V E G D : Type} [DecidableEq V] [dE : DecidableEq E] [Fintype V] [Fintype E]
  (e : Fin (Fintype.card (K V E)) ≃ K V E) (u : V ≃ Fin (Fintype.card V))
  (P : Midpoint.Program V E G D) (σ : E → ℝ) (g : V)
  (r : List (Scalar V E)) (p : List V)

def chart : ProgramData :=
  (r.map (fun i => coefficients e (RuntimeTerminal.scalar σ i)),block e u P σ g,
    p.map (fun i => (u i).val))

def input (c δ : ℚ) : Input :=
  (chart e u P σ g r p,vector e (prices P σ),vector e (start σ),List.ofFn (RuntimeTerminal.active σ ∘ e),c,δ)

lemma negative_eq (x : K V E → ℚ) :
    (negative (chart e u P σ g r p) (vector e x)).head? =
    (bad σ r x).map (fun i => coefficients e (RuntimeTerminal.scalar σ i)) := by
  simp only [negative,chart,List.head?_filter,List.find?_map,Function.comp_def,scalar_eq,bad]

variable {c ε : ℚ} (hc : (c:ℝ) = P.C) (he : (ε:ℝ) = P.ε)
include hc he

lemma psd_eq (x : K V E → ℚ) :
    psd M (chart e u P σ g r p) (vector e x) =
    report e ((eliminate p (matrixQ P σ g x)).map fun v =>
      Program.Chart.outward (witnessQ P σ g v)) := by
  have hs : (realMatrix (matrixQ P σ g x)).IsHermitian := by
    rw [matrix_cast P σ g c ε hc he]
    exact ground_symmetric _ _
  have hsym : (matrixQ P σ g x).IsHermitian := by
    ext i j
    simpa [realMatrix] using hs.apply i j
  have hr := RuntimePSD.run_eq M (p.map u) (hsym.submatrix u.symm)
  rw [RuntimePSD.permute u,List.map_map] at hr
  simp only [psd,chart,block_eq e u P σ g hc he]
  change RuntimePSD.run M (matrix u.symm (matrixQ P σ g x),p.map fun i => (u i).val) = _ at hr
  rw [hr]
  cases eliminate p (matrixQ P σ g x) with
  | none => rfl
  | some v =>
    have hv := RuntimeEntropy.outward_eq e
      (witness_eq e u P σ g hc he v)
    rw [vector_length]
    exact Prod.ext rfl hv

theorem separate_eq (x : K V E → ℚ) :
    separate M (chart e u P σ g r p) (vector e x) = report e (oracle P σ g r p x) := by
  cases Subsingleton.elim dE (Classical.typeDecidableEq E)
  let := Classical.typeDecidableEq E
  have hn := negative_eq e u P σ g r p x
  rw [separate,oracle]
  cases h : bad σ r x with
  | none =>
    rw [h,Option.map_none] at hn
    rw [List.head?_eq_none_iff.mp hn]
    exact psd_eq M e u P σ g r p hc he x
  | some i =>
    rw [h,Option.map_some] at hn
    cases hl : negative (chart e u P σ g r p) (vector e x) with
    | nil => rw [hl] at hn; contradiction
    | cons a l =>
      rw [hl,List.head?_cons,Option.some.injEq] at hn
      rw [hn]
      rfl

theorem optimize_eq (b : ℕ) :
    RuntimeTerminal.solve M (chart e u P σ g r p,b,vector e (prices P σ),vector e (start σ)) =
      vector e (minimize (oracle P σ g r p) (prices P σ) b (start σ)) := by
  simp only [RuntimeTerminal.solve,vector_length]
  exact optimize_spec e (separate_eq M e u P σ g r p hc he) b _ _

theorem compute_eq (hlen : p.length = Fintype.card V) (δ : ℚ) :
    compute M (input e u P σ g r p c δ) =
      result e (solution P σ (oracle P σ g r p) (exponent V E c δ)) := by
  have h : bound (input e u P σ g r p c δ) = exponent V E c δ := by
    simp [bound,input,chart,vector_length,exponent,width,Threshold.width,hlen]
  rw [compute,h]
  simp only [input,optimize_eq M e u P σ g r p hc he,decode_eq]
  rfl

end ThinTrees.ExecTerminal

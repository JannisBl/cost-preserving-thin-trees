module

public import ThinTrees.FrameTree

@[expose] public section

/-!
# Dimension bound for partition-internal edges in Lemma 2.2

The space of vectors summing to zero on each part has dimension p−k.
Coordinate deletion, column scalings and the final change of coordinates
cannot increase this dimension.
-/

noncomputable section
namespace ThinTrees.Frame
open Matrix Finset

variable {n m k : ℕ}

private def project : (Fin (n+1) → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun v i := v i.succ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma project_single (v : Fin (n+1)) :
    project (Pi.single v 1) = unitAt ℝ v := by
  funext i
  change (Pi.single v 1 : Fin (n+1) → ℝ) i.succ = unitAt ℝ v i
  cases v using Fin.cases <;> simp [unitAt, Pi.single_apply]

def InternalRank (G : Graph (n + 1) m) (u : Fin m → Fin n → ℝ) : Prop :=
  ∀ (k : ℕ) (part : Fin (n + 1) → Fin k), Function.Surjective part →
    Module.finrank ℝ (Submodule.span ℝ (u '' {e | part (G.src e) = part (G.dst e)})) ≤ n + 1 - k

lemma partition_rank (G : Graph (n + 1) m) (W : Matrix (Fin n) (Fin n) ℝ) (d : EdgeVec m) :
    InternalRank G (fun e ↦ d e • W *ᵥ edge G ℝ e) := by
  intro k part hpart
  let P : Matrix (Fin k) (Fin (n+1)) ℝ := of fun i j ↦ if i = part j then 1 else 0
  have hu (v : Fin (n+1)) : P *ᵥ Pi.single v 1 = Pi.single (part v) 1 := by
    funext i
    change P i ⬝ᵥ Pi.single v (1 : ℝ) = (Pi.single (part v) 1 : Fin k → ℝ) i
    rw [dotProduct_single]
    simp [P, Pi.single_apply]
  have hr : LinearMap.range P.mulVecLin = ⊤ := by
    choose rep hrep using hpart
    rw [LinearMap.range_eq_top]
    intro x
    refine ⟨∑ i, x i • Pi.single (rep i) 1, ?_⟩
    rw [map_sum]
    simp_rw [map_smul, mulVecLin_apply, hu, hrep]
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  let L := W.mulVecLin.comp project
  have hdim : Module.finrank ℝ P.mulVecLin.ker = n + 1 - k := by
    have he := P.mulVecLin.finrank_range_add_finrank_ker
    rw [hr] at he
    simp at he
    omega
  rw [← hdim]
  refine le_trans ?_ (Submodule.finrank_map_le L P.mulVecLin.ker)
  apply Submodule.finrank_mono
  rw [Submodule.span_le]
  rintro _ ⟨e, (he : part (G.src e) = part (G.dst e)), rfl⟩
  let v : Fin (n+1) → ℝ := Pi.single (G.src e) 1 - Pi.single (G.dst e) 1
  have hv : v ∈ P.mulVecLin.ker := by
    rw [LinearMap.mem_ker, mulVecLin_apply]
    simp only [v, mulVec_sub, hu, he, sub_self]
  refine ⟨d e • v, Submodule.smul_mem _ _ hv, ?_⟩
  rw [map_smul, LinearMap.comp_apply, show project v = edge G ℝ e by
    unfold v edge; rw [map_sub, project_single, project_single], mulVecLin_apply]

end ThinTrees.Frame

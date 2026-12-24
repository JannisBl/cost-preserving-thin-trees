module

public import ThinTrees.Density
public import ThinTrees.FaceRoutine

@[expose] public section

/-! # The passage to real points at the end of Section 2.2

Approximate x inside its own face. The face at each approximating point
is then contained in the original face. A constant subsequence of the
finite set of output trees retains all the cut bounds simultaneously.
-/

noncomputable section
namespace ThinTrees
open Filter Topology Marginal PrizeAlgorithm

variable {n m : ℕ} {C : ℝ} {G : Graph n m} {x : EdgeVec m}

/-- The same subsequence works for every cut. -/
theorem Graph.Thin.limit {T : Label m} {z : ℕ → EdgeVec m}
    (hz : Tendsto z atTop (𝓝 x)) (h : ∀ j, G.Thin C (z j) T) : G.Thin C x T := by
  intro s hs
  have hc : Continuous (fun y : EdgeVec m => C * ∑ i ∈ G.cut s, y i) := by fun_prop
  exact ge_of_tendsto (hc.continuousAt.tendsto.comp hz) (Eventually.of_forall fun j => h j s hs)

theorem face_limit (A : FaceRoutine G C) (hx : x ∈ G.poly) :
    ∃ T ∈ G.faceBases x, G.Thin C x T := by
  obtain ⟨P⟩ := Density.exists_projection
  have hm : ∀ᶠ j in atTop, P.approx x j ∈ G.face x := by
    have hf := G.mem_face hx
    rw [G.face_hull] at hf
    simp_rw [G.face_hull]
    exact P.mem_hull hf
  obtain ⟨k,hk⟩ := eventually_atTop.1 hm
  let q := fun j i => P.f (k+j) (x i)
  have hq (j : ℕ) : real (q j) ∈ G.face x := hk _ (Nat.le_add_right _ _)
  obtain ⟨T,φ,hφ,hT⟩ := Density.constant_subseq (fun j => A.run (q j))
  have hout (j) : T ∈ G.faceBases x ∧ G.Thin C (real (q (φ j))) T := by
    have h := A.spec _ (hq (φ j)).1
    rw [show A.run (q (φ j)) = T from hT j] at h
    exact ⟨⟨h.1.1,G.face_mono (hq (φ j)) h.1.2⟩,h.2⟩
  have hseq : Tendsto (fun j => k + φ j) atTop atTop :=
    tendsto_atTop_mono (fun j => Nat.le_add_left (φ j) k) hφ.tendsto_atTop
  exact ⟨T,(hout 0).1, Graph.Thin.limit ((P.tendsto x).comp hseq) (fun j => (hout j).2)⟩

theorem face_of_rational_routines
    (a : ∃ C : ℝ, 0 < C ∧ ∀ {n m : ℕ} (G : Graph n m), 0 < n → Nonempty (FaceRoutine G C)) :
    FacePreservingTree := by
  obtain ⟨C,hC,h⟩ := a
  refine ⟨C,hC,?_⟩
  intro n m hn G x hx
  obtain ⟨A⟩ := h G hn
  exact face_limit A hx

end ThinTrees

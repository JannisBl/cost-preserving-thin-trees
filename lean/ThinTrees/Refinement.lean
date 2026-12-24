module

public import ThinTrees.Faces
public import ThinTrees.Graphic

@[expose] public section
/-! The bases in any face still satisfy basis exchange. The proof uses
only the characterization by open chords and symmetric exchange. -/

noncomputable section
namespace ThinTrees

variable {n m : ℕ}

def Graph.faceBases (G : Graph n m) (z : EdgeVec m) : Set (Finset (Fin m)) :=
  {T | T ∈ G.trees ∧ incidence T ∈ G.face z}

/-- The base description of a finite matroid. Independence means
extendibility to one of the bases. -/
def independentSets (B : Set (Finset (Fin m))) : Set (Finset (Fin m)) :=
  {I | ∃ T ∈ B, I ⊆ T}

def independencePoly (B : Set (Finset (Fin m))) : Set (EdgeVec m) :=
  convexHull ℝ (incidence '' independentSets B)

theorem Graph.face_hull (G : Graph n m) (z : EdgeVec m) :
    G.face z = convexHull ℝ (incidence '' G.faceBases z) := by
  have hf : ClosedFace (convexHull ℝ (incidence '' G.trees)) (G.face z) :=
    G.face_spec z
  apply Set.Subset.antisymm
  · refine hf.hull.trans (convexHull_mono ?_)
    rintro _ ⟨⟨T, hT, rfl⟩, hF⟩
    exact ⟨T, ⟨hT, hF⟩, rfl⟩
  · refine convexHull_min ?_ hf.convex
    rintro _ ⟨T, hT, rfl⟩
    exact hT.2

theorem Graph.face_independent (G : Graph n m) {z : EdgeVec m} (hz : z ∈ G.poly) :
    z ∈ independencePoly (G.faceBases z) := by
  have h := G.mem_face hz
  rw [G.face_hull z] at h
  refine convexHull_mono ?_ h
  rintro _ ⟨T, hT, rfl⟩
  exact ⟨T, ⟨T, hT, fun _ he => he⟩, rfl⟩

private theorem swap_midpoint {A T : Finset (Fin m)} {e f : Fin m}
    (heA : e ∈ A) (heT : e ∉ T) (hfT : f ∈ T) (hfA : f ∉ A) :
    (1/2 : ℝ) • incidence (insert f (A.erase e)) +
      (1/2 : ℝ) • incidence (insert e (T.erase f)) =
    (1/2 : ℝ) • incidence A + (1/2 : ℝ) • incidence T := by
  have hef : e ≠ f := fun h => heT (h.symm ▸ hfT)
  funext i
  by_cases hie : i = e
  · subst i
    simp [incidence, heA, heT, hef]
  by_cases hif : i = f
  · subst i
    simp [incidence, hfA, hfT, hef.symm]
  simp [incidence, hie, hif]

theorem Graph.face_exchange (G : Graph n m) (z : EdgeVec m) :
    HasExchange (G.faceBases z) := by
  intro A hA T hT e heA heT
  obtain ⟨f, hfT, hfA, hA', hT'⟩ :=
    symmetric_exchange G.trees G.trees_exchange A T hA.1 hT.1 e heA heT
  refine ⟨f, hfT, hfA, hA', ?_⟩
  have hh : (0 : ℝ) < 1/2 := by norm_num
  have hs : (1/2 : ℝ) + 1/2 = 1 := by norm_num
  have hmid := (G.face_spec z).convex hA.2 hT.2 hh.le hh.le hs
  rw [← swap_midpoint heA heT hfT hfA] at hmid
  exact ((G.face_spec z).ends (G.tree_mem_poly hA') (G.tree_mem_poly hT')
    hh hh hs hmid).1

end ThinTrees

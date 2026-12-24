module

public import ThinTrees.SiteFamily

@[expose] public section

/-! # Initial family at a halving step -/

noncomputable section
namespace ThinTrees
open Finset

namespace Site.Bags

def singletons (n : ℕ) : Bags n (n+1) where
  bag v := {v}
  nonempty := singleton_nonempty
  disjoint := by intro i j h; simp [h]

theorem balance_singletons (n : ℕ) (f : Finset (Fin (n+1)) → ℝ) (hf : ∀ v, f {v} = 0) :
    (singletons n).balance f = - f univ := by simp [balance,full,singletons,hf]

end Site.Bags

theorem initial_sites {n m t : ℕ} {G : Graph (n+1) m} {x : EdgeVec m}
    (nw : TreePackingTheorem) (hn : 0 < n) (ht : 0 < t) (T : Pack G x t) :
    ∃ (k : ℕ) (P : Fin k → Site n m),
      (∀ i, (P i).Compatible G ∧ (P i).Sparse t ∧ (P i).Strength t) ∧
      (∑ i, (P i).rank) = n ∧
      (∀ f : Finset (Fin (n+1)) → ℝ, (∀ v, f {v} = 0) → ∑ i, (P i).balance f = - f univ) ∧
      (∀ w : EdgeVec m, (∀ i, 0 ≤ w i) → ∑ i, (P i).load w ≤ ∑ e, (T.usage e : ℝ) * w e) ∧
      ∀ U : ∀ i, Finset (Fin (P i).ne), (∀ i, U i ∈ (P i).H.trees) →
        ∃ V ∈ G.faceBases x, ∀ w : EdgeVec m, (∀ i, 0 ≤ w i) →
          (∑ e ∈ V, w e) ≤ ∑ i, (P i).expense (U i) w := by
  let B := Site.Bags.singletons n
  let w := fun _ : Fin t ↦ 1 / (t:ℝ)
  let u := fun i ↦ incidence (T i).val
  let z := ∑ i, w i • u i
  have hw : ∑ i, w i = 1 := by simp [w]; field_simp
  have hz : z ∈ G.face x := (G.face_spec x).convex.sum_mem
    (fun i _ ↦ by unfold w; positivity) hw (fun i _ ↦ (T i).property.2)
  have hz' (e) : (t:ℝ) * z e = T.usage e := by
    unfold z
    rw [Finset.sum_apply, mul_sum,Pack.usage, Nat.cast_sum]
    apply sum_congr rfl
    intro i _
    rw [Pi.smul_apply, smul_eq_mul, cast_mark]
    change (t:ℝ) * ((1 / (t:ℝ)) * incidence (T i).val e) = _
    field_simp
  have h : Site.Source t G B G z :=
    ⟨hz.1,fun e _ ↦ ⟨mem_singleton_self _,mem_singleton_self _⟩,fun e ↦ ⟨_,hz' e⟩⟩
  obtain ⟨A⟩ := h.families (rank_of_packing nw) (by omega)
  let := A.fin
  let f := (Fintype.equivFin A.Q).symm
  refine ⟨Fintype.card A.Q,A.P ∘ f,fun i ↦ A.valid (f i),?_,?_,?_,?_⟩
  · exact (f.sum_comp fun i ↦ (A.P i).rank).trans (by simpa using A.rank)
  · intro g hg
    exact (f.sum_comp fun i ↦ (A.P i).balance g).trans
      ((A.balance g).trans (Site.Bags.balance_singletons n g hg))
  · intro w hw
    refine (f.sum_comp fun i ↦ (A.P i).load w).le.trans ((A.load w hw).trans ?_)
    simp [hz']
  intro U hU
  let U' := Equiv.piCongrLeft (fun i ↦ Finset (Fin (A.P i).ne)) f U
  have he (j) : U' (f j) = U j := Equiv.piCongrLeft_apply_apply (fun i ↦ Finset (Fin (A.P i).ne)) f U j
  have hU' (i) : U' i ∈ (A.P i).H.trees := by
    obtain ⟨j,rfl⟩ := f.surjective i
    rw [he]
    exact hU j
  obtain ⟨V,hV,hex⟩ := A.glue U' hU'
  have hv := G.face_mono hz hV.in_face
  refine ⟨V,⟨Decomposition.incident_tree (rank_of_packing nw) (by omega) hv.1,hv⟩,fun w hw ↦ ?_⟩
  refine (hex w hw).trans ?_
  rw [← f.sum_comp fun i ↦ (A.P i).expense (U' i) w]
  exact le_of_eq (sum_congr rfl fun i _ ↦ by rw [he]; rfl)

end ThinTrees

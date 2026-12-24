module

public import ThinTrees.SigningTimePrune

@[expose] public section

/-! # Exact gluing after pruning

The projected labels of a choice of local trees contain a compatible
base. Their cardinality is at most the sum of the local ranks, so the
labels constitute exactly that base, with no repetitions. Summing over
the local packing gives the precise multiplicity of every original
edge in the restricted bundle. -/

noncomputable section
namespace ThinTrees.Runtime.ExecAuxiliary
open Finset PackingAlgorithm

variable {n m b t : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}

def multiplicity (Q : Bundle T b) (e : Fin m) : ℕ :=
  ∑ d : Q.Edge, mark {e} (Q.label d)

theorem multiplicity_le (Q : Bundle T b) (e : Fin m) : multiplicity Q e ≤ T.usage e := by
  have h := Q.subset (incidence {e}) (by intro i; simp [incidence]; split <;> simp)
  apply Nat.cast_le (α := ℝ) |>.mp
  simpa [multiplicity,incidence,mark] using h

variable (A : Refined T) (V : ∀ i, Family (A.pool.ne i) b)
  {s : Finset A.pool.Edge}
  (hv : ∀ i, Valid (A.pool.H i) (mark (A.pool.selected s i)) (V i))

def records (j : Fin b) : Finset A.pool.Edge := univ.sigma fun i => V i j

def unionLabels (j : Fin b) : Finset (Fin m) := (records A V j).image A.pool.label

include hv in
theorem exact_glue (j : Fin b) :
    unionLabels A V j ∈ G.faceBases x ∧ Set.InjOn A.pool.label ↑(records A V j) := by
  obtain ⟨W,hw,hsub⟩ := A.pool.glue (fun i => V i j) (fun i => (hv i).1 j)
  have hs : W ⊆ unionLabels A V j := by
    intro e he
    by_contra hh
    have hz (i) (f) (hf : f ∈ V i j) : incidence {e} (A.pool.label ⟨i,f⟩) = 0 := by
      have hn : A.pool.label ⟨i,f⟩ ≠ e :=
        fun h => hh (mem_image.mpr ⟨⟨i,f⟩,mem_sigma.mpr ⟨mem_univ _,hf⟩,h⟩)
      simp [incidence,hn]
    have h0 := hsub (incidence {e}) (by intro i; simp [incidence]; split <;> simp)
    rw [sum_eq_zero (fun i _ => sum_eq_zero (hz i))] at h0
    norm_num [incidence,he] at h0
  have hr : (records A V j).card = W.card := by
    rw [Frame.tree_card G hw.1,records,card_sigma]
    exact (sum_congr rfl fun i _ => Frame.tree_card (A.pool.H i) ((hv i).1 j)).trans A.rank
  have hc : (unionLabels A V j).card = (records A V j).card :=
    le_antisymm card_image_le (hr.le.trans (card_le_card hs))
  exact ⟨eq_of_subset_of_card_le hs (hc.trans hr).le ▸ hw,card_image_iff.mp hc⟩

def glued : Pack G x b := fun j => ⟨unionLabels A V j,(exact_glue A V hv j).1⟩

include hv in
theorem disjoint (i : Fin A.pool.q) : (↑(univ : Finset (Fin b)) : Set (Fin b)).PairwiseDisjoint (V i) := by
  intro j _ k _ hne
  apply disjoint_left.mpr
  intro e hj hk
  have hh := sum_le_sum_of_subset (f := fun j => mark (V i j) e)
    (Finset.subset_univ {j,k})
  have := hh.trans ((hv i).2 e)
  rw [Finset.sum_pair hne] at this
  simp only [mark,ite_eq_left hj,ite_eq_left hk] at this
  split at this <;> omega

theorem glued_usage (e : Fin m) :
    (glued A V hv).usage e = multiplicity (A.pool.restrictTo s V hv).Q e := by
  have ha (j) : mark ((glued A V hv) j).val e =
      ∑ i, ∑ d ∈ V i j, mark {e} (A.pool.label ⟨i,d⟩) := by
    have he : mark (unionLabels A V j) e = ∑ f ∈ unionLabels A V j, mark {e} f := by
      simp [mark]
    rw [glued]
    change mark (unionLabels A V j) e = _
    rw [he,unionLabels,sum_image (exact_glue A V hv j).2,records,sum_sigma]
  rw [Pack.usage,multiplicity,Fintype.sum_sigma]
  simp_rw [ha]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_biUnion (disjoint A V hv i)]
  let R := Pool.unionOf (V i)
  let f (d) := mark {e} (A.pool.label ⟨i,d⟩)
  exact (sum_attach R f).symm.trans
    ((R.orderIsoOfFin rfl).toEquiv.sum_comp (fun d => f d.val)).symm

end ThinTrees.Runtime.ExecAuxiliary

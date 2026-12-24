module

public import ThinTrees.CostProduct
public import ThinTrees.CostForest

@[expose] public section

/-! # The independence oracle for a face product

Each split sends disjoint sets of labels to the children. At a leaf
we reject forbidden labels and test for cycles. The existence of a
basis in the full product ensures every leaf has a spanning tree
on its allowed labels.
-/

namespace ThinTrees.CostLP.Formulation
open Marginal Decomposition Finset
variable {n m : ℕ} {G : Graph n m} {x : EdgeVec m} {P : Formulation m}
  {A D T I Z : Label m}

def test : Formulation m → Label m → Label m → Bool
  | .leaf _ G Z, A, I => decide (I ⊆ A ∧ Disjoint I Z) && acyclic G I
  | .split D L R, A, I => L.test (A ∩ D) (I ∩ D) && R.test (A ∩ Dᶜ) (I ∩ Dᶜ)

def family (P : Formulation m) (A : Label m) : Set (Label m) :=
  {T | T ⊆ A ∧ P.projects (incidence T)}

lemma leaf_positive (h : ((leaf n G Z).family A).Nonempty) : 0 < n := by
  obtain ⟨T,_,h⟩ := h
  have he := (show Spanning G (incidence T) from h.1).1
  rw [incidence_sum,inter_univ] at he
  by_contra! hn
  have hn' : (n:ℝ) ≤ 0 := by exact_mod_cast hn
  linarith [Nat.cast_nonneg (α:=ℝ) T.card]

lemma leaf_family (hn : 0 < n) :
    T ∈ (leaf n G Z).family A ↔ T ⊆ A \ Z ∧ T ∈ G.trees := by
  simp only [family,Set.mem_ofPred_eq,projects,spanning_iff hn]
  constructor
  · rintro ⟨hta,hp,hz⟩
    refine ⟨fun e he => mem_sdiff.mpr ⟨hta he,fun he' => ?_⟩,
      incident_tree (rank_of_packing treePacking) hn hp⟩
    simpa [incidence,he] using hz _ he'
  rintro ⟨ht,hT⟩
  refine ⟨ht.trans sdiff_subset,G.tree_mem_poly hT,fun e he => ?_⟩
  have hn' : e ∉ T := fun hh => (mem_sdiff.mp (ht hh)).2 he
  simp [incidence,hn']

lemma test_leaf (h : ((leaf n G Z).family A).Nonempty) :
    (leaf n G Z).test A I = true ↔ I ∈ independentSets ((leaf n G Z).family A) := by
  have hn := leaf_positive h
  obtain ⟨T,ht⟩ := h
  obtain ⟨hta,ht⟩ := (leaf_family hn).mp ht
  rw [test,Bool.and_eq_true,decide_eq_true_eq,acyclic_iff]
  constructor
  · rintro ⟨⟨hia,hiz⟩,hf⟩
    have hi : I ⊆ A \ Z :=
      fun _ he => mem_sdiff.mpr ⟨hia he,disjoint_left.mp hiz he⟩
    have hc : G.Connects (A \ Z) := by
      intro s hs
      obtain ⟨e,he,hc⟩ := ht.1 _ hs
      exact ⟨e,hta he,hc⟩
    obtain ⟨U,hU,hiu,hua⟩ := hf.extend hi hc
    exact ⟨U,(leaf_family hn).mpr ⟨hua,hU⟩,hiu⟩
  rintro ⟨U,hu,hi⟩
  obtain ⟨hua,hU⟩ := (leaf_family hn).mp hu
  have hia := hi.trans hua
  exact ⟨⟨hia.trans sdiff_subset,disjoint_left.mpr fun _ he => (mem_sdiff.mp (hia he)).2⟩,
    Forest.mono hU.2 hi⟩

lemma mask_incidence : mask D (incidence T) = incidence (T ∩ D) := by
  ext e
  by_cases h : e ∈ D <;> simp [mask,incidence,h]

lemma split_family {L R : Formulation m} :
    T ∈ (split D L R).family A ↔
    T ∩ D ∈ L.family (A ∩ D) ∧ T ∩ Dᶜ ∈ R.family (A ∩ Dᶜ) := by
  simp only [family,Set.mem_ofPred_eq,projects,mask_incidence]
  constructor
  · rintro ⟨h,hL,hR⟩
    exact ⟨⟨inter_subset_inter h (Subset.refl _),hL⟩,inter_subset_inter h (Subset.refl _),hR⟩
  rintro ⟨⟨hs,hL⟩,hs',hR⟩
  refine ⟨fun e he => ?_,hL,hR⟩
  by_cases hd : e ∈ D
  · exact (mem_inter.mp (hs (mem_inter.mpr ⟨he,hd⟩))).1
  exact (mem_inter.mp (hs' (mem_inter.mpr ⟨he,mem_compl.mpr hd⟩))).1

lemma test_iff (h : (P.family A).Nonempty) :
    P.test A I = true ↔ I ∈ independentSets (P.family A) := by
  induction P generalizing A I with
  | leaf => exact test_leaf h
  | split D L R ihL ihR =>
    obtain ⟨T,hT⟩ := h
    obtain ⟨hl,hr⟩ := split_family.mp hT
    rw [test,Bool.and_eq_true,ihL ⟨_,hl⟩,ihR ⟨_,hr⟩]
    constructor
    · rintro ⟨⟨U,hu,hiu⟩,V,hv,hiv⟩
      have hleft : (U ∪ V) ∩ D = U := by
        ext e
        have h1 : e ∈ U → e ∈ D := fun he => (mem_inter.mp (hu.1 he)).2
        have h2 : e ∈ V → e ∉ D := fun he => mem_compl.mp (mem_inter.mp (hv.1 he)).2
        simp only [mem_inter,mem_union]
        tauto
      have hright : (U ∪ V) ∩ Dᶜ = V := by
        ext e
        have h1 : e ∈ U → e ∈ D := fun he => (mem_inter.mp (hu.1 he)).2
        have h2 : e ∈ V → e ∉ D := fun he => mem_compl.mp (mem_inter.mp (hv.1 he)).2
        simp only [mem_inter,mem_union,mem_compl]
        tauto
      refine ⟨U ∪ V,split_family.mpr (by rw [hleft,hright]; exact ⟨hu,hv⟩),fun e he => ?_⟩
      by_cases hd : e ∈ D
      · exact mem_union_left _ (hiu (mem_inter.mpr ⟨he,hd⟩))
      exact mem_union_right _ (hiv (mem_inter.mpr ⟨he,mem_compl.mpr hd⟩))
    rintro ⟨U,hu,hi⟩
    obtain ⟨hl',hr'⟩ := split_family.mp hu
    exact ⟨⟨_,hl',inter_subset_inter hi (Subset.refl _)⟩,
      _,hr',inter_subset_inter hi (Subset.refl _)⟩

theorem Models.independence (hn : 0 < n) (hx : x ∈ G.poly) (hm : P.Models G x) (I : Label m) :
    P.test univ I = true ↔ I ∈ independentSets (G.faceBases x) := by
  have he : P.family univ = G.faceBases x := by
    ext U
    exact ⟨fun h => ⟨incident_tree (rank_of_packing treePacking) hn
      ((hm.exact _).mp h.2).1,(hm.exact _).mp h.2⟩,
      fun h => ⟨subset_univ _,hm.all _ h.2⟩⟩
  have hh : (P.family univ).Nonempty := by
    rw [he]
    by_contra h
    have hx' := G.mem_face hx
    rw [G.face_hull x,Set.not_nonempty_iff_eq_empty.mp h] at hx'
    simp at hx'
  rw [test_iff hh,he]

end ThinTrees.CostLP.Formulation

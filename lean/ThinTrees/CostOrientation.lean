module

public import ThinTrees.TreePacking
public import ThinTrees.ProductRank
public import ThinTrees.MarginalAlgorithm

@[expose] public section

/-! # A polynomial-size spanning tree formulation for the cost LP

For each possible root, an edge assigns its mass to its two endpoints
other than the root. Every vertex receives at most one unit. Choosing a
root in W recovers the rank inequality for W. Conversely, on a tree the
rank inequalities give Hall's condition for assigning all its edges to
distinct non-root endpoints.
-/

noncomputable section
namespace ThinTrees.CostLP
open Finset
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {x : EdgeVec m}

def target (G : Graph n m) (r : Fin n) (e : Fin m) (v : Fin n) :=
  v ≠ r ∧ (v = G.src e ∨ v = G.dst e)

structure Orientation (G : Graph n m) (r : Fin n) (x : EdgeVec m)
    (y : Fin m → Fin n → ℝ) : Prop where
  nn : ∀ e v, 0 ≤ y e v
  support : ∀ e v, ¬ target G r e v → y e v = 0
  mass : ∀ e, ∑ v, y e v = x e
  cap : ∀ v, ∑ e, y e v ≤ 1

def Spanning (G : Graph n m) (x : EdgeVec m) : Prop :=
  (∑ e, x e = (n:ℝ)-1) ∧ ∀ r, ∃ y, Orientation G r x y

theorem tree_orientation (hn : 0 < n) {T : Finset (Fin m)} (hT : T ∈ G.trees)
    (r : Fin n) : ∃ y, Orientation G r (incidence T) y := by
  let R := fun (e : T) (v : Fin n) => target G r e.val v
  have hall (A : Finset T) : A.card ≤ (univ.filter fun v => ∃ e ∈ A, R e v).card := by
    let W := univ.filter fun v => ∃ e ∈ A, R e v
    let U := insert r W
    have hmap : Set.MapsTo (fun e : T => e.val) ↑A ↑(T ∩ G.inside U) := by
      intro e he
      refine mem_inter.mpr ⟨e.property,Graph.mem_inside.mpr ⟨?_,?_⟩⟩
      · by_cases hh : G.src e = r
        · exact mem_insert.mpr (.inl hh)
        exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,e,he,hh,Or.inl rfl⟩)
      · by_cases hh : G.dst e = r
        · exact mem_insert.mpr (.inl hh)
        exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,e,he,hh,Or.inr rfl⟩)
    have hr := Graph.poly_rank hn (G.tree_mem_poly hT) U (insert_nonempty _ _)
    rw [incidence_sum] at hr
    have hh : (U.card : ℝ) ≤ W.card + 1 := by exact_mod_cast card_insert_le r W
    refine le_trans (card_le_card_of_injOn _ hmap Subtype.val_injective.injOn) ?_
    exact_mod_cast (show ((T ∩ G.inside U).card : ℝ) ≤ W.card by linarith only [hr,hh])
  obtain ⟨f,hf,ht⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective R).mp hall
  let y := fun e v => if h : e ∈ T then if f ⟨e,h⟩ = v then (1:ℝ) else 0 else 0
  refine ⟨y,fun e v => ?_,fun e v hh => ?_,fun e => ?_,fun v => ?_⟩
  · unfold y; split_ifs <;> norm_num
  · by_cases he : e ∈ T
    · have hne : f ⟨e,he⟩ ≠ v := fun h => hh (h ▸ ht ⟨e,he⟩)
      simp [y,he,hne]
    simp [y,he]
  · by_cases he : e ∈ T <;> simp [incidence,y,he]
  · by_cases hv : ∃ e, f e = v
    · obtain ⟨e,rfl⟩ := hv
      rw [sum_eq_single_of_mem e.val (mem_univ _)]
      · simp [y,e.property]
      intro i _ hi
      by_cases h : i ∈ T
      · have hne : f ⟨i,h⟩ ≠ f e := fun h' => hi (congrArg Subtype.val (hf h'))
        simp [y,h,hne]
      simp [y,h]
    · push Not at hv
      suffices ∀ e, y e v = 0 by simp [this]
      intro e
      by_cases h : e ∈ T <;> simp [y,h,hv]

theorem orientations_convex (G : Graph n m) (r : Fin n) :
    Convex ℝ {x | ∃ y, Orientation G r x y} := by
  rintro x ⟨f,hf⟩ z ⟨g,hg⟩ a b ha hb hab
  refine ⟨fun e v => a * f e v + b * g e v,fun e v => ?_,fun e v h => ?_,fun e => ?_,fun v => ?_⟩
  · exact add_nonneg (mul_nonneg ha (hf.nn _ _)) (mul_nonneg hb (hg.nn _ _))
  · simp [hf.support e v h,hg.support e v h]
  · rw [sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,hf.mass,hg.mass]
    rfl
  · rw [sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
    exact (add_le_add (mul_le_of_le_one_right ha (hf.cap v))
      (mul_le_of_le_one_right hb (hg.cap v))).trans_eq hab

theorem spanning_iff (hn : 0 < n) : Spanning G x ↔ x ∈ G.poly := by
  constructor
  · rintro ⟨hs,hh⟩
    refine (rank_of_packing treePacking G hn _).mpr ⟨?_,hs,?_⟩
    · obtain ⟨y,hy⟩ := hh ⟨0,hn⟩
      intro e
      rw [← hy.mass]
      exact sum_nonneg fun _ _ => hy.nn _ _
    intro W hw
    obtain ⟨r,hr⟩ := hw
    obtain ⟨y,hy⟩ := hh r
    have he (e : Fin m) (he : e ∈ G.inside W) :
        x e = ∑ v ∈ W.erase r, y e v := by
      rw [← hy.mass]
      symm
      refine sum_subset (subset_univ _) fun v _ hv => hy.support _ _ ?_
      rintro ⟨hne,hv'⟩
      exact hv (mem_erase.mpr ⟨hne,by
        rcases hv' with rfl|rfl
        · exact (Graph.mem_inside.mp he).1
        · exact (Graph.mem_inside.mp he).2⟩)
    rw [sum_congr rfl he,sum_comm]
    calc
      _ ≤ ∑ _v ∈ W.erase r, (1:ℝ) := sum_le_sum fun v _ =>
        (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => hy.nn _ _)).trans (hy.cap v)
      _ = _ := by
        simp only [sum_const,nsmul_eq_mul,mul_one,card_erase_of_mem hr]
        rw [Nat.cast_sub (card_pos.mpr ⟨r,hr⟩),Nat.cast_one]
  intro hx
  refine ⟨Graph.poly_mass hn hx,fun r => ?_⟩
  exact convexHull_min (by
    rintro _ ⟨T,hT,rfl⟩
    exact tree_orientation hn hT r) (orientations_convex G r) hx

end ThinTrees.CostLP

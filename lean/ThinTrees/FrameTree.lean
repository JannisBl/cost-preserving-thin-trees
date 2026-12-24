module

public import ThinTrees.FrameBinet
public import ThinTrees.Statement

@[expose] public section

/-!
# Tree minors of the reduced incidence matrix

Use vertex 0 as the ground. For a spanning tree, its fundamental cuts
supply an integer left inverse, hence its minor has determinant ±1.
-/

noncomputable section
namespace ThinTrees.Frame
open Matrix Finset

variable {n m : ℕ} (G : Graph (n + 1) m)

def unitAt (R : Type) [Ring R] : Fin (n+1) → Fin n → R :=
  Fin.cases 0 (fun i ↦ Pi.single i 1)

def edge (R : Type) [Ring R] (e : Fin m) : Fin n → R :=
  unitAt R (G.src e) - unitAt R (G.dst e)

lemma edge_dot {R : Type} [Ring R] (e : Fin m) (z : Fin n → R) :
    edge G R e ⬝ᵥ z =
      Fin.cons (α := fun _ : Fin (n+1) ↦ R) 0 z (G.src e) -
      Fin.cons (α := fun _ : Fin (n+1) ↦ R) 0 z (G.dst e) := by
  have he (a : Fin (n+1)) : unitAt R a ⬝ᵥ z =
      Fin.cons (α := fun _ : Fin (n+1) ↦ R) 0 z a := by
    cases a using Fin.cases <;> simp [unitAt, single_dotProduct]
  rw [edge, sub_dotProduct, he, he]

private lemma connected_iff {I : Type} (T : Finset (Fin m)) (f : I ≃ T) :
    G.Connects T ↔ Function.Injective
      (of fun (i : I) (j : Fin n) ↦ edge G ℝ (f i) j).mulVec := by
  classical
  let M := of fun (i : I) (j : Fin n) ↦ edge G ℝ (f i) j
  constructor
  · intro h z y hzy
    change M *ᵥ z = M *ᵥ y at hzy
    let x := z - y
    let u : Fin (n+1) → ℝ := Fin.cons 0 x
    have hm : M *ᵥ x = 0 := by rw [show x = z-y from rfl, mulVec_sub, hzy, sub_self]
    have hz : ∀ e ∈ T, u (G.src e) = u (G.dst e) := by
      intro e he
      obtain ⟨i, hi⟩ := f.surjective ⟨e, he⟩
      have hi' := congrFun hm i
      change edge G ℝ (f i) ⬝ᵥ x = 0 at hi'
      rw [hi, edge_dot] at hi'
      exact sub_eq_zero.mp hi'
    funext j
    by_contra hne
    let s : Fin (n+1) → Bool := fun i ↦ decide (u i = 0)
    have hnt : NontrivialCut s :=
      ⟨0, j.succ, by simp [s, u, x, sub_eq_zero, hne]⟩
    obtain ⟨e, he, hc⟩ := h s hnt
    exact hc (by simp [s, hz e he])
  · intro h s hs
    by_contra hmiss
    let u : Fin (n+1) → ℝ := fun i ↦ if s i then 1 else 0
    let z : Fin n → ℝ := fun j ↦ u j.succ - u 0
    have hz (a : Fin (n+1)) : Fin.cons (α := fun _ ↦ ℝ) 0 z a = u a - u 0 := by
      cases a using Fin.cases <;> simp [z]
    have hm : M *ᵥ z = M *ᵥ 0 := by
      rw [mulVec_zero]
      funext i
      change edge G ℝ (f i) ⬝ᵥ z = 0
      have hse : s (G.src (f i)) = s (G.dst (f i)) :=
        by_contra fun h' ↦ hmiss ⟨_, (f i).property, h'⟩
      rw [edge_dot, hz, hz]
      simp [u, hse]
    have he : z = 0 := h hm
    have hu (a : Fin (n+1)) : u a = u 0 := by
      apply sub_eq_zero.mp
      rw [← hz, he]
      cases a using Fin.cases <;> simp
    obtain ⟨i, j, hij⟩ := hs
    have heq := (hu i).trans (hu j).symm
    unfold u at heq
    cases h1 : s i <;> cases h2 : s j <;> simp_all only [Bool.false_eq_true, ↓reduceIte,
      ne_eq, not_true_eq_false, zero_ne_one, one_ne_zero]

lemma connected_card {T : Finset (Fin m)} (hT : G.Connects T) : n ≤ T.card := by
  let M := of fun (i : T) (j : Fin n) ↦ edge G ℝ i j
  have h : Function.Injective M.mulVecLin := (connected_iff G T (Equiv.refl T)).mp hT
  simpa using LinearMap.finrank_le_finrank_of_injective h

private lemma dual {T : Finset (Fin m)} (hT : T ∈ G.trees) (e : T) :
    ∃ z : Fin n → ℤ, ∀ f : T, edge G ℤ f ⬝ᵥ z = if e = f then 1 else 0 := by
  obtain ⟨s, hc, hs⟩ := hT.2 e e.property
  let u : Fin (n+1) → ℤ := fun i ↦ if s i = s (G.src e) then 1 else 0
  let z : Fin n → ℤ := fun j ↦ u j.succ - u 0
  have hz (a : Fin (n+1)) : Fin.cons (α := fun _ ↦ ℤ) 0 z a = u a - u 0 := by
    cases a using Fin.cases <;> simp [z]
  refine ⟨z, fun f ↦ ?_⟩
  rw [edge_dot, hz, hz, sub_sub_sub_cancel_right]
  by_cases he : e = f
  · subst f
    unfold Graph.Cross at hc
    simp [u, hc.symm]
  have hsf : s (G.src f) = s (G.dst f) := by
    by_contra hx
    exact he (Subtype.ext (hs f f.property hx).symm)
  simp [u, hsf, he]

lemma left_inverse {T : Finset (Fin m)} (hT : T ∈ G.trees) {I : Type} [DecidableEq I]
    (f : I ≃ T) : ∃ L : Matrix I (Fin n) ℤ,
      L * (of fun (i : Fin n) (j : I) ↦ edge G ℤ (f j) i) = 1 := by
  choose z hz using dual G hT
  refine ⟨of fun i j ↦ z (f i) j, ?_⟩
  ext i j
  change z (f i) ⬝ᵥ edge G ℤ (f j) = (1 : Matrix I I ℤ) i j
  rw [dotProduct_comm, hz, Matrix.one_apply]
  simp

lemma tree_card {T : Finset (Fin m)} (hT : T ∈ G.trees) : T.card = n := by
  refine le_antisymm ?_ (connected_card G hT.1)
  obtain ⟨L, hL⟩ := left_inverse G hT (Equiv.refl T)
  have hr := rank_mul_le_left L (of fun (i : Fin n) (j : T) ↦ edge G ℤ j i)
  rw [show L * (of fun (i : Fin n) (j : T) ↦ edge G ℤ j i) = 1 from hL, rank_one] at hr
  simpa using hr.trans L.rank_le_card_width

lemma tree_of_connected {T : Finset (Fin m)} (hT : G.Connects T) (hc : T.card = n) :
    T ∈ G.trees := by
  refine ⟨hT, ?_⟩
  intro e he
  have hn : ¬ G.Connects (T.erase e) := by
    intro h
    have := connected_card G h
    rw [card_erase_of_mem he] at this
    have := card_pos.mpr ⟨e, he⟩
    omega
  unfold Graph.Connects at hn
  push Not at hn
  obtain ⟨s, hs, h⟩ := hn
  have h' : ∀ f ∈ T, G.Cross s f → f = e := by
    intro f hf hf'
    by_contra hfe
    exact h f (mem_erase.mpr ⟨hfe, hf⟩) hf'
  obtain ⟨f, hf, hf'⟩ := hT s hs
  exact ⟨s, h' f hf hf' ▸ hf', h'⟩

lemma tree_minor {T : Finset (Fin m)} (f : Fin n ≃ T) (hT : T ∈ G.trees) :
    (cols (edge G ℝ) (fun i ↦ f i)).det ^ 2 = 1 := by
  obtain ⟨L, hL⟩ := left_inverse G hT f
  let M := of fun (i : Fin n) (j : Fin n) ↦ edge G ℤ (f j) i
  have hu : IsUnit M.det := by
    apply isUnit_of_mul_isUnit_right (x := L.det)
    rw [← det_mul, show L * M = 1 from hL, det_one]
    exact isUnit_one
  have he : cols (edge G ℝ) (fun i ↦ f i) = M.map (fun x ↦ (x : ℝ)) := by
    ext i j
    have hu' (a : Fin (n+1)) : unitAt ℝ a i = (unitAt ℤ a i : ℝ) := by
      cases a using Fin.cases <;> simp [unitAt, Pi.single_apply, apply_ite]
    simp only [cols, M, of_apply, edge, Pi.sub_apply, map_apply, Int.cast_sub, hu']
  rw [he, ← Int.cast_det]
  rcases Int.isUnit_iff.mp hu with h | h <;> norm_num [h]

open scoped Classical
lemma det_tree_sum (w : Fin m → ℝ) :
    (form (edge G ℝ) w univ).det = ∑ T ∈ (univ : Finset (Finset (Fin m))).filter
      (fun T ↦ T ∈ G.trees), ∏ e ∈ T, w e := by
  classical
  rw [cauchy_binet, Fintype.card_fin]
  have hsub : (univ : Finset (Finset (Fin m))).filter (fun T ↦ T ∈ G.trees) ⊆
      powersetCard n (univ : Finset (Fin m)) := by
    intro T ht
    exact mem_powersetCard.mpr ⟨subset_univ _, tree_card G (mem_filter.mp ht).2⟩
  refine Eq.trans ?_ (sum_congr (s₁ := (univ : Finset (Finset (Fin m))).filter
    (fun T ↦ T ∈ G.trees)) (f := fun T ↦ (form (edge G ℝ) w T).det) rfl ?_)
  · refine (sum_subset hsub ?_).symm
    intro T ht hn
    have hc := (mem_powersetCard.mp ht).2
    let f : Fin n ≃ T := Fintype.equivOfCardEq (by simp [hc])
    rw [minor _ _ _ f]
    have hd : (cols (edge G ℝ) (fun i ↦ f i)).det = 0 := by
      by_contra hne
      have hu := (isUnit_iff_isUnit_det (cols (edge G ℝ) (fun i ↦ f i))ᵀ).mpr
        (by rw [det_transpose]; exact isUnit_iff_ne_zero.mpr hne)
      have ht' := (connected_iff G T f).mpr (mulVec_injective_of_isUnit hu)
      exact hn (mem_filter.mpr ⟨mem_univ _, tree_of_connected G ht' hc⟩)
    simp [hd]
  · intro T ht
    have ht' := (mem_filter.mp ht).2
    let f : Fin n ≃ T := Fintype.equivOfCardEq (by simp [tree_card G ht'])
    rw [minor _ _ _ f, tree_minor G f ht', mul_one]

end ThinTrees.Frame

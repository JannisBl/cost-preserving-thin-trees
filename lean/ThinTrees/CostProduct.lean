module

public import ThinTrees.CostOrientation

@[expose] public section

/-! # The face as a product of explicit spanning tree formulations

The edge masks in a split are substitutions in the original coordinate
vector. Non-active labels at each leaf are fixed to zero. The two inclusions
below give equality of the projection with the entire minimal face, as
required to optimize a signed objective over the product.
-/

noncomputable section
namespace ThinTrees.CostLP
open Decomposition Finset Filter Topology
open scoped Classical
variable {n m k : ℕ} {G : Graph n m} {x y : EdgeVec m}

inductive Formulation (m : ℕ) where
  | leaf (n : ℕ) (G : Graph n m) (zero : Finset (Fin m))
  | split (A : Finset (Fin m)) (left right : Formulation m)

namespace Formulation

def projects : Formulation m → EdgeVec m → Prop
  | .leaf _ G Z, y => Spanning G y ∧ (∀ e ∈ Z, y e = 0)
  | .split A L R, y => L.projects (mask A y) ∧ R.projects (mask Aᶜ y)

/-- A leaf needs at most n²m additional variables, and the nonnegativity,
support, edge equations, vertex caps, total mass and zero-label equations
need at most the displayed number of rows. -/
def auxCount : Formulation m → ℕ
  | .leaf n _ _ => n*n*m
  | .split _ L R => L.auxCount + R.auxCount

def rowBound (n m : ℕ) := 2*n*n*m + n*m + n*n + 1 + m

def rows : Formulation m → ℕ
  | .leaf n _ _ => rowBound n m
  | .split _ L R => L.rows + R.rows

structure Models (P : Formulation m) (G : Graph n m) (x : EdgeVec m) : Prop where
  all : ∀ y ∈ G.face x, P.projects y
  extension : ∀ y, P.projects y → Extends G x y
  vars : P.auxCount ≤ max 1 (n-1) * (n*n*m)
  size : P.rows ≤ max 1 (n-1) * rowBound n m

theorem Models.exact {P : Formulation m} (h : P.Models G x) (y : EdgeVec m) :
    P.projects y ↔ y ∈ G.face x := ⟨fun hy => (h.extension y hy).in_face,h.all y⟩

end Formulation

def projection (A : Finset (Fin m)) : EdgeVec m →ₗ[ℝ] EdgeVec m where
  toFun := mask A
  map_add' := by
    intro u v
    ext i
    by_cases hi : i ∈ A <;> simp [mask,hi]
  map_smul' := by
    intro a u
    ext i
    by_cases hi : i ∈ A <;> simp [mask,hi]

theorem child_face (H : Graph k m) (A : Finset (Fin m)) (hx : x ∈ G.poly)
    (hs : ∀ z ∈ G.face x, mask A z ∈ H.poly) (hy : y ∈ G.face x) :
    mask A y ∈ H.face (mask A x) := by
  refine ⟨hs _ hy,fun F hF hx' => ?_⟩
  let L := projection A
  have hf := G.face_spec x
  have hc : ClosedFace G.poly (G.face x ∩ L ⁻¹' F) := by
    refine ⟨fun _ hz => hz.1.1,
      hf.closed.inter (hF.closed.preimage L.continuous_of_finiteDimensional),
      hf.convex.inter (hF.convex.linear_preimage L),?_⟩
    intro u v hu hv a b ha hb hab h
    obtain ⟨hu',hv'⟩ := hf.ends hu hv ha hb hab h.1
    have he : L (a • u + b • v) ∈ F := h.2
    rw [map_add,map_smul,map_smul] at he
    obtain ⟨hu'',hv''⟩ := hF.ends (hs _ hu') (hs _ hv') ha hb hab he
    exact ⟨⟨hu',hu''⟩,⟨hv',hv''⟩⟩
  exact (hy.2 _ hc ⟨G.mem_face hx,hx'⟩).2

theorem tight_face (hn : 0 < n) (hx : x ∈ G.poly) {W : Finset (Fin n)}
    (ht : Tight G x W) (hy : y ∈ G.face x) : Tight G y W := by
  have hW : W.Nonempty := card_pos.mp (by have := ht.1; omega)
  let l := -(costMap (incidence (G.inside W)))
  have he (z : EdgeVec m) : l z = -∑ e ∈ G.inside W, z e := by
    simp [l,cost,incidence,ite_mul,Graph.inside,← sum_filter]
  have hf := G.face_spec x
  have hmin : ∀ z ∈ G.face x, l x ≤ l z := by
    intro z hz
    rw [he,he,ht.2.2]
    exact neg_le_neg (Graph.poly_rank hn hz.1 W hW)
  have hh : l y = l x := (hy.2 _ (hf.minimizers l _ hmin) ⟨G.mem_face hx,rfl⟩).2
  rw [he,he,neg_inj,ht.2.2] at hh
  exact ⟨ht.1,ht.2.1,hh⟩

theorem both {U : Finset (Fin n)} (P : Split U) (hn : 0 < n) (hu : 0 < U.card)
    (hl : Extends (quotient G P.left) (mask (G.inside U) x) (mask (G.inside U) y))
    (hr : Extends (quotient G P.right) (mask (G.inside U)ᶜ x) (mask (G.inside U)ᶜ y)) :
    Extends G x y := by
  have h (z : EdgeVec m) (hl' : mask (G.inside U) z ∈ (quotient G P.left).poly)
      (hr' : mask (G.inside U)ᶜ z ∈ (quotient G P.right).poly) : z ∈ G.poly := by
    have hh := P.combine (rank_of_packing treePacking) hn hu hl' hr'
      (fun e he => by simp [mask,he])
    rwa [mask_add] at hh
  refine ⟨h _ hl.1 hr.1,(hl.2.and hr.2).mono ?_⟩
  have he (A : Finset (Fin m)) (t : ℝ) :
      mask A (prolong x y t) = prolong (mask A x) (mask A y) t := by
    ext e
    by_cases hh : e ∈ A <;> simp [mask,prolong,hh]
  intro t ht
  exact h _ (by rw [he]; exact ht.1) (by rw [he]; exact ht.2)

theorem split_model {U : Finset (Fin n)} (p : Split U) (hn : 0 < n) (hx : x ∈ G.poly)
    (ht : Tight G x U) {L R : Formulation m}
    (hL : L.Models (quotient G p.left) (mask (G.inside U) x))
    (hR : R.Models (quotient G p.right) (mask (G.inside U)ᶜ x)) :
    (Formulation.split (G.inside U) L R).Models G x := by
  have desc : SpanningPolytopeDescription := rank_of_packing treePacking
  have h2 := ht.1
  have hlt := ht.2.1
  have hu : 0 < U.card := by omega
  have hc : Uᶜ.card + U.card = n := by simp
  have hv : Uᶜ.card + 1 < n := by omega
  have he : max 1 (U.card - 1) + max 1 (Uᶜ.card + 1 - 1) = max 1 (n-1) := by omega
  refine ⟨fun z hz => ?_,fun z hz => ?_,?_,?_⟩
  · exact ⟨hL.all _ (child_face _ _ hx (fun _ hw =>
      p.left_feasible desc hn hw.1 (tight_face hn hx ht hw)) hz),
      hR.all _ (child_face _ _ hx (fun _ hw =>
      p.right_feasible desc hn hw.1 (tight_face hn hx ht hw)) hz)⟩
  · exact both p hn hu (hL.extension _ hz.1) (hR.extension _ hz.2)
  · rw [Formulation.auxCount,← he,add_mul]
    refine (add_le_add hL.vars hR.vars).trans ?_
    gcongr
  · rw [Formulation.rows,← he,add_mul]
    refine (add_le_add hL.size hR.size).trans ?_
    unfold Formulation.rowBound
    gcongr

theorem leaf_model (hn : 0 < n) (hx : x ∈ G.poly) (hs : ¬ ∃ U, Tight G x U) :
    (Formulation.leaf n G (univ.filter fun e => x e = 0)).Models G x := by
  have desc : SpanningPolytopeDescription := rank_of_packing treePacking
  refine ⟨fun z hz => ?_,fun z hz => ?_,?_,?_⟩
  · exact ⟨(spanning_iff hn).mpr hz.1,fun i hi => G.zero_on_face hx hz i (mem_filter.mp hi).2⟩
  · exact terminal_extends desc hn hx hs ((spanning_iff hn).mp hz.1)
      (fun e he => hz.2 e (mem_filter.mpr ⟨mem_univ _,he⟩))
  · exact Nat.le_mul_of_pos_left _ (by omega)
  · exact Nat.le_mul_of_pos_left _ (by omega)

theorem model_exists (hn : 0 < n) (hx : x ∈ G.poly) :
    ∃ P : Formulation m, P.Models G x := by
  have desc : SpanningPolytopeDescription := rank_of_packing treePacking
  induction n using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    by_cases hs : ∃ W, Tight G x W
    · obtain ⟨U,ht⟩ := hs
      have h2 := ht.1
      have hlt := ht.2.1
      have hu : 0 < U.card := by omega
      have hc : Uᶜ.card + U.card = n := by simp
      have hv : Uᶜ.card + 1 < n := by omega
      obtain ⟨p⟩ := split_exists (card_pos.mp hu)
      obtain ⟨L,hL⟩ := ih U.card hlt hu (p.left_feasible desc hn hx ht)
      obtain ⟨R,hR⟩ := ih (Uᶜ.card+1) hv (by omega) (p.right_feasible desc hn hx ht)
      exact ⟨_,split_model p hn hx ht hL hR⟩
    exact ⟨_,leaf_model hn hx hs⟩

end ThinTrees.CostLP

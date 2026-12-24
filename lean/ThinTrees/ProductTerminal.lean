module

public import ThinTrees.ProductGlue

@[expose] public section

/-!
# End of the recursion

The quotient on the surviving edge labels is strictly feasible on every
proper nonsingleton set. Each tree therefore gives an open-chord certificate.
-/

noncomputable section
namespace ThinTrees.Decomposition
open Finset

variable {n m d : ℕ} {G : Graph n m} {x : EdgeVec m}

/-- The auxiliary product type keeps an arbitrary finite index type so two
independently recursed products can be joined by disjoint sum. -/
structure Factors (G : Graph n m) (x : EdgeVec m) where
  Q : Type
  fin : Fintype Q
  nv : Q → ℕ
  ne : Q → ℕ
  H : ∀ i, Graph (nv i) (ne i)
  tag : ∀ i, Fin (ne i) → Fin m
  inj : ∀ i, Function.Injective (tag i)
  sep : ∀ i j e f, tag i e = tag j f → i = j
  pos : ∀ i e, 0 < x (tag i e)
  poly : ∀ i, (fun e ↦ x (tag i e)) ∈ (H i).poly
  glue : ∀ T : ∀ i, Finset (Fin (ne i)), (∀ i, T i ∈ (H i).trees) →
    ∃ A, Extends G x (incidence A) ∧ ∀ e ∈ A, ∃ i, ∃ f ∈ T i, tag i f = e

lemma Factors.support (P : Factors G x) {T : ∀ i, Finset (Fin (P.ne i))}
    {A : Finset (Fin m)} (h : ∀ e ∈ A, ∃ i, ∃ f ∈ T i, P.tag i f = e) :
    ∀ e ∈ A, 0 < x e := by
  intro e he
  obtain ⟨i,f,_,rfl⟩ := h e he
  exact P.pos i f

def relabel (G : Graph n m) (l : Fin d ↪ Fin m) : Graph n d := ⟨G.src ∘ l, G.dst ∘ l⟩

/-- Deleting zero coordinates is equivalent to retaining them as zero
entries in both the total and the induced-edge constraints. -/
lemma relabel_poly (desc : SpanningPolytopeDescription) (hn : 0 < n)
    (l : Fin d ↪ Fin m) (hx : ∀ e, x e ≠ 0 → ∃ i, l i = e) :
    (fun i ↦ x (l i)) ∈ (relabel G l).poly ↔ x ∈ G.poly := by
  have hsum : ∑ i, x (l i) = ∑ e, x e := by
    rw [← sum_map]
    refine sum_subset (subset_univ _) fun e _ he ↦ ?_
    exact by_contra fun h ↦ by
      obtain ⟨i,rfl⟩ := hx e h
      exact he (mem_map.mpr ⟨i,mem_univ _,rfl⟩)
  have hin (W : Finset (Fin n)) : ∑ i ∈ (relabel G l).inside W, x (l i) =
      ∑ e ∈ G.inside W, x e := by
    rw [← sum_map]
    apply sum_subset
    · intro e he
      obtain ⟨i,hi,rfl⟩ := mem_map.mp he
      simpa [relabel] using hi
    intro e he hn'
    by_contra h
    obtain ⟨i,rfl⟩ := hx e h
    exact hn' (mem_map.mpr ⟨i, by simpa [relabel] using he, rfl⟩)
  rw [desc _ hn _, desc _ hn _]
  simp only [hsum, hin]
  refine and_congr ?_ Iff.rfl
  constructor
  · intro h e
    by_cases he : x e = 0
    · exact he.ge
    obtain ⟨i,rfl⟩ := hx e he
    exact h _
  exact fun h _ ↦ h _

lemma terminal (desc : SpanningPolytopeDescription) (hn : 0 < n)
    (hx : x ∈ G.poly) (hnone : ¬ ∃ W, Tight G x W) : Nonempty (Factors G x) := by
  let S := univ.filter fun e ↦ 0 < x e
  let l : Fin S.card ↪ Fin m := S.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have hl (i) : 0 < x (l i) := (mem_filter.mp (S.equivFin.symm i).property).2
  have hcov : ∀ e, x e ≠ 0 → ∃ i, l i = e := by
    intro e he
    have he' : e ∈ S := mem_filter.mpr ⟨mem_univ _, (G.nonneg hx e).lt_of_ne he.symm⟩
    obtain ⟨i,hi⟩ := S.equivFin.symm.surjective ⟨e,he'⟩
    exact ⟨i, congrArg Subtype.val hi⟩
  refine ⟨⟨Unit, inferInstance, fun _ ↦ n, fun _ ↦ S.card, fun _ ↦ relabel G l,
    fun _ ↦ l, fun _ ↦ l.injective, fun _ _ _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ hl,
    fun _ ↦ (relabel_poly desc hn l hcov).mpr hx, ?_⟩⟩
  intro T ht
  let A := (T ()).map l
  have hcov' : ∀ e, incidence A e ≠ 0 → ∃ i, l i = e := by
    intro e he
    have hm : e ∈ A := by by_contra h; simp [incidence,h] at he
    obtain ⟨i,_,hi⟩ := mem_map.mp hm
    exact ⟨i,hi⟩
  have ha : incidence A ∈ G.poly := by
    apply (relabel_poly desc hn l hcov').mp
    rw [show (fun i ↦ incidence A (l i)) = incidence (T ()) by
      ext i; simp [A, incidence]]
    exact (relabel G l).tree_mem_poly (ht ())
  have hs (e) (he : x e = 0) : incidence A e = 0 := by
    by_contra hh
    obtain ⟨i,rfl⟩ := hcov' e hh
    exact (hl i).ne' he
  refine ⟨A, terminal_extends desc hn hx hnone ha hs, fun e he ↦ ?_⟩
  exact ⟨(), mem_map.mp he⟩

end ThinTrees.Decomposition

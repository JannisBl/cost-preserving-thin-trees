module

public import ThinTrees.Repacking

@[expose] public section

/-! # Pruning records to the union of the b trees (end of Section 2.6) -/

noncomputable section
namespace ThinTrees
open Finset

variable {n m t b : ℕ}

def Graph.restrict (G : Graph n m) {k : ℕ} (f : Fin k ↪ Fin m) : Graph n k :=
  ⟨G.src ∘ f, G.dst ∘ f⟩

theorem Graph.tree_restrict (G : Graph n m) {k : ℕ} (f : Fin k ↪ Fin m) (U : Finset (Fin k)) :
    U ∈ (G.restrict f).trees ↔ U.map f ∈ G.trees := by
  have hc : (G.restrict f).Connects U ↔ G.Connects (U.map f) := by
    constructor
    · intro h s hs
      obtain ⟨i,hi,hc⟩ := h s hs
      exact ⟨f i,mem_map.mpr ⟨i,hi,rfl⟩,hc⟩
    · intro h s hs
      obtain ⟨_,hi,hc⟩ := h s hs
      obtain ⟨i,h,rfl⟩ := mem_map.mp hi
      exact ⟨i,h,hc⟩
  constructor
  · rintro ⟨h,hw⟩
    refine ⟨hc.mp h,?_⟩
    intro e he
    obtain ⟨i,hi,rfl⟩ := mem_map.mp he
    obtain ⟨s,hs,hu⟩ := hw i hi
    refine ⟨s,hs,?_⟩
    intro d hd hds
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hd
    exact congrArg f (hu j hj hds)
  · rintro ⟨h,hw⟩
    refine ⟨hc.mpr h,?_⟩
    intro i hi
    obtain ⟨s,hs,hu⟩ := hw (f i) (mem_map.mpr ⟨i,hi,rfl⟩)
    exact ⟨s,hs,fun j hj hjs => f.injective (hu (f j) (mem_map.mpr ⟨j,hj,rfl⟩) hjs)⟩

theorem trim_to_packing (H : Graph (n+1) m) (S : Finset (Fin m))
    (U : Fin b → Finset (Fin m)) (hu : ∀ i, U i ∈ H.trees)
    (hcap : ∀ e, ∑ j, mark (U j) e ≤ mark S e) :
    ∃ k, ∃ f : Fin k ↪ Fin m, (∀ i, f i ∈ S) ∧ Frame.Packed (H.restrict f) b := by
  classical
  let A := univ.biUnion U
  have mem (e : Fin m) (he : e ∈ A) : ∃ i, e ∈ U i := by
    simpa [A] using he
  have sub (i) {e} (he : e ∈ U i) : e ∈ A := mem_biUnion.mpr ⟨i,mem_univ _,he⟩
  have hle {i e} (h : e ∈ U i) : 1 ≤ ∑ j, mark (U j) e := by
    simpa [mark,h] using (single_le_sum (f := fun j => mark (U j) e)
      (fun j _ => Nat.zero_le _) (mem_univ i))
  have uniq {i j e} (hi : e ∈ U i) (hj : e ∈ U j) : i = j := by
    by_contra h
    have hh := sum_le_sum_of_subset (f := fun j => mark (U j) e)
      (Finset.subset_univ {i,j})
    have := hh.trans (hcap e)
    rw [Finset.sum_pair h] at this
    simp only [mark,ite_eq_left hi,ite_eq_left hj] at this
    split at this <;> omega
  let g := (Fintype.equivFin A).symm
  let f := g.toEmbedding.trans (Function.Embedding.subtype (· ∈ A))
  have hf (i) : f i ∈ A := (g i).property
  choose owner howner using fun i => mem _ (hf i)
  refine ⟨_,f,?_,owner,?_⟩
  · intro i
    by_contra h
    have H := (hle (howner i)).trans (hcap _)
    simp [mark,h] at H
  · intro i
    rw [H.tree_restrict, show (univ.filter fun e => owner e = i).map f = U i by
      ext e
      constructor
      · intro he
        obtain ⟨j,hj,rfl⟩ := mem_map.mp he
        rw [← (mem_filter.mp hj).2]
        exact howner j
      · intro he
        obtain ⟨j,hj⟩ := g.surjective ⟨e,sub i he⟩
        have hfe : f j = e := congrArg Subtype.val hj
        exact mem_map.mpr ⟨j,mem_filter.mpr ⟨mem_univ _, uniq (howner j) (hfe.symm ▸ he)⟩,hfe⟩]
    exact hu i

variable {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}

/-- Current quotient graphs. Deleting or contracting records can change
the edge indexing, but every record retains its original label. -/
structure Pool {G : Graph (n+1) m} {x : EdgeVec m} {t : ℕ} (T : Pack G x t) where
  q : ℕ
  nv : Fin q → ℕ
  ne : Fin q → ℕ
  H : ∀ i, Graph (nv i + 1) (ne i)
  label : (Σ i, Fin (ne i)) → Fin m
  subset : ∀ w : EdgeVec m, (∀ i, 0 ≤ w i) →
    (∑ e, w (label e)) ≤ ∑ e, (T.usage e : ℝ) * w e
  glue : ∀ U : ∀ i, Finset (Fin (ne i)), (∀ i, U i ∈ (H i).trees) →
    ∃ W ∈ G.faceBases x, ∀ w : EdgeVec m, (∀ i, 0 ≤ w i) →
      (∑ e ∈ W, w e) ≤ ∑ i, ∑ e ∈ U i, w (label ⟨i,e⟩)

namespace Pool
variable (P : Pool T)
abbrev Edge := Σ i, Fin (P.ne i)
def group (i : Fin P.q) : Finset P.Edge := univ.filter fun e => e.1 = i
def selected (keep : Finset P.Edge) (i : Fin P.q) : Finset (Fin (P.ne i)) :=
  univ.filter fun e => (⟨i,e⟩ : P.Edge) ∈ keep

def Strength (q : ℝ) : Prop :=
  ∀ i k (part : Fin (P.nv i + 1) → Fin (k+1)), Function.Surjective part →
    q * k ≤ (((P.H i).crossing part).card : ℝ)

theorem retained (keep : Finset P.Edge) {B : ℕ}
    (hd : ∀ i, (((P.group i) \ keep).card : ℝ) ≤ 2 * (B : ℝ))
    (hs : P.Strength (b+2*(B:ℝ))) (i : Fin P.q) (k : ℕ)
    (part : Fin (P.nv i+1) → Fin (k+1)) (hp : Function.Surjective part) :
    b * k ≤ ∑ e ∈ (P.H i).crossing part, mark (P.selected keep i) e := by
  let F := (P.H i).crossing part
  rw [sum_mark,inter_comm]
  by_cases hk : k = 0
  · simp [hk]
  have hc : (F \ P.selected keep i).card ≤ (P.group i \ keep).card := by
    refine card_le_card_of_injOn (fun e => (⟨i,e⟩ : P.Edge)) ?_ ?_
    · simp [Set.MapsTo,group,selected]
    · intro e _ f _ he
      cases he
      rfl
  have ha : (b+2*B)*k ≤ F.card := by exact_mod_cast hs i k part hp
  have hb : (P.group i \ keep).card ≤ 2*B := by exact_mod_cast hd i
  have hB : 2*B ≤ 2*B*k := Nat.le_mul_of_pos_right _ (by omega)
  have := card_sdiff_add_card_inter F (P.selected keep i)
  rw [add_mul] at ha
  change _ ≤ (F ∩ _).card
  omega

theorem trim (nw : TreePackingTheorem) (keep : Finset P.Edge) {B : ℕ}
    (hd : ∀ i, (((P.group i) \ keep).card : ℝ) ≤ 2 * (B : ℝ))
    (hs : P.Strength (b+2*(B:ℝ))) :
    ∃ Q : Bundle T b, Q.q = P.q ∧ ∀ e, ∃ f ∈ keep, Q.label e = P.label f := by
  choose U hu hcap using fun i => nw (P.H i) _ b (P.retained keep hd hs i)
  choose k f hf hpack using fun i => trim_to_packing (P.H i) (P.selected keep i) (U i) (hu i) (hcap i)
  let incl : (Σ i, Fin (k i)) → P.Edge := fun e => ⟨e.1,f e.1 e.2⟩
  have hinj : Function.Injective incl := by
    rintro ⟨i,e⟩ ⟨j,d⟩ he
    simp [incl] at he
    obtain ⟨rfl,h⟩ := he
    exact congrArg (Sigma.mk i) ((f i).injective (eq_of_heq h))
  refine ⟨⟨P.q,P.nv,k,fun i => (P.H i).restrict (f i),P.label ∘ incl,hpack,?_,?_⟩,rfl,?_⟩
  · intro w hw
    refine le_trans ?_ (P.subset w hw)
    exact sum_le_sum_of_injOn incl hinj.injOn (Finset.subset_univ _)
      (fun _ _ => le_rfl) (fun _ _ _ => hw _)
  · intro W hw
    obtain ⟨V,hv,hh⟩ := P.glue (fun i => (W i).map (f i))
      (fun i => ((P.H i).tree_restrict (f i) (W i)).mp (hw i))
    refine ⟨V,hv,fun w hn => (hh w hn).trans ?_⟩
    simp [sum_map,incl]
  · rintro ⟨i,e⟩
    exact ⟨⟨i,f i e⟩,(mem_filter.mp (hf i e)).2,rfl⟩

end Pool
end ThinTrees

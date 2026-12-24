module

public import ThinTrees.LightSpanner

@[expose] public section

/-!
# The greedy spanner and its distance certificates

Process the edges in increasing order of weight, with an injective tie
breaker. Section 12.2 of Le–Solomon, equation (65), uses the same test to
separate redundant edges from the ones to take. Here every nonredundant
edge can be kept, so we run the test directly on the original graph with
the spanning subgraph present from the start.

A distance function just before insertion certifies the gap. Distances
are infima of lengths of routes in the current subgraph. The strict gap
between the two stretch parameters avoids needing a shortest route.
-/

noncomputable section
namespace ThinTrees.LS
open Finset
open scoped Classical

variable {V E : Type} {G : Light.Network V E} {B F J : Finset E} {a b : V} {s : ℝ}

private lemma enlarge (p : G.Route F a b s) (h : F ⊆ J) : G.Route J a b s := by
  induction p with
  | nil => exact .nil _
  | cons he hj _ ih => exact .cons (h he) hj ih

private lemma length_nonneg (hs : G.Simple) (hF : F ⊆ G.edges)
    (p : G.Route F a b s) : 0 ≤ s := by
  induction p with
  | nil => exact le_rfl
  | cons he _ _ ih => exact add_nonneg (hs.positive _ (hF he)).le ih

/-- Keep the suffix after the last use of an edge, if it occurs. -/
private lemma after_last {e : E} {x y : V} (hxy : G.joins e x y)
    (p : G.Route F a b s) :
    (∃ t, G.Route (F.erase e) a b t) ∨
      (∃ t, G.Route (F.erase e) x b t) ∨ (∃ t, G.Route (F.erase e) y b t) := by
  induction p with
  | nil => exact .inl ⟨_, .nil _⟩
  | @cons f u v w r hf hj _ ih =>
    rcases ih with ⟨t, ht⟩ | h
    · by_cases h : f = e
      · subst f
        have hv : v = x ∨ v = y := by
          rcases hj with ⟨_, h⟩ | ⟨h, _⟩ <;> rcases hxy with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
            first | exact Or.inl (h.symm.trans h₁) | exact Or.inl (h.symm.trans h₂)
                  | exact Or.inr (h.symm.trans h₁) | exact Or.inr (h.symm.trans h₂)
        rcases hv with rfl | rfl
        · exact .inr (.inl ⟨t, ht⟩)
        · exact .inr (.inr ⟨t, ht⟩)
      exact .inl ⟨_, .cons (mem_erase.mpr ⟨h, hf⟩) hj ht⟩
    exact .inr h

/-- The oscillation of an edgewise Lipschitz function on a connected
subgraph is bounded by the sum of its edge weights, counting each once. -/
private lemma oscillation (hs : G.Simple) (hF : F ⊆ G.edges) (f : V → ℝ)
    (h : ∀ e ∈ F, |f (G.src e) - f (G.dst e)| ≤ G.weight e)
    (p : G.Route F a b s) : |f a - f b| ≤ ∑ e ∈ F, G.weight e := by
  induction F using Finset.strongInductionOn generalizing a s with
  | _ F ih =>
    cases p with
    | nil =>
      rw [sub_self, abs_zero]
      exact sum_nonneg fun _ he => (hs.positive _ (hF he)).le
    | @cons e u v w r he hj rest =>
      have h' := fun {x : V} {t : ℝ} (q : G.Route (F.erase e) x b t) =>
        ih _ (erase_ssubset he) ((erase_subset _ _).trans hF)
          (fun j hj => h j (mem_of_mem_erase hj)) q
      have hv : |f a - f v| ≤ G.weight e := by
        have hf := h e he
        rcases hj with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        · rwa [h₁, h₂] at hf
        · rwa [h₁, h₂, abs_sub_comm] at hf
      rw [← sum_erase_add F G.weight he, add_comm]
      have hr : (∃ t, G.Route (F.erase e) v b t) ∨ (∃ t, G.Route (F.erase e) a b t) := by
        rcases after_last hj rest with h₀ | h₀ | h₀
        · exact .inl h₀
        · exact .inr h₀
        · exact .inl h₀
      rcases hr with ⟨_, q⟩ | ⟨_, q⟩
      · exact (abs_sub_le (f a) (f v) (f b)).trans (add_le_add hv (h' q))
      · exact (h' q).trans (le_add_of_nonneg_left (hs.positive _ (hF he)).le)

private def distance (G : Light.Network V E) (F : Finset E) (a b : V) : ℝ :=
  sInf {s | G.Route F a b s}

private lemma lengths_bdd (hs : G.Simple) (hF : F ⊆ G.edges) (x y : V) :
    BddBelow {s | G.Route F x y s} :=
  ⟨0, fun _ p => length_nonneg hs hF p⟩

private lemma distance_self (hs : G.Simple) (hF : F ⊆ G.edges) (x : V) :
    distance G F x x = 0 := by
  have h : 0 ∈ {s | G.Route F x x s} := Light.Network.Route.nil x
  exact le_antisymm (csInf_le (lengths_bdd hs hF x x) h)
    (le_csInf ⟨0, h⟩ (fun _ p => length_nonneg hs hF p))

private lemma distance_lip (hs : G.Simple) (hF : G.Spanning F) (ha : a ∈ G.vertices)
    (e : E) (he : e ∈ F) :
    |distance G F a (G.src e) - distance G F a (G.dst e)| ≤ G.weight e := by
  have h {x y : V} (hy : y ∈ G.vertices) (hj : G.joins e y x) :
      distance G F a x - distance G F a y ≤ G.weight e := by
    have hne : {s | G.Route F a y s}.Nonempty := hF.2 a ha y hy
    rw [sub_le_comm]
    apply le_csInf hne
    intro s p
    have hop : G.Route F y x (G.weight e) := by
      simpa using (Light.Network.Route.cons he hj (Light.Network.Route.nil x))
    have hle := csInf_le (lengths_bdd hs hF.1 a x)
      (show s + G.weight e ∈ {t | G.Route F a x t} from Light.Network.Route.append p hop)
    exact sub_le_iff_le_add.mpr hle
  obtain ⟨hu, hv⟩ := hs.ends e (hF.1 he)
  exact abs_sub_le_iff.mpr ⟨h hv (.inr ⟨rfl, rfl⟩), h hu (.inl ⟨rfl, rfl⟩)⟩

/-- Detect short routes by testing all edgewise Lipschitz functions. -/
theorem route_of_tests (hs : G.Simple) (hb : G.Spanning B)
    (ha : a ∈ G.vertices) (hbv : b ∈ G.vertices) {r t : ℝ} (hrt : r < t)
    (h : ∀ f : V → ℝ, (∀ e ∈ G.edges, |f (G.src e) - f (G.dst e)| ≤ G.weight e) →
      |f a - f b| ≤ r) : ∃ s, G.Route G.edges a b s ∧ s ≤ t := by
  have hg : G.Spanning G.edges := by
    refine ⟨Subset.refl _, fun x hx y hy => ?_⟩
    obtain ⟨s, p⟩ := hb.2 x hx y hy
    exact ⟨s, enlarge p hb.1⟩
  have hd := h (distance G G.edges a) (distance_lip hs hg ha)
  rw [distance_self hs hg.1, zero_sub, abs_neg] at hd
  have hl : distance G G.edges a b < t := (le_abs_self _).trans_lt (hd.trans_lt hrt)
  obtain ⟨s, p, hst⟩ := exists_lt_of_csInf_lt
    (show {s | G.Route G.edges a b s}.Nonempty from hg.2 a ha b hbv) hl
  exact ⟨s, p, hst.le⟩

private def test (G : Light.Network V E) (f : V → ℝ) (e : E) : Prop :=
  |f (G.src e) - f (G.dst e)| ≤ G.weight e

/-- The induction step processes a heaviest edge last, so its insertion
cannot invalidate any earlier certificate. -/
private theorem greedy_aux (hs : G.Simple) (hb : G.Spanning B)
    {δ : ℝ} (hd : 0 < δ) (key : E → Lex (ℝ × ℕ))
    (S : Finset E) (hS : S ⊆ G.edges) :
    ∃ F ⊆ S,
      (∀ e ∈ F, ∃ f : V → ℝ,
        (1+δ/2)*G.weight e ≤ |f (G.src e) - f (G.dst e)| ∧
        (∀ j ∈ B, test G f j) ∧ (∀ j ∈ F, key j < key e → test G f j)) ∧
      (∀ e ∈ S, ∃ s, G.Route (B ∪ F) (G.src e) (G.dst e) s ∧ s ≤ (1+δ)*G.weight e) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hn
    · exact ⟨∅, Subset.refl _, by simp⟩
    obtain ⟨e, he, hmax⟩ := S.exists_max_image key hn
    obtain ⟨F, hF, htests, hpaths⟩ :=
      ih (S.erase e) (erase_ssubset he) ((erase_subset e S).trans hS)
    have hf : F ⊆ S := hF.trans (erase_subset e S)
    by_cases hshort : ∃ s, G.Route (B ∪ F) (G.src e) (G.dst e) s ∧ s ≤ (1+δ)*G.weight e
    · refine ⟨F, hf, htests, fun j hj => ?_⟩
      by_cases h : j = e
      · exact h ▸ hshort
      exact hpaths j (mem_erase.mpr ⟨h,hj⟩)
    have hconn : G.Spanning (B ∪ F) := by
      refine ⟨union_subset hb.1 (hf.trans hS), fun a ha b hb' => ?_⟩
      obtain ⟨s, p⟩ := hb.2 a ha b hb'
      exact ⟨s, enlarge p subset_union_left⟩
    obtain ⟨hu,hv⟩ := hs.ends e (hS he)
    have hp := hs.positive e (hS he)
    refine ⟨insert e F, insert_subset he hf, ?_, ?_⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl | hiF
      · let f := distance G (B ∪ F) (G.src i)
        have hgap : (1+δ/2)*G.weight i ≤ f (G.dst i) := by
          apply le_csInf (show {s | G.Route (B ∪ F) (G.src i) (G.dst i) s}.Nonempty
            from hconn.2 _ hu _ hv)
          intro s p
          have hgt : (1+δ)*G.weight i < s := lt_of_not_ge fun h => hshort ⟨s,p,h⟩
          exact (mul_le_mul_of_nonneg_right (by linarith : 1+δ/2 ≤ 1+δ) hp.le).trans hgt.le
        have hl : ∀ j ∈ B ∪ F, test G f j := distance_lip hs hconn hu
        refine ⟨f, ?_, fun j hj => hl j (mem_union_left _ hj), fun j hj hji => ?_⟩
        · have hz : f (G.src i) = 0 := distance_self hs hconn.1 _
          rw [hz, zero_sub, abs_neg]
          exact hgap.trans (le_abs_self _)
        · exact hl j (mem_union_right _ ((mem_insert.mp hj).resolve_left
            fun h => (ne_of_lt hji) (congrArg key h)))
      · obtain ⟨f, hgap, ht, ht'⟩ := htests i hiF
        refine ⟨f,hgap,ht,fun j hj hji => ?_⟩
        rcases mem_insert.mp hj with rfl | hj
        · exact (not_lt_of_ge (hmax i (hf hiF)) hji).elim
        exact ht' j hj hji
    · intro j hj
      by_cases h : j = e
      · subst j
        have p : G.Route (B ∪ insert e F) (G.src e) (G.dst e) (G.weight e) := by
          simpa using (Light.Network.Route.cons
            (mem_union_right B (mem_insert_self e F))
            (show G.joins e (G.src e) (G.dst e) from .inl ⟨rfl,rfl⟩)
            (Light.Network.Route.nil (G.dst e)))
        exact ⟨_,p,le_mul_of_one_le_left hp.le (by linarith)⟩
      obtain ⟨s, p, ht⟩ := hpaths j (mem_erase.mpr ⟨h,hj⟩)
      exact ⟨s, enlarge p (union_subset_union (Subset.refl _) (subset_insert _ _)), ht⟩

/-- The selected edges have a stretch certificate in the final graph
and a distance witness for each graph immediately before insertion. -/
theorem greedy (hs : G.Simple) (hb : G.Spanning B) {δ : ℝ} (hd : 0 < δ) :
    ∃ (F : Finset E) (g : E → V → ℝ) (rank : E → ℕ), F ⊆ G.edges ∧
      (∀ e ∈ F, G.weight e ≤ (∑ f ∈ B, G.weight f)) ∧
      (∀ e ∈ F, (1+δ/2)*G.weight e ≤ |g e (G.src e) - g e (G.dst e)|) ∧
      (∀ e ∈ F, ∀ f ∈ B, |g e (G.src f) - g e (G.dst f)| ≤ G.weight f) ∧
      (∀ e ∈ F, ∀ f ∈ F, G.weight f < G.weight e ∨
        (G.weight f = G.weight e ∧ rank f < rank e) →
          |g e (G.src f) - g e (G.dst f)| ≤ G.weight f) ∧
      Set.InjOn rank ↑F ∧
      (∀ e ∈ G.edges, ∃ s, G.Route (B ∪ F) (G.src e) (G.dst e) s ∧ s ≤ (1+δ)*G.weight e) := by
  obtain ⟨rank, hinj⟩ := Set.countable_iff_exists_injOn.mp G.edges.finite_toSet.countable
  let key := fun e => toLex (G.weight e, rank e)
  obtain ⟨F, hf, ht, hp⟩ := greedy_aux hs hb hd key G.edges (Subset.refl _)
  choose! g hg using ht
  refine ⟨F, g, rank, hf, ?_, fun e he => (hg e he).1, fun e he => (hg e he).2.1,
    ?_, hinj.mono hf, hp⟩
  · intro e he
    obtain ⟨hu, hv⟩ := hs.ends e (hf he)
    obtain ⟨s,p⟩ := hb.2 _ hu _ hv
    exact (le_mul_of_one_le_left (hs.positive e (hf he)).le
      (show 1 ≤ 1+δ/2 by linarith)).trans
      ((hg e he).1.trans (oscillation hs hb.1 (g e) (hg e he).2.1 p))
  · intro e he f hfe hkey
    exact (hg e he).2.2 f hfe (Prod.Lex.lt_iff.mpr hkey)

end ThinTrees.LS

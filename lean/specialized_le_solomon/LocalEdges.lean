module

public import specialized_le_solomon.LocalCount
public import specialized_le_solomon.LocalPath

@[expose] public section

/-! Greedy edges can be used in either direction. Small diameter at
old cells rules out loops and parallel selected edges between cells. -/

noncomputable section
namespace ThinTrees.LS.Local
open Finset
open scoped Classical

variable {X I E : Type} {P : Space X} {b : Band P E}
  {c : I → Set X} {s p : Finset I} {m u : I → ℝ} {x y : X} {i j k : I}
  {F : Finset E} {e f : E}

def Ends (b : Band P E) (c : I → Set X) (e : E) (i j : I) : Prop :=
  (b.a e ∈ c i ∧ b.b e ∈ c j) ∨ (b.b e ∈ c i ∧ b.a e ∈ c j)

theorem Ends.symm (h : Ends b c e i j) : Ends b c e j i :=
  h.elim (fun h => .inr h.symm) (fun h => .inl h.symm)

theorem Ends.points (h : Ends b c e i j) (he : e ∈ b.edges) :
    ∃ x ∈ c i, ∃ y ∈ c j, P.near x y (b.w e) ∧
      ∀ g : X → ℝ, |g x - g y| = |g (b.a e) - g (b.b e)| := by
  rcases h with ⟨ha,hb⟩|⟨hb,ha⟩
  · exact ⟨_,ha,_,hb,b.short e he,fun _ => rfl⟩
  · exact ⟨_,hb,_,ha,P.symm (b.short e he),fun _ => abs_sub_comm ..⟩

theorem Ends.distinct (h : Ends b c e i j) (he : e ∈ b.edges)
    (hi : P.Small (c i) (4*b.μ)) : i ≠ j := by
  rintro rfl
  obtain ⟨x,hx,y,hy,_,hh⟩ := h.points he
  have hgap := b.gap e he
  rw [← hh] at hgap
  linarith [b.lip e he (hi x hx y hy) (by linarith [b.ratio,b.pos]),
    b.pos,b.ratio,(b.wt e he).1]

/-- To reach the later edge use one old cell and an earlier edge.
The right endpoints then have to be far apart in the test for the
later edge. -/
theorem Ends.separate (h : Ends b c e i j) (h' : Ends b c f i k)
    (he : e ∈ b.edges) (hf : f ∈ b.edges)
    (hi : P.Small (c i) (4*b.μ))
    (ho : b.w e < b.w f ∨ (b.w e = b.w f ∧ b.rank e < b.rank f)) :
    ∃ y ∈ c j, ∃ z ∈ c k, b.w f + 12*b.μ ≤ b.w e + |b.g f y - b.g f z| := by
  obtain ⟨a,ha,y,hy,_,heq⟩ := h.points he
  obtain ⟨a',ha',z,hz,_,hfq⟩ := h'.points hf
  have hgap := b.gap f hf
  have hbe := b.before f hf e he ho
  rw [← heq] at hbe
  rw [← hfq] at hgap
  have h1 := b.lip f hf (hi a' ha' a ha) (by linarith [b.pos,b.ratio])
  refine ⟨_,hy,_,hz,?_⟩
  linarith [abs_sub_le (b.g f a') (b.g f a) (b.g f z),
    abs_sub_le (b.g f a) (b.g f y) (b.g f z)]

theorem Ends.unique (h : Ends b c e i j) (h' : Ends b c f i j)
    (he : e ∈ b.edges) (hf : f ∈ b.edges)
    (hi : P.Small (c i) (4*b.μ)) (hj : P.Small (c j) (4*b.μ)) : e = f := by
  have aux : ∀ {g q : E}, Ends b c g i j → Ends b c q i j →
      g ∈ b.edges → q ∈ b.edges →
      (b.w g < b.w q ∨ (b.w g = b.w q ∧ b.rank g < b.rank q)) → False := by
    intro g q hg hq hg' hq' ho
    obtain ⟨y,hy,z,hz,hs⟩ := hg.separate hq hg' hq' hi ho
    have hle : b.w g ≤ b.w q := ho.elim LT.lt.le (fun h => h.1.le)
    linarith [b.lip q hq' (hj y hy z hz) (by linarith [b.ratio,b.pos]),b.pos]
  rcases lt_trichotomy (b.w e) (b.w f) with ho|ho|ho
  · exact (aux h h' he hf (.inl ho)).elim
  · rcases lt_trichotomy (b.rank e) (b.rank f) with hlt|heq|hgt
    · exact (aux h h' he hf (.inr ⟨ho,hlt⟩)).elim
    · exact b.inj he hf heq
    · exact (aux h' h hf he (.inr ⟨ho.symm,hgt⟩)).elim
  · exact (aux h' h hf he (.inl ho)).elim

theorem incidence_card (hf : F ⊆ b.edges) (hi : P.Small (c i) (4*b.μ))
    (hs : ∀ j ∈ s, P.Small (c j) (4*b.μ))
    (he : ∀ e ∈ F, ∃ j ∈ s, Ends b c e i j) : F.card ≤ s.card := by
  have : Nonempty I := ⟨i⟩
  choose! r hr hw using he
  refine card_le_card_of_injOn r (fun e he => hr e he) ?_
  intro e he f hfe h
  exact (hw e he).unique (show Ends b c f i (r e) by rw [h]; exact hw f hfe)
    (hf he) (hf hfe) hi (hs _ (hr e he))

theorem edges_card (hf : F ⊆ b.edges)
    (hs : ∀ j ∈ s, P.Small (c j) (4*b.μ))
    (he : ∀ e ∈ F, b.a e ∈ cells s c ∧ b.b e ∈ cells s c) :
    (F.card : ℝ) ≤ (s.card : ℝ)*s.card := by
  have h := count_cover F s (fun i => F.filter fun e => ∃ j ∈ s, Ends b c e i j)
    (μ := 1) (Δ := s.card) (by norm_num) (fun e he' => by
      obtain ⟨⟨i,hi,ha⟩,j,hj,hb⟩ := he e he'
      exact ⟨i,hi,mem_filter.mpr ⟨he',j,hj,.inl ⟨ha,hb⟩⟩⟩)
    (fun i hi => by
      rw [mul_one, Nat.cast_le]
      exact incidence_card ((filter_subset ..).trans hf) (hs i hi) hs
        (fun e he => (mem_filter.mp he).2))
  simpa using h

end ThinTrees.LS.Local

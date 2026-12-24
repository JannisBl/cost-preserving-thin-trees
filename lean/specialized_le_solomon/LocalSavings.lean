module

public import specialized_le_solomon.LocalEdges

@[expose] public section

/-! The drop in potential along a chain pays for the selected edges
with both endpoints on the chain. -/

noncomputable section
namespace ThinTrees.LS.Local
open Finset
open scoped Classical

variable {X I E : Type} {P : Space X} {b : Band P E}
  {c : I → Set X} {p : Finset I} {m u : I → ℝ} {x y : X} {i j k l : I}
  {F : Finset E} {e f : E} {R : ℝ}

theorem Chain.saving (h : Chain b c m x p u l)
    (hm : ∀ k ∈ p, b.μ ≤ m k ∧ m k ≤ 4*b.μ)
    (hy : y ∈ c l) (hxy : ¬P.near x y R)
    (hi : i ∈ p) (hj : j ∈ p) (hij : u i ≤ u j)
    (he : e ∈ b.edges) (he' : Ends b c e i j) :
    b.μ ≤ u j - u i - b.w e - 4*b.μ ∧
      u j - u i - b.w e - 4*b.μ ≤ (∑ a ∈ p, m a) - R := by
  obtain ⟨a,ha,d,hd,hshort,hab⟩ := he'.points he
  constructor
  · have hlo := b.gap e he
    rw [← hab] at hlo
    have hseg := (h.segment i hi j hj hij a ha d hd).2 e he
    linarith [b.pos, (hm j hj).2]
  · have hleft := (h.from_start i hi a ha).1
    have hright := (h.segment j hj l h.last
      (h.before_last (fun k hk => (hm _ hk).1) hj) d hd y hy).1
    have hlen := P.tri (P.tri hleft hshort) hright
    have hlt := lt_of_not_ge (fun hle => hxy (P.mono hlen hle))
    linarith [h.finish,(hm i hi).2]

theorem Chain.separation (h : Chain b c m x p u l)
    (hm : ∀ k ∈ p, b.μ ≤ m k ∧ m k ≤ 4*b.μ)
    (hd : ∀ k ∈ p, P.Small (c k) (4*b.μ))
    (hi : i ∈ p) (hj : j ∈ p) (hk : k ∈ p) (hjk : u j ≤ u k)
    (he : e ∈ b.edges) (he' : Ends b c e i j)
    (hf : f ∈ b.edges) (hf' : Ends b c f i k) (hne : e ≠ f) :
    (u j - u i - b.w e - 4*b.μ) + b.μ ≤ u k - u i - b.w f - 4*b.μ := by
  rcases lt_or_ge (b.w e) (b.w f) with hlt|hle
  · obtain ⟨v,hv,w,hw,hs⟩ := he'.separate hf' he hf (hd _ hi) (.inl hlt)
    have hseg := (h.segment j hj k hk hjk v hv w hw).2 f hf
    linarith [b.pos,(hm k hk).2]
  · have hne' : j ≠ k := by
      rintro rfl
      exact hne (he'.unique hf' he hf (hd _ hi) (hd _ hj))
    rcases h.split j hj k hk hne' with h'|h'
    · linarith [(hm j hj).1]
    · linarith [b.pos,(hm k hk).1]

theorem Chain.from_one (h : Chain b c m x p u l)
    (hm : ∀ k ∈ p, b.μ ≤ m k ∧ m k ≤ 4*b.μ)
    (hd : ∀ k ∈ p, P.Small (c k) (4*b.μ))
    (hy : y ∈ c l) (hxy : ¬P.near x y R)
    (hi : i ∈ p) (hf : F ⊆ b.edges)
    (he : ∀ e ∈ F, ∃ j ∈ p, u i ≤ u j ∧ Ends b c e i j) :
    F.card * b.μ ≤ (∑ a ∈ p, m a) - R := by
  have : Nonempty I := ⟨i⟩
  choose! r hr hr' hw using he
  have hnear := (h.from_start _ h.last y hy).1
  rw [h.finish] at hnear
  have hlt := lt_of_not_ge (fun hle => hxy (P.mono hnear hle))
  refine count_separated F (fun e => u (r e) - u i - b.w e - 4*b.μ)
    b.pos (sub_nonneg.mpr hlt.le) ?_ ?_
  · exact fun e he => h.saving hm hy hxy hi (hr e he) (hr' e he) (hf he) (hw e he)
  · intro e he f hfe hne
    rcases le_total (u (r e)) (u (r f)) with h'|h'
    · exact .inl (h.separation hm hd hi (hr e he) (hr f hfe) h'
        (hf he) (hw e he) (hf hfe) (hw f hfe) hne)
    · exact .inr (h.separation hm hd hi (hr f hfe) (hr e he) h'
        (hf hfe) (hw f hfe) (hf he) (hw e he) hne.symm)

theorem Chain.on_path (h : Chain b c m x p u l)
    (hm : ∀ k ∈ p, b.μ ≤ m k ∧ m k ≤ 4*b.μ)
    (hd : ∀ k ∈ p, P.Small (c k) (4*b.μ))
    (hy : y ∈ c l) (hxy : ¬P.near x y R)
    (hf : F ⊆ b.edges)
    (he : ∀ e ∈ F, b.a e ∈ cells p c ∧ b.b e ∈ cells p c) :
    F.card * b.μ ≤ p.card * ((∑ a ∈ p, m a) - R) := by
  refine count_cover F p (fun i => F.filter fun e => ∃ j ∈ p, u i ≤ u j ∧ Ends b c e i j)
    b.pos.le ?_ ?_
  · intro e he'
    obtain ⟨⟨i,hi,ha⟩,j,hj,hb⟩ := he e he'
    rcases le_total (u i) (u j) with h'|h'
    · exact ⟨i,hi,mem_filter.mpr ⟨he',j,hj,h',.inl ⟨ha,hb⟩⟩⟩
    · exact ⟨j,hj,mem_filter.mpr ⟨he',i,hi,h',.inr ⟨hb,ha⟩⟩⟩
  · intro i hi
    exact h.from_one hm hd hy hxy hi ((filter_subset ..).trans hf)
      (fun e he => (mem_filter.mp he).2)

end ThinTrees.LS.Local

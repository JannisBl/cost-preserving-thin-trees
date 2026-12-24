module

public import ThinTrees.LightLifting

@[expose] public section

/-! # The light-spanner input to the multiscale argument in Section 3.3 -/

noncomputable section
namespace ThinTrees
open Chords.Data Finset
open scoped Classical

/-- Contract the ties, make the equal-length subdivisions, apply the specialized
light-spanner theorem, and retain precisely the chord labels from its output.
No size bound on the auxiliary subdivided graph is needed. -/
theorem LightSpanner.input (ls : LightSpanner) : SpannerInput := by
  obtain ⟨D,d,hD,hls⟩ := ls
  refine ⟨D,d,hD,?_⟩
  intro V E inst x ord hJ _ hn hsym hclean ξ hξ _ ζ χ hζ hsmall hχ horacle
  obtain ⟨e,_⟩ := hJ
  have hne : (univ : Finset V).Nonempty := ⟨x.left e,mem_univ _⟩
  obtain ⟨a,_,ha⟩ := exists_min_image univ (fun i => (ord i).val) hne
  obtain ⟨b,_,hb⟩ := exists_max_image univ (fun i => (ord i).val) hne
  let P : Road x ord ξ := ⟨a,b,fun i => ha i (mem_univ _),fun i => hb i (mem_univ _),
    hn,hsym,hclean,hξ⟩
  obtain ⟨F,hf,hw,hs⟩ := hls _ _ P.net P.simple P.base P.spanning ζ χ
    hζ hsmall hχ (P.sources horacle)
  rw [P.base_weight] at hw
  refine ⟨F.toLeft,P.chords_subset hf,(P.chord_weight F).trans hw,fun i hi => ?_⟩
  obtain ⟨s,hp,hp'⟩ := hs (.inl i) (inl_mem_disjSum.mpr hi)
  obtain ⟨r,hr,hr'⟩ := P.lift (a := x.left i) (b := x.right i) hf hp
  exact ⟨r,hr,hr'.trans hp'⟩

end ThinTrees

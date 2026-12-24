module

public import ThinTrees.SiteForestTransfer
public import ThinTrees.SiteDenseRate

@[expose] public section

/-! # Retaining a maximum union of forests in a quotient, Section 2.1 -/

namespace ThinTrees.PackingAlgorithm.Partial
open Finset UnionRank

variable {n m b t K : ℕ} {G : Graph (n+1) m} {S : Finset (Fin m)}
    (o : Optimizer m t 1 K)

lemma target_size (hg : G.trees.Nonempty) :
    target o G (empty m b) (mark S) =
      let F := best o G (empty m b) (mark S)
      b * baseRank G.trees F + (S \ F).card := by
  rw [target_eq o hg]
  let F := best o G (empty m b) (mark S)
  have he : outside (mark S) F = (S \ F).card := by
    unfold outside
    rw [show (∑ e, if e ∈ F then 0 else mark S e) = ∑ e ∈ Fᶜ, mark S e by
      rw [show Fᶜ = univ.filter (fun e ↦ e ∉ F) by ext; simp, sum_filter]; simp]
    rw [sum_mark,sdiff_eq_inter_compl]
  simp only [UnionRank.value,total,empty_union,empty,sum_const,card_univ,
    Fintype.card_fin,smul_eq_mul]
  exact congrArg (_+·) he

def keep (G : Graph (n+1) m) (b : ℕ) (S : Finset (Fin m)) :=
  let out := pack o G b (mark S)
  (univ.biUnion out.1,out.2)

theorem maximum (hg : G.trees.Nonempty) (hb : b ≤ t) (hb' : 0 < b) (S : Finset (Fin m)) :
    let A := keep o G b S
    let F := best o G (empty m b) (mark S)
    A.1 ⊆ S ∧ UnionOf G.trees b A.1 ∧
      A.1.card = b * baseRank G.trees F + (S \ F).card ∧
      A.2 ≤ quota m t K ∧
      ∀ E ⊆ S, UnionOf G.trees b E → E.card ≤ A.1.card := by
  have hc (e) : mark S e ≤ 1 := by unfold mark; split <;> omega
  have hsize : ∑ e, mark S e ≤ m := by
    rw [sum_mark,inter_univ]
    simpa using card_le_univ S
  obtain ⟨hV,hle,hz,hq⟩ := pack_spec o hg hb hb' hc hsize
  let F := best o G (empty m b) (mark S)
  let V := (pack o G b (mark S)).1
  let A := univ.biUnion V
  have hge (e) (he : e ∈ A) : 1 ≤ ∑ j, mark (V j) e := by
    obtain ⟨i,hi,h⟩ := mem_biUnion.mp he
    simpa [mark,h] using (single_le_sum (f := fun j => mark (V j) e) (fun _ _ => Nat.zero_le _) hi)
  have hsub : A ⊆ S := by
    intro e he
    by_contra h
    have := (hge e he).trans (hle e)
    simp [mark,h] at this
  have he (e) : ∑ j, mark (V j) e = mark A e := by
    by_cases h : e ∈ A
    · have h' := hsub h
      simpa [mark,h,h'] using le_antisymm (hle e) (show mark S e ≤ ∑ j, mark (V j) e by
        simpa only [mark,ite_eq_left h'] using hge _ h)
    have hn (i) : e ∉ V i := fun he => h (mem_biUnion.mpr ⟨i,mem_univ _,he⟩)
    simp [mark,h,hn]
  have hA : UnionOf G.trees b A := ⟨V,hV,he⟩
  have heq : A.card = ∑ i, (V i).card := by
    calc
      _ = ∑ e, mark A e := by rw [sum_mark,inter_univ]
      _ = ∑ e, ∑ i, mark (V i) e := sum_congr rfl fun e _ => (he e).symm
      _ = _ := by rw [sum_comm]; simp only [sum_mark,inter_univ]
  have hl := (target_size o hg (S := S) (b := b)).ge.trans (hz.trans heq.ge)
  exact ⟨hsub,hA,le_antisymm (hA.upper hsub F) hl,hq.trans (by unfold quota; gcongr),
    fun E he hu => (hu.upper he F).trans hl⟩

end ThinTrees.PackingAlgorithm.Partial

namespace ThinTrees.Site.DenseSearch
open Finset UnionRank PackingAlgorithm

variable {n m t r K : ℕ} {p : Price} {q : ℝ} {H : Graph (r+1) m}
    {S : Finset (Fin m)} (o : Optimizer m t 1 K)

def Price.ceil (p : Price) := ⌈(p.num:ℚ)/p.den⌉₊

theorem Tracks.ceil (h : Tracks p n t r q) : p.ceil = ⌈q⌉₊ := by
  have qp : (↑((p.num:ℚ)/p.den) : ℝ) = q := by
    push_cast
    rw [← h.eq,mul_comm]
    exact mul_div_cancel_right₀ q (by exact_mod_cast h.pos.ne')
  unfold Price.ceil
  rw [← qp]
  apply le_antisymm
  · apply Nat.ceil_le.mpr
    exact_mod_cast Nat.le_ceil (↑((p.num:ℚ)/p.den) : ℝ)
  · apply Nat.ceil_le.mpr
    exact_mod_cast Nat.le_ceil ((p.num:ℚ)/p.den)

theorem sparse (hr : Tracks p n t r q) (hpos : 0 < q) (hs : H.StrongOn S q) :
    let A := Partial.keep o H p.ceil S
    A.1 ⊆ S ∧ H.StrongOn A.1 q ∧
      (∀ Y, (H.inside Y ∩ A.1).card ≤ t * (Y.card - 1)) ∧
      A.2 ≤ Partial.quota m t K := by
  rw [hr.ceil]
  have hb := hs.trees_nonempty hpos
  have hu := Nat.ceil_le.mpr hr.rate.upper
  obtain ⟨ha,hf,he,hk,_⟩ := Partial.maximum o hb hu (Nat.ceil_pos.mpr hpos) S
  refine ⟨ha,hs.retains hpos (Nat.le_ceil _) ha hf he,fun Y => ?_,hk⟩
  rw [inter_comm]
  exact (hf.rank _).trans (Nat.mul_le_mul hu (Graph.inside_rank hb Y))

end ThinTrees.Site.DenseSearch

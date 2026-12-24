module

public import specialized_le_solomon.Profiles
public import specialized_le_solomon.Parts

@[expose] public section

/-! # A connected cover at arbitrarily small scale

Subdivide every spanning edge into the same number of pieces. A cell
consists of the two ends of a piece. Consecutive cells overlap at the
interpolation points, and the original endpoints connect the chains.
Each spanning edge pays exactly its own weight for all its pieces.
-/

noncomputable section
namespace ThinTrees.LS.Profile

open Finset
open scoped Classical

variable {V E : Type} {G : Light.Network V E} {B F : Finset E}
    {g : E → V → ℝ} {k : ℕ}

private theorem chain_linked {X : Type} (p : ℕ → X) (k : ℕ) :
    Linked (range k) (fun i => {p i, p (i + 1)}) := by
  apply linked_of_spread
  intro Q a ha qa step b hb
  have go : ∀ i ∈ range k, Q 0 ↔ Q i := by
    intro i hi
    induction i with
    | zero => exact Iff.rfl
    | succ i ih =>
      have h : i ∈ range k := mem_range.mpr (Nat.lt_of_succ_lt (mem_range.mp hi))
      have ht : touch (fun j => {p j, p (j+1)}) i (i+1) := ⟨p (i+1), by simp, by simp⟩
      exact (ih h).trans ⟨step _ h _ hi ht, step _ hi _ h ht.swap⟩
  exact (go b hb).mp ((go a ha).mpr qa)

private def segment (G : Light.Network V E) (g : E → V → ℝ) (k : ℕ)
    (a : E × ℕ) : Set (Profile V E) :=
  {path G g a.1 k a.2, path G g a.1 k (a.2 + 1)}

/-- A property closed under touching cells propagates along a spanning
route. Starting at any cell, it reaches a cell at every original vertex
and hence every cell. -/
private theorem propagate (hs : G.Simple) (hb : G.Spanning B) (hk : 0 < k)
    (Q : E × ℕ → Prop) (a : E × ℕ) (ha : a ∈ B ×ˢ range k) (qa : Q a)
    (step : ∀ i ∈ B ×ˢ range k, ∀ j ∈ B ×ˢ range k, touch (segment G g k) i j → Q i → Q j) :
    (∀ v ∈ G.vertices, ∃ j ∈ B ×ˢ range k, Q j ∧ pos g v ∈ segment G g k j) ∧
      ∀ j ∈ B ×ˢ range k, Q j := by
  let reached (u : V) := ∃ j ∈ B ×ˢ range k, Q j ∧ pos g u ∈ segment G g k j
  have fill {e : E} (he : e ∈ B) {i : ℕ} (hi : i ∈ range k) (h : Q (e, i)) :
      ∀ j ∈ range k, Q (e, j) :=
    (chain_linked (path G g e k) k).spread (fun j => Q (e, j)) hi h
      (fun u hu v hv => step (e, u) (mem_product.mpr ⟨he,hu⟩) (e, v) (mem_product.mpr ⟨he,hv⟩))
  have h0 : 0 ∈ range k := mem_range.mpr hk
  have ends (e : E) {u : V} (hu : G.src e = u ∨ G.dst e = u) :
      ∃ i ∈ range k, pos g u ∈ segment G g k (e, i) := by
    rcases hu with rfl | rfl
    · exact ⟨0, h0, by simp [segment]⟩
    · refine ⟨k-1, mem_range.mpr (by omega), ?_⟩
      simp [segment, Nat.sub_add_cancel hk, path_last G g e hk]
  have enter {e : E} (he : e ∈ B) {u : V} (hu : G.src e = u ∨ G.dst e = u)
      (h : reached u) : ∀ j ∈ range k, Q (e, j) := by
    obtain ⟨a, ha, qa, hpa⟩ := h
    obtain ⟨i, hi, hp⟩ := ends e hu
    exact fill he hi (step a ha (e, i) (mem_product.mpr ⟨he,hi⟩) ⟨_,hpa,hp⟩ qa)
  have follow {u v : V} {r : ℝ} (p : G.Route B u v r) : reached u → reached v := by
    induction p with
    | nil => exact id
    | @cons e u v _ _ he hj _ ih =>
      intro hu
      apply ih
      have eu : G.src e = u ∨ G.dst e = u := hj.imp And.left And.right
      have ev : G.src e = v ∨ G.dst e = v :=
        hj.elim (fun h => .inr h.2) (fun h => .inl h.1)
      obtain ⟨i, hi, hp⟩ := ends e ev
      exact ⟨(e, i), mem_product.mpr ⟨he,hi⟩, enter he eu hu i hi, hp⟩
  obtain ⟨hae, hai⟩ := mem_product.mp ha
  have hstart : reached (G.src a.1) :=
    ⟨(a.1, 0), mem_product.mpr ⟨hae,h0⟩, fill hae hai qa 0 h0, by simp [segment]⟩
  have all : ∀ v ∈ G.vertices, reached v := by
    intro v hv
    obtain ⟨_, p⟩ := hb.2 _ (hs.ends _ (hb.1 hae)).1 v hv
    exact follow p hstart
  refine ⟨all, ?_⟩
  rintro ⟨e,i⟩ hi
  obtain ⟨he, hi⟩ := mem_product.mp hi
  exact enter he (.inl rfl) (all _ (hs.ends _ (hb.1 he)).1) i hi

theorem initial (hs : G.Simple) (hb : G.Spanning B)
    (hlip : ∀ a ∈ F, ∀ e ∈ B, |g a (G.src e)-g a (G.dst e)| ≤ G.weight e)
    (hne : B.Nonempty) (T : ℝ) (ht : 0 < T) :
    ∃ (I : Type) (s : Finset I) (c : I → Set (Profile V E)) (m : I → ℝ),
      s.Nonempty ∧ Linked s c ∧ (∀ i ∈ s, (c i).Nonempty) ∧
      (∀ i ∈ s, 0 ≤ m i ∧ m i ≤ T) ∧
      (∀ i ∈ s, (space G F).Small (c i) (m i)) ∧
      (∀ v ∈ G.vertices, pos g v ∈ cells s c) ∧
      (∑ i ∈ s, m i) ≤ (∑ e ∈ B, G.weight e) := by
  have hpos : ∀ e ∈ B, 0 < G.weight e := fun e he => hs.positive e (hb.1 he)
  have hW : 0 < ∑ e ∈ B, G.weight e := sum_pos hpos hne
  obtain ⟨k, hkt⟩ := exists_nat_gt ((∑ e ∈ B, G.weight e) / T)
  have hkr : 0 < (k : ℝ) := (div_pos hW ht).trans hkt
  have hk : 0 < k := Nat.cast_pos.mp hkr
  let s := B ×ˢ range k
  have sn : s.Nonempty := hne.product (nonempty_range_iff.mpr hk.ne')
  refine ⟨E × ℕ, s, segment G g k, fun a => G.weight a.1 / k, sn, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact linked_of_spread fun Q a ha qa step => (propagate hs hb hk Q a ha qa step).2
  · exact fun a _ => ⟨path G g a.1 k a.2, by simp [segment]⟩
  · rintro ⟨e,i⟩ ha
    have he := (mem_product.mp ha).1
    refine ⟨div_nonneg (hpos e he).le hkr.le, (div_le_iff₀' hkr).mpr ?_⟩
    exact (single_le_sum (fun j hj => (hpos j hj).le) he).trans ((div_lt_iff₀ ht).mp hkt).le
  · rintro ⟨e,i⟩ ha
    have he := (mem_product.mp ha).1
    have hn := path_near hs hb hlip he hk i
    have hr : ∀ x, (space G F).near x x (G.weight e / k) :=
      fun x => (space G F).mono ((space G F).refl x) ((space G F).nonneg hn)
    intro x hx y hy
    simp only [segment, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact hr _
    · exact hn
    · exact (space G F).symm hn
    · exact hr _
  · intro v hv
    obtain ⟨a,ha⟩ := sn
    obtain ⟨j,hj,_,hvj⟩ := (propagate (g := g) hs hb hk (fun _ => True) a ha trivial
      (fun _ _ _ _ _ _ => trivial)).1 v hv
    exact ⟨j,hj,hvj⟩
  · unfold s
    rw [sum_product]
    apply le_of_eq
    apply sum_congr rfl
    intro e _
    simp only [sum_const, card_range, nsmul_eq_mul]
    exact mul_div_cancel₀ _ hkr.ne'

end ThinTrees.LS.Profile

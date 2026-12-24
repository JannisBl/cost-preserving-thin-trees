module

public import specialized_le_solomon.Basic
public import specialized_le_solomon.Greedy

@[expose] public section

/-! # An ambient space for the greedy distance certificates

Each vertex records the test functions from the greedy construction and
all functions that are Lipschitz on the entire graph. A greedy coordinate
is tested only below the weight of the edge that introduced it. This
keeps the endpoints of every selected edge close while its own coordinate
still detects the gap before insertion. The second family recovers routes
in the original graph when a cluster is passed to the sparse oracle.
-/

noncomputable section
namespace ThinTrees.LS

open Finset
open scoped Classical

abbrev Profile (V E : Type) := (E → ℝ) × ((V → ℝ) → ℝ)

namespace Profile

variable {V E : Type} {G : Light.Network V E} {B F : Finset E}
  {g : E → V → ℝ} {rank : E → ℕ}

def pos (g : E → V → ℝ) (v : V) : Profile V E :=
  (fun e => g e v, fun f => f v)

def space (G : Light.Network V E) (F : Finset E) : Space (Profile V E) where
  near x y r := 0 ≤ r ∧
    (∀ e ∈ F, G.weight e ≤ r ∨ |x.1 e - y.1 e| ≤ r) ∧
    (∀ f : V → ℝ, (∀ e ∈ G.edges, |f (G.src e) - f (G.dst e)| ≤ G.weight e) →
      |x.2 f - y.2 f| ≤ r)
  refl x := ⟨le_rfl, fun _ _ => .inr (by simp), fun _ _ => by simp⟩
  symm h := by
    refine ⟨h.1, fun e he => ?_, fun f hf => ?_⟩
    · rw [abs_sub_comm]
      exact h.2.1 e he
    · rw [abs_sub_comm]
      exact h.2.2 f hf
  mono h hrt := ⟨h.1.trans hrt,
    fun e he => (h.2.1 e he).imp (·.trans hrt) (·.trans hrt),
    fun f hf => (h.2.2 f hf).trans hrt⟩
  tri := by
    intro x y z r t h k
    refine ⟨add_nonneg h.1 k.1, fun e he => ?_, fun f hf => ?_⟩
    · rcases h.2.1 e he with hw | hxy
      · exact .inl (hw.trans (le_add_of_nonneg_right k.1))
      rcases k.2.1 e he with hw | hyz
      · exact .inl (hw.trans (le_add_of_nonneg_left h.1))
      exact .inr ((abs_sub_le _ _ _).trans (add_le_add hxy hyz))
    · exact (abs_sub_le _ _ _).trans (add_le_add (h.2.2 f hf) (k.2.2 f hf))
  nonneg h := h.1

/-- Along a spanning edge all coordinates satisfy the length bound
before the truncation in `space`. -/
def Uncapped (G : Light.Network V E) (F : Finset E) (x y : Profile V E) (r : ℝ) : Prop :=
  0 ≤ r ∧ (∀ e ∈ F, |x.1 e - y.1 e| ≤ r) ∧
    ∀ f : V → ℝ, (∀ e ∈ G.edges, |f (G.src e) - f (G.dst e)| ≤ G.weight e) →
      |x.2 f - y.2 f| ≤ r

theorem Uncapped.near {x y : Profile V E} {r : ℝ} (h : Uncapped G F x y r) :
    (space G F).near x y r :=
  ⟨h.1, fun e he => .inr (h.2.1 e he), h.2.2⟩

theorem base_uncapped (hs : G.Simple) (hb : G.Spanning B)
    (hlip : ∀ a ∈ F, ∀ e ∈ B, |g a (G.src e) - g a (G.dst e)| ≤ G.weight e)
    {e : E} (he : e ∈ B) :
    Uncapped G F (pos g (G.src e)) (pos g (G.dst e)) (G.weight e) :=
  ⟨(hs.positive _ (hb.1 he)).le, fun a ha => hlip a ha e he, fun _ hf => hf e (hb.1 he)⟩

/-- Subdivide a spanning edge into `k` equal pieces by interpolating
each real coordinate. The interpolation points can lie outside the
image of the vertices. -/
def path (G : Light.Network V E) (g : E → V → ℝ) (e : E) (k i : ℕ) : Profile V E :=
  (fun a => AffineMap.lineMap (g a (G.src e)) (g a (G.dst e)) ((i:ℝ) / k),
   fun f => AffineMap.lineMap (f (G.src e)) (f (G.dst e)) ((i:ℝ) / k))

@[simp] theorem path_zero (G : Light.Network V E) (g : E → V → ℝ) (e : E) (k : ℕ) :
    path G g e k 0 = pos g (G.src e) := by
  simp [path, pos]

theorem path_last (G : Light.Network V E) (g : E → V → ℝ) (e : E) {k : ℕ} (hk : 0 < k) :
    path G g e k k = pos g (G.dst e) := by
  simp [path, pos, div_self (show (k : ℝ) ≠ 0 by positivity)]

private lemma step_le {a b w : ℝ} (h : |a-b| ≤ w) (k i : ℕ) :
    |AffineMap.lineMap a b ((i:ℝ) / k) - AffineMap.lineMap a b (((i+1:ℕ):ℝ) / k)| ≤ w / k := by
  rw [AffineMap.lineMap_apply_ring', AffineMap.lineMap_apply_ring']
  push_cast
  rw [show ((i:ℝ) / k * (b-a) + a) - ((i+1:ℝ) / k * (b-a) + a) = (a-b) / k by ring,
    abs_div, abs_of_nonneg (Nat.cast_nonneg k : (0:ℝ) ≤ k)]
  exact div_le_div_of_nonneg_right h (by positivity)

theorem path_near (hs : G.Simple) (hb : G.Spanning B)
    (hlip : ∀ a ∈ F, ∀ e ∈ B, |g a (G.src e) - g a (G.dst e)| ≤ G.weight e)
    {e : E} (he : e ∈ B) {k : ℕ} (hk : 0 < k) (i : ℕ) :
    (space G F).near (path G g e k i) (path G g e k (i+1)) (G.weight e / k) := by
  have h := base_uncapped hs hb hlip he
  exact Uncapped.near ⟨div_nonneg h.1 (Nat.cast_pos.mpr hk).le,
    fun a ha => step_le (h.2.1 a ha) k i, fun f hf => step_le (h.2.2 f hf) k i⟩

private theorem sparse {δ χ L μ : ℝ} (hs : G.Simple) (hb : G.Spanning B)
    (hsource : G.Sources δ χ) (hχ : 1 ≤ χ) (hL : 0 < L) (hlt : 4*μ < δ*L)
    (I : Type) (s : Finset I) (c : I → Set (Profile V E))
    (hc : ∀ i ∈ s, (space G F).Small (c i) (4*μ))
    (T : Finset E) (hT : T ⊆ G.edges)
    (hw : ∀ e ∈ T, L ≤ G.weight e ∧ G.weight e < 2 * L)
    (hcover : ∀ e ∈ T, pos g (G.src e) ∈ cells s c ∧ pos g (G.dst e) ∈ cells s c) :
    (∑ e ∈ T, G.weight e) ≤ χ * s.card * L := by
  rcases T.eq_empty_or_nonempty with rfl | ⟨e, he⟩
  · rw [sum_empty]
    positivity
  obtain ⟨i, hi, _⟩ := (hcover e he).1
  let C : Fin s.card → Set V := fun j =>
    {v | v ∈ G.vertices ∧ pos g v ∈ c (s.equivFin.symm j)}
  have mem {v : V} (hv : v ∈ G.vertices) (hp : pos g v ∈ cells s c) : ∃ j, v ∈ C j := by
    obtain ⟨a, ha, hav⟩ := hp
    refine ⟨s.equivFin ⟨a, ha⟩, hv, ?_⟩
    simpa only [Equiv.symm_apply_apply] using hav
  apply hsource L hL s.card (Finset.card_pos.mpr ⟨i,hi⟩) C _ T hT hw
  · intro a ha
    obtain ⟨hu, hv⟩ := hs.ends a (hT ha)
    exact ⟨mem hu (hcover a ha).1, mem hv (hcover a ha).2⟩
  · intro j u hu v hv
    have hnear := hc _ (s.equivFin.symm j).property _ hu.2 _ hv.2
    exact route_of_tests hs hb hu.1 hv.1 hlt hnear.2.2

/-- Restrict the greedy certificates to a single bin, using the same
ambient space at every scale. -/
def band {δ χ L μ : ℝ} (hs : G.Simple) (hb : G.Spanning B) (hF : F ⊆ G.edges)
    (hgap : ∀ e ∈ F, (1+δ/2)*G.weight e ≤ |g e (G.src e) - g e (G.dst e)|)
    (hbefore : ∀ e ∈ F, ∀ f ∈ F, G.weight f < G.weight e ∨
      (G.weight f = G.weight e ∧ rank f < rank e) →
        |g e (G.src f) - g e (G.dst f)| ≤ G.weight f)
    (hinj : Set.InjOn rank ↑F) (hsource : G.Sources δ χ) (hχ : 1 ≤ χ)
    (hδ : 0 < δ) (hδ' : δ < 1/2) (hL : 0 < L) (hμ : 0 < μ) (hratio : 64*μ ≤ δ*L) :
    Band (space G F) E where
  L := L
  μ := μ
  χ := χ
  pos := hμ
  ratio := hratio.trans (mul_le_of_le_one_left hL.le (by linarith))
  one := hχ
  edges := F.filter (fun e => L ≤ G.weight e ∧ G.weight e < 2*L)
  w := G.weight
  a e := pos g (G.src e)
  b e := pos g (G.dst e)
  rank := rank
  g e x := x.1 e
  wt _ he := (mem_filter.mp he).2
  short e he := by
    have hfe := (mem_filter.mp he).1
    refine ⟨(hs.positive e (hF hfe)).le, fun a ha => ?_, fun _ hf => hf e (hF hfe)⟩
    rcases le_or_gt (G.weight a) (G.weight e) with h | h
    · exact .inl h
    · exact .inr (hbefore a ha e hfe (.inl h))
  gap e he := by
    obtain ⟨hfe, hw, _⟩ := mem_filter.mp he
    refine le_trans ?_ (hgap e hfe)
    nlinarith only [mul_le_mul_of_nonneg_left hw hδ.le, hratio, hμ]
  lip e he := by
    intro x y r hxy hr
    exact (hxy.2.1 e (mem_filter.mp he).1).resolve_left
      (not_le_of_gt (hr.trans_le (mem_filter.mp he).2.1))
  before e he f hf := hbefore e (mem_filter.mp he).1 f (mem_filter.mp hf).1
  inj := hinj.mono (filter_subset _ _)
  sparse I s c hc T ht hcover :=
    Profile.sparse hs hb hsource hχ hL (by linarith only [hratio, hμ]) I s c hc T
      ((ht.trans (filter_subset _ _)).trans hF) (fun _ he => (mem_filter.mp (ht he)).2) hcover

end Profile
end ThinTrees.LS

module

public import ThinTrees.ExecAuxiliaryLibrary
public import ThinTrees.ExecPreserve

@[expose] public section

/-! # Lemma 2.1 using just the graph and the packing

The input trees may be compatible with an arbitrary real point. Compute
their rational average, use its minimal face for the whole construction,
and return trees in every common face of the original trees. No encoding
of the original real point is required. -/

namespace ThinTrees.Runtime.ExecAuxiliary.Average
open Turing.MultiTapeTM ComputableInPolyTime
open Marginal Filter FaceAlgorithm Frame.Elimination Preserve

abbrev Input := GraphData × Face.Trees
abbrev encInput := encProd encGraphData Face.encTrees

def prepare (p : Input) : ExecSites.Input :=
  (ExecSites.average ((p.1,[]),p.2),p.2)

theorem prepare_time : ComputableInPolyTime prepare encInput ExecSites.encInput := by
  have g := fst encGraphData Face.encTrees
  have t := snd encGraphData Face.encTrees
  exact (ExecSites.average_time.comp ((g.prod (const [])).prod t)).prod t

variable {n m t b : ℕ} {G : Graph (n+1) m} {x : EdgeVec m}
  (T : Pack G x t) (ht : 1 < t)

def trees (T : Pack G x t) : Face.Trees := List.ofFn fun i => maskOf (T i).val

theorem prepare_eq :
    prepare (graph G,trees T) = (point G (Refined.average T),Face.trees (based T ht)) :=
  Prod.ext (ExecSites.average_eq (based T ht)) rfl

/-- Retain the same disjoint records and local tree packs. Only the
target face in the gluing guarantee changes. -/
def bundle (Q : Bundle (based T ht) b) : Bundle T b where
  q := Q.q
  nv := Q.nv
  ne := Q.ne
  H := Q.H
  label := Q.label
  packed := Q.packed
  subset := Q.subset
  glue U hu := by
    obtain ⟨W,hw,h⟩ := Q.glue U hu
    exact ⟨W,⟨hw.1,contained T (by omega) (G.face_spec x) (fun j => (T j).property.2) hw.2⟩,h⟩

open Finset

/-- Repacking after signing may choose different local trees. Every such
choice projects without repeated labels to a tree in the face of the
average, hence in every face shared by the input trees. -/
def Combines (Q : Bundle (based T ht) b) : Prop :=
  ∀ U : ∀ i, Finset (Fin (Q.ne i)), (∀ i, U i ∈ (Q.H i).trees) →
    let R := univ.sigma U
    let W := R.image Q.label
    Set.InjOn Q.label ↑R ∧ W ∈ G.faceBases (real (Refined.average T)) ∧
      ∀ F, ClosedFace G.poly F → (∀ i, incidence (T i).val ∈ F) → incidence W ∈ F

theorem combines {A : Refined (based T ht)} {Q : Bundle (based T ht) b}
    (h : Restricts A Q) : Combines T ht Q := by
  obtain ⟨hq,hr⟩ := h
  have rank : ∑ i, Q.nv i = n := by
    refine Eq.trans (Fintype.sum_equiv (finCongr hq) Q.nv (fun i => (A.site i).rank) ?_) A.rank
    intro i
    obtain ⟨f,hf,_⟩ := hr i
    exact Nat.succ.inj (congrArg Prod.fst hf)
  intro U hu R W
  obtain ⟨V,hV,hsub⟩ := Q.glue U hu
  have hs : V ⊆ W := by
    intro e he
    by_contra hn
    have hz (i) (f) (hf : f ∈ U i) : incidence {e} (Q.label ⟨i,f⟩) = 0 := by
      have hne : Q.label ⟨i,f⟩ ≠ e :=
        fun heq => hn (mem_image.mpr ⟨⟨i,f⟩,mem_sigma.mpr ⟨mem_univ _,hf⟩,heq⟩)
      simp [incidence,hne]
    have h0 := hsub (incidence {e}) (by intro i; simp [incidence]; split <;> simp)
    rw [sum_eq_zero (fun i _ => sum_eq_zero (hz i))] at h0
    norm_num [incidence,he] at h0
  have hc : R.card = V.card := by
    rw [Frame.tree_card G hV.1,show R = univ.sigma U from rfl,card_sigma]
    exact (sum_congr rfl fun i _ => Frame.tree_card (Q.H i) (hu i)).trans rank
  have he : W.card = R.card :=
    le_antisymm card_image_le (hc.le.trans (card_le_card hs))
  have hw : W ∈ G.faceBases (real (Refined.average T)) :=
    eq_of_subset_of_card_le hs (he.trans hc).le ▸ hV
  exact ⟨card_image_iff.mp he,hw,fun _ hF hT => contained T (by omega) hF hT hw.2⟩

def Valid (T : Pack G x t) (y : Output) : Prop :=
  ∃ (ht : 1 < t) (A : Refined (based T ht)) (v : Refined.Prices A)
    (C : Candidate (based T ht) Refined.width) (W : Pack G x C.b),
    y = (ExecSites.family A v,some (ExecSites.signed C.Q C.L),trees W) ∧
    Restricts A C.Q ∧ Combines T ht C.Q ∧
    (∀ e, W.usage e = multiplicity (bundle T ht C.Q) e ∧ W.usage e ≤ T.usage e) ∧
    (∀ F, ClosedFace G.poly F → (∀ i, incidence (T i).val ∈ F) →
      ∀ j, incidence (W j).val ∈ F) ∧
    1 ≤ C.b ∧ C.b ≤ t ∧ (t:ℝ)-205*(t:ℝ)^(7/8:ℝ) ≤ C.b ∧
    IsRationalMatrix (castM C.L) ∧ (bundle T ht C.Q).Controls (castM C.L)

theorem valid_of_correct {y : Output} (h : Correct (based T ht) y) : Valid T y := by
  obtain ⟨A,v,C,V,he,hr,hv,hb,hbt,_,hl,hpsd,hcut,hdom⟩ := h
  let W : Pack G x C.b := fun i => ⟨(V i).val,(V i).property.1,
    contained T (by omega) (G.face_spec x) (fun j => (T j).property.2) (V i).property.2⟩
  exact ⟨ht,A,v,C,W,he,hr,combines T ht hr,fun e => ⟨(hv e).1,(hv e).1.le.trans (hv e).2⟩,
    fun _ hF hT j => contained T (by omega) hF hT (V j).property.2,hb,hbt,hl,
    fun i j => ⟨C.L i j,rfl⟩,hpsd,hcut,hdom⟩

def Specification (f : Input → Output) : Prop :=
  ∀ᶠ t : ℕ in atTop, ∀ {n m : ℕ} {G : Graph (n+1) m} {x : EdgeVec m},
    ∀ T : Pack G x t, Valid T (f (graph G,trees T))

theorem machine : ∃ f : Input → Output, RunsInPolyTime encInput encOutput f ∧ Specification f := by
  obtain ⟨f,hf,hs⟩ := ExecAuxiliary.machine
  refine ⟨f ∘ prepare,runs_iff.mpr ((runs_iff.mp hf).comp prepare_time),?_⟩
  unfold Specification
  unfold ExecAuxiliary.Specification at hs
  filter_upwards [hs,eventually_gt_atTop 1] with t h ht
  intro n m G x T
  rw [Function.comp_apply,prepare_eq T ht]
  exact valid_of_correct T ht (h (Refined.average_spec T (by omega)).1.1 (based T ht))

/-- Forgetting the encoding gives the exact abstract input used in
the signing argument of Section 2.2. -/
theorem auxiliary_form : AuxiliaryForm := by
  obtain ⟨f,_,hs⟩ := machine
  refine ⟨205,by norm_num,?_⟩
  unfold Specification at hs
  filter_upwards [hs] with t h
  intro n m G x _ T
  obtain ⟨ht,A,v,C,W,_,_,_,_,_,_,hbt,hl,hr,hc⟩ := h T
  exact ⟨C.b,hbt,hl,bundle T ht C.Q,castM C.L,hr,hc⟩

end ThinTrees.Runtime.ExecAuxiliary.Average

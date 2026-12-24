module

public import ThinTrees.SigningTimeRank
public import ThinTrees.TimePoly
public import ThinTrees.OptTimeBisection

@[expose] public section

/-! # Maximum graphic matroid partition on explicit edge copies

Section 2.1. The cut witness for a copy excludes all parallel copies
of its label from the same forest. Projecting each forest therefore
preserves its size. Conversely, number the uses of each label in
increasing order of the forest indices. These two operations identify
the attainable total sizes, including the maximum.
-/

namespace ThinTrees.PackingAlgorithm.Copies
open Finset

section
variable {n m b R C q : ℕ} {G : Graph (n+1) m} {c : Fin m → ℕ}

abbrev Edge (c : Fin m → ℕ) := Σ e, Fin (c e)
abbrev Parts (c : Fin m → ℕ) (b : ℕ) := Fin b → Finset (Edge c)

theorem records (c : Fin m → ℕ) : Fintype.card (Edge c) = ∑ e, c e := by
  simp [Edge,Fintype.card_sigma]

def Forest (G : Graph (n+1) m) (I : Finset (Edge c)) : Prop :=
  ∀ a ∈ I, ∃ s, G.Cross s a.1 ∧ ∀ d ∈ I, G.Cross s d.1 → d = a

theorem forest_iff {I : Finset (Edge c)} :
    Forest G I ↔ Set.InjOn (Sigma.fst : Edge c → Fin m) ↑I ∧ CostLP.Forest G (I.image Sigma.fst) := by
  constructor
  · intro h
    constructor
    · intro a ha d hd he
      obtain ⟨s,hs,hu⟩ := h d hd
      exact hu a ha (he.symm ▸ hs)
    intro e he
    obtain ⟨a,ha,rfl⟩ := mem_image.mp he
    obtain ⟨s,hs,hu⟩ := h a ha
    refine ⟨s,hs,?_⟩
    intro f hf hc
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hf
    exact congrArg Sigma.fst (hu d hd hc)
  rintro ⟨hi,hf⟩ a ha
  obtain ⟨s,hs,hu⟩ := hf a.1 (mem_image_of_mem _ ha)
  exact ⟨s,hs,fun d hd h => hi hd ha (hu _ (mem_image_of_mem _ hd) h)⟩

/-- Test for repeated labels by cardinality and make at most one call
to the reachability test on the original graph. -/
def acyclic (test : Finset (Fin m) → Bool) (I : Finset (Edge c)) : Bool :=
  let J := I.image Sigma.fst
  decide (J.card = I.card) && test J

theorem acyclic_iff {I : Finset (Edge c)} :
    acyclic (CostLP.acyclic G) I = true ↔ Forest G I := by
  simp only [acyclic,Bool.and_eq_true,decide_eq_true_eq,card_image_iff,
    CostLP.acyclic_iff,forest_iff]

def Packed (G : Graph (n+1) m) (W : Parts c b) : Prop :=
  (∀ i, Forest G (W i)) ∧ Pairwise (fun i j => Disjoint (W i) (W j))

def project (W : Parts c b) : Family m b := fun i => (W i).image Sigma.fst

theorem project_spec {W : Parts c b} (hg : G.trees.Nonempty) (h : Packed G W) :
    Forests G c (project W) ∧ ∀ i, (project W i).card = (W i).card := by
  refine ⟨⟨fun i => (forest_oracle hg _).mp
    (CostLP.acyclic_iff.mpr (forest_iff.mp (h.1 i)).2),?_⟩,
    fun i => card_image_iff.mpr (forest_iff.mp (h.1 i)).1⟩
  intro e
  let S := univ.filter fun i => e ∈ project W i
  have used (i : S) : ∃ k : Fin (c e), (⟨e,k⟩ : Edge c) ∈ W i := by
    obtain ⟨⟨f,k⟩,hk,he⟩ := mem_image.mp (mem_filter.mp i.property).2
    change f = e at he
    subst f
    exact ⟨k,hk⟩
  choose copy hc using used
  have hi : Function.Injective copy := by
    intro i j he
    by_contra hn
    have hd := h.2 (show i.val ≠ j.val from fun hij => hn (Subtype.ext hij))
    exact disjoint_left.mp hd (hc i) (he.symm ▸ hc j)
  have hu := Fintype.card_le_of_injective copy hi
  rw [Fintype.card_coe,Fintype.card_fin] at hu
  simpa [mark,sum_boole,S] using hu

/-- The index reserved for label e in forest i counts earlier uses. -/
def serial (V : Family m b) (i : Fin b) (e : Fin m) := ∑ j ∈ Iio i, mark (V j) e

lemma serial_lt {V : Family m b} {i : Fin b} {e : Fin m} (he : e ∈ V i)
    {S : Finset (Fin b)} (hs : Iic i ⊆ S) :
    serial V i e < ∑ j ∈ S, mark (V j) e := by
  have h := sum_Iio_add_eq_sum_Iic (f := fun j => mark (V j) e) i
  rw [show mark (V i) e = 1 from ite_eq_left he] at h
  exact Nat.lt_of_succ_le (h.le.trans (sum_le_sum_of_subset hs))

def allocate (c : Fin m → ℕ) (V : Family m b) : Parts c b :=
  fun i => univ.filter fun a => a.1 ∈ V i ∧ a.2.val = serial V i a.1

theorem allocate_spec {V : Family m b} (h : Forests G c V) :
    Packed G (allocate c V) ∧ project (allocate c V) = V := by
  have hp : project (allocate c V) = V := by
    funext i
    ext e
    constructor
    · intro he
      obtain ⟨a,ha,rfl⟩ := mem_image.mp he
      exact (mem_filter.mp ha).2.1
    intro he
    have hl := (serial_lt he (subset_univ _)).trans_le (h.2 e)
    exact mem_image.mpr ⟨⟨e,⟨_,hl⟩⟩,mem_filter.mpr ⟨mem_univ _,he,rfl⟩,rfl⟩
  refine ⟨⟨?_,?_⟩,hp⟩
  · intro i
    apply forest_iff.mpr
    constructor
    · rintro ⟨e,k⟩ hk ⟨f,l⟩ hl he
      change e = f at he
      subst f
      exact congrArg (Sigma.mk e) (Fin.ext
        ((mem_filter.mp hk).2.2.trans (mem_filter.mp hl).2.2.symm))
    change CostLP.Forest G (project (allocate c V) i)
    rw [hp]
    obtain ⟨T,hT,hi⟩ := h.1 i
    exact CostLP.Forest.mono hT.2 hi
  have aux {i j : Fin b} (hlt : i < j) : Disjoint (allocate c V i) (allocate c V j) := by
    refine disjoint_left.mpr ?_
    intro a ha hd
    obtain ⟨he,hk⟩ := (mem_filter.mp ha).2
    have hs : Iic i ⊆ Iio j := fun l hl => mem_Iio.mpr ((mem_Iic.mp hl).trans_lt hlt)
    exact (serial_lt he hs).ne (hk.symm.trans (mem_filter.mp hd).2.2)
  intro i j hij
  exact (lt_or_gt_of_ne hij).elim (fun h => aux h) (fun h => (aux h).symm)

theorem size_iff (hg : G.trees.Nonempty) (c : Fin m → ℕ) (b z : ℕ) :
    (∃ W : Parts c b, Packed G W ∧ ∑ i, (W i).card = z) ↔
    (∃ V : Family m b, Forests G c V ∧ ∑ i, (V i).card = z) := by
  constructor
  · rintro ⟨W,hw,rfl⟩
    obtain ⟨hf,he⟩ := project_spec hg hw
    exact ⟨_,hf,sum_congr rfl (fun i _ => he i)⟩
  rintro ⟨V,hv,rfl⟩
  obtain ⟨hw,hp⟩ := allocate_spec hv
  refine ⟨_,hw,sum_congr rfl (fun i _ => ?_)⟩
  exact ((project_spec hg hw).2 i).symm.trans (by rw [hp])

theorem maximum_iff {W : Parts c b} (hg : G.trees.Nonempty) (hw : Packed G W) :
    (∀ D : Parts c b, Packed G D → ∑ i, (D i).card ≤ ∑ i, (W i).card) ↔
    (∀ V : Family m b, Forests G c V → ∑ i, (V i).card ≤ ∑ i, (project W i).card) := by
  rw [sum_congr rfl (s₁ := univ) (fun i _ => (project_spec hg hw).2 i)]
  constructor
  · intro h V hv
    obtain ⟨D,hd,he⟩ := (size_iff hg c b _).mpr ⟨V,hv,rfl⟩
    exact he ▸ h D hd
  intro h D hd
  obtain ⟨V,hv,he⟩ := (size_iff hg c b _).mp ⟨D,hd,rfl⟩
  exact he ▸ h V hv

/-- A matroid partition routine using the explicit ground set, with
a common bound q on its oracle calls. The cases with no parts or no
copies return without inspecting the independence oracle. -/
structure Explicit (m R C q : ℕ) where
  plan : ∀ (b : ℕ) (c : Fin m → ℕ), MoveSearch.Plan (Finset (Edge c)) Bool (Parts c b)
  spec : ∀ {n} {G : Graph (n+1) m}, G.trees.Nonempty →
    ∀ {b}, b ≤ R → ∀ {c : Fin m → ℕ}, (∀ e, c e ≤ C) →
    ∀ test : Finset (Edge c) → Bool, (∀ I, test I = true ↔ Forest G I) →
      let A := ((plan b c).run test,(plan b c).cost test)
      Packed G A.1 ∧
        (∀ W : Parts c b, Packed G W → ∑ i, (W i).card ≤ ∑ i, (A.1 i).card) ∧
        A.2 ≤ q ∧ (b = 0 ∨ Fintype.card (Edge c) = 0 → A.2 = 0)

end

variable {m b R C q : ℕ}

section
variable {c : Fin m → ℕ}

/-- One visit per copy and an allowance for all pairs of labels when
forming an image and testing for duplicates. -/
def viewCost (I : Finset (Edge c)) := I.card + I.card*I.card

/-- Charge the generation of the full list, each query in order
(including repeats), and each projection of an output forest.
Calls of the underlying graphic independence test are counted separately. -/
def scans (L : List (Finset (Edge c))) (W : Parts c b) :=
  Fintype.card (Edge c) + (L.map viewCost).sum + ∑ i, viewCost (W i)

def copyBound (N : ℕ) := N*N*(2*N*N+1)

def budget (f : ℕ → ℕ) (N : ℕ) :=
  let k := copyBound N
  k + f N*(k+k*k) + N*(k+k*k)

theorem budget_poly {f : ℕ → ℕ} (hf : Time.Poly f) : Time.Poly (budget f) := by
  change Time.Poly (fun N => budget f N)
  simp only [budget,copyBound]
  repeat' first | exact Time.Poly.id | exact Time.Poly.const _ | exact hf | apply Time.Poly.add | apply Time.Poly.mul

theorem scans_le {N : ℕ} {f : ℕ → ℕ} (hm : m ≤ N*N) (hb : b ≤ N)
    (hc : ∀ e, c e ≤ 2*N*N+1) (L : List (Finset (Edge c))) (W : Parts c b)
    (hl : L.length ≤ f N) : scans L W ≤ budget f N := by
  have hr : Fintype.card (Edge c) ≤ copyBound N := by
    rw [records]
    refine (sum_le_sum (fun e _ => hc e)).trans ?_
    simpa [copyBound] using Nat.mul_le_mul_right (2*N*N+1) hm
  let k := copyBound N
  have hv (I : Finset (Edge c)) : viewCost I ≤ k+k*k := by
    have hi := (card_le_univ I).trans hr
    exact Nat.add_le_add hi (Nat.mul_le_mul hi hi)
  have ha (D : List (Finset (Edge c))) : (D.map viewCost).sum ≤ D.length*(k+k*k) := by
    induction D with
    | nil => simp
    | cons I D ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,add_comm]
      exact Nat.add_le_add ih (hv I)
  refine Nat.add_le_add (Nat.add_le_add hr ((ha L).trans (Nat.mul_le_mul_right _ hl))) ?_
  refine (sum_le_sum (fun i _ => hv (W i))).trans ?_
  simpa using Nat.mul_le_mul_right (k+k*k) hb

end

/-- Read the same adaptive path to compute the answer and to count
the graphic oracle calls. The additional scans charge copy construction,
the projected query sets and the projection of every output forest.
No copy list is needed when either the list or the family is empty. -/
def Explicit.run (P : Explicit m R C q) (b : ℕ) (c : Fin m → ℕ)
    (test : Finset (Edge c) → Bool) : Parts c b × ℕ :=
  let p := P.plan b c
  let W := p.run test
  let L := p.logQueries test
  (W, L.length + if b = 0 ∨ Fintype.card (Edge c) = 0 then 0 else scans L W)

theorem Explicit.charges (P : Explicit m R C q) {N n : ℕ}
    (hd : m ≤ N*N) (hr : R ≤ N) (hC : C ≤ 2*N*N+1)
    {G : Graph (n+1) m} (hg : G.trees.Nonempty)
    (hb : b ≤ R) {c : Fin m → ℕ} (hc : ∀ e, c e ≤ C) :
    let A := P.run b c (acyclic (CostLP.acyclic G))
    Packed G A.1 ∧
      (∀ W : Parts c b, Packed G W → ∑ i, (W i).card ≤ ∑ i, (A.1 i).card) ∧
      A.2 ≤ q + budget (fun _ => q) N ∧
      (b = 0 ∨ Fintype.card (Edge c) = 0 → A.2 = 0) := by
  let test := acyclic (c := c) (CostLP.acyclic G)
  obtain ⟨hw,hm,hq,hz⟩ := P.spec hg hb hc test (fun _ => acyclic_iff)
  have hl : ((P.plan b c).logQueries test).length ≤ q := by
    rw [MoveSearch.Plan.log_length]
    exact hq
  refine ⟨hw,hm,Nat.add_le_add hl ?_,?_⟩
  · split
    · exact Nat.zero_le _
    exact scans_le (f := fun _ => q) hd (hb.trans hr)
      (fun e => (hc e).trans hC) _ _ hl
  intro h
  simp only [run,ite_eq_left h,add_zero,MoveSearch.Plan.log_length]
  exact hz h

/-- Charge the entire explicit execution to the budget of each call.
The inequality is supplied by the polynomial size calculation. -/
def Explicit.toPartition (P : Explicit m R C q) {N Q : ℕ}
    (hd : m ≤ N*N) (hr : R ≤ N) (hC : C ≤ 2*N*N+1)
    (hbudget : q + budget (fun _ => q) N ≤ Q) : Partition m R C Q where
  run b c test :=
    let A := P.run b c (acyclic test)
    (project A.1,A.2)
  spec := by
    intro n G hg b hb c hc
    obtain ⟨hw,hm,hwork,hz⟩ := P.charges hd hr hC hg hb hc
    have hq := hwork.trans hbudget
    refine ⟨(project_spec hg hw).1,(maximum_iff hg hw).mp hm,?_⟩
    rw [records] at hz
    by_cases h : b = 0 ∨ ∑ e, c e = 0
    · exact ⟨(hz h).le.trans (Nat.zero_le _),(hz h).le.trans (Nat.zero_le _)⟩
    push Not at h
    have hb' := Nat.pos_of_ne_zero h.1
    have hs := Nat.pos_of_ne_zero h.2
    have hm' : 0 < m := by
      by_contra! hm'
      have h0 := Nat.eq_zero_of_le_zero hm'
      subst m
      simp at hs
    have h₁ : Q ≤ (Q+1)*b*m :=
      (Nat.le_succ Q).trans ((Nat.le_mul_of_pos_right _ hb').trans
        (Nat.le_mul_of_pos_right _ hm'))
    exact ⟨hq.trans h₁,(hq.trans h₁).trans ((Nat.le_mul_of_pos_left _ hb').trans
      (Nat.le_mul_of_pos_left _ hs))⟩

end ThinTrees.PackingAlgorithm.Copies

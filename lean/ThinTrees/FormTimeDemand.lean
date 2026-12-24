module

public import ThinTrees.FormTimeAlgorithm
public import ThinTrees.DemandMarks

@[expose] public section

/-! # The demand passed to the site solver

The source of each mark is the first matching incident record. For a
selected pair, read the site-local index of each of the two records
and retain their original endpoints, allowing either orientation.
No separate feasibility or matching search is used in this conversion.
-/

noncomputable section
namespace ThinTrees.Form.Prices.Center
open Tour Finset
open scoped Classical
variable {n m t b : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}

section Source
variable {P : Pool T} {Q : Blocks P} {R : Data P} {L : List P.Edge}
    (h : Represents R Q b) (ht : 0 < t) (hn : 0 < n) (hd : Metric (d Q))
    (hQ : Test Q) (hl : ∀ e, e ∈ L) (c : Fin (classes h ht hn hd hQ hl).count)

def source : ((classes h ht hn hd hQ hl).items c).I → P.Edge :=
  fun i => (recordAt h ht hn hd hQ hl c i).1

theorem source_spec :
    let C := (classes h ht hn hd hQ hl).items c
    let r := source h ht hn hd hQ hl c
    (∀ i, C.M.color i = (r i).1) ∧
    (∀ e, (univ.filter (fun i => r i = e)).card ≤ 2) ∧
    (∀ i, (C.M.x i = G.src (P.label (r i)) ∧ C.M.y i = G.dst (P.label (r i))) ∨
          (C.M.y i = G.src (P.label (r i)) ∧ C.M.x i = G.dst (P.label (r i)))) := by
  intro C r
  let w := recordAt h ht hn hd hQ hl c
  have hi (i : ↥(kept R b ht c)) :
      Incident Q (binsQ R b) i.val (w i).1 (w i).2 := incidentAt h ht hn hd hQ hl c i
  exact ⟨fun _ => rfl,twice hi,fun i => (hi i).2⟩

end Source

variable (A : Refined T)

def localIndex (i : Fin A.q) (e : A.pool.Edge) (he : e.1 = i) : Fin (A.site i).ne :=
  Fin.cast (congrArg A.pool.ne he) e.2

theorem localIndex_eq (i : Fin A.q) (e : A.pool.Edge) (he : e.1 = i) :
    e = ⟨i,localIndex A i e he⟩ := by
  rcases e with ⟨j,e⟩
  change j = i at he
  subst i
  rfl

/-- The order of the source list is a parameter. The two projections
of the output are the demand itself and its endpoint certificate. -/
def fromPair {I : Type} [Fintype I] {M : Marked.Instance I (Fin A.q) (Vertex n)}
    (r : I → A.pool.Edge) (hcolor : ∀ i, M.color i = (r i).1)
    (hpair : ∀ e, (univ.filter (fun i => r i = e)).card ≤ 2)
    (hend : ∀ i, (M.x i = G.src (A.pool.label (r i)) ∧ M.y i = G.dst (A.pool.label (r i))) ∨
          (M.y i = G.src (A.pool.label (r i)) ∧ M.x i = G.dst (A.pool.label (r i))))
    (i : Fin A.q) (S : Finset I) (g : I → I)
    (hc : ∀ j ∈ S, M.color j = i ∧ M.color (g j) = i ∧ g j ∉ S)
    (hg : Set.InjOn g ↑S) (f : Fin S.card ≃ ↥S) :
    {D : Site.Demand (A.site i) S.card // A.Uses M i S g D} := by
  let index := fun j => (f j).val
  let mark := fun p : Fin S.card × Bool => if p.2 then index p.1 else g (index p.1)
  have hmem (j) : index j ∈ S := (f j).property
  have hinj : Function.Injective index := fun _ _ h => f.injective (Subtype.ext h)
  have hmark : Function.Injective mark := by
    rintro ⟨a,(_|_)⟩ ⟨b,(_|_)⟩ h <;> simp only [mark,Bool.false_eq_true,ite_false,ite_true] at h
    · exact Prod.ext (hinj (hg (hmem a) (hmem b) h)) rfl
    · exact ((hc _ (hmem a)).2.2 (h.symm ▸ hmem b)).elim
    · exact ((hc _ (hmem b)).2.2 (h ▸ hmem a)).elim
    exact Prod.ext (hinj h) rfl
  have htag (p) : (r (mark p)).1 = i := by
    rw [← hcolor]
    unfold mark
    split
    · exact (hc _ (hmem _)).1
    exact (hc _ (hmem _)).2.1
  let E := fun p => localIndex A i (r (mark p)) (htag p)
  have hE (p) : r (mark p) = ⟨i,E p⟩ := localIndex_eq _ _ _ _
  have hdouble (e) : (univ.filter fun p => E p = e).card ≤ 2 := by
    refine le_trans ?_ (hpair ⟨i,e⟩)
    refine card_le_card_of_injOn mark ?_ hmark.injOn
    intro p hp
    rw [SetLike.mem_coe,mem_filter]
    exact ⟨mem_univ _,(hE p).trans (congrArg (Sigma.mk i) (mem_filter.mp hp).2)⟩
  refine ⟨⟨E,hdouble⟩,f,fun p => ?_⟩
  have hp := hend (mark p)
  rw [hE] at hp
  exact hp

variable {Q : Blocks A.pool} {R : Data A.pool} {L : List A.pool.Edge}
    (h : Represents R Q b) (ht : 0 < t) (hn : 0 < n) (hd : Metric (d Q))
    (hQ : Test Q) (hl : ∀ e, e ∈ L) (c : Fin (classes h ht hn hd hQ hl).count) (i : Fin A.q)

/-- Keep the chosen matching abstract during the conversion to a
site demand. In particular, checking the endpoint proof never needs
to unfold the search through every possible cyclic offset. -/
def demandFor (W : Marked.Instance.Selection ((classes h ht hn hd hQ hl).items c).M) :
    {D : Site.Demand (A.site i) (W.S i).card //
      A.Uses ((classes h ht hn hd hQ hl).items c).M i (W.S i) (W.g i) D} := by
  have hs := source_spec h ht hn hd hQ hl c
  exact fromPair A (M := ((classes h ht hn hd hQ hl).items c).M)
    (source h ht hn hd hQ hl c) hs.1 hs.2.1 hs.2.2
    i (W.S i) (W.g i) (W.color i) (W.inj i) (W.S i).equivFin.symm

def demandData := demandFor A h ht hn hd hQ hl c i
  ((classes h ht hn hd hQ hl).items c).geom.selection

def demand := (demandData A h ht hn hd hQ hl c i).val

theorem uses :
    A.Uses ((classes h ht hn hd hQ hl).items c).M i
      (((classes h ht hn hd hQ hl).items c).geom.selection.S i)
      (((classes h ht hn hd hQ hl).items c).geom.selection.g i)
      (demand A h ht hn hd hQ hl c i) :=
  (demandData A h ht hn hd hQ hl c i).property

end ThinTrees.Form.Prices.Center

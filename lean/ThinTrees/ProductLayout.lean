module

public import ThinTrees.CostTimeCut

@[expose] public section

/-! # Extracting the face factors from the rational min-cut recursion

Preserve the left-to-right order of the terminal graphs, removing
exactly the original labels masked to zero. No choice of an enumeration
of a finite type is needed.
-/

namespace ThinTrees.FaceAlgorithm
open CostLP Decomposition Finset Marginal

variable {m n : ℕ} {G : Graph n m} {x : EdgeVec m} {U : Finset (Fin n)}

structure Layout (m : ℕ) where
  Q : Type
  count : ℕ
  key : Fin count ≃ Q
  nv : Q → ℕ
  ne : Q → ℕ
  H : ∀ i, Graph (nv i) (ne i)
  tag : ∀ i, Fin (ne i) → Fin m

namespace Layout

def single (G : Graph n m) (S : Label m) : Layout m :=
  let l := (S.orderEmbOfFin rfl).toEmbedding
  ⟨Unit,1,finOneEquiv,fun _ => n,fun _ => S.card,fun _ => relabel G l,fun _ => l⟩

def join (L R : Layout m) : Layout m :=
  let nv := Sum.elim L.nv R.nv
  let ne := Sum.elim L.ne R.ne
  let H : ∀ i : L.Q ⊕ R.Q, Graph (nv i) (ne i) :=
    fun i => Sum.recOn i (motive := fun j => Graph (nv j) (ne j)) L.H R.H
  let tag : ∀ i : L.Q ⊕ R.Q, Fin (ne i) → Fin m :=
    fun i => Sum.recOn i (motive := fun j => Fin (ne j) → Fin m) L.tag R.tag
  ⟨L.Q ⊕ R.Q,L.count+R.count,finSumFinEquiv.symm.trans (Equiv.sumCongr L.key R.key),
    nv,ne,H,tag⟩

def extract : Formulation m → Layout m
  | .leaf _ G Z => single G Zᶜ
  | .split _ L R => join (extract L) (extract R)

structure Valid (P : Layout m) (G : Graph n m) (x : EdgeVec m) : Prop where
  inj : ∀ i, Function.Injective (P.tag i)
  sep : ∀ i j e f, P.tag i e = P.tag j f → i = j
  pos : ∀ i e, 0 < x (P.tag i e)
  poly : ∀ i, (fun e => x (P.tag i e)) ∈ (P.H i).poly
  glue : ∀ T : ∀ i, Finset (Fin (P.ne i)), (∀ i, T i ∈ (P.H i).trees) →
    ∃ A, Extends G x (incidence A) ∧ ∀ e ∈ A, ∃ i, ∃ f ∈ T i, P.tag i f = e

theorem Valid.support {P : Layout m} (h : P.Valid G x)
    {T : ∀ i, Finset (Fin (P.ne i))} {A : Finset (Fin m)}
    (ha : ∀ e ∈ A, ∃ i, ∃ f ∈ T i, P.tag i f = e) :
    ∀ e ∈ A, 0 < x e := by
  intro e he
  obtain ⟨i,f,_,rfl⟩ := ha e he
  exact h.pos i f

theorem terminal {z : QVector m} (hn : 0 < n)
    (hx : real z ∈ G.poly) (hnone : ¬ ∃ W, Tight G (real z) W) :
    (extract (CutRoutine.terminal G z)).Valid G (real z) := by
  let S := (univ.filter fun e => z e = 0)ᶜ
  let l := (S.orderEmbOfFin rfl).toEmbedding
  have hp (e) : e ∈ S ↔ real z e ≠ 0 := by simp [S,real]
  have hl (i) : 0 < real z (l i) :=
    (G.nonneg hx _).lt_of_ne ((hp _).mp (S.orderEmbOfFin_mem rfl i)).symm
  have hcov : ∀ e, real z e ≠ 0 → ∃ i, l i = e := by
    intro e he
    have hh : e ∈ (S : Set (Fin m)) := (hp _).mpr he
    rw [← S.range_orderEmbOfFin rfl] at hh
    exact hh
  let desc : SpanningPolytopeDescription := rank_of_packing treePacking
  change (single G S).Valid G (real z)
  refine ⟨fun _ => l.injective, fun _ _ _ _ _ => Subsingleton.elim (α := Unit) _ _,
    fun _ => hl,fun _ => (relabel_poly desc hn l hcov).mpr hx, ?_⟩
  intro T ht
  change Unit → Finset (Fin S.card) at T
  let A := (T ()).map l
  have hcov' : ∀ e, incidence A e ≠ 0 → ∃ i, l i = e := by
    intro e he
    have hm : e ∈ A := by by_contra h; simp [incidence,h] at he
    obtain ⟨i,_,hi⟩ := mem_map.mp hm
    exact ⟨i,hi⟩
  have ha : incidence A ∈ G.poly := by
    apply (relabel_poly desc hn l hcov').mp
    rw [show (fun i ↦ incidence A (l i)) = incidence (T ()) by
      ext i; simp [A,incidence]]
    exact (relabel G l).tree_mem_poly (ht ())
  have hs (e) (he : real z e = 0) : incidence A e = 0 := by
    by_contra hh
    obtain ⟨i,rfl⟩ := hcov' e hh
    exact (hl i).ne' he
  refine ⟨A, terminal_extends desc hn hx hnone ha hs, fun e he ↦ ?_⟩
  exact ⟨(), mem_map.mp he⟩

private lemma mask_pos {A : Finset (Fin m)} {e : Fin m} (h : 0 < mask A x e) :
    e ∈ A ∧ 0 < x e := by
  unfold mask at h
  split at h
  · exact ⟨by assumption,h⟩
  · exact (lt_irrefl _ h).elim

theorem valid_join (p : Split U) (hn : 0 < n) (hu : 0 < U.card)
    {L R : Layout m}
    (hL : L.Valid (quotient G p.left) (mask (G.inside U) x))
    (hR : R.Valid (quotient G p.right) (mask (G.inside U)ᶜ x)) :
    (join L R).Valid G x := by
  have hdis (i j e f) : L.tag i e ≠ R.tag j f := by
    intro he
    have hl := (mask_pos (hL.pos i e)).1
    have hr := (mask_pos (hR.pos j f)).1
    exact (mem_compl.mp hr) (he ▸ hl)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro (i|j)
    · exact hL.inj i
    · exact hR.inj j
  · rintro (i|i) (j|j) e f he
    · exact congrArg Sum.inl (hL.sep _ _ _ _ he)
    · exact (hdis i j e f he).elim
    · exact (hdis j i f e he.symm).elim
    · exact congrArg Sum.inr (hR.sep _ _ _ _ he)
  · rintro (i|j) e
    · exact (mask_pos (hL.pos i e)).2
    · exact (mask_pos (hR.pos j e)).2
  · rintro (i|j)
    · have hl := hL.poly i
      have he : (fun e ↦ mask (G.inside U) x (L.tag i e)) = fun e ↦ x (L.tag i e) :=
        funext fun e ↦ ite_eq_left (mask_pos (hL.pos i e)).1
      rw [he] at hl
      exact hl
    · have hr := hR.poly j
      have he : (fun e ↦ mask (G.inside U)ᶜ x (R.tag j e)) = fun e ↦ x (R.tag j e) :=
        funext fun e ↦ ite_eq_left (mask_pos (hR.pos j e)).1
      rw [he] at hr
      exact hr
  intro T ht
  obtain ⟨A,ha,hA⟩ := hL.glue (fun i ↦ T (.inl i)) (fun i ↦ ht (.inl i))
  obtain ⟨B,hb,hB⟩ := hR.glue (fun j ↦ T (.inr j)) (fun j ↦ ht (.inr j))
  have hsa : A ⊆ G.inside U := fun e he ↦ (mask_pos (hL.support hA e he)).1
  have hsb : B ⊆ (G.inside U)ᶜ := fun e he ↦ (mask_pos (hR.support hB e he)).1
  refine ⟨A ∪ B, p.glue (rank_of_packing treePacking) hn hu ha hb hsa hsb, fun e he ↦ ?_⟩
  rcases mem_union.mp he with ha' | hb'
  · obtain ⟨i,h⟩ := hA e ha'
    exact ⟨.inl i,h⟩
  obtain ⟨j,h⟩ := hB e hb'
  exact ⟨.inr j,h⟩

def product (P : Layout m) (hn : 0 < n) (h : P.Valid G x) : Product G x := by
  let f := P.key
  let label : (Σ i, Fin (P.ne (f i))) ↪ Fin m :=
    ⟨fun e ↦ P.tag (f e.1) e.2, by
      rintro ⟨i,e⟩ ⟨j,g⟩ heq
      have he : P.tag (f i) e = P.tag (f j) g := heq
      obtain rfl := f.injective (h.sep _ _ _ _ he)
      obtain rfl := h.inj _ he
      rfl⟩
  refine ⟨P.count, fun i ↦ P.nv (f i), fun i ↦ P.ne (f i),
    fun i ↦ P.H (f i), label, fun i ↦ h.poly (f i), ?_⟩
  intro T ht
  let T' := Equiv.piCongrLeft (fun i ↦ Finset (Fin (P.ne i))) f T
  have he (j) : T' (f j) = T j := by simp [T', Equiv.piCongrLeft_apply_apply]
  have ht' (i) : T' i ∈ (P.H i).trees := by
    obtain ⟨j,rfl⟩ := f.surjective i
    rw [he]
    exact ht j
  obtain ⟨A,hA,hsub⟩ := h.glue T' ht'
  refine ⟨A, ⟨incident_tree (rank_of_packing treePacking) hn hA.1, hA.in_face⟩, fun e he' ↦ ?_⟩
  obtain ⟨i,g,hg,hg'⟩ := hsub e he'
  obtain ⟨j,rfl⟩ := f.surjective i
  rw [he] at hg
  exact ⟨j,g,hg,hg'⟩

end Layout
end ThinTrees.FaceAlgorithm

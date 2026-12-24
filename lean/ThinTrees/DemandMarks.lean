module

public import ThinTrees.DemandTest

@[expose] public section

/-! # From pairs of mark labels to demands between original records -/

noncomputable section
namespace ThinTrees.Refined
open Finset

variable {n m t : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}
  (A : Refined T) {I : Type} [Fintype I] {M : Marked.Instance I (Fin A.q) (Fin (n+1))}

/-- Each position of the demand list points to the original edge of its
mark. Either orientation of that edge is permitted. -/
def Uses (M : Marked.Instance I (Fin A.q) (Fin (n+1))) (i : Fin A.q)
    (S : Finset I) (g : I → I) (D : Site.Demand (A.site i) S.card) : Prop :=
  ∃ f : Fin S.card ≃ ↥S, ∀ p : Fin S.card × Bool,
    let u := (f p.1).val
    let j := if p.2 then u else g u
    let e := (A.site i).label (D.record p)
    (M.x j = G.src e ∧ M.y j = G.dst e) ∨ (M.y j = G.src e ∧ M.x j = G.dst e)

/-- A witness identifies the failed ordinary or single-deletion program
on the actual list of matched records. -/
def Miss (M : Marked.Instance I (Fin A.q) (Fin (n+1))) (i : Fin A.q)
    (S : Finset I) (g : I → I) : Prop :=
  ∃ (D : Site.Demand (A.site i) S.card) (tail : Site.Tails (A.site i) t),
    A.Uses M i S g D ∧ ∃ δ : Finset (Fin ((A.site i).rank+1)), δ.card ≤ 1 ∧ ¬ D.Pass tail δ

def Checked (M : Marked.Instance I (Fin A.q) (Fin (n+1))) (i : Fin A.q)
    (S : Finset I) (g : I → I) : Prop :=
  ∃ (D : Site.Demand (A.site i) S.card) (tail : Site.Tails (A.site i) t),
    A.Uses M i S g D ∧ D.Passes tail ∧ D.Certificate G t

/-- Marks may reverse their records. The two endpoints of a whole
record have the same value, so reversal does not change opposition. -/
theorem query (ht : Site.Demand.AllTests t) (hm : A.pool.Marks M)
    (hk : M.κ = (kappa t : ℝ)) (i : Fin A.q) (S : Finset I) (g : I → I) (hs : S.Nonempty)
    (hc : ∀ j ∈ S, M.color j = i ∧ M.color (g j) = i ∧ g j ∉ S)
    (hg : Set.InjOn g ↑S) :
    (A.Miss M i S g ∧ ∃ U W, (A.site i).Test t (tau t) U W) ∨
    A.Checked M i S g ∧ ∀ s : Fin (n+1) → Bool,
    M.coefficient S.card * (∑ j ∈ S, if M.opp s j (g j) then (1:ℝ) else 0) ≤
      (A.site i).crossings s + 5 * (A.site i).branchCost s t := by
  classical
  obtain ⟨r,hcolor,hpair,hend⟩ := hm
  let P := A.site i
  let f := S.equivFin.symm
  let index := fun j ↦ (f j).val
  let mark := fun p : Fin S.card × Bool ↦ if p.2 then index p.1 else g (index p.1)
  have hmem (j) : index j ∈ S := (f j).property
  have hinj : Function.Injective index := fun _ _ h ↦ f.injective (Subtype.ext h)
  have hmark : Function.Injective mark := by
    rintro ⟨a,(_|_)⟩ ⟨b,(_|_)⟩ h <;> simp only [mark, Bool.false_eq_true,ite_false,ite_true] at h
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
  have hpre (p) : ∃ e : Fin P.ne, r (mark p) = ⟨i,e⟩ := by
    have hh := htag p
    generalize r (mark p) = e at hh ⊢
    obtain ⟨j,e⟩ := e
    change j = i at hh
    subst j
    exact ⟨e,rfl⟩
  choose E hE using hpre
  have hdouble (e) : (univ.filter fun p ↦ E p = e).card ≤ 2 := by
    refine le_trans ?_ (hpair ⟨i,e⟩)
    refine card_le_card_of_injOn mark ?_ hmark.injOn
    intro p hp
    rw [SetLike.mem_coe, mem_filter]
    exact ⟨mem_univ _,(hE p).trans (congrArg (Sigma.mk i) (mem_filter.mp hp).2)⟩
  let D : Site.Demand P S.card := ⟨E,hdouble⟩
  obtain ⟨tail,htest⟩ := ht (A.ready i).compat (A.ready i).sparse
  have he (p) : (M.x (mark p) = G.src (P.label (E p)) ∧
        M.y (mark p) = G.dst (P.label (E p))) ∨
      (M.y (mark p) = G.src (P.label (E p)) ∧ M.x (mark p) = G.dst (P.label (E p))) := by
    have h := hend (mark p)
    rw [hE] at h
    exact h
  have huse : A.Uses M i S g D := ⟨f,he⟩
  by_cases hp : D.Passes tail
  case neg =>
    rcases htest (card_pos.mpr hs) D with split | ⟨hpass,_⟩
    · unfold Site.Demand.Passes at hp
      push Not at hp
      exact .inl ⟨⟨D,tail,huse,hp⟩,split⟩
    exact (hp hpass).elim
  have hκ : (kappa t : ℝ) ≤ 2 * Real.sqrt t := by
    rcases Nat.eq_zero_or_pos t with ht' | ht'
    · rw [ht']
      norm_num [kappa,Real.zero_rpow]
    rw [Real.sqrt_eq_rpow]
    exact (Site.Demand.kappa_power ht').trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast ht') (by norm_num)) (by norm_num))
  have hcert := hp.certificate (A.ready i).compat (card_pos.mpr hs) hκ
  refine Or.inr ⟨⟨D,tail,huse,hp,hcert⟩,?_⟩
  intro s
  have hop (j) : M.opp s (index j) (g (index j)) ↔ D.opposite G s j := by
    have hx := he (j,true)
    have hy := he (j,false)
    simp only [mark,Bool.false_eq_true,ite_false,ite_true] at hx hy
    simp only [Marked.Instance.opp,Site.Demand.opposite,D]
    grind
  have hsum : (∑ j ∈ S, if M.opp s j (g j) then (1:ℝ) else 0) =
      ((D.separated G s).card : ℝ) := by
    let w := fun j ↦ if M.opp s j (g j) then (1:ℝ) else 0
    calc
      _ = ∑ j, w (index j) := by
        rw [show ∑ j, w (index j) = ∑ j : S, w j.val from f.sum_comp (fun j ↦ w j.val)]
        exact (sum_attach S w).symm
      _ = _ := by
        simp only [w,hop,sum_boole]
        rfl
  rw [hsum,Marked.Instance.coefficient,hk]
  exact hcert s

theorem pair_test (stable : ∀ i, (A.site i).Stable t) (ht : Site.Demand.AllTests t) (hm : A.pool.Marks M)
    (hk : M.κ = (kappa t : ℝ)) (i : Fin A.q) (S : Finset I) (g : I → I) (hs : S.Nonempty)
    (hc : ∀ j ∈ S, M.color j = i ∧ M.color (g j) = i ∧ g j ∉ S)
    (hg : Set.InjOn g ↑S) (s : Fin (n+1) → Bool) :
    M.coefficient S.card * (∑ j ∈ S, if M.opp s j (g j) then (1:ℝ) else 0) ≤
      (A.site i).crossings s + 5 * (A.site i).branchCost s t := by
  rcases A.query ht hm hk i S g hs hc hg with ⟨_,U,W,h⟩ | ⟨_,h⟩
  · exact ((stable i) _ _ h).elim
  exact h s

end ThinTrees.Refined

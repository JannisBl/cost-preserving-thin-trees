module

public import ThinTrees.TailForests

@[expose] public section

/-! # Orient each forest towards the roots of its components

Two vertices are in the same component when every cut avoiding the forest
puts them on the same shore. Choose the least vertex in each component.
The fundamental cut of a link gives its orientation towards this root.
-/

noncomputable section
namespace ThinTrees.Site.Forests
open Finset
open scoped Classical

variable {n m t : ℕ} {P : Site n m} (F : Forests P t)

def Constant (i : Fin t) (s : Fin (P.rank+1) → Bool) : Prop :=
  ∀ e, F.color e = i → s (P.H.src e) = s (P.H.dst e)

def component (i : Fin t) (v : Fin (P.rank+1)) :=
  univ.filter fun w => ∀ s, F.Constant i s → s w = s v

lemma self_mem (i v) : v ∈ F.component i v := by simp [component]

def root (i : Fin t) (v : Fin (P.rank+1)) :=
  (F.component i v).min' ⟨v,F.self_mem i v⟩

lemma root_mem (i v) : F.root i v ∈ F.component i v :=
  min'_mem _ _

lemma constant_root {i s} (h : F.Constant i s) (v) : s (F.root i v) = s v :=
  (mem_filter.mp (F.root_mem i v)).2 _ h

lemma same_root (e) : F.root (F.color e) (P.H.src e) = F.root (F.color e) (P.H.dst e) := by
  have h : F.component (F.color e) (P.H.src e) = F.component (F.color e) (P.H.dst e) := by
    ext v
    simp only [component,mem_filter]
    exact and_congr_right fun _ => forall_congr' fun s =>
      forall_congr' fun hs => by rw [hs e rfl]
  unfold root
  simp only [h]

/-- The tail is on the side of the fundamental cut away from the root. -/
def Toward (e : Fin P.ne) (v : Fin (P.rank+1)) : Prop :=
  (v = P.H.src e ∨ v = P.H.dst e) ∧
    ∃ s, s v = true ∧ s (F.root (F.color e) v) = false ∧
      ∀ d, F.color d = F.color e → P.H.Cross s d → d = e

lemma toward_exists (e) : ∃ v, F.Toward e v := by
  obtain ⟨s,hc,hu⟩ := F.cut e
  let r := F.root (F.color e) (P.H.src e)
  let a := fun v => decide (s v ≠ s r)
  have hr : a r = false := by simp [a]
  have hcross (d) : P.H.Cross a d ↔ P.H.Cross s d := by
    unfold Graph.Cross a
    cases s (P.H.src d) <;> cases s (P.H.dst d) <;> cases s r <;> decide
  have hcut (d) (hd : F.color d = F.color e) (h : P.H.Cross a d) :=
    hu d hd ((hcross d).mp h)
  by_cases h : a (P.H.src e) = true
  · exact ⟨P.H.src e,.inl rfl,a,h,hr,hcut⟩
  have h' : a (P.H.dst e) = true := by
    have := (hcross e).mpr hc
    unfold Graph.Cross at this
    cases h₁ : a (P.H.src e) <;> cases h₂ : a (P.H.dst e) <;> simp_all
  exact ⟨P.H.dst e,.inr rfl,a,h',by rw [← F.same_root]; exact hr,hcut⟩

/-- If two distinct links left v in the same forest, the union of the
two shores away from the root would separate v from its own root
without crossing a single link of the forest. -/
lemma unique {e d : Fin P.ne} {v} (he : F.Toward e v) (hd : F.Toward d v)
    (hcol : F.color e = F.color d) : e = d := by
  obtain ⟨ve,s,hs,hr,hs'⟩ := he
  obtain ⟨vd,a,ha,hq,ha'⟩ := hd
  rw [← hcol] at hq
  by_contra hne
  let u := fun w => s w || a w
  have hu : F.Constant (F.color e) u := by
    intro b hb
    by_cases hbe : b = e
    · subst b
      have he : a (P.H.src e) = a (P.H.dst e) :=
        by_contra fun h => hne (ha' _ hcol h)
      rcases ve with rfl | rfl
      · simp [u,← he,ha]
      · simp [u,he,ha]
    have hs₀ : s (P.H.src b) = s (P.H.dst b) :=
      by_contra fun h => hbe (hs' _ hb h)
    by_cases hbd : b = d
    · subst b
      rcases vd with rfl | rfl
      · simp [u,← hs₀,hs]
      · simp [u,hs₀,hs]
    have ha₀ : a (P.H.src b) = a (P.H.dst b) :=
      by_contra fun h => hbd (ha' _ (hb.trans hcol) h)
    simp only [u,hs₀,ha₀]
  have := F.constant_root hu v
  simp [u,hr,hq,hs] at this

theorem orientation :
    ∃ tail : Fin P.ne → Fin (P.rank+1), (∀ e, F.Toward e (tail e)) ∧
      Function.Injective (fun e => (F.color e,tail e)) := by
  choose tail ht using F.toward_exists
  refine ⟨tail,ht,?_⟩
  intro e d heq
  obtain ⟨hcol,hv⟩ := Prod.mk.inj heq
  exact F.unique (ht e) (hv.symm ▸ ht d) hcol

end ThinTrees.Site.Forests

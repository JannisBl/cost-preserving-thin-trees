module

public import ThinTrees.CostProduct
public import ThinTrees.ClosureDense

@[expose] public section

/-! # Constructing the extended formulation by rational minimum cuts

The source side of a cut with two vertices forced in and one forced
out gives the candidate for that triple. Each call uses rational edge
weights and unit vertex weights. The recursion counts all calls,
including the last batch in every terminal factor.
-/

namespace ThinTrees.CostLP
open Finset Decomposition Marginal Closure

variable {n m : ℕ} {G : Graph n m} {x : QVector m}

structure CutRoutine (m : ℕ) where
  solve : {n : ℕ} → Graph n m → QVector m → Triple n → Cut n m
  minimum : ∀ {n : ℕ} (G : Graph n m) (x : QVector m), real x ∈ G.poly →
    ∀ a b c, (triple G (real x) a b c).Minimum (solve G x (a,b,c))

noncomputable def CutRoutine.ofSolver (L : ∀ n, Solver n m) : CutRoutine m :=
  ⟨fun {n} G x t => (L n).solve (triple G (real x) t.1 t.2.1 t.2.2),
   fun {n} _ _ _ _ _ _ => (L n).minimum _⟩

def restrict (D : Label m) (x : QVector m) : QVector m :=
  fun e => if e ∈ D then x e else 0

lemma restrict_real (D : Label m) (x : QVector m) :
    real (restrict D x) = mask D (real x) := by
  ext e
  by_cases h : e ∈ D <;> simp [real,restrict,mask,h]

/-- Renumber a restricted graph in increasing order. Number the contracted
vertex zero and put the other vertices after it in increasing order. -/
def numbering (U : Finset (Fin n)) (hu : U.Nonempty) : Split U := by
  let a := U.min' hu
  have ha : a ∈ U := min'_mem U hu
  let l := (U.orderIsoOfFin rfl).symm
  let r := (Uᶜ.orderIsoOfFin rfl).symm
  let L := fun v => l (if h : v ∈ U then ⟨v,h⟩ else ⟨a,ha⟩)
  let R := fun v => if h : v ∈ Uᶜ then (r ⟨v,h⟩).succ else 0
  refine ⟨L,R,?_,?_,?_,?_,?_⟩
  · intro i
    obtain ⟨v,rfl⟩ := l.surjective i
    exact ⟨v,v.property,by simp [L,v.property]⟩
  · intro v hv w hw he
    change v ∈ U at hv
    change w ∈ U at hw
    simpa [L,hv,hw] using he
  · intro i
    cases i using Fin.cases with
    | zero => exact ⟨a,by simp [R,ha]⟩
    | succ j =>
      obtain ⟨v,rfl⟩ := r.surjective j
      exact ⟨v,by simp only [R,dite_eq_left v.property]⟩
  · intro v hv w hw he
    change v ∈ Uᶜ at hv
    change w ∈ Uᶜ at hw
    simpa only [R,dite_eq_left hv,dite_eq_left hw,Fin.succ_inj,
      EmbeddingLike.apply_eq_iff_eq,Subtype.mk.injEq] using he
  · intro v
    by_cases hv : v ∈ U <;> simp [R,hv]

namespace CutRoutine
variable (L : CutRoutine m)

def candidates (G : Graph n m) (x : QVector m) : Finset (Colex (Finset (Fin n))) :=
  (((univ : Finset (Triple n)).image fun t => (L.solve G x t).1).filter
    (fun W => 2 ≤ W.card ∧ W.card < n ∧
      ∑ e ∈ G.inside W, x e = (W.card:ℚ)-1)).image toColex

lemma candidate {W : Colex (Finset (Fin n))} (h : W ∈ L.candidates G x) :
    Tight G (real x) (ofColex W) := by
  obtain ⟨U,hu,rfl⟩ := mem_image.mp h
  obtain ⟨_,h2,hlt,he⟩ := mem_filter.mp hu
  rw [ofColex_toColex]
  refine ⟨h2,hlt,?_⟩
  unfold real
  exact_mod_cast he

lemma found (hn : 0 < n) (hx : real x ∈ G.poly) (ht : ∃ W, Tight G (real x) W) :
    (L.candidates G x).Nonempty := by
  obtain ⟨U,h2,hlt,he⟩ := ht
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp h2
  obtain ⟨c,_,hc⟩ := exists_mem_notMem_of_card_lt_card (s := U) (t := univ)
    (by simpa using hlt)
  have hac : a ≠ c := fun e => hc (e ▸ ha)
  have hbc : b ≠ c := fun e => hc (e ▸ hb)
  let N := triple G (real x) a b c
  let W := (L.solve G x (a,b,c)).1
  obtain ⟨hw,hm⟩ := N.optimum (G.nonneg hx) (show (0:ℝ) ≤ 1 by norm_num)
    (by simp [N,triple,hac.symm,hbc.symm]) (L.minimum G x hx a b c)
  obtain ⟨ha',hb',hc'⟩ := (triple_allowed G (real x) a b c W).mp hw
  have h2' : 2 ≤ W.card := one_lt_card.mpr ⟨a,ha',b,hb',hab⟩
  have hlt' : W.card < n := by
    have hh : W ⊂ univ := ⟨subset_univ _,fun h => hc' (h (mem_univ _))⟩
    simpa using card_lt_card hh
  have hlo : N.objective U ≤ N.objective W := hm U
    ((triple_allowed G (real x) a b c U).mpr ⟨ha,hb,hc⟩)
  have hhi := Graph.poly_rank hn hx W ⟨a,ha'⟩
  simp only [N,triple,Network.objective] at hlo
  have he' : ∑ e ∈ G.inside W, real x e = (W.card:ℝ)-1 := by linarith
  refine ⟨toColex W,mem_image.mpr ⟨W,mem_filter.mpr ⟨mem_image.mpr
    ⟨(a,b,c),mem_univ _,rfl⟩,h2',hlt',?_⟩,rfl⟩⟩
  unfold real at he'
  exact_mod_cast he'

/-- Choose the first candidate in colexicographic order. -/
def pick (G : Graph n m) (x : QVector m) (h : (L.candidates G x).Nonempty) :
    {W : Finset (Fin n) // W.Nonempty} :=
  let U := (L.candidates G x).min' h
  ⟨ofColex U,card_pos.mp (by
    have h2 := (L.candidate (min'_mem _ h)).1
    exact lt_of_lt_of_le (by decide : 0 < 2) h2)⟩

lemma pick_tight (h : (L.candidates G x).Nonempty) : Tight G (real x) (L.pick G x h).1 :=
  L.candidate (min'_mem _ h)

def terminal (G : Graph n m) (x : QVector m) : Formulation m :=
  .leaf n G (univ.filter fun e => x e = 0)

/-- The fuel decreases along every path. The second output records the
number of minimum cut calls in the whole binary recursion. -/
def build : ℕ → {n : ℕ} → Graph n m → QVector m → Formulation m × ℕ
  | 0, _, G, x => (terminal G x,0)
  | k+1, n, G, x =>
    if h : (L.candidates G x).Nonempty then
      let U := L.pick G x h
      let p := numbering U.1 U.2
      let D := G.inside U.1
      let l := build k (quotient G p.left) (restrict D x)
      let r := build k (quotient G p.right) (restrict Dᶜ x)
      (.split D l.1 r.1,l.2 + r.2 + Fintype.card (Triple n))
    else (terminal G x,Fintype.card (Triple n))

def batches (n : ℕ) : ℕ := 2 * max 1 (n-1) - 1

theorem build_spec (k : ℕ) (hn : 0 < n) (hk : n ≤ k) (hx : real x ∈ G.poly) :
    (L.build k G x).1.Models G (real x) ∧ (L.build k G x).2 ≤ batches n * n^3 := by
  induction k generalizing n x with
  | zero => omega
  | succ k ih =>
    rw [build]
    split
    · rename_i h
      let U := L.pick G x h
      let p := numbering U.1 U.2
      have ht : Tight G (real x) U.1 := L.pick_tight h
      have h2 := ht.1
      have hlt := ht.2.1
      have hc : U.1ᶜ.card + U.1.card = n := by simp
      have hv : U.1ᶜ.card + 1 < n := by omega
      have hl : real (restrict (G.inside U.1) x) ∈ (quotient G p.left).poly := by
        rw [restrict_real]
        exact p.left_feasible (rank_of_packing treePacking) hn hx ht
      have hr : real (restrict (G.inside U.1)ᶜ x) ∈ (quotient G p.right).poly := by
        rw [restrict_real]
        exact p.right_feasible (rank_of_packing treePacking) hn hx ht
      obtain ⟨hlm,hlc⟩ := ih (n := U.1.card) (by omega) (by omega) hl
      obtain ⟨hrm,hrc⟩ := ih (n := U.1ᶜ.card + 1) (by omega) (by omega) hr
      rw [restrict_real] at hlm hrm
      refine ⟨split_model p hn hx ht hlm hrm,?_⟩
      have hb : batches n = batches U.1.card + batches (U.1ᶜ.card + 1) + 1 := by
        unfold batches
        omega
      rw [hb,add_mul,add_mul,one_mul,triples]
      refine Nat.add_le_add_right (add_le_add (hlc.trans ?_) (hrc.trans ?_)) _
      · gcongr
      · gcongr
    · rename_i h
      have hs := mt (L.found hn hx) h
      have hh := leaf_model hn hx hs
      have he : (univ.filter fun e => real x e = 0) = (univ.filter fun e => x e = 0) := by
        ext e
        simp [real]
      rw [he] at hh
      refine ⟨hh,?_⟩
      rw [triples]
      exact Nat.le_mul_of_pos_left _ (by unfold batches; omega)

end CutRoutine
end ThinTrees.CostLP

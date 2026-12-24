module

public import ThinTrees.SigningTimeAssign
public import ThinTrees.Trim

@[expose] public section

/-! # Explicit pruning to the union of computed quotient trees

Use the increasing enumeration of the union. The ownership witness
belongs only to the Packed proof; the algorithm stores the ordered
labels and their restrictions.
-/

noncomputable section
namespace ThinTrees.Pool
open Finset PackingAlgorithm

variable {n m b t q : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}

def unionOf (U : Family m b) := univ.biUnion U

def ordered (U : Family m b) : Fin (unionOf U).card ↪ Fin m :=
  ((unionOf U).orderIsoOfFin rfl).toEquiv.toEmbedding.trans (Function.Embedding.subtype _)

theorem ordered_spec {S : Finset (Fin m)} (U : Family m b)
    (h : Valid G (mark S) U) :
    (∀ i, ordered U i ∈ S) ∧ Frame.Packed (G.restrict (ordered U)) b := by
  let A := unionOf U
  have mem (e : Fin m) (he : e ∈ A) : ∃ i, e ∈ U i := by simpa [A,unionOf] using he
  have sub (i) {e} (he : e ∈ U i) : e ∈ A := mem_biUnion.mpr ⟨i,mem_univ _,he⟩
  have hle {i e} (h : e ∈ U i) : 1 ≤ ∑ j, mark (U j) e := by
    simpa [mark,h] using (single_le_sum (f := fun j => mark (U j) e)
      (fun j _ => Nat.zero_le _) (mem_univ i))
  have uniq {i j e} (hi : e ∈ U i) (hj : e ∈ U j) : i = j := by
    by_contra he
    have hh := sum_le_sum_of_subset (f := fun j => mark (U j) e)
      (Finset.subset_univ {i,j})
    have := hh.trans (h.2 e)
    rw [Finset.sum_pair he] at this
    simp only [mark,ite_eq_left hi,ite_eq_left hj] at this
    split at this <;> omega
  let g := (A.orderIsoOfFin rfl).toEquiv
  have hf (i) : ordered U i ∈ A := (g i).property
  choose owner howner using fun i => mem _ (hf i)
  refine ⟨?_,owner,?_⟩
  · intro i
    by_contra he
    have hh := (hle (howner i)).trans (h.2 _)
    simp [mark,he] at hh
  intro i
  rw [G.tree_restrict, show (univ.filter fun e => owner e = i).map (ordered U) = U i by
    ext e
    constructor
    · intro he
      obtain ⟨j,hj,rfl⟩ := mem_map.mp he
      rw [← (mem_filter.mp hj).2]
      exact howner j
    · intro he
      obtain ⟨j,hj⟩ := g.surjective ⟨e,sub i he⟩
      have hfe : ordered U j = e := congrArg Subtype.val hj
      exact mem_map.mpr ⟨j,mem_filter.mpr ⟨mem_univ _, uniq (howner j) (hfe.symm ▸ he)⟩,hfe⟩]
  exact h.1 i

variable (P : Pool T) (keep : Finset P.Edge)

structure Restriction (b : ℕ) where
  Q : Bundle T b
  count : Q.q = P.q
  kept : ∀ e, ∃ f ∈ keep, Q.label e = P.label f

def restrictTo (U : ∀ i, Family (P.ne i) b)
    (hu : ∀ i, Valid (P.H i) (mark (P.selected keep i)) (U i)) :
    P.Restriction keep b := by
  let k := fun i => (unionOf (U i)).card
  let f := fun i => ordered (U i)
  let incl : (Σ i, Fin (k i)) → P.Edge := fun e => ⟨e.1,f e.1 e.2⟩
  have hinj : Function.Injective incl := by
    rintro ⟨i,e⟩ ⟨j,d⟩ he
    simp [incl] at he
    obtain ⟨rfl,h⟩ := he
    exact congrArg (Sigma.mk i) ((f i).injective (eq_of_heq h))
  have hv (i) := ordered_spec (U i) (hu i)
  refine ⟨⟨P.q,P.nv,k,fun i => (P.H i).restrict (f i),P.label ∘ incl,
    fun i => (hv i).2,?_,?_⟩,rfl,?_⟩
  · intro w hw
    refine le_trans ?_ (P.subset w hw)
    exact sum_le_sum_of_injOn incl hinj.injOn (Finset.subset_univ _)
      (fun _ _ => le_rfl) (fun _ _ _ => hw _)
  · intro W hw
    obtain ⟨V,hv,hh⟩ := P.glue (fun i => (W i).map (f i))
      (fun i => ((P.H i).tree_restrict (f i) (W i)).mp (hw i))
    refine ⟨V,hv,fun w hn => (hh w hn).trans ?_⟩
    simp [sum_map,incl]
    exact le_rfl
  · rintro ⟨i,e⟩
    exact ⟨⟨i,f i e⟩,(mem_filter.mp ((hv i).1 e)).2,rfl⟩

abbrev Solvers (P : Pool T) (q : ℕ) := ∀ i, Optimizer (P.ne i) t 1 q

variable (o : P.Solvers q)

def projected (b : ℕ) (i : Fin P.q) :=
  compute (o i) (P.H i) b (mark (P.selected keep i))

theorem projected_spec {B : ℕ}
    (hd : ∀ i, (((P.group i) \ keep).card : ℝ) ≤ 2 * (B : ℝ))
    (hs : P.Strength (b+2*(B:ℝ))) (hb : 1 ≤ b) (hbt : b ≤ t) (i : Fin P.q) :
    Valid (P.H i) (mark (P.selected keep i)) (P.projected keep o b i).1 ∧
    (P.projected keep o b i).2 ≤ P.ne i*(t*((q+1)*t*P.ne i)) + t*P.ne i := by
  have hc (e) : mark (P.selected keep i) e ≤ 1 := by unfold mark; split <;> simp
  have hp := P.retained keep hd hs i
  have hg : (P.H i).trees.Nonempty := by
    obtain ⟨U,hu,_⟩ := treePacking _ _ b hp
    exact ⟨_, hu ⟨0,hb⟩⟩
  obtain ⟨hv,hq⟩ := compute_spec (o i) hg hbt hc ((criterion hg).mpr hp)
  refine ⟨hv,hq.trans ?_⟩
  have hm : ∑ e, mark (P.selected keep i) e ≤ P.ne i :=
    (sum_le_sum fun e _ => hc e).trans (by simp)
  gcongr

def project {B : ℕ}
    (hd : ∀ i, (((P.group i) \ keep).card : ℝ) ≤ 2 * (B : ℝ))
    (hs : P.Strength (b+2*(B:ℝ))) (hb : 1 ≤ b) (hbt : b ≤ t) : P.Restriction keep b :=
  P.restrictTo keep (fun i => (P.projected keep o b i).1)
    (fun i => (P.projected_spec keep o hd hs hb hbt i).1)

end ThinTrees.Pool

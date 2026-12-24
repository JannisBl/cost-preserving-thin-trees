module

public import ThinTrees.MarginalLP

@[expose] public section

/-! # Deterministic oracle reduction for Corollary 1.2

This is the recorded-subsystem argument of Blauth and Zenklusen, proof
of Corollary B.1 (`tex/marginals.tex`). The algorithm takes the general
GLS feasibility controller and an explicit basic LP solver as arguments.
The number of oracle calls, dimension of the LP and coordinate sizes of
the queries have polynomial upper bounds depending on the controller's exponent.
-/

namespace ThinTrees.Marginal
open Finset
variable {m n : ℕ} {x : QVector m} {G : Graph n m} {C : ℝ}
  {round : QVector m → Label m} {A : List (Label m)}

/-- Do not call the LP solver if the integral target was itself returned. -/
def finish (lp : BasicLP) (x : QVector m) (A : List (Label m)) : Result m :=
  if ∃ T ∈ A, normal x T = 0 then ⟨columns x A,fun _ => 1⟩
  else lp.solve x (columns x A)

def compute (D : Ellipsoid) (lp : BasicLP) (x : QVector m)
    (round : QVector m → Label m) : Result m :=
  finish lp x (collect D x round (limit D x))

theorem finish_basic {D : Ellipsoid} (lp : BasicLP) (h : Run D x round (limit D x) A) :
    Basic x (columns x A) (finish lp x A) := by
  unfold finish
  split
  · rename_i hz
    rw [columns,ite_eq_left hz]
    obtain ⟨T,hT,he⟩ := hz
    have hs : A.toFinset.filter (fun U => normal x U = 0) = {T} := by
      ext U
      rw [mem_filter,mem_singleton]
      constructor
      · exact fun hU => incidence_injective
          ((normal_zero x U hU.2).trans (normal_zero x T he).symm)
      · rintro rfl
        exact ⟨List.mem_toFinset.mpr hT,he⟩
    rw [hs]
    refine ⟨Subset.refl _,fun _ _ => zero_lt_one,by simp,?_,?_⟩
    · intro i
      simp [normal_zero x T he]
    · let : Subsingleton ↥(({T} : Finset (Label m)).image incidence) :=
        ⟨fun u v => Subtype.ext (by
          have hu := u.property
          have hv := v.property
          simp at hu hv
          exact hu.trans hv.symm)⟩
      exact affineIndependent_of_subsingleton _ _
  · exact lp.correct _ _ (basic_exists h.hull)

/-- At most (m + bits(x) + 3)^k rational oracle calls. Each newly
returned row has coordinate bit bound bits(x)+1. There are at most that
many collected labels as queries, and the final LP has only m+1 equalities. -/
theorem compute_correct (D : Ellipsoid) (lp : BasicLP) (hr : Rounds G C x round) :
    let N := (m + bits x + 3)^D.exponent
    let A := collect D x round N
    let z := compute D lp x round
    A.length ≤ N ∧ (columns x A).card ≤ N ∧
    (∀ T ∈ A, Encoded (bits x + 1) (normal x T) ∧
      ∃ c, Encoded N c ∧ round c = T) ∧
    Basic x (columns x A) z ∧ z.support.card ≤ max 1 m ∧
    (∀ T ∈ z.support, T ∈ G.trees ∧ incidence T ∈ G.face (real x) ∧ G.Thin C (real x) T) ∧
    RationalMarginals G C (real x) := by
  have he : (m + bits x + 3)^D.exponent = limit D x := by
    unfold limit budget
    congr 1
  rw [he]
  let A := collect D x round (limit D x)
  have h : Run D x round (limit D x) A := collect_correct _ _ _ hr _ le_rfl
  have hs : ∀ T ∈ columns x A, incidence T ∈ G.good C (real x) :=
    fun _ hT => h.good hr hT
  have hb := finish_basic lp h
  refine ⟨h.bound,h.size,fun T ht => ⟨normal_bits _ _,h.answers T ht⟩,hb,hb.size hs,
    fun T hT => ?_,hb.marginals hs⟩
  obtain ⟨U,hU,hTU,hf,ht⟩ := hs T (hb.sub hT)
  rw [incidence_injective hTU]
  exact ⟨hU,hTU ▸ hf,ht⟩

end ThinTrees.Marginal

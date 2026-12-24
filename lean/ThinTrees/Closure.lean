module

public import ThinTrees.ClosureDense
public import ThinTrees.ClosureCapacity

@[expose] public section

/-! # Cut-based searches and the size of the initial multigraph

The solver interface in `ClosureSearch` is independent of how a
minimum directed cut is found. Only the closure network uses the common
denominator for capacities. The packing network uses the floors at
scale 2m, even when input denominators are much larger than m.
-/

noncomputable section
namespace ThinTrees
open Finset

variable {n m : ℕ} {G : Graph (n+1) m} {x : EdgeVec m}

/-- The copy count is a single integer division for each rational input. -/
theorem copies_exact (x : EdgeVec m) (e : Fin m) {p d : ℕ} (hd : 0 < d) (he : (d:ℝ)*x e = p) :
    copies x e = 2*m*p / d := by
  have h : (2:ℝ) * m * x e = ((2*m*p:ℕ):ℝ) / d := by
    rw [eq_div_iff (by positivity)]
    push_cast
    rw [← he]
    ring
  rw [copies,h,Nat.floor_div_natCast,Nat.floor_natCast]

namespace Product

/-- An actual record of the initial multigraph, with the quotient
index, its local edge index and the copy index. -/
abbrev InitialRecord (P : Product G x) :=
  Σ a : (Σ i, Fin (P.ne i)), Fin (copies x (P.label a))

theorem generated (P : Product G x) (hx : x ∈ G.poly) :
    Fintype.card P.InitialRecord ≤ 2*m*n := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  refine le_trans ?_ (G.total_copies hx)
  exact sum_le_sum_of_injOn P.label P.label.injective.injOn (subset_univ _)
    (fun _ _ ↦ le_rfl) (fun _ _ _ ↦ Nat.zero_le _)

/-- Size of the explicit multigraph, partition capacities, and the
resulting pack bound all hold for the same decomposition. -/
theorem initial_bounds (P : Product G x) (hx : x ∈ G.poly) (nw : TreePackingTheorem) :
    Fintype.card P.InitialRecord ≤ 2*m*n ∧
    (∀ i k (p : Fin (P.nv i) → Fin (k+1)), Function.Surjective p →
      m*k ≤ ∑ e ∈ (P.H i).crossing p, copies x (P.label ⟨i,e⟩)) ∧
    ∃ T : Pack G x m, (∀ e, T.usage e ≤ copies x e) ∧
      ∀ s, T.load s ≤ 2*(m:ℝ)*mass G s x := by
  obtain ⟨T,hT⟩ := P.initial nw
  refine ⟨P.generated hx,P.capacity,T,hT,fun s ↦ ?_⟩
  rw [mass,mul_sum]
  exact sum_le_sum fun e _ ↦ (Nat.cast_le.mpr (hT e)).trans (copies_le x (G.nonneg hx) e)

end Product
end ThinTrees

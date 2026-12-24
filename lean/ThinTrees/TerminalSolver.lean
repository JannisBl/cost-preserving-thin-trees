module

public import ThinTrees.TerminalBall
public import ThinTrees.TerminalOracle
public import ThinTrees.TerminalObjective

@[expose] public section

/-! The terminal SDP uses the same finite rational ellipsoid iteration
as the threshold solver. Ground the slack at a path endpoint. The
optimality postcondition is independent of the chosen ground. -/

noncomputable section
namespace ThinTrees.Midpoint.SDP.Ellipsoid
open Matrix SmoothedSDP.Ellipsoid
open scoped Classical

variable {V E G D : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (P : Program V E G D) (σ : E → ℝ)

/-- Prefer a vertex with no outgoing path edge. This is the last
position for an ordered path, including the singleton case. -/
def ground? : Option V :=
  let l := (Finset.univ : Finset V).toList
  (l.find? fun i => decide (∀ j, (i,j) ∉ P.path)).or l.head?

omit [Fintype E] [DecidableEq E] in
theorem ground_some (v : V) : ∃ g, ground? P = some g := by
  let l := (Finset.univ : Finset V).toList
  have h : l ≠ [] := List.ne_nil_of_mem (a := v) (by simp [l])
  obtain ⟨k,hk⟩ := Option.ne_none_iff_exists'.mp (mt List.head?_eq_none_iff.mp h)
  dsimp only [ground?]
  cases he : l.find? (fun i => decide (∀ j, (i,j) ∉ P.path)) with
  | some i => exact ⟨i,rfl⟩
  | none => exact ⟨k,hk⟩

def solve (δ : ℚ) : RationalVariables V E :=
  match ground? P with
  | none => rationalCenter σ
  | some g => solution P σ (oracle P σ g) (exponent V E (rational P.C) δ)

/-- The rational output satisfies the precise dKV guarantee used by
the rounding step. The promises quantified by DKV are discharged by
the explicit inner and outer estimates for this particular family. -/
theorem dkv (v : V) (hs : Setup P v) (hunit : ∑ e, P.p e = 1) :
    DKV P σ v (solve P σ) := by
  intro c ε p hc he hp Z r R _ _ _ _ _ δ hδ
  obtain ⟨g,hg⟩ := ground_some P v
  have hsetup : Setup P g := ⟨hs.size,hs.path_len,hs.path,hs.coeff,hs.eps⟩
  unfold solve
  rw [hg]
  refine solution_spec P σ (oracle P σ g) _ g hsetup p hp ?_ δ
    (fun _ hx => ball hsetup hunit (rational_eq hc) hδ hx)
  intro x
  have h := oracle_spec P σ g c ε hc he x
  cases hx : oracle P σ g x <;> rw [hx] at h <;> exact h

end ThinTrees.Midpoint.SDP.Ellipsoid

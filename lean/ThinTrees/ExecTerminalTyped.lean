module

public import ThinTrees.ExecTerminalOrder
public import ThinTrees.ExecTerminalSolve

@[expose] public section

/-! # Terminal solver in path order

Ground precisely the final position of the supplied path. Full scalar
and pivot scans give the same feasibility and objective guarantees for
every ground used in the dKV statement. -/

noncomputable section
namespace ThinTrees.ExecTerminal
open Marginal Midpoint Midpoint.SDP Midpoint.SDP.Ellipsoid
open RuntimeRetained (V Coord)
open Runtime.PrizeWalk (Token)
open Runtime.PrizeRows (labelOrder)
open ThinTrees.Runtime (maskOf)

abbrev Data := Runtime.Halving.Form

variable {m : ℕ} {O : Label m} {G D : Type}
  (P : Program (V O) ↥O G D) (ord : Active.Order O) (ho : O.Nonempty)

def last (ord : Active.Order O) (ho : O.Nonempty) : V O :=
  have : Nonempty ↥O := ho.to_subtype
  let n := Fintype.card (V O)
  ord.symm ⟨n-1,Nat.sub_lt Fintype.card_pos (by decide)⟩

theorem last_eq (v : V O) : v = last ord ho ↔ (ord v).val + 1 = Fintype.card (V O) := by
  rw [last,← ord.injective.eq_iff,Equiv.apply_symm_apply,← Fin.val_inj]
  change (ord v).val = Fintype.card (V O) - 1 ↔ (ord v).val + 1 = Fintype.card (V O)
  have hlt : (ord v).val < Fintype.card (V O) := (ord v).isLt
  omega

def solver (P : Program (V O) ↥O G D) (ord : Active.Order O) (ho : O.Nonempty) :
    MoveSearch.Solver O :=
  fun R δ => solution P (signs O R)
    (oracle P (signs O R) (last ord ho) (scalars O).elems (pivots O).elems)
    (exponent (V O) ↥O (rational P.C) δ)

theorem dkv (hs : P.RootSetup ord) (hC : 1 ≤ P.C) (R : Label m) (g : V O) :
    DKV P (signs O R) g (solver P ord ho R) := by
  intro c ε p hc he hp Z r t _ _ _ _ _ δ hδ
  obtain ⟨v,hv,h⟩ := hs.terminal_setup hC ho
  rw [(last_eq ord ho _).mpr hv] at h
  refine solution_spec P _ _ _ _ h p hp ?_ δ
    (fun _ hx => ball h hs.normalized (rational_eq hc) hδ hx)
  intro x
  exact oracle_spec P _ _ _ _ (scalars O).all (pivots O).all c ε hc he x

structure Represents (f : Data) : Prop where
  mask : f.1.1 = maskOf O
  weights : ∃ w : ↥O → ℚ,
    (∀ i, (w i:ℝ) = P.p i) ∧ f.1.2 = List.ofFn (w ∘ labelOrder O)
  nodup : f.2.1.Nodup
  path : ∀ t, t ∈ f.2.1 ↔ ∃ ij ∈ P.path, Runtime.PrizePath.edge ij = t
  eps : (f.2.2.2.2.1:ℝ) = P.ε
  coeff : (f.2.2.2.2.2:ℝ) = P.C
  left : ∀ i, P.left i = (i,false)
  right : ∀ i, P.right i = (i,true)

end ThinTrees.ExecTerminal

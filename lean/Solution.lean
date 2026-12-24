module

-- Both HexBasic.List and Mathlib generate List.zipWith.eq_2. Load Hex
-- first so Lean uses the same generated equation proof as in Challenge.
public import HexBasic.List
public import Mathlib
public import Cslib.Computability.Encoding.Basic
public import Cslib.Computability.Machines.Turing.MultiTape.Deterministic
public import Statements

/-!
# Proofs for the four main statements

The declarations compared in comparator.json are the original theorems
in the namespace ThinTrees.Paper, re-exported by this module. Their proofs
are in Statements.lean. The independent Challenge is never imported here.
-/

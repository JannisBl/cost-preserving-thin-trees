module

public import ThinTrees.PrizeConstruction
public import ThinTrees.Closure
public import ThinTrees.Stopping

@[expose] public section
/-! # From the initial rational packing to the face routine used by both LPs

The input to the loop is a product with an initial packing, together with
an attempt function. The bound K on unsuccessful attempts occurs only in
the specification of the loop. The existence theorem at the end obtains
these inputs by choice, using the proof of simultaneous repacking.
-/

noncomputable section
namespace ThinTrees.FaceAlgorithm
open Marginal PrizeAlgorithm

variable {n m : ℕ} {G : Graph (n+1) m} {z : QVector m} {K : ℕ} {A : ℝ}

def capacity (z : QVector m) (e : Fin m) :=
  2 * m * (z e).num.natAbs / (z e).den

theorem capacity_eq (hz : real z ∈ G.poly) (e : Fin m) :
    capacity z e = copies (real z) e := by
  have hq : 0 ≤ z e := by exact_mod_cast (show (0:ℝ) ≤ (z e:ℝ) from G.nonneg hz e)
  have hd : 0 < ((z e).den:ℚ) := by exact_mod_cast (z e).den_pos
  have he := (div_eq_iff hd.ne').mp (z e).num_div_den
  have hnum : (0:ℚ) ≤ (z e).num := he.ge.trans' (mul_nonneg hq hd.le)
  have hf : ((z e).den:ℚ) * z e = (z e).num.natAbs := by
    rw [mul_comm, ← he]
    have hp : 0 ≤ (z e).num := by exact_mod_cast hnum
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg hp]
  symm
  apply copies_exact _ _ (z e).den_pos
  unfold real
  exact_mod_cast hf

structure Input (G : Graph (n+1) m) (z : QVector m) where
  product : Product G (real z)
  initial : Pack G (real z) m
  step : Pack.Attempt G (real z)

structure Input.Valid (I : Input G z) (K : ℕ) (A : ℝ) : Prop where
  used : ∀ e, I.initial.usage e ≤ capacity z e
  succeeds : Pack.SucceedsAbove I.step K A

def Input.run (I : Input G z) : Label m :=
  if hm : 0 < m then
    (Pack.execute I.step (Nat.log 2 m) m hm I.initial).val
  else ∅

def constant (K : ℕ) (A : ℝ) := K * Real.exp (8*A / (ratio-1)) * 2

theorem constant_pos (hK : 1 ≤ K) (A : ℝ) : 0 < constant K A := by
  unfold constant
  positivity

theorem Input.Valid.correct {I : Input G z} (hi : I.Valid K A) (hz : real z ∈ G.poly)
    (hK : 1 ≤ K) (ha : 0 ≤ A) :
    Fintype.card I.product.InitialRecord ≤ 2*m*n ∧
    I.run ∈ G.faceBases (real z) ∧ G.Thin (constant K A) (real z) I.run := by
  refine ⟨I.product.generated hz,?_⟩
  unfold Input.run
  split
  · rename_i hm
    refine ⟨(Pack.execute I.step (Nat.log 2 m) m hm I.initial).property, fun s _ => ?_⟩
    have hload : I.initial.load s / m ≤ 2 * mass G s (real z) := by
      rw [div_le_iff₀ (by positivity), mul_comm _ (m:ℝ), ← mul_assoc,
        mul_comm (m:ℝ) 2, mass, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro e _
      have hu := hi.used e
      rw [capacity_eq hz] at hu
      exact (Nat.cast_le.mpr hu).trans (copies_le _ (G.nonneg hz) e)
    have hb : 0 ≤ 8*A / (ratio-1) :=
      div_nonneg (by positivity) (sub_nonneg.mpr ratio_gt.le)
    have henv : envelope A m ≤ Real.exp (8*A / (ratio-1)) :=
      Real.exp_le_exp.mpr (mul_le_of_le_one_right hb (sub_le_self _ (rate_nonneg m)))
    apply (Pack.execute_bound I.step hK ha hi.succeeds _ m hm le_rfl I.initial s).trans
    rw [constant,mul_assoc _ 2]
    exact mul_le_mul (mul_le_mul_of_nonneg_left henv (Nat.cast_nonneg _)) hload
      (div_nonneg (I.initial.nonneg s) (by positivity)) (by positivity)
  · rename_i hm
    have h0 : m = 0 := by omega
    subst m
    have hf := G.mem_face hz
    rw [G.face_hull] at hf
    obtain ⟨_,T,hT,_⟩ := convexHull_nonempty_iff.mp ⟨_,hf⟩
    have : T = ∅ := by ext i; exact Fin.elim0 i
    subst T
    exact ⟨hT,fun s _ => by simp [Graph.cut]⟩

/-- Uniform constants. For invalid inputs the total function is immaterial. -/
theorem routine (nw : TreePackingTheorem)
    (prod : ∀ {n m : ℕ} (G : Graph (n+1) m) (x : EdgeVec m), x ∈ G.poly → Nonempty (Product G x))
    (repack : Repacking) :
    ∃ Cf : ℝ, 0 < Cf ∧ ∀ {n m : ℕ} (G : Graph n m), 0 < n → Nonempty (FaceRoutine G Cf) := by
  classical
  obtain ⟨K,A,hK,ha,proc⟩ := Pack.procedure repack
  refine ⟨constant K A,constant_pos hK _,?_⟩
  intro n m G hn
  cases n with
  | zero => omega
  | succ n =>
    have prep (z : QVector m) (hz : real z ∈ G.poly) : ∃ I : Input G z, I.Valid K A := by
      obtain ⟨P⟩ := prod G _ hz
      obtain ⟨_,_,T,hT,_⟩ := P.initial_bounds hz nw
      obtain ⟨step,hs⟩ := proc G _ hz
      exact ⟨⟨P,T,step⟩,fun e => (hT e).trans_eq (capacity_eq hz e).symm,hs⟩
    refine ⟨⟨fun z => if hz : real z ∈ G.poly then (prep z hz).choose.run else ∅,?_⟩⟩
    intro z hz
    rw [dite_eq_left hz]
    exact ((prep z hz).choose_spec.correct hz hK ha).2

end ThinTrees.FaceAlgorithm

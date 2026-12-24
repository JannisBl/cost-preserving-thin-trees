module

public import ThinTrees.CostConstruction
public import ThinTrees.MarginalTimeWeights
public import ThinTrees.ClosureCapacity
public import ThinTrees.TimePoly

@[expose] public section

/-! # Size of every minimum-cut query in the signed-cost reduction

The recursive construction retains the input labels and masks their
weights. At each node there is one batch of triples. There are no
denominator-many copies of an edge in these networks.
-/

namespace ThinTrees.CostLP
open Marginal Finset Decomposition

variable {m n b N : ℕ} {G : Graph n m} {x : QVector m}

theorem restrict_bits (D : Label m) (x : QVector m) : bits (restrict D x) ≤ bits x := by
  refine Finset.sup_le fun i _ => ?_
  have h : width (x i) ≤ bits x := le_sup (f := fun i => width (x i)) (mem_univ i)
  by_cases hi : i ∈ D
  · simpa only [restrict,hi,ite_true,width] using h
  have hp : 1 ≤ (x i).den.size := by
    by_contra! h₀
    have := Nat.size_le.mp (show (x i).den.size ≤ 0 by omega)
    have := (x i).den_pos
    simp at *
  change width (restrict D x i) ≤ bits x
  simpa [restrict,hi,width] using hp.trans ((le_max_right _ _).trans h)

theorem cap_bits (x : QVector m) : bits (cap x) ≤ bits x + 2 := by
  apply Encoded.bits_le (b := bits x + 1)
  intro i
  obtain ⟨p,q,hq,hp,hd,he⟩ := input_bits x i
  refine ⟨2*p,q,hq,?_,?_,?_⟩
  · rw [Int.natAbs_mul,pow_succ]; norm_num; omega
  · rw [pow_succ]; omega
  · rw [cap,he]; push_cast; ring

def capacityBits (N m b : ℕ) := (m+N+1) + b*(m+2)

/-- Capacities after a single positive common scaling of the batch. -/
def CutSize (N b : ℕ) (G : Graph n m) (x : QVector m) : Prop :=
  n ≤ N ∧ bits x ≤ b ∧ real x ∈ G.poly ∧
  Fintype.card (Closure.Node n m) ≤ N+m+2 ∧
  Fintype.card (Closure.Arc n m) ≤ 3*N+3*m ∧
  ∀ a u v, ∃ B : ℕ, 0 < B ∧ B ≤ 2^capacityBits N m b ∧
    ∀ i, ∃ z : ℕ, z ≤ 2^capacityBits N m b ∧
      (B:ℝ) * ((Closure.triple G (real x) a u v).arc i).2.2 = z

theorem cut_size (hx : real x ∈ G.poly) (hn : n ≤ N) (hb : bits x ≤ b) : CutSize N b G x := by
  obtain ⟨hV,hA⟩ := Closure.network_size n m
  refine ⟨hn,hb,hx,by omega,by omega,fun a u v => ?_⟩
  have he (e) : Closure.Encoded b (real x e) := by
    have h : width (x e) ≤ b := (le_sup
      (f := fun i => width (x i)) (mem_univ e)).trans hb
    have hq : ((x e).den:ℝ) * real x e = (x e).num := by
      unfold real
      exact_mod_cast (x e).den_mul_eq_num
    have hp : (0:ℝ) ≤ (x e).num := hq ▸ mul_nonneg (Nat.cast_nonneg _) (G.nonneg hx e)
    refine ⟨(x e).num.natAbs,(x e).den,(x e).den_pos,
      (Nat.size_le.mp ((le_max_left _ _).trans h)).le,
      (Nat.size_le.mp ((le_max_right _ _).trans h)).le,?_⟩
    rw [hq,← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs,abs_of_nonneg hp]
  obtain ⟨B,hB,hb',hcap⟩ := (Closure.triple G (real x) a u v).capacity_bound he
    (show Closure.Encoded b 1 from ⟨1,1,by decide,one_le_pow₀ (by decide),one_le_pow₀ (by decide),by simp⟩)
  refine ⟨B,hB,hb'.trans (Nat.pow_le_pow_right (by decide) ?_),fun i => ?_⟩
  · unfold capacityBits; nlinarith
  obtain ⟨z,hz,hz'⟩ := hcap i
  refine ⟨z,hz.trans ?_,hz'⟩
  rw [capacityBits,pow_add]
  exact Nat.mul_le_mul_right _ ((show m+n+1 ≤ m+N+1 by omega).trans Nat.lt_two_pow_self.le)

namespace Formulation

def nodes : Formulation m → ℕ
  | .leaf .. => 1
  | .split _ L R => L.nodes + R.nodes + 1

def maxOrder : Formulation m → ℕ
  | .leaf n _ _ => n
  | .split _ L R => max L.maxOrder R.maxOrder

end Formulation

namespace CutRoutine
variable (L : CutRoutine m)

/-- The quantified children refer exactly to the masks and quotient maps
used by the solver, at every depth and for either branching outcome. -/
def Sized (N b : ℕ) : ℕ → {k : ℕ} → Graph k m → QVector m → Prop
  | 0, _, _, _ => True
  | j+1, _, H, y =>
    CutSize N b H y ∧ ∀ h : (L.candidates H y).Nonempty,
      let U := L.pick H y h
      let p := numbering U.1 U.2
      let D := H.inside U.1
      Sized N b j (quotient H p.left) (restrict D y) ∧
        Sized N b j (quotient H p.right) (restrict Dᶜ y)

theorem size_rec (k : ℕ) (hx : real x ∈ G.poly) (hn : 0 < n)
    (hn' : n ≤ N) (hb : bits x ≤ b) :
    L.Sized N b k G x ∧ (L.build k G x).1.nodes ≤ batches n ∧
      (L.build k G x).1.maxOrder ≤ n := by
  induction k generalizing n x with
  | zero =>
    exact ⟨trivial,show 1 ≤ batches n by unfold batches; omega,le_rfl⟩
  | succ k ih =>
    have hc := cut_size hx hn' hb
    rw [Sized,build]
    split
    · rename_i h
      let U := L.pick G x h
      let p := numbering U.1 U.2
      let D := G.inside U.1
      have ht : Tight G (real x) U.1 := L.pick_tight h
      have h₂ := ht.1
      have h₃ := ht.2.1
      have hv : U.1ᶜ.card + U.1.card = n := by simp
      have hl : real (restrict D x) ∈ (quotient G p.left).poly := by
        rw [restrict_real]; exact p.left_feasible (rank_of_packing treePacking) hn hx ht
      have hr : real (restrict Dᶜ x) ∈ (quotient G p.right).poly := by
        rw [restrict_real]; exact p.right_feasible (rank_of_packing treePacking) hn hx ht
      obtain ⟨ls,lc,lo⟩ := ih hl (by omega) (by omega) ((restrict_bits D x).trans hb)
      obtain ⟨rs,rc,ro⟩ := ih hr (by omega) (by omega) ((restrict_bits Dᶜ x).trans hb)
      refine ⟨⟨hc,fun _ => ⟨ls,rs⟩⟩,?_,?_⟩
      · exact (Nat.add_le_add_right (Nat.add_le_add lc rc) 1).trans (by unfold batches; omega)
      exact max_le (lo.trans (by omega)) (ro.trans (by omega))
    · rename_i h
      exact ⟨⟨hc,fun hh => (h hh).elim⟩,show 1 ≤ batches n by unfold batches; omega,le_rfl⟩

end CutRoutine
end ThinTrees.CostLP

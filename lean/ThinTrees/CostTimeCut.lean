module

public import ThinTrees.CostTimeTrace

@[expose] public section

/-! # From the cost routine to integer-capacity minimum cut

Compute a single common denominator per batch and the scaled link
weights. Only the forcing arcs depend on the triple. The solver sees
a directed network with integer capacities and distinguished terminals.
The conversion introduces no new copies of links.
-/

namespace ThinTrees.CostLP.IntegerCut
open Marginal Finset Closure

variable {n m b N : ℕ} {G : Graph n m} {x : QVector m}

abbrev Data (n m : ℕ) := Arc n m → Node n m × Node n m × ℕ

def value (H : Data n m) (C : Cut n m) :=
  ∑ i, if on C (H i).1 = true ∧ on C (H i).2.1 = false then (H i).2.2 else 0

/-- Generic directed minimum cut. No candidate or tight-set data are
required by this oracle. The terminals have fixed sides by Closure.on. -/
structure Solver where
  solve {n m : ℕ} : Data n m → Cut n m
  minimum {n m : ℕ} (H : Data n m) (D : Cut n m) : value H (solve H) ≤ value H D

def scale (x : QVector m) := ∏ i, (x i).den

def scaled (x : QVector m) (i : Fin m) :=
  scale x / (x i).den * (x i).num.natAbs

def penalty (n : ℕ) (x : QVector m) := (∑ i, scaled x i) + scale x * n + scale x

def data (G : Graph n m) (x : QVector m) (t : Closure.Triple n) : Data n m :=
  let w := scaled x
  let d := scale x
  let u := penalty n x
  fun
  | .inl (.inl e) => (source,edge e,w e)
  | .inl (.inr v) => (vertex v,sink,d)
  | .inr (.inl (.inl e)) => (edge e,vertex (G.src e),u)
  | .inr (.inl (.inr e)) => (edge e,vertex (G.dst e),u)
  | .inr (.inr (.inl v)) => (source,vertex v,if v ∈ ({t.1,t.2.1} : Finset _) then u else 0)
  | .inr (.inr (.inr v)) => (vertex v,sink,if v ∈ ({t.2.2} : Finset _) then u else 0)

theorem scale_pos (x : QVector m) : 0 < scale x := prod_pos fun i _ => (x i).den_pos

theorem scaled_eq (hx : real x ∈ G.poly) (i : Fin m) :
    (scale x : ℝ) * real x i = scaled x i := by
  have hq : ((x i).den:ℝ) * real x i = (x i).num := by
    unfold real
    exact_mod_cast (x i).den_mul_eq_num
  have hp : (0:ℝ) ≤ (x i).num := hq ▸ mul_nonneg (Nat.cast_nonneg _) (G.nonneg hx i)
  have hd : (x i).den ∣ scale x := dvd_prod_of_mem _ (mem_univ i)
  have hd' : ((scale x / (x i).den:ℕ):ℝ) * (x i).den = scale x :=
    by exact_mod_cast Nat.div_mul_cancel hd
  have habs : ((x i).num.natAbs:ℝ) = (x i).num := by
    rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs,abs_of_nonneg hp]
  rw [scaled,Nat.cast_mul,habs,← hq,← mul_assoc,hd']

theorem cost_eq (hx : real x ∈ G.poly) (t : Closure.Triple n) (C : Cut n m) :
    (scale x:ℝ) * (triple G (real x) t.1 t.2.1 t.2.2).cost C = value (data G x t) C := by
  have he : (scale x:ℝ) * (triple G (real x) t.1 t.2.1 t.2.2).big = penalty n x := by
    simp only [Network.big,triple,penalty,one_mul,mul_add,mul_sum,mul_one,scaled_eq hx,
      Nat.cast_add,Nat.cast_sum,Nat.cast_mul]
  let H := triple G (real x) t.1 t.2.1 t.2.2
  have arc (i) : (data G x t i).1 = (H.arc i).1 ∧
      (data G x t i).2.1 = (H.arc i).2.1 ∧
      ((data G x t i).2.2:ℝ) = (scale x:ℝ) * (H.arc i).2.2 := by
    rcases i with ((e|v)|((e|e)|(v|v))) <;> refine ⟨rfl,rfl,?_⟩
    · exact (scaled_eq hx e).symm
    · exact (mul_one _).symm
    · exact he.symm
    · exact he.symm
    · by_cases hv : v ∈ ({t.1,t.2.1} : Finset (Fin n))
      · simp only [data,H,Network.arc,triple,ite_eq_left hv]; exact he.symm
      simp only [data,H,Network.arc,triple,ite_eq_right hv,Nat.cast_zero,mul_zero]
    · by_cases hv : v ∈ ({t.2.2} : Finset (Fin n))
      · simp only [data,H,Network.arc,triple,ite_eq_left hv]; exact he.symm
      simp only [data,H,Network.arc,triple,ite_eq_right hv,Nat.cast_zero,mul_zero]
  change (scale x:ℝ) * H.cost C = _
  rw [Network.cost,mul_sum,value,Nat.cast_sum]
  apply sum_congr rfl
  intro i _
  obtain ⟨ha,hb,hc⟩ := arc i
  rw [ha,hb,Nat.cast_ite,hc,Nat.cast_zero,mul_ite,mul_zero]

def routine (D : Solver) (m : ℕ) : CutRoutine m where
  solve G x t := D.solve (data G x t)
  minimum G x hx a b c C := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < scale x by exact_mod_cast scale_pos x)
    rw [cost_eq hx (a,b,c),cost_eq hx (a,b,c)]
    exact_mod_cast D.minimum _ _

theorem scale_bound (h : Marginal.bits x ≤ b) : scale x ≤ 2^(b*m) := by
  have hh (i) : width (x i) ≤ b :=
    (le_sup (f := fun i => width (x i)) (mem_univ i)).trans h
  have hu : scale x ≤ ∏ _i : Fin m, 2^b :=
    prod_le_prod fun i _ => (Nat.size_le.mp ((le_max_right _ _).trans (hh i))).le
  simpa [pow_mul] using hu

theorem weight_bound (h : Marginal.bits x ≤ b) (i) : scaled x i ≤ 2^(b*(m+1)) := by
  have hi : width (x i) ≤ b :=
    (le_sup (f := fun i => width (x i)) (mem_univ i)).trans h
  have hp := (Nat.size_le.mp ((le_max_left _ _).trans hi)).le
  unfold scaled
  rw [Nat.mul_add b m 1,mul_one,pow_add]
  exact Nat.mul_le_mul ((Nat.div_le_self _ _).trans (scale_bound h)) hp

theorem penalty_bound (h : Marginal.bits x ≤ b) (hn : n ≤ N) :
    penalty n x ≤ 2^capacityBits N m b := by
  let M := 2^(b*(m+1))
  have hw : (∑ i, scaled x i) ≤ m*M := by
    simpa [M] using sum_le_sum (s := univ) (fun i _ => weight_bound h i)
  have hd : scale x ≤ M := (scale_bound h).trans
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega)))
  rw [capacityBits,pow_add]
  have hh : penalty n x ≤ (m+N+1)*M := by
    rw [penalty,add_mul,add_mul,one_mul,mul_comm (scale x)]
    exact Nat.add_le_add (Nat.add_le_add hw (Nat.mul_le_mul hn hd)) hd
  exact hh.trans (Nat.mul_le_mul Nat.lt_two_pow_self.le
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega))))

theorem capacity_bound (h : Marginal.bits x ≤ b) (hn : n ≤ N)
    (t : Closure.Triple n) (i : Arc n m) : (data G x t i).2.2 ≤ 2^capacityBits N m b := by
  refine le_trans ?_ (penalty_bound h hn)
  rcases i with ((e|v)|((e|e)|(v|v)))
  · exact (single_le_sum (f := scaled x) (fun _ _ => Nat.zero_le _) (mem_univ e)).trans
      (by unfold penalty; omega)
  · exact Nat.le_add_left _ _
  · exact le_rfl
  · exact le_rfl
  · simp only [data]; split <;> omega
  · simp only [data]; split <;> omega

end ThinTrees.CostLP.IntegerCut

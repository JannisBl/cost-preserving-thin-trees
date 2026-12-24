module

public import ThinTrees.FormDyadic
public import ThinTrees.FormSchedule
public import ThinTrees.OptTimeArithmetic

@[expose] public section

/-! # Rational evaluation of the prices and perturbed distances

The sole numerical inputs are the entries of the test blocks. Even if
we recompute the entire block sum for every distance, the arithmetic
cost and the size of every operand are polynomial in the dimension,
the packing count and the input height.
-/

namespace ThinTrees.Form.Prices
open Matrix Finset Optimization
variable {n m t b z : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}
  {P : Pool T} {Q : Blocks P}

abbrev Data (P : Pool T) := Option P.Edge → Fin n → Fin n → ℚ

def Represents (R : Data P) (Q : Blocks P) (b : ℕ) :=
  ∀ k i j, (R k i j : ℝ) = Q k i j ∧ Bits b (R k i j)

theorem represent (h : ∀ k, Height b (Q k)) : ∃ R : Data P, Represents R Q b := by
  have he (k : Option P.Edge) (i j : Fin n) :
      ∃ r : ℚ, (r : ℝ) = Q k i j ∧ Bits b r := by
    obtain ⟨D,hd,hle,hg,hh⟩ := h k
    obtain ⟨p,hp⟩ := hg i j
    have hp' := hh i j
    rw [hp,← Int.cast_abs,← Int.natCast_natAbs] at hp'
    refine ⟨(p:ℚ)/D,?_,Bits.of_fraction (p := p) (q := D) (by omega)
       (by exact_mod_cast hp') (by simpa using hle) (by simp)⟩
    push_cast
    rw [div_eq_iff (by positivity),← hp,mul_comm]
  choose R hr using he
  exact ⟨R,hr⟩

def input (R : Data P) (v : ℚ) := ∃ k i j, v = R k i j

def unitQ (u : Vertex n) (i : Fin n) : ℚ := if u = i.succ then 1 else 0

def coord (u v : Vertex n) (i : Fin n) := unitQ u i - unitQ v i

def diagonal (A : Fin n → Fin n → ℚ) (u v : Vertex n) : ℚ :=
  ∑ i, ∑ j, A i j * (coord u v j * coord u v i)

def epsilonQ (n t : ℕ) : ℚ := 1 / (100 * ((n+1 : ℕ):ℚ)^2 * ((t*n : ℕ):ℚ))

def sumQ (R : Data P) (i j : Fin n) := ∑ k, R k i j

def distQ (R : Data P) (u v : Vertex n) :=
  diagonal (sumQ R) u v + if u = v then 0 else epsilonQ n t

def priceQ (R : Data P) (e : P.Edge) :=
  (up t 1 12:ℚ) * diagonal (R (some e)) (src P e) (dst P e)

theorem unit_eq (u : Vertex n) (i : Fin n) : (unitQ u i : ℝ) = Frame.unitAt ℝ u i := by
  cases u using Fin.cases with
  | zero => simp [unitQ,Frame.unitAt,Ne.symm (Fin.succ_ne_zero i)]
  | succ j => by_cases hj : i = j <;> simp [unitQ,Frame.unitAt,eq_comm,hj]

theorem diagonal_eq (A : Fin n → Fin n → ℚ) (Y : Mat n) (h : ∀ i j, (A i j:ℝ) = Y i j)
    (u v : Vertex n) : (diagonal A u v : ℝ) = dist₀ Y u v := by
  simp [diagonal,coord,unit_eq,dist₀,pair,direction,Matrix.trace,Matrix.mul_apply,vecMulVec,h]

variable {R : Data P}

theorem Represents.distance (h : Represents R Q b) (u v : Vertex n) :
    (distQ R u v:ℝ) = d Q u v := by
  have hh (i j : Fin n) : (sumQ R i j : ℝ) = totalTest Q i j := by
    simp [sumQ,totalTest,Matrix.sum_apply,fun k => (h k i j).1]
  by_cases h : u = v <;> simp [distQ,diagonal_eq _ _ hh,d,dist,epsilonQ,eps,size_trees,h]

theorem Represents.price (h : Represents R Q b) (e : P.Edge) :
    (priceQ R e:ℝ) = w Q e := by
  rw [priceQ,Rat.cast_mul,diagonal_eq _ (Q (some e)) (fun i j => (h _ i j).1),
    Rat.cast_natCast,(power_parameters t).1]
  rfl

variable {I : ℚ → Prop}

theorem unit_work (u : Vertex n) (i : Fin n) : Work I 2 (unitQ u i) := by
  unfold unitQ
  split
  · exact Work.one
  simpa using (Work.nat (I := I) 0).mono (show 0+1 ≤ 2 from by decide)

theorem coord_work (u v : Vertex n) (i : Fin n) : Work I 5 (coord u v i) :=
  (unit_work _ _).sub (unit_work _ _)

def diagCost (n a : ℕ) := 1+n*((1+n*(a+13))+1)

theorem diag_work (A : Fin n → Fin n → ℚ) (h : ∀ i j, Work I b (A i j)) (u v : Vertex n) :
    Work I (diagCost n b) (diagonal A u v) := by
  have he (i j : Fin n) : Work I (b+12) (A i j * (coord u v j * coord u v i)) :=
    (h i j).mul ((coord_work _ _ _).mul (coord_work _ _ _))
  simpa [diagCost,diagonal,Nat.add_assoc] using Work.sum univ _ (fun i _ => Work.sum univ _ (fun j _ => he i j))

theorem eps_work (n t : ℕ) : Work I (200+3*n+t*n) (epsilonQ n t) := by
  have h : Work I 101 100 := by simpa using Work.nat (I := I) 100
  exact (Work.one.div ((h.mul ((Work.nat (n+1)).pow 2)).mul (Work.nat (t*n)))).mono (by omega)

def priceCost (n t b : ℕ) := (t+1) + diagCost n (b+1) + 1
def distCost (n t b : ℕ) := diagCost n (1+(t*n+1)*(b+2)) + (200+3*n+t*n) + 1

theorem Represents.read (h : Represents R Q b) (k : Option P.Edge) (i j : Fin n) :
    Work (input R) (b+1) (R k i j) := .read ⟨k,i,j,rfl⟩ (h k i j).2

theorem Represents.price_work (h : Represents R Q b) (e : P.Edge) :
    Work (input R) (priceCost n t b) (priceQ R e) := by
  have hu : up t 1 12 ≤ t := (power_limit (by decide) (by decide) t).1
  exact ((Work.nat (up t 1 12)).mul (diag_work _ (h.read (some e)) _ _)).mono (by
    unfold priceCost; omega)

theorem Represents.dist_work (h : Represents R Q b) (u v : Vertex n) :
    Work (input R) (distCost n t b) (distQ R u v) := by
  have hs (i j : Fin n) : Work (input R) (1+(t*n+1)*(b+2)) (sumQ R i j) := by
    refine (Work.sum univ _ (fun k _ => h.read k i j)).mono ?_
    rw [card_univ,Fintype.card_option]
    have := P.edge_count
    gcongr
  have he : Work (input R) (200+3*n+t*n) (if u = v then 0 else epsilonQ n t) := by
    split
    · simpa using (Work.nat (I := input R) 0).mono (show 0+1 ≤ 200+3*n+t*n by omega)
    exact eps_work _ _
  exact (diag_work _ hs _ _).add he

end ThinTrees.Form.Prices

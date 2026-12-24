module

public import PortedSDP.EllipsoidSize
public import PortedSDP.EllipsoidRun

@[expose] public section

/-! # List implementation of the rounded central-cut controller

The input order is shared by the oracle, the center, and both matrix
indices. Its cardinality is a runtime parameter. The list functions are
total even on malformed shapes. Only executions starting at the initial
ball are used to compute the list of centers. -/

namespace ThinTrees.RuntimeEllipsoid
open SmoothedSDP.Ellipsoid Matrix

abbrev Vec := List ℚ
abbrev Mat := List Vec
abbrev Data := Vec × Mat

def dot (v w : Vec) : ℚ := ((v.zip w).map fun p => p.1 * p.2).sum

def mul (A : Mat) (v : Vec) : Vec := A.map fun r => dot r v

def normal (A : Mat) (v : Vec) : Vec :=
  let a := scale (dot v (mul A v))
  v.map (fun x => a * x)

def move (p : ℕ) (a : ℚ) (z u : Vec) : Vec :=
  (z.zip u).map fun x => SmoothedSDP.Ellipsoid.round p (x.1 - a * x.2)

def row (p : ℕ) (a t : ℚ) (r u : Vec) : Vec :=
  (r.zip u).map fun x =>
    SmoothedSDP.Ellipsoid.round p ((1 + 5 * a^2) * x.1 - a * t * x.2)

def shape (p : ℕ) (a : ℚ) (A : Mat) (u : Vec) : Mat :=
  (A.zip u).map fun x => row p a x.2 x.1 u

def step (b : ℕ) (s : Data) (v : Vec) : Data :=
  let a := eta s.1.length
  let p := precision s.1.length b
  let u := mul s.2 (normal s.2 v)
  (move p a s.1 u, shape p a s.2 u)

def start (n b : ℕ) : Data :=
  (List.replicate n 0, (List.range n).map fun i =>
    (List.range n).map fun j => (2 : ℚ)^height b * if i == j then 1 else 0)

/-- A mismatched oracle answer is replaced by the zero normal. This
keeps the geometric bit bounds valid even outside the problem promises. -/
def fit (n : ℕ) (v : Vec) : Vec :=
  if v.length == n then v else List.replicate n 0

theorem fit_length (n : ℕ) (v : Vec) : (fit n v).length = n := by
  unfold fit
  split
  · exact beq_iff_eq.mp ‹_›
  · exact List.length_replicate

def advance (b : ℕ) (oracle : Vec → Vec) (s : Data) : Data :=
  step b s (fit s.1.length (oracle s.1))

/-- Stop looping after the number of updates justified by the volume bound. -/
def prefixState (n b : ℕ) (oracle : Vec → Vec) (t : ℕ) :=
  (advance b oracle)^[min t (steps n b)] (start n b)

def centers (n b : ℕ) (oracle : Vec → Vec) :=
  (List.range (steps n b + 1)).map fun t => (prefixState n b oracle t).1

section Correctness
variable {K : Type} [Fintype K] (e : Fin (Fintype.card K) ≃ K)

def vector (v : K → ℚ) : Vec := List.ofFn (fun i => v (e i))

def matrix (A : Matrix K K ℚ) : Mat := List.ofFn fun i => vector e (A (e i))

def pack (s : State K) : Data := (vector e s.z, matrix e s.A)

theorem vector_length (v : K → ℚ) : (vector e v).length = Fintype.card K :=
  List.length_ofFn

theorem zip_fn {α β : Type} {n : ℕ} (f : Fin n → α) (g : Fin n → β) :
    (List.ofFn f).zip (List.ofFn g) = List.ofFn (fun i => (f i, g i)) := by
  apply List.ext_getElem (by simp)
  intros
  simp only [List.getElem_zip, List.getElem_ofFn]

theorem range_fn {α : Type} (n : ℕ) (f : ℕ → α) :
    (List.range n).map f = List.ofFn fun i : Fin n => f i.val := by
  apply List.ext_getElem (by simp)
  intros
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]

theorem dot_vector (v w : K → ℚ) : dot (vector e v) (vector e w) = v ⬝ᵥ w := by
  rw [dot, vector, vector, zip_fn, List.map_ofFn, List.sum_ofFn, dotProduct]
  exact Fintype.sum_equiv e _ _ fun _ => rfl

theorem mul_vector (A : Matrix K K ℚ) (v : K → ℚ) :
    mul (matrix e A) (vector e v) = vector e (A *ᵥ v) := by
  rw [mul, matrix, List.map_ofFn]
  exact congrArg List.ofFn (funext fun i => dot_vector e (A (e i)) v)

theorem normal_vector (A : Matrix K K ℚ) (v : K → ℚ) :
    normal (matrix e A) (vector e v) = vector e (normalized A v) := by
  simp only [normal, mul_vector, dot_vector]
  simp only [vector, List.map_ofFn]
  rfl

theorem move_vector (p : ℕ) (a : ℚ) (z u : K → ℚ) :
    move p a (vector e z) (vector e u) =
      vector e fun i => SmoothedSDP.Ellipsoid.round p (z i - a * u i) := by
  simp only [move, vector, zip_fn, List.map_ofFn]
  rfl

theorem row_vector (p : ℕ) (a t : ℚ) (r u : K → ℚ) :
    row p a t (vector e r) (vector e u) = vector e fun j =>
      SmoothedSDP.Ellipsoid.round p ((1 + 5 * a^2) * r j - a * t * u j) := by
  simp only [row, vector, zip_fn, List.map_ofFn]
  rfl

theorem shape_matrix (p : ℕ) (a : ℚ) (A : Matrix K K ℚ) (u : K → ℚ) :
    shape p a (matrix e A) (vector e u) = matrix e (of fun i j =>
      SmoothedSDP.Ellipsoid.round p ((1 + 5 * a^2) * A i j - a * u i * u j)) := by
  rw [shape, matrix, matrix, vector, zip_fn, List.map_ofFn]
  exact congrArg List.ofFn (funext fun i => row_vector e p a (u (e i)) (A (e i)) u)

theorem step_pack (b : ℕ) (s : State K) (v : K → ℚ) :
    step b (pack e s) (vector e v) = pack e (update b s v) := by
  simp only [step, pack, vector_length, normal_vector, mul_vector, move_vector, shape_matrix]
  rfl

variable [DecidableEq K]

theorem start_pack (b : ℕ) : start (Fintype.card K) b = pack e (initial K b) := by
  simp only [start, range_fn, pack, initial, vector, matrix, Pi.zero_apply, List.ofFn_const,
    Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, e.injective.eq_iff, beq_iff_eq]
  simp only [Fin.ext_iff]

variable {oracle : Vec → Vec} {g : (K → ℚ) → K → ℚ}
    (good : ∀ v, fit (Fintype.card K) (oracle (vector e v)) = vector e (g v))

include good

theorem iterate_pack (b t : ℕ) :
    (advance b oracle)^[t] (start (Fintype.card K) b) = pack e (run b g t) := by
  induction t with
  | zero => exact start_pack e b
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih, advance, run]
    rw [show (pack e (run b g t)).1 = vector e (run b g t).z from rfl, vector_length, good, step_pack]

theorem centers_eq (b : ℕ) :
    centers (Fintype.card K) b oracle = (List.ofFn (queries b g)).map (vector e) := by
  rw [centers, range_fn, List.map_ofFn]
  refine congrArg List.ofFn (funext fun i => ?_)
  rw [prefixState, min_eq_left (Nat.le_of_lt_succ i.isLt), iterate_pack e good]
  rfl

omit good [DecidableEq K] in
theorem valid (h : ∀ v, oracle (vector e v) = vector e (g v)) (v) :
    fit (Fintype.card K) (oracle (vector e v)) = vector e (g v) := by
  simp [fit, h, vector_length]

omit good in
theorem valid_centers (h : ∀ v, oracle (vector e v) = vector e (g v)) (b : ℕ) :
    centers (Fintype.card K) b oracle = (List.ofFn (queries b g)).map (vector e) :=
  centers_eq e (valid e h) b

omit good [DecidableEq K] in
theorem fits (f : Vec → Vec) : ∃ g : (K → ℚ) → K → ℚ,
    ∀ v, fit (Fintype.card K) (f (vector e v)) = vector e (g v) := by
  let r (v : K → ℚ) := fit (Fintype.card K) (f (vector e v))
  have hr (v : K → ℚ) : (r v).length = Fintype.card K := fit_length _ _
  refine ⟨fun v k => (r v)[(e.symm k).val]'(by rw [hr]; exact (e.symm k).isLt), ?_⟩
  intro v
  change r v = _
  refine List.ext_getElem ((hr v).trans (vector_length e _).symm) ?_
  intros
  simp only [vector, List.getElem_ofFn, Equiv.symm_apply_apply]

end Correctness
end ThinTrees.RuntimeEllipsoid

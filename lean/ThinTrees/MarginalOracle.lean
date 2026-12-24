module

public import ThinTrees.Rational

@[expose] public section

/-! # Section 1.4, the separation oracle for exact edge marginals

The feasibility inequalities have right-hand side 1. We store the normals
in reverse query order. In particular, the next ellipsoid query depends on
the previously returned rows, without access to an enumeration of trees.
The algorithm stops asking for trees when one of these rows is zero.
-/

namespace ThinTrees.Marginal
open Finset
variable {m n : ℕ}

abbrev QVector (m : ℕ) := Fin m → ℚ
abbrev Label (m : ℕ) := Finset (Fin m)

def real (x : QVector m) : EdgeVec m := fun e => x e
def normal (x : QVector m) (T : Label m) : QVector m :=
  fun i => (if i ∈ T then 1 else 0) - x i

/-- A common upper bound on the bit sizes of the coordinates. -/
def bits (x : QVector m) : ℕ :=
  univ.sup (fun i => max (x i).num.natAbs.size (x i).den.size)

def Encoded (b : ℕ) (x : QVector m) : Prop :=
  ∀ i, ∃ (p : ℤ) (q : ℕ), 0 < q ∧ p.natAbs ≤ 2^b ∧ q ≤ 2^b ∧ x i = (p:ℚ) / q

theorem normal_bits (x : QVector m) (T : Label m) : Encoded (bits x + 1) (normal x T) := by
  intro i
  let q := (x i).den
  let p := (x i).num
  have h : max p.natAbs.size q.size ≤ bits x := le_sup
    (f := fun i => max (x i).num.natAbs.size (x i).den.size) (mem_univ i)
  have hp : p.natAbs ≤ 2^(bits x) :=
    (Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by decide) (le_max_left _ _ |>.trans h))
  have hq : q ≤ 2^(bits x) :=
    (Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by decide) (le_max_right _ _ |>.trans h))
  have hpos : 0 < q := (x i).den_pos
  refine ⟨(if i ∈ T then (q:ℤ) else 0) - p,q,hpos,?_,?_,?_⟩
  · refine (Int.natAbs_sub_le _ _).trans ?_
    rw [pow_succ]
    split <;> simp only [Int.natAbs_natCast,Int.natAbs_zero] <;> omega
  · rw [pow_succ]; omega
  · have hx : (p:ℚ) / q = x i := (x i).num_div_den
    unfold normal
    rw [← hx]
    split <;> push_cast <;> field_simp; ring

theorem normal_real (x : QVector m) (T : Label m) :
    real (normal x T) = incidence T - real x := by
  funext i
  by_cases hi : i ∈ T <;> simp [real,normal,incidence,hi]

theorem normal_zero (x : QVector m) (T : Label m) (h : normal x T = 0) :
    incidence T = real x := by
  apply sub_eq_zero.mp
  rw [← normal_real,h]
  ext i; simp [real]

theorem normal_cost (x : QVector m) (T : Label m) (c : EdgeVec m) :
    cost c (real (normal x T)) = cost c (incidence T) - cost c (real x) := by
  simp only [normal_real,cost,Pi.sub_apply,mul_sub,sum_sub_distrib]

/-- Deterministic rational signed-cost rounding at the given point. -/
structure Rounds (G : Graph n m) (C : ℝ) (x : QVector m)
    (round : QVector m → Label m) : Prop where
  good (c : QVector m) : incidence (round c) ∈ G.good C (real x)
  cheap (c : QVector m) : cost (real c) (incidence (round c)) ≤ cost (real c) (real x)

/-- Every answer is a violated inequality, including a zero normal in
the special case where the rounded tree is the target itself. -/
theorem Rounds.separates {G : Graph n m} {C : ℝ} {x : QVector m} {round : QVector m → Label m}
    (h : Rounds G C x round) (c : QVector m) :
    cost (real c) (real (normal x (round c))) < 1 := by
  rw [normal_cost]
  exact (sub_nonpos.mpr (h.cheap c)).trans_lt zero_lt_one

/-- Generic transcripts of violated inequalities aᵀc ≥ 1, newest row first. -/
inductive Transcript (ask : List (QVector m) → QVector m) : List (QVector m) → Prop where
  | nil : Transcript ask []
  | cons {A : List (QVector m)} (a : QVector m) (h : Transcript ask A)
      (violated : cost (real (ask A)) (real a) < 1) : Transcript ask (a :: A)

def budget (k m b : ℕ) := (m + b + 2)^k

/-- External rational ellipsoid feasibility guarantee (GLS, Theorem 6.4.1).
On every feasible system with the given dimension and row-size bound,
a transcript of violated nonzero inequalities must end within the budget.
The same bound controls the rational queries. The controller is a total
function, so answers after an infeasibility stop may be padded. -/
structure Ellipsoid where
  exponent : ℕ
  ask {m : ℕ} (b : ℕ) : List (QVector m) → QVector m
  query {m b : ℕ} (A : List (QVector m)) : A.length < budget exponent m b →
    (∀ a ∈ A, Encoded b a) → Encoded (budget exponent m b) (ask b A)
  feasible {m b : ℕ} (F : Finset (QVector m)) :
    (∀ a ∈ F, Encoded b a ∧ a ≠ 0) →
    (∃ c : EdgeVec m, ∀ a ∈ F, 1 ≤ cost c (real a)) →
    ∀ A : List (QVector m), Transcript (ask b) A → (∀ a ∈ A, a ∈ F) →
      A.length < budget exponent m b

variable (D : Ellipsoid) (x : QVector m) (round : QVector m → Label m)

def limit (D : Ellipsoid) (x : QVector m) := budget D.exponent m (bits x + 1)

/-- At most one cost-oracle call per iteration. -/
def collect (D : Ellipsoid) (x : QVector m) (round : QVector m → Label m) :
    ℕ → List (Label m)
  | 0 => []
  | t+1 =>
    let A := collect D x round t
    if ∃ T ∈ A, normal x T = 0 then A else
      round (D.ask (bits x + 1) (A.map (normal x))) :: A

structure Run (D : Ellipsoid) (x : QVector m) (round : QVector m → Label m)
    (t : ℕ) (A : List (Label m)) : Prop where
  bound : A.length ≤ t
  stop : A.length = t ∨ ∃ T ∈ A, normal x T = 0
  history : Transcript (D.ask (bits x + 1)) (A.map (normal x))
  answers : ∀ T ∈ A, ∃ c, Encoded (limit D x) c ∧ round c = T

theorem collect_correct {G : Graph n m} {C : ℝ} (h : Rounds G C x round)
    (t : ℕ) (ht : t ≤ limit D x) : Run D x round t (collect D x round t) := by
  induction t with
  | zero => exact ⟨le_rfl,Or.inl rfl,.nil,by simp [collect]⟩
  | succ t ih =>
    let A := collect D x round t
    have ha : Run D x round t A := ih (Nat.le_of_succ_le ht)
    rw [collect]
    change Run _ _ _ _ (if ∃ T ∈ A, normal x T = 0 then A else _)
    split
    · rename_i hh
      exact ⟨ha.bound.trans (Nat.le_succ _),Or.inr hh,ha.history,ha.answers⟩
    · rename_i hn
      have he := ha.stop.resolve_right hn
      have hb : (A.map (normal x)).length < limit D x := by
        rw [List.length_map,he]; exact ht
      have hq := D.query (b := bits x + 1) _ hb (by
        intro a ha'
        obtain ⟨T,_,rfl⟩ := List.mem_map.mp ha'
        exact normal_bits _ _)
      refine ⟨Nat.succ_le_succ ha.bound,Or.inl (congrArg Nat.succ he),?_,?_⟩
      · rw [List.map_cons]
        exact .cons _ ha.history (h.separates _)
      · intro T hT
        rcases List.mem_cons.mp hT with rfl|hT
        · exact ⟨_,hq,rfl⟩
        · exact ha.answers T hT

end ThinTrees.Marginal

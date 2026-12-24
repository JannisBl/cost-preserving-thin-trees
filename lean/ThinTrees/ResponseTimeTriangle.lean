module

public import ThinTrees.ResponseTimePanel
public import ThinTrees.ResponseTriangle

@[expose] public section

/-! # Signed tests on the ordered list of vertex triples -/

noncomputable section
namespace ThinTrees.Refined.Response
open Form Finset Optimization
variable {n m t b a : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}
  {P : Pool T} {R : Panel P} {I : ℚ → Prop}

def side (n t b : ℕ) := Prices.diagCost n (total n t b)
def epsilon (n t : ℕ) := 200+3*n+t*n
def delta (n t b : ℕ) := 3*side n t b + epsilon n t + 3
def triangle (n t : ℕ) := t + t*n + epsilon n t + 50
def surplus (R : Panel P) (v : Triple n) :=
  sideQ R v.1 v.2.1 + sideQ R v.2.1 v.2.2 + Prices.epsilonQ n t - sideQ R v.1 v.2.2

theorem side_work (h : PanelBits R b) (u v : Vertex n) :
    Work (Panel.input R) (side n t b) (sideQ R u v) :=
  Prices.diag_work _ (total_work h) _ _

theorem surplus_work (h : PanelBits R b) (v : Triple n) :
    Work (Panel.input R) (delta n t b) (surplus R v) := by
  exact ((((side_work h _ _).add (side_work h _ _)).add (Prices.eps_work _ _)).sub
    (side_work h _ _)).mono (by unfold delta epsilon; omega)

theorem triangle_work (v : Triple n) (i j : Fin n) :
    Work I (triangle n t) (triResponse t v i j) := by
  have hu : up t 1 12 ≤ t := (power_limit (by decide) (by decide) _).1
  have hc := (((Work.two (I := I)).mul (Work.nat (up t 1 12))).mul (Work.nat (t*n))).add Work.one
  exact ((hc.div (Prices.eps_work n t)).mul (tri_work _ _ _ _ _ _)).mono
    (by unfold triangle epsilon; omega)

def firstNegative {α : Type} (f : α → ℚ) : List α → Option α × List ℚ
  | [] => (none,[])
  | x :: xs => if f x < 0 then (some x,[f x])
    else let y := firstNegative f xs; (y.1,f x :: y.2)

theorem first_spec {α : Type} {f : α → ℚ} {p : α → Bool} (xs : List α)
    (hp : ∀ x, p x = true ↔ f x < 0) (hf : ∀ x, Work I a (f x)) :
    let r := firstNegative f xs
    r.1 = xs.find? p ∧ r.2.length ≤ xs.length ∧ ∀ d ∈ r.2, Work I a d := by
  induction xs with
  | nil => simp [firstNegative]
  | cons x xs ih =>
    by_cases h : f x < 0
    · simp [firstNegative,h,(hp _).mpr h,hf]
    have hx : p x = false := Bool.eq_false_iff.mpr (fun he => h ((hp _).mp he))
    simp [firstNegative,h,hx,ih.1,ih.2.1,hf]
    exact ih.2.2

def triangleRun (R : Panel P) := firstNegative (surplus R) univ.toList

theorem triangle_spec (h : PanelBits R b) :
    (triangleRun R).1 = violation R ∧
    (triangleRun R).2.length ≤ (n+1)*((n+1)*(n+1)) ∧
    ∀ d ∈ (triangleRun R).2, Work (Panel.input R) (delta n t b) d := by
  have hp (v : Triple n) : violates R v = true ↔ surplus R v < 0 := by
    simp [violates,surplus]
  have he := first_spec univ.toList hp (surplus_work h)
  exact ⟨he.1,he.2.1.trans_eq (by simp [Triple,Vertex,Fintype.card_prod]),he.2.2⟩

end ThinTrees.Refined.Response

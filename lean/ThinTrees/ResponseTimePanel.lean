module

public import ThinTrees.ResponseTimeTrace

@[expose] public section

/-! # Deficit blocks, the rational payoff check and integer power trials -/

noncomputable section
namespace ThinTrees.Refined.Response
open Form Finset Optimization
variable {n m t b a : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}
  {P : Pool T} {R : Panel P} {I : ℚ → Prop} {X : QMat n}

def block (a t : ℕ) := a+2*t+21
def product (a n t b : ℕ) := 1+(t*n+1)*(trace n (b+1) (block a t)+1)
def check (a n t b : ℕ) := 100+3*n+product a n t b

theorem block_work (R : Panel P) (hx : ∀ i j, Work I a (X i j))
    (k : Option P.Edge) (i j : Fin n) : Work I (block a t) ((rowQ R X).blocks k i j) := by
  cases k with
  | none => exact (hx _ _).mono (by unfold block; omega)
  | some e =>
    have hu : up t 1 12 ≤ t := (power_limit (by decide) (by decide) _).1
    have h₁ := (Work.nat (up t 1 12)).mul (Work.one.sub (prize_work (I := I) R e))
    have h₂ := (edge_work (I := I) G (P.label e) i).mul (edge_work G (P.label e) j)
    exact ((hx i j).sub (h₁.mul h₂)).mono (by unfold block; omega)

theorem product_work (h : PanelBits R b) (hx : ∀ i j, Work (Panel.input R) a (X i j)) :
    Work (Panel.input R) (product a n t b) (productTrace R (rowQ R X)) := by
  refine (Work.sum univ _ (fun k _ => trace_work (X := R k) (Y := (rowQ R X).blocks k)
    (h.represents.read k) (block_work R hx k))).mono ?_
  rw [card_univ,Fintype.card_option]
  have := P.edge_count
  unfold product
  gcongr

def slack (R : Panel P) (X : QMat n) :=
  productTrace R (rowQ R X) - 1/(10*(n+1:ℚ)^2)

theorem accept_sign (R : Panel P) (X : QMat n) :
    accept R (rowQ R X) = true ↔ 0 ≤ slack R X := by simp [accept,slack]

theorem slack_work (h : PanelBits R b) (hx : ∀ i j, Work (Panel.input R) a (X i j)) :
    Work (Panel.input R) (check a n t b) (slack R X) := by
  have h₁ : Work (Panel.input R) 11 10 := by simpa using Work.nat (I := Panel.input R) 10
  have h₂ := (Work.nat (I := Panel.input R) n).add Work.one
  exact ((product_work h hx).sub (Work.one.div (h₁.mul (h₂.pow 2)))).mono
    (by unfold check; omega)

/-- Precompute the four ceiling tables used for matching, prices and
penalties. Include all exponents up to twelve for a rectangular bound. -/
def ceilingLimit (n t : ℕ) := t+2*(t*n)
def trialUnit (d : ℕ) := 2+12*((d+1)+1)+(d+1)+1
def trialCount (d : ℕ) := (d+1)*(13*(d+1))
def allTrials (d : ℕ) := trialCount d * (trialUnit d+2)
abbrev Trial (d : ℕ) := Fin (d+1) × Fin 13 × Fin (d+1)

def diff {d : ℕ} (p : Trial d) : ℚ := ((p.2.2.val:ℚ)^p.2.1.val)-p.1.val

theorem trials (d : ℕ) : Fintype.card (Trial d) = trialCount d := by
  simp [Trial,trialCount]

theorem diff_work {d : ℕ} (p : Trial d) : Work I (trialUnit d) (diff p) := by
  have hN : p.2.1.val ≤ 12 := by omega
  have hx : p.2.2.val ≤ d := by omega
  have hy : p.1.val ≤ d := by omega
  refine (((Work.nat _).pow _).sub (Work.nat _)).mono ?_
  unfold trialUnit
  gcongr

theorem trials_exact {d N k u : ℕ} (hN : N ≤ d) (hu : u ≤ 12) (hk : k ≤ d) :
    k ∈ powers N 1 u ↔ k ≤ N ∧
      0 ≤ diff (d := d) (⟨N,by omega⟩,⟨u,by omega⟩,⟨k,by omega⟩) := by
  simp [powers,diff]
  intro _
  norm_cast

theorem matching_limit {Y : Mat n} {ε : ℝ} {w : P.Edge → ℝ}
    (F : Class P Y ε w) (S : Finset F.I) :
    S.card ≤ ceilingLimit n t := by
  have hm := (card_le_univ S).trans ((marks_card P F.M F.marks).trans
    (Nat.mul_le_mul_left _ P.edge_count))
  unfold ceilingLimit
  omega

end ThinTrees.Refined.Response

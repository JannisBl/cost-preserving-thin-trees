module

public import ThinTrees.SigningTimeInput

@[expose] public section

/-! # Dimensions, bit bounds and guarantees for the actual joint query -/

noncomputable section
namespace ThinTrees.Bundle
open Matrix Finset Discrepancy Frame.Elimination

variable {n m t b k : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}
  {Q : Bundle T b} {L : Matrix (Fin n) (Fin n) ℚ}

def inputBits (n m t b k : ℕ) :=
  Frame.coeffBits n (originalBits n m t k) + Frame.pivotBits n (originalBits n m t k) +
    Frame.representationBits (m*t) (m*t) b + 2

def request (h : Q.Controls (castM L)) (ht : 0 < t) (hb : 1 ≤ b) :=
  simultaneous (first h ht) (Q.second hb)

def precision (n m t b : ℕ) := 100*b^2*(1+m*t)*(1+(n+m*t))

theorem request_size (h : Q.Controls (castM L)) (ht : 0 < t) (hb : 1 ≤ b)
    (hL : Form.Height k (castM L)) :
    let X := request h ht hb
    let d := Fintype.card (Fin n ⊕ Q.Coord)
    let s := Fintype.card Q.Edge
    let u := digits b s d
    s ≤ m*t ∧ d ≤ n+m*t ∧ u ≤ precision n m t b ∧
    (∀ e i, Frame.Sized (3*inputBits n m t b k) ((X e i).a^2*(X e i).r)) ∧
    (∀ e i j, Frame.Sized (2*(u+2)) (query X b e i*query X b e j)) := by
  intro X d s u
  have hs := Q.edge_count
  have hd : d ≤ n+m*t := by
    rw [show d = n + Fintype.card Q.Coord by simp [d]]
    exact Nat.add_le_add_left (Q.coord_count hb) _
  refine ⟨hs,hd,(digits_le b s d).trans ?_,fun e i => Frame.Expr.query_size ?_,
    (query_bits X b).2⟩
  · change s ≤ _ at hs
    unfold precision
    gcongr
  have ha (e i) := first_small h ht hL e i
  have hu (e i) := Q.second_small hb e i
  exact simultaneous_small
    (k := Frame.coeffBits n (originalBits n m t k) + Frame.pivotBits n (originalBits n m t k) +
      Frame.representationBits (m*t) (m*t) b)
    (A := first h ht) (B := Q.second hb)
    (fun e i => ⟨(ha e i).1.mono (Nat.le_add_right _ _),(ha e i).2.mono (Nat.le_add_right _ _)⟩)
    (fun e i => ⟨(hu e i).1.mono (Nat.le_add_left _ _),(hu e i).2.mono (Nat.le_add_left _ _)⟩)
    e i

def chosen (h : Q.Controls (castM L)) (ht : 0 < t) (hb : 1 ≤ b)
    (S : Signer Q.Edge (Fin n ⊕ Q.Coord)) := S.run (query (request h ht hb) b)

def Supports (Q : Bundle T b) (plus : Finset Q.Edge) (r : ℕ) : Prop :=
  ∀ i k (part : Fin (Q.nv i + 1) → Fin (k+1)), Function.Surjective part →
    r*k ≤ (Q.between i part ∩ plus).card

theorem chosen_spec (h : Q.Controls (castM L)) (ht : 0 < t) (hb : 1 ≤ b)
    (S : Signer Q.Edge (Fin n ⊕ Q.Coord)) {K : ℝ}
    (hK : 0 ≤ K) (hbt : b ≤ t) (hl : (t:ℝ) - K*(t:ℝ)^(7/8:ℝ) ≤ b)
    (hsmall : (2300+K)*rate t ≤ 1/4) :
    let plus := chosen h ht hb S
    (∃ r, 0 < r ∧ r ≤ t/2 ∧ (1/2-(2300+K)*rate t)*t ≤ r ∧ Q.Supports plus r) ∧
    ∀ s, ∑ e ∈ plus, cutWeight G s (Q.label e) ≤
      (1/2+(2300+K)*rate t)*T.load s := by
  have ht' : (0:ℝ) < t := by exact_mod_cast ht
  obtain ⟨hr,_,_,_,hp⟩ := rate_bounds ht
  have htb : (t:ℝ)/2 ≤ b := by
    linarith only [hl,ht',mul_le_mul_of_nonneg_left hp hK,
      mul_le_mul_of_nonneg_right hsmall ht'.le,mul_nonneg hr ht'.le]
  obtain ⟨hβ,hη,hη'⟩ := signing_parameters ht hb htb hK hsmall
  obtain ⟨ha,ha',hcut⟩ := first_spec h ht
  obtain ⟨hu,hu',hrank⟩ := Q.second_spec hb
  let a := exactVec (first h ht)
  let u := exactVec (Q.second hb)
  have hsize (e) : a e ⬝ᵥ a e + u e ⬝ᵥ u e ≤ 2 * (3 * rate t ^ 2) := by
    unfold a u
    linarith only [ha' e,hu' e,hβ]
  obtain ⟨hplus,hproj⟩ := S.joint hb (by positivity : 0 ≤ 3 * rate t ^ 2)
    ha hu hsize hu'
  obtain ⟨r,hrp,hsize',hc,hthr⟩ := common_size ht hK hb hbt hl hη hη' hsmall
  refine ⟨⟨r,hrp,by omega,hc,?_⟩,?_⟩
  · intro i k part hs
    have hd := (mul_le_mul_of_nonneg_right hthr (Nat.cast_nonneg (α := ℝ) k)).trans
      (hproj _ k (hrank i k part hs))
    rw [mul_assoc] at hd
    have hpos : 0 < Frame.threshold b := by unfold Frame.threshold; positivity
    exact_mod_cast (mul_le_mul_iff_right₀ hpos).mp hd
  intro s
  obtain ⟨y,hy,hground⟩ := hcut s
  have hp' := hplus y
  simp_rw [hground] at hp'
  have h1 : ∑ e, cutWeight G s (Q.label e) ≤ T.load s := by
    refine (Q.subset _ (by intro i; unfold cutWeight incidence; split <;> simp)).trans ?_
    simp [cutWeight,incidence,Pack.load]
  have h2 := mul_le_mul_of_nonneg_left hy hη
  have h3 := mul_le_mul_of_nonneg_right hη' (T.nonneg s)
  change (∑ e ∈ chosen h ht hb S, cutWeight G s (Q.label e)) ≤ _ / 2 +
    etaError t b * (y ⬝ᵥ y) at hp'
  linarith only [hp',h1,h2,h3,mul_nonneg (mul_nonneg hK hr) (T.nonneg s)]

end ThinTrees.Bundle

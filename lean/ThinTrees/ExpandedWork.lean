module

public import ThinTrees.Algorithmic

@[expose] public section

/-! # Charging the internal work of every proposal

The charge may depend on the entire current packing. Its uniform
majorant takes n+m+t, even when a proposal is rejected or fails. The
recursion follows the guards of the face routine. Both appearances of
that routine in each signed query are charged to the master.
-/

noncomputable section
namespace ThinTrees.FaceAlgorithm
open Marginal

variable {n m t : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {width j p : ℕ → ℕ}

abbrev ProposalCost (G : Graph (n+1) m) :=
  ∀ z : QVector m, real z ∈ G.poly → ∀ t, Pack G (real z) t → ℕ

def ProposalCost.Bounded (W : ProposalCost G) (p : ℕ → ℕ) :=
  ∀ z hz t T, 1 < t → t ≤ m → W z hz t T ≤ p (n+m+t)

namespace Picker
variable (P : Picker G x width) (O : Tools G x j) (w : ∀ t, Pack G x t → ℕ)

/-- Charge before inspecting the returned candidate. Even an unsuccessful
proposal at the last visited packing has its full cost. -/
def extra : ℕ → ∀ t, 0 < t → Pack G x t → ℕ
  | 0,_,_,_ => 0
  | k+1,t,_,T =>
    if t ≤ 1 then 0 else
      w t T + match P t T with
      | none => 0
      | some C =>
        let U := C.result O
        if h : 0 < U.r ∧ t ≤ 4*U.r ∧ 2*U.r ≤ t then
          extra k U.r h.1 U.pack
        else 0

theorem extra_le (hp : Time.Poly p) (hw : ∀ t T, 1 < t → t ≤ m → w t T ≤ p (n+m+t))
    (k : ℕ) (ht : 0 < t) (hm : t ≤ m) (T : Pack G x t) :
    P.extra O w k t ht T ≤ (P.execute O k t ht T).2.length * p (n+m+m) := by
  induction k generalizing t with
  | zero => simp [extra]
  | succ k ih =>
    rw [extra,execute]
    by_cases h : t ≤ 1
    · simp [h]
    have hw' := (hw t T (by omega) hm).trans (hp.mono (Nat.add_le_add_left hm (n+m)))
    rw [ite_eq_right h,ite_eq_right h]
    cases P t T with
    | none => simpa using hw'
    | some C =>
      dsimp only
      split
      · rename_i h
        rw [List.length_cons,Nat.succ_mul,add_comm _ (p _)]
        exact Nat.add_le_add hw' (ih h.1 (by omega) _)
      simpa using hw'

end Picker

def extraBound (p : ℕ → ℕ) (b : ℕ) := b * p (b+b)

theorem extraBound_poly (hp : Time.Poly p) : Time.Poly (extraBound p) :=
  .mul .id (hp.comp (.add .id .id))

def expandedFaceBound (j p : ℕ → ℕ) (b : ℕ) :=
  faceBound Refined.width j b + extraBound p b

theorem expandedFace_poly (hj : Time.Poly j) (hp : Time.Poly p) :
    Time.Poly (expandedFaceBound j p) :=
  .add (faceBound_poly Refined.width_poly hj) (extraBound_poly hp)

namespace Procedures
variable (U : Procedures G width j) (W : ProposalCost G) {z : QVector m}

def extra (hz : real z ∈ G.poly) :=
  if hm : 0 < m then
    (U.picker z hz).extra (U.tools z hz) (W z hz) (Nat.log 2 m) m hm (U.input hz).initial
  else 0

theorem extra_le (hp : Time.Poly p) (hw : W.Bounded p) (hz : real z ∈ G.poly) :
    U.extra W hz ≤ (U.evaluate hz).2.length * p (n+m+m) := by
  unfold extra evaluate
  split
  · rename_i hm
    exact (U.picker z hz).extra_le (U.tools z hz) (W z hz) hp (hw z hz) _ hm le_rfl _
  exact Nat.zero_le _

theorem extra_bounded (hwidth : Time.Poly width) (hj : Time.Poly j)
    (hp : Time.Poly p) (hw : W.Bounded p) (hz : real z ∈ G.poly) {b : ℕ}
    (hb : n+m ≤ b) : U.extra W hz ≤ extraBound p b := by
  apply (U.extra_le W hp hw hz).trans
  exact Nat.mul_le_mul ((U.counted hwidth hj hz).1.trans
    ((Nat.log_le_self _ _).trans (by omega))) (hp.mono (by omega))

theorem expanded_charged (V : Procedures G Refined.width j)
    (hj : Time.Poly j) (hp : Time.Poly p) (hw : W.Bounded p) (hz : real z ∈ G.poly) :
    V.charged hz + V.extra W hz ≤ expandedFaceBound j p (n+1+m+Marginal.bits z) :=
  Nat.add_le_add (V.counted Refined.width_poly hj hz).2
    (V.extra_bounded W Refined.width_poly hj hp hw hz (by omega))

end Procedures
end ThinTrees.FaceAlgorithm

namespace ThinTrees.PrizeAlgorithm
open Marginal MoveSearch FaceAlgorithm

variable {n m Λ₀ : ℕ} {Cf : ℝ} {G : Graph (n+1) m} {q j p : ℕ → ℕ}
    {x d v : QVector m} {η : ℚ} {o : Oracles m} {oracle : Label m → Bool}
    {A : Half m Λ₀} {F : FaceRoutine G Cf} {U : Procedures G Refined.width j}
    {hx : real x ∈ G.poly} {W : ProposalCost G}

def expandedIngredientBound (q j p : ℕ → ℕ) (b : ℕ) :=
  ingredientBound q j b + extraBound p b

theorem expandedIngredient_poly (hq : Time.Poly q) (hj : Time.Poly j) (hp : Time.Poly p) :
    Time.Poly (expandedIngredientBound q j p) :=
  .add (ingredient_poly hq hj) (extraBound_poly hp)

def ExpandedPriced (A : Half m Λ₀) (F : FaceRoutine G Cf) (U : Procedures G Refined.width j)
    (W : ProposalCost G) (o : Oracles m) (q p : ℕ → ℕ) (x d v : QVector m) (η : ℚ)
    (oracle : Label m → Bool) (hx : real x ∈ G.poly) :=
  let b := inputSize (n+1) x d v η
  let w := walk G (F.run x)
  let path := A.logSearch G w v d η oracle 0 (Nat.clog 2 m + 1)
  let I := (A.solve F x d v η).run oracle
  Half.Traced G w v η b (trialCount b) I path ∧
  ∃ L, NumericalTrace A G w v η o oracle b path.2 L ∧
    expense A F U x d v η oracle hx + (L.flatMap (fun e => e.glsLog o oracle v η)).length +
      (L.flatMap (fun e => e.dkvLog o oracle v η)).length + U.extra W hx ≤
        expandedIngredientBound q j p b

theorem Priced.expand (h : Priced A F U o q x d v η oracle hx)
    (hj : Time.Poly j) (hp : Time.Poly p) (hw : W.Bounded p) :
    ExpandedPriced A F U W o q p x d v η oracle hx := by
  obtain ⟨ht,L,hL,hc⟩ := h
  exact ⟨ht,L,hL,Nat.add_le_add hc
    (U.extra_bounded W Refined.width_poly hj hp hw hx (by unfold inputSize; omega))⟩

end ThinTrees.PrizeAlgorithm

namespace ThinTrees.CostLP
open Marginal PrizeAlgorithm FaceAlgorithm

variable {n m Λ₀ : ℕ} {Cf : ℝ} {G : Graph (n+1) m} {q j f p : ℕ → ℕ}
  {x c : QVector m} {o : Oracles m} (A : Half m Λ₀) (F : FaceRoutine G Cf)
  (U : Procedures G Refined.width j) (W : ProposalCost G)
  (D : IntegerCut.Solver) (S : TableSolver f) (E : Ellipsoid) (basic : BasicLP)

/-- Both face calls on a signed objective have the same primal point.
The membership test supplies the domain proof for the charge. -/
def signedExtra (x c : QVector m) :=
  let L := IntegerCut.routine D m
  let z := (S.lp.solve (L.build (n+1) G x).1 (cap x) c).1
  letI := membership D G (by omega) z
  if hz : real z ∈ G.poly then 2 * U.extra W hz else 0

theorem signedExtra_le (hj : Time.Poly j) (hp : Time.Poly p) (hw : W.Bounded p)
    (x c : QVector m) :
    signedExtra U W D S x c ≤ 2 * extraBound p (n+m) := by
  unfold signedExtra
  dsimp only
  split
  · rename_i hz
    exact Nat.mul_le_mul_left _ (U.extra_bounded W Refined.width_poly hj hp hw hz le_rfl)
  exact Nat.zero_le _

theorem expanded_ingredients (hj : Time.Poly j) (hp : Time.Poly p) (hw : W.Bounded p)
    (x c : QVector m) :
    let L := IntegerCut.routine D m
    let zp := S.lp.solve (L.build (n+1) G x).1 (cap x) c
    let b := inputSize (n+1) zp.1 zp.1 zp.2 (1/2)
    ingredients D S G q j x c + signedExtra U W D S x c ≤
      expandedIngredientBound q j p b + expandedFaceBound j p b := by
  intro L zp b
  have hb : n+m ≤ b := by unfold b inputSize; omega
  have he := (signedExtra_le U W D S hj hp hw x c).trans
    (Nat.mul_le_mul_left 2 ((extraBound_poly hp).mono hb))
  rw [two_mul] at he
  unfold expandedIngredientBound expandedFaceBound
  rw [add_add_add_comm]
  exact Nat.add_le_add le_rfl he

/-- The old budget includes a unit for calling the picker. Add every
internal charge, using the exact list of objective vectors, with repeats. -/
def actualMasterWork (q : ℕ → ℕ) (x : QVector m) :=
  let costs := (traced E x (controller A F D S.lp x) (limit E x)).objectives
  masterWork A F D S E basic q j x + (costs.map (signedExtra U W D S x)).sum

/-- The table solution may have larger encoding length than the original
point. This extra work depends only on n,m and the current number of trees,
so the same bound applies at every solution of every table. -/
def expandedMasterWork (q j p : ℕ → ℕ) (x : QVector m) :=
  let costs := (traced E x (controller A F D S.lp x) (limit E x)).objectives
  masterWork A F D S E basic q j x + costs.length * (2 * extraBound p (n+m))

theorem actualMasterWork_le (hj : Time.Poly j) (hp : Time.Poly p) (hw : W.Bounded p)
    (q : ℕ → ℕ) (x : QVector m) :
    actualMasterWork A F U W D S E basic q x ≤ expandedMasterWork A F D S E basic q j p x := by
  apply Nat.add_le_add le_rfl
  refine le_trans (List.sum_le_length_nsmul _ (2 * extraBound p (n+m)) ?_) ?_
  · intro y hy
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hy
    exact signedExtra_le U W D S hj hp hw x c
  rw [List.length_map,smul_eq_mul]

theorem uniform_expanded_work (Cf : ℝ) (hq : Time.Poly q) (hj : Time.Poly j)
    (hp : Time.Poly p) :
    ∃ d : ℕ, ∀ {n m Λ₀ : ℕ} {G : Graph (n+1) m}
      (A : Half m Λ₀) (F : FaceRoutine G Cf) (x : QVector m), real x ∈ G.poly →
      Verified A F D S.lp E basic x q f →
      expandedMasterWork A F D S E basic q j p x ≤ (n+1+m+Marginal.bits x+2)^d := by
  obtain ⟨d,hd⟩ := uniform_work D S E basic Cf hq hj
  have hm : Time.Poly (masterLimit E.exponent) :=
    ((Time.Poly.id.add .id).add (.const 3)).pow E.exponent
  obtain ⟨k,hk⟩ := ((((Time.Poly.id.add (.const 2)).pow d).add
    (hm.mul ((Time.Poly.const 2).mul (extraBound_poly hp))))).power_bound
  refine ⟨k,?_⟩
  intro n m Λ₀ G A F x hx h
  let a := n+1+m+Marginal.bits x
  have ht : limit E x ≤ masterLimit E.exponent a := by
    unfold limit budget masterLimit a
    exact Nat.pow_le_pow_left (by omega) _
  have hc := h.result.master.records.2.2.1.trans ht
  exact (Nat.add_le_add (hd A F x hx h) (Nat.mul_le_mul hc (Nat.mul_le_mul_left 2
    ((extraBound_poly hp).mono (show n+m ≤ a by unfold a; omega))))).trans (hk a)

theorem uniform_actual_work (Cf : ℝ) (hq : Time.Poly q) (hj : Time.Poly j)
    (hp : Time.Poly p) :
    ∃ d : ℕ, ∀ {n m Λ₀ : ℕ} {G : Graph (n+1) m}
      (A : Half m Λ₀) (F : FaceRoutine G Cf) (U : Procedures G Refined.width j)
      (W : ProposalCost G), W.Bounded p →
      ∀ x : QVector m, real x ∈ G.poly → Verified A F D S.lp E basic x q f →
      actualMasterWork A F U W D S E basic q x ≤ (n+1+m+Marginal.bits x+2)^d := by
  obtain ⟨d,hd⟩ := uniform_expanded_work D S E basic Cf hq hj hp
  exact ⟨d,fun A F U W hw x hx h =>
    (actualMasterWork_le A F U W D S E basic hj hp hw q x).trans (hd A F x hx h)⟩

end ThinTrees.CostLP

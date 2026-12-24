module

public import ThinTrees.PrizeCoefficients

@[expose] public section

/-! # From the prepared halving program to the quantitative threshold oracle -/

namespace ThinTrees.PrizeAlgorithm
open Optimization Marginal MoveSearch Midpoint

variable {m Λ b : ℕ} {O : Label m} {o : Oracles m} {p : QVector m}
  {l : List (Ends m)} {ε : ℚ} {cfg : Parameters O}

abbrev Variable (E G D : Type) :=
  let V := E × Bool
  (V × V) ⊕ E ⊕ (G × (Bool ⊕ (V × V) ⊕ E)) ⊕ (D × ((V × V) ⊕ E))

theorem variable_count (E G D : Type) [Fintype E] [Fintype G] [Fintype D] :
    Fintype.card (Variable E G D) = coords (Fintype.card E) (Fintype.card G) (Fintype.card D) := by
  simp only [Variable,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,coords]; ring

def searches (b : ℕ) := 3*(2*(optWidth b + 1) + 2)
def thresholdWidth (b : ℕ) := 4*(2*(optWidth b + 1)) + 11 + 32

theorem searches_poly : Time.Poly searches :=
  (Time.Poly.const 3).mul (((Time.Poly.const 2).mul (optWidth_poly.add (.const 1))).add (.const 2))

theorem threshold_poly : Time.Poly thresholdWidth :=
  (((Time.Poly.const 4).mul ((Time.Poly.const 2).mul (optWidth_poly.add (.const 1)))).add
    (.const 11)).add (.const 32)

structure SearchBounds (M r ν : ℚ) (b : ℕ) : Prop where
  rounds : Optimization.rounds M ν ≤ searches b
  entropy : Bits (thresholdWidth b) (ν/(32*M))
  inner : Bits (thresholdWidth b) (ν/(16*M)*r)
  threshold : ∀ (test : ℚ → Bool) (k : ℕ), k ≤ Optimization.rounds M ν →
    let I := (step test ν)^[k] (-M,M)
    Bits (thresholdWidth b) ((I.1+I.2)/2)

theorem search_bounds {M r ν : ℚ} (hm : 1 ≤ M) (hv : 0 < ν)
    (hM : Bits (optWidth b) M) (hr : Bits (optWidth b) r) (hν : Bits (optWidth b) ν) :
    SearchBounds M r ν b := by
  have hs {k : ℕ} (h : k ≤ 2^(optWidth b)) : k.size ≤ optWidth b + 1 := by
    apply Nat.size_le.mpr
    rw [pow_succ]; have : 0 < 2^(optWidth b) := by positivity
    omega
  have hp : precisionBits M ν ≤ 2*(optWidth b+1) := by
    unfold precisionBits
    have := hs hM.1
    have := hs hν.2
    omega
  refine ⟨(rounds_bound hm hv).trans (by unfold searches; gcongr),?_,?_,?_⟩
  · exact (hν.div ((show Bits 32 32 by simpa using Bits.natural 32).mul hM)).mono
      (by unfold thresholdWidth; omega)
  · exact ((hν.div ((show Bits 16 16 by simpa using Bits.natural 16).mul hM)).mul hr).mono
      (by unfold thresholdWidth; omega)
  · intro test k hk I
    obtain ⟨a,q,hq,ha,hq',he⟩ := query_bits hm hv test k hk
    have h₀ : (q : ℤ) ≠ 0 := by omega
    exact (Bits.of_fraction h₀ ha (by simpa using hq')
      (x := (I.1+I.2)/2) (by simpa using he)).mono (by unfold thresholdWidth; omega)

/-- The particular programs sent to GLS and dKV have bounded dimensions
and coefficients. They are the programs defining these solver calls. -/
structure Ready (o : Oracles m) (p : QVector m) (ε : ℚ) (cfg : Parameters O) (b : ℕ) : Prop where
  size : ∃ (G D : Type) (_ : Fintype G) (_ : Fintype D)
    (P : Program (↥O × Bool) ↥O G D) (ord : Active.Order O),
    P.RootSetup ord ∧ Coefficients P p ε b ∧
    Fintype.card (Variable ↥O G D) ≤ dimension b ∧ cfg.tests = o.tests P ∧ cfg.solve = o.solve P
  threshold : SearchBounds cfg.M cfg.r (ε^2 / (16*O.card)) b
  terminal : Bits (b+b+4) (ε^2 / 4)

theorem Prepared.bounds (hc : Prepared o Λ O l p ε cfg) (hs : LevelSize p ε Λ b)
    (hi : Inputs Λ O l p ε) : Ready o p ε cfg b := by
  obtain ⟨G,D,fg,fd,P,ord,h,hex,hc,_,_,_,_,_,hp,he,_,hm,hr,hT,hS⟩ := hc
  have hco := hs.coefficients h hex he hc hp
  have hs₁ : 1 ≤ cfg.M := by
    exact_mod_cast (show 1 ≤ (cfg.M:ℝ) by rw [hm]; exact Program.one_le_M)
  have hε : 0 < ε := by exact_mod_cast hi.2.2.2.2.1
  have hn := Finset.card_pos.mpr hi.2.1
  obtain ⟨hM,hR,hV⟩ := hco.parameters hm hr hs.eps
  refine ⟨⟨G,D,fg,fd,P,ord,h,hco,?_,hT,hS⟩,search_bounds hs₁ (by positivity) hM hR hV,?_⟩
  · rw [variable_count]; exact hco.count.coordinates
  rw [sq]
  exact (hs.eps.mul hs.eps).div (by simpa using Bits.natural 4)

theorem Oracles.preparation (o : Oracles m) (s : LevelSize p ε Λ b) (hi : Inputs Λ O l p ε)
    (k : ℕ) (a : State m) :
    ∃ cfg : Parameters O, o.run Λ k a O l p ε = cfg.plan (o.searcher k) k a p ε ∧
      Ready o p ε cfg b := by
  refine ⟨(prepareData o hi).val,?_,(prepareData o hi).property.bounds s hi⟩
  simp [Oracles.run,hi]

end ThinTrees.PrizeAlgorithm

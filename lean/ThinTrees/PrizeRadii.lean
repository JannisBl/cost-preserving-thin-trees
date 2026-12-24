module

public import ThinTrees.PrizeNumerical

@[expose] public section

/-! # Polynomial volume ratios for the numerical solvers

A rational radius with an exponent bound w lies between 2⁻ʷ and 2ʷ
whenever it is positive. We apply this to the actual GLS and dKV
radii. In the volume quotient the common unit ball factor cancels.
-/

namespace ThinTrees.Optimization

theorem Bits.pow {x : ℚ} {b : ℕ} (h : Bits b x) (n : ℕ) : Bits (n*b) (x^n) := by
  induction n with
  | zero => rw [pow_zero,zero_mul]; unfold Bits; decide
  | succ n ih => rw [pow_succ,Nat.succ_mul]; exact ih.mul h

theorem volume_ratio {R r : ℚ} {a b : ℕ} (hR : Bits a R) (hr : Bits b r)
    (hp : 0 < R) (hq : 0 < r) (d : ℕ) :
    Real.log (((R:ℝ)/r)^d) ≤ ((d*(a+b) : ℕ):ℝ) := by
  have h : R/r ≤ (2:ℚ)^(a+b) := (le_abs_self _).trans (hR.div hr).abs_le
  have h' : (R:ℝ)/r ≤ (2:ℝ)^(a+b) := by exact_mod_cast h
  have hs := Real.log_le_log (show 0 < (R:ℝ)/r by positivity) h'
  have ht : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  rw [Real.log_pow] at hs
  rw [Real.log_pow,Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (hs.trans (mul_le_of_le_one_right (by positivity) ht))
    (by positivity)

/-- A central-cut method with reciprocal log-volume progress L exhausts
a volume budget H after at most L(H+1) updates, including the strict
inequality required for a negative answer. -/
theorem volume_stop {L H : ℕ} (hL : 0 < L) (v : ℕ → ℝ) (target : ℝ)
    (h₀ : v 0 - target ≤ H)
    (step : ∀ i < L*(H+1), v (i+1) ≤ v i - 1/L) :
    v (L*(H+1)) < target := by
  have hh (n : ℕ) (hn : n ≤ L*(H+1)) : v n ≤ v 0 - n / (L:ℝ) := by
    induction n with
    | zero => simp
    | succ n ih =>
      apply (step n hn).trans
      rw [Nat.cast_succ, add_div]
      linarith [ih (by omega)]
  have hf := hh _ le_rfl
  rw [Nat.cast_mul,mul_div_cancel_left₀ _ (by positivity : (L:ℝ) ≠ 0),Nat.cast_add,Nat.cast_one] at hf
  linarith

open MoveSearch

theorem gsPass_parameters {M r ν : ℚ} (run : GSQuery → Bool) (n : ℕ) :
    ∀ x ∈ (gsPass M ν r n).logQueries run, x.2 = (ν/(32*M),ν/(16*M)*r) := by
  induction n with
  | zero => simp [gsPass,Plan.logQueries]
  | succ n ih =>
    rw [gsPass,Plan.log_bind]
    intro x hx
    rcases List.mem_append.mp hx with hx|hx
    · exact ih x hx
    split at hx <;> simp only [Plan.logQueries,List.mem_singleton] at hx
    · contradiction
    subst x
    rfl

end ThinTrees.Optimization

namespace ThinTrees.PrizeAlgorithm
open Optimization MoveSearch Marginal Midpoint

variable {m b : ℕ} {O : Label m} {p : QVector m} {ε : ℚ}

theorem Parameters.actual_parameters (cfg : Parameters O)
    (searcher : MinPlan m) (k : ℕ) (a : State m) (oracle : Label m → Bool) (p : QVector m) (ε : ℚ) :
    let ν := ε^2 / (16 * (O.card:ℚ))
    ∀ x ∈ (cfg.numerical searcher k a p ε oracle).logQueries cfg.testOracle,
      x.2.2.2 = ν/(16*cfg.M)*cfg.r := by
  intro ν
  apply Plan.log_translate
  intro s x hx
  simp only [Parameters.potentialPlan,Plan.log_bind,Plan.logQueries,List.append_nil,
    Plan.log_tagQuery] at hx
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hx
  simp only [gsOptimize,Plan.log_bind,Plan.logQueries,List.append_nil] at hq
  exact congrArg Prod.snd (gsPass_parameters _ _ q hq)

def glsOuter (ε : ℚ) (d : ℕ) := 10*(4/ε^2)*(1+(d:ℚ))
def glsOuterBits (b : ℕ) := 10 + (4+2*b) + (1+dimension b+1)
def glsVolume (b : ℕ) := dimension b * (glsOuterBits b + thresholdWidth b)
def dkvBits (b : ℕ) := 200 + 6*(2*b) + 20 + (cWork b+1+1) + 3*(2*b) + 12
def dkvVolume (b : ℕ) := terminalSize b * (dkvBits b + dkvBits b)

theorem glsVolume_poly : Time.Poly glsVolume := by
  have r : Time.Poly glsOuterBits :=
    ((Time.Poly.const 10).add ((Time.Poly.const 4).add ((Time.Poly.const 2).mul .id))).add
      (((Time.Poly.const 1).add layout_poly).add (.const 1))
  exact layout_poly.mul (r.add threshold_poly)

theorem dkvBits_poly : Time.Poly dkvBits := by
  unfold dkvBits cWork
  repeat' first | exact Time.Poly.id | exact Time.Poly.const _ | apply Time.Poly.add | apply Time.Poly.mul

theorem dkvVolume_poly : Time.Poly dkvVolume :=
  terminalSize_poly.mul (dkvBits_poly.add dkvBits_poly)

theorem outer_bits (he : Bits b ε) {d : ℕ} (hd : d ≤ dimension b) :
    Bits (glsOuterBits b) (glsOuter ε d) := by
  have h10 : Bits 10 10 := by simpa using Bits.natural 10
  have h4 : Bits 4 4 := by simpa using Bits.natural 4
  have h1 : Bits 1 1 := by simpa using Bits.natural 1
  exact (h10.mul (h4.div (he.pow 2))).mul (h1.add ((Bits.natural _).mono hd))

variable {n Λ₀ : ℕ} {A : Half m Λ₀} {G : Graph n m} {w : List (Fin n)}
  {η : ℚ} {o : Oracles m} {oracle : Label m → Bool} {calls : List (Call m)}
  {L : List (Numerical m)} {e : Numerical m}

/-- The radius in the actual ellipsoid call is strictly positive. -/
theorem NumericalTrace.target_pos (h : NumericalTrace A G w p η o oracle b calls L)
    (he : e ∈ L) {x : TestCall m} (hx : x ∈ e.glsLog o oracle p η) : 0 < x.2.2.2 := by
  obtain ⟨valid,orig⟩ := h.original e he
  obtain ⟨G',D,fg,fd,P,ord,hs,_,_,_,hl,hr,_,_,_,_,_,hm,hr',_,_⟩ := orig
  have hd : P.Data (fun _ => 1) := by
    refine ⟨hs.eps_le,?_,hs.grid_max,hs.bin_pos,hl,hr,fun _ => .inl rfl⟩
    intro i
    refine ⟨hs.prizes i,?_⟩
    rw [← hs.normalized]
    exact Finset.single_le_sum (fun i _ => P.prize_nn i) (Finset.mem_univ _)
  have hM : 0 < e.cfg.M := by
    have hu : 1 ≤ e.cfg.M := by
      exact_mod_cast (show 1 ≤ (e.cfg.M:ℝ) by rw [hm]; exact Program.one_le_M)
    linarith
  have hR : 0 < e.cfg.r := by
    exact_mod_cast (show (0:ℝ) < e.cfg.r by rw [hr']; exact hd.radius_pos)
  have hε : 0 < accuracy η e.c.level := by exact_mod_cast valid.inputs.2.2.2.2.1
  have hn := Finset.card_pos.mpr valid.odd
  have hx' := e.cfg.actual_parameters (o.searcher (2^e.c.level)) (2^e.c.level)
    (base e.c.state) oracle p (accuracy η e.c.level) x hx
  rw [hx']
  positivity

set_option maxHeartbeats 750000 in
/-- The log-volume comparison holds simultaneously in every retained
coordinate dimension and for every executed threshold test. -/
theorem NumericalTrace.gls_volume (h : NumericalTrace A G w p η o oracle b calls L)
    (he : e ∈ L) {x : TestCall m} (hx : x ∈ e.glsLog o oracle p η)
    {d : ℕ} (hd : d ≤ dimension (levelBound b)) :
    let R := glsOuter (accuracy η e.c.level) d
    let r := x.2.2.2
    0 < r ∧ 0 < R ∧ Bits (glsOuterBits (levelBound b)) R ∧
    Real.log (((R:ℝ)/r)^d) ≤ glsVolume (levelBound b) := by
  intro R r
  have hc := (h.original e he).1
  have hp : 0 < accuracy η e.c.level := by exact_mod_cast hc.inputs.2.2.2.2.1
  have hR : 0 < R := by unfold R glsOuter; positivity
  have hr := h.target_pos he hx
  have hs := h.gls_size x (List.mem_flatMap.mpr ⟨e,he,hx⟩)
  have hu := outer_bits hc.bounds.eps hd
  refine ⟨hr,hR,hu,(volume_ratio hu hs.2.2 hR hr d).trans ?_⟩
  rw [Nat.cast_le]; exact Nat.mul_le_mul_right _ hd

/-- The center and both radii for the deletion SDP in the proof of
`Setup.approx`. The same bit bound works for every sign selection. -/
theorem dkv_sizes {D J : Type} [Fintype D] [Fintype J]
    {P : Program (↥O × Bool) ↥O D J} (hc : Coefficients P p ε b)
    (ho : O.Nonempty) (hC : 1 ≤ P.C) (σ : ↥O → ℝ) :
    let V := ↥O × Bool
    let Z := SDP.rationalCenter (V := V) σ
    let u := dkvBits b
    (∀ i, Bits u (Z.d i)) ∧ (∀ t, Bits u (Z.α t)) ∧
    ∃ r R : ℚ, (r:ℝ) = SDP.innerRadius V ∧ (R:ℝ) = SDP.outerRadius P ∧
      0 < r ∧ 0 < R ∧ Bits u r ∧ Bits u R ∧
      ∀ d ≤ terminalSize b, Real.log (((R:ℝ)/r)^d) ≤ dkvVolume b := by
  intro V Z u
  let N := Fintype.card (↥O × Bool)
  have hn : N ≤ 2*b := by
    unfold N
    rw [Fintype.card_prod,Fintype.card_bool,mul_comm]
    exact Nat.mul_le_mul_left _ hc.count.symbols
  have hp : 0 < N := by
    rw [show N = _ from Fintype.card_prod (α := ↥O) (β := Bool),Fintype.card_bool,Fintype.card_coe]
    exact Nat.mul_pos (Finset.card_pos.mpr ho) (by decide)
  have hN := (Bits.natural N).mono hn
  have h0 : Bits 0 0 := by unfold Bits; decide
  have h1 : Bits 1 1 := by unfold Bits; decide
  have h3 : Bits 3 3 := by unfold Bits; decide
  have h4 : Bits 4 4 := by unfold Bits; decide
  have h20 : Bits 20 20 := by simpa using Bits.natural 20
  have h100 : Bits 100 100 := by simpa using Bits.natural 100
  have h200 : Bits 200 200 := by simpa using Bits.natural 200
  obtain ⟨c,hc',hcb⟩ := hc.coeff
  have hcp : 0 < c := by
    have ht : 1 ≤ c := by exact_mod_cast (show (1:ℝ) ≤ c by rw [hc']; exact hC)
    linarith
  let r := 1 / (200 * (N:ℚ)^6)
  let R := 20 * (c+1) * (N:ℚ)^3
  have hr : Bits u r := (h1.div (h200.mul (hN.pow 6))).mono (by unfold u dkvBits; omega)
  have hR : Bits u R :=
    ((h20.mul (hcb.bits.add h1)).mul (hN.pow 3)).mono (by unfold u dkvBits; omega)
  have hpr : 0 < r := by unfold r; positivity
  have hpR : 0 < R := by unfold R; positivity
  refine ⟨?_,?_,r,R,?_,?_,hpr,hpR,hr,hR,?_⟩
  · intro i
    unfold Z SDP.rationalCenter
    dsimp only
    split
    · exact (h3.div h4).mono (by unfold u dkvBits; omega)
    exact h0.mono (Nat.zero_le _)
  · intro t
    unfold Z SDP.rationalCenter
    dsimp only
    split
    · exact (h1.div (h100.mul (hN.pow 6))).mono (by unfold u dkvBits; omega)
    exact h0.mono (Nat.zero_le _)
  · simp [r,N,SDP.innerRadius,V]
  · simp [R,N,SDP.outerRadius,hc']
  · intro d hd
    refine (volume_ratio hR hr hpR hpr d).trans ?_
    rw [Nat.cast_le]; exact Nat.mul_le_mul_right _ hd

/-- The solver identities match the active program. In particular, the
computed outer radius agrees with the one bounding the Euclidean norm
of all retained GLS coordinates. -/
theorem NumericalTrace.radii (h : NumericalTrace A G w p η o oracle b calls L)
    (he : e ∈ L) :
    let O := oddSet e.c.state
    let ε := accuracy η e.c.level
    let u := levelBound b
    ∃ (J D : Type) (_ : Fintype J) (_ : Fintype D)
      (P : Program (↥O × Bool) ↥O J D),
      e.cfg.tests = o.tests P ∧ e.cfg.solve = o.solve P ∧
      Coefficients P p ε u ∧ Fintype.card (Variable ↥O J D) ≤ dimension u ∧
      (∀ d : ℕ, (glsOuter ε d:ℝ) = 10*P.A*(1+d)) ∧
      (∀ σ : ↥O → ℝ,
        let Z := SDP.rationalCenter (V := ↥O × Bool) σ
        (∀ i, Bits (dkvBits u) (Z.d i)) ∧ (∀ t, Bits (dkvBits u) (Z.α t)) ∧
        ∃ r R : ℚ, (r:ℝ) = SDP.innerRadius (↥O × Bool) ∧ (R:ℝ) = SDP.outerRadius P ∧
          0 < r ∧ 0 < R ∧ Bits (dkvBits u) r ∧ Bits (dkvBits u) R ∧
          ∀ d ≤ terminalSize u, Real.log (((R:ℝ)/r)^d) ≤ dkvVolume u) := by
  intro O ε u
  obtain ⟨valid,orig⟩ := h.original e he
  obtain ⟨J,D,fj,fd,P,ord,hs,hex,hc,h1,_,_,_,_,hp,hε,_,_,_,ht,hS⟩ := orig
  have hco := valid.bounds.coefficients hs hex hε hc hp
  refine ⟨J,D,fj,fd,P,ht,hS,hco,?_,?_,dkv_sizes hco valid.odd h1⟩
  · rw [variable_count]
    exact hco.count.coordinates
  · intro d
    unfold glsOuter ε
    push_cast
    rw [hε]
    rfl

def updates (progress : ℕ → ℕ) (b : ℕ) :=
  progress (dimension (levelBound b)) * (glsVolume (levelBound b)+1)

def totalUpdates (progress : ℕ → ℕ) (b : ℕ) := totalGLS b * updates progress b

theorem updates_poly {progress : ℕ → ℕ} (hp : Time.Poly progress) :
    Time.Poly (updates progress) :=
  (hp.comp totalDimension_poly).mul ((glsVolume_poly.comp level_poly).add (.const 1))

theorem totalUpdates_poly {progress : ℕ → ℕ} (hp : Time.Poly progress) :
    Time.Poly (totalUpdates progress) :=
  totalGLS_poly.mul (updates_poly hp)

/-- Only the per-step log-volume decrease comes from the central-cut
algorithm. The bound on the initial gap is derived from the actual data.
The sequence is measured relative to the target ball volume. -/
theorem NumericalTrace.stop (h : NumericalTrace A G w p η o oracle b calls L)
    (he : e ∈ L) {x : TestCall m} (hx : x ∈ e.glsLog o oracle p η)
    {d : ℕ} (hd : d ≤ dimension (levelBound b))
    (progress : ℕ → ℕ) (hp : 0 < progress (dimension (levelBound b)))
    (v : ℕ → ℝ)
    (h₀ : v 0 ≤ Real.log (((glsOuter (accuracy η e.c.level) d : ℝ) / x.2.2.2)^d))
    (hstep : ∀ i < updates progress b,
      v (i+1) ≤ v i - 1 / (progress (dimension (levelBound b)) : ℝ)) :
    v (updates progress b) < 0 := by
  have hgap := h₀.trans (h.gls_volume he hx hd).2.2.2
  exact volume_stop hp v 0 (H := glsVolume (levelBound b)) (by rw [sub_zero]; exact hgap) hstep

theorem NumericalTrace.total_updates (h : NumericalTrace A G w p η o oracle b calls L)
    (progress : ℕ → ℕ) (rounds : TestCall m → ℕ)
    (hcount : ∀ q ∈ L.flatMap (fun e => e.glsLog o oracle p η), rounds q ≤ updates progress b) :
    ((L.flatMap (fun e => e.glsLog o oracle p η)).map rounds).sum ≤ totalUpdates progress b := by
  have bound (qs : List (TestCall m)) (hs : ∀ q ∈ qs, rounds q ≤ updates progress b) :
      (qs.map rounds).sum ≤ qs.length * updates progress b := by
    induction qs with
    | nil => simp
    | cons q qs ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,add_comm _ (updates progress b)]
      exact Nat.add_le_add (hs q List.mem_cons_self) (ih fun j hj => hs j (List.mem_cons_of_mem _ hj))
  exact (bound _ hcount).trans (Nat.mul_le_mul_right _ h.gls)

end ThinTrees.PrizeAlgorithm

module

public import ThinTrees.PrizeProgram

@[expose] public section

/-! # Instantiating the rational odd-sign routine on a list of active labels -/

namespace ThinTrees.PrizeAlgorithm
open Marginal MoveSearch Midpoint

variable {m : ℕ}

def RationalData {O : Label m} {G D : Type} (P : Program (↥O × Bool) ↥O G D) : Prop :=
  (∃ c : ℚ, (c:ℝ) = P.C) ∧ (∃ ε : ℚ, (ε:ℝ) = P.ε) ∧
  (∀ e, ∃ w : ℚ, (w:ℝ) = P.p e) ∧ (∀ a, ∃ q : ℚ, (q:ℝ) = P.q a) ∧
  (∀ b, ∃ t : ℚ, (t:ℝ) = P.t b)

/-- The integer minimizer acts on the full labels for move search, and on
active labels for entropy. The numerical algorithms are only called on
rational programs. The same procedures serve all guesses and matroids. -/
structure Oracles (m : ℕ) where
  queries : ℕ → ℕ
  searcher : ℕ → MinPlan m
  rank_min (k) : Minimizes (searcher k) (queries k) (2*k*m)
  minimize (O : Label m) : (Finset ↥O → ℤ) → Finset ↥O
  entropy_min (O : Label m) : Program.Minimizer ↥O (minimize O)
  tests {O : Label m} {G D : Type} : Program (↥O × Bool) ↥O G D → Tests m
  solve {O : Label m} {G D : Type} : Program (↥O × Bool) ↥O G D → Solver O
  gls {O : Label m} {G D : Type} [Fintype G] [Fintype D]
    (P : Program (↥O × Bool) ↥O G D) (ord : Active.Order O) : P.RootSetup ord →
    RationalData P → (∀ e, P.left e = (e,false)) → (∀ e, P.right e = (e,true)) →
    ∀ U R, P.GLS (signs O R) (free O U) (tests P U R)
  dkv {O : Label m} {G D : Type} [Fintype G] [Fintype D]
    (P : Program (↥O × Bool) ↥O G D) (ord : Active.Order O) : P.RootSetup ord →
    RationalData P → 1 ≤ P.C → ∀ R g, SDP.DKV P (signs O R) g (solve P R)

structure Parameters (O : Label m) where
  M : ℚ
  r : ℚ
  tests : Tests m
  solve : Solver O

/-- No independence decisions enter the choice of program parameters. -/
def Parameters.plan {O : Label m} (cfg : Parameters O) (searcher : MinPlan m) (k : ℕ)
    (a : Fin m → ℕ) (p : QVector m) (ε : ℚ) : IndependencePlan m (Label m) :=
  (MoveSearch.sign searcher k a (estimated p ε O (estimate cfg.tests cfg.M cfg.r ε O))
    O.card O ∅).bind fun R => .done (retained cfg.solve ε R)

noncomputable section

def Inputs (Λ : ℕ) (O : Label m) (l : List (Ends m)) (p : QVector m) (ε : ℚ) : Prop :=
  1 ≤ Λ ∧ O.Nonempty ∧ ListsPairs O l ∧ (∀ i ∈ O, 0 < (p i:ℝ)) ∧
    (0:ℝ) < ε ∧ (ε:ℝ) ≤ 1/16

def Prepared (o : Oracles m) (Λ : ℕ) (O : Label m) (l : List (Ends m))
    (p : QVector m) (ε : ℚ) (cfg : Parameters O) : Prop :=
  ∃ (G D : Type) (_ : Fintype G) (_ : Fintype D)
    (P : Program (↥O × Bool) ↥O G D) (ord : Active.Order O),
    P.RootSetup ord ∧ P.ExactRows ∧ P.C = Λ/P.ε^20 ∧ 1 ≤ P.C ∧
    (∀ e, P.left e = (e,false)) ∧ (∀ e, P.right e = (e,true)) ∧
    (∀ x : Ends m → ℝ, (∑ ij ∈ Active.path ord,
      (x (Active.embed ij.1) - x (Active.embed ij.2))^2) = pathEnergy x l) ∧
    0 < cost (real p) (incidence O) ∧
    (∀ e : ↥O, P.p e = (p e.val:ℝ) / cost (real p) (incidence O)) ∧
    (ε:ℝ) = P.ε ∧ RationalData P ∧ (cfg.M:ℝ) = P.M ∧ (cfg.r:ℝ) = P.radius ∧
    cfg.tests = o.tests P ∧ cfg.solve = o.solve P

/-- This guard decides the input conditions over the rationals and
the finite list before the presentation reaches either solver. -/
instance inputDecidable (Λ : ℕ) (O : Label m) (l : List (Ends m))
    (p : QVector m) (ε : ℚ) : Decidable (Inputs Λ O l p ε) :=
  decidable_of_iff (1 ≤ Λ ∧ O.Nonempty ∧ (l.Nodup ∧ ∀ i, i ∈ l ↔ i.1 ∈ O) ∧
    (∀ i ∈ O, 0 < p i) ∧ 0 < ε ∧ ε ≤ 1/16) (by
      unfold Inputs ListsPairs
      rw [← show ((1/16:ℚ):ℝ) = 1/16 by norm_num]
      norm_cast)

open Presentation

/-- Read the endpoint order, divide the prizes by the active total,
then pass the exact rows and scales to the two numerical solvers. -/
def prepareData (o : Oracles m) {Λ : ℕ} {O : Label m} {l : List (Ends m)}
    {p : QVector m} {ε : ℚ} (hi : Inputs Λ O l p ε) : {cfg // Prepared o Λ O l p ε cfg} := by
  let ord := Active.inputOrder hi.2.2.1
  let w := fun e : ↥O => p e.val / ∑ i ∈ O, p i
  have hp := hi.2.2.2.1
  have he := hi.2.2.2.2.1
  have hu := hi.2.2.2.2.2
  have hπ : 0 < cost (real p) (incidence O) := by
    rw [cost_incidence]
    exact Finset.sum_pos hp hi.2.1
  have hnorm (e : ↥O) : (w e:ℝ) = (p e.val:ℝ) / cost (real p) (incidence O) := by
    rw [cost_incidence]
    simp [real,w]
  have hw (e : ↥O) : 0 < (w e:ℝ) := (hnorm e).symm ▸ div_pos (hp e.val e.property) hπ
  have hn : ∑ e, (w e:ℝ) = 1 := by
    simp only [hnorm]
    change (∑ e : ↥O, real p e.val / cost (real p) (incidence O)) = 1
    rw [← Finset.sum_div, ← Finset.sum_subtype O (fun _ => Iff.rfl) (real p),
      ← cost_incidence, div_self hπ.ne']
  let P := program ord hw he Λ
  have hC : 1 ≤ P.C := by
    change 1 ≤ (Λ:ℝ)/(ε:ℝ)^20
    rw [le_div_iff₀ (by positivity),one_mul]
    exact (pow_le_one₀ he.le (by linarith : (ε:ℝ) ≤ 1)).trans (by exact_mod_cast hi.1)
  have hrat : RationalData P :=
    ⟨⟨(Λ:ℚ)/ε^20,by push_cast; rfl⟩,⟨ε,rfl⟩,fun e => ⟨w e,rfl⟩,
      fun a => ⟨q w ε a.val,rfl⟩,fun j => ⟨t ε j.val,rfl⟩⟩
  exact ⟨⟨objective ord Λ ε,radiusQ w ε,o.tests P,o.solve P⟩,
    ↥(rows w ε),↥(bins w ε),inferInstance,inferInstance,P,ord,
    program_root ord hw he Λ hn hu,program_exact ord hw he Λ,rfl,hC,fun _ => rfl,fun _ => rfl,
    Active.input_energy hi.2.2.1,hπ,hnorm,rfl,hrat,objective_eq ord hw he Λ,
    radius_eq ord hw he Λ,rfl,rfl⟩

theorem prepare (o : Oracles m) {Λ : ℕ} {O : Label m} {l : List (Ends m)}
    {p : QVector m} {ε : ℚ} (hi : Inputs Λ O l p ε) : ∃ cfg, Prepared o Λ O l p ε cfg :=
  ⟨(prepareData o hi).val,(prepareData o hi).property⟩

/-- The presentation is determined before querying the independence
oracle. The terminal answer is thresholded in the same sign plan. -/
def Oracles.run (o : Oracles m) (Λ k : ℕ) (a : Fin m → ℕ) (O : Label m)
    (l : List (Ends m)) (p : QVector m) (ε : ℚ) : IndependencePlan m (Label m) :=
  if hi : Inputs Λ O l p ε then
    (prepareData o hi).val.plan (o.searcher k) k a p ε else .done ∅

theorem half_exact (hls : SpannerInput) :
    ∃ Λ₀, 1 ≤ Λ₀ ∧ ∀ (m) (o : Oracles m), ∃ A : Half m Λ₀,
      A.queries = o.queries ∧ A.run = o.run := by
  classical
  obtain ⟨Λ₀,h₀,halg⟩ := algorithmic_half hls
  refine ⟨Λ₀,h₀,fun m o => ⟨⟨o.queries,o.run,?_⟩,rfl,rfl⟩⟩
  intro Λ k a O l p ε B oracle h hb hex hΛ _ hO hf hl hp hpo he hu
  have hi : Inputs Λ O l p ε := ⟨hΛ,hO,hl,hpo,he,hu⟩
  obtain ⟨G,D,fG,fD,P,ord,hs,_,hC,hC',hl',hr',henergy,hπ,hnorm,he',hrat,hM,hr,ht,hd⟩ :=
    (prepareData o hi).property
  obtain ⟨c,hc⟩ := hrat.1
  choose w hw using hrat.2.2.1
  let cfg := (prepareData o hi).val
  have hgls : ∀ U R, P.GLS (signs O R) (free O U) (cfg.tests U R) := by
    rw [show cfg.tests = o.tests P from ht]
    exact o.gls P ord hs hrat hl' hr'
  have hdkv : ∀ R g, SDP.DKV P (signs O R) g (cfg.solve R) := by
    rw [show cfg.solve = o.solve P from hd]
    exact o.dkv P ord hs hrat hC'
  obtain ⟨hcount,hsub,hok,J,hJ,hjeq,hpr,hcuts⟩ := halg h hb hex (o.rank_min k) hO hf P ord
    hs hC hC' hl' hr' l henergy p ε c cfg.M cfg.r w hp hπ hnorm he' hc hw hM hr
    (o.entropy_min O) cfg.tests hgls cfg.solve hdkv
  subst J
  simp only [Oracles.run, dite_eq_left hi, Parameters.plan, Plan.run_bind, Plan.run,
    Plan.cost_bind, Plan.cost, add_zero]
  exact ⟨hcount,_,hsub,hok,hJ,hpr,hcuts⟩

theorem half_of_oracles (hls : SpannerInput) :
    ∃ Λ₀, 1 ≤ Λ₀ ∧ ∀ m, Oracles m → Nonempty (Half m Λ₀) := by
  obtain ⟨Λ₀,h₀,halg⟩ := half_exact hls
  exact ⟨Λ₀,h₀,fun m o => ⟨(halg m o).choose⟩⟩

end
end ThinTrees.PrizeAlgorithm

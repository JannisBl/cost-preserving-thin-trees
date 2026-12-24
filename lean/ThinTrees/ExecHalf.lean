module

public import ThinTrees.ExecForm
public import ThinTrees.ExecChart
public import ThinTrees.ExecTerminal

@[expose] public section

/-! # Odd-coordinate rounding with explicit numerical procedures

Both optimization routines are fixed before making the first independence
query. The sign search uses the optimal value comparisons for this exact
grid and these exact bins. The terminal routine reads the same path. -/

noncomputable section
namespace ThinTrees.Runtime.ExecPrize
open Marginal PrizeAlgorithm MoveSearch Midpoint
open PrizeRows (normalized)

variable (M : DenseLP.Machine) (build : Halving.Form → RuntimeThreshold.Description)
  {m b : ℕ} {O : Label m} {l : List (Ends m)} {p : QVector m} {ε : ℚ}

def Compiles : Prop :=
  ∀ {m b : ℕ} {O : Label m} {l : List (Ends m)} {p : QVector m} {ε : ℚ}
    (hi : Inputs b O l p ε), ExecTemplate.Represents M (model hi) (build (data b O l p ε))

def cfg (hi : Inputs b O l p ε) : Parameters O where
  M := Presentation.objective (ord hi) b ε
  r := Presentation.radiusQ (normalized O p) ε
  tests := ExecTemplate.oracle M (build (data b O l p ε))
    (Fintype.card ↥(Presentation.rows (normalized O p) ε))
    (Fintype.card ↥(Presentation.bins (normalized O p) ε)) ε
  solve := ExecTerminal.solver (model hi) (ord hi) hi.2.1

def plan (b k : ℕ) (a : Fin m → ℕ) (O : Label m) (l : List (Ends m)) (p : QVector m)
    (ε : ℚ) : IndependencePlan m (Label m) :=
  if hi : Inputs b O l p ε then
    (cfg M build hi).plan ((libraryOracles m).searcher k) k a p ε else .done ∅

theorem half (ht : Compiles M build) (hls : SpannerInput) :
    ∃ Λ₀, 1 ≤ Λ₀ ∧ ∀ m, ∃ A : Half m Λ₀,
      A.queries = (libraryOracles m).queries ∧ A.run = plan M build := by
  obtain ⟨Λ₀,h₀,halg⟩ := algorithmic_half hls
  refine ⟨Λ₀,h₀,fun m => ⟨⟨(libraryOracles m).queries,plan M build,?_⟩,rfl,rfl⟩⟩
  intro b k a O l p ε B oracle h hb hex hΛ _ hO hf hl hp hpo he hu
  have hi : Inputs b O l p ε := ⟨hΛ,hO,hl,hpo,he,hu⟩
  let P := model hi
  let o := libraryOracles m
  let c := cfg M build hi
  have hd := Halving.program_data P (setup hi) (fun _ => rfl) (fun _ => rfl)
  have hgls : ∀ U R, P.GLS (signs O R) (free O U) (c.tests U R) :=
    (ht hi).gls hd (Halving.coeffs P (rational hi)) (ε := ε) rfl
  have hdkv : ∀ R g, SDP.DKV P (signs O R) g (c.solve R) :=
    ExecTerminal.dkv P (ord hi) hi.2.1 (setup hi) (one_le hi)
  have hc : (((b:ℚ)/ε^20:ℚ):ℝ) = P.C := by push_cast; rfl
  have hM : (c.M:ℝ) = P.M := Presentation.objective_eq (ord hi) (pos hi) he b
  have hr : (c.r:ℝ) = P.radius := Presentation.radius_eq (ord hi) (pos hi) he b
  obtain ⟨hcount,hsub,hok,J,hJ,hjeq,hpr,hcuts⟩ := halg (Λ := b) h hb hex (o.rank_min k)
    hO hf P (ord hi) (setup hi) rfl (one_le hi) (fun _ => rfl) (fun _ => rfl)
    l (Active.input_energy hl) p ε ((b:ℚ)/ε^20) c.M c.r (normalized O p)
    hp (positive hi) (normal (O := O) (p := p)) rfl hc (fun _ => rfl) hM hr
    (o.entropy_min O) c.tests hgls c.solve hdkv
  subst J
  simp only [plan,dite_eq_left hi,Parameters.plan,Plan.run_bind,Plan.run,
    Plan.cost_bind,Plan.cost,add_zero]
  exact ⟨hcount,_,hsub,hok,hJ,hpr,hcuts⟩

end ThinTrees.Runtime.ExecPrize

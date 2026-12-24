module

public import ThinTrees.ExecSupplied
public import ThinTrees.ExecPrize
public import ThinTrees.ExecOracleCost

@[expose] public section

/-! # The Section 1 call is a specialization of the Section 3 algorithm

At a capped optimum the half-prize procedure sees the optimal point
twice, as the reference tree point and as its independent point. The
compiled product oracle gives exactly the same answers as supplying
this oracle to the general adaptive machine. -/

namespace ThinTrees.Runtime.ExecPrize
open Turing.MultiTapeTM Marginal PrizeAlgorithm RuntimeMarginal TightSearch
open Reduction (Face FaceCorrect Components Verified)
open ExecSearch (width encInstance input)

variable (U : CostLP.IntegerCut.EK.UniformProgram) (M : DenseLP.Machine)
variable {Cf : ℝ} {Λ : ℕ} {D : Components Cf Λ} {f : Face}

def Specializes (f : Face) : Prop :=
  ∀ {n m} (G : Graph (n+1) m) (z p : QVector m), real z ∈ G.poly → (∀ i, 0 ≤ p i) →
    search U M f (point G z,List.ofFn p) =
      prize M f (fun w => independent U (point G z,w)) (input G z z p (1/2))

theorem specializes (ha : Reduction.FaceAgreement D f)
    (hi : ExecSearch.Implements D.half (increment M))
    (hd : ∀ m, (D.half m).run = plan M ExecTemplate.build) : Specializes U M f := by
  have hu : PrizeIncrement.Implements U D (run U M ExecTemplate.build) :=
    agreement U M _ D hd (compiles M)
  have hh : Reduction.PrizeAgreement D U (search U M f) :=
    PrizeSearch.agreement U D _ _ ha (PrizeIncrement.agreement hu)
  intro n m G z p hz hp
  rw [hh G z p hz hp,Reduction.Components.prize,Reduction.unpack_eq,prize,
    ExecSearch.width_input,ExecSearch.agreement ha hi G z z p (1/2) _ hz (by norm_num)]
  simp only [ExecOracle.check_mask]

theorem half_specialization (hf : FaceCorrect Cf f)
    (h : PrizeSpec (constant Cf Λ) (prize M f)) (he : Specializes U M f) :
    Reduction.PrizeCorrect (constant Cf Λ / (1/2)^20) (search U M f) := by
  intro n m hn G z p hz hp
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨T,hT,_⟩ := hf hn G z hz
    have hpos (i) : 0 ≤ real p i := by simpa [real] using hp i
    rw [he G z p hz hp]
    obtain ⟨I,hI,hr,hw,ht⟩ := h G z z p (1/2) (G.faceBases (real z))
      (fun w => independent U (point G z,w)) hz (independent_iff U G z hn hz)
      ⟨T,hT⟩ (G.face_exchange _) (G.nonneg hz) (fun _ => le_rfl)
      (G.face_independent hz) hpos (by norm_num) (by norm_num)
    refine ⟨I,hI,hr,?_,?_⟩
    · norm_num at hw
      linarith only [hw]
    simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using ht

structure Guarantees (Cf : ℝ) (Λ : ℕ) (f : Face) : Prop where
  prize_pos : 0 < constant Cf Λ
  cost_pos : 0 < combined Cf Λ
  general : PrizeSpec (constant Cf Λ) (prize M f)
  oracle : ExecOracle.Machine (prize M f) encInstance encBits width
  total : ExecOracle.Costed (prize M f) encInstance encBits width
  same : Specializes U M f
  algorithms : Verified (Cf := Cf) (Λ := Λ) U M f (search U M f)

theorem joint (ls : LightSpanner) :
    ∃ Λ : ℕ, 1 ≤ Λ ∧ ∀ {Cf : ℝ} {f : Face}, 0 < Cf → FaceCorrect Cf f →
      RunsInPolyTime encPoint encBits f → Guarantees U M Cf Λ f := by
  obtain ⟨Λ,hΛ,hA⟩ := ExecAdaptive.supplied M ls
  choose A _ hplan using hA
  refine ⟨Λ,hΛ,?_⟩
  intro Cf f hCf hf ht
  let D : Components Cf Λ := ⟨A,tree hf⟩
  have ha : Reduction.FaceAgreement D f := face_agrees hf A
  have hi : ExecSearch.Implements D.half (increment M) := implements M D.half hplan
  have hg : PrizeSpec (constant Cf Λ) (prize M f) := prize_spec M ha hi hCf hΛ
  have he : Specializes U M f := specializes U M ha hi hplan
  have hp : Reduction.PrizeCorrect (constant Cf Λ / (1/2)^20) (search U M f) := half_specialization U M hf hg he
  have hu := search_time U M ht
  have hc := constant_pos hCf Λ
  have hk : 0 ≤ Cf + constant Cf Λ / (1/2)^20 := by positivity
  obtain ⟨ta,qa,tb,qb⟩ := Reduction.cost_and_marginals M U hf hp hk ht hu
  have ho := prize_time M ht
  exact ⟨hc,by unfold combined; positivity,hg,ho,ho.total ExecSearch.width_time,he,
    hf,ht,hp,hu,qa,ta,qb,tb⟩

end ThinTrees.Runtime.ExecPrize

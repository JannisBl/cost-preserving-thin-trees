module

public import ThinTrees.ExecGrid
public import ThinTrees.ExecTerminalTyped
public import ThinTrees.ExecTemplateForm

@[expose] public section

/-! # Binary input to the two solvers

The same form supplies the trial objective comparisons and terminal
deletion. Only the reciprocal of the accuracy needs a unary budget.
A larger budget yields exactly the same presentation. -/

namespace ThinTrees.Runtime.ExecPrize
open Marginal PrizeAlgorithm Turing.MultiTapeTM ComputableInPolyTime
open DenseLP.Binary (encVec)
open PrizeWalk (token)
open Halving (Form encForm)
open PrizeRows (normalized)

abbrev Input := ℕ × List Bool × List PrizeWalk.Token × List ℚ × ℚ × ℕ
abbrev encInput := encProd encNat (encProd encBits (encProd (encList PrizeWalk.encToken)
  (encProd encVec ExecGrid.encRange)))

def form (x : Input) : Form :=
  let O := x.2.1
  let p := x.2.2.2.1
  let ε := x.2.2.2.2.1
  let n := min x.2.2.2.2.2 ⌈1 / ε⌉₊
  let w := PrizeRows.active (O,p)
  ((O,w),PrizePath.path x.2.2.1,ExecGrid.grid (O,p,ε,n),PrizeBins.generate w ε,ε,(x.1:ℚ)/ε^20)

theorem form_time : ComputableInPolyTime form encInput encForm := by
  have h := id' (encIn := encInput)
  have ho := h.snd'.fst'
  have hp := h.snd'.snd'.snd'.fst'
  have ha := h.snd'.snd'.snd'.snd'
  have he := ha.fst'
  have hn := binary_min_unary' ha.snd' (RuntimeThreshold.ceil_time.comp (rat_div' (const 1) he))
  have hw := PrizeRows.active_time.comp (ho.prod hp)
  have hq := ExecGrid.grid_time.comp (ho.prod (hp.prod (he.prod hn)))
  have hc := rat_div' (rat_natCast.comp h.fst') (rat_pow' he (const 20))
  have hraw := (ho.prod hw).prod ((PrizePath.path_time.comp h.snd'.snd'.fst').prod
    (hq.prod ((PrizeBins.generate_time hw he).prod (he.prod hc))))
  unfold form
  simpa only [Function.comp_def,id_eq] using hraw

variable {m b : ℕ} {O : Label m} {l : List (Ends m)} {p : QVector m} {ε : ℚ}

def data (b : ℕ) (O : Label m) (l : List (Ends m)) (p : QVector m) (ε : ℚ) :=
  ExecTemplate.raw O p ε b l (ExecGrid.grid (maskOf O,List.ofFn p,ε,⌈ε⁻¹⌉₊))

theorem form_eq {n : ℕ} (hn : ε⁻¹ ≤ (n:ℚ)) :
    form (b,maskOf O,l.map token,List.ofFn p,ε,n) = data b O l p ε := by
  simp only [form,one_div,min_eq_right (Nat.ceil_le.mpr hn)]
  rfl

noncomputable section

variable (hi : Inputs b O l p ε)
include hi

lemma positive : 0 < cost (real p) (incidence O) := by
  rw [cost_incidence]
  exact Finset.sum_pos hi.2.2.2.1 hi.2.1

omit hi in
lemma normal (i : ↥O) : (normalized O p i:ℝ) = (p i.val:ℝ) / cost (real p) (incidence O) := by
  rw [cost_incidence]
  simp [real,normalized]

lemma pos (i : ↥O) : 0 < (normalized O p i:ℝ) := by
  rw [normal (O := O) (p := p)]
  exact div_pos (hi.2.2.2.1 _ i.property) (positive hi)

abbrev ord := Active.inputOrder hi.2.2.1
abbrev model := Presentation.program (ord hi) (pos hi) hi.2.2.2.2.1 b

theorem setup : (model hi).RootSetup (ord hi) := by
  apply Presentation.program_root _ _ _ _ _ hi.2.2.2.2.2
  simp only [normal (O := O) (p := p)]
  change (∑ i : ↥O, real p i.val / cost (real p) (incidence O)) = 1
  rw [← Finset.sum_div, ← Finset.sum_subtype O (fun _ => Iff.rfl) (real p),
    ← cost_incidence, div_self (positive hi).ne']

theorem one_le : 1 ≤ (model hi).C := by
  have he := hi.2.2.2.2.1
  have hu := hi.2.2.2.2.2
  change 1 ≤ (b:ℝ)/(ε:ℝ)^20
  rw [le_div_iff₀ (by positivity),one_mul]
  exact (pow_le_one₀ he.le (by linarith : (ε:ℝ) ≤ 1)).trans (by exact_mod_cast hi.1)

theorem rational : RationalData (model hi) :=
  ⟨⟨(b:ℚ)/ε^20,by push_cast; rfl⟩,⟨ε,rfl⟩,fun e => ⟨normalized O p e,rfl⟩,
    fun a => ⟨Presentation.q (normalized O p) ε a.val,rfl⟩,fun j => ⟨Presentation.t ε j.val,rfl⟩⟩

theorem terminal : ExecTerminal.Represents (model hi) (data b O l p ε) := by
  refine ⟨rfl,⟨normalized O p,fun _ => rfl,PrizeRows.active_eq O p⟩,
    PrizePath.path_nodup hi.2.2.1,PrizePath.mem_path hi.2.2.1,rfl,?_,fun _ => rfl,fun _ => rfl⟩
  change ((b:ℚ)/ε^20:ℚ) = (model hi).C
  push_cast
  rfl

end
end ThinTrees.Runtime.ExecPrize

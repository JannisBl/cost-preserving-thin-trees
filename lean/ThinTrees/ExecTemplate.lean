module

public import ThinTrees.ExecTemplateListTime
public import ThinTrees.ExecChart

@[expose] public section

/-! # Producing and certifying the midpoint coefficient table

The program data are given before any move, and each sign and free
mask is supplied later. The ordered representation works simultaneously
for every pair of masks. -/

namespace ThinTrees.ExecTemplate
open ThinTrees.Runtime Runtime.Halving RuntimeThreshold Marginal
open Midpoint Midpoint.Program RuntimeEntropy.ChartOrder
open RuntimeEllipsoid (vector)

open PrizeAlgorithm
open Runtime.PrizeWalk (token)

variable (M : DenseLP.Machine) {m : ℕ} {O : Label m} {G D : Type} [Fintype G] [Fintype D]
    {R : Program (Vid O) ↥O G D} {x : Form} {e : Index ↥O} {g : Index G} {d : Index D}

theorem Data.represents (h : Data R x e g d) : Represents M R (build x) :=
  ⟨e,g,d,order e g d,covered e g d,h.labels,inst x e g d,h.templates_eq,
    fun U S b a r c => h.value_eq U S M b a c r⟩

theorem build_spec_general (O : Label m) (p : QVector m) (ε : ℚ) (b : ℕ) {l : List (Ends m)} (hl : ListsPairs O l)
    (hw : ∀ i, 0 < (PrizeRows.normalized O p i:ℝ))
    (he : (0:ℝ) < ε) (y : Grid) (hn : (y.map Prod.fst).Nodup)
    (hm : ∀ r q, (r,q) ∈ y ↔ ∃ a : ↥(Presentation.rows (PrizeRows.normalized O p) ε),
      (a.val.1.val.val,a.val.2) = r ∧ Presentation.q (PrizeRows.normalized O p) ε a.val = q) :
    let w := PrizeRows.active (maskOf O,List.ofFn p)
    Represents M (Presentation.program (Active.inputOrder hl) hw he b)
      (build ((maskOf O,w),PrizePath.path (l.map token),y,PrizeBins.generate w ε,ε,(b:ℚ)/ε^20)) := by
  obtain ⟨g,d,h⟩ := form_data O p ε b hl hw he y hn hm
  exact h.represents M

theorem build_spec (O : Label m) (p : QVector m) (j b : ℕ) {l : List (Ends m)}
    (hl : ListsPairs O l)
    (hw : ∀ i, 0 < (PrizeRows.normalized O p i:ℝ))
    (he : (0:ℝ) < accuracy (1/2) j) :
    Represents M (Presentation.program (Active.inputOrder hl) hw he b)
      (build (form (b,maskOf O,l.map token,List.ofFn p,j))) := by
  refine build_spec_general M O p _ b hl hw he (Halving.grid (maskOf O,List.ofFn p,j)) ?_ ?_
  · simp only [Halving.grid,List.map_map,Function.comp_def]
    exact (PrizeRows.rows_nodup _).map (fun _ _ h => h)
  exact grid_entries O p j

end ThinTrees.ExecTemplate

module

public import ThinTrees.RuntimeHalf
public import ThinTrees.RuntimePrizeRows
public import ThinTrees.RuntimePrizeBins
public import ThinTrees.RuntimePrizePath

@[expose] public section

/-! # The explicit numerical data of the halving program

The active mask and ordered weights, consecutive endpoint pairs,
geometric row values and scale bins give the raw program. Generate
them before expanding the two solvers' inequalities. The accuracy,
coefficient, objective bound and inner radius are binary rationals.
-/

namespace ThinTrees.Runtime.Halving
open Marginal PrizeAlgorithm Turing.MultiTapeTM ComputableInPolyTime
open DenseLP.Binary (encVec)
open PrizeWalk (Token encToken)

abbrev Grid := List (PrizeRows.Row × ℚ)
abbrev encGrid := encList (encProd PrizeRows.encRow encRat)
abbrev Edges := List (Token × Token)
abbrev encEdges := encList (encProd encToken encToken)
abbrev Form := (List Bool × List ℚ) × Edges × Grid × List PrizeBins.Bin × ℚ × ℚ
abbrev encForm := encProd (encProd encBits encVec) (encProd encEdges
  (encProd encGrid (encProd (encList PrizeBins.encBin) (encProd encRat encRat))))

def grid (x : PrizeRows.Input) : Grid :=
  (PrizeRows.rows x).map fun i => (i,PrizeRows.q x i)

def form (x : Input) : Form :=
  let O := x.2.1
  let p := x.2.2.2.1
  let j := x.2.2.2.2
  let ε := accuracy (1/2) j
  let w := PrizeRows.active (O,p)
  ((O,w),PrizePath.path x.2.2.1,grid (O,p,j),PrizeBins.generate w ε,ε,(x.1:ℚ)/ε^20)

theorem grid_time : ComputableInPolyTime grid PrizeRows.encInput encGrid :=
  mapWithInput (f := fun x i => (i,PrizeRows.q x i)) PrizeRows.rows_time
    ((snd _ PrizeRows.encRow).prod PrizeRows.q_time)

theorem form_time : ComputableInPolyTime form encInput encForm := by
  have h := id' (encIn := encInput)
  have ho := h.snd'.fst'
  have hp := h.snd'.snd'.snd'.fst'
  have hj := h.snd'.snd'.snd'.snd'
  have he := PrizeIncrement.accuracy_time.comp hj
  have hw := PrizeRows.active_time.comp (ho.prod hp)
  have hq := grid_time.comp (ho.prod (hp.prod hj))
  have hc := rat_div' (rat_natCast.comp h.fst') (rat_pow' he (const 20))
  have hraw := (ho.prod hw).prod ((PrizePath.path_time.comp h.snd'.snd'.fst').prod
    (hq.prod ((PrizeBins.generate_time hw he).prod (he.prod hc))))
  unfold form
  simpa only [Function.comp_def,id_eq] using hraw

variable {m : ℕ} (O : Label m) (p : QVector m) (j : ℕ)

theorem grid_entries (r : PrizeRows.Row) (q : ℚ) :
    (r,q) ∈ grid (maskOf O,List.ofFn p,j) ↔
      ∃ a : PrizeRows.Table O p j, PrizeRows.row a = r ∧
        Presentation.q (PrizeRows.normalized O p) (accuracy (1/2) j) a.val = q := by
  rw [grid,List.mem_map]
  constructor
  · rintro ⟨v,hv,he⟩
    obtain ⟨a,rfl⟩ := (PrizeRows.mem_rows O p j v).mp hv
    rw [PrizeRows.q_eq] at he
    exact ⟨a,Prod.mk.inj he⟩
  rintro ⟨a,rfl,rfl⟩
  exact ⟨_,(PrizeRows.mem_rows O p j _).mpr ⟨a,rfl⟩,by rw [PrizeRows.q_eq]⟩

theorem rows_length :
    (grid (maskOf O,List.ofFn p,j)).length = Fintype.card (PrizeRows.Table O p j) := by
  let x := (maskOf O,List.ofFn p,j)
  have he : (PrizeRows.rows x).toFinset = Finset.univ.image
      (PrizeRows.row (O := O) (p := p) (j := j)) := by
    ext t
    simp only [List.mem_toFinset,Finset.mem_image,Finset.mem_univ,true_and]
    exact PrizeRows.mem_rows O p j t
  rw [grid,List.length_map,← List.toFinset_card_of_nodup (PrizeRows.rows_nodup x),he,
    Finset.card_image_of_injective _ (PrizeRows.row_injective O p j),Finset.card_univ]

theorem bins_length (ε : ℚ) :
    (PrizeBins.generate (PrizeRows.active (maskOf O,List.ofFn p)) ε).length =
      Fintype.card ↥(Presentation.bins (PrizeRows.normalized O p) ε) := by
  have h := PrizeBins.generate_order (PrizeRows.normalized O p) (PrizeRows.labelOrder O) ε
  obtain ⟨k,e,he⟩ := h
  rw [PrizeRows.active_eq]
  change (PrizeBins.generate (List.ofFn (PrizeRows.normalized O p ∘ PrizeRows.labelOrder O)) ε).length = _
  rw [he,List.length_ofFn,← Fintype.card_congr e,Fintype.card_fin]

end ThinTrees.Runtime.Halving

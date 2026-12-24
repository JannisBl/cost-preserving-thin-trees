module

public import ThinTrees.ExecTemplateData

@[expose] public section

/-! # Reading the active program in its generated orders -/

namespace ThinTrees.ExecTemplate
open ThinTrees.Runtime Runtime.Halving Runtime.PrizeWalk Marginal
open Midpoint Midpoint.Program RuntimeEntropy.ChartOrder
open PrizeAlgorithm

lemma repr_rat (q : ℚ) : Threshold.repr (q:ℝ) = q :=
  Rat.cast_injective (α := ℝ) (Threshold.Q.rat q).repr_eq

lemma order_of_list {A B : Type} [Fintype A] (l : List B) (f : A → B)
    (hn : l.Nodup) (hi : Function.Injective f)
    (hm : ∀ b, b ∈ l ↔ ∃ a, f a = b) :
    ∃ e : Index A, l = List.ofFn (f ∘ e.symm) := by
  choose t ht using fun i : Fin l.length => (hm (l.get i)).mp (l.get_mem i)
  have hu : Function.Bijective t := by
    constructor
    · intro i j hij
      exact hn.get_inj_iff.mp (by rw [← ht,← ht,hij])
    intro a
    obtain ⟨i,he⟩ := List.mem_iff_get.mp ((hm (f a)).mpr ⟨a,rfl⟩)
    exact ⟨i,hi ((ht i).trans he)⟩
  let v := Equiv.ofBijective t hu
  have hlen : l.length = Fintype.card A := by simpa using Fintype.card_congr v
  let e : Index A := v.symm.trans (finCongr hlen)
  refine ⟨e,?_⟩
  apply List.ext_getElem
  · rw [List.length_ofFn,hlen]
  intro i h h'
  rw [List.getElem_ofFn]
  exact (ht ⟨i,h⟩).symm

variable {m : ℕ} (O : Label m) (p : QVector m) (ε : ℚ)

def activeIndex : Index ↥O :=
  (PrizeRows.labelOrder O).symm.trans (finCongr (Fintype.card_coe O).symm)

lemma ofFn_active {B : Type} (f : ↥O → B) :
    List.ofFn (f ∘ PrizeRows.labelOrder O) = List.ofFn (f ∘ (activeIndex O).symm) := by
  apply List.ext_getElem
  · simp
  intro i h h'
  rw [List.getElem_ofFn,List.getElem_ofFn]
  rfl

lemma ids_eq :
    Augmentation.edges (maskOf O) =
      List.ofFn (fun i => ((activeIndex O).symm i).val.val) := by
  rw [Augmentation.edges_mask,← Finset.listMap_orderEmbOfFin_finRange O rfl,
    List.map_map,← List.ofFn_eq_map]
  exact ofFn_active O (fun i => i.val.val)

lemma index_eq {x : Form} (hx : x.1.1 = maskOf O) (i : ↥O) :
    idx x i.val.val = (activeIndex O i).val := by
  have hl : ids x = List.ofFn (fun k => ((activeIndex O).symm k).val.val) := by
    rw [ids,hx,ids_eq]
  have hd : (ids x).Nodup := by
    rw [hl,List.nodup_ofFn]
    exact fun j k he => (activeIndex O).symm.injective (Subtype.ext (Fin.ext he))
  have hb : (activeIndex O i).val < (ids x).length := by
    rw [hl,List.length_ofFn]
    exact (activeIndex O i).isLt
  have ha : (ids x)[(activeIndex O i).val] = i.val.val := by
    rw [← List.getD_eq_getElem _ 0 hb,hl,lookup,Equiv.symm_apply_apply]
  rw [idx,← ha,hd.idxOf_getElem]

abbrev BinType := ↥(Presentation.bins (PrizeRows.normalized O p) ε)

abbrev GridType := ↥(Presentation.rows (PrizeRows.normalized O p) ε)

def gridCode (a : GridType O p ε) :=
  ((a.val.1.val.val,a.val.2),Presentation.q (PrizeRows.normalized O p) ε a.val)

def binCode (b : BinType O p ε) := (b.val,Presentation.t ε b.val)

lemma grid_order (y : Grid) (hn : (y.map Prod.fst).Nodup)
    (hm : ∀ r q, (r,q) ∈ y ↔ ∃ a : GridType O p ε,
      (a.val.1.val.val,a.val.2) = r ∧ Presentation.q (PrizeRows.normalized O p) ε a.val = q) :
    ∃ g : Index (GridType O p ε), y = List.ofFn (gridCode O p ε ∘ g.symm) := by
  apply order_of_list
  · exact List.Nodup.of_map Prod.fst hn
  · intro u v h
    have hi := congrArg (fun z => z.1.1) h
    have hj := congrArg (fun z => z.1.2) h
    exact Subtype.ext (Prod.ext (Subtype.ext (Fin.ext hi)) hj)
  rintro ⟨r,q⟩
  simp only [gridCode,Prod.mk.injEq,hm]

lemma bin_order :
    ∃ d : Index (BinType O p ε),
      PrizeBins.generate (PrizeRows.active (maskOf O,List.ofFn p)) ε =
        List.ofFn (binCode O p ε ∘ d.symm) := by
  rw [PrizeRows.active_eq]
  apply order_of_list
  · exact List.Nodup.of_map Prod.fst (PrizeBins.generate_nodup _ _)
  · exact fun _ _ h => Subtype.ext (congrArg Prod.fst h)
  rintro ⟨k,q⟩
  change (k,q) ∈ PrizeBins.generate (List.ofFn (PrizeRows.normalized O p ∘ PrizeRows.labelOrder O)) _ ↔ _
  rw [PrizeBins.generate_mem (PrizeRows.normalized O p) (PrizeRows.labelOrder O)]
  simp only [binCode,Prod.mk.injEq]
  constructor
  · rintro ⟨hk,rfl⟩
    exact ⟨⟨k,hk⟩,rfl,rfl⟩
  rintro ⟨b,rfl,rfl⟩
  exact ⟨b.property,rfl⟩

def raw (b : ℕ) (l : List (Ends m)) (y : Grid) : Form :=
  let w := PrizeRows.active (maskOf O,List.ofFn p)
  ((maskOf O,w),PrizePath.path (l.map token),y,PrizeBins.generate w ε,ε,(b:ℚ)/ε^20)

theorem form_data (b : ℕ) {l : List (Ends m)} (hl : ListsPairs O l)
    (hw : ∀ i, 0 < (PrizeRows.normalized O p i:ℝ))
    (he : (0:ℝ) < ε) (y : Grid) (hn : (y.map Prod.fst).Nodup)
    (hm : ∀ r q, (r,q) ∈ y ↔ ∃ a : ↥(Presentation.rows (PrizeRows.normalized O p) ε),
      (a.val.1.val.val,a.val.2) = r ∧ Presentation.q (PrizeRows.normalized O p) ε a.val = q) :
    ∃ (g : Index (GridType O p ε)) (d : Index (BinType O p ε)),
      Data (Presentation.program (Active.inputOrder hl) hw he b)
        (raw O p ε b l y) (activeIndex O) g d := by
  obtain ⟨g,hg⟩ := grid_order O p ε y hn hm
  obtain ⟨d,hd⟩ := bin_order O p ε
  let z := raw O p ε b l y
  change z.2.2.1 = _ at hg
  change z.2.2.2.1 = _ at hd
  have hr : grids z = Fintype.card (GridType O p ε) := by rw [grids,hg,List.length_ofFn]
  have ht : bins z = Fintype.card (BinType O p ε) := by rw [bins,hd,List.length_ofFn]
  refine ⟨g,d,ids_eq O,hr,ht,(repr_rat _).symm,?_,
    PrizePath.path_nodup hl,PrizePath.mem_path hl,?_,?_,?_,?_,fun _ => rfl,fun _ => rfl⟩
  · apply Rat.cast_injective (α := ℝ)
    rw [Threshold.Q.repr_eq (x := _) ⟨(b:ℚ) / ε^20,by
      push_cast; rfl⟩]
    simp only [coeff,raw]
    push_cast
    rfl
  · intro i
    have hz : z.1.2 = List.ofFn (PrizeRows.normalized O p ∘ (activeIndex O).symm) :=
      (PrizeRows.active_eq O p).trans (ofFn_active O (PrizeRows.normalized O p))
    change prize z _ = Threshold.repr (PrizeRows.normalized O p i:ℝ)
    rw [prize,hz,lookup,Function.comp_apply,Equiv.symm_apply_apply,repr_rat]
  · intro k
    change scale z _ = Threshold.repr (Presentation.t ε k.val:ℝ)
    rw [scale,hd,lookup,Function.comp_apply,Equiv.symm_apply_apply,repr_rat]
    rfl
  · intro a
    change value z _ = Threshold.repr (Presentation.q (PrizeRows.normalized O p) ε a.val:ℝ)
    rw [value,hg,lookup,Function.comp_apply,Equiv.symm_apply_apply,repr_rat]
    rfl
  · intro a
    change owner z _ = (activeIndex O a.val.1).val
    rw [owner,hg,lookup,Function.comp_apply,Equiv.symm_apply_apply]
    exact index_eq O (x := z) rfl a.val.1

end ThinTrees.ExecTemplate

module

public import ThinTrees.RuntimeEntropyCut

@[expose] public section

/-! # Uniform coordinate order for the entropy oracle

Use the sum and product order of the rational chart, with consecutive
blocks for the two endpoint labels and the actual scan order for bins.
This permits generating every matrix and score position directly from
the three dimensions. -/

namespace ThinTrees.RuntimeEntropy
open Midpoint.Program RuntimeSFM
open Turing.MultiTapeTM ComputableInPolyTime

namespace ChartOrder

abbrev Index (α : Type) [Fintype α] := α ≃ Fin (Fintype.card α)
variable {α β : Type} [Fintype α] [Fintype β]

def sum (a : Index α) (b : Index β) : Index (α ⊕ β) :=
  ((Equiv.sumCongr a b).trans finSumFinEquiv).trans (finCongr Fintype.card_sum.symm)

def prod (a : Index α) (b : Index β) : Index (α × β) :=
  ((Equiv.prodCongr a b).trans finProdFinEquiv).trans (finCongr (Fintype.card_prod α β).symm)

theorem left (a : Index α) (b : Index β) (i : α) :
    (sum a b (.inl i)).val = (a i).val := rfl

theorem right (a : Index α) (b : Index β) (j : β) :
    (sum a b (.inr j)).val = Fintype.card α + (b j).val := rfl

theorem pair (a : Index α) (b : Index β) (i : α) (j : β) :
    (prod a b (i,j)).val = (b j).val + Fintype.card β * (a i).val := rfl

def flag : Index Bool := finTwoEquiv.symm.trans (finCongr Fintype.card_bool.symm)

noncomputable def vertex (E : Type) [Fintype E] : Index (E × Bool) :=
  ((Equiv.prodComm E Bool).trans (prod flag (Fintype.equivFin E))).trans
    (finCongr (Fintype.card_congr (Equiv.prodComm Bool E)))

noncomputable def block (E : Type) [Fintype E] := prod (vertex E) (vertex E)

noncomputable def ordinal (D : Type) [Fintype D] : Index D :=
  let s := (Finset.univ : Finset D).toList
  have h : Function.Bijective s.get := by
    refine ⟨fun _ _ he => Finset.univ.nodup_toList.get_inj_iff.mp he,?_⟩
    intro j
    exact List.mem_iff_get.mp (by simp [s])
  (Equiv.ofBijective s.get h).symm.trans (finCongr (by simp [s]))

theorem ordinal_map (D : Type) [Fintype D] :
    Finset.univ.toList.map (fun j => (ordinal D j).val) = List.range (Fintype.card D) := by
  let s := (Finset.univ : Finset D).toList
  have he : s.length = Fintype.card D := by simp [s]
  have hg (j : Fin s.length) : (ordinal D (s.get j)).val = j.val := by
    unfold ordinal
    simp only [Equiv.trans_apply,finCongr_apply,Fin.val_cast]
    exact congrArg Fin.val ((Equiv.ofBijective s.get _).symm_apply_apply j)
  change s.map _ = _
  conv => lhs; rw [← List.ofFn_get s,List.map_ofFn]
  have hr : List.range s.length = List.ofFn (fun i : Fin s.length => i.val) := by
    simpa using Runtime.tabulate_eq s.length id
  conv => rhs; rw [← he,hr]
  exact congrArg List.ofFn (funext hg)

theorem vertex_map (E : Type) [Fintype E] :
    (endpoints E).map (fun i => (vertex E i).val) = List.range (Fintype.card E * 2) := by
  have h₀ (i : Fin (Fintype.card E)) :
      (vertex E ((Fintype.equivFin E).symm i,false)).val = i.val := by
    change ((Fintype.equivFin E) ((Fintype.equivFin E).symm i)).val + Fintype.card E * 0 = _
    simp
  have h₁ (i : Fin (Fintype.card E)) :
      (vertex E ((Fintype.equivFin E).symm i,true)).val = Fintype.card E + i.val := by
    change ((Fintype.equivFin E) ((Fintype.equivFin E).symm i)).val + Fintype.card E * 1 = _
    simp [add_comm]
  have h : List.range (Fintype.card E) = List.ofFn (fun i : Fin (Fintype.card E) => i.val) := by
    simpa using Runtime.tabulate_eq (Fintype.card E) id
  rw [mul_two,List.range_add]
  simp only [endpoints,List.map_append,List.map_ofFn,Function.comp_def,h₀,h₁,h]

noncomputable def chart (E G D : Type) [Fintype E] [Fintype G] [Fintype D] :
    Index (Chart.K E G D) :=
  let v := sum (block E) (Fintype.equivFin E)
  sum (block E) (sum (Fintype.equivFin E)
    (sum (prod (Fintype.equivFin G) (sum flag v)) (prod (ordinal D) v)))

end ChartOrder

def pos (n g j r : ℕ) :=
  let m := n * 2 * (n * 2)
  m + (n + (g * (2 + (m+n)) + (r + (m+n)*j)))

def address (n g j i k : ℕ) :=
  (pos n g j (k + n * 2 * i),pos n g j (i + n * 2 * k))

def layout (n g j : ℕ) : Fields :=
  ((List.range (n*2)).map fun i => (List.range (n*2)).map (address n g j i),
    (List.range n).map fun i => pos n g j (n*2*(n*2) + i))

def layouts (n g d : ℕ) := (List.range d).map (layout n g)

section Correctness
open ChartOrder
variable {E G D : Type} [Fintype E] [Fintype G] [Fintype D]

theorem layout_eq (E G : Type) [Fintype E] [Fintype G] (j : D) :
    layout (Fintype.card E) (Fintype.card G) (ordinal D j).val =
      fields (chart E G D).symm j := by
  rw [layout,← vertex_map,Runtime.tabulate_eq]
  simp only [fields,List.map_map,Function.comp_def,Equiv.symm_symm,chart,Chart.Kidx,
    block,ChartOrder.left,ChartOrder.right,ChartOrder.pair,Fintype.card_prod,Fintype.card_sum,Fintype.card_bool,
    Equiv.apply_symm_apply,address,pos]

theorem layouts_eq (E G D : Type) [Fintype E] [Fintype G] [Fintype D] :
    layouts (Fintype.card E) (Fintype.card G) (Fintype.card D) =
      Finset.univ.toList.map (fields (chart E G D).symm) := by
  rw [layouts,← ordinal_map]
  simp only [List.map_map,Function.comp_def,layout_eq]

end Correctness

section Time
variable {X : Type} {enc : X ↪ List Bool} {n g j r i k d : X → ℕ}

theorem pos_time (hn : ComputableInPolyTime n enc encUnary)
    (hg : ComputableInPolyTime g enc encUnary) (hj : ComputableInPolyTime j enc encUnary)
    (hr : ComputableInPolyTime r enc encUnary) :
    ComputableInPolyTime (fun x => pos (n x) (g x) (j x) (r x)) enc encUnary := by
  have hv := unary_mul' hn (const 2)
  have hm := unary_mul' hv hv
  have hl := unary_add' hm hn
  exact unary_add' hm (unary_add' hn (unary_add' (unary_mul' hg (unary_add' (const 2) hl))
    (unary_add' hr (unary_mul' hl hj))))

theorem address_time (hn : ComputableInPolyTime n enc encUnary)
    (hg : ComputableInPolyTime g enc encUnary) (hj : ComputableInPolyTime j enc encUnary)
    (hi : ComputableInPolyTime i enc encUnary) (hk : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime (fun x => address (n x) (g x) (j x) (i x) (k x)) enc encPair := by
  have hv := unary_mul' hn (const 2)
  exact (pos_time hn hg hj (unary_add' hk (unary_mul' hv hi))).prod
    (pos_time hn hg hj (unary_add' hi (unary_mul' hv hk)))

theorem layout_time (hn : ComputableInPolyTime n enc encUnary)
    (hg : ComputableInPolyTime g enc encUnary) (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun x => layout (n x) (g x) (j x)) enc encFields := by
  have hv := unary_mul' hn (const 2)
  have hp := fst enc encUnary
  have hq := snd enc encUnary
  have hi := fst (encProd enc encUnary) encUnary
  unfold layout
  refine ComputableInPolyTime.prod ?_ ?_
  · apply listTabulate hv
    apply listTabulate (hv.comp hp)
    exact address_time ((hn.comp hp).comp hi) ((hg.comp hp).comp hi)
      ((hj.comp hp).comp hi) (hq.comp hi) (snd _ _)
  · apply listTabulate hn
    exact pos_time (hn.comp hp) (hg.comp hp) (hj.comp hp)
      (unary_add' ((unary_mul' hv hv).comp hp) hq)

theorem layouts_time (hn : ComputableInPolyTime n enc encUnary)
    (hg : ComputableInPolyTime g enc encUnary) (hd : ComputableInPolyTime d enc encUnary) :
    ComputableInPolyTime (fun x => layouts (n x) (g x) (d x)) enc (encList encFields) := by
  have hp := fst enc encUnary
  unfold layouts
  apply listTabulate hd
  exact layout_time (hn.comp hp) (hg.comp hp) (snd _ _)

end Time

variable (P : DenseLP.Machine)

def separate (g d : ℕ) (u : Word) (ω : ℚ) (x : List ℚ) :=
  cut P u ω (layouts u.length g d) x

theorem separate_time {X : Type} {enc : X ↪ List Bool} {g d : X → ℕ} {u : X → Word}
    {ω : X → ℚ} {x : X → List ℚ}
    (hg : ComputableInPolyTime g enc encUnary) (hd : ComputableInPolyTime d enc encUnary)
    (hu : ComputableInPolyTime u enc encBits) (hω : ComputableInPolyTime ω enc encRat)
    (hx : ComputableInPolyTime x enc DenseLP.Binary.encVec) :
    ComputableInPolyTime (fun i => separate P (g i) (d i) (u i) (ω i) (x i)) enc
      RuntimeEllipsoid.encAnswer :=
  cut_time P hu hω (layouts_time (length_bits.comp hu) hg hd) hx

theorem separate_eq {E G D : Type} [Fintype E] [DecidableEq E] [Fintype G] [Fintype D]
    [DecidableEq (Chart.K E G D)]
    (R : Midpoint.Program (E × Bool) E G D) {σ : E → ℝ} (hd : R.Data σ)
    (U : Finset E) {ω : ℚ} (hω : 0 < ω) (x : Chart.K E G D → ℚ)
    (hx : R.Explicit σ U (Chart.decode R σ U (Chart.cast x))) :
    let e := (ChartOrder.chart E G D).symm
    separate P (Fintype.card G) (Fintype.card D) (code U) ω (RuntimeEllipsoid.vector e x) =
      RuntimeEllipsoid.report e ((Threshold.entropy R σ U ω x).map Chart.outward) := by
  intro e
  have hh : (code U).length = Fintype.card E := by rw [code_eq,List.length_ofFn]
  rw [separate,hh,layouts_eq]
  exact cut_eq P _ R hd U hω x hx

end ThinTrees.RuntimeEntropy

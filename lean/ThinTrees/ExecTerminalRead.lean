module

public import ThinTrees.ExecTerminalData

@[expose] public section

/-! # Indexing and decoding the rational chart -/

namespace ThinTrees.ExecTerminal
open Marginal Midpoint Midpoint.SDP Midpoint.SDP.Ellipsoid
open RuntimeRetained (V Coord)
open ThinTrees.Runtime (maskOf mask_lookup lookup)
open Runtime.PrizeWalk (Token)

variable {m : ℕ} {O : Label m} {G D : Type} {f : Data}
  {P : Program (V O) ↥O G D}

def Reads (v : Sample) (x : Coord O → ℚ) :=
  ∀ i, read v (slot O i) = x i

lemma entry_eq (g : Sample → ℚ) (F : (Coord O → ℚ) → ℚ)
    (h : ∀ v x, Reads v x → g v = F x) :
    entry (slots (maskOf O)) g = RuntimeTerminal.coefficients (orderEquiv (coords O)) F := by
  have hz : g zero = F 0 := h _ _ (fun i => by simp [read,zero])
  have hb (a : Coord O) : g (basis (slot O a)) = F (Pi.single a 1) := by
    apply h
    intro i
    simp [read,basis,(slot_injective O).eq_iff,Pi.single_apply,eq_comm]
  simp only [entry,slots_eq,List.map_map,Function.comp_def,hz,hb,
    RuntimeTerminal.coefficients,RuntimeEllipsoid.vector]
  rw [← order_list,List.map_ofFn]
  rfl

lemma sign_iff (s : Label m) (i : ↥O) : signs O s i = 1 ↔ i.val ∈ s := by
  by_cases h : i.val ∈ s <;> norm_num [signs,h]

lemma distinct_iff (t : SDP.Triple (V O)) : SDP.Distinct (tri O t) ↔ SDP.Distinct t := by
  simp [SDP.Distinct,tri,(vertex_injective O).eq_iff]

lemma one_eq (s : Label m) (i : ↥O) :
    one (maskOf s) i.val.val = (if signs O s i = 1 then 1 else 0) := by
  simp only [one,mask_lookup,decide_eq_true_eq,sign_iff]

lemma support_eq (s : Label m) (i : Coord O) :
    support (maskOf s) (slot O i) = RuntimeTerminal.active (signs O s) i := by
  cases i with
  | inl a =>
    simp only [support,slot,del,Bool.false_eq_true,↓reduceIte,mask_lookup,RuntimeTerminal.active]
    exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq,sign_iff])
  | inr t =>
    simp only [support,slot,mulT,ite_true,RuntimeTerminal.active]
    exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq,distinct_iff])

variable (s : Label m) {b : Sample} {x : Coord O → ℚ}

lemma fromDel_eq (h : Reads b x) (i : ↥O) :
    fromSlot (maskOf s) b (del i.val.val) = (answer (signs O s) x).d i := by
  change fromSlot _ b (slot O (.inl i)) = _
  simp only [fromSlot,support_eq,RuntimeTerminal.active,h (.inl i),decide_eq_true_eq,answer]

lemma fromTri_eq (h : Reads b x) (t : SDP.Triple (V O)) :
    fromSlot (maskOf s) b (mulT (tri O t)) = (answer (signs O s) x).α t := by
  change fromSlot _ b (slot O (.inr t)) = _
  simp only [fromSlot,support_eq,RuntimeTerminal.active,h (.inr t),decide_eq_true_eq,answer]

lemma atRow_eq (i : RuntimeTerminal.Scalar (V O) ↥O) (h : Reads b x) :
    atRow (maskOf s) (row O i) b = RuntimeTerminal.scalar (signs O s) i x := by
  rcases i with e|e|t
  · exact fromDel_eq s h e
  · exact congrArg₂ (· - ·) (one_eq s e) (fromDel_eq s h e)
  exact fromTri_eq s h t

lemma initial_eq (hf : Represents P f) (i : Coord O) :
    initial (f,maskOf s) (slot O i) = start (signs O s) i := by
  simp only [initial,hf.mask,support_eq,vertices_eq,List.length_map,order_size]
  cases i <;> simp only [slot,del,mulT,start,RuntimeTerminal.active,rationalCenter,
    Bool.false_eq_true,↓reduceIte,decide_eq_true_eq]

lemma price_eq (hf : Represents P f) (i : Coord O) :
    price (f,maskOf s) (slot O i) = prices P (signs O s) i := by
  obtain ⟨w,hw,hw'⟩ := hf.weights
  cases i with
  | inl e =>
    have h : (ids (maskOf O)).idxOf e.val.val = ((Runtime.PrizeRows.labelOrder O).symm e).val := by
      rw [ids_eq,labels,List.map_ofFn]
      have hin : Function.Injective (fun i : ↥O => i.val.val) :=
        fun _ _ a => Subtype.ext (Fin.ext a)
      have hd := List.nodup_ofFn_ofInjective (hin.comp (Runtime.PrizeRows.labelOrder O).injective)
      have he := hd.idxOf_getElem ((Runtime.PrizeRows.labelOrder O).symm e).val (by simp)
      simpa only [List.getElem_ofFn,Function.comp_def,Fin.eta,Equiv.apply_symm_apply] using he
    have he : rational (P.p e) = w e :=
      Rat.cast_injective (α := ℝ) ((rational_eq (hw e)).trans (hw e).symm)
    simp only [price,slot,del,Bool.not_false,Bool.true_and,mask_lookup,decide_eq_true_eq,
      hw',hf.mask,h,lookup,Function.comp_apply,Equiv.apply_symm_apply,prices,sign_iff,he]
  | inr t => simp [price,slot,mulT,prices]

lemma addresses_eq (O : Label m) :
    addresses (maskOf O) = List.ofFn (RuntimeRetained.address (orderEquiv (coords O))) := by
  rw [addresses,Runtime.mask_length,Runtime.tabulate_eq]
  refine congrArg List.ofFn (funext fun i => ?_)
  rw [RuntimeRetained.address,slots_eq]
  split
  · rename_i hi
    exact order_rank (coords O) (slot_injective O) (.inl ⟨i,hi⟩)
  rename_i hi
  have hh : del i.val ∉ (coords O).elems.map (slot O) := by
    rintro h
    obtain ⟨(e|t),_,he⟩ := List.mem_map.mp h
    · have he' : e.val = i := Fin.ext (congrArg (fun p : Slot => p.2.1) he)
      exact hi (he' ▸ e.property)
    simp [slot,mulT,del] at he
  rw [List.idxOf_eq_length hh,List.length_map,order_size]

end ThinTrees.ExecTerminal

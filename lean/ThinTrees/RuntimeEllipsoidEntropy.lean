module

public import ThinTrees.RuntimeEllipsoidSFM
public import ThinTrees.EntropySFM

@[expose] public section

/-! # Range computation for entropy separation

No numerical range is supplied. The binary magnitudes at the empty set,
full set, and all singletons determine the logarithmic precision passed
to the integer minimizer. -/

namespace ThinTrees.RuntimeSFM
open RuntimeEllipsoid MoveSearch Turing.MultiTapeTM ComputableInPolyTime

def samples (n : ℕ) : Labels :=
  List.replicate n false :: List.replicate n true ::
    (List.range n).map fun i => mask n [i]

def magnitude (f : Value) (ls : Labels) : ℕ :=
  (ls.map fun w => (f w).natAbs).foldr max 0

def numbered (n : ℕ) (f : Value) : Word :=
  minimize n (EntropySFM.bits n (magnitude f (samples n))) f

theorem samples_spec (n : ℕ) : samples n = (EntropySFM.probes n).map label := by
  simp only [samples,EntropySFM.probes,List.map_cons,
    range_fn, ← List.ofFn_eq_map]
  have h (i : Fin n) : mask n [i.val] = label {i} := by
    simpa only [List.map_cons,List.map_nil,List.toFinset_cons,List.toFinset_nil,
      insert_empty_eq] using mask_spec [i]
  simp [h, label, List.ofFn_const, Function.comp_def]

section Correctness
variable {m : ℕ} {f : Value} {g : Subsets m → ℤ} (h : ∀ T, f (label T) = g T)

include h

theorem magnitude_spec (ls : List (Subsets m)) :
    magnitude f (ls.map label) = (EntropySFM.scan ls).run g := by
  induction ls with
  | nil => rfl
  | cons a ls ih =>
    simp only [magnitude,List.map_cons,List.foldr_cons,h,EntropySFM.scan,Plan.run,
      Plan.run_bind] at ih ⊢
    rw [ih]

theorem numbered_spec :
    numbered m f = label ((EntropySFM.numbered SFM.minimize m).run g) := by
  rw [numbered,samples_spec,magnitude_spec h,EntropySFM.numbered,Plan.run_bind,minimize_spec h]

theorem numbered_correct (hs : Submodular g) :
    ∃ T : Subsets m, numbered m f = label T ∧ ∀ S, g T ≤ g S := by
  rw [numbered,samples_spec,magnitude_spec h]
  exact minimize_correct h _ hs (EntropySFM.range_bound g hs)

end Correctness

theorem plan_spec {E : Type} [Fintype E] {f : Value} {g : Finset E → ℤ}
    (h : ∀ T, f (label T) = g (EntropySFM.labels E T)) :
    numbered (Fintype.card E) f =
      label ((EntropySFM.labels E).symm ((EntropySFM.plan SFM.minimize E).run g)) := by
  rw [EntropySFM.plan,Plan.run_bind,Plan.run,Plan.run_tagQuery,Equiv.symm_apply_apply]
  exact numbered_spec (g := g ∘ EntropySFM.labels E) h

section Time
variable {X : Type} {enc : X ↪ List Bool} {n : X → ℕ} {f : X → Value}

theorem samples_time : ComputableInPolyTime samples encUnary encLabels := by
  have hall := (bits_encList_polyTime encBool).2.comp
    (replicate (id' (encIn := encUnary)) (const true))
  have hsingle := listTabulate (g := fun n i => mask n [i]) id'
    (mask_time (fst _ _) (cons' (snd _ _) (const [])))
  exact cons' (empty_time id') (cons' hall hsingle)

private theorem binary_max :
    ComputableInPolyTime (fun q : ℕ × ℕ => max q.2 q.1) (encProd encNat encNat) encNat := by
  have hx := fst encNat encNat
  have hy := snd encNat encNat
  exact ((binary_lt' hx hy).ite hy hx).of_enc_eq fun q => by
    simp only [decide_eq_true_eq]
    split
    · rw [max_eq_left (le_of_lt ‹_›)]
    · rw [max_eq_right (le_of_not_gt ‹_›)]

theorem magnitude_time {ls : X → Labels} (hl : ComputableInPolyTime ls enc encLabels)
    (hf : ComputableInPolyTime (fun q : X × Word => f q.1 q.2)
      (encProd enc encBits) encIntBin) :
    ComputableInPolyTime (fun i => magnitude (f i) (ls i)) enc encNat := by
  have ha := mapWithInput (f := fun i v => (f i v).natAbs) hl (intBin_natAbs.comp hf)
  have hr := (listReverse encNat).comp ha
  have hz := const (encIn := enc) (encOut := encNat) 0
  simp only [magnitude, List.foldr_eq_foldl_reverse]
  refine foldl_inv (step := fun x y => max y x) hr hz binary_max
    (fun i x => x = 0 ∨ x ∈ ((ls i).map fun v => (f i v).natAbs).reverse)
    (fun _ => .inl rfl) ?_ (hz.polyBounded_length.add hr.polyBounded_length) ?_
  · intro i x y h hy
    rcases le_total x y with hl | hl
    · rw [max_eq_left hl]
      exact .inr h
    rw [max_eq_right hl]
    exact hy
  intro i x h
  rcases h with rfl | h
  · exact Nat.le_add_right _ _
  exact (SizedListEncoding.length_elem_le (encA := encNat)
      (encL := encList encNat) _ x h).trans (Nat.le_add_left _ _)

theorem numbered_time (hn : ComputableInPolyTime n enc encUnary)
    (hf : ComputableInPolyTime (fun q : X × Word => f q.1 q.2)
      (encProd enc encBits) encIntBin) :
    ComputableInPolyTime (fun i => numbered (n i) (f i)) enc encBits := by
  have hr := magnitude_time (samples_time.comp hn) hf
  have hw := unary_to_binary.comp (unary_add' (const 3) (unary_mul' (const 2) hn))
  exact minimize_time hn (binary_size.comp (binary_mul.comp (hw.prod hr))) hf

end Time
end ThinTrees.RuntimeSFM

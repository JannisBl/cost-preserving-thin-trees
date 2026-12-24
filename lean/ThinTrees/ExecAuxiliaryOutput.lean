module

public import ThinTrees.ExecAuxiliaryTrees
public import ThinTrees.ExecAuxiliaryTrace
public import ThinTrees.CheckedProposal

@[expose] public section

/-! # Explicit output of the auxiliary quadratic form algorithm

The order of the quotients in the decomposition is also the order
in the signed data. The latter includes the number of trees, each
restricted graph, all original edge labels and the rational matrix.
The final list of tree masks records the packing itself. -/

namespace ThinTrees.Runtime.ExecAuxiliary
open Turing.MultiTapeTM ComputableInPolyTime ExecSites
open Marginal Refined FaceAlgorithm Frame.Elimination CostLP.IntegerCut.EK Matrix

abbrev Output := List Cell × Option Signed × Face.Trees
abbrev encOutput := encProd encFamily (encProd (encSilentOption encSigned) Face.encTrees)

variable (U : UniformProgram) (run : Trial → Report)

def readout (p : Input) : Output :=
  if vertices p.1 ≤ 1 then ([],some (p.1,p.2.length,p.2.length,[],[]),p.2)
  else
    let s := ExecSites.scan U run p
    (s.2.1,generate U run p,masks (trial p s.2.1,s.2.2))

theorem readout_time (htime : ComputableInPolyTime run encTrial encReport) :
    ComputableInPolyTime (readout U run) encInput encOutput := by
  have x := fst encPoint Face.encTrees
  have y := snd encPoint Face.encTrees
  have t := y.length_list'
  have h : ComputableInPolyTime (fun p : Input => (p.1,p.2.length,p.2.length,[],[]))
      encInput encSigned := x.prod (t.prod (t.prod (const ([],[]))))
  have s := scan_time U htime
  have l := s.snd'.fst'
  have d := (trial_time.comp (id'.prod l)).prod s.snd'.snd'
  exact ite_decide (unary_le' (vertices_time.comp x) (const 1))
    ((const []).prod (((optionSome encSigned).comp h).prod y))
    (l.prod ((generate_time U htime).prod (masks_time.comp d)))

variable {n m b t : ℕ} {G : Graph (n+1) m} {z : QVector m} {T : Pack G (real z) t}

/-- Each factor in the output uses the vertices of the corresponding
site and an injection of its retained edges into that site. -/
def Restricts (A : Refined T) (Q : Bundle T b) : Prop :=
  ∃ h : Q.q = A.q, ∀ i : Fin Q.q,
    ∃ f : Fin (Q.ne i) ↪ Fin (A.site (Fin.cast h i)).ne,
      graph (Q.H i) = graph ((A.site (Fin.cast h i)).H.restrict f) ∧
      ∀ e, Q.label ⟨i,e⟩ = (A.site (Fin.cast h i)).label (f e)

/-- Statements of Lemma 2.1 with the recorded decomposition, the exact
multiplicity of each label, and the matrix used for the signing step. -/
def Correct (T : Pack G (real z) t) (y : Output) : Prop :=
  ∃ (A : Refined T) (v : Prices A) (C : Candidate T Refined.width) (W : Pack G (real z) C.b),
    y = (family A v,some (signed C.Q C.L),Face.trees W) ∧
    Restricts A C.Q ∧
    (∀ e, W.usage e = multiplicity C.Q e ∧ multiplicity C.Q e ≤ T.usage e) ∧
    1 ≤ C.b ∧ C.b ≤ t ∧ t ≤ 2*C.b ∧ (t:ℝ) - 205*(t:ℝ)^(7/8:ℝ) ≤ C.b ∧
    (castM C.L).PosSemidef ∧
    (∀ s : Fin (n+1) → Bool, ground s ⬝ᵥ castM C.L *ᵥ ground s ≤ 22 * T.load s) ∧
    ∀ e : C.Q.Edge, (castM C.L - ((t:ℝ)^(1/12:ℝ) / 2) • edgeForm G (C.Q.label e)).PosSemidef

theorem certify (y : Output) (A : Refined T) (v : Prices A) (C : Candidate T Refined.width)
    (W : Pack G (real z) C.b) (hy : y = (family A v,some (signed C.Q C.L),Face.trees W))
    (hr : Restricts A C.Q) (hw : ∀ e, W.usage e = multiplicity C.Q e)
    (hhalf : t ≤ 2*C.b) (hb : (t:ℝ) - 205*(t:ℝ)^(7/8:ℝ) ≤ C.b) : Correct T y :=
  ⟨A,v,C,W,hy,hr,fun e => ⟨hw e,multiplicity_le C.Q e⟩,C.hb,C.hbt,hhalf,hb,
    C.control.psd,C.control.cuts,C.control.dominates⟩

theorem emits (hz : real z ∈ G.poly) (hn : 0 < n) (T : Pack G (real z) t) :
    (readout U run (point G z,Face.trees T)).2.1 = generate U run (point G z,Face.trees T) := by
  rw [readout,vertices_point G z (order_bound hz),ite_eq_right (by omega)]

theorem positive (hr : Good run) (hz : real z ∈ G.poly) (hn : 0 < n) (hfav : Favorable t)
    (T : Pack G (real z) t) :
    Correct T (readout U run (point G z,Face.trees T)) := by
  obtain ⟨A,v,H,hv,hs⟩ := scan_spec U hr hz hn hfav T
  have ht := hfav.gate.pos
  have hb := v.count_pos hn ht hfav.prune
  let C := pruned A hn ht H hv v (solvers A) hb
  obtain ⟨W,hm,hu⟩ := masks_spec A v hn ht H hv hb
  obtain ⟨hc,hh⟩ := generate_eq U A v hn hfav H hv hs
  refine certify _ A v C W ?_ ?_ hu hh (v.count_lower hn ht)
  · have hd : (trial (point G z,Face.trees T) (family A v),(done A v H).2) = done A v H := by
      simp only [trial,Face.trees_length,done]
    rw [readout,vertices_point G z (order_bound hz),ite_eq_right (by omega)]
    simp only [hs,hc,hd,hm,C]
  · exact ⟨rfl,fun i =>
      ⟨Pool.ordered (A.pool.projected (retained H) (solvers A) (v.count hn) i).1,
        rfl,fun _ => rfl⟩⟩

section Single
variable {G : Graph (0+1) m} (T : Pack G (real z) t)

noncomputable def emptySites (ht : 0 < t) : Refined T where
  q := 0
  site := Fin.elim0
  ready i := Fin.elim0 i
  rank := by simp
  balance f hf := by
    simp [hf]
  subset w hw := by
    rw [Finset.univ_eq_empty,Finset.sum_empty]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (hw i)
  glue _ _ := by
    let W := T ⟨0,ht⟩
    have hW : W.val = ∅ := Finset.card_eq_zero.mp (Frame.tree_card G W.property.1)
    exact ⟨W.val,W.property,by simp [hW]⟩

theorem single (hz : real z ∈ G.poly) (ht : 0 < t) :
    Correct T (readout U run (point G z,Face.trees T)) := by
  let A := emptySites T ht
  let C := (Proposal.single T (by omega) ht).val
  obtain ⟨v⟩ := prices_exist A
  have hb : C.b = t := rfl
  refine certify _ A v C T ?_ ⟨rfl,fun i => Fin.elim0 i⟩ ?_ (by omega) ?_
  · rw [readout,vertices_point G z (order_bound hz),ite_eq_left (by decide)]
    have ha : family A v = [] := List.ofFn_zero
    have hc : signed C.Q C.L = (point G z,t,t,[],[]) := by
      refine Prod.ext rfl (Prod.ext rfl (Prod.ext hb (Prod.ext ?_ ?_)))
      · apply List.eq_nil_of_length_eq_zero
        exact List.length_ofFn.trans (show C.Q.q = 0 from rfl)
      · apply List.eq_nil_of_length_eq_zero
        exact List.length_ofFn
    simp only [ha,hc,Face.trees_length]
    rfl
  · intro e
    have h0 : T.usage e = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      have he : (T i).val = ∅ := Finset.card_eq_zero.mp (Frame.tree_card G (T i).property.1)
      simp [mark,he]
    exact le_antisymm (h0.le.trans (Nat.zero_le _)) (multiplicity_le C.Q e)
  · rw [hb]
    exact sub_le_self _ (by positivity)

end Single
end ThinTrees.Runtime.ExecAuxiliary

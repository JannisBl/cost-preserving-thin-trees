module

public import ThinTrees.ExecSigningTime

@[expose] public section

/-! # The frame lemma as a precision algorithm

The graph, endpoints, tree count and rational outputs are binary. Only
the requested precision is unary. When the graph has more than one vertex
the disjoint trees certify b ≤ m. A one-vertex graph has no coordinates
to evaluate, irrespective of how many empty trees are specified. -/

namespace ThinTrees.ExecFrame
open ThinTrees.Runtime Marginal Matrix
open ExecSigning (dim dim_eq dim_time weights weights_eq weights_time lap lap_eq lap_time
  coord coord_time line_eq inner_eq quadratic_eq)
open Turing.MultiTapeTM ComputableInPolyTime
open Discrepancy.SigningData (coordinateTime)
open DenseLP.Binary (encVec)

abbrev Input := GraphData × ℕ × ℕ
abbrev encInput := encProd encGraphData (encProd encNat encUnary)
abbrev Output := List (List ℚ)
abbrev encOutput := encList encVec

/-- Signing scales vectors by 1 / √2. Undo that scaling on the rational
radicand before bisection for standalone frame coordinates. -/
def evaluate (bits : ℕ) (c : ℚ × ℚ) : ℚ := Frame.coordinate c.1 (c.2 * 2) bits

variable (P : DenseLP.Machine)

def run (x : Input) : Output :=
  let g := x.1
  let q := weights P (g,min g.2.length x.2.1)
  let A := lap (dim g) g q
  (List.range g.2.length).map fun e => (List.range (dim g)).map fun i =>
    evaluate x.2.2 (coord P g A (q.getD e 0) e i)

theorem evaluate_time : ComputableInPolyTime (fun x : ℕ × ℚ × ℚ => evaluate x.1 x.2)
    (encProd encUnary Discrepancy.SigningData.encPair) encRat := by
  have h := snd encUnary Discrepancy.SigningData.encPair
  exact coordinateTime.comp ((fst _ _).prod (h.fst'.prod (rat_mul' h.snd' (const 2))))

theorem run_time : ComputableInPolyTime (run P) encInput encOutput := by
  have hg := fst encGraphData (encProd encNat encUnary)
  have hx := snd encGraphData (encProd encNat encUnary)
  have hm := hg.snd'.length_list'
  have hn := dim_time.comp hg
  have hq := (weights_time P).comp (hg.prod (binary_min_unary' hm hx.fst'))
  have ha := lap_time hn hg hq
  have he := fst encInput encUnary
  have hi := fst (encProd encInput encUnary) encUnary
  have hc := coord_time P (hg.comp hi.fst') (ha.comp hi.fst')
    (listGetDWithInput (hq.comp hi.fst') hi.snd' 0) hi.snd' (snd _ _)
  unfold run
  apply listTabulate hm
  apply listTabulate (hn.comp he)
  have hr := evaluate_time.comp ((hx.snd'.comp hi.fst').prod hc)
  simpa only [Function.comp_def] using hr

variable {n m b : ℕ} {G : Graph (n+1) m}

lemma bounds (h : Frame.Packed G b) (hb : 1 ≤ b) : n ≤ m ∧ (0 < n → b ≤ m) := by
  obtain ⟨owner,ho⟩ := h
  have hc (i : Fin b) :
      (Finset.univ.filter fun e => owner e = i).card = n := Frame.tree_card G (ho i)
  constructor
  · exact (hc ⟨0,hb⟩).symm.le.trans
      ((Finset.card_le_univ _).trans (Fintype.card_fin _).le)
  intro hn
  have hs : Function.Surjective owner := by
    intro i
    obtain ⟨e,he⟩ := Finset.card_pos.mp (hn.trans_eq (hc i).symm)
    exact ⟨e,(Finset.mem_filter.mp he).2⟩
  simpa using Fintype.card_le_of_surjective _ hs

lemma eval_eq (a r : ℚ) (bits : ℕ) :
    evaluate bits (a,r/2) = Frame.coordinate a r bits := by
  simp [evaluate]

theorem run_eq (h : Frame.Packed G b) (hb : 1 ≤ b) (bits : ℕ) :
    run P (graph G,b,bits) = List.ofFn fun e => List.ofFn (Frame.approx G b bits e) := by
  obtain ⟨hn,hb'⟩ := bounds h hb
  simp only [run,dim_eq (G := G) hn,show (graph G).2.length = m by simp [graph],tabulate_eq]
  refine congrArg List.ofFn (funext fun e => congrArg List.ofFn (funext fun i => ?_))
  have hp := Frame.weights_pos h hb
  simp only [min_eq_right (hb' (Nat.zero_lt_of_lt i.isLt)),weights_eq P hn h hb,
    lap_eq,lookup,coord,line_eq P hp,inner_eq,quadratic_eq,eval_eq,
    Frame.approx,Frame.coeff,Frame.Elimination.pivot]

/-- A single exact frame works for all bit requests to the same machine.
The total output is the matrix of approximations, including shape and
edge order. Internal rank is quantified over all vertex partitions. -/
def Specification (algorithm : Input → Output) : Prop :=
  ∀ {n m b : ℕ} (G : Graph (n+1) m), Frame.Packed G b → 1 ≤ b →
    ∃ u : Fin m → Fin n → ℝ,
      (∑ e, vecMulVec (u e) (u e) = 1) ∧
      (∀ e, u e ⬝ᵥ u e ≤ (1 + 1 / (b:ℝ)) / b) ∧ Frame.InternalRank G u ∧
      (∀ e i, Frame.Radical (u e i)) ∧
      ∀ bits, ∃ v : Fin m → Fin n → ℚ,
        algorithm (graph G,b,bits) = List.ofFn (fun e => List.ofFn (v e)) ∧
        ∀ e i, Frame.Sized (bits+2) (v e i) ∧ |(v e i : ℝ) - u e i| ≤ (1/2:ℝ)^bits

theorem frame : RunsInPolyTime encInput encOutput (run P) ∧ Specification (run P) := by
  refine ⟨runs_iff.mpr (run_time P),?_⟩
  intro n m b G h hb
  obtain ⟨hi,hl,hr,he⟩ := Frame.computer_frame h hb
  refine ⟨fun e i => (Frame.expression h hb e i).value,hi,hl,hr,?_,fun bits =>
    ⟨Frame.approx G b bits,run_eq P h hb bits,fun e i =>
      ⟨(he bits e i).1,(he bits e i).2.2⟩⟩⟩
  intro e i
  let x := Frame.expression h hb e i
  exact ⟨x.a,x.r,x.nn,rfl⟩

/-- The entries of the local block in the joint signing request evaluate
to the very same precision outputs after removing the common 1 / √2.
In particular the signing route uses exactly the rescaled and whitened
vectors of the standalone frame lemma. -/
theorem local_block {t : ℕ} {z : QVector m} {T : Pack G (real z) t} (Q : Bundle T b)
    (hb : 1 ≤ b) (j : Fin Q.q) (bits : ℕ) :
    run P (graph (Q.H j),b,bits) =
      List.ofFn fun e : Fin (Q.ne j) => List.ofFn fun i : Fin (Q.nv j) =>
        evaluate bits (ExecSigning.localValue P b (ExecSigning.sites Q)
          (j.val,e.val) (j.val,i.val)) := by
  rw [run_eq P (Q.packed j) hb]
  refine congrArg List.ofFn (funext fun e => congrArg List.ofFn (funext fun i => ?_))
  have he := ExecSigning.localValue_eq P Q hb ⟨j,e⟩ ⟨j,i⟩
  simp only [ExecSigning.addr,Bundle.second,↓reduceDIte,ExecSigning.pair,Frame.Expr.scale] at he
  rw [he,eval_eq]
  rfl

end ThinTrees.ExecFrame

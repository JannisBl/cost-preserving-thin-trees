module

public import ThinTrees.ExecSigningLap

@[expose] public section

/-! # Choosing frame weights by determinant comparisons

An update changes the smallest offending index. Its denominator growth
is controlled by the same rational weight bound as in the frame proof.
The guard is redundant on valid instances and bounds malformed runs. -/

namespace ThinTrees.ExecSigning
open ThinTrees.Runtime RuntimeDet DenseLP.Binary
open Turing.MultiTapeTM ComputableInPolyTime
open Discrepancy.SigningData (sized_length)

abbrev Problem := GraphData × ℕ
abbrev encProblem := encProd encGraphData encUnary
abbrev encStage := encProd encProblem encVec

def cap (m b : ℕ) := m * (2 * (3 * Frame.weightBits m b + 7) + 1)
def scale (b : ℕ) : ℚ := 1 / (4 * (b:ℚ)^2)

def change (b : ℕ) (q : List ℚ) (e : ℕ) :=
  (List.range q.length).map fun i =>
    if i = e then (1-scale b) * q.getD i 0 else q.getD i 0

variable (P : DenseLP.Machine)

def det (g : GraphData) (q : List ℚ) := determinant P (lap (dim g) g q)

def test (x : Problem) (q : List ℚ) (e : ℕ) := decide
  (det P x.1 (change x.2 q e) <
    det P x.1 q * (1 - scale x.2 * ((1 + 1 / (x.2:ℚ)) / x.2)))

def candidates (x : Problem) (q : List ℚ) := (List.range q.length).filter (test P x q)

def raw (x : Problem) (q : List ℚ) :=
  let l := candidates P x q
  if l.isEmpty then q else change x.2 q (l.headD 0)

def update (x : Problem) (q : List ℚ) :=
  let v := raw P x q
  if (encVec v).length ≤ cap x.1.2.length x.2 then v else q

def weights (x : Problem) :=
  let m := x.1.2.length
  (update P x)^[Frame.fuel m x.2] (List.replicate m 1)

variable {n m b : ℕ} {G : Graph (n+1) m} {q : Frame.Weights m}

lemma change_eq (b : ℕ) (q : Frame.Weights m) (e : Fin m) :
    change b (List.ofFn q) e.val = List.ofFn (Frame.change b q e) := by
  rw [change,List.length_ofFn,tabulate_eq]
  refine congrArg List.ofFn (funext fun i => ?_)
  by_cases hi : i = e
  · subst i; simp [Frame.change,Frame.cQ,scale]
  simp [Frame.change,hi,Fin.val_inj]

lemma det_eq (hn : n ≤ m) (hp : (Frame.S G (Frame.lift q)).PosDef) :
    det P (graph G) (List.ofFn q) = Frame.detQ G q := by
  rw [det,dim_eq hn,lap_eq]
  exact determinant_eq P _ (by rw [← Frame.cast_S] at hp; exact hp)

lemma test_eq (hn : n ≤ m) (hg : Frame.Packed G b) (hb : 1 ≤ b)
    (hq : ∀ e, 0 < Frame.lift q e) (e : Fin m) :
    test P (graph G,b) (List.ofFn q) e.val = true ↔ e ∈ Frame.bad G b q := by
  have hc : ∀ f, 0 < Frame.lift (Frame.change b q e) f := by
    rw [Frame.lift_change]
    exact Frame.rescale_positive hb hq e
  rw [Frame.bad,Finset.mem_filter_univ]
  simp only [test,change_eq,det_eq P hn (Frame.positive hg hb hc),
    det_eq P hn (Frame.positive hg hb hq),decide_eq_true_eq,
    scale,Frame.cQ]

lemma cap_le {k : ℕ} (hk : k ≤ Frame.weightBits m b) (hq : ∀ e, Frame.Sized k (q e)) :
    (encVec (List.ofFn q)).length ≤ cap m b := by
  apply length_encList_le_mul encRat List.length_ofFn.le
  intro v hv
  obtain ⟨e,rfl⟩ := List.mem_ofFn.mp hv
  exact sized_length ((hq e).mono hk)

lemma iterate_eq (hn : n ≤ m) (hg : Frame.Packed G b) (hb : 1 ≤ b)
    (hq : ∀ e, 0 < Frame.lift q e) {k j : ℕ} (hs : ∀ e, Frame.Sized k (q e))
    (hk : j * Frame.factorBits b + k ≤ Frame.weightBits m b) :
    (update P (graph G,b))^[j] (List.ofFn q) = List.ofFn (Frame.run G b j q) := by
  induction j generalizing q k with
  | zero => rfl
  | succ j ih =>
    have ht := test_eq P hn hg hb hq
    rw [Frame.run]
    by_cases h : (Frame.bad G b q).Nonempty
    · let e := (Frame.bad G b q).min' h
      have he := Transfer.first_eq _ h _ ht
      have hc : candidates P (graph G,b) (List.ofFn q) ≠ [] := by
        intro ha
        have hh : e.val ∈ candidates P (graph G,b) (List.ofFn q) :=
          List.mem_filter.mpr ⟨List.mem_range.mpr (by simp), (ht e).mpr (Finset.min'_mem _ _)⟩
        simp [ha] at hh
      have hm : (candidates P (graph G,b) (List.ofFn q)).headD 0 = e.val := by
        simpa only [candidates,List.length_ofFn,Transfer.first] using he
      have hu : raw P (graph G,b) (List.ofFn q) = List.ofFn (Frame.change b q e) := by
        simp only [raw,List.isEmpty_iff,hm,hc,↓reduceIte,change_eq]
      have hh := Frame.change_size (b := b) hs e
      have hl : (encVec (List.ofFn (Frame.change b q e))).length ≤
          cap (graph G).2.length b := by
        simp only [graph,List.length_ofFn]
        rw [Nat.succ_mul] at hk
        exact cap_le (by omega) hh
      rw [Function.iterate_succ_apply,dite_eq_left h]
      have heq : update P (graph G,b) (List.ofFn q) = List.ofFn (Frame.change b q e) := by
        simp only [update,hu,hl,↓reduceIte]
      rw [heq]
      apply ih _ hh
      · rw [Nat.succ_mul] at hk; omega
      · rw [Frame.lift_change]; exact Frame.rescale_positive hb hq e
    · have he : candidates P (graph G,b) (List.ofFn q) = [] := by
        by_contra hne
        obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ hne
        obtain ⟨hi,hm⟩ := List.mem_filter.mp hi
        have hi' : i < m := by simpa using hi
        exact h ⟨⟨i,hi'⟩,(ht _).mp hm⟩
      have hu : update P (graph G,b) (List.ofFn q) = List.ofFn q := by
        simp [update,raw,he]
      rw [Function.iterate_fixed hu,dite_eq_right h]

theorem weights_eq (hn : n ≤ m) (hg : Frame.Packed G b) (hb : 1 ≤ b) :
    weights P (graph G,b) = List.ofFn (Frame.weights G b) := by
  have hh := iterate_eq P (q := 1) hn hg hb (by simp [Frame.lift])
    (fun _ => Frame.Sized.one 0) (j := Frame.fuel m b) (by simp [Frame.weightBits])
  rw [show List.ofFn (1 : Frame.Weights m) = List.replicate m 1 by exact List.ofFn_const m 1] at hh
  simpa [weights,graph,Frame.weights,Frame.fuel,List.ofFn_const] using hh

end ThinTrees.ExecSigning

module

public import ThinTrees.ExecAdaptiveRun

@[expose] public section

/-! # Total bit time for the online interaction

Every invocation pays the machine clock for its actual input and the
length of that input for transfer, including the supplied indices. The
bound depends only on the initial problem, with the reciprocal accuracy
budget. The supplier's own work in choosing its next move is separate.
-/

namespace ThinTrees.ExecAdaptive
open ThinTrees.Runtime Runtime.ExecPrize Marginal PrizeAlgorithm MoveSearch
open Turing.MultiTapeTM ComputableInPolyTime
open Runtime.Decision (Masks encMasks)

def Clocked {A B : Type} (ea : A ↪ List Bool) (eb : B ↪ List Bool)
    (f : A → B) (q : ℕ → ℕ) : Prop :=
  Time.Poly q ∧ ComputableInTimeAndSpace f ea eb
    (fun x => q (ea x).length) (fun x => q (ea x).length)

private theorem clock {A B : Type} {ea : A ↪ List Bool} {eb : B ↪ List Bool}
    {f : A → B} (h : ComputableInPolyTime f ea eb) :
    ∃ q, Clocked ea eb f q := by
  obtain ⟨c,d,h⟩ := runs_iff.mpr h
  exact ⟨_,(Time.Poly.const c).mul ((Time.Poly.id.add (.const 2)).pow d),h⟩

variable (M : DenseLP.Machine)

def tailCost (a b : ℕ → ℕ) (x : Input) : Masks → List Rank.Choice → ℕ
  | s, [] =>
    let n := (encState (x,s)).length
    n + b n
  | s, t::L =>
    let n := (encStep ((x,s),t)).length
    n + a n + tailCost a b x (respond M x s t) L

def totalCost (i a b : ℕ → ℕ) (x : Input) (L : List Rank.Choice) : ℕ :=
  let n := (encInput x).length
  n + i n + tailCost M a b x (start x) L

def Costed : Prop :=
  ∃ i a b q, Clocked encInput encMasks start i ∧
    Clocked encStep encMasks (fun z => respond M z.1.1 z.1.2 z.2) a ∧
    Clocked encState encBits (close M) b ∧ Time.Poly q ∧
    ∀ {m : ℕ} (x : Input) (L : List (Trial m)), x.2.1.length = m → L.length ≤ m →
      totalCost M i a b x (L.map Rank.choice) ≤ q (encInput x).length

private theorem width (x : Input) : x.2.1.length ≤ (encInput x).length := by
  simp only [encInput,length_encProd,encBits_apply]
  omega

private theorem stepWidth {x : Input} {s : Masks} {m : ℕ} (t : Trial m)
    (hx : m ≤ (encInput x).length) (hs : (encMasks s).length ≤ 3*m + 1) :
    (encStep ((x,s),Rank.choice t)).length ≤ 13*(encInput x).length + 6 := by
  have ht : (Rank.encChoice (Rank.choice t)).length ≤ 3*m+1 := by
    simp only [Rank.encChoice,Rank.choice,length_encProd,encUnary_apply,List.length_replicate]
    omega
  rw [encStep,length_encProd,encState,length_encProd]
  dsimp only
  omega

private theorem tail_bound {a b : ℕ → ℕ} (ha : Time.Poly a) (hb : Time.Poly b)
    {m : ℕ} (x : Input) (L : List (Trial m)) (s : Masks)
    (hx : m ≤ (encInput x).length) (hs : (encMasks s).length ≤ 3*m + 1) :
    let u := 13*(encInput x).length + 6
    tailCost M a b x s (L.map Rank.choice) ≤ L.length * (u + a u) + (u + b u) := by
  induction L generalizing s with
  | nil =>
    have hw : (encState (x,s)).length ≤ 13*(encInput x).length + 6 := by
      rw [encState,length_encProd]
      dsimp only
      omega
    simpa only [List.map_nil,tailCost,List.length_nil,zero_mul,zero_add] using
      Nat.add_le_add hw (hb.mono hw)
  | cons t L ih =>
    have hw := stepWidth t hx hs
    have he := Nat.add_le_add hw (ha.mono hw)
    have h := ih (respond M x s (Rank.choice t)) (by rw [respond_size]; exact hs)
    simp only [List.map_cons,tailCost,List.length_cons,Nat.succ_mul L.length]
    dsimp only at h
    exact (Nat.add_le_add he h).trans_eq (Nat.add_left_comm _ _ _ |>.trans (Nat.add_assoc _ _ _).symm)

theorem total : Costed M := by
  obtain ⟨i,hi⟩ := clock start_time
  obtain ⟨a,ha⟩ := clock (respond_time M)
  obtain ⟨b,hb⟩ := clock (close_time M)
  have h := ((Time.Poly.const 13).mul .id).add (.const 6)
  refine ⟨i,a,b,_,hi,ha,hb,(Time.Poly.id.add hi.1).add
    ((Time.Poly.id.mul (h.add (ha.1.comp h))).add (h.add (hb.1.comp h))),?_⟩
  intro m x L hx hl
  have hw := hx.symm.le.trans (width x)
  have hs : (encMasks (start x)).length ≤ 3*m + 1 := by
    simp only [encMasks,start,length_encProd,encBits_apply,List.length_replicate,hx]
    omega
  exact Nat.add_le_add_left
    ((tail_bound M ha.1 hb.1 x L (start x) hw hs).trans
      (Nat.add_le_add (Nat.mul_le_mul_right _ (hl.trans hw)) le_rfl)) _

end ThinTrees.ExecAdaptive

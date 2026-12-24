module

public import ThinTrees.ExecOracleReplay

@[expose] public section

/-! # Correctness, termination and bounds for replay -/

namespace ThinTrees.ExecOracle
open Turing.MultiTapeTM ComputableInPolyTime

variable {A B : Type} {ea : A ↪ Word} {eb : B ↪ Word} {f : Test → A → B} {width : A → ℕ}

namespace Replay

variable {o : Test} {x : A} {q : Test → A → Log} {t : History}
  (hv : ∀ t o, Correct t o → ∀ x, Valid t (f (read t) x) (f o x)
    (q (read t) x) (q o x))
include hv

lemma request (h : Invariant (width x) o (q (check (width x) o) x) t)
    {w : Word} (hw : (controller f width q (t,x)).1 = some w) :
    w.length = width x ∧ w ∉ t.2 ∧ w ∈ q (check (width x) o) x := by
  let r := q (read t) x
  have hm : miss (extend (width x) t r) r = some w := hw
  have hn : w ∉ (extend (width x) t r).2 := of_decide_eq_true (List.find?_some (p := fun u => decide (u ∉ (extend (width x) t r).2)) hm)
  have he : w.length = width x := by
    by_contra hne
    exact hn (List.mem_append_right _ (List.mem_filter.mpr
      ⟨List.mem_of_find?_eq_some hm,decide_eq_true hne⟩))
  have hi := hv _ _ (h.extended r) x
  exact ⟨he, fun u => hn (List.mem_append_left _ u), hi.ask w hm⟩

lemma complete (h : Invariant (width x) o (q (check (width x) o) x) t)
    (hw : (controller f width q (t,x)).1 = none) :
    controller f width q (t,x) = (none,f (check (width x) o) x) := by
  have hi := hv _ _ (h.extended (q (read t) x)) x
  exact Prod.ext hw (hi.done hw)

lemma prefix_valid (o : Test) (x : A) (j : ℕ)
    (hj : ∀ i < j, (result (controller f width q) o x i).1 ≠ none) :
    Invariant (width x) o (q (check (width x) o) x) (state (controller f width q) o x j) ∧
    (state (controller f width q) o x j).2.length = j := by
  induction j with
  | zero => exact ⟨Invariant.empty _ _ _,rfl⟩
  | succ j ih =>
    obtain ⟨hi,hl⟩ := ih (fun i h => hj i (by omega))
    obtain ⟨w,hw⟩ := Option.ne_none_iff_exists'.mp (hj j (by omega))
    obtain ⟨he,hn,hp⟩ := request hv hi hw
    have hs : state (controller f width q) o x (j+1) =
        record (state (controller f width q) o x j,w,o w) := by
      rw [state,Function.iterate_succ_apply',advance]
      unfold result state at hw
      rw [hw]
      rfl
    rw [hs]
    exact ⟨hi.add hn he hp,congrArg Nat.succ hl⟩

theorem termination (o : Test) (x : A) :
    ∃ k ≤ (q (check (width x) o) x).length,
      (∀ j ≤ k, Invariant (width x) o (q (check (width x) o) x)
        (state (controller f width q) o x j)) ∧
      (∀ j < k, ∃ w, (result (controller f width q) o x j).1 = some w ∧
        w.length = width x) ∧
      result (controller f width q) o x k = (none,f (check (width x) o) x) := by
  let c := controller f width q
  have hd : ∃ j, (result c o x j).1 = none := by
    by_contra! h
    obtain ⟨hi,hl⟩ := prefix_valid hv (width := width) o x
      ((q (check (width x) o) x).length + 1) (fun j _ => h j)
    exact Nat.not_succ_le_self _ (hl ▸ hi.length_le)
  let k := Nat.find hd
  have hk (j : ℕ) (hj : j < k) : (result c o x j).1 ≠ none := Nat.find_min hd hj
  have hp (j : ℕ) (hj : j ≤ k) :=
    prefix_valid hv (width := width) o x j (fun i hi => hk i (hi.trans_le hj))
  obtain ⟨hi,hl⟩ := hp k le_rfl
  refine ⟨k, hl ▸ hi.length_le, fun j hj => (hp j hj).1, ?_, complete hv hi (Nat.find_spec hd)⟩
  intro j hj
  obtain ⟨w,hw⟩ := Option.ne_none_iff_exists'.mp (hk j hj)
  exact ⟨w,hw,(request hv (hp j hj.le).1 hw).1⟩

end Replay

/-- Compile a compositional proof to a deterministic multitape next-query
controller. The polynomial bounds both number of calls and transcript bit
length, uniformly even for an uncomputable oracle. -/
theorem Relative.machine (hf : Relative f ea eb) (hw : ComputableInPolyTime width ea encUnary) :
    Machine (fun o x => f (check (width x) o) x) ea eb width := by
  obtain ⟨q,ht,hv,_,hq⟩ := hf
  obtain ⟨p,hp,hp'⟩ := majorant hq
  obtain ⟨w,hw',hw''⟩ := majorant hw.polyBounded
  have ha := hp.mul (((Time.Poly.const 2).mul hw').add (.const 1))
  refine ⟨controller f width q,_,
    hp.add ((((Time.Poly.const 2).mul ha).add (.const 1)).add ha),
    controller_time hw ht,record_time,?_⟩
  intro o x
  obtain ⟨k,hk,hi,hc,he⟩ := Replay.termination hv (width := width) o x
  have hs : (q (check (width x) o) x).length ≤ p (ea x).length :=
    (length_le_length_encList encBits _).trans (hp' (check (width x) o,x))
  refine ⟨k,(hk.trans hs).trans (Nat.le_add_right _ _),?_,hc,he⟩
  intro j hj
  have hb := (hi j hj).encoded
  have hu := Nat.mul_le_mul hs
    (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (hw'' x)) 1)
  exact (hb.trans (Nat.add_le_add
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ hu) _) hu)).trans (Nat.le_add_left _ _)

end ThinTrees.ExecOracle

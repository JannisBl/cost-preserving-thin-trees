module

public import ThinTrees.ExecOracleCompile

@[expose] public section

/-! # One total polynomial for the adaptive execution

Each visit pays the actual clock of the multitape controller on the
current transcript and input. A request pays in addition for the whole
mask, one answer bit, and the clock of the machine that appends the
answer. The last visit produces the output without another query.
Both machines use their respective clocks as workspace bounds too. -/

namespace ThinTrees.ExecOracle
open Turing.MultiTapeTM ComputableInPolyTime

variable {A B : Type} {ea : A ↪ Word} {eb : B ↪ Word} {f : Test → A → B} {width : A → ℕ}

def charge (ea : A ↪ Word) (c : Controller A B) (ask reply : ℕ → ℕ) (o : Test)
    (x : A) (j : ℕ) :=
  let t := state c o x j
  ask (encProd encHistory ea (t,x)).length +
    (result c o x j).1.elim 0 fun w =>
      w.length + 1 + reply (encAnswer (t,w,o w)).length

def totalCost (ea : A ↪ Word) (c : Controller A B) (ask reply : ℕ → ℕ) (o : Test)
    (x : A) (k : ℕ) :=
  ∑ j ∈ Finset.range (k+1), charge ea c ask reply o x j

def Costed (f : Test → A → B) (ea : A ↪ Word) (eb : B ↪ Word) (width : A → ℕ) : Prop :=
  ∃ (c : Controller A B) (ask reply p : ℕ → ℕ),
    Time.Poly ask ∧ Time.Poly reply ∧ Time.Poly p ∧
    ComputableInTimeAndSpace c (encProd encHistory ea) (encRequest eb)
      (fun r => ask (encProd encHistory ea r).length)
      (fun r => ask (encProd encHistory ea r).length) ∧
    ComputableInTimeAndSpace record encAnswer encHistory
      (fun r => reply (encAnswer r).length) (fun r => reply (encAnswer r).length) ∧
    ∀ o x, ∃ k ≤ p (ea x).length,
      (∀ j ≤ k, (encHistory (state c o x j)).length ≤ p (ea x).length) ∧
      (∀ j < k, ∃ w, (result c o x j).1 = some w ∧ w.length = width x) ∧
      result c o x k = (none,f o x) ∧ totalCost ea c ask reply o x k ≤ p (ea x).length

private theorem clock {f : A → B} (h : Runtime.RunsInPolyTime ea eb f) :
    ∃ p, Time.Poly p ∧ ComputableInTimeAndSpace f ea eb
      (fun x => p (ea x).length) (fun x => p (ea x).length) := by
  obtain ⟨c,d,h⟩ := h
  exact ⟨_,(Time.Poly.const c).mul ((Time.Poly.id.add (.const 2)).pow d),h⟩

private theorem charge_bound {c : Controller A B} {ask reply : ℕ → ℕ} {x : A} {o : Test}
    {j p w : ℕ} (ha : Time.Poly ask) (hr : Time.Poly reply)
    (hp : (encHistory (state c o x j)).length ≤ p)
    (hw : ∀ v, (result c o x j).1 = some v → v.length ≤ w) :
    charge ea c ask reply o x j ≤
      ask (2*p+1+(ea x).length) + (w+1+reply (2*p+1+(2*w+1+1))) := by
  rw [encHistory,length_encProd] at hp
  simp only [charge,length_encProd]
  refine Nat.add_le_add (ha.mono (by omega)) ?_
  cases he : (result c o x j).1 with
  | none => exact Nat.zero_le _
  | some v =>
    have hh := hw v he
    simp only [Option.elim_some,encBool_apply,
      List.length_singleton,encBits_apply]
    exact Nat.add_le_add (by omega) (hr.mono (by omega))

theorem Machine.total (h : Machine f ea eb width) (hw : ComputableInPolyTime width ea encUnary) :
    Costed f ea eb width := by
  obtain ⟨c,p,hp,hc,hu,h⟩ := h
  obtain ⟨ask,ha,hca⟩ := clock hc
  obtain ⟨reply,hr,hcr⟩ := clock hu
  obtain ⟨w,hw',hw''⟩ := majorant hw.polyBounded
  let cost (n : ℕ) := ask (2*p n+1+n) + (w n+1+reply (2*p n+1+(2*w n+1+1)))
  have hb := ((Time.Poly.const 2).mul hp).add (.const 1)
  have hv := (((Time.Poly.const 2).mul hw').add (.const 1)).add (.const 1)
  have hcost : Time.Poly cost :=
    (ha.comp (hb.add .id)).add ((hw'.add (.const 1)).add (hr.comp (hb.add hv)))
  refine ⟨c,ask,reply,_,ha,hr,hp.add ((hp.add (.const 1)).mul hcost),hca,hcr,?_⟩
  intro o x
  obtain ⟨k,hk,hs,hq,he⟩ := h o x
  refine ⟨k,hk.trans (Nat.le_add_right _ _),fun j hj => (hs j hj).trans (Nat.le_add_right _ _),
    hq,he,?_⟩
  let n := (ea x).length
  have hi (j : ℕ) (hj : j ∈ Finset.range (k+1)) : charge ea c ask reply o x j ≤ cost n := by
    have hj' : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    refine charge_bound ha hr (hs j hj') ?_
    intro v hv
    rcases hj'.eq_or_lt with rfl | hlt
    · rw [he] at hv
      contradiction
    obtain ⟨v',hv',hvk⟩ := hq j hlt
    obtain rfl := Option.some.inj (hv.symm.trans hv')
    exact hvk.le.trans (hw'' x)
  refine (Finset.sum_le_sum hi).trans ?_
  rw [Finset.sum_const,Finset.card_range,smul_eq_mul]
  exact (Nat.mul_le_mul_right _ (Nat.succ_le_succ hk)).trans (Nat.le_add_left _ _)

theorem Relative.total (hf : Relative f ea eb) (hw : ComputableInPolyTime width ea encUnary) :
    Costed (fun o x => f (check (width x) o) x) ea eb width :=
  (hf.machine hw).total hw

end ThinTrees.ExecOracle

module

public import OAI.Analysis.MatrixSigning.Model
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Pi
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration

@[expose] public section

/-! # Simulating the binary stack machine used by matrix signing

The control state and the optional top bit of each stack form a finite
instruction tag. Dispatch on this tag leaves only fixed push, pop and
identity operations on words. After i steps no stack can contain more
than the input length plus i bits. This size bound allows the multitape
machine to simulate a polynomial clock on every binary input.
-/

namespace ThinTrees.KSStack
open OAI.CurrentKS
open Turing.MultiTapeTM ComputableInPolyTime

noncomputable section
variable {k q : ℕ}

private def encState (q : ℕ) : Option (Fin q) ↪ List Bool :=
  ((Fintype.equivFin (Option (Fin q))).toEmbedding.trans
    ⟨Fin.val, Fin.val_injective⟩).trans encUnary

private def encConfig (k q : ℕ) : Config k q ↪ List Bool where
  toFun c := encProd (encState q) (encPi encBits) (c.state, c.stacks)
  inj' := by
    rintro ⟨a,b⟩ ⟨a',b'⟩ h
    have e := (encProd (encState q) (encPi encBits)).injective h
    cases e
    rfl

private theorem fields_time :
    ComputableInPolyTime (fun c : Config k q => (c.state,c.stacks))
      (encConfig k q) (encProd (encState q) (encPi encBits)) :=
  of_eq fun _ => rfl

private theorem stack_time (i : Fin k) :
    ComputableInPolyTime (fun c : Config k q => c.stacks i) (encConfig k q) encBits :=
  (pi_apply encBits i).comp fields_time.snd'

private theorem init_time (M : Machine) :
    ComputableInPolyTime M.init encBits (encConfig M.stackCount M.states) := by
  have hs : ComputableInPolyTime (fun x => (M.init x).stacks) encBits (encPi encBits) := by
    apply ComputableInPolyTime.pi
    intro i
    by_cases h : i = M.inputStack
    · simpa only [Machine.init,ite_eq_left h] using (id' (encIn := encBits))
    · simpa only [Machine.init,ite_eq_right h] using (const (encIn := encBits) (encOut := encBits) [])
  exact ((const (encOut := encState M.states) (some M.initial)).prod hs).of_enc_eq fun _ => rfl

private abbrev Tag (k q : ℕ) := Option (Fin q) × (Fin k → Option Bool)
private def tag (c : Config k q) : Tag k q := (c.state,fun i => (c.stacks i).head?)

private theorem tag_time : ComputableInPolyTime (@tag k q) (encConfig k q)
    (encProd (encState q) (encPi (encOption encBool))) :=
  fields_time.fst'.prod (ComputableInPolyTime.pi fun i =>
    (ComputableInPolyTime.head? encBool).comp (stack_time i))

private def dispatch (M : Machine) (t : Tag M.stackCount M.states) :
    Instruction M.stackCount M.states :=
  match t.1 with
  | none => Instruction.halt M.stackCount M.states
  | some s => M.table.getD
      (3 ^ M.stackCount * s.val + headsCode M.stackCount (fun i => (t.2 i).toList))
      (Instruction.halt M.stackCount M.states)

private def execute (p : Instruction k q) (c : Config k q) : Config k q :=
  ⟨p.next, fun i => (p.actions i).apply (c.stacks i)⟩

private lemma heads_eq (v : Fin k → List Bool) :
    headsCode k (fun i => (v i).head?.toList) = headsCode k v := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [headsCode,headsCode,ih (fun i => v i.succ)]
    cases v 0 with
    | nil => rfl
    | cons b _ => cases b <;> rfl

private lemma step_eq (M : Machine) (c : Config M.stackCount M.states) :
    M.step c = execute (dispatch M (tag c)) c := by
  cases c with
  | mk s xs =>
    cases s with
    | none => rfl
    | some s => simp only [Machine.step,execute,dispatch,tag,heads_eq]

private theorem execute_time (p : Instruction k q) :
    ComputableInPolyTime (execute p) (encConfig k q) (encConfig k q) := by
  have hs : ComputableInPolyTime (fun c => (execute p c).stacks) (encConfig k q)
      (encPi encBits) := by
    apply ComputableInPolyTime.pi
    intro i
    change ComputableInPolyTime (fun c : Config k q => (p.actions i).apply (c.stacks i))
      (encConfig k q) encBits
    cases p.actions i with
    | stay => exact stack_time i
    | pop => exact bitsTail.comp (stack_time i)
    | push b => exact bitsCons (const b) (stack_time i)
  exact ((const (encOut := encState q) p.next).prod hs).of_enc_eq fun _ => rfl

private theorem step_time (M : Machine) :
    ComputableInPolyTime M.step (encConfig M.stackCount M.states)
      (encConfig M.stackCount M.states) := by
  rw [show M.step = fun c => execute (dispatch M (tag c)) c from funext (step_eq M)]
  exact tag_time.finite_cases (branch := fun t => execute (dispatch M t))
    (fun t => execute_time _)

private lemma stack_size (M : Machine) (x : List Bool) (j : Fin M.stackCount) (i : ℕ) :
    ((M.run x i).stacks j).length ≤ x.length + i := by
  induction i with
  | zero =>
    simp only [Machine.run,Function.iterate_zero_apply,Machine.init]
    split <;> simp
  | succ i ih =>
    change ((M.step^[i+1] (M.init x)).stacks j).length ≤ _
    rw [Function.iterate_succ_apply',step_eq]
    change (((dispatch M (tag (M.run x i))).actions j).apply ((M.run x i).stacks j)).length ≤ _
    cases (dispatch M (tag (M.run x i))).actions j <;>
      simp only [StackAction.apply,List.length_tail,List.length_cons] <;> omega

private lemma config_size (M : Machine) (x : List Bool) (n : ℕ) (i : ℕ) (hi : i ≤ n) :
    (encConfig M.stackCount M.states (M.run x i)).length ≤
      2 * Fintype.card (Option (Fin M.states)) + 1 + M.stackCount * (2 * (x.length+n) + 1) := by
  change (encProd (encState M.states) (encPi encBits)
    ((M.run x i).state, (M.run x i).stacks)).length ≤ _
  rw [length_encProd]
  apply Nat.add_le_add
  · apply Nat.add_le_add_right
    apply Nat.mul_le_mul_left
    change (encUnary ((Fintype.equivFin (Option (Fin M.states))) (M.run x i).state).val).length ≤ _
    rw [encUnary_apply,List.length_replicate]
    exact (Fin.isLt _).le
  · have h := length_encPi_le encBits (M.run x i).stacks (bound := x.length + n)
      (fun j => (stack_size M x j i).trans (Nat.add_le_add_left hi _))
    rwa [Fintype.card_fin] at h

/-- On words of length n, simulate exactly C(n+1)^degree ticks and return
the contents of the output stack. Halting early leaves the stack unchanged. -/
theorem run_time (M : Machine) (C degree : ℕ) :
    ComputableInPolyTime
      (fun x : List Bool => (M.run x (C * (x.length + 1)^degree)).stacks M.outputStack)
      encBits encBits := by
  have hf := unary_mul' (const C) ((unary_pow degree).comp (unary_succ.comp length_bits))
  have hb : PolyBounded (fun x : List Bool => (encBits x).length)
      (fun x => 2 * Fintype.card (Option (Fin M.states)) + 1 +
        M.stackCount * (2 * (x.length + C * (x.length+1)^degree) + 1)) :=
    (PolyBounded.const _).add ((PolyBounded.const _).mul
      (((PolyBounded.const 2).mul (PolyBounded.self.add hf.polyBounded)).add (.const 1)))
  exact (stack_time M.outputStack).comp
    (ComputableInPolyTime.iterate hf (init_time M) (step_time M) hb
      (fun x i hi => config_size M x _ i hi))

end
end ThinTrees.KSStack

module

public import ThinTrees.RuntimeRAMDefs
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

@[expose] public section

/-! # Multitape complexity of the rational RAM instruction set

A write scans a finite register bank. An indirect operation computes
the address first. Both reads and writes use the same unary addresses,
including inside the dispatcher. The program is fixed for all LPs.
-/

namespace ThinTrees.DenseLP.Machine.BitRAM
open OAI.Optimization.LinearProgramming.RAM
open Turing.MultiTapeTM ComputableInPolyTime

variable {α β : Type} {encIn : α ↪ List Bool} {encB : β ↪ List Bool}

theorem read_time [Zero β] {l : α → List β} {j : α → ℕ}
    (hl : ComputableInPolyTime l encIn (encList encB))
    (hj : ComputableInPolyTime j encIn encUnary) :
    ComputableInPolyTime (fun x => read (l x) (j x)) encIn encB := by
  simpa only [read,List.getD_eq_getElem?_getD,Function.comp_def] using
    (listGetD 0).comp (hl.prod hj)

private theorem update_time [Zero β] {l : α → List β} {j : α → ℕ} {v : α → β}
    (hl : ComputableInPolyTime l encIn (encList encB))
    (hj : ComputableInPolyTime j encIn encUnary)
    (hv : ComputableInPolyTime v encIn encB) :
    ComputableInPolyTime (fun x => write (l x) (j x) (v x)) encIn (encList encB) := by
  have hx := fst encIn encUnary
  have hi := snd encIn encUnary
  unfold write
  apply mapWithInput (unary_range' hl.length_list')
  simpa only [beq_iff_eq,Function.comp_def] using
    (unary_beq hi (hj.comp hx)).ite (hv.comp hx) (read_time (hl.comp hx) hi)

private theorem pad_time [Zero β] {n : α → ℕ} {l : α → List β}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hl : ComputableInPolyTime l encIn (encList encB)) :
    ComputableInPolyTime (fun x => (List.range (n x)).map (read (l x))) encIn (encList encB) :=
  mapWithInput (unary_range' hn) (read_time (hl.comp (fst encIn encUnary)) (snd encIn encUnary))

theorem initial_time {n m d : α → ℕ} {xs : α → List ℚ}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hm : ComputableInPolyTime m encIn encUnary)
    (hd : ComputableInPolyTime d encIn encUnary)
    (hx : ComputableInPolyTime xs encIn (encList encRat)) :
    ComputableInPolyTime (fun x => initial (n x) (m x) (d x) (xs x)) encIn enc :=
  (const 0).prod ((const false).prod
    ((pad_time hn hx).prod (pad_time hn (cons' hm (cons' hd (const []))))))

private theorem pc : ComputableInPolyTime (fun v : Snapshot => v.1) enc encUnary :=
  fst _ _

private theorem rest : ComputableInPolyTime (fun v : Snapshot => v.2) enc
    (encProd encBool (encProd (encList encRat) (encList encUnary))) :=
  snd _ _

private theorem qread {j : Snapshot → ℕ} (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun v : Snapshot => read v.2.2.1 (j v)) enc encRat :=
  read_time rest.snd'.fst' hj

private theorem nread {j : Snapshot → ℕ} (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun v : Snapshot => read v.2.2.2 (j v)) enc encUnary :=
  read_time rest.snd'.snd' hj

private theorem qwrite {j : Snapshot → ℕ} {x : Snapshot → ℚ}
    (hj : ComputableInPolyTime j enc encUnary) (hx : ComputableInPolyTime x enc encRat) :
    ComputableInPolyTime (fun v => putQ v (j v) (x v)) enc enc :=
  (unary_succ.comp pc).prod (rest.fst'.prod
    ((update_time rest.snd'.fst' hj hx).prod rest.snd'.snd'))

private theorem nwrite {j x : Snapshot → ℕ}
    (hj : ComputableInPolyTime j enc encUnary) (hx : ComputableInPolyTime x enc encUnary) :
    ComputableInPolyTime (fun v => putN v (j v) (x v)) enc enc :=
  (unary_succ.comp pc).prod (rest.fst'.prod
    (rest.snd'.fst'.prod (update_time rest.snd'.snd' hj hx)))

theorem exec_time (i : Instr) : ComputableInPolyTime (exec i) enc enc := by
  have q (a : ℕ) := qread (const a)
  have n (a : ℕ) := nread (const a)
  cases i with
  | const d x => exact qwrite (const d) (const x)
  | copy d a => exact qwrite (const d) (q a)
  | add d a b => exact qwrite (const d) (rat_add' (q a) (q b))
  | sub d a b => exact qwrite (const d) (rat_sub' (q a) (q b))
  | mul d a b => exact qwrite (const d) (rat_mul' (q a) (q b))
  | div d a b =>
    exact ite_decide (rat_eq' (q b) (const 0)) id'
      (qwrite (const d) (rat_div' (q a) (q b)))
  | load d a => exact qwrite (const d) (qread (n a))
  | store a d => exact qwrite (n a) (q d)
  | addrConst d x => exact nwrite (const d) (const x)
  | addrCopy d a => exact nwrite (const d) (n a)
  | incr d a => exact nwrite (const d) (unary_succ.comp (n a))
  | decr d a => exact nwrite (const d) (unary_sub' (n a) (const 1))
  | addrLoad d a => exact nwrite (const d) (nread (n a))
  | addrStore a d => exact nwrite (n a) (n d)
  | branchLT a b y z =>
      exact (ite_decide (rat_lt' (q a) (q b)) (const y) (const z)).prod rest
  | branchAddrLT a b y z =>
      exact (ite_decide (unary_lt' (n a) (n b)) (const y) (const z)).prod rest
  | jump t => exact (const t).prod rest
  | halt _ => exact pc.prod ((const true).prod rest.snd')

private theorem dispatch_cons (i : Instr) (code : Program) (k : ℕ) (v : Snapshot) :
    dispatch (i :: code) k v =
      if k == 0 then exec i v else dispatch code (k - 1) v := by
  cases k <;> simp [dispatch]

private theorem dispatch_time (code : Program) {k : Snapshot → ℕ}
    (hk : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime (fun v => dispatch code (k v) v) enc enc := by
  induction code generalizing k with
  | nil => simpa only [dispatch,List.getElem?_nil,Option.map_none,Option.getD_none] using
      (id' (encIn := enc))
  | cons i code ih =>
    simp only [dispatch_cons]
    exact (unary_beq hk (const 0)).ite (exec_time i) (ih (unary_sub' hk (const 1)))

theorem tick_time (code : Program) : ComputableInPolyTime (tick code) enc enc :=
  rest.fst'.ite id' (dispatch_time code pc)

end ThinTrees.DenseLP.Machine.BitRAM

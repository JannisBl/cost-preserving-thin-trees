module

public import ThinTrees.ExecSitesUnions
public import ThinTrees.ExecSitesTrim
public import ThinTrees.ExecSitesExtract

@[expose] public section

/-! # Constructing the pruned bundle for signing

For each quotient the penalty test defines admissible records.
Pack the common number of disjoint trees on just these records and
enumerate the surviving labels in increasing order. -/

namespace ThinTrees.Runtime.ExecSites
open Turing.MultiTapeTM ComputableInPolyTime
open Marginal PackingAlgorithm Finset Refined
open LayoutData (Factor encFactor)

abbrev Done := Trial × Report
abbrev encDone := encProd encTrial encReport

def project (p : Done) (i : ℕ) : Factor :=
  let x := p.1
  let l := x.2.2.1
  let c := l.getD i default
  let b := count x.2.1 l
  let s := keep l p.2.2.2 i
  let r := Transfer.solve (c.1.1,x.2.1,1,b,Repacking.keys s)
  coded (extract c.1.1 c.2.1 (unite s.length r))

def prepare (p : Done) : Signed :=
  let x := p.1
  let l := x.2.2.1
  (x.1,x.2.1,count x.2.1 l,(List.range l.length).map (project p),p.2.2.1)

def prune (p : Done) :=
  let b := count p.1.2.1 p.1.2.2.1
  if 1 ≤ b ∧ p.1.2.1 ≤ 2*b then some (prepare p) else none

theorem project_time : ComputableInPolyTime (fun z => project z.1 z.2)
    (encProd encDone encUnary) encFactor := by
  have p := fst encDone encUnary
  have i := snd encDone encUnary
  have l := p.fst'.snd'.snd'.fst'
  have t := p.fst'.snd'.fst'
  have c := listGetDWithInput l i default
  have b := count_time t l
  have s := keep_time l p.snd'.snd'.snd' i
  have g := Deletion.Orient.binary_time.comp c.fst'.fst'
  have h := Transfer.solve_time.comp (g.prod ((unary_to_binary.comp t).prod
    ((const 1).prod (b.prod (Repacking.keys_time.comp s)))))
  exact coded_time.comp (extract_time c.fst'.fst' c.snd'.fst' (unite_time (length_bits.comp s) h))

theorem prepare_time : ComputableInPolyTime prepare encDone encSigned := by
  have x := fst encTrial encReport
  have t := x.snd'.fst'
  have l := x.snd'.snd'.fst'
  have q := (snd encTrial encReport).snd'.fst'
  exact x.fst'.prod (t.prod ((count_time t l).prod
    ((listTabulate (g := project) l.length_list' project_time).prod q)))

theorem prune_time : ComputableInPolyTime prune encDone (encSilentOption encSigned) := by
  have x := fst encTrial encReport
  have t := x.snd'.fst'
  have b := count_time t x.snd'.snd'.fst'
  exact ite_decide (decide_and (unary_le' (const 1) b) (unary_le' t (unary_mul' (const 2) b)))
    ((optionSome encSigned).comp prepare_time) (const none)

noncomputable section

variable {n m t : ℕ} {G : Graph (n+1) m} {z : QVector m} {T : Pack G (real z) t}
  (A : Refined T) (v : Prices A)

def solvers (A : Refined T) : A.pool.Solvers (Repacking.queries n t) :=
  fun i => by
    have h := Rank.exact_minimizer (A.pool.ne i) ((t+1)*A.pool.ne i)
    have hd : A.pool.ne i ≤ n*t := (site_edges (A := A) i).trans_eq (mul_comm _ _)
    have hl : MoveSearch.SFM.queries (A.pool.ne i+((t+1)*A.pool.ne i).size+1) ≤
        Repacking.queries n t :=
      MoveSearch.SFM.queries_poly.mono (Nat.succ_le_succ (Nat.add_le_add hd
        (Nat.size_le_size (Nat.mul_le_mul_left _ hd))))
    exact ⟨_,⟨h.correct,fun f hs hv => (h.calls f hs hv).trans hl⟩,none⟩

def done (H : History A.pool) : Done :=
  ((point G z,t,family A v,Face.trees T),
    [],Deletion.Metric.table (exactMean H),(order A.pool).elems.map (penalty H))

variable (hn : 0 < n) (ht : 0 < t) (H : History A.pool)
  (hv : ValidHistory H (rounds A.pool)) (hb : 1 ≤ v.count hn)

include ht hv hb in
theorem transfer_eq (i : Fin A.q) :
    let S := A.pool.selected (retained H) i
    Transfer.solve (graph (A.pool.H i),t,1,v.count hn,Repacking.keys (maskOf S)) =
      List.ofFn fun j => maskOf ((A.pool.projected (retained H) (solvers A) (v.count hn) i).1 j) := by
  intro S
  have hd := (readout H hn hv).2.2.2.2
  have hp := A.pool.retained (retained H) hd (v.supports hn ht hb) i
  have hg : (A.pool.H i).trees.Nonempty := by
    obtain ⟨U,hu,_⟩ := treePacking _ _ (v.count hn) hp
    exact ⟨_,hu ⟨0,hb⟩⟩
  have hc (e) : mark S e ≤ 1 := by unfold mark; split <;> simp
  exact Transfer.solve_eq (solvers A i) hg (Repacking.keys_eq S) (v.count_le hn ht)
    hc ((criterion hg).mpr hp)

theorem project_eq (i : Fin A.q) :
    let C := pruned A hn ht H hv v (solvers A) hb
    project (done A v H) i.val = (graph (C.Q.H i),
      List.ofFn (fun e => (C.Q.label ⟨i,e⟩).val)) := by
  intro C
  have hi : (family A v).getD i.val default = cell (A.site i) (v.atSite i) := lookup _ _ _
  rw [project,done]
  simp only [hi,count_eq A v hn ht,keep_eq,mask_length,cell]
  erw [transfer_eq A v hn ht H hv hb i,unite_eq,extract_eq]
  rfl

theorem prepare_eq :
    let C := pruned A hn ht H hv v (solvers A) hb
    prepare (done A v H) = signed C.Q C.L := by
  intro C
  have hl : (family A v).length = A.q := List.length_ofFn
  change (point G z,t,count t (family A v),
    (List.range (family A v).length).map (project (done A v H)),Deletion.Metric.table (exactMean H)) = _
  rw [count_eq A v hn ht,hl,tabulate_eq]
  simp only [project_eq A v hn ht H hv hb]
  rfl

end
end ThinTrees.Runtime.ExecSites

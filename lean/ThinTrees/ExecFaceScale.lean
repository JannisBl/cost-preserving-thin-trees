module

public import ThinTrees.ExecFaceColor

@[expose] public section

/-! # From a rational panel to the colored centers at a scale -/

namespace ThinTrees.Runtime.Centers
open Turing.MultiTapeTM ComputableInPolyTime
open Deletion (encIds encPairs up_time)
open Deletion.Metric (Input encInput Key encKey Tag encTag key tag data rows distances)
open Deletion.Round (ids ids_filter)
open LeafLP (Order)
open Finset
open Form Form.Prices

abbrev Label := Key × ℕ
abbrev encLabel := encProd encKey encUnary

def isEnd (l : Label) (e : Tag) :=
  e.1 && decide (e.2.1.1 = l.1.1) && (decide (l.2 = e.2.2.1) || decide (l.2 = e.2.2.2))

def endpoints (x : Input) (k : Key) :=
  (List.range (x.1 + 1)).filter fun i => (rows x).any (isEnd (k,i))

def inner (x : Input) (k : Key) : Disk :=
  (distances x,1 / (64 * (up x.2.1 1 12 : ℚ)) * k.2)

def outer (x : Input) (k : Key) : Disk := (distances x,1000 * k.2)

def group (x : Input) (k : Key) :=
  let D := outer x k
  let N := Center.quotaQ x.2.1
  assign (D,N) (residual (D,x.1 + 1,N) (greedy (inner x k) (endpoints x k)))

theorem isEnd_time : ComputableInPolyTime (fun p => isEnd p.1 p.2)
    (encProd encLabel encTag) encBool := by
  have hl := fst encLabel encTag
  have he := snd encLabel encTag
  exact bool_and' (bool_and' he.fst' (he.snd'.fst'.fst'.decide_eq' hl.fst'.fst'))
    (bool_or' (hl.snd'.decide_eq' he.snd'.snd'.fst') (hl.snd'.decide_eq' he.snd'.snd'.snd'))

theorem endpoints_time : ComputableInPolyTime (fun p => endpoints p.1 p.2)
    (encProd encInput encKey) encIds := by
  have h := fst (encProd encInput encKey) encUnary
  have hs := Deletion.Metric.rows_time.comp h.fst'
  have ha := anyWith isEnd_time (h.snd'.prod (snd _ _)) hs
  exact filterWith ha id' (range.comp (unary_succ.comp (fst encInput encKey).fst'))

theorem quota_time : ComputableInPolyTime Center.quotaQ encUnary encUnary :=
  unary_mul' (const 640000000) (up_time 1 12)

theorem group_time : ComputableInPolyTime (fun p => group p.1 p.2)
    (encProd encInput encKey) encPairs := by
  have hx := fst encInput encKey
  have hk := (snd encInput encKey).snd'
  have hd := Deletion.Metric.distances_time.comp hx
  have ht := hx.snd'.fst'
  have hu := rat_natCast.comp (unary_to_binary.comp ((up_time 1 12).comp ht))
  have ha := hd.prod (rat_mul' (rat_div' (const 1) (rat_mul' (const 64) hu)) hk)
  have hb := hd.prod (rat_mul' (const 1000) hk)
  have hn := quota_time.comp ht
  have hp := hb.prod ((unary_succ.comp hx.fst').prod hn)
  have hr := residual_time.comp (hp.prod (greedy_time ha endpoints_time))
  have hy := assign_time (hb.prod hn) hr
  simpa only [Function.comp_def,group,inner,outer] using hy

section Spec
variable {n m t b : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}
  {P : Pool T} {R : Prices.Data P} {Q : Blocks P}
  (L : Order P.Edge) (h : Represents R Q b) (hd : Tour.Metric (Prices.d Q))

theorem isEnd_eq (e : P.Edge) (j : ℤ) (i : Vertex n) :
    isEnd (key j,i.val) (tag R b e) = Center.matchesQ R b ⟨j,i⟩ e := by
  by_cases hi : e ∈ highQ R <;> simp [isEnd,tag,hi,Center.matchesQ,key,Fin.val_inj]

theorem inner_eq (R : Prices.Data P) (j : ℤ) :
    Aligned (inner (data L R) (key j)) (Center.tight R j) := by
  intro i k
  simp only [near,inner,Deletion.Metric.distances_eq,Deletion.Metric.read,Deletion.Metric.table,
    lookup,Center.tight]
  rfl

theorem outer_eq (R : Prices.Data P) (j : ℤ) :
    Aligned (outer (data L R) (key j)) (Center.close R j) := by
  intro i k
  simp only [near,outer,Deletion.Metric.distances_eq,Deletion.Metric.read,Deletion.Metric.table,
    lookup,Center.close]
  rfl

include h hd
theorem endpoints_eq (j : ℤ) :
    endpoints (data L R) (key j) = ids (Center.points R b j) := by
  rw [endpoints,Deletion.Metric.rows_eq L h hd]
  rw [show (data L R).1 = n from rfl, ← Deletion.Round.ids_univ]
  let B := Center.points R b j
  have e : B = univ.filter (fun i => i ∈ B) := by ext; simp
  refine Eq.trans ?_ (congrArg ids e.symm)
  apply ids_filter
  intro i
  simp only [B,Center.points,List.any_map,Function.comp_def,List.any_eq_true,isEnd_eq,Center.matchesQ,L.all,
    true_and,decide_eq_true_eq,mem_filter,and_assoc,mem_univ]

theorem group_eq (ht : 0 < t) (j : ℤ) :
    group (data L R) (key j) = colored ((Center.compute R b j).2.sort (· ≤ ·))
      (Center.colors R b ht j) := by
  rw [group,endpoints_eq L h hd,greedy_ids (inner_eq L R j)]
  simp only [show (data L R).1 = n from rfl,show (data L R).2.1 = t from rfl,residual]
  rw [iterate_eq (outer_eq L R j)]
  exact assign_ids (outer_eq L R j) (Center.quotaQ_pos ht) (Center.compute R b j).2

end Spec
end ThinTrees.Runtime.Centers

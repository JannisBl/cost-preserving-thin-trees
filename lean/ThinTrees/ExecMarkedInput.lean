module

public import ThinTrees.ExecMarkedTerms

@[expose] public section

/-! # Read dyadic radii directly as binary rationals

The input includes no exponent choices or order information beyond the
mark list itself. The exponent used for sorting is derived on tape.
-/

namespace ThinTrees.Runtime.MarkedRun
open Turing.MultiTapeTM ComputableInPolyTime Centers
open Deletion.Metric (table identify identify_time key)
open Form Refined Marked.Instance RuntimeEntropy

abbrev Raw := ℚ × ℕ × ℕ × Address
abbrev encRaw := encProd encRat (encProd encUnary (encProd encUnary LeafLP.encPair))
abbrev Input := Setup × List Raw
abbrev encInput := encProd encSetup (encList encRaw)
abbrev Answer := Deletion.Visit.Out × Sum
abbrev encAnswer := encProd Deletion.Visit.encOut encSum

def translate (p : Raw) : Mark := ((identify p.1,p.2.1),p.2.2)
def prepare (u : Input) : Task := (u.1,u.2.map translate)
def run (B : DenseLP.Machine) (u : Input) : Answer :=
  (check B (prepare u),terms (prepare u))

theorem translate_time : ComputableInPolyTime translate encRaw encMark := by
  have h := id' (encIn := encRaw)
  exact ((identify_time.comp h.fst').prod h.snd'.fst').prod h.snd'.snd'

theorem prepare_time : ComputableInPolyTime prepare encInput encTask := by
  have h := id' (encIn := encInput)
  exact h.fst'.prod ((ComputableInPolyTime.map translate_time).comp h.snd')

theorem run_time (B : DenseLP.Machine) : ComputableInPolyTime (run B) encInput encAnswer :=
  ((check_time B).prod terms_time).comp prepare_time

noncomputable section
variable {n m t : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}
    {A : Refined T} {I : Type} [Fintype I] [DecidableEq I]
    (M : Marked.Instance I (Fin A.q) (Vertex n)) (o : LeafLP.Order I)
    (r : I → A.pool.Edge) (q : I → ℚ) (d : Vertex n → Vertex n → ℚ)

def raw (i : I) : Raw := (q i,(M.x i).val,(M.y i).val,addr A.pool (r i))

def input : Input := ((t,table d,sites A),o.elems.map (raw M r q))

theorem identify_power (j : ℤ) : identify (Prices.BinScan.power j) = key j := by
  have h : 0 < Prices.BinScan.power j := by unfold Prices.BinScan.power; positivity
  have he : Int.log 2 (Prices.BinScan.power j) = j := by
    simpa only [Prices.BinScan.power,Nat.cast_ofNat] using Int.log_zpow (R := ℚ) (by decide : 1 < 2) j
  rw [identify,Log.shift_eq h,Log.scale_eq h,he]
  rfl

omit [Fintype I] [DecidableEq I] in
theorem chart (hg : M.Geometry) (hc : ∀ i, M.color i = (r i).1)
    (hq : ∀ i, (q i:ℝ) = M.r i) (hd : ∀ u v, (d u v:ℝ) = M.d u v) :
    ∃ a : Chart M, prepare (input M o r q d) = task A a ∧ a.D = table d ∧
      ∀ i, (a.e i).2.2.2 = (r i).2.val := by
  have he (i) : (q i:ℝ) = Prices.rad (identify (q i)).1 ∧
      ((identify (q i)).2 : ℝ) = M.r i := by
    obtain ⟨j,hj⟩ := hg.dyadic i
    have hv : q i = Prices.BinScan.power j := by
      apply Rat.cast_injective (α := ℝ)
      rw [Prices.BinScan.power_eq,hq,hj]
      rfl
    rw [hv,identify_power,Prices.BinScan.power_eq,hj]
    exact ⟨rfl,Prices.BinScan.power_eq j⟩
  let a : Chart M := {
    order := o
    e := translate ∘ raw M r q
    D := table d
    x := fun _ => rfl
    y := fun _ => rfl
    site := fun i => congrArg Fin.val (hc i).symm
    price := fun i => (he i).2
    bin := fun i => (hq i).symm.trans (he i).1
    dist := fun i j => by simp only [Deletion.Metric.read,table,lookup]; exact hd i j
    geom := hg }
  refine ⟨a,?_,rfl,fun _ => rfl⟩
  simp only [prepare,input,List.map_map]
  rfl

end
end ThinTrees.Runtime.MarkedRun

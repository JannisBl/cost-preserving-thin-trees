module

public import ThinTrees.ExecFaceMatrix

@[expose] public section

/-! # Convert a matching into local edge demands and run both tests -/

namespace ThinTrees.Runtime.Centers
open Turing.MultiTapeTM ComputableInPolyTime
open Deletion.Metric (Table encTable table)
open Deletion.Orient (Quotient encQuotient)
open Deletion.Visit (Bags encBags Batch encBatch Sound visit batch)
open Form Refined Marked.Instance Finset

abbrev Sites := List (Quotient × Bags)
abbrev encSites := encList (encProd encQuotient encBags)
abbrev Setup := ℕ × Table × Sites
abbrev encSetup := encProd encUnary (encProd encTable encSites)

def convert (p : Setup) (r : Requests) : Batch :=
  (p.2.1,(List.range p.2.2.length).map fun i =>
    let z := p.2.2.getD i default
    ((z.1,p.1,(r.getD i []).map (fun a => (a.1.2.2.2,a.2.2.2.2))),z.2))

theorem convert_time : ComputableInPolyTime (fun x => convert x.1 x.2)
    (encProd encSetup encRequests) encBatch := by
  have h := fst encSetup encRequests
  have x := fst (encProd encSetup encRequests) encUnary
  have i := snd (encProd encSetup encRequests) encUnary
  have z := listGetDWithInput x.fst'.snd'.snd' i default
  have r := listGetDWithInput x.snd' i []
  have a := fst encMark encMark
  have b := snd encMark encMark
  have hr := (ComputableInPolyTime.map (a.snd'.snd'.snd'.prod b.snd'.snd'.snd')).comp r
  exact h.snd'.fst'.prod (listTabulate h.snd'.snd'.length_list'
    ((z.fst'.prod (x.fst'.fst'.prod hr)).prod z.snd'))

noncomputable section
variable {n m t : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}
  {A : Refined T} {R : Refined.Panel A.pool}
  (C : Form.Class A.pool (totalTest (asBlocks R)) (Form.eps T) (Prices.w (asBlocks R)))

def sites (A : Refined T) : Sites :=
  List.ofFn fun i => (graph (A.site i).H,Deletion.Visit.bags (A.site i))

def Passed (X : QMat n) : Prop :=
  let Y := totalTest (asBlocks R)
  let w := Prices.w (asBlocks R)
  Candidate A.pool (liftMatrix X) ∧ C.cost ≤ markedFactor * (Hstar A.pool w +
    (Form.length T (Form.dist Y (Form.eps T)) + (Y * liftMatrix X).trace) / (kappa t : ℝ))

variable {I : Type} [Fintype I] [DecidableEq I]
  {M : Marked.Instance I (Fin A.q) (Vertex n)} (L : Selection M)
  (hload : M.A = T.load) (hk : M.κ = (kappa t : ℝ))

include hload hk in
theorem all_pairs (D : ∀ i, Site.Demand (A.site i) (L.S i).card)
    (hd : ∀ i, A.Uses M i (L.S i) (L.g i) (D i))
    (h : Gate t) (hp : ∀ i, 0 < (L.S i).card → (D i).Certificate G t) : L.Passes := by
  refine ⟨fun i => (A.site i).crossings,fun i s => (A.site i).branchCost s t,
    by rw [hload]; exact A.links_sum,
    by rw [hload]; exact fun s => A.branch_sum s h.large,?_,?_⟩
  · intro i s
    have hb : 0 ≤ (A.site i).branchCost s t := by unfold Site.branchCost; split <;> positivity
    exact add_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) hb)
  · intro i hi
    exact (hd i).inequality hk (hp i (card_pos.mpr hi))

include hload hk in
theorem visit_spec (B : DenseLP.Machine)
    (hm : A.pool.Marks M) (hg : M.Geometry) (hl : M.D = Form.length T M.d) (D : ∀ i, Site.Demand (A.site i) (L.S i).card)
    (hd : ∀ i, A.Uses M i (L.S i) (L.g i) (D i))
    (d : Vertex n → Vertex n → ℚ) (he : ∀ i j, (d i j:ℝ) = M.d i j)
    (h : Gate t) :
    Sound A (Certified L) (visit B (batch A D d)) := by
  unfold visit
  rcases Deletion.Visit.balls_spec A D d with ⟨hb,hb'⟩|⟨hb,hb'⟩|⟨i,U,W,hb,hb'⟩
  · simp only [hb,List.length_nil,ite_true]
    have hp := A.runBalls_spec M hm hload hk hg h.large h.saving
    rw [← A.ballsQ_eq he,hb'] at hp
    refine (Deletion.Visit.sites_spec A D d B).imp_left (fun hh => ⟨hh.1,?_⟩)
    have hc : (0:ℝ) ≤ 100 := by norm_num
    exact estimate hg L (all_pairs L hload hk D hd h hh.2) (Groups.packingConstant_nn hc)
      (Groups.ball_packing hg hc hp (makeCopies A.pool M hload hl))
  · rw [hb]
    exact .inr (.inl ⟨rfl,hb'⟩)
  rw [hb]
  exact .inr (.inr ⟨i,U,W,rfl,hb'⟩)

theorem convert_spec (s : ∀ f, Fin (L.S f).card ≃ ↥(L.S f))
    (e : I → Mark) (r : I → A.pool.Edge)
    (hidx : ∀ i, (e i).2.2.2 = (r i).2.val)
    (hcolor : ∀ i, M.color i = (r i).1)
    (hpair : ∀ z, (univ.filter (fun i => r i = z)).card ≤ 2)
    (hend : ∀ i, (M.x i = G.src (A.pool.label (r i)) ∧ M.y i = G.dst (A.pool.label (r i))) ∨
          (M.y i = G.src (A.pool.label (r i)) ∧ M.x i = G.dst (A.pool.label (r i))))
    (d : Vertex n → Vertex n → ℚ) :
    ∃ D : ∀ i, Site.Demand (A.site i) (L.S i).card,
      (∀ i, A.Uses M i (L.S i) (L.g i) (D i)) ∧
      convert (t,table d,sites A) (matchesOn L s e) = batch A D d := by
  let J := fun i => Prices.Center.fromPair A (M := M) r hcolor hpair hend
    i (L.S i) (L.g i) (L.color i) (L.inj i) (s i)
  refine ⟨fun i => (J i).val,fun i => (J i).property,?_⟩
  have he (i : Fin A.q) : (matchesOn L s e).getD i.val [] =
      List.ofFn fun j => (e (s i j).val,e (L.g i (s i j).val)) :=
    lookup (fun f : Fin A.q => List.ofFn fun j => (e (s f j).val,e (L.g f (s f j).val)))
      [] (show Fin A.q from i)
  simp only [convert,sites,batch,List.length_ofFn,tabulate_eq,lookup,he,
    List.map_ofFn,Function.comp_def,hidx]
  rfl

end
end ThinTrees.Runtime.Centers

module

public import ThinTrees.ClassVerdict

@[expose] public section

/-! # Scan the classes produced by the rational center construction -/

noncomputable section
namespace ThinTrees.Refined
open Form Finset
open scoped Classical
variable {n m t : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}
    {A : Refined T} (R : Panel A.pool)

def panelSize :=
  univ.sup fun k => univ.sup fun i => univ.sup fun j =>
    max (Nat.clog 2 (R k i j).num.natAbs) (Nat.clog 2 (R k i j).den)

abbrev dataQ : Form.Prices.Data A.pool := fun k i j => R k i j

theorem represents : Form.Prices.Represents (dataQ R) (asBlocks R) (panelSize R) := by
  intro k i j
  have h : max (Nat.clog 2 (R k i j).num.natAbs) (Nat.clog 2 (R k i j).den) ≤ panelSize R :=
    (le_sup (f := fun j => max (Nat.clog 2 (R k i j).num.natAbs) (Nat.clog 2 (R k i j).den))
      (mem_univ j)).trans ((le_sup (f := fun i => univ.sup fun j =>
        max (Nat.clog 2 (R k i j).num.natAbs) (Nat.clog 2 (R k i j).den)) (mem_univ i)).trans
          (le_sup (f := fun k => univ.sup fun i => univ.sup fun j =>
            max (Nat.clog 2 (R k i j).num.natAbs) (Nat.clog 2 (R k i j).den)) (mem_univ k)))
  exact ⟨rfl,(Nat.le_pow_clog (by decide : 1 < 2) _).trans
    (Nat.pow_le_pow_right (by decide) ((le_max_left _ _).trans h)),
    (Nat.le_pow_clog (by decide : 1 < 2) _).trans
      (Nat.pow_le_pow_right (by decide) ((le_max_right _ _).trans h))⟩

theorem allEdges (P : Pool T) (e : P.Edge) : e ∈ (univ : Finset P.Edge).toList := by simp

variable (lp : Site.Demand.Table.Solver) (h : Gate t) (tails : ∀ i, Site.Tails (A.site i) t)
  (hn : 0 < n) (hQ : Test (asBlocks R)) (ht : Triangle (totalTest (asBlocks R)) (eps T))
open Form.Prices.Center

abbrev menuAt : Menu R :=
  classes (represents R) h.pos hn (Form.Prices.metric hQ hn h.pos ht) hQ (allEdges A.pool)

section Sources
variable (C : Class A.pool (totalTest (asBlocks R)) (eps T) (Form.Prices.w (asBlocks R)))
    (r : C.I → A.pool.Edge) (hc : ∀ i, C.M.color i = (r i).1)
    (hp : ∀ e, (univ.filter (fun i => r i = e)).card ≤ 2)
    (he : ∀ i, (C.M.x i = G.src (A.pool.label (r i)) ∧ C.M.y i = G.dst (A.pool.label (r i))) ∨
          (C.M.y i = G.src (A.pool.label (r i)) ∧ C.M.x i = G.dst (A.pool.label (r i))))

def fromSource (i : Fin A.q) :=
  let W := C.geom.selection
  fromPair A (M := C.M) r hc hp he i (W.S i) (W.g i) (W.color i)
    (W.inj i) (W.S i).equivFin.symm

def scanSource : Verdict A C.Passed := by
  apply visitClass lp h tails C (fun i => (fromSource R C r hc hp he i).val)
    (fun i => (fromSource R C r hc hp he i).property) (Form.Prices.distQ (dataQ R))
  intro i j
  rw [C.metric]
  exact (represents R).distance i j

theorem scanSource_ok (hs : Site.Demand.SmallLoss t) :
    scanSource R lp h tails C r hc hp he ≠ .stop :=
  visit_ok _ _ _ _ _ _ _ _ hs

end Sources

def checkAt (c : Fin (menuAt R h hn hQ ht).count) :
    Verdict A ((menuAt R h hn hQ ht).items c).Passed :=
  let hd := Form.Prices.metric hQ hn h.pos ht
  let hs := source_spec (represents R) h.pos hn hd hQ (allEdges A.pool) c
  scanSource R lp h tails ((menuAt R h hn hQ ht).items c)
    (source (represents R) h.pos hn hd hQ (allEdges A.pool) c) hs.1 hs.2.1 hs.2.2

def checkMenu : Verdict A (menuAt R h hn hQ ht).Passed :=
  Verdict.every (checkAt R lp h tails hn hQ ht)

theorem menu_ok (hs : Site.Demand.SmallLoss t) :
    checkMenu R lp h tails hn hQ ht ≠ .stop := by
  apply Verdict.every_ok
  intro i
  unfold checkAt
  exact scanSource_ok _ _ _ _ _ _ _ _ _ hs

end ThinTrees.Refined

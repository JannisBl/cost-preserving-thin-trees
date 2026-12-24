module

public import ThinTrees.ExecTemplateData

@[expose] public section

/-! # Direct addresses for midpoint variables -/

namespace ThinTrees.ExecTemplate
open Runtime.Halving RuntimeThreshold Marginal
open Midpoint Midpoint.Program RuntimeEntropy.ChartOrder

def width (x : Form) := count x * 2
def dim (x : Form) := width x * width x
def gridPos (x : Form) (a h : ℕ) :=
  dim x + (count x + (h + (2 + (dim x + count x))*a))
def binPos (x : Form) (j h : ℕ) :=
  RuntimeEntropy.pos (count x) (grids x) j h

def atVar (c : Bool) (i : ℕ) := variableAt (false,c,i)
def project (k : ℕ → ℕ → ℕ) (d : ℚ) (i j : ℕ) :=
  if i = j then lit d else times (atVar false (k i j) ++ atVar false (k j i)) (lit (2⁻¹))

def native (x : Form) (i j : ℕ) := j + width x * i
def sub (x : Form) (a i j : ℕ) := gridPos x a (2 + native x i j)
def ker (x : Form) (l i j : ℕ) := binPos x l (native x i j)

def N (x : Form) := project (native x) 0
def B (x : Form) (a : ℕ) := project (sub x a) 0
def K (x : Form) (l : ℕ) := project (ker x l) 1
def s (x : Form) (i : ℕ) := atVar false (dim x + i)
def u (x : Form) (c : Bool) (a : ℕ) := atVar c (gridPos x a 0)
def v (x : Form) (a : ℕ) := atVar false (gridPos x a 1)
def rv (x : Form) (c : Bool) (a i : ℕ) := atVar c (gridPos x a (2 + (dim x + i)))
def zv (x : Form) (l i : ℕ) := atVar false (binPos x l (dim x + i))

variable {m : ℕ} {O : Label m} {G D : Type} [Fintype G] [Fintype D]
    {R : Program (Vid O) ↥O G D} {x : Form} {e : Index ↥O} {g : Index G} {d : Index D}

namespace Data
variable (h : Data R x e g d)
include h

lemma vertices : width x = Fintype.card (Vid O) := by
  rw [width,h.size,Fintype.card_prod,Fintype.card_bool]

lemma native_eq (i j : Vid O) :
    native x (vertex e i).val (vertex e j).val =
      (chart e g d (Chart.Nidx i j)).val := by
  simp only [native,h.vertices,chart,block,Chart.Nidx,RuntimeEntropy.ChartOrder.left,pair]

lemma sub_eq (a : G) (i j : Vid O) :
    sub x (g a).val (vertex e i).val (vertex e j).val =
      (chart e g d (Chart.Didx a i j)).val := by
  simp only [sub,gridPos,native,dim,h.vertices,h.size,chart,block,Chart.Didx,
    RuntimeEntropy.ChartOrder.left,RuntimeEntropy.ChartOrder.right,pair,
    Fintype.card_sum,Fintype.card_prod,Fintype.card_bool]

lemma ker_eq (l : D) (i j : Vid O) :
    ker x (d l).val (vertex e i).val (vertex e j).val =
      (chart e g d (Chart.Kidx l i j)).val := by
  simp only [ker,binPos,native,width,h.size,h.ng,RuntimeEntropy.pos,chart,block,Chart.Kidx,
    RuntimeEntropy.ChartOrder.left,RuntimeEntropy.ChartOrder.right,pair,
    Fintype.card_sum,Fintype.card_prod,Fintype.card_bool]

lemma N_eq (i j : Vid O) :
    N x (vertex e i).val (vertex e j).val = proj (chart e g d).symm Chart.Nidx 0 i j := by
  simp only [N,project,h.native_eq,Fin.val_inj,(vertex e).injective.eq_iff,
    proj,wire,atVar,Equiv.symm_symm]

lemma B_eq (a : G) (i j : Vid O) :
    B x (g a).val (vertex e i).val (vertex e j).val = proj (chart e g d).symm (Chart.Didx a) 0 i j := by
  simp only [B,project,h.sub_eq,Fin.val_inj,(vertex e).injective.eq_iff,
    proj,wire,atVar,Equiv.symm_symm]

lemma K_eq (l : D) (i j : Vid O) :
    K x (d l).val (vertex e i).val (vertex e j).val = proj (chart e g d).symm (Chart.Kidx l) 1 i j := by
  simp only [K,project,h.ker_eq,Fin.val_inj,(vertex e).injective.eq_iff,
    proj,wire,atVar,Equiv.symm_symm]

lemma s_eq (i : ↥O) : s x (e i).val = wire (chart e g d).symm false (.inr (.inl i)) := by
  simp only [s,dim,h.vertices,wire,atVar,chart,Equiv.symm_symm,
    RuntimeEntropy.ChartOrder.left,RuntimeEntropy.ChartOrder.right,Fintype.card_prod]

lemma u_eq (c : Bool) (a : G) : u x c (g a).val =
    wire (chart e g d).symm c (.inr (.inr (.inl (a,.inl false)))) := by
  simp only [u,gridPos,dim,h.vertices,h.size,wire,atVar,chart,Equiv.symm_symm,
    RuntimeEntropy.ChartOrder.left,RuntimeEntropy.ChartOrder.right,pair,
    Fintype.card_sum,Fintype.card_prod,Fintype.card_bool]
  rfl

lemma v_eq (a : G) : v x (g a).val = wire (chart e g d).symm false (.inr (.inr (.inl (a,.inl true)))) := by
  simp only [v,gridPos,dim,h.vertices,h.size,wire,atVar,chart,Equiv.symm_symm,
    RuntimeEntropy.ChartOrder.left,RuntimeEntropy.ChartOrder.right,pair,
    Fintype.card_sum,Fintype.card_prod,Fintype.card_bool]
  rfl

lemma rv_eq (c : Bool) (a : G) (i : ↥O) : rv x c (g a).val (e i).val =
    wire (chart e g d).symm c (.inr (.inr (.inl (a,.inr (.inr i))))) := by
  simp only [rv,gridPos,dim,h.vertices,h.size,wire,atVar,chart,Equiv.symm_symm,
    RuntimeEntropy.ChartOrder.left,RuntimeEntropy.ChartOrder.right,pair,
    Fintype.card_sum,Fintype.card_prod,Fintype.card_bool]

lemma zv_eq (l : D) (i : ↥O) : zv x (d l).val (e i).val =
    wire (chart e g d).symm false (.inr (.inr (.inr (l,.inr i)))) := by
  simp only [zv,binPos,dim,width,h.size,h.ng,RuntimeEntropy.pos,wire,atVar,chart,Equiv.symm_symm,
    RuntimeEntropy.ChartOrder.right,pair,
    Fintype.card_sum,Fintype.card_prod,Fintype.card_bool]

end Data
end ThinTrees.ExecTemplate

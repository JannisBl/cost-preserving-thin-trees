module

public import ThinTrees.PrizePrepared

@[expose] public section

/-! # Affine coordinates for the weak threshold problem

Keep both orders of each pair of matrix indices. Decoding averages
the two entries and restores the prescribed diagonal. It also restores
the rows determined by fixed signs. Every decoded point is on the slice
and these substitutions preserve the coordinatewise perturbation bound.
-/

noncomputable section
namespace ThinTrees.Midpoint.Program.Chart
open Matrix

abbrev K (E G D : Type) := PrizeAlgorithm.Variable E G D

variable {E G D : Type}

def pack (X : Point (E × Bool) E G D) : K E G D → ℝ
  | .inl (i,j) => X.N i j
  | .inr (.inl e) => X.s e
  | .inr (.inr (.inl (a,.inl false))) => X.u a
  | .inr (.inr (.inl (a,.inl true))) => X.c a
  | .inr (.inr (.inl (a,.inr (.inl (i,j))))) => X.D a i j
  | .inr (.inr (.inl (a,.inr (.inr e)))) => X.r a e
  | .inr (.inr (.inr (d,.inl (i,j)))) => X.K d i j
  | .inr (.inr (.inr (d,.inr e))) => X.z d e

theorem coordinate (X : Point (E × Bool) E G D) (i : K E G D) : Coordinate X (pack X i) := by
  rcases i with ⟨i,j⟩ | e | ⟨a,(_|⟨i,j⟩|e)⟩ | ⟨d,(⟨i,j⟩|e)⟩
  · exact .inl ⟨i,j,rfl⟩
  · exact .inr (.inl ⟨e,rfl⟩)
  · rename_i k
    cases k
    · exact .inr (.inr (.inl ⟨a,rfl⟩))
    exact .inr (.inr (.inr (.inl ⟨a,rfl⟩)))
  · exact .inr (.inr (.inr (.inr (.inl ⟨a,i,j,rfl⟩))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨a,e,rfl⟩)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨d,i,j,rfl⟩))))))
  exact .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨d,e,rfl⟩))))))

theorem norm [Fintype E] [Fintype G] [Fintype D] {P : Program (E × Bool) E G D}
    {Z : Point (E × Bool) E G D} (h : P.Bounded Z) :
    pack Z ⬝ᵥ pack Z ≤ (10*P.A*(1+(Fintype.card (K E G D):ℝ)))^2 := by
  let e := (Fintype.equivFin (K E G D)).symm
  have he := h _ (fun i => pack Z (e i)) (fun i => coordinate Z _)
  rw [e.sum_comp (fun i => pack Z i ^ 2)] at he
  simpa only [dotProduct,sq] using he

section Project
variable {V L R : Type} [DecidableEq V] [Field R]

def project (idx : V → V → L) (d : R) (w : L → R) : Matrix V V R :=
  of fun i j => if i = j then d else (w (idx i j) + w (idx j i)) / 2

@[simp] lemma project_diag (idx : V → V → L) (d : R) (w : L → R) (i : V) :
    project idx d w i i = d := by simp [project]

lemma project_symm (idx : V → V → L) (d : R) (w : L → R) (i j : V) :
    project idx d w i j = project idx d w j i := by
  simp [project,eq_comm,add_comm]

lemma project_close {idx : V → V → L} {d : ℝ} {w : L → ℝ} {M : Matrix V V ℝ} {r : ℝ}
    (hs : ∀ i j, M i j = M j i) (hd : ∀ i, M i i = d)
    (h : ∀ i j, |w (idx i j) - M i j| ≤ r) (i j : V) : |project idx d w i j - M i j| ≤ r := by
  by_cases hij : i = j
  · subst j
    simpa only [project_diag,hd,sub_self,abs_zero] using (abs_nonneg _).trans (h i i)
  have h₁ := abs_le.mp (h i j)
  have h₂ := abs_le.mp (h j i)
  rw [← hs i j] at h₂
  simp only [project,of_apply,hij,ite_false,abs_le]
  constructor <;> linarith

lemma project_mix (idx : V → V → L) (d : ℝ) (w v : L → ℝ) {a b : ℝ} (hab : a+b=1) :
    project idx d (a • w + b • v) = a • project idx d w + b • project idx d v := by
  ext i j
  rw [Matrix.add_apply,Matrix.smul_apply,Matrix.smul_apply]
  simp only [project,of_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  split
  · rw [← add_mul,hab,one_mul]
  ring

end Project

variable [DecidableEq E] (P : Program (E × Bool) E G D) (σ : E → ℝ) (U : Finset E)

def Nidx (i j : E × Bool) : K E G D := .inl (i,j)
def Didx (a : G) (i j : E × Bool) : K E G D := .inr (.inr (.inl (a,.inr (.inl (i,j)))))
def Kidx (d : D) (i j : E × Bool) : K E G D := .inr (.inr (.inr (d,.inl (i,j))))

def decode (w : K E G D → ℝ) : Point (E × Bool) E G D where
  N := project Nidx 0 w
  s e := w (.inr (.inl e))
  u a := w (.inr (.inr (.inl (a,.inl false))))
  c a := w (.inr (.inr (.inl (a,.inl true))))
  D a := project (Didx a) 0 w
  r a e := if e ∈ U then w (.inr (.inr (.inl (a,.inr (.inr e)))))
    else σ e * w (.inr (.inr (.inl (a,.inl false))))
  K d := project (Kidx d) 1 w
  z d e := if e ∈ U then w (.inr (.inr (.inr (d,.inr e))))
    else σ e * (1 - P.read (project (Kidx d) 1 w) e)

theorem slice (w : K E G D → ℝ) : P.Slice σ U (decode P σ U w) where
  N_symm := project_symm _ _ _
  N_diag := project_diag _ _ _
  D_symm _ := project_symm _ _ _
  D_diag _ := project_diag _ _ _
  r_fixed a e he := by simp [decode,he]
  K_symm d := isHermitian_iff_isSymm.mpr (by ext i j; exact project_symm _ _ _ _ _)
  K_diag _ := project_diag _ _ _
  z_fixed d e he := by simp [decode,he]

theorem rational (hs : ∀ i, σ i = 1 ∨ σ i = -1) (w : K E G D → ℚ) :
    RationalBins (decode P σ U (fun i => (w i:ℝ))) := by
  have hσ (e : E) : ∃ x : ℚ, (x:ℝ) = σ e := by
    rcases hs e with h|h
    · exact ⟨1,by simp [h]⟩
    exact ⟨-1,by simp [h]⟩
  choose τ hτ using hσ
  intro d
  let M := project (Kidx d) 1 w
  have hm : (decode P σ U (fun i => (w i:ℝ))).K d = Optimization.realMatrix M := by
    ext i j
    simp [decode,M,project,Optimization.realMatrix,apply_ite (fun x : ℚ => (x:ℝ))]
  refine ⟨M,(fun e => if e ∈ U then w (.inr (.inr (.inr (d,.inr e))))
    else τ e * (1 - M (P.left e) (P.right e))),hm,?_⟩
  funext e
  by_cases he : e ∈ U
  · simp [decode,he]
  rw [(slice P σ U _).z_fixed _ _ he,hm]
  simp [he,hτ,read,Optimization.realMatrix]

theorem decode_mix (w v : K E G D → ℝ) {a b : ℝ} (hab : a+b=1) :
    decode P σ U (a • w + b • v) = mix a b (decode P σ U w) (decode P σ U v) := by
  unfold decode mix
  dsimp only
  congr 1
  · exact project_mix _ _ _ _ hab
  · exact funext fun _ => project_mix _ _ _ _ hab
  · funext g e
    split
    · rfl
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  · exact funext fun _ => project_mix _ _ _ _ hab
  funext d e
  split
  · rfl
  rw [project_mix _ _ _ _ hab,read,Matrix.add_apply,Matrix.smul_apply,Matrix.smul_apply]
  simp only [read,smul_eq_mul]
  linear_combination -σ e * hab

variable {P σ U}

theorem close {Z : Point (E × Bool) E G D} {w : K E G D → ℝ} {r : ℝ}
    (hZ : P.Slice σ U Z) (hs : ∀ i, σ i = 1 ∨ σ i = -1)
    (h : ∀ i, |w i - pack Z i| ≤ r) : Close Z (decode P σ U w) r := by
  have hσ (i : E) : |σ i| = 1 := by rcases hs i with hi|hi <;> simp [hi]
  have hu (a : G) : |(decode P σ U w).u a - Z.u a| ≤ r :=
    h (.inr (.inr (.inl (a,.inl false))))
  have hk (d : D) (i j : E × Bool) : |(decode P σ U w).K d i j - Z.K d i j| ≤ r :=
    project_close (idx := Kidx d) (w := w)
      (fun i j => (isHermitian_iff_isSymm.mp (hZ.K_symm d)).apply j i)
      (hZ.K_diag d) (fun i j => h (Kidx d i j)) i j
  refine ⟨?_,fun e => h (.inr (.inl e)),hu,fun a => h (.inr (.inr (.inl (a,.inl true)))),
    ?_,?_,hk,?_⟩
  · exact project_close (idx := Nidx) (w := w) hZ.N_symm hZ.N_diag (fun i j => h (Nidx i j))
  · exact fun a => project_close (idx := Didx a) (w := w)
      (hZ.D_symm a) (hZ.D_diag a) (fun i j => h (Didx a i j))
  · intro a e
    by_cases he : e ∈ U
    · simp only [decode,he,ite_true]
      exact h (.inr (.inr (.inl (a,.inr (.inr e)))))
    rw [(slice P σ U w).r_fixed a e he,hZ.r_fixed a e he,← mul_sub,abs_mul,hσ,one_mul]
    exact hu a
  intro d e
  by_cases he : e ∈ U
  · simp only [decode,he,ite_true]
    exact h (.inr (.inr (.inr (d,.inr e))))
  rw [(slice P σ U w).z_fixed d e he,hZ.z_fixed d e he,← mul_sub,abs_mul,hσ,one_mul,
    sub_sub_sub_cancel_left,abs_sub_comm]
  exact hk d _ _

end ThinTrees.Midpoint.Program.Chart

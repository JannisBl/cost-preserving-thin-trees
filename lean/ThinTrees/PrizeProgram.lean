module

public import ThinTrees.PrizePresentation

@[expose] public section

/-! # The relaxation, objective bound, and inner radius for the actual tables -/

namespace ThinTrees.PrizeAlgorithm.Presentation
open Midpoint Midpoint.Program Finset
variable {m : ℕ} {O : Finset (Fin m)} (ord : Active.Order O)
  {w : ↥O → ℚ} {ε : ℚ} (hw : ∀ e, 0 < (w e:ℝ)) (he : (0:ℝ) < ε) (Λ : ℕ)

def objective (ord : Active.Order O) (Λ : ℕ) (ε : ℚ) :=
  1 + 3*(Fintype.card ↥O:ℚ) + 2*((Λ:ℚ)/ε^20)*(Active.path ord).card

def radiiQ (w : ↥O → ℚ) (ε : ℚ) : Finset ℚ :=
  insert (1 / (1000 * (1 + Fintype.card (↥O × Bool) + 2 * Fintype.card ↥O : ℚ)^2))
    ((univ.image fun e => w e / 64) ∪
     (univ.image fun j : ↥(bins w ε) =>
        (min 1 (t ε j.val)/8)/(4 * Fintype.card (↥O × Bool) + 4)))

def radiusQ (w : ↥O → ℚ) (ε : ℚ) :=
  (radiiQ w ε).min' (insert_nonempty _ _)

noncomputable section

def program :
    Program (↥O × Bool) ↥O ↥(rows w ε) ↥(bins w ε) where
  left e := (e,false)
  right e := (e,true)
  path := Active.path ord
  ε := ε
  C := (Λ:ℝ)/(ε:ℝ)^20
  p e := w e
  edge a := a.val.1
  q a := q w ε a.val
  t b := t ε b.val
  eps_pos := he
  coeff_nn := by positivity
  prize_nn e := (hw e).le
  grid_pos a := by
    have hx := hw a.val.1
    rw [q_eq,scale_eq]
    unfold geometric
    positivity
  grid_min a := by
    have hA : (0:ℝ) < scale ε := by rw [scale_eq]; positivity
    have h1 : 1 ≤ 1 + (ε:ℝ)^2/(scale ε)/1000 := le_add_of_nonneg_right (by positivity)
    rw [q_eq,← scale_eq]
    unfold geometric
    rw [← mul_assoc, mul_div_cancel₀ _ hA.ne']
    exact le_mul_of_one_le_right (hw _).le (one_le_pow₀ h1)
  bin_nn b := by rw [t_eq,scale_eq]; positivity

theorem program_root (hn : ∑ e, (w e:ℝ) = 1) (hu : (ε:ℝ) ≤ 1/16) :
    (program ord hw he Λ).RootSetup ord := by
  have ha : (0:ℝ) < scale ε := by rw [scale_eq]; positivity
  refine ⟨hu,hw,hn,?_,?_,?_,?_,rfl⟩
  · intro e i hi
    change inGrid (w e) (4/(ε:ℝ)^2) ε i at hi
    rw [← scale_eq] at hi
    refine ⟨⟨(e,i),(mem_rows hw he _).mpr hi⟩,rfl,?_⟩
    exact (q_eq w ε (e,i)).trans (by rw [scale_eq]; rfl)
  · intro l hl
    obtain ⟨j,rfl⟩ := hl.2.1
    change inBins (fun e => w e) (4/(ε:ℝ)^2) ((2:ℝ)^j) at hl
    rw [← scale_eq] at hl
    exact ⟨⟨j,(mem_bins hw he _).mpr hl⟩,(t_eq ε j).trans (by rw [scale_eq]; rfl)⟩
  · intro a
    have h₁ : (w a.val.1:ℝ) ≤ 1 := by
      rw [← hn]
      exact single_le_sum (fun i _ => (hw i).le) (mem_univ _)
    have h₂ : (1:ℝ) ≤ scale ε := by
      rw [scale_eq,le_div_iff₀ (by positivity)]
      nlinarith
    exact (q_eq w ε a.val).le.trans
      (grid_max h₁ h₂ he hu ((mem_rows hw he _).mp a.property))
  · intro b
    change (0:ℝ) < t ε b.val
    rw [t_eq]
    positivity

theorem program_exact : (program ord hw he Λ).ExactRows := by
  let P := program ord hw he Λ
  have ha : P.A = scale ε := (scale_eq ε).symm
  let f : ↥(rows w ε) → ↥(gridSet P.p P.A P.ε) :=
    fun a => ⟨a.val,by
      rw [ha]
      exact (mem_rows hw he a.val).mp a.property⟩
  let g : ↥(bins w ε) → ↥(binSet P.p P.A) :=
    fun j => ⟨(2:ℝ)^j.val,by
      rw [ha]
      exact (mem_bins hw he j.val).mp j.property⟩
  have hf : Function.Bijective f := by
    refine ⟨fun _ _ h => Subtype.ext (congrArg (fun x : ↥(gridSet P.p P.A P.ε) => x.val) h),?_⟩
    rintro ⟨a,h⟩
    rw [ha] at h
    exact ⟨⟨a,(mem_rows hw he a).mpr h⟩,Subtype.ext rfl⟩
  have hg : Function.Bijective g := by
    constructor
    · intro i j h
      exact Subtype.ext ((zpow_right_strictMono₀ (by norm_num : (1:ℝ) < 2)).injective
        (congrArg Subtype.val h))
    rintro ⟨b,h⟩
    rw [ha] at h
    obtain ⟨j,hj⟩ := h.2.1
    rw [hj] at h
    exact ⟨⟨j,(mem_bins hw he j).mpr h⟩,Subtype.ext hj.symm⟩
  refine ⟨Equiv.ofBijective f hf,Equiv.ofBijective g hg,fun a => ⟨rfl,?_⟩,fun j => ?_⟩
  · exact (q_eq w ε a.val).trans (by rw [scale_eq]; rfl)
  exact (t_eq ε j.val).trans (by rw [scale_eq]; rfl)

theorem objective_eq : (objective ord Λ ε : ℝ) = (program ord hw he Λ).M := by
  unfold objective
  push_cast
  rfl

theorem radius_eq : (radiusQ w ε : ℝ) = (program ord hw he Λ).radius := by
  classical
  let P := program ord hw he Λ
  have h : (radiiQ w ε).image (fun x : ℚ => (x:ℝ)) = P.radii := by
    simp only [radiiQ,image_insert,image_union,image_image,radii,lam,Function.comp_def]
    push_cast
    rfl
  have hm : (radiusQ w ε:ℝ) ∈ P.radii := by
    rw [← h]
    exact mem_image_of_mem _ (min'_mem _ _)
  apply le_antisymm _ (min'_le _ _ hm)
  apply le_min'
  intro x hx
  change x ∈ P.radii at hx
  rw [← h] at hx
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hx
  exact Rat.cast_le.mpr (min'_le _ _ hr)

end
end ThinTrees.PrizeAlgorithm.Presentation

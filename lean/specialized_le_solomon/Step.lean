module

public import specialized_le_solomon.Payment

@[expose] public section

/-! The potential decrement between successive levels within one
residue class pays for all selected edges at the upper level. -/
noncomputable section
namespace ThinTrees.LS
open Finset
open scoped Classical
variable {X E : Type} {P : Space X}

theorem pay_cover (Y : Set X) (b : Band P E)
    (he : ∀ e ∈ b.edges, b.a e ∈ Y ∧ b.b e ∈ Y)
    {w : ℝ} (hw : w ∈ costs P Y (b.μ/4096)) :
    (∑ e ∈ b.edges, b.w e) ≤ 10000000000 * (b.χ * (b.L / b.μ) + (b.L / b.μ)^2) *
      (w - potential P Y b.L + 4097*b.L) := by
  obtain ⟨I,s,c,m,hs,hc,hn,hm,hd,hy,rfl⟩ := hw
  have hL := b.positive
  have hμ := b.pos
  have hm' : ∀ i ∈ s, b.μ ≤ m i ∧ m i ≤ 4*b.μ := by
    intro i hi
    obtain ⟨h₁,h₂⟩ := hm _ hi
    constructor <;> linarith
  have hm'' : ∀ i ∈ s, 0 ≤ m i ∧ m i ≤ 4096*b.L := by
    intro i hi
    obtain ⟨h₁,h₂⟩ := hm' _ hi
    constructor <;> linarith [b.ratio]
  let M := (∑ i ∈ s, m i) - potential P Y b.L + 4096*b.L
  have hnn : 0 ≤ M := by
    obtain ⟨w,hw,hbound⟩ := rebalance hL hs hc hn hm'' hd hy
    have h : potential P Y b.L ≤ w := csInf_le (cost_bdd P Y hL) hw
    unfold M; linarith
  have hpay : Budget P b.L M s c m := potential_budget hL hs hc hn hm'' hd hy
  obtain ⟨T,hT,hc'⟩ := at_tiles b hs hc hn hm' hd hpay hnn
  rw [show (∑ i ∈ s, m i) - potential P Y b.L + 4097*b.L = M + b.L by unfold M; ring]
  apply pay_tiles hT
  intro e h
  rw [hc']
  exact ⟨hy (he _ h).1,hy (he _ h).2⟩

theorem pay_scale (Y : Set X) (hy : Tiny P Y) (b : Band P E)
    (he : ∀ e ∈ b.edges, b.a e ∈ Y ∧ b.b e ∈ Y) :
    (∑ e ∈ b.edges, b.w e) ≤ 10000000000 * (b.χ * (b.L / b.μ) + (b.L / b.μ)^2) *
      (potential P Y (b.μ/4096) - potential P Y b.L + 4097*b.L) := by
  obtain ⟨W,hW⟩ := hy
  have hμ := b.pos
  have hL := b.positive
  have hχ := b.one
  obtain ⟨w,hw,_⟩ := exists_cost hW (show 0 < b.μ/4096 by positivity)
  let A := 10000000000 * (b.χ * (b.L / b.μ) + (b.L / b.μ)^2)
  have ha : 0 < A := by unfold A; positivity
  have hmin : (∑ e ∈ b.edges, b.w e)/A + potential P Y b.L - 4097*b.L ≤
      potential P Y (b.μ/4096) := by
    apply le_csInf ⟨w,hw⟩
    intro v hv
    have h : (∑ e ∈ b.edges, b.w e)/A ≤ v - potential P Y b.L + 4097*b.L :=
      (div_le_iff₀' ha).mpr (pay_cover Y b he hv)
    linarith only [h]
  apply (div_le_iff₀' ha).mp
  linarith only [hmin]

theorem scaleProof : ScaleProof :=
  ⟨@fun _ _ _ _ h _ hL => potential_bounds h hL, @fun _ _ _ => pay_scale⟩

end ThinTrees.LS

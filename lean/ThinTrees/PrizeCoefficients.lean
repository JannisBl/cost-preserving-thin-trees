module

public import ThinTrees.PrizeLayout
public import ThinTrees.OptTimeLog
public import ThinTrees.OptQueryBits

@[expose] public section
/-! # Rational construction work and precision of the chosen program -/

namespace ThinTrees.PrizeAlgorithm
open Midpoint Optimization Marginal Finset
open Midpoint.Program
variable {m b Λ : ℕ} {p : QVector m} {O : Label m} {ε : ℚ}
  {G D : Type} [Fintype G] [Fintype D] {P : Program (↥O × Bool) ↥O G D}
  {ord : Active.Order O}

def aw (b : ℕ) := 5+(2+2*(b+1+1))+1
def ratioWork (b : ℕ) := 2 + (2+2*(b+1+1) + aw b + 1 + 1001 + 1) + 1
def rowWork (b : ℕ) := prizeWidth b + aw b + 1 + (2+rowBound b*(ratioWork b+1)) + 1
def binWork (b : ℕ) := b+1+(5+aw b+1+(5+scaleBound b*4)+1)+1
/-- Starting from zero, double the accumulated value and add the next
binary digit. The only literals required are zero, one and two. -/
theorem binary_work {I : ℚ → Prop} {v : ℕ} (hv : v.size ≤ b) :
    Work I (7*b+1) (v:ℚ) := by
  induction b generalizing v with
  | zero =>
    have h := Nat.size_le.mp hv
    simp only [pow_zero] at h
    simpa [show v = 0 by omega] using Work.nat (I := I) 0
  | succ b ih =>
    have h := Nat.size_le.mp hv
    rw [pow_succ] at h
    have hq := ih (v := v / 2) (Nat.size_le.mpr (by omega))
    have he : (v:ℚ) = ((v / 2 : ℕ):ℚ) * 2 + ((v % 2 : ℕ):ℚ) := by
      exact_mod_cast (show v = v / 2 * 2 + v % 2 by omega)
    rw [he]
    exact ((hq.mul Work.two).add (Work.nat _)).mono (by omega)

def cWork (b : ℕ) := 7*b+1+(2+20*(b+1+1))+1
def coefficientWork (b : ℕ) :=
  (gridBound b + 1)*rowWork b + (scaleBound b + 1)*binWork b + (b+1)*prizeWidth b + cWork b

theorem coefficient_poly : Time.Poly coefficientWork := by
  have pr : Time.Poly prizeWidth :=
    ((Time.Poly.id.add (.const 1)).add ((Time.Poly.const 1).add
      (.mul .id ((Time.Poly.id.add (.const 1)).add (.const 1))))).add (.const 1)
  have row : Time.Poly rowBound :=
    ((Time.Poly.const 4000).mul (.pow .id 4)).mul ((Time.Poly.const 8).mul (.pow .id 2))
  have sc : Time.Poly scaleBound := (pr.add ((Time.Poly.const 16).mul (.pow .id 2))).add (.const 2)
  have gd : Time.Poly gridBound := Time.Poly.id.mul (row.add (.const 1))
  let u := (Time.Poly.id.add (.const 1)).add (.const 1)
  let v := (Time.Poly.const 2).add ((Time.Poly.const 2).mul u)
  have a : Time.Poly aw := ((Time.Poly.const 5).add v).add (.const 1)
  have c : Time.Poly cWork := ((((Time.Poly.const 7).mul .id).add (.const 1)).add
    ((Time.Poly.const 2).add ((Time.Poly.const 20).mul u))).add (.const 1)
  have r : Time.Poly ratioWork := ((Time.Poly.const 2).add
    ((((v.add a).add (.const 1)).add (.const 1001)).add (.const 1))).add (.const 1)
  have rw : Time.Poly rowWork := (((pr.add a).add (.const 1)).add
    ((Time.Poly.const 2).add (row.mul (r.add (.const 1))))).add (.const 1)
  have bw : Time.Poly binWork := ((Time.Poly.id.add (.const 1)).add
    ((((Time.Poly.const 5).add a).add (.const 1) |>.add
      ((Time.Poly.const 5).add (sc.mul (.const 4)))).add (.const 1))).add (.const 1)
  exact ((((gd.add (.const 1)).mul rw).add ((sc.add (.const 1)).mul bw)).add
    ((Time.Poly.id.add (.const 1)).mul pr)).add c

def Eval (p : QVector m) (ε : ℚ) (b : ℕ) (x : ℝ) :=
  ∃ r : ℚ, (r:ℝ) = x ∧ Work (source p ε) b r

structure Coefficients (P : Program (↥O × Bool) ↥O G D) (p : QVector m) (ε : ℚ) (b : ℕ) : Prop where
  count : Layout P b
  norm : ∀ e, Eval p ε (prizeWidth b) (P.p e)
  coeff : Eval p ε (cWork b) P.C
  grid : ∀ g, Eval p ε (rowWork b) (P.q g)
  bins : ∀ j, Eval p ε (binWork b) (P.t j)

theorem LevelSize.coefficients (s : LevelSize p ε Λ b) (h : P.RootSetup ord) (hex : P.ExactRows)
    (he : (ε:ℝ) = P.ε) (hc : P.C = Λ/P.ε^20)
    (hp : ∀ e : ↥O, P.p e = (p e.val:ℝ) / cost (real p) (incidence O)) :
    Coefficients P p ε b := by
  have hl := s.layout h hex he hp
  have hn (e : ↥O) : Eval p ε (prizeWidth b) (P.p e) :=
    ⟨_,by rw [hp,cost_incidence]; simp [real],s.normalized O e.val⟩
  have hε : Work (source p ε) (b+1) ε := .read (.inl rfl) s.eps
  have h₄ : Work (source p ε) 5 4 := by simpa using Work.nat (I := source p ε) 4
  have ha : Work (source p ε) (aw b) (4/ε^2) := h₄.div (hε.pow 2)
  refine ⟨hl,hn,?_,?_,?_⟩
  · exact ⟨(Λ:ℚ)/ε^20,by simp [hc,he],
      (binary_work s.guess).div (hε.pow 20)⟩
  · intro g
    obtain ⟨i,hi,heq⟩ := hl.rows g
    obtain ⟨r,hr,hw⟩ := hn (P.edge g)
    have h₁ : Work (source p ε) 1001 1000 := by simpa using Work.nat (I := source p ε) 1000
    have hf : Work (source p ε) (ratioWork b) (1+ε^2/(4/ε^2)/1000) :=
      Work.one.add (((hε.pow 2).div ha).div h₁)
    refine ⟨r/(4/ε^2)*(1+ε^2/(4/ε^2)/1000)^i,?_,((hw.div ha).mul (hf.pow i)).mono ?_⟩
    · push_cast; rw [he,hr,heq]; rfl
    · unfold rowWork; gcongr
  · intro j
    obtain ⟨k,hk,heq⟩ := hl.scales j
    exact ⟨ε/(4*(4/ε^2)*(2:ℚ)^k),by push_cast; rw [he,heq]; rfl,
      hε.div ((h₄.mul ha).mul (Work.zpow_two hk))⟩

theorem Coefficients.total (h : Coefficients P p ε b) :
    Fintype.card G * rowWork b + Fintype.card D * binWork b +
      Fintype.card ↥O * prizeWidth b + cWork b ≤ coefficientWork b := by
  have hg := h.count.grid.trans (Nat.le_succ _)
  have hd := h.count.bins.trans (Nat.le_succ _)
  have he := h.count.symbols.trans (Nat.le_succ _)
  unfold coefficientWork
  gcongr

def optWidth (b : ℕ) :=
  (1000+2*(1+2*b+1+2+b+1)+2) + (prizeWidth b+64) + (binWork b+8+(4+2*b+4+1)) +
  (1+3+b+1+(2+cWork b+(2*b)^2)+1) + (b+b+(16+b))

theorem optWidth_poly : Time.Poly optWidth := by
  unfold optWidth prizeWidth binWork aw scaleBound cWork
  repeat' first | exact Time.Poly.id | exact Time.Poly.const _ | apply Time.Poly.pow |
    apply Time.Poly.add | apply Time.Poly.mul

private theorem nb (x : ℕ) : Bits x (x:ℚ) := Bits.natural x

theorem Coefficients.parameters (h : Coefficients P p ε b)
    {M r : ℚ} (hm : (M:ℝ) = P.M) (hr : (r:ℝ) = P.radius) (he : Bits b ε) :
    Bits (optWidth b) M ∧ Bits (optWidth b) r ∧ Bits (optWidth b) (ε^2 / (16*O.card)) := by
  classical
  have hn := h.count.symbols
  have hn' : O.card ≤ b := by simpa using hn
  have hN : Fintype.card (↥O × Bool) ≤ 2*b := by
    rw [Fintype.card_prod,Fintype.card_bool,mul_comm]; gcongr
  have hnq := (nb _).mono hn
  have hNq := (nb _).mono hN
  have h₁ : Bits 1 1 := by simpa using nb 1
  have h₂ : Bits 2 2 := by simpa using nb 2
  have h₄ : Bits 4 4 := by simpa using nb 4
  refine ⟨?_,?_,?_⟩
  · obtain ⟨c,hc,hc'⟩ := h.coeff
    have heq : M = 1+3*(Fintype.card ↥O : ℚ) + 2*c*P.path.card := by
      apply Rat.cast_injective (α := ℝ)
      push_cast; rw [hm,hc]; rfl
    have hh : P.path.card ≤ (2*b)^2 := by
      apply (card_le_univ P.path).trans
      rw [Fintype.card_prod,sq]; exact Nat.mul_le_mul hN hN
    have h₃ : Bits 3 3 := by simpa using nb 3
    rw [heq]
    exact ((h₁.add (h₃.mul hnq)).add ((h₂.mul hc'.bits).mul ((nb _).mono hh))).mono
      (by unfold optWidth; omega)
  · have hh : (r:ℝ) ∈ P.radii := by rw [hr]; exact min'_mem _ _
    simp only [radii, mem_insert, mem_union, mem_image] at hh
    rcases hh with hh | ⟨e,_,hh⟩ | ⟨j,_,hh⟩
    · let x : ℚ := 1 + Fintype.card (↥O × Bool) + 2 * Fintype.card ↥O
      have hx := (h₁.add hNq).add (h₂.mul hnq)
      have hc : Bits 1000 1000 := by simpa using nb 1000
      have heq : r = 1/(1000*(x*x)) := by
        apply Rat.cast_injective (α := ℝ)
        unfold x; push_cast; rw [hh, sq]
      rw [heq]
      exact (h₁.div (hc.mul (hx.mul hx))).mono (by unfold optWidth; omega)
    · obtain ⟨v,hv,hw⟩ := h.norm e
      have heq : r = v/64 := by apply Rat.cast_injective (α := ℝ); push_cast; rw [hv,hh]
      rw [heq]
      exact (hw.bits.div (show Bits 64 64 by simpa using nb 64)).mono (by unfold optWidth; omega)
    · obtain ⟨v,hv,hw⟩ := h.bins j
      have heq : r = (min 1 v / 8) / (4 * Fintype.card (↥O × Bool) + 4) := by
        apply Rat.cast_injective (α := ℝ)
        push_cast; rw [hv,← hh]; rfl
      have hz : Bits (binWork b) (min 1 v) := by
        rcases min_choice 1 v with h'|h' <;> rw [h']
        · exact h₁.mono (by unfold binWork; omega)
        exact hw.bits
      rw [heq]
      exact ((hz.div (show Bits 8 8 by simpa using nb 8)).div ((h₄.mul hNq).add h₄)).mono
        (by unfold optWidth; omega)
  · rw [sq]
    exact ((he.mul he).div ((show Bits 16 16 by simpa using nb 16).mul ((nb _).mono hn'))).mono
      (by unfold optWidth; omega)

end ThinTrees.PrizeAlgorithm

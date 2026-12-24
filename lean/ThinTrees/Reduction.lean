module

public import ThinTrees.Ingredients
public import ThinTrees.Marginals
public import ThinTrees.Prices

@[expose] public section
/-!
# Combining the two rounding theorems

The optimization argument is over the reals. A zero coordinate of x
is fixed throughout its face, so its upper bound can be relaxed to one
to obtain strict feasibility. The resulting weak prize inequality is
already sufficient for the reduction.
-/

noncomputable section
namespace ThinTrees

variable {n m : ℕ} {G : Graph n m} {x z : EdgeVec m}

private theorem incidence_mono {I U : Finset (Fin m)} (h : I ⊆ U) (e : Fin m) :
    incidence I e ≤ incidence U e := by
  by_cases he : e ∈ I
  · simp [incidence, he, h he]
  · by_cases hu : e ∈ U <;> norm_num [incidence, he, hu]

private theorem incidence_union {T I U : Finset (Fin m)} (h : U ⊆ I ∪ T) (e : Fin m) :
    incidence U e ≤ incidence I e + incidence T e := by
  by_cases he : e ∈ U
  · rcases Finset.mem_union.mp (h he) with hi | ht
    · by_cases ht : e ∈ T <;> norm_num [incidence, he, hi, ht]
    · by_cases hi : e ∈ I <;> norm_num [incidence, he, hi, ht]
  · by_cases hi : e ∈ I <;> by_cases ht : e ∈ T <;> norm_num [incidence, he, hi, ht]

/-- Augment the prize set with edges of the face-preserving tree.
Both guarantees hold for the same completed basis. -/
theorem round_half_prize {Cf Cp : ℝ} (hf : FaceTreeAt Cf) (hp : HalfPrizeAt Cp)
    (hn : 0 < n) (hz : z ∈ G.poly) (p : EdgeVec m) (hpos : ∀ e, 0 ≤ p e) :
    ∃ U ∈ G.faceBases z, cost p z ≤ 2 * cost p (incidence U) ∧
      G.Thin (Cf + Cp) z U := by
  obtain ⟨T, hT, ht⟩ := hf hn G z hz
  obtain ⟨I, hI, hi, hthin⟩ := hp hn G z hz (G.faceBases z) ⟨T, hT⟩
    (G.face_exchange z) z (G.nonneg hz) (fun _ => le_rfl) (G.face_independent hz) p hpos
  obtain ⟨U, hU, hIU, hUT⟩ :=
    complete_inside_union _ (G.face_exchange z) I T hI hT
  refine ⟨U, hU, ?_, ?_⟩
  · have hpr : cost p (incidence I) ≤ cost p (incidence U) :=
      Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (incidence_mono hIU e) (hpos e)
    linarith
  · intro s hs
    calc
      (∑ e ∈ G.cut s, incidence U e)
          ≤ ∑ e ∈ G.cut s, (incidence I e + incidence T e) :=
            Finset.sum_le_sum fun e _ => incidence_union hUT e
      _ = (∑ e ∈ G.cut s, incidence I e) + ∑ e ∈ G.cut s, incidence T e :=
            Finset.sum_add_distrib
      _ ≤ Cp * (∑ e ∈ G.cut s, z e) + Cf * (∑ e ∈ G.cut s, z e) :=
            add_le_add (hthin s hs) (ht s hs)
      _ = (Cf + Cp) * (∑ e ∈ G.cut s, z e) := by ring

/-- At z every point of the minimal face has the same tilted cost.
A half-prize approximation there therefore recovers the full prize of x. -/
theorem face_prices (hx : x ∈ G.poly) (c : EdgeVec m) :
    ∃ z p : EdgeVec m, z ∈ G.face x ∧ (∀ e, z e ≤ 2 * x e) ∧ (∀ e, 0 ≤ p e) ∧
      2 * cost p x ≤ cost p z ∧
      ∀ y ∈ G.face z, cost c y + cost p y ≤ cost c x + cost p x := by
  classical
  let b : EdgeVec m := fun e => if x e = 0 then 1 else 2 * x e
  have hstrict (e : Fin m) : x e < b e := by
    by_cases he : x e = 0
    · simp [b, he]
    · have hxe := (G.nonneg hx e).lt_of_ne (Ne.symm he)
      simp only [b, ite_eq_right he]
      linarith
  have hF := G.face_spec x
  obtain ⟨z, p, hz, hzb, hpos, hval, hmin⟩ := price_certificate (G.face x)
    hF.convex (G.face_compact x) x b (G.mem_face hx) hstrict (costMap c)
  refine ⟨z, p, hz, ?_, hpos, ?_, ?_⟩
  · intro e
    by_cases he : x e = 0
    · rw [G.zero_on_face hx hz e he, he]
      norm_num
    · simpa only [b, ite_eq_right he] using hzb e
  · unfold cost
    rw [hval, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro e _
    by_cases he : x e = 0
    · simpa [he, b] using hpos e
    · simp only [b, ite_eq_right he]
      exact le_of_eq (by ring)
  · let l := costMap c + costMap p
    have hopt : ∀ v ∈ G.face x, l z ≤ l v := hmin
    intro y hy
    have he : l y = l z := (hy.2 _ (hF.minimizers l (l z) hopt) ⟨hz, rfl⟩).2
    exact he.le.trans (hopt x (G.mem_face hx))

theorem cost_of_rounding {Cf Cp : ℝ} (hf : FaceTreeAt Cf) (hp : HalfPrizeAt Cp)
    (hC : 0 ≤ Cf + Cp) (hn : 0 < n) (hx : x ∈ G.poly) :
    CostRounding G (2 * (Cf + Cp)) x := by
  intro c
  obtain ⟨z, p, hz, hcap, hpos, hval, htilt⟩ := face_prices hx c
  obtain ⟨U, hU, hpr, hthin⟩ := round_half_prize hf hp hn hz.1 p hpos
  refine ⟨incidence U, ⟨U, hU.1, rfl, G.face_mono hz hU.2, ?_⟩, ?_⟩
  · intro s hs
    have hcut : (∑ e ∈ G.cut s, z e) ≤ 2 * ∑ e ∈ G.cut s, x e := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun e _ => hcap e
    exact (hthin s hs).trans ((mul_le_mul_of_nonneg_left hcut hC).trans
      (le_of_eq (by ring)))
  · linarith only [htilt _ hU.2, hpr, hval]

/-- The reduction of Section 1, with both uniform rounding results explicit
as hypotheses. The same absolute constant works for both conclusions. -/
theorem costAndMarginals_of_rounding (hf : FacePreservingTree) (hp : HalfPrizeForest) :
    CostAndMarginals := by
  obtain ⟨Cf, hCf, hface⟩ := hf
  obtain ⟨Cp, hCp, hprize⟩ := hp
  refine ⟨2 * (Cf + Cp), by positivity, ?_⟩
  intro n m hn G x hx
  have hc := cost_of_rounding hface hprize (add_pos hCf hCp).le hn hx
  exact ⟨hc, (cost_iff_marginals G _ x).mp hc⟩

end ThinTrees

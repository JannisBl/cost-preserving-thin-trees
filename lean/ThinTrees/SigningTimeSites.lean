module

public import ThinTrees.SigningTimeSplit
public import ThinTrees.Refined

@[expose] public section

/-! # Initial sites computed by splitting the rational average of a pack -/

noncomputable section
namespace ThinTrees.Refined
open Marginal CostLP Finset

variable {n m t : ℕ} {G : Graph (n+1) m} {x : EdgeVec m}
  (D : IntegerCut.Solver) (T : Pack G x t)

def average : QVector m := fun e => T.usage e / (t:ℚ)

lemma average_spec (ht : 0 < t) :
    real (average T) ∈ G.face x ∧
    (∀ e, (t:ℝ) * real (average T) e = T.usage e) ∧ Marginal.bits (average T) ≤ t+1 := by
  let w := fun _ : Fin t ↦ 1 / (t:ℝ)
  let u := fun i ↦ incidence (T i).val
  have hw : ∑ i, w i = 1 := by simp [w]; field_simp
  have hz : real (average T) = ∑ i, w i • u i := by
    ext e
    rw [Finset.sum_apply]
    simp only [average,real,Rat.cast_div,Rat.cast_natCast]
    simp only [Pack.usage,Nat.cast_sum,
      Pi.smul_apply,smul_eq_mul,cast_mark,u,w,← Finset.mul_sum]
    ring
  refine ⟨hz.symm ▸ ((G.face_spec x).convex.sum_mem
    (fun i _ ↦ by unfold w; positivity) hw (fun i _ ↦ (T i).property.2)),?_,?_⟩
  · intro e
    simp only [real,average,Rat.cast_div,Rat.cast_natCast]
    field_simp
  apply Encoded.bits_le (b := t)
  intro i
  exact ⟨T.usage i,t,ht,by simpa using (T.usage_bound i).trans Nat.lt_two_pow_self.le,
    Nat.lt_two_pow_self.le,by simp [average]⟩

lemma origin (ht : 0 < t) :
    Site.Source t G (Site.Bags.singletons n) G (real (average T)) :=
  ⟨(average_spec T ht).1.1,
    fun _ _ => ⟨mem_singleton_self _,mem_singleton_self _⟩,
    fun e => ⟨_,(average_spec T ht).2.1 e⟩⟩

def initialStage (hn : 0 < n) (ht : 0 < t) :=
  Site.build (IntegerCut.routine D m) (n+1) (origin T ht) (by omega) le_rfl

/-- The numbering stored during the recursion also defines the order of
the quotient indices for subsequent demand scans. -/
def ofNumbered (ht : 0 < t)
    (H : Site.Numbered t G (Site.Bags.singletons n) G (real (average T))) : Refined T := by
  let A := H.family
  let := A.fin
  let f := H.index
  let P := A.P ∘ f
  have hr : ∑ i, (P i).rank = n :=
    (f.sum_comp fun i ↦ (A.P i).rank).trans (by simpa using A.rank)
  have hs (i) : (P i).rank ≤ n := by
    conv_rhs => rw [← hr]
    exact single_le_sum (f := fun i => (P i).rank) (fun _ _ => Nat.zero_le _) (mem_univ i)
  have hready (i) : Site.Ready G t (P i) := by
    have rate := Site.Rate.initial (t := t) (hs i)
    have hv := A.valid (f i)
    exact ⟨hv.1,hv.2.1,hv.2.2.mono rate.lower,_,rate,hv.2.2⟩
  refine ⟨H.count,P,hready,hr,?_,?_,?_⟩
  · intro g hg
    exact (f.sum_comp fun i ↦ (A.P i).balance g).trans
      ((A.balance g).trans (Site.Bags.balance_singletons n g hg))
  · intro w hw
    refine (f.sum_comp fun i ↦ (A.P i).load w).le.trans ((A.load w hw).trans ?_)
    simp only [(average_spec T ht).2.1,le_refl]
  intro U hU
  let U' := Equiv.piCongrLeft (fun i ↦ Finset (Fin (A.P i).ne)) f U
  have he (j) : U' (f j) = U j :=
    Equiv.piCongrLeft_apply_apply (fun i ↦ Finset (Fin (A.P i).ne)) f U j
  have hU' (i) : U' i ∈ (A.P i).H.trees := by
    obtain ⟨j,rfl⟩ := f.surjective i
    rw [he]
    exact hU j
  obtain ⟨V,hV,hex⟩ := A.glue U' hU'
  have hv := G.face_mono (average_spec T ht).1 hV.in_face
  refine ⟨V,⟨Decomposition.incident_tree (rank_of_packing treePacking) (by omega) hv.1,hv⟩,
    fun w hw ↦ ?_⟩
  refine (hex w hw).trans ?_
  rw [← f.sum_comp fun i ↦ (A.P i).expense (U' i) w]
  exact le_of_eq (sum_congr rfl fun i _ ↦ by rw [he]; rfl)

def initial (hn : 0 < n) (ht : 0 < t) : Refined T :=
  ofNumbered T ht (initialStage D T hn ht).value

end ThinTrees.Refined

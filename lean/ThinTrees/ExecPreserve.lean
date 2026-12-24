module

public import ThinTrees.ExecOuterData
public import ThinTrees.ExecSitesInitial

@[expose] public section

/-! # Keeping all preceding restrictions when rebuilding the quotients

Each halving step starts the decomposition at the average of its
surviving trees. Every old tight-set equality and every deleted edge
defines a face containing all those trees. The new minimal face lies
in each such face, even if the new splitting order is different. -/

namespace ThinTrees.Runtime.Preserve
open Marginal Finset Turing.MultiTapeTM ComputableInPolyTime

variable {n m t : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} (T : Pack G x t)

lemma mean :
    real (Refined.average T) = ∑ i, (1/(t:ℝ)) • incidence (T i).val := by
  ext e
  simp only [Finset.sum_apply]
  simp only [real,Refined.average,Rat.cast_div,Rat.cast_natCast]
  simp only [Pack.usage,Nat.cast_sum,
    Pi.smul_apply,smul_eq_mul,cast_mark,← Finset.mul_sum]
  ring

lemma contained (ht : 0 < t) {F : Set (EdgeVec m)} (hF : ClosedFace G.poly F)
    (h : ∀ i, incidence (T i).val ∈ F) : G.face (real (Refined.average T)) ⊆ F := by
  intro y hy
  apply hy.2 F hF
  rw [mean T]
  exact hF.convex.sum_mem (fun _ _ => by positivity)
    (by simp; field_simp) (fun i _ => h i)

/-- Each tree has a strictly positive coefficient. In particular every
new equality implicit in the average holds for every input tree. -/
lemma tree_mem (ht : 1 < t) (i : Fin t) :
    incidence (T i).val ∈ G.face (real (Refined.average T)) := by
  have ht' : (1:ℝ) < t := by exact_mod_cast ht
  have ht0 : 0 < t := by omega
  let v := fun j => incidence (T j).val
  let s := univ.erase i
  let w := ∑ j ∈ s, (1/((t:ℝ)-1)) • v j
  have hv (j) : v j ∈ G.poly := G.tree_mem_poly (T j).property.1
  have hs : (s.card:ℝ) = (t:ℝ)-1 := by
    simp only [s,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin,
      Nat.cast_sub ht0,Nat.cast_one]
  have hw : w ∈ G.poly := G.poly_convex.sum_mem
    (fun _ _ => by have := sub_pos.mpr ht'; positivity)
    (by rw [sum_const,nsmul_eq_mul,hs]; field_simp) (fun j _ => hv j)
  have eq : 1/(t:ℝ) + ((t:ℝ)-1)/t = 1 := by field_simp; ring
  refine ((G.face_spec _).ends (hv i) hw (by positivity)
    (div_pos (sub_pos.mpr ht') (by positivity)) eq ?_).1
  have h := G.mem_face (Refined.average_spec T ht0).1.1
  apply Eq.mp _ h
  congr 1
  rw [mean T,← add_sum_erase _ _ (mem_univ i)]
  unfold w
  rw [Finset.smul_sum]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [smul_smul,show ((t:ℝ)-1)/t * (1/((t:ℝ)-1)) = 1/t by field_simp]

def based (ht : 1 < t) : Pack G (real (Refined.average T)) t :=
  fun i => ⟨(T i).val,(T i).property.1,tree_mem T ht i⟩

def forget {ht : 1 < t} (V : Pack.Subpacking (based T ht)) : Pack.Subpacking T where
  r := V.r
  pack i := ⟨(V.pack i).val,(V.pack i).property.1,
    contained T (by omega) (G.face_spec x) (fun j => (T j).property.2) (V.pack i).property.2⟩
  subset := V.subset

theorem compatible {ht : 1 < t} (V : Pack.Subpacking (based T ht))
    {F : Set (EdgeVec m)} (hF : ClosedFace G.poly F)
    (h : ∀ i, incidence (T i).val ∈ F) (j : Fin V.r) :
    incidence ((forget T V).pack j).val ∈ F :=
  contained T (by omega) hF h (V.pack j).property.2

def next (f : Outer.Next) (a : Point × Face.Trees) :=
  f (ExecSites.average a,a.2)

theorem fast {f : Outer.Next} (hf : Outer.Fast f) : Outer.Fast (next f) :=
  ComputableInPolyTime.comp hf (ExecSites.average_time.prod (snd _ _))

theorem good {f : Outer.Next} {K : ℕ} {C : ℝ} (hf : Outer.Good f K C) :
    Outer.Good (next f) K C := by
  intro n m t G z _ hn ht T
  rw [next,ExecSites.average_eq]
  rcases hf (Refined.average_spec T (by omega)).1.1 hn ht (based T ht) with
    ⟨he,hk⟩|⟨V,he,hg⟩
  · exact Or.inl ⟨he,hk⟩
  exact Or.inr ⟨forget T V,he,hg⟩

end ThinTrees.Runtime.Preserve

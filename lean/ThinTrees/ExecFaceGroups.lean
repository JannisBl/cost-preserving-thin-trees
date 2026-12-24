module

public import ThinTrees.ExecFaceHalves

@[expose] public section

/-! # Maximize the squared group score in each color -/

namespace ThinTrees.Runtime.Centers
open Turing.MultiTapeTM ComputableInPolyTime
open Deletion.Metric (Table encTable)
open DenseLP.Binary (encVec)
open Form Marked.Instance

def large (D : Table) (B T : List Mark) :=
  T.filter fun i => decide (128*i.1.1.2 < measure D B i)

def score (l : List ℚ) (r : ℚ) : ℚ :=
  ((l.filter fun s => decide (s = r)).length:ℚ) * r^2

def winner (l : List ℚ) := (peaks l (score l)).headD 0

def winningList {X : Type} (l : X → List Mark) (v : X → Mark → ℚ) (x : X) :=
  (l x).filter fun i => decide (v x i = winner ((l x).map (v x)))

def sources (D : Table) (B T : List Mark) :=
  winningList (fun p : (Table × List Mark) × List Mark => large p.1.1 p.1.2 p.2)
    (fun p => measure p.1.1 p.1.2) ((D,B),T)

theorem score_time : ComputableInPolyTime (fun p => score p.1 p.2)
    (encProd encVec encRat) encRat := by
  have h := snd encVec encRat
  have hl := filterWith (rat_eq' (snd encRat encRat) (fst _ _)) h (fst _ _)
  exact rat_mul' (rat_natCast.comp (unary_to_binary.comp hl.length_list')) (rat_pow' h (const 2))

theorem winner_time : ComputableInPolyTime winner encVec encRat :=
  (headD (0:ℚ)).comp (peaks_time (v := score) id' id' score_time)

theorem large_time : ComputableInPolyTime (fun p => large p.1.1 p.1.2 p.2)
    (encProd (encProd encTable encMarks) encMarks) encMarks := by
  have h := fst (encProd encTable encMarks) encMarks
  exact filterWith (rat_lt' (rat_mul' (const 128)
    (snd (encProd encTable encMarks) encMark).fst'.fst'.snd') measure_time) h (snd _ _)

theorem winningList_time {X : Type} {e : X ↪ List Bool}
    {l : X → List Mark} {v : X → Mark → ℚ}
    (hl : ComputableInPolyTime l e encMarks)
    (hv : ComputableInPolyTime (fun p => v p.1 p.2) (encProd e encMark) encRat) :
    ComputableInPolyTime (winningList l v) e encMarks := by
  have hw := winner_time.comp (mapWith hv id' hl)
  exact filterWithInput (test := fun x i => decide (v x i = winner ((l x).map (v x))))
    hl (rat_eq' hv (hw.comp (fst _ _)))

theorem sources_time : ComputableInPolyTime (fun p => sources p.1.1 p.1.2 p.2)
    (encProd (encProd encTable encMarks) encMarks) encMarks := by
  have z := fst (encProd (encProd encTable encMarks) encMarks) encMark
  have hv := measure_time.comp (z.fst'.prod (snd (encProd (encProd encTable encMarks) encMarks) encMark))
  exact winningList_time (v := fun p : (Table × List Mark) × List Mark => measure p.1.1 p.1.2) large_time hv

noncomputable section
namespace Chart
variable {q n : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    {M : Marked.Instance I (Fin q) (Vertex n)} (a : Chart M) (f : Fin q)

def bottom := (a.B f).map a.e
def upper := (a.T f).map a.e
def r (i : I) := measure a.D (a.bottom f) (a.e i)
def high := (a.T f).filter fun i => decide (128 * M.r i < a.groups.R i)
def block (w : ℚ) := (a.high f).filter fun i => decide (a.r f i = w)
def observed := (a.high f).map (a.r f)
def S := a.block f (winner (a.observed f))

theorem large_eq : large a.D (a.bottom f) (a.upper f) = (a.high f).map a.e := by
  rw [large,upper,high,List.filter_map]
  apply congrArg (List.map a.e)
  apply List.filter_congr
  intro i hi
  simp only [Function.comp_apply,decide_eq_decide]
  rw [← a.price i,← a.measure_eq f hi]
  unfold bottom
  norm_cast

theorem high_set : (a.high f).toFinset = a.groups.big f := by
  ext
  simp [high,Groups.big,show a.groups.top f = (a.T f).toFinset from rfl]

theorem r_eq {i} (hi : i ∈ a.high f) : (a.r f i : ℝ) = a.groups.R i :=
  a.measure_eq f (List.mem_filter.mp hi).1

theorem block_set (w : ℚ) : (a.block f w).toFinset = a.groups.group f w := by
  ext i
  simp only [block,Groups.group,← a.high_set f,List.mem_toFinset,List.mem_filter,
    Finset.mem_filter,decide_eq_true_eq]
  refine and_congr_right fun hi => ?_
  rw [← a.r_eq f hi]
  norm_cast

theorem block_nodup (w : ℚ) : (a.block f w).Nodup :=
  ((List.nodup_append.mp (a.halves_nodup f)).1.filter _).filter _

theorem sources_eq : sources a.D (a.bottom f) (a.upper f) = (a.S f).map a.e := by
  simp only [sources,winningList,a.large_eq f,List.map_map,List.filter_map]
  rfl

theorem score_eq (w : ℚ) :
    (score (a.observed f) w : ℝ) = (a.groups.size f w)^2 := by
  have hl : ((a.observed f).filter fun s => decide (s = w)).length =
      (a.groups.group f w).card := by
    rw [observed,List.filter_map,List.length_map,← a.block_set f,
      List.toFinset_card_of_nodup (a.block_nodup f w)]
    rfl
  rw [score,hl,Groups.size,mul_pow,Real.sq_sqrt (by positivity)]
  push_cast
  rfl

theorem observed_mem (x : ℝ) :
    x ∈ a.groups.radii f ↔ ∃ w ∈ a.observed f, (w:ℝ) = x := by
  rw [Groups.radii,← a.high_set f]
  simp only [observed,List.mem_map,Finset.mem_image,List.mem_toFinset]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨_,⟨i,hi,rfl⟩,a.r_eq f hi⟩
  rintro ⟨_,⟨i,hi,rfl⟩,rfl⟩
  exact ⟨i,hi,(a.r_eq f hi).symm⟩

theorem S_spec :
    (a.groups.radii f = ∅ ∧ (a.S f).toFinset = ∅) ∨
      ∃ x ∈ a.groups.radii f, (a.S f).toFinset = a.groups.group f x ∧
        a.groups.size f x = a.groups.budget f := by
  by_cases h : a.observed f = []
  · have hh : a.high f = [] := List.map_eq_nil_iff.mp h
    left
    simp [Groups.radii,← a.high_set f,hh,S,block]
  let w := winner (a.observed f)
  obtain ⟨hw,hm⟩ := pick_peak _ (score (a.observed f)) 0 h
  have hr := (a.observed_mem f w).mpr ⟨w,hw,rfl⟩
  refine .inr ⟨w,hr,a.block_set f w,le_antisymm (a.groups.size_le hr) ?_⟩
  rw [Groups.budget,dite_eq_left (show (a.groups.radii f).Nonempty from ⟨w,hr⟩)]
  refine Finset.sup'_le _ _ fun x hx => ?_
  obtain ⟨r,hr',rfl⟩ := (a.observed_mem f x).mp hx
  have hv : (score (a.observed f) r : ℝ) ≤ score (a.observed f) w :=
    Rat.cast_le.mpr (hm r hr')
  rw [a.score_eq f,a.score_eq f] at hv
  apply (sq_le_sq₀ _ _).mp hv
  · exact mul_nonneg (Real.sqrt_nonneg _) (a.groups.R_info a.geom hx).1.le
  · exact mul_nonneg (Real.sqrt_nonneg _) (a.groups.R_info a.geom hr).1.le

end Chart
end
end ThinTrees.Runtime.Centers

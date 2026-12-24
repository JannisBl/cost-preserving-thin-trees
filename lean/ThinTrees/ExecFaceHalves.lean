module

public import ThinTrees.ExecFaceMedian

@[expose] public section

/-! # Split each site's marks in half and compute the radius of every top mark -/

namespace ThinTrees.Runtime.Centers
open Turing.MultiTapeTM ComputableInPolyTime
open Deletion.Metric (Table encTable read read_time)
open Form Form.Prices Marked.Instance

def ofSite (u : List Mark) (f : ℕ) :=
  u.filter fun i => decide (i.2.2.1 = f)

abbrev byBin := earlier (fun i : Mark => i.1.1.1)

def halves (u : List Mark) (f : ℕ) :=
  let l := ofSite u f
  let s := l.insertionSort byBin
  (s.take (l.length / 2), s.drop (l.length / 2))

def measure (D : Table) (B : List Mark) (i : Mark) :=
  radius (B.map fun j => read D i.1.2 j.1.2)

theorem halves_time : ComputableInPolyTime (fun p => halves p.1 p.2)
    (encProd encMarks encUnary) (encProd encMarks encMarks) := by
  have h : ComputableInPolyTime (fun p => ofSite p.1 p.2)
      (encProd encMarks encUnary) encMarks :=
    filterWith ((snd encUnary encMark).snd'.snd'.fst'.decide_eq' (fst _ _)) (snd _ _) (fst _ _)
  have w := (unary_div_const 2).comp h.length_list'
  have z := snd (encProd (encProd encMarks encUnary) encMark) encMark
  have s := insertionSortWithInput (r := fun _ => byBin) h
    (intBin_le' z.fst'.fst'.fst' (fst _ _).snd'.fst'.fst'.fst')
  exact (listTakeWithInput s w).prod (listDropWithInput s w)

theorem measure_time : ComputableInPolyTime (fun p => measure p.1.1 p.1.2 p.2)
    (encProd (encProd encTable encMarks) encMark) encRat := by
  have h := id' (encIn := encProd (encProd encTable encMarks) encMark)
  have k := fst (encProd encTable encUnary) encMark
  exact radius_time.comp (mapWith (read_time k.fst' k.snd' (snd _ _).fst'.snd')
    (h.fst'.fst'.prod h.snd'.fst'.snd') h.fst'.snd')

/-- The names and distance matrix on tape agree with the geometric instance. -/
structure Chart {q n : ℕ} {I : Type} (M : Marked.Instance I (Fin q) (Vertex n)) where
  order : LeafLP.Order I
  e : I → Mark
  D : Table
  x (i) : (e i).1.2 = (M.x i).val
  y (i) : (e i).2.1 = (M.y i).val
  site (i) : (e i).2.2.1 = (M.color i).val
  price (i) : ((e i).1.1.2 : ℝ) = M.r i
  bin (i) : M.r i = Form.Prices.rad (e i).1.1.1
  dist (u v) : (read D u.val v.val : ℝ) = M.d u v
  geom : M.Geometry

noncomputable section
namespace Chart
variable {q n : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    {M : Marked.Instance I (Fin q) (Vertex n)} (a : Chart M) (f : Fin q)

def list := a.order.elems.filter fun i => decide (M.color i = f)
def sorted := (a.list f).insertionSort (earlier fun i => (a.e i).1.1.1)
def T := (a.sorted f).take ((a.list f).length/2)
def B := (a.sorted f).drop ((a.list f).length/2)

omit [Fintype I] [DecidableEq I] in
theorem halves_eq :
    halves (a.order.elems.map a.e) f.val = ((a.T f).map a.e,(a.B f).map a.e) := by
  have h : ofSite (a.order.elems.map a.e) f.val = (a.list f).map a.e := by
    rw [ofSite,List.filter_map,list]
    apply congrArg (List.map a.e)
    apply List.filter_congr
    intro i _
    simp [a.site,Fin.val_inj]
  simp only [halves,h,List.length_map,T,B,sorted,List.map_take,List.map_drop,
    List.map_insertionSort _ byBin a.e _ (by intros; rfl)]

theorem list_set : (a.list f).toFinset = M.fiber f := by
  ext
  simp [list,fiber,a.order.all]

omit [Fintype I] [DecidableEq I] in
theorem halves_nodup : ((a.T f) ++ (a.B f)).Nodup := by
  rw [T,B,List.take_append_drop]
  exact (List.perm_insertionSort _ _).nodup_iff.mpr (a.order.nodup.filter _)

def U : Top M :=
  topBySort _ a.bin a.list (fun _ => a.order.nodup.filter _) a.list_set

theorem T_set : (a.T f).toFinset = a.U.top f := rfl
theorem B_set : (a.B f).toFinset = a.U.bot f := by
  have h := (List.nodup_append.mp (a.halves_nodup f)).2.2
  have hl : (a.T f ++ a.B f).toFinset = M.fiber f := by
    rw [T,B,List.take_append_drop,← a.list_set f]
    ext
    simp [sorted]
  rw [Top.bot,← hl,← a.T_set]
  ext i
  simp only [List.mem_toFinset,Finset.mem_sdiff,List.mem_append]
  exact ⟨fun hi => ⟨.inr hi,fun ht => h _ ht _ hi rfl⟩,fun hi => hi.1.resolve_left hi.2⟩

def groups : Groups M where
  toTop := a.U
  R i := majorityRadius (a.U.bot (M.color i)) fun j => M.d (M.x i) (M.x j)
  median f i hi := by
    have hf := (Finset.mem_filter.mp (a.U.sub f hi)).2
    have hn := (Finset.card_pos.mpr ⟨i,hi⟩).trans_le (a.U.sizes f).1
    rw [hf]
    exact majority_spec _ _ (Finset.card_pos.mp hn) (fun _ => a.geom.nonneg _ _)

theorem measure_eq {i : I} (hi : i ∈ a.T f) :
    (measure a.D ((a.B f).map a.e) (a.e i) : ℝ) = a.groups.R i := by
  have he := (Finset.mem_filter.mp (a.U.sub f (List.mem_toFinset.mpr hi))).2
  have hb := (List.nodup_append.mp (a.halves_nodup f)).2.1
  simp only [measure,List.map_map,Function.comp_def,a.x]
  rw [radius_eq _ hb _ (fun j => ?_),a.B_set]
  · simp only [a.dist,groups,he]
  have hu := a.geom.nonneg (M.x i) (M.x j)
  rw [← a.dist] at hu
  exact_mod_cast hu

end Chart
end
end ThinTrees.Runtime.Centers

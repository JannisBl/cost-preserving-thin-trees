module

public import ThinTrees.RuntimeDeletionArrangeTime
public import ThinTrees.RuntimeDeletionPaint

@[expose] public section

/-! # Clusters, omissions and surviving demand pairs -/

namespace ThinTrees.Runtime.Deletion.Round
open Site Site.Demand
open Turing.MultiTapeTM ComputableInPolyTime

def cluster (y : Data) (i : ℕ) :=
  let W := active (centers y) (radius y) (site y i)
  if W.length = 0 then 0 else first W (atIndex (arrange y)) 0 + 1

def omitted (y : Data) (i : ℕ) :=
  let c := cluster y i
  if c = 0 then false else decide (radius y < high y i (c-1))

def newly (y : Data) (i : ℕ) := !(removed y.2.1 i) && omitted y i

def retained (y : Data) :=
  (longer (distances y) (threshold y)).filter fun j =>
    let p := (terms y).getD j (0,0)
    !(newly y p.1 || newly y p.2)

def pairs (y : Data) :=
  (retained y).map fun j =>
    let p := (terms y).getD j (0,0)
    (cluster y p.1,cluster y p.2)

def colors (y : Data) := paint (pairs y) (y.1.1+1)

def shore (y : Data) (b : Bool) :=
  (survivors y).filter fun i =>
    decide (omitted y i ≠ true ∧ (colors y).getD (cluster y i) false = b)

def split (y : Data) :=
  let b := decide ((shore y true).length ≤ (shore y false).length)
  (shore y b,shore y (!b))

section Spec

variable {n m N t : ℕ} {P : Site n m}
  (M : Demand P N) (A : Tails P t) (D : Deleted P) (v : Site.Demand.Vector P)
local notation "C" => M.centers A D
local notation "Y" => data M A D v
local notation "V" => Fin (P.rank+1)
local notation "r" => radius Y
local notation "π" => Rounding.arrange v C D r t
variable (hN : 0 < N)
local notation "S" => Rounding.longer M A D v (Rounding.threshold M A D v hN)

theorem cluster_spec (i : V) :
    cluster Y i.val = tag (Rounding.cluster v C r π i) := by
  have ha := active_spec C r (site Y i.val) (Rounding.site v i) (site_spec M A D v i)
  simp only [cluster,centers_spec,ha,ids_length,arrange_spec,Rounding.cluster]
  split
  · rename_i hh
    rw [dite_eq_right (by simpa [Finset.not_nonempty_iff_eq_empty] using Finset.card_eq_zero.mp hh)]
    rfl
  rename_i hh
  have hp := Finset.card_pos.mp (Nat.pos_of_ne_zero hh)
  rw [dite_eq_left hp,first_perm _ hp]
  rfl

theorem omitted_spec (i : V) : omitted Y i.val = Rounding.omitted v C r π i := by
  rw [omitted,cluster_spec,Rounding.omitted]
  cases Rounding.cluster v C r π i with
  | none => rfl
  | some c => simp [tag,high_spec]

noncomputable def omissions := Dᶜ.filter fun i => Rounding.omitted v C r π i

theorem newly_spec (i : V) :
    newly Y i.val = true ↔ i ∈ omissions M A D v := by
  have hd : Y.2.1 = deleted D := rfl
  simp [newly,hd,omitted_spec,omissions,← Bool.not_eq_true]


theorem retained_spec : retained Y = ids (S \ M.touch A D (omissions M A D v)) := by
  rw [retained,threshold_spec M A D v hN,longer_spec,terms_spec]
  rw [show (S \ M.touch A D (omissions M A D v)) =
    (S).filter (fun i => i ∉ M.touch A D (omissions M A D v)) by ext; simp]
  refine ids_filter _ _ _ (fun j => ?_)
  simp [touch,← Bool.not_eq_true,newly_spec]

theorem pairs_spec :
    pairs Y = Pairs (S \ M.touch A D (omissions M A D v))
      (fun i => Rounding.cluster v C r π (M.term A D i true))
      (fun i => Rounding.cluster v C r π (M.term A D i false)) := by
  simp only [pairs,retained_spec M A D v hN,terms_spec,ids,List.map_map,
    Function.comp_def,lookup,cluster_spec,Pairs]

theorem colors_spec (i : Option V) :
    (colors Y).getD (tag i) false = Rounding.colors M A D v r π S i := by
  rw [colors,pairs_spec M A D v hN]
  exact paint_result _ _ _ i

theorem shore_spec (b : Bool) :
    shore Y b = ids (Rounding.shore D v r π C (Rounding.colors M A D v r π S) b) := by
  rw [shore,survivors_spec]
  unfold Rounding.shore
  rw [show Dᶜ = Finset.univ.filter (fun i => i ∉ D) by ext; simp]
  rw [← Finset.filter_filter]
  refine ids_filter _ _ _ (fun j => ?_)
  simp only [omitted_spec,cluster_spec,colors_spec M A D v hN,decide_eq_true_eq,ne_eq]

theorem split_spec : split Y =
    let z := Rounding.refineLP M A D v hN
    (ids z.1,ids z.2) := by
  simp only [split,shore_spec M A D v hN,ids_length,radius_spec M A D v hN,
    Rounding.refineLP,Rounding.splitAt]

end Spec
end ThinTrees.Runtime.Deletion.Round

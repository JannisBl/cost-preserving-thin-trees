module

public import ThinTrees.RuntimeDeletionThreshold

@[expose] public section

/-! # Exact search for a minimum-bill radius

Use all breakpoints and pairwise midpoints, retaining duplicates as
they do not affect the least minimizer. The sums in each bill iterate
once over each live edge, surviving vertex and distinct center.
-/

namespace ThinTrees.Runtime.Deletion.Round
open Site Site.Demand
open Turing.MultiTapeTM ComputableInPolyTime

abbrev Window := ℚ × ℚ × ℚ
abbrev encWindow := encProd encRat (encProd encRat encRat)

def low (y : Data) (i c : ℕ) := read y (dist c i) - read y (penalty i)/2
def high (y : Data) (i c : ℕ) := read y (dist c i) + read y (penalty i)/2

def points (y : Data) :=
  let ls := (List.range y.1.1).product (centers y)
  scale y :: 2 * scale y ::
    ls.map (fun p => low y p.1 p.2) ++ ls.map (fun p => high y p.1 p.2)

def candidates (y : Data) :=
  let l := points y
  (l ++ (l.product l).map (fun p : ℚ × ℚ => (p.1+p.2)/2)).filter fun r =>
    decide (scale y ≤ r ∧ r ≤ 2*scale y)

def survivors (y : Data) := (List.range y.1.1).filter fun i => !(removed y.2.1 i)
def edges (y : Data) :=
  (List.range y.1.2.2.1.length).filter fun e => live y.2.1 (y.1.2.2.1.getD e (0,0))

def site (y : Data) (i c : ℕ) : Window := (low y i c,low y i c,high y i c)

def edge (y : Data) (e c : ℕ) : Window :=
  let p := y.1.2.2.1.getD e (0,0)
  (min (low y p.1 c) (low y p.2 c), min (high y p.1 c) (high y p.2 c),
    max (low y p.1 c) (low y p.2 c))

def charge (C : List ℕ) (w : ℕ → Window) (r : ℚ) :=
  (C.map fun c => if (w c).2.1 ≤ r ∧ r ≤ (w c).2.2 then
    1 / ((C.filter fun j => decide ((w j).1 ≤ (w c).1)).length:ℚ) else 0).sum

def bill (y : Data) (r : ℚ) :=
  ((edges y).map fun e => charge (centers y) (edge y e) r).sum +
    (y.1.2.1:ℚ) * ((survivors y).map fun i => charge (centers y) (site y i) r).sum

def radius (y : Data) := first (candidates y) (bill y) 0

section Spec

variable {n m N t : ℕ} {P : Site n m}
  (M : Demand P N) (A : Tails P t) (D : Deleted P) (v : Site.Demand.Vector P)
local notation "C" => M.centers A D
local notation "Y" => data M A D v
local notation "V" => Fin (P.rank+1)

theorem low_spec (i c : V) : low Y i.val c.val = Rounding.low v i c := by
  rw [low,read_dist,read_penalty]; rfl

theorem high_spec (i c : V) : high Y i.val c.val = Rounding.high v i c := by
  rw [high,read_dist,read_penalty]; rfl

private theorem mem_product {α β : Type} {l : List α} {k : List β} {a : α} {b : β} :
    (a,b) ∈ l.product k ↔ a ∈ l ∧ b ∈ k := List.mem_product

private theorem prod_image {d e : ℕ} (S : Finset (Fin d)) (T : Finset (Fin e))
    (f : ℕ → ℕ → ℚ) :
    (((ids S).product (ids T)).map (fun p => f p.1 p.2)).toFinset =
      (S ×ˢ T).image fun p => f p.1.val p.2.val := by
  ext x
  simp only [List.mem_toFinset,List.mem_map,Prod.exists,mem_product,Finset.mem_image,
    Finset.mem_product,ids,mem_enum]
  constructor
  · rintro ⟨_,_,⟨⟨i,hi,rfl⟩,⟨j,hj,rfl⟩⟩,he⟩; exact ⟨i,j,⟨hi,hj⟩,he⟩
  rintro ⟨i,j,⟨hi,hj⟩,he⟩
  exact ⟨_,_,⟨⟨i,hi,rfl⟩,⟨j,hj,rfl⟩⟩,he⟩

theorem points_spec (hN : 0 < N) :
    (points Y).toFinset = Rounding.points v C (Rounding.scale M A D v hN) := by
  have hv : Y.1.1 = P.rank+1 := rfl
  simp only [points,hv,← ids_univ,centers_spec,scale_spec M A D v hN,List.cons_append,
    List.toFinset_cons,List.toFinset_append,prod_image,low_spec,high_spec,Rounding.points]

theorem candidates_spec (hN : 0 < N) :
    (candidates Y).toFinset = Rounding.candidates v C (Rounding.scale M A D v hN) := by
  ext x
  simp only [Rounding.candidates,← points_spec M A D v hN,candidates,scale_spec M A D v hN,
    List.mem_toFinset,List.mem_filter,decide_eq_true_eq,List.mem_append,List.mem_map,
    Prod.exists,mem_product,Finset.mem_filter,Finset.mem_union,Finset.mem_image,
    Finset.mem_product]

theorem survivors_spec : survivors Y = ids Dᶜ := by
  change (List.range (P.rank+1)).filter (fun i => !(removed (deleted D) i)) = _
  rw [show Dᶜ = Finset.univ.filter (fun i => i ∉ D) by ext; simp]
  exact ids_range _ _ (fun i => by simp [← Bool.not_eq_true])

theorem edges_spec : edges Y = ids (Metric.live P D) := by
  let f := fun e => ((P.H.src e).val,(P.H.dst e).val)
  change (List.range (List.ofFn f).length).filter (fun i =>
    live (deleted D) ((List.ofFn f).getD i (0,0))) = _
  rw [List.length_ofFn]
  exact ids_range _ _ (fun i => by simp [f,Metric.live])

theorem site_spec (i c : V) : site Y i.val c.val = (Rounding.low v i c,
    Rounding.low v i c,Rounding.high v i c) := by rw [site,low_spec,high_spec]

theorem edge_spec (e : Fin P.ne) (c : V) : edge Y e.val c.val =
    ((Rounding.edge v e).start c,(Rounding.edge v e).lower c,(Rounding.edge v e).upper c) := by
  have hp : Y.1.2.2.1.getD e.val (0,0) = ((P.H.src e).val,(P.H.dst e).val) := lookup _ _ _
  simp only [edge,hp,low_spec,high_spec,Rounding.edge]

theorem charge_spec {d : ℕ} (S : Finset (Fin d)) (w : ℕ → Window)
    (W : Rounding.QWindow d) (hw : ∀ c, w c.val = (W.start c,W.lower c,W.upper c)) (r : ℚ) :
    charge (ids S) w r = W.charge S r := by
  rw [charge,ids_sum,Rounding.QWindow.charge]
  apply Finset.sum_congr rfl
  intro c _
  rw [hw c,ids_filter _ _ (fun j => W.start j ≤ W.start c) (fun j => by simp [hw]),ids_length]

theorem bill_spec (r : ℚ) : bill Y r = Rounding.bill v C D t r := by
  rw [bill,edges_spec,survivors_spec,centers_spec,ids_sum,ids_sum,Rounding.bill]
  congr 1
  · exact Finset.sum_congr rfl (fun e _ => charge_spec C _ _ (edge_spec M A D v e) r)
  exact congrArg ((t:ℚ) * ·) (Finset.sum_congr rfl
    (fun i _ => charge_spec C _ (Rounding.site v i) (site_spec M A D v i) r))

theorem first_cheapest (l : List ℚ) (f : ℚ → ℚ) :
    first l f 0 = Rounding.cheapest l.toFinset f := by
  by_cases h : l.toFinset.Nonempty
  · obtain ⟨ha,hf⟩ := Rounding.cheapest_spec l.toFinset f h
    apply first_eq _ _ _ _ (List.mem_toFinset.mp ha)
    · exact fun b hb => hf b (List.mem_toFinset.mpr hb)
    intro b hb he
    have hs : Rounding.cheapest l.toFinset f ∈ l.toFinset.filter (fun r => f r = l.toFinset.inf' h f) := by
      rw [Rounding.cheapest,dite_eq_left h]; exact Finset.min'_mem _ _
    have hm : b ∈ l.toFinset.filter (fun r => f r = l.toFinset.inf' h f) :=
      Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hb,he.symm.trans (Finset.mem_filter.mp hs).2⟩
    rw [Rounding.cheapest,dite_eq_left h]; exact Finset.min'_le _ b hm
  have he : l = [] := List.toFinset_eq_empty_iff _ |>.mp (Finset.not_nonempty_iff_eq_empty.mp h)
  rw [Rounding.cheapest,dite_eq_right h,he]; rfl

theorem radius_spec (hN : 0 < N) :
    radius Y = Rounding.radius v C D (Rounding.scale M A D v hN) t := by
  rw [radius,first_cheapest,candidates_spec M A D v hN,funext (bill_spec M A D v)]; rfl

end Spec
end ThinTrees.Runtime.Deletion.Round

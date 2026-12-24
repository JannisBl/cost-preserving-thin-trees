module

public import ThinTrees.ExecFaceMetric

@[expose] public section

/-! # Assign the site allowance to its first maximum-price record

The traversal order on tape can be arbitrary. For equal prices, compare
the local record indices so the winner agrees with the scan in increasing
local index order in Refined.champion.
-/

namespace ThinTrees.Runtime.Centers
open Turing.MultiTapeTM ComputableInPolyTime
open Deletion.Metric (prices prices_time prices_eq)
open DenseLP.Binary (encVec)
open Form Refined

abbrev Offer := Address × ℚ
abbrev encOffer := encProd LeafLP.encPair encRat

def prevails (x y : Offer) : Bool :=
  if x.1.1 = y.1.1 then
    if x.2 = y.2 then decide (x.1.2 ≤ y.1.2) else decide (y.2 ≤ x.2)
  else true

def rewards (p : Panel) :=
  let v := p.2.zip (prices p.1)
  v.map fun x => if v.all (prevails x) then (up p.1.2.1 1 4 : ℚ) else 0

theorem prevails_time : ComputableInPolyTime (fun p => prevails p.1 p.2)
    (encProd encOffer encOffer) encBool := by
  have a := fst encOffer encOffer
  have b := snd encOffer encOffer
  exact ite_decide (a.fst'.fst'.decide_eq' b.fst'.fst')
    (ite_decide (rat_eq' a.snd' b.snd') (unary_le' a.fst'.snd' b.fst'.snd')
      (rat_le' b.snd' a.snd')) (const true)

theorem rewards_time : ComputableInPolyTime rewards encPanel encVec := by
  have h := id' (encIn := encPanel)
  have v := (zip LeafLP.encPair encRat).comp (h.snd'.prod (prices_time.comp h.fst'))
  have z := fst encPanel encOffer
  have c := rat_natCast.comp (unary_to_binary.comp ((Deletion.up_time 1 4).comp z.fst'.snd'.fst'))
  have test := allWith prevails_time (snd encPanel encOffer) (v.comp z)
  have hh := mapWith (test.ite c (const 0)) h v
  exact hh

noncomputable section

theorem least_max {d : ℕ} (w : Fin d → ℚ) (s : Fin d) (l : List (Fin d))
    (hl : l.Pairwise (· < ·)) (j : Fin d) (hj : j ∈ l)
    (he : w (greatest w s l) ≤ w j) : greatest w s l ≤ j := by
  induction l with
  | nil => contradiction
  | cons i l ih =>
    rw [greatest] at he ⊢
    dsimp only at he ⊢
    by_cases h : w i < w (greatest w s l)
    · rw [ite_eq_left h] at he ⊢
      rcases List.mem_cons.mp hj with rfl|hj
      · exact (not_lt_of_ge he h).elim
      exact ih (List.pairwise_cons.mp hl).2 hj he
    rw [ite_eq_right h]
    rcases List.mem_cons.mp hj with rfl|hj
    · exact le_rfl
    exact ((List.pairwise_cons.mp hl).1 _ hj).le

variable {n m t : ℕ} {G : Graph (n+1) m} {x : EdgeVec m} {T : Pack G x t}
    {P : Pool T} (U : LeafLP.Order P.Edge) (R : Refined.Panel P)

def offer (e : P.Edge) : Offer := (addr P e,ticket R e)

theorem prevails_iff (e : P.Edge) :
    ((U.elems.map (offer R)).all (prevails (offer R e)) = true) ↔
      champion R e.1 = some e := by
  obtain ⟨f,i⟩ := e
  let w := fun j : Fin (P.ne f) => ticket R ⟨f,j⟩
  have hp := Nat.zero_lt_of_lt i.isLt
  let a : Fin (P.ne f) := ⟨0,hp⟩
  let l := List.finRange (P.ne f)
  let k := greatest w a l
  have hm (j) : w j ≤ w k := (greatest_spec w a l).2.2 j (List.mem_finRange _)
  have hd (j) (hj : w k ≤ w j) : k ≤ j :=
    least_max w a l (List.pairwise_lt_finRange _) j (List.mem_finRange _) hj
  have hc : champion R f = some ⟨f,k⟩ := by rw [champion,dite_eq_left hp]
  have hu (j j' : Fin (P.ne f)) :
      prevails (offer R ⟨f,j⟩) (offer R ⟨f,j'⟩) =
        (if w j = w j' then decide (j.val ≤ j'.val) else decide (w j' ≤ w j)) := by
    by_cases hh : ticket R ⟨f,j⟩ = ticket R ⟨f,j'⟩ <;>
      simp [prevails,offer,addr,w,hh]
    rfl
  rw [List.all_eq_true,hc,Option.some.injEq]
  constructor
  · intro hh
    have hi := hh (offer R ⟨f,k⟩) (List.mem_map.mpr ⟨_,U.all _,rfl⟩)
    rw [hu] at hi
    have he : w i = w k := by
      split at hi
      · assumption
      exact le_antisymm (hm _) (of_decide_eq_true hi)
    rw [ite_eq_left he] at hi
    have hk : k = i := le_antisymm (hd i he.ge) (of_decide_eq_true hi)
    rw [hk]
  intro hij
  have hi : k = i := by simpa using hij
  subst i
  rintro z hz
  obtain ⟨⟨g,j⟩,_,rfl⟩ := List.mem_map.mp hz
  by_cases hfg : f = g
  · subst g
    rw [hu]
    split
    · rename_i he; exact decide_eq_true (hd j he.le)
    exact decide_eq_true (hm _)
  simp [prevails,offer,addr,Fin.val_inj,hfg]

abbrev tapeData (R : Refined.Panel P) : Prices.Data P := fun k i j => R k i j

theorem rewards_eq : rewards (panel U (tapeData R)) = U.elems.map (prizes R) := by
  have he : (panel U (tapeData R)).2.zip (prices (panel U (tapeData R)).1) =
      U.elems.map (offer R) := by
    rw [panel,prices_eq,List.zip_map']
    rfl
  rw [rewards,he,List.map_map]
  apply List.map_congr_left
  intro e _
  simp only [Function.comp_apply,prevails_iff,prizes,panel,Deletion.Metric.data]

end
end ThinTrees.Runtime.Centers

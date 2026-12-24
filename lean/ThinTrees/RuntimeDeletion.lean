module

public import ThinTrees.RuntimeDeletionQuery

@[expose] public section

/-! # Polynomial-time demand deletion scan

Perform the ordinary test and the tests deleting one site, in that
order. The output is empty exactly when every test passes. Otherwise
return the first failure with a basic optimum available for rounding.
-/

namespace ThinTrees.Runtime.Deletion
open Site Site.Demand
open DenseLP (Machine)
open Turing.MultiTapeTM ComputableInPolyTime

def deletions (x : Input) : List (List ℕ) :=
  [] :: (List.range x.1).map (fun i => [i])

def scan (B : Machine) (x : Input) : Output :=
  ((deletions x).flatMap (query B x)).take 1

theorem scan_time (B : Machine) : ComputableInPolyTime (scan B) encInput encOutput := by
  have h := id' (encIn := encInput)
  have h1 : ComputableInPolyTime (fun i : ℕ => [i]) encUnary encIds := cons' id' (const [])
  have hd : ComputableInPolyTime deletions encInput (encList encIds) :=
    cons' (const []) (h1.map.comp (range.comp h.fst'))
  exact listTakeWithInput (flatMapWith (query_time B) h hd) (const 1)

variable {n m N t : ℕ} {P : Site n m}
  (B : Machine) (M : Demand P N) (A : Tails P t)

theorem deletions_spec : deletions (input M A) = (order P).map deleted := by
  have h : List.range (P.rank+1) =
      (List.finRange (P.rank+1)).map Fin.val := (LeafLP.Order.fin_map _).symm
  have hx : (input M A).1 = P.rank+1 := rfl
  have h0 : deleted (∅ : Deleted P) = [] := by simp [deleted]
  have h1 (i : Fin (P.rank+1)) : deleted (P := P) {i} = [i.val] := by simp [deleted]
  simp only [deletions,hx,h,order,List.map_cons,List.map_map,Function.comp_def,h0,h1]

def First (L : List (Deleted P)) (out : Output) : Prop :=
  ∃ pre D post v, L = pre ++ D :: post ∧ (∀ E ∈ pre, M.Pass A E) ∧
    out = [(deleted D,vector v)] ∧ Violation M A D v

theorem prefix_spec (L : List (Deleted P)) :
    let out := ((L.map deleted).flatMap (query B (input M A))).take 1
    (out = [] ∧ ∀ D ∈ L, M.Pass A D) ∨ First M A L out := by
  induction L with
  | nil => left; simp
  | cons D L ih =>
    simp only [List.map_cons,List.flatMap_cons]
    rcases query_spec B M A D with ⟨hq,hp⟩|⟨v,hq,hv⟩
    · rw [hq,List.nil_append]
      rcases ih with ⟨he,hl⟩|⟨pre,E,post,v,hl,hpre,he,hv⟩
      · exact Or.inl ⟨he,List.forall_mem_cons.mpr ⟨hp,hl⟩⟩
      exact Or.inr ⟨D :: pre,E,post,v,congrArg (D :: ·) hl,
        List.forall_mem_cons.mpr ⟨hp,hpre⟩,he,hv⟩
    right
    exact ⟨[],D,L,v,rfl,by simp,by rw [hq]; rfl,hv⟩

theorem scan_spec :
    let out := scan B (input M A)
    (out = [] ∧ M.Passes A) ∨
    ∃ pre D post v, order P = pre ++ D :: post ∧ (∀ E ∈ pre, M.Pass A E) ∧
      D.card ≤ 1 ∧ out = [(deleted D,vector v)] ∧ Violation M A D v := by
  simp only [scan,deletions_spec]
  rcases prefix_spec B M A (order P) with ⟨he,hp⟩|⟨pre,D,post,v,hl,hpre,he,hv⟩
  · exact Or.inl ⟨he,fun D hd => hp D ((order_spec D).mpr hd)⟩
  exact Or.inr ⟨pre,D,post,v,hl,hpre,(order_spec D).mp (by rw [hl]; simp),he,hv⟩

theorem scan_passes : scan B (input M A) = [] ↔ M.Passes A := by
  rcases scan_spec B M A with ⟨he,hp⟩|⟨_,D,_,_,_,_,hd,he,_,_,hv⟩
  · exact iff_of_true he hp
  exact iff_of_false (by rw [he]; simp) (fun hp => hv (hp D hd))

end ThinTrees.Runtime.Deletion

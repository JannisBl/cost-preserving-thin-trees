module

public import ThinTrees.SigningTimeAttempt

@[expose] public section

/-! # Accounting for every visit to the guarded halving loop

The list records one invocation of the picker, the size of the current
packing as an incidence table, and the cost of processing a proposal.
An unsuccessful or undersized final proposal is charged as well.
-/

noncomputable section
namespace ThinTrees.FaceAlgorithm
open Marginal

variable {n m t : ℕ} {G : Graph (n+1) m} {x : EdgeVec m}
  {width queries : ℕ → ℕ}

def perStep (width queries : ℕ → ℕ) (z : ℕ) := 1 + z*z + repackBound width queries (z+z)

lemma perStep_poly (hw : Time.Poly width) (hj : Time.Poly queries) :
    Time.Poly (perStep width queries) :=
  ((Time.Poly.const 1).add (Time.Poly.id.mul Time.Poly.id)).add
    ((repackBound_poly hw hj).comp (Time.Poly.id.add Time.Poly.id))

namespace Picker
variable (P : Picker G x width) (O : Tools G x queries)

/-- The guard has exactly the two size comparisons and the positivity
test of Pack.execute. There is no comparison to the cutoff. -/
def execute : ℕ → ∀ t, 0 < t → Pack G x t → ↥(G.faceBases x) × List ℕ
  | 0,_,ht,T => (T ⟨0,ht⟩,[])
  | k+1,t,ht,T =>
    if t ≤ 1 then (T ⟨0,ht⟩,[])
    else match P t T with
    | none => (T ⟨0,ht⟩,[1+t*m])
    | some C =>
      let U := C.result O
      let cost := 1+t*m+C.calls O
      if h : 0 < U.r ∧ t ≤ 4*U.r ∧ 2*U.r ≤ t then
        let next := execute k U.r h.1 U.pack
        (next.1,cost :: next.2)
      else (T ⟨0,ht⟩,[cost])

theorem execute_eq (k : ℕ) (ht : 0 < t) (T : Pack G x t) :
    (P.execute O k t ht T).1 = Pack.execute (P.attempt O) k t ht T := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    rw [execute,Pack.execute]
    by_cases h : t ≤ 1
    · simp only [ite_eq_left h]
    simp only [ite_eq_right h,attempt]
    cases P t T with
    | none => rfl
    | some C =>
      dsimp only [Option.map]
      split
      · exact ih _ _
      rfl

theorem charges (hw : Time.Poly width) (hj : Time.Poly queries)
    (k : ℕ) (ht : 0 < t) (hm : t ≤ m) (T : Pack G x t) :
    let log := (P.execute O k t ht T).2
    log.length ≤ k ∧ log.sum ≤ k*perStep width queries (n+m) := by
  induction k generalizing t with
  | zero => simp [execute]
  | succ k ih =>
    rw [execute,Nat.succ_mul]
    have hc : 1+t*m ≤ 1+(n+m)*(n+m) := by gcongr <;> omega
    have hl : 1+t*m ≤ perStep width queries (n+m) := hc.trans (Nat.le_add_right _ _)
    by_cases h : t ≤ 1
    · simp [h]
    rw [ite_eq_right h]
    cases P t T with
    | none =>
      simp only [List.length_cons,List.length_nil,List.sum_cons,List.sum_nil]
      omega
    | some C =>
      have hb : 1+t*m+C.calls O ≤ perStep width queries (n+m) :=
        Nat.add_le_add hc ((C.charged O hw).1.trans ((repackBound_poly hw hj).mono (by omega)))
      dsimp only
      split
      · rename_i h
        obtain ⟨h1,h2⟩ := ih h.1 (by omega) (C.result O).pack
        simp only [List.length_cons,List.sum_cons]
        omega
      simp only [List.length_cons,List.length_nil,List.sum_cons,List.sum_nil]
      omega

end Picker

end ThinTrees.FaceAlgorithm

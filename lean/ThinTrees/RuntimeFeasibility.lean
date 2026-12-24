module

public import ThinTrees.RuntimeRank
public import ThinTrees.RuntimeEllipsoidSFM
public import ThinTrees.MoveSearch

@[expose] public section

/-! # Feasibility via integer submodular minimization

The same ellipsoid state machine minimizes both rank objectives. The
last value query implements the comparison made by the corresponding
plan. In particular, bit lengths for the search are computed from the
problem parameters, without additional input certificates.
-/

namespace ThinTrees.Runtime.Rank
open Turing.MultiTapeTM ComputableInPolyTime
open Marginal Finset CostLP.IntegerCut.EK MoveSearch

def minValue (m u : ℕ) (f : RuntimeSFM.Value) : ℤ :=
  f (RuntimeSFM.minimize m u.size f)

theorem minValue_time {X : Type} {enc : X ↪ List Bool} {m u : X → ℕ} {f : X → RuntimeSFM.Value}
    (hm : ComputableInPolyTime m enc encUnary) (hu : ComputableInPolyTime u enc encNat)
    (hf : ComputableInPolyTime (fun q : X × List Bool => f q.1 q.2)
      (encProd enc encBits) encIntBin) :
    ComputableInPolyTime (fun p => minValue (m p) (u p) (f p)) enc encIntBin := by
  have hs := RuntimeSFM.minimize_time (f := f) hm (binary_size.comp hu) hf
  exact hf.comp (id'.prod hs)

variable {n m b R C q : ℕ}

theorem minValue_eq (u : ℕ) {f : RuntimeSFM.Value} {g : Label m → ℤ}
    (h : ∀ T, f (maskOf T) = g T) :
    minValue m u f = g ((SFM.minimize m u.size).run g) := by
  unfold minValue
  rw [RuntimeSFM.minimize_spec (f := f) (g := g) h]
  exact h _

section Move
open TightSearch

abbrev Fit := Point × ℕ × List ℕ
abbrev encFit := encProd encPoint (encProd encNat (encList encNat))

variable (U : UniformProgram)

def feasible (x : Fit) :=
  decide (0 ≤ minValue x.2.2.length (x.2.1*x.2.2.length)
    (fun s => move U (x.1,x.2.1,x.2.2,s)))

theorem feasible_time : ComputableInPolyTime (feasible U) encFit encBool := by
  have hp := id' (encIn := encFit)
  have hm := hp.snd'.snd'.length_list'
  have h := fst encFit encBits
  have hf := (move_time U).comp
    (h.fst'.prod (h.snd'.fst'.prod (h.snd'.snd'.prod (snd encFit encBits))))
  have hv := minValue_time (X := Fit) (enc := encFit)
    (f := fun x s => move U (x.1,x.2.1,x.2.2,s))
    hm (binary_mul' hp.snd'.fst' (unary_to_binary.comp hm)) hf
  unfold feasible
  simpa only [Function.comp_def,id_eq] using intBin_le' (const 0) hv

theorem feasible_eq {G : Graph n m} {z : QVector m} (hn : 0 < n) (hz : real z ∈ G.poly)
    (k : ℕ) (v : Fin m → ℕ) :
    feasible U (point G z,k,List.ofFn v) =
      (MoveSearch.feasible (SFM.minimize m (k*m).size) k v).run
        (((oracle m).build n G z).1.test univ) := by
  have h := (move_oracle U).2 G z hn hz k v
  have hh := minValue_eq (k*m) (f := fun s => move U (point G z,k,List.ofFn v,s)) h
  simp only [feasible,List.length_ofFn,hh,MoveSearch.feasible,nonnegative,
    Plan.run_translate,Plan.run_bind,Plan.run,value]
  rfl

theorem exact_minimizer (m c : ℕ) :
    Minimizes (SFM.minimize m c.size) (SFM.queries (m+c.size+1)) c := by
  have h := SFM.minimizes m c.size
  have lift {g : Subsets m → ℤ} (h : ∀ X, |g X| ≤ (c:ℤ)) :
      ∀ X, |g X| ≤ ((2^c.size : ℕ):ℤ) :=
    fun X => (h X).trans (Int.ofNat_le.mpr (Nat.lt_size_self c).le)
  exact ⟨fun g hg hc => h.correct g hg (lift hc),fun g hg hc => h.calls g hg (lift hc)⟩

theorem move_feasibility :
    RunsInPolyTime encFit encBool (feasible U) ∧
    ∀ {n m} (G : Graph n m) (z : QVector m), 0 < n → real z ∈ G.poly →
      ∀ (k : ℕ) (v : Fin m → ℕ), (∀ i, v i ≤ k) →
        (feasible U (point G z,k,List.ofFn v) = true ↔ fits (G.faceBases (real z)) k v) := by
  refine ⟨runs_iff.mpr (feasible_time U),?_⟩
  intro n m G z hn hz k v hv
  have h := G.mem_face hz
  rw [G.face_hull] at h
  obtain ⟨_,T,hT,_⟩ := convexHull_nonempty_iff.mp ⟨_,h⟩
  have hi := (CostLP.built (oracle m) hn hz le_rfl).formulation.independence hn hz
  rw [feasible_eq U hn hz]
  exact (feasible_spec hi ⟨T,hT⟩ (G.face_exchange _) (exact_minimizer m _) hv).1

end Move

section Packing
open PackingAlgorithm

abbrev Packing := GraphData × ℕ × ℕ × List (List Bool) × List ℕ
abbrev encPacking := encProd encGraphData (encProd encNat (encProd encNat
  (encProd (encList encBits) (encList encNat))))

def packFeasible (x : Packing) :=
  let u := 2*(x.2.1+x.2.2.1)*x.2.2.2.2.length
  let v := minValue x.2.2.2.2.length u (fun s => packValue (x.1,x.2.2.2.1,x.2.2.2.2,s))
  decide (((x.2.2.2.1.length*(x.1.1-1) : ℕ) : ℤ) ≤ v)

theorem packFeasible_time : ComputableInPolyTime packFeasible encPacking encBool := by
  have hp := id' (encIn := encPacking)
  have hm := hp.snd'.snd'.snd'.snd'.length_list'
  have hb := hp.snd'.snd'.snd'.fst'.length_list'
  have hn := binary_sub' hp.fst'.fst' (const 1)
  have hu := binary_mul' (binary_mul' (const 2)
    (binary_add' hp.snd'.fst' hp.snd'.snd'.fst')) (unary_to_binary.comp hm)
  have h := fst encPacking encBits
  have hf := packValue_time.comp (h.fst'.prod
    (h.snd'.snd'.snd'.fst'.prod (h.snd'.snd'.snd'.snd'.prod (snd encPacking encBits))))
  have hv := minValue_time (X := Packing) (enc := encPacking)
    (f := fun x s => packValue (x.1,x.2.2.2.1,x.2.2.2.2,s)) hm hu hf
  unfold packFeasible
  simpa only [Function.comp_def,id_eq] using
    intBin_le' (intBin_natCast.comp (binary_mul' (unary_to_binary.comp hb) hn)) hv

def instanceOf (H : Graph (n+1) m) (R C : ℕ) (V : Family m b) (c : Fin m → ℕ) : Packing :=
  (graph H,R,C,List.ofFn (fun i => maskOf (V i)),List.ofFn c)

theorem packFeasible_eq {H : Graph (n+1) m} (hg : H.trees.Nonempty)
    (V : Family m b) (c : Fin m → ℕ) :
    packFeasible (instanceOf H R C V c) =
      decide (((b*n : ℕ) : ℤ) ≤ PackingAlgorithm.objective H V c
        ((SFM.minimize m (2*(R+C)*m).size).run (PackingAlgorithm.objective H V c))) := by
  have h := packing_oracle.2 H hg V c
  have hh := minValue_eq (2*(R+C)*m)
    (f := fun s => packValue (graph H,List.ofFn (fun i => maskOf (V i)),List.ofFn c,s)) h
  simp only [packFeasible,instanceOf,List.length_ofFn,hh]
  rfl

theorem packing_feasibility :
    RunsInPolyTime encPacking encBool packFeasible ∧
    ∀ {n m b R C} (H : Graph (n+1) m), H.trees.Nonempty →
      ∀ (V : Family m b) (c : Fin m → ℕ), b ≤ R → (∀ i, c i ≤ C) →
        (packFeasible (instanceOf H R C V c) = true ↔ UnionRank.Good H.trees V c n) := by
  refine ⟨runs_iff.mpr packFeasible_time,?_⟩
  intro n m b R C H hg V c hb hc
  rw [packFeasible_eq hg,decide_eq_true_eq]
  have hh := (exact_minimizer m (2*(R+C)*m)).correct (PackingAlgorithm.objective H V c)
    (objective_submodular hg) (fun S => (objective_range hb hc S).trans (by
      exact_mod_cast Nat.mul_le_mul_right m (show R+C ≤ 2*(R+C) by omega)))
  constructor
  · intro h S
    have he := h.trans (hh S)
    rw [objective_eq hg] at he
    exact_mod_cast he
  intro h
  rw [objective_eq hg]
  exact_mod_cast h _

end Packing
end ThinTrees.Runtime.Rank

module

public import ThinTrees.PrizePrepared

@[expose] public section
/-! # Counting halving calls on the executed path

A trace stores the guess, remaining level and pre-move integer vector.
No call is recorded for an empty odd set. The output in a trace is
proved equal to the output of the uninstrumented independence plan.
-/

namespace ThinTrees.PrizeAlgorithm
open Marginal MoveSearch Finset

variable {n m Λ₀ : ℕ} {G : Graph n m} {w : List (Fin n)} {p d : QVector m}
  {η : ℚ} {oracle : Label m → Bool} {B : Set (Label m)} {b : ℕ}

structure Call (m : ℕ) where
  guess : ℕ
  level : ℕ
  state : State m

def levelBound (b : ℕ) := 2*b+1+precisionLimit b
def trialCount (b : ℕ) := (b+1)*countLimit b

theorem level_poly : Time.Poly levelBound :=
  (((Time.Poly.const 2).mul .id).add (.const 1)).add precision_poly
theorem trial_poly : Time.Poly trialCount := (Time.Poly.id.add (.const 1)).mul count_poly

structure Call.Valid (G : Graph n m) (w : List (Fin n)) (p : QVector m) (η : ℚ) (b : ℕ)
    (c : Call m) : Prop where
  level : c.level < height η m
  counts : ∀ i, c.state i ≤ 2^(c.level+1)
  small : 2^(c.level+1) ≤ countLimit b
  odd : (oddSet c.state).Nonempty
  inputs : Inputs c.guess (oddSet c.state) (endpoints G w (oddSet c.state)) p (accuracy η c.level)
  bounds : LevelSize p (accuracy η c.level) c.guess (levelBound b)

theorem Call.Valid.program {c : Call m} (hc : Valid G w p η b c)
    {A : Half m Λ₀} {o : Oracles m} (hr : A.run = o.run) :
    ∃ cfg : Parameters (oddSet c.state),
      A.increments G w p η c.guess c.level c.state =
        cfg.plan (o.searcher (2^c.level)) (2^c.level) (base c.state) p (accuracy η c.level) ∧
      Ready o p (accuracy η c.level) cfg (levelBound b) := by
  rw [Half.increments, ite_eq_right hc.odd.ne_empty, hr]
  exact o.preparation hc.bounds hc.inputs _ _

namespace Half

variable (A : Half m Λ₀)

def logLevels (G : Graph n m) (w : List (Fin n)) (p : QVector m) (η : ℚ)
    (oracle : Label m → Bool) (Λ : ℕ) : ℕ → State m → Label m × List (Call m)
  | 0,v => (support v,[])
  | j+1,v =>
    let J := (A.increments G w p η Λ j v).run oracle
    let tail := logLevels G w p η oracle Λ j (next v J)
    if oddSet v = ∅ then tail else (tail.1, ⟨Λ,j,v⟩ :: tail.2)

def logTrial (G : Graph n m) (w : List (Fin n)) (p d : QVector m) (η : ℚ)
    (oracle : Label m → Bool) (i : ℕ) :=
  if value p d = 0 then (∅,[])
  else if h : (large p d).Nonempty then ({(large p d).min' h},[])
  else
    let j := height η (live p d).card
    A.logLevels G w p η oracle (2^i) j (start p d j)

def logSearch (G : Graph n m) (w : List (Fin n)) (p d : QVector m) (η : ℚ)
    (oracle : Label m → Bool) : ℕ → ℕ → Label m × List (Call m)
  | _,0 => ((greedyPlan p m univ ∅).run oracle,[])
  | i,k+1 =>
    let T := A.logTrial G w p d η oracle i
    if accepts p d η T.1 then T else
      let tail := logSearch G w p d η oracle (i+1) k
      (tail.1,T.2 ++ tail.2)

structure Traced (G : Graph n m) (w : List (Fin n)) (p : QVector m) (η : ℚ)
    (b k : ℕ) (I : Label m) (t : Label m × List (Call m)) : Prop where
  output : t.1 = I
  length : t.2.length ≤ k
  calls : ∀ c ∈ t.2, c.Valid G w p η b

variable (hw : ∀ v, v ∈ w) (ht : Correct B oracle) (hb : B.Nonempty)
  (hex : HasExchange B) (hp : ∀ i, 0 ≤ real p i) (s : Size m η b) (hb' : Marginal.bits p ≤ b)

include hw ht hb hex hp s hb' in
theorem logLevels_spec {i : ℕ} (hi : i ≤ Nat.clog 2 m)
    (j : ℕ) (hj : j ≤ height η m) (v : State m)
    (hy : RankBounds B (values j v)) (hy0 : ∀ i, real p i = 0 → values j v i = 0) :
    Traced G w p η b j ((A.levels G w p η (2^i) j v).run oracle)
      (A.logLevels G w p η oracle (2^i) j v) := by
  have he : (0:ℝ) < η := by exact_mod_cast s.pos
  have hu : (η:ℝ) < 1 := by exact_mod_cast s.small
  have hΛ : 1 ≤ 2^i := Nat.one_le_two_pow
  induction j generalizing v with
  | zero => simp [logLevels,levels,Plan.run]; exact ⟨rfl,le_rfl,by simp⟩
  | succ j ih =>
    let J := (A.increments G w p η (2^i) j v).run oracle
    obtain ⟨_,hnew,hzero,_⟩ := A.step (G := G) hw ht hb hex hp he hu hΛ j v hy hy0
    obtain ⟨ho,hl,hc⟩ := ih (by omega) (next v J) hnew hzero
    rw [logLevels,levels,Plan.run_bind]
    dsimp only
    split
    · exact ⟨ho,hl.trans (Nat.le_succ _),hc⟩
    · rename_i hne
      refine ⟨ho,Nat.succ_le_succ hl,fun c h => ?_⟩
      rcases List.mem_cons.mp h with rfl|h
      · have hodd := ne_empty_iff_nonempty.mp hne
        have hpos (e) (ho : e ∈ oddSet v) : 0 < real p e := by
          apply (hp e).lt_of_ne
          intro hz
          have h' := scaled (j+1) v e
          rw [hy0 _ hz.symm,mul_zero] at h'
          have hz' : v e = 0 := by exact_mod_cast h'.symm
          simp [oddSet,hz'] at ho
        have hsize := s.accuracy_bounds (i := j) hj
        refine ⟨hj,limits _ _ hy,(Nat.pow_le_pow_right (by decide) hj).trans s.counts,hodd,
          ⟨hΛ,hodd,(endpoints_spec _ _ hw _).1,hpos,?_,?_⟩,?_⟩
        · rw [accuracy_cast]; exact eps_pos he _
        · rw [accuracy_cast]; exact eps_small hu _
        · have hm := s.edges
          have := guess_le hi
          unfold levelBound
          exact ⟨by omega,by omega,hsize.1.mono (by omega),hsize.2.trans (by omega),
            (Nat.size_le.mpr Nat.lt_two_pow_self).trans (by dsimp; omega)⟩
      exact hc _ h

variable (hd : ∀ i, 0 ≤ real d i) (hr : RankBounds B (real d))

include hw ht hb hex hp s hb' hd hr in
theorem logTrial_spec {i : ℕ} (hi : i ≤ Nat.clog 2 m) :
    Traced G w p η b (height η m) ((A.trial G w p d η (2^i)).run oracle)
      (A.logTrial G w p d η oracle i) := by
  have he : (0:ℝ) < η := by exact_mod_cast s.pos
  unfold logTrial trial
  by_cases hz : value p d = 0
  · simp only [hz,↓reduceIte]; exact ⟨rfl,Nat.zero_le _,by simp⟩
  simp only [hz,↓reduceIte]
  by_cases h : (large p d).Nonempty
  · simp only [dite_eq_left h]; exact ⟨rfl,Nat.zero_le _,by simp⟩
  simp only [dite_eq_right h]
  have hpos : 0 < cost (real p) (real d) := by
    have hP := sum_nonneg (s := univ) (fun i _ => mul_nonneg (hp i) (hd i))
    exact (show 0 ≤ cost (real p) (real d) from hP).lt_of_ne
      (by rw [← value_cast]; exact (Rat.cast_ne_zero.mpr hz).symm)
  have hsmall (i) (hi : 0 < real d i) : real p i < cost (real p) (real d) := by
    by_contra! hh
    rw [← value_cast] at hh
    exact h ⟨i,mem_filter.mpr ⟨mem_univ _,by unfold real at hi; exact_mod_cast hi,
      Rat.cast_le.mp hh⟩⟩
  let j := height η (live p d).card
  have hj : 4 * ((active (real p) (real d)).card:ℝ) ≤ η * 2^j := by
    rw [← live_eq]; exact height_le he _
  have hstart := initial_grid_at hr hp hd hpos hsmall hj
  rw [← start_values hd] at hstart
  have hl := height_mono he p d
  have r := A.logLevels_spec (G := G) hw ht hb hex hp s hb' hi j hl (start p d j)
    hstart.1 hstart.2.2.1
  exact ⟨r.output,r.length.trans hl,r.calls⟩

include hw ht hb hex hp s hb' hd hr in
theorem logSearch_spec (i k : ℕ) (hi : i+k ≤ Nat.clog 2 m + 1) :
    Traced G w p η b (k*height η m)
      ((search (fun a => A.trial G w p d η (2^a)) (accepts p d η)
        (greedyPlan p m univ ∅) i k).run oracle)
      (A.logSearch G w p d η oracle i k) := by
  induction k generalizing i with
  | zero => exact ⟨rfl,Nat.zero_le _,by simp [logSearch]⟩
  | succ k ih =>
    obtain ⟨ho,hl,hc⟩ := A.logTrial_spec (G := G) hw ht hb hex hp s hb' hd hr (i := i) (by omega)
    have htail := ih (i+1) (by omega)
    simp only [logSearch, search, Plan.run_bind, Nat.succ_mul]
    rw [← ho]
    split
    · exact ⟨rfl,hl.trans (Nat.le_add_left _ _),hc⟩
    refine ⟨htail.output,?_,?_⟩
    · simp only [List.length_append]
      rw [add_comm]
      exact Nat.add_le_add htail.length hl
    · exact fun c h => (List.mem_append.mp h).elim (hc c) (htail.calls c)

end Half
end ThinTrees.PrizeAlgorithm

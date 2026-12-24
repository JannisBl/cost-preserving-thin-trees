module

public import ThinTrees.RuntimeEllipsoidSFMProbe

@[expose] public section

/-! # Binary integer submodular minimization

The adaptive search carries the ellipsoid and a single candidate mask.
For an instance with m elements and values bounded by 2^b, both m and b
are unary counters. Only the value function for the particular submodular
problem is a parameter of this polynomial-time reduction. -/

namespace ThinTrees.RuntimeSFM
open RuntimeEllipsoid MoveSearch SmoothedSDP.Ellipsoid Turing.MultiTapeTM ComputableInPolyTime

abbrev Acc := RuntimeEllipsoid.Data × Word
abbrev encAcc := encProd encData encBits

def compare (f : Value) (s t : Word) := if f s ≤ f t then s else t

def init (m B : ℕ) : Acc := (start m B,List.replicate m false)

def next (m B : ℕ) (f : Value) (s : Acc) : Acc :=
  let a := probe f s.1.1
  (step B s.1 (fit s.1.1.length a.2), compare f s.2 (a.1.take m))

def search (m B : ℕ) (f : Value) :=
  ((next m B f)^[steps m B + 1] (init m B)).2

def minimize (m b : ℕ) (f : Value) := search m (SFM.scale m b) f

section Correctness

variable {m : ℕ}

/-- A local presentation of the recursive plan in `SFM.search`, so the
proof of implementation can proceed by induction on the number of steps. -/
private def choose (U V : Subsets m) : MinPlan m :=
  .ask U fun u => .ask V fun v => .done (if u ≤ v then U else V)

private def loop (P : SFM.Probe m) (B : ℕ) :
    ℕ → Plan (Subsets m) ℤ (State (Fin m) × Subsets m)
  | 0 => .done (initial (Fin m) B, ∅)
  | t+1 => (loop P B t).bind fun current =>
      (P current.1.z).bind fun answer =>
      (choose current.2 answer.1).bind fun best =>
      .done (update B current.1 answer.2, best)

private theorem expose (P : SFM.Probe m) (B : ℕ) (g : Subsets m → ℤ) :
    (SFM.search P B).run g = ((loop P B (steps m B + 1)).run g).2 := by
  rw [SFM.search,Plan.run_bind]
  apply congrArg (fun q : Plan (Subsets m) ℤ (State (Fin m) × Subsets m) => (q.run g).2)
  generalize steps m B + 1 = t
  induction t with
  | zero => rfl
  | succ t ih =>
    exact congrArg (fun q : Plan (Subsets m) ℤ (State (Fin m) × Subsets m) =>
      q.bind fun current =>
        (P current.1.z).bind fun answer =>
        (choose current.2 answer.1).bind fun best =>
        .done (update B current.1 answer.2, best)) ih

variable {f : Value} {g : Subsets m → ℤ} (h : ∀ T, f (label T) = g T)

def packAcc (s : State (Fin m) × Subsets m) := (pack (order m) s.1, label s.2)

include h in
private theorem compare_spec (U V : Subsets m) :
    compare f (label U) (label V) = label ((choose U V).run g) := by
  simp only [compare,h,choose,Plan.run,apply_ite label]

include h in
private theorem next_spec (B : ℕ) (s : State (Fin m) × Subsets m) :
    next m B f (packAcc s) =
      packAcc (update B s.1 ((SFM.probe s.1.z).run g).2,
        (choose s.2 ((SFM.probe s.1.z).run g).1).run g) := by
  have hprobe :
      probe f (vector (order m) s.1.z) =
        (label ((SFM.probe s.1.z).run g).1, vector (order m) ((SFM.probe s.1.z).run g).2) := by
    rw [vector_fin,vector_fin]
    exact probe_spec h _
  have he (T : Subsets m) : (label T).take m = label T := List.take_of_length_le (by simp [label])
  simp only [next,packAcc]
  change (step B (pack (order m) s.1) (fit (vector (order m) s.1.z).length
    (probe f (vector (order m) s.1.z)).2),
    compare f (label s.2) ((probe f (vector (order m) s.1.z)).1.take m)) = _
  rw [hprobe]
  simp only [he, compare_spec h, vector_length, fit, beq_self_eq_true, ↓reduceIte, step_pack]

include h in
private theorem loop_spec (B t : ℕ) :
    (next m B f)^[t] (init m B) = packAcc ((loop SFM.probe B t).run g) := by
  induction t with
  | zero =>
    have hz : start m B = pack (order m) (initial (Fin m) B) := by
      simpa only [Fintype.card_fin] using start_pack (order m) B
    simp [init,hz,packAcc,loop,Plan.run,label,List.ofFn_const]
  | succ t ih =>
    rw [Function.iterate_succ_apply',ih,next_spec h]
    simp only [loop,Plan.run_bind,Plan.run]

include h in
theorem minimize_spec (b : ℕ) :
    minimize m b f = label ((SFM.minimize m b).run g) := by
  rw [minimize,search,SFM.minimize,expose,loop_spec h]
  rfl

include h in
theorem minimize_correct (b : ℕ) (hs : Submodular g)
    (hc : ∀ S, |g S| ≤ ((2^b:ℕ):ℤ)) :
    ∃ T : Subsets m, minimize m b f = label T ∧ ∀ S, g T ≤ g S :=
  ⟨_, minimize_spec h b, (SFM.minimizes m b).1 g hs hc⟩

end Correctness

section Time
variable {X : Type} {enc : X ↪ List Bool} {n b : X → ℕ} {f : X → Value}

theorem projection (m B : ℕ) (f : Value) (t : ℕ) :
    ((next m B f)^[t] (init m B)).1 =
      (RuntimeEllipsoid.advance B (fun v => (probe f v).2))^[t] (start m B) ∧
    ((next m B f)^[t] (init m B)).2.length ≤ m := by
  induction t with
  | zero => exact ⟨rfl, List.length_replicate.le⟩
  | succ t ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    constructor
    · rw [← ih.1]
      rfl
    · simp only [next,compare]
      split
      · exact ih.2
      · exact List.length_take_le _ _

theorem acc_bound (m B : ℕ) (f : Value) (t : ℕ) (ht : t ≤ steps m B) :
    (encAcc ((next m B f)^[t] (init m B))).length ≤ 2 * stateLength m B + 1 + m := by
  obtain ⟨he,hl⟩ := projection m B f t
  rw [encAcc,length_encProd,he,encBits_apply]
  exact Nat.add_le_add (Nat.add_le_add_right
    (Nat.mul_le_mul_left 2 (iterate_bound m B t _ ht)) 1) hl

theorem next_time (hn : ComputableInPolyTime n enc encUnary)
    (hb : ComputableInPolyTime b enc encUnary)
    (hf : ComputableInPolyTime (fun q : X × Word => f q.1 q.2)
      (encProd enc encBits) encIntBin) :
    ComputableInPolyTime (fun q : X × Acc => next (n q.1) (b q.1) (f q.1) q.2)
      (encProd enc encAcc) encAcc := by
  have hx := fst enc encAcc
  have hs := snd enc encAcc
  have hk := fst (encProd enc encAcc) encBits
  have ha := probe_time (f := fun q : X × Acc => f q.1) hs.fst'.fst'
    (hf.comp (hk.fst'.prod (snd _ _)))
  have hv := bitsTakeWithInput ha.fst' (hn.comp hx)
  have hstep := step_time (hb.comp hx) hs.fst' (fit_time (length_list' hs.fst'.fst') ha.snd')
  have hc := intBin_le' (hf.comp (hx.prod hs.snd')) (hf.comp (hx.prod hv))
  exact hstep.prod (ite_decide (condition := fun q : X × Acc =>
    f q.1 q.2.2 ≤ f q.1 ((probe (f q.1) q.2.1.1).1.take (n q.1))) hc hs.snd' hv)

theorem search_time (hn : ComputableInPolyTime n enc encUnary)
    (hb : ComputableInPolyTime b enc encUnary)
    (hf : ComputableInPolyTime (fun q : X × Word => f q.1 q.2)
      (encProd enc encBits) encIntBin) :
    ComputableInPolyTime (fun i => search (n i) (b i) (f i)) enc encBits := by
  have h := next_time hn hb hf
  have hi := (start_time hn hb).prod (empty_time hn)
  have hlen := (unary_add' (unary_add' (unary_mul' (const 2) (stateLength_time hn hb))
    (const 1)) hn).polyBounded
  have hr := iterateWith (step := fun i => next (n i) (b i) (f i)) id'
    (steps_time hn hb) hi h hlen (fun i t ht => acc_bound _ _ _ t ht)
  simp only [search,Function.iterate_succ_apply']
  exact (h.comp (id'.prod hr)).snd'

theorem minimize_time (hn : ComputableInPolyTime n enc encUnary)
    (hb : ComputableInPolyTime b enc encUnary)
    (hf : ComputableInPolyTime (fun q : X × Word => f q.1 q.2)
      (encProd enc encBits) encIntBin) :
    ComputableInPolyTime (fun i => minimize (n i) (b i) (f i)) enc encBits :=
  search_time hn (unary_add' (unary_add' hn hb) (const 4)) hf

end Time
end ThinTrees.RuntimeSFM

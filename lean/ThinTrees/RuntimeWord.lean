module

public import ThinTrees.RuntimeBounds
public import CslibFrontier.Computability.WordRAM.Turing.ListOutput

@[expose] public section

/-! # Reading labels from a verified word-RAM program

The flow program returns a scalar cut value in a register, but the rounding
procedure also needs the cut itself. Park the program after its final step
so that every memory cell can be read by the same multitape simulation.
-/

namespace ThinTrees.Runtime.Word
open Cslib Turing.MultiTapeTM Cslib.WordRAM Cslib.GenericRAM
open GenericRAM.FiniteState GenericRAM.FiniteState.Native NativeCertificate

abbrev B := Basis.exact
abbrev Config (r : ℕ) := FiniteState B.genericModel r
noncomputable abbrev encConfig {r : ℕ} : Config r ↪ List Bool := FiniteState.encoding B.encoding

variable {r : ℕ} (p : WordRAM.Program B r)

def simulate (w t : ℕ) (xs : List ℕ) : Config r :=
  (continuing (FiniteState.run w p.parkHalts.toGeneric t
    (initState B r xs))).getD (initState B r [])

variable {α : Type} {ei : α ↪ List Bool}

theorem simulate_time {w t : α → ℕ} {xs : α → List ℕ}
    (hw : Turing.MultiTapeTM.ComputableInPolyTime w ei encUnary)
    (ht : Turing.MultiTapeTM.ComputableInPolyTime t ei encUnary)
    (hx : Turing.MultiTapeTM.ComputableInPolyTime xs ei (encList encNat))
    (hf : ∀ x, InputFits (w x) (xs x)) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun x => simulate p (w x) (t x) (xs x))
      ei encConfig := by
  have hclock := Turing.MultiTapeTM.ComputableInPolyTime.unary_to_binary.comp ht
  obtain ⟨c,hc⟩ := exists_initState_certificate (B := B) (r := r) hx
  let q := p.parkHalts.toGeneric
  obtain ⟨bound,hb,hsize⟩ := exists_polyBounded_resultEncoding_run_le q hw hx hf ht.polyBounded
  let cr := runCertificateOf B.encoding Basis.exact.nativePrimitives q
    (ofPolyTime hclock) (ofPolyTime hw) c
  have hr : cr.IsPolynomial :=
    runCertificateOf_isPolynomial _ _ _ _ _ _ Basis.exact.nativePrimitives_isPolynomial
      (ofPolyTime_isPolynomial hclock) (ofPolyTime_isPolynomial hw) hc ht.polyBounded hb hsize
  let cf := post (post cr (continuingCertificate B.encoding).computes)
    (ComputableInDegree.getD (enc₁ := encConfig)
      (enc := encSilentOption encConfig) (initState B r [])).inO_one
  exact cf.polyTime (post_isPolynomial _ _ (post_isPolynomial _ _ hr))

def cell (v : Config r) (i : ℕ) : ℕ := SparseMemory.read v.default i v.memory

theorem cell_time {v : α → Config r} {i : α → ℕ}
    (hv : Turing.MultiTapeTM.ComputableInPolyTime v ei encConfig)
    (hi : Turing.MultiTapeTM.ComputableInPolyTime i ei encNat) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun x => cell (v x) (i x)) ei encNat :=
  (readCertificate B.encoding (ofPolyTime hv) (ofPolyTime hi)).polyTime
    (readCertificate_isPolynomial _ _ _ (ofPolyTime_isPolynomial hv) (ofPolyTime_isPolynomial hi))

theorem simulate_mem {w t m v : ℕ} {xs : List ℕ} {s : WordRAM.State r}
    (hr : WordRAM.Runs w p (WordRAM.State.init xs) s m)
    (hh : WordRAM.step w p s = .halt v) (ht : m+1 ≤ t) :
    cell (simulate p w t xs) = s.data.mem := by
  obtain ⟨i,_,hn⟩ := WordRAM.Program.next_parkHalts_of_halt hh
  have hs := ((WordRAM.Program.runs_parkHalts hr).tail _ _ _ _ hn).trans
    (WordRAM.Program.runs_parkHalts_park i s.data (t - (m+1)))
  rw [Nat.add_sub_cancel' ht] at hs
  obtain ⟨u,hu,hden⟩ := exists_run_eq_inl_of_runs
    (denote_initState (B := B) (r := r) xs ▸ runs_toGeneric_iff.2 hs)
  rw [simulate,hu,continuing_inl,Option.getD_some]
  exact congrArg (fun g => g.data.mem) hden

end ThinTrees.Runtime.Word

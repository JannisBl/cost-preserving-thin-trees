module

public import ThinTrees.ExecOracleModel

@[expose] public section

/-! # Branching on a deterministic test before making oracle queries -/

namespace ThinTrees.ExecOracle.Relative
open Turing.MultiTapeTM ComputableInPolyTime

variable {A B : Type} {ea : A ↪ Word} {eb : B ↪ Word}
  {f g : Test → A → B} {b : A → Bool}

theorem branch (hb : ComputableInPolyTime b ea encBool)
    (hf : Relative f ea eb) (hg : Relative g ea eb) :
    Relative (fun o x => if b x then f o x else g o x) ea eb := by
  obtain ⟨u,hu,vu,bf,bu⟩ := hf
  obtain ⟨v,hv,vv,bg,bv⟩ := hg
  refine ⟨fun o x => if b x then u o x else v o x, ?_, ?_, ?_, ?_⟩
  · refine ((hb.comp (snd encHistory ea)).ite hu hv).of_enc_eq ?_
    intro p
    simp only [Function.comp_apply]
    split <;> rfl
  · intro t o h x
    dsimp only
    split
    · exact vu t o h x
    · exact vv t o h x
  · apply (bf.add bg).mono
    intro z
    dsimp only
    split
    · exact Nat.le_add_right _ _
    · exact Nat.le_add_left _ _
  · apply (bu.add bv).mono
    intro z
    dsimp only
    split
    · exact Nat.le_add_right _ _
    · exact Nat.le_add_left _ _

end ThinTrees.ExecOracle.Relative

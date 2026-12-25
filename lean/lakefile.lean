import Lake
open Lake DSL System

package thin_trees where
  version := v!"0.1.0"
  -- Preserve the visibility of helpers in files ported to the module system.
  leanOptions := #[⟨`backward.privateInPublic, true⟩]

require SmoothedSDP from git
  "https://github.com/TTYmath/SDPFeasibility_Lean" @ "0c41fec78ee01ededc0bfe4387f330e11d06c3a5"
require cslib from git
  "https://github.com/leanprover/cslib" @ "347b3f4889e0aa5c21dd66865c61232ef60396d8"
require "leanprover-community" / "mathlib" @ git "v4.38.0-rc2"

/- Prepare just the ellipsoid library from the pinned upstream checkout.
   These are the same four compatibility edits and two extracts as in
   Vendor/lean-4.38.patch and Vendor/prepare.py. Keep the upstream files
   intact and use distinct module paths to prevent ambiguous imports. -/
private def portEllipsoid (src out : FilePath) : IO Unit := do
  let read := fun (name : String) => IO.FS.readFile (src / (name ++ ".lean"))
  let rational := ((← read "RationalInput").splitOn "\n").toArray.extract 17 50
  let size := ((← read "PerturbedSize").splitOn "\n").toArray.extract 18 21
  let imports := ["Mathlib.Data.Rat.Lemmas", "Mathlib.Data.Nat.Size",
    "Mathlib.Analysis.Matrix.PosDef", "Mathlib.Algebra.Order.Star.Real",
    "Mathlib.Tactic.FieldSimp", "Mathlib.Tactic.Linarith", "Mathlib.Tactic.Positivity"]
  let preamble := String.intercalate "\n" ((imports.map ("import " ++ ·)) ++
    ["", "namespace SmoothedSDP", "variable {N : ℕ} {x : ℝ}", ""] ++
    rational.toList ++ [""] ++ size.toList ++ ["", "end SmoothedSDP"])
  IO.FS.createDirAll out
  for name in ["SlackCostField", "EllipsoidCover", "EllipsoidDet", "EllipsoidError",
      "EllipsoidExact", "EllipsoidInvariant", "EllipsoidPlan", "EllipsoidRound",
      "EllipsoidRoundBounds", "EllipsoidRun", "EllipsoidSize", "EllipsoidStep",
      "EllipsoidVolume"] do
    let original ← read name
    let source := match name with
      | "SlackCostField" => original.replace "import SmoothedSDP.PerturbedSize" preamble
      | "EllipsoidDet" => "import Mathlib.Algebra.Order.Star.Real\n" ++ original
      | "EllipsoidPlan" => original.replace "import SmoothedSDP.UniformCode\n" ""
      | "EllipsoidCover" => original.replace "private theorem initial_inside" "theorem initial_inside"
      | _ => original
    let lines := source.splitOn "\n"
    let header := lines.takeWhile (·.startsWith "import ")
    let header' := header.map fun line => "public " ++ line.replace "import SmoothedSDP." "import PortedSDP."
    let text := String.intercalate "\n" (["module", ""] ++ header' ++
      ["", "@[expose] public section"] ++ lines.drop header.length)
    let path := out / (name ++ ".lean")
    if ← path.pathExists then
      if (← IO.FS.readFile path) == text then continue
    IO.FS.writeFile path text

target prepareEllipsoid pkg : Unit := do
  let some dep ← findPackageByName? `SmoothedSDP | error "Missing SmoothedSDP dependency"
  Job.async do
    portEllipsoid (dep.dir / "SmoothedSDP") (pkg.buildDir / "ported" / "PortedSDP")

lean_lib PortedSDP where
  srcDir := ".lake/build/ported"
  needs := #[prepareEllipsoid]
  leanOptions := #[⟨`relaxedAutoImplicit, false⟩, ⟨`maxSynthPendingDepth, 3⟩]

lean_lib CslibFrontier where
  srcDir := "Vendor/src"
  leanOptions := #[⟨`autoImplicit, false⟩]

lean_lib OAI where
  srcDir := "Vendor/src"
  leanOptions := #[⟨`autoImplicit, false⟩]

lean_lib Hex where
  srcDir := "Vendor/src"
  roots := #[`HexArith, `HexBareiss, `HexBareissMathlib, `HexBasic, `HexDeterminant,
    `HexDeterminantMathlib, `HexGramSchmidt, `HexGramSchmidtMathlib, `HexLLL,
    `HexLLLMathlib, `HexMatrix, `HexMatrixMathlib, `HexRowReduce, `HexRowReduceMathlib]

lean_lib specialized_le_solomon

lean_lib ThinTrees

lean_lib VerifiedLibraries

lean_lib Statements

lean_lib Challenge

@[default_target]
lean_lib Solution

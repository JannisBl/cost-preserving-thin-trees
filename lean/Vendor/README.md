# Reproducing the external proofs

Run `lake build` from the Lean project directory. Once Lake has resolved
the [manifest](../lake-manifest.json), preparing the proof sources requires
no network access. The build uses three sets of files.

* [src/](src/) contains the selected modules of CSLib Frontier, Hex and
  OpenAI's Lean developments. Their original repositories, revisions and
  hashes are recorded in [sources.json](sources.json).
* Lake provides CSLib directly from its pinned Git revision.
* [lakefile.lean](../lakefile.lean) reads the pinned SmoothedSDP checkout,
  applies the ellipsoid adaptations below and writes the resulting modules
  under `.lake/build/ported/PortedSDP`. The namespace remains `SmoothedSDP`.
  The checkout itself is unchanged.

After building, `python3 Vendor/prepare.py --check` verifies the files
actually used by Lake against `module_sha256`. [verify.sh](../verify.sh)
runs this local check automatically.

## Reconstructing the upstream subset

[modules.txt](modules.txt) lists the Lean sources used by the project.
[sources.json](sources.json) records the repository, revision, original
content hash and directory name of each dependency. Each hash covers
the ordered path names and SHA-256 digests of their file contents.
The top-level `sha256` covers the files after the original compatibility
patch and before the module conversion. To reconstruct this intermediate
version for comparison, run `python3 Vendor/prepare.py --output .lake/lean-replay`.
This optional step uses Python 3.9 or newer, Git with sparse checkout,
`patch` and access to GitHub. It refuses to overwrite different files.

To prepare offline, point `--sources` at a directory containing the
repositories under the names in the lock file. Each repository must
contain the listed files at the pinned revision. The script checks
the source hashes on this path as well.

## Compatibility with the project's Lean version

The module conversion adds `module`, public imports and exposed public
sections to older sources. Where the old import graph provided additional
declarations or equation lemmas, the corresponding modules are imported
explicitly. A few files need local elaboration options or parentheses around
`rfl` to avoid inferring an exported definitional equality for a private
implementation. The modified sources carry a notice at the top.

The binary integer encoder in CSLib Frontier has a local
`backward.proofsInPublic` setting. This gives its generated injectivity
lemmas the same names as in the independent statement module. The
encoder and its injectivity proof are unchanged.

[lean-4.38.patch](lean-4.38.patch) records the edits to the upstream
sources. They adapt proofs and names to the installed Lean and mathlib,
reuse vector operations now supplied by Lean, and resolve a name shared
by Hex and CSLib Frontier. The original LP proof is compiled from the
OAI modules, including its Hex dependencies.

The same OpenAI revision provides all 553 files of
[`OAI.Analysis.MatrixSigning`](https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/Analysis/MatrixSigning).
The signing and LP sources share one checkout. The pinned revision keeps
the previous 1,552 LP-related source files byte-for-byte unchanged.
The upstream project used Lean 4.34.1. The patch adapts tactic and
argument names and adjusts local elaboration limits for Lean 4.38.
It also factors applications of the chain rule into private lemmas on
normed spaces to avoid expensive instance searches on matrix products.
It preserves the statement of `deterministic_rank_one_signing` and its
binary stack-machine model. The adapters under `ThinTrees/KS*.lean`
connect this proof to the CSLib Frontier multitape model used here.

For Theorem 1.4 the same revision supplies 181 modules used by
[`algorithmic_strong_thin_trees`](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/Combinatorics/ThinTrees/Encoding/AlgorithmicMain.lean).
The [upstream specification](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/Combinatorics/ThinTrees/Encoding/Specification.lean)
includes the deterministic machine and its polynomial running time.
[StrongMachine](../ThinTrees/StrongMachine.lean) uses its explicit
multigraph input and [CutPrize.zero_cost](../ThinTrees/CutPrize.lean#L123)
proves the zero-cost case of Corollary 7.1.

The machine proofs also import CSLib Frontier's multitape complexity
library, including encodings, iteration with size bounds, rational
arithmetic, list operations and the Word-RAM simulation. The patch
adapts the proofs in `Plumbing/ReadInput.lean` and
`Foundations/Combinatorics/MajorityVote.lean` to this toolchain.
[modules.txt](modules.txt) and the hashes include these dependencies.

The ellipsoid subset uses the original rational size definitions and
lemmas from `SmoothedSDP/RationalInput.lean` and
`SmoothedSDP/PerturbedSize.lean`. [prepare.py](prepare.py) inserts
the selected lines in `SlackCostField.lean` before applying the patch.
The change avoids loading the rest of the smoothed-analysis project.
The patch also exposes the proof of `initial_inside` for the adaptive
marginal controller. The midpoint and deletion procedures in this
project use the rational ellipsoid cover and size theorems directly.

The local adapters and all imported proof dependencies of their results
are subject to the axiom checks described in the [project README](../README.md).
Keep the sources under `Vendor/src` with the project. Downloaded checkouts,
generated ellipsoid files and compiled objects all stay under `.lake`.

## Attribution

The sources distributed here retain their original author and copyright
notices. See the Apache 2.0 licenses for [CSLib Frontier](LICENSE),
[Hex](LICENSE-Hex) and [OpenAI](LICENSE-OAI), and the
[CSLib Frontier notice](NOTICE-CslibFrontier). Lake fetches separate
dependencies from the repositories identified in the manifest.

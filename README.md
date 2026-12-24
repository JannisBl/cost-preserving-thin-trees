# Cost-preserving globally thin spanning trees and exact edge marginals

## Overview

* GPT-Astra 6.3 obtained the main result, wrote the manuscript and formalized
  all 13 numbered results in Lean 4 in response to prompts from Jannis Blauth
  and Rico Zenklusen (both at ETH Zurich).
* Jannis Blauth and Rico Zenklusen are the responsible maintainers of this repository.
* The [manuscript (PDF)](manuscript/main.pdf) presents the proof of the main result.
  The [LaTeX source](manuscript/main.tex) contains the full manuscript and
  bibliography in a single file.
* The [Lean statements](lean/Statements.lean) present all 13 numbered results
  and their formal proofs in the order they appear in the manuscript.
* The [proof guide](lean/ProofGuide.md) maps the arguments to the relevant
  Lean files and explains where the formal proofs differ from the manuscript.

## Main result

Given a point $x$ in the spanning tree polytope and a signed edge cost vector
$c$, we find a spanning tree $T$ in the minimal face containing $x$ such that

$$
c(T) \le c^\top x
\qquad\text{and}\qquad
|T \cap \delta(S)| \le C x(\delta(S))
\quad\text{for every } \varnothing \ne S \subsetneq V.
$$

The constant $C$ is absolute. With the same constant we obtain a distribution
on at most $\max \lbrace 1,|E| \rbrace$ globally $C$-thin trees in the face, with
$\Pr[e \in T] = x_e$ for every edge $e$. For rational inputs, both
constructions are deterministic and run in polynomial time in the binary
input length. The distribution has rational weights.

## Reading the formalization

The [index of all 13 results](lean/README.md#manuscript-results) follows the
order of the manuscript and links each result to its Lean proof. The
[proof guide](lean/ProofGuide.md#assumptions-and-differences-from-the-manuscript)
explains where the formalization uses a different argument.

The [independent statements](lean/Challenge.lean#L339) cover Theorems 1.1, 1.3
and 1.4 and Corollary 1.2, including the running-time guarantees.
The four `sorry` placeholders belong to this statement file.
[`Solution.lean`](lean/Solution.lean) imports the proofs in
[`Statements.lean`](lean/Statements.lean) without importing the statement file.

## Building the proofs

Install [elan](https://github.com/leanprover/elan) and Git, then run

```sh
cd lean
lake exe cache get
lake build
```

For the dependency and axiom checks, run `./verify.sh` from the same
directory. See the [verification instructions](lean/README.md#build-and-check)
for prerequisites and the separate Comparator check.

## Licenses

* The manuscript, including the [PDF](manuscript/main.pdf) and
  [LaTeX source](manuscript/main.tex), is licensed under
  [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/).
* The [Lean formalization](lean/) is licensed under the
  [Apache License, Version 2.0](LICENSE). Third-party sources retain their
  [original licenses and notices](lean/Vendor/README.md#attribution).

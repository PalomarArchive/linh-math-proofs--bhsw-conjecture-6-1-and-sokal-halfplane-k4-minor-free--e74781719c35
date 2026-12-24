# Chromatic Roots of Bounded-Degree Series–Parallel Graphs: The Brown–Hickman–Sokal–Wagner Conjecture with the Sharp Asymptotic Constant

[![Palomar Mechanical Preflight](https://github.com/linh-math-proofs/bhsw-conjecture-6-1-and-sokal-halfplane-k4-minor-free/actions/workflows/palomar-preflight.yml/badge.svg)](https://github.com/linh-math-proofs/bhsw-conjecture-6-1-and-sokal-halfplane-k4-minor-free/actions/workflows/palomar-preflight.yml)

**Author:** Linh V. H. Le (ORCID: [0009-0009-4743-5806](https://orcid.org/0009-0009-4743-5806))  
**Zenodo Archive (Concept DOI):** [https://doi.org/10.5281/zenodo.25552281](https://doi.org/10.5281/zenodo.25552281)  
**Source Problem:** [arXiv:math/0012033](https://arxiv.org/abs/math/0012033)  
**Read:** [Overview](OVERVIEW.pdf) · [Research Note](RESEARCH_NOTE.pdf) · [Review Guide](REVIEW_GUIDE.md)

## Quick Idea (Overview)

[![Research Overview](OVERVIEW.png)](OVERVIEW.pdf)

**Download:** [Overview PDF](https://github.com/linh-math-proofs/bhsw-conjecture-6-1-and-sokal-halfplane-k4-minor-free/raw/main/OVERVIEW.pdf) · [Research Note PDF](https://github.com/linh-math-proofs/bhsw-conjecture-6-1-and-sokal-halfplane-k4-minor-free/raw/main/RESEARCH_NOTE.pdf) · [Preview PDFs on Zenodo](https://doi.org/10.5281/zenodo.25552281)

Brown, Hickman, Sokal and Wagner conjectured in 2001 that for some universal constant C the chromatic roots of every series-parallel graph of maximum degree k lie in |z - 1| <= Ck/log k. We prove this with C = 2 and with the optimal asymptotic leading constant 1: for Δ >= 3, the chromatic roots q of K4-minor-free graphs of maximum degree at most Δ satisfy |q - 1| <= 1/ρ*_Δ for an explicit algebraic threshold ρ*_Δ with 1/ρ*_Δ = (1 + o(1)) Δ/ln Δ; K_{2,k} shows that 1 cannot be lowered and that C = 1 fails. In particular χ_G(q) != 0 whenever Re q > Δ, the K4-minor-free case of Sokal's Conjecture 9.5". The radius is exact for the Potts edge-weight class of Theorem A (real antiferromagnetic or (W) weights). The proof grades the radii of the Royle-Sokal transmissivity induction by both terminal degrees via geometric means and Cauchy-Schwarz log-convexity. We also reduce the subcubic case of Conjecture 9.5" to 3-connected cubic bricks, verify it for K4, and settle the half-plane statement for series-parallel compositions of prisms and Möbius ladders.

- **Axioms.** Every verified theorem depends only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). There is no `sorry`, no `native_decide`, and no custom axiom in any proof module (`Defs.lean`, `Solution.lean`, and helper modules); `Challenge.lean` holds `sorry` stubs by design as the challenge specification.
- **Versions.** Lean `v4.36.0` (`leanprover/lean4:v4.36.0`) and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
- **Size.** 19 Lean modules (3,484 lines total), including the 79-line standalone specification [`Challenge.lean`](Challenge.lean).

## What is proved

The formal statement is fixed in [`Challenge.lean`](Challenge.lean) (79 lines, SHA-256 `9d3e4888b50ac5ae…`), which imports only Mathlib and contains the definitions, sanity anchors, and target theorem statement(s). What a human reviewer must check is only `Challenge.lean` and the Mathlib definitions it uses; Lean's kernel checks everything else.

| declaration | role | module |
|---|---|---|
| `BHSWConj61.main_target` | main verified theorem | [`Challenge.lean`](Challenge.lean) / [`Solution.lean`](Solution.lean) |

**Dictionary to the paper:**

| Lean | Paper |
|---|---|
| `BHSWConj61.main_target` | Theorem A (chromatic case) with Lemma 2.3(1), Lemma 2.3(2), the Lambert-W inequality of Lemma 2.3(3), and Consequence 1 |
| `BHSWConj61.rhoEq` | Equation (0.1) defining ρ*_Δ |
| `BHSWConj61.psi` | ψ_Δ(ρ) of Lemma 2.3 |
| `BHSWConj61.exists_unique_rho` | Lemma 2.3(1): ρ*_Δ exists uniquely in (0,1) |
| `BHSWConj61.inv_rho_lt` | Lemma 2.3(2): 1/ρ*_Δ < Δ - 1 |
| `BHSWConj61.inv_rho_lt_lambert` | Lemma 2.3(3), inequality part only: 1/ρ*_Δ < (Δ - 1)/W((Δ - 1)/2) (the asymptotic evaluation is informal) |
| `BHSWConj61.chromaticEval` | χ_G(q) = Z_G(q, -1), evaluated at complex q |
| `BHSWConj61.HasK4Minor` | G has a K4 minor |
| `BHSWConj61.chromaticEval_ne_zero` | Theorem A: χ_G(q) != 0 for |q - 1| > 1/ρ*_Δ |

**Scope:** Lean formalizes Theorem A for chromatic polynomials (all edge weights -1): existence and uniqueness of ρ*_Δ in (0,1) (Lemma 2.3(1)), 1/ρ*_Δ < Δ - 1 (Lemma 2.3(2)), the Lambert-W inequality 1/ρ*_Δ < (Δ - 1)/W((Δ - 1)/2) (the inequality part of Lemma 2.3(3); its asymptotic evaluation is not formalized), χ_G(q) != 0 for |q - 1| > 1/ρ*_Δ for every finite simple K4-minor-free graph with maximum degree at most Δ, and the consequence χ_G(q) != 0 for Re q > Δ. Checked independently using only the standard axioms.

**Mechanization boundary:** Mechanized in Lean (18 modules, sorry-free, standard axioms only): the chromatic case of Theorem A together with Lemma 2.3(1), Lemma 2.3(2), the Lambert-W inequality 1/ρ*_Δ < (Δ - 1)/W((Δ - 1)/2) of Lemma 2.3(3), and Consequence 1 (Re q > Δ). Informal only (proved in the Research Note, not machine-checked): the sharpness argument for the leading constant 1, namely the asymptotic evaluation (Δ - 1)/W((Δ - 1)/2) = (1 + o(1))Δ/ln Δ in Lemma 2.3(3) and the matching K_{2,k} lower bound quoted from Brown-Hickman-Sokal-Wagner, Corollary 5.2; Lemma 2.3(4)-(5) and Consequence 2, including the uniform bound with C = 2; the weighted version of Theorem A under (AF) or (W), Theorem A', Proposition S (Propositions 3.3 and 3.3'), Theorem B and Corollary B1, Remark 3.4, Theorem C (subcubic SPQR reduction), Theorem D (weighted Wheatstone bridge) with Corollary D1, and Theorem E (prisms and Möbius ladders) with Corollary E1.

See [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md) for the verbatim specification, module map, and full trust-base audit.

## Verification status

| check | result |
|---|---|
| Lean kernel & Comparator | PASS — verified with `lake build`, `leanchecker`, and `lake comparator --paranoid` (`0` `sorry` in proof modules; axioms: `propext`, `Quot.sound`, `Classical.choice`). |
| Static anti-cheating scan | PASS (`files=19 violations=0`) — comment-stripped scan for `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, `partial def`, and metaprogramming (`Challenge.lean` target stubs exempt from `sorry` only). |
| Frozen specification digests | `Challenge.lean` `9d3e4888b50ac5ae…` (full SHA-256 in [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md)). |
| GitHub Actions preflight | [`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml) runs Palomar Mechanical Preflight on `main`. |

## How to verify

**Prerequisites:**
- **Lean / elan:** Install [elan](https://github.com/leanprover/elan) (automatically selects `leanprover/lean4:v4.36.0` from `lean-toolchain`). Allow ~7 GB of disk space for the prebuilt Mathlib `.olean` cache.
- **Comparator (optional full replay):** On Linux, `lake comparator --paranoid` uses `bubblewrap` (`bwrap`, e.g. `sudo apt install bubblewrap`).

```bash
git clone https://github.com/linh-math-proofs/bhsw-conjecture-6-1-and-sokal-halfplane-k4-minor-free
cd bhsw-conjecture-6-1-and-sokal-halfplane-k4-minor-free
lake exe cache get   # fetch prebuilt Mathlib .olean files
lake build
lake env lean --stdin <<< $'import Solution\n#print axioms BHSWConj61.main_target'
lake comparator --paranoid   # independent kernel & spec-equivalence check (Linux + bwrap)
```

## Repository layout

| path | what |
|---|---|
| [`OVERVIEW.pdf`](OVERVIEW.pdf) / [`OVERVIEW.tex`](OVERVIEW.tex) | Short standalone Overview of the result, obstruction, and proof mechanism |
| [`RESEARCH_NOTE.pdf`](RESEARCH_NOTE.pdf) / [`RESEARCH_NOTE.tex`](RESEARCH_NOTE.tex) | Complete self-contained Research Note (PDF and LaTeX source) |
| [`Challenge.lean`](Challenge.lean) | **Trusted specification** (standalone problem definitions, sanity anchors, and target theorem) |
| [`Solution.lean`](Solution.lean) | Top-level Lean 4 proof assembly |
| [`BhswDefs.lean`](BhswDefs.lean), [`ComplexSteps.lean`](ComplexSteps.lean), [`ComponentMoves.lean`](ComponentMoves.lean), [`Components.lean`](Components.lean), [`Contract.lean`](Contract.lean), [`Dirac.lean`](Dirac.lean), +11 more | Supporting Lean 4 proof modules |
| [`comparator.json`](comparator.json) | Comparator target declarations and permitted axiom list |
| [`formalization.yaml`](formalization.yaml) | Machine-readable formalization metadata (Palomar / Mathlib initiative schema v0.4) |
| `lean-toolchain`, `lakefile.toml`, `lake-manifest.json` | Pinned Lean toolchain and Mathlib dependency versions |
| [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md) | Human review guide: verbatim specification, module map, anti-cheating scan, and trust base |
| [`CITATION.cff`](CITATION.cff), [`LICENSE`](LICENSE) | Citation metadata and Apache-2.0 license |

## Trust base

You trust:
- the Lean `v4.36.0` kernel;
- Mathlib (`fc4f59e577fe`) and its pinned dependencies in `lake-manifest.json`;
- [`Challenge.lean`](Challenge.lean) (or the top-level theorem statements) and the Mathlib definitions it uses.

All proof modules are compiled from source and checked by Lean's kernel.

## Notes

- **AI assistance.** The proof search, computational verification, Lean formalization, and exposition were developed with extensive assistance from AI language models. AI systems are not authors; the author takes full responsibility for the released work.

## License

This repository is licensed under the Apache License, Version 2.0 (SPDX: `Apache-2.0`); see [`LICENSE`](LICENSE).

## Citation

Citation metadata is also provided in [`CITATION.cff`](CITATION.cff):

```bibtex
@misc{le_2026_bhsw_conjecture_6_1_and_sokal_halfplane_k4_minor_free,
  author       = {Linh V. H. Le},
  title        = {Chromatic Roots of Bounded-Degree Series–Parallel Graphs: The Brown–Hickman–Sokal–Wagner Conjecture with the Sharp Asymptotic Constant},
  year         = {2026},
  doi          = {10.5281/zenodo.25552281},
  url          = {https://doi.org/10.5281/zenodo.25552281}
}
```

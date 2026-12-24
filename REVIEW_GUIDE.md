# Review guide: Chromatic Roots of Bounded-Degree Series–Parallel Graphs: The Brown–Hickman–Sokal–Wagner Conjecture with the Sharp Asymptotic Constant

This guide is for human readers auditing the formalization on GitHub without installing Lean. The accompanying mathematical exposition is in [`RESEARCH_NOTE.pdf`](RESEARCH_NOTE.pdf).

- **Permanent archive (Zenodo Concept DOI):** [https://doi.org/10.5281/zenodo.25552281](https://doi.org/10.5281/zenodo.25552281)
- **Source problem:** [arXiv:math/0012033](https://arxiv.org/abs/math/0012033)
- **Pinned toolchain:** `leanprover/lean4:v4.36.0`, Mathlib `fc4f59e577fe`

## 1. The trusted specification

A single standalone specification file, [`Challenge.lean`](Challenge.lean), fixes what is proved. It imports only Mathlib submodules and contains the definitions, sanity anchors, and target theorem statement(s). **This is the only Lean file whose mathematical meaning a human reviewer needs to check; Lean's kernel and Comparator check everything else.**

| file | lines | SHA-256 |
|---|---:|---|
| [`Challenge.lean`](Challenge.lean) | 79 | `9d3e4888b50ac5ae82b0581ba6f9164336f7dca590ea91bd7dbfd53b636d3eca` |
| [`comparator.json`](comparator.json) | 6 | `97c085c60bb4ced2f68902f4d4d03b34cbd0b62c9d27bd3ace808aa8cad2c4e2` |

**Comparator verification contract (`comparator.json`):**

- **Target theorem(s):** `BHSWConj61.main_target`
- **Permitted axioms:** `propext, Quot.sound, Classical.choice`

### Verbatim `Challenge.lean`

```lean
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# BHSW Conjecture 6.1 / Sokal Conjecture 9.5'' for `K₄`-minor-free graphs (sharp constant)

Source: Brown–Hickman–Sokal–Wagner, *On the chromatic roots of generalized theta graphs*
(J. Combin. Theory Ser. B 83 (2001)), Conjecture 6.1, and Sokal, *Bounds on the complex zeros
of (di)chromatic polynomials and Potts-model partition functions* (2001), Conjecture 9.5'',
in the sharp-constant form of `PROBLEM_SPEC.md`, Target Statement, Part 1.

Statement formalized (Part 1, the headline result): for every integer `Δ ≥ 3` there is a unique
`ρ = ρ⋆_Δ ∈ (0,1)` solving `2ρ((1+ρ)/(1+ρ²))^(Δ-1) = 1+ρ`; it satisfies
`1/ρ < Δ - 1` and `1/ρ < (Δ-1)/W((Δ-1)/2)` (Lambert `W`, encoded as: for every `w > 0` with
`w e^w = (Δ-1)/2`); and for every finite simple `K₄`-minor-free graph `G` with maximum degree
`≤ Δ`, every complex chromatic root `q` satisfies `|q - 1| ≤ 1/ρ`; in particular
`Re q > Δ → χ_G(q) ≠ 0`.

Parts 2 (`𝒲_Δ({K_{Δ+1}-e})`) and 3 (subcubic SPQR brick reduction) of the spec are not part of
`main_target`.

Notation dictionary:
* `chromaticEval G q` — `χ_G(q) = ∑_{A ⊆ E(G)} (-1)^{|A|} q^{c(A)}` (Whitney's expansion; `c(A)`
  is the number of connected components of the spanning subgraph `(V, A)`), evaluated at `q : ℂ`.
* `HasK4Minor G` — `G` has `K₄` as a minor (four pairwise disjoint connected branch sets,
  pairwise joined by an edge of `G`).
* `rhoEq Δ ρ` — the defining equation of `ρ⋆_Δ`.
-/

@[expose] public section

namespace BHSWConj61

open Finset

/-- Number of connected components of the spanning subgraph `(V, A)` with edge set `A`. -/
noncomputable def numComponents {V : Type*} (A : Set (Sym2 V)) : ℕ :=
  Nat.card (SimpleGraph.fromEdgeSet A).ConnectedComponent

/-- The chromatic polynomial `χ_G` evaluated at `q : ℂ`, via Whitney's subset expansion
`χ_G(q) = ∑_{A ⊆ E(G)} (-1)^{|A|} q^{c(A)}`; at `q ∈ ℕ` it counts proper `q`-colourings. -/
noncomputable def chromaticEval {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (q : ℂ) : ℂ :=
  ∑ A ∈ G.edgeFinset.powerset, (-1 : ℂ) ^ A.card * q ^ numComponents (A : Set (Sym2 V))

/-- `G` has a `K₄` minor: there are four pairwise disjoint vertex sets (branch sets), each
inducing a connected (hence nonempty) subgraph of `G`, with every two of them joined by an edge
of `G`. -/
def HasK4Minor {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ B : Fin 4 → Set V,
    (∀ i, (G.induce (B i)).Connected) ∧
    (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
    (∀ i j, i ≠ j → ∃ u ∈ B i, ∃ v ∈ B j, G.Adj u v)

/-- The defining equation `2ρ((1+ρ)/(1+ρ²))^(Δ-1) = 1+ρ` of `ρ⋆_Δ`. -/
def rhoEq (Δ : ℕ) (ρ : ℝ) : Prop :=
  2 * ρ * ((1 + ρ) / (1 + ρ ^ 2)) ^ (Δ - 1) = 1 + ρ

/-- **Main target (Spec Part 1).** For every `Δ ≥ 3`, `ρ⋆_Δ` exists uniquely in `(0,1)`,
`1/ρ⋆_Δ < min(Δ-1, (Δ-1)/W((Δ-1)/2))`, and every chromatic root `q` of every finite simple
`K₄`-minor-free graph of maximum degree `≤ Δ` satisfies `|q-1| ≤ 1/ρ⋆_Δ`; in particular
`χ_G(q) ≠ 0` whenever `Re q > Δ`. -/
theorem main_target (Δ : ℕ) (hΔ : 3 ≤ Δ) :
    ∃ ρ : ℝ, (0 < ρ ∧ ρ < 1 ∧ rhoEq Δ ρ) ∧
      (∀ ρ' : ℝ, 0 < ρ' → ρ' < 1 → rhoEq Δ ρ' → ρ' = ρ) ∧
      1 / ρ < (Δ : ℝ) - 1 ∧
      (∀ w : ℝ, 0 < w → w * Real.exp w = ((Δ : ℝ) - 1) / 2 → 1 / ρ < ((Δ : ℝ) - 1) / w) ∧
      (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        ¬ HasK4Minor G → (∀ v, G.degree v ≤ Δ) →
          (∀ q : ℂ, chromaticEval G q = 0 → ‖q - 1‖ ≤ 1 / ρ) ∧
          (∀ q : ℂ, (Δ : ℝ) < q.re → chromaticEval G q ≠ 0)) := by
  sorry

end BHSWConj61
```

## 2. Dictionary to the paper and mechanization boundary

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

- **Formalized scope:** Lean formalizes Theorem A for chromatic polynomials (all edge weights -1): existence and uniqueness of ρ*_Δ in (0,1) (Lemma 2.3(1)), 1/ρ*_Δ < Δ - 1 (Lemma 2.3(2)), the Lambert-W inequality 1/ρ*_Δ < (Δ - 1)/W((Δ - 1)/2) (the inequality part of Lemma 2.3(3); its asymptotic evaluation is not formalized), χ_G(q) != 0 for |q - 1| > 1/ρ*_Δ for every finite simple K4-minor-free graph with maximum degree at most Δ, and the consequence χ_G(q) != 0 for Re q > Δ. Checked independently using only the standard axioms.
- **Mechanization boundary:** Mechanized in Lean (18 modules, sorry-free, standard axioms only): the chromatic case of Theorem A together with Lemma 2.3(1), Lemma 2.3(2), the Lambert-W inequality 1/ρ*_Δ < (Δ - 1)/W((Δ - 1)/2) of Lemma 2.3(3), and Consequence 1 (Re q > Δ). Informal only (proved in the Research Note, not machine-checked): the sharpness argument for the leading constant 1, namely the asymptotic evaluation (Δ - 1)/W((Δ - 1)/2) = (1 + o(1))Δ/ln Δ in Lemma 2.3(3) and the matching K_{2,k} lower bound quoted from Brown-Hickman-Sokal-Wagner, Corollary 5.2; Lemma 2.3(4)-(5) and Consequence 2, including the uniform bound with C = 2; the weighted version of Theorem A under (AF) or (W), Theorem A', Proposition S (Propositions 3.3 and 3.3'), Theorem B and Corollary B1, Remark 3.4, Theorem C (subcubic SPQR reduction), Theorem D (weighted Wheatstone bridge) with Corollary D1, and Theorem E (prisms and Möbius ladders) with Corollary E1.
- **Statement divergences from source paper:** (1) Only chromatic weights are formalized, so the target sets reduce to the point-plus-disc sets {1} ∪ closed disc of radius R_{a,b} and the antiferromagnetic stalk (Lemma 2.6) is not needed; the weighted statements (AF)/(W), Theorem A', Theorem B, Corollary B1, Propositions 3.3/3.3', Remark 3.4 and Theorems C-E are not formalized. (2) The radii are specialized to ρ = ρ*_Δ. (3) Instead of the series-parallel decomposition (SP) of Duffin, the Lean proof runs the master induction on a multigraph of effective edges and supplies the structural input by Dirac's theorem (a K4-minor-free graph with an edge has a vertex of degree at most 2). (4) Lean works with simple graphs; the paper allows multiple edges. (5) The Tribonacci value 1/ρ*_3 (Lemma 2.3(4)), Lemma 2.3(5), and the asymptotic evaluation in Lemma 2.3(3) are not formalized. (6) Citation: the docstring of Challenge.lean, which is kept byte-identical to the verified specification, attributes Conjecture 9.5" to Sokal's 2001 paper; the conjecture is stated in Sokal's 2005 survey, The multivariate Tutte polynomial (alias Potts model) for graphs and matroids, Surveys in Combinatorics 2005, arXiv:math/0503607, which is the reference used in the Research Note and in this metadata.

## 3. Proof architecture and module map

Section 1 introduces the transmissivity t_F(q) of a 2-terminal graph and proves the Fourier/flow substitution lemma, from which the edge, series, parallel and closing laws follow. Section 2 is the analytic core: the Royle-Sokal parallel majorant P_ρ and its Möbius linearization Φ_ρ, a Cauchy-Schwarz log-convexity inequality for P_ρ, the threshold ρ*_Δ, and geometric-mean radii R_{a,b} = sqrt(r_a r_b) graded by both terminal degrees. Section 3 runs one master induction over series-parallel expressions, proving Theorems A, A' and B and the weighted sharpness (Proposition S), and shows by rings of K_{2,k-1} that K_{2,k} is not extremal. Section 4 reduces the subcubic case of Sokal's Conjecture 9.5" to 3-connected cubic bricks via SPQR trees. Section 5 verifies the brick condition for K4 (the Wheatstone bridge); Section 6 proves the chromatic brick bound |t_{B-e}| < 3/2 for prisms and Möbius ladders, which gives the half-plane statement for series-parallel compositions of these bricks.

Total Lean source: **19 modules** (**3,484 lines**).

| module | lines | key declarations / role |
|---|---:|---|
| [`BhswDefs.lean`](BhswDefs.lean) | 71 | BhswDefs: verbatim definitions of the target statement — `numComponents` (L49), `chromaticEval` (L54), `HasK4Minor` (L61), `rhoEq` (L68) |
| [`Challenge.lean`](Challenge.lean) | 79 | BHSW Conjecture 6.1 / Sokal Conjecture 9.5'' for `K₄`-minor-free graphs (sharp constant) — `numComponents` (L42), `chromaticEval` (L47), `HasK4Minor` (L54), `rhoEq` (L61), `main_target` (L68) |
| [`ComplexSteps.lean`](ComplexSteps.lean) | 151 | ComplexSteps: the target sets and the steps of the master induction (Lemma 2.1(1), — `InTarget` (L28), `InTarget.symm` (L30), `norm_tpar_le` (L36), `InTarget.norm_le` (L71), `InTarget.one_sub_ne` (L78), `inTarget_series` (L93), +2 more |
| [`ComponentMoves.lean`](ComponentMoves.lean) | 130 | ComponentMoves: component counts under pendant and series moves — `numComponents_insert_isolated` (L25), `numComponents_insert_series` (L69) |
| [`Components.lean`](Components.lean) | 71 | Components: counting colourings constant on an edge set — `natCard_constMaps` (L25), `numComponents_empty` (L60) |
| [`Contract.lean`](Contract.lean) | 264 | Contract: degrees and edge counts under contraction and deletion — `neighborFinset_contract_self` (L24), `degree_contract_removed` (L41), `degree_contract_other` (L48), `card_edgeFinset_contract_lt` (L110), `degree_isolate_self` (L158), `degree_isolate_other` (L165), +4 more |
| [`Dirac.lean`](Dirac.lean) | 350 | Dirac: `K₄`-minor-free graphs have a vertex of degree `1` or `2` — `hasK4Minor_of_degrees` (L327), `exists_low_degree` (L340) |
| [`Majorant.lean`](Majorant.lean) | 266 | Majorant: Möbius linearisation and log-convexity of the parallel majorant (Lemmas 2.1–2.2) — `Phi` (L28), `PhiInv` (L31), `Pmaj` (L34), `Xr` (L37), `Yr` (L40), `one_le_Phi` (L47), +17 more |
| [`MasterInduction.lean`](MasterInduction.lean) | 239 | MasterInduction: nonvanishing of the partition function (Proposition 3.1 + Lemma 3.2) — `ZE_ne_zero` (L30) |
| [`Minor.lean`](Minor.lean) | 172 | Minor: `K₄` minors under deletion and contraction — `contract` (L27), `isolate` (L37), `deleteEdge` (L43), `isolate_le` (L60), `deleteEdge_le` (L62), `HasK4Minor.mono` (L65), +2 more |
| [`Multigraph.lean`](Multigraph.lean) | 163 | Multigraph: certified 2-terminal edges, loads and the underlying simple graph — `TEdge` (L30), `ends` (L42), `flip` (L45), `loadAt` (L56), `load` (L59), `under` (L62), +12 more |
| [`Potts.lean`](Potts.lean) | 300 | Potts: the multivariate partition function of a weighted multigraph and its reductions — `Zm` (L32), `Zm_zero` (L90), `Zm_map` (L98), `Zm_congr` (L109), `Zm_parallel` (L124), `Zm_pendant` (L155), +2 more |
| [`Radii.lean`](Radii.lean) | 268 | Radii: geometric-mean radii at the threshold (Definition 2.4, Lemma 2.5) — `Thr` (L28), `Thr.of_rhoEq` (L35), `rad` (L44), `Rad` (L47), `Rad_comm` (L49), `rad_one` (L74), +11 more |
| [`Reductions.lean`](Reductions.lean) | 220 | Reductions: one step of the master induction (Proposition 3.1, Lemma 3.2) — `q_ne_zero_of` (L29), `q_ne_one_of` (L35), `norm_alphaOf_lt` (L41), `reduce_pendant` (L51), `reduce_parallel` (L68), `reduce_series` (L155) |
| [`Solution.lean`](Solution.lean) | 57 | Solution: BHSW Conjecture 6.1 and Sokal's Conjecture 9.5'' for `K₄`-minor-free graphs — `main_target` (L36) |
| [`TheoremA.lean`](TheoremA.lean) | 103 | TheoremA: the zero-free region for bounded-degree `K₄`-minor-free graphs (Theorem A) — `chromEdge` (L21), `chromaticEval_ne_zero` (L52) |
| [`Threshold.lean`](Threshold.lean) | 295 | Threshold: existence, uniqueness and sign pattern of `ρ⋆_Δ` (Lemma 2.3(1)) — `psi` (L25), `rhoEq_iff_psi_eq_zero` (L29), `psi_strictConcaveOn` (L158), `exists_unique_rho` (L177), `lt_rho_of_psi_neg` (L269) |
| [`ThresholdBounds.lean`](ThresholdBounds.lean) | 139 | ThresholdBounds: upper bounds for `1/ρ⋆_Δ` (Lemma 2.3(2),(3)) — `inv_rho_lt` (L24), `inv_rho_lt_lambert` (L87) |
| [`Weights.lean`](Weights.lean) | 146 | Weights: transmissivity versus edge weight (Corollary 1.2) — `alphaOf` (L25), `wt` (L28), `tpar` (L31), `norm_alphaOf` (L36), `wt_one` (L41), `q_add_wt` (L52), +7 more |

## 4. Verification checks and anti-cheating scan

- **Static forbidden-token scan:** `files=19 violations=0` (strips Lean comments and string literals, then rejects `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, `partial def`, `csimp`, `skipKernelTC`, `Lean.Elab`, `Lean.Meta`, `IO.`, and `unsafeCast`; `Challenge.lean` target stubs exempt from `sorry` only).
- **Kernel & Comparator replay:** Verified with `lake build`, `leanchecker`, and `lake comparator --paranoid` against `comparator.json`.
- **CI mechanical preflight:** [`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml) runs Palomar's independent verification workflow on pushes to `main`.
- **Pinned Lake packages (`lake-manifest.json`):** `mathlib` (`fc4f59e577`), `plausible` (`054b228ce0`), `LeanSearchClient` (`4fb58e749e`), `importGraph` (`8370c640af`), `proofwidgets` (`2f0f3520da`), `aesop` (`66ff77cf0c`), `Qq` (`ff055a2fcc`), `batteries` (`b4b25a3886`), `Cli` (`50810f72af`)

## 5. Trust base and axioms

**Trusted:**
- The Lean `v4.36.0` kernel.
- Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and its dependencies pinned in `lake-manifest.json`.
- [`Challenge.lean`](Challenge.lean) and the Mathlib definitions it references.

**Not trusted:** All proof modules (`Solution.lean` and helper modules) are compiled from source and checked by Lean's kernel.

Every verified theorem depends only on Lean's three standard axioms: `propext` (propositional extensionality), `Classical.choice` (axiom of choice), and `Quot.sound` (soundness of quotient types). There is no `sorry`, no `native_decide`, and no custom axiom in any proof module (`Defs.lean`, `Solution.lean`, and helper modules); `Challenge.lean` uses `sorry` stubs by design as the problem specification.

To inspect the axioms locally after `lake build`:

```bash
lake env lean --stdin <<< $'import Solution\n#print axioms BHSWConj61.main_target'
```

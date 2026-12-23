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

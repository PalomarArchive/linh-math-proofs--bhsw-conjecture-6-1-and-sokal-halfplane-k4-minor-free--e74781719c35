module

public import BhswDefs
public import Threshold
public import ThresholdBounds
public import TheoremA

/-!
# Solution: BHSW Conjecture 6.1 and Sokal's Conjecture 9.5'' for `K₄`-minor-free graphs

Assembly of `main_target` (Theorem A of the source paper, chromatic case, with Lemma 2.3):
* `exists_unique_rho` (Lemma 2.3(1)): `ρ⋆_Δ` exists uniquely in `(0,1)`;
* `inv_rho_lt`, `inv_rho_lt_lambert` (Lemma 2.3(2),(3)):
  `1/ρ⋆_Δ < min(Δ-1, (Δ-1)/W((Δ-1)/2))`;
* `chromaticEval_ne_zero` (Theorem A): `χ_G(q) ≠ 0` for `|q-1| > 1/ρ⋆_Δ`;
* Consequence 1: `Re q > Δ` gives `|q-1| ≥ Re(q-1) > Δ-1 > 1/ρ⋆_Δ`.

Module map (paper section → module):
* §1 Potts partition function, series/parallel/pendant laws, Corollary 1.2 → `Components`,
  `ComponentMoves`, `Potts`, `Weights`;
* §2 analytic core (Lemmas 2.1–2.3, 2.5; Definitions 2.4, 2.7) → `Majorant`, `Threshold`,
  `ThresholdBounds`, `Radii`, `ComplexSteps`;
* §3 master induction (Proposition 3.1, Lemma 3.2, proof of Theorem A) → `Multigraph`,
  `Reductions`, `MasterInduction`, `TheoremA`; the structural input (SP) is supplied by
  Dirac's theorem (`Minor`, `Contract`, `Dirac`).
-/

@[expose] public section

namespace BHSWConj61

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
  obtain ⟨ρ, hρ, huniq⟩ := exists_unique_rho hΔ
  have hlt := inv_rho_lt hΔ hρ
  refine ⟨ρ, hρ, huniq, hlt, inv_rho_lt_lambert hΔ hρ, ?_⟩
  intro V _ _ G _ hK4 hdeg
  refine ⟨fun q hq0 => ?_, fun q hre => ?_⟩
  · by_contra hcon
    exact chromaticEval_ne_zero hΔ hρ G hK4 hdeg q (lt_of_not_ge hcon) hq0
  · apply chromaticEval_ne_zero hΔ hρ G hK4 hdeg q
    have h1 : (q - 1).re ≤ ‖q - 1‖ := Complex.re_le_norm _
    have h2 : (q - 1).re = q.re - 1 := by simp
    linarith

end BHSWConj61

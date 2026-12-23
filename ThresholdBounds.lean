module

public import Threshold
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# ThresholdBounds: upper bounds for `1/ρ⋆_Δ` (Lemma 2.3(2),(3))

* Lemma 2.3(2): `1/ρ⋆_Δ < Δ - 1`, because `ψ_Δ(1/(Δ-1)) < 0`
  (direct check `(6/5)² < 3/2`, `(6/5)³ < 2`, `(20/17)⁴ < 5/2` for `Δ = 3,4,5`, and for `Δ ≥ 6`
  `X^(Δ-1) < (1 + 1/(Δ-1))^(Δ-1) < e < 3 ≤ Δ/2` where `X = (1+ρ₀)/(1+ρ₀²)`, `Y = Δ/2`).
* Lemma 2.3(3): if `w > 0` and `w e^w = (Δ-1)/2` (i.e. `w = W((Δ-1)/2)`), then
  `1/ρ⋆_Δ < (Δ-1)/w`, because with `ρ₁ = w/(Δ-1) ∈ (0,1/2)`,
  `ψ_Δ(ρ₁) < ln(2ρ₁) + (Δ-1)ρ₁ = ln(w/((Δ-1)/2)) + w = 0`.
-/

@[expose] public section

namespace BHSWConj61

/-- **Lemma 2.3(2).** `1/ρ⋆_Δ < Δ - 1`. -/
theorem inv_rho_lt {Δ : ℕ} (hΔ : 3 ≤ Δ) {ρ : ℝ} (hρ : 0 < ρ ∧ ρ < 1 ∧ rhoEq Δ ρ) :
    1 / ρ < (Δ : ℝ) - 1 := by
  have hΔ_real : (3 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
  have hΔ1_pos : (0 : ℝ) < (Δ : ℝ) - 1 := by linarith
  let ρ₀ : ℝ := 1 / ((Δ : ℝ) - 1)
  have hρ₀_pos : 0 < ρ₀ := by positivity
  have hρ₀_lt_one : ρ₀ < 1 := by
    rw [div_lt_one hΔ1_pos]
    linarith
  have hψ : psi Δ ρ₀ < 0 := by
    have h1p : 0 < 1 + ρ₀ := by linarith
    have h1p2 : 0 < 1 + ρ₀ ^ 2 := by positivity
    have hnum_pos : 0 < 2 * ρ₀ / (1 + ρ₀) := by positivity
    have hX_pos : 0 < (1 + ρ₀) / (1 + ρ₀ ^ 2) := by positivity
    by_cases hbig : 6 ≤ Δ
    · have hΔ6 : (6 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hbig
      have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := by linarith
      have h2ρ : 2 * ρ₀ / (1 + ρ₀) = 2 / (Δ : ℝ) := by
        dsimp only [ρ₀]
        field_simp
        ring
      have hX_lt : (1 + ρ₀) / (1 + ρ₀ ^ 2) < 1 + ρ₀ := by
        rw [div_lt_iff₀ h1p2]
        nlinarith [sq_pos_of_pos hρ₀_pos]
      have hlogX_lt : Real.log ((1 + ρ₀) / (1 + ρ₀ ^ 2)) < ρ₀ :=
        lt_of_lt_of_le (Real.log_lt_log hX_pos hX_lt) (by
          simpa using Real.log_le_sub_one_of_pos h1p)
      have hterm_lt : ((Δ : ℝ) - 1) * Real.log ((1 + ρ₀) / (1 + ρ₀ ^ 2)) < 1 := by
        calc ((Δ : ℝ) - 1) * Real.log ((1 + ρ₀) / (1 + ρ₀ ^ 2))
            < ((Δ : ℝ) - 1) * ρ₀ := mul_lt_mul_of_pos_left hlogX_lt hΔ1_pos
          _ = 1 := by dsimp only [ρ₀]; field_simp
      have h2e_lt : 2 * Real.exp 1 / (Δ : ℝ) < 1 := by
        rw [div_lt_one hΔ_pos]
        linarith [Real.exp_one_lt_d9]
      calc psi Δ ρ₀
          = Real.log (2 / (Δ : ℝ)) + ((Δ : ℝ) - 1) * Real.log ((1 + ρ₀) / (1 + ρ₀ ^ 2)) := by
            simp only [psi, h2ρ]
        _ < Real.log (2 / (Δ : ℝ)) + 1 := by linarith
        _ = Real.log (2 / (Δ : ℝ)) + Real.log (Real.exp 1) := by rw [Real.log_exp]
        _ = Real.log (2 / (Δ : ℝ) * Real.exp 1) := by
            rw [← Real.log_mul (by positivity) (Real.exp_pos 1).ne']
        _ = Real.log (2 * Real.exp 1 / (Δ : ℝ)) := by congr 1; ring
        _ < Real.log 1 := Real.log_lt_log (by positivity) h2e_lt
        _ = 0 := Real.log_one
    · have hcases : Δ = 3 ∨ Δ = 4 ∨ Δ = 5 := by omega
      have hpsi_eq : psi Δ ρ₀ =
          Real.log (2 * ρ₀ / (1 + ρ₀) * ((1 + ρ₀) / (1 + ρ₀ ^ 2)) ^ (Δ - 1)) := by
        have hcast : ((Δ : ℝ) - 1) = ((Δ - 1 : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega : 1 ≤ Δ), Nat.cast_one]
        simp only [psi, hcast]
        rw [← Real.log_pow, ← Real.log_mul hnum_pos.ne' (pow_pos hX_pos _).ne']
      rw [hpsi_eq]
      rw [← Real.log_one]
      apply Real.log_lt_log (by positivity)
      rcases hcases with rfl | rfl | rfl <;> (dsimp only [ρ₀]; norm_num)
  have hlt : ρ₀ < ρ := lt_rho_of_psi_neg hΔ hρ hρ₀_pos hρ₀_lt_one hψ
  have hρ_pos : 0 < ρ := hρ.1
  rw [div_lt_iff₀ hρ_pos]
  dsimp only [ρ₀] at hlt
  have hmul : 1 < ρ * ((Δ : ℝ) - 1) := (div_lt_iff₀ hΔ1_pos).mp hlt
  linarith

/-- **Lemma 2.3(3).** `1/ρ⋆_Δ < (Δ-1)/W((Δ-1)/2)`. -/
theorem inv_rho_lt_lambert {Δ : ℕ} (hΔ : 3 ≤ Δ) {ρ : ℝ} (hρ : 0 < ρ ∧ ρ < 1 ∧ rhoEq Δ ρ) :
    ∀ w : ℝ, 0 < w → w * Real.exp w = ((Δ : ℝ) - 1) / 2 → 1 / ρ < ((Δ : ℝ) - 1) / w := by
  intro w hw heq
  have hΔ_real : (3 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
  have hΔ1_pos : (0 : ℝ) < (Δ : ℝ) - 1 := by linarith
  let ρ₁ : ℝ := w / ((Δ : ℝ) - 1)
  have hρ₁_pos : 0 < ρ₁ := by positivity
  have hw_lt : w < ((Δ : ℝ) - 1) / 2 := by
    have hexp_gt : 1 < Real.exp w := Real.one_lt_exp_iff.mpr hw
    nlinarith
  have hρ₁_lt_one : ρ₁ < 1 := by
    rw [div_lt_one hΔ1_pos]
    linarith
  have hψ : psi Δ ρ₁ < 0 := by
    have h1p : 0 < 1 + ρ₁ := by linarith
    have h1p2 : 0 < 1 + ρ₁ ^ 2 := by positivity
    have hnum_pos : 0 < 2 * ρ₁ / (1 + ρ₁) := by positivity
    have hX_pos : 0 < (1 + ρ₁) / (1 + ρ₁ ^ 2) := by positivity
    have hnum_lt : 2 * ρ₁ / (1 + ρ₁) < 2 * ρ₁ := by
      rw [div_lt_iff₀ h1p]
      nlinarith
    have hlog_num_lt : Real.log (2 * ρ₁ / (1 + ρ₁)) < Real.log (2 * ρ₁) :=
      Real.log_lt_log hnum_pos hnum_lt
    have hX_le : (1 + ρ₁) / (1 + ρ₁ ^ 2) ≤ 1 + ρ₁ := by
      rw [div_le_iff₀ h1p2]
      nlinarith [sq_nonneg ρ₁]
    have hlogX_le : Real.log ((1 + ρ₁) / (1 + ρ₁ ^ 2)) ≤ ρ₁ :=
      le_trans (Real.log_le_log hX_pos hX_le) (by
        simpa using Real.log_le_sub_one_of_pos h1p)
    have hterm_le : ((Δ : ℝ) - 1) * Real.log ((1 + ρ₁) / (1 + ρ₁ ^ 2)) ≤ w := by
      calc ((Δ : ℝ) - 1) * Real.log ((1 + ρ₁) / (1 + ρ₁ ^ 2))
          ≤ ((Δ : ℝ) - 1) * ρ₁ := mul_le_mul_of_nonneg_left hlogX_le hΔ1_pos.le
        _ = w := by dsimp only [ρ₁]; field_simp
    have hprod_eq : 2 * ρ₁ * Real.exp w = 1 := by
      dsimp only [ρ₁]
      field_simp
      linarith
    calc psi Δ ρ₁
        = Real.log (2 * ρ₁ / (1 + ρ₁)) + ((Δ : ℝ) - 1) * Real.log ((1 + ρ₁) / (1 + ρ₁ ^ 2)) := rfl
      _ < Real.log (2 * ρ₁) + w := by linarith
      _ = Real.log (2 * ρ₁) + Real.log (Real.exp w) := by rw [Real.log_exp]
      _ = Real.log (2 * ρ₁ * Real.exp w) := by
          rw [← Real.log_mul (by positivity) (Real.exp_pos w).ne']
      _ = Real.log 1 := by rw [hprod_eq]
      _ = 0 := Real.log_one
  have hlt : ρ₁ < ρ := lt_rho_of_psi_neg hΔ hρ hρ₁_pos hρ₁_lt_one hψ
  have hρ_pos : 0 < ρ := hρ.1
  rw [div_lt_div_iff₀ hρ_pos hw]
  dsimp only [ρ₁] at hlt
  have hmul : w < ρ * ((Δ : ℝ) - 1) := (div_lt_iff₀ hΔ1_pos).mp hlt
  linarith

end BHSWConj61

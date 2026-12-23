module

public import BhswDefs
public import Mathlib.Analysis.Complex.Basic

/-!
# Weights: transmissivity versus edge weight (Corollary 1.2)

For `q ∈ ℂ \ {0,1}` put `α = α_q = -1/(q-1)`. A 2-terminal graph (in particular an effective
edge) with transmissivity `t` has effective Potts weight
`v(t) = qαt/(1-αt)` (inverse of `t(v) = -(q-1)v/(q+v)`, Corollary 1.2(1),(5)), so that
`q + v(t) = q/(1-αt)` and `αt = v/(q+v)`; a chromatic edge has `t = 1`, `v = -1`.

The series law `t = αt₁t₂` and the parallel law
`t₁ ∥ t₂ = (t₁+t₂-(1+α)t₁t₂)/(1-αt₁t₂)` (Corollary 1.2(2),(3)) correspond to the classical
weight reductions `v = v₁v₂/(q+v₁+v₂)` and `1+v = (1+v₁)(1+v₂)`; the closing identity
`q + (v₁+v₂+v₁v₂) = (1-αt₁t₂) q/((1-αt₁)(1-αt₂))` is Corollary 1.2(3),(4).
-/

@[expose] public section

namespace BHSWConj61

/-- `α_q = -1/(q-1)`. -/
noncomputable def alphaOf (q : ℂ) : ℂ := -1 / (q - 1)

/-- Effective Potts weight of transmissivity `t`: `v(t) = qαt/(1-αt)`. -/
noncomputable def wt (q t : ℂ) : ℂ := q * alphaOf q * t / (1 - alphaOf q * t)

/-- Parallel law for transmissivities: `(t₁+t₂-(1+α)t₁t₂)/(1-αt₁t₂)`. -/
noncomputable def tpar (α t₁ t₂ : ℂ) : ℂ := (t₁ + t₂ - (1 + α) * t₁ * t₂) / (1 - α * t₁ * t₂)

section
variable {q : ℂ}

theorem norm_alphaOf (q : ℂ) : ‖alphaOf q‖ = 1 / ‖q - 1‖ := by
  unfold alphaOf
  rw [norm_div, norm_neg, norm_one]

/-- A chromatic edge (`t = 1`) has weight `-1`. -/
theorem wt_one (hq0 : q ≠ 0) (hq1 : q ≠ 1) : wt q 1 = -1 := by
  have hq1' : q - 1 ≠ 0 := sub_ne_zero.mpr hq1
  have hden : 1 - alphaOf q * 1 = q / (q - 1) := by
    unfold alphaOf
    field_simp [hq1']
    ring
  unfold wt
  rw [hden]
  unfold alphaOf
  field_simp [hq0, hq1']

theorem q_add_wt {t : ℂ} (h : 1 - alphaOf q * t ≠ 0) : q + wt q t = q / (1 - alphaOf q * t) := by
  unfold wt
  field_simp [h]
  ring

theorem q_add_wt_ne_zero (hq0 : q ≠ 0) {t : ℂ} (h : 1 - alphaOf q * t ≠ 0) : q + wt q t ≠ 0 := by
  rw [q_add_wt h]
  exact div_ne_zero hq0 h

private lemma one_add_wt (hq1 : q ≠ 1) {t : ℂ} (h : 1 - alphaOf q * t ≠ 0) :
    1 + wt q t = (1 - t) / (1 - alphaOf q * t) := by
  have hq1' : q - 1 ≠ 0 := sub_ne_zero.mpr hq1
  have hα : q * alphaOf q = alphaOf q - 1 := by
    unfold alphaOf
    field_simp [hq1']
    ring
  unfold wt
  field_simp [h]
  linear_combination t * hα

private lemma one_sub_tpar {α t₁ t₂ : ℂ} (h : 1 - α * t₁ * t₂ ≠ 0) :
    1 - tpar α t₁ t₂ = (1 - t₁) * (1 - t₂) / (1 - α * t₁ * t₂) := by
  unfold tpar
  rw [one_sub_div h]
  congr 1
  ring

/-- `tpar α t 1 = 1`: a chromatic edge in parallel forces transmissivity `1`. -/
theorem tpar_one_right {α t : ℂ} (h : 1 - α * t ≠ 0) : tpar α t 1 = 1 := by
  unfold tpar
  have h' : 1 - α * t * 1 ≠ 0 := by simpa using h
  rw [div_eq_one_iff_eq h']
  ring

theorem tpar_one_left {α t : ℂ} (h : 1 - α * t ≠ 0) : tpar α 1 t = 1 := by
  unfold tpar
  have h' : 1 - α * 1 * t ≠ 0 := by simpa using h
  rw [div_eq_one_iff_eq h']
  ring

/-- `1 - α(t₁ ∥ t₂) = (1-αt₁)(1-αt₂)/(1-αt₁t₂)` (Corollary 1.2(3)). -/
theorem one_sub_alpha_tpar {α t₁ t₂ : ℂ} (h : 1 - α * t₁ * t₂ ≠ 0) :
    1 - α * tpar α t₁ t₂ = (1 - α * t₁) * (1 - α * t₂) / (1 - α * t₁ * t₂) := by
  unfold tpar
  field_simp [h]
  ring

/-- **Parallel law (Corollary 1.2(3)).** `1 + v(t₁∥t₂) = (1+v(t₁))(1+v(t₂))`. -/
theorem wt_tpar (hq0 : q ≠ 0) (hq1 : q ≠ 1) {t₁ t₂ : ℂ} (h₁ : 1 - alphaOf q * t₁ ≠ 0)
    (h₂ : 1 - alphaOf q * t₂ ≠ 0) (h₁₂ : 1 - alphaOf q * t₁ * t₂ ≠ 0) :
    wt q (tpar (alphaOf q) t₁ t₂) = wt q t₁ + wt q t₂ + wt q t₁ * wt q t₂ := by
  have _ := hq0
  have hpar_den : 1 - alphaOf q * tpar (alphaOf q) t₁ t₂ ≠ 0 := by
    rw [one_sub_alpha_tpar h₁₂]
    exact div_ne_zero (mul_ne_zero h₁ h₂) h₁₂
  have hprod : 1 + wt q (tpar (alphaOf q) t₁ t₂) = (1 + wt q t₁) * (1 + wt q t₂) := by
    rw [one_add_wt hq1 hpar_den, one_add_wt hq1 h₁, one_add_wt hq1 h₂,
      one_sub_tpar h₁₂, one_sub_alpha_tpar h₁₂, div_div_div_cancel_right₀ h₁₂, div_mul_div_comm]
  linear_combination hprod

/-- **Closing (Corollary 1.2(3),(4)).** The merged weight `v₁+v₂+v₁v₂` has `q+v ≠ 0`
whenever `1-αt₁t₂ ≠ 0`. -/
theorem q_add_wt_par_ne_zero (hq0 : q ≠ 0) (hq1 : q ≠ 1) {t₁ t₂ : ℂ}
    (h₁ : 1 - alphaOf q * t₁ ≠ 0) (h₂ : 1 - alphaOf q * t₂ ≠ 0)
    (h₁₂ : 1 - alphaOf q * t₁ * t₂ ≠ 0) :
    q + (wt q t₁ + wt q t₂ + wt q t₁ * wt q t₂) ≠ 0 := by
  rw [← wt_tpar hq0 hq1 h₁ h₂ h₁₂]
  apply q_add_wt_ne_zero hq0
  rw [one_sub_alpha_tpar h₁₂]
  exact div_ne_zero (mul_ne_zero h₁ h₂) h₁₂

/-- **Series law (Corollary 1.2(2)).** `q+v₁+v₂ = q(1-α²t₁t₂)/((1-αt₁)(1-αt₂)) ≠ 0` and
`(q+v₁+v₂) v(αt₁t₂) = v₁v₂`. -/
theorem series_wt (hq0 : q ≠ 0) (hq1 : q ≠ 1) {t₁ t₂ : ℂ} (h₁ : 1 - alphaOf q * t₁ ≠ 0)
    (h₂ : 1 - alphaOf q * t₂ ≠ 0) (h₁₂ : 1 - alphaOf q * (alphaOf q * t₁ * t₂) ≠ 0) :
    q + wt q t₁ + wt q t₂ ≠ 0 ∧
      (q + wt q t₁ + wt q t₂) * wt q (alphaOf q * t₁ * t₂) = wt q t₁ * wt q t₂ := by
  have _ := hq1
  have hsum : q + wt q t₁ + wt q t₂ =
      q * (1 - alphaOf q * (alphaOf q * t₁ * t₂)) / ((1 - alphaOf q * t₁) * (1 - alphaOf q * t₂)) := by
    unfold wt
    field_simp [h₁, h₂]
    ring
  refine ⟨?_, ?_⟩
  · rw [hsum]
    exact div_ne_zero (mul_ne_zero hq0 h₁₂) (mul_ne_zero h₁ h₂)
  · rw [hsum]
    unfold wt
    rw [div_mul_div_comm, div_mul_div_comm, div_eq_div_iff
      (mul_ne_zero (mul_ne_zero h₁ h₂) h₁₂) (mul_ne_zero h₁ h₂)]
    ring

end

end BHSWConj61

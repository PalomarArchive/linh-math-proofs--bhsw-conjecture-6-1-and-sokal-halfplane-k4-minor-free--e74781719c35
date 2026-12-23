module

public import BhswDefs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Majorant: Möbius linearisation and log-convexity of the parallel majorant (Lemmas 2.1–2.2)

Fix `ρ ∈ (0,1)`. We define
* `Φ_ρ(r) = (1+r)/(1+ρr)` and its inverse `Φ_ρ⁻¹(Z) = (Z-1)/(1-ρZ)`;
* the parallel majorant `P_ρ(r₁,r₂) = (r₁+r₂+(1+ρ)r₁r₂)/(1-ρr₁r₂)` (Royle–Sokal);
* `X_ρ = Φ_ρ(ρ) = (1+ρ)/(1+ρ²)` and `Y_ρ = Φ_ρ(1/ρ) = (1+ρ)/(2ρ)`.

Main facts:
* Lemma 2.1(2): `Φ_ρ` is a strictly increasing bijection `[0,∞) → [1,1/ρ)`.
* Lemma 2.1(3): `ρr₁r₂ < 1 ↔ Φ_ρ(r₁)Φ_ρ(r₂) < 1/ρ`, and then `Φ_ρ(P_ρ(r₁,r₂)) = Φ_ρ(r₁)Φ_ρ(r₂)`,
  via `1/ρ - Φ_ρ(r₁)Φ_ρ(r₂) = (1-ρ)(1-ρr₁r₂)/(ρ(1+ρr₁)(1+ρr₂))`.
* Lemma 2.1(4): `1 < X_ρ < Y_ρ < 1/ρ`, `Φ_ρ⁻¹(X_ρ) = ρ`, `Φ_ρ⁻¹(Y_ρ) = 1/ρ`, `X_ρY_ρ < 1/ρ`.
* Lemma 2.2 (Cauchy–Schwarz): `P_ρ(√(xy), √(zw)) ≤ √(P_ρ(x,z) P_ρ(y,w))`.
-/

@[expose] public section

namespace BHSWConj61

/-- `Φ_ρ(r) = (1+r)/(1+ρr)`. -/
noncomputable def Phi (ρ r : ℝ) : ℝ := (1 + r) / (1 + ρ * r)

/-- `Φ_ρ⁻¹(Z) = (Z-1)/(1-ρZ)`. -/
noncomputable def PhiInv (ρ Z : ℝ) : ℝ := (Z - 1) / (1 - ρ * Z)

/-- The parallel majorant `P_ρ(r₁,r₂) = (r₁+r₂+(1+ρ)r₁r₂)/(1-ρr₁r₂)`. -/
noncomputable def Pmaj (ρ r₁ r₂ : ℝ) : ℝ := (r₁ + r₂ + (1 + ρ) * r₁ * r₂) / (1 - ρ * r₁ * r₂)

/-- `X_ρ = Φ_ρ(ρ) = (1+ρ)/(1+ρ²)`. -/
noncomputable def Xr (ρ : ℝ) : ℝ := (1 + ρ) / (1 + ρ ^ 2)

/-- `Y_ρ = Φ_ρ(1/ρ) = (1+ρ)/(2ρ)`. -/
noncomputable def Yr (ρ : ℝ) : ℝ := (1 + ρ) / (2 * ρ)

section
variable {ρ : ℝ}

/-! ## Lemma 2.1(2): `Φ_ρ` and its inverse -/

theorem one_le_Phi (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {r : ℝ} (hr : 0 ≤ r) : 1 ≤ Phi ρ r := by
  unfold Phi
  rw [le_div_iff₀ (by positivity)]
  nlinarith

theorem Phi_lt_inv (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {r : ℝ} (hr : 0 ≤ r) : Phi ρ r < 1 / ρ := by
  unfold Phi
  rw [div_lt_div_iff₀ (by positivity) hρ0]
  linarith

theorem PhiInv_nonneg (hρ0 : 0 < ρ) {Z : ℝ} (h1 : 1 ≤ Z) (h2 : Z < 1 / ρ) : 0 ≤ PhiInv ρ Z := by
  unfold PhiInv
  rw [lt_div_iff₀ hρ0] at h2
  apply div_nonneg <;> linarith

theorem Phi_PhiInv (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {Z : ℝ} (h2 : Z < 1 / ρ) : Phi ρ (PhiInv ρ Z) = Z := by
  rw [lt_div_iff₀ hρ0] at h2
  have hden : 1 - ρ * Z ≠ 0 := by linarith
  have h1ρ : 1 - ρ ≠ 0 := by linarith
  unfold Phi PhiInv
  have hnum : 1 + (Z - 1) / (1 - ρ * Z) = Z * (1 - ρ) / (1 - ρ * Z) := by
    rw [add_div' _ _ _ hden]; congr 1; ring
  have hden' : 1 + ρ * ((Z - 1) / (1 - ρ * Z)) = (1 - ρ) / (1 - ρ * Z) := by
    rw [← mul_div_assoc, add_div' _ _ _ hden]; congr 1; ring
  rw [hnum, hden', div_div_div_cancel_right₀ hden, mul_div_cancel_right₀ Z h1ρ]

theorem PhiInv_Phi (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {r : ℝ} (hr : 0 ≤ r) : PhiInv ρ (Phi ρ r) = r := by
  have hden : 1 + ρ * r ≠ 0 := by positivity
  have h1ρ : 1 - ρ ≠ 0 := by linarith
  unfold Phi PhiInv
  have hnum : (1 + r) / (1 + ρ * r) - 1 = r * (1 - ρ) / (1 + ρ * r) := by
    rw [div_sub_one hden]; congr 1; ring
  have hden' : 1 - ρ * ((1 + r) / (1 + ρ * r)) = (1 - ρ) / (1 + ρ * r) := by
    rw [← mul_div_assoc, sub_div' hden]; congr 1; ring
  rw [hnum, hden', div_div_div_cancel_right₀ hden, mul_div_cancel_right₀ r h1ρ]

/-- `Φ_ρ⁻¹` is monotone on `[1, 1/ρ)`. -/
theorem PhiInv_le_PhiInv (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {Z₁ Z₂ : ℝ} (h1 : 1 ≤ Z₁) (h12 : Z₁ ≤ Z₂)
    (h2 : Z₂ < 1 / ρ) : PhiInv ρ Z₁ ≤ PhiInv ρ Z₂ := by
  rw [lt_div_iff₀ hρ0] at h2
  have hd1 : 0 < 1 - ρ * Z₁ := by nlinarith
  have hd2 : 0 < 1 - ρ * Z₂ := by nlinarith
  unfold PhiInv
  rw [div_le_div_iff₀ hd1 hd2]
  nlinarith [h1]

/-- `Φ_ρ⁻¹` is strictly monotone on `[1, 1/ρ)`. -/
theorem PhiInv_lt_PhiInv (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {Z₁ Z₂ : ℝ} (h1 : 1 ≤ Z₁) (h12 : Z₁ < Z₂)
    (h2 : Z₂ < 1 / ρ) : PhiInv ρ Z₁ < PhiInv ρ Z₂ := by
  rw [lt_div_iff₀ hρ0] at h2
  have hd1 : 0 < 1 - ρ * Z₁ := by nlinarith
  have hd2 : 0 < 1 - ρ * Z₂ := by nlinarith
  unfold PhiInv
  rw [div_lt_div_iff₀ hd1 hd2]
  nlinarith [h1]

/-! ## Lemma 2.1(3): conjugacy of `P_ρ` to multiplication -/

theorem rho_mul_lt_one_iff (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {r₁ r₂ : ℝ} (h₁ : 0 ≤ r₁) (h₂ : 0 ≤ r₂) :
    ρ * r₁ * r₂ < 1 ↔ Phi ρ r₁ * Phi ρ r₂ < 1 / ρ := by
  have hd1 : 0 < 1 + ρ * r₁ := by positivity
  have hd2 : 0 < 1 + ρ * r₂ := by positivity
  unfold Phi
  rw [div_mul_div_comm, div_lt_div_iff₀ (mul_pos hd1 hd2) hρ0]
  constructor <;> intro h <;> nlinarith

theorem Pmaj_nonneg (hρ0 : 0 < ρ) {r₁ r₂ : ℝ} (h₁ : 0 ≤ r₁) (h₂ : 0 ≤ r₂)
    (h : ρ * r₁ * r₂ < 1) : 0 ≤ Pmaj ρ r₁ r₂ := by
  unfold Pmaj
  apply div_nonneg (by positivity) (by linarith)

theorem Phi_Pmaj (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {r₁ r₂ : ℝ} (h₁ : 0 ≤ r₁) (h₂ : 0 ≤ r₂)
    (h : ρ * r₁ * r₂ < 1) : Phi ρ (Pmaj ρ r₁ r₂) = Phi ρ r₁ * Phi ρ r₂ := by
  have hd1 : 1 + ρ * r₁ ≠ 0 := by positivity
  have hd2 : 1 + ρ * r₂ ≠ 0 := by positivity
  have hdp : 1 - ρ * r₁ * r₂ ≠ 0 := by linarith
  have hnum : 1 + Pmaj ρ r₁ r₂ = (1 + r₁) * (1 + r₂) / (1 - ρ * r₁ * r₂) := by
    unfold Pmaj; rw [add_div' _ _ _ hdp]; congr 1; ring
  have hden : 1 + ρ * Pmaj ρ r₁ r₂ = (1 + ρ * r₁) * (1 + ρ * r₂) / (1 - ρ * r₁ * r₂) := by
    unfold Pmaj; rw [← mul_div_assoc, add_div' _ _ _ hdp]; congr 1; ring
  unfold Phi
  rw [hnum, hden, div_div_div_cancel_right₀ hdp, div_mul_div_comm]

/-- `P_ρ(r₁,r₂) = Φ_ρ⁻¹(Φ_ρ(r₁)Φ_ρ(r₂))`. -/
theorem Pmaj_eq_PhiInv (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {r₁ r₂ : ℝ} (h₁ : 0 ≤ r₁) (h₂ : 0 ≤ r₂)
    (h : ρ * r₁ * r₂ < 1) : Pmaj ρ r₁ r₂ = PhiInv ρ (Phi ρ r₁ * Phi ρ r₂) := by
  rw [← Phi_Pmaj hρ0 hρ1 h₁ h₂ h, PhiInv_Phi hρ0 hρ1 (Pmaj_nonneg hρ0 h₁ h₂ h)]

/-! ## Lemma 2.1(4): the numbers `X_ρ`, `Y_ρ` -/

theorem one_lt_Xr (hρ0 : 0 < ρ) (hρ1 : ρ < 1) : 1 < Xr ρ := by
  unfold Xr
  rw [lt_div_iff₀ (by positivity)]
  nlinarith

theorem Xr_lt_Yr (hρ0 : 0 < ρ) (hρ1 : ρ < 1) : Xr ρ < Yr ρ := by
  unfold Xr Yr
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (1 - ρ)]

theorem Yr_lt_inv (hρ0 : 0 < ρ) (hρ1 : ρ < 1) : Yr ρ < 1 / ρ := by
  unfold Yr
  rw [div_lt_div_iff₀ (by positivity) hρ0]
  nlinarith

theorem Xr_mul_Yr_lt (hρ0 : 0 < ρ) (hρ1 : ρ < 1) : Xr ρ * Yr ρ < 1 / ρ := by
  unfold Xr Yr
  rw [div_mul_div_comm, div_lt_div_iff₀ (by positivity) hρ0]
  have hsq : 0 < (1 - ρ) ^ 2 := by nlinarith
  nlinarith [mul_pos hρ0 hsq]

theorem PhiInv_Xr (hρ0 : 0 < ρ) (hρ1 : ρ < 1) : PhiInv ρ (Xr ρ) = ρ := by
  have hden : 1 + ρ ^ 2 ≠ 0 := by positivity
  have h1ρ : 1 - ρ ≠ 0 := by linarith
  unfold PhiInv Xr
  have hnum : (1 + ρ) / (1 + ρ ^ 2) - 1 = ρ * (1 - ρ) / (1 + ρ ^ 2) := by
    rw [div_sub_one hden]; congr 1; ring
  have hden' : 1 - ρ * ((1 + ρ) / (1 + ρ ^ 2)) = (1 - ρ) / (1 + ρ ^ 2) := by
    rw [← mul_div_assoc, sub_div' hden]; congr 1; ring
  rw [hnum, hden', div_div_div_cancel_right₀ hden, mul_div_cancel_right₀ ρ h1ρ]

theorem PhiInv_Yr (hρ0 : 0 < ρ) (hρ1 : ρ < 1) : PhiInv ρ (Yr ρ) = 1 / ρ := by
  have hden : 2 * ρ ≠ 0 := by positivity
  have h1ρ : 1 - ρ ≠ 0 := by linarith
  unfold PhiInv Yr
  have hnum : (1 + ρ) / (2 * ρ) - 1 = (1 / ρ) * (ρ * (1 - ρ)) / (2 * ρ) := by
    rw [div_sub_one hden]
    have hρne : ρ ≠ 0 := hρ0.ne'
    congr 1; field_simp [hρne]; ring
  have hden' : 1 - ρ * ((1 + ρ) / (2 * ρ)) = ρ * (1 - ρ) / (2 * ρ) := by
    rw [← mul_div_assoc, sub_div' hden]; congr 1; ring
  rw [hnum, hden', div_div_div_cancel_right₀ hden,
    mul_div_cancel_right₀ (1 / ρ) (mul_ne_zero hρ0.ne' h1ρ)]

/-! ## Lemma 2.2: log-convexity of the parallel majorant -/

/-- **Lemma 2.2.** For `x,y,z,w ≥ 0` with `ρxz < 1`, `ρyw < 1`:
`ρ√(xy)√(zw) < 1` and `P_ρ(√(xy),√(zw)) ≤ √(P_ρ(x,z) P_ρ(y,w))`. -/
theorem Pmaj_sqrt_le (hρ0 : 0 < ρ) {x y z w : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hw : 0 ≤ w) (hxz : ρ * x * z < 1) (hyw : ρ * y * w < 1) :
    ρ * Real.sqrt (x * y) * Real.sqrt (z * w) < 1 ∧
      Pmaj ρ (Real.sqrt (x * y)) (Real.sqrt (z * w)) ≤
        Real.sqrt (Pmaj ρ x z * Pmaj ρ y w) := by
  have hprod : ρ * Real.sqrt (x * y) * Real.sqrt (z * w) =
      Real.sqrt (ρ * x * z) * Real.sqrt (ρ * y * w) := by
    calc ρ * Real.sqrt (x * y) * Real.sqrt (z * w)
        = Real.sqrt (ρ ^ 2) * Real.sqrt (x * y * (z * w)) := by
            rw [Real.sqrt_sq hρ0.le, mul_assoc, ← Real.sqrt_mul (by positivity)]
      _ = Real.sqrt (ρ ^ 2 * (x * y * (z * w))) := (Real.sqrt_mul (by positivity) _).symm
      _ = Real.sqrt ((ρ * x * z) * (ρ * y * w)) := by ring_nf
      _ = Real.sqrt (ρ * x * z) * Real.sqrt (ρ * y * w) := Real.sqrt_mul (by positivity) _
  have hstrict : ρ * Real.sqrt (x * y) * Real.sqrt (z * w) < 1 := by
    rw [hprod]
    have hA : Real.sqrt (ρ * x * z) < 1 := (Real.sqrt_lt' (by norm_num)).mpr (by linarith)
    have hB : Real.sqrt (ρ * y * w) < 1 := (Real.sqrt_lt' (by norm_num)).mpr (by linarith)
    nlinarith [Real.sqrt_nonneg (ρ * x * z), Real.sqrt_nonneg (ρ * y * w)]
  refine ⟨hstrict, ?_⟩
  set N1 := x + z + (1 + ρ) * x * z
  set N2 := y + w + (1 + ρ) * y * w
  set D1 := 1 - ρ * x * z
  set D2 := 1 - ρ * y * w
  have hN1 : 0 ≤ N1 := by positivity
  have hN2 : 0 ≤ N2 := by positivity
  have hD1 : 0 < D1 := by linarith
  have hD2 : 0 < D2 := by linarith
  have hnum :
      Real.sqrt (x * y) + Real.sqrt (z * w) +
          (1 + ρ) * Real.sqrt (x * y) * Real.sqrt (z * w) ≤
        Real.sqrt (N1 * N2) := by
    apply Real.le_sqrt_of_sq_le
    set a₁ := Real.sqrt x
    set a₂ := Real.sqrt z
    set a₃ := Real.sqrt ((1 + ρ) * x * z)
    set b₁ := Real.sqrt y
    set b₂ := Real.sqrt w
    set b₃ := Real.sqrt ((1 + ρ) * y * w)
    have h1 : a₁ * b₁ = Real.sqrt (x * y) := (Real.sqrt_mul hx y).symm
    have h2 : a₂ * b₂ = Real.sqrt (z * w) := (Real.sqrt_mul hz w).symm
    have h3 : a₃ * b₃ = (1 + ρ) * Real.sqrt (x * y) * Real.sqrt (z * w) := by
      calc a₃ * b₃
          = Real.sqrt (((1 + ρ) * x * z) * ((1 + ρ) * y * w)) :=
              (Real.sqrt_mul (by positivity) _).symm
        _ = Real.sqrt ((1 + ρ) ^ 2 * ((x * y) * (z * w))) := by ring_nf
        _ = Real.sqrt ((1 + ρ) ^ 2) * Real.sqrt ((x * y) * (z * w)) :=
              Real.sqrt_mul (by positivity) _
        _ = (1 + ρ) * (Real.sqrt (x * y) * Real.sqrt (z * w)) := by
              rw [Real.sqrt_sq (by linarith), Real.sqrt_mul (by positivity)]
        _ = (1 + ρ) * Real.sqrt (x * y) * Real.sqrt (z * w) := by ring
    have ha : a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 = N1 := by
      simp only [a₁, a₂, a₃, N1]
      rw [Real.sq_sqrt hx, Real.sq_sqrt hz, Real.sq_sqrt (by positivity)]
    have hb : b₁ ^ 2 + b₂ ^ 2 + b₃ ^ 2 = N2 := by
      simp only [b₁, b₂, b₃, N2]
      rw [Real.sq_sqrt hy, Real.sq_sqrt hw, Real.sq_sqrt (by positivity)]
    rw [← h3, ← h1, ← h2, ← ha, ← hb]
    nlinarith [sq_nonneg (a₁ * b₂ - a₂ * b₁), sq_nonneg (a₁ * b₃ - a₃ * b₁),
      sq_nonneg (a₂ * b₃ - a₃ * b₂)]
  have hden : Real.sqrt (D1 * D2) ≤ 1 - ρ * Real.sqrt (x * y) * Real.sqrt (z * w) := by
    rw [hprod]
    apply Real.sqrt_le_iff.mpr
    refine ⟨by rw [← hprod]; linarith, ?_⟩
    set sA := Real.sqrt (ρ * x * z)
    set sB := Real.sqrt (ρ * y * w)
    have hD1' : D1 = 1 - sA ^ 2 := by simp only [D1, sA]; rw [Real.sq_sqrt (by positivity)]
    have hD2' : D2 = 1 - sB ^ 2 := by simp only [D2, sB]; rw [Real.sq_sqrt (by positivity)]
    rw [hD1', hD2']
    nlinarith [sq_nonneg (sA - sB)]
  calc Pmaj ρ (Real.sqrt (x * y)) (Real.sqrt (z * w))
      = (Real.sqrt (x * y) + Real.sqrt (z * w) +
          (1 + ρ) * Real.sqrt (x * y) * Real.sqrt (z * w)) /
          (1 - ρ * Real.sqrt (x * y) * Real.sqrt (z * w)) := rfl
    _ ≤ Real.sqrt (N1 * N2) / Real.sqrt (D1 * D2) :=
        div_le_div₀ (Real.sqrt_nonneg _) hnum (Real.sqrt_pos.mpr (mul_pos hD1 hD2)) hden
    _ = Real.sqrt ((N1 * N2) / (D1 * D2)) := (Real.sqrt_div (mul_nonneg hN1 hN2) _).symm
    _ = Real.sqrt (Pmaj ρ x z * Pmaj ρ y w) := by
        congr 1; unfold Pmaj; rw [div_mul_div_comm]

end

end BHSWConj61

module

public import Majorant

/-!
# Radii: geometric-mean radii at the threshold (Definition 2.4, Lemma 2.5)

At `ρ = ρ⋆_Δ` the defining equation reads `X_ρ^(Δ-1) = Y_ρ` (structure `Thr`). Definition 2.4
then specialises to `z_a = a ln X_ρ`, i.e. the one-sided radii are
`r_a = Φ_ρ⁻¹(X_ρ^a)` (`rad ρ a`, the majorant radius of `a` parallel strands of radius `ρ`), and
the graded radii are the geometric means `R_{a,b} = √(r_a r_b)` (`Rad ρ a b`).

Lemma 2.5 (all indices in `{1,…,Δ-1}`):
1. (Range) `ρ = r₁ ≤ r_a ≤ r_{Δ-1} = 1/ρ`, and `max(1,R_{a,b}) ≤ min(√(r_a/ρ), √(r_b/ρ))` (2.2).
2. (Series) `x₁ ≤ max(1,R_{a,b'})`, `x₂ ≤ max(1,R_{a',b})` imply `ρx₁x₂ ≤ R_{a,b}`.
3. (Parallel) `a₁+a₂ ≤ Δ-1`, `b₁+b₂ ≤ Δ-1` imply `ρR_{a₁,b₁}R_{a₂,b₂} < 1` and
   `P_ρ(R_{a₁,b₁},R_{a₂,b₂}) ≤ R_{a₁+a₂,b₁+b₂}` (Lemma 2.1(3) gives `P_ρ(r_{a₁},r_{a₂}) = r_{a₁+a₂}`;
   then Lemma 2.2).
4. (Top / closing) `a₁+a₂ ≤ Δ`, `b₁+b₂ ≤ Δ` imply `ρ max(1,R_{a₁,b₁}) max(1,R_{a₂,b₂}) ≤ 1`
   (using `X_ρ^Δ = X_ρY_ρ < 1/ρ`).
-/

@[expose] public section

namespace BHSWConj61

/-- The threshold hypotheses at `ρ = ρ⋆_Δ`: `Δ ≥ 3`, `ρ ∈ (0,1)`, `X_ρ^(Δ-1) = Y_ρ`. -/
structure Thr (Δ : ℕ) (ρ : ℝ) : Prop where
  hΔ : 3 ≤ Δ
  pos : 0 < ρ
  lt_one : ρ < 1
  eqn : Xr ρ ^ (Δ - 1) = Yr ρ

/-- The defining equation of `ρ⋆_Δ` gives the threshold hypotheses. -/
theorem Thr.of_rhoEq {Δ : ℕ} {ρ : ℝ} (hΔ : 3 ≤ Δ) (h0 : 0 < ρ) (h1 : ρ < 1) (h : rhoEq Δ ρ) :
    Thr Δ ρ := by
  refine ⟨hΔ, h0, h1, ?_⟩
  unfold rhoEq Xr Yr at *
  have h2ρ : 2 * ρ ≠ 0 := by positivity
  field_simp [h2ρ]
  linarith

/-- One-sided radius `r_a = Φ_ρ⁻¹(X_ρ^a)` (Definition 2.4 at `ρ = ρ⋆_Δ`). -/
noncomputable def rad (ρ : ℝ) (a : ℕ) : ℝ := PhiInv ρ (Xr ρ ^ a)

/-- Graded radius `R_{a,b} = √(r_a r_b)` (Definition 2.4). -/
noncomputable def Rad (ρ : ℝ) (a b : ℕ) : ℝ := Real.sqrt (rad ρ a * rad ρ b)

theorem Rad_comm (ρ : ℝ) (a b : ℕ) : Rad ρ a b = Rad ρ b a := by
  unfold Rad; rw [mul_comm]

section
variable {Δ : ℕ} {ρ : ℝ} (h : Thr Δ ρ)
include h

private lemma Xr_pow_le_Yr {a : ℕ} (ha' : a ≤ Δ - 1) : Xr ρ ^ a ≤ Yr ρ := by
  rw [← h.eqn]
  exact pow_le_pow_right₀ (one_lt_Xr h.pos h.lt_one).le ha'

private lemma Xr_pow_lt_inv {a : ℕ} (ha' : a ≤ Δ - 1) : Xr ρ ^ a < 1 / ρ :=
  lt_of_le_of_lt (Xr_pow_le_Yr h ha') (Yr_lt_inv h.pos h.lt_one)

private lemma Xr_pow_lt_inv_of_le_Delta {a : ℕ} (ha : a ≤ Δ) : Xr ρ ^ a < 1 / ρ := by
  have hX1 : 1 < Xr ρ := one_lt_Xr h.pos h.lt_one
  have hΔ_eq : Δ = 1 + (Δ - 1) := by have := h.hΔ; omega
  calc Xr ρ ^ a ≤ Xr ρ ^ Δ := pow_le_pow_right₀ hX1.le ha
    _ = Xr ρ ^ (1 + (Δ - 1)) := by rw [← hΔ_eq]
    _ = Xr ρ * Xr ρ ^ (Δ - 1) := by rw [pow_add, pow_one]
    _ = Xr ρ * Yr ρ := by rw [h.eqn]
    _ < 1 / ρ := Xr_mul_Yr_lt h.pos h.lt_one

/-! ## Lemma 2.5(1): range of the radii -/

theorem rad_one : rad ρ 1 = ρ := by
  unfold rad
  rw [pow_one]
  exact PhiInv_Xr h.pos h.lt_one

theorem rad_top : rad ρ (Δ - 1) = 1 / ρ := by
  unfold rad
  rw [h.eqn]
  exact PhiInv_Yr h.pos h.lt_one

theorem rho_le_rad {a : ℕ} (ha : 1 ≤ a) (ha' : a ≤ Δ - 1) : ρ ≤ rad ρ a := by
  have hX1 : 1 < Xr ρ := one_lt_Xr h.pos h.lt_one
  have hle : Xr ρ ≤ Xr ρ ^ a := by
    simpa only [pow_one] using pow_le_pow_right₀ hX1.le ha
  calc ρ = PhiInv ρ (Xr ρ) := (PhiInv_Xr h.pos h.lt_one).symm
    _ ≤ PhiInv ρ (Xr ρ ^ a) := PhiInv_le_PhiInv h.pos h.lt_one hX1.le hle (Xr_pow_lt_inv h ha')

theorem rad_le_inv {a : ℕ} (ha : 1 ≤ a) (ha' : a ≤ Δ - 1) : rad ρ a ≤ 1 / ρ := by
  have hX1 : 1 < Xr ρ := one_lt_Xr h.pos h.lt_one
  rw [← PhiInv_Yr h.pos h.lt_one]
  exact PhiInv_le_PhiInv h.pos h.lt_one (one_le_pow₀ hX1.le)
    (Xr_pow_le_Yr h ha') (Yr_lt_inv h.pos h.lt_one)

theorem rad_pos {a : ℕ} (ha : 1 ≤ a) (ha' : a ≤ Δ - 1) : 0 < rad ρ a :=
  lt_of_lt_of_le h.pos (rho_le_rad h ha ha')

theorem rho_le_Rad {a b : ℕ} (ha : 1 ≤ a) (ha' : a ≤ Δ - 1) (hb : 1 ≤ b) (hb' : b ≤ Δ - 1) :
    ρ ≤ Rad ρ a b := by
  have ha_ge := rho_le_rad h ha ha'
  have hb_ge := rho_le_rad h hb hb'
  have hmul : ρ ^ 2 ≤ rad ρ a * rad ρ b := by
    rw [sq]
    exact mul_le_mul ha_ge hb_ge h.pos.le (le_trans h.pos.le ha_ge)
  calc ρ = Real.sqrt (ρ ^ 2) := (Real.sqrt_sq h.pos.le).symm
    _ ≤ Real.sqrt (rad ρ a * rad ρ b) := Real.sqrt_le_sqrt hmul

theorem Rad_le_inv {a b : ℕ} (ha : 1 ≤ a) (ha' : a ≤ Δ - 1) (hb : 1 ≤ b) (hb' : b ≤ Δ - 1) :
    Rad ρ a b ≤ 1 / ρ := by
  have ha_le := rad_le_inv h ha ha'
  have hb_le := rad_le_inv h hb hb'
  have hb_pos := rad_pos h hb hb'
  have hinv_pos : 0 < 1 / ρ := div_pos one_pos h.pos
  have hmul : rad ρ a * rad ρ b ≤ (1 / ρ) ^ 2 := by
    rw [sq]
    exact mul_le_mul ha_le hb_le hb_pos.le hinv_pos.le
  calc Rad ρ a b = Real.sqrt (rad ρ a * rad ρ b) := rfl
    _ ≤ Real.sqrt ((1 / ρ) ^ 2) := Real.sqrt_le_sqrt hmul
    _ = 1 / ρ := Real.sqrt_sq hinv_pos.le

private lemma max_one_Rad_le_left {a b : ℕ} (ha : 1 ≤ a) (ha' : a ≤ Δ - 1) (hb : 1 ≤ b)
    (hb' : b ≤ Δ - 1) :
    max 1 (Rad ρ a b) ≤ Real.sqrt (rad ρ a / ρ) := by
  refine max_le ?_ ?_
  · have hge : 1 ≤ rad ρ a / ρ := (one_le_div h.pos).mpr (rho_le_rad h ha ha')
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (rad ρ a / ρ) := Real.sqrt_le_sqrt hge
  · have hmul : rad ρ a * rad ρ b ≤ rad ρ a / ρ := by
      calc rad ρ a * rad ρ b ≤ rad ρ a * (1 / ρ) :=
            mul_le_mul_of_nonneg_left (rad_le_inv h hb hb') (rad_pos h ha ha').le
        _ = rad ρ a / ρ := by ring
    exact Real.sqrt_le_sqrt hmul

/-- (2.2): `max(1,R_{a,b}) ≤ √(r_a/ρ)` and `max(1,R_{a,b}) ≤ √(r_b/ρ)`. -/
theorem max_one_Rad_le {a b : ℕ} (ha : 1 ≤ a) (ha' : a ≤ Δ - 1) (hb : 1 ≤ b)
    (hb' : b ≤ Δ - 1) :
    max 1 (Rad ρ a b) ≤ Real.sqrt (rad ρ a / ρ) ∧ max 1 (Rad ρ a b) ≤ Real.sqrt (rad ρ b / ρ) :=
  ⟨max_one_Rad_le_left h ha ha' hb hb',
   Rad_comm ρ a b ▸ max_one_Rad_le_left h hb hb' ha ha'⟩

/-- `ρ max(1,R_{a,b}) ≤ 1`. -/
theorem rho_mul_max_Rad_le_one {a b : ℕ} (ha : 1 ≤ a) (ha' : a ≤ Δ - 1) (hb : 1 ≤ b)
    (hb' : b ≤ Δ - 1) : ρ * max 1 (Rad ρ a b) ≤ 1 := by
  rw [mul_max_of_nonneg 1 (Rad ρ a b) h.pos.le]
  refine max_le ?_ ?_
  · linarith [h.lt_one]
  · calc ρ * Rad ρ a b ≤ ρ * (1 / ρ) :=
          mul_le_mul_of_nonneg_left (Rad_le_inv h ha ha' hb hb') h.pos.le
      _ = 1 := mul_one_div_cancel h.pos.ne'

/-! ## Lemma 2.5(2): series -/

/-- **Lemma 2.5(2).** No relation between `b'` and `a'` is required. -/
theorem series_bound {a b a' b' : ℕ} (ha : 1 ≤ a) (ha' : a ≤ Δ - 1) (hb : 1 ≤ b)
    (hb' : b ≤ Δ - 1) (ha₂ : 1 ≤ a') (ha₂' : a' ≤ Δ - 1) (hb₂ : 1 ≤ b') (hb₂' : b' ≤ Δ - 1)
    {x₁ x₂ : ℝ} (hx₁ : 0 ≤ x₁) (hx₁' : x₁ ≤ max 1 (Rad ρ a b')) (hx₂ : 0 ≤ x₂)
    (hx₂' : x₂ ≤ max 1 (Rad ρ a' b)) : ρ * x₁ * x₂ ≤ Rad ρ a b := by
  have hx₁_le : x₁ ≤ Real.sqrt (rad ρ a / ρ) := le_trans hx₁' (max_one_Rad_le h ha ha' hb₂ hb₂').1
  have hx₂_le : x₂ ≤ Real.sqrt (rad ρ b / ρ) := le_trans hx₂' (max_one_Rad_le h ha₂ ha₂' hb hb').2
  have hρ0 := h.pos
  have h1 : ρ * x₁ * x₂ ≤ ρ * Real.sqrt (rad ρ a / ρ) * Real.sqrt (rad ρ b / ρ) := by
    calc ρ * x₁ * x₂ = ρ * (x₁ * x₂) := by ring
      _ ≤ ρ * (Real.sqrt (rad ρ a / ρ) * Real.sqrt (rad ρ b / ρ)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hx₁_le hx₂_le hx₂ (Real.sqrt_nonneg _)) hρ0.le
      _ = ρ * Real.sqrt (rad ρ a / ρ) * Real.sqrt (rad ρ b / ρ) := by ring
  have h2 : ρ * Real.sqrt (rad ρ a / ρ) * Real.sqrt (rad ρ b / ρ) = Rad ρ a b := by
    unfold Rad
    have hpa : 0 ≤ rad ρ a / ρ := div_nonneg (rad_pos h ha ha').le hρ0.le
    rw [mul_assoc, ← Real.sqrt_mul hpa]
    have heq : rad ρ a / ρ * (rad ρ b / ρ) = (rad ρ a * rad ρ b) / ρ ^ 2 := by ring
    rw [heq, Real.sqrt_div (mul_nonneg (rad_pos h ha ha').le (rad_pos h hb hb').le),
        Real.sqrt_sq hρ0.le]
    field_simp [hρ0.ne']
  linarith

/-! ## Lemma 2.5(3): parallel -/

private lemma rho_mul_rad_lt_one_of_le_Delta {a₁ a₂ : ℕ} (ha₁ : 1 ≤ a₁) (ha₂ : 1 ≤ a₂)
    (hsum : a₁ + a₂ ≤ Δ) : ρ * rad ρ a₁ * rad ρ a₂ < 1 := by
  have ha₁' : a₁ ≤ Δ - 1 := by omega
  have ha₂' : a₂ ≤ Δ - 1 := by omega
  have hPhi₁ : Phi ρ (rad ρ a₁) = Xr ρ ^ a₁ :=
    Phi_PhiInv h.pos h.lt_one (Xr_pow_lt_inv h ha₁')
  have hPhi₂ : Phi ρ (rad ρ a₂) = Xr ρ ^ a₂ :=
    Phi_PhiInv h.pos h.lt_one (Xr_pow_lt_inv h ha₂')
  rw [rho_mul_lt_one_iff h.pos h.lt_one (rad_pos h ha₁ ha₁').le (rad_pos h ha₂ ha₂').le,
      hPhi₁, hPhi₂, ← pow_add]
  exact Xr_pow_lt_inv_of_le_Delta h hsum

private lemma rad_parallel {a₁ a₂ : ℕ} (ha₁ : 1 ≤ a₁) (ha₂ : 1 ≤ a₂)
    (hsum : a₁ + a₂ ≤ Δ - 1) :
    ρ * rad ρ a₁ * rad ρ a₂ < 1 ∧ Pmaj ρ (rad ρ a₁) (rad ρ a₂) = rad ρ (a₁ + a₂) := by
  have ha₁' : a₁ ≤ Δ - 1 := by omega
  have ha₂' : a₂ ≤ Δ - 1 := by omega
  have hlt := rho_mul_rad_lt_one_of_le_Delta h ha₁ ha₂ (by omega)
  refine ⟨hlt, ?_⟩
  rw [Pmaj_eq_PhiInv h.pos h.lt_one (rad_pos h ha₁ ha₁').le (rad_pos h ha₂ ha₂').le hlt]
  have hPhi₁ : Phi ρ (rad ρ a₁) = Xr ρ ^ a₁ :=
    Phi_PhiInv h.pos h.lt_one (Xr_pow_lt_inv h ha₁')
  have hPhi₂ : Phi ρ (rad ρ a₂) = Xr ρ ^ a₂ :=
    Phi_PhiInv h.pos h.lt_one (Xr_pow_lt_inv h ha₂')
  rw [hPhi₁, hPhi₂, ← pow_add]
  rfl

/-- **Lemma 2.5(3).** -/
theorem parallel_bound {a₁ a₂ b₁ b₂ : ℕ} (ha₁ : 1 ≤ a₁) (ha₂ : 1 ≤ a₂) (hb₁ : 1 ≤ b₁)
    (hb₂ : 1 ≤ b₂) (ha : a₁ + a₂ ≤ Δ - 1) (hb : b₁ + b₂ ≤ Δ - 1) :
    ρ * Rad ρ a₁ b₁ * Rad ρ a₂ b₂ < 1 ∧
      Pmaj ρ (Rad ρ a₁ b₁) (Rad ρ a₂ b₂) ≤ Rad ρ (a₁ + a₂) (b₁ + b₂) := by
  have ⟨ha_lt, ha_eq⟩ := rad_parallel h ha₁ ha₂ ha
  have ⟨hb_lt, hb_eq⟩ := rad_parallel h hb₁ hb₂ hb
  have hstep := Pmaj_sqrt_le h.pos
    (rad_pos h ha₁ (by omega)).le (rad_pos h hb₁ (by omega)).le
    (rad_pos h ha₂ (by omega)).le (rad_pos h hb₂ (by omega)).le
    ha_lt hb_lt
  rw [ha_eq, hb_eq] at hstep
  exact hstep

/-! ## Lemma 2.5(4) with Lemma 3.2: closing -/

/-- **Lemma 2.5(1),(4)** in the form used by the closing Lemma 3.2. -/
theorem closing_bound {a₁ a₂ b₁ b₂ : ℕ} (ha₁ : 1 ≤ a₁) (ha₂ : 1 ≤ a₂) (hb₁ : 1 ≤ b₁)
    (hb₂ : 1 ≤ b₂) (ha₁' : a₁ ≤ Δ - 1) (ha₂' : a₂ ≤ Δ - 1) (hb₁' : b₁ ≤ Δ - 1)
    (hb₂' : b₂ ≤ Δ - 1) (ha : a₁ + a₂ ≤ Δ) (hb : b₁ + b₂ ≤ Δ) :
    ρ * max 1 (Rad ρ a₁ b₁) * max 1 (Rad ρ a₂ b₂) ≤ 1 := by
  have h1 : ρ * 1 * 1 ≤ 1 := by linarith [h.lt_one]
  have h2 : ρ * 1 * Rad ρ a₂ b₂ ≤ 1 := by
    calc ρ * 1 * Rad ρ a₂ b₂ = ρ * Rad ρ a₂ b₂ := by ring
      _ ≤ ρ * (1 / ρ) := mul_le_mul_of_nonneg_left (Rad_le_inv h ha₂ ha₂' hb₂ hb₂') h.pos.le
      _ = 1 := mul_one_div_cancel h.pos.ne'
  have h3 : ρ * Rad ρ a₁ b₁ * 1 ≤ 1 := by
    calc ρ * Rad ρ a₁ b₁ * 1 = ρ * Rad ρ a₁ b₁ := by ring
      _ ≤ ρ * (1 / ρ) := mul_le_mul_of_nonneg_left (Rad_le_inv h ha₁ ha₁' hb₁ hb₁') h.pos.le
      _ = 1 := mul_one_div_cancel h.pos.ne'
  have h4 : ρ * Rad ρ a₁ b₁ * Rad ρ a₂ b₂ ≤ 1 := by
    have ha_lt := rho_mul_rad_lt_one_of_le_Delta h ha₁ ha₂ ha
    have hb_lt := rho_mul_rad_lt_one_of_le_Delta h hb₁ hb₂ hb
    have hpa : 0 ≤ rad ρ a₁ * rad ρ b₁ :=
      mul_nonneg (rad_pos h ha₁ ha₁').le (rad_pos h hb₁ hb₁').le
    have hρa : 0 ≤ ρ * rad ρ a₁ * rad ρ a₂ := by
      have := h.pos; have := rad_pos h ha₁ ha₁'; have := rad_pos h ha₂ ha₂'; positivity
    have hprod_le : (ρ * rad ρ a₁ * rad ρ a₂) * (ρ * rad ρ b₁ * rad ρ b₂) ≤ 1 := by
      nlinarith [ha_lt, hb_lt, hρa]
    have heq : ρ * Rad ρ a₁ b₁ * Rad ρ a₂ b₂ =
        Real.sqrt ((ρ * rad ρ a₁ * rad ρ a₂) * (ρ * rad ρ b₁ * rad ρ b₂)) := by
      unfold Rad
      have hsq : (ρ * rad ρ a₁ * rad ρ a₂) * (ρ * rad ρ b₁ * rad ρ b₂) =
          ρ ^ 2 * ((rad ρ a₁ * rad ρ b₁) * (rad ρ a₂ * rad ρ b₂)) := by ring
      rw [hsq, Real.sqrt_mul (sq_nonneg ρ), Real.sqrt_sq h.pos.le, Real.sqrt_mul hpa]
      ring
    rw [heq]
    calc Real.sqrt ((ρ * rad ρ a₁ * rad ρ a₂) * (ρ * rad ρ b₁ * rad ρ b₂))
        ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hprod_le
      _ = 1 := Real.sqrt_one
  rcases max_choice 1 (Rad ρ a₁ b₁) with hm1 | hm1 <;>
  rcases max_choice 1 (Rad ρ a₂ b₂) with hm2 | hm2 <;>
  rw [hm1, hm2]
  · exact h1
  · exact h2
  · exact h3
  · exact h4

end

end BHSWConj61

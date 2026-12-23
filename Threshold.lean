module

public import BhswDefs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Threshold: existence, uniqueness and sign pattern of `ρ⋆_Δ` (Lemma 2.3(1))

For an integer `Δ ≥ 3` and `ρ ∈ (0,1]` put
`ψ_Δ(ρ) = ln(2ρ/(1+ρ)) + (Δ-1) ln((1+ρ)/(1+ρ²))`.
`ψ_Δ` is strictly concave on `(0,1]` (both logarithms have negative second derivative),
`ψ_Δ(ρ) → -∞` as `ρ → 0⁺`, `ψ_Δ(1) = 0` and `ψ_Δ'(1) = -(Δ-2)/2 < 0`. Hence `ψ_Δ` has exactly
one zero `ρ⋆_Δ ∈ (0,1)`, is negative on `(0,ρ⋆_Δ)` and positive on `(ρ⋆_Δ,1)`; and for `ρ > 0`
the defining equation `2ρ((1+ρ)/(1+ρ²))^(Δ-1) = 1+ρ` is equivalent to `ψ_Δ(ρ) = 0`.
-/

@[expose] public section

namespace BHSWConj61

/-- `ψ_Δ(ρ) = ln(2ρ/(1+ρ)) + (Δ-1) ln((1+ρ)/(1+ρ²))` (Lemma 2.3). -/
noncomputable def psi (Δ : ℕ) (ρ : ℝ) : ℝ :=
  Real.log (2 * ρ / (1 + ρ)) + ((Δ : ℝ) - 1) * Real.log ((1 + ρ) / (1 + ρ ^ 2))

/-- For `ρ > 0`, the defining equation of `ρ⋆_Δ` is `ψ_Δ(ρ) = 0`. -/
theorem rhoEq_iff_psi_eq_zero {Δ : ℕ} (hΔ : 3 ≤ Δ) {ρ : ℝ} (hρ : 0 < ρ) :
    rhoEq Δ ρ ↔ psi Δ ρ = 0 := by
  have h1ρ : 0 < 1 + ρ := by linarith
  have h1ρ2 : 0 < 1 + ρ ^ 2 := by positivity
  have hX : 0 < (1 + ρ) / (1 + ρ ^ 2) := div_pos h1ρ h1ρ2
  have h2ρ : 0 < 2 * ρ / (1 + ρ) := div_pos (by linarith) h1ρ
  have hprod : 0 < (2 * ρ / (1 + ρ)) * ((1 + ρ) / (1 + ρ ^ 2)) ^ (Δ - 1) :=
    mul_pos h2ρ (pow_pos hX _)
  have hlog : Real.log ((2 * ρ / (1 + ρ)) * ((1 + ρ) / (1 + ρ ^ 2)) ^ (Δ - 1)) = psi Δ ρ := by
    rw [Real.log_mul h2ρ.ne' (pow_pos hX _).ne', Real.log_pow, psi]
    have hcast : ((Δ - 1 : ℕ) : ℝ) = (Δ : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ Δ), Nat.cast_one]
    rw [hcast]
  have heq : rhoEq Δ ρ ↔ (2 * ρ / (1 + ρ)) * ((1 + ρ) / (1 + ρ ^ 2)) ^ (Δ - 1) = 1 := by
    rw [rhoEq]
    constructor
    · intro h
      have := congr_arg (fun x => x / (1 + ρ)) h
      rw [div_self h1ρ.ne'] at this
      linarith [show 2 * ρ * ((1 + ρ) / (1 + ρ ^ 2)) ^ (Δ - 1) / (1 + ρ) =
        2 * ρ / (1 + ρ) * ((1 + ρ) / (1 + ρ ^ 2)) ^ (Δ - 1) by ring]
    · intro h
      have := congr_arg (fun x => x * (1 + ρ)) h
      simp only [one_mul] at this
      have hmul : 2 * ρ / (1 + ρ) * ((1 + ρ) / (1 + ρ ^ 2)) ^ (Δ - 1) * (1 + ρ) =
          2 * ρ * ((1 + ρ) / (1 + ρ ^ 2)) ^ (Δ - 1) := by
        field_simp [h1ρ.ne']
      linarith
  rw [heq, ← hlog]
  constructor
  · intro h; simp [h]
  · intro h
    have := congr_arg Real.exp h
    rw [Real.exp_log hprod, Real.exp_zero] at this
    exact this

private noncomputable def psiDeriv (Δ : ℕ) (ρ : ℝ) : ℝ :=
  1 / ρ - 1 / (1 + ρ) + ((Δ : ℝ) - 1) * (1 / (1 + ρ) - 2 * ρ / (1 + ρ ^ 2))

private noncomputable def psiDeriv2 (Δ : ℕ) (ρ : ℝ) : ℝ :=
  -1 / ρ ^ 2 + 1 / (1 + ρ) ^ 2 +
    ((Δ : ℝ) - 1) * (-1 / (1 + ρ) ^ 2 - 2 * (1 - ρ ^ 2) / (1 + ρ ^ 2) ^ 2)

private lemma hasDerivAt_psi {Δ : ℕ} {ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt (psi Δ) (psiDeriv Δ ρ) ρ := by
  have h1ρ : 1 + ρ ≠ 0 := by linarith
  have h1ρ2 : 1 + ρ ^ 2 ≠ 0 := by positivity
  have h2ρ : 2 * ρ ≠ 0 := by linarith
  have hlin1 : HasDerivAt (fun x : ℝ => 1 + x) 1 ρ := by
    convert (hasDerivAt_const ρ (1 : ℝ)).add (hasDerivAt_id ρ) using 1
    · rfl
    · ring
  have hlin2 : HasDerivAt (fun x : ℝ => 2 * x) 2 ρ := by
    simpa using (hasDerivAt_id ρ).const_mul (2 : ℝ)
  have hsq : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * ρ) ρ := by
    have := (hasDerivAt_const ρ (1 : ℝ)).add ((hasDerivAt_pow 2 ρ))
    convert this using 1; ring
  have ht1 : HasDerivAt (fun x : ℝ => Real.log (2 * x / (1 + x))) (1 / ρ - 1 / (1 + ρ)) ρ := by
    have hq := hlin2.div hlin1 h1ρ
    have hlog := hq.log (div_ne_zero h2ρ h1ρ)
    convert hlog using 1
    simp only [Pi.div_apply]
    field_simp [hρ.ne', h1ρ]
  have ht2 : HasDerivAt (fun x : ℝ => Real.log ((1 + x) / (1 + x ^ 2)))
      (1 / (1 + ρ) - 2 * ρ / (1 + ρ ^ 2)) ρ := by
    have hq := hlin1.div hsq h1ρ2
    have hlog := hq.log (div_ne_zero h1ρ h1ρ2)
    convert hlog using 1
    simp only [Pi.div_apply]
    field_simp [h1ρ, h1ρ2]
  unfold psi psiDeriv
  exact ht1.add (ht2.const_mul ((Δ : ℝ) - 1))

private lemma hasDerivAt_psiDeriv {Δ : ℕ} {ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt (psiDeriv Δ) (psiDeriv2 Δ ρ) ρ := by
  have h1ρ : 1 + ρ ≠ 0 := by linarith
  have h1ρ2 : 1 + ρ ^ 2 ≠ 0 := by positivity
  have hlin1 : HasDerivAt (fun x : ℝ => 1 + x) 1 ρ := by
    convert (hasDerivAt_const ρ (1 : ℝ)).add (hasDerivAt_id ρ) using 1
    · rfl
    · ring
  have hsq : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * ρ) ρ := by
    have := (hasDerivAt_const ρ (1 : ℝ)).add (hasDerivAt_pow 2 ρ)
    convert this using 1; ring
  have hd1 : HasDerivAt (fun x : ℝ => 1 / x) (-1 / ρ ^ 2) ρ := by
    convert hasDerivAt_inv hρ.ne' using 1
    · ext x; simp [one_div]
    · ring
  have hd2 : HasDerivAt (fun x : ℝ => 1 / (1 + x)) (-1 / (1 + ρ) ^ 2) ρ := by
    have := (hasDerivAt_const ρ (1 : ℝ)).div hlin1 h1ρ
    convert this using 1; ring
  have hd3 : HasDerivAt (fun x : ℝ => 2 * x / (1 + x ^ 2)) (2 * (1 - ρ ^ 2) / (1 + ρ ^ 2) ^ 2) ρ := by
    have hnum : HasDerivAt (fun x : ℝ => 2 * x) 2 ρ := by
      simpa using (hasDerivAt_id ρ).const_mul (2 : ℝ)
    have := hnum.div hsq h1ρ2
    convert this using 1; ring
  unfold psiDeriv psiDeriv2
  have ha := hd1.sub hd2
  have hb := (hd2.sub hd3).const_mul ((Δ : ℝ) - 1)
  convert ha.add hb using 1; ring

private lemma psiDeriv2_neg {Δ : ℕ} (hΔ : 3 ≤ Δ) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    psiDeriv2 Δ ρ < 0 := by
  have hd : 0 < (Δ : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
    linarith
  have h1ρ : 0 < 1 + ρ := by linarith
  have h1ρ2 : 0 < 1 + ρ ^ 2 := by positivity
  have ht1 : -1 / ρ ^ 2 + 1 / (1 + ρ) ^ 2 < 0 := by
    have hlt : ρ ^ 2 < (1 + ρ) ^ 2 := by nlinarith
    have hpos1 : 0 < ρ ^ 2 := by positivity
    have hpos2 : 0 < (1 + ρ) ^ 2 := by positivity
    have : 1 / (1 + ρ) ^ 2 < 1 / ρ ^ 2 := one_div_lt_one_div_of_lt hpos1 hlt
    rw [neg_div]
    linarith
  have ht2 : -1 / (1 + ρ) ^ 2 - 2 * (1 - ρ ^ 2) / (1 + ρ ^ 2) ^ 2 < 0 := by
    have h1 : 0 < 1 / (1 + ρ) ^ 2 := by positivity
    have h2 : 0 ≤ 2 * (1 - ρ ^ 2) / (1 + ρ ^ 2) ^ 2 := by
      apply div_nonneg (by nlinarith) (by positivity)
    rw [neg_div]
    linarith
  unfold psiDeriv2
  nlinarith

private lemma continuousOn_psi (Δ : ℕ) : ContinuousOn (psi Δ) (Set.Ioi 0) := by
  intro ρ hρ
  exact (hasDerivAt_psi hρ).continuousAt.continuousWithinAt

/-- `ψ_Δ` is strictly concave on `(0,1]`. -/
theorem psi_strictConcaveOn {Δ : ℕ} (hΔ : 3 ≤ Δ) : StrictConcaveOn ℝ (Set.Ioc 0 1) (psi Δ) := by
  refine strictConcaveOn_of_deriv2_neg (convex_Ioc 0 1) ?_ ?_
  · exact (continuousOn_psi Δ).mono (fun x hx => hx.1)
  · intro x hx
    rw [interior_Ioc] at hx
    have hder : ∀ y ∈ Set.Ioo (0 : ℝ) 1, deriv (psi Δ) y = psiDeriv Δ y :=
      fun y hy => (hasDerivAt_psi hy.1).deriv
    have hfeq : deriv (psi Δ) =ᶠ[nhds x] psiDeriv Δ := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      exact hder y hy
    change deriv (deriv (psi Δ)) x < 0
    rw [hfeq.deriv_eq, (hasDerivAt_psiDeriv hx.1).deriv]
    exact psiDeriv2_neg hΔ hx.1 hx.2.le

private lemma psi_one (Δ : ℕ) : psi Δ 1 = 0 := by
  unfold psi
  norm_num

/-- **Lemma 2.3(1), existence and uniqueness.** `ψ_Δ` has exactly one zero in `(0,1)`. -/
theorem exists_unique_rho {Δ : ℕ} (hΔ : 3 ≤ Δ) :
    ∃ ρ : ℝ, (0 < ρ ∧ ρ < 1 ∧ rhoEq Δ ρ) ∧
      (∀ ρ' : ℝ, 0 < ρ' → ρ' < 1 → rhoEq Δ ρ' → ρ' = ρ) := by
  have hd_pos : 0 < (Δ : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
    linarith
  have hd1 : psiDeriv Δ 1 < 0 := by
    have hΔR : (3 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
    unfold psiDeriv
    norm_num
    linarith
  -- Step 1: ∃ ρ₂ ∈ (0, 1) with psi Δ ρ₂ > 0, using psi(1) = 0 and psi'(1) < 0.
  have hslope := (hasDerivAt_psi (Δ := Δ) (ρ := 1) one_pos).tendsto_slope_zero_left
  have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Iio 0),
      t⁻¹ * (psi Δ (1 + t) - psi Δ 1) < 0 :=
    hslope.eventually (gt_mem_nhds hd1)
  have hev2 : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Iio 0), -1 < t :=
    nhdsWithin_le_nhds (lt_mem_nhds (by norm_num : (-1 : ℝ) < 0))
  have hev3 : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Iio 0), t < 0 :=
    self_mem_nhdsWithin
  obtain ⟨t, ht_neg_slope, ht_gt, ht_lt⟩ := (hev.and (hev2.and hev3)).exists
  set ρ₂ : ℝ := 1 + t with hρ₂_def
  have hρ₂_pos : 0 < ρ₂ := by linarith
  have hρ₂_lt : ρ₂ < 1 := by linarith
  have hψ₂_pos : 0 < psi Δ ρ₂ := by
    rw [psi_one, sub_zero] at ht_neg_slope
    have ht_inv_neg : t⁻¹ < 0 := inv_lt_zero.mpr ht_lt
    nlinarith
  -- Step 2: ∃ ρ₁ ∈ (0, ρ₂) with psi Δ ρ₁ < 0, using psi(ρ) ≤ log(2ρ) + (Δ-1)ρ.
  set d : ℝ := (Δ : ℝ) - 1
  set ρ₁ : ℝ := min (ρ₂ / 2) (Real.exp (-d - 1) / 2)
  have hρ₁_pos : 0 < ρ₁ := lt_min (by linarith) (by positivity)
  have hρ₁_le_ρ₂ : ρ₁ ≤ ρ₂ := le_trans (min_le_left _ _) (by linarith)
  have hρ₁_le_half_exp : ρ₁ ≤ Real.exp (-d - 1) / 2 := min_le_right _ _
  have hψ₁_neg : psi Δ ρ₁ < 0 := by
    have h1 : Real.log (2 * ρ₁ / (1 + ρ₁)) ≤ Real.log (2 * ρ₁) := by
      apply Real.log_le_log (div_pos (by linarith) (by linarith))
      exact div_le_self (by linarith) (by linarith)
    have h2 : Real.log ((1 + ρ₁) / (1 + ρ₁ ^ 2)) ≤ ρ₁ := by
      have ha : Real.log ((1 + ρ₁) / (1 + ρ₁ ^ 2)) ≤ Real.log (1 + ρ₁) := by
        apply Real.log_le_log (div_pos (by linarith) (by positivity))
        exact div_le_self (by linarith) (by nlinarith)
      have hb : Real.log (1 + ρ₁) ≤ ρ₁ := by
        linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + ρ₁ by linarith)]
      exact le_trans ha hb
    have h3 : Real.log (2 * ρ₁) ≤ -d - 1 := by
      have := Real.log_le_log (by linarith : 0 < 2 * ρ₁) (by linarith : 2 * ρ₁ ≤ Real.exp (-d - 1))
      rwa [Real.log_exp] at this
    have h4 : ρ₁ ≤ 1 := by
      have : Real.exp (-d - 1) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      linarith
    have hpsi_le : psi Δ ρ₁ ≤ Real.log (2 * ρ₁) + d * ρ₁ := by
      unfold psi
      nlinarith
    nlinarith
  -- Step 3: IVT on [ρ₁, ρ₂].
  have hcont : ContinuousOn (psi Δ) (Set.Icc ρ₁ ρ₂) :=
    (continuousOn_psi Δ).mono (fun x hx => lt_of_lt_of_le hρ₁_pos hx.1)
  have h0_mem : (0 : ℝ) ∈ Set.Icc (psi Δ ρ₁) (psi Δ ρ₂) := ⟨hψ₁_neg.le, hψ₂_pos.le⟩
  obtain ⟨ρ, hρ_mem, hρ_zero⟩ := intermediate_value_Icc hρ₁_le_ρ₂ hcont h0_mem
  have hρ_pos : 0 < ρ := lt_of_lt_of_le hρ₁_pos hρ_mem.1
  have hρ_lt : ρ < 1 := lt_of_le_of_lt hρ_mem.2 hρ₂_lt
  refine ⟨ρ, ⟨hρ_pos, hρ_lt, (rhoEq_iff_psi_eq_zero hΔ hρ_pos).mpr hρ_zero⟩, ?_⟩
  -- Step 4: Uniqueness via strict concavity and psi(1) = 0.
  have hno_two : ∀ x y : ℝ, 0 < x → x < y → y < 1 → psi Δ x = 0 → psi Δ y = 0 → False := by
    intro x y hx hxy hy hpx hpy
    set a : ℝ := (1 - y) / (1 - x)
    set b : ℝ := (y - x) / (1 - x)
    have h1x : 0 < 1 - x := by linarith
    have ha : 0 < a := div_pos (by linarith) h1x
    have hb : 0 < b := div_pos (by linarith) h1x
    have hab : a + b = 1 := by
      change (1 - y) / (1 - x) + (y - x) / (1 - x) = 1
      field_simp [h1x.ne']
      ring
    have hcomb : a • x + b • (1 : ℝ) = y := by
      change (1 - y) / (1 - x) * x + (y - x) / (1 - x) * 1 = y
      field_simp [h1x.ne']
      ring
    have hsc := (psi_strictConcaveOn hΔ).2 ⟨hx, (hxy.trans hy).le⟩ ⟨one_pos, le_rfl⟩
      (by linarith : x ≠ 1) ha hb hab
    rw [hcomb, hpx, psi_one, hpy] at hsc
    simp at hsc
  intro ρ' hρ'0 hρ'1 hρ'eq
  have hψ' : psi Δ ρ' = 0 := (rhoEq_iff_psi_eq_zero hΔ hρ'0).mp hρ'eq
  rcases lt_trichotomy ρ' ρ with hlt | heq | hgt
  · exact (hno_two ρ' ρ hρ'0 hlt hρ_lt hψ' hρ_zero).elim
  · exact heq
  · exact (hno_two ρ ρ' hρ_pos hgt hρ'1 hρ_zero hψ').elim

/-- **Lemma 2.3(1), sign pattern.** If `ρ` is the zero of `ψ_Δ` in `(0,1)` and `ψ_Δ(ρ') < 0`
for some `ρ' ∈ (0,1)`, then `ρ' < ρ`. -/
theorem lt_rho_of_psi_neg {Δ : ℕ} (hΔ : 3 ≤ Δ) {ρ : ℝ} (hρ : 0 < ρ ∧ ρ < 1 ∧ rhoEq Δ ρ)
    {ρ' : ℝ} (h0 : 0 < ρ') (h1 : ρ' < 1) (hψ : psi Δ ρ' < 0) : ρ' < ρ := by
  have hρ_zero : psi Δ ρ = 0 := (rhoEq_iff_psi_eq_zero hΔ hρ.1).mp hρ.2.2
  by_contra hge
  push Not at hge
  rcases eq_or_lt_of_le hge with rfl | hgt
  · linarith
  · set a : ℝ := (1 - ρ') / (1 - ρ)
    set b : ℝ := (ρ' - ρ) / (1 - ρ)
    have h1ρ : 0 < 1 - ρ := by linarith [hρ.2.1]
    have ha : 0 < a := div_pos (by linarith) h1ρ
    have hb : 0 < b := div_pos (by linarith) h1ρ
    have hab : a + b = 1 := by
      change (1 - ρ') / (1 - ρ) + (ρ' - ρ) / (1 - ρ) = 1
      field_simp [h1ρ.ne']
      ring
    have hcomb : a • ρ + b • (1 : ℝ) = ρ' := by
      change (1 - ρ') / (1 - ρ) * ρ + (ρ' - ρ) / (1 - ρ) * 1 = ρ'
      field_simp [h1ρ.ne']
      ring
    have hsc := (psi_strictConcaveOn hΔ).2 ⟨hρ.1, hρ.2.1.le⟩ ⟨one_pos, le_rfl⟩
      (by linarith [hρ.2.1] : ρ ≠ 1) ha hb hab
    rw [hcomb, hρ_zero, psi_one] at hsc
    simp at hsc
    linarith

end BHSWConj61

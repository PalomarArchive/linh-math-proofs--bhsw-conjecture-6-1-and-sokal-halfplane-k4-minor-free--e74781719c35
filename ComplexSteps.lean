module

public import Radii
public import Weights

/-!
# ComplexSteps: the target sets and the steps of the master induction (Lemma 2.1(1),
Definition 2.7, Proposition 3.1, Lemma 3.2)

For the chromatic statement only the "point + disc" target sets
`𝒯°_{a,b} = {1} ∪ D̄(0, R_{a,b})` of Definition 2.7 are needed (`InTarget ρ a b t`); the
antiferromagnetic stalk of Lemma 2.6 is not used.

* Lemma 2.1(1): `|α| ≤ ρ`, `|tᵢ| ≤ rᵢ`, `ρr₁r₂ < 1` give `|1-αt₁t₂| ≥ 1-ρr₁r₂ > 0` and
  `|t₁ ∥ t₂| ≤ P_ρ(r₁,r₂)`.
* (2.3): `t ∈ 𝒯°_{a,b}` implies `|t| ≤ max(1,R_{a,b})`, hence `|αt| < 1` when `|α| < ρ`.
* Proposition 3.1 (series step): `t₁ ∈ 𝒯°_{a,b'}`, `t₂ ∈ 𝒯°_{a',b}` give `αt₁t₂ ∈ 𝒯°_{a,b}`.
* Proposition 3.1 (parallel step): if `a₁+a₂, b₁+b₂ ≤ Δ-1` then `1-αt₁t₂ ≠ 0` and
  `t₁ ∥ t₂ ∈ 𝒯°_{a₁+a₂,b₁+b₂}` (if one `tᵢ = 1` the result is `1`).
* Lemma 3.2 (closing): if `a₁+a₂ ≤ Δ`, `b₁+b₂ ≤ Δ` then `1-αt₁t₂ ≠ 0`.
-/

@[expose] public section

namespace BHSWConj61

/-- `t ∈ 𝒯°_{a,b} = {1} ∪ D̄(0,R_{a,b})` (Definition 2.7). -/
def InTarget (ρ : ℝ) (a b : ℕ) (t : ℂ) : Prop := t = 1 ∨ ‖t‖ ≤ Rad ρ a b

theorem InTarget.symm {ρ : ℝ} {a b : ℕ} {t : ℂ} (h : InTarget ρ a b t) : InTarget ρ b a t := by
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (by rwa [Rad_comm])

/-- **Lemma 2.1(1).** -/
theorem norm_tpar_le {ρ : ℝ} (hρ : 0 ≤ ρ) {α t₁ t₂ : ℂ} {r₁ r₂ : ℝ} (hα : ‖α‖ ≤ ρ)
    (h₁ : ‖t₁‖ ≤ r₁) (h₂ : ‖t₂‖ ≤ r₂) (hr : ρ * r₁ * r₂ < 1) :
    1 - ρ * r₁ * r₂ ≤ ‖1 - α * t₁ * t₂‖ ∧ ‖tpar α t₁ t₂‖ ≤ Pmaj ρ r₁ r₂ := by
  have hr₁ : 0 ≤ r₁ := (norm_nonneg t₁).trans h₁
  have hr₂ : 0 ≤ r₂ := (norm_nonneg t₂).trans h₂
  have hprod : ‖α * t₁ * t₂‖ ≤ ρ * r₁ * r₂ := by
    rw [norm_mul, norm_mul]
    gcongr
  have hden : 1 - ρ * r₁ * r₂ ≤ ‖1 - α * t₁ * t₂‖ := by
    have hsub := norm_sub_norm_le (1 : ℂ) (α * t₁ * t₂)
    rw [norm_one] at hsub
    linarith
  have hden_pos : 0 < 1 - ρ * r₁ * r₂ := by linarith
  refine ⟨hden, ?_⟩
  unfold tpar Pmaj
  rw [norm_div]
  have h1α : ‖1 + α‖ ≤ 1 + ρ := by
    calc ‖1 + α‖ ≤ ‖(1 : ℂ)‖ + ‖α‖ := norm_add_le 1 α
      _ = 1 + ‖α‖ := by rw [norm_one]
      _ ≤ 1 + ρ := by linarith
  have hnum : ‖t₁ + t₂ - (1 + α) * t₁ * t₂‖ ≤ r₁ + r₂ + (1 + ρ) * r₁ * r₂ := by
    calc ‖t₁ + t₂ - (1 + α) * t₁ * t₂‖
        ≤ ‖t₁ + t₂‖ + ‖(1 + α) * t₁ * t₂‖ := norm_sub_le _ _
      _ ≤ (‖t₁‖ + ‖t₂‖) + ‖1 + α‖ * ‖t₁‖ * ‖t₂‖ := by
          gcongr
          · exact norm_add_le t₁ t₂
          · rw [norm_mul, norm_mul]
      _ ≤ (r₁ + r₂) + (1 + ρ) * r₁ * r₂ := by gcongr
  exact div_le_div₀ (by positivity) hnum hden_pos hden

section
variable {Δ : ℕ} {ρ : ℝ} (h : Thr Δ ρ)
include h

/-- (2.3) for `𝒯°`. -/
theorem InTarget.norm_le {a b : ℕ} (ha : 1 ≤ a) (ha' : a ≤ Δ - 1) (hb : 1 ≤ b)
    (hb' : b ≤ Δ - 1) {t : ℂ} (ht : InTarget ρ a b t) : ‖t‖ ≤ max 1 (Rad ρ a b) := by
  rcases ht with rfl | ht
  · simp
  · exact ht.trans (le_max_right _ _)

/-- `|αt| < 1` on `𝒯°_{a,b}` when `|α| < ρ`; in particular `1 - αt ≠ 0`. -/
theorem InTarget.one_sub_ne {a b : ℕ} (ha : 1 ≤ a) (ha' : a ≤ Δ - 1) (hb : 1 ≤ b)
    (hb' : b ≤ Δ - 1) {α t : ℂ} (hα : ‖α‖ < ρ) (ht : InTarget ρ a b t) : 1 - α * t ≠ 0 := by
  have ht' : ‖t‖ ≤ max 1 (Rad ρ a b) := ht.norm_le h ha ha' hb hb'
  have hmax_pos : 0 < max 1 (Rad ρ a b) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hlt : ‖α * t‖ < 1 := by
    calc ‖α * t‖ = ‖α‖ * ‖t‖ := norm_mul α t
      _ ≤ ‖α‖ * max 1 (Rad ρ a b) := by gcongr
      _ < ρ * max 1 (Rad ρ a b) := by gcongr
      _ ≤ 1 := rho_mul_max_Rad_le_one h ha ha' hb hb'
  intro hz
  have : α * t = 1 := (sub_eq_zero.mp hz).symm
  rw [this, norm_one] at hlt
  exact lt_irrefl 1 hlt

/-- **Proposition 3.1, series step.** -/
theorem inTarget_series {a b a' b' : ℕ} (ha : 1 ≤ a) (ha' : a ≤ Δ - 1) (hb : 1 ≤ b)
    (hb' : b ≤ Δ - 1) (ha₂ : 1 ≤ a') (ha₂' : a' ≤ Δ - 1) (hb₂ : 1 ≤ b') (hb₂' : b' ≤ Δ - 1)
    {α t₁ t₂ : ℂ} (hα : ‖α‖ < ρ) (h₁ : InTarget ρ a b' t₁) (h₂ : InTarget ρ a' b t₂) :
    InTarget ρ a b (α * t₁ * t₂) := by
  refine Or.inr ?_
  have h₁' := h₁.norm_le h ha ha' hb₂ hb₂'
  have h₂' := h₂.norm_le h ha₂ ha₂' hb hb'
  calc ‖α * t₁ * t₂‖ = ‖α‖ * ‖t₁‖ * ‖t₂‖ := by rw [norm_mul, norm_mul]
    _ ≤ ρ * ‖t₁‖ * ‖t₂‖ := by gcongr
    _ ≤ Rad ρ a b := series_bound h ha ha' hb hb' ha₂ ha₂' hb₂ hb₂' (norm_nonneg t₁) h₁'
        (norm_nonneg t₂) h₂'

/-- **Proposition 3.1, parallel step.** -/
theorem inTarget_parallel {a₁ a₂ b₁ b₂ : ℕ} (ha₁ : 1 ≤ a₁) (ha₂ : 1 ≤ a₂) (hb₁ : 1 ≤ b₁)
    (hb₂ : 1 ≤ b₂) (ha : a₁ + a₂ ≤ Δ - 1) (hb : b₁ + b₂ ≤ Δ - 1) {α t₁ t₂ : ℂ} (hα : ‖α‖ < ρ)
    (h₁ : InTarget ρ a₁ b₁ t₁) (h₂ : InTarget ρ a₂ b₂ t₂) :
    1 - α * t₁ * t₂ ≠ 0 ∧ InTarget ρ (a₁ + a₂) (b₁ + b₂) (tpar α t₁ t₂) := by
  have ha₁' : a₁ ≤ Δ - 1 := by omega
  have ha₂' : a₂ ≤ Δ - 1 := by omega
  have hb₁' : b₁ ≤ Δ - 1 := by omega
  have hb₂' : b₂ ≤ Δ - 1 := by omega
  rcases h₂ with rfl | ht₂
  · have hne := h₁.one_sub_ne h ha₁ ha₁' hb₁ hb₁' hα
    refine ⟨by simpa only [mul_one] using hne, Or.inl ?_⟩
    exact tpar_one_right hne
  rcases h₁ with rfl | ht₁
  · have hne := InTarget.one_sub_ne h ha₂ ha₂' hb₂ hb₂' hα (Or.inr ht₂)
    refine ⟨by simpa only [mul_one] using hne, Or.inl ?_⟩
    exact tpar_one_left hne
  obtain ⟨hρlt, hP⟩ := parallel_bound h ha₁ ha₂ hb₁ hb₂ ha hb
  obtain ⟨hden, htpar⟩ := norm_tpar_le h.pos.le hα.le ht₁ ht₂ hρlt
  have hne : 1 - α * t₁ * t₂ ≠ 0 := by
    intro hz
    rw [hz, norm_zero] at hden
    linarith
  exact ⟨hne, Or.inr (htpar.trans hP)⟩

/-- **Lemma 3.2 (closing).** -/
theorem inTarget_closing {a₁ a₂ b₁ b₂ : ℕ} (ha₁ : 1 ≤ a₁) (ha₂ : 1 ≤ a₂) (hb₁ : 1 ≤ b₁)
    (hb₂ : 1 ≤ b₂) (ha₁' : a₁ ≤ Δ - 1) (ha₂' : a₂ ≤ Δ - 1) (hb₁' : b₁ ≤ Δ - 1)
    (hb₂' : b₂ ≤ Δ - 1) (ha : a₁ + a₂ ≤ Δ) (hb : b₁ + b₂ ≤ Δ) {α t₁ t₂ : ℂ} (hα : ‖α‖ < ρ)
    (h₁ : InTarget ρ a₁ b₁ t₁) (h₂ : InTarget ρ a₂ b₂ t₂) : 1 - α * t₁ * t₂ ≠ 0 := by
  have h₁' := h₁.norm_le h ha₁ ha₁' hb₁ hb₁'
  have h₂' := h₂.norm_le h ha₂ ha₂' hb₂ hb₂'
  have hM₁ : 0 < max 1 (Rad ρ a₁ b₁) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hM₂ : 0 < max 1 (Rad ρ a₂ b₂) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hlt : ‖α * t₁ * t₂‖ < 1 := by
    calc ‖α * t₁ * t₂‖ = ‖α‖ * ‖t₁‖ * ‖t₂‖ := by rw [norm_mul, norm_mul]
      _ ≤ ‖α‖ * max 1 (Rad ρ a₁ b₁) * max 1 (Rad ρ a₂ b₂) := by gcongr
      _ < ρ * max 1 (Rad ρ a₁ b₁) * max 1 (Rad ρ a₂ b₂) := by gcongr
      _ ≤ 1 := closing_bound h ha₁ ha₂ hb₁ hb₂ ha₁' ha₂' hb₁' hb₂' ha hb
  intro hz
  have : α * t₁ * t₂ = 1 := (sub_eq_zero.mp hz).symm
  rw [this, norm_one] at hlt
  exact lt_irrefl 1 hlt

end

end BHSWConj61

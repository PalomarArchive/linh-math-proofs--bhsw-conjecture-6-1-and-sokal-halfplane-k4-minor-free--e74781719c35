module

public import Multigraph

/-!
# Reductions: one step of the master induction (Proposition 3.1, Lemma 3.2)

Throughout, `Thr Δ ρ` holds (`ρ = ρ⋆_Δ`) and `|q-1| > 1/ρ`, so `q ∉ {0,1}` and `|α_q| < ρ`.
Each lemma takes the induction hypothesis `IH` (the master statement for multigraphs with fewer
effective edges) and proves `ZE q E₀ ≠ 0` for a `Good` multigraph `E₀` in one configuration:
* `reduce_pendant`: an end of an effective edge lies on no other edge
  (`Z = (1 + v/q) Z'`, `q + v = q/(1-αt) ≠ 0`);
* `reduce_parallel`: two effective edges with the same terminals. If both terminal-sums are
  `≤ Δ-1` they merge into one certified edge of type `(a₁+a₂, b₁+b₂)` with transmissivity
  `t₁ ∥ t₂` (parallel step of Proposition 3.1, same underlying graph, same loads); otherwise a
  terminal has load exactly `Δ` from these two edges, the merged edge is pendant there, and the
  closing Lemma 3.2 gives a nonzero factor;
* `reduce_series`: a vertex `x` on exactly two effective edges `ux`, `xw` with `u ≠ w`: they merge
  into one certified edge `uw` of type `(a₁, b₂)` with transmissivity `αt₁t₂` (series step of
  Proposition 3.1); the new underlying graph is a subgraph of the contraction of `ux`.
-/

@[expose] public section

namespace BHSWConj61

variable {V : Type*} [Fintype V] [DecidableEq V] {Δ : ℕ} {ρ : ℝ} {q : ℂ}

theorem q_ne_zero_of (h : Thr Δ ρ) (hq : 1 / ρ < ‖q - 1‖) : q ≠ 0 := by
  have h1 : 1 < ‖q - 1‖ := lt_trans (one_lt_one_div h.pos h.lt_one) hq
  intro hz
  subst hz
  simp at h1

theorem q_ne_one_of (h : Thr Δ ρ) (hq : 1 / ρ < ‖q - 1‖) : q ≠ 1 := by
  have h1 : 1 < ‖q - 1‖ := lt_trans (one_lt_one_div h.pos h.lt_one) hq
  intro hz
  subst hz
  norm_num at h1

theorem norm_alphaOf_lt (h : Thr Δ ρ) (hq : 1 / ρ < ‖q - 1‖) : ‖alphaOf q‖ < ρ := by
  rw [norm_alphaOf]
  have hpos : 0 < ‖q - 1‖ := lt_trans (div_pos one_pos h.pos) hq
  rw [div_lt_iff₀ hpos]
  have hmul : 1 < ‖q - 1‖ * ρ := by
    have := (div_lt_iff₀ h.pos).mp hq
    linarith
  linarith

/-- **Pendant reduction step.** -/
theorem reduce_pendant (h : Thr Δ ρ) (hq : 1 / ρ < ‖q - 1‖) {e : TEdge V}
    {E : Multiset (TEdge V)} (hG : Good Δ ρ (e ::ₘ E)) (hx : ∀ f ∈ E, e.w ∉ f.ends)
    (IH : ∀ F : Multiset (TEdge V), Multiset.card F < Multiset.card (e ::ₘ E) →
      Good Δ ρ F → ZE q F ≠ 0) : ZE q (e ::ₘ E) ≠ 0 := by
  have hq0 := q_ne_zero_of h hq
  have hα := norm_alphaOf_lt h hq
  obtain ⟨huw, ha1, ha2, hb1, hb2, ht⟩ := hG.1 e (Multiset.mem_cons_self e E)
  have hne : 1 - alphaOf q * e.t ≠ 0 := ht.one_sub_ne h ha1 ha2 hb1 hb2 hα
  have hZ : ZE q (e ::ₘ E) = (1 + wt q e.t / q) * ZE q E :=
    Zm_pendant TEdge.ends (fun f => wt q f.t) q hq0
      (show e.ends = s(e.w, e.u) from Sym2.eq_swap) huw hx
  rw [hZ]
  refine mul_ne_zero ?_ (IH E (by simp) (Good.mono (Multiset.le_cons_self E e) hG))
  rw [one_add_div hq0]
  exact div_ne_zero (q_add_wt_ne_zero hq0 hne) hq0

/-- **Parallel reduction step** (parallel step of Proposition 3.1, or closing Lemma 3.2). -/
theorem reduce_parallel (h : Thr Δ ρ) (hq : 1 / ρ < ‖q - 1‖) {e₁ e₂ : TEdge V}
    {E : Multiset (TEdge V)} (hG : Good Δ ρ (e₁ ::ₘ e₂ ::ₘ E)) (hu : e₁.u = e₂.u)
    (hw : e₁.w = e₂.w)
    (IH : ∀ F : Multiset (TEdge V), Multiset.card F < Multiset.card (e₁ ::ₘ e₂ ::ₘ E) →
      Good Δ ρ F → ZE q F ≠ 0) : ZE q (e₁ ::ₘ e₂ ::ₘ E) ≠ 0 := by
  have hq0 := q_ne_zero_of h hq
  have hq1 := q_ne_one_of h hq
  have hα := norm_alphaOf_lt h hq
  obtain ⟨huw₁, ha₁_lo, ha₁_hi, hb₁_lo, hb₁_hi, ht₁⟩ :=
    hG.1 e₁ (Multiset.mem_cons_self _ _)
  obtain ⟨_, ha₂_lo, ha₂_hi, hb₂_lo, hb₂_hi, ht₂⟩ :=
    hG.1 e₂ (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
  have h₁_ne : 1 - alphaOf q * e₁.t ≠ 0 := ht₁.one_sub_ne h ha₁_lo ha₁_hi hb₁_lo hb₁_hi hα
  have h₂_ne : 1 - alphaOf q * e₂.t ≠ 0 := ht₂.one_sub_ne h ha₂_lo ha₂_hi hb₂_lo hb₂_hi hα
  have h12_ends : e₁.ends = e₂.ends := by simp [TEdge.ends, hu, hw]
  set a := e₁.a + e₂.a
  set b := e₁.b + e₂.b
  set t' := tpar (alphaOf q) e₁.t e₂.t
  set e : TEdge V := ⟨e₁.u, e₁.w, a, b, t'⟩
  have hpar_Z : ∀ (h12 : 1 - alphaOf q * e₁.t * e₂.t ≠ 0),
      ZE q (e₁ ::ₘ e₂ ::ₘ E) = ZE q (e ::ₘ E) := fun h12 =>
    Zm_parallel TEdge.ends (fun f => wt q f.t) q h12_ends rfl
      (wt_tpar hq0 hq1 h₁_ne h₂_ne h12)
  by_cases hsum : a ≤ Δ - 1 ∧ b ≤ Δ - 1
  · obtain ⟨h12_ne, ht'⟩ := inTarget_parallel h ha₁_lo ha₂_lo hb₁_lo hb₂_lo hsum.1 hsum.2 hα ht₁ ht₂
    rw [hpar_Z h12_ne]
    refine IH (e ::ₘ E) (by simp) ⟨?_, ?_, ?_⟩
    · intro f hf
      rcases Multiset.mem_cons.mp hf with rfl | hfE
      · exact ⟨huw₁, Nat.le_add_right_of_le ha₁_lo, hsum.1, Nat.le_add_right_of_le hb₁_lo, hsum.2, ht'⟩
      · exact hG.1 f (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hfE))
    · intro y
      have hle_orig := hG.2.1 y
      rw [load_cons, load_cons] at hle_orig
      rw [load_cons]
      have hload_e : loadAt y e = loadAt y e₁ + loadAt y e₂ := by
        unfold loadAt
        simp only [e, a, b, hu, hw]
        split_ifs <;> omega
      omega
    · intro hmin
      apply hG.2.2
      refine HasK4Minor.mono ?_ hmin
      intro x y ⟨hxy, f, hf, hfe⟩
      refine ⟨hxy, ?_⟩
      rcases Multiset.mem_cons.mp hf with rfl | hfE
      · exact ⟨e₁, Multiset.mem_cons_self _ _, hfe⟩
      · exact ⟨f, Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hfE), hfe⟩
  · have ha_load : e₁.a + e₂.a + load E e₁.u ≤ Δ := by
      have := hG.2.1 e₁.u
      rw [load_cons, load_cons] at this
      have h1 : loadAt e₁.u e₁ = e₁.a := by unfold loadAt; simp [huw₁.symm]
      have h2 : loadAt e₁.u e₂ = e₂.a := by unfold loadAt; simp [← hu, ← hw, huw₁.symm]
      omega
    have hb_load : e₁.b + e₂.b + load E e₁.w ≤ Δ := by
      have := hG.2.1 e₁.w
      rw [load_cons, load_cons] at this
      have h1 : loadAt e₁.w e₁ = e₁.b := by unfold loadAt; simp [huw₁]
      have h2 : loadAt e₁.w e₂ = e₂.b := by unfold loadAt; simp [← hu, ← hw, huw₁]
      omega
    have h12_ne := inTarget_closing h ha₁_lo ha₂_lo hb₁_lo hb₂_lo ha₁_hi ha₂_hi hb₁_hi hb₂_hi
      (by omega) (by omega) hα ht₁ ht₂
    rw [hpar_Z h12_ne]
    have hGE : Good Δ ρ E := Good.mono
      (le_trans (Multiset.le_cons_self E e₂) (Multiset.le_cons_self (e₂ ::ₘ E) e₁)) hG
    have hfac_ne : 1 + wt q t' / q ≠ 0 := by
      rw [one_add_div hq0, wt_tpar hq0 hq1 h₁_ne h₂_ne h12_ne]
      exact div_ne_zero (q_add_wt_par_ne_zero hq0 hq1 h₁_ne h₂_ne h12_ne) hq0
    have hE_ne : ZE q E ≠ 0 := IH E (by simp) hGE
    have hbig : Δ ≤ b ∨ Δ ≤ a := by omega
    rcases hbig with hbΔ | haΔ
    · have hload0 : load E e₁.w = 0 := by omega
      have hxw : ∀ f ∈ E, e₁.w ∉ f.ends := not_mem_ends_of_load_eq_zero hGE.1 hload0
      have hZ : ZE q (e ::ₘ E) = (1 + wt q t' / q) * ZE q E :=
        Zm_pendant TEdge.ends (fun f => wt q f.t) q hq0
          (show e.ends = s(e₁.w, e₁.u) from Sym2.eq_swap) huw₁ hxw
      rw [hZ]
      exact mul_ne_zero hfac_ne hE_ne
    · have hload0 : load E e₁.u = 0 := by omega
      have hxu : ∀ f ∈ E, e₁.u ∉ f.ends := not_mem_ends_of_load_eq_zero hGE.1 hload0
      have hZ : ZE q (e ::ₘ E) = (1 + wt q t' / q) * ZE q E :=
        Zm_pendant TEdge.ends (fun f => wt q f.t) q hq0
          (show e.ends = s(e₁.u, e₁.w) from rfl) huw₁.symm hxu
      rw [hZ]
      exact mul_ne_zero hfac_ne hE_ne

/-- **Series reduction step** (series step of Proposition 3.1). -/
theorem reduce_series (h : Thr Δ ρ) (hq : 1 / ρ < ‖q - 1‖) {e₁ e₂ : TEdge V}
    {E : Multiset (TEdge V)} (hG : Good Δ ρ (e₁ ::ₘ e₂ ::ₘ E)) (hx : e₁.w = e₂.u)
    (huw : e₁.u ≠ e₂.w) (hE : ∀ f ∈ E, e₁.w ∉ f.ends)
    (IH : ∀ F : Multiset (TEdge V), Multiset.card F < Multiset.card (e₁ ::ₘ e₂ ::ₘ E) →
      Good Δ ρ F → ZE q F ≠ 0) : ZE q (e₁ ::ₘ e₂ ::ₘ E) ≠ 0 := by
  have hq0 := q_ne_zero_of h hq
  have hq1 := q_ne_one_of h hq
  have hα := norm_alphaOf_lt h hq
  obtain ⟨huw₁, ha₁_lo, ha₁_hi, hb₁_lo, hb₁_hi, ht₁⟩ :=
    hG.1 e₁ (Multiset.mem_cons_self _ _)
  obtain ⟨huw₂, ha₂_lo, ha₂_hi, hb₂_lo, hb₂_hi, ht₂⟩ :=
    hG.1 e₂ (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
  have h₁_ne : 1 - alphaOf q * e₁.t ≠ 0 := ht₁.one_sub_ne h ha₁_lo ha₁_hi hb₁_lo hb₁_hi hα
  have h₂_ne : 1 - alphaOf q * e₂.t ≠ 0 := ht₂.one_sub_ne h ha₂_lo ha₂_hi hb₂_lo hb₂_hi hα
  have ht' : InTarget ρ e₁.a e₂.b (alphaOf q * e₁.t * e₂.t) :=
    inTarget_series h ha₁_lo ha₁_hi hb₂_lo hb₂_hi ha₂_lo ha₂_hi hb₁_lo hb₁_hi hα ht₁ ht₂
  have h12_ne : 1 - alphaOf q * (alphaOf q * e₁.t * e₂.t) ≠ 0 :=
    ht'.one_sub_ne h ha₁_lo ha₁_hi hb₂_lo hb₂_hi hα
  obtain ⟨hsum_ne, hwt_eq⟩ := series_wt hq0 hq1 h₁_ne h₂_ne h12_ne
  set e : TEdge V := ⟨e₁.u, e₂.w, e₁.a, e₂.b, alphaOf q * e₁.t * e₂.t⟩
  have hZ : ZE q (e₁ ::ₘ e₂ ::ₘ E) =
      (q + wt q e₁.t + wt q e₂.t) / q * ZE q (e ::ₘ E) :=
    Zm_series TEdge.ends (fun f => wt q f.t) q hq0
      (show e₁.ends = s(e₁.w, e₁.u) from Sym2.eq_swap)
      (show e₂.ends = s(e₁.w, e₂.w) by simp [TEdge.ends, hx])
      huw₁ (by rw [hx]; exact huw₂.symm) hE rfl hwt_eq
  rw [hZ]
  refine mul_ne_zero (div_ne_zero hsum_ne hq0) (IH (e ::ₘ E) (by simp) ⟨?_, ?_, ?_⟩)
  · intro f hf
    rcases Multiset.mem_cons.mp hf with rfl | hfE
    · exact ⟨huw, ha₁_lo, ha₁_hi, hb₂_lo, hb₂_hi, ht'⟩
    · exact hG.1 f (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hfE))
  · intro y
    have hle_orig := hG.2.1 y
    rw [load_cons, load_cons] at hle_orig
    rw [load_cons]
    have hload_e : loadAt y e ≤ loadAt y e₁ + loadAt y e₂ := by
      unfold loadAt
      simp only [e]
      split_ifs <;> omega
    omega
  · intro hmin
    apply hG.2.2
    have hux_adj : (under (e₁ ::ₘ e₂ ::ₘ E)).Adj e₁.u e₁.w :=
      ⟨huw₁, e₁, Multiset.mem_cons_self _ _, rfl⟩
    refine HasK4Minor.of_contract hux_adj (HasK4Minor.mono ?_ hmin)
    intro a b ⟨hab, f, hf, hfe⟩
    have hxw_adj : (under (e₁ ::ₘ e₂ ::ₘ E)).Adj e₁.w e₂.w :=
      ⟨by rw [hx]; exact huw₂, e₂, Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _),
        by simp [TEdge.ends, hx]⟩
    rcases Multiset.mem_cons.mp hf with rfl | hfE
    · have hpair : (a = e₁.u ∧ b = e₂.w) ∨ (a = e₂.w ∧ b = e₁.u) :=
        Sym2.eq_iff.mp hfe.symm
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hab, huw₁, by rw [hx]; exact huw₂.symm, Or.inr (Or.inl ⟨rfl, hxw_adj⟩)⟩
      · exact ⟨hab, by rw [hx]; exact huw₂.symm, huw₁, Or.inr (Or.inr ⟨rfl, hxw_adj.symm⟩)⟩
    · have ha_ne : a ≠ e₁.w := by
        intro ha; subst ha
        exact hE f hfE (by rw [hfe]; simp)
      have hb_ne : b ≠ e₁.w := by
        intro hb; subst hb
        exact hE f hfE (by rw [hfe]; simp)
      exact ⟨hab, ha_ne, hb_ne,
        Or.inl ⟨hab, f, Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hfE), hfe⟩⟩

end BHSWConj61

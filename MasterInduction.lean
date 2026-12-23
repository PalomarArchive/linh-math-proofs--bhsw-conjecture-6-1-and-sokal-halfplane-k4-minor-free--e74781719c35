module

public import Reductions
public import Dirac

/-!
# MasterInduction: nonvanishing of the partition function (Proposition 3.1 + Lemma 3.2)

**Theorem.** If `Thr Δ ρ` and `|q-1| > 1/ρ`, every `Good` multigraph of effective edges has
`ZE q E ≠ 0`.

Proof by strong induction on the number of effective edges. With no edges `Z = q^{|V|} ≠ 0`.
Otherwise the underlying simple graph `under E` has an edge and no `K₄` minor, so by Dirac's
theorem it has a vertex `x` with one or two neighbours. Looking at the effective edges at `x`
(oriented, by `TEdge.flip`, so that `x` is the `w`-end of the first one):
* two of them have the same terminals → `reduce_parallel`;
* otherwise there is one of them → `reduce_pendant`, or two of them to distinct neighbours
  `u ≠ w` → `reduce_series`.
This is the induction over a series–parallel decomposition of each block of the graph
(Duffin's theorem (SP) is replaced by Dirac's theorem applied to the reduced graph).
-/

@[expose] public section

namespace BHSWConj61

variable {V : Type*} [Fintype V] [DecidableEq V] {Δ : ℕ} {ρ : ℝ} {q : ℂ}

/-- **Master induction.** -/
theorem ZE_ne_zero (h : Thr Δ ρ) (hq : 1 / ρ < ‖q - 1‖) (E : Multiset (TEdge V))
    (hE : Good Δ ρ E) : ZE q E ≠ 0 := by
  classical
  have hq0 : q ≠ 0 := q_ne_zero_of h hq
  suffices ∀ n (E : Multiset (TEdge V)), Multiset.card E = n → Good Δ ρ E → ZE q E ≠ 0 from
    this _ E rfl hE
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro E hcard hE
    have IH : ∀ F : Multiset (TEdge V), Multiset.card F < Multiset.card E →
        Good Δ ρ F → ZE q F ≠ 0 := fun F hF hGF => ih (Multiset.card F) (hcard ▸ hF) F rfl hGF
    -- Base case: empty multigraph has partition function q^{|V|} ≠ 0.
    by_cases hE0 : E = 0
    · subst hE0
      change Zm TEdge.ends (fun e => wt q e.t) q 0 ≠ 0
      rw [Zm_zero]
      exact pow_ne_zero _ hq0
    -- Nonempty multigraph: underlying simple graph has an edge, so Dirac gives x with 1 ≤ deg x ≤ 2.
    obtain ⟨e₀, he₀⟩ := Multiset.exists_mem_of_ne_zero hE0
    have hdeg0 : 0 < (under E).degree e₀.u := by
      rw [SimpleGraph.degree_pos_iff_exists_adj]
      exact ⟨e₀.w, (hE.1 e₀ he₀).1, e₀, he₀, rfl⟩
    obtain ⟨x, hx_pos, hx_le⟩ := exists_low_degree (under E) hE.2.2 ⟨e₀.u, hdeg0⟩
    -- Partition E into edges incident to x and edges not incident to x.
    let Ex : Multiset (TEdge V) := E.filter (fun f => x ∈ f.ends)
    let Er : Multiset (TEdge V) := E.filter (fun f => x ∉ f.ends)
    have hdecomp : Ex + Er = E := Multiset.filter_add_not (fun f => x ∈ f.ends) E
    have hEr : ∀ f ∈ Er, x ∉ f.ends := fun f hf => (Multiset.mem_filter.mp hf).2
    -- Helper: flipping the head edge preserves Good and ZE.
    have flip_head : ∀ (e : TEdge V) (R : Multiset (TEdge V)),
        Good Δ ρ (e ::ₘ R) →
        (Good Δ ρ (e.flip ::ₘ R) →
          (∀ F : Multiset (TEdge V), Multiset.card F < Multiset.card (e.flip ::ₘ R) → Good Δ ρ F → ZE q F ≠ 0) →
          ZE q (e.flip ::ₘ R) ≠ 0) →
        (∀ F : Multiset (TEdge V), Multiset.card F < Multiset.card (e ::ₘ R) → Good Δ ρ F → ZE q F ≠ 0) →
        ZE q (e ::ₘ R) ≠ 0 := by
      intro e R hGR hstep hIH
      rw [← ZE_flip q e R]
      exact hstep (Good.flip hGR) (by simpa using hIH)
    -- Case A: two edges at x share the same unordered endpoints (parallel reduction).
    by_cases hpar : ∃ f₁ ∈ Ex, ∃ f₂ ∈ Ex.erase f₁, f₂.ends = f₁.ends
    · obtain ⟨f₁, hf₁, f₂, hf₂, h12⟩ := hpar
      set E' : Multiset (TEdge V) := (Ex.erase f₁).erase f₂ + Er
      have heq : f₁ ::ₘ f₂ ::ₘ E' = E := by
        calc f₁ ::ₘ f₂ ::ₘ ((Ex.erase f₁).erase f₂ + Er)
            = f₁ ::ₘ (f₂ ::ₘ (Ex.erase f₁).erase f₂) + Er := by simp [Multiset.cons_add]
          _ = f₁ ::ₘ Ex.erase f₁ + Er := by rw [Multiset.cons_erase hf₂]
          _ = Ex + Er := by rw [Multiset.cons_erase hf₁]
          _ = E := hdecomp
      have hG' : Good Δ ρ (f₁ ::ₘ f₂ ::ₘ E') := heq.symm ▸ hE
      have IH' : ∀ F, Multiset.card F < Multiset.card (f₁ ::ₘ f₂ ::ₘ E') →
          Good Δ ρ F → ZE q F ≠ 0 := heq.symm ▸ IH
      rw [← heq]
      have hsym : (f₂.u = f₁.u ∧ f₂.w = f₁.w) ∨ (f₂.u = f₁.w ∧ f₂.w = f₁.u) :=
        Sym2.eq_iff.mp h12
      rcases hsym with ⟨hu, hw⟩ | ⟨huw, hwu⟩
      · exact reduce_parallel h hq hG' hu.symm hw.symm IH'
      · rw [Multiset.cons_swap]
        apply flip_head f₂ (f₁ ::ₘ E') (by rwa [Multiset.cons_swap])
        · intro hG2 hIH2
          rw [Multiset.cons_swap]
          exact reduce_parallel h hq (by rwa [Multiset.cons_swap])
            (by simpa [TEdge.flip] using hwu.symm)
            (by simpa [TEdge.flip] using huw.symm)
            (by simpa [Multiset.cons_swap] using hIH2)
        · exact by simpa [Multiset.cons_swap] using IH'
    -- Case B: distinct edges in Ex have distinct unordered endpoints.
    -- Map each edge in Ex to its other endpoint; injectivity bounds Ex.card ≤ deg(x) ≤ 2.
    have hEx_le : Ex.card ≤ 2 := by
      let other : TEdge V → V := fun f => if f.u = x then f.w else f.u
      have hother_ends : ∀ f ∈ Ex, f.ends = s(x, other f) := by
        intro f hf
        have hmem : x = f.u ∨ x = f.w := Sym2.mem_iff.mp (Multiset.mem_filter.mp hf).2
        dsimp only [other]
        by_cases hfx : f.u = x
        · simp [hfx, TEdge.ends]
        · have hfw : f.w = x := by
            rcases hmem with rfl | rfl
            · exact (hfx rfl).elim
            · rfl
          simp [hfx, hfw, TEdge.ends, Sym2.eq_swap]
      have hnodup_map : ∀ s : Multiset (TEdge V),
          (∀ a ∈ s, ∀ b ∈ s.erase a, other b ≠ other a) → (s.map other).Nodup := by
        intro s
        induction s using Multiset.induction_on with
        | empty => simp
        | cons a s ih =>
          intro hdiff
          rw [Multiset.map_cons, Multiset.nodup_cons]
          refine ⟨?_, ih fun c hc d hd => hdiff c (Multiset.mem_cons_of_mem hc) d ?_⟩
          · intro hmem
            obtain ⟨b, hb, hgb⟩ := Multiset.mem_map.mp hmem
            exact hdiff a (Multiset.mem_cons_self a s) b (by simpa using hb) hgb
          · by_cases hca : c = a
            · subst hca
              simp only [Multiset.erase_cons_head]
              exact Multiset.mem_of_le (Multiset.erase_le _ _) hd
            · rw [Multiset.erase_cons_tail s (Ne.symm hca)]
              exact Multiset.mem_cons_of_mem hd
      have hnodup : (Ex.map other).Nodup := hnodup_map Ex fun f₁ hf₁ f₂ hf₂ heq_o => by
        apply hpar
        refine ⟨f₁, hf₁, f₂, hf₂, ?_⟩
        rw [hother_ends f₂ (Multiset.mem_of_le (Multiset.erase_le _ _) hf₂),
            hother_ends f₁ hf₁, heq_o]
      have hsub : (Ex.map other).toFinset ⊆ (under E).neighborFinset x := by
        intro y hy
        obtain ⟨f, hf, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hy)
        have hfE : f ∈ E := (Multiset.mem_filter.mp hf).1
        rw [SimpleGraph.mem_neighborFinset]
        refine ⟨?_, f, hfE, hother_ends f hf⟩
        have hne : f.u ≠ f.w := (hE.1 f hfE).1
        dsimp only [other]
        by_cases hfx : f.u = x
        · simp [hfx]; exact hfx ▸ hne
        · simp [hfx]; exact Ne.symm hfx
      calc Ex.card
          = (Ex.map other).card := (Multiset.card_map other Ex).symm
        _ = (Ex.map other).toFinset.card := (Multiset.toFinset_card_of_nodup hnodup).symm
        _ ≤ ((under E).neighborFinset x).card := Finset.card_le_card hsub
        _ = (under E).degree x := SimpleGraph.card_neighborFinset_eq_degree _ _
        _ ≤ 2 := hx_le
    have hEx_pos : 0 < Ex.card := by
      rw [SimpleGraph.degree_pos_iff_exists_adj] at hx_pos
      obtain ⟨y, _, f, hfE, hfends⟩ := hx_pos
      have hfEx : f ∈ Ex := Multiset.mem_filter.mpr ⟨hfE, by rw [hfends]; exact Sym2.mem_mk_left x y⟩
      exact Multiset.card_pos_iff_exists_mem.mpr ⟨f, hfEx⟩
    have hcases : Ex.card = 1 ∨ Ex.card = 2 := by omega
    rcases hcases with h1 | h2
    -- Subcase B1: Ex has exactly 1 edge (pendant reduction).
    · obtain ⟨f, hf⟩ := Multiset.card_eq_one.mp h1
      have heq : f ::ₘ Er = E := by
        calc f ::ₘ Er = {f} + Er := rfl
          _ = Ex + Er := by rw [← hf]
          _ = E := hdecomp
      have hG' : Good Δ ρ (f ::ₘ Er) := heq.symm ▸ hE
      have IH' : ∀ F, Multiset.card F < Multiset.card (f ::ₘ Er) →
          Good Δ ρ F → ZE q F ≠ 0 := heq.symm ▸ IH
      have hfEx : f ∈ Ex := by rw [hf]; simp
      have hmem : f.u = x ∨ f.w = x := by
        have := Sym2.mem_iff.mp (Multiset.mem_filter.mp hfEx).2
        tauto
      rw [← heq]
      rcases hmem with hfu | hfw
      · apply flip_head f Er hG'
        · intro hG2 hIH2
          exact reduce_pendant h hq hG2 (by simpa [TEdge.flip, hfu] using hEr) hIH2
        · exact IH'
      · exact reduce_pendant h hq hG' (by simpa [hfw] using hEr) IH'
    -- Subcase B2: Ex has exactly 2 edges with distinct endpoints (series reduction).
    · obtain ⟨f₁, f₂, hf⟩ := Multiset.card_eq_two.mp h2
      have heq : f₁ ::ₘ f₂ ::ₘ Er = E := by
        calc f₁ ::ₘ f₂ ::ₘ Er = (f₁ ::ₘ f₂ ::ₘ 0) + Er := by simp [Multiset.cons_add]
          _ = {f₁, f₂} + Er := rfl
          _ = Ex + Er := by rw [← hf]
          _ = E := hdecomp
      have hG' : Good Δ ρ (f₁ ::ₘ f₂ ::ₘ Er) := heq.symm ▸ hE
      have IH' : ∀ F, Multiset.card F < Multiset.card (f₁ ::ₘ f₂ ::ₘ Er) →
          Good Δ ρ F → ZE q F ≠ 0 := heq.symm ▸ IH
      have hf₁Ex : f₁ ∈ Ex := by rw [hf]; simp
      have hf₂Ex : f₂ ∈ Ex := by rw [hf]; simp
      have hf₂_ne : f₂.ends ≠ f₁.ends := fun hsame =>
        hpar ⟨f₁, hf₁Ex, f₂, by rw [hf]; simp, hsame⟩
      -- Helper to finish once f₁.w = x and f₂.u = x.
      have finish_series : ∀ (g₁ g₂ : TEdge V),
          Good Δ ρ (g₁ ::ₘ g₂ ::ₘ Er) →
          g₁.w = x → g₂.u = x → g₂.ends ≠ g₁.ends →
          (∀ F : Multiset (TEdge V), Multiset.card F < Multiset.card (g₁ ::ₘ g₂ ::ₘ Er) →
            Good Δ ρ F → ZE q F ≠ 0) →
          ZE q (g₁ ::ₘ g₂ ::ₘ Er) ≠ 0 := by
        intro g₁ g₂ hGg hg1w hg2u hgne hIHg
        have huw : g₁.u ≠ g₂.w := by
          intro hsame
          apply hgne
          simp [TEdge.ends, hg1w, hg2u, hsame, Sym2.eq_swap]
        exact reduce_series h hq hGg (hg1w.trans hg2u.symm) huw
          (by simpa [hg1w] using hEr) hIHg
      -- Helper to orient g₂ so g₂.u = x once g₁.w = x.
      have orient_second : ∀ (g₁ g₂ : TEdge V),
          Good Δ ρ (g₁ ::ₘ g₂ ::ₘ Er) →
          g₁.w = x → x ∈ g₂.ends → g₂.ends ≠ g₁.ends →
          (∀ F : Multiset (TEdge V), Multiset.card F < Multiset.card (g₁ ::ₘ g₂ ::ₘ Er) →
            Good Δ ρ F → ZE q F ≠ 0) →
          ZE q (g₁ ::ₘ g₂ ::ₘ Er) ≠ 0 := by
        intro g₁ g₂ hGg hg1w hg2x hgne hIHg
        have hmem2 : g₂.u = x ∨ g₂.w = x := by
          have := Sym2.mem_iff.mp hg2x; tauto
        rcases hmem2 with hg2u | hg2w
        · exact finish_series g₁ g₂ hGg hg1w hg2u hgne hIHg
        · rw [Multiset.cons_swap]
          apply flip_head g₂ (g₁ ::ₘ Er) (by rwa [Multiset.cons_swap])
          · intro hG2 hIH2
            rw [Multiset.cons_swap]
            exact finish_series g₁ g₂.flip (by rwa [Multiset.cons_swap]) hg1w
              (by simpa [TEdge.flip] using hg2w) (by simpa using hgne)
              (by simpa [Multiset.cons_swap] using hIH2)
          · exact by simpa [Multiset.cons_swap] using hIHg
      have hmem1 : f₁.u = x ∨ f₁.w = x := by
        have := Sym2.mem_iff.mp (Multiset.mem_filter.mp hf₁Ex).2; tauto
      have hf₂x : x ∈ f₂.ends := (Multiset.mem_filter.mp hf₂Ex).2
      rw [← heq]
      rcases hmem1 with hf₁u | hf₁w
      · apply flip_head f₁ (f₂ ::ₘ Er) hG'
        · intro hG1 hIH1
          exact orient_second f₁.flip f₂ hG1 (by simpa [TEdge.flip] using hf₁u) hf₂x
            (by simpa using hf₂_ne) hIH1
        · exact IH'
      · exact orient_second f₁ f₂ hG' hf₁w hf₂x hf₂_ne IH'

end BHSWConj61

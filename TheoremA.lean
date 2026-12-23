module

public import MasterInduction

/-!
# TheoremA: the zero-free region for bounded-degree `K₄`-minor-free graphs (Theorem A)

**Theorem A (chromatic case).** Let `Δ ≥ 3`, `ρ = ρ⋆_Δ`, and let `G` be a finite simple graph
with no `K₄` minor and maximum degree `≤ Δ`. If `|q-1| > 1/ρ⋆_Δ` then `χ_G(q) ≠ 0`.

Every edge of `G` is a chromatic edge, a certified leaf of type `(1,1)` with `t = 1` (weight
`-1`); the multigraph of these effective edges has load `deg_G` at each vertex, underlying graph
`G`, and partition function `χ_G` (Whitney's expansion). Apply the master induction.
-/

@[expose] public section

namespace BHSWConj61

/-- An edge of a simple graph as a chromatic effective edge of type `(1,1)`. -/
noncomputable def chromEdge {V : Type*} (z : Sym2 V) : TEdge V :=
  ⟨z.out.1, z.out.2, 1, 1, 1⟩

private lemma chromEdge_ends {V : Type*} (z : Sym2 V) : (chromEdge z).ends = z := by
  exact Quot.out_eq z

private lemma chromEdge_ne {V : Type*} (G : SimpleGraph V) {z : Sym2 V} (hz : z ∈ G.edgeSet) :
    z.out.1 ≠ z.out.2 := by
  intro heq
  apply G.not_isDiag_of_mem_edgeSet hz
  rw [← Quot.out_eq z]
  change s(z.out.1, z.out.2).IsDiag
  simp [heq]

private lemma loadAt_chromEdge {V : Type*} [DecidableEq V] {x : V} {z : Sym2 V}
    (hne : z.out.1 ≠ z.out.2) :
    loadAt x (chromEdge z) = if x ∈ z then 1 else 0 := by
  have hmem : x ∈ z ↔ x = z.out.1 ∨ x = z.out.2 := by
    conv_lhs => rw [← Quot.out_eq z]
    exact Sym2.mem_iff
  simp only [loadAt, chromEdge, hmem]
  by_cases h1 : z.out.1 = x
  · have h2 : z.out.2 ≠ x := fun h => hne (h1.trans h.symm)
    simp [h1, h2]
  · by_cases h2 : z.out.2 = x
    · simp [h1, h2]
    · have h1' : x ≠ z.out.1 := Ne.symm h1
      have h2' : x ≠ z.out.2 := Ne.symm h2
      simp [h1, h2, h1', h2']

/-- **Theorem A** (chromatic polynomials). -/
theorem chromaticEval_ne_zero {Δ : ℕ} (hΔ : 3 ≤ Δ) {ρ : ℝ} (hρ : 0 < ρ ∧ ρ < 1 ∧ rhoEq Δ ρ)
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hK4 : ¬ HasK4Minor G) (hdeg : ∀ v, G.degree v ≤ Δ) (q : ℂ) (hq : 1 / ρ < ‖q - 1‖) :
    chromaticEval G q ≠ 0 := by
  have hThr : Thr Δ ρ := Thr.of_rhoEq hΔ hρ.1 hρ.2.1 hρ.2.2
  have hq0 : q ≠ 0 := q_ne_zero_of hThr hq
  have hq1 : q ≠ 1 := q_ne_one_of hThr hq
  let E : Multiset (TEdge V) := G.edgeFinset.val.map chromEdge
  have hZ : ZE q E = chromaticEval G q := by
    rw [chromaticEval_eq_Zm]
    unfold ZE
    rw [Zm_map]
    refine Zm_congr _ _ _ fun z _ => ⟨chromEdge_ends z, ?_⟩
    exact wt_one hq0 hq1
  have hCert : ∀ e ∈ E, Cert Δ ρ e := by
    intro e he
    rcases Multiset.mem_map.mp he with ⟨z, hz, rfl⟩
    have hz' : z ∈ G.edgeSet := G.mem_edgeFinset.mp hz
    exact ⟨chromEdge_ne G hz', le_rfl, by dsimp [chromEdge]; omega,
      le_rfl, by dsimp [chromEdge]; omega, Or.inl rfl⟩
  have hLoad : ∀ x, load E x ≤ Δ := by
    intro x
    have hEq : load E x = G.degree x := by
      unfold load
      rw [Multiset.map_map]
      have hcongr :
          G.edgeFinset.val.map (loadAt x ∘ chromEdge) =
            G.edgeFinset.val.map (fun z => if x ∈ z then 1 else 0) :=
        Multiset.map_congr rfl fun z hz =>
          loadAt_chromEdge (chromEdge_ne G (G.mem_edgeFinset.mp hz))
      rw [hcongr]
      change ∑ z ∈ G.edgeFinset, (if x ∈ z then 1 else 0) = G.degree x
      rw [Finset.sum_boole, Nat.cast_id]
      have hfilt : G.edgeFinset.filter (fun z => x ∈ z) = G.incidenceFinset x := by
        ext z
        simp [SimpleGraph.mem_incidenceFinset, SimpleGraph.incidenceSet,
          SimpleGraph.mem_edgeFinset, and_comm]
      rw [hfilt, G.card_incidenceFinset_eq_degree x]
    rw [hEq]
    exact hdeg x
  have hMinor : ¬ HasK4Minor (under E) := by
    have hle : under E ≤ G := by
      intro x y ⟨_, e, he, hends⟩
      rcases Multiset.mem_map.mp he with ⟨z, hz, rfl⟩
      rw [chromEdge_ends] at hends
      subst hends
      exact G.mem_edgeFinset.mp hz
    exact fun h => hK4 (h.mono hle)
  rw [← hZ]
  exact ZE_ne_zero hThr hq E ⟨hCert, hLoad, hMinor⟩

end BHSWConj61

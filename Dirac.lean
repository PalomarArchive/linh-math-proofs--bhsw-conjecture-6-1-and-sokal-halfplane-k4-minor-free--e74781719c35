module

public import Contract

/-!
# Dirac: `K₄`-minor-free graphs have a vertex of degree `1` or `2`

**Theorem (Dirac 1952).** A finite simple graph in which every vertex has degree `0` or `≥ 3`
and which has at least one edge contains a `K₄` minor. Consequently every finite simple graph
with an edge and no `K₄` minor has a vertex of degree `1` or `2`.

Proof (strong induction on the number of edges). Let `G` satisfy the degree condition `Q`.
1. If some edge `xy` has `d(x), d(y) ≥ 4`, then `G - xy` satisfies `Q`; induct.
   So every edge has an end of degree exactly `3`.
2. If for some edge `xy` the contraction `G/xy` satisfies `Q` (its merged vertex has degree
   `|N(x) ∪ N(y) \ {x,y}| ≥ 2`, a common neighbour `w` drops to `d(w)-1`, all other degrees are
   unchanged), induct. So for every edge `xy`: some common neighbour has degree `3`, or
   `|N(x) ∪ N(y) \ {x,y}| ≤ 2`.
3. Take `x` of degree `3`, `N(x) = {a,b,c}`. By 2 applied to `xa`, `xb`, `xc`, every neighbour of
   `x` is adjacent to another neighbour of `x`. If `{a,b,c}` is a triangle, `{x,a,b,c}` is a `K₄`.
   Otherwise (after renaming) `a ~ b ~ c`, `a ≁ c`; step 2 for `xa` forces `d(b) = 3`,
   `N(b) = {x,a,c}`; and step 2 for an edge `aa'` with `a' ∉ {x,b}` shows `d(a) ≥ 4`
   (else `a, a'` have no common neighbour and `d(a') ≤ 1`); likewise `d(c) ≥ 4`.
   Then `H = isolate (contract G a x) b` (contract `xa`, delete `b`) satisfies `Q`
   (`a`, `c` drop to `d-1 ≥ 3`, all other degrees unchanged or `0`), has an edge and fewer
   edges than `G`; induct, and lift the `K₄` minor back to `G`.
-/

@[expose] public section

namespace BHSWConj61

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Auxiliary lemmas for the induction step -/

section DiracAux

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The induction hypothesis: every graph with fewer edges satisfying the degree condition
has a `K₄` minor. -/
private def IndHyp : Prop :=
  ∀ (H : SimpleGraph V) [DecidableRel H.Adj], H.edgeFinset.card < G.edgeFinset.card →
    (∀ v, H.degree v = 0 ∨ 3 ≤ H.degree v) → (∃ v, 0 < H.degree v) → HasK4Minor H

omit [DecidableEq V] in
private lemma three_le_degree (hdeg : ∀ v, G.degree v = 0 ∨ 3 ≤ G.degree v) {v w : V}
    (h : G.Adj v w) : 3 ≤ G.degree v := by
  have : 0 < G.degree v := (G.degree_pos_iff_exists_adj v).mpr ⟨w, h⟩
  rcases hdeg v with h0 | h3 <;> omega

/-- If `x ~ y`, `y ~ z`, `x ≁ z`, `z ≠ x, y`, the merged vertex of `G/xy` has degree `≥ d(x)`. -/
private lemma degree_le_card_merge {x y z : V} (hxy : G.Adj x y) (hzx' : z ≠ x) (hzy : z ≠ y)
    (hzx : ¬ G.Adj x z) (hyz : G.Adj y z) :
    G.degree x ≤ ((G.neighborFinset x ∪ G.neighborFinset y) \ {x, y}).card := by
  have hsub : insert z ((G.neighborFinset x).erase y) ⊆
      (G.neighborFinset x ∪ G.neighborFinset y) \ {x, y} := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_erase, SimpleGraph.mem_neighborFinset,
      Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton] at hw ⊢
    rcases hw with rfl | ⟨hwy, hw⟩
    · exact ⟨Or.inr hyz, by push Not; exact ⟨hzx', hzy⟩⟩
    · exact ⟨Or.inl hw, by push Not; exact ⟨(G.ne_of_adj hw).symm, hwy⟩⟩
  have hz : z ∉ (G.neighborFinset x).erase y := by simp [hzx]
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hz,
    Finset.card_erase_of_mem (by simpa using hxy), SimpleGraph.card_neighborFinset_eq_degree] at h1
  have := (G.degree_pos_iff_exists_adj x).mpr ⟨y, hxy⟩
  omega

/-- A vertex of degree `3` adjacent to three distinct vertices has no other neighbour. -/
private lemma nbrs_of_degree_three {v p q r : V} (hd : G.degree v = 3) (hp : G.Adj v p)
    (hq : G.Adj v q) (hr : G.Adj v r) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    ∀ z, G.Adj v z → z = p ∨ z = q ∨ z = r := by
  have hsub : ({p, q, r} : Finset V) ⊆ G.neighborFinset v := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> simpa
  have hcard : (G.neighborFinset v).card ≤ ({p, q, r} : Finset V).card := by
    rw [Finset.card_eq_three.mpr ⟨p, q, r, hpq, hpr, hqr, rfl⟩,
      SimpleGraph.card_neighborFinset_eq_degree, hd]
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  intro z hz
  have : z ∈ ({p, q, r} : Finset V) := heq ▸ (by simpa using hz)
  simpa using this

variable {G}

/-- Step 1 (edge deletion): every edge has an end of degree exactly `3`. -/
private lemma end_degree_three (hdeg : ∀ v, G.degree v = 0 ∨ 3 ≤ G.degree v)
    (hIH : IndHyp G) (hno : ¬ HasK4Minor G) {x y : V} (hxy : G.Adj x y) :
    G.degree x = 3 ∨ G.degree y = 3 := by
  by_contra hc
  push Not at hc
  have hx := three_le_degree G hdeg hxy
  have hy := three_le_degree G hdeg hxy.symm
  obtain ⟨hdx, hdy⟩ := degree_deleteEdge_end G hxy
  apply hno
  refine HasK4Minor.mono (deleteEdge_le G x y)
    (hIH _ (card_edgeFinset_deleteEdge_lt G hxy) ?_ ⟨x, by omega⟩)
  intro v
  by_cases hvx : v = x
  · subst hvx; right; omega
  by_cases hvy : v = y
  · subst hvy; right; omega
  rw [degree_deleteEdge_other G hvx hvy]; exact hdeg v

/-- Step 2 (edge contraction): for every edge `xy`, either some common neighbour has degree `3`,
or `x` and `y` have the same neighbours outside `{x, y}`. -/
private lemma contract_alternative (hdeg : ∀ v, G.degree v = 0 ∨ 3 ≤ G.degree v)
    (hIH : IndHyp G) (hno : ¬ HasK4Minor G) {x y : V} (hxy : G.Adj x y) :
    (∃ w, G.Adj w x ∧ G.Adj w y ∧ G.degree w = 3) ∨
      ∀ z, z ≠ x → z ≠ y → (G.Adj x z ↔ G.Adj y z) := by
  by_contra hc
  rw [not_or] at hc
  obtain ⟨hw, hz⟩ := hc
  push Not at hw
  simp only [not_forall] at hz
  obtain ⟨z, hzx, hzy, hz⟩ := hz
  have hne : x ≠ y := G.ne_of_adj hxy
  have hS : 3 ≤ ((G.neighborFinset x ∪ G.neighborFinset y) \ {x, y}).card := by
    have hx3 := three_le_degree G hdeg hxy
    have hy3 := three_le_degree G hdeg hxy.symm
    by_cases hxz : G.Adj x z
    · have hyz : ¬ G.Adj y z := fun h => hz ⟨fun _ => h, fun _ => hxz⟩
      have := degree_le_card_merge G hxy.symm hzy hzx hyz hxz
      rw [Finset.union_comm, Finset.pair_comm] at this
      omega
    · have hyz : G.Adj y z := by
        by_contra h
        exact hz ⟨fun h' => absurd h' hxz, fun h' => absurd h' h⟩
      have := degree_le_card_merge G hxy hzx hzy hxz hyz
      omega
  have hmerge : (contract G x y).degree x =
      ((G.neighborFinset x ∪ G.neighborFinset y) \ {x, y}).card := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_contract_self G hne]
  apply hno
  refine HasK4Minor.of_contract hxy (hIH _ (card_edgeFinset_contract_lt G hxy) ?_ ⟨x, by omega⟩)
  intro v
  by_cases hvx : v = x
  · subst hvx; right; omega
  by_cases hvy : v = y
  · subst hvy; left; exact degree_contract_removed G _ _
  have hd := degree_contract_other G hne hvx hvy
  by_cases hc : G.Adj v x ∧ G.Adj v y
  · rw [ite_eq_left hc] at hd
    have h3 := three_le_degree G hdeg hc.1
    have h4 := hw v hc.1 hc.2
    right; omega
  · rw [ite_eq_right hc] at hd
    rcases hdeg v with h | h
    · left; omega
    · right; omega

/-- Every neighbour `p` of a degree-`3` vertex `x` is adjacent to another neighbour of `x`. -/
private lemma nbr_adj_nbr (hdeg : ∀ v, G.degree v = 0 ∨ 3 ≤ G.degree v)
    (hIH : IndHyp G) (hno : ¬ HasK4Minor G) {x p q r : V}
    (hN : ∀ z, G.Adj x z ↔ z = p ∨ z = q ∨ z = r) (hpq : p ≠ q) :
    G.Adj p q ∨ G.Adj p r := by
  have hxp : G.Adj x p := (hN p).2 (Or.inl rfl)
  have hxq : G.Adj x q := (hN q).2 (Or.inr (Or.inl rfl))
  rcases contract_alternative hdeg hIH hno hxp with ⟨w, hwx, hwp, _⟩ | hiff
  · rcases (hN w).1 hwx.symm with rfl | rfl | rfl
    · exact absurd hwp (G.loopless.irrefl _)
    · exact Or.inl hwp.symm
    · exact Or.inr hwp.symm
  · exact Or.inl ((hiff q (G.ne_of_adj hxq).symm hpq.symm).1 hxq)

/-- In the path configuration `a ~ b ~ c`, `a ≁ c` around a degree-`3` vertex `x` with
`N(x) = {a,b,c}` and `N(b) = {x,a,c}`, the end `a` has degree at least `4`. -/
private lemma four_le_end (hdeg : ∀ v, G.degree v = 0 ∨ 3 ≤ G.degree v)
    (hIH : IndHyp G) (hno : ¬ HasK4Minor G) {x a b c : V}
    (hN : ∀ z, G.Adj x z ↔ z = a ∨ z = b ∨ z = c)
    (hNb : ∀ z, G.Adj b z → z = x ∨ z = a ∨ z = c)
    (h1 : G.Adj a b) (h3 : ¬ G.Adj a c) : 4 ≤ G.degree a := by
  have hxa : G.Adj x a := (hN a).2 (Or.inl rfl)
  have hxb : G.Adj x b := (hN b).2 (Or.inr (Or.inl rfl))
  have ha3 := three_le_degree G hdeg hxa.symm
  by_contra h4
  have hd : G.degree a = 3 := by omega
  have hlt : ({x, b} : Finset V).card < (G.neighborFinset a).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, hd]
    exact lt_of_le_of_lt Finset.card_le_two (by norm_num)
  obtain ⟨a', ha', ha''⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  rw [SimpleGraph.mem_neighborFinset] at ha'
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha''
  obtain ⟨ha'x, ha'b⟩ := ha''
  have ha'c : a' ≠ c := fun h => h3 (h ▸ ha')
  have hx_not : ¬ G.Adj x a' := fun h => by
    rcases (hN a').1 h with h' | h' | h'
    · exact G.loopless.irrefl a (h' ▸ ha')
    · exact ha'b h'
    · exact ha'c h'
  have hb_not : ¬ G.Adj b a' := fun h => by
    rcases hNb a' h with h' | h' | h'
    · exact ha'x h'
    · exact G.loopless.irrefl a (h' ▸ ha')
    · exact ha'c h'
  have hxb' : x ≠ b := G.ne_of_adj hxb
  have hNa := nbrs_of_degree_three G hd hxa.symm h1 ha' hxb' (Ne.symm ha'x) (Ne.symm ha'b)
  rcases contract_alternative hdeg hIH hno ha' with ⟨w, hwa, hwa', _⟩ | hiff
  · rcases hNa w hwa.symm with rfl | rfl | rfl
    · exact hx_not hwa'
    · exact hb_not hwa'
    · exact G.loopless.irrefl _ hwa'
  · exact hx_not ((hiff x (G.ne_of_adj hxa) (Ne.symm ha'x)).1 hxa.symm).symm

/-- Step 3, path configuration: `N(x) = {a,b,c}` with `a ~ b ~ c`, `a ≁ c`. Contracting `xa`
and deleting `b` yields a smaller graph satisfying the degree condition. -/
private lemma path_case (hdeg : ∀ v, G.degree v = 0 ∨ 3 ≤ G.degree v)
    (hIH : IndHyp G) (hno : ¬ HasK4Minor G) {x a b c : V}
    (hN : ∀ z, G.Adj x z ↔ z = a ∨ z = b ∨ z = c) (hac : a ≠ c)
    (h1 : G.Adj a b) (h2 : G.Adj b c) (h3 : ¬ G.Adj a c) : False := by
  have hxa : G.Adj x a := (hN a).2 (Or.inl rfl)
  have hxb : G.Adj x b := (hN b).2 (Or.inr (Or.inl rfl))
  have hxc : G.Adj x c := (hN c).2 (Or.inr (Or.inr rfl))
  have hab : a ≠ b := G.ne_of_adj h1
  have hbc : b ≠ c := G.ne_of_adj h2
  -- `d(b) = 3`, from step 2 applied to the edge `xa`.
  have hb3 : G.degree b = 3 := by
    rcases contract_alternative hdeg hIH hno hxa with ⟨w, hwx, hwa, hw3⟩ | hiff
    · rcases (hN w).1 hwx.symm with rfl | rfl | rfl
      · exact absurd hwa (G.loopless.irrefl _)
      · exact hw3
      · exact absurd hwa.symm h3
    · exact absurd ((hiff c (G.ne_of_adj hxc).symm hac.symm).1 hxc) h3
  have hNb := nbrs_of_degree_three G hb3 hxb.symm h1.symm h2 (G.ne_of_adj hxa)
    (G.ne_of_adj hxc) hac
  have ha4 := four_le_end hdeg hIH hno hN hNb h1 h3
  have hc4 := four_le_end hdeg hIH hno (x := x) (a := c) (b := b) (c := a)
    (fun z => by rw [hN z]; tauto) (fun z hz => by have := hNb z hz; tauto) h2.symm
    (fun h => h3 h.symm)
  -- The smaller graph `H = isolate (contract G a x) b`.
  have hax : G.Adj a x := hxa.symm
  have hne : a ≠ x := G.ne_of_adj hax
  have hxne : x ≠ b := G.ne_of_adj hxb
  have hCa : 4 ≤ (contract G a x).degree a := by
    have := degree_le_card_merge G hax hac.symm (G.ne_of_adj hxc).symm h3 hxc
    rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_contract_self G hne]
    omega
  have hCc : 4 ≤ (contract G a x).degree c := by
    have hd := degree_contract_other G hne hac.symm (G.ne_of_adj hxc).symm
    rw [ite_eq_right (fun h => h3 h.1.symm)] at hd
    omega
  have hCx : (contract G a x).degree x = 0 := degree_contract_removed G a x
  apply hno
  refine HasK4Minor.of_contract hax (HasK4Minor.mono (isolate_le (contract G a x) b)
    (hIH _ (lt_of_le_of_lt (card_edgeFinset_isolate_le _ b) (card_edgeFinset_contract_lt G hax))
      ?_ ⟨a, ?_⟩))
  · intro v
    by_cases hvb : v = b
    · subst hvb; left; exact degree_isolate_self _ _
    have hi := degree_isolate_other (contract G a x) hvb
    by_cases hva : v = a
    · subst hva; right; split_ifs at hi <;> omega
    by_cases hvc : v = c
    · subst hvc; right; split_ifs at hi <;> omega
    by_cases hvx : v = x
    · subst hvx; left; split_ifs at hi <;> omega
    have hd := degree_contract_other G hne hva hvx
    rw [ite_eq_right (fun h => by
      rcases (hN v).1 h.2.symm with h' | h' | h'
      · exact hva h'
      · exact hvb h'
      · exact hvc h')] at hd
    have hnadj : ¬ (contract G a x).Adj v b := by
      intro h
      simp only [contract] at h
      obtain ⟨_, _, _, h | ⟨h', _⟩ | ⟨h', _⟩⟩ := h
      · rcases hNb v h.symm with h' | h' | h'
        · exact hvx h'
        · exact hva h'
        · exact hvc h'
      · exact hva h'
      · exact hab h'.symm
    rw [ite_eq_right hnadj] at hi
    rcases hdeg v with h | h
    · left; omega
    · right; omega
  · have hi := degree_isolate_other (contract G a x) hab
    split_ifs at hi <;> omega

/-- The induction step of Dirac's theorem. -/
private lemma dirac_step (hdeg : ∀ v, G.degree v = 0 ∨ 3 ≤ G.degree v)
    (hE : ∃ v, 0 < G.degree v) (hIH : IndHyp G) : HasK4Minor G := by
  by_contra hno
  obtain ⟨v, hv⟩ := hE
  obtain ⟨u, hvu⟩ := (G.degree_pos_iff_exists_adj v).mp hv
  obtain ⟨x, hx3⟩ : ∃ x, G.degree x = 3 := by
    rcases end_degree_three hdeg hIH hno hvu with h | h
    exacts [⟨v, h⟩, ⟨u, h⟩]
  obtain ⟨a, b, c, hab, hac, hbc, hNx⟩ := Finset.card_eq_three.mp
    (show (G.neighborFinset x).card = 3 by rw [SimpleGraph.card_neighborFinset_eq_degree, hx3])
  have hN : ∀ z, G.Adj x z ↔ z = a ∨ z = b ∨ z = c := by
    intro z; rw [← SimpleGraph.mem_neighborFinset, hNx]; simp
  have hxa : G.Adj x a := (hN a).2 (Or.inl rfl)
  have hxb : G.Adj x b := (hN b).2 (Or.inr (Or.inl rfl))
  have hxc : G.Adj x c := (hN c).2 (Or.inr (Or.inr rfl))
  have hA := nbr_adj_nbr hdeg hIH hno hN hab
  have hB := nbr_adj_nbr hdeg hIH hno (p := b) (q := a) (r := c)
    (fun z => by rw [hN z]; tauto) hab.symm
  have hC := nbr_adj_nbr hdeg hIH hno (p := c) (q := a) (r := b)
    (fun z => by rw [hN z]; tauto) hac.symm
  by_cases h1 : G.Adj a c
  · by_cases h2 : G.Adj a b
    · by_cases h3 : G.Adj b c
      · apply hno
        refine hasK4Minor_of_clique ![x, a, b, c] ?_
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;>
          first | assumption | rwa [G.adj_comm]
      · exact path_case hdeg hIH hno (x := x) (a := b) (b := a) (c := c)
          (fun z => by rw [hN z]; tauto) hbc h2.symm h1 h3
    · have hbc' : G.Adj b c := hB.resolve_left (fun h => h2 h.symm)
      exact path_case hdeg hIH hno (x := x) (a := a) (b := c) (c := b)
        (fun z => by rw [hN z]; tauto) hab h1 hbc'.symm h2
  · have hab' : G.Adj a b := hA.resolve_right h1
    have hcb : G.Adj c b := hC.resolve_left (fun h => h1 h.symm)
    exact path_case hdeg hIH hno hN hac hab' hcb.symm h1

end DiracAux

/-! ## Dirac's theorem -/

/-- **Dirac's theorem.** Degrees in `{0} ∪ [3,∞)` and at least one edge force a `K₄` minor. -/
theorem hasK4Minor_of_degrees (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 0 ∨ 3 ≤ G.degree v) (hE : ∃ v, 0 < G.degree v) :
    HasK4Minor G := by
  suffices h : ∀ n, ∀ (G : SimpleGraph V) [DecidableRel G.Adj], G.edgeFinset.card = n →
      (∀ v, G.degree v = 0 ∨ 3 ≤ G.degree v) → (∃ v, 0 < G.degree v) → HasK4Minor G from
    h _ G rfl hdeg hE
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro G _ hn hdeg hE
    exact dirac_step hdeg hE (fun H _ hlt hdH hEH => ih _ (hn ▸ hlt) H rfl hdH hEH)

/-- A `K₄`-minor-free graph with an edge has a vertex of degree `1` or `2`. -/
theorem exists_low_degree (G : SimpleGraph V) [DecidableRel G.Adj] (hG : ¬ HasK4Minor G)
    (hE : ∃ v, 0 < G.degree v) : ∃ x, 0 < G.degree x ∧ G.degree x ≤ 2 := by
  by_contra h
  push Not at h
  refine hG (hasK4Minor_of_degrees G (fun v => ?_) hE)
  by_cases hv : G.degree v = 0
  · exact Or.inl hv
  · have := h v (by omega)
    exact Or.inr (by omega)

end BHSWConj61

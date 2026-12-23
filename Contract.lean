module

public import Minor
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Contract: degrees and edge counts under contraction and deletion

Neighbourhood bookkeeping for the minor operations of `Minor`:
* in `contract G x y` (with `x ≠ y`): `N'(x) = (N(x) ∪ N(y)) \ {x,y}`, `N'(y) = ∅`, and every
  other vertex `w` loses exactly one neighbour if it is a common neighbour of `x` and `y`, and
  otherwise keeps its degree;
* in `isolate G b`: `b` has degree `0` and every other vertex loses `1` iff it is adjacent to `b`;
* in `deleteEdge G x y` (`xy` an edge): `x`, `y` lose one neighbour, all others keep their degree;
* each of the three operations strictly decreases the number of edges when it removes an edge.
-/

@[expose] public section

namespace BHSWConj61

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem neighborFinset_contract_self {x y : V} (hxy : x ≠ y) :
    (contract G x y).neighborFinset x = (G.neighborFinset x ∪ G.neighborFinset y) \ {x, y} := by
  ext z
  simp only [SimpleGraph.mem_neighborFinset, Finset.mem_sdiff, Finset.mem_union,
    Finset.mem_insert, Finset.mem_singleton]
  simp only [contract]
  constructor
  · rintro ⟨hxz, _, hzy, h | ⟨_, h⟩ | ⟨hzx, _⟩⟩
    · exact ⟨Or.inl h, by tauto⟩
    · exact ⟨Or.inr h, by tauto⟩
    · exact absurd hzx.symm hxz
  · rintro ⟨h | h, hz⟩
    · push Not at hz
      exact ⟨hz.1.symm, hxy, hz.2, Or.inl h⟩
    · push Not at hz
      exact ⟨hz.1.symm, hxy, hz.2, Or.inr (Or.inl ⟨trivial, h⟩)⟩

theorem degree_contract_removed (x y : V) : (contract G x y).degree y = 0 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero,
    Finset.eq_empty_iff_forall_notMem]
  intro z hz
  rw [SimpleGraph.mem_neighborFinset] at hz
  exact hz.2.1 rfl

theorem degree_contract_other {x y w : V} (hxy : x ≠ y) (hwx : w ≠ x) (hwy : w ≠ y) :
    (contract G x y).degree w + (if G.Adj w x ∧ G.Adj w y then 1 else 0) = G.degree w := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  by_cases hwx_adj : G.Adj w x <;> by_cases hwy_adj : G.Adj w y
  · have hEq : (contract G x y).neighborFinset w = (G.neighborFinset w).erase y := by
      ext z
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase]
      simp only [contract]
      constructor
      · rintro ⟨_, _, hzy, h | ⟨hwx', _⟩ | ⟨hzx, _⟩⟩
        · exact ⟨hzy, h⟩
        · exact absurd hwx' hwx
        · exact ⟨hzy, hzx ▸ hwx_adj⟩
      · rintro ⟨hzy, h⟩
        exact ⟨G.ne_of_adj h, hwy, hzy, Or.inl h⟩
    simp only [hEq, hwx_adj, hwy_adj, and_self, ↓reduceIte]
    exact Finset.card_erase_add_one (by rwa [SimpleGraph.mem_neighborFinset])
  · have hEq : (contract G x y).neighborFinset w = G.neighborFinset w := by
      ext z
      simp only [SimpleGraph.mem_neighborFinset]
      simp only [contract]
      constructor
      · rintro ⟨_, _, _, h | ⟨hwx', _⟩ | ⟨_, hzy⟩⟩
        · exact h
        · exact absurd hwx' hwx
        · exact absurd hzy hwy_adj
      · intro h
        have hzy : z ≠ y := fun heq => hwy_adj (heq ▸ h)
        exact ⟨G.ne_of_adj h, hwy, hzy, Or.inl h⟩
    simp only [hEq, hwx_adj, hwy_adj, and_false, ↓reduceIte, add_zero]
  · have hEq : (contract G x y).neighborFinset w = insert x ((G.neighborFinset w).erase y) := by
      ext z
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_erase]
      simp only [contract]
      constructor
      · rintro ⟨_, _, hzy, h | ⟨hwx', _⟩ | ⟨hzx, _⟩⟩
        · exact Or.inr ⟨hzy, h⟩
        · exact absurd hwx' hwx
        · exact Or.inl hzx
      · rintro (rfl | ⟨hzy, h⟩)
        · exact ⟨hwx, hwy, hxy, Or.inr (Or.inr ⟨rfl, hwy_adj⟩)⟩
        · exact ⟨G.ne_of_adj h, hwy, hzy, Or.inl h⟩
    have hx_not_mem : x ∉ (G.neighborFinset w).erase y := by
      simp only [Finset.mem_erase, SimpleGraph.mem_neighborFinset]
      exact fun h => hwx_adj h.2
    simp only [hEq, hwx_adj, hwy_adj, false_and, ↓reduceIte, add_zero]
    rw [Finset.card_insert_of_notMem hx_not_mem,
      Finset.card_erase_add_one (by rwa [SimpleGraph.mem_neighborFinset])]
  · have hEq : (contract G x y).neighborFinset w = G.neighborFinset w := by
      ext z
      simp only [SimpleGraph.mem_neighborFinset]
      simp only [contract]
      constructor
      · rintro ⟨_, _, _, h | ⟨hwx', _⟩ | ⟨_, hzy⟩⟩
        · exact h
        · exact absurd hwx' hwx
        · exact absurd hzy hwy_adj
      · intro h
        have hzy : z ≠ y := fun heq => hwy_adj (heq ▸ h)
        exact ⟨G.ne_of_adj h, hwy, hzy, Or.inl h⟩
    simp only [hEq, hwx_adj, hwy_adj, and_self, ↓reduceIte, add_zero]

theorem card_edgeFinset_contract_lt {x y : V} (hxy : G.Adj x y) :
    (contract G x y).edgeFinset.card < G.edgeFinset.card := by
  have hne : x ≠ y := G.ne_of_adj hxy
  have h1 := SimpleGraph.sum_degrees_eq_twice_card_edges (contract G x y)
  have h2 := SimpleGraph.sum_degrees_eq_twice_card_edges G
  have hx_bound : (contract G x y).degree x + 2 ≤ G.degree x + G.degree y := by
    have hsub : (contract G x y).neighborFinset x ⊆
        (G.neighborFinset x).erase y ∪ (G.neighborFinset y).erase x := by
      rw [neighborFinset_contract_self G hne]
      intro z hz
      simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton, Finset.mem_erase] at hz ⊢
      rcases hz with ⟨h | h, hne_xy⟩
      · push Not at hne_xy
        exact Or.inl ⟨hne_xy.2, h⟩
      · push Not at hne_xy
        exact Or.inr ⟨hne_xy.1, h⟩
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [SimpleGraph.card_neighborFinset_eq_degree] at hle
    have hyx := Finset.card_erase_add_one (show y ∈ G.neighborFinset x by
      rwa [SimpleGraph.mem_neighborFinset])
    have hxy' := Finset.card_erase_add_one (show x ∈ G.neighborFinset y by
      rw [SimpleGraph.mem_neighborFinset]; exact hxy.symm)
    rw [SimpleGraph.card_neighborFinset_eq_degree] at hyx hxy'
    omega
  have hy_zero : (contract G x y).degree y = 0 := degree_contract_removed G x y
  have hsum_le : ∑ w ∈ (Finset.univ.erase x).erase y, (contract G x y).degree w ≤
      ∑ w ∈ (Finset.univ.erase x).erase y, G.degree w := by
    refine Finset.sum_le_sum fun w hw => ?_
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hw
    have hd := degree_contract_other G hne hw.2 hw.1
    omega
  have hsum1 : ∑ v, (contract G x y).degree v =
      (contract G x y).degree x + (contract G x y).degree y +
        ∑ w ∈ (Finset.univ.erase x).erase y, (contract G x y).degree w := by
    have ha := Finset.add_sum_erase Finset.univ (fun v => (contract G x y).degree v)
      (Finset.mem_univ x)
    have hb := Finset.add_sum_erase (Finset.univ.erase x) (fun v => (contract G x y).degree v)
      (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ y⟩)
    omega
  have hsum2 : ∑ v, G.degree v =
      G.degree x + G.degree y + ∑ w ∈ (Finset.univ.erase x).erase y, G.degree w := by
    have ha := Finset.add_sum_erase Finset.univ (fun v => G.degree v) (Finset.mem_univ x)
    have hb := Finset.add_sum_erase (Finset.univ.erase x) (fun v => G.degree v)
      (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ y⟩)
    omega
  omega

theorem degree_isolate_self (b : V) : (isolate G b).degree b = 0 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero,
    Finset.eq_empty_iff_forall_notMem]
  intro z hz
  rw [SimpleGraph.mem_neighborFinset] at hz
  exact hz.2.1 rfl

theorem degree_isolate_other {b v : V} (hvb : v ≠ b) :
    (isolate G b).degree v + (if G.Adj v b then 1 else 0) = G.degree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  have hEq : (isolate G b).neighborFinset v = (G.neighborFinset v).erase b := by
    ext z
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase]
    simp only [isolate]
    exact ⟨fun ⟨h, _, hzb⟩ => ⟨hzb, h⟩, fun ⟨hzb, h⟩ => ⟨h, hvb, hzb⟩⟩
  rw [hEq]
  by_cases h : G.Adj v b
  · simp only [h, ↓reduceIte]
    exact Finset.card_erase_add_one (by rwa [SimpleGraph.mem_neighborFinset])
  · simp only [h, ↓reduceIte, add_zero]
    rw [Finset.erase_eq_of_notMem (by rwa [SimpleGraph.mem_neighborFinset])]

theorem card_edgeFinset_isolate_le (b : V) : (isolate G b).edgeFinset.card ≤ G.edgeFinset.card := by
  have h1 := SimpleGraph.sum_degrees_eq_twice_card_edges (isolate G b)
  have h2 := SimpleGraph.sum_degrees_eq_twice_card_edges G
  have hle : ∑ v, (isolate G b).degree v ≤ ∑ v, G.degree v := by
    refine Finset.sum_le_sum fun v _ => ?_
    by_cases hvb : v = b
    · subst hvb; rw [degree_isolate_self]; exact Nat.zero_le _
    · have hd := degree_isolate_other G hvb; omega
  omega

theorem degree_deleteEdge_end {x y : V} (hxy : G.Adj x y) :
    (deleteEdge G x y).degree x + 1 = G.degree x ∧ (deleteEdge G x y).degree y + 1 = G.degree y := by
  constructor
  · rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    have hEq : (deleteEdge G x y).neighborFinset x = (G.neighborFinset x).erase y := by
      ext z
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase]
      simp only [deleteEdge, ne_eq, Sym2.eq_iff]
      constructor
      · rintro ⟨h, hne⟩
        refine ⟨?_, h⟩
        rintro rfl
        exact hne (Or.inl ⟨trivial, rfl⟩)
      · rintro ⟨hzy, h⟩
        refine ⟨h, ?_⟩
        rintro (⟨_, rfl⟩ | ⟨rfl, _⟩)
        · exact hzy rfl
        · exact G.loopless.irrefl x hxy
    rw [hEq]
    exact Finset.card_erase_add_one (by rwa [SimpleGraph.mem_neighborFinset])
  · rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    have hEq : (deleteEdge G x y).neighborFinset y = (G.neighborFinset y).erase x := by
      ext z
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase]
      simp only [deleteEdge, ne_eq, Sym2.eq_iff]
      constructor
      · rintro ⟨h, hne⟩
        refine ⟨?_, h⟩
        rintro rfl
        exact hne (Or.inr ⟨trivial, rfl⟩)
      · rintro ⟨hzx, h⟩
        refine ⟨h, ?_⟩
        rintro (⟨rfl, _⟩ | ⟨_, rfl⟩)
        · exact G.loopless.irrefl y hxy.symm
        · exact hzx rfl
    rw [hEq]
    exact Finset.card_erase_add_one (by rw [SimpleGraph.mem_neighborFinset]; exact hxy.symm)

theorem degree_deleteEdge_other {x y v : V} (hvx : v ≠ x) (hvy : v ≠ y) :
    (deleteEdge G x y).degree v = G.degree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext z
  simp only [SimpleGraph.mem_neighborFinset]
  simp only [deleteEdge, ne_eq, Sym2.eq_iff]
  exact ⟨fun h => h.1, fun h => ⟨h, by tauto⟩⟩

theorem card_edgeFinset_deleteEdge_lt {x y : V} (hxy : G.Adj x y) :
    (deleteEdge G x y).edgeFinset.card < G.edgeFinset.card := by
  have hne : x ≠ y := G.ne_of_adj hxy
  have h1 := SimpleGraph.sum_degrees_eq_twice_card_edges (deleteEdge G x y)
  have h2 := SimpleGraph.sum_degrees_eq_twice_card_edges G
  obtain ⟨hdx, hdy⟩ := degree_deleteEdge_end G hxy
  have hsum_eq : ∑ w ∈ (Finset.univ.erase x).erase y, (deleteEdge G x y).degree w =
      ∑ w ∈ (Finset.univ.erase x).erase y, G.degree w := by
    refine Finset.sum_congr rfl fun w hw => ?_
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hw
    exact degree_deleteEdge_other G hw.2 hw.1
  have hsum1 : ∑ v, (deleteEdge G x y).degree v =
      (deleteEdge G x y).degree x + (deleteEdge G x y).degree y +
        ∑ w ∈ (Finset.univ.erase x).erase y, (deleteEdge G x y).degree w := by
    have ha := Finset.add_sum_erase Finset.univ (fun v => (deleteEdge G x y).degree v)
      (Finset.mem_univ x)
    have hb := Finset.add_sum_erase (Finset.univ.erase x) (fun v => (deleteEdge G x y).degree v)
      (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ y⟩)
    omega
  have hsum2 : ∑ v, G.degree v =
      G.degree x + G.degree y + ∑ w ∈ (Finset.univ.erase x).erase y, G.degree w := by
    have ha := Finset.add_sum_erase Finset.univ (fun v => G.degree v) (Finset.mem_univ x)
    have hb := Finset.add_sum_erase (Finset.univ.erase x) (fun v => G.degree v)
      (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ y⟩)
    omega
  omega

end BHSWConj61

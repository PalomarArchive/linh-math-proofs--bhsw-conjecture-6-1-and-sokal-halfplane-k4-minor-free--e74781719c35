module

public import BhswDefs
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Minor: `K₄` minors under deletion and contraction

All graphs live on one fixed vertex type `V`; deleted vertices become isolated.
* `contract G x y` merges `y` into `x` (contraction of the edge `xy`; `y` becomes isolated);
* `isolate G b` deletes all edges at `b` (deletion of the vertex `b`);
* `deleteEdge G x y` deletes the edge `xy`.

A `K₄` model in a subgraph is a `K₄` model in the graph (`HasK4Minor.mono`), and a `K₄` model in
`contract G x y` lifts to `G` by adding `y` to the branch set containing `x`
(`HasK4Minor.of_contract`). A `K₄` subgraph gives a `K₄` minor with singleton branch sets.
-/

@[expose] public section

namespace BHSWConj61

variable {V : Type*}

/-- Contraction of the edge `xy`: `y` is merged into `x` and becomes isolated. -/
def contract (G : SimpleGraph V) (x y : V) : SimpleGraph V where
  Adj a b := a ≠ b ∧ a ≠ y ∧ b ≠ y ∧ (G.Adj a b ∨ (a = x ∧ G.Adj y b) ∨ (b = x ∧ G.Adj a y))
  symm := ⟨fun a b ⟨h1, h2, h3, h4⟩ => ⟨Ne.symm h1, h3, h2, by
    rcases h4 with h | ⟨h, h'⟩ | ⟨h, h'⟩
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr ⟨h, h'.symm⟩)
    · exact Or.inr (Or.inl ⟨h, h'.symm⟩)⟩⟩
  loopless := ⟨fun a h => h.1 rfl⟩

/-- Deletion of the vertex `b` (all edges at `b` removed; `b` stays as an isolated vertex). -/
def isolate (G : SimpleGraph V) (b : V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ u ≠ b ∧ v ≠ b
  symm := ⟨fun u v ⟨h1, h2, h3⟩ => ⟨h1.symm, h3, h2⟩⟩
  loopless := ⟨fun u h => G.loopless.irrefl u h.1⟩

/-- Deletion of the edge `xy`. -/
def deleteEdge (G : SimpleGraph V) (x y : V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ s(u, v) ≠ s(x, y)
  symm := ⟨fun u v ⟨h1, h2⟩ => ⟨h1.symm, by rwa [Sym2.eq_swap]⟩⟩
  loopless := ⟨fun u h => G.loopless.irrefl u h.1⟩

instance [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) :
    DecidableRel (contract G x y).Adj := fun a b => by
  unfold contract; infer_instance

instance [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (b : V) :
    DecidableRel (isolate G b).Adj := fun u v => by
  unfold isolate; infer_instance

instance [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) :
    DecidableRel (deleteEdge G x y).Adj := fun u v => by
  unfold deleteEdge; infer_instance

theorem isolate_le (G : SimpleGraph V) (b : V) : isolate G b ≤ G := fun _ _ h => h.1

theorem deleteEdge_le (G : SimpleGraph V) (x y : V) : deleteEdge G x y ≤ G := fun _ _ h => h.1

/-- `K₄` minors are inherited by supergraphs. -/
theorem HasK4Minor.mono {G H : SimpleGraph V} (hGH : G ≤ H) (hG : HasK4Minor G) :
    HasK4Minor H := by
  rcases hG with ⟨B, hconn, hdisj, hadj⟩
  refine ⟨B, fun i => (hconn i).mono (fun _ _ h => hGH h), hdisj, fun i j hij => ?_⟩
  rcases hadj i j hij with ⟨u, hu, v, hv, huv⟩
  exact ⟨u, hu, v, hv, hGH huv⟩

/-- A `K₄` minor of `contract G x y` gives one of `G` (when `xy` is an edge of `G`). -/
theorem HasK4Minor.of_contract {G : SimpleGraph V} {x y : V} (hxy : G.Adj x y)
    (h : HasK4Minor (contract G x y)) : HasK4Minor G := by
  classical
  rcases h with ⟨B, hconn, hdisj, hadj⟩
  -- Since `y` is isolated in `contract G x y`, it cannot lie in any branch set.
  have hy_not_mem : ∀ i, y ∉ B i := fun i hy => by
    have hij : i ≠ i + 1 := by
      intro heq
      have h1 : (1 : Fin 4) = 0 := by simpa using congrArg (fun k => k - i) heq.symm
      exact one_ne_zero h1
    rcases hadj i (i + 1) hij with ⟨u, hu, v, hv, huv⟩
    obtain ⟨p⟩ := (hconn i).preconnected ⟨y, hy⟩ ⟨u, hu⟩
    cases p with
    | nil => exact huv.2.1 rfl
    | cons hstep _ => exact hstep.2.1 rfl
  -- Enlarge the unique branch set containing `x` (if any) by adding `y`.
  let B' : Fin 4 → Set V := fun i => if x ∈ B i then B i ∪ {y} else B i
  have hsub : ∀ i, B i ⊆ B' i := fun i => by
    dsimp [B']
    split_ifs <;> simp
  refine ⟨B', fun i => ?_, fun i j hij => ?_, fun i j hij => ?_⟩
  · -- Connectivity of `G.induce (B' i)`.
    by_cases hx : x ∈ B i
    · have hB' : B' i = B i ∪ {y} := by simp [B', hx]
      have hx' : x ∈ B' i := by simp [hB', hx]
      have hy' : y ∈ B' i := by simp [hB']
      have hreach_xy : (G.induce (B' i)).Reachable ⟨x, hx'⟩ ⟨y, hy'⟩ :=
        SimpleGraph.Adj.reachable hxy
      -- Each edge of `contract G x y` inside `B i` lifts to a walk of length ≤ 2 in `G.induce (B' i)`.
      have hstep : ∀ {u v : B i}, ((contract G x y).induce (B i)).Adj u v →
          (G.induce (B' i)).Reachable ⟨u.val, hsub i u.property⟩ ⟨v.val, hsub i v.property⟩ := by
        intro u v huv
        rcases huv.2.2.2 with hG | ⟨hux, hyv⟩ | ⟨hvx, huy⟩
        · exact SimpleGraph.Adj.reachable hG
        · have hu_eq : (⟨u.val, hsub i u.property⟩ : B' i) = ⟨x, hx'⟩ := Subtype.ext hux
          rw [hu_eq]
          exact hreach_xy.trans (SimpleGraph.Adj.reachable hyv)
        · have hv_eq : (⟨v.val, hsub i v.property⟩ : B' i) = ⟨x, hx'⟩ := Subtype.ext hvx
          rw [hv_eq]
          exact (SimpleGraph.Adj.reachable (G := G.induce (B' i))
            (u := ⟨u.val, hsub i u.property⟩) (v := ⟨y, hy'⟩) huy).trans hreach_xy.symm
      have hwalk : ∀ {u v : B i}, ((contract G x y).induce (B i)).Walk u v →
          (G.induce (B' i)).Reachable ⟨u.val, hsub i u.property⟩ ⟨v.val, hsub i v.property⟩ := by
        intro u v p
        induction p with
        | nil => exact SimpleGraph.Reachable.refl _
        | cons hadj_step _ ih => exact (hstep hadj_step).trans ih
      refine { preconnected := ?_, nonempty := ⟨⟨x, hx'⟩⟩ }
      have hfrom_x : ∀ z : B' i, (G.induce (B' i)).Reachable ⟨x, hx'⟩ z := fun z => by
        have hz : z.val = y ∨ z.val ∈ B i := by simpa [hB'] using z.property
        rcases hz with hzy | hzi
        · have hz_eq : z = ⟨y, hy'⟩ := Subtype.ext hzy
          rw [hz_eq]
          exact hreach_xy
        · obtain ⟨p⟩ := (hconn i).preconnected ⟨x, hx⟩ ⟨z.val, hzi⟩
          simpa using hwalk p
      exact fun u v => (hfrom_x u).symm.trans (hfrom_x v)
    · have hB' : B' i = B i := by simp [B', hx]
      rw [hB']
      refine (hconn i).mono fun u v huv => ?_
      rcases huv.2.2.2 with hG | ⟨hux, _⟩ | ⟨hvx, _⟩
      · exact hG
      · exact absurd (hux ▸ u.property) hx
      · exact absurd (hvx ▸ v.property) hx
  · -- Pairwise disjointness of `B'`.
    refine Set.disjoint_left.mpr fun a hai haj => ?_
    by_cases hxi : x ∈ B i <;> by_cases hxj : x ∈ B j
    · exact Set.disjoint_left.mp (hdisj i j hij) hxi hxj
    · simp only [B', hxi, hxj, ↓reduceIte, Set.mem_union, Set.mem_singleton_iff] at hai haj
      rcases hai with hai | rfl
      · exact Set.disjoint_left.mp (hdisj i j hij) hai haj
      · exact hy_not_mem j haj
    · simp only [B', hxi, hxj, ↓reduceIte, Set.mem_union, Set.mem_singleton_iff] at hai haj
      rcases haj with haj | rfl
      · exact Set.disjoint_left.mp (hdisj i j hij) hai haj
      · exact hy_not_mem i hai
    · simp only [B', hxi, hxj, ↓reduceIte] at hai haj
      exact Set.disjoint_left.mp (hdisj i j hij) hai haj
  · -- Pairwise adjacency between distinct branch sets.
    rcases hadj i j hij with ⟨u, hu, v, hv, huv⟩
    rcases huv.2.2.2 with hG | ⟨hux, hyv⟩ | ⟨hvx, huy⟩
    · exact ⟨u, hsub i hu, v, hsub j hv, hG⟩
    · have hxi : x ∈ B i := hux ▸ hu
      exact ⟨y, by simp [B', hxi], v, hsub j hv, hyv⟩
    · have hxj : x ∈ B j := hvx ▸ hv
      exact ⟨u, hsub i hu, y, by simp [B', hxj], huy⟩

/-- Four pairwise adjacent vertices form a `K₄` minor. -/
theorem hasK4Minor_of_clique {G : SimpleGraph V} (f : Fin 4 → V)
    (hf : ∀ i j, i ≠ j → G.Adj (f i) (f j)) : HasK4Minor G := by
  refine ⟨fun i => {f i}, fun i => ?_, fun i j hij => ?_, fun i j hij => ?_⟩
  · refine { preconnected := fun u v => ?_, nonempty := ⟨⟨f i, rfl⟩⟩ }
    have : u = v := Subtype.ext (u.property.trans v.property.symm)
    subst this
    exact SimpleGraph.Reachable.refl u
  · rw [Set.disjoint_singleton]
    exact fun h => G.loopless.irrefl (f i) (h ▸ hf i j hij)
  · exact ⟨f i, rfl, f j, rfl, hf i j hij⟩

end BHSWConj61

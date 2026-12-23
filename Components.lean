module

public import BhswDefs
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Fintype.Pi
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Components: counting colourings constant on an edge set

For a finite vertex type `V`, an edge set `A ⊆ Sym2 V` and `n ∈ ℕ`, the maps
`σ : V → Fin n` that are constant on every edge of `A` correspond bijectively to the maps from
the connected components of `(V, A)` to `Fin n`; hence there are exactly `n^{c(A)}` of them.
This is the identity behind (0.0): the term of `A` in the subset expansion of the partition
function counts the `q^{k(A)}` maps constant on the components of `(V, A)`.
-/

@[expose] public section

namespace BHSWConj61

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The number of maps `V → Fin n` constant on every edge of `A` is `n ^ c(A)`. -/
theorem natCard_constMaps (A : Set (Sym2 V)) (n : ℕ) :
    Nat.card {σ : V → Fin n // ∀ a b : V, s(a, b) ∈ A → σ a = σ b} = n ^ numComponents A := by
  let H : SimpleGraph V := SimpleGraph.fromEdgeSet A
  let e : {σ : V → Fin n // ∀ a b : V, s(a, b) ∈ A → σ a = σ b} ≃
      (H.ConnectedComponent → Fin n) :=
    { toFun := fun ⟨σ, hσ⟩ =>
        SimpleGraph.ConnectedComponent.lift σ (by
          intro u v h
          induction h with
          | nil => intro _; rfl
          | cons hadj _ ih =>
            intro hp
            rw [SimpleGraph.fromEdgeSet_adj] at hadj
            exact (hσ _ _ hadj.1).trans (ih hp.of_cons))
      invFun := fun τ =>
        ⟨fun v => τ (H.connectedComponentMk v), by
          intro a b hab
          by_cases h : a = b
          · rw [h]
          · have hadj : H.Adj a b := (SimpleGraph.fromEdgeSet_adj A).2 ⟨hab, h⟩
            exact congrArg τ (SimpleGraph.ConnectedComponent.eq.2 hadj.reachable)⟩
      left_inv := fun ⟨σ, _⟩ => by
        ext v
        rfl
      right_inv := fun τ => by
        funext c
        induction c using SimpleGraph.ConnectedComponent.ind with
        | _ v => rfl }
  have : Finite H.ConnectedComponent :=
    Finite.of_surjective H.connectedComponentMk (fun c =>
      SimpleGraph.ConnectedComponent.ind (fun v => ⟨v, rfl⟩) c)
  rw [Nat.card_congr e, Nat.card_fun, Nat.card_eq_fintype_card, Fintype.card_fin]
  rfl

/-- With no edges every vertex is its own component. -/
theorem numComponents_empty : numComponents (∅ : Set (Sym2 V)) = Fintype.card V := by
  unfold numComponents
  rw [SimpleGraph.fromEdgeSet_empty]
  have e : V ≃ (⊥ : SimpleGraph V).ConnectedComponent :=
    Equiv.ofBijective (⊥ : SimpleGraph V).connectedComponentMk ⟨
      fun a b h => by
        rw [SimpleGraph.ConnectedComponent.eq, SimpleGraph.reachable_bot] at h
        exact h,
      fun c => SimpleGraph.ConnectedComponent.ind (fun v => ⟨v, rfl⟩) c⟩
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card]

end BHSWConj61

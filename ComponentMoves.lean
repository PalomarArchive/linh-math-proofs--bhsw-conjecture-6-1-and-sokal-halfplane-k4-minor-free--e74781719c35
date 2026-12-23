module

public import Components

/-!
# ComponentMoves: component counts under pendant and series moves

Let `x` be a vertex lying on no edge of `A`.
* (pendant) Joining `x` to a vertex `u ≠ x` merges the singleton component `{x}` into the
  component of `u`: `c(A ∪ {xu}) + 1 = c(A)`.
* (series) Joining `x` to `u` and to `w` (both `≠ x`) has the same effect on connectivity of the
  other vertices as the single edge `uw`, and absorbs `x`: `c(A ∪ {xu, xw}) + 1 = c(A ∪ {uw})`.

Both follow from `natCard_constMaps` (with `n = 2`) by explicit bijections between the sets of
edge-constant maps (the value at `x` is free, resp. forced equal to the value at `u`).
-/

@[expose] public section

namespace BHSWConj61

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Pendant move: `c(A ∪ {xu}) + 1 = c(A)` when `x` is isolated in `A` and `u ≠ x`. -/
theorem numComponents_insert_isolated {A : Set (Sym2 V)} {x u : V} (hx : ∀ z ∈ A, x ∉ z)
    (hux : u ≠ x) : numComponents (insert s(x, u) A) + 1 = numComponents A := by
  let e : {σ : V → Fin 2 // ∀ a b : V, s(a, b) ∈ A → σ a = σ b} ≃
      {σ : V → Fin 2 // ∀ a b : V, s(a, b) ∈ insert s(x, u) A → σ a = σ b} × Fin 2 :=
    { toFun := fun ⟨σ, hσ⟩ =>
        ⟨⟨Function.update σ x (σ u), fun a b hab => by
          rw [Set.mem_insert_iff] at hab
          rcases hab with h | h
          · rw [Sym2.eq_iff] at h
            rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · simp [Function.update_of_ne hux]
            · simp [Function.update_of_ne hux]
          · have ha : a ≠ x := fun hax => hx _ h (hax ▸ Sym2.mem_mk_left a b)
            have hb : b ≠ x := fun hbx => hx _ h (hbx ▸ Sym2.mem_mk_right a b)
            simpa [Function.update_of_ne ha, Function.update_of_ne hb] using hσ a b h⟩,
          σ x⟩
      invFun := fun ⟨⟨σ', hσ'⟩, c⟩ =>
        ⟨Function.update σ' x c, fun a b hab => by
          have ha : a ≠ x := fun hax => hx _ hab (hax ▸ Sym2.mem_mk_left a b)
          have hb : b ≠ x := fun hbx => hx _ hab (hbx ▸ Sym2.mem_mk_right a b)
          simpa [Function.update_of_ne ha, Function.update_of_ne hb] using
            hσ' a b (Set.mem_insert_of_mem _ hab)⟩
      left_inv := fun ⟨σ, _⟩ => by
        ext v
        simp [Function.update_idem, Function.update_eq_self]
      right_inv := fun ⟨⟨σ', hσ'⟩, c⟩ => by
        have hxu : σ' x = σ' u := hσ' x u (Set.mem_insert _ _)
        ext v
        · simp [Function.update_idem, Function.update_of_ne hux, ← hxu, Function.update_eq_self]
        · simp }
  have hcard : 2 ^ numComponents A = 2 ^ (numComponents (insert s(x, u) A) + 1) := by
    calc 2 ^ numComponents A
        = Nat.card {σ : V → Fin 2 // ∀ a b : V, s(a, b) ∈ A → σ a = σ b} :=
            (natCard_constMaps A 2).symm
      _ = Nat.card ({σ : V → Fin 2 // ∀ a b : V, s(a, b) ∈ insert s(x, u) A → σ a = σ b} × Fin 2) :=
            Nat.card_congr e
      _ = Nat.card {σ : V → Fin 2 // ∀ a b : V, s(a, b) ∈ insert s(x, u) A → σ a = σ b} *
            Nat.card (Fin 2) := Nat.card_prod _ _
      _ = 2 ^ numComponents (insert s(x, u) A) * 2 := by
            rw [natCard_constMaps, Nat.card_eq_fintype_card, Fintype.card_fin]
      _ = 2 ^ (numComponents (insert s(x, u) A) + 1) := (pow_succ _ _).symm
  exact (Nat.pow_right_injective (le_refl 2) hcard).symm

/-- Series move: `c(A ∪ {xu, xw}) + 1 = c(A ∪ {uw})` when `x` is isolated in `A`, `u,w ≠ x`. -/
theorem numComponents_insert_series {A : Set (Sym2 V)} {x u w : V} (hx : ∀ z ∈ A, x ∉ z)
    (hux : u ≠ x) (hwx : w ≠ x) :
    numComponents (insert s(x, u) (insert s(x, w) A)) + 1 = numComponents (insert s(u, w) A) := by
  let e : {σ : V → Fin 2 // ∀ a b : V, s(a, b) ∈ insert s(u, w) A → σ a = σ b} ≃
      {σ : V → Fin 2 // ∀ a b : V, s(a, b) ∈ insert s(x, u) (insert s(x, w) A) → σ a = σ b} × Fin 2 :=
    { toFun := fun ⟨σ, hσ⟩ =>
        ⟨⟨Function.update σ x (σ u), fun a b hab => by
          have huw : σ u = σ w := hσ u w (Set.mem_insert _ _)
          simp only [Set.mem_insert_iff] at hab
          rcases hab with h | h | h
          · rw [Sym2.eq_iff] at h
            rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · simp [Function.update_of_ne hux]
            · simp [Function.update_of_ne hux]
          · rw [Sym2.eq_iff] at h
            rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · simp [Function.update_of_ne hwx, huw]
            · simp [Function.update_of_ne hwx, huw]
          · have ha : a ≠ x := fun hax => hx _ h (hax ▸ Sym2.mem_mk_left a b)
            have hb : b ≠ x := fun hbx => hx _ h (hbx ▸ Sym2.mem_mk_right a b)
            simpa [Function.update_of_ne ha, Function.update_of_ne hb] using
              hσ a b (Set.mem_insert_of_mem _ h)⟩,
          σ x⟩
      invFun := fun ⟨⟨σ', hσ'⟩, c⟩ =>
        ⟨Function.update σ' x c, fun a b hab => by
          have hxu : σ' x = σ' u := hσ' x u (Set.mem_insert _ _)
          have hxw : σ' x = σ' w := hσ' x w (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
          rw [Set.mem_insert_iff] at hab
          rcases hab with h | h
          · rw [Sym2.eq_iff] at h
            rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · simp [Function.update_of_ne hux, Function.update_of_ne hwx, ← hxu, hxw]
            · simp [Function.update_of_ne hux, Function.update_of_ne hwx, ← hxu, hxw]
          · have ha : a ≠ x := fun hax => hx _ h (hax ▸ Sym2.mem_mk_left a b)
            have hb : b ≠ x := fun hbx => hx _ h (hbx ▸ Sym2.mem_mk_right a b)
            simpa [Function.update_of_ne ha, Function.update_of_ne hb] using
              hσ' a b (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ h))⟩
      left_inv := fun ⟨σ, _⟩ => by
        ext v
        simp [Function.update_idem, Function.update_eq_self]
      right_inv := fun ⟨⟨σ', hσ'⟩, c⟩ => by
        have hxu : σ' x = σ' u := hσ' x u (Set.mem_insert _ _)
        ext v
        · simp [Function.update_idem, Function.update_of_ne hux, ← hxu, Function.update_eq_self]
        · simp }
  have hcard : 2 ^ numComponents (insert s(u, w) A) =
      2 ^ (numComponents (insert s(x, u) (insert s(x, w) A)) + 1) := by
    calc 2 ^ numComponents (insert s(u, w) A)
        = Nat.card {σ : V → Fin 2 // ∀ a b : V, s(a, b) ∈ insert s(u, w) A → σ a = σ b} :=
            (natCard_constMaps (insert s(u, w) A) 2).symm
      _ = Nat.card ({σ : V → Fin 2 //
            ∀ a b : V, s(a, b) ∈ insert s(x, u) (insert s(x, w) A) → σ a = σ b} × Fin 2) :=
            Nat.card_congr e
      _ = Nat.card {σ : V → Fin 2 //
            ∀ a b : V, s(a, b) ∈ insert s(x, u) (insert s(x, w) A) → σ a = σ b} *
            Nat.card (Fin 2) := Nat.card_prod _ _
      _ = 2 ^ numComponents (insert s(x, u) (insert s(x, w) A)) * 2 := by
            rw [natCard_constMaps, Nat.card_eq_fintype_card, Fintype.card_fin]
      _ = 2 ^ (numComponents (insert s(x, u) (insert s(x, w) A)) + 1) := (pow_succ _ _).symm
  exact (Nat.pow_right_injective (le_refl 2) hcard).symm

end BHSWConj61

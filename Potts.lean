module

public import ComponentMoves
public import Mathlib.Data.Multiset.Powerset
public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Mathlib.Analysis.Complex.Basic

/-!
# Potts: the multivariate partition function of a weighted multigraph and its reductions

A weighted multigraph on the fixed finite vertex type `V` is a multiset `E` of edge labels
together with `ends : ε → Sym2 V` and complex weights `c : ε → ℂ`; its Potts partition function
(Fortuin–Kasteleyn form) is
`Z(E) = ∑_{A ⊆ E} q^{k(A)} ∏_{e∈A} c(e)`,
with `k(A)` the number of components of `(V, A)`. Vertices on no edge are isolated and contribute
a factor `q`. The chromatic polynomial is the case of chromatic weights `c ≡ -1`.

Reduction laws (the classical Potts series/parallel rules, Corollary 1.2):
* parallel: two edges with the same ends act as one edge of weight `c₁+c₂+c₁c₂`;
* pendant: an edge `xu` whose end `x` lies on no other edge contributes the factor `1 + c/q`;
* series: edges `xu`, `xw` with `x` on no other edge act as the factor `(q+c₁+c₂)/q` times a
  single edge `uw` of weight `c` with `(q+c₁+c₂)c = c₁c₂`.
-/

@[expose] public section

namespace BHSWConj61

variable {V : Type*} [Fintype V] [DecidableEq V] {ε : Type*}

/-- The Potts partition function `∑_{A ⊆ E} q^{k(A)} ∏_{e∈A} c(e)` of a weighted multigraph. -/
noncomputable def Zm (ends : ε → Sym2 V) (c : ε → ℂ) (q : ℂ) (E : Multiset ε) : ℂ :=
  (E.powerset.map fun A => q ^ numComponents {z | ∃ e ∈ A, ends e = z} * (A.map c).prod).sum

section
variable (ends : ε → Sym2 V) (c : ε → ℂ) (q : ℂ)

private def setEnds (A : Multiset ε) : Set (Sym2 V) :=
  {z | ∃ e ∈ A, ends e = z}

omit [Fintype V] [DecidableEq V] in
private lemma setEnds_zero : setEnds ends (0 : Multiset ε) = ∅ := by
  ext z
  simp [setEnds]

omit [Fintype V] [DecidableEq V] in
private lemma setEnds_cons (a : ε) (A : Multiset ε) :
    setEnds ends (a ::ₘ A) = insert (ends a) (setEnds ends A) := by
  ext z
  simp only [setEnds, Set.mem_ofPred_eq, Multiset.mem_cons, Set.mem_insert_iff]
  constructor
  · rintro ⟨e, rfl | he, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨e, he, rfl⟩
  · rintro (rfl | ⟨e, he, rfl⟩)
    · exact ⟨a, Or.inl rfl, rfl⟩
    · exact ⟨e, Or.inr he, rfl⟩

omit [Fintype V] [DecidableEq V] in
private lemma setEnds_map {ε' : Type*} (f : ε' → ε) (A : Multiset ε') :
    setEnds ends (A.map f) = setEnds (ends ∘ f) A := by
  ext z
  simp [setEnds]

private lemma powerset_map {ε' : Type*} (f : ε' → ε) (E : Multiset ε') :
    (E.map f).powerset = E.powerset.map (Multiset.map f) := by
  induction E using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.powerset_cons, Multiset.map_add, ih, Multiset.map_map]
    congr 1
    exact Multiset.map_congr rfl fun x _ => by simp [Function.comp]

omit [Fintype V] [DecidableEq V] in
private lemma Zm_cons (e : ε) (E : Multiset ε) :
    Zm ends c q (e ::ₘ E) =
      Zm ends c q E +
        c e * (E.powerset.map fun A =>
          q ^ numComponents (insert (ends e) (setEnds ends A)) * (A.map c).prod).sum := by
  unfold Zm
  rw [Multiset.powerset_cons, Multiset.map_add, Multiset.sum_add]
  congr 1
  rw [Multiset.map_map, ← Multiset.sum_map_mul_left]
  congr 1
  refine Multiset.map_congr rfl fun A _ => ?_
  change q ^ numComponents (setEnds ends (e ::ₘ A)) * ((e ::ₘ A).map c).prod = _
  rw [setEnds_cons, Multiset.map_cons, Multiset.prod_cons]
  ring

theorem Zm_zero : Zm ends c q 0 = q ^ Fintype.card V := by
  unfold Zm
  change ((0 : Multiset ε).powerset.map fun A =>
    q ^ numComponents (setEnds ends A) * (A.map c).prod).sum = _
  rw [Multiset.powerset_zero, Multiset.map_singleton, Multiset.sum_singleton,
    setEnds_zero, numComponents_empty, Multiset.map_zero, Multiset.prod_zero, mul_one]

/-- Relabelling edges along a map. -/
theorem Zm_map {ε' : Type*} (f : ε' → ε) (E : Multiset ε') :
    Zm ends c q (E.map f) = Zm (ends ∘ f) (c ∘ f) q E := by
  unfold Zm
  rw [powerset_map, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun A _ => ?_
  change q ^ numComponents (setEnds ends (A.map f)) * ((A.map f).map c).prod =
    q ^ numComponents (setEnds (ends ∘ f) A) * (A.map (c ∘ f)).prod
  rw [setEnds_map, Multiset.map_map]

/-- `Zm` only depends on `ends` and `c` on the edges of `E`. -/
theorem Zm_congr {ends' : ε → Sym2 V} {c' : ε → ℂ} {E : Multiset ε}
    (h : ∀ e ∈ E, ends e = ends' e ∧ c e = c' e) : Zm ends c q E = Zm ends' c' q E := by
  unfold Zm
  congr 1
  refine Multiset.map_congr rfl fun A hA => ?_
  have hsub : ∀ e ∈ A, e ∈ E := fun e he => Multiset.mem_of_le (Multiset.mem_powerset.1 hA) he
  have hset : ({z | ∃ e ∈ A, ends e = z} : Set (Sym2 V)) = {z | ∃ e ∈ A, ends' e = z} := by
    ext z
    exact exists_congr fun e => and_congr_right fun he => by rw [(h e (hsub e he)).1]
  have hprod : (A.map c).prod = (A.map c').prod := by
    congr 1
    exact Multiset.map_congr rfl fun e he => (h e (hsub e he)).2
  rw [hset, hprod]

/-- **Parallel reduction.** -/
theorem Zm_parallel {e₁ e₂ e : ε} {E : Multiset ε} (h₁₂ : ends e₁ = ends e₂)
    (he : ends e = ends e₁) (hc : c e = c e₁ + c e₂ + c e₁ * c e₂) :
    Zm ends c q (e₁ ::ₘ e₂ ::ₘ E) = Zm ends c q (e ::ₘ E) := by
  rw [Zm_cons, Zm_cons, Zm_cons]
  have hinner :
      ((e₂ ::ₘ E).powerset.map fun A =>
        q ^ numComponents (insert (ends e₁) (setEnds ends A)) * (A.map c).prod).sum =
      (E.powerset.map fun A =>
        q ^ numComponents (insert (ends e₁) (setEnds ends A)) * (A.map c).prod).sum +
      c e₂ * (E.powerset.map fun A =>
        q ^ numComponents (insert (ends e₁) (setEnds ends A)) * (A.map c).prod).sum := by
    rw [Multiset.powerset_cons, Multiset.map_add, Multiset.sum_add]
    congr 1
    rw [Multiset.map_map, ← Multiset.sum_map_mul_left]
    congr 1
    refine Multiset.map_congr rfl fun A _ => ?_
    change q ^ numComponents (insert (ends e₁) (setEnds ends (e₂ ::ₘ A))) *
        ((e₂ ::ₘ A).map c).prod = _
    rw [setEnds_cons, ← h₁₂, Set.insert_idem, Multiset.map_cons, Multiset.prod_cons]
    ring
  rw [hinner, he, hc]
  have hsum₂ :
      (E.powerset.map fun A =>
        q ^ numComponents (insert (ends e₂) (setEnds ends A)) * (A.map c).prod).sum =
      (E.powerset.map fun A =>
        q ^ numComponents (insert (ends e₁) (setEnds ends A)) * (A.map c).prod).sum := by
    rw [← h₁₂]
  rw [hsum₂]
  ring

/-- **Pendant reduction.** -/
theorem Zm_pendant (hq : q ≠ 0) {e : ε} {E : Multiset ε} {x u : V} (he : ends e = s(x, u))
    (hux : u ≠ x) (hE : ∀ f ∈ E, x ∉ ends f) :
    Zm ends c q (e ::ₘ E) = (1 + c e / q) * Zm ends c q E := by
  rw [Zm_cons]
  have hterm :
      (E.powerset.map fun A =>
        q ^ numComponents (insert (ends e) (setEnds ends A)) * (A.map c).prod).sum =
      (1 / q) * Zm ends c q E := by
    unfold Zm
    rw [← Multiset.sum_map_mul_left]
    congr 1
    refine Multiset.map_congr rfl fun A hA => ?_
    have hx : ∀ z ∈ setEnds ends A, x ∉ z := by
      rintro z ⟨f, hf, rfl⟩
      exact hE f (Multiset.mem_of_le (Multiset.mem_powerset.1 hA) hf)
    have hk : numComponents (insert (ends e) (setEnds ends A)) + 1 =
        numComponents (setEnds ends A) := by
      rw [he]
      exact numComponents_insert_isolated hx hux
    change q ^ numComponents (insert (ends e) (setEnds ends A)) * (A.map c).prod =
      (1 / q) * (q ^ numComponents (setEnds ends A) * (A.map c).prod)
    rw [← hk, pow_succ]
    field_simp [hq]
  rw [hterm]
  ring

/-- **Series reduction.** -/
theorem Zm_series (hq : q ≠ 0) {e₁ e₂ e : ε} {E : Multiset ε} {x u w : V}
    (h₁ : ends e₁ = s(x, u)) (h₂ : ends e₂ = s(x, w)) (hux : u ≠ x) (hwx : w ≠ x)
    (hE : ∀ f ∈ E, x ∉ ends f) (he : ends e = s(u, w))
    (hc : (q + c e₁ + c e₂) * c e = c e₁ * c e₂) :
    Zm ends c q (e₁ ::ₘ e₂ ::ₘ E) = (q + c e₁ + c e₂) / q * Zm ends c q (e ::ₘ E) := by
  set Z := Zm ends c q E
  set Y := (E.powerset.map fun A =>
    q ^ numComponents (insert s(u, w) (setEnds ends A)) * (A.map c).prod).sum
  have hxA : ∀ {A : Multiset ε}, A ∈ E.powerset → ∀ z ∈ setEnds ends A, x ∉ z := by
    intro A hA z hz
    rcases hz with ⟨f, hf, rfl⟩
    exact hE f (Multiset.mem_of_le (Multiset.mem_powerset.1 hA) hf)
  have h1term :
      (E.powerset.map fun A =>
        q ^ numComponents (insert (ends e₁) (setEnds ends A)) * (A.map c).prod).sum =
      (1 / q) * Z := by
    change _ = (1 / q) * Zm ends c q E
    unfold Zm
    rw [← Multiset.sum_map_mul_left]
    congr 1
    refine Multiset.map_congr rfl fun A hA => ?_
    have hk : numComponents (insert (ends e₁) (setEnds ends A)) + 1 =
        numComponents (setEnds ends A) := by
      rw [h₁]
      exact numComponents_insert_isolated (hxA hA) hux
    change q ^ numComponents (insert (ends e₁) (setEnds ends A)) * (A.map c).prod =
      (1 / q) * (q ^ numComponents (setEnds ends A) * (A.map c).prod)
    rw [← hk, pow_succ]
    field_simp [hq]
  have h2term :
      (E.powerset.map fun A =>
        q ^ numComponents (insert (ends e₂) (setEnds ends A)) * (A.map c).prod).sum =
      (1 / q) * Z := by
    change _ = (1 / q) * Zm ends c q E
    unfold Zm
    rw [← Multiset.sum_map_mul_left]
    congr 1
    refine Multiset.map_congr rfl fun A hA => ?_
    have hk : numComponents (insert (ends e₂) (setEnds ends A)) + 1 =
        numComponents (setEnds ends A) := by
      rw [h₂]
      exact numComponents_insert_isolated (hxA hA) hwx
    change q ^ numComponents (insert (ends e₂) (setEnds ends A)) * (A.map c).prod =
      (1 / q) * (q ^ numComponents (setEnds ends A) * (A.map c).prod)
    rw [← hk, pow_succ]
    field_simp [hq]
  have h12term :
      (E.powerset.map fun A =>
        q ^ numComponents (insert (ends e₁) (insert (ends e₂) (setEnds ends A))) *
          (A.map c).prod).sum =
      (1 / q) * Y := by
    rw [← Multiset.sum_map_mul_left]
    congr 1
    refine Multiset.map_congr rfl fun A hA => ?_
    have hk : numComponents (insert (ends e₁) (insert (ends e₂) (setEnds ends A))) + 1 =
        numComponents (insert s(u, w) (setEnds ends A)) := by
      rw [h₁, h₂]
      exact numComponents_insert_series (hxA hA) hux hwx
    rw [← hk, pow_succ]
    field_simp [hq]
  have hinner :
      ((e₂ ::ₘ E).powerset.map fun A =>
        q ^ numComponents (insert (ends e₁) (setEnds ends A)) * (A.map c).prod).sum =
      (1 / q) * Z + c e₂ * ((1 / q) * Y) := by
    rw [Multiset.powerset_cons, Multiset.map_add, Multiset.sum_add, h1term]
    congr 1
    rw [Multiset.map_map, ← h12term, ← Multiset.sum_map_mul_left]
    congr 1
    refine Multiset.map_congr rfl fun A _ => ?_
    change q ^ numComponents (insert (ends e₁) (setEnds ends (e₂ ::ₘ A))) *
        ((e₂ ::ₘ A).map c).prod = _
    rw [setEnds_cons, Multiset.map_cons, Multiset.prod_cons]
    ring
  rw [Zm_cons, Zm_cons, Zm_cons, hinner, h2term, he]
  change Z + c e₂ * (1 / q * Z) + c e₁ * (1 / q * Z + c e₂ * (1 / q * Y)) =
    (q + c e₁ + c e₂) / q * (Z + c e * Y)
  have hceq : (q + c e₁ + c e₂) / q * (c e * Y) = c e₁ * (c e₂ * (1 / q * Y)) := by
    calc (q + c e₁ + c e₂) / q * (c e * Y)
        = ((q + c e₁ + c e₂) * c e) / q * Y := by ring
      _ = (c e₁ * c e₂) / q * Y := by rw [hc]
      _ = c e₁ * (c e₂ * (1 / q * Y)) := by ring
  calc Z + c e₂ * (1 / q * Z) + c e₁ * (1 / q * Z + c e₂ * (1 / q * Y))
      = (q + c e₁ + c e₂) / q * Z + c e₁ * (c e₂ * (1 / q * Y)) := by field_simp [hq]; ring
    _ = (q + c e₁ + c e₂) / q * Z + (q + c e₁ + c e₂) / q * (c e * Y) := by rw [hceq]
    _ = (q + c e₁ + c e₂) / q * (Z + c e * Y) := by ring

end

/-- Whitney's expansion of `χ_G` is the partition function with chromatic weights. -/
theorem chromaticEval_eq_Zm (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℂ) :
    chromaticEval G q = Zm (id : Sym2 V → Sym2 V) (fun _ => (-1 : ℂ)) q G.edgeFinset.val := by
  unfold chromaticEval Zm
  rw [Finset.sum_eq_multiset_sum]
  have hval : G.edgeFinset.powerset.val =
      G.edgeFinset.val.powerset.pmap Finset.mk
        (fun _ ht => Multiset.nodup_of_le (Multiset.mem_powerset.1 ht) G.edgeFinset.nodup) := by
    rfl
  rw [hval, Multiset.map_pmap]
  have hpmap :
      G.edgeFinset.val.powerset.pmap
        (fun a h => (-1 : ℂ) ^ (Finset.mk a h).card * q ^ numComponents (Finset.mk a h : Set (Sym2 V)))
        (fun _ ht => Multiset.nodup_of_le (Multiset.mem_powerset.1 ht) G.edgeFinset.nodup) =
      G.edgeFinset.val.powerset.map
        (fun a => (-1 : ℂ) ^ a.card * q ^ numComponents ({z | z ∈ a} : Set (Sym2 V))) := by
    have hcoe : ∀ (a : Multiset (Sym2 V)) (h : a.Nodup),
        ((Finset.mk a h : Finset (Sym2 V)) : Set (Sym2 V)) = {z | z ∈ a} := by
      intro a h; ext z; rfl
    simp only [Finset.card_mk, hcoe, Multiset.pmap_eq_map]
  rw [hpmap]
  congr 1
  refine Multiset.map_congr rfl fun A _ => ?_
  have hset : ({z | ∃ e ∈ A, id e = z} : Set (Sym2 V)) = {z | z ∈ A} := by
    ext z
    simp
  have hprod : (A.map fun _ => (-1 : ℂ)).prod = (-1 : ℂ) ^ A.card := by
    rw [Multiset.map_const', Multiset.prod_replicate]
  rw [hset, hprod, mul_comm]

end BHSWConj61

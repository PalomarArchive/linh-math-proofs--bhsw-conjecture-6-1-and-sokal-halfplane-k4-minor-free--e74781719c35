module

public import Potts
public import ComplexSteps
public import Minor

/-!
# Multigraph: certified 2-terminal edges, loads and the underlying simple graph

The master induction (Proposition 3.1) is run on a multigraph whose edges are *effective edges*:
each `e : TEdge V` stands for a 2-terminal series–parallel graph with terminals `e.u`, `e.w`, of
type `(e.a, e.b)` (its terminal degrees) and transmissivity `e.t`. Its Potts weight is
`wt q e.t` (Corollary 1.2(5)), so the multigraph has partition function
`ZE q E = Zm TEdge.ends (wt q ·.t) q E`.

* `load E x` is the total degree that the effective edges of `E` occupy at `x`
  (`a` at the `u`-end, `b` at the `w`-end); it is the degree of `x` in the graph represented.
* `under E` is the underlying simple graph; series reductions contract an edge of it, parallel
  reductions leave it unchanged, pendant reductions delete a vertex, so `K₄`-minor-freeness is
  preserved.
* `Cert Δ ρ e`: `e` is a certified leaf (type in `{1,…,Δ-1}²`, `t ∈ 𝒯°_{a,b}`).
* `Good Δ ρ E`: all edges certified, all loads `≤ Δ`, and `under E` has no `K₄` minor.
-/

@[expose] public section

namespace BHSWConj61

/-- An effective edge: terminals `u`, `w`, type `(a, b)`, transmissivity `t`. -/
structure TEdge (V : Type*) where
  u : V
  w : V
  a : ℕ
  b : ℕ
  t : ℂ

variable {V : Type*}

namespace TEdge

/-- The (unordered) ends of an effective edge. -/
def ends (e : TEdge V) : Sym2 V := s(e.u, e.w)

/-- Swapping the two terminals (and the type). -/
def flip (e : TEdge V) : TEdge V := ⟨e.w, e.u, e.b, e.a, e.t⟩

@[simp] theorem ends_flip (e : TEdge V) : e.flip.ends = e.ends := Sym2.eq_swap

@[simp] theorem flip_t (e : TEdge V) : e.flip.t = e.t := rfl

end TEdge

variable [DecidableEq V]

/-- Degree occupied by `e` at `x`. -/
def loadAt (x : V) (e : TEdge V) : ℕ := (if e.u = x then e.a else 0) + (if e.w = x then e.b else 0)

/-- Total degree occupied at `x` by the effective edges of `E`. -/
def load (E : Multiset (TEdge V)) (x : V) : ℕ := (E.map (loadAt x)).sum

/-- The underlying simple graph of a multigraph of effective edges. -/
def under (E : Multiset (TEdge V)) : SimpleGraph V where
  Adj x y := x ≠ y ∧ ∃ e ∈ E, e.ends = s(x, y)
  symm := ⟨fun x y ⟨h1, e, he, h2⟩ => ⟨Ne.symm h1, e, he, by rw [h2, Sym2.eq_swap]⟩⟩
  loopless := ⟨fun x h => h.1 rfl⟩

noncomputable instance (E : Multiset (TEdge V)) : DecidableRel (under E).Adj :=
  Classical.decRel _

/-- `e` is a certified effective edge (a certified leaf of Section 3). -/
def Cert (Δ : ℕ) (ρ : ℝ) (e : TEdge V) : Prop :=
  e.u ≠ e.w ∧ 1 ≤ e.a ∧ e.a ≤ Δ - 1 ∧ 1 ≤ e.b ∧ e.b ≤ Δ - 1 ∧ InTarget ρ e.a e.b e.t

/-- The invariant of the master induction. -/
def Good (Δ : ℕ) (ρ : ℝ) (E : Multiset (TEdge V)) : Prop :=
  (∀ e ∈ E, Cert Δ ρ e) ∧ (∀ x, load E x ≤ Δ) ∧ ¬ HasK4Minor (under E)

/-- Partition function of a multigraph of effective edges. -/
noncomputable def ZE [Fintype V] (q : ℂ) (E : Multiset (TEdge V)) : ℂ :=
  Zm TEdge.ends (fun e => wt q e.t) q E

/-! ## Basic bookkeeping -/

theorem load_cons (e : TEdge V) (E : Multiset (TEdge V)) (x : V) :
    load (e ::ₘ E) x = loadAt x e + load E x := by
  simp [load]

theorem loadAt_flip (x : V) (e : TEdge V) : loadAt x e.flip = loadAt x e := by
  unfold loadAt TEdge.flip; exact Nat.add_comm _ _

theorem load_mono {E F : Multiset (TEdge V)} (h : E ≤ F) (x : V) : load E x ≤ load F x := by
  obtain ⟨G, rfl⟩ := Multiset.le_iff_exists_add.mp h
  simp only [load, Multiset.map_add, Multiset.sum_add]
  exact Nat.le_add_right _ _

theorem under_mono {E F : Multiset (TEdge V)} (h : E ≤ F) : under E ≤ under F := by
  intro x y ⟨hxy, e, he, hends⟩
  exact ⟨hxy, e, Multiset.mem_of_le h he, hends⟩

theorem Cert.flip {Δ : ℕ} {ρ : ℝ} {e : TEdge V} (h : Cert Δ ρ e) : Cert Δ ρ e.flip := by
  rcases h with ⟨hneq, ha1, ha2, hb1, hb2, ht⟩
  exact ⟨Ne.symm hneq, hb1, hb2, ha1, ha2, ht.symm⟩

theorem Good.mono {Δ : ℕ} {ρ : ℝ} {E F : Multiset (TEdge V)} (h : E ≤ F) (hF : Good Δ ρ F) :
    Good Δ ρ E := by
  rcases hF with ⟨hc, hl, hmin⟩
  refine ⟨fun e he => hc e (Multiset.mem_of_le h he),
    fun x => (load_mono h x).trans (hl x),
    fun hE => hmin (hE.mono (under_mono h))⟩

theorem Good.flip {Δ : ℕ} {ρ : ℝ} {e : TEdge V} {E : Multiset (TEdge V)}
    (h : Good Δ ρ (e ::ₘ E)) : Good Δ ρ (e.flip ::ₘ E) := by
  rcases h with ⟨hc, hl, hmin⟩
  have hunder : under (e.flip ::ₘ E) = under (e ::ₘ E) := by
    ext x y
    simp only [under, Multiset.mem_cons, exists_eq_or_imp, TEdge.ends_flip]
  refine ⟨?_, ?_, ?_⟩
  · intro f hf
    rw [Multiset.mem_cons] at hf
    rcases hf with rfl | hf
    · exact (hc e (Multiset.mem_cons_self e E)).flip
    · exact hc f (Multiset.mem_cons_of_mem hf)
  · intro x
    rw [load_cons, loadAt_flip, ← load_cons]
    exact hl x
  · rwa [hunder]

theorem ZE_flip [Fintype V] (q : ℂ) (e : TEdge V) (E : Multiset (TEdge V)) :
    ZE q (e.flip ::ₘ E) = ZE q (e ::ₘ E) := by
  unfold ZE Zm
  rw [Multiset.powerset_cons, Multiset.powerset_cons,
    Multiset.map_add, Multiset.map_add, Multiset.sum_add, Multiset.sum_add]
  congr 1
  simp only [Multiset.map_map, Function.comp_def]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun A _ => ?_)
  have hset : ({z | ∃ f ∈ e.flip ::ₘ A, f.ends = z} : Set (Sym2 V)) =
      {z | ∃ f ∈ e ::ₘ A, f.ends = z} := by
    ext z
    simp only [Set.mem_ofPred_eq, Multiset.mem_cons, exists_eq_or_imp, TEdge.ends_flip]
  simp only [hset, Multiset.map_cons, Multiset.prod_cons, TEdge.flip_t]

/-- A vertex with zero load lies on no edge of a certified multigraph. -/
theorem not_mem_ends_of_load_eq_zero {Δ : ℕ} {ρ : ℝ} {E : Multiset (TEdge V)}
    (hc : ∀ e ∈ E, Cert Δ ρ e) {x : V} (hx : load E x = 0) : ∀ f ∈ E, x ∉ f.ends := by
  intro f hf
  have hzero : loadAt x f = 0 :=
    Multiset.sum_eq_zero_iff.mp hx _ (Multiset.mem_map_of_mem _ hf)
  rcases hc f hf with ⟨_, ha1, _, hb1, _, _⟩
  have hfu : f.u ≠ x := by
    intro h
    simp only [loadAt, h, ↓reduceIte] at hzero
    omega
  have hfw : f.w ≠ x := by
    intro h
    simp only [loadAt, h, ↓reduceIte] at hzero
    omega
  intro hmem
  rw [TEdge.ends, Sym2.mem_iff] at hmem
  rcases hmem with rfl | rfl
  · exact hfu rfl
  · exact hfw rfl

end BHSWConj61

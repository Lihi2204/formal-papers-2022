module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fedor V. Fomin, Petr A. Golovach, Tanmay
   Inamdar, Nidhi Purohit, Saket Saurabh, "Exact Exponential Algorithms for Clustering
   Problems", arXiv:2208.06847, https://arxiv.org/abs/2208.06847. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_06847.Defs
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Data.Sym.Sym2
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Auxiliary Graph Reduction for `k`-Median and `k`-Means (Section 3)

Formalizes the auxiliary-graph construction and matching-clustering correspondence of
Section 3 (`main.tex:608-798`) of Fomin, Golovach, Inamdar, Purohit, and Saurabh,
*Exact Exponential Algorithms for Clustering Problems* (`arXiv:2208.06847`):

* `AuxVertex`, `auxGraph`, `auxWeight`: the auxiliary graph `G` for a guess `(k₁, k₂, k₃, C₃)`
  consisting of center copies `W = ⋃ C_i`, unclustered points `Y = X \ C₃`, isolated-cluster
  dummies `U_iso`, and filler vertices `Z_fill` (`main.tex:629-650`).
* **Lemma 1 (`main.tex:653-655`)**: `auxGraph_exists_perfectMatching` — the auxiliary graph `G`
  admits a perfect matching whenever the guess parameters satisfy `k₁ + 2 * k₂ + k₃ ≤ |X|` and
  either `k₃ ≥ 1` or `k₁ + 2 * k₂ = |X|`.
* **Lemma 2 (`main.tex:701-704`)**:
  - Forward extraction (`extractClustering_of_perfectMatching`): every perfect matching `M` of
    `G` yields a valid `(k₁ + k₂ + k₃)`-clustering of `X` with cost equal to the matching weight
    of `M` (`main.tex:707-750`).
  - Reverse construction (`exists_perfectMatching_of_clustering`): any clustering with `k₁`
    Type-1 (size `1`), `k₂` Type-2 (size `2`), and `k₃` Type-3 (size `≥ 3`) clusters with
    Type-3 center set `C₃` yields a perfect matching of `G` of equal weight (`main.tex:752-788`).
  - Exact optimality equality (`auxGraph_optMatching_eq_optKMedian`): `OPT_mm(G) = OPT_kmed(X)`
    on the optimal guess `(k₁*, k₂*, k₃*, C₃*)`.
* **Remark (`main.tex:796-798`)**: All results require only `d(x, x) = 0`, `d(x, y) = d(y, x)`,
  and `0 ≤ d(x, y)` (no triangle inequality), hence apply identically to `k`-means (`d^2`) and
  general `z`-th power clustering objectives (`d^z`).
-/

public section

namespace Papers.arxiv_2208_06847

open Finset SimpleGraph

/-! ### Perfect Matching Representation & Weight -/

/-- A perfect matching on a finite simple graph `G` represented as a fixed-point-free involution
`partner : V → V` along edges of `G`. -/
@[ext]
structure GraphPM {V : Type*} (G : SimpleGraph V) where
  /-- The vertex matched to each vertex `v`. -/
  partner : V → V
  /-- Matching is an involution. -/
  involutive : Function.Involutive partner
  /-- Every vertex is adjacent to its matched partner in `G`. -/
  adj_partner : ∀ v, G.Adj v (partner v)

namespace GraphPM

variable {V : Type*} {G : SimpleGraph V}

/-- No vertex is matched to itself. -/
theorem partner_ne (M : GraphPM G) (v : V) : M.partner v ≠ v :=
  (M.adj_partner v).ne.symm

/-- `partner` is bijective. -/
theorem partner_bijective (M : GraphPM G) : Function.Bijective M.partner :=
  M.involutive.bijective

/-- Convert a `GraphPM G` to a Mathlib `G.Subgraph` satisfying `Subgraph.IsPerfectMatching`. -/
@[expose] def toSubgraph (M : GraphPM G) : G.Subgraph where
  verts := Set.univ
  Adj u v := M.partner u = v
  adj_sub {u v} h := h ▸ M.adj_partner u
  edge_vert _ := Set.mem_univ _
  symm := ⟨fun _ _ h ↦ by rw [← h, M.involutive]⟩

/-- `M.toSubgraph` is a Mathlib `IsPerfectMatching`. -/
theorem toSubgraph_isPerfectMatching (M : GraphPM G) : M.toSubgraph.IsPerfectMatching := by
  refine ⟨?_, fun v ↦ Set.mem_univ v⟩
  intro v _
  exact ⟨M.partner v, rfl, fun w hw ↦ Eq.symm hw⟩

/-- Every Mathlib `Subgraph.IsPerfectMatching` gives a `GraphPM G`. -/
noncomputable def ofSubgraph {M : G.Subgraph} (hM : M.IsPerfectMatching) : GraphPM G where
  partner v := (hM.1 (hM.2 v)).choose
  involutive v := by
    have h1 : M.Adj v (hM.1 (hM.2 v)).choose := (hM.1 (hM.2 v)).choose_spec.1
    have h2 : M.Adj (hM.1 (hM.2 v)).choose v := M.adj_symm h1
    exact ((hM.1 (hM.2 _)).choose_spec.2 v h2).symm
  adj_partner v := M.adj_sub (hM.1 (hM.2 v)).choose_spec.1

/-- The finite set of undirected edges `{v, M.partner v}` in a perfect matching `M`. -/
@[expose] def edgeFinset [Fintype V] [DecidableEq V] (M : GraphPM G) : Finset (Sym2 V) :=
  Finset.univ.image fun v : V ↦ s(v, M.partner v)

/-- Twice the sum of edge weights over `M.edgeFinset` equals the vertex sum
`∑ v, w v (partner v)`. -/
theorem two_nsmul_sum_edgeFinset [Fintype V] [DecidableEq V] {W : Type*} [AddCommMonoid W]
    (M : GraphPM G) (w : V → V → W) (hwsym : ∀ u v, w u v = w v u) :
    2 • ∑ e ∈ M.edgeFinset, Sym2.lift ⟨w, hwsym⟩ e = ∑ v : V, w v (M.partner v) := by
  let f : V → Sym2 V := fun v ↦ s(v, M.partner v)
  have hfib : ∀ e ∈ M.edgeFinset,
      (Finset.univ.filter fun v : V ↦ f v = e).card = 2 := by
    intro e he
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp he
    have hset : (Finset.univ.filter fun v : V ↦ f v = f u) = {u, M.partner u} := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, f, Sym2.eq_iff]
      constructor
      · rintro (⟨h1, _⟩ | ⟨h1, _⟩)
        · exact Or.inl h1
        · exact Or.inr h1
      · rintro (rfl | rfl)
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, M.involutive u⟩
    rw [hset, Finset.card_pair (M.partner_ne u).symm]
  have hsum :
      ∑ v : V, w v (M.partner v) =
        ∑ e ∈ M.edgeFinset, ∑ v ∈ Finset.univ.filter (fun v ↦ f v = e), w v (M.partner v) :=
    (Finset.sum_fiberwise_of_maps_to
      (fun v _ ↦ Finset.mem_image_of_mem f (Finset.mem_univ v)) _).symm
  rw [hsum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have hconst : ∀ v ∈ Finset.univ.filter (fun v ↦ f v = e),
      w v (M.partner v) = Sym2.lift ⟨w, hwsym⟩ e := by
    intro v hv
    have hfv : f v = e := (Finset.mem_filter.mp hv).2
    rw [← hfv]
    rfl
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, hfib e he]

/-- The weight `∑_{e ∈ M} w(e)` of a perfect matching `M` for symmetric edge weights `w`. -/
@[expose] def weight [Fintype V] [DecidableEq V] {W : Type*} [AddCommMonoid W]
    (M : GraphPM G) (w : V → V → W) (hwsym : ∀ u v, w u v = w v u) : W :=
  ∑ e ∈ M.edgeFinset, Sym2.lift ⟨w, hwsym⟩ e

/-- Twice the weight of a perfect matching equals `∑ v, w v (M.partner v)`. -/
theorem two_nsmul_weight [Fintype V] [DecidableEq V] {W : Type*} [AddCommMonoid W]
    (M : GraphPM G) (w : V → V → W) (hwsym : ∀ u v, w u v = w v u) :
    2 • M.weight w hwsym = ∑ v : V, w v (M.partner v) :=
  M.two_nsmul_sum_edgeFinset w hwsym

end GraphPM

private theorem eq_of_two_nsmul_eq {W : Type*} [AddCommMonoid W] [LinearOrder W]
    [IsOrderedCancelAddMonoid W] {a b : W} (h : 2 • a = 2 • b) : a = b := by
  rw [two_nsmul, two_nsmul] at h
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · exact absurd h (ne_of_lt (add_lt_add hlt hlt))
  · rfl
  · exact absurd h (ne_of_gt (add_lt_add hgt hgt))

/-- Minimum weight of a perfect matching of `G` under symmetric `ℕ`-valued weights `w`. -/
noncomputable def optPMNat {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (w : V → V → ℕ) (hwsym : ∀ u v, w u v = w v u) : ℕ := by
  classical
  exact if h : ∃ M : GraphPM G, True then
    Nat.find (⟨h.choose.weight w hwsym, h.choose, le_rfl⟩ :
      ∃ b : ℕ, ∃ M : GraphPM G, M.weight w hwsym ≤ b)
  else 0

/-- Every perfect matching has weight at least `optPMNat`. -/
theorem optPMNat_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {w : V → V → ℕ} {hwsym : ∀ u v, w u v = w v u} (M : GraphPM G) :
    optPMNat G w hwsym ≤ M.weight w hwsym := by
  classical
  have h : ∃ M : GraphPM G, True := ⟨M, trivial⟩
  rw [optPMNat, dite_eq_left h]
  exact Nat.find_min' _ ⟨M, le_rfl⟩

/-- When `G` admits a perfect matching, some perfect matching attains `optPMNat`. -/
theorem exists_pm_optPMNat {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {w : V → V → ℕ} {hwsym : ∀ u v, w u v = w v u}
    (hne : Nonempty (GraphPM G)) :
    ∃ M : GraphPM G, M.weight w hwsym = optPMNat G w hwsym := by
  classical
  obtain ⟨M₀⟩ := hne
  have h : ∃ M : GraphPM G, True := ⟨M₀, trivial⟩
  rw [optPMNat, dite_eq_left h]
  generalize_proofs hspec
  obtain ⟨M, hle⟩ := Nat.find_spec hspec
  exact ⟨M, le_antisymm hle (Nat.find_min' hspec ⟨M, le_rfl⟩)⟩

/-! ### Auxiliary Graph Construction (`main.tex:623-650`) -/

/-- The copy multiplicity `s = |X| - |C₃| - 2 k₂ - k₁` in the auxiliary graph (`main.tex:630`). -/
@[expose] def auxS (X : Type*) [Fintype X] (k₁ k₂ : ℕ) (C₃ : Finset X) : ℕ :=
  Fintype.card X - C₃.card - 2 * k₂ - k₁

/-- Explicit cardinality formula for `auxS`. -/
theorem auxS_eq (X : Type*) [Fintype X] (k₁ k₂ : ℕ) (C₃ : Finset X) :
    auxS X k₁ k₂ C₃ = Fintype.card X - C₃.card - 2 * k₂ - k₁ :=
  rfl

/-- Valid guess parameters `(k₁, k₂, C₃)` for the auxiliary graph construction:
`k₁ + 2 k₂ + |C₃| ≤ |X|`, and when `C₃ = ∅` we have `s = 0` (`k₁ + 2 k₂ = |X|`). -/
def ValidAuxGuess {X : Type*} [Fintype X] (k₁ k₂ : ℕ) (C₃ : Finset X) : Prop :=
  k₁ + 2 * k₂ + C₃.card ≤ Fintype.card X ∧ (C₃.card = 0 → auxS X k₁ k₂ C₃ = 0)

/-- Characterization of `ValidAuxGuess`. -/
theorem validAuxGuess_iff {X : Type*} [Fintype X] {k₁ k₂ : ℕ} {C₃ : Finset X} :
    ValidAuxGuess k₁ k₂ C₃ ↔
      k₁ + 2 * k₂ + C₃.card ≤ Fintype.card X ∧ (C₃.card = 0 → auxS X k₁ k₂ C₃ = 0) :=
  Iff.rfl

/-- Vertices of the auxiliary graph `G` (`main.tex:629-642`):
* `copy c h`: the `h`-th copy of Type-3 center `c ∈ C₃` (forming `W = ⋃_{c ∈ C₃} C_c`),
* `rem y`: unclustered point `y ∈ Y = X \ C₃`,
* `iso u`: auxiliary vertex `u ∈ U_iso` for Type-1 singleton clusters,
* `fill z`: filler vertex `z ∈ Z_fill` (`|Z_fill| = s * (k₃ - 1)`). -/
inductive AuxVertex (X : Type*) [Fintype X] (k₁ k₂ : ℕ) (C₃ : Finset X)
  | copy (c : C₃) (h : Fin (auxS X k₁ k₂ C₃))
  | rem (y : {x : X // x ∉ C₃})
  | iso (u : Fin k₁)
  | fill (z : Fin (auxS X k₁ k₂ C₃ * (C₃.card - 1)))
  deriving DecidableEq

/-- Equivalence unpacking `AuxVertex` into a finite sum of products for `Fintype`. -/
@[expose] def auxVertexEquiv (X : Type*) [Fintype X] (k₁ k₂ : ℕ) (C₃ : Finset X) :
    AuxVertex X k₁ k₂ C₃ ≃
      (C₃ × Fin (auxS X k₁ k₂ C₃)) ⊕ {x : X // x ∉ C₃} ⊕
        Fin k₁ ⊕ Fin (auxS X k₁ k₂ C₃ * (C₃.card - 1)) where
  toFun
    | .copy c h => Sum.inl (c, h)
    | .rem y => Sum.inr (Sum.inl y)
    | .iso u => Sum.inr (Sum.inr (Sum.inl u))
    | .fill z => Sum.inr (Sum.inr (Sum.inr z))
  invFun
    | Sum.inl (c, h) => .copy c h
    | Sum.inr (Sum.inl y) => .rem y
    | Sum.inr (Sum.inr (Sum.inl u)) => .iso u
    | Sum.inr (Sum.inr (Sum.inr z)) => .fill z
  left_inv v := by cases v <;> rfl
  right_inv v := by rcases v with ⟨c, h⟩ | y | u | z <;> rfl

instance instFintypeAuxVertex (X : Type*) [Fintype X] [DecidableEq X] (k₁ k₂ : ℕ)
    (C₃ : Finset X) : Fintype (AuxVertex X k₁ k₂ C₃) :=
  Fintype.ofEquiv _ (auxVertexEquiv X k₁ k₂ C₃).symm

/-- Adjacency relation of the auxiliary graph `G` (`main.tex:629-642`). -/
@[expose] def auxAdj {X : Type*} [Fintype X] {k₁ k₂ : ℕ} {C₃ : Finset X} :
    AuxVertex X k₁ k₂ C₃ → AuxVertex X k₁ k₂ C₃ → Prop
  | .rem y₁, .rem y₂ => y₁ ≠ y₂
  | .rem _, .copy _ _ => True
  | .copy _ _, .rem _ => True
  | .iso _, .rem _ => True
  | .rem _, .iso _ => True
  | .fill _, .copy _ _ => True
  | .copy _ _, .fill _ => True
  | _, _ => False

/-- The auxiliary simple graph `G` constructed for guess `(k₁, k₂, C₃)` (`main.tex:629-642`). -/
@[expose] def auxGraph (X : Type*) [Fintype X] (k₁ k₂ : ℕ) (C₃ : Finset X) :
    SimpleGraph (AuxVertex X k₁ k₂ C₃) where
  Adj := auxAdj
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> simp only [auxAdj] at h ⊢; exact h.symm⟩
  loopless := ⟨fun u h ↦ by cases u <;> simp only [auxAdj] at h; exact h rfl⟩

/-- Adjacency characterization of `auxGraph` in terms of vertex constructors. -/
theorem auxGraph_adj_iff {X : Type*} [Fintype X] {k₁ k₂ : ℕ} {C₃ : Finset X}
    (u v : AuxVertex X k₁ k₂ C₃) :
    (auxGraph X k₁ k₂ C₃).Adj u v ↔
      match u, v with
      | .rem y₁, .rem y₂ => y₁ ≠ y₂
      | .rem _, .copy _ _ | .copy _ _, .rem _ | .iso _, .rem _
      | .rem _, .iso _ | .fill _, .copy _ _ | .copy _ _, .fill _ => True
      | _, _ => False := by
  cases u <;> cases v <;> exact Iff.rfl

/-- Edge weight function `w` on the auxiliary graph `G` (`main.tex:643-650`). -/
@[expose] def auxWeight {X W : Type*} [Fintype X] [Zero W] {k₁ k₂ : ℕ} {C₃ : Finset X}
    (d : X → X → W) : AuxVertex X k₁ k₂ C₃ → AuxVertex X k₁ k₂ C₃ → W
  | .rem y₁, .rem y₂ => d y₁.1 y₂.1
  | .rem y, .copy c _ => d y.1 c.1
  | .copy c _, .rem y => d c.1 y.1
  | _, _ => 0

/-- Constructor-case formula for `auxWeight`. -/
theorem auxWeight_eq {X W : Type*} [Fintype X] [Zero W] {k₁ k₂ : ℕ} {C₃ : Finset X}
    (d : X → X → W) (u v : AuxVertex X k₁ k₂ C₃) :
    auxWeight d u v =
      match u, v with
      | .rem y₁, .rem y₂ => d y₁.1 y₂.1
      | .rem y, .copy c _ => d y.1 c.1
      | .copy c _, .rem y => d c.1 y.1
      | _, _ => 0 := by
  cases u <;> cases v <;> rfl

/-- `auxWeight d` is symmetric whenever `d` is symmetric. -/
theorem auxWeight_symm {X W : Type*} [Fintype X] [Zero W] {k₁ k₂ : ℕ} {C₃ : Finset X}
    {d : X → X → W} (hdsym : ∀ x y, d x y = d y x)
    (u v : AuxVertex X k₁ k₂ C₃) : auxWeight d u v = auxWeight d v u := by
  cases u <;> cases v <;> simp only [auxWeight]
  all_goals exact hdsym _ _

private theorem sum_auxVertex {X W : Type*} [Fintype X] [DecidableEq X] [AddCommMonoid W]
    {k₁ k₂ : ℕ} {C₃ : Finset X} (f : AuxVertex X k₁ k₂ C₃ → W) :
    ∑ v : AuxVertex X k₁ k₂ C₃, f v =
      (∑ ch : C₃ × Fin (auxS X k₁ k₂ C₃), f (.copy ch.1 ch.2)) +
        (∑ y : {x : X // x ∉ C₃}, f (.rem y)) +
        (∑ u : Fin k₁, f (.iso u)) +
        (∑ z : Fin (auxS X k₁ k₂ C₃ * (C₃.card - 1)), f (.fill z)) := by
  rw [← Equiv.sum_comp (auxVertexEquiv X k₁ k₂ C₃).symm]
  simp only [Fintype.sum_sum_type, auxVertexEquiv, Equiv.coe_fn_symm_mk, add_assoc]

private theorem card_rem_eq {X : Type*} [Fintype X] [DecidableEq X] (C₃ : Finset X) :
    Fintype.card {x : X // x ∉ C₃} = Fintype.card X - C₃.card := by
  rw [Fintype.card_subtype_compl, Fintype.card_coe]

private theorem card_copy_eq {X : Type*} [Fintype X] (k₁ k₂ : ℕ) (C₃ : Finset X) :
    Fintype.card (C₃ × Fin (auxS X k₁ k₂ C₃)) = C₃.card * auxS X k₁ k₂ C₃ := by
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]

/-! ### Lemma 1 (`main.tex:653-655`) -/

/-- **Lemma 1 (`main.tex:653-655`)**: For any valid guess `(k₁, k₂, C₃)`, the auxiliary graph `G`
has a perfect matching. -/
theorem auxGraph_exists_perfectMatching {X : Type*} [Fintype X]
    {k₁ k₂ : ℕ} {C₃ : Finset X} (hvalid : ValidAuxGuess k₁ k₂ C₃) :
    Nonempty (GraphPM (auxGraph X k₁ k₂ C₃)) := by
  classical
  obtain ⟨hle, hk3_zero⟩ := hvalid
  have hYcard : Fintype.card {x : X // x ∉ C₃} = k₁ + auxS X k₁ k₂ C₃ + 2 * k₂ := by
    rw [card_rem_eq]
    dsimp only [auxS]
    omega
  have hWcard : Fintype.card (C₃ × Fin (auxS X k₁ k₂ C₃)) =
      auxS X k₁ k₂ C₃ * (C₃.card - 1) + auxS X k₁ k₂ C₃ := by
    rw [card_copy_eq]
    by_cases hk3 : C₃.card = 0
    · have hs0 : auxS X k₁ k₂ C₃ = 0 := hk3_zero hk3
      rw [hk3, hs0]
    · have : C₃.card - 1 + 1 = C₃.card := by omega
      calc C₃.card * auxS X k₁ k₂ C₃ = auxS X k₁ k₂ C₃ * C₃.card := mul_comm _ _
        _ = auxS X k₁ k₂ C₃ * ((C₃.card - 1) + 1) := by rw [this]
        _ = auxS X k₁ k₂ C₃ * (C₃.card - 1) + auxS X k₁ k₂ C₃ := by ring
  let eY : {x : X // x ∉ C₃} ≃ Fin (k₁ + auxS X k₁ k₂ C₃ + 2 * k₂) :=
    Fintype.equivFinOfCardEq hYcard
  let eW : (C₃ × Fin (auxS X k₁ k₂ C₃)) ≃
      Fin (auxS X k₁ k₂ C₃ * (C₃.card - 1) + auxS X k₁ k₂ C₃) :=
    Fintype.equivFinOfCardEq hWcard
  let partner : AuxVertex X k₁ k₂ C₃ → AuxVertex X k₁ k₂ C₃
    | .iso u => .rem (eY.symm ⟨u.1, by have := u.isLt; omega⟩)
    | .fill z =>
      let w := eW.symm ⟨z.1, by have := z.isLt; omega⟩
      .copy w.1 w.2
    | .copy c h =>
      let idx := (eW (c, h)).1
      if hlt : idx < auxS X k₁ k₂ C₃ * (C₃.card - 1) then
        .fill ⟨idx, hlt⟩
      else
        .rem (eY.symm ⟨k₁ + (idx - auxS X k₁ k₂ C₃ * (C₃.card - 1)), by
          have := (eW (c, h)).isLt; omega⟩)
    | .rem y =>
      let idx := (eY y).1
      if h1 : idx < k₁ then
        .iso ⟨idx, h1⟩
      else if h2 : idx < k₁ + auxS X k₁ k₂ C₃ then
        let w := eW.symm ⟨auxS X k₁ k₂ C₃ * (C₃.card - 1) + (idx - k₁), by omega⟩
        .copy w.1 w.2
      else
        let r := idx - (k₁ + auxS X k₁ k₂ C₃)
        let r' := if r % 2 = 0 then r + 1 else r - 1
        .rem (eY.symm ⟨k₁ + auxS X k₁ k₂ C₃ + r', by
          have := (eY y).isLt; dsimp only [r, r']; split_ifs <;> omega⟩)
  refine ⟨⟨partner, ?_, ?_⟩⟩
  · intro v
    cases v with
    | iso u =>
      simp only [partner, Equiv.apply_symm_apply, u.isLt, ↓reduceDIte, Fin.eta]
    | fill z =>
      simp only [partner, Prod.mk.eta, Equiv.apply_symm_apply, z.isLt, ↓reduceDIte, Fin.eta]
    | copy c h =>
      simp only [partner]
      split_ifs with hlt
      · simp only [Fin.eta, Equiv.symm_apply_apply]
      · have hlt2 : ¬(k₁ + ((eW (c, h)).1 - auxS X k₁ k₂ C₃ * (C₃.card - 1)) < k₁) := by omega
        have hlt3 : k₁ + ((eW (c, h)).1 - auxS X k₁ k₂ C₃ * (C₃.card - 1)) <
            k₁ + auxS X k₁ k₂ C₃ := by
          have := (eW (c, h)).isLt; omega
        simp only [Equiv.apply_symm_apply, hlt2, ↓reduceDIte, hlt3]
        have hfin :
            (⟨auxS X k₁ k₂ C₃ * (C₃.card - 1) +
              (k₁ + ((eW (c, h)).1 - auxS X k₁ k₂ C₃ * (C₃.card - 1)) - k₁), by omega⟩ :
              Fin (auxS X k₁ k₂ C₃ * (C₃.card - 1) + auxS X k₁ k₂ C₃)) = eW (c, h) :=
          Fin.ext (by dsimp only; omega)
        rw [hfin, Equiv.symm_apply_apply]
    | rem y =>
      simp only [partner]
      split_ifs with h1 h2 hr
      · simp only [Fin.eta, Equiv.symm_apply_apply]
      · simp only [Prod.mk.eta, Equiv.apply_symm_apply]
        have hnlt : ¬(auxS X k₁ k₂ C₃ * (C₃.card - 1) + ((eY y).1 - k₁) <
            auxS X k₁ k₂ C₃ * (C₃.card - 1)) := by omega
        simp only [hnlt, ↓reduceDIte]
        have hfin : (⟨k₁ + (auxS X k₁ k₂ C₃ * (C₃.card - 1) + ((eY y).1 - k₁) -
            auxS X k₁ k₂ C₃ * (C₃.card - 1)), by
            have := (eY y).isLt; omega⟩ : Fin (k₁ + auxS X k₁ k₂ C₃ + 2 * k₂)) = eY y :=
          Fin.ext (by dsimp only; omega)
        rw [hfin, Equiv.symm_apply_apply]
      · simp only [Equiv.apply_symm_apply]
        have hn1 : ¬(k₁ + auxS X k₁ k₂ C₃ + ((eY y).1 - (k₁ + auxS X k₁ k₂ C₃) + 1) < k₁) := by
          omega
        have hn2 : ¬(k₁ + auxS X k₁ k₂ C₃ + ((eY y).1 - (k₁ + auxS X k₁ k₂ C₃) + 1) <
            k₁ + auxS X k₁ k₂ C₃) := by omega
        have hnodd : ¬((k₁ + auxS X k₁ k₂ C₃ + ((eY y).1 - (k₁ + auxS X k₁ k₂ C₃) + 1) -
            (k₁ + auxS X k₁ k₂ C₃)) % 2 = 0) := by omega
        simp only [hn1, ↓reduceDIte, hn2, hnodd, ↓reduceIte]
        have hfin :
            (⟨k₁ + auxS X k₁ k₂ C₃ +
              (k₁ + auxS X k₁ k₂ C₃ + ((eY y).1 - (k₁ + auxS X k₁ k₂ C₃) + 1) -
                (k₁ + auxS X k₁ k₂ C₃) - 1), by have := (eY y).isLt; omega⟩ :
              Fin (k₁ + auxS X k₁ k₂ C₃ + 2 * k₂)) = eY y :=
          Fin.ext (by dsimp only; omega)
        rw [hfin, Equiv.symm_apply_apply]
      · simp only [Equiv.apply_symm_apply]
        have hn1 : ¬(k₁ + auxS X k₁ k₂ C₃ + ((eY y).1 - (k₁ + auxS X k₁ k₂ C₃) - 1) < k₁) := by
          omega
        have hn2 : ¬(k₁ + auxS X k₁ k₂ C₃ + ((eY y).1 - (k₁ + auxS X k₁ k₂ C₃) - 1) <
            k₁ + auxS X k₁ k₂ C₃) := by omega
        have heven : (k₁ + auxS X k₁ k₂ C₃ + ((eY y).1 - (k₁ + auxS X k₁ k₂ C₃) - 1) -
            (k₁ + auxS X k₁ k₂ C₃)) % 2 = 0 := by omega
        simp only [hn1, ↓reduceDIte, hn2, heven, ↓reduceIte]
        have hfin :
            (⟨k₁ + auxS X k₁ k₂ C₃ +
              (k₁ + auxS X k₁ k₂ C₃ + ((eY y).1 - (k₁ + auxS X k₁ k₂ C₃) - 1) -
                (k₁ + auxS X k₁ k₂ C₃) + 1), by have := (eY y).isLt; omega⟩ :
              Fin (k₁ + auxS X k₁ k₂ C₃ + 2 * k₂)) = eY y :=
          Fin.ext (by dsimp only; omega)
        rw [hfin, Equiv.symm_apply_apply]
  · intro v
    cases v with
    | iso u => exact trivial
    | fill z => exact trivial
    | copy c h =>
      simp only [partner]
      split_ifs <;> exact trivial
    | rem y =>
      simp only [partner]
      split_ifs with h1 h2 hr
      · exact trivial
      · exact trivial
      · change y ≠ eY.symm _
        intro heq
        have hval := congrArg (fun z ↦ (eY z).1) heq
        simp only [Equiv.apply_symm_apply] at hval
        omega
      · change y ≠ eY.symm _
        intro heq
        have hval := congrArg (fun z ↦ (eY z).1) heq
        simp only [Equiv.apply_symm_apply] at hval
        omega

/-! ### Lemma 2: Forward Direction — Extracting a Clustering from Any Perfect Matching -/

/-- Forward direction of **Lemma 2 (`main.tex:707-750`)**: every perfect matching `M` of the
auxiliary graph `G` yields a valid `(k₁ + k₂ + |C₃|)`-clustering of `X` whose clustering cost
equals the matching weight of `M`. Requires only `d(x, x) = 0` and symmetry `d(x, y) = d(y, x)`. -/
theorem extractClustering_of_perfectMatching {X W : Type*} [Fintype X] [DecidableEq X]
    [AddCommMonoid W] [LinearOrder W] [IsOrderedCancelAddMonoid W]
    {k₁ k₂ : ℕ} {C₃ : Finset X} (hvalid : ValidAuxGuess k₁ k₂ C₃)
    (d : X → X → W) (hd0 : ∀ x, d x x = 0) (hdsym : ∀ x y, d x y = d y x)
    (M : GraphPM (auxGraph X k₁ k₂ C₃)) :
    ∃ cl : KClustering X (k₁ + k₂ + C₃.card),
      cl.cost d = M.weight (auxWeight d) (auxWeight_symm hdsym) := by
  classical
  let ord := Fintype.equivFin X
  let assign : X → X := fun x ↦
    if hx : x ∈ C₃ then x
    else
      match M.partner (.rem ⟨x, hx⟩) with
      | .iso _ => x
      | .copy c _ => c.1
      | .rem y' => if (ord x).1 < (ord y'.1).1 then x else y'.1
      | .fill _ => x
  let C₁ : Finset X := Finset.univ.filter fun x ↦
    ∃ hx : x ∉ C₃, ∃ u : Fin k₁, M.partner (.rem ⟨x, hx⟩) = .iso u
  let C₂ : Finset X := Finset.univ.filter fun x ↦
    ∃ hx : x ∉ C₃, ∃ y' : {z : X // z ∉ C₃},
      M.partner (.rem ⟨x, hx⟩) = .rem y' ∧ (ord x).1 < (ord y'.1).1
  let centers : Finset X := C₁ ∪ C₂ ∪ C₃
  have hrem_ne_fill : ∀ y z, M.partner (.rem y) ≠ .fill z := fun y z h ↦ by
    have hadj := M.adj_partner (.rem y)
    rw [h] at hadj
    exact hadj
  have hiso_rem : ∀ u, ∃ y, M.partner (.iso u) = .rem y := fun u ↦ by
    have hadj := M.adj_partner (.iso u)
    cases h : M.partner (.iso u) with
    | rem y => exact ⟨y, rfl⟩
    | copy _ _ => rw [h] at hadj; exact False.elim hadj
    | iso _ => rw [h] at hadj; exact False.elim hadj
    | fill _ => rw [h] at hadj; exact False.elim hadj
  have hfill_copy : ∀ z, ∃ c h, M.partner (.fill z) = .copy c h := fun z ↦ by
    have hadj := M.adj_partner (.fill z)
    cases h : M.partner (.fill z) with
    | copy c h' => exact ⟨c, h', rfl⟩
    | rem _ => rw [h] at hadj; exact False.elim hadj
    | iso _ => rw [h] at hadj; exact False.elim hadj
    | fill _ => rw [h] at hadj; exact False.elim hadj
  have hcopy_cases : ∀ c h, (∃ z, M.partner (.copy c h) = .fill z) ∨
      (∃ y, M.partner (.copy c h) = .rem y) := fun c h ↦ by
    have hadj := M.adj_partner (.copy c h)
    cases hm : M.partner (.copy c h) with
    | fill z => exact Or.inl ⟨z, rfl⟩
    | rem y => exact Or.inr ⟨y, rfl⟩
    | copy _ _ => rw [hm] at hadj; exact False.elim hadj
    | iso _ => rw [hm] at hadj; exact False.elim hadj
  have hC₁_card : C₁.card = k₁ := by
    let f : Fin k₁ → X := fun u ↦ (hiso_rem u).choose.1
    have hf_mem : ∀ u, f u ∈ C₁ := fun u ↦ by
      simp only [C₁, mem_filter, mem_univ, true_and]
      refine ⟨(hiso_rem u).choose.2, u, ?_⟩
      have h := (hiso_rem u).choose_spec
      have hinv := M.involutive (.iso u)
      rw [h] at hinv
      exact hinv
    have hf_inj : Function.Injective f := fun u₁ u₂ heq ↦ by
      have hsub : (hiso_rem u₁).choose = (hiso_rem u₂).choose := Subtype.ext heq
      have h1 := (hiso_rem u₁).choose_spec
      have h2 := (hiso_rem u₂).choose_spec
      rw [hsub] at h1
      exact AuxVertex.iso.inj (M.involutive.injective (h1.trans h2.symm))
    have himg : Finset.univ.image f = C₁ := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, C₁, mem_filter]
      constructor
      · rintro ⟨u, rfl⟩
        exact (Finset.mem_filter.mp (hf_mem u)).2
      · rintro ⟨hx, u, hu⟩
        refine ⟨u, ?_⟩
        have h1 := (hiso_rem u).choose_spec
        have h2 : M.partner (.iso u) = .rem ⟨x, hx⟩ := by rw [← hu, M.involutive]
        exact congrArg Subtype.val (AuxVertex.rem.inj (h1.symm.trans h2))
    rw [← himg, Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
  let YtoW : Finset {x : X // x ∉ C₃} :=
    Finset.univ.filter fun y ↦ ∃ c h, M.partner (.rem y) = .copy c h
  let YtoIso : Finset {x : X // x ∉ C₃} :=
    Finset.univ.filter fun y ↦ ∃ u, M.partner (.rem y) = .iso u
  let YtoY : Finset {x : X // x ∉ C₃} :=
    Finset.univ.filter fun y ↦ ∃ y', M.partner (.rem y) = .rem y'
  let WtoFill : Finset (C₃ × Fin (auxS X k₁ k₂ C₃)) :=
    Finset.univ.filter fun ch ↦ ∃ z, M.partner (.copy ch.1 ch.2) = .fill z
  let WtoY : Finset (C₃ × Fin (auxS X k₁ k₂ C₃)) :=
    Finset.univ.filter fun ch ↦ ∃ y, M.partner (.copy ch.1 ch.2) = .rem y
  have hYtoIso_card : YtoIso.card = k₁ := by
    have hbij : YtoIso.card = C₁.card := by
      refine Finset.card_bij (fun y _ ↦ y.1) ?_ ?_ ?_
      · intro y hy
        obtain ⟨u, hu⟩ := (Finset.mem_filter.mp hy).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2, u, hu⟩
      · intro y₁ _ y₂ _ h; exact Subtype.ext h
      · intro x hx
        obtain ⟨hx', u, hu⟩ := (Finset.mem_filter.mp hx).2
        exact ⟨⟨x, hx'⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, hu⟩, rfl⟩
    exact hbij.trans hC₁_card
  have hWdisj : Disjoint WtoFill WtoY := by
    rw [Finset.disjoint_left]
    intro ch h1 h2
    obtain ⟨z, hz⟩ := (Finset.mem_filter.mp h1).2
    obtain ⟨y, hy⟩ := (Finset.mem_filter.mp h2).2
    rw [hz] at hy
    cases hy
  have hWunion : WtoFill ∪ WtoY = Finset.univ := by
    ext ch
    simp only [Finset.mem_union, WtoFill, WtoY, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    exact hcopy_cases ch.1 ch.2
  have hYtoW_card : YtoW.card = auxS X k₁ k₂ C₃ := by
    have hWtoFill_card : WtoFill.card = auxS X k₁ k₂ C₃ * (C₃.card - 1) := by
      refine (Finset.card_bij (fun z _ ↦ ((hfill_copy z).choose, (hfill_copy z).choose_spec.choose))
        ?_ ?_ ?_).symm.trans (Fintype.card_fin _)
      · intro z _
        simp only [WtoFill, mem_filter, mem_univ, true_and]
        refine ⟨z, ?_⟩
        have h := (hfill_copy z).choose_spec.choose_spec
        have hinv := M.involutive (.fill z)
        rw [h] at hinv
        exact hinv
      · intro z₁ _ z₂ _ heq
        have h1 := (hfill_copy z₁).choose_spec.choose_spec
        have h2 := (hfill_copy z₂).choose_spec.choose_spec
        have hc : AuxVertex.copy (hfill_copy z₁).choose (hfill_copy z₁).choose_spec.choose =
            AuxVertex.copy (hfill_copy z₂).choose (hfill_copy z₂).choose_spec.choose :=
          congrArg (fun p : C₃ × Fin (auxS X k₁ k₂ C₃) ↦ AuxVertex.copy p.1 p.2) heq
        exact AuxVertex.fill.inj (M.involutive.injective (h1.trans (hc.trans h2.symm)))
      · intro ch hch
        obtain ⟨z, hz⟩ := (Finset.mem_filter.mp hch).2
        refine ⟨z, Finset.mem_univ _, ?_⟩
        have h1 := (hfill_copy z).choose_spec.choose_spec
        have h2 : M.partner (.fill z) = .copy ch.1 ch.2 := by rw [← hz, M.involutive]
        have h3 := h1.symm.trans h2
        injection h3 with hc hh
        exact Prod.ext hc hh
    have hWtoY_eq : YtoW.card = WtoY.card := by
      refine Finset.card_bij
        (fun y hy ↦ let h := (Finset.mem_filter.mp hy).2; (h.choose, h.choose_spec.choose))
        ?_ ?_ ?_
      · intro y hy
        simp only [WtoY, mem_filter, mem_univ, true_and]
        refine ⟨y, ?_⟩
        have h := (Finset.mem_filter.mp hy).2.choose_spec.choose_spec
        have hinv := M.involutive (.rem y)
        rw [h] at hinv
        exact hinv
      · intro y₁ hy₁ y₂ hy₂ heq
        have h1 := (Finset.mem_filter.mp hy₁).2.choose_spec.choose_spec
        have h2 := (Finset.mem_filter.mp hy₂).2.choose_spec.choose_spec
        have hc : AuxVertex.copy (Finset.mem_filter.mp hy₁).2.choose
            (Finset.mem_filter.mp hy₁).2.choose_spec.choose =
            AuxVertex.copy (Finset.mem_filter.mp hy₂).2.choose
            (Finset.mem_filter.mp hy₂).2.choose_spec.choose :=
          congrArg (fun p : C₃ × Fin (auxS X k₁ k₂ C₃) ↦ AuxVertex.copy p.1 p.2) heq
        exact AuxVertex.rem.inj (M.involutive.injective (h1.trans (hc.trans h2.symm)))
      · intro ch hch
        obtain ⟨y, hy⟩ := (Finset.mem_filter.mp hch).2
        have hy_mem : y ∈ YtoW := by
          simp only [YtoW, mem_filter, mem_univ, true_and]
          exact ⟨ch.1, ch.2, by rw [← hy, M.involutive]⟩
        refine ⟨y, hy_mem, ?_⟩
        have h1 := (Finset.mem_filter.mp hy_mem).2.choose_spec.choose_spec
        have h2 : M.partner (.rem y) = .copy ch.1 ch.2 := by rw [← hy, M.involutive]
        have h3 := h1.symm.trans h2
        injection h3 with hc hh
        exact Prod.ext hc hh
    have hWtot : WtoFill.card + WtoY.card = C₃.card * auxS X k₁ k₂ C₃ := by
      rw [← Finset.card_union_of_disjoint hWdisj, hWunion, Finset.card_univ, card_copy_eq]
    rw [hWtoY_eq]
    by_cases hk3 : C₃.card = 0
    · have hs0 : auxS X k₁ k₂ C₃ = 0 := hvalid.2 hk3
      rw [hk3, zero_mul] at hWtot
      omega
    · have hmul : C₃.card * auxS X k₁ k₂ C₃ =
          auxS X k₁ k₂ C₃ * (C₃.card - 1) + auxS X k₁ k₂ C₃ := by
        have : C₃.card - 1 + 1 = C₃.card := by omega
        calc C₃.card * auxS X k₁ k₂ C₃ = auxS X k₁ k₂ C₃ * C₃.card := mul_comm _ _
          _ = auxS X k₁ k₂ C₃ * ((C₃.card - 1) + 1) := by rw [this]
          _ = auxS X k₁ k₂ C₃ * (C₃.card - 1) + auxS X k₁ k₂ C₃ := by ring
      omega
  have hd1 : Disjoint YtoIso YtoW := by
    rw [Finset.disjoint_left]; intro y h1 h2
    obtain ⟨u, hu⟩ := (Finset.mem_filter.mp h1).2
    obtain ⟨c, h, hc⟩ := (Finset.mem_filter.mp h2).2
    rw [hu] at hc; cases hc
  have hd2 : Disjoint (YtoIso ∪ YtoW) YtoY := by
    rw [Finset.disjoint_left]; intro y h1 h2
    obtain ⟨y', hy'⟩ := (Finset.mem_filter.mp h2).2
    rcases Finset.mem_union.mp h1 with h1 | h1
    · obtain ⟨u, hu⟩ := (Finset.mem_filter.mp h1).2; rw [hu] at hy'; cases hy'
    · obtain ⟨c, h, hc⟩ := (Finset.mem_filter.mp h1).2; rw [hc] at hy'; cases hy'
  have hunY : YtoIso ∪ YtoW ∪ YtoY = Finset.univ := by
    ext y
    simp only [Finset.mem_union, YtoIso, YtoW, YtoY, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    cases hm : M.partner (.rem y) with
    | iso u => exact Or.inl (Or.inl ⟨u, rfl⟩)
    | copy c h => exact Or.inl (Or.inr ⟨c, h, rfl⟩)
    | rem y' => exact Or.inr ⟨y', rfl⟩
    | fill z => exact False.elim (hrem_ne_fill y z hm)
  have hYtoY_card : YtoY.card = 2 * k₂ := by
    have htot : YtoIso.card + YtoW.card + YtoY.card = Fintype.card X - C₃.card := by
      rw [← Finset.card_union_of_disjoint hd1, ← Finset.card_union_of_disjoint hd2, hunY,
        Finset.card_univ, card_rem_eq]
    have hle := hvalid.1
    dsimp only [auxS] at hYtoW_card
    omega
  let YtoY_lo : Finset {x : X // x ∉ C₃} :=
    YtoY.filter fun y ↦ ∃ y', M.partner (.rem y) = .rem y' ∧ (ord y.1).1 < (ord y'.1).1
  let YtoY_hi : Finset {x : X // x ∉ C₃} :=
    YtoY.filter fun y ↦ ∃ y', M.partner (.rem y) = .rem y' ∧ (ord y'.1).1 < (ord y.1).1
  have hYlo_disj : Disjoint YtoY_lo YtoY_hi := by
    rw [Finset.disjoint_left]; intro y h1 h2
    obtain ⟨y₁, hy₁, hlt₁⟩ := (Finset.mem_filter.mp h1).2
    obtain ⟨y₂, hy₂, hlt₂⟩ := (Finset.mem_filter.mp h2).2
    have heq := AuxVertex.rem.inj (hy₁.symm.trans hy₂)
    subst heq; omega
  have hYlo_un : YtoY_lo ∪ YtoY_hi = YtoY := by
    ext y
    simp only [Finset.mem_union, YtoY_lo, YtoY_hi, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hy
      obtain ⟨y', hy'⟩ := (Finset.mem_filter.mp hy).2
      have hne : y.1 ≠ y'.1 := fun h ↦ M.partner_ne (.rem y) (by rw [hy', Subtype.ext h])
      have hne' : (ord y.1).1 ≠ (ord y'.1).1 := fun h ↦ hne (ord.injective (Fin.ext h))
      rcases lt_or_gt_of_ne hne' with hlt | hgt
      · exact Or.inl ⟨hy, y', hy', hlt⟩
      · exact Or.inr ⟨hy, y', hy', hgt⟩
  have hYlo_hi : YtoY_lo.card = YtoY_hi.card := by
    refine Finset.card_bij
      (fun y hy ↦ (Finset.mem_filter.mp hy).2.choose) ?_ ?_ ?_
    · intro y hy
      obtain ⟨hy', hlt⟩ := (Finset.mem_filter.mp hy).2.choose_spec
      have hinv : M.partner (.rem (Finset.mem_filter.mp hy).2.choose) = .rem y := by
        rw [← hy', M.involutive]
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, hinv⟩, y, hinv, hlt⟩
    · intro y₁ hy₁ y₂ hy₂ heq
      have h1 := (Finset.mem_filter.mp hy₁).2.choose_spec.1
      have h2 := (Finset.mem_filter.mp hy₂).2.choose_spec.1
      rw [heq] at h1
      exact AuxVertex.rem.inj (M.involutive.injective (h1.trans h2.symm))
    · intro y hy
      obtain ⟨y', hy', hlt⟩ := (Finset.mem_filter.mp hy).2
      have hinv : M.partner (.rem y') = .rem y := by rw [← hy', M.involutive]
      have hy'_lo : y' ∈ YtoY_lo := Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, hinv⟩, y, hinv, hlt⟩
      refine ⟨y', hy'_lo, ?_⟩
      have h1 := (Finset.mem_filter.mp hy'_lo).2.choose_spec.1
      exact AuxVertex.rem.inj (h1.symm.trans hinv)
  have hC₂_card : C₂.card = k₂ := by
    have hbij : C₂.card = YtoY_lo.card := by
      refine (Finset.card_bij (fun y _ ↦ y.1) ?_ ?_ ?_).symm
      · intro y hy
        obtain ⟨y', hy', hlt⟩ := (Finset.mem_filter.mp hy).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2, y', hy', hlt⟩
      · intro y₁ _ y₂ _ h; exact Subtype.ext h
      · intro x hx
        obtain ⟨hx', y', hy', hlt⟩ := (Finset.mem_filter.mp hx).2
        exact ⟨⟨x, hx'⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, y', hy'⟩, y', hy', hlt⟩, rfl⟩
    have hsum : YtoY_lo.card + YtoY_hi.card = 2 * k₂ := by
      rw [← Finset.card_union_of_disjoint hYlo_disj, hYlo_un, hYtoY_card]
    omega
  have hC₁C₂ : Disjoint C₁ C₂ := by
    rw [Finset.disjoint_left]; intro x h1 h2
    obtain ⟨hx1, u, hu⟩ := (Finset.mem_filter.mp h1).2
    obtain ⟨hx2, y', hy', _⟩ := (Finset.mem_filter.mp h2).2
    rw [hu] at hy'; cases hy'
  have hC₁₂C₃ : Disjoint (C₁ ∪ C₂) C₃ := by
    rw [Finset.disjoint_left]; intro x h1 h3
    rcases Finset.mem_union.mp h1 with h1 | h1
    · exact (Finset.mem_filter.mp h1).2.1 h3
    · exact (Finset.mem_filter.mp h1).2.1 h3
  have hcenters_card : centers.card = k₁ + k₂ + C₃.card := by
    dsimp only [centers]
    rw [Finset.card_union_of_disjoint hC₁₂C₃, Finset.card_union_of_disjoint hC₁C₂,
      hC₁_card, hC₂_card]
  have hassign_mem : ∀ x, assign x ∈ centers := by
    intro x
    dsimp only [assign, centers]
    split_ifs with hx
    · exact Finset.mem_union_right _ hx
    · cases hm : M.partner (.rem ⟨x, hx⟩) with
      | iso u =>
        exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, u, hm⟩))
      | copy c _ =>
        exact Finset.mem_union_right _ c.2
      | rem y' =>
        dsimp only
        split_ifs with hlt
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, y', hm, hlt⟩))
        · have hne : x ≠ y'.1 :=
            fun h ↦ M.partner_ne (.rem ⟨x, hx⟩) (by rw [hm]; congr 1; exact Subtype.ext h.symm)
          have hgt : (ord y'.1).1 < (ord x).1 := by
            have hne' : (ord x).1 ≠ (ord y'.1).1 := fun h ↦ hne (ord.injective (Fin.ext h))
            omega
          have hinv : M.partner (.rem y') = .rem ⟨x, hx⟩ := by rw [← hm, M.involutive]
          exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, y'.2, ⟨x, hx⟩, hinv, hgt⟩))
      | fill z => exact False.elim (hrem_ne_fill ⟨x, hx⟩ z hm)
  have hassign_center : ∀ c ∈ centers, assign c = c := by
    intro c hc
    dsimp only [centers] at hc
    rcases Finset.mem_union.mp hc with h12 | h3
    · rcases Finset.mem_union.mp h12 with h1 | h2
      · obtain ⟨hc3, u, hu⟩ := (Finset.mem_filter.mp h1).2
        simp only [assign, hc3, ↓reduceDIte, hu]
      · obtain ⟨hc3, y', hy', hlt⟩ := (Finset.mem_filter.mp h2).2
        simp only [assign, hc3, ↓reduceDIte, hy', hlt, ↓reduceIte]
    · simp only [assign, h3, ↓reduceDIte]
  let cl : KClustering X (k₁ + k₂ + C₃.card) :=
    ⟨centers, hcenters_card, assign, hassign_mem, hassign_center⟩
  refine ⟨cl, eq_of_two_nsmul_eq ?_⟩
  rw [M.two_nsmul_weight (auxWeight d) (auxWeight_symm hdsym), sum_auxVertex]
  have hiso0 : ∑ u : Fin k₁, auxWeight d (.iso u) (M.partner (.iso u)) = 0 :=
    Finset.sum_eq_zero fun u _ ↦ by cases M.partner (.iso u) <;> rfl
  have hfill0 : ∑ z : Fin (auxS X k₁ k₂ C₃ * (C₃.card - 1)),
      auxWeight d (.fill z) (M.partner (.fill z)) = 0 :=
    Finset.sum_eq_zero fun z _ ↦ by cases M.partner (.fill z) <;> rfl
  rw [hiso0, hfill0, add_zero, add_zero]
  -- Evaluate the `W` (`copy`) sum: equals `∑ y ∈ YtoW, d (assign y.1) y.1`.
  have hsumW :
      ∑ ch : C₃ × Fin (auxS X k₁ k₂ C₃),
          auxWeight d (.copy ch.1 ch.2) (M.partner (.copy ch.1 ch.2)) =
        ∑ y ∈ YtoW, d (assign y.1) y.1 := by
    rw [← hWunion, Finset.sum_union hWdisj]
    have hWF0 : ∑ ch ∈ WtoFill, auxWeight d (.copy ch.1 ch.2) (M.partner (.copy ch.1 ch.2)) = 0 :=
      Finset.sum_eq_zero fun ch hch ↦ by
        obtain ⟨z, hz⟩ := (Finset.mem_filter.mp hch).2
        rw [hz]; rfl
    rw [hWF0, zero_add]
    refine Finset.sum_bij
      (fun ch hch ↦ (Finset.mem_filter.mp hch).2.choose) ?_ ?_ ?_ ?_
    · intro ch hch
      have hy := (Finset.mem_filter.mp hch).2.choose_spec
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ch.1, ch.2, by rw [← hy, M.involutive]⟩
    · intro ch₁ h₁ ch₂ h₂ heq
      have h1 := (Finset.mem_filter.mp h₁).2.choose_spec
      have h2 := (Finset.mem_filter.mp h₂).2.choose_spec
      rw [heq] at h1
      have h3 := M.involutive.injective (h1.trans h2.symm)
      injection h3 with hc hh
      exact Prod.ext hc hh
    · intro y hy
      obtain ⟨c, h, hch⟩ := (Finset.mem_filter.mp hy).2
      have hinv : M.partner (.copy c h) = .rem y := by rw [← hch, M.involutive]
      have hmem : (c, h) ∈ WtoY := Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, hinv⟩
      refine ⟨(c, h), hmem, ?_⟩
      exact AuxVertex.rem.inj ((Finset.mem_filter.mp hmem).2.choose_spec.symm.trans hinv)
    · intro ch hch
      have hy := (Finset.mem_filter.mp hch).2.choose_spec
      set y := (Finset.mem_filter.mp hch).2.choose
      have hinv : M.partner (.rem y) = .copy ch.1 ch.2 := by rw [← hy, M.involutive]
      rw [hy]
      simp only [auxWeight, assign, y.2, ↓reduceDIte, hinv]
  -- Evaluate the `Y` (`rem`) sum by splitting into `YtoIso`, `YtoW`, `YtoY_lo`, `YtoY_hi`.
  have hsumY :
      ∑ y : {x : X // x ∉ C₃}, auxWeight d (.rem y) (M.partner (.rem y)) =
        (∑ y ∈ YtoW, d (assign y.1) y.1) + 2 • ∑ y ∈ YtoY_hi, d (assign y.1) y.1 := by
    rw [← hunY, Finset.sum_union hd2, Finset.sum_union hd1, ← hYlo_un, Finset.sum_union hYlo_disj]
    have hYiso0 : ∑ y ∈ YtoIso, auxWeight d (.rem y) (M.partner (.rem y)) = 0 :=
      Finset.sum_eq_zero fun y hy ↦ by
        obtain ⟨u, hu⟩ := (Finset.mem_filter.mp hy).2
        rw [hu]; rfl
    have hYW_eq : ∑ y ∈ YtoW, auxWeight d (.rem y) (M.partner (.rem y)) =
        ∑ y ∈ YtoW, d (assign y.1) y.1 := by
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      obtain ⟨c, h, hc⟩ := (Finset.mem_filter.mp hy).2
      simp only [hc, auxWeight, assign, y.2, ↓reduceDIte, hdsym]
    have hYhi_eq : ∑ y ∈ YtoY_hi, auxWeight d (.rem y) (M.partner (.rem y)) =
        ∑ y ∈ YtoY_hi, d (assign y.1) y.1 := by
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      obtain ⟨y', hy', hlt⟩ := (Finset.mem_filter.mp hy).2
      have hnotlt : ¬((ord y.1).1 < (ord y'.1).1) := by omega
      simp only [hy', auxWeight, assign, y.2, ↓reduceDIte, hnotlt, ↓reduceIte, hdsym]
    have hYlo_eq : ∑ y ∈ YtoY_lo, auxWeight d (.rem y) (M.partner (.rem y)) =
        ∑ y ∈ YtoY_hi, d (assign y.1) y.1 := by
      rw [← hYhi_eq]
      refine Finset.sum_bij (fun y hy ↦ (Finset.mem_filter.mp hy).2.choose) ?_ ?_ ?_ ?_
      · intro y hy
        obtain ⟨hy', hlt⟩ := (Finset.mem_filter.mp hy).2.choose_spec
        have hinv : M.partner (.rem (Finset.mem_filter.mp hy).2.choose) = .rem y := by
          rw [← hy', M.involutive]
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, hinv⟩, y, hinv, hlt⟩
      · intro y₁ hy₁ y₂ hy₂ heq
        have h1 := (Finset.mem_filter.mp hy₁).2.choose_spec.1
        have h2 := (Finset.mem_filter.mp hy₂).2.choose_spec.1
        rw [heq] at h1
        exact AuxVertex.rem.inj (M.involutive.injective (h1.trans h2.symm))
      · intro y hy
        obtain ⟨y', hy', hlt⟩ := (Finset.mem_filter.mp hy).2
        have hinv : M.partner (.rem y') = .rem y := by rw [← hy', M.involutive]
        have hy'_lo : y' ∈ YtoY_lo := Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, hinv⟩, y, hinv, hlt⟩
        refine ⟨y', hy'_lo, ?_⟩
        exact AuxVertex.rem.inj ((Finset.mem_filter.mp hy'_lo).2.choose_spec.1.symm.trans hinv)
      · intro y hy
        have hy' := (Finset.mem_filter.mp hy).2.choose_spec.1
        set y' := (Finset.mem_filter.mp hy).2.choose
        have hinv : M.partner (.rem y') = .rem y := by rw [← hy', M.involutive]
        rw [hy', hinv]
        exact hdsym y.1 y'.1
    rw [hYiso0, zero_add, hYW_eq, hYlo_eq, hYhi_eq, two_nsmul]
  -- Evaluate `cl.cost d` by splitting `X = C₃ ∪ (X \ C₃)` and splitting `Y = YtoIso ∪ YtoW ∪ YtoY`.
  have hcost_eq : cl.cost d =
      (∑ y ∈ YtoW, d (assign y.1) y.1) + ∑ y ∈ YtoY_hi, d (assign y.1) y.1 := by
    have hsplit : cl.cost d = ∑ y : {x : X // x ∉ C₃}, d (assign y.1) y.1 := by
      rw [KClustering.cost_eq_sum]
      change ∑ x : X, d (assign x) x = _
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ C₃)]
      have hC30 : ∑ x ∈ Finset.univ.filter (· ∈ C₃), d (assign x) x = 0 :=
        Finset.sum_eq_zero fun x hx ↦ by
          have hx3 : x ∈ C₃ := (Finset.mem_filter.mp hx).2
          simp only [assign, hx3, ↓reduceDIte, hd0]
      rw [hC30, zero_add]
      refine Finset.sum_bij (fun x hx ↦ ⟨x, (Finset.mem_filter.mp hx).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro x₁ _ x₂ _ h; exact congrArg Subtype.val h
      · intro y _; exact ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩, rfl⟩
      · intro _ _; rfl
    rw [hsplit, ← hunY, Finset.sum_union hd2, Finset.sum_union hd1, ← hYlo_un,
      Finset.sum_union hYlo_disj]
    have hYiso_cost : ∑ y ∈ YtoIso, d (assign y.1) y.1 = 0 :=
      Finset.sum_eq_zero fun y hy ↦ by
        obtain ⟨u, hu⟩ := (Finset.mem_filter.mp hy).2
        simp only [assign, y.2, ↓reduceDIte, hu, hd0]
    have hYlo_cost : ∑ y ∈ YtoY_lo, d (assign y.1) y.1 = 0 :=
      Finset.sum_eq_zero fun y hy ↦ by
        obtain ⟨y', hy', hlt⟩ := (Finset.mem_filter.mp hy).2
        simp only [assign, y.2, ↓reduceDIte, hy', hlt, ↓reduceIte, hd0]
    rw [hYiso_cost, zero_add, hYlo_cost, zero_add]
  rw [hsumW, hsumY, hcost_eq, two_nsmul, two_nsmul]
  abel

/-! ### Lemma 2: Reverse Direction — Constructing a Perfect Matching from a Clustering -/

/-- Type-1 centers (clusters of cardinality exactly `1`) of a clustering `cl` (`main.tex:611`). -/
@[expose] def type1Centers {X : Type*} [Fintype X] [DecidableEq X] {k : ℕ}
    (cl : KClustering X k) : Finset X :=
  cl.centers.filter fun c ↦ (cl.cluster c).card = 1

/-- Type-2 centers (clusters of cardinality exactly `2`) of a clustering `cl` (`main.tex:612`). -/
@[expose] def type2Centers {X : Type*} [Fintype X] [DecidableEq X] {k : ℕ}
    (cl : KClustering X k) : Finset X :=
  cl.centers.filter fun c ↦ (cl.cluster c).card = 2

/-- Type-3 centers (clusters of cardinality at least `3`) of a clustering `cl` (`main.tex:613`). -/
@[expose] def type3Centers {X : Type*} [Fintype X] [DecidableEq X] {k : ℕ}
    (cl : KClustering X k) : Finset X :=
  cl.centers.filter fun c ↦ 3 ≤ (cl.cluster c).card

/-- The Type-1, Type-2, and Type-3 center counts partition `k` (`main.tex:611-613`). -/
theorem card_type_centers_sum {X : Type*} [Fintype X] [DecidableEq X] {k : ℕ}
    (cl : KClustering X k) :
    (type1Centers cl).card + (type2Centers cl).card + (type3Centers cl).card = k := by
  have hd12 : Disjoint (type1Centers cl) (type2Centers cl) := by
    rw [Finset.disjoint_left]; intro c h1 h2
    have := (Finset.mem_filter.mp h1).2
    have := (Finset.mem_filter.mp h2).2
    omega
  have hd123 : Disjoint (type1Centers cl ∪ type2Centers cl) (type3Centers cl) := by
    rw [Finset.disjoint_left]; intro c h12 h3
    have := (Finset.mem_filter.mp h3).2
    rcases Finset.mem_union.mp h12 with h1 | h2
    · have := (Finset.mem_filter.mp h1).2; omega
    · have := (Finset.mem_filter.mp h2).2; omega
  have hun : type1Centers cl ∪ type2Centers cl ∪ type3Centers cl = cl.centers := by
    ext c
    simp only [Finset.mem_union, type1Centers, type2Centers, type3Centers, Finset.mem_filter]
    constructor
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    · intro hc
      have hpos : 1 ≤ (cl.cluster c).card := Finset.card_pos.mpr (cl.cluster_nonempty hc)
      by_cases h1 : (cl.cluster c).card = 1
      · exact Or.inl (Or.inl ⟨hc, h1⟩)
      · by_cases h2 : (cl.cluster c).card = 2
        · exact Or.inl (Or.inr ⟨hc, h2⟩)
        · exact Or.inr ⟨hc, by omega⟩
  rw [← Finset.card_union_of_disjoint hd12, ← Finset.card_union_of_disjoint hd123, hun,
    cl.card_centers]

/-- The number of Type-3 clusters is at most `|X| / 3` (`main.tex:614-617`). -/
theorem three_mul_card_type3Centers_le {X : Type*} [Fintype X] [DecidableEq X] {k : ℕ}
    (cl : KClustering X k) : 3 * (type3Centers cl).card ≤ Fintype.card X := by
  have hsub : type3Centers cl ⊆ cl.centers := Finset.filter_subset _ _
  have h1 : 3 * (type3Centers cl).card ≤ ∑ c ∈ type3Centers cl, (cl.cluster c).card := by
    calc 3 * (type3Centers cl).card
        = ∑ _c ∈ type3Centers cl, 3 := by simp [mul_comm]
      _ ≤ ∑ c ∈ type3Centers cl, (cl.cluster c).card :=
          Finset.sum_le_sum fun c hc ↦ (Finset.mem_filter.mp hc).2
  have h2 : ∑ c ∈ type3Centers cl, (cl.cluster c).card ≤ ∑ c ∈ cl.centers, (cl.cluster c).card :=
    Finset.sum_le_sum_of_subset hsub
  exact (h1.trans h2).trans_eq cl.sum_card_cluster

/-- The parameters `(k₁*, k₂*, C₃*)` of any clustering `cl` form a valid auxiliary guess, and
`auxS` equals the total number of non-center points in Type-3 clusters. -/
theorem validAuxGuess_of_clustering {X : Type*} [Fintype X] [DecidableEq X] {k : ℕ}
    (cl : KClustering X k) :
    ValidAuxGuess (type1Centers cl).card (type2Centers cl).card (type3Centers cl) ∧
      auxS X (type1Centers cl).card (type2Centers cl).card (type3Centers cl) =
        ∑ c ∈ type3Centers cl, ((cl.cluster c).card - 1) := by
  have hd12 : Disjoint (type1Centers cl) (type2Centers cl) := by
    rw [Finset.disjoint_left]; intro c h1 h2
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hd123 : Disjoint (type1Centers cl ∪ type2Centers cl) (type3Centers cl) := by
    rw [Finset.disjoint_left]; intro c h12 h3
    have := (Finset.mem_filter.mp h3).2
    rcases Finset.mem_union.mp h12 with h1 | h2
    · have := (Finset.mem_filter.mp h1).2; omega
    · have := (Finset.mem_filter.mp h2).2; omega
  have hun : type1Centers cl ∪ type2Centers cl ∪ type3Centers cl = cl.centers := by
    ext c
    simp only [Finset.mem_union, type1Centers, type2Centers, type3Centers, Finset.mem_filter]
    constructor
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    · intro hc
      have hpos : 1 ≤ (cl.cluster c).card := Finset.card_pos.mpr (cl.cluster_nonempty hc)
      by_cases h1 : (cl.cluster c).card = 1
      · exact Or.inl (Or.inl ⟨hc, h1⟩)
      · by_cases h2 : (cl.cluster c).card = 2
        · exact Or.inl (Or.inr ⟨hc, h2⟩)
        · exact Or.inr ⟨hc, by omega⟩
  have hsum :
      Fintype.card X =
        (type1Centers cl).card + 2 * (type2Centers cl).card +
          ∑ c ∈ type3Centers cl, (cl.cluster c).card := by
    rw [← cl.sum_card_cluster, ← hun, Finset.sum_union hd123, Finset.sum_union hd12]
    have hs1 : ∑ c ∈ type1Centers cl, (cl.cluster c).card = (type1Centers cl).card := by
      calc ∑ c ∈ type1Centers cl, (cl.cluster c).card
          = ∑ _c ∈ type1Centers cl, 1 := Finset.sum_congr rfl fun c hc ↦ (Finset.mem_filter.mp hc).2
        _ = (type1Centers cl).card := by simp
    have hs2 : ∑ c ∈ type2Centers cl, (cl.cluster c).card = 2 * (type2Centers cl).card := by
      calc ∑ c ∈ type2Centers cl, (cl.cluster c).card
          = ∑ _c ∈ type2Centers cl, 2 := Finset.sum_congr rfl fun c hc ↦ (Finset.mem_filter.mp hc).2
        _ = 2 * (type2Centers cl).card := by simp [mul_comm]
    rw [hs1, hs2]
  have hsum3 :
      ∑ c ∈ type3Centers cl, (cl.cluster c).card =
        (type3Centers cl).card + ∑ c ∈ type3Centers cl, ((cl.cluster c).card - 1) := by
    calc ∑ c ∈ type3Centers cl, (cl.cluster c).card
        = ∑ c ∈ type3Centers cl, (1 + ((cl.cluster c).card - 1)) := by
          refine Finset.sum_congr rfl fun c hc ↦ ?_
          have := (Finset.mem_filter.mp hc).2; omega
      _ = (type3Centers cl).card + ∑ c ∈ type3Centers cl, ((cl.cluster c).card - 1) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
  refine ⟨⟨by omega, fun h0 ↦ ?_⟩, ?_⟩
  · have hemp : type3Centers cl = ∅ := Finset.card_eq_zero.mp h0
    dsimp only [auxS]
    rw [hsum, hsum3, hemp, Finset.card_empty, Finset.sum_empty]
    omega
  · dsimp only [auxS]
    omega

/-- Reverse direction of **Lemma 2 (`main.tex:752-788`)**: any `k`-clustering `cl` induces a
perfect matching `M` in the auxiliary graph `G(k₁*, k₂*, C₃*)` with matching weight equal to
`cl.cost d`. Requires only `d(x, x) = 0` and symmetry `d(x, y) = d(y, x)`. -/
theorem exists_perfectMatching_of_clustering {X W : Type*} [Fintype X] [DecidableEq X]
    [AddCommMonoid W] [LinearOrder W] [IsOrderedCancelAddMonoid W]
    {k : ℕ} (cl : KClustering X k)
    (d : X → X → W) (hd0 : ∀ x, d x x = 0) (hdsym : ∀ x y, d x y = d y x) :
    ∃ M : GraphPM (auxGraph X (type1Centers cl).card (type2Centers cl).card (type3Centers cl)),
      M.weight (auxWeight d) (auxWeight_symm hdsym) = cl.cost d := by
  classical
  set k₁ := (type1Centers cl).card
  set k₂ := (type2Centers cl).card
  set C₃ := type3Centers cl
  set s := auxS X k₁ k₂ C₃
  obtain ⟨hvalid, hs_eq⟩ := validAuxGuess_of_clustering cl
  -- Partition `Y = {x : X // x ∉ C₃}` into:
  -- * `Y₁`: points in Type-1 clusters (precisely `type1Centers cl`),
  -- * `Y₂`: points in Type-2 clusters (each paired with the other point in its 2-element cluster),
  -- * `Y₃`: non-center points in Type-3 clusters (`cl.assign x ∈ C₃`, cardinality `s`).
  let isY1 (y : {x : X // x ∉ C₃}) : Prop := cl.assign y.1 ∈ type1Centers cl
  let isY2 (y : {x : X // x ∉ C₃}) : Prop := cl.assign y.1 ∈ type2Centers cl
  let isY3 (y : {x : X // x ∉ C₃}) : Prop := cl.assign y.1 ∈ C₃
  -- Helper: for any `c ∈ type1Centers cl`, `cl.cluster c = {c}`.
  have hcl1 : ∀ c ∈ type1Centers cl, cl.cluster c = {c} := fun c hc ↦ by
    have hcC : c ∈ cl.centers := (Finset.mem_filter.mp hc).1
    have hcard : (cl.cluster c).card = 1 := (Finset.mem_filter.mp hc).2
    exact Finset.eq_singleton_iff_unique_mem.mpr ⟨cl.mem_cluster_self hcC, fun x hx ↦ by
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard
      rw [ha, Finset.mem_singleton] at hx
      have hc' : c = a := Finset.mem_singleton.mp (ha ▸ cl.mem_cluster_self hcC)
      exact hx.trans hc'.symm⟩
  -- Helper: for any `c ∈ type2Centers cl`, there is a unique other point in `cl.cluster c`.
  have hcl2_exists : ∀ c ∈ type2Centers cl, ∃ y : X, y ≠ c ∧ cl.cluster c = {c, y} := by
    intro c hc
    have hcC : c ∈ cl.centers := (Finset.mem_filter.mp hc).1
    have hcard : (cl.cluster c).card = 2 := (Finset.mem_filter.mp hc).2
    have herase : ((cl.cluster c).erase c).card = 1 := by
      rw [Finset.card_erase_of_mem (cl.mem_cluster_self hcC), hcard]
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp herase
    have hy_mem : y ∈ (cl.cluster c).erase c := hy ▸ Finset.mem_singleton_self y
    have hyne : y ≠ c := (Finset.mem_erase.mp hy_mem).1
    refine ⟨y, hyne, ?_⟩
    rw [← Finset.insert_erase (cl.mem_cluster_self hcC), hy]
  -- For `y` with `isY2 y`, define its Type-2 partner in `Y`.
  have hy2_partner : ∀ y : {x : X // x ∉ C₃}, isY2 y →
      ∃ y' : {x : X // x ∉ C₃}, y' ≠ y ∧ cl.assign y'.1 = cl.assign y.1 ∧
        (y.1 = cl.assign y.1 ∨ y'.1 = cl.assign y.1) := by
    intro y hy2
    set c := cl.assign y.1
    obtain ⟨m, hmne, hcm⟩ := hcl2_exists c hy2
    have hy_in : y.1 ∈ cl.cluster c := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    rw [hcm, Finset.mem_insert, Finset.mem_singleton] at hy_in
    have hm_cl : m ∈ cl.cluster c := by rw [hcm]; simp
    have hm_assign : cl.assign m = c := (Finset.mem_filter.mp hm_cl).2
    have hc_notC3 : c ∉ C₃ := fun h3 ↦ by
      have h2 : (cl.cluster c).card = 2 := (Finset.mem_filter.mp hy2).2
      have h3' : 3 ≤ (cl.cluster c).card := (Finset.mem_filter.mp h3).2
      omega
    have hm_notC3 : m ∉ C₃ := fun h3 ↦ by
      have hmC : m ∈ cl.centers := (Finset.mem_filter.mp h3).1
      have := cl.assign_center m hmC
      exact hmne (this.symm.trans hm_assign)
    rcases hy_in with hyc | hym
    · exact ⟨⟨m, hm_notC3⟩, fun h ↦ hmne ((congrArg Subtype.val h).trans hyc), hm_assign,
        Or.inl hyc⟩
    · exact ⟨⟨c, hc_notC3⟩, fun h ↦ hmne (hym.symm.trans (congrArg Subtype.val h).symm),
        cl.assign_center c (Finset.mem_filter.mp hy2).1, Or.inr rfl⟩
  -- Define `mateY2` as a total function that is a fixed-point-free involution on `{y // isY2 y}`.
  let mateY2 (y : {x : X // x ∉ C₃}) : {x : X // x ∉ C₃} :=
    if hy2 : isY2 y then (hy2_partner y hy2).choose else y
  have hmateY2_spec : ∀ y, isY2 y →
      mateY2 y ≠ y ∧ cl.assign (mateY2 y).1 = cl.assign y.1 ∧
        (y.1 = cl.assign y.1 ∨ (mateY2 y).1 = cl.assign y.1) := fun y hy2 ↦ by
    simpa only [mateY2, hy2, ↓reduceDIte] using (hy2_partner y hy2).choose_spec
  have hmateY2_isY2 : ∀ y, isY2 y → isY2 (mateY2 y) := fun y hy2 ↦ by
    have hassign := (hmateY2_spec y hy2).2.1
    change cl.assign (mateY2 y).1 ∈ type2Centers cl
    rw [hassign]
    exact hy2
  have hmateY2_inv : ∀ y, isY2 y → mateY2 (mateY2 y) = y := by
    intro y hy2
    obtain ⟨hne, hassign, _⟩ := hmateY2_spec y hy2
    have hy2' : isY2 (mateY2 y) := hmateY2_isY2 y hy2
    obtain ⟨hne', hassign', _⟩ := hmateY2_spec (mateY2 y) hy2'
    set c := cl.assign y.1
    obtain ⟨m, hmne, hcm⟩ := hcl2_exists c hy2
    have h1 : y.1 ∈ ({c, m} : Finset X) := hcm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    have h2 : (mateY2 y).1 ∈ ({c, m} : Finset X) :=
      hcm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hassign⟩
    have h3 : (mateY2 (mateY2 y)).1 ∈ ({c, m} : Finset X) :=
      hcm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hassign'.trans hassign⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2 h3
    apply Subtype.ext
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
    · exact False.elim (hne (Subtype.ext (h2.trans h1.symm)))
    · exact False.elim (hne (Subtype.ext (h2.trans h1.symm)))
    · exact h3.trans h1.symm
    · exact False.elim (hne' (Subtype.ext (h3.trans h2.symm)))
    · exact False.elim (hne' (Subtype.ext (h3.trans h2.symm)))
    · exact h3.trans h1.symm
    · exact False.elim (hne (Subtype.ext (h2.trans h1.symm)))
    · exact False.elim (hne (Subtype.ext (h2.trans h1.symm)))
  -- Bijection `e1 : {y // isY1 y} ≃ Fin k₁`.
  have hY1_card : Fintype.card {y : {x : X // x ∉ C₃} // isY1 y} = k₁ := by
    rw [Fintype.card_subtype]
    refine Finset.card_bij (fun y _ ↦ y.1) ?_ ?_ ?_
    · intro y hy
      have hy1 : cl.assign y.1 ∈ type1Centers cl := (Finset.mem_filter.mp hy).2
      have heq : y.1 = cl.assign y.1 :=
        Finset.mem_singleton.mp (hcl1 _ hy1 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
      exact heq.symm ▸ hy1
    · intro y₁ _ y₂ _ h; exact Subtype.ext h
    · intro c hc
      have hc_notC3 : c ∉ C₃ := fun h3 ↦ by
        have := (Finset.mem_filter.mp hc).2; have := (Finset.mem_filter.mp h3).2; omega
      refine ⟨⟨c, hc_notC3⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      simpa only [isY1, cl.assign_center c (Finset.mem_filter.mp hc).1] using hc
  let e1 : {y : {x : X // x ∉ C₃} // isY1 y} ≃ Fin k₁ := Fintype.equivFinOfCardEq hY1_card
  -- Bijection `e3 : {y // isY3 y} ≃ Fin s`.
  have hY3_card : Fintype.card {y : {x : X // x ∉ C₃} // isY3 y} = s := by
    dsimp only [s]
    rw [Fintype.card_subtype, hs_eq]
    have hbij : (Finset.univ.filter fun y : {x : X // x ∉ C₃} ↦ isY3 y).card =
        (C₃.biUnion fun c ↦ (cl.cluster c).erase c).card := by
      refine Finset.card_bij (fun y _ ↦ y.1) ?_ ?_ ?_
      · intro y hy
        have hy3 : cl.assign y.1 ∈ C₃ := (Finset.mem_filter.mp hy).2
        refine Finset.mem_biUnion.mpr ⟨cl.assign y.1, hy3, Finset.mem_erase.mpr
          ⟨fun h ↦ y.2 (h ▸ hy3), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩⟩
      · intro y₁ _ y₂ _ h; exact Subtype.ext h
      · intro x hx
        obtain ⟨c, hc3, hxc⟩ := Finset.mem_biUnion.mp hx
        obtain ⟨hxnec, hxcl⟩ := Finset.mem_erase.mp hxc
        have hxassign : cl.assign x = c := (Finset.mem_filter.mp hxcl).2
        have hxnotC3 : x ∉ C₃ := fun hx3 ↦
          hxnec ((cl.assign_center x (Finset.mem_filter.mp hx3).1).symm.trans hxassign)
        exact ⟨⟨x, hxnotC3⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, show cl.assign x ∈ C₃ by rw [hxassign]; exact hc3⟩, rfl⟩
    rw [hbij, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun c hc ↦
        Finset.card_erase_of_mem (cl.mem_cluster_self (Finset.mem_filter.mp hc).1)
    · intro c₁ hc₁ c₂ hc₂ hne
      have hdisj := cl.pairwiseDisjoint_cluster (Finset.mem_filter.mp hc₁).1
        (Finset.mem_filter.mp hc₂).1 hne
      exact Disjoint.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _) hdisj
  let e3 : {y : {x : X // x ∉ C₃} // isY3 y} ≃ Fin s := Fintype.equivFinOfCardEq hY3_card
  -- The `copy` vertices matched to `Y₃` are `W₁ = { (⟨cl.assign y, hy3⟩, e3 ⟨y, hy3⟩) }`.
  let isW1 (ch : C₃ × Fin s) : Prop :=
    cl.assign (e3.symm ch.2).1.1 = ch.1.1
  have hW2_card : Fintype.card {ch : C₃ × Fin s // ¬ isW1 ch} = s * (C₃.card - 1) := by
    have hW1_card : (Finset.univ.filter isW1).card = s := by
      refine (Finset.card_bij (fun h _ ↦ (⟨cl.assign (e3.symm h).1.1, (e3.symm h).2⟩, h))
        ?_ ?_ ?_).symm.trans (Fintype.card_fin s)
      · intro h _
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      · intro h₁ _ h₂ _ heq
        exact congrArg Prod.snd heq
      · intro ch hch
        have hEq : cl.assign (e3.symm ch.2).1.1 = ch.1.1 := (Finset.mem_filter.mp hch).2
        exact ⟨ch.2, Finset.mem_univ _, Prod.ext (Subtype.ext hEq) rfl⟩
    have hWtot : Fintype.card (C₃ × Fin s) = s * (C₃.card - 1) + s := by
      rw [card_copy_eq]
      by_cases hk3 : C₃.card = 0
      · have hs0 : s = 0 := hvalid.2 hk3
        simp [hk3, hs0]
      · have : C₃.card - 1 + 1 = C₃.card := by omega
        calc C₃.card * s = s * C₃.card := mul_comm _ _
          _ = s * ((C₃.card - 1) + 1) := by rw [this]
          _ = s * (C₃.card - 1) + s := by ring
    have hcompl := Fintype.card_subtype_compl isW1
    have hW1_sub : Fintype.card {ch : C₃ × Fin s // isW1 ch} = s := by
      rw [Fintype.card_subtype]
      exact hW1_card
    omega
  let eFill : {ch : C₃ × Fin s // ¬ isW1 ch} ≃ Fin (s * (C₃.card - 1)) :=
    Fintype.equivFinOfCardEq hW2_card
  -- Every `y ∈ Y` belongs to exactly one of `isY1`, `isY2`, `isY3`.
  have hYcases : ∀ y : {x : X // x ∉ C₃}, isY1 y ∨ isY2 y ∨ isY3 y := fun y ↦ by
    have hmem : cl.assign y.1 ∈ cl.centers := cl.assign_mem y.1
    have hpos : 1 ≤ (cl.cluster (cl.assign y.1)).card :=
      Finset.card_pos.mpr (cl.cluster_nonempty hmem)
    by_cases h1 : (cl.cluster (cl.assign y.1)).card = 1
    · exact Or.inl (Finset.mem_filter.mpr ⟨hmem, h1⟩)
    · by_cases h2 : (cl.cluster (cl.assign y.1)).card = 2
      · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨hmem, h2⟩))
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨hmem, by omega⟩))
  -- Define the involution `partner`.
  let partner : AuxVertex X k₁ k₂ C₃ → AuxVertex X k₁ k₂ C₃
    | .iso u => .rem (e1.symm u).1
    | .fill z => .copy (eFill.symm z).1.1 (eFill.symm z).1.2
    | .copy c h =>
      if hw : isW1 (c, h) then .rem (e3.symm h).1
      else .fill (eFill ⟨(c, h), hw⟩)
    | .rem y =>
      if h1 : isY1 y then .iso (e1 ⟨y, h1⟩)
      else if h2 : isY2 y then .rem (mateY2 y)
      else
        have h3 : isY3 y := (hYcases y).resolve_left h1 |>.resolve_left h2
        .copy ⟨cl.assign y.1, h3⟩ (e3 ⟨y, h3⟩)
  have hdisj12 : ∀ y, isY1 y → ¬ isY2 y := fun y h1 h2 ↦ by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hdisj13 : ∀ y, isY1 y → ¬ isY3 y := fun y h1 h3 ↦ by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h3).2; omega
  have hdisj23 : ∀ y, isY2 y → ¬ isY3 y := fun y h2 h3 ↦ by
    have := (Finset.mem_filter.mp h2).2; have := (Finset.mem_filter.mp h3).2; omega
  have hinv : Function.Involutive partner := by
    intro v
    cases v with
    | iso u =>
      simp only [partner, (e1.symm u).2, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply]
    | fill z =>
      simp only [partner, (eFill.symm z).2, ↓reduceDIte, Prod.mk.eta, Subtype.coe_eta,
        Equiv.apply_symm_apply]
    | copy c h =>
      simp only [partner]
      split_ifs with hw
      · have h3 : isY3 (e3.symm h).1 := (e3.symm h).2
        have hn1 : ¬ isY1 (e3.symm h).1 := fun h1 ↦ hdisj13 _ h1 h3
        have hn2 : ¬ isY2 (e3.symm h).1 := fun h2 ↦ hdisj23 _ h2 h3
        simp only [hn1, ↓reduceDIte, hn2, Subtype.coe_eta, Equiv.apply_symm_apply]
        congr 1
        exact Subtype.ext (show cl.assign (e3.symm h).1.1 = c.1 from hw)
      · simp only [Equiv.symm_apply_apply]
    | rem y =>
      simp only [partner]
      split_ifs with h1 h2
      · simp only [Equiv.symm_apply_apply]
      · have hy2' : isY2 (mateY2 y) := hmateY2_isY2 y h2
        have hinv2 : mateY2 (mateY2 y) = y := hmateY2_inv y h2
        have hn1 : ¬ isY1 (mateY2 y) := fun h1' ↦ hdisj12 _ h1' hy2'
        simp only [hn1, ↓reduceDIte, hy2', hinv2]
      · have h3 : isY3 y := (hYcases y).resolve_left h1 |>.resolve_left h2
        have hw : isW1 (⟨cl.assign y.1, h3⟩, e3 ⟨y, h3⟩) := by
          simp only [isW1, Equiv.symm_apply_apply]
        simp only [hw, ↓reduceDIte, Equiv.symm_apply_apply]
  have hadj : ∀ v, (auxGraph X k₁ k₂ C₃).Adj v (partner v) := by
    intro v
    cases v with
    | iso u => exact trivial
    | fill z => exact trivial
    | copy c h =>
      simp only [partner]
      split_ifs <;> exact trivial
    | rem y =>
      simp only [partner]
      split_ifs with h1 h2
      · exact trivial
      · exact (hmateY2_spec y h2).1.symm
      · exact trivial
  let M : GraphPM (auxGraph X k₁ k₂ C₃) := ⟨partner, hinv, hadj⟩
  refine ⟨M, eq_of_two_nsmul_eq ?_⟩
  rw [M.two_nsmul_weight (auxWeight d) (auxWeight_symm hdsym), sum_auxVertex]
  have hiso0 : ∑ u : Fin k₁, auxWeight d (.iso u) (partner (.iso u)) = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ rfl
  have hfill0 : ∑ z : Fin (s * (C₃.card - 1)), auxWeight d (.fill z) (partner (.fill z)) = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ rfl
  rw [hiso0, hfill0, add_zero, add_zero]
  -- Evaluate `copy` sum: equals `∑ y ∈ Y₃, d (cl.assign y.1) y.1`.
  have hsumW :
      ∑ ch : C₃ × Fin s, auxWeight d (.copy ch.1 ch.2) (partner (.copy ch.1 ch.2)) =
        ∑ y ∈ Finset.univ.filter isY3, d (cl.assign y.1) y.1 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ isW1]
    have hnotW1 : ∑ ch ∈ Finset.univ.filter (fun ch ↦ ¬ isW1 ch),
        auxWeight d (.copy ch.1 ch.2) (partner (.copy ch.1 ch.2)) = 0 :=
      Finset.sum_eq_zero fun ch hch ↦ by
        have hn : ¬ isW1 ch := (Finset.mem_filter.mp hch).2
        simp only [partner, hn, ↓reduceDIte, auxWeight]
    rw [hnotW1, add_zero]
    refine Finset.sum_bij (fun ch _ ↦ (e3.symm ch.2).1) ?_ ?_ ?_ ?_
    · intro ch _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (e3.symm ch.2).2⟩
    · intro ch₁ h₁ ch₂ h₂ heq
      have h1 : cl.assign (e3.symm ch₁.2).1.1 = ch₁.1.1 := (Finset.mem_filter.mp h₁).2
      have h2 : cl.assign (e3.symm ch₂.2).1.1 = ch₂.1.1 := (Finset.mem_filter.mp h₂).2
      have hsub : e3.symm ch₁.2 = e3.symm ch₂.2 := Subtype.ext heq
      have hsnd : ch₁.2 = ch₂.2 := e3.symm.injective hsub
      exact Prod.ext (Subtype.ext (h1.symm.trans (by rw [heq]; exact h2))) hsnd
    · intro y hy
      have hy3 : isY3 y := (Finset.mem_filter.mp hy).2
      refine ⟨(⟨cl.assign y.1, hy3⟩, e3 ⟨y, hy3⟩),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [isW1]⟩, by simp⟩
    · intro ch hch
      have hw : isW1 ch := (Finset.mem_filter.mp hch).2
      simp only [partner, hw, ↓reduceDIte, auxWeight]
      rw [hw]
  -- Split `Y` sum into `Y₁`, `Y₂`, `Y₃`.
  have hY12 : Disjoint (Finset.univ.filter isY1) (Finset.univ.filter isY2) := by
    rw [Finset.disjoint_left]; intro y h1 h2
    exact hdisj12 y (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hY123 : Disjoint (Finset.univ.filter isY1 ∪ Finset.univ.filter isY2)
      (Finset.univ.filter isY3) := by
    rw [Finset.disjoint_left]; intro y h12 h3
    rcases Finset.mem_union.mp h12 with h1 | h2
    · exact hdisj13 y (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h3).2
    · exact hdisj23 y (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h3).2
  have hYun : Finset.univ.filter isY1 ∪ Finset.univ.filter isY2 ∪ Finset.univ.filter isY3 =
      Finset.univ := by
    ext y
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases hYcases y with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  have hsumY :
      ∑ y : {x : X // x ∉ C₃}, auxWeight d (.rem y) (partner (.rem y)) =
        (∑ y ∈ Finset.univ.filter isY2, auxWeight d (.rem y) (partner (.rem y))) +
          ∑ y ∈ Finset.univ.filter isY3, d (cl.assign y.1) y.1 := by
    conv_lhs => rw [← hYun]
    rw [Finset.sum_union hY123, Finset.sum_union hY12]
    have hY1_0 : ∑ y ∈ Finset.univ.filter isY1, auxWeight d (.rem y) (partner (.rem y)) = 0 :=
      Finset.sum_eq_zero fun y hy ↦ by
        have h1 : isY1 y := (Finset.mem_filter.mp hy).2
        simp only [partner, h1, ↓reduceDIte, auxWeight]
    have hY3_eq : ∑ y ∈ Finset.univ.filter isY3, auxWeight d (.rem y) (partner (.rem y)) =
        ∑ y ∈ Finset.univ.filter isY3, d (cl.assign y.1) y.1 := by
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      have h3 : isY3 y := (Finset.mem_filter.mp hy).2
      have hn1 : ¬ isY1 y := fun h1 ↦ hdisj13 y h1 h3
      have hn2 : ¬ isY2 y := fun h2 ↦ hdisj23 y h2 h3
      simp only [partner, hn1, ↓reduceDIte, hn2, auxWeight, hdsym]
    rw [hY1_0, zero_add, hY3_eq]
  -- Evaluate the Type-2 part of `Y`: equals `2 • ∑ y ∈ Y₂, d (cl.assign y.1) y.1`.
  have hsumY2 :
      ∑ y ∈ Finset.univ.filter isY2, auxWeight d (.rem y) (partner (.rem y)) =
        2 • ∑ y ∈ Finset.univ.filter isY2, d (cl.assign y.1) y.1 := by
    -- Split `Y₂` into centers (`y.1 = cl.assign y.1`) and non-centers (`y.1 ≠ cl.assign y.1`).
    let Y2c := (Finset.univ.filter isY2).filter fun y ↦ y.1 = cl.assign y.1
    let Y2n := (Finset.univ.filter isY2).filter fun y ↦ y.1 ≠ cl.assign y.1
    have hsplit2 : ∑ y ∈ Finset.univ.filter isY2, auxWeight d (.rem y) (partner (.rem y)) =
        (∑ y ∈ Y2c, auxWeight d (.rem y) (partner (.rem y))) +
          ∑ y ∈ Y2n, auxWeight d (.rem y) (partner (.rem y)) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have hsplit2' : ∑ y ∈ Finset.univ.filter isY2, d (cl.assign y.1) y.1 =
        (∑ y ∈ Y2c, d (cl.assign y.1) y.1) + ∑ y ∈ Y2n, d (cl.assign y.1) y.1 :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have hY2c_cost : ∑ y ∈ Y2c, d (cl.assign y.1) y.1 = 0 :=
      Finset.sum_eq_zero fun y hy ↦ by
        rw [← (Finset.mem_filter.mp hy).2, hd0]
    have hY2n_eq : ∑ y ∈ Y2n, auxWeight d (.rem y) (partner (.rem y)) =
        ∑ y ∈ Y2n, d (cl.assign y.1) y.1 := by
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      have hy2 : isY2 y := (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2
      have hne : y.1 ≠ cl.assign y.1 := (Finset.mem_filter.mp hy).2
      have hn1 : ¬ isY1 y := fun h1 ↦ hdisj12 y h1 hy2
      have hm_eq : (mateY2 y).1 = cl.assign y.1 :=
        ((hmateY2_spec y hy2).2.2).resolve_left hne
      simp only [partner, hn1, ↓reduceDIte, hy2, auxWeight, hm_eq, hdsym]
    have hY2c_eq : ∑ y ∈ Y2c, auxWeight d (.rem y) (partner (.rem y)) =
        ∑ y ∈ Y2n, d (cl.assign y.1) y.1 := by
      rw [← hY2n_eq]
      refine Finset.sum_bij (fun y _ ↦ mateY2 y) ?_ ?_ ?_ ?_
      · intro y hy
        have hy2 : isY2 y := (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2
        have hyeq : y.1 = cl.assign y.1 := (Finset.mem_filter.mp hy).2
        obtain ⟨hne, hassign, _⟩ := hmateY2_spec y hy2
        have hy2' : isY2 (mateY2 y) := hmateY2_isY2 y hy2
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy2'⟩, ?_⟩
        intro hbad
        exact hne (Subtype.ext (hbad.trans (hassign.trans hyeq.symm)))
      · intro y₁ h₁ y₂ h₂ heq
        have hy2₁ : isY2 y₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).2
        have hy2₂ : isY2 y₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1).2
        rw [← hmateY2_inv y₁ hy2₁, ← hmateY2_inv y₂ hy2₂, heq]
      · intro y hy
        have hy2 : isY2 y := (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2
        have hne : y.1 ≠ cl.assign y.1 := (Finset.mem_filter.mp hy).2
        have hy2' : isY2 (mateY2 y) := hmateY2_isY2 y hy2
        have hm_eq : (mateY2 y).1 = cl.assign y.1 :=
          ((hmateY2_spec y hy2).2.2).resolve_left hne
        have hassign' : cl.assign (mateY2 y).1 = cl.assign y.1 := (hmateY2_spec y hy2).2.1
        have hmem : mateY2 y ∈ Y2c := Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy2'⟩, hm_eq.trans hassign'.symm⟩
        exact ⟨mateY2 y, hmem, hmateY2_inv y hy2⟩
      · intro y hy
        have hy2 : isY2 y := (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2
        have hn1 : ¬ isY1 y := fun h1 ↦ hdisj12 y h1 hy2
        have hy2' : isY2 (mateY2 y) := hmateY2_isY2 y hy2
        have hn1' : ¬ isY1 (mateY2 y) := fun h1 ↦ hdisj12 _ h1 hy2'
        simp only [partner, hn1, hn1', ↓reduceDIte, hy2, hy2', hmateY2_inv y hy2,
          auxWeight, hdsym]
    rw [hsplit2, hsplit2', hY2c_cost, zero_add, hY2c_eq, hY2n_eq, two_nsmul]
  -- Evaluate `cl.cost d` over `X = C₃ ∪ (Y₁ ∪ Y₂ ∪ Y₃)`.
  have hcost : cl.cost d =
      (∑ y ∈ Finset.univ.filter isY2, d (cl.assign y.1) y.1) +
        ∑ y ∈ Finset.univ.filter isY3, d (cl.assign y.1) y.1 := by
    have hsplit : cl.cost d = ∑ y : {x : X // x ∉ C₃}, d (cl.assign y.1) y.1 := by
      rw [KClustering.cost_eq_sum]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ C₃)]
      have hC30 : ∑ x ∈ Finset.univ.filter (· ∈ C₃), d (cl.assign x) x = 0 :=
        Finset.sum_eq_zero fun x hx ↦ by
          have hx3 : x ∈ C₃ := (Finset.mem_filter.mp hx).2
          rw [cl.assign_center x (Finset.mem_filter.mp hx3).1, hd0]
      rw [hC30, zero_add]
      refine Finset.sum_bij (fun x hx ↦ ⟨x, (Finset.mem_filter.mp hx).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro x₁ _ x₂ _ h; exact congrArg Subtype.val h
      · intro y _; exact ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩, rfl⟩
      · intro _ _; rfl
    rw [hsplit]
    conv_lhs => rw [← hYun]
    rw [Finset.sum_union hY123, Finset.sum_union hY12]
    have hY1_cost : ∑ y ∈ Finset.univ.filter isY1, d (cl.assign y.1) y.1 = 0 :=
      Finset.sum_eq_zero fun y hy ↦ by
        have h1 : isY1 y := (Finset.mem_filter.mp hy).2
        have heq : y.1 = cl.assign y.1 :=
          Finset.mem_singleton.mp (hcl1 _ h1 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
        rw [← heq, hd0]
    rw [hY1_cost, zero_add]
  rw [hsumW, hsumY, hsumY2, hcost, two_nsmul, two_nsmul]
  abel

/-! ### Lemma 2 Optimality Equality & Remark (`main.tex:701-704, 796-798`) -/

/-- **Lemma 2 (`main.tex:701-704`)**: On the parameters `(k₁*, k₂*, C₃*)` of an optimal
`k`-clustering `cl*`, the minimum weight of a perfect matching in the auxiliary graph `G` equals
the optimal `k`-median clustering cost `OPT_kmed(X)`. -/
theorem auxGraph_optMatching_eq_optKMedian {X : Type*} [Fintype X] [DecidableEq X]
    (d : X → X → ℕ) (hd0 : ∀ x, d x x = 0) (hdsym : ∀ x y, d x y = d y x)
    {k : ℕ} (cl_opt : KClustering X k) (hopt : cl_opt.cost d = optKMedianNat d k) :
    optPMNat (auxGraph X (type1Centers cl_opt).card (type2Centers cl_opt).card
        (type3Centers cl_opt))
      (auxWeight d) (auxWeight_symm hdsym) = optKMedianNat d k := by
  have hvalid := (validAuxGuess_of_clustering cl_opt).1
  have hsumk := card_type_centers_sum cl_opt
  refine le_antisymm ?_ ?_
  · obtain ⟨M, hM⟩ := exists_perfectMatching_of_clustering cl_opt d hd0 hdsym
    exact (optPMNat_le M).trans (hM.trans hopt).le
  · obtain ⟨M, hM⟩ := exists_pm_optPMNat (w := auxWeight d) (hwsym := auxWeight_symm hdsym)
      (auxGraph_exists_perfectMatching hvalid)
    obtain ⟨cl, hcl⟩ := extractClustering_of_perfectMatching hvalid d hd0 hdsym M
    let cl' : KClustering X k :=
      ⟨cl.centers, cl.card_centers.trans hsumk, cl.assign, cl.assign_mem, cl.assign_center⟩
    rw [← hM, ← hcl]
    exact optKMedianNat_le d cl'

/-- **Remark (`main.tex:796-798`)**: The exact same auxiliary-graph equality holds for the
`z`-th power clustering objective `d(x, y)^z` (in particular `k`-means at `z = 2`) without
requiring the triangle inequality. -/
theorem auxGraph_optMatching_eq_optPow {X : Type*} [Fintype X] [DecidableEq X]
    (d : X → X → ℕ) (hd0 : ∀ x, d x x = 0) (hdsym : ∀ x y, d x y = d y x)
    {z : ℕ} (hz : 1 ≤ z) {k : ℕ}
    (cl_opt : KClustering X k) (hopt : cl_opt.cost (fun x y ↦ d x y ^ z) =
      optKMedianNat (fun x y ↦ d x y ^ z) k) :
    optPMNat (auxGraph X (type1Centers cl_opt).card (type2Centers cl_opt).card
        (type3Centers cl_opt))
      (auxWeight (fun x y ↦ d x y ^ z))
      (auxWeight_symm (fun x y ↦ by rw [hdsym])) =
      optKMedianNat (fun x y ↦ d x y ^ z) k :=
  auxGraph_optMatching_eq_optKMedian (fun x y ↦ d x y ^ z)
    (fun x ↦ by rw [hd0, zero_pow (by omega)]) (fun x y ↦ by rw [hdsym]) cl_opt hopt

end Papers.arxiv_2208_06847

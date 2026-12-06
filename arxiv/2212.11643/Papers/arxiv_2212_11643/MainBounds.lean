module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmet Batal, "Bounding the multiplicities
   of eigenvalues of graph matrices in terms of circuit rank using a new approach",
   arXiv:2212.11643v1, https://arxiv.org/abs/2212.11643. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_11643.Defs

import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linter.Lint

/-!
# Graph Extensions, Parameter Identities, and Main Multiplicity Bounds (Part 2)

This module formalizes the second half of Section 1 and the main eigenvalue multiplicity bounds of
Ahmet Batal, *Bounding the multiplicities of eigenvalues of graph matrices in terms of circuit
rank using a new approach* (`arXiv:2212.11643v1`), under standard Lean axioms.

Starting from the principal-submatrix $2$-nullity inequality over $\mathbb{F}_2$, we construct the
even and odd graph extensions $G_{\mathrm{even}}$ and $G_{\mathrm{odd}}$ of an arbitrary finite
simple graph $G$, prove the connected-component, circuit-rank, disjoint-odd-cycle, and
binary graph-matrix $2$-nullity relations between $G$, $G_{\mathrm{even}}$, and $G_{\mathrm{odd}}$
(both for arbitrary diagonal-preserving binary graph matrices and for constant-diagonal binary
graph matrices), establish the general $2$-nullity bounds for $A(G)$, $A(G) + I$, and $P(G) + I$,
and deduce all six integer eigenvalue multiplicity bounds for $A(G)$, $L(G)$, and $Q(G)$.

## Main declarations

- **Principal-submatrix $2$-nullity and binary graph matrices**:
  `twoNullity_le_add_card_of_submatrix_inl`, `binGraphMatrix`, `binGraphMatrix_submatrix_embedding`,
  `constDiagBinGraphMatrix`, `constDiagBinGraphMatrix_zero_one`,
  `constDiagBinGraphMatrix_one_one`, `constDiagBinGraphMatrix_eq_neighborhoodMatrix`,
  `constDiagBinGraphMatrix_submatrix_embedding`.
- **Even and odd graph extensions & parameter laws**:
  `EvenExtVert`, `card_evenExtVert`, `evenExtension`, `evenExtensionEmbedding`,
  `evenExtensionIsoOfIsEvenGraph`, `isEvenGraph_evenExtension`, `OddExtVert`, `card_oddExtVert`,
  `oddExtension`, `oddExtensionEmbedding`, `isOddGraph_oddExtension`,
  `card_edgeFinset_evenExtension`, `card_connectedComponent_evenExtension`,
  `cyclomaticNumber_evenExtension`, `maxDisjointOddCycles_le_evenExtension`,
  `card_edgeFinset_oddExtension`, `card_connectedComponent_oddExtension`,
  `cyclomaticNumber_oddExtension`, `maxDisjointOddCycles_oddExtension`.
- **Binary graph-matrix $2$-nullity bounds & counterexamples**:
  `twoNullity_binGraphMatrix_le_evenExtension`, `twoNullity_binGraphMatrix_le_oddExtension`,
  `twoNullity_constDiagBinGraphMatrix_le_evenExtension`,
  `twoNullity_constDiagBinGraphMatrix_le_oddExtension`,
  `twoNullity_adjMatrix_le_evenExtension`, `twoNullity_adjMatrix_add_one_le_evenExtension`,
  `twoNullity_adjMatrix_le_oddExtension`, `twoNullity_adjMatrix_add_one_le_oddExtension`,
  `threeDisjointEdges`, `not_lem8_item_i_parityLapMatrix_threeDisjointEdges`,
  `oddGraphIndicatorMatrix`, `edgePlusIsolated`,
  `not_lem8_item_v_oddGraphIndicatorMatrix_edgePlusIsolated`.
- **General $2$-nullity bounds and Theorem 0.1 eigenvalue multiplicity bounds**:
  `twoNullity_adjMatrix_le`, `twoNullity_adjMatrix_add_one_le`, `twoNullity_neighborhoodMatrix_le`,
  `not_proof_line251_adjMatrix_oddExtension_fin2`,
  `bicycleDim_add_card_connectedComponent_le_card_verts`,
  `ker_parityLapMatrix_add_one_le_range_parityLapMatrix`, `twoNullity_parityLapMatrix_add_one_le`,
  `eigMultiplicity_adjMatrix_le_of_even`, `eigMultiplicity_adjMatrix_le_of_odd`,
  `eigMultiplicity_lapMatrix_le_of_even`, `eigMultiplicity_signlessLapMatrix_le_of_even`,
  `eigMultiplicity_lapMatrix_le_of_odd`, `eigMultiplicity_signlessLapMatrix_le_of_odd` (+ `_int`).

## Source correspondence

- **Theorem 0.1** (`main.tex` lines 93–104):
  `eigMultiplicity_{adj,lap,signlessLap}Matrix_le_of_{even,odd}` (+ `_int`).
- **Definition 1.6** (`main.tex` lines 209–214): `EvenExtVert`, `evenExtension`,
  `evenExtensionEmbedding`, `evenExtensionIsoOfIsEvenGraph`, `isEvenGraph_evenExtension`,
  `OddExtVert`, `oddExtension`, `oddExtensionEmbedding`, `isOddGraph_oddExtension`.
- **Lemma 1.7** (`main.tex` lines 215–232): `twoNullity_le_add_card_of_submatrix_inl`,
  `binGraphMatrix`, `twoNullity_binGraphMatrix_le_{even,odd}Extension`, `constDiagBinGraphMatrix`,
  `twoNullity_constDiagBinGraphMatrix_le_{even,odd}Extension`,
  `cyclomaticNumber_{even,odd}Extension`, `card_connectedComponent_{even,odd}Extension`,
  `maxDisjointOddCycles_le_evenExtension`, `maxDisjointOddCycles_oddExtension`.
- **Theorem 1.8 & Eqs. (11)–(12)** (`main.tex` lines 235–255): `twoNullity_adjMatrix_le`,
  `twoNullity_adjMatrix_add_one_le`, `twoNullity_neighborhoodMatrix_le`.
- **Theorem 1.9 & Eq. (14)** (`main.tex` lines 259–275):
  `ker_parityLapMatrix_add_one_le_range_parityLapMatrix`, `twoNullity_parityLapMatrix_add_one_le`.

## Formalization notes

1. **Principal-submatrix condition in Lemma 1.7(i), (v) (`arXiv:2212.11643v1`, `main.tex`
   lines 216–228)**: For any binary graph matrix $M(G) = \mathrm{diag}(d) + t A(G)$ and extension
   $M(G_{\mathrm{ext}}) = \mathrm{diag}(d') + t A(G_{\mathrm{ext}})$ with $d'(\mathrm{inl}\,v) =
   d(v)$, both `(i)` and `(v)` hold (`twoNullity_binGraphMatrix_le_{even,odd}Extension`),
   specializing to $d I + t A(H)$ (`twoNullity_constDiagBinGraphMatrix_le_{even,odd}Extension`).
   For ambient-graph-dependent diagonals, $P(G)$ fails `(i)` on $K_2 \sqcup K_2 \sqcup K_2$
   (`not_lem8_item_i_parityLapMatrix_threeDisjointEdges`) and `oddGraphIndicatorMatrix` fails `(v)`
   on $K_2 \sqcup K_1$ (`not_lem8_item_v_oddGraphIndicatorMatrix_edgePlusIsolated`).
2. **Proof subscript in Theorem 1.8 (`arXiv:2212.11643v1`, `main.tex` line 251)**: Line 251
   writes $\text{2-}\eta_{A + I}(G) \le \text{2-}\eta_A(G_{\mathrm{odd}}) +
   \mathrm{v}_\mathrm{e}(G)$ (false on $K_2$ by `not_proof_line251_adjMatrix_oddExtension_fin2`)
   instead of $\text{2-}\eta_{A + I}(G_{\mathrm{odd}}) + \mathrm{v}_\mathrm{e}(G)$;
   Theorem 1.8 holds unchanged.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2212_11643

/-! ### 1. Principal-Submatrix $2$-Nullity and Constant-Diagonal Binary Graph Matrices -/

section SubmatrixNullity

/-- Principal-submatrix $2$-nullity bound over $\mathbb{F}_2$: if $B$ is the upper-left $V \times V$
principal submatrix of a $(V \oplus W) \times (V \oplus W)$ binary matrix $M$, then
$\text{2-}\eta_B \le \text{2-}\eta_M + |W|$. -/
theorem twoNullity_le_add_card_of_submatrix_inl {V W : Type*} [Fintype V] [Fintype W]
    {B : Matrix V V (ZMod 2)} {M : Matrix (V ⊕ W) (V ⊕ W) (ZMod 2)}
    (hBM : M.submatrix Sum.inl Sum.inl = B) :
    twoNullity B ≤ twoNullity M + Fintype.card W := by
  classical
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hadd : ∀ x y : V → ZMod 2,
      Sum.elim (x + y) (0 : W → ZMod 2) = Sum.elim x 0 + Sum.elim y 0 :=
    fun _ _ ↦ funext fun z ↦ by cases z <;> simp
  have hsmul : ∀ (c : ZMod 2) (x : V → ZMod 2),
      Sum.elim (c • x) (0 : W → ZMod 2) = c • Sum.elim x 0 :=
    fun _ _ ↦ funext fun z ↦ by cases z <;> simp
  let Φ : LinearMap.ker B.mulVecLin →ₗ[ZMod 2] (W → ZMod 2) :=
    { toFun := fun x w ↦ (M *ᵥ Sum.elim x.1 0) (Sum.inr w)
      map_add' := fun x y ↦ by ext w; simp [hadd, Matrix.mulVec_add]
      map_smul' := fun c x ↦ by ext w; simp [hsmul, Matrix.mulVec_smul] }
  have hker_mem : ∀ z : LinearMap.ker Φ, Sum.elim z.1.1 0 ∈ LinearMap.ker M.mulVecLin := by
    intro z; rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]; ext u; cases u with
    | inl v =>
      have hv : (M *ᵥ Sum.elim z.1.1 0) (Sum.inl v) = (B *ᵥ z.1.1) v := by
        simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
          Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, ← hBM, Matrix.submatrix_apply]
      simp [hv, show B *ᵥ z.1.1 = 0 from LinearMap.mem_ker.mp z.1.2]
    | inr w => exact congrFun (LinearMap.mem_ker.mp z.2) w
  let Ψ : LinearMap.ker Φ →ₗ[ZMod 2] LinearMap.ker M.mulVecLin :=
    { toFun := fun z ↦ ⟨Sum.elim z.1.1 0, hker_mem z⟩
      map_add' := fun x y ↦ Subtype.ext (hadd x.1.1 y.1.1)
      map_smul' := fun c x ↦ Subtype.ext (hsmul c x.1.1) }
  have hΨ_inj : Function.Injective Ψ := fun _ _ hEq ↦
    Subtype.ext <| Subtype.ext <| funext fun v ↦ congrFun (congrArg Subtype.val hEq) (Sum.inl v)
  have hker_le : Module.finrank (ZMod 2) (LinearMap.ker Φ) ≤ twoNullity M := by
    rw [twoNullity_def]; exact LinearMap.finrank_le_finrank_of_injective hΨ_inj
  have hran_le : Module.finrank (ZMod 2) (LinearMap.range Φ) ≤ Fintype.card W := by
    simpa [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le (LinearMap.range Φ)
  have hrn := LinearMap.finrank_range_add_finrank_ker Φ
  rw [← twoNullity_def] at hrn; omega

/-- General binary graph matrix $\mathrm{diag}(d) + t A(H)$ over `ZMod 2` for an arbitrary
diagonal vector `d : W → ZMod 2` and scalar `t : ZMod 2`. -/
@[expose, nolint defsWithUnderscore]
def binGraphMatrix {W : Type*} (H : SimpleGraph W) [DecidableEq W] [DecidableRel H.Adj]
    (d : W → ZMod 2) (t : ZMod 2) : Matrix W W (ZMod 2) :=
  Matrix.diagonal d + t • H.adjMatrix (ZMod 2)

theorem binGraphMatrix_def {W : Type*} (H : SimpleGraph W) [DecidableEq W] [DecidableRel H.Adj]
    (d : W → ZMod 2) (t : ZMod 2) :
    binGraphMatrix H d t = Matrix.diagonal d + t • H.adjMatrix (ZMod 2) := rfl

@[simp, grind =]
theorem binGraphMatrix_apply {W : Type*} (H : SimpleGraph W) [DecidableEq W]
    [DecidableRel H.Adj] (d : W → ZMod 2) (t : ZMod 2) (u v : W) :
    binGraphMatrix H d t u v =
      Matrix.diagonal d u v + t * H.adjMatrix (ZMod 2) u v := rfl

/-- Pulling back a binary graph matrix along an induced embedding `f : G ↪g H` yields
`binGraphMatrix G (d ∘ f) t`. -/
theorem binGraphMatrix_submatrix_embedding {V W : Type*} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (f : G ↪g H) (d : W → ZMod 2) (t : ZMod 2) :
    (binGraphMatrix H d t).submatrix f f = binGraphMatrix G (d ∘ f) t := by
  ext u v
  simp only [Matrix.submatrix_apply, binGraphMatrix_apply, Matrix.diagonal_apply,
    f.injective.eq_iff, Function.comp_apply, SimpleGraph.adjMatrix_apply, f.map_adj_iff]

/-- Constant-diagonal binary graph matrix $d I + t A(H)$ over `ZMod 2`, representing the four
degree-independent binary graph matrices $0$, $I$, $A(H)$, and $A(H) + I$. -/
@[expose, nolint defsWithUnderscore]
def constDiagBinGraphMatrix {W : Type*} (H : SimpleGraph W) [DecidableEq W]
    [DecidableRel H.Adj] (d t : ZMod 2) : Matrix W W (ZMod 2) :=
  d • 1 + t • H.adjMatrix (ZMod 2)

theorem constDiagBinGraphMatrix_def {W : Type*} (H : SimpleGraph W) [DecidableEq W]
    [DecidableRel H.Adj] (d t : ZMod 2) :
    constDiagBinGraphMatrix H d t = d • 1 + t • H.adjMatrix (ZMod 2) := rfl

@[simp, grind =]
theorem constDiagBinGraphMatrix_apply {W : Type*} (H : SimpleGraph W) [DecidableEq W]
    [DecidableRel H.Adj] (d t : ZMod 2) (u v : W) :
    constDiagBinGraphMatrix H d t u v =
      d * (1 : Matrix W W (ZMod 2)) u v + t * H.adjMatrix (ZMod 2) u v := rfl

theorem constDiagBinGraphMatrix_eq_binGraphMatrix {W : Type*} (H : SimpleGraph W)
    [DecidableEq W] [DecidableRel H.Adj] (d t : ZMod 2) :
    constDiagBinGraphMatrix H d t = binGraphMatrix H (fun _ ↦ d) t := by
  ext u v; simp [Matrix.diagonal_apply, Matrix.one_apply]

@[simp]
theorem constDiagBinGraphMatrix_zero_one {W : Type*} (H : SimpleGraph W) [DecidableEq W]
    [DecidableRel H.Adj] :
    constDiagBinGraphMatrix H 0 1 = H.adjMatrix (ZMod 2) := by
  simp [constDiagBinGraphMatrix_def]

theorem constDiagBinGraphMatrix_one_one {W : Type*} (H : SimpleGraph W) [DecidableEq W]
    [DecidableRel H.Adj] :
    constDiagBinGraphMatrix H 1 1 = H.adjMatrix (ZMod 2) + 1 := by
  simp [constDiagBinGraphMatrix_def, add_comm]

theorem constDiagBinGraphMatrix_eq_neighborhoodMatrix {W : Type*} (H : SimpleGraph W)
    [DecidableEq W] [DecidableRel H.Adj] :
    constDiagBinGraphMatrix H 1 1 = neighborhoodMatrix H (ZMod 2) := by
  simp [constDiagBinGraphMatrix_def, neighborhoodMatrix_def]

/-- Pulling back a constant-diagonal binary graph matrix along an induced graph embedding
`f : G ↪g H` recovers the corresponding constant-diagonal binary graph matrix of `G`. -/
theorem constDiagBinGraphMatrix_submatrix_embedding {V W : Type*} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (f : G ↪g H) (d t : ZMod 2) :
    (constDiagBinGraphMatrix H d t).submatrix f f = constDiagBinGraphMatrix G d t := by
  simp [constDiagBinGraphMatrix_eq_binGraphMatrix, binGraphMatrix_submatrix_embedding,
    Function.comp_def]

end SubmatrixNullity

/-! ### 2. Even and Odd Graph Extensions -/

section GraphExtensions

variable {V : Type*}

/-- Decidability of `IsEvenGraph G` for any finite simple graph with decidable adjacency. -/
@[nolint defsWithUnderscore]
instance instDecidableIsEvenGraph (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    Decidable (IsEvenGraph G) :=
  decidable_of_iff (∀ v : V, Even (G.degree v)) (isEvenGraph_iff G).symm

/-- Decidability of `IsOddGraph G` for any finite simple graph with decidable adjacency. -/
@[nolint defsWithUnderscore]
instance instDecidableIsOddGraph (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    Decidable (IsOddGraph G) :=
  decidable_of_iff (∀ v : V, Odd (G.degree v)) (isOddGraph_iff G).symm

/-- Vertex type of the even graph extension $G_{\mathrm{even}}$: adds a single external vertex
precisely when $G$ is not already an even graph, and adds no vertices when $G$ is even. -/
@[nolint defsWithUnderscore]
abbrev EvenExtVert (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] : Type _ :=
  V ⊕ { _u : Unit // ¬IsEvenGraph G }

theorem evenExtVert_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    EvenExtVert G = (V ⊕ { _u : Unit // ¬IsEvenGraph G }) := rfl

private lemma card_notEvenSubtype (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    Fintype.card { _u : Unit // ¬IsEvenGraph G } = notEvenIndicator G := by
  by_cases h : IsEvenGraph G
  · rw [notEvenIndicator_eq_zero_of_isEvenGraph h]
    have _ : IsEmpty { _u : Unit // ¬IsEvenGraph G } := ⟨fun x ↦ x.2 h⟩
    exact Fintype.card_eq_zero
  · rw [notEvenIndicator_eq_one_of_not_isEvenGraph h]
    let _ : Unique { _u : Unit // ¬IsEvenGraph G } :=
      { default := ⟨(), h⟩, uniq := fun ⟨(), _⟩ ↦ rfl }
    exact Fintype.card_unique

/-- Vertex cardinality of $G_{\mathrm{even}}$:
$\mathrm{v}(G_{\mathrm{even}}) = \mathrm{v}(G) + i(G)$. -/
theorem card_evenExtVert (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    Fintype.card (EvenExtVert G) = Fintype.card V + notEvenIndicator G := by
  rw [Fintype.card_sum, card_notEvenSubtype]

/-- The even graph extension $G_{\mathrm{even}}$ of a finite simple graph `G`: isomorphic to `G`
when `G` is even, and otherwise obtained by joining every odd-degree vertex of `G` to a unique
external vertex. -/
@[expose, nolint defsWithUnderscore]
def evenExtension (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    SimpleGraph (EvenExtVert G) where
  Adj x y :=
    match x, y with
    | Sum.inl u, Sum.inl v => G.Adj u v
    | Sum.inl u, Sum.inr _ => Odd (G.degree u)
    | Sum.inr _, Sum.inl u => Odd (G.degree u)
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨fun x y h ↦ by cases x <;> cases y; exacts [h.symm, h, h, h]⟩
  loopless := ⟨fun x ↦ by cases x with | inl u => exact G.loopless.irrefl u | inr _ => exact id⟩

@[nolint defsWithUnderscore]
instance instDecidableRelEvenExtensionAdj (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    DecidableRel (evenExtension G).Adj := fun x y ↦
  match x, y with
  | Sum.inl u, Sum.inl v => inferInstanceAs (Decidable (G.Adj u v))
  | Sum.inl u, Sum.inr _ => inferInstanceAs (Decidable (Odd (G.degree u)))
  | Sum.inr _, Sum.inl u => inferInstanceAs (Decidable (Odd (G.degree u)))
  | Sum.inr _, Sum.inr _ => isFalse id

@[simp, grind =]
theorem evenExtension_adj_inl_inl (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (u v : V) : (evenExtension G).Adj (Sum.inl u) (Sum.inl v) ↔ G.Adj u v := Iff.rfl

@[simp, grind =]
theorem evenExtension_adj_inl_inr (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (u : V) (x : { _w : Unit // ¬IsEvenGraph G }) :
    (evenExtension G).Adj (Sum.inl u) (Sum.inr x) ↔ Odd (G.degree u) := Iff.rfl

@[simp, grind =]
theorem evenExtension_adj_inr_inl (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (x : { _w : Unit // ¬IsEvenGraph G }) (u : V) :
    (evenExtension G).Adj (Sum.inr x) (Sum.inl u) ↔ Odd (G.degree u) := Iff.rfl

@[simp]
theorem evenExtension_adj_inr_inr (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (x y : { _w : Unit // ¬IsEvenGraph G }) :
    ¬(evenExtension G).Adj (Sum.inr x) (Sum.inr y) := id

/-- Canonical induced-subgraph embedding `Sum.inl : G ↪g evenExtension G`. -/
@[expose, nolint defsWithUnderscore]
def evenExtensionEmbedding (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    G ↪g evenExtension G where
  toFun := Sum.inl
  inj' := Sum.inl_injective
  map_rel_iff' := Iff.rfl

@[simp]
theorem evenExtensionEmbedding_apply (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (v : V) : evenExtensionEmbedding G v = Sum.inl v := rfl

/-- When `G` is an even graph, `Sum.inl` is a canonical graph isomorphism
`G ≃g evenExtension G`. -/
@[expose, nolint defsWithUnderscore]
def evenExtensionIsoOfIsEvenGraph {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (h : IsEvenGraph G) : G ≃g evenExtension G where
  toFun := Sum.inl
  invFun x := match x with | Sum.inl v => v | Sum.inr y => (y.2 h).elim
  left_inv _ := rfl
  right_inv x := by cases x with | inl _ => rfl | inr y => exact (y.2 h).elim
  map_rel_iff' := Iff.rfl

@[simp]
theorem evenExtensionIsoOfIsEvenGraph_apply {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (h : IsEvenGraph G) (v : V) : evenExtensionIsoOfIsEvenGraph h v = Sum.inl v := rfl

/-- In $G_{\mathrm{even}}$, an even-degree vertex of `G` keeps its degree. -/
theorem degree_evenExtension_inl_of_even {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {u : V} (hu : Even (G.degree u)) :
    (evenExtension G).degree (Sum.inl u) = G.degree u := by
  classical
  have hnot : ¬Odd (G.degree u) := Nat.not_odd_iff_even.mpr hu
  have hset : (evenExtension G).neighborFinset (Sum.inl u) =
      (G.neighborFinset u).map Function.Embedding.inl := by
    ext x; cases x <;> simp [hnot]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hset, Finset.card_map,
    SimpleGraph.card_neighborFinset_eq_degree]

/-- In $G_{\mathrm{even}}$, an odd-degree vertex of `G` gains one incident edge (to the external
vertex), so its degree increases by `1`. -/
theorem degree_evenExtension_inl_of_odd {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {u : V} (hu : Odd (G.degree u)) :
    (evenExtension G).degree (Sum.inl u) = G.degree u + 1 := by
  classical
  have hneven : ¬IsEvenGraph G := fun hev ↦
    Nat.not_even_iff_odd.mpr hu ((isEvenGraph_iff G).mp hev u)
  let x₀ : EvenExtVert G := Sum.inr ⟨(), hneven⟩
  have hset : (evenExtension G).neighborFinset (Sum.inl u) =
      insert x₀ ((G.neighborFinset u).map Function.Embedding.inl) := by
    ext x
    cases x with
    | inl v => simp [x₀]
    | inr y =>
      have hy : y = ⟨(), hneven⟩ := Subsingleton.elim _ _
      subst hy; simp [x₀, hu]
  have hnotMem : x₀ ∉ (G.neighborFinset u).map Function.Embedding.inl := by simp [x₀]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hset, Finset.card_insert_of_notMem hnotMem,
    Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree]

/-- The external vertex of $G_{\mathrm{even}}$ (when present) has degree
$\mathrm{v}_\mathrm{o}(G)$. -/
theorem degree_evenExtension_inr (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (x : { _w : Unit // ¬IsEvenGraph G }) :
    (evenExtension G).degree (Sum.inr x) = oddDegCount G := by
  classical
  have hset : (evenExtension G).neighborFinset (Sum.inr x) =
      (Finset.univ.filter fun u : V ↦ Odd (G.degree u)).map Function.Embedding.inl := by
    ext y; cases y <;> simp
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hset, Finset.card_map, oddDegCount_def]

/-- For every finite simple graph `G`, its even extension $G_{\mathrm{even}}$ is an even graph. -/
theorem isEvenGraph_evenExtension (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    IsEvenGraph (evenExtension G) := by
  rw [isEvenGraph_iff]
  intro x
  cases x with
  | inl u =>
    rcases Nat.even_or_odd (G.degree u) with hu | hu
    · rwa [degree_evenExtension_inl_of_even hu]
    · rw [degree_evenExtension_inl_of_odd hu]; exact hu.add_one
  | inr y => rw [degree_evenExtension_inr]; exact even_oddDegCount G

/-- Vertex type of the odd graph extension $G_{\mathrm{odd}}$: adjoins one pendant vertex for each
even-degree vertex of `G`. -/
@[nolint defsWithUnderscore]
abbrev OddExtVert (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] : Type _ :=
  V ⊕ { v : V // Even (G.degree v) }

theorem oddExtVert_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    OddExtVert G = (V ⊕ { v : V // Even (G.degree v) }) := rfl

private lemma card_evenDegSubtype (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    Fintype.card { v : V // Even (G.degree v) } = evenDegCount G := by
  rw [evenDegCount_def, Fintype.card_subtype]

/-- Vertex cardinality of $G_{\mathrm{odd}}$:
$\mathrm{v}(G_{\mathrm{odd}}) = \mathrm{v}(G) + \mathrm{v}_\mathrm{e}(G)$. -/
theorem card_oddExtVert (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    Fintype.card (OddExtVert G) = Fintype.card V + evenDegCount G := by
  rw [Fintype.card_sum, card_evenDegSubtype]

/-- The odd graph extension $G_{\mathrm{odd}}$ of a finite simple graph `G`, obtained by attaching
a pendant edge to every even-degree vertex of `G`. -/
@[expose, nolint defsWithUnderscore]
def oddExtension (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    SimpleGraph (OddExtVert G) where
  Adj x y :=
    match x, y with
    | Sum.inl u, Sum.inl v => G.Adj u v
    | Sum.inl u, Sum.inr w => u = w.1
    | Sum.inr w, Sum.inl u => u = w.1
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨fun x y h ↦ by cases x <;> cases y; exacts [h.symm, h, h, h]⟩
  loopless := ⟨fun x ↦ by cases x with | inl u => exact G.loopless.irrefl u | inr _ => exact id⟩

@[nolint defsWithUnderscore]
instance instDecidableRelOddExtensionAdj (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] : DecidableRel (oddExtension G).Adj := fun x y ↦
  match x, y with
  | Sum.inl u, Sum.inl v => inferInstanceAs (Decidable (G.Adj u v))
  | Sum.inl u, Sum.inr w => inferInstanceAs (Decidable (u = w.1))
  | Sum.inr w, Sum.inl u => inferInstanceAs (Decidable (u = w.1))
  | Sum.inr _, Sum.inr _ => isFalse id

@[simp, grind =]
theorem oddExtension_adj_inl_inl (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (u v : V) :
    (oddExtension G).Adj (Sum.inl u) (Sum.inl v) ↔ G.Adj u v := Iff.rfl

@[simp, grind =]
theorem oddExtension_adj_inl_inr (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (u : V) (w : { v : V // Even (G.degree v) }) :
    (oddExtension G).Adj (Sum.inl u) (Sum.inr w) ↔ u = w.1 := Iff.rfl

@[simp, grind =]
theorem oddExtension_adj_inr_inl (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (w : { v : V // Even (G.degree v) }) (u : V) :
    (oddExtension G).Adj (Sum.inr w) (Sum.inl u) ↔ u = w.1 := Iff.rfl

@[simp]
theorem oddExtension_adj_inr_inr (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (w₁ w₂ : { v : V // Even (G.degree v) }) :
    ¬(oddExtension G).Adj (Sum.inr w₁) (Sum.inr w₂) := id

/-- Canonical induced-subgraph embedding `Sum.inl : G ↪g oddExtension G`. -/
@[expose, nolint defsWithUnderscore]
def oddExtensionEmbedding (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    G ↪g oddExtension G where
  toFun := Sum.inl
  inj' := Sum.inl_injective
  map_rel_iff' := Iff.rfl

@[simp]
theorem oddExtensionEmbedding_apply (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (v : V) :
    oddExtensionEmbedding G v = Sum.inl v := rfl

/-- In $G_{\mathrm{odd}}$, an even-degree vertex of `G` gains one pendant neighbor, so its degree
increases by `1`. -/
theorem degree_oddExtension_inl_of_even {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {u : V} (hu : Even (G.degree u)) :
    (oddExtension G).degree (Sum.inl u) = G.degree u + 1 := by
  let p₀ : OddExtVert G := Sum.inr ⟨u, hu⟩
  have hset : (oddExtension G).neighborFinset (Sum.inl u) =
      insert p₀ ((G.neighborFinset u).map Function.Embedding.inl) := by
    ext x
    cases x with
    | inl v => simp [p₀]
    | inr w =>
      simp only [SimpleGraph.mem_neighborFinset, oddExtension_adj_inl_inr, Finset.mem_insert,
        Finset.mem_map, Function.Embedding.inl_apply, reduceCtorEq, and_false, exists_false,
        or_false, p₀, Sum.inr.injEq, Subtype.ext_iff]
      exact eq_comm
  have hnotMem : p₀ ∉ (G.neighborFinset u).map Function.Embedding.inl := by simp [p₀]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hset, Finset.card_insert_of_notMem hnotMem,
    Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree]

/-- In $G_{\mathrm{odd}}$, an odd-degree vertex of `G` has no attached pendant edge, so its degree
is unchanged. -/
theorem degree_oddExtension_inl_of_odd {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {u : V} (hu : Odd (G.degree u)) :
    (oddExtension G).degree (Sum.inl u) = G.degree u := by
  have hset : (oddExtension G).neighborFinset (Sum.inl u) =
      (G.neighborFinset u).map Function.Embedding.inl := by
    ext x
    cases x with
    | inl v => simp
    | inr w =>
      simp only [SimpleGraph.mem_neighborFinset, oddExtension_adj_inl_inr, Finset.mem_map,
        Function.Embedding.inl_apply, reduceCtorEq, and_false, exists_false, iff_false]
      rintro rfl
      exact Nat.not_even_iff_odd.mpr hu w.2
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hset, Finset.card_map,
    SimpleGraph.card_neighborFinset_eq_degree]

/-- Every adjoined pendant vertex in $G_{\mathrm{odd}}$ has degree `1`. -/
@[simp]
theorem degree_oddExtension_inr (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (w : { v : V // Even (G.degree v) }) :
    (oddExtension G).degree (Sum.inr w) = 1 := by
  have hset : (oddExtension G).neighborFinset (Sum.inr w) = {Sum.inl w.1} := by
    ext x; cases x <;> simp [eq_comm]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hset, Finset.card_singleton]

/-- For every finite simple graph `G`, its odd extension $G_{\mathrm{odd}}$ is an odd graph. -/
theorem isOddGraph_oddExtension (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] :
    IsOddGraph (oddExtension G) := by
  rw [isOddGraph_iff]
  intro x
  cases x with
  | inl u =>
    rcases Nat.even_or_odd (G.degree u) with hu | hu
    · rw [degree_oddExtension_inl_of_even hu]; exact hu.add_one
    · rwa [degree_oddExtension_inl_of_odd hu]
  | inr w => rw [degree_oddExtension_inr]; exact odd_one

end GraphExtensions

/-! ### 3. Parameter Relations for $G_{\mathrm{even}}$ and $G_{\mathrm{odd}}$ and Counterexample -/

section ExtensionParameters

variable {V : Type*}

/-- Edge count of $G_{\mathrm{even}}$:
$\mathrm{e}(G_{\mathrm{even}}) = \mathrm{e}(G) + \mathrm{v}_\mathrm{o}(G)$. -/
theorem card_edgeFinset_evenExtension (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    (evenExtension G).edgeFinset.card = G.edgeFinset.card + oddDegCount G := by
  by_cases h : IsEvenGraph G
  · rw [(oddDegCount_eq_zero_iff G).mpr h, add_zero]
    exact (evenExtensionIsoOfIsEvenGraph h).card_edgeFinset_eq.symm
  · have hsum_ext := (evenExtension G).sum_degrees_eq_twice_card_edges
    have hsum_G := G.sum_degrees_eq_twice_card_edges
    rw [Fintype.sum_sum_type] at hsum_ext
    have hinl : ∀ u : V, (evenExtension G).degree (Sum.inl u) =
        G.degree u + if Odd (G.degree u) then 1 else 0 := fun u ↦ by
      rcases Nat.even_or_odd (G.degree u) with hu | hu
      · simp [degree_evenExtension_inl_of_even hu, Nat.not_odd_iff_even.mpr hu]
      · simp [degree_evenExtension_inl_of_odd hu, hu]
    have hsum_inl : (∑ u : V, (evenExtension G).degree (Sum.inl u)) =
        (∑ u : V, G.degree u) + oddDegCount G := by
      simp_rw [hinl, Finset.sum_add_distrib]
      rw [oddDegCount_def, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    let _ : Unique { _u : Unit // ¬IsEvenGraph G } := ⟨⟨(), h⟩, fun ⟨(), _⟩ ↦ rfl⟩
    have hsum_inr :
        (∑ x : { _u : Unit // ¬IsEvenGraph G }, (evenExtension G).degree (Sum.inr x)) =
          oddDegCount G := by rw [Fintype.sum_unique, degree_evenExtension_inr]
    rw [hsum_inl, hsum_inr, hsum_G] at hsum_ext; omega

private lemma walk_evenExtension_of_isEvenComponent {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] {a b : EvenExtVert G} (p : (evenExtension G).Walk a b) :
    ∀ u : V, a = Sum.inl u → IsEvenComponent (G.connectedComponentMk u) →
      ∃ v : V, b = Sum.inl v ∧ G.Reachable u v := by
  induction p with
  | nil => exact fun u ha _ ↦ ⟨u, ha, SimpleGraph.Reachable.refl u⟩
  | @cons x y z hadj q ih =>
    intro u hx hCu; subst hx
    cases y with
    | inl w =>
      have huw : G.Adj u w := hadj
      obtain ⟨v, hz, hwv⟩ := ih w rfl (by
        rwa [SimpleGraph.ConnectedComponent.sound huw.symm.reachable])
      exact ⟨v, hz, huw.reachable.trans hwv⟩
    | inr _ =>
      exact (Nat.not_even_iff_odd.mpr hadj ((isEvenComponent_iff _).mp hCu u
        (((G.connectedComponentMk u).mem_supp_iff u).mpr rfl))).elim

/-- Connected-component count of $G_{\mathrm{even}}$:
$\mathrm{c}(G_{\mathrm{even}}) = \mathrm{c}_\mathrm{e}(G) + i(G)$. -/
theorem card_connectedComponent_evenExtension (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] :
    Nat.card (evenExtension G).ConnectedComponent = evenCompCount G + notEvenIndicator G := by
  classical
  by_cases h : IsEvenGraph G
  · rw [notEvenIndicator_eq_zero_of_isEvenGraph h, add_zero, evenCompCount_eq_of_isEvenGraph h]
    exact Nat.card_congr (evenExtensionIsoOfIsEvenGraph h).connectedComponentEquiv.symm
  · rw [notEvenIndicator_eq_one_of_not_isEvenGraph h, evenCompCount_def]
    let x₀ : EvenExtVert G := Sum.inr ⟨(), h⟩
    let φ : { C : G.ConnectedComponent // IsEvenComponent C } ⊕ Unit →
        (evenExtension G).ConnectedComponent :=
      Sum.elim (fun C ↦ Quot.liftOn C.1 (fun v ↦ (evenExtension G).connectedComponentMk (Sum.inl v))
        fun _ _ huv ↦ SimpleGraph.ConnectedComponent.sound
          (huv.map (evenExtensionEmbedding G).toHom))
        (fun _ ↦ (evenExtension G).connectedComponentMk x₀)
    have hreach_x₀ : ∀ u : V, ¬IsEvenComponent (G.connectedComponentMk u) →
        (evenExtension G).Reachable (Sum.inl u) x₀ := by
      intro u hnot; rw [isEvenComponent_iff] at hnot; push Not at hnot
      obtain ⟨w, hw_supp, hneven⟩ := hnot
      exact ((SimpleGraph.ConnectedComponent.exact
        (((G.connectedComponentMk u).mem_supp_iff w).mp hw_supp).symm).map
        (evenExtensionEmbedding G).toHom).trans
        (show (evenExtension G).Adj (Sum.inl w) x₀ from hneven).reachable
    have hφ_bij : Function.Bijective φ := by
      refine ⟨?_, ?_⟩
      · rintro (⟨C₁, hC₁⟩ | ⟨⟩) (⟨C₂, hC₂⟩ | ⟨⟩) hEq
        · obtain ⟨u₁, rfl⟩ := C₁.exists_rep; obtain ⟨u₂, rfl⟩ := C₂.exists_rep
          obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact hEq
          obtain ⟨v, hvEq, huv⟩ := walk_evenExtension_of_isEvenComponent p u₁ rfl hC₁
          cases hvEq
          exact congrArg Sum.inl (Subtype.ext (SimpleGraph.ConnectedComponent.sound huv))
        · obtain ⟨u₁, rfl⟩ := C₁.exists_rep; obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact hEq
          obtain ⟨_, hvEq, _⟩ := walk_evenExtension_of_isEvenComponent p u₁ rfl hC₁
          simp [x₀] at hvEq
        · obtain ⟨u₂, rfl⟩ := C₂.exists_rep
          obtain ⟨p⟩ := (SimpleGraph.ConnectedComponent.exact hEq).symm
          obtain ⟨_, hvEq, _⟩ := walk_evenExtension_of_isEvenComponent p u₂ rfl hC₂
          simp [x₀] at hvEq
        · rfl
      · intro K; obtain ⟨z, rfl⟩ := K.exists_rep; cases z with
        | inl u =>
          by_cases hCu : IsEvenComponent (G.connectedComponentMk u)
          · exact ⟨Sum.inl ⟨G.connectedComponentMk u, hCu⟩, rfl⟩
          · exact ⟨Sum.inr (), SimpleGraph.ConnectedComponent.sound (hreach_x₀ u hCu).symm⟩
        | inr y => cases Subsingleton.elim y ⟨(), h⟩; exact ⟨Sum.inr (), rfl⟩
    let _ : Fintype G.ConnectedComponent := Fintype.ofFinite G.ConnectedComponent
    rw [← Nat.card_congr (Equiv.ofBijective φ hφ_bij), Nat.card_eq_fintype_card,
      Fintype.card_sum, Fintype.card_unit, ← Nat.card_eq_fintype_card]

/-- Circuit rank of $G_{\mathrm{even}}$:
$\theta(G_{\mathrm{even}}) = \theta(G) + \mathrm{v}_\mathrm{o}(G) + \mathrm{c}_\mathrm{e}(G) -
\mathrm{c}(G)$. -/
theorem cyclomaticNumber_evenExtension (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    (evenExtension G).cyclomaticNumber =
      G.cyclomaticNumber + oddDegCount G + evenCompCount G - Nat.card G.ConnectedComponent := by
  have := (evenExtension G).cyclomaticNumber_add_card_verts
  have := G.cyclomaticNumber_add_card_verts; have := card_evenExtVert G
  have := card_edgeFinset_evenExtension G; have := card_connectedComponent_evenExtension G
  have := card_connectedComponent_le_oddDegCount_add_evenCompCount G; omega

/-- Non-truncating integer form of the circuit rank of $G_{\mathrm{even}}$. -/
theorem cyclomaticNumber_evenExtension_int (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    ((evenExtension G).cyclomaticNumber : ℤ) =
      (G.cyclomaticNumber : ℤ) + oddDegCount G + evenCompCount G -
        Nat.card G.ConnectedComponent := by
  have := cyclomaticNumber_evenExtension G
  have := card_connectedComponent_le_oddDegCount_add_evenCompCount G; omega

/-- Pushforward of an unoriented simple cycle along a graph embedding `f : G ↪g H`. -/
private def mapSimpleCycle {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (f : G ↪g H)
    (γ : SimpleGraph.SimpleCycle G) : SimpleGraph.SimpleCycle H :=
  ⟨γ.edges.map f.toEmbedding.sym2Map, by
    obtain ⟨u, c, hc, rfl⟩ := γ.exists_ofWalk_eq
    refine ⟨f u, c.map f.toHom, hc.map f.injective, fun e ↦ ?_⟩
    simp only [Finset.mem_map, SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff,
      Function.Embedding.sym2Map_apply, SimpleGraph.Walk.edges_map, List.mem_map]
    rfl⟩

private lemma edges_mapSimpleCycle {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ↪g H) (γ : SimpleGraph.SimpleCycle G) :
    (mapSimpleCycle f γ).edges = γ.edges.map f.toEmbedding.sym2Map := rfl

private lemma length_mapSimpleCycle {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ↪g H) (γ : SimpleGraph.SimpleCycle G) :
    (mapSimpleCycle f γ).length = γ.length := by
  rw [SimpleGraph.SimpleCycle.length_def, SimpleGraph.SimpleCycle.length_def,
    edges_mapSimpleCycle, Finset.card_map]

private lemma mapSimpleCycle_injective {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ↪g H) : Function.Injective (mapSimpleCycle f) := fun _ _ h ↦
  SimpleGraph.SimpleCycle.ext
    (Finset.map_injective f.toEmbedding.sym2Map (congrArg SimpleGraph.SimpleCycle.edges h))

private lemma finset_disjoint_map_iff {α β : Type*} {s t : Finset α} (f : α ↪ β) :
    Disjoint (s.map f) (t.map f) ↔ Disjoint s t := by
  simp only [Finset.disjoint_left, Finset.mem_map]
  constructor
  · intro h x hxs hxt
    exact h ⟨x, hxs, rfl⟩ ⟨x, hxt, rfl⟩
  · rintro h _ ⟨x, hxs, rfl⟩ ⟨y, hyt, hxy⟩
    cases f.injective hxy
    exact h hxs hyt

private lemma maxDisjointOddCycles_le_of_embedding {W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (f : G ↪g H) :
    maxDisjointOddCycles G ≤ maxDisjointOddCycles H := by
  obtain ⟨T, hT, hTcard⟩ := exists_isDisjointOddCycleSet_card_eq G
  let emb : SimpleGraph.SimpleCycle G ↪ SimpleGraph.SimpleCycle H :=
    ⟨mapSimpleCycle f, mapSimpleCycle_injective f⟩
  have hTH : IsDisjointOddCycleSet H (T.map emb) := by
    rw [isDisjointOddCycleSet_iff] at hT ⊢
    refine ⟨?_, ?_⟩
    · intro γ' hγ'
      obtain ⟨γ, hγ, rfl⟩ := Finset.mem_map.mp hγ'
      change Odd (mapSimpleCycle f γ).length
      rw [length_mapSimpleCycle]; exact hT.1 γ hγ
    · intro γ₁' h₁' γ₂' h₂' hne
      obtain ⟨γ₁, h₁, rfl⟩ := Finset.mem_map.mp h₁'
      obtain ⟨γ₂, h₂, rfl⟩ := Finset.mem_map.mp h₂'
      have hne12 : γ₁ ≠ γ₂ := fun hEq ↦ hne (congrArg emb hEq)
      change Disjoint (mapSimpleCycle f γ₁).edges (mapSimpleCycle f γ₂).edges
      rw [edges_mapSimpleCycle, edges_mapSimpleCycle, finset_disjoint_map_iff]
      exact hT.2 h₁ h₂ hne12
  have hle := card_le_maxDisjointOddCycles_of_isDisjointOddCycleSet hTH
  rwa [Finset.card_map, hTcard] at hle

/-- Monotonicity of the disjoint-odd-cycle packing number under the even extension:
$\tau(G) \le \tau(G_{\mathrm{even}})$. -/
theorem maxDisjointOddCycles_le_evenExtension (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] :
    maxDisjointOddCycles G ≤ maxDisjointOddCycles (evenExtension G) :=
  maxDisjointOddCycles_le_of_embedding (evenExtensionEmbedding G)

/-- Edge count of $G_{\mathrm{odd}}$:
$\mathrm{e}(G_{\mathrm{odd}}) = \mathrm{e}(G) + \mathrm{v}_\mathrm{e}(G)$. -/
theorem card_edgeFinset_oddExtension (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] :
    (oddExtension G).edgeFinset.card = G.edgeFinset.card + evenDegCount G := by
  have hsum_ext := (oddExtension G).sum_degrees_eq_twice_card_edges
  have hsum_G := G.sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_sum_type] at hsum_ext
  have hinl : ∀ u : V, (oddExtension G).degree (Sum.inl u) =
      G.degree u + if Even (G.degree u) then 1 else 0 := fun u ↦ by
    rcases Nat.even_or_odd (G.degree u) with hu | hu
    · simp [degree_oddExtension_inl_of_even hu, hu]
    · simp [degree_oddExtension_inl_of_odd hu, Nat.not_even_iff_odd.mpr hu]
  have hsum_inl : (∑ u : V, (oddExtension G).degree (Sum.inl u)) =
      (∑ u : V, G.degree u) + evenDegCount G := by
    simp_rw [hinl, Finset.sum_add_distrib]
    rw [evenDegCount_def, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  have hsum_inr : (∑ w : { v : V // Even (G.degree v) }, (oddExtension G).degree (Sum.inr w)) =
      evenDegCount G := by
    simp_rw [degree_oddExtension_inr]
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, card_evenDegSubtype]
  rw [hsum_inl, hsum_inr, hsum_G] at hsum_ext
  omega

private lemma reachable_proj_of_walk_oddExtension {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] {x y : OddExtVert G} (p : (oddExtension G).Walk x y) :
    G.Reachable (Sum.elim id Subtype.val x) (Sum.elim id Subtype.val y) := by
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons a b c hadj _ ih =>
    have hab : G.Reachable (Sum.elim id Subtype.val a) (Sum.elim id Subtype.val b) := by
      cases a <;> cases b
      · exact (show G.Adj _ _ from hadj).reachable
      · cases hadj; exact SimpleGraph.Reachable.refl _
      · cases hadj; exact SimpleGraph.Reachable.refl _
      · exact hadj.elim
    exact hab.trans ih

/-- Connected-component count of $G_{\mathrm{odd}}$:
$\mathrm{c}(G_{\mathrm{odd}}) = \mathrm{c}(G)$. -/
theorem card_connectedComponent_oddExtension (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] :
    Nat.card (oddExtension G).ConnectedComponent = Nat.card G.ConnectedComponent :=
  Nat.card_congr
    { toFun := fun K ↦ Quot.liftOn K (fun x ↦ G.connectedComponentMk (Sum.elim id Subtype.val x))
        fun _ _ ⟨p⟩ ↦ SimpleGraph.ConnectedComponent.sound (reachable_proj_of_walk_oddExtension p)
      invFun := fun C ↦ Quot.liftOn C (fun v ↦ (oddExtension G).connectedComponentMk (Sum.inl v))
        fun _ _ huv ↦ SimpleGraph.ConnectedComponent.sound
          (huv.map (oddExtensionEmbedding G).toHom)
      left_inv := fun K ↦ K.ind fun x ↦ by
        cases x with
        | inl _ => rfl
        | inr w =>
          have hadj : (oddExtension G).Adj (Sum.inl w.1) (Sum.inr w) := rfl
          exact SimpleGraph.ConnectedComponent.sound hadj.reachable
      right_inv := fun C ↦ C.ind fun _ ↦ rfl }

/-- Circuit rank of $G_{\mathrm{odd}}$: $\theta(G_{\mathrm{odd}}) = \theta(G)$. -/
theorem cyclomaticNumber_oddExtension (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] :
    (oddExtension G).cyclomaticNumber = G.cyclomaticNumber := by
  have h1 := (oddExtension G).cyclomaticNumber_add_card_verts
  have h2 := G.cyclomaticNumber_add_card_verts
  have hv := card_oddExtVert G
  have he := card_edgeFinset_oddExtension G
  have hc := card_connectedComponent_oddExtension G
  omega

private lemma not_inr_mem_edges_simpleCycle_oddExtension {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] (γ : SimpleGraph.SimpleCycle (oddExtension G))
    (w : { v : V // Even (G.degree v) }) {e : Sym2 (OddExtVert G)} (he : e ∈ γ.edges) :
    Sum.inr w ∉ e := by
  classical
  intro hmem
  have hcard2 := γ.card_edges_incident_of_mem ⟨e, he, hmem⟩
  have hsub : (γ.edges.filter fun e' ↦ Sum.inr w ∈ e') ⊆ {s(Sum.inr w, Sum.inl w.1)} := by
    intro e' he'
    rw [Finset.mem_filter] at he'
    have hadj_edge : e' ∈ (oddExtension G).edgeSet := γ.edges_subset_edgeSet he'.1
    induction e' using Sym2.ind with
    | _ a b =>
      have hab : (oddExtension G).Adj a b := hadj_edge
      rcases Sym2.mem_iff.mp he'.2 with rfl | rfl
      · cases b with
        | inl u => cases hab; exact Finset.mem_singleton_self _
        | inr _ => exact hab.elim
      · cases a with
        | inl u => cases hab; rw [Sym2.eq_swap]; exact Finset.mem_singleton_self _
        | inr _ => exact hab.elim
  have hle1 : (γ.edges.filter fun e' ↦ Sum.inr w ∈ e').card ≤ 1 :=
    (Finset.card_le_card hsub).trans (by rw [Finset.card_singleton])
  omega

private lemma exists_pullback_walk_oddExtension {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] {u v : V} (p : (oddExtension G).Walk (Sum.inl u) (Sum.inl v))
    (hno : ∀ e ∈ p.edges, ∀ w, Sum.inr w ∉ e) :
    ∃ q : G.Walk u v, q.map (oddExtensionEmbedding G).toHom = p := by
  suffices ∀ {x y : OddExtVert G} (p : (oddExtension G).Walk x y),
      (∀ e ∈ p.edges, ∀ w, Sum.inr w ∉ e) →
      ∀ (u v : V) (hx : x = Sum.inl u) (hy : y = Sum.inl v),
        ∃ q : G.Walk u v, q.map (oddExtensionEmbedding G).toHom = p.copy hx hy by
    exact this p hno u v rfl rfl
  intro x y p
  induction p with
  | nil =>
    intro _ u v hx hy
    have huv : u = v := Sum.inl_injective (hx.symm.trans hy)
    subst huv; subst hx
    exact ⟨SimpleGraph.Walk.nil, rfl⟩
  | @cons a b c hadj rest ih =>
    intro hno' u v hx hy
    subst hx; subst hy
    cases b with
    | inl u' =>
      have huu' : G.Adj u u' := hadj
      obtain ⟨q', hq'⟩ := ih (fun e he w ↦ hno' e (List.mem_cons_of_mem _ he) w) u' v rfl rfl
      exact ⟨SimpleGraph.Walk.cons huu' q', by simp [hq']⟩
    | inr w =>
      exact (hno' s(Sum.inl u, Sum.inr w) (by simp) w (Sym2.mem_mk_right _ _)).elim

/-- Preservation of the disjoint-odd-cycle packing number under the odd extension:
$\tau(G_{\mathrm{odd}}) = \tau(G)$. -/
theorem maxDisjointOddCycles_oddExtension (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] :
    maxDisjointOddCycles (oddExtension G) = maxDisjointOddCycles G := by
  classical
  apply le_antisymm
  · obtain ⟨T', hT', hT'card⟩ := exists_isDisjointOddCycleSet_card_eq (oddExtension G)
    have hsurj : ∀ γ' : SimpleGraph.SimpleCycle (oddExtension G),
        ∃ γ : SimpleGraph.SimpleCycle G, mapSimpleCycle (oddExtensionEmbedding G) γ = γ' := by
      intro γ'; obtain ⟨x, c, hc, rfl⟩ := γ'.exists_ofWalk_eq
      have hno : ∀ e ∈ c.edges, ∀ w, Sum.inr w ∉ e := fun e he w ↦
        not_inr_mem_edges_simpleCycle_oddExtension (SimpleGraph.SimpleCycle.ofWalk c hc) w he
      cases x with
      | inl u =>
        obtain ⟨q, hq⟩ := exists_pullback_walk_oddExtension c hno
        have hq_cyc : q.IsCycle :=
          SimpleGraph.Walk.IsCycle.of_map (f := (oddExtensionEmbedding G).toHom) (hq.symm ▸ hc)
        have h_edges : c.edges = q.edges.map (Sym2.map (oddExtensionEmbedding G).toHom) := by
          rw [← hq]; exact SimpleGraph.Walk.edges_map (oddExtensionEmbedding G).toHom q
        refine ⟨SimpleGraph.SimpleCycle.ofWalk q hq_cyc, SimpleGraph.SimpleCycle.ext ?_⟩
        ext e
        rw [edges_mapSimpleCycle, SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff, h_edges,
          Finset.mem_map, List.mem_map]
        simp only [SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff, Function.Embedding.sym2Map_apply]
        rfl
      | inr w =>
        cases c with
        | nil => exact (hc.ne_nil rfl).elim
        | @cons _ b _ _ _ =>
          exact (hno s(Sum.inr w, b) (by simp) w (Sym2.mem_mk_left _ _)).elim
    let T : Finset (SimpleGraph.SimpleCycle G) :=
      G.allSimpleCycles.filter fun γ ↦ mapSimpleCycle (oddExtensionEmbedding G) γ ∈ T'
    have hT : IsDisjointOddCycleSet G T := by
      rw [isDisjointOddCycleSet_iff] at hT' ⊢
      refine ⟨fun γ hγ ↦ ?_, fun γ₁ h₁ γ₂ h₂ hne ↦ ?_⟩
      · rw [← length_mapSimpleCycle (oddExtensionEmbedding G) γ]
        exact hT'.1 _ (Finset.mem_filter.mp hγ).2
      · have hdisj : Disjoint (mapSimpleCycle (oddExtensionEmbedding G) γ₁).edges
            (mapSimpleCycle (oddExtensionEmbedding G) γ₂).edges := hT'.2
          (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2
          fun hEq ↦ hne (mapSimpleCycle_injective (oddExtensionEmbedding G) hEq)
        rwa [edges_mapSimpleCycle, edges_mapSimpleCycle, finset_disjoint_map_iff] at hdisj
    have hcard_eq : T.card = T'.card :=
      Finset.card_bij (fun γ _ ↦ mapSimpleCycle (oddExtensionEmbedding G) γ)
        (fun _ hγ ↦ (Finset.mem_filter.mp hγ).2)
        (fun _ _ _ _ hEq ↦ mapSimpleCycle_injective (oddExtensionEmbedding G) hEq)
        fun γ' hγ' ↦ let ⟨γ, hγ⟩ := hsurj γ'
          ⟨γ, Finset.mem_filter.mpr ⟨G.mem_allSimpleCycles γ, hγ ▸ hγ'⟩, hγ⟩
    rw [← hT'card, ← hcard_eq]; exact card_le_maxDisjointOddCycles_of_isDisjointOddCycleSet hT
  · exact maxDisjointOddCycles_le_of_embedding (oddExtensionEmbedding G)

/-- For every binary graph matrix `binGraphMatrix G d t` and extending binary graph matrix
`binGraphMatrix (evenExtension G) d' t` with `∀ v, d' (Sum.inl v) = d v`,
$\text{2-}\eta_M(G) \le \text{2-}\eta_M(G_{\mathrm{even}}) + i(G)$ (Lemma 1.7(i)). -/
theorem twoNullity_binGraphMatrix_le_evenExtension (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] {d : V → ZMod 2} {d' : EvenExtVert G → ZMod 2}
    (hd : ∀ v : V, d' (Sum.inl v) = d v) (t : ZMod 2) :
    twoNullity (binGraphMatrix G d t) ≤
      twoNullity (binGraphMatrix (evenExtension G) d' t) + notEvenIndicator G := by
  rw [← card_notEvenSubtype]
  refine twoNullity_le_add_card_of_submatrix_inl ?_
  change (binGraphMatrix (evenExtension G) d' t).submatrix
    (evenExtensionEmbedding G) (evenExtensionEmbedding G) = binGraphMatrix G d t
  rw [binGraphMatrix_submatrix_embedding]; congr 1; exact funext hd

/-- Difference form over $\mathbb{Z}$ of `twoNullity_binGraphMatrix_le_evenExtension`. -/
theorem twoNullity_binGraphMatrix_sub_le_evenExtension_int (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] {d : V → ZMod 2} {d' : EvenExtVert G → ZMod 2}
    (hd : ∀ v : V, d' (Sum.inl v) = d v) (t : ZMod 2) :
    (twoNullity (binGraphMatrix G d t) : ℤ) - notEvenIndicator G ≤
      twoNullity (binGraphMatrix (evenExtension G) d' t) := by
  have := twoNullity_binGraphMatrix_le_evenExtension G hd t; omega

/-- For every binary graph matrix `binGraphMatrix G d t` and extending binary graph matrix
`binGraphMatrix (oddExtension G) d' t` with `∀ v, d' (Sum.inl v) = d v`,
$\text{2-}\eta_M(G) \le \text{2-}\eta_M(G_{\mathrm{odd}}) + \mathrm{v}_\mathrm{e}(G)$
(Lemma 1.7(v)). -/
theorem twoNullity_binGraphMatrix_le_oddExtension (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] {d : V → ZMod 2} {d' : OddExtVert G → ZMod 2}
    (hd : ∀ v : V, d' (Sum.inl v) = d v) (t : ZMod 2) :
    twoNullity (binGraphMatrix G d t) ≤
      twoNullity (binGraphMatrix (oddExtension G) d' t) + evenDegCount G := by
  rw [← card_evenDegSubtype]
  refine twoNullity_le_add_card_of_submatrix_inl ?_
  change (binGraphMatrix (oddExtension G) d' t).submatrix
    (oddExtensionEmbedding G) (oddExtensionEmbedding G) = binGraphMatrix G d t
  rw [binGraphMatrix_submatrix_embedding]; congr 1; exact funext hd

/-- Difference form over $\mathbb{Z}$ of `twoNullity_binGraphMatrix_le_oddExtension`. -/
theorem twoNullity_binGraphMatrix_sub_le_oddExtension_int (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] {d : V → ZMod 2} {d' : OddExtVert G → ZMod 2}
    (hd : ∀ v : V, d' (Sum.inl v) = d v) (t : ZMod 2) :
    (twoNullity (binGraphMatrix G d t) : ℤ) - evenDegCount G ≤
      twoNullity (binGraphMatrix (oddExtension G) d' t) := by
  have := twoNullity_binGraphMatrix_le_oddExtension G hd t; omega

/-- Principal-submatrix identity for constant-diagonal binary graph matrices on
$G_{\mathrm{even}}$. -/
theorem constDiagBinGraphMatrix_evenExtension_submatrix (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (d t : ZMod 2) :
    (constDiagBinGraphMatrix (evenExtension G) d t).submatrix Sum.inl Sum.inl =
      constDiagBinGraphMatrix G d t :=
  constDiagBinGraphMatrix_submatrix_embedding (evenExtensionEmbedding G) d t

/-- Principal-submatrix identity for constant-diagonal binary graph matrices on
$G_{\mathrm{odd}}$. -/
theorem constDiagBinGraphMatrix_oddExtension_submatrix (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (d t : ZMod 2) :
    (constDiagBinGraphMatrix (oddExtension G) d t).submatrix Sum.inl Sum.inl =
      constDiagBinGraphMatrix G d t :=
  constDiagBinGraphMatrix_submatrix_embedding (oddExtensionEmbedding G) d t

/-- For every constant-diagonal binary graph matrix $M = d I + t A$,
$\text{2-}\eta_M(G) \le \text{2-}\eta_M(G_{\mathrm{even}}) + i(G)$. -/
theorem twoNullity_constDiagBinGraphMatrix_le_evenExtension (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (d t : ZMod 2) :
    twoNullity (constDiagBinGraphMatrix G d t) ≤
      twoNullity (constDiagBinGraphMatrix (evenExtension G) d t) + notEvenIndicator G := by
  simpa [constDiagBinGraphMatrix_eq_binGraphMatrix] using
    twoNullity_binGraphMatrix_le_evenExtension G (fun _ ↦ rfl) t (d := fun _ ↦ d)

/-- Difference form over $\mathbb{Z}$ of the $2$-nullity bound for $G_{\mathrm{even}}$ on
constant-diagonal binary graph matrices. -/
theorem twoNullity_constDiagBinGraphMatrix_sub_le_evenExtension_int (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (d t : ZMod 2) :
    (twoNullity (constDiagBinGraphMatrix G d t) : ℤ) - notEvenIndicator G ≤
      twoNullity (constDiagBinGraphMatrix (evenExtension G) d t) := by
  have := twoNullity_constDiagBinGraphMatrix_le_evenExtension G d t; omega

/-- For every constant-diagonal binary graph matrix $M = d I + t A$,
$\text{2-}\eta_M(G) \le \text{2-}\eta_M(G_{\mathrm{odd}}) + \mathrm{v}_\mathrm{e}(G)$. -/
theorem twoNullity_constDiagBinGraphMatrix_le_oddExtension (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (d t : ZMod 2) :
    twoNullity (constDiagBinGraphMatrix G d t) ≤
      twoNullity (constDiagBinGraphMatrix (oddExtension G) d t) + evenDegCount G := by
  simpa [constDiagBinGraphMatrix_eq_binGraphMatrix] using
    twoNullity_binGraphMatrix_le_oddExtension G (fun _ ↦ rfl) t (d := fun _ ↦ d)

/-- Difference form over $\mathbb{Z}$ of the $2$-nullity bound for $G_{\mathrm{odd}}$ on
constant-diagonal binary graph matrices. -/
theorem twoNullity_constDiagBinGraphMatrix_sub_le_oddExtension_int (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (d t : ZMod 2) :
    (twoNullity (constDiagBinGraphMatrix G d t) : ℤ) - evenDegCount G ≤
      twoNullity (constDiagBinGraphMatrix (oddExtension G) d t) := by
  have := twoNullity_constDiagBinGraphMatrix_le_oddExtension G d t; omega

/-- Specialization of the $G_{\mathrm{even}}$ $2$-nullity inequality to $A(G)$. -/
theorem twoNullity_adjMatrix_le_evenExtension (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] :
    twoNullity (G.adjMatrix (ZMod 2)) ≤
      twoNullity ((evenExtension G).adjMatrix (ZMod 2)) + notEvenIndicator G := by
  classical
  simpa [constDiagBinGraphMatrix_zero_one] using
    twoNullity_constDiagBinGraphMatrix_le_evenExtension G 0 1

/-- Specialization of the $G_{\mathrm{even}}$ $2$-nullity inequality to $A(G) + I$. -/
theorem twoNullity_adjMatrix_add_one_le_evenExtension (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] :
    twoNullity (G.adjMatrix (ZMod 2) + 1) ≤
      twoNullity ((evenExtension G).adjMatrix (ZMod 2) + 1) + notEvenIndicator G := by
  simpa [constDiagBinGraphMatrix_one_one] using
    twoNullity_constDiagBinGraphMatrix_le_evenExtension G 1 1

/-- Specialization of the $G_{\mathrm{odd}}$ $2$-nullity inequality to $A(G)$. -/
theorem twoNullity_adjMatrix_le_oddExtension (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] :
    twoNullity (G.adjMatrix (ZMod 2)) ≤
      twoNullity ((oddExtension G).adjMatrix (ZMod 2)) + evenDegCount G := by
  simpa [constDiagBinGraphMatrix_zero_one] using
    twoNullity_constDiagBinGraphMatrix_le_oddExtension G 0 1

/-- Specialization of the $G_{\mathrm{odd}}$ $2$-nullity inequality to $A(G) + I$. -/
theorem twoNullity_adjMatrix_add_one_le_oddExtension (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] :
    twoNullity (G.adjMatrix (ZMod 2) + 1) ≤
      twoNullity ((oddExtension G).adjMatrix (ZMod 2) + 1) + evenDegCount G := by
  simpa [constDiagBinGraphMatrix_one_one] using
    twoNullity_constDiagBinGraphMatrix_le_oddExtension G 1 1

/-! #### Counterexamples for Ambient-Graph-Dependent Diagonals in Lemma 1.7 -/

/-- The $1$-regular simple graph $K_2 \sqcup K_2 \sqcup K_2$ on `Fin 3 × Fin 2` consisting of
three vertex-disjoint edges. -/
@[expose, nolint defsWithUnderscore] def threeDisjointEdges : SimpleGraph (Fin 3 × Fin 2) where
  Adj x y := x.1 = y.1 ∧ x.2 ≠ y.2
  symm := ⟨fun _ _ ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩⟩
  loopless := ⟨fun _ ⟨_, h2⟩ ↦ h2 rfl⟩

@[nolint defsWithUnderscore]
instance instDecidableRelThreeDisjointEdgesAdj : DecidableRel threeDisjointEdges.Adj :=
  fun x y ↦ inferInstanceAs (Decidable (x.1 = y.1 ∧ x.2 ≠ y.2))

private lemma degree_threeDisjointEdges (x : Fin 3 × Fin 2) :
    threeDisjointEdges.degree x = 1 := by revert x; decide

/-- `threeDisjointEdges` ($K_2 \sqcup K_2 \sqcup K_2$) is not an even graph. -/
theorem not_isEvenGraph_threeDisjointEdges : ¬IsEvenGraph threeDisjointEdges := fun h ↦ by
  have h0 := (isEvenGraph_iff _).mp h (0, 0)
  rw [degree_threeDisjointEdges] at h0; exact Nat.not_even_one h0

/-- The non-even indicator of `threeDisjointEdges` equals `1`. -/
@[simp]
theorem notEvenIndicator_threeDisjointEdges : notEvenIndicator threeDisjointEdges = 1 :=
  notEvenIndicator_eq_one_of_not_isEvenGraph not_isEvenGraph_threeDisjointEdges

private lemma twoNullity_eq_one_of_ker_iff_const {W : Type*} [Fintype W] (M : Matrix W W (ZMod 2))
    (u₀ : W) (hker : ∀ y : W → ZMod 2, y ∈ LinearMap.ker M.mulVecLin ↔ ∀ z : W, y z = y u₀) :
    twoNullity M = 1 := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let e : LinearMap.ker M.mulVecLin ≃ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun y ↦ y.1 u₀, invFun := fun c ↦ ⟨fun _ ↦ c, (hker _).mpr fun _ ↦ rfl⟩
      left_inv := fun y ↦ Subtype.ext <| funext fun z ↦ ((hker y.1).mp y.2 z).symm
      right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  rw [twoNullity_def, LinearEquiv.finrank_eq e, Module.finrank_self]

/-- The parity Laplacian of $K_2 \sqcup K_2 \sqcup K_2$ has $2$-nullity $3$. -/
theorem twoNullity_parityLapMatrix_threeDisjointEdges :
    twoNullity (parityLapMatrix threeDisjointEdges) = 3 := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hker : ∀ x : Fin 3 × Fin 2 → ZMod 2,
      x ∈ LinearMap.ker (parityLapMatrix threeDisjointEdges).mulVecLin ↔
        ∀ i : Fin 3, x (i, 0) = x (i, 1) := by
    intro x; rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, funext_iff]
    refine ⟨fun hx i ↦ ?_, fun hx ⟨i, b⟩ ↦ ?_⟩
    · have h0 := hx (i, 0)
      have hnb : threeDisjointEdges.neighborFinset (i, 0) = {(i, 1)} := by
        ext ⟨j, b⟩; fin_cases i <;> fin_cases j <;> fin_cases b <;> decide
      rwa [parityLapMatrix_def, SimpleGraph.lapMatrix_mulVec_apply', hnb, Finset.sum_singleton,
        Pi.zero_apply, sub_eq_zero] at h0
    · rw [parityLapMatrix_def, SimpleGraph.lapMatrix_mulVec_apply', Pi.zero_apply]
      refine Finset.sum_eq_zero fun ⟨j, c⟩ hj ↦ ?_
      rw [SimpleGraph.mem_neighborFinset] at hj; rcases hj with ⟨rfl, _⟩
      fin_cases b <;> fin_cases c <;> simp_all [hx i]
  let e : LinearMap.ker (parityLapMatrix threeDisjointEdges).mulVecLin ≃ₗ[ZMod 2]
      (Fin 3 → ZMod 2) :=
    { toFun := fun x i ↦ x.1 (i, 0), invFun := fun f ↦ ⟨fun p ↦ f p.1, (hker _).mpr fun _ ↦ rfl⟩
      left_inv := fun x ↦ Subtype.ext <| funext fun ⟨i, b⟩ ↦ by
        fin_cases b <;> [rfl; exact (hker x.1).mp x.2 i]
      right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  rw [twoNullity_def, LinearEquiv.finrank_eq e, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin]

/-- The parity Laplacian of $(K_2 \sqcup K_2 \sqcup K_2)_{\mathrm{even}}$ has $2$-nullity $1$. -/
theorem twoNullity_parityLapMatrix_evenExtension_threeDisjointEdges :
    twoNullity (parityLapMatrix (evenExtension threeDisjointEdges)) = 1 := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [parityLapMatrix_eq_adjMatrix_of_isEvenGraph (isEvenGraph_evenExtension threeDisjointEdges)]
  let u₀ : EvenExtVert threeDisjointEdges := Sum.inr ⟨(), not_isEvenGraph_threeDisjointEdges⟩
  refine twoNullity_eq_one_of_ker_iff_const _ u₀ fun y ↦ ?_
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, funext_iff]
  refine ⟨fun hy z ↦ ?_, fun hy z ↦ ?_⟩
  · cases z with
    | inl p =>
      rcases p with ⟨i, b⟩
      let b' : Fin 2 := b + 1
      have hrow := hy (Sum.inl (i, b'))
      have hnb : (evenExtension threeDisjointEdges).neighborFinset (Sum.inl (i, b')) =
          {Sum.inl (i, b), u₀} := by
        ext w; cases w with
        | inl q =>
          rcases q with ⟨j, c⟩
          simp only [SimpleGraph.mem_neighborFinset, evenExtension_adj_inl_inl, Finset.mem_insert,
            Finset.mem_singleton, Sum.inl.injEq, reduceCtorEq, or_false, u₀, b']
          fin_cases i <;> fin_cases j <;> fin_cases b <;> fin_cases c <;> decide
        | inr r =>
          obtain rfl : r = ⟨(), not_isEvenGraph_threeDisjointEdges⟩ := Subsingleton.elim _ _
          simp [u₀, degree_threeDisjointEdges (i, b')]
      rw [SimpleGraph.adjMatrix_mulVec_apply, Pi.zero_apply, hnb,
        Finset.sum_pair (by simp [u₀]), CharTwo.add_eq_zero] at hrow
      exact hrow
    | inr r =>
      obtain rfl : r = ⟨(), not_isEvenGraph_threeDisjointEdges⟩ := Subsingleton.elim _ _; rfl
  · rw [SimpleGraph.adjMatrix_mulVec_apply, Pi.zero_apply,
      Finset.sum_congr rfl fun w _ ↦ hy w, Finset.sum_const,
      SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul,
      ZMod.natCast_eq_zero_iff_even.mpr ((isEvenGraph_iff _).mp
        (isEvenGraph_evenExtension threeDisjointEdges) z), zero_mul]

/-- Genuine-carrier counterexample showing that the parity Laplacian $P(G) = \overbar{L}(G)$
violates $\text{2-}\eta_P(G) - i(G) \le \text{2-}\eta_P(G_{\mathrm{even}})$ on
$G = K_2 \sqcup K_2 \sqcup K_2$: here $3 - 1 = 2 > 1$. -/
theorem not_lem8_item_i_parityLapMatrix_threeDisjointEdges :
    ¬(twoNullity (parityLapMatrix threeDisjointEdges) -
        notEvenIndicator threeDisjointEdges ≤
      twoNullity (parityLapMatrix (evenExtension threeDisjointEdges))) := by
  rw [twoNullity_parityLapMatrix_threeDisjointEdges, notEvenIndicator_threeDisjointEdges,
    twoNullity_parityLapMatrix_evenExtension_threeDisjointEdges]; omega

/-- Ambient-graph-dependent binary graph matrix `(if IsOddGraph H then 1 else 0) • I` over
`ZMod 2`. -/
@[expose, nolint defsWithUnderscore]
def oddGraphIndicatorMatrix {W : Type*} (H : SimpleGraph W) [Fintype W] [DecidableEq W]
    [DecidableRel H.Adj] : Matrix W W (ZMod 2) :=
  binGraphMatrix H (fun _ ↦ if IsOddGraph H then 1 else 0) 0

/-- The $3$-vertex graph $K_2 \sqcup K_1$ on `Fin 3` with edge `{0, 1}` and isolated vertex `2`. -/
@[expose, nolint defsWithUnderscore] def edgePlusIsolated : SimpleGraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)
  symm := ⟨fun _ _ h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩)
    (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> exact absurd h (by decide)⟩

@[nolint defsWithUnderscore]
instance instDecidableRelEdgePlusIsolatedAdj : DecidableRel edgePlusIsolated.Adj := by
  intro u v; dsimp only [edgePlusIsolated]; infer_instance

/-- Genuine-carrier counterexample showing that an ambient-graph-dependent binary graph matrix
(`oddGraphIndicatorMatrix`) can violate Lemma 1.7(v) on $G = K_2 \sqcup K_1$: here
$\text{2-}\eta_M(G) = 3$, $\mathrm{v}_\mathrm{e}(G) = 1$, and
$\text{2-}\eta_M(G_{\mathrm{odd}}) = 0$. -/
theorem not_lem8_item_v_oddGraphIndicatorMatrix_edgePlusIsolated :
    ¬(twoNullity (oddGraphIndicatorMatrix edgePlusIsolated) - evenDegCount edgePlusIsolated ≤
      twoNullity (oddGraphIndicatorMatrix (oddExtension edgePlusIsolated))) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hnot : ¬IsOddGraph edgePlusIsolated := fun h ↦
    Nat.not_odd_zero ((by decide : edgePlusIsolated.degree 2 = 0) ▸ (isOddGraph_iff _).mp h 2)
  have hev : evenDegCount edgePlusIsolated = 1 := by
    rw [evenDegCount_def, show (Finset.univ.filter fun v : Fin 3 ↦
      Even (edgePlusIsolated.degree v)) = {2} by ext v; fin_cases v <;> decide,
      Finset.card_singleton]
  have hmG : oddGraphIndicatorMatrix edgePlusIsolated = 0 := by
    ext u v; simp only [oddGraphIndicatorMatrix, binGraphMatrix_apply, zero_mul, add_zero,
      Matrix.diagonal_apply, Matrix.zero_apply]
    split_ifs <;> simp_all
  have hmExt : oddGraphIndicatorMatrix (oddExtension edgePlusIsolated) = 1 := by
    have hodd := isOddGraph_oddExtension edgePlusIsolated
    ext u v; simp only [oddGraphIndicatorMatrix, binGraphMatrix_apply, zero_mul, add_zero,
      Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs <;> simp_all
  have h0 : twoNullity (0 : Matrix (Fin 3) (Fin 3) (ZMod 2)) = 3 := by
    rw [twoNullity_def, show (0 : Matrix (Fin 3) (Fin 3) (ZMod 2)).mulVecLin = 0 by ext x i; simp,
      LinearMap.ker_zero, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have h1 : twoNullity (1 : Matrix (OddExtVert edgePlusIsolated) (OddExtVert edgePlusIsolated)
      (ZMod 2)) = 0 := by
    rw [twoNullity_def, show (1 : Matrix _ _ (ZMod 2)).mulVecLin = LinearMap.id by ext x i; simp,
      LinearMap.ker_id, finrank_bot]
  rw [hmG, hmExt, h0, h1, hev]; omega

end ExtensionParameters

/-! ### 4. General $2$-Nullity Bounds and Main Eigenvalue Multiplicity Bounds -/

section MainBounds

variable {V : Type*}

/-- General binary adjacency $2$-nullity bound for every finite simple graph `G`:
$\text{2-}\eta_A(G) \le \theta(G) - \tau(G) + \mathrm{v}_\mathrm{o}(G) + 2\mathrm{c}_\mathrm{e}(G)
- \mathrm{c}(G) + 2 i(G)$. -/
theorem twoNullity_adjMatrix_le (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    twoNullity (G.adjMatrix (ZMod 2)) ≤
      G.cyclomaticNumber - maxDisjointOddCycles G + oddDegCount G + 2 * evenCompCount G -
        Nat.card G.ConnectedComponent + 2 * notEvenIndicator G := by
  have h1 := twoNullity_adjMatrix_le_evenExtension G
  have h2 := twoNullity_adjMatrix_le_of_isEvenGraph (isEvenGraph_evenExtension G)
  have hθ := cyclomaticNumber_evenExtension G
  have hc := card_connectedComponent_evenExtension G
  have hτ := maxDisjointOddCycles_le_evenExtension G
  have hτ_le := maxDisjointOddCycles_le_cyclomaticNumber G
  have hτ_ext_le := maxDisjointOddCycles_le_cyclomaticNumber (evenExtension G)
  have hcomp_le := card_connectedComponent_le_oddDegCount_add_evenCompCount G
  omega

/-- Exact integer-cast identity confirming zero natural-number subtraction truncation in the
right-hand side of `twoNullity_adjMatrix_le`. -/
theorem adjMatrix_bound_rhs_intCast_eq (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    ((G.cyclomaticNumber - maxDisjointOddCycles G + oddDegCount G + 2 * evenCompCount G -
        Nat.card G.ConnectedComponent + 2 * notEvenIndicator G : ℕ) : ℤ) =
      (G.cyclomaticNumber : ℤ) - maxDisjointOddCycles G + oddDegCount G + 2 * evenCompCount G -
        Nat.card G.ConnectedComponent + 2 * notEvenIndicator G := by
  have hτ_le := maxDisjointOddCycles_le_cyclomaticNumber G
  have hcomp_le := card_connectedComponent_le_oddDegCount_add_evenCompCount G
  omega

/-- Integer form of the general binary adjacency $2$-nullity bound. -/
theorem twoNullity_adjMatrix_le_int (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    (twoNullity (G.adjMatrix (ZMod 2)) : ℤ) ≤
      (G.cyclomaticNumber : ℤ) - maxDisjointOddCycles G + oddDegCount G + 2 * evenCompCount G -
        Nat.card G.ConnectedComponent + 2 * notEvenIndicator G := by
  rw [← adjMatrix_bound_rhs_intCast_eq]
  exact Int.ofNat_le.mpr (twoNullity_adjMatrix_le G)

/-- General $2$-nullity bound for $A(G) + I$ on every finite simple graph `G`:
$\text{2-}\eta_{A + I}(G) \le \theta(G) - \tau(G) + \mathrm{v}_\mathrm{e}(G) + \mathrm{c}(G)$. -/
theorem twoNullity_adjMatrix_add_one_le (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] :
    twoNullity (G.adjMatrix (ZMod 2) + 1) ≤
      G.cyclomaticNumber - maxDisjointOddCycles G + evenDegCount G +
        Nat.card G.ConnectedComponent := by
  have h1 := twoNullity_adjMatrix_add_one_le_oddExtension G
  have h2 := twoNullity_adjMatrix_add_one_le_of_isOddGraph (isOddGraph_oddExtension G)
  rw [cyclomaticNumber_oddExtension, maxDisjointOddCycles_oddExtension,
    card_connectedComponent_oddExtension] at h2
  omega

/-- Closed-neighborhood matrix form of `twoNullity_adjMatrix_add_one_le`. -/
theorem twoNullity_neighborhoodMatrix_le (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] :
    twoNullity (neighborhoodMatrix G (ZMod 2)) ≤
      G.cyclomaticNumber - maxDisjointOddCycles G + evenDegCount G +
        Nat.card G.ConnectedComponent := by
  rw [neighborhoodMatrix_def, add_comm]
  exact twoNullity_adjMatrix_add_one_le G

/-- Integer form of the $2$-nullity bound for $A(G) + I$ with zero subtraction truncation. -/
theorem twoNullity_adjMatrix_add_one_le_int (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] :
    (twoNullity (G.adjMatrix (ZMod 2) + 1) : ℤ) ≤
      (G.cyclomaticNumber : ℤ) - maxDisjointOddCycles G + evenDegCount G +
        Nat.card G.ConnectedComponent := by
  have := twoNullity_adjMatrix_add_one_le G
  have := maxDisjointOddCycles_le_cyclomaticNumber G; omega

/-! #### Counterexample to the Subscript Slip on $K_2$ -/

/-- On $K_2$, the closed-neighborhood matrix $A(K_2) + I$ over $\mathbb{F}_2$ has $2$-nullity
$1$. -/
theorem twoNullity_adjMatrix_add_one_top_fin2 :
    twoNullity ((⊤ : SimpleGraph (Fin 2)).adjMatrix (ZMod 2) + 1) = 1 := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine twoNullity_eq_one_of_ker_iff_const _ 0 fun x ↦ ?_
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, funext_iff]
  refine ⟨fun hx i ↦ ?_, fun hx i ↦ ?_⟩
  · fin_cases i
    · rfl
    · have h0 := hx 0
      simp only [Matrix.add_mulVec, Matrix.one_mulVec, SimpleGraph.adjMatrix_mulVec_apply,
        Pi.add_apply, Pi.zero_apply,
        show (⊤ : SimpleGraph (Fin 2)).neighborFinset 0 = {1} by decide, Finset.sum_singleton,
        CharTwo.add_eq_zero] at h0
      dsimp; exact h0
  · simp only [Matrix.add_mulVec, Matrix.one_mulVec, SimpleGraph.adjMatrix_mulVec_apply,
      Pi.add_apply, Pi.zero_apply,
      show ∀ j : Fin 2, (⊤ : SimpleGraph (Fin 2)).neighborFinset j = {j + 1} by decide,
      Finset.sum_singleton]
    fin_cases i <;> dsimp <;> simp [hx 1, CharTwo.add_self_eq_zero]

/-- On $K_2$, $\text{2-}\eta_A((K_2)_{\mathrm{odd}}) + \mathrm{v}_\mathrm{e}(K_2) = 0$. -/
theorem twoNullity_adjMatrix_oddExtension_add_evenDegCount_top_fin2 :
    twoNullity ((oddExtension (⊤ : SimpleGraph (Fin 2))).adjMatrix (ZMod 2)) +
      evenDegCount (⊤ : SimpleGraph (Fin 2)) = 0 := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hodd : IsOddGraph (⊤ : SimpleGraph (Fin 2)) := (isOddGraph_iff _).mpr fun i ↦ by
    rw [show (⊤ : SimpleGraph (Fin 2)).degree i = 1 by revert i; decide]; exact odd_one
  have hev0 : evenDegCount (⊤ : SimpleGraph (Fin 2)) = 0 := (evenDegCount_eq_zero_iff _).mpr hodd
  have hker_bot :
      LinearMap.ker ((oddExtension (⊤ : SimpleGraph (Fin 2))).adjMatrix (ZMod 2)).mulVecLin =
        ⊥ := by
    rw [eq_bot_iff]; intro y hy
    rw [Submodule.mem_bot]; rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hy
    ext z; cases z with
    | inl i =>
      have hj := congrFun hy (Sum.inl (i + 1))
      have hnb : (oddExtension (⊤ : SimpleGraph (Fin 2))).neighborFinset (Sum.inl (i + 1)) =
          {Sum.inl i} := by
        ext w; cases w with
        | inl k =>
          simp only [SimpleGraph.mem_neighborFinset, oddExtension_adj_inl_inl,
            Finset.mem_singleton, Sum.inl.injEq]
          fin_cases i <;> fin_cases k <;> decide
        | inr q => exact (Nat.not_even_iff_odd.mpr ((isOddGraph_iff _).mp hodd q.1) q.2).elim
      rwa [SimpleGraph.adjMatrix_mulVec_apply, Pi.zero_apply, hnb, Finset.sum_singleton] at hj
    | inr q => exact (Nat.not_even_iff_odd.mpr ((isOddGraph_iff _).mp hodd q.1) q.2).elim
  rw [hev0, add_zero, twoNullity_def, hker_bot, finrank_bot]

/-- Counterexample on $G = K_2$ showing that $\text{2-}\eta_{A + I}(G) \le
\text{2-}\eta_A(G_{\mathrm{odd}}) + \mathrm{v}_\mathrm{e}(G)$ fails (whereas replacing subscript
$A$ on the right-hand side by $A + I$ holds by `twoNullity_adjMatrix_add_one_le_oddExtension`). -/
theorem not_proof_line251_adjMatrix_oddExtension_fin2 :
    ¬(twoNullity ((⊤ : SimpleGraph (Fin 2)).adjMatrix (ZMod 2) + 1) ≤
      twoNullity ((oddExtension (⊤ : SimpleGraph (Fin 2))).adjMatrix (ZMod 2)) +
        evenDegCount (⊤ : SimpleGraph (Fin 2))) := by
  rw [twoNullity_adjMatrix_add_one_top_fin2,
    twoNullity_adjMatrix_oddExtension_add_evenDegCount_top_fin2]; omega

/-! #### Parity-Laplacian Shift $P(G) + I$ and Main Multiplicity Bounds -/

section WithDecidableEq

variable [Fintype V] [DecidableEq V]

/-- Since $\beta(G) + \mathrm{c}(G) = \text{2-}\eta_P(G) \le \mathrm{v}(G)$, the sum of the
bicycle dimension and component count never exceeds the vertex count. -/
theorem bicycleDim_add_card_connectedComponent_le_card_verts (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    bicycleDim G + Nat.card G.ConnectedComponent ≤ Fintype.card V := by
  rw [← twoNullity_parityLapMatrix G]
  have := twoRank_add_twoNullity (parityLapMatrix G); omega

/-- Over $\mathbb{F}_2$, $\ker(P(G) + I) \le \mathrm{im}(P(G))$ because $(P(G) + I) x = 0$ is
equivalent to $P(G) x = x$. -/
theorem ker_parityLapMatrix_add_one_le_range_parityLapMatrix (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    LinearMap.ker (parityLapMatrix G + 1).mulVecLin ≤
      LinearMap.range (parityLapMatrix G).mulVecLin := by
  intro x hx
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.add_mulVec, Matrix.one_mulVec] at hx
  refine ⟨x, ?_⟩
  rw [Matrix.mulVecLin_apply]; ext v
  have hv := congrFun hx v
  rwa [Pi.add_apply, Pi.zero_apply, CharTwo.add_eq_zero] at hv

/-- Upper bound on the $2$-nullity of $P(G) + I$:
$\text{2-}\eta_{P + I}(G) \le \mathrm{v}(G) - \beta(G) - \mathrm{c}(G)$. -/
theorem twoNullity_parityLapMatrix_add_one_le (G : SimpleGraph V) [DecidableRel G.Adj] :
    twoNullity (parityLapMatrix G + 1) ≤
      Fintype.card V - bicycleDim G - Nat.card G.ConnectedComponent := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hmono := Submodule.finrank_mono (ker_parityLapMatrix_add_one_le_range_parityLapMatrix G)
  rw [← twoNullity_def, ← Matrix.rank, ← twoRank_def] at hmono
  have hrn := twoRank_add_twoNullity (parityLapMatrix G)
  rw [twoNullity_parityLapMatrix] at hrn; omega

/-- Non-truncating integer form of `twoNullity_parityLapMatrix_add_one_le`. -/
theorem twoNullity_parityLapMatrix_add_one_le_int (G : SimpleGraph V) [DecidableRel G.Adj] :
    (twoNullity (parityLapMatrix G + 1) : ℤ) ≤
      (Fintype.card V : ℤ) - bicycleDim G - Nat.card G.ConnectedComponent := by
  have := twoNullity_parityLapMatrix_add_one_le G
  have := bicycleDim_add_card_connectedComponent_le_card_verts G; omega

/-- Main adjacency multiplicity bound for even integer eigenvalues: if $k \in \mathbb{Z}$ is even,
then $m_A(G, k) \le \theta(G) - \tau(G) + \mathrm{v}_\mathrm{o}(G) + 2\mathrm{c}_\mathrm{e}(G) -
\mathrm{c}(G) + 2 i(G)$. -/
theorem eigMultiplicity_adjMatrix_le_of_even (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℤ}
    (hk : Even k) :
    eigMultiplicity (G.adjMatrix ℝ) (k : ℝ) ≤
      G.cyclomaticNumber - maxDisjointOddCycles G + oddDegCount G + 2 * evenCompCount G -
        Nat.card G.ConnectedComponent + 2 * notEvenIndicator G := by
  have h1 := IsGraphMatrix.eigMultiplicity_le_twoNullity_of_even
    (realCastMatrix_adjMatrix G ▸ isGraphMatrix_adjMatrix G) hk
  rw [realCastMatrix_adjMatrix, modTwoMatrix_adjMatrix] at h1
  exact h1.trans (twoNullity_adjMatrix_le G)

/-- Non-truncating integer form of `eigMultiplicity_adjMatrix_le_of_even`. -/
theorem eigMultiplicity_adjMatrix_le_of_even_int (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℤ}
    (hk : Even k) :
    (eigMultiplicity (G.adjMatrix ℝ) (k : ℝ) : ℤ) ≤
      (G.cyclomaticNumber : ℤ) - maxDisjointOddCycles G + oddDegCount G + 2 * evenCompCount G -
        Nat.card G.ConnectedComponent + 2 * notEvenIndicator G := by
  rw [← adjMatrix_bound_rhs_intCast_eq]
  exact Int.ofNat_le.mpr (eigMultiplicity_adjMatrix_le_of_even G hk)

/-- For an even graph `G` and any even integer $k$, $m_A(G, k) \le \theta(G) - \tau(G) +
\mathrm{c}(G)$. -/
theorem eigMultiplicity_adjMatrix_le_of_isEvenGraph_of_even {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG_even : IsEvenGraph G) {k : ℤ} (hk : Even k) :
    eigMultiplicity (G.adjMatrix ℝ) (k : ℝ) ≤
      G.cyclomaticNumber - maxDisjointOddCycles G + Nat.card G.ConnectedComponent := by
  have h := eigMultiplicity_adjMatrix_le_of_even G hk
  rw [(oddDegCount_eq_zero_iff G).mpr hG_even, evenCompCount_eq_of_isEvenGraph hG_even,
    notEvenIndicator_eq_zero_of_isEvenGraph hG_even] at h; omega

/-- Main adjacency multiplicity bound for odd integer eigenvalues: if $k \in \mathbb{Z}$ is odd,
then $m_A(G, k) \le \theta(G) - \tau(G) + \mathrm{v}_\mathrm{e}(G) + \mathrm{c}(G)$. -/
theorem eigMultiplicity_adjMatrix_le_of_odd (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℤ}
    (hk : Odd k) :
    eigMultiplicity (G.adjMatrix ℝ) (k : ℝ) ≤
      G.cyclomaticNumber - maxDisjointOddCycles G + evenDegCount G +
        Nat.card G.ConnectedComponent := by
  have h1 := IsGraphMatrix.eigMultiplicity_le_twoNullity_add_one_of_odd
    (realCastMatrix_adjMatrix G ▸ isGraphMatrix_adjMatrix G) hk
  rw [realCastMatrix_adjMatrix, modTwoMatrix_adjMatrix] at h1
  exact h1.trans (twoNullity_adjMatrix_add_one_le G)

/-- Non-truncating integer form of `eigMultiplicity_adjMatrix_le_of_odd`. -/
theorem eigMultiplicity_adjMatrix_le_of_odd_int (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℤ}
    (hk : Odd k) :
    (eigMultiplicity (G.adjMatrix ℝ) (k : ℝ) : ℤ) ≤
      (G.cyclomaticNumber : ℤ) - maxDisjointOddCycles G + evenDegCount G +
        Nat.card G.ConnectedComponent := by
  have := eigMultiplicity_adjMatrix_le_of_odd G hk
  have := maxDisjointOddCycles_le_cyclomaticNumber G; omega

/-- Main Laplacian multiplicity bound for even integer eigenvalues: if $k \in \mathbb{Z}$ is even,
then $m_L(G, k) \le \theta(G) - \tau(G) + \mathrm{c}(G)$. -/
theorem eigMultiplicity_lapMatrix_le_of_even (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℤ}
    (hk : Even k) :
    eigMultiplicity (G.lapMatrix ℝ) (k : ℝ) ≤
      G.cyclomaticNumber - maxDisjointOddCycles G + Nat.card G.ConnectedComponent := by
  have h1 := IsGraphMatrix.eigMultiplicity_le_twoNullity_of_even
    (realCastMatrix_lapMatrix G ▸ isGraphMatrix_lapMatrix G) hk
  rw [realCastMatrix_lapMatrix, ← parityLapMatrix_eq_modTwo_lapMatrix] at h1
  exact h1.trans (twoNullity_parityLapMatrix_le G)

/-- Non-truncating integer form of `eigMultiplicity_lapMatrix_le_of_even`. -/
theorem eigMultiplicity_lapMatrix_le_of_even_int (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℤ}
    (hk : Even k) :
    (eigMultiplicity (G.lapMatrix ℝ) (k : ℝ) : ℤ) ≤
      (G.cyclomaticNumber : ℤ) - maxDisjointOddCycles G + Nat.card G.ConnectedComponent := by
  have := eigMultiplicity_lapMatrix_le_of_even G hk
  have := maxDisjointOddCycles_le_cyclomaticNumber G; omega

/-- Main signless-Laplacian multiplicity bound for even integer eigenvalues: if $k \in \mathbb{Z}$
is even, then $m_Q(G, k) \le \theta(G) - \tau(G) + \mathrm{c}(G)$. -/
theorem eigMultiplicity_signlessLapMatrix_le_of_even (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℤ} (hk : Even k) :
    eigMultiplicity (G.signlessLapMatrix ℝ) (k : ℝ) ≤
      G.cyclomaticNumber - maxDisjointOddCycles G + Nat.card G.ConnectedComponent := by
  have h1 := IsGraphMatrix.eigMultiplicity_le_twoNullity_of_even
    (realCastMatrix_signlessLapMatrix G ▸ isGraphMatrix_signlessLapMatrix G) hk
  rw [realCastMatrix_signlessLapMatrix, ← parityLapMatrix_eq_modTwo_signlessLapMatrix] at h1
  exact h1.trans (twoNullity_parityLapMatrix_le G)

/-- Non-truncating integer form of `eigMultiplicity_signlessLapMatrix_le_of_even`. -/
theorem eigMultiplicity_signlessLapMatrix_le_of_even_int (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℤ} (hk : Even k) :
    (eigMultiplicity (G.signlessLapMatrix ℝ) (k : ℝ) : ℤ) ≤
      (G.cyclomaticNumber : ℤ) - maxDisjointOddCycles G + Nat.card G.ConnectedComponent := by
  have := eigMultiplicity_signlessLapMatrix_le_of_even G hk
  have := maxDisjointOddCycles_le_cyclomaticNumber G; omega

/-- Main Laplacian multiplicity bound for odd integer eigenvalues: if $k \in \mathbb{Z}$ is odd,
then $m_L(G, k) \le \mathrm{v}(G) - \beta(G) - \mathrm{c}(G)$. -/
theorem eigMultiplicity_lapMatrix_le_of_odd (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℤ}
    (hk : Odd k) :
    eigMultiplicity (G.lapMatrix ℝ) (k : ℝ) ≤
      Fintype.card V - bicycleDim G - Nat.card G.ConnectedComponent := by
  have h1 := IsGraphMatrix.eigMultiplicity_le_twoNullity_add_one_of_odd
    (realCastMatrix_lapMatrix G ▸ isGraphMatrix_lapMatrix G) hk
  rw [realCastMatrix_lapMatrix, ← parityLapMatrix_eq_modTwo_lapMatrix] at h1
  exact h1.trans (twoNullity_parityLapMatrix_add_one_le G)

/-- Non-truncating integer form of `eigMultiplicity_lapMatrix_le_of_odd`. -/
theorem eigMultiplicity_lapMatrix_le_of_odd_int (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℤ}
    (hk : Odd k) :
    (eigMultiplicity (G.lapMatrix ℝ) (k : ℝ) : ℤ) ≤
      (Fintype.card V : ℤ) - bicycleDim G - Nat.card G.ConnectedComponent := by
  have := eigMultiplicity_lapMatrix_le_of_odd G hk
  have := bicycleDim_add_card_connectedComponent_le_card_verts G; omega

/-- Main signless-Laplacian multiplicity bound for odd integer eigenvalues: if $k \in \mathbb{Z}$
is odd, then $m_Q(G, k) \le \mathrm{v}(G) - \beta(G) - \mathrm{c}(G)$. -/
theorem eigMultiplicity_signlessLapMatrix_le_of_odd (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℤ} (hk : Odd k) :
    eigMultiplicity (G.signlessLapMatrix ℝ) (k : ℝ) ≤
      Fintype.card V - bicycleDim G - Nat.card G.ConnectedComponent := by
  have h1 := IsGraphMatrix.eigMultiplicity_le_twoNullity_add_one_of_odd
    (realCastMatrix_signlessLapMatrix G ▸ isGraphMatrix_signlessLapMatrix G) hk
  rw [realCastMatrix_signlessLapMatrix, ← parityLapMatrix_eq_modTwo_signlessLapMatrix] at h1
  exact h1.trans (twoNullity_parityLapMatrix_add_one_le G)

/-- Non-truncating integer form of `eigMultiplicity_signlessLapMatrix_le_of_odd`. -/
theorem eigMultiplicity_signlessLapMatrix_le_of_odd_int (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℤ} (hk : Odd k) :
    (eigMultiplicity (G.signlessLapMatrix ℝ) (k : ℝ) : ℤ) ≤
      (Fintype.card V : ℤ) - bicycleDim G - Nat.card G.ConnectedComponent := by
  have := eigMultiplicity_signlessLapMatrix_le_of_odd G hk
  have := bicycleDim_add_card_connectedComponent_le_card_verts G; omega

end WithDecidableEq

end MainBounds

end Papers.arxiv_2212_11643

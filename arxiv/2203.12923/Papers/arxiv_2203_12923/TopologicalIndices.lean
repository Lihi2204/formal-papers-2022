module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jia-Bao Liu, Jiao-Jiao Gu, Kang Wang, "The
   expected values and limiting behaviours for the Gutman index, Schultz index, multiplicative
   degree-Kirchhoff index and additive degree-kirchhoff index of a random cyclooctane chain",
   arXiv:2203.12923, https://arxiv.org/abs/2203.12923. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ElectricalNetwork.Kemeny
public import PaperLib.Combinatorics.SimpleGraph.WienerIndex
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import Mathlib.LinearAlgebra.Dimension.Constructions
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Topological Indices, Normalized-Laplacian Spectrum, Bridge Attachment, and Octagon Base Values

This module formalizes the graph-theoretic topological indices and structural building blocks for
arXiv:2203.12923v1 under standard Lean axioms:

1. **Distance- and resistance-based topological indices**: the binary-operation weighted Wiener
   index `weightedWienerIndex`, the Gutman index `gutmanIndex`, the Schultz index `schultzIndex`,
   the Kirchhoff index `kirchhoffIndex`, the multiplicative degree-Kirchhoff index
   `mulDegreeKirchhoffIndex`, and the additive degree-Kirchhoff index `addDegreeKirchhoffIndex`,
   together with degree-sum forms, unordered-pair (`Sym2`) representations, nonnegativity, and
   graph-isomorphism invariance.
2. **Chen–Zhang normalized-Laplacian spectral formula**: the ascending normalized-Laplacian
   eigenvalues `normLapEigenvalue` of a finite simple graph, monotonicity, vanishing of the lowest
   eigenvalue and strict positivity of all higher eigenvalues on connected graphs, and the spectral
   identity expressing `mulDegreeKirchhoffIndex` via reciprocal nonzero normalized-Laplacian
   eigenvalues.
3. **Cut-edge (bridge) graph attachment**: the disjoint-union single-bridge attachment
   `bridgeAttach G H u w` on `V ⊕ W`, decidability, connectivity, vertex degrees and edge counts,
   and exact additivity of shortest-path distances and effective resistances across the bridge.
4. **Octagon (`SimpleGraph.cycleGraph 8`) geometry and base indices**: connectivity, 2-regularity,
   dihedral automorphisms, exact shortest-path distances, exact effective resistances via explicit
   unit equilibrium potentials, vertex-rooted sums, exact base values of all five indices on
   `SimpleGraph.cycleGraph 8`, and one-step octagon bridge-attachment recurrences.

## Main declarations

* **Topological indices**: `weightedWienerIndex`, `weightedWienerIndex_one_mul_eq_wienerIndex`,
  `gutmanIndex`, `schultzIndex`, `kirchhoffIndex`, `mulDegreeKirchhoffIndex`,
  `addDegreeKirchhoffIndex`, degree-sum and `Sym2` unordered-pair rewrites, nonnegativity, and
  `gutmanIndex_iso`, `schultzIndex_iso`, `kirchhoffIndex_iso`, `mulDegreeKirchhoffIndex_iso`,
  `addDegreeKirchhoffIndex_iso`.
* **Normalized-Laplacian spectrum**: `normLapEigenvalue`, `normLapEigenvalue_mono`,
  `normLapEigenvalue_zero`, `normLapEigenvalue_pos_of_pos`,
  `mulDegreeKirchhoffIndex_eq_two_mul_card_edges_mul_sum_inv`.
* **Bridge attachment**: `bridgeAttach`, `connected_bridgeAttach`,
  `ncard_neighborSet_bridgeAttach_inl`, `ncard_neighborSet_bridgeAttach_inr`,
  `degree_bridgeAttach_inl`, `degree_bridgeAttach_inr`, `card_edgeFinset_bridgeAttach`,
  `dist_bridgeAttach_inl`, `dist_bridgeAttach_inr`, `dist_bridgeAttach_inl_inr`,
  `effectiveResistance_bridgeAttach_inl`, `effectiveResistance_bridgeAttach_inr`,
  `effectiveResistance_bridgeAttach_inl_inr`.
* **Octagon (`SimpleGraph.cycleGraph 8`)**: `connected_cycleGraph_eight`,
  `degree_cycleGraph_eight`, `cycleGraphEightRotIso`, `cycleGraphEightNegIso`,
  `dist_cycleGraph_eight_zero`, `effectiveResistance_cycleGraph_eight_zero`,
  `gutmanIndex_cycleGraph_eight`, `schultzIndex_cycleGraph_eight`,
  `kirchhoffIndex_cycleGraph_eight`, `mulDegreeKirchhoffIndex_cycleGraph_eight`,
  `addDegreeKirchhoffIndex_cycleGraph_eight`, and one-step octagon attachment identities.

## Source correspondence

* Section 1 (`Manuscript.tex`, lines 96–142):
  * Eq. (1.1): `weightedWienerIndex`, `weightedWienerIndex_one_mul_eq_wienerIndex`.
  * Eq. (1.2): `gutmanIndex`, `gutmanIndex_eq_weightedWienerIndex`, `gutmanIndex_eq_sum_sym2`.
  * Eq. (1.3): `schultzIndex`, `schultzIndex_eq_weightedWienerIndex`, `schultzIndex_eq_sum_sym2`.
  * Kirchhoff index (line 124): `kirchhoffIndex`, `kirchhoffIndex_eq_sum_sym2`.
  * Eq. (1.4): `mulDegreeKirchhoffIndex`, `mulDegreeKirchhoffIndex_eq_sum_sym2`,
    `mulDegreeKirchhoffIndex_eq_two_mul_card_edges_mul_sum_inv`.
  * Eq. (1.5): `addDegreeKirchhoffIndex`, `addDegreeKirchhoffIndex_eq_sum_sym2`.
* Sections 2–4 structural identities (Eqs. (2.7)–(2.9), (2.12)–(2.13), (4.20)–(4.22), (4.24)):
  `bridgeAttach` distance/resistance additivity, `SimpleGraph.cycleGraph 8` base evaluations, and
  one-step octagon bridge-attachment formulas.

## Formalization Notes

None.
-/

public section

open scoped Finset
open ElectricalNetwork

namespace Papers.arxiv_2203_12923

/-! ### 1. Graph Topological Indices -/

section TopologicalIndices

variable {V W : Type*}

private lemma half_double_sum_eq_sum_sym2 [Fintype V] [DecidableEq V]
    (f : V → V → ℝ) (hsymm : ∀ u v, f u v = f v u) (hdiag : ∀ u, f u u = 0) :
    (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, f u v =
      ∑ e ∈ (Finset.univ : Finset (Sym2 V)).filter (fun e ↦ ¬ e.IsDiag),
        Sym2.lift ⟨f, hsymm⟩ e := by
  have hoff : ∑ u : V, ∑ v : V, f u v =
      ∑ p ∈ (Finset.univ : Finset (V × V)).filter (fun p ↦ p.1 ≠ p.2), f p.1 p.2 := by
    rw [← Fintype.sum_prod_type', Finset.sum_filter]
    refine Finset.sum_congr rfl fun ⟨u, v⟩ _ ↦ ?_
    by_cases huv : u = v
    · subst huv; simp [hdiag]
    · simp [huv]
  have hmaps : ∀ p ∈ (Finset.univ : Finset (V × V)).filter (fun p ↦ p.1 ≠ p.2),
      s(p.1, p.2) ∈ (Finset.univ : Finset (Sym2 V)).filter (fun e ↦ ¬ e.IsDiag) := by
    intro ⟨u, v⟩ hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Sym2.mk_isDiag_iff.not.mpr (Finset.mem_filter.mp hp).2⟩
  have hfib : ∑ p ∈ (Finset.univ : Finset (V × V)).filter (fun p ↦ p.1 ≠ p.2), f p.1 p.2 =
      2 * ∑ e ∈ (Finset.univ : Finset (Sym2 V)).filter (fun e ↦ ¬ e.IsDiag),
        Sym2.lift ⟨f, hsymm⟩ e := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    induction e using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := Sym2.mk_isDiag_iff.not.mp (Finset.mem_filter.mp he).2
      have hset : ((Finset.univ : Finset (V × V)).filter (fun p ↦ p.1 ≠ p.2)).filter
          (fun p ↦ s(p.1, p.2) = s(a, b)) = {(a, b), (b, a)} := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sym2.eq_iff,
          Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          [exact hab; exact hab.symm], h⟩⟩
      rw [hset, Finset.sum_pair (fun h ↦ hab (Prod.mk.inj h).1)]
      simp only [Sym2.lift_mk, hsymm b a]; ring
  rw [hoff, hfib]; ring

private lemma ncard_neighborSet_iso {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (u : V) : (H.neighborSet (e u)).ncard = (G.neighborSet u).ncard := by
  have heq : H.neighborSet (e u) = (e : V → W) '' G.neighborSet u := by
    ext y
    exact ⟨fun h ↦ ⟨e.symm y, e.map_rel_iff.mp (by simpa [SimpleGraph.mem_neighborSet] using h),
        e.apply_symm_apply y⟩,
      fun ⟨x, hx, hxy⟩ ↦ hxy ▸ e.map_rel_iff.mpr hx⟩
  rw [heq, Set.ncard_image_of_injective _ e.injective]

private lemma half_double_sum_iso [Fintype V] [Fintype W] (e : V ≃ W)
    (f : V → V → ℝ) (g : W → W → ℝ) (hfg : ∀ u v, f u v = g (e u) (e v)) :
    (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, f u v = (1 / 2 : ℝ) * ∑ x : W, ∑ y : W, g x y :=
  congrArg ((1 / 2 : ℝ) * ·) <|
    Fintype.sum_equiv e _ _ fun u ↦ Fintype.sum_equiv e _ _ fun v ↦ hfg u v

private lemma effectiveResistance_one_symm [Fintype V] (G : SimpleGraph V) (u v : V) :
    G.effectiveResistance 1 u v = G.effectiveResistance 1 v u := by
  rw [G.effectiveResistance_def, G.effectiveResistance_def,
    (G.resistorNetwork 1).effectiveResistance_symm]

private lemma effectiveResistance_one_self [Fintype V] (G : SimpleGraph V) (u : V) :
    G.effectiveResistance 1 u u = 0 := by
  rw [G.effectiveResistance_def, (G.resistorNetwork 1).effectiveResistance_self]

/-- The binary-operation *weighted Wiener index*
`(1 / 2) * ∑ u, ∑ v, op (w u) (w v) * G.dist u v` of a finite simple graph `G` with vertex weight
`w : V → ℝ` and binary operation `op : ℝ → ℝ → ℝ`. -/
noncomputable def weightedWienerIndex [Fintype V] (G : SimpleGraph V)
    (op : ℝ → ℝ → ℝ) (w : V → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, op (w u) (w v) * (G.dist u v : ℝ)

/-- Definitional unfolding of `weightedWienerIndex`. -/
theorem weightedWienerIndex_def [Fintype V] (G : SimpleGraph V)
    (op : ℝ → ℝ → ℝ) (w : V → ℝ) :
    weightedWienerIndex G op w =
      (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, op (w u) (w v) * (G.dist u v : ℝ) := by rfl

/-- With unit weights `w ≡ 1` and multiplication, `weightedWienerIndex` equals `G.wienerIndex`. -/
theorem weightedWienerIndex_one_mul_eq_wienerIndex [Fintype V] (G : SimpleGraph V) :
    weightedWienerIndex G (· * ·) (fun _ ↦ 1) = (G.wienerIndex : ℝ) := by
  rw [weightedWienerIndex_def]
  have hsum : (∑ u : V, ∑ v : V, (1 : ℝ) * 1 * (G.dist u v : ℝ)) =
      ((∑ u : V, G.transmission u : ℕ) : ℝ) := by
    simp_rw [one_mul, G.transmission_def, Nat.cast_sum]
  rw [hsum, ← G.two_mul_wienerIndex, Nat.cast_mul, Nat.cast_ofNat]; ring

/-- The *Gutman index* `(1 / 2) * ∑ u, ∑ v, deg(u) * deg(v) * G.dist u v` of `G`. -/
noncomputable def gutmanIndex [Fintype V] (G : SimpleGraph V) : ℝ :=
  (1 / 2 : ℝ) * ∑ u : V, ∑ v : V,
    ((G.neighborSet u).ncard : ℝ) * ((G.neighborSet v).ncard : ℝ) * (G.dist u v : ℝ)

/-- Definitional unfolding of `gutmanIndex`. -/
theorem gutmanIndex_def [Fintype V] (G : SimpleGraph V) :
    gutmanIndex G = (1 / 2 : ℝ) * ∑ u : V, ∑ v : V,
      ((G.neighborSet u).ncard : ℝ) * ((G.neighborSet v).ncard : ℝ) * (G.dist u v : ℝ) := by rfl
/-- `gutmanIndex` as an instance of `weightedWienerIndex` with `(· * ·)` and vertex degrees. -/
theorem gutmanIndex_eq_weightedWienerIndex [Fintype V] (G : SimpleGraph V) :
    gutmanIndex G = weightedWienerIndex G (· * ·) (fun u ↦ ((G.neighborSet u).ncard : ℝ)) := by rfl
/-- Degree-sum expression for `gutmanIndex` under `[DecidableRel G.Adj]`. -/
@[grind =] theorem gutmanIndex_eq_sum_degree [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : gutmanIndex G =
      (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, (G.degree u : ℝ) * (G.degree v : ℝ) * (G.dist u v : ℝ) := by
  simp only [gutmanIndex_def, SimpleGraph.ncard_neighborSet]

/-- Unordered-pair (`Sym2`) representation of `gutmanIndex`. -/
theorem gutmanIndex_eq_sum_sym2 [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    gutmanIndex G = ∑ e ∈ (Finset.univ : Finset (Sym2 V)).filter (fun e ↦ ¬ e.IsDiag),
      Sym2.lift ⟨fun u v ↦
          ((G.neighborSet u).ncard : ℝ) * ((G.neighborSet v).ncard : ℝ) * (G.dist u v : ℝ),
        fun u v ↦ by dsimp only; rw [G.dist_comm]; ring⟩ e := by
  rw [gutmanIndex_def]
  exact half_double_sum_eq_sum_sym2 _ (fun u v ↦ by rw [G.dist_comm]; ring) (fun _ ↦ by simp)

/-- The Gutman index of any finite simple graph is nonnegative. -/
theorem gutmanIndex_nonneg [Fintype V] (G : SimpleGraph V) : 0 ≤ gutmanIndex G := by
  rw [gutmanIndex_def]
  exact mul_nonneg (by positivity) <|
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
/-- Graph isomorphisms preserve `gutmanIndex`. -/
theorem gutmanIndex_iso [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : gutmanIndex G = gutmanIndex H := by
  rw [gutmanIndex_def, gutmanIndex_def]
  exact half_double_sum_iso e.toEquiv _ _ fun u v ↦ by
    simp only [RelIso.coe_fn_toEquiv, ncard_neighborSet_iso e, e.dist_eq]

/-- The *Schultz index* `(1 / 2) * ∑ u, ∑ v, (deg(u) + deg(v)) * G.dist u v` of `G`. -/
noncomputable def schultzIndex [Fintype V] (G : SimpleGraph V) : ℝ :=
  (1 / 2 : ℝ) * ∑ u : V, ∑ v : V,
    (((G.neighborSet u).ncard : ℝ) + ((G.neighborSet v).ncard : ℝ)) * (G.dist u v : ℝ)

/-- Definitional unfolding of `schultzIndex`. -/
theorem schultzIndex_def [Fintype V] (G : SimpleGraph V) :
    schultzIndex G = (1 / 2 : ℝ) * ∑ u : V, ∑ v : V,
      (((G.neighborSet u).ncard : ℝ) + ((G.neighborSet v).ncard : ℝ)) * (G.dist u v : ℝ) := by rfl
/-- `schultzIndex` as an instance of `weightedWienerIndex` with `(· + ·)` and vertex degrees. -/
theorem schultzIndex_eq_weightedWienerIndex [Fintype V] (G : SimpleGraph V) :
    schultzIndex G =
      weightedWienerIndex G (· + ·) (fun u ↦ ((G.neighborSet u).ncard : ℝ)) := by rfl
/-- Degree-sum expression for `schultzIndex` under `[DecidableRel G.Adj]`. -/
@[grind =] theorem schultzIndex_eq_sum_degree [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : schultzIndex G =
      (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, ((G.degree u : ℝ) + (G.degree v : ℝ)) * (G.dist u v : ℝ) := by
  simp only [schultzIndex_def, SimpleGraph.ncard_neighborSet]

/-- Single-weight transmission expansion `schultzIndex G = ∑ u, ∑ v, deg(u) * dist(u, v)`. -/
theorem schultzIndex_eq_sum_ncard_mul_dist [Fintype V] (G : SimpleGraph V) :
    schultzIndex G = ∑ u : V, ∑ v : V, ((G.neighborSet u).ncard : ℝ) * (G.dist u v : ℝ) := by
  rw [schultzIndex_def]
  have hswap : ∑ u : V, ∑ v : V, ((G.neighborSet v).ncard : ℝ) * (G.dist u v : ℝ) =
      ∑ u : V, ∑ v : V, ((G.neighborSet u).ncard : ℝ) * (G.dist u v : ℝ) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [G.dist_comm]
  simp_rw [add_mul, Finset.sum_add_distrib, hswap]; ring

/-- Unordered-pair (`Sym2`) representation of `schultzIndex`. -/
theorem schultzIndex_eq_sum_sym2 [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    schultzIndex G = ∑ e ∈ (Finset.univ : Finset (Sym2 V)).filter (fun e ↦ ¬ e.IsDiag),
      Sym2.lift ⟨fun u v ↦
          (((G.neighborSet u).ncard : ℝ) + ((G.neighborSet v).ncard : ℝ)) * (G.dist u v : ℝ),
        fun u v ↦ by dsimp only; rw [G.dist_comm]; ring⟩ e := by
  rw [schultzIndex_def]
  exact half_double_sum_eq_sum_sym2 _ (fun u v ↦ by rw [G.dist_comm]; ring) (fun _ ↦ by simp)

/-- The Schultz index of any finite simple graph is nonnegative. -/
theorem schultzIndex_nonneg [Fintype V] (G : SimpleGraph V) : 0 ≤ schultzIndex G := by
  rw [schultzIndex_def]
  exact mul_nonneg (by positivity) <|
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
/-- Graph isomorphisms preserve `schultzIndex`. -/
theorem schultzIndex_iso [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : schultzIndex G = schultzIndex H := by
  rw [schultzIndex_def, schultzIndex_def]
  exact half_double_sum_iso e.toEquiv _ _ fun u v ↦ by
    simp only [RelIso.coe_fn_toEquiv, ncard_neighborSet_iso e, e.dist_eq]

/-- The *Kirchhoff index* `(1 / 2) * ∑ u, ∑ v, G.effectiveResistance 1 u v` of `G`. -/
noncomputable def kirchhoffIndex [Fintype V] (G : SimpleGraph V) : ℝ :=
  (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, G.effectiveResistance 1 u v
/-- Definitional unfolding of `kirchhoffIndex`. -/
theorem kirchhoffIndex_def [Fintype V] (G : SimpleGraph V) :
    kirchhoffIndex G = (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, G.effectiveResistance 1 u v := by rfl

/-- Unordered-pair (`Sym2`) representation of `kirchhoffIndex`. -/
theorem kirchhoffIndex_eq_sum_sym2 [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    kirchhoffIndex G = ∑ e ∈ (Finset.univ : Finset (Sym2 V)).filter (fun e ↦ ¬ e.IsDiag),
      Sym2.lift ⟨fun u v ↦ G.effectiveResistance 1 u v,
        fun u v ↦ by dsimp only; exact effectiveResistance_one_symm G u v⟩ e := by
  rw [kirchhoffIndex_def]
  exact half_double_sum_eq_sum_sym2 _ (effectiveResistance_one_symm G)
    (effectiveResistance_one_self G)

/-- The Kirchhoff index of any finite simple graph is nonnegative. -/
theorem kirchhoffIndex_nonneg [Fintype V] (G : SimpleGraph V) : 0 ≤ kirchhoffIndex G := by
  rw [kirchhoffIndex_def]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ ?_)
  rw [G.effectiveResistance_def]; exact (G.resistorNetwork 1).effectiveResistance_nonneg u v
/-- Graph isomorphisms preserve `kirchhoffIndex`. -/
theorem kirchhoffIndex_iso [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : kirchhoffIndex G = kirchhoffIndex H := by
  rw [kirchhoffIndex_def, kirchhoffIndex_def]
  exact half_double_sum_iso e.toEquiv _ _ fun u v ↦ by
    simpa only [RelIso.coe_fn_toEquiv] using (SimpleGraph.effectiveResistance_map_iso e 1 u v).symm

/-- The *multiplicative degree-Kirchhoff index* of `G`. -/
noncomputable def mulDegreeKirchhoffIndex [Fintype V] (G : SimpleGraph V) : ℝ :=
  (1 / 2 : ℝ) * ∑ u : V, ∑ v : V,
    ((G.neighborSet u).ncard : ℝ) * ((G.neighborSet v).ncard : ℝ) * G.effectiveResistance 1 u v
/-- Definitional unfolding of `mulDegreeKirchhoffIndex`. -/
theorem mulDegreeKirchhoffIndex_def [Fintype V] (G : SimpleGraph V) :
    mulDegreeKirchhoffIndex G = (1 / 2 : ℝ) * ∑ u : V, ∑ v : V,
      ((G.neighborSet u).ncard : ℝ) * ((G.neighborSet v).ncard : ℝ) *
        G.effectiveResistance 1 u v := by rfl
/-- Degree-sum expression for `mulDegreeKirchhoffIndex` under `[DecidableRel G.Adj]`. -/
@[grind =] theorem mulDegreeKirchhoffIndex_eq_sum_degree [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : mulDegreeKirchhoffIndex G = (1 / 2 : ℝ) * ∑ u : V, ∑ v : V,
      (G.degree u : ℝ) * (G.degree v : ℝ) * G.effectiveResistance 1 u v := by
  simp only [mulDegreeKirchhoffIndex_def, SimpleGraph.ncard_neighborSet]

/-- Unordered-pair (`Sym2`) representation of `mulDegreeKirchhoffIndex`. -/
theorem mulDegreeKirchhoffIndex_eq_sum_sym2 [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    mulDegreeKirchhoffIndex G = ∑ e ∈ (Finset.univ : Finset (Sym2 V)).filter (fun e ↦ ¬ e.IsDiag),
      Sym2.lift ⟨fun u v ↦ ((G.neighborSet u).ncard : ℝ) * ((G.neighborSet v).ncard : ℝ) *
          G.effectiveResistance 1 u v,
        fun u v ↦ by dsimp only; rw [effectiveResistance_one_symm G u v]; ring⟩ e := by
  rw [mulDegreeKirchhoffIndex_def]
  exact half_double_sum_eq_sum_sym2 _
    (fun u v ↦ by rw [effectiveResistance_one_symm G u v]; ring)
    (fun u ↦ by rw [effectiveResistance_one_self G u, mul_zero])

/-- The multiplicative degree-Kirchhoff index of any finite simple graph is nonnegative. -/
theorem mulDegreeKirchhoffIndex_nonneg [Fintype V] (G : SimpleGraph V) :
    0 ≤ mulDegreeKirchhoffIndex G := by
  rw [mulDegreeKirchhoffIndex_def]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ ?_)
  rw [G.effectiveResistance_def]
  exact mul_nonneg (by positivity) ((G.resistorNetwork 1).effectiveResistance_nonneg u v)
/-- Graph isomorphisms preserve `mulDegreeKirchhoffIndex`. -/
theorem mulDegreeKirchhoffIndex_iso [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : mulDegreeKirchhoffIndex G = mulDegreeKirchhoffIndex H := by
  rw [mulDegreeKirchhoffIndex_def, mulDegreeKirchhoffIndex_def]
  exact half_double_sum_iso e.toEquiv _ _ fun u v ↦ by
    simp only [RelIso.coe_fn_toEquiv, ncard_neighborSet_iso e,
      SimpleGraph.effectiveResistance_map_iso e 1 u v]

/-- The *additive degree-Kirchhoff index* of `G`. -/
noncomputable def addDegreeKirchhoffIndex [Fintype V] (G : SimpleGraph V) : ℝ :=
  (1 / 2 : ℝ) * ∑ u : V, ∑ v : V,
    (((G.neighborSet u).ncard : ℝ) + ((G.neighborSet v).ncard : ℝ)) * G.effectiveResistance 1 u v
/-- Definitional unfolding of `addDegreeKirchhoffIndex`. -/
theorem addDegreeKirchhoffIndex_def [Fintype V] (G : SimpleGraph V) :
    addDegreeKirchhoffIndex G = (1 / 2 : ℝ) * ∑ u : V, ∑ v : V,
      (((G.neighborSet u).ncard : ℝ) + ((G.neighborSet v).ncard : ℝ)) *
        G.effectiveResistance 1 u v := by rfl
/-- Degree-sum expression for `addDegreeKirchhoffIndex` under `[DecidableRel G.Adj]`. -/
@[grind =] theorem addDegreeKirchhoffIndex_eq_sum_degree [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : addDegreeKirchhoffIndex G = (1 / 2 : ℝ) * ∑ u : V, ∑ v : V,
      ((G.degree u : ℝ) + (G.degree v : ℝ)) * G.effectiveResistance 1 u v := by
  simp only [addDegreeKirchhoffIndex_def, SimpleGraph.ncard_neighborSet]

/-- Single-weight expansion `addDegreeKirchhoffIndex G = ∑ u, ∑ v, deg(u) * R_eff(u, v)`. -/
theorem addDegreeKirchhoffIndex_eq_sum_ncard_mul_effectiveResistance [Fintype V]
    (G : SimpleGraph V) : addDegreeKirchhoffIndex G =
      ∑ u : V, ∑ v : V, ((G.neighborSet u).ncard : ℝ) * G.effectiveResistance 1 u v := by
  rw [addDegreeKirchhoffIndex_def]
  have hswap : ∑ u : V, ∑ v : V, ((G.neighborSet v).ncard : ℝ) * G.effectiveResistance 1 u v =
      ∑ u : V, ∑ v : V, ((G.neighborSet u).ncard : ℝ) * G.effectiveResistance 1 u v := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by
      rw [effectiveResistance_one_symm G u v]
  simp_rw [add_mul, Finset.sum_add_distrib, hswap]; ring

/-- Unordered-pair (`Sym2`) representation of `addDegreeKirchhoffIndex`. -/
theorem addDegreeKirchhoffIndex_eq_sum_sym2 [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    addDegreeKirchhoffIndex G = ∑ e ∈ (Finset.univ : Finset (Sym2 V)).filter (fun e ↦ ¬ e.IsDiag),
      Sym2.lift ⟨fun u v ↦ (((G.neighborSet u).ncard : ℝ) + ((G.neighborSet v).ncard : ℝ)) *
          G.effectiveResistance 1 u v,
        fun u v ↦ by dsimp only; rw [effectiveResistance_one_symm G u v]; ring⟩ e := by
  rw [addDegreeKirchhoffIndex_def]
  exact half_double_sum_eq_sum_sym2 _
    (fun u v ↦ by rw [effectiveResistance_one_symm G u v]; ring)
    (fun u ↦ by rw [effectiveResistance_one_self G u, mul_zero])

/-- The additive degree-Kirchhoff index of any finite simple graph is nonnegative. -/
theorem addDegreeKirchhoffIndex_nonneg [Fintype V] (G : SimpleGraph V) :
    0 ≤ addDegreeKirchhoffIndex G := by
  rw [addDegreeKirchhoffIndex_def]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ ?_)
  rw [G.effectiveResistance_def]
  exact mul_nonneg (by positivity) ((G.resistorNetwork 1).effectiveResistance_nonneg u v)
/-- Graph isomorphisms preserve `addDegreeKirchhoffIndex`. -/
theorem addDegreeKirchhoffIndex_iso [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : addDegreeKirchhoffIndex G = addDegreeKirchhoffIndex H := by
  rw [addDegreeKirchhoffIndex_def, addDegreeKirchhoffIndex_def]
  exact half_double_sum_iso e.toEquiv _ _ fun u v ↦ by
    simp only [RelIso.coe_fn_toEquiv, ncard_neighborSet_iso e,
      SimpleGraph.effectiveResistance_map_iso e 1 u v]

end TopologicalIndices

/-! ### 2. Chen–Zhang Normalized-Laplacian Spectral Formula -/

section SpectralFormula

variable {V : Type*} [Fintype V]

private lemma degree_pos_of_connected {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) [Nontrivial V] (v : V) : 0 < G.degree v := by
  obtain ⟨w, hw⟩ := exists_ne v
  obtain ⟨p⟩ := hG.preconnected v w
  cases p with
  | nil => exact absurd rfl hw
  | @cons _ u _ hadj _ =>
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨u, (G.mem_neighborFinset v u).mpr hadj⟩

private lemma edgeFinset_card_pos_of_connected {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) [Nontrivial V] : 0 < G.edgeFinset.card := by
  obtain ⟨v⟩ := hG.nonempty
  have hdeg := degree_pos_of_connected hG v
  rw [← G.card_neighborFinset_eq_degree, Finset.card_pos] at hdeg
  obtain ⟨w, hw⟩ := hdeg
  exact Finset.card_pos.mpr ⟨s(v, w), G.mem_edgeFinset.mpr ((G.mem_neighborFinset v w).mp hw)⟩

private lemma rank_normLapMatrix_of_connected [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) : G.normLapMatrix.rank = Fintype.card V - 1 := by
  have : Nonempty V := hG.nonempty
  by_cases hnt : Nontrivial V
  · obtain ⟨v₀⟩ := hG.nonempty
    let d : V → ℝ := fun v ↦ Real.sqrt (G.degree v)
    have hd_pos : ∀ v : V, 0 < d v := fun v ↦
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr (degree_pos_of_connected hG v))
    have hd_ne : d ≠ 0 := fun h0 ↦ (hd_pos v₀).ne' (congrFun h0 v₀)
    have hker : LinearMap.ker G.normLapMatrix.mulVecLin = Submodule.span ℝ {d} := by
      ext y
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, G.normLapMatrix_mulVec_eq_zero_iff,
        Submodule.mem_span_singleton]
      refine ⟨fun h ↦ ⟨y v₀ / d v₀, funext fun u ↦ ?_⟩, fun ⟨c, hc⟩ u v _ ↦ ?_⟩
      · have hwalk : ∀ {a b : V}, G.Walk a b → y a / d a = y b / d b := fun p ↦ by
          induction p with
          | nil => rfl
          | cons hadj _ ih => exact (h _ _ hadj).trans ih
        obtain ⟨p⟩ := hG.preconnected u v₀
        dsimp only [Pi.smul_apply, smul_eq_mul]
        rw [← hwalk p, div_mul_cancel₀ _ (hd_pos u).ne']
      · subst hc
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [mul_div_cancel_right₀ c (hd_pos u).ne', mul_div_cancel_right₀ c (hd_pos v).ne']
    have hker_dim : Module.finrank ℝ (LinearMap.ker G.normLapMatrix.mulVecLin) = 1 := by
      rw [hker, finrank_span_singleton hd_ne]
    have hrn := G.normLapMatrix.mulVecLin.finrank_range_add_finrank_ker
    rw [hker_dim, Module.finrank_pi] at hrn
    change G.normLapMatrix.rank + 1 = Fintype.card V at hrn; omega
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have hcard : Fintype.card V = 1 :=
      le_antisymm (Fintype.card_le_one_iff_subsingleton.mpr hnt) Fintype.card_pos
    have hbot : G = ⊥ := by
      ext x y; simp only [SimpleGraph.bot_adj, iff_false]
      exact fun h ↦ h.ne (Subsingleton.elim x y)
    subst hbot; simp [hcard]

/-- The `i`-th normalized-Laplacian eigenvalue of `G` in nondecreasing order
`λ_0 ≤ λ_1 ≤ ⋯ ≤ λ_{|V|-1}`, defined by reversing Mathlib's nonincreasing enumeration
`G.isHermitian_normLapMatrix.eigenvalues₀`. -/
noncomputable def normLapEigenvalue [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (i : Fin (Fintype.card V)) : ℝ :=
  G.isHermitian_normLapMatrix.eigenvalues₀ (Fin.rev i)

/-- Definitional unfolding of `normLapEigenvalue`. -/
theorem normLapEigenvalue_def [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (i : Fin (Fintype.card V)) :
    normLapEigenvalue G i = G.isHermitian_normLapMatrix.eigenvalues₀ (Fin.rev i) := by rfl

/-- The normalized-Laplacian eigenvalues `normLapEigenvalue G` are ordered nondecreasingly. -/
theorem normLapEigenvalue_mono [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Monotone (normLapEigenvalue G) := fun _ _ h ↦ by
  rw [normLapEigenvalue_def, normLapEigenvalue_def]
  exact G.isHermitian_normLapMatrix.eigenvalues₀_antitone (Fin.rev_le_rev.mpr h)

/-- Every normalized-Laplacian eigenvalue `normLapEigenvalue G i` is nonnegative. -/
theorem normLapEigenvalue_nonneg [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (i : Fin (Fintype.card V)) : 0 ≤ normLapEigenvalue G i := by
  rw [normLapEigenvalue_def]
  exact G.eigenvalues₀_normLapMatrix_nonneg (Fin.rev i)

/-- Every normalized-Laplacian eigenvalue `normLapEigenvalue G i` is at most `2`. -/
theorem normLapEigenvalue_le_two [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (i : Fin (Fintype.card V)) : normLapEigenvalue G i ≤ 2 := by
  rw [normLapEigenvalue_def]
  exact G.eigenvalues₀_normLapMatrix_le_two (Fin.rev i)

/-- On any connected finite simple graph, the smallest normalized-Laplacian eigenvalue is `0`. -/
theorem normLapEigenvalue_zero [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) :
    normLapEigenvalue G ⟨0, @Fintype.card_pos V _ hG.nonempty⟩ = 0 := by
  rw [normLapEigenvalue_def]
  exact G.posSemidef_normLapMatrix.eigenvalues₀_eq_zero_of_rank_le
    (rank_normLapMatrix_of_connected hG).le _ (by simp [Fin.val_rev])

/-- On any connected finite simple graph, every normalized-Laplacian eigenvalue of positive index
`0 < i.val` is strictly positive. -/
theorem normLapEigenvalue_pos_of_pos [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {i : Fin (Fintype.card V)} (hi : 0 < i.val) :
    0 < normLapEigenvalue G i := by
  refine lt_of_le_of_ne (normLapEigenvalue_nonneg G i) fun h0 ↦ ?_
  rw [normLapEigenvalue_def] at h0
  have htail : ∀ k : Fin (Fintype.card V), (Fin.rev i).val ≤ k.val →
      G.posSemidef_normLapMatrix.isHermitian.eigenvalues₀ k = 0 := fun k hk ↦ by
    have hle := G.isHermitian_normLapMatrix.eigenvalues₀_antitone hk
    linarith [G.eigenvalues₀_normLapMatrix_nonneg k]
  have hrank_le : G.normLapMatrix.rank ≤ (Fin.rev i).val :=
    (G.posSemidef_normLapMatrix.rank_le_iff_eigenvalues₀_eq_zero (Fin.rev i).val).mpr htail
  have hrank_eq := rank_normLapMatrix_of_connected hG
  have hrev : (Fin.rev i).val = Fintype.card V - (i.val + 1) := Fin.val_rev i
  have hlt := i.isLt
  omega

/-- Relation between `mulDegreeKirchhoffIndex` and Kemeny's constant on a connected nontrivial
finite simple graph: `Kf*(G) = 2 * |E_G| * K(G)`. -/
theorem mulDegreeKirchhoffIndex_eq_two_mul_card_edges_mul_kemenyConstant
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) [Nontrivial V] :
    mulDegreeKirchhoffIndex G = 2 * (G.edgeFinset.card : ℝ) * G.kemenyConstant := by
  have hm : (G.edgeFinset.card : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (edgeFinset_card_pos_of_connected hG)).ne'
  rw [G.kemenyConstant_eq_sum_degree_mul_effectiveResistance hG,
    mulDegreeKirchhoffIndex_eq_sum_degree]
  field_simp [hm]; ring

/-- **Chen–Zhang normalized-Laplacian spectral formula**: for any connected finite simple graph `G`,
the multiplicative degree-Kirchhoff index equals `2 * |E_G| * ∑_{i > 0} (1 / λ_i)`. -/
theorem mulDegreeKirchhoffIndex_eq_two_mul_card_edges_mul_sum_inv [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    mulDegreeKirchhoffIndex G =
      2 * (G.edgeFinset.card : ℝ) *
        ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ 0 < i.val),
          1 / normLapEigenvalue G i := by
  have : Nonempty V := hG.nonempty
  by_cases hnt : Nontrivial V
  · rw [mulDegreeKirchhoffIndex_eq_two_mul_card_edges_mul_kemenyConstant hG,
      G.kemenyConstant_eq_trace_hermitianPseudoInverse_normLapMatrix hG]
    congr 1
    let hS := G.isHermitian_normLapMatrix
    let eV : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
    have htr : G.normLapMatrix.hermitianPseudoInverse.trace =
        ∑ i : Fin (Fintype.card V), (normLapEigenvalue G i)⁻¹ := by
      rw [Matrix.hermitianPseudoInverse_def, hS.trace_cfc]
      simp only [RCLike.ofReal_real_eq_id, id_eq]
      calc ∑ x : V, (hS.eigenvalues x)⁻¹
          = ∑ j : Fin (Fintype.card V), (hS.eigenvalues₀ j)⁻¹ :=
            (Fintype.sum_equiv eV (fun j ↦ (hS.eigenvalues₀ j)⁻¹)
              (fun x ↦ (hS.eigenvalues x)⁻¹) fun j ↦
              congrArg Inv.inv (hS.eigenvalues_apply_equivOfCardEq j).symm).symm
        _ = ∑ i : Fin (Fintype.card V), (normLapEigenvalue G i)⁻¹ :=
            (Fintype.sum_equiv Fin.revPerm (fun i ↦ (normLapEigenvalue G i)⁻¹)
              (fun j ↦ (hS.eigenvalues₀ j)⁻¹) fun i ↦ by rw [normLapEigenvalue_def]; rfl).symm
    rw [htr]
    let i₀ : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), normLapEigenvalue_zero hG,
      inv_zero, zero_add]
    have hfilt : Finset.univ.erase i₀ =
        Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ 0 < i.val) := by
      ext i
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter, true_and]
      exact ⟨fun hne ↦ Nat.pos_of_ne_zero fun h0 ↦ hne (Fin.ext h0),
        fun hpos hEq ↦ by subst hEq; simp [i₀] at hpos⟩
    rw [hfilt]
    exact Finset.sum_congr rfl fun _ _ ↦ (one_div _).symm
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have hcard : Fintype.card V ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr hnt
    have hfilt_empty :
        Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ 0 < i.val) = ∅ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      have hi := i.isLt; omega
    rw [hfilt_empty, Finset.sum_empty, mul_zero, mulDegreeKirchhoffIndex_def]
    have hzero : ∀ u v : V, G.effectiveResistance 1 u v = 0 := fun u v ↦ by
      rw [Subsingleton.elim u v, effectiveResistance_one_self G v]
    simp [hzero]

end SpectralFormula

/-! ### 3. Cut-Edge (Bridge) Graph Attachment -/

section BridgeAttach

variable {V W : Type*}

/-- Disjoint union of `G : SimpleGraph V` and `H : SimpleGraph W` joined by a single undirected
bridge edge between `Sum.inl u` and `Sum.inr w`. -/
def bridgeAttach (G : SimpleGraph V) (H : SimpleGraph W) (u : V) (w : W) :
    SimpleGraph (V ⊕ W) where
  Adj
    | .inl a₁, .inl a₂ => G.Adj a₁ a₂
    | .inl a, .inr b => a = u ∧ b = w
    | .inr b, .inl a => a = u ∧ b = w
    | .inr b₁, .inr b₂ => H.Adj b₁ b₂
  symm := ⟨by rintro (a₁ | b₁) (a₂ | b₂) h <;> first | exact h.symm | exact h⟩
  loopless := ⟨by rintro (a | b) h <;> [exact G.loopless.irrefl a h; exact H.loopless.irrefl b h]⟩

/-- Definitional unfolding of `bridgeAttach`. -/
theorem bridgeAttach_def (G : SimpleGraph V) (H : SimpleGraph W) (u : V) (w : W) :
    bridgeAttach G H u w =
      { Adj := fun x y ↦ match x, y with
          | .inl a₁, .inl a₂ => G.Adj a₁ a₂ | .inl a, .inr b => a = u ∧ b = w
          | .inr b, .inl a => a = u ∧ b = w | .inr b₁, .inr b₂ => H.Adj b₁ b₂
        symm := ⟨by rintro (a₁ | b₁) (a₂ | b₂) h <;> first | exact h.symm | exact h⟩
        loopless := ⟨by rintro (a | b) h <;>
          [exact G.loopless.irrefl a h; exact H.loopless.irrefl b h]⟩ } := by rfl

/-- Adjacency between two left vertices in `bridgeAttach G H u w`. -/
@[simp, grind =] theorem bridgeAttach_adj_inl_inl (G : SimpleGraph V) (H : SimpleGraph W)
    (u : V) (w : W) (a₁ a₂ : V) :
    (bridgeAttach G H u w).Adj (.inl a₁) (.inl a₂) ↔ G.Adj a₁ a₂ := by rfl
/-- Adjacency between a left vertex and a right vertex in `bridgeAttach G H u w`. -/
@[simp, grind =] theorem bridgeAttach_adj_inl_inr (G : SimpleGraph V) (H : SimpleGraph W)
    (u : V) (w : W) (a : V) (b : W) :
    (bridgeAttach G H u w).Adj (.inl a) (.inr b) ↔ a = u ∧ b = w := by rfl
/-- Adjacency between a right vertex and a left vertex in `bridgeAttach G H u w`. -/
@[simp, grind =] theorem bridgeAttach_adj_inr_inl (G : SimpleGraph V) (H : SimpleGraph W)
    (u : V) (w : W) (b : W) (a : V) :
    (bridgeAttach G H u w).Adj (.inr b) (.inl a) ↔ a = u ∧ b = w := by rfl
/-- Adjacency between two right vertices in `bridgeAttach G H u w`. -/
@[simp, grind =] theorem bridgeAttach_adj_inr_inr (G : SimpleGraph V) (H : SimpleGraph W)
    (u : V) (w : W) (b₁ b₂ : W) :
    (bridgeAttach G H u w).Adj (.inr b₁) (.inr b₂) ↔ H.Adj b₁ b₂ := by rfl

/-- Decidable adjacency on `bridgeAttach G H u w`. -/
instance instDecidableRelBridgeAttach [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (u : V) (w : W) : DecidableRel (bridgeAttach G H u w).Adj
  | .inl a₁, .inl a₂ => decidable_of_iff _ (bridgeAttach_adj_inl_inl G H u w a₁ a₂).symm
  | .inl a, .inr b => decidable_of_iff _ (bridgeAttach_adj_inl_inr G H u w a b).symm
  | .inr b, .inl a => decidable_of_iff _ (bridgeAttach_adj_inr_inl G H u w b a).symm
  | .inr b₁, .inr b₂ => decidable_of_iff _ (bridgeAttach_adj_inr_inr G H u w b₁ b₂).symm

private abbrev bridgeInlEmb (G : SimpleGraph V) (H : SimpleGraph W) (u : V) (w : W) :
    G ↪g bridgeAttach G H u w := ⟨⟨Sum.inl, Sum.inl_injective⟩, Iff.rfl⟩
private abbrev bridgeInrEmb (G : SimpleGraph V) (H : SimpleGraph W) (u : V) (w : W) :
    H ↪g bridgeAttach G H u w := ⟨⟨Sum.inr, Sum.inr_injective⟩, Iff.rfl⟩

/-- If `G` and `H` are connected, then `bridgeAttach G H u w` is connected. -/
theorem connected_bridgeAttach {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.Connected) (hH : H.Connected) (u : V) (w : W) :
    (bridgeAttach G H u w).Connected := by
  refine { preconnected := fun x y ↦ ?_, nonempty := ⟨.inl u⟩ }
  have hreach : ∀ z : V ⊕ W, (bridgeAttach G H u w).Reachable (.inl u) z := by
    rintro (a | b)
    · exact (hG.preconnected u a).map (bridgeInlEmb G H u w).toHom
    · have hbridge : (bridgeAttach G H u w).Reachable (.inl u) (.inr w) :=
        SimpleGraph.Adj.reachable ((bridgeAttach_adj_inl_inr G H u w u w).mpr ⟨rfl, rfl⟩)
      exact hbridge.trans ((hH.preconnected w b).map (bridgeInrEmb G H u w).toHom)
  exact (hreach x).symm.trans (hreach y)

/-- Neighbor-set cardinality of a left vertex `.inl a` in `bridgeAttach G H u w`. -/
theorem ncard_neighborSet_bridgeAttach_inl [Finite V] [DecidableEq V]
    (G : SimpleGraph V) (H : SimpleGraph W) (u : V) (w : W) (a : V) :
    ((bridgeAttach G H u w).neighborSet (.inl a)).ncard =
      (G.neighborSet a).ncard + if a = u then 1 else 0 := by
  by_cases ha : a = u
  · subst ha
    have hset : (bridgeAttach G H a w).neighborSet (.inl a) =
        insert (.inr w) (Sum.inl '' G.neighborSet a) := by
      ext (a' | b') <;> simp [SimpleGraph.mem_neighborSet, eq_comm]
    rw [hset, Set.ncard_insert_of_notMem (by simp) ((G.neighborSet a).toFinite.image Sum.inl),
      Set.ncard_image_of_injective _ Sum.inl_injective]; simp
  · have hset : (bridgeAttach G H u w).neighborSet (.inl a) = Sum.inl '' G.neighborSet a := by
      ext (a' | b') <;> simp [SimpleGraph.mem_neighborSet, ha]
    rw [hset, Set.ncard_image_of_injective _ Sum.inl_injective]; simp [ha]

/-- Neighbor-set cardinality of a right vertex `.inr b` in `bridgeAttach G H u w`. -/
theorem ncard_neighborSet_bridgeAttach_inr [Finite W] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) (u : V) (w : W) (b : W) :
    ((bridgeAttach G H u w).neighborSet (.inr b)).ncard =
      (H.neighborSet b).ncard + if b = w then 1 else 0 := by
  by_cases hb : b = w
  · subst hb
    have hset : (bridgeAttach G H u b).neighborSet (.inr b) =
        insert (.inl u) (Sum.inr '' H.neighborSet b) := by
      ext (a' | b') <;> simp [SimpleGraph.mem_neighborSet, eq_comm]
    rw [hset, Set.ncard_insert_of_notMem (by simp) ((H.neighborSet b).toFinite.image Sum.inr),
      Set.ncard_image_of_injective _ Sum.inr_injective]; simp
  · have hset : (bridgeAttach G H u w).neighborSet (.inr b) = Sum.inr '' H.neighborSet b := by
      ext (a' | b') <;> simp [SimpleGraph.mem_neighborSet, hb]
    rw [hset, Set.ncard_image_of_injective _ Sum.inr_injective]; simp [hb]

/-- Degree of a left vertex `.inl a` in `bridgeAttach G H u w`. -/
@[simp, grind =] theorem degree_bridgeAttach_inl [Fintype V] [Fintype W] [DecidableEq V]
    [DecidableEq W] (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj]
    [DecidableRel H.Adj] (u : V) (w : W) (a : V) :
    (bridgeAttach G H u w).degree (.inl a) = G.degree a + if a = u then 1 else 0 := by
  rw [← SimpleGraph.ncard_neighborSet, ncard_neighborSet_bridgeAttach_inl,
    SimpleGraph.ncard_neighborSet]

/-- Degree of a right vertex `.inr b` in `bridgeAttach G H u w`. -/
@[simp, grind =] theorem degree_bridgeAttach_inr [Fintype V] [Fintype W] [DecidableEq V]
    [DecidableEq W] (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj]
    [DecidableRel H.Adj] (u : V) (w : W) (b : W) :
    (bridgeAttach G H u w).degree (.inr b) = H.degree b + if b = w then 1 else 0 := by
  rw [← SimpleGraph.ncard_neighborSet, ncard_neighborSet_bridgeAttach_inr,
    SimpleGraph.ncard_neighborSet]

/-- Edge count of `bridgeAttach G H u w`: `|E(bridgeAttach G H u w)| = |E(G)| + |E(H)| + 1`. -/
@[simp, grind =] theorem card_edgeFinset_bridgeAttach [Fintype V] [Fintype W] [DecidableEq V]
    [DecidableEq W] (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj]
    [DecidableRel H.Adj] (u : V) (w : W) :
    (bridgeAttach G H u w).edgeFinset.card = G.edgeFinset.card + H.edgeFinset.card + 1 := by
  have hsum := (bridgeAttach G H u w).sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_sum_type] at hsum
  simp only [degree_bridgeAttach_inl, degree_bridgeAttach_inr, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, G.sum_degrees_eq_twice_card_edges,
    H.sum_degrees_eq_twice_card_edges] at hsum; omega

private def bridgeProjLeft (u : V) : V ⊕ W → V | .inl a => a | .inr _ => u
private def bridgeProjRight (w : W) : V ⊕ W → W | .inl _ => w | .inr b => b
private def bridgeWalkNilOfEq {α : Type*} {G : SimpleGraph α} {x y : α} (h : x = y) :
    G.Walk x y := h ▸ .nil
private def bridgeStepLeft {G : SimpleGraph V} {H : SimpleGraph W} {u : V} {w : W}
    {x y : V ⊕ W} (h : (bridgeAttach G H u w).Adj x y) :
    G.Walk (bridgeProjLeft u x) (bridgeProjLeft u y) :=
  match x, y, h with
  | .inl _, .inl _, h => .cons h .nil | .inl _, .inr _, h => bridgeWalkNilOfEq h.1
  | .inr _, .inl _, h => bridgeWalkNilOfEq h.1.symm | .inr _, .inr _, _ => .nil

private def bridgeStepRight {G : SimpleGraph V} {H : SimpleGraph W} {u : V} {w : W}
    {x y : V ⊕ W} (h : (bridgeAttach G H u w).Adj x y) :
    H.Walk (bridgeProjRight w x) (bridgeProjRight w y) :=
  match x, y, h with
  | .inl _, .inl _, _ => .nil | .inl _, .inr _, h => bridgeWalkNilOfEq h.2.symm
  | .inr _, .inl _, h => bridgeWalkNilOfEq h.2 | .inr _, .inr _, h => .cons h .nil

private def bridgeStepCross : V ⊕ W → V ⊕ W → ℕ
  | .inl _, .inr _ => 1 | .inr _, .inl _ => 1 | _, _ => 0

private def bridgeWalkProjLeft {G : SimpleGraph V} {H : SimpleGraph W} {u : V} {w : W}
    {x y : V ⊕ W} :
    (bridgeAttach G H u w).Walk x y → G.Walk (bridgeProjLeft u x) (bridgeProjLeft u y)
  | .nil => .nil | .cons h p => (bridgeStepLeft h).append (bridgeWalkProjLeft p)

private def bridgeWalkProjRight {G : SimpleGraph V} {H : SimpleGraph W} {u : V} {w : W}
    {x y : V ⊕ W} :
    (bridgeAttach G H u w).Walk x y → H.Walk (bridgeProjRight w x) (bridgeProjRight w y)
  | .nil => .nil | .cons h p => (bridgeStepRight h).append (bridgeWalkProjRight p)

private def bridgeWalkCrossings {G : SimpleGraph V} {H : SimpleGraph W} {u : V} {w : W}
    {x y : V ⊕ W} : (bridgeAttach G H u w).Walk x y → ℕ
  | .nil => 0 | @SimpleGraph.Walk.cons _ _ a b _ _ p => bridgeStepCross a b + bridgeWalkCrossings p

private lemma bridgeWalk_length_decomp {G : SimpleGraph V} {H : SimpleGraph W} {u : V} {w : W}
    {x y : V ⊕ W} (p : (bridgeAttach G H u w).Walk x y) :
    (bridgeWalkProjLeft p).length + bridgeWalkCrossings p + (bridgeWalkProjRight p).length =
      p.length := by
  induction p with
  | nil => rfl
  | @cons a b _ h q ih =>
    have hstep :
        (bridgeStepLeft h).length + bridgeStepCross a b + (bridgeStepRight h).length = 1 := by
      rcases a with a₁ | b₁ <;> rcases b with a₂ | b₂
      · rfl
      · rcases h with ⟨rfl, rfl⟩; rfl
      · rcases h with ⟨rfl, rfl⟩; rfl
      · rfl
    simp only [bridgeWalkProjLeft, bridgeWalkProjRight, bridgeWalkCrossings,
      SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons]; omega

private lemma one_le_bridgeWalkCrossings_of_isLeft_ne {G : SimpleGraph V} {H : SimpleGraph W}
    {u : V} {w : W} {x y : V ⊕ W} (p : (bridgeAttach G H u w).Walk x y)
    (hne : x.isLeft ≠ y.isLeft) : 1 ≤ bridgeWalkCrossings p := by
  induction p with
  | nil => exact absurd rfl hne
  | @cons a b _ _ q ih =>
    simp only [bridgeWalkCrossings]
    rcases a with a₁ | b₁ <;> rcases b with a₂ | b₂ <;>
      first | (have := ih hne; simp only [bridgeStepCross]; omega) | simp [bridgeStepCross]

/-- Distance between two left vertices `.inl a₁` and `.inl a₂` in `bridgeAttach G H u w`. -/
@[simp, grind =]
theorem dist_bridgeAttach_inl {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.Connected) (u : V) (w : W) (a₁ a₂ : V) :
    (bridgeAttach G H u w).dist (.inl a₁) (.inl a₂) = G.dist a₁ a₂ := by
  refine le_antisymm ?_ ?_
  · obtain ⟨p, hp⟩ := (hG.preconnected a₁ a₂).exists_walk_length_eq_dist
    exact (SimpleGraph.dist_le (p.map (bridgeInlEmb G H u w).toHom)).trans_eq
      (by rw [SimpleGraph.Walk.length_map, hp])
  · have hr : (bridgeAttach G H u w).Reachable (.inl a₁) (.inl a₂) :=
      (hG.preconnected a₁ a₂).map (bridgeInlEmb G H u w).toHom
    obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
    have hle : G.dist a₁ a₂ ≤ (bridgeWalkProjLeft p).length := SimpleGraph.dist_le _
    have hlen := bridgeWalk_length_decomp p; omega

/-- Distance between two right vertices `.inr b₁` and `.inr b₂` in `bridgeAttach G H u w`. -/
@[simp, grind =]
theorem dist_bridgeAttach_inr {G : SimpleGraph V} {H : SimpleGraph W}
    (hH : H.Connected) (u : V) (w : W) (b₁ b₂ : W) :
    (bridgeAttach G H u w).dist (.inr b₁) (.inr b₂) = H.dist b₁ b₂ := by
  refine le_antisymm ?_ ?_
  · obtain ⟨p, hp⟩ := (hH.preconnected b₁ b₂).exists_walk_length_eq_dist
    exact (SimpleGraph.dist_le (p.map (bridgeInrEmb G H u w).toHom)).trans_eq
      (by rw [SimpleGraph.Walk.length_map, hp])
  · have hr : (bridgeAttach G H u w).Reachable (.inr b₁) (.inr b₂) :=
      (hH.preconnected b₁ b₂).map (bridgeInrEmb G H u w).toHom
    obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
    have hle : H.dist b₁ b₂ ≤ (bridgeWalkProjRight p).length := SimpleGraph.dist_le _
    have hlen := bridgeWalk_length_decomp p; omega

/-- Distance across the bridge between `.inl a` and `.inr b` in `bridgeAttach G H u w`. -/
@[simp, grind =]
theorem dist_bridgeAttach_inl_inr {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.Connected) (hH : H.Connected) (u : V) (w : W) (a : V) (b : W) :
    (bridgeAttach G H u w).dist (.inl a) (.inr b) = G.dist a u + 1 + H.dist w b := by
  refine le_antisymm ?_ ?_
  · obtain ⟨pG, hpG⟩ := (hG.preconnected a u).exists_walk_length_eq_dist
    obtain ⟨pH, hpH⟩ := (hH.preconnected w b).exists_walk_length_eq_dist
    have hadj_uw : (bridgeAttach G H u w).Adj (.inl u) (.inr w) :=
      (bridgeAttach_adj_inl_inr G H u w u w).mpr ⟨rfl, rfl⟩
    let pBridge : (bridgeAttach G H u w).Walk (.inl u) (.inr w) := .cons hadj_uw .nil
    let pTot : (bridgeAttach G H u w).Walk (.inl a) (.inr b) :=
      ((pG.map (bridgeInlEmb G H u w).toHom).append pBridge).append
        (pH.map (bridgeInrEmb G H u w).toHom)
    refine (SimpleGraph.dist_le pTot).trans_eq ?_
    dsimp only [pTot, pBridge]
    rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_append,
      SimpleGraph.Walk.length_map, SimpleGraph.Walk.length_map, hpG, hpH]; rfl
  · obtain ⟨p, hp⟩ := ((connected_bridgeAttach hG hH u w).preconnected (.inl a)
      (.inr b)).exists_walk_length_eq_dist
    have hL : G.dist a u ≤ (bridgeWalkProjLeft p).length := SimpleGraph.dist_le _
    have hR : H.dist w b ≤ (bridgeWalkProjRight p).length := SimpleGraph.dist_le _
    have hC : 1 ≤ bridgeWalkCrossings p :=
      one_le_bridgeWalkCrossings_of_isLeft_ne p (by simp)
    have hlen := bridgeWalk_length_decomp p; omega

/-- Symmetric cross-bridge distance between `.inr b` and `.inl a` in `bridgeAttach G H u w`. -/
@[simp, grind =]
theorem dist_bridgeAttach_inr_inl {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.Connected) (hH : H.Connected) (u : V) (w : W) (b : W) (a : V) :
    (bridgeAttach G H u w).dist (.inr b) (.inl a) = H.dist b w + 1 + G.dist u a := by
  rw [(bridgeAttach G H u w).dist_comm, dist_bridgeAttach_inl_inr hG hH u w a b,
    G.dist_comm, H.dist_comm]; omega

section BridgeEffectiveResistance

variable [Fintype V] [Fintype W]

private lemma netCurrent_bridgeAttach_inl [DecidableEq V]
    (G : SimpleGraph V) (H : SimpleGraph W) (u : V) (w : W) (ψ : V ⊕ W → ℝ) (x : V) :
    ((bridgeAttach G H u w).resistorNetwork 1).netCurrent ψ (.inl x) =
      (G.resistorNetwork 1).netCurrent (ψ ∘ Sum.inl) x +
        if x = u then ψ (.inl u) - ψ (.inr w) else 0 := by
  classical
  have hL : (∑ a' : V, ((bridgeAttach G H u w).resistorNetwork 1).conductance (.inl x) (.inl a') *
      (ψ (.inl x) - ψ (.inl a'))) = (G.resistorNetwork 1).netCurrent (ψ ∘ Sum.inl) x := by
    rw [ResistorNetwork.netCurrent_apply]
    refine Finset.sum_congr rfl fun a' _ ↦ ?_
    rw [SimpleGraph.resistorNetwork_conductance, SimpleGraph.resistorNetwork_conductance]; rfl
  have hR : (∑ b' : W, ((bridgeAttach G H u w).resistorNetwork 1).conductance (.inl x) (.inr b') *
      (ψ (.inl x) - ψ (.inr b'))) = if x = u then ψ (.inl u) - ψ (.inr w) else 0 := by
    have hterm : ∀ b' : W,
        ((bridgeAttach G H u w).resistorNetwork 1).conductance (.inl x) (.inr b') *
            (ψ (.inl x) - ψ (.inr b')) =
          if b' = w then (if x = u then ψ (.inl u) - ψ (.inr w) else 0) else 0 := fun b' ↦ by
      by_cases hxw : x = u ∧ b' = w
      · rcases hxw with ⟨rfl, rfl⟩
        have hadj := (bridgeAttach_adj_inl_inr G H x b' x b').mpr ⟨rfl, rfl⟩
        rw [SimpleGraph.resistorNetwork_conductance_of_adj one_pos hadj]; simp
      · have hnadj : ¬ (bridgeAttach G H u w).Adj (.inl x) (.inr b') := by simpa using hxw
        rw [SimpleGraph.resistorNetwork_conductance_of_not_adj 1 hnadj, zero_mul]
        by_cases hb : b' = w <;> [subst hb; skip]
        · simp [show x ≠ u from fun h ↦ hxw ⟨h, rfl⟩]
        · simp [hb]
    simp_rw [hterm]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [ResistorNetwork.netCurrent_apply, Fintype.sum_sum_type, hL, hR]

private lemma netCurrent_bridgeAttach_inr [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) (u : V) (w : W) (ψ : V ⊕ W → ℝ) (y : W) :
    ((bridgeAttach G H u w).resistorNetwork 1).netCurrent ψ (.inr y) =
      (H.resistorNetwork 1).netCurrent (ψ ∘ Sum.inr) y +
        if y = w then ψ (.inr w) - ψ (.inl u) else 0 := by
  classical
  have hL : (∑ a' : V, ((bridgeAttach G H u w).resistorNetwork 1).conductance (.inr y) (.inl a') *
      (ψ (.inr y) - ψ (.inl a'))) = if y = w then ψ (.inr w) - ψ (.inl u) else 0 := by
    have hterm : ∀ a' : V,
        ((bridgeAttach G H u w).resistorNetwork 1).conductance (.inr y) (.inl a') *
            (ψ (.inr y) - ψ (.inl a')) =
          if a' = u then (if y = w then ψ (.inr w) - ψ (.inl u) else 0) else 0 := fun a' ↦ by
      by_cases hyu : a' = u ∧ y = w
      · rcases hyu with ⟨rfl, rfl⟩
        have hadj := (bridgeAttach_adj_inr_inl G H a' y y a').mpr ⟨rfl, rfl⟩
        rw [SimpleGraph.resistorNetwork_conductance_of_adj one_pos hadj]; simp
      · have hnadj : ¬ (bridgeAttach G H u w).Adj (.inr y) (.inl a') := by simpa using hyu
        rw [SimpleGraph.resistorNetwork_conductance_of_not_adj 1 hnadj, zero_mul]
        by_cases ha : a' = u <;> [subst ha; skip]
        · simp [show y ≠ w from fun h ↦ hyu ⟨rfl, h⟩]
        · simp [ha]
    simp_rw [hterm]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hR : (∑ b' : W, ((bridgeAttach G H u w).resistorNetwork 1).conductance (.inr y) (.inr b') *
      (ψ (.inr y) - ψ (.inr b'))) = (H.resistorNetwork 1).netCurrent (ψ ∘ Sum.inr) y := by
    rw [ResistorNetwork.netCurrent_apply]
    refine Finset.sum_congr rfl fun b' _ ↦ ?_
    rw [SimpleGraph.resistorNetwork_conductance, SimpleGraph.resistorNetwork_conductance]; rfl
  rw [ResistorNetwork.netCurrent_apply, Fintype.sum_sum_type, hL, hR, add_comm]

/-- Effective resistance between two left vertices `.inl a₁` and `.inl a₂` in
`bridgeAttach G H u w`. -/
@[simp, grind =]
theorem effectiveResistance_bridgeAttach_inl {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.Connected) (u : V) (w : W) (a₁ a₂ : V) :
    (bridgeAttach G H u w).effectiveResistance 1 (.inl a₁) (.inl a₂) =
      G.effectiveResistance 1 a₁ a₂ := by
  classical
  have hreachG : (G.resistorNetwork 1).supportGraph.Reachable a₁ a₂ := by
    rw [G.resistorNetwork_supportGraph_of_pos one_pos]; exact hG.preconnected a₁ a₂
  obtain ⟨φG, hφG⟩ := ((G.resistorNetwork 1).exists_isUnitPotential_iff_reachable a₁ a₂).mpr hreachG
  let ψ : V ⊕ W → ℝ := fun | .inl x => φG x | .inr _ => φG u
  have hψ : ((bridgeAttach G H u w).resistorNetwork 1).IsUnitPotential (.inl a₁) (.inl a₂) ψ := by
    rintro (x | y)
    · rw [netCurrent_bridgeAttach_inl]
      change (G.resistorNetwork 1).netCurrent φG x + (if x = u then φG u - φG u else 0) = _
      rw [sub_self, ite_self, add_zero, hφG x]; simp [unitDemand_def]
    · rw [netCurrent_bridgeAttach_inr]
      change (H.resistorNetwork 1).netCurrent (fun _ ↦ φG u) y +
        (if y = w then φG u - φG u else 0) = _
      rw [(H.resistorNetwork 1).netCurrent_const, sub_self, ite_self, add_zero]
      simp [unitDemand_def]
  rw [SimpleGraph.effectiveResistance_def, SimpleGraph.effectiveResistance_def,
    ResistorNetwork.effectiveResistance_eq_of_isUnitPotential hψ,
    ResistorNetwork.effectiveResistance_eq_of_isUnitPotential hφG]

/-- Effective resistance between two right vertices `.inr b₁` and `.inr b₂` in
`bridgeAttach G H u w`. -/
@[simp, grind =]
theorem effectiveResistance_bridgeAttach_inr {G : SimpleGraph V} {H : SimpleGraph W}
    (hH : H.Connected) (u : V) (w : W) (b₁ b₂ : W) :
    (bridgeAttach G H u w).effectiveResistance 1 (.inr b₁) (.inr b₂) =
      H.effectiveResistance 1 b₁ b₂ := by
  classical
  have hreachH : (H.resistorNetwork 1).supportGraph.Reachable b₁ b₂ := by
    rw [H.resistorNetwork_supportGraph_of_pos one_pos]; exact hH.preconnected b₁ b₂
  obtain ⟨φH, hφH⟩ := ((H.resistorNetwork 1).exists_isUnitPotential_iff_reachable b₁ b₂).mpr hreachH
  let ψ : V ⊕ W → ℝ := fun | .inl _ => φH w | .inr y => φH y
  have hψ : ((bridgeAttach G H u w).resistorNetwork 1).IsUnitPotential (.inr b₁) (.inr b₂) ψ := by
    rintro (x | y)
    · rw [netCurrent_bridgeAttach_inl]
      change (G.resistorNetwork 1).netCurrent (fun _ ↦ φH w) x +
        (if x = u then φH w - φH w else 0) = _
      rw [(G.resistorNetwork 1).netCurrent_const, sub_self, ite_self, add_zero]
      simp [unitDemand_def]
    · rw [netCurrent_bridgeAttach_inr]
      change (H.resistorNetwork 1).netCurrent φH y + (if y = w then φH w - φH w else 0) = _
      rw [sub_self, ite_self, add_zero, hφH y]; simp [unitDemand_def]
  rw [SimpleGraph.effectiveResistance_def, SimpleGraph.effectiveResistance_def,
    ResistorNetwork.effectiveResistance_eq_of_isUnitPotential hψ,
    ResistorNetwork.effectiveResistance_eq_of_isUnitPotential hφH]

/-- Effective resistance across the bridge between `.inl a` and `.inr b` in
`bridgeAttach G H u w`. -/
@[simp, grind =]
theorem effectiveResistance_bridgeAttach_inl_inr {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.Connected) (hH : H.Connected) (u : V) (w : W) (a : V) (b : W) :
    (bridgeAttach G H u w).effectiveResistance 1 (.inl a) (.inr b) =
      G.effectiveResistance 1 a u + 1 + H.effectiveResistance 1 w b := by
  classical
  have hreachG : (G.resistorNetwork 1).supportGraph.Reachable a u := by
    rw [G.resistorNetwork_supportGraph_of_pos one_pos]; exact hG.preconnected a u
  have hreachH : (H.resistorNetwork 1).supportGraph.Reachable w b := by
    rw [H.resistorNetwork_supportGraph_of_pos one_pos]; exact hH.preconnected w b
  obtain ⟨φG, hφG⟩ := ((G.resistorNetwork 1).exists_isUnitPotential_iff_reachable a u).mpr hreachG
  obtain ⟨φH, hφH⟩ := ((H.resistorNetwork 1).exists_isUnitPotential_iff_reachable w b).mpr hreachH
  let ψ : V ⊕ W → ℝ := fun | .inl x => φG x + (1 - φG u) | .inr y => φH y + (-φH w)
  have hψ : ((bridgeAttach G H u w).resistorNetwork 1).IsUnitPotential (.inl a) (.inr b) ψ := by
    rintro (x | y)
    · rw [netCurrent_bridgeAttach_inl]
      change (G.resistorNetwork 1).netCurrent (fun z ↦ φG z + (1 - φG u)) x +
        (if x = u then (φG u + (1 - φG u)) - (φH w + (-φH w)) else 0) = _
      rw [(G.resistorNetwork 1).netCurrent_add_const, hφG x]
      simp only [unitDemand_def, Sum.inl.injEq, reduceCtorEq, ↓reduceIte]
      split_ifs <;> ring
    · rw [netCurrent_bridgeAttach_inr]
      change (H.resistorNetwork 1).netCurrent (fun z ↦ φH z + (-φH w)) y +
        (if y = w then (φH w + (-φH w)) - (φG u + (1 - φG u)) else 0) = _
      rw [(H.resistorNetwork 1).netCurrent_add_const, hφH y]
      simp only [unitDemand_def, Sum.inr.injEq, reduceCtorEq, ↓reduceIte]
      split_ifs <;> ring
  rw [SimpleGraph.effectiveResistance_def, SimpleGraph.effectiveResistance_def,
    SimpleGraph.effectiveResistance_def,
    ResistorNetwork.effectiveResistance_eq_of_isUnitPotential hψ,
    ResistorNetwork.effectiveResistance_eq_of_isUnitPotential hφG,
    ResistorNetwork.effectiveResistance_eq_of_isUnitPotential hφH]
  simp only [ψ]; ring

/-- Symmetric cross-bridge effective resistance between `.inr b` and `.inl a` in
`bridgeAttach G H u w`. -/
@[simp, grind =]
theorem effectiveResistance_bridgeAttach_inr_inl {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.Connected) (hH : H.Connected) (u : V) (w : W) (b : W) (a : V) :
    (bridgeAttach G H u w).effectiveResistance 1 (.inr b) (.inl a) =
      H.effectiveResistance 1 b w + 1 + G.effectiveResistance 1 u a := by
  rw [effectiveResistance_one_symm (bridgeAttach G H u w),
    effectiveResistance_bridgeAttach_inl_inr hG hH u w a b,
    effectiveResistance_one_symm G a u, effectiveResistance_one_symm H w b]; ring

end BridgeEffectiveResistance

end BridgeAttach

/-! ### 4. Octagon (`SimpleGraph.cycleGraph 8`) Geometry, Base Indices, and One-Step Recurrences -/

section Octagon

/-- The octagon graph `SimpleGraph.cycleGraph 8` is connected. -/
theorem connected_cycleGraph_eight : (SimpleGraph.cycleGraph 8).Connected :=
  SimpleGraph.connected_cycleGraph (by decide : 1 ≤ 8)

/-- Every vertex of `SimpleGraph.cycleGraph 8` has degree `2`. -/
@[simp, grind =]
theorem degree_cycleGraph_eight (k : Fin 8) :
    (SimpleGraph.cycleGraph 8).degree k = 2 :=
  SimpleGraph.cycleGraph_degree_three_le (n := 5)

/-- Every vertex of `SimpleGraph.cycleGraph 8` has neighbor-set cardinality `2`. -/
@[grind =]
theorem ncard_neighborSet_cycleGraph_eight (k : Fin 8) :
    ((SimpleGraph.cycleGraph 8).neighborSet k).ncard = 2 := by
  rw [SimpleGraph.ncard_neighborSet, degree_cycleGraph_eight]

/-- The octagon graph `SimpleGraph.cycleGraph 8` has `8` edges. -/
@[simp, grind =]
theorem card_edgeFinset_cycleGraph_eight :
    (SimpleGraph.cycleGraph 8).edgeFinset.card = 8 := by
  have hsum := (SimpleGraph.cycleGraph 8).sum_degrees_eq_twice_card_edges
  simp only [degree_cycleGraph_eight, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at hsum; omega

/-- Rotational graph automorphism `x ↦ x + d` of `SimpleGraph.cycleGraph 8`. -/
def cycleGraphEightRotIso (d : Fin 8) :
    SimpleGraph.cycleGraph 8 ≃g SimpleGraph.cycleGraph 8 where
  toFun x := x + d
  invFun x := x - d
  left_inv x := add_sub_cancel_right x d
  right_inv x := sub_add_cancel x d
  map_rel_iff' := by
    simp only [Equiv.coe_fn_mk, SimpleGraph.cycleGraph_adj (n := 6), add_sub_add_right_eq_sub,
      implies_true]

/-- Evaluation of `cycleGraphEightRotIso d` at `x`. -/
@[simp, grind =] theorem cycleGraphEightRotIso_apply (d x : Fin 8) :
    cycleGraphEightRotIso d x = x + d := by rfl
/-- Evaluation of `(cycleGraphEightRotIso d).symm` at `x`. -/
@[simp, grind =] theorem cycleGraphEightRotIso_symm_apply (d x : Fin 8) :
    (cycleGraphEightRotIso d).symm x = x - d := by rfl

/-- Reflection graph automorphism `x ↦ -x` of `SimpleGraph.cycleGraph 8`. -/
def cycleGraphEightNegIso :
    SimpleGraph.cycleGraph 8 ≃g SimpleGraph.cycleGraph 8 where
  toFun x := -x
  invFun x := -x
  left_inv x := neg_neg x
  right_inv x := neg_neg x
  map_rel_iff' {x y} := by
    simp only [Equiv.coe_fn_mk, SimpleGraph.cycleGraph_adj (n := 6)]
    have h1 : -x - -y = y - x := by abel
    have h2 : -y - -x = x - y := by abel
    rw [h1, h2, or_comm]

/-- Evaluation of `cycleGraphEightNegIso` at `x`. -/
@[simp, grind =] theorem cycleGraphEightNegIso_apply (x : Fin 8) :
    cycleGraphEightNegIso x = -x := by rfl

/-- Exact shortest-path distance from `0` to `k` on `SimpleGraph.cycleGraph 8`. -/
theorem dist_cycleGraph_eight_zero (k : Fin 8) :
    (SimpleGraph.cycleGraph 8).dist 0 k = min k.val (8 - k.val) := by
  rw [SimpleGraph.dist_cycleGraph, SimpleGraph.cycleDist_def]
  fin_cases k <;> decide

/-- Rotational invariance of shortest-path distances on `SimpleGraph.cycleGraph 8`. -/
theorem dist_cycleGraph_eight_eq_sub (i j : Fin 8) :
    (SimpleGraph.cycleGraph 8).dist i j = (SimpleGraph.cycleGraph 8).dist 0 (j - i) := by
  have h := (cycleGraphEightRotIso i).dist_eq 0 (j - i)
  rw [cycleGraphEightRotIso_apply, cycleGraphEightRotIso_apply, zero_add, sub_add_cancel] at h
  exact h

/-- Reflection invariance of shortest-path distances from `0` on `SimpleGraph.cycleGraph 8`. -/
theorem dist_cycleGraph_eight_zero_neg (k : Fin 8) :
    (SimpleGraph.cycleGraph 8).dist 0 (-k) = (SimpleGraph.cycleGraph 8).dist 0 k := by
  have h := cycleGraphEightNegIso.dist_eq 0 k
  rw [cycleGraphEightNegIso_apply, cycleGraphEightNegIso_apply, neg_zero] at h
  exact h

private noncomputable def octagonPotential (k x : Fin 8) : ℝ :=
  if x.val ≤ k.val then ((k.val : ℝ) - (x.val : ℝ)) * (8 - (k.val : ℝ)) / 8
  else ((x.val : ℝ) - (k.val : ℝ)) * (k.val : ℝ) / 8

private lemma netCurrent_cycleGraph_eight (φ : Fin 8 → ℝ) (x : Fin 8) :
    ((SimpleGraph.cycleGraph 8).resistorNetwork 1).netCurrent φ x =
      2 * φ x - φ (x - 1) - φ (x + 1) := by
  rw [ResistorNetwork.netCurrent_apply]
  have hsub : ∑ y : Fin 8,
      ((SimpleGraph.cycleGraph 8).resistorNetwork 1).conductance x y * (φ x - φ y) =
      ∑ y ∈ (SimpleGraph.cycleGraph 8).neighborFinset x, (φ x - φ y) := by
    rw [← Finset.sum_subset (Finset.subset_univ ((SimpleGraph.cycleGraph 8).neighborFinset x))]
    · refine Finset.sum_congr rfl fun y hy ↦ ?_
      have hadj := ((SimpleGraph.cycleGraph 8).mem_neighborFinset x y).mp hy
      rw [SimpleGraph.resistorNetwork_conductance_of_adj one_pos hadj, inv_one, one_mul]
    · intro y _ hny
      have hnadj : ¬ (SimpleGraph.cycleGraph 8).Adj x y := fun h ↦
        hny (((SimpleGraph.cycleGraph 8).mem_neighborFinset x y).mpr h)
      rw [SimpleGraph.resistorNetwork_conductance_of_not_adj 1 hnadj, zero_mul]
  have hne : x - 1 ≠ x + 1 := by fin_cases x <;> decide
  rw [hsub, SimpleGraph.cycleGraph_neighborFinset (n := 6), Finset.sum_pair hne]; ring

private lemma isUnitPotential_octagonPotential {k : Fin 8} (hk : k ≠ 0) :
    ((SimpleGraph.cycleGraph 8).resistorNetwork 1).IsUnitPotential 0 k (octagonPotential k) := by
  rw [ResistorNetwork.isUnitPotential_iff_of_ne _ hk.symm]
  simp_rw [netCurrent_cycleGraph_eight]
  refine ⟨?_, ?_, fun x hx0 hxk ↦ ?_⟩
  · fin_cases k <;> [exact absurd rfl hk; norm_num [octagonPotential]; norm_num [octagonPotential];
      norm_num [octagonPotential]; norm_num [octagonPotential]; norm_num [octagonPotential];
      norm_num [octagonPotential]; norm_num [octagonPotential]]
  · fin_cases k <;> [exact absurd rfl hk; norm_num [octagonPotential]; norm_num [octagonPotential];
      norm_num [octagonPotential]; norm_num [octagonPotential]; norm_num [octagonPotential];
      norm_num [octagonPotential]; norm_num [octagonPotential]]
  · fin_cases k
    · exact absurd rfl hk
    all_goals fin_cases x <;>
      first | exact absurd rfl hx0 | exact absurd rfl hxk | norm_num [octagonPotential]

/-- Exact effective resistance between `0` and `k` in `SimpleGraph.cycleGraph 8` with unit edge
resistances: `R_eff(0, k) = k * (8 - k) / 8`. -/
theorem effectiveResistance_cycleGraph_eight_zero (k : Fin 8) :
    (SimpleGraph.cycleGraph 8).effectiveResistance 1 0 k =
      (k.val : ℝ) * (8 - (k.val : ℝ)) / 8 := by
  by_cases hk : k = 0
  · subst hk; rw [effectiveResistance_one_self]; norm_num
  · rw [SimpleGraph.effectiveResistance_def,
      ResistorNetwork.effectiveResistance_eq_of_isUnitPotential
        (isUnitPotential_octagonPotential hk)]
    simp [octagonPotential]

/-- Rotational invariance of effective resistances on `SimpleGraph.cycleGraph 8`. -/
theorem effectiveResistance_cycleGraph_eight_eq_sub (i j : Fin 8) :
    (SimpleGraph.cycleGraph 8).effectiveResistance 1 i j =
      (SimpleGraph.cycleGraph 8).effectiveResistance 1 0 (j - i) := by
  have h := SimpleGraph.effectiveResistance_map_iso (cycleGraphEightRotIso i) 1 0 (j - i)
  simpa [sub_add_cancel] using h

/-- Reflection invariance of effective resistances from `0` on `SimpleGraph.cycleGraph 8`. -/
theorem effectiveResistance_cycleGraph_eight_zero_neg (k : Fin 8) :
    (SimpleGraph.cycleGraph 8).effectiveResistance 1 0 (-k) =
      (SimpleGraph.cycleGraph 8).effectiveResistance 1 0 k := by
  have h := SimpleGraph.effectiveResistance_map_iso cycleGraphEightNegIso 1 0 k
  simpa using h

/-- The sum of shortest-path distances from any vertex `i : Fin 8` across `SimpleGraph.cycleGraph 8`
equals `16`. -/
theorem sum_dist_cycleGraph_eight (i : Fin 8) :
    (∑ j : Fin 8, ((SimpleGraph.cycleGraph 8).dist i j : ℝ)) = 16 := by
  have hrot : (∑ j : Fin 8, ((SimpleGraph.cycleGraph 8).dist i j : ℝ)) =
      ∑ k : Fin 8, ((SimpleGraph.cycleGraph 8).dist 0 k : ℝ) :=
    Fintype.sum_equiv (Equiv.subRight i) _ _ fun j ↦
      congrArg Nat.cast (dist_cycleGraph_eight_eq_sub i j)
  rw [hrot]; simp only [dist_cycleGraph_eight_zero, Fin.sum_univ_eight]; norm_num

/-- The sum of unit effective resistances from any vertex `i : Fin 8` across
`SimpleGraph.cycleGraph 8` equals `21 / 2`. -/
theorem sum_effectiveResistance_cycleGraph_eight (i : Fin 8) :
    (∑ j : Fin 8, (SimpleGraph.cycleGraph 8).effectiveResistance 1 i j) = 21 / 2 := by
  have hrot : (∑ j : Fin 8, (SimpleGraph.cycleGraph 8).effectiveResistance 1 i j) =
      ∑ k : Fin 8, (SimpleGraph.cycleGraph 8).effectiveResistance 1 0 k :=
    Fintype.sum_equiv (Equiv.subRight i) _ _ fun j ↦
      effectiveResistance_cycleGraph_eight_eq_sub i j
  rw [hrot]; simp only [effectiveResistance_cycleGraph_eight_zero, Fin.sum_univ_eight]; norm_num

/-- Exact Gutman index of the octagon: `gutmanIndex (SimpleGraph.cycleGraph 8) = 256`. -/
@[simp, grind =]
theorem gutmanIndex_cycleGraph_eight : gutmanIndex (SimpleGraph.cycleGraph 8) = 256 := by
  rw [gutmanIndex_eq_sum_degree]
  simp_rw [degree_cycleGraph_eight, Nat.cast_ofNat, ← Finset.mul_sum, sum_dist_cycleGraph_eight]
  norm_num

/-- Exact Schultz index of the octagon: `schultzIndex (SimpleGraph.cycleGraph 8) = 256`. -/
@[simp, grind =]
theorem schultzIndex_cycleGraph_eight : schultzIndex (SimpleGraph.cycleGraph 8) = 256 := by
  rw [schultzIndex_eq_sum_degree]
  simp_rw [degree_cycleGraph_eight, Nat.cast_ofNat, ← Finset.mul_sum, sum_dist_cycleGraph_eight]
  norm_num

/-- Exact Kirchhoff index of the octagon: `kirchhoffIndex (SimpleGraph.cycleGraph 8) = 42`. -/
@[simp, grind =]
theorem kirchhoffIndex_cycleGraph_eight : kirchhoffIndex (SimpleGraph.cycleGraph 8) = 42 := by
  rw [kirchhoffIndex_def]; simp_rw [sum_effectiveResistance_cycleGraph_eight]; norm_num

/-- Exact multiplicative degree-Kirchhoff index of the octagon:
`mulDegreeKirchhoffIndex (SimpleGraph.cycleGraph 8) = 168`. -/
@[simp, grind =]
theorem mulDegreeKirchhoffIndex_cycleGraph_eight :
    mulDegreeKirchhoffIndex (SimpleGraph.cycleGraph 8) = 168 := by
  rw [mulDegreeKirchhoffIndex_eq_sum_degree]
  simp_rw [degree_cycleGraph_eight, Nat.cast_ofNat, ← Finset.mul_sum,
    sum_effectiveResistance_cycleGraph_eight]; norm_num

/-- Exact additive degree-Kirchhoff index of the octagon:
`addDegreeKirchhoffIndex (SimpleGraph.cycleGraph 8) = 168`. -/
@[simp, grind =]
theorem addDegreeKirchhoffIndex_cycleGraph_eight :
    addDegreeKirchhoffIndex (SimpleGraph.cycleGraph 8) = 168 := by
  rw [addDegreeKirchhoffIndex_eq_sum_degree]
  simp_rw [degree_cycleGraph_eight, Nat.cast_ofNat, ← Finset.mul_sum,
    sum_effectiveResistance_cycleGraph_eight]; norm_num

/-! ### 5. One-Step Octagon Bridge-Attachment Formulas -/

section OctagonAttachment

variable {V : Type*}

/-- Rooted degree-weighted distance sum on a terminal octagon attached at `0 : Fin 8`. -/
theorem sum_terminalOctagon_deg_mul_dist (k : Fin 8) :
    (∑ j : Fin 8, ((2 : ℝ) + if j = 0 then 1 else 0) *
      ((SimpleGraph.cycleGraph 8).dist k j : ℝ)) =
      32 + ((SimpleGraph.cycleGraph 8).dist 0 k : ℝ) := by
  simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, sum_dist_cycleGraph_eight, ite_mul,
    one_mul, zero_mul]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [(SimpleGraph.cycleGraph 8).dist_comm]; ring

/-- Rooted degree-weighted effective resistance sum on a terminal octagon attached at `0 : Fin 8`.
-/
theorem sum_terminalOctagon_deg_mul_effectiveResistance (k : Fin 8) :
    (∑ j : Fin 8, ((2 : ℝ) + if j = 0 then 1 else 0) *
      (SimpleGraph.cycleGraph 8).effectiveResistance 1 k j) =
      21 + (SimpleGraph.cycleGraph 8).effectiveResistance 1 0 k := by
  simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_effectiveResistance_cycleGraph_eight, ite_mul, one_mul, zero_mul]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [effectiveResistance_one_symm (SimpleGraph.cycleGraph 8) k 0]; ring

private lemma octagon_bridge_deg_sums (kH : Fin 8 → Fin 8 → ℝ)
    (hkH_diag : kH 0 0 = 0) (S_H : ℝ) (hSH : ∀ b₁ : Fin 8, (∑ b₂ : Fin 8, kH b₁ b₂) = S_H) :
    (∑ b : Fin 8, ((2 : ℝ) + if b = 0 then 1 else 0)) = 17 ∧
      (∑ b : Fin 8, ((2 : ℝ) + if b = 0 then 1 else 0) * (1 + kH 0 b)) = 17 + 2 * S_H := by
  have h0 := hSH 0; simp only [Fin.sum_univ_eight] at h0
  exact ⟨by simp [Fin.sum_univ_eight]; norm_num, by simp [Fin.sum_univ_eight]; linarith [hkH_diag]⟩

private def bridgeDegAux [DecidableEq V] (u : V) (dG : V → ℝ) : V ⊕ Fin 8 → ℝ
  | .inl a => dG a + if a = u then 1 else 0
  | .inr b => (2 : ℝ) + if b = 0 then 1 else 0

private def bridgeKerAux (u : V) (kG : V → V → ℝ) (kH : Fin 8 → Fin 8 → ℝ) :
    V ⊕ Fin 8 → V ⊕ Fin 8 → ℝ
  | .inl a₁, .inl a₂ => kG a₁ a₂ | .inl a, .inr b => kG a u + 1 + kH 0 b
  | .inr b, .inl a => kH b 0 + 1 + kG u a | .inr b₁, .inr b₂ => kH b₁ b₂

private lemma ncard_bridgeAttach_octagon_eq [Finite V] [DecidableEq V] (G : SimpleGraph V) (u : V)
    (x : V ⊕ Fin 8) :
    (((bridgeAttach G (SimpleGraph.cycleGraph 8) u 0).neighborSet x).ncard : ℝ) =
      bridgeDegAux u (fun a ↦ ((G.neighborSet a).ncard : ℝ)) x := by
  rcases x with a | b
  · simp [bridgeDegAux, ncard_neighborSet_bridgeAttach_inl]
  · simp [bridgeDegAux, ncard_neighborSet_bridgeAttach_inr]

private lemma dist_bridgeAttach_octagon_eq {G : SimpleGraph V} (hG : G.Connected) (u : V)
    (x y : V ⊕ Fin 8) :
    ((bridgeAttach G (SimpleGraph.cycleGraph 8) u 0).dist x y : ℝ) =
      bridgeKerAux u (fun a₁ a₂ ↦ (G.dist a₁ a₂ : ℝ))
        (fun b₁ b₂ ↦ ((SimpleGraph.cycleGraph 8).dist b₁ b₂ : ℝ)) x y := by
  rcases x with a₁ | b₁ <;> rcases y with a₂ | b₂
  · simp [bridgeKerAux, dist_bridgeAttach_inl hG]
  · simp [bridgeKerAux, dist_bridgeAttach_inl_inr hG connected_cycleGraph_eight]
  · simp [bridgeKerAux, dist_bridgeAttach_inr_inl hG connected_cycleGraph_eight]
  · simp [bridgeKerAux, dist_bridgeAttach_inr connected_cycleGraph_eight]

variable [Fintype V]

private lemma bridge_octagon_mul_kernel [DecidableEq V] (u : V) (dG : V → ℝ)
    (kG : V → V → ℝ) (hkG_symm : ∀ a₁ a₂, kG a₁ a₂ = kG a₂ a₁) (hkG_diag : kG u u = 0)
    (kH : Fin 8 → Fin 8 → ℝ) (hkH_symm : ∀ b₁ b₂, kH b₁ b₂ = kH b₂ b₁) (hkH_diag : kH 0 0 = 0)
    (S_H : ℝ) (hSH : ∀ b₁ : Fin 8, (∑ b₂ : Fin 8, kH b₁ b₂) = S_H) :
    (1 / 2 : ℝ) * ∑ x : V ⊕ Fin 8, ∑ y : V ⊕ Fin 8,
        bridgeDegAux u dG x * bridgeDegAux u dG y * bridgeKerAux u kG kH x y =
      (1 / 2 : ℝ) * (∑ a₁ : V, ∑ a₂ : V, dG a₁ * dG a₂ * kG a₁ a₂) +
        18 * (∑ a : V, dG a * kG a u) + (17 + 2 * S_H) * (∑ a : V, dG a) + (20 * S_H + 17) := by
  obtain ⟨hH1, hH2⟩ := octagon_bridge_deg_sums kH hkH_diag S_H hSH
  simp_rw [Fintype.sum_sum_type, bridgeDegAux, bridgeKerAux]
  have hLL : ∑ a₁ : V, ∑ a₂ : V,
      (dG a₁ + if a₁ = u then 1 else 0) * (dG a₂ + if a₂ = u then 1 else 0) * kG a₁ a₂ =
      (∑ a₁ : V, ∑ a₂ : V, dG a₁ * dG a₂ * kG a₁ a₂) + 2 * ∑ a : V, dG a * kG a u := by
    have hexp : ∀ a₁ a₂ : V,
        (dG a₁ + if a₁ = u then 1 else 0) * (dG a₂ + if a₂ = u then 1 else 0) * kG a₁ a₂ =
          dG a₁ * dG a₂ * kG a₁ a₂ + (if a₁ = u then dG a₂ * kG a₁ a₂ else 0) +
            (if a₂ = u then dG a₁ * kG a₁ a₂ else 0) +
            (if a₁ = u then (if a₂ = u then kG a₁ a₂ else 0) else 0) :=
      fun _ _ ↦ by split_ifs <;> ring
    simp_rw [hexp, Finset.sum_add_distrib]
    have h1 : (∑ a₁ : V, ∑ a₂ : V, if a₁ = u then dG a₂ * kG a₁ a₂ else 0) =
        ∑ a : V, dG a * kG a u := by
      have hi : ∀ a₁ : V, (∑ a₂ : V, if a₁ = u then dG a₂ * kG a₁ a₂ else 0) =
          if a₁ = u then ∑ a₂ : V, dG a₂ * kG a₁ a₂ else 0 := fun a₁ ↦ by split_ifs <;> simp
      simp_rw [hi]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact Finset.sum_congr rfl fun a _ ↦ by rw [hkG_symm u a]
    have h2 : (∑ a₁ : V, ∑ a₂ : V, if a₂ = u then dG a₁ * kG a₁ a₂ else 0) =
        ∑ a : V, dG a * kG a u := Finset.sum_congr rfl fun a _ ↦ by
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have h3 : (∑ a₁ : V, ∑ a₂ : V, if a₁ = u then (if a₂ = u then kG a₁ a₂ else 0) else 0) = 0 :=
      Finset.sum_eq_zero fun a₁ _ ↦ Finset.sum_eq_zero fun a₂ _ ↦ by
        split_ifs with h1 h2; · subst h1; subst h2; exact hkG_diag
        all_goals rfl
    rw [h1, h2, h3]; ring
  have hLR : ∑ a : V, ∑ b : Fin 8,
      (dG a + if a = u then 1 else 0) * ((2 : ℝ) + if b = 0 then 1 else 0) *
        (kG a u + 1 + kH 0 b) =
      17 * (∑ a : V, dG a * kG a u) + (17 + 2 * S_H) * ((∑ a : V, dG a) + 1) := by
    have hinner : ∀ a : V, (∑ b : Fin 8,
        (dG a + if a = u then 1 else 0) * ((2 : ℝ) + if b = 0 then 1 else 0) *
          (kG a u + 1 + kH 0 b)) =
        (dG a + if a = u then 1 else 0) * (17 * kG a u + (17 + 2 * S_H)) := fun a ↦ by
      have hlin : ∀ b : Fin 8,
          (dG a + if a = u then 1 else 0) * ((2 : ℝ) + if b = 0 then 1 else 0) *
            (kG a u + 1 + kH 0 b) =
          (dG a + if a = u then 1 else 0) *
            (((2 : ℝ) + if b = 0 then 1 else 0) * kG a u +
              ((2 : ℝ) + if b = 0 then 1 else 0) * (1 + kH 0 b)) := fun _ ↦ by ring
      simp_rw [hlin, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, hH1, hH2]
    have hsplit : ∀ a : V,
        (dG a + if a = u then 1 else 0) * (17 * kG a u + (17 + 2 * S_H)) =
          17 * (dG a * kG a u) + (17 + 2 * S_H) * dG a +
            (if a = u then 17 * kG a u + (17 + 2 * S_H) else 0) := fun _ ↦ by split_ifs <;> ring
    simp_rw [hinner, hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hkG_diag, mul_zero, zero_add]
    ring
  have hRL : ∑ b : Fin 8, ∑ a : V,
      ((2 : ℝ) + if b = 0 then 1 else 0) * (dG a + if a = u then 1 else 0) *
        (kH b 0 + 1 + kG u a) =
      ∑ a : V, ∑ b : Fin 8,
        (dG a + if a = u then 1 else 0) * ((2 : ℝ) + if b = 0 then 1 else 0) *
          (kG a u + 1 + kH 0 b) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
      rw [hkG_symm u a, hkH_symm b 0]; ring
  have hRR : ∑ b₁ : Fin 8, ∑ b₂ : Fin 8,
      ((2 : ℝ) + if b₁ = 0 then 1 else 0) * ((2 : ℝ) + if b₂ = 0 then 1 else 0) * kH b₁ b₂ =
      36 * S_H := by
    have hrow : ∀ b₁ : Fin 8,
        (∑ b₂ : Fin 8, ((2 : ℝ) + if b₂ = 0 then 1 else 0) * kH b₁ b₂) = 2 * S_H + kH b₁ 0 :=
      fun b₁ ↦ by
        simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hSH b₁, ite_mul, one_mul,
          zero_mul]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp_rw [mul_assoc, ← Finset.mul_sum, hrow]
    have hexp : ∀ b₁ : Fin 8,
        ((2 : ℝ) + if b₁ = 0 then 1 else 0) * (2 * S_H + kH b₁ 0) =
          ((2 : ℝ) + if b₁ = 0 then 1 else 0) * (2 * S_H) + 2 * kH 0 b₁ +
            (if b₁ = 0 then kH 0 b₁ else 0) := fun b₁ ↦ by
      rw [hkH_symm b₁ 0]; split_ifs <;> ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.sum_mul, hH1, ← Finset.mul_sum, hSH 0]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hkH_diag]; ring
  simp_rw [Finset.sum_add_distrib]; rw [hRL, hLL, hLR, hRR]; ring

private lemma bridge_octagon_add_kernel [DecidableEq V] (u : V) (dG : V → ℝ)
    (kG : V → V → ℝ) (hkG_symm : ∀ a₁ a₂, kG a₁ a₂ = kG a₂ a₁) (hkG_diag : kG u u = 0)
    (kH : Fin 8 → Fin 8 → ℝ) (hkH_symm : ∀ b₁ b₂, kH b₁ b₂ = kH b₂ b₁) (hkH_diag : kH 0 0 = 0)
    (S_H : ℝ) (hSH : ∀ b₁ : Fin 8, (∑ b₂ : Fin 8, kH b₁ b₂) = S_H) :
    ∑ x : V ⊕ Fin 8, ∑ y : V ⊕ Fin 8, bridgeDegAux u dG x * bridgeKerAux u kG kH x y =
      (∑ a₁ : V, ∑ a₂ : V, dG a₁ * kG a₁ a₂) +
        8 * (∑ a : V, dG a * kG a u) + 18 * (∑ a : V, kG a u) +
        (8 + S_H) * (∑ a : V, dG a) + (17 + 2 * S_H) * (Fintype.card V : ℝ) +
        (18 * S_H + 8) := by
  obtain ⟨hH1, hH2⟩ := octagon_bridge_deg_sums kH hkH_diag S_H hSH
  simp_rw [Fintype.sum_sum_type, Finset.sum_add_distrib, bridgeDegAux, bridgeKerAux]
  have hLL : ∑ a₁ : V, ∑ a₂ : V, (dG a₁ + if a₁ = u then 1 else 0) * kG a₁ a₂ =
      (∑ a₁ : V, ∑ a₂ : V, dG a₁ * kG a₁ a₂) + ∑ a : V, kG a u := by
    simp_rw [add_mul, Finset.sum_add_distrib]; congr 1
    have hi : ∀ a₁ : V, (∑ a₂ : V, (if a₁ = u then (1 : ℝ) else 0) * kG a₁ a₂) =
        if a₁ = u then ∑ a₂ : V, kG a₁ a₂ else 0 := fun _ ↦ by split_ifs <;> simp
    simp_rw [hi]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact Finset.sum_congr rfl fun a _ ↦ hkG_symm u a
  have hLR : ∑ a : V, ∑ b : Fin 8, (dG a + if a = u then 1 else 0) * (kG a u + 1 + kH 0 b) =
      8 * (∑ a : V, dG a * kG a u) + (8 + S_H) * ((∑ a : V, dG a) + 1) := by
    have hb : ∀ a : V, (∑ b : Fin 8, (kG a u + 1 + kH 0 b)) = 8 * kG a u + (8 + S_H) := fun a ↦ by
      simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, hSH 0]; ring
    have hexp : ∀ a : V, (dG a + if a = u then 1 else 0) * (8 * kG a u + (8 + S_H)) =
        8 * (dG a * kG a u) + (8 + S_H) * dG a +
          (if a = u then 8 * kG a u + (8 + S_H) else 0) := fun _ ↦ by split_ifs <;> ring
    simp_rw [← Finset.mul_sum, hb, hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hkG_diag, mul_zero, zero_add]
    ring
  have hRL : ∑ b : Fin 8, ∑ a : V,
      ((2 : ℝ) + if b = 0 then 1 else 0) * (kH b 0 + 1 + kG u a) =
      17 * (∑ a : V, kG a u) + (17 + 2 * S_H) * (Fintype.card V : ℝ) := by
    rw [Finset.sum_comm]
    have hinner : ∀ a : V,
        (∑ b : Fin 8, ((2 : ℝ) + if b = 0 then 1 else 0) * (kH b 0 + 1 + kG u a)) =
          17 * kG a u + (17 + 2 * S_H) := fun a ↦ by
      have hlin : ∀ b : Fin 8, ((2 : ℝ) + if b = 0 then 1 else 0) * (kH b 0 + 1 + kG u a) =
          ((2 : ℝ) + if b = 0 then 1 else 0) * kG a u +
            ((2 : ℝ) + if b = 0 then 1 else 0) * (1 + kH 0 b) := fun b ↦ by
        rw [hkG_symm u a, hkH_symm b 0]; ring
      simp_rw [hlin, Finset.sum_add_distrib, ← Finset.sum_mul, hH1, hH2]
    simp_rw [hinner, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]; ring
  have hRR : ∑ b₁ : Fin 8, ∑ b₂ : Fin 8, ((2 : ℝ) + if b₁ = 0 then 1 else 0) * kH b₁ b₂ =
      17 * S_H := by
    simp_rw [← Finset.mul_sum, hSH, ← Finset.sum_mul, hH1]
  rw [hLL, hLR, hRL, hRR]; ring

private lemma effectiveResistance_bridgeAttach_octagon_eq {G : SimpleGraph V}
    (hG : G.Connected) (u : V) (x y : V ⊕ Fin 8) :
    (bridgeAttach G (SimpleGraph.cycleGraph 8) u 0).effectiveResistance 1 x y =
      bridgeKerAux u (G.effectiveResistance 1)
        ((SimpleGraph.cycleGraph 8).effectiveResistance 1) x y := by
  rcases x with a₁ | b₁ <;> rcases y with a₂ | b₂
  · simp [bridgeKerAux, effectiveResistance_bridgeAttach_inl hG]
  · simp [bridgeKerAux, effectiveResistance_bridgeAttach_inl_inr hG connected_cycleGraph_eight]
  · simp [bridgeKerAux, effectiveResistance_bridgeAttach_inr_inl hG connected_cycleGraph_eight]
  · simp [bridgeKerAux, effectiveResistance_bridgeAttach_inr connected_cycleGraph_eight]

/-- One-step Gutman index recurrence when attaching `SimpleGraph.cycleGraph 8` at `0 : Fin 8`
to `u : V` of a connected finite simple graph `G`. -/
theorem gutmanIndex_bridgeAttach_cycleGraph_eight {G : SimpleGraph V} (hG : G.Connected) (u : V) :
    gutmanIndex (bridgeAttach G (SimpleGraph.cycleGraph 8) u 0) =
      gutmanIndex G + 18 * (∑ a : V, ((G.neighborSet a).ncard : ℝ) * (G.dist a u : ℝ)) +
        49 * (∑ a : V, ((G.neighborSet a).ncard : ℝ)) + 337 := by
  classical
  rw [gutmanIndex_def, gutmanIndex_def]
  simp_rw [ncard_bridgeAttach_octagon_eq, dist_bridgeAttach_octagon_eq hG]
  rw [bridge_octagon_mul_kernel u (fun a ↦ ((G.neighborSet a).ncard : ℝ))
    (fun a₁ a₂ ↦ (G.dist a₁ a₂ : ℝ)) (fun _ _ ↦ by rw [G.dist_comm]) (by simp)
    (fun b₁ b₂ ↦ ((SimpleGraph.cycleGraph 8).dist b₁ b₂ : ℝ))
    (fun _ _ ↦ by rw [(SimpleGraph.cycleGraph 8).dist_comm]) (by simp)
    16 sum_dist_cycleGraph_eight]; ring

/-- One-step Schultz index recurrence when attaching `SimpleGraph.cycleGraph 8` at `0 : Fin 8`
to `u : V` of a connected finite simple graph `G`. -/
theorem schultzIndex_bridgeAttach_cycleGraph_eight {G : SimpleGraph V} (hG : G.Connected) (u : V) :
    schultzIndex (bridgeAttach G (SimpleGraph.cycleGraph 8) u 0) =
      schultzIndex G + 8 * (∑ a : V, ((G.neighborSet a).ncard : ℝ) * (G.dist a u : ℝ)) +
        18 * (∑ a : V, (G.dist a u : ℝ)) +
        24 * (∑ a : V, ((G.neighborSet a).ncard : ℝ)) + 49 * (Fintype.card V : ℝ) + 296 := by
  classical
  rw [schultzIndex_eq_sum_ncard_mul_dist, schultzIndex_eq_sum_ncard_mul_dist]
  simp_rw [ncard_bridgeAttach_octagon_eq, dist_bridgeAttach_octagon_eq hG]
  rw [bridge_octagon_add_kernel u (fun a ↦ ((G.neighborSet a).ncard : ℝ))
    (fun a₁ a₂ ↦ (G.dist a₁ a₂ : ℝ)) (fun _ _ ↦ by rw [G.dist_comm]) (by simp)
    (fun b₁ b₂ ↦ ((SimpleGraph.cycleGraph 8).dist b₁ b₂ : ℝ))
    (fun _ _ ↦ by rw [(SimpleGraph.cycleGraph 8).dist_comm]) (by simp)
    16 sum_dist_cycleGraph_eight]; ring

/-- One-step multiplicative degree-Kirchhoff index recurrence when attaching
`SimpleGraph.cycleGraph 8` at `0 : Fin 8` to `u : V` of a connected finite simple graph `G`. -/
theorem mulDegreeKirchhoffIndex_bridgeAttach_cycleGraph_eight
    {G : SimpleGraph V} (hG : G.Connected) (u : V) :
    mulDegreeKirchhoffIndex (bridgeAttach G (SimpleGraph.cycleGraph 8) u 0) =
      mulDegreeKirchhoffIndex G +
        18 * (∑ a : V, ((G.neighborSet a).ncard : ℝ) * G.effectiveResistance 1 a u) +
        38 * (∑ a : V, ((G.neighborSet a).ncard : ℝ)) + 227 := by
  classical
  rw [mulDegreeKirchhoffIndex_def, mulDegreeKirchhoffIndex_def]
  simp_rw [ncard_bridgeAttach_octagon_eq, effectiveResistance_bridgeAttach_octagon_eq hG]
  rw [bridge_octagon_mul_kernel u (fun a ↦ ((G.neighborSet a).ncard : ℝ))
    (G.effectiveResistance 1) (effectiveResistance_one_symm G) (effectiveResistance_one_self G u)
    ((SimpleGraph.cycleGraph 8).effectiveResistance 1)
    (effectiveResistance_one_symm (SimpleGraph.cycleGraph 8))
    (effectiveResistance_one_self (SimpleGraph.cycleGraph 8) 0)
    (21 / 2) sum_effectiveResistance_cycleGraph_eight]; ring

/-- One-step additive degree-Kirchhoff index recurrence when attaching `SimpleGraph.cycleGraph 8`
at `0 : Fin 8` to `u : V` of a connected finite simple graph `G`. -/
theorem addDegreeKirchhoffIndex_bridgeAttach_cycleGraph_eight
    {G : SimpleGraph V} (hG : G.Connected) (u : V) :
    addDegreeKirchhoffIndex (bridgeAttach G (SimpleGraph.cycleGraph 8) u 0) =
      addDegreeKirchhoffIndex G +
        8 * (∑ a : V, ((G.neighborSet a).ncard : ℝ) * G.effectiveResistance 1 a u) +
        18 * (∑ a : V, G.effectiveResistance 1 a u) +
        (37 / 2 : ℝ) * (∑ a : V, ((G.neighborSet a).ncard : ℝ)) +
        38 * (Fintype.card V : ℝ) + 197 := by
  classical
  rw [addDegreeKirchhoffIndex_eq_sum_ncard_mul_effectiveResistance,
    addDegreeKirchhoffIndex_eq_sum_ncard_mul_effectiveResistance]
  simp_rw [ncard_bridgeAttach_octagon_eq, effectiveResistance_bridgeAttach_octagon_eq hG]
  rw [bridge_octagon_add_kernel u (fun a ↦ ((G.neighborSet a).ncard : ℝ))
    (G.effectiveResistance 1) (effectiveResistance_one_symm G) (effectiveResistance_one_self G u)
    ((SimpleGraph.cycleGraph 8).effectiveResistance 1)
    (effectiveResistance_one_symm (SimpleGraph.cycleGraph 8))
    (effectiveResistance_one_self (SimpleGraph.cycleGraph 8) 0)
    (21 / 2) sum_effectiveResistance_cycleGraph_eight]; ring

end OctagonAttachment
end Octagon
end Papers.arxiv_2203_12923
end

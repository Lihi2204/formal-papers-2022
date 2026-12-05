module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Song Dai, "A Remark on the Rigidity of
   Delaunay Triangulated Plane", arXiv:2208.04304 (v1), https://arxiv.org/abs/2208.04304. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_04304.BoundedToRigid
public import Papers.arxiv_2208_04304.Boundedness
public import Papers.arxiv_2208_04304.EuclideanPreliminaries
public import Papers.arxiv_2208_04304.HexagonalPlane
public import Papers.arxiv_2208_04304.HyperbolicEmbedding

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Main Rigidity Theorems for Uniformly Delaunay and Uniformly Acute Triangulated Planes

This module formalizes in Lean with standard axioms the two main rigidity theorems of Song Dai's
paper *A Remark on the Rigidity of Delaunay Triangulated Plane* (`arXiv:2208.04304v1`), together
with joint intended-domain non-vacuity theorems on the infinite equilateral hexagonal plane and
explicit counterexamples documenting the Section 1–3 source discrepancies (cotangent-weight
symbol reuse,
inverted scaling displays vs. Lemma `\label{Ehconf}`, and uncentered Euclidean circumcircle
non-invariance under Poincaré disc isometries).

## Main declarations

- `rigidity_of_uniformlyDelaunay_triangulated_plane`: Theorem `\label{main Delaunay}` — any
  discrete conformal factor `u : V → ℝ` between an `ε`-uniformly nondegenerate, `δ₁`-uniformly
  Delaunay geodesic homeomorphism `φ : |T| → ℂ` and an `ε'`-uniformly nondegenerate, Delaunay
  geodesic embedding `φ' : |T| → ℂ` is constant on `V`.
- `rigidity_of_uniformlyAcute_triangulated_plane`: Theorem `\label{main acute}` (Theorem 1.2 in
  Wu 2022) — same conclusion when both `l(φ)` and `l(φ')` are uniformly nondegenerate and
  uniformly acute.
- `rigidity_of_uniformlyDelaunay_triangulated_plane_isDiscretelyConformal` and
  `rigidity_of_uniformlyAcute_triangulated_plane_isDiscretelyConformal`: `IsDiscretelyConformal`
  variants concluding `∃ c : ℝ, ∀ a b : V, ...`.
- `hexPlane_mainTheorems_nonvacuity`: joint non-vacuity check verifying all hypotheses of both
  main theorems simultaneously on `hexPlaneComplex`, `hexPlaneMap`, and its positive dilations.
- `cotanWeight_lt_eps_uniformlyDelaunay_counterexample`: explicit 2-triangle Euclidean embedding
  where `IsUniformlyDelaunay T l ε` holds with `ε = π / 3` while `cotanWeight T l 0 1 = 3 / 4 < ε`.
- `inverted_scaling_display_counterexample`: explicit 2-triangle unit-disc pair showing the
  inverted scaling displays on lines 71 and 132 conflict with Lemma `\label{Ehconf}` (line 191).
- `hyperbolic_circumcircle_moebius_counterexample`: explicit 2-triangle hyperbolic geodesic
  embedding satisfying the uncentered Euclidean circumdisk condition on line 133 whose
  vertex-centered Poincaré isometry image violates it (refuting line 217 under the uncentered
  definition; all in namespace `Papers.«arxiv-2208.04304»`).

## Source correspondence

Corresponds to `Delaunay.tex` (`arXiv:2208.04304v1`):
- Section 1, line 71 and Section 2, line 132 vs. line 191:
  `inverted_scaling_display_counterexample`.
- Section 1, line 95: `cotanWeight_lt_eps_uniformlyDelaunay_counterexample`.
- Section 1, Theorem 1.1 (`\label{main acute}`, lines 103–105):
  `rigidity_of_uniformlyAcute_triangulated_plane`,
  `rigidity_of_uniformlyAcute_triangulated_plane_isDiscretelyConformal`.
- Section 1, Theorem 1.2 (`\label{main Delaunay}`, lines 107–109) and Section 4 (lines 289):
  `rigidity_of_uniformlyDelaunay_triangulated_plane`,
  `rigidity_of_uniformlyDelaunay_triangulated_plane_isDiscretelyConformal`.
- Section 2, line 133 and Section 3, line 217:
  `hyperbolic_circumcircle_moebius_counterexample`.

## Formalization notes

- Section 1, line 95 (`arXiv:2208.04304v1`) reuses the symbol $\epsilon$ in
  $\eta \ge \epsilon > 0$ under the $\epsilon$-uniformly Delaunay condition
  $\theta^k_{ij} + \theta^l_{ij} \le \pi - \epsilon$. In
  `cotanWeight_lt_eps_uniformlyDelaunay_counterexample`, the two-triangle planar embedding on
  `Fin 4` satisfies `IsUniformlyDelaunay` with `ε = π / 3` while
  `cotanWeight T l 0 1 = 3 / 4 < π / 3`; the sharp lower bound in terms of the angle gap
  $\epsilon$ is $\eta_{ij} \ge \tan(\epsilon / 2)$ (`cotanWeight_ge_tan_half_of_two_opp`).
- Section 1, line 71 and Section 2, line 132 (`arXiv:2208.04304v1`) display the inverted scaling
  relations beside $l' = u * l$ and $l^{h\prime} = u^h *^h l^h$, which conflict with Lemma
  `\label{Ehconf}` (line 191); see `inverted_scaling_display_counterexample`.
- Section 2, line 133 and Section 3, line 217 (`arXiv:2208.04304v1`): the uncentered Euclidean
  circumdisk condition in $\mathbb{D}$ is not invariant under `PoincareDisc` Möbius isometries when
  the circumcircle exits $\mathbb{D}$; see `hyperbolic_circumcircle_moebius_counterexample`.
-/

public section

namespace Papers.arxiv_2208_04304

open DiscreteConformal PreAbstractSimplicialComplex AbstractSimplicialComplex TauCeti TauCeti.Green
open scoped ComplexConjugate Real

/-! ### 1. Main Rigidity Theorems (`\label{main Delaunay}` and `\label{main acute}`) -/

section MainRigidity

private lemma isUniformlyNondegenerate_min {V : Type*} {T : AbstractSimplicialComplex V}
    {l : V → V → ℝ} {ε₁ ε₂ : ℝ} (h1 : IsUniformlyNondegenerate T l ε₁) (h2 : 0 < ε₂)
    (hle : ε₂ ≤ ε₁) : IsUniformlyNondegenerate T l ε₂ :=
  ⟨h2, fun i j k htri ↦ le_trans hle (h1.2 i j k htri)⟩

private lemma isUniformlyAcute_min {V : Type*} {T : AbstractSimplicialComplex V}
    {l : V → V → ℝ} {ε₁ ε₂ : ℝ} (h1 : IsUniformlyAcute T l ε₁) (h2 : 0 < ε₂)
    (hle : ε₂ ≤ ε₁) : IsUniformlyAcute T l ε₂ :=
  ⟨h2, fun i j k htri ↦ le_trans (h1.2 i j k htri) (by linarith)⟩

/-- **Main Theorem (`\label{main Delaunay}`)**: Let `T` be a locally finite triangulated surface,
let `φ : T.Realization → ℂ` be a geodesic homeomorphism onto `ℂ` whose induced PL metric is
`ε`-uniformly nondegenerate and `δ₁`-uniformly Delaunay, and let `φ' : T.Realization → ℂ` be a
geodesic embedding into `ℂ` whose induced PL metric is `ε'`-uniformly nondegenerate and Delaunay.
If `l(φ') = conformalScale u l(φ)` on all $1$-skeleton edges of `T`, then `u` is constant on `V`. -/
theorem rigidity_of_uniformlyDelaunay_triangulated_plane {V : Type*}
    {T : AbstractSimplicialComplex V} (hsurf : IsLocallyFiniteSurface T)
    {φ φ' : T.Realization → ℂ} (hφ : IsGeodesicHomeomorphism T φ)
    (hφ' : IsGeodesicEmbedding T φ') {ε ε' δ₁ : ℝ}
    (hnd : IsUniformlyNondegenerate T (inducedMetric T φ) ε)
    (hudel : IsUniformlyDelaunay T (inducedMetric T φ) δ₁)
    (hnd' : IsUniformlyNondegenerate T (inducedMetric T φ') ε')
    (hdel' : IsDelaunay T (inducedMetric T φ')) {u : V → ℝ}
    (hconf : ∀ a b : V, T.oneSkeleton.Adj a b →
      inducedMetric T φ' a b = conformalScale u (inducedMetric T φ) a b) :
    ∀ a b : V, u a = u b := by
  let ε₀ : ℝ := min ε ε'
  have hε₀_pos : 0 < ε₀ := lt_min hnd.1 hnd'.1
  have hnd₀ : IsUniformlyNondegenerate T (inducedMetric T φ) ε₀ :=
    isUniformlyNondegenerate_min hnd hε₀_pos (min_le_left _ _)
  have hnd'₀ : IsUniformlyNondegenerate T (inducedMetric T φ') ε₀ :=
    isUniformlyNondegenerate_min hnd' hε₀_pos (min_le_right _ _)
  have hbdd : ∃ B : ℝ, ∀ v : V, |u v| ≤ B :=
    boundedness_of_conformal_factor hsurf hφ hφ' hnd₀ hnd'₀ hudel.isDelaunay hdel' hconf
  exact constant_of_bounded_conformal_factor hsurf hφ hφ' hnd₀ hudel hdel' hconf hbdd

/-- **Theorem `\label{main acute}` (Theorem 1.2 in Wu 2022)**: Let `T` be a locally finite
triangulated surface, let `φ : T.Realization → ℂ` be a geodesic homeomorphism onto `ℂ`, and let
`φ' : T.Realization → ℂ` be a geodesic embedding into `ℂ`. If `l(φ)` is `ε`-uniformly
nondegenerate and `δ`-uniformly acute, `l(φ')` is `ε'`-uniformly nondegenerate and
`δ'`-uniformly acute, and `l(φ') = conformalScale u l(φ)` on all $1$-skeleton edges, then `u` is
constant on `V`. -/
theorem rigidity_of_uniformlyAcute_triangulated_plane {V : Type*}
    {T : AbstractSimplicialComplex V} (hsurf : IsLocallyFiniteSurface T)
    {φ φ' : T.Realization → ℂ} (hφ : IsGeodesicHomeomorphism T φ)
    (hφ' : IsGeodesicEmbedding T φ') {ε δ ε' δ' : ℝ}
    (hnd : IsUniformlyNondegenerate T (inducedMetric T φ) ε)
    (hacute : IsUniformlyAcute T (inducedMetric T φ) δ)
    (hnd' : IsUniformlyNondegenerate T (inducedMetric T φ') ε')
    (hacute' : IsUniformlyAcute T (inducedMetric T φ') δ') {u : V → ℝ}
    (hconf : ∀ a b : V, T.oneSkeleton.Adj a b →
      inducedMetric T φ' a b = conformalScale u (inducedMetric T φ) a b) :
    ∀ a b : V, u a = u b :=
  rigidity_of_uniformlyDelaunay_triangulated_plane hsurf hφ hφ' hnd
    hacute.isUniformlyDelaunay hnd' hacute'.isDelaunay hconf

/-- `IsDiscretelyConformal` formulation of `rigidity_of_uniformlyDelaunay_triangulated_plane`: the
witnessing conformal factor is constant on `V`. -/
theorem rigidity_of_uniformlyDelaunay_triangulated_plane_isDiscretelyConformal {V : Type*}
    {T : AbstractSimplicialComplex V} (hsurf : IsLocallyFiniteSurface T)
    {φ φ' : T.Realization → ℂ} (hφ : IsGeodesicHomeomorphism T φ)
    (hφ' : IsGeodesicEmbedding T φ') {ε ε' δ₁ : ℝ}
    (hnd : IsUniformlyNondegenerate T (inducedMetric T φ) ε)
    (hudel : IsUniformlyDelaunay T (inducedMetric T φ) δ₁)
    (hnd' : IsUniformlyNondegenerate T (inducedMetric T φ') ε')
    (hdel' : IsDelaunay T (inducedMetric T φ'))
    (hconf : IsDiscretelyConformal T (inducedMetric T φ) (inducedMetric T φ')) :
    ∃ c : ℝ, ∀ a b : V, T.oneSkeleton.Adj a b →
      inducedMetric T φ' a b = conformalScale (fun _ ↦ c) (inducedMetric T φ) a b := by
  obtain ⟨u, hu⟩ := hconf
  have : Nonempty V := hφ.nonempty_vertices
  let v₀ : V := Classical.arbitrary V
  have hconst := rigidity_of_uniformlyDelaunay_triangulated_plane
    hsurf hφ hφ' hnd hudel hnd' hdel' hu
  refine ⟨u v₀, fun a b hab ↦ ?_⟩
  rw [hu a b hab, conformalScale_apply, conformalScale_apply, hconst a v₀, hconst b v₀]

/-- `IsDiscretelyConformal` formulation of `rigidity_of_uniformlyAcute_triangulated_plane`: the
witnessing conformal factor is constant on `V`. -/
theorem rigidity_of_uniformlyAcute_triangulated_plane_isDiscretelyConformal {V : Type*}
    {T : AbstractSimplicialComplex V} (hsurf : IsLocallyFiniteSurface T)
    {φ φ' : T.Realization → ℂ} (hφ : IsGeodesicHomeomorphism T φ)
    (hφ' : IsGeodesicEmbedding T φ') {ε δ ε' δ' : ℝ}
    (hnd : IsUniformlyNondegenerate T (inducedMetric T φ) ε)
    (hacute : IsUniformlyAcute T (inducedMetric T φ) δ)
    (hnd' : IsUniformlyNondegenerate T (inducedMetric T φ') ε')
    (hacute' : IsUniformlyAcute T (inducedMetric T φ') δ')
    (hconf : IsDiscretelyConformal T (inducedMetric T φ) (inducedMetric T φ')) :
    ∃ c : ℝ, ∀ a b : V, T.oneSkeleton.Adj a b →
      inducedMetric T φ' a b = conformalScale (fun _ ↦ c) (inducedMetric T φ) a b :=
  rigidity_of_uniformlyDelaunay_triangulated_plane_isDiscretelyConformal hsurf hφ hφ' hnd
    hacute.isUniformlyDelaunay hnd' hacute'.isDelaunay hconf

end MainRigidity

/-! ### 2. Intended-Domain Joint Non-Vacuity on the Hexagonal Plane -/

section NonVacuity

/-- Joint intended-domain non-vacuity check on the infinite equilateral hexagonal plane
`hexPlaneComplex`: for every positive scale `s > 0`, `hexPlaneMap` and `fun x ↦ (s : ℂ) *
hexPlaneMap x` satisfy every hypothesis of both `rigidity_of_uniformlyDelaunay_triangulated_plane`
and `rigidity_of_uniformlyAcute_triangulated_plane`, and the rigidity theorems conclude that the
conformal factor `u` is constant (`∀ a b, u a = u b` and `u v = Real.log s`). -/
theorem hexPlane_mainTheorems_nonvacuity {s : ℝ} (hs : 0 < s) :
    let φ' : hexPlaneComplex.Realization → ℂ := fun x ↦ (s : ℂ) * hexPlaneMap x
    let u : ℤ × ℤ → ℝ := fun _ ↦ Real.log s
    IsLocallyFiniteSurface hexPlaneComplex ∧
      IsGeodesicHomeomorphism hexPlaneComplex hexPlaneMap ∧
      IsGeodesicEmbedding hexPlaneComplex φ' ∧
      IsUniformlyNondegenerate hexPlaneComplex
        (inducedMetric hexPlaneComplex hexPlaneMap) (Real.pi / 3) ∧
      IsUniformlyDelaunay hexPlaneComplex
        (inducedMetric hexPlaneComplex hexPlaneMap) (Real.pi / 6) ∧
      IsUniformlyAcute hexPlaneComplex
        (inducedMetric hexPlaneComplex hexPlaneMap) (Real.pi / 12) ∧
      IsUniformlyNondegenerate hexPlaneComplex
        (inducedMetric hexPlaneComplex φ') (Real.pi / 3) ∧
      IsDelaunay hexPlaneComplex (inducedMetric hexPlaneComplex φ') ∧
      IsUniformlyAcute hexPlaneComplex (inducedMetric hexPlaneComplex φ') (Real.pi / 12) ∧
      (∀ a b : ℤ × ℤ, hexPlaneComplex.oneSkeleton.Adj a b →
        inducedMetric hexPlaneComplex φ' a b =
          conformalScale u (inducedMetric hexPlaneComplex hexPlaneMap) a b) ∧
      ∀ v : ℤ × ℤ, u v = Real.log s := by
  intro φ' u
  have hconf : ∀ a b : ℤ × ℤ, hexPlaneComplex.oneSkeleton.Adj a b →
      inducedMetric hexPlaneComplex φ' a b =
        conformalScale u (inducedMetric hexPlaneComplex hexPlaneMap) a b := fun a b _ ↦ by
    exact congrFun₂ (inducedMetric_scale_hexPlaneMap hs) a b
  have hconst_del := rigidity_of_uniformlyDelaunay_triangulated_plane
    isLocallyFiniteSurface_hexPlaneComplex isGeodesicHomeomorphism_hexPlaneMap
    (isGeodesicEmbedding_scale_hexPlaneMap hs) isUniformlyNondegenerate_hexPlaneMap
    isUniformlyDelaunay_hexPlaneMap (isUniformlyNondegenerate_scale_hexPlaneMap hs)
    (isDelaunay_scale_hexPlaneMap hs) hconf
  have hconst_acute := rigidity_of_uniformlyAcute_triangulated_plane
    isLocallyFiniteSurface_hexPlaneComplex isGeodesicHomeomorphism_hexPlaneMap
    (isGeodesicEmbedding_scale_hexPlaneMap hs) isUniformlyNondegenerate_hexPlaneMap
    isUniformlyAcute_hexPlaneMap (isUniformlyNondegenerate_scale_hexPlaneMap hs)
    (isUniformlyAcute_scale_hexPlaneMap hs) hconf
  exact ⟨isLocallyFiniteSurface_hexPlaneComplex, isGeodesicHomeomorphism_hexPlaneMap,
    isGeodesicEmbedding_scale_hexPlaneMap hs, isUniformlyNondegenerate_hexPlaneMap,
    isUniformlyDelaunay_hexPlaneMap, isUniformlyAcute_hexPlaneMap,
    isUniformlyNondegenerate_scale_hexPlaneMap hs, isDelaunay_scale_hexPlaneMap hs,
    isUniformlyAcute_scale_hexPlaneMap hs, hconf,
    fun v ↦ (hconst_del v (0, 0)).trans (hconst_acute (0, 0) (0, 0)).symm ▸ rfl⟩

end NonVacuity

/-! ### 3. Counterexample to Literal Symbol Reuse `η ≥ ε` (Section 1, Line 95) -/

section CotanSymbolReuseCounterexample

private def twoTri (r : Fin 2) : Finset (Fin 4) :=
  if r = 0 then {0, 1, 2} else {0, 1, 3}

private def twoTriTris : Finset (Finset (Fin 4)) := {{0, 1, 2}, {0, 1, 3}}

private lemma twoTriCover (v : Fin 4) : ∃ t ∈ twoTriTris, v ∈ t := by
  fin_cases v <;> decide

private def twoTriComplex : AbstractSimplicialComplex (Fin 4) :=
  AbstractSimplicialComplex.ofTriangles twoTriTris twoTriCover

private lemma mem_twoTriComplex_iff {σ : Finset (Fin 4)} :
    σ ∈ twoTriComplex ↔ σ.Nonempty ∧ ∃ r : Fin 2, σ ⊆ twoTri r := by
  dsimp only [twoTriComplex]
  rw [AbstractSimplicialComplex.mem_ofTriangles_iff]
  simp only [twoTriTris, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hne, _, rfl | rfl, hsub⟩
    · exact ⟨hne, 0, hsub⟩
    · exact ⟨hne, 1, hsub⟩
  · rintro ⟨hne, r, hsub⟩
    fin_cases r
    · exact ⟨hne, {0, 1, 2}, Or.inl rfl, hsub⟩
    · exact ⟨hne, {0, 1, 3}, Or.inr rfl, hsub⟩

private def twoTriHasTri (v u w : Fin 4) : Bool :=
  u != w && v != u && v != w &&
    (List.finRange 2).any fun r ↦ decide (v ∈ twoTri r ∧ u ∈ twoTri r ∧ w ∈ twoTri r)

private def twoTriHasEdge (v u : Fin 4) : Bool :=
  v != u && (List.finRange 2).any fun r ↦ decide (v ∈ twoTri r ∧ u ∈ twoTri r)

private lemma twoTri_link_adj_iff (v u w : Fin 4) :
    (twoTriComplex.vertexLink v).oneSkeleton.Adj u w ↔ twoTriHasTri v u w = true := by
  rw [oneSkeleton_vertexLink_adj_iff, mem_twoTriComplex_iff]
  simp [twoTriHasTri, Finset.insert_subset_iff, and_assoc]

private lemma twoTri_link_vert_iff (v u : Fin 4) :
    u ∈ (twoTriComplex.vertexLink v).vertices ↔ twoTriHasEdge v u = true := by
  rw [mem_vertices_vertexLink_iff, AbstractSimplicialComplex.oneSkeleton_adj, mem_twoTriComplex_iff]
  simp [twoTriHasEdge, Finset.insert_subset_iff]

private def twoTriPathWitness : Fin 4 → List (Fin 4)
  | 0 => [2, 1, 3]
  | 1 => [2, 0, 3]
  | 2 => [0, 1]
  | 3 => [0, 1]

private def twoTriChainP : List (Fin 4) → List (Fin 4 × Fin 4)
  | [] | [_] => []
  | a :: b :: r => (a, b) :: twoTriChainP (b :: r)

private lemma twoTri_reachable_of_chainP {G : SimpleGraph (Fin 4)} :
    ∀ {xs : List (Fin 4)}, (∀ p ∈ twoTriChainP xs, G.Adj p.1 p.2) →
      ∀ u ∈ xs, ∀ v ∈ xs, G.Reachable u v
  | [], _, _, hu, _, _ => (List.not_mem_nil hu).elim
  | [_], _, _, hu, _, hv => by rw [List.mem_singleton.mp hu, List.mem_singleton.mp hv]
  | a :: b :: r, hch, u, hu, v, hv => by
    have hab : G.Reachable a b := (hch (a, b) (by simp [twoTriChainP])).reachable
    have ih := twoTri_reachable_of_chainP (xs := b :: r)
      (fun p hp ↦ hch p (by simp [twoTriChainP, hp]))
    rcases List.mem_cons.mp hu with rfl | hu' <;> rcases List.mem_cons.mp hv with rfl | hv'
    · exact SimpleGraph.Reachable.refl _
    · exact hab.trans (ih b (by simp) v hv')
    · exact (ih u hu' b (by simp)).trans hab.symm
    · exact ih u hu' v hv'

private lemma twoTri_card_three (r : Fin 2) : (twoTri r).card = 3 := by
  fin_cases r <;> decide

private lemma isLocallyFiniteSurface_twoTriComplex : IsLocallyFiniteSurface twoTriComplex := by
  refine ⟨PreAbstractSimplicialComplex.isPure_iff.mpr fun σ hσ ↦ ?_, fun v ↦ Or.inr ?_⟩
  · obtain ⟨hσne, r, hsub⟩ := mem_twoTriComplex_iff.mp (mem_toPreAbstractSimplicialComplex.mp hσ)
    exact ⟨twoTri r, mem_toPreAbstractSimplicialComplex.mpr (mem_twoTriComplex_iff.mpr
      ⟨hσne.mono hsub, r, Finset.Subset.rfl⟩), hsub, twoTri_card_three r⟩
  · have hpure : (twoTriComplex.vertexLink v).IsPure 1 :=
      PreAbstractSimplicialComplex.isPure_iff.mpr fun ρ hρ ↦ by
        obtain ⟨hρne, hvρ, hins⟩ := mem_vertexLink_iff.mp hρ
        obtain ⟨_, r, hsub⟩ := mem_twoTriComplex_iff.mp hins
        have hvt : v ∈ twoTri r := hsub (Finset.mem_insert_self v ρ)
        have hsub' : ρ ⊆ (twoTri r).erase v := fun x hx ↦
          Finset.mem_erase.mpr ⟨fun hxv ↦ hvρ (hxv ▸ hx), hsub (Finset.mem_insert_of_mem hx)⟩
        exact ⟨(twoTri r).erase v, mem_vertexLink_iff.mpr ⟨hρne.mono hsub',
          Finset.notMem_erase _ _, mem_twoTriComplex_iff.mpr ⟨Finset.insert_nonempty v _, r,
            by rw [Finset.insert_erase hvt]⟩⟩, hsub',
          by rw [Finset.card_erase_of_mem hvt, twoTri_card_three r]⟩
    have hdeg_eq (u : Fin 4) :
        ({w : Fin 4 | (twoTriComplex.vertexLink v).oneSkeleton.Adj u w}).ncard =
        ((List.finRange 4).filter (twoTriHasTri v u)).length := by
      have hset : {w : Fin 4 | (twoTriComplex.vertexLink v).oneSkeleton.Adj u w} =
          ↑(((List.finRange 4).filter (twoTriHasTri v u)).toFinset) := by
        ext w
        simp only [Set.mem_ofPred_eq, Finset.mem_coe, List.mem_toFinset, List.mem_filter,
          List.mem_finRange, true_and, twoTri_link_adj_iff]
      rw [hset, Set.ncard_coe_finset,
        List.toFinset_card_of_nodup ((List.nodup_finRange 4).filter _)]
    have hchk : (List.finRange 4).any (twoTriHasEdge v) && (List.finRange 4).all (fun u ↦
        !twoTriHasEdge v u || (decide (u ∈ twoTriPathWitness v) &&
          (((List.finRange 4).filter (twoTriHasTri v u)).length == 1 ||
           ((List.finRange 4).filter (twoTriHasTri v u)).length == 2))) &&
        (twoTriChainP (twoTriPathWitness v)).all (fun p ↦ twoTriHasTri v p.1 p.2) &&
        (((List.finRange 4).filter fun u ↦ twoTriHasEdge v u &&
          (((List.finRange 4).filter (twoTriHasTri v u)).length == 1)).length == 2) = true := by
      fin_cases v <;> decide
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.any_eq_true,
      List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
    obtain ⟨⟨⟨⟨u₀, -, hu₀⟩, hvu⟩, hch⟩, hdeg1⟩ := hchk
    have hinfo (u : Fin 4) (hu : u ∈ (twoTriComplex.vertexLink v).vertices) :
        u ∈ twoTriPathWitness v ∧ (((List.finRange 4).filter (twoTriHasTri v u)).length = 1 ∨
          ((List.finRange 4).filter (twoTriHasTri v u)).length = 2) :=
      (hvu u (List.mem_finRange u)).elim
        (fun h0 ↦ absurd ((twoTri_link_vert_iff v u).mp hu) (by rw [h0]; decide)) id
    refine PreAbstractSimplicialComplex.isLinkPath_iff.mpr
      ⟨PreAbstractSimplicialComplex.isFinite_of_finite _, hpure,
       PreAbstractSimplicialComplex.vertices_nonempty_iff.mp
         ⟨u₀, (twoTri_link_vert_iff v u₀).mpr hu₀⟩,
       fun u hu w hw ↦ twoTri_reachable_of_chainP
         (fun p hp ↦ (twoTri_link_adj_iff v p.1 p.2).mpr (hch p hp))
         u (hinfo u hu).1 w (hinfo w hw).1,
       fun u hu ↦ by rw [hdeg_eq u]; exact (hinfo u hu).2, ?_⟩
    have hset : {u ∈ (twoTriComplex.vertexLink v).vertices |
          ({w : Fin 4 | (twoTriComplex.vertexLink v).oneSkeleton.Adj u w}).ncard = 1} =
        ↑(((List.finRange 4).filter fun u ↦ twoTriHasEdge v u &&
          (((List.finRange 4).filter (twoTriHasTri v u)).length == 1)).toFinset) := by
      ext u
      simp only [Set.mem_ofPred_eq, twoTri_link_vert_iff, hdeg_eq, Finset.mem_coe,
        List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true,
        beq_iff_eq]
    rw [hset, Set.ncard_coe_finset,
      List.toFinset_card_of_nodup ((List.nodup_finRange 4).filter _)]
    exact hdeg1

private lemma twoTriComplex_sum_eq_one (x : twoTriComplex.Realization) :
    x.1 0 + x.1 1 + x.1 2 + x.1 3 = 1 := by
  have hs := Realization.sum_eq_one twoTriComplex x
  rw [Finsupp.sum, Finset.sum_subset (Finset.subset_univ _)
    (fun v _ hv ↦ Finsupp.notMem_support_iff.mp hv), Fin.sum_univ_four] at hs
  linarith

private lemma twoTriComplex_coord_two_or_three_zero (x : twoTriComplex.Realization) :
    x.1 2 = 0 ∨ x.1 3 = 0 := by
  obtain ⟨_, r, hsub⟩ := mem_twoTriComplex_iff.mp (support_mem twoTriComplex x)
  fin_cases r
  · right; exact Finsupp.notMem_support_iff.mp fun h ↦ by have := hsub h; simp [twoTri] at this
  · left; exact Finsupp.notMem_support_iff.mp fun h ↦ by have := hsub h; simp [twoTri] at this

private noncomputable def twoTriBary (vtx : Fin 4 → ℂ) (x : twoTriComplex.Realization) : ℂ :=
  ∑ v : Fin 4, x.1 v • vtx v

private lemma twoTriBary_vertex (vtx : Fin 4 → ℂ) (v : Fin 4) :
    twoTriBary vtx (twoTriComplex.vertex v) = vtx v := by
  fin_cases v <;> simp [twoTriBary, AbstractSimplicialComplex.vertex_val, Fin.sum_univ_four]

private lemma twoTriBary_continuous (vtx : Fin 4 → ℂ) : Continuous (twoTriBary vtx) := by
  have hterm (v : Fin 4) : Continuous (fun x : twoTriComplex.Realization ↦ x.1 v • vtx v) :=
    ((continuous_apply v).comp (continuous_realization_coe twoTriComplex)).smul continuous_const
  have hsum : twoTriBary vtx = fun x ↦
      ((x.1 0 • vtx 0 + x.1 1 • vtx 1) + x.1 2 • vtx 2) + x.1 3 • vtx 3 := by
    ext x; simp [twoTriBary, Fin.sum_univ_four]
  rw [hsum]
  exact (((hterm 0).add (hterm 1)).add (hterm 2)).add (hterm 3)

private lemma twoTriBary_norm_lt_one {vtx : Fin 4 → ℂ} (hv : ∀ v : Fin 4, ‖vtx v‖ < 1)
    (x : twoTriComplex.Realization) : ‖twoTriBary vtx x‖ < 1 := by
  set M : ℝ := max (max ‖vtx 0‖ ‖vtx 1‖) (max ‖vtx 2‖ ‖vtx 3‖)
  have hM_lt : M < 1 := max_lt (max_lt (hv 0) (hv 1)) (max_lt (hv 2) (hv 3))
  have hle (v : Fin 4) : ‖vtx v‖ ≤ M := by
    fin_cases v
    · exact le_trans (le_max_left _ _) (le_max_left _ _)
    · exact le_trans (le_max_right _ _) (le_max_left _ _)
    · exact le_trans (le_max_left _ _) (le_max_right _ _)
    · exact le_trans (le_max_right _ _) (le_max_right _ _)
  have hsum : ∑ v : Fin 4, x.1 v = 1 := by
    have hs := Realization.sum_eq_one twoTriComplex x
    rwa [Finsupp.sum, Finset.sum_subset (Finset.subset_univ _)
      (fun v _ hv' ↦ Finsupp.notMem_support_iff.mp hv')] at hs
  calc ‖twoTriBary vtx x‖
      ≤ ∑ v : Fin 4, ‖x.1 v • vtx v‖ := norm_sum_le _ _
    _ = ∑ v : Fin 4, x.1 v * ‖vtx v‖ := Finset.sum_congr rfl fun v _ ↦ by
        rw [norm_smul, Real.norm_of_nonneg (Realization.nonneg twoTriComplex x v)]
    _ ≤ ∑ v : Fin 4, x.1 v * M := Finset.sum_le_sum fun v _ ↦
        mul_le_mul_of_nonneg_left (hle v) (Realization.nonneg twoTriComplex x v)
    _ = (∑ v : Fin 4, x.1 v) * M := (Finset.sum_mul _ _ _).symm
    _ = M := by rw [hsum, one_mul]
    _ < 1 := hM_lt

private lemma twoTriBary_injective_of_opposite_im {vtx : Fin 4 → ℂ}
    (h0_im : (vtx 0).im = 0) (h1_im : (vtx 1).im = 0)
    (h01_re : (vtx 0).re < (vtx 1).re) (h2_im : 0 < (vtx 2).im) (h3_im : (vtx 3).im < 0) :
    Function.Injective (twoTriBary vtx) := by
  intro x y hxy
  have hx_sum := twoTriComplex_sum_eq_one x
  have hy_sum := twoTriComplex_sum_eq_one y
  have h23_x := twoTriComplex_coord_two_or_three_zero x
  have h23_y := twoTriComplex_coord_two_or_three_zero y
  have him : x.1 2 * (vtx 2).im + x.1 3 * (vtx 3).im =
      y.1 2 * (vtx 2).im + y.1 3 * (vtx 3).im := by
    have h := congrArg Complex.im hxy
    simp [twoTriBary, Fin.sum_univ_four, h0_im, h1_im] at h
    linarith
  have hx2 := Realization.nonneg twoTriComplex x 2
  have hx3 := Realization.nonneg twoTriComplex x 3
  have hy2 := Realization.nonneg twoTriComplex y 2
  have hy3 := Realization.nonneg twoTriComplex y 3
  have h2 : x.1 2 = y.1 2 := by
    rcases h23_x with h | h <;> rcases h23_y with h' | h' <;> nlinarith
  have h3 : x.1 3 = y.1 3 := by
    rcases h23_x with h | h <;> rcases h23_y with h' | h' <;> nlinarith
  have hre : x.1 0 * (vtx 0).re + x.1 1 * (vtx 1).re +
        x.1 2 * (vtx 2).re + x.1 3 * (vtx 3).re =
      y.1 0 * (vtx 0).re + y.1 1 * (vtx 1).re +
        y.1 2 * (vtx 2).re + y.1 3 * (vtx 3).re := by
    have h := congrArg Complex.re hxy
    simpa [twoTriBary, Fin.sum_univ_four] using h
  have h01_sum : x.1 0 + x.1 1 = y.1 0 + y.1 1 := by linarith
  have h01_lin : x.1 0 * (vtx 0).re + x.1 1 * (vtx 1).re =
      y.1 0 * (vtx 0).re + y.1 1 * (vtx 1).re := by rw [h2, h3] at hre; linarith
  have h1 : x.1 1 = y.1 1 := by
    have hmul : (x.1 1 - y.1 1) * ((vtx 1).re - (vtx 0).re) = 0 := by
      linear_combination h01_lin - (vtx 0).re * h01_sum
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr h01_re.ne'))
  have h0 : x.1 0 = y.1 0 := by linarith
  refine Subtype.ext (Finsupp.ext fun v ↦ ?_)
  fin_cases v <;> assumption

private lemma twoTriBary_isGeodesicEmbedding {vtx : Fin 4 → ℂ}
    (hinj : Function.Injective (twoTriBary vtx)) :
    IsGeodesicEmbedding twoTriComplex (twoTriBary vtx) := by
  have _ : CompactSpace twoTriComplex.Realization :=
    (compactSpace_realization_iff_finite twoTriComplex).mpr inferInstance
  refine ⟨((twoTriBary_continuous vtx).isClosedEmbedding hinj).isEmbedding,
    fun i j σ hij hσ hσ_eq ↦ ?_⟩
  have hσ_fin : σ = {i, j} := Finset.coe_inj.mp (by simpa using hσ_eq)
  subst hσ_fin
  rw [twoTriBary_vertex, twoTriBary_vertex]
  ext z; constructor
  · rintro ⟨x, hx, rfl⟩
    have hsum : x.1 i + x.1 j = 1 := by
      have hs := Realization.sum_eq_one twoTriComplex x
      rwa [Finsupp.sum, Finset.sum_subset hx (fun _ _ hv ↦ Finsupp.notMem_support_iff.mp hv),
        Finset.sum_pair hij] at hs
    refine ⟨x.1 i, x.1 j, Realization.nonneg _ x i, Realization.nonneg _ x j, hsum, ?_⟩
    rw [twoTriBary, ← Finset.sum_subset (Finset.subset_univ ({i, j} : Finset (Fin 4)))
      (fun v _ hv ↦ by simp [Finsupp.notMem_support_iff.mp fun h ↦ hv (hx h)]),
      Finset.sum_pair hij]
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    let f : Fin 4 →₀ ℝ := a • Finsupp.single i 1 + b • Finsupp.single j 1
    have hf_apply (v : Fin 4) : f v = (if i = v then a else 0) + (if j = v then b else 0) := by
      simp only [f, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
      split_ifs <;> ring
    have hf_supp : f.support ⊆ {i, j} := fun v hv ↦ by
      by_contra hn; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      exact Finsupp.mem_support_iff.mp hv (by simp [hf_apply, Ne.symm hn.1, Ne.symm hn.2])
    let x : twoTriComplex.Realization := twoTriComplex.faceInclusion ⟨{i, j}, hσ⟩ ⟨f, by
      simp only [Finset.coe_image, mem_standardSimplex_iff]
      refine ⟨fun v ↦ by rw [hf_apply]; split_ifs <;> linarith, ?_, hf_supp⟩
      rw [Finsupp.sum, Finset.sum_subset hf_supp
        (fun v _ hv ↦ Finsupp.notMem_support_iff.mp hv), Finset.sum_pair hij]
      simp [hf_apply, hij, hij.symm, hab]⟩
    have hx_val : x.1 = f := faceInclusion_val _ _ _
    refine ⟨x, by rw [mem_closedSimplex_iff, hx_val]; exact hf_supp, ?_⟩
    rw [twoTriBary, ← Finset.sum_subset (Finset.subset_univ ({i, j} : Finset (Fin 4)))
      (fun v _ hv ↦ by simp [Finsupp.notMem_support_iff.mp fun h ↦ hv (hf_supp (hx_val ▸ h))]),
      Finset.sum_pair hij]
    simp [hx_val, hf_apply, hij, hij.symm]

private def twoTriVert (v : Fin 4) : ℂ :=
  match v with
  | 0 => -1
  | 1 => 1
  | 2 => 2 * Complex.I
  | 3 => -2 * Complex.I

private noncomputable def twoTriMap : twoTriComplex.Realization → ℂ := twoTriBary twoTriVert

private lemma twoTriMap_vertex (v : Fin 4) : twoTriMap (twoTriComplex.vertex v) = twoTriVert v :=
  twoTriBary_vertex twoTriVert v

private lemma twoTriMap_isGeodesicEmbedding : IsGeodesicEmbedding twoTriComplex twoTriMap :=
  twoTriBary_isGeodesicEmbedding (twoTriBary_injective_of_opposite_im
    (by simp [twoTriVert]) (by simp [twoTriVert]) (by simp [twoTriVert])
    (by simp [twoTriVert]) (by simp [twoTriVert]))

/-- Counterexample refuting the literal symbol-reuse inequality `η_{ij} ≥ ε` on line 95 of
`Delaunay.tex` under the `ε`-uniformly Delaunay condition `θ^k_{ij} + θ^l_{ij} ≤ π - ε`: on the
two-triangle geodesic embedding on `Fin 4` with vertices `(-1, 0), (1, 0), (0, 2), (0, -2)`, the
induced PL metric is `(π / 3)`-uniformly Delaunay, while the interior shared-edge cotangent weight
is `cotanWeight twoTriComplex l 0 1 = 3 / 4 < π / 3`. -/
theorem cotanWeight_lt_eps_uniformlyDelaunay_counterexample :
    ∃ (T : AbstractSimplicialComplex (Fin 4)) (φ : T.Realization → ℂ) (ε : ℝ),
      IsLocallyFiniteSurface T ∧ IsGeodesicEmbedding T φ ∧
        IsUniformlyDelaunay T (inducedMetric T φ) ε ∧
        (∀ k : Fin 4, IsTriangle T 0 1 k ↔ k = 2 ∨ k = 3) ∧
        cotanWeight T (inducedMetric T φ) 0 1 = 3 / 4 ∧
        cotanWeight T (inducedMetric T φ) 0 1 < ε := by
  let l := inducedMetric twoTriComplex twoTriMap
  have hl : IsPLMetric twoTriComplex l := twoTriMap_isGeodesicEmbedding.isPLMetric_inducedMetric
  have hl_sq (a b : Fin 4) : l a b ^ 2 = ‖twoTriVert a - twoTriVert b‖ ^ 2 := by
    simp only [l, inducedMetric_apply, twoTriMap_vertex]
  have h01 : l 0 1 = 2 := by
    have hsq : l 0 1 ^ 2 = 2 ^ 2 := by
      rw [hl_sq]; norm_num [twoTriVert, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    nlinarith [inducedMetric_nonneg twoTriComplex twoTriMap 0 1]
  have hsqrt5 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have h02 : l 0 2 = Real.sqrt 5 := by
    have hsq : l 0 2 ^ 2 = Real.sqrt 5 ^ 2 := by
      rw [hl_sq, Real.sq_sqrt (by norm_num)]
      norm_num [twoTriVert, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    nlinarith [inducedMetric_nonneg twoTriComplex twoTriMap 0 2]
  have h12 : l 1 2 = Real.sqrt 5 := by
    have hsq : l 1 2 ^ 2 = Real.sqrt 5 ^ 2 := by
      rw [hl_sq, Real.sq_sqrt (by norm_num)]
      norm_num [twoTriVert, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    nlinarith [inducedMetric_nonneg twoTriComplex twoTriMap 1 2]
  have h03 : l 0 3 = Real.sqrt 5 := by
    have hsq : l 0 3 ^ 2 = Real.sqrt 5 ^ 2 := by
      rw [hl_sq, Real.sq_sqrt (by norm_num)]
      norm_num [twoTriVert, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    nlinarith [inducedMetric_nonneg twoTriComplex twoTriMap 0 3]
  have h13 : l 1 3 = Real.sqrt 5 := by
    have hsq : l 1 3 ^ 2 = Real.sqrt 5 ^ 2 := by
      rw [hl_sq, Real.sq_sqrt (by norm_num)]
      norm_num [twoTriVert, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    nlinarith [inducedMetric_nonneg twoTriComplex twoTriMap 1 3]
  have hang2 : triAngle l 2 0 1 = Real.arccos (3 / 5) := by
    rw [triAngle_def, triCosAngle_def, hl.symm 2 0, hl.symm 2 1, h02, h12, h01,
      Real.sq_sqrt (by norm_num), mul_assoc, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hang3 : triAngle l 3 0 1 = Real.arccos (3 / 5) := by
    rw [triAngle_def, triCosAngle_def, hl.symm 3 0, hl.symm 3 1, h03, h13, h01,
      Real.sq_sqrt (by norm_num), mul_assoc, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hang_lt : Real.arccos (3 / 5) < Real.pi / 3 := by
    rw [← Real.arccos_cos (by positivity : (0 : ℝ) ≤ Real.pi / 3) (by linarith [Real.pi_pos]),
      Real.cos_pi_div_three]
    exact Real.arccos_lt_arccos (by norm_num) (by norm_num) (by norm_num)
  have hopp : ∀ k : Fin 4, IsTriangle twoTriComplex 0 1 k ↔ k = 2 ∨ k = 3 := by
    intro k
    rw [isTriangle_iff, mem_twoTriComplex_iff]
    fin_cases k <;> decide
  have hudel : IsUniformlyDelaunay twoTriComplex l (Real.pi / 3) := by
    refine ⟨by positivity, fun i j k₁ k₂ hne hk₁ hk₂ ↦ ?_⟩
    have htri_chk (a b c : Fin 4) (ht : IsTriangle twoTriComplex a b c) :
        twoTriHasTri a b c = true :=
      (twoTri_link_adj_iff a b c).mp (vertexLink_oneSkeleton_adj_iff_isTriangle.mpr ht)
    have hb₁ := htri_chk i j k₁ hk₁
    have hb₂ := htri_chk i j k₂ hk₂
    have hij : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by
      clear hk₁ hk₂ hl hl_sq h01 h02 h12 h03 h13 hang2 hang3 hang_lt hopp
      revert i j k₁ k₂ hne hb₁ hb₂
      decide
    have hk12 : (k₁ = 2 ∧ k₂ = 3) ∨ (k₁ = 3 ∧ k₂ = 2) := by
      rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have h1 := (hopp k₁).mp hk₁
        have h2 := (hopp k₂).mp hk₂
        rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
          first | exact absurd rfl hne | tauto
      · have h1 := (hopp k₁).mp hk₁.swap_12
        have h2 := (hopp k₂).mp hk₂.swap_12
        rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
          first | exact absurd rfl hne | tauto
    rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hk12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · linarith
    · linarith
    · rw [triAngle_swap (hl.symm 1 0) (i := 2), triAngle_swap (hl.symm 1 0) (i := 3)]; linarith
    · rw [triAngle_swap (hl.symm 1 0) (i := 3), triAngle_swap (hl.symm 1 0) (i := 2)]; linarith
  have hcot_val : Real.cot (Real.arccos (3 / 5)) = 3 / 4 := by
    rw [Real.cot_eq_cos_div_sin, Real.cos_arccos (by norm_num) (by norm_num),
      Real.sin_arccos, show (1 : ℝ) - (3 / 5) ^ 2 = (4 / 5) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    norm_num
  have hcot : cotanWeight twoTriComplex l 0 1 = 3 / 4 := by
    rw [cotanWeight_eq_half_add_of_two_opp l (by decide) hopp, hang2, hang3, hcot_val]
    norm_num
  refine ⟨twoTriComplex, twoTriMap, Real.pi / 3, isLocallyFiniteSurface_twoTriComplex,
    twoTriMap_isGeodesicEmbedding, hudel, hopp, hcot, ?_⟩
  rw [hcot]
  linarith [Real.pi_gt_three]

end CotanSymbolReuseCounterexample

/-! ### 4. Counterexample to Inverted Scaling Displays vs. Lemma `\label{Ehconf}` -/

section InvertedScalingAndCircumcircleCounterexamples

private def diamondVert (r : ℝ) : Fin 4 → ℂ
  | 0 => (-r : ℝ)
  | 1 => (r : ℝ)
  | 2 => (r : ℝ) * Complex.I
  | 3 => (-r : ℝ) * Complex.I

private lemma diamondVert_norm {r : ℝ} (hr : 0 ≤ r) (v : Fin 4) : ‖diamondVert r v‖ = r := by
  fin_cases v <;> simp [diamondVert, Real.norm_of_nonneg hr]

private lemma twoTriBary_diamond_injective {r : ℝ} (hr : 0 < r) :
    Function.Injective (twoTriBary (diamondVert r)) :=
  twoTriBary_injective_of_opposite_im
    (by simp [diamondVert]) (by simp [diamondVert]) (by simp [diamondVert]; linarith)
    (by simp [diamondVert, hr]) (by simp [diamondVert, hr])

private lemma diamond_induces_hyperbolic {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ φ_h : twoTriComplex.Realization → PoincareDisc,
      InducesHyperbolicEmbedding twoTriComplex (twoTriBary (diamondVert r)) φ_h := by
  set s : ℝ := 2 * r / (1 + r ^ 2)
  have hs0 : 0 < s := by positivity
  have hs1 : s < 1 := by
    rw [div_lt_one (by positivity : 0 < 1 + r ^ 2)]; nlinarith [sq_nonneg (1 - r)]
  have hball : ∀ x : twoTriComplex.Realization, ‖twoTriBary (diamondVert s) x‖ < 1 :=
    twoTriBary_norm_lt_one fun v ↦ by rw [diamondVert_norm hs0.le]; exact hs1
  let φ_h : twoTriComplex.Realization → PoincareDisc :=
    fun x ↦ poincareToKleinHomeomorph.symm (Complex.UnitDisc.mk (twoTriBary (diamondVert s) x)
      (hball x))
  have hφ_emb : IsHyperbolicGeodesicEmbedding twoTriComplex φ_h :=
    IsGeodesicEmbedding.kleinInv_isHyperbolicGeodesicEmbedding
      (twoTriBary_isGeodesicEmbedding (twoTriBary_diamond_injective hs0)) hball
  refine ⟨φ_h, hφ_emb, fun v ↦ ?_⟩
  have hnorm : ‖diamondVert r v‖ < 1 := by rw [diamondVert_norm hr0.le]; exact hr1
  let z : Complex.UnitDisc := Complex.UnitDisc.mk (diamondVert r v) hnorm
  have hkm : Complex.UnitDisc.mk (twoTriBary (diamondVert s) (twoTriComplex.vertex v)) (hball _) =
      kleinMap z := by
    apply Complex.UnitDisc.coe_injective
    rw [Complex.UnitDisc.coe_mk, twoTriBary_vertex, coe_kleinMap, Complex.UnitDisc.coe_mk,
      diamondVert_norm hr0.le]
    fin_cases v <;> simp [diamondVert, Complex.real_smul, s] <;> ring
  dsimp only [φ_h]
  rw [hkm]
  simp only [poincareToKleinHomeomorph_symm_apply, PoincareDisc.toUnitDisc_toPoincare,
    kleinInv_kleinMap, z, Complex.UnitDisc.coe_mk, twoTriBary_vertex]

/-- Counterexample refuting the literal compatibility of the inverted scaling displays on line 71
($l_{ij} = e^{(u_i + u_j)/2} l'_{ij}$) and line 132 ($\sinh(l^h_{ij}/2) = e^{(u^h_i + u^h_j)/2}
\sinh(l^{h\prime}_{ij}/2)$) with Lemma `\label{Ehconf}` (line 191,
$u^h_i = u_i + \log((1 - |z_i|^2)/(1 - |z'_i|^2))$): on two concentric diamond embeddings of
`twoTriComplex` into the open unit disc (`r = 1/2` and `r' = 1/4`), both induce hyperbolic
geodesic embeddings, the inverted Euclidean display holds with `u ≡ log 2`, yet the resulting `u^h`
violates the inverted hyperbolic display on edge `(0, 1)` (`4/3 ≠ 64/75`). -/
theorem inverted_scaling_display_counterexample :
    ∃ (T : AbstractSimplicialComplex (Fin 4)) (φ φ' : T.Realization → ℂ)
      (φ_h φ_h' : T.Realization → PoincareDisc) (u : Fin 4 → ℝ),
      IsLocallyFiniteSurface T ∧
        IsGeodesicEmbedding T φ ∧ IsGeodesicEmbedding T φ' ∧
        (∀ x, ‖φ x‖ < 1) ∧ (∀ x, ‖φ' x‖ < 1) ∧
        InducesHyperbolicEmbedding T φ φ_h ∧ InducesHyperbolicEmbedding T φ' φ_h' ∧
        (∀ a b : Fin 4, T.oneSkeleton.Adj a b →
          inducedMetric T φ a b = conformalScale u (inducedMetric T φ') a b) ∧
        let u_h : Fin 4 → ℝ := fun v ↦
          u v + Real.log ((1 - ‖φ (T.vertex v)‖ ^ 2) / (1 - ‖φ' (T.vertex v)‖ ^ 2))
        Real.sinh (inducedHyperbolicMetric T φ_h 0 1 / 2) ≠
          Real.exp ((u_h 0 + u_h 1) / 2) *
            Real.sinh (inducedHyperbolicMetric T φ_h' 0 1 / 2) := by
  let φ := twoTriBary (diamondVert (1 / 2))
  let φ' := twoTriBary (diamondVert (1 / 4))
  obtain ⟨φ_h, hφ_h⟩ := diamond_induces_hyperbolic (r := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨φ_h', hφ_h'⟩ := diamond_induces_hyperbolic (r := 1 / 4) (by norm_num) (by norm_num)
  let u : Fin 4 → ℝ := fun _ ↦ Real.log 2
  have hφ_emb : IsGeodesicEmbedding twoTriComplex φ :=
    twoTriBary_isGeodesicEmbedding (twoTriBary_diamond_injective (by norm_num))
  have hφ'_emb : IsGeodesicEmbedding twoTriComplex φ' :=
    twoTriBary_isGeodesicEmbedding (twoTriBary_diamond_injective (by norm_num))
  have hball : ∀ x, ‖φ x‖ < 1 := twoTriBary_norm_lt_one fun v ↦ by
    rw [diamondVert_norm (by norm_num)]; norm_num
  have hball' : ∀ x, ‖φ' x‖ < 1 := twoTriBary_norm_lt_one fun v ↦ by
    rw [diamondVert_norm (by norm_num)]; norm_num
  have hscale_vtx (v : Fin 4) : diamondVert (1 / 2) v = (2 : ℝ) • diamondVert (1 / 4) v := by
    fin_cases v <;> simp [diamondVert, Complex.real_smul] <;> ring
  have hconf_inv : ∀ a b : Fin 4, twoTriComplex.oneSkeleton.Adj a b →
      inducedMetric twoTriComplex φ a b =
        conformalScale u (inducedMetric twoTriComplex φ') a b := by
    intro a b _
    rw [conformalScale_apply, inducedMetric_apply, inducedMetric_apply]
    dsimp only [φ, φ']
    rw [twoTriBary_vertex, twoTriBary_vertex, twoTriBary_vertex, twoTriBary_vertex,
      hscale_vtx a, hscale_vtx b, ← smul_sub, norm_smul, Real.norm_of_nonneg (by norm_num)]
    simp [u, show (Real.log 2 + Real.log 2) / 2 = Real.log 2 by ring, Real.exp_log two_pos]
  refine ⟨twoTriComplex, φ, φ', φ_h, φ_h', u, isLocallyFiniteSurface_twoTriComplex,
    hφ_emb, hφ'_emb, hball, hball', hφ_h, hφ_h', hconf_inv, ?_⟩
  dsimp only
  have hn (v : Fin 4) : ‖φ (twoTriComplex.vertex v)‖ = 1 / 2 := by
    dsimp only [φ]; rw [twoTriBary_vertex, diamondVert_norm (by norm_num)]
  have hn' (v : Fin 4) : ‖φ' (twoTriComplex.vertex v)‖ = 1 / 4 := by
    dsimp only [φ']; rw [twoTriBary_vertex, diamondVert_norm (by norm_num)]
  have hsh : Real.sinh (inducedHyperbolicMetric twoTriComplex φ_h 0 1 / 2) = 4 / 3 := by
    rw [inducedHyperbolicMetric_apply, hφ_h.vertex_eq 0, hφ_h.vertex_eq 1,
      sinh_half_poincareDist_eq (by rw [hn 0]; norm_num) (by rw [hn 1]; norm_num),
      hn 0, hn 1, twoTriBary_vertex, twoTriBary_vertex]
    have hsq : Real.sqrt ((1 - (1 / 2 : ℝ) ^ 2) * (1 - (1 / 2 : ℝ) ^ 2)) = 3 / 4 := by
      rw [Real.sqrt_mul_self (by norm_num)]; norm_num
    rw [hsq]; norm_num [diamondVert]
  have hsh' : Real.sinh (inducedHyperbolicMetric twoTriComplex φ_h' 0 1 / 2) = 8 / 15 := by
    rw [inducedHyperbolicMetric_apply, hφ_h'.vertex_eq 0, hφ_h'.vertex_eq 1,
      sinh_half_poincareDist_eq (by rw [hn' 0]; norm_num) (by rw [hn' 1]; norm_num),
      hn' 0, hn' 1, twoTriBary_vertex, twoTriBary_vertex]
    have hsq : Real.sqrt ((1 - (1 / 4 : ℝ) ^ 2) * (1 - (1 / 4 : ℝ) ^ 2)) = 15 / 16 := by
      rw [Real.sqrt_mul_self (by norm_num)]; norm_num
    rw [hsq]; norm_num [diamondVert]
  have hexp : Real.exp
      ((u 0 + Real.log ((1 - ‖φ (twoTriComplex.vertex 0)‖ ^ 2) /
          (1 - ‖φ' (twoTriComplex.vertex 0)‖ ^ 2)) +
        (u 1 + Real.log ((1 - ‖φ (twoTriComplex.vertex 1)‖ ^ 2) /
          (1 - ‖φ' (twoTriComplex.vertex 1)‖ ^ 2)))) / 2) = 8 / 5 := by
    rw [hn 0, hn 1, hn' 0, hn' 1]
    have hsimp : (Real.log 2 + Real.log ((1 - (1 / 2 : ℝ) ^ 2) / (1 - (1 / 4 : ℝ) ^ 2)) +
        (Real.log 2 + Real.log ((1 - (1 / 2 : ℝ) ^ 2) / (1 - (1 / 4 : ℝ) ^ 2)))) / 2 =
        Real.log 2 + Real.log (4 / 5) := by
      have hr : (1 - (1 / 2 : ℝ) ^ 2) / (1 - (1 / 4 : ℝ) ^ 2) = 4 / 5 := by norm_num
      rw [hr]; ring
    simp only [u, hsimp, Real.exp_add, Real.exp_log two_pos,
      Real.exp_log (by norm_num : (0 : ℝ) < 4 / 5)]
    norm_num
  rw [hsh, hsh', hexp]
  norm_num

/-! ### 5. Counterexample to Möbius Invariance of Uncentered Euclidean Circumdisks -/

private lemma cross_im_eq_circumdisk_mul_det {a b c d O : ℂ} {R : ℝ}
    (ha : dist a O = R) (hb : dist b O = R) (hc : dist c O = R) :
    ((b - c) * starRingEnd ℂ (a - c) * (a - d) * starRingEnd ℂ (b - d)).im =
      (‖d - O‖ ^ 2 - R ^ 2) * triangleDet a b c := by
  have hsq (z : ℂ) (hz : dist z O = R) : (z - O).re ^ 2 + (z - O).im ^ 2 = R ^ 2 := by
    have h := congrArg (· ^ 2) hz
    rwa [dist_eq_norm, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq] at h
  have h1 := hsq a ha; have h2 := hsq b hb; have h3 := hsq c hc
  have h4 : (d - O).re ^ 2 + (d - O).im ^ 2 = ‖d - O‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq]
  set a' := a - O; set b' := b - O; set c' := c - O; set d' := d - O
  have hsub : (b - c) * starRingEnd ℂ (a - c) * (a - d) * starRingEnd ℂ (b - d) =
      (b' - c') * starRingEnd ℂ (a' - c') * (a' - d') * starRingEnd ℂ (b' - d') := by
    simp only [a', b', c', d']; ring_nf
  have hdet : triangleDet a b c = ((c' - a') * starRingEnd ℂ (b' - a')).im := by
    simp [triangleDet_def, a', b', c']; ring
  rw [hsub, hdet]
  have hdiff : ((b' - c') * starRingEnd ℂ (a' - c') * (a' - d') * starRingEnd ℂ (b' - d')).im -
      (‖d - O‖ ^ 2 - R ^ 2) * ((c' - a') * starRingEnd ℂ (b' - a')).im = 0 := by
    simp only [Complex.mul_im, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.conj_re,
      Complex.conj_im]
    linear_combination
      ((c'.im - a'.im) * (b'.re - a'.re) - (c'.re - a'.re) * (b'.im - a'.im)) * h4 -
      ((d'.im - b'.im) * (c'.re - b'.re) - (d'.re - b'.re) * (c'.im - b'.im)) * h1 -
      ((c'.im - a'.im) * (d'.re - a'.re) - (c'.re - a'.re) * (d'.im - a'.im)) * h2 -
      ((d'.im - a'.im) * (b'.re - a'.re) - (d'.re - a'.re) * (b'.im - a'.im)) * h3
  linarith

private lemma moebius_cross_ratio_eq {a w₁ w₂ w₃ w₄ : ℂ}
    (h1 : 1 - starRingEnd ℂ a * w₁ ≠ 0) (h2 : 1 - starRingEnd ℂ a * w₂ ≠ 0)
    (h3 : 1 - starRingEnd ℂ a * w₃ ≠ 0) (h4 : 1 - starRingEnd ℂ a * w₄ ≠ 0)
    (ha : 1 - starRingEnd ℂ a * a ≠ 0) (h13 : w₁ - w₃ ≠ 0) (h24 : w₂ - w₄ ≠ 0) :
    let m : ℂ → ℂ := fun z ↦ (z - a) / (1 - starRingEnd ℂ a * z)
    ((m w₂ - m w₃) * (m w₁ - m w₄)) / ((m w₁ - m w₃) * (m w₂ - m w₄)) =
      ((w₂ - w₃) * (w₁ - w₄)) / ((w₁ - w₃) * (w₂ - w₄)) := by
  intro m
  have hdiff {x y : ℂ} (hx : 1 - starRingEnd ℂ a * x ≠ 0) (hy : 1 - starRingEnd ℂ a * y ≠ 0) :
      m x - m y = (1 - starRingEnd ℂ a * a) * (x - y) /
        ((1 - starRingEnd ℂ a * x) * (1 - starRingEnd ℂ a * y)) := by
    dsimp only [m]; rw [div_sub_div _ _ hx hy]; congr 1; ring
  rw [hdiff h2 h3, hdiff h1 h4, hdiff h1 h3, hdiff h2 h4]
  field_simp [h1, h2, h3, h4, ha, h13, h24]

private lemma notMem_openCircumdisk_of_moebius_det_flip {a : Complex.UnitDisc}
    {w₁ w₂ w₃ w₄ : ℂ} (hw₁ : ‖w₁‖ < 1) (hw₂ : ‖w₂‖ < 1) (hw₃ : ‖w₃‖ < 1) (hw₄ : ‖w₄‖ < 1)
    (h13 : w₁ ≠ w₃) (h24 : w₂ ≠ w₄)
    (hdet_w : triangleDet w₁ w₂ w₃ ≠ 0) (hin : w₄ ∈ openCircumdisk w₁ w₂ w₃)
    (hdet_flip : triangleDet w₁ w₂ w₃ *
      triangleDet ((w₁ - a) / (1 - starRingEnd ℂ (a : ℂ) * w₁))
        ((w₂ - a) / (1 - starRingEnd ℂ (a : ℂ) * w₂))
        ((w₃ - a) / (1 - starRingEnd ℂ (a : ℂ) * w₃)) < 0) :
    let m : ℂ → ℂ := fun z ↦ (z - a) / (1 - starRingEnd ℂ (a : ℂ) * z)
    m w₄ ∉ openCircumdisk (m w₁) (m w₂) (m w₃) := by
  intro m
  have hden {z : ℂ} (hz : ‖z‖ < 1) : 1 - starRingEnd ℂ (a : ℂ) * z ≠ 0 :=
    one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hz.le a.norm_lt_one
  have hd1 := hden hw₁; have hd2 := hden hw₂; have hd3 := hden hw₃; have hd4 := hden hw₄
  have hda : 1 - starRingEnd ℂ (a : ℂ) * (a : ℂ) ≠ 0 := hden a.norm_lt_one
  have hdet_m_ne : triangleDet (m w₁) (m w₂) (m w₃) ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hdet_flip; exact lt_irrefl 0 hdet_flip
  have hm_ne {x y : ℂ} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) (hne : x ≠ y) : m x ≠ m y := by
    intro heq
    have hdiff : m x - m y = (1 - starRingEnd ℂ (a : ℂ) * (a : ℂ)) * (x - y) /
        ((1 - starRingEnd ℂ (a : ℂ) * x) * (1 - starRingEnd ℂ (a : ℂ) * y)) := by
      dsimp only [m]; rw [div_sub_div _ _ (hden hx) (hden hy)]; congr 1; ring
    rw [sub_eq_zero.mpr heq] at hdiff
    have hnum : (1 - starRingEnd ℂ (a : ℂ) * (a : ℂ)) * (x - y) = 0 :=
      (div_eq_zero_iff.mp hdiff.symm).resolve_right (mul_ne_zero (hden hx) (hden hy))
    exact (sub_ne_zero.mpr hne) ((mul_eq_zero.mp hnum).resolve_left hda)
  have hm13 : m w₁ - m w₃ ≠ 0 := sub_ne_zero.mpr (hm_ne hw₁ hw₃ h13)
  have hm24 : m w₂ - m w₄ ≠ 0 := sub_ne_zero.mpr (hm_ne hw₂ hw₄ h24)
  have hcr := moebius_cross_ratio_eq hd1 hd2 hd3 hd4 hda (sub_ne_zero.mpr h13) (sub_ne_zero.mpr h24)
  have hdiv_im (p q : ℂ) : (p / q).im = (p * starRingEnd ℂ q).im / Complex.normSq q := by
    rw [div_eq_mul_inv, Complex.inv_def, ← mul_assoc, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, zero_add, div_eq_mul_inv]
  have hcr_im := congrArg Complex.im hcr
  rw [hdiv_im, hdiv_im] at hcr_im
  have hrearr (p₁ p₂ q₁ q₂ : ℂ) :
      p₁ * p₂ * starRingEnd ℂ (q₁ * q₂) = p₁ * starRingEnd ℂ q₁ * p₂ * starRingEnd ℂ q₂ := by
    rw [map_mul]; ring
  rw [hrearr, hrearr] at hcr_im
  have hw_cr : ((w₂ - w₃) * starRingEnd ℂ (w₁ - w₃) * (w₁ - w₄) * starRingEnd ℂ (w₂ - w₄)).im =
      (‖w₄ - circumcenter w₁ w₂ w₃‖ ^ 2 - ‖w₁ - circumcenter w₁ w₂ w₃‖ ^ 2) *
        triangleDet w₁ w₂ w₃ :=
    cross_im_eq_circumdisk_mul_det
      (by rw [dist_eq_norm])
      (by rw [dist_eq_norm, (norm_sub_circumcenter_eq hdet_w).1])
      (by rw [dist_eq_norm, (norm_sub_circumcenter_eq hdet_w).2])
  have hm_cr : ((m w₂ - m w₃) * starRingEnd ℂ (m w₁ - m w₃) * (m w₁ - m w₄) *
        starRingEnd ℂ (m w₂ - m w₄)).im =
      (‖m w₄ - circumcenter (m w₁) (m w₂) (m w₃)‖ ^ 2 -
          ‖m w₁ - circumcenter (m w₁) (m w₂) (m w₃)‖ ^ 2) *
        triangleDet (m w₁) (m w₂) (m w₃) :=
    cross_im_eq_circumdisk_mul_det
      (by rw [dist_eq_norm])
      (by rw [dist_eq_norm, (norm_sub_circumcenter_eq hdet_m_ne).1])
      (by rw [dist_eq_norm, (norm_sub_circumcenter_eq hdet_m_ne).2])
  rw [hw_cr, hm_cr] at hcr_im
  have hnsq_m : 0 < Complex.normSq ((m w₁ - m w₃) * (m w₂ - m w₄)) :=
    Complex.normSq_pos.mpr (mul_ne_zero hm13 hm24)
  have hnsq_w : 0 < Complex.normSq ((w₁ - w₃) * (w₂ - w₄)) :=
    Complex.normSq_pos.mpr (mul_ne_zero (sub_ne_zero.mpr h13) (sub_ne_zero.mpr h24))
  have hdiff_w_neg : ‖w₄ - circumcenter w₁ w₂ w₃‖ ^ 2 - ‖w₁ - circumcenter w₁ w₂ w₃‖ ^ 2 < 0 := by
    rw [mem_openCircumdisk_iff, dist_eq_norm] at hin
    nlinarith [norm_nonneg (w₄ - circumcenter w₁ w₂ w₃), norm_nonneg (w₁ - circumcenter w₁ w₂ w₃)]
  intro hin_m
  rw [mem_openCircumdisk_iff, dist_eq_norm] at hin_m
  have hdiff_m_neg : ‖m w₄ - circumcenter (m w₁) (m w₂) (m w₃)‖ ^ 2 -
      ‖m w₁ - circumcenter (m w₁) (m w₂) (m w₃)‖ ^ 2 < 0 := by
    nlinarith [norm_nonneg (m w₄ - circumcenter (m w₁) (m w₂) (m w₃)),
      norm_nonneg (m w₁ - circumcenter (m w₁) (m w₂) (m w₃))]
  have hprod_pos :
      0 < (((‖m w₄ - circumcenter (m w₁) (m w₂) (m w₃)‖ ^ 2 -
              ‖m w₁ - circumcenter (m w₁) (m w₂) (m w₃)‖ ^ 2) *
            triangleDet (m w₁) (m w₂) (m w₃)) /
          Complex.normSq ((m w₁ - m w₃) * (m w₂ - m w₄))) *
        (((‖w₄ - circumcenter w₁ w₂ w₃‖ ^ 2 - ‖w₁ - circumcenter w₁ w₂ w₃‖ ^ 2) *
            triangleDet w₁ w₂ w₃) /
          Complex.normSq ((w₁ - w₃) * (w₂ - w₄))) := by
    rw [← hcr_im]
    have hnz : ((‖m w₄ - circumcenter (m w₁) (m w₂) (m w₃)‖ ^ 2 -
          ‖m w₁ - circumcenter (m w₁) (m w₂) (m w₃)‖ ^ 2) *
        triangleDet (m w₁) (m w₂) (m w₃)) /
      Complex.normSq ((m w₁ - m w₃) * (m w₂ - m w₄)) ≠ 0 :=
      div_ne_zero (mul_ne_zero hdiff_m_neg.ne hdet_m_ne) hnsq_m.ne'
    exact mul_self_pos.mpr hnz
  have hprod_neg :
      (((‖m w₄ - circumcenter (m w₁) (m w₂) (m w₃)‖ ^ 2 -
            ‖m w₁ - circumcenter (m w₁) (m w₂) (m w₃)‖ ^ 2) *
          triangleDet (m w₁) (m w₂) (m w₃)) /
        Complex.normSq ((m w₁ - m w₃) * (m w₂ - m w₄))) *
      (((‖w₄ - circumcenter w₁ w₂ w₃‖ ^ 2 - ‖w₁ - circumcenter w₁ w₂ w₃‖ ^ 2) *
          triangleDet w₁ w₂ w₃) /
        Complex.normSq ((w₁ - w₃) * (w₂ - w₄))) < 0 := by
    rw [div_mul_div_comm]
    refine div_neg_of_neg_of_pos ?_ (mul_pos hnsq_m hnsq_w)
    have h1 : 0 < (‖m w₄ - circumcenter (m w₁) (m w₂) (m w₃)‖ ^ 2 -
          ‖m w₁ - circumcenter (m w₁) (m w₂) (m w₃)‖ ^ 2) *
        (‖w₄ - circumcenter w₁ w₂ w₃‖ ^ 2 - ‖w₁ - circumcenter w₁ w₂ w₃‖ ^ 2) :=
      mul_pos_of_neg_of_neg hdiff_m_neg hdiff_w_neg
    have hrearr' :
        (‖m w₄ - circumcenter (m w₁) (m w₂) (m w₃)‖ ^ 2 -
            ‖m w₁ - circumcenter (m w₁) (m w₂) (m w₃)‖ ^ 2) *
          triangleDet (m w₁) (m w₂) (m w₃) *
        ((‖w₄ - circumcenter w₁ w₂ w₃‖ ^ 2 - ‖w₁ - circumcenter w₁ w₂ w₃‖ ^ 2) *
          triangleDet w₁ w₂ w₃) =
        ((‖m w₄ - circumcenter (m w₁) (m w₂) (m w₃)‖ ^ 2 -
            ‖m w₁ - circumcenter (m w₁) (m w₂) (m w₃)‖ ^ 2) *
          (‖w₄ - circumcenter w₁ w₂ w₃‖ ^ 2 - ‖w₁ - circumcenter w₁ w₂ w₃‖ ^ 2)) *
        (triangleDet w₁ w₂ w₃ * triangleDet (m w₁) (m w₂) (m w₃)) := by ring
    rw [hrearr']
    exact mul_neg_of_pos_of_neg h1 hdet_flip
  linarith

private lemma openCircumdisk_swap12 {a b c : ℂ} (hdet : triangleDet a b c ≠ 0) :
    openCircumdisk b a c = openCircumdisk a b c := by
  have hdet' : triangleDet b a c ≠ 0 := by
    have : triangleDet b a c = -triangleDet a b c := by simp [triangleDet_def]; ring
    rw [this]; exact neg_ne_zero.mpr hdet
  have hO : circumcenter b a c = circumcenter a b c := by
    refine (existsUnique_circumcenter hdet').unique ⟨(norm_sub_circumcenter_eq hdet').1,
      (norm_sub_circumcenter_eq hdet').2⟩ ?_
    exact ⟨(norm_sub_circumcenter_eq hdet).1.symm,
      (norm_sub_circumcenter_eq hdet).2.trans (norm_sub_circumcenter_eq hdet).1.symm⟩
  ext z
  simp only [mem_openCircumdisk_iff, hO, (norm_sub_circumcenter_eq hdet).1]

private noncomputable def hypCircW : Fin 4 → ℂ
  | 0 => 0
  | 1 => 1 / 2
  | 2 => 4 / 5 + (1 / 10 : ℝ) * Complex.I
  | 3 => 1 / 4 - (1 / 50 : ℝ) * Complex.I

private lemma hypCircW_norm_lt_one (v : Fin 4) : ‖hypCircW v‖ < 1 := by
  fin_cases v
  · simp [hypCircW]
  · simp [hypCircW]; norm_num
  · rw [← sq_lt_sq₀ (norm_nonneg _) zero_le_one, one_pow, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply]
    norm_num [hypCircW]
  · rw [← sq_lt_sq₀ (norm_nonneg _) zero_le_one, one_pow, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply]
    norm_num [hypCircW]

private noncomputable def hypCircK (v : Fin 4) : ℂ :=
  (kleinMap (Complex.UnitDisc.mk (hypCircW v) (hypCircW_norm_lt_one v)) : ℂ)

private lemma twoTriBary_hypCircK_injective : Function.Injective (twoTriBary hypCircK) := by
  have hK0 : hypCircK 0 = 0 := by simp [hypCircK, hypCircW]
  have hK1 : hypCircK 1 = (4 / 5 : ℝ) := by
    simp only [hypCircK, coe_kleinMap, Complex.UnitDisc.coe_mk, hypCircW, Complex.real_smul]
    norm_num
  have hK2_im : 0 < (hypCircK 2).im := by
    simp only [hypCircK, coe_kleinMap, Complex.UnitDisc.coe_mk, hypCircW, Complex.real_smul,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im, Complex.I_im,
      Complex.I_re]
    norm_num
    positivity
  have hK3_im : (hypCircK 3).im < 0 := by
    simp only [hypCircK, coe_kleinMap, Complex.UnitDisc.coe_mk, hypCircW, Complex.real_smul,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im, Complex.I_im,
      Complex.I_re]
    norm_num
    positivity
  exact twoTriBary_injective_of_opposite_im
    (by simp [hK0]) (by simp [hK1]) (by simp [hK0, hK1]) hK2_im hK3_im

/-- Counterexample refuting Möbius-isometry invariance of the uncentered Euclidean circumcircle
Delaunay criterion (Section 2 line 133 and Section 3 line 217 of `Delaunay.tex`): there exists a
two-triangle hyperbolic geodesic embedding `φ_h : twoTriComplex.Realization → PoincareDisc`
satisfying the uncentered Euclidean empty-circumdisk condition for every pair of adjacent triangles
in `twoTriComplex`, yet the Poincaré disc isometry `g : PoincareDisc ≃ᵢ PoincareDisc` centering
vertex `0` at `0` sends vertex `3` strictly inside `openCircumdisk` of the image of triangle
`{0, 1, 2}`, and `¬ IsHyperbolicDelaunay twoTriComplex φ_h`. -/
theorem hyperbolic_circumcircle_moebius_counterexample :
    ∃ (T : AbstractSimplicialComplex (Fin 4)) (φ_h : T.Realization → PoincareDisc)
      (g : PoincareDisc ≃ᵢ PoincareDisc),
      IsLocallyFiniteSurface T ∧
        IsHyperbolicGeodesicEmbedding T φ_h ∧
        (g ∘ φ_h) (T.vertex 0) = Complex.UnitDisc.toPoincare 0 ∧
        (∀ i j k l : Fin 4, k ≠ l → IsTriangle T i j k → IsTriangle T i j l →
          (PoincareDisc.toUnitDisc (φ_h (T.vertex l)) : ℂ) ∉
            openCircumdisk
              (PoincareDisc.toUnitDisc (φ_h (T.vertex i)) : ℂ)
              (PoincareDisc.toUnitDisc (φ_h (T.vertex j)) : ℂ)
              (PoincareDisc.toUnitDisc (φ_h (T.vertex k)) : ℂ)) ∧
        (PoincareDisc.toUnitDisc ((g ∘ φ_h) (T.vertex 3)) : ℂ) ∈
          openCircumdisk
            (PoincareDisc.toUnitDisc ((g ∘ φ_h) (T.vertex 0)) : ℂ)
            (PoincareDisc.toUnitDisc ((g ∘ φ_h) (T.vertex 1)) : ℂ)
            (PoincareDisc.toUnitDisc ((g ∘ φ_h) (T.vertex 2)) : ℂ) ∧
        ¬ IsHyperbolicDelaunay T φ_h := by
  have hballK : ∀ x : twoTriComplex.Realization, ‖twoTriBary hypCircK x‖ < 1 :=
    twoTriBary_norm_lt_one fun v ↦
      (kleinMap (Complex.UnitDisc.mk (hypCircW v) (hypCircW_norm_lt_one v))).norm_lt_one
  let ψ_h : twoTriComplex.Realization → PoincareDisc :=
    fun x ↦ poincareToKleinHomeomorph.symm (Complex.UnitDisc.mk (twoTriBary hypCircK x) (hballK x))
  have hψ_emb : IsHyperbolicGeodesicEmbedding twoTriComplex ψ_h :=
    IsGeodesicEmbedding.kleinInv_isHyperbolicGeodesicEmbedding
      (twoTriBary_isGeodesicEmbedding twoTriBary_hypCircK_injective) hballK
  have hψ_vtx (v : Fin 4) :
      (PoincareDisc.toUnitDisc (ψ_h (twoTriComplex.vertex v)) : ℂ) = hypCircW v := by
    have hkm : Complex.UnitDisc.mk (twoTriBary hypCircK (twoTriComplex.vertex v)) (hballK _) =
        kleinMap (Complex.UnitDisc.mk (hypCircW v) (hypCircW_norm_lt_one v)) := by
      apply Complex.UnitDisc.coe_injective
      rw [Complex.UnitDisc.coe_mk, twoTriBary_vertex]; rfl
    simp only [ψ_h, hkm, poincareToKleinHomeomorph_symm_apply, PoincareDisc.toUnitDisc_toPoincare,
      kleinInv_kleinMap, Complex.UnitDisc.coe_mk]
  have ha_lt : ‖((5 / 6 : ℝ) * Complex.I)‖ < 1 := by simp; norm_num
  let a : Complex.UnitDisc := Complex.UnitDisc.mk ((5 / 6 : ℝ) * Complex.I) ha_lt
  let e : PoincareDisc ≃ᵢ PoincareDisc := PoincareDisc.unitDiscMoebiusIsometryEquiv a
  let φ_h : twoTriComplex.Realization → PoincareDisc := e ∘ ψ_h
  let g : PoincareDisc ≃ᵢ PoincareDisc := e.symm
  have hφ_emb : IsHyperbolicGeodesicEmbedding twoTriComplex φ_h := hψ_emb.comp_isometryEquiv e
  have hcomp : g ∘ φ_h = ψ_h := by ext x; simp [g, φ_h]
  have h0_zero : (g ∘ φ_h) (twoTriComplex.vertex 0) = Complex.UnitDisc.toPoincare 0 := by
    rw [hcomp, ← PoincareDisc.toPoincare_toUnitDisc (ψ_h (twoTriComplex.vertex 0))]
    exact congrArg Complex.UnitDisc.toPoincare (Complex.UnitDisc.coe_injective (hψ_vtx 0))
  let m : ℂ → ℂ := fun z ↦ (z - a) / (1 - starRingEnd ℂ (a : ℂ) * z)
  have hφ_vtx (v : Fin 4) :
      (PoincareDisc.toUnitDisc (φ_h (twoTriComplex.vertex v)) : ℂ) = m (hypCircW v) := by
    simp only [φ_h, Function.comp_apply, e, PoincareDisc.unitDiscMoebiusIsometryEquiv_apply,
      PoincareDisc.toUnitDisc_toPoincare, coe_unitDiscMoebius, hψ_vtx, m]
  have hdet_w2 : triangleDet (hypCircW 0) (hypCircW 1) (hypCircW 2) = 1 / 20 := by
    simp [triangleDet_def, hypCircW]; norm_num
  have hdet_w3 : triangleDet (hypCircW 0) (hypCircW 1) (hypCircW 3) = -(1 / 100) := by
    simp [triangleDet_def, hypCircW]; norm_num
  have hO2 : circumcenter (hypCircW 0) (hypCircW 1) (hypCircW 2) =
      1 / 4 + (5 / 4 : ℝ) * Complex.I := by
    refine (existsUnique_circumcenter (by rw [hdet_w2]; norm_num)).unique
      ⟨(norm_sub_circumcenter_eq (by rw [hdet_w2]; norm_num)).1,
       (norm_sub_circumcenter_eq (by rw [hdet_w2]; norm_num)).2⟩ ⟨?_, ?_⟩
    · apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hypCircW]; norm_num
    · apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hypCircW]; norm_num
  have hO3 : circumcenter (hypCircW 0) (hypCircW 1) (hypCircW 3) =
      1 / 4 + (621 / 400 : ℝ) * Complex.I := by
    refine (existsUnique_circumcenter (by rw [hdet_w3]; norm_num)).unique
      ⟨(norm_sub_circumcenter_eq (by rw [hdet_w3]; norm_num)).1,
       (norm_sub_circumcenter_eq (by rw [hdet_w3]; norm_num)).2⟩ ⟨?_, ?_⟩
    · apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hypCircW]; norm_num
    · apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hypCircW]; norm_num
  have hin_w3 : hypCircW 3 ∈ openCircumdisk (hypCircW 0) (hypCircW 1) (hypCircW 2) := by
    rw [mem_openCircumdisk_iff, dist_eq_norm, hO2,
      ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
    norm_num [hypCircW]
  have hin_w2 : hypCircW 2 ∈ openCircumdisk (hypCircW 0) (hypCircW 1) (hypCircW 3) := by
    rw [mem_openCircumdisk_iff, dist_eq_norm, hO3,
      ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
    norm_num [hypCircW]
  have ha_conj : starRingEnd ℂ ((5 / 6 : ℝ) * Complex.I) = -(5 / 6 : ℝ) * Complex.I := by
    rw [map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
  have hm0 : m (hypCircW 0) = -(5 / 6 : ℝ) * Complex.I := by
    simp [m, a, hypCircW]
  have hm1 : m (hypCircW 1) = (22 / 169 : ℝ) - (150 / 169 : ℝ) * Complex.I := by
    have hden : (1 : ℂ) - starRingEnd ℂ ((5 / 6 : ℝ) * Complex.I) * (1 / 2) ≠ 0 :=
      one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one (hypCircW_norm_lt_one 1).le ha_lt
    simp only [m, a, hypCircW, Complex.UnitDisc.coe_mk]
    rw [div_eq_iff hden, ha_conj]
    apply Complex.ext <;> simp <;> norm_num
  have hm2 : m (hypCircW 2) = (176 / 925 : ℝ) - (868 / 925 : ℝ) * Complex.I := by
    have hden : (1 : ℂ) - starRingEnd ℂ ((5 / 6 : ℝ) * Complex.I) *
        (4 / 5 + (1 / 10 : ℝ) * Complex.I) ≠ 0 :=
      one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one (hypCircW_norm_lt_one 2).le ha_lt
    simp only [m, a, hypCircW, Complex.UnitDisc.coe_mk]
    rw [div_eq_iff hden, ha_conj]
    apply Complex.ext <;> simp <;> norm_num
  have hm3 : m (hypCircW 3) = (1100 / 15509 : ℝ) - (66214 / 77545 : ℝ) * Complex.I := by
    have hden : (1 : ℂ) - starRingEnd ℂ ((5 / 6 : ℝ) * Complex.I) *
        (1 / 4 - (1 / 50 : ℝ) * Complex.I) ≠ 0 :=
      one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one (hypCircW_norm_lt_one 3).le ha_lt
    simp only [m, a, hypCircW, Complex.UnitDisc.coe_mk]
    rw [div_eq_iff hden, ha_conj]
    apply Complex.ext <;> simp <;> norm_num
  have hdet_m2 : triangleDet (m (hypCircW 0)) (m (hypCircW 1)) (m (hypCircW 2)) < 0 := by
    rw [hm0, hm1, hm2]; simp [triangleDet_def]; norm_num
  have hdet_m3 : 0 < triangleDet (m (hypCircW 0)) (m (hypCircW 1)) (m (hypCircW 3)) := by
    rw [hm0, hm1, hm3]; simp [triangleDet_def]; norm_num
  have hout3 : m (hypCircW 3) ∉ openCircumdisk (m (hypCircW 0)) (m (hypCircW 1)) (m (hypCircW 2)) :=
    notMem_openCircumdisk_of_moebius_det_flip
      (hypCircW_norm_lt_one 0) (hypCircW_norm_lt_one 1)
      (hypCircW_norm_lt_one 2) (hypCircW_norm_lt_one 3)
      (fun h ↦ by have := congrArg Complex.im h; norm_num [hypCircW] at this)
      (fun h ↦ by have := congrArg Complex.im h; norm_num [hypCircW] at this)
      (by rw [hdet_w2]; norm_num) hin_w3 (by rw [hdet_w2]; nlinarith)
  have hout2 : m (hypCircW 2) ∉ openCircumdisk (m (hypCircW 0)) (m (hypCircW 1)) (m (hypCircW 3)) :=
    notMem_openCircumdisk_of_moebius_det_flip
      (hypCircW_norm_lt_one 0) (hypCircW_norm_lt_one 1)
      (hypCircW_norm_lt_one 3) (hypCircW_norm_lt_one 2)
      (fun h ↦ by have := congrArg Complex.im h; norm_num [hypCircW] at this)
      (fun h ↦ by have := congrArg Complex.im h; norm_num [hypCircW] at this)
      (by rw [hdet_w3]; norm_num) hin_w2 (by rw [hdet_w3]; nlinarith)
  have hopp : ∀ k : Fin 4, IsTriangle twoTriComplex 0 1 k ↔ k = 2 ∨ k = 3 := by
    intro k; rw [isTriangle_iff, mem_twoTriComplex_iff]; fin_cases k <;> decide
  have hshared_bool : ∀ i j k l : Fin 4, k ≠ l → twoTriHasTri i j k = true →
      twoTriHasTri i j l = true → (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by decide
  have huncent : ∀ i j k l : Fin 4, k ≠ l → IsTriangle twoTriComplex i j k →
      IsTriangle twoTriComplex i j l →
      (PoincareDisc.toUnitDisc (φ_h (twoTriComplex.vertex l)) : ℂ) ∉
        openCircumdisk
          (PoincareDisc.toUnitDisc (φ_h (twoTriComplex.vertex i)) : ℂ)
          (PoincareDisc.toUnitDisc (φ_h (twoTriComplex.vertex j)) : ℂ)
          (PoincareDisc.toUnitDisc (φ_h (twoTriComplex.vertex k)) : ℂ) := by
    intro i j k l hne hk hl
    have htri_chk (p q r : Fin 4) (ht : IsTriangle twoTriComplex p q r) :
        twoTriHasTri p q r = true :=
      (twoTri_link_adj_iff p q r).mp (vertexLink_oneSkeleton_adj_iff_isTriangle.mpr ht)
    have hij := hshared_bool i j k l hne (htri_chk i j k hk) (htri_chk i j l hl)
    have hkl : (k = 2 ∧ l = 3) ∨ (k = 3 ∧ l = 2) := by
      rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases (hopp k).mp hk with rfl | rfl <;> rcases (hopp l).mp hl with rfl | rfl <;>
          first | exact absurd rfl hne | tauto
      · rcases (hopp k).mp hk.swap_12 with rfl | rfl <;>
          rcases (hopp l).mp hl.swap_12 with rfl | rfl <;>
          first | exact absurd rfl hne | tauto
    simp only [hφ_vtx]
    rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hkl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hout3
    · exact hout2
    · rwa [openCircumdisk_swap12 hdet_m2.ne]
    · rwa [openCircumdisk_swap12 hdet_m3.ne']
  have hnot_del : ¬ IsHyperbolicDelaunay twoTriComplex φ_h := by
    intro hdel
    have hdel_ψ : IsHyperbolicDelaunay twoTriComplex ψ_h := by
      rw [← hcomp]; exact hdel.comp_isometryEquiv g
    have h0ψ : ψ_h (twoTriComplex.vertex 0) = Complex.UnitDisc.toPoincare 0 := by
      rw [← hcomp]; exact h0_zero
    have hdet_opp : 0 <
        triangleDet (PoincareDisc.toUnitDisc (ψ_h (twoTriComplex.vertex 0)) : ℂ)
          (PoincareDisc.toUnitDisc (ψ_h (twoTriComplex.vertex 1)) : ℂ)
          (PoincareDisc.toUnitDisc (ψ_h (twoTriComplex.vertex 2)) : ℂ) *
        triangleDet (PoincareDisc.toUnitDisc (ψ_h (twoTriComplex.vertex 1)) : ℂ)
          (PoincareDisc.toUnitDisc (ψ_h (twoTriComplex.vertex 0)) : ℂ)
          (PoincareDisc.toUnitDisc (ψ_h (twoTriComplex.vertex 3)) : ℂ) := by
      rw [hψ_vtx 0, hψ_vtx 1, hψ_vtx 2, hψ_vtx 3]
      simp [triangleDet_def, hypCircW]
    have hout_w3 : (PoincareDisc.toUnitDisc (ψ_h (twoTriComplex.vertex 3)) : ℂ) ∉
        Metric.ball (circumcenter (hypCircW 0) (hypCircW 1) (hypCircW 2))
          ‖hypCircW 0 - circumcenter (hypCircW 0) (hypCircW 1) (hypCircW 2)‖ :=
      (IsHyperbolicDelaunay.iff_circumdisk_of_eq_zero h0ψ hdet_opp
        (by rw [hψ_vtx 0, dist_eq_norm])
        (by rw [hψ_vtx 1, dist_eq_norm, (norm_sub_circumcenter_eq (by rw [hdet_w2]; norm_num)).1])
        (by rw [hψ_vtx 2, dist_eq_norm,
          (norm_sub_circumcenter_eq (by rw [hdet_w2]; norm_num)).2])).mp
        (hdel_ψ 0 1 2 3 (by decide) ((hopp 2).mpr (Or.inl rfl)) ((hopp 3).mpr (Or.inr rfl)))
    rw [hψ_vtx 3] at hout_w3
    exact hout_w3 hin_w3
  refine ⟨twoTriComplex, φ_h, g, isLocallyFiniteSurface_twoTriComplex, hφ_emb, h0_zero,
    huncent, ?_, hnot_del⟩
  rw [hcomp, hψ_vtx 0, hψ_vtx 1, hψ_vtx 2, hψ_vtx 3]
  exact hin_w3

end InvertedScalingAndCircumcircleCounterexamples

end Papers.arxiv_2208_04304

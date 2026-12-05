module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiang-Chao Wan, Yi Wang, Fu-Tao Hu,
   "Spectra of Weighted Uniform Hypertrees", arXiv:2203.15339, https://arxiv.org/abs/2203.15339,
   DOI: https://doi.org/10.37236/10942. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_15339.MatchingNormality
public import Papers.arxiv_2203_15339.SupportForest

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Spectra of Weighted Uniform Hypertrees

Complete spectral characterization of order-`k` (`3 ≤ k`) weighted adjacency tensors of uniform
hypertrees via subhypertree weighted matching polynomials, largest-root characterization of the
spectral radius for nonnegative weightings, recovery of the Clark–Cooper unweighted hypertree
spectrum, Laplacian and signless Laplacian hypertree corollaries (both for general vertex-finite
hypergraphs and on canonical `Hypergraph.adjTensor`, `Hypergraph.lapTensor`, and
`Hypergraph.signlessLapTensor` carriers), and an explicit intended-domain non-vacuity and
proper-subhypertree witness on `Fin 5` (`arXiv:2203.15339`, Sections 1 and 4, proved under
standard Lean axioms).

## Main declarations
- **Weighted hypertree spectrum**:
  `isEigenvalue_weightedAdjTensor_iff_exists_isSubhypertree_isRoot_weightedMatchingPoly`,
  `isEigenvalue_weightedAdjTensor_iff`, `isRoot_weightedMatchingPoly_spectralRadius`,
  `isEigenvalue_toComplex_of_isRoot_weightedMatchingPoly`,
  `isGreatest_isRoot_weightedMatchingPoly_spectralRadius`,
  `isGreatest_norm_complex_isRoot_weightedMatchingPoly_spectralRadius`,
  `weighted_hypertree_spectrum`.
- **Clark–Cooper unweighted hypertree spectrum**:
  `isRoot_unweightedMatchingPoly_iff_isRoot_clarkCooperPoly`,
  `isEigenvalue_unweighted_iff_exists_isSubhypertree_isRoot_clarkCooperPoly`,
  `isEigenvalue_adjTensor_toComplex_iff_exists_induce_isRoot_clarkCooperPoly`,
  `isGreatest_isRoot_unweightedMatchingPoly_spectralRadius`.
- **Laplacian and signless Laplacian hypertree corollaries**:
  `isEigenvalue_lapWeighting_degree`, `isEigenvalue_signlessLapWeighting_degree`,
  `isEigenvalue_lapWeighting_iff_exists_isSubhypertree_isRoot_lapMatchingPoly`,
  `isEigenvalue_signlessLapWeighting_iff_exists_isSubhypertree_isRoot_signlessLapMatchingPoly`,
  `isGreatest_isRoot_signlessLapMatchingPoly_spectralRadius`,
  `isEigenvalue_lapTensor_toComplex_degree`, `isEigenvalue_signlessLapTensor_toComplex_degree`,
  `isEigenvalue_lapTensor_toComplex_iff_exists_isSubhypertree`,
  `isEigenvalue_signlessLapTensor_toComplex_iff_exists_isSubhypertree`,
  `isGreatest_isRoot_signlessLapMatchingPoly_signlessLapSpectralRadius`.
- **Intended-domain non-vacuity witness (`Fin 5`)**:
  `twoEdgeThreeFinFive`, `isUniform_twoEdgeThreeFinFive`, `isHypertree_twoEdgeThreeFinFive`,
  `clarkCooperPoly_twoEdgeThreeFinFive`, `unweightedMatchingPoly_twoEdgeThreeFinFive`,
  `twoEdgeThreeFinFive_spectrum_witness`.

## Source correspondence
- `main.tex`,  (lines 194–197):
  `isRoot_unweightedMatchingPoly_iff_isRoot_clarkCooperPoly`,
  `isEigenvalue_unweighted_iff_exists_isSubhypertree_isRoot_clarkCooperPoly`,
  `isEigenvalue_adjTensor_toComplex_iff_exists_induce_isRoot_clarkCooperPoly`,
  `isGreatest_isRoot_unweightedMatchingPoly_spectralRadius`.
-  (lines 222–228 and 653–689):
  `isEigenvalue_weightedAdjTensor_iff_exists_isSubhypertree_isRoot_weightedMatchingPoly`,
  `isEigenvalue_weightedAdjTensor_iff`, `isRoot_weightedMatchingPoly_spectralRadius`,
  `isEigenvalue_toComplex_of_isRoot_weightedMatchingPoly`,
  `isGreatest_isRoot_weightedMatchingPoly_spectralRadius`,
  `isGreatest_norm_complex_isRoot_weightedMatchingPoly_spectralRadius`,
  `weighted_hypertree_spectrum`.
-  (lines 248–265):
  `isEigenvalue_lapWeighting_degree`, `isEigenvalue_signlessLapWeighting_degree`,
  `isEigenvalue_lapWeighting_iff_exists_isSubhypertree_isRoot_lapMatchingPoly`,
  `isEigenvalue_signlessLapWeighting_iff_exists_isSubhypertree_isRoot_signlessLapMatchingPoly`,
  `isGreatest_isRoot_signlessLapMatchingPoly_spectralRadius`,
  `isEigenvalue_lapTensor_toComplex_degree`, `isEigenvalue_signlessLapTensor_toComplex_degree`,
  `isEigenvalue_lapTensor_toComplex_iff_exists_isSubhypertree`,
  `isEigenvalue_signlessLapTensor_toComplex_iff_exists_isSubhypertree`,
  `isGreatest_isRoot_signlessLapMatchingPoly_signlessLapSpectralRadius`.

## Formalization Notes
None.
-/

public section

open scoped Finset Polynomial

namespace Papers.arxiv_2203_15339

open Hypergraph

section WeightedHypertreeSpectrum

/-- **Subhypertree matching-polynomial characterization of non-vertex-weight eigenvalues**: for a
finite `k`-uniform hypertree `T` (`3 ≤ k`) over an algebraically closed field `R` of characteristic
zero, an arbitrary weighting `w : Weighting V R`, and a scalar `lam : R` avoiding all vertex weights
on `V(T)`, `lam` is an eigenvalue of `weightedAdjTensor T k w` if and only if `T` contains a
subhypertree `T'` such that `lam` is a root of `weightedMatchingPoly T' k w`. -/
theorem isEigenvalue_weightedAdjTensor_iff_exists_isSubhypertree_isRoot_weightedMatchingPoly
    {V R : Type*} [Field R] [CharZero R] [IsAlgClosed R] {T : Hypergraph V} {k : ℕ} (hk : 3 ≤ k)
    [Fintype V(T)] (hu : T.IsUniform k) (hT : T.IsHypertree) (w : Weighting V R) {lam : R}
    (hlam : ∀ v ∈ V(T), lam ≠ w.vertex v) :
    (weightedAdjTensor T k w).IsEigenvalue lam ↔
      ∃ T' : Hypergraph V, IsSubhypertree T' T ∧ (weightedMatchingPoly T' k w).IsRoot lam := by
  rw [isEigenvalue_weightedAdjTensor_iff_exists_isSubhypertree_isLambdaNormal hk hu hT w hlam]
  constructor
  · rintro ⟨T', hsub, hnorm⟩
    have _ : Finite V(T') :=
      ((Set.toFinite V(T)).subset (isSubhypergraph_iff.mp hsub.isSubhypergraph).1).to_subtype
    have hlam' : ∀ v ∈ V(T'), lam ≠ w.vertex v :=
      fun v hv ↦ hlam v ((isSubhypergraph_iff.mp hsub.isSubhypergraph).1 hv)
    exact ⟨T', hsub, hnorm.isRoot_weightedMatchingPoly (hsub.isUniform hu) hsub.isHypertree hlam'⟩
  · rintro ⟨T', hsub, hroot⟩
    have _ : Finite V(T') :=
      ((Set.toFinite V(T)).subset (isSubhypergraph_iff.mp hsub.isSubhypergraph).1).to_subtype
    have hlam' : ∀ v ∈ V(T'), lam ≠ w.vertex v :=
      fun v hv ↦ hlam v ((isSubhypergraph_iff.mp hsub.isSubhypergraph).1 hv)
    obtain ⟨T'', hsub'', hnorm''⟩ :=
      exists_isSubhypertree_isLambdaNormal_of_isRoot_weightedMatchingPoly
        (hsub.isUniform hu) hsub.isHypertree w hlam' hroot
    exact ⟨T'', hsub''.trans hsub, hnorm''⟩

/-- **Unconditional full-spectrum characterization for weighted uniform hypertrees**: for a finite
`k`-uniform hypertree `T` (`3 ≤ k`) over an algebraically closed field `R` of characteristic zero
and any weighting `w : Weighting V R`, a scalar `lam : R` is an eigenvalue of
`weightedAdjTensor T k w` if and only if either `lam = w.vertex v` for some `v ∈ V(T)` or `lam` is
a root of `weightedMatchingPoly T' k w` for some subhypertree `T'` of `T`. -/
theorem isEigenvalue_weightedAdjTensor_iff
    {V R : Type*} [Field R] [CharZero R] [IsAlgClosed R] {T : Hypergraph V} {k : ℕ} (hk : 3 ≤ k)
    [Fintype V(T)] (hu : T.IsUniform k) (hT : T.IsHypertree) (w : Weighting V R)
    (lam : R) :
    (weightedAdjTensor T k w).IsEigenvalue lam ↔
      (∃ v ∈ V(T), lam = w.vertex v) ∨
        ∃ T' : Hypergraph V, IsSubhypertree T' T ∧ (weightedMatchingPoly T' k w).IsRoot lam := by
  by_cases hv : ∃ v ∈ V(T), lam = w.vertex v
  · refine iff_of_true ?_ (Or.inl hv)
    obtain ⟨v, hvT, rfl⟩ := hv
    exact isEigenvalue_weightedAdjTensor_vertex hk hu w hvT
  · rw [or_iff_right hv]
    exact isEigenvalue_weightedAdjTensor_iff_exists_isSubhypertree_isRoot_weightedMatchingPoly
      hk hu hT w fun v hvT heq ↦ hv ⟨v, hvT, heq⟩

private lemma vertexSet_eq_singleton_of_isConnected_of_edgeSet_eq_empty {V : Type*}
    {H : Hypergraph V} (hc : H.IsConnected) (hemp : E(H) = ∅) {v₀ : V} (hv₀ : v₀ ∈ V(H)) :
    V(H) = {v₀} := by
  refine Set.Subset.antisymm (fun u hu ↦ ?_) (Set.singleton_subset_iff.mpr hv₀)
  obtain ⟨p⟩ := (H.isConnected_iff_exists_walk.mp hc).2 hv₀ hu
  cases p with
  | nil _ => exact Set.mem_singleton v₀
  | cons _ he _ _ _ _ => exact (hemp ▸ he).elim

private lemma setOf_isMatching_eq_singleton_empty_of_edgeSet_eq_empty {V : Type*}
    {H : Hypergraph V} (hemp : E(H) = ∅) :
    {M : Set (Set V) | H.IsMatching M} = {∅} := by
  ext M
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  refine ⟨fun hM ↦ Set.eq_empty_of_subset_empty (hemp ▸ (isMatching_iff.mp hM).1), ?_⟩
  rintro rfl
  exact H.isMatching_empty

/-- For a finite `k`-uniform hypertree `T` (`3 ≤ k`) equipped with a nonnegative real weighting `w`,
the spectral radius `(weightedAdjTensor T k w).spectralRadius` is a real root of
`weightedMatchingPoly T k w`. -/
theorem isRoot_weightedMatchingPoly_spectralRadius
    {V : Type*} {T : Hypergraph V} {k : ℕ} (hk : 3 ≤ k) [Fintype V(T)] (hu : T.IsUniform k)
    (hT : T.IsHypertree) {w : Weighting V ℝ} (hw : IsNonnegWeighting T w) :
    (weightedMatchingPoly T k w).IsRoot (weightedAdjTensor T k w).spectralRadius := by
  rcases E(T).eq_empty_or_nonempty with hemp | hE
  · obtain ⟨v₀, hv₀⟩ := ((isConnected_def T).mp hT.isConnected).1
    have hV₀ : V(T) = {v₀} :=
      vertexSet_eq_singleton_of_isConnected_of_edgeSet_eq_empty hT.isConnected hemp hv₀
    have hρ : (weightedAdjTensor T k w).spectralRadius = w.vertex v₀ :=
      spectralRadius_weightedAdjTensor_of_edgeSet_eq_empty (by omega) hT.isConnected hemp hw hv₀
    rw [hρ, Polynomial.IsRoot.def, eval_weightedMatchingPoly (Set.toFinite V(T)) k w (w.vertex v₀),
      setOf_isMatching_eq_singleton_empty_of_edgeSet_eq_empty hemp, finsum_mem_singleton]
    simp [hV₀]
  · have hnorm : IsLambdaNormal T w (weightedAdjTensor T k w).spectralRadius :=
      isLambdaNormal_spectralRadius_of_edgeSet_nonempty (by omega) hu hT.isConnected hw hE
    have hlam : ∀ v ∈ V(T), (weightedAdjTensor T k w).spectralRadius ≠ w.vertex v :=
      fun v hv ↦
        (vertex_lt_spectralRadius_weightedAdjTensor_of_edgeSet_nonempty (by omega) hu
          hT.isConnected hw hE v hv).ne'
    exact hnorm.isRoot_weightedMatchingPoly hu hT hlam

/-- Every complex root of `weightedMatchingPoly T k w` on a finite `k`-uniform hypertree `T`
(`3 ≤ k`) is an eigenvalue of `weightedAdjTensor T k w`. -/
theorem isEigenvalue_toComplex_of_isRoot_weightedMatchingPoly
    {V : Type*} {T : Hypergraph V} {k : ℕ} (hk : 3 ≤ k) [Fintype V(T)] (hu : T.IsUniform k)
    (hT : T.IsHypertree) (w : Weighting V ℂ) {lam : ℂ}
    (hroot : (weightedMatchingPoly T k w).IsRoot lam) :
    (weightedAdjTensor T k w).IsEigenvalue lam :=
  (isEigenvalue_weightedAdjTensor_iff hk hu hT w lam).mpr
    (Or.inr ⟨T, IsSubhypertree.refl hT, hroot⟩)

private lemma isRoot_toComplex_of_isRoot {V : Type*} {H : Hypergraph V} (hV : V(H).Finite)
    (k : ℕ) (w : Weighting V ℝ) {r : ℝ} (hr : (weightedMatchingPoly H k w).IsRoot r) :
    (weightedMatchingPoly H k w.toComplex).IsRoot (r : ℂ) := by
  rw [← map_ofReal_weightedMatchingPoly hV k w, Polynomial.IsRoot.def,
    show (r : ℂ) = Complex.ofRealHom r from rfl, Polynomial.eval_map_apply, hr.eq_zero, map_zero]

private lemma spectralRadius_weightedAdjTensor_nonneg {V : Type*} {T : Hypergraph V}
    [Fintype V(T)] {k : ℕ} (hk : 2 ≤ k) (hu : T.IsUniform k) (hc : T.IsConnected)
    {w : Weighting V ℝ} (hw : IsNonnegWeighting T w) :
    0 ≤ (weightedAdjTensor T k w).spectralRadius := by
  obtain ⟨v₀, hv₀⟩ := ((isConnected_def T).mp hc).1
  rcases E(T).eq_empty_or_nonempty with hemp | hE
  · rw [spectralRadius_weightedAdjTensor_of_edgeSet_eq_empty (by omega) hc hemp hw hv₀]
    exact hw.vertex_nonneg hv₀
  · exact (hw.vertex_nonneg hv₀).trans
      (vertex_lt_spectralRadius_weightedAdjTensor_of_edgeSet_nonempty hk hu hc hw hE v₀ hv₀).le

/-- **Spectral radius as largest real root of the weighted matching polynomial**: for a finite
`k`-uniform hypertree `T` (`3 ≤ k`) equipped with a nonnegative real weighting `w`, the spectral
radius `(weightedAdjTensor T k w).spectralRadius` is the greatest real root of
`weightedMatchingPoly T k w`. -/
theorem isGreatest_isRoot_weightedMatchingPoly_spectralRadius
    {V : Type*} {T : Hypergraph V} {k : ℕ} (hk : 3 ≤ k) [Fintype V(T)] (hu : T.IsUniform k)
    (hT : T.IsHypertree) {w : Weighting V ℝ} (hw : IsNonnegWeighting T w) :
    IsGreatest { r : ℝ | (weightedMatchingPoly T k w).IsRoot r }
      (weightedAdjTensor T k w).spectralRadius := by
  refine ⟨isRoot_weightedMatchingPoly_spectralRadius hk hu hT hw, fun r hr ↦ ?_⟩
  have hrC : (weightedMatchingPoly T k w.toComplex).IsRoot (r : ℂ) :=
    isRoot_toComplex_of_isRoot (Set.toFinite V(T)) k w hr
  have heig : (weightedAdjTensor T k w.toComplex).IsEigenvalue (r : ℂ) :=
    isEigenvalue_toComplex_of_isRoot_weightedMatchingPoly hk hu hT w.toComplex hrC
  have hnorm_le : ‖(r : ℂ)‖ ≤ (weightedAdjTensor T k w).spectralRadius :=
    (isGreatest_norm_eigenvalues_spectralRadius_weightedAdjTensor (by omega)
      ((isConnected_def T).mp hT.isConnected).1 hw).2 ⟨(r : ℂ), heig, rfl⟩
  exact (le_abs_self r).trans (by rwa [Complex.norm_real] at hnorm_le)

/-- **Spectral radius as greatest modulus of complex roots of the weighted matching polynomial**:
for a finite `k`-uniform hypertree `T` (`3 ≤ k`) equipped with a nonnegative real weighting `w`,
`(weightedAdjTensor T k w).spectralRadius` is the greatest modulus among all complex roots of
`weightedMatchingPoly T k w.toComplex`. -/
theorem isGreatest_norm_complex_isRoot_weightedMatchingPoly_spectralRadius
    {V : Type*} {T : Hypergraph V} {k : ℕ} (hk : 3 ≤ k) [Fintype V(T)] (hu : T.IsUniform k)
    (hT : T.IsHypertree) {w : Weighting V ℝ} (hw : IsNonnegWeighting T w) :
    IsGreatest { t : ℝ | ∃ μ : ℂ, (weightedMatchingPoly T k w.toComplex).IsRoot μ ∧ t = ‖μ‖ }
      (weightedAdjTensor T k w).spectralRadius := by
  let ρ : ℝ := (weightedAdjTensor T k w).spectralRadius
  have hρ_nonneg : 0 ≤ ρ :=
    spectralRadius_weightedAdjTensor_nonneg (by omega) hu hT.isConnected hw
  refine ⟨⟨(ρ : ℂ), isRoot_toComplex_of_isRoot (Set.toFinite V(T)) k w
    (isRoot_weightedMatchingPoly_spectralRadius hk hu hT hw), ?_⟩, ?_⟩
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hρ_nonneg]
  · rintro t ⟨μ, hμ_root, rfl⟩
    exact (isGreatest_norm_eigenvalues_spectralRadius_weightedAdjTensor (by omega)
      ((isConnected_def T).mp hT.isConnected).1 hw).2
      ⟨μ, isEigenvalue_toComplex_of_isRoot_weightedMatchingPoly hk hu hT w.toComplex hμ_root, rfl⟩

/-- **Main spectrum theorem for complex weighted uniform hypertrees**: for a finite `k`-uniform
hypertree `T` (`3 ≤ k`) equipped with a complex weighting `w : Weighting V ℂ`, every vertex weight
`w.vertex v` (`v ∈ V(T)`) is an eigenvalue of `weightedAdjTensor T k w`, and any scalar `lam : ℂ`
distinct from all vertex weights on `V(T)` is an eigenvalue of `weightedAdjTensor T k w` if and only
if `T` contains a subhypertree `T'` such that `lam` is a root of `weightedMatchingPoly T' k w`. -/
theorem weighted_hypertree_spectrum
    {V : Type*} {T : Hypergraph V} {k : ℕ} (hk : 3 ≤ k) [Fintype V(T)] (hu : T.IsUniform k)
    (hT : T.IsHypertree) (w : Weighting V ℂ) :
    (∀ v ∈ V(T), (weightedAdjTensor T k w).IsEigenvalue (w.vertex v)) ∧
      ∀ lam : ℂ, (∀ v ∈ V(T), lam ≠ w.vertex v) →
        ((weightedAdjTensor T k w).IsEigenvalue lam ↔
          ∃ T' : Hypergraph V,
            IsSubhypertree T' T ∧ (weightedMatchingPoly T' k w).IsRoot lam) :=
  ⟨fun _ hv ↦ isEigenvalue_weightedAdjTensor_vertex hk hu w hv,
    fun _ hlam ↦
      isEigenvalue_weightedAdjTensor_iff_exists_isSubhypertree_isRoot_weightedMatchingPoly
        hk hu hT w hlam⟩

end WeightedHypertreeSpectrum

section ClarkCooperUnweightedSpectrum

/-- Over an integral domain `R`, a nonzero scalar `lam ≠ 0` is a root of the unweighted matching
polynomial `unweightedMatchingPoly H R k` of a vertex-finite `k`-uniform hypergraph `H` if and only
if it is a root of the Clark–Cooper polynomial `clarkCooperPoly H R k`. -/
theorem isRoot_unweightedMatchingPoly_iff_isRoot_clarkCooperPoly
    {V R : Type*} [CommRing R] [IsDomain R] {H : Hypergraph V} {k : ℕ} (hV : V(H).Finite)
    (hu : H.IsUniform k) {lam : R} (hlam : lam ≠ 0) :
    (unweightedMatchingPoly H R k).IsRoot lam ↔ (clarkCooperPoly H R k).IsRoot lam := by
  rw [unweightedMatchingPoly_eq_X_pow_mul_clarkCooperPoly hV hu R, Polynomial.IsRoot.def,
    Polynomial.IsRoot.def, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    mul_eq_zero, or_iff_right (pow_ne_zero _ hlam)]

/-- **Clark–Cooper unweighted hypertree spectrum (`weightedAdjTensor` form)**: for a finite
`k`-uniform hypertree `T` (`3 ≤ k`) over an algebraically closed field `R` of characteristic zero,
a nonzero scalar `lam ≠ 0` is an eigenvalue of `weightedAdjTensor T k (unweightedWeighting V R)` if
and only if `T` contains a subhypertree `T'` such that `lam` is a root of
`clarkCooperPoly T' R k`. -/
theorem isEigenvalue_unweighted_iff_exists_isSubhypertree_isRoot_clarkCooperPoly
    {V R : Type*} [Field R] [CharZero R] [IsAlgClosed R] {T : Hypergraph V} {k : ℕ} (hk : 3 ≤ k)
    [Fintype V(T)] (hu : T.IsUniform k) (hT : T.IsHypertree) {lam : R} (hlam : lam ≠ 0) :
    (weightedAdjTensor T k (unweightedWeighting V R)).IsEigenvalue lam ↔
      ∃ T' : Hypergraph V, IsSubhypertree T' T ∧ (clarkCooperPoly T' R k).IsRoot lam := by
  have hlam' : ∀ v ∈ V(T), lam ≠ (unweightedWeighting V R).vertex v :=
    fun _ _ ↦ by simpa using hlam
  rw [isEigenvalue_weightedAdjTensor_iff_exists_isSubhypertree_isRoot_weightedMatchingPoly
    hk hu hT (unweightedWeighting V R) hlam']
  refine exists_congr fun T' ↦ and_congr_right fun hsub ↦ ?_
  rw [← unweightedMatchingPoly_def]
  exact isRoot_unweightedMatchingPoly_iff_isRoot_clarkCooperPoly
    (hsub.finite_vertexSet (Set.toFinite V(T))) (hsub.isUniform hu) hlam

/-- **Clark–Cooper unweighted hypertree spectrum (`Hypergraph.adjTensor` form)**: for a finite
`k`-uniform hypertree `T` (`3 ≤ k`) with `V(T) = Set.univ`, a nonzero complex number `lam ≠ 0` is
an eigenvalue of `(T.adjTensor k).toComplex` if and only if there exists a vertex subset `U ⊆ V(T)`
such that the induced subhypergraph `T.induce U` is a hypertree and `lam` is a root of
`clarkCooperPoly (T.induce U) ℂ k`. -/
theorem isEigenvalue_adjTensor_toComplex_iff_exists_induce_isRoot_clarkCooperPoly
    {V : Type*} [Fintype V] {T : Hypergraph V} (hV : V(T) = Set.univ) {k : ℕ}
    (hk : 3 ≤ k) (hu : T.IsUniform k) (hT : T.IsHypertree) {lam : ℂ} (hlam : lam ≠ 0) :
    ((T.adjTensor k).toComplex).IsEigenvalue lam ↔
      ∃ U ⊆ V(T), (T.induce U).IsHypertree ∧ (clarkCooperPoly (T.induce U) ℂ k).IsRoot lam := by
  classical
  let _ : Fintype V(T) := Fintype.ofFinite V(T)
  rw [← isEigenvalue_toComplex_weightedAdjTensor_unweightedWeighting_iff hV k lam,
    toComplex_weightedAdjTensor, toComplex_unweightedWeighting,
    isEigenvalue_unweighted_iff_exists_isSubhypertree_isRoot_clarkCooperPoly hk hu hT hlam]
  constructor
  · rintro ⟨T', hsub, hroot⟩
    have hU : V(T') ⊆ V(T) := (isSubhypergraph_iff.mp hsub.isSubhypergraph).1
    have heq : T' = T.induce V(T') := hsub.eq_induce (by omega) hu hT.isAcyclic
    exact ⟨V(T'), hU, heq ▸ hsub.isHypertree, heq ▸ hroot⟩
  · rintro ⟨U, _, hHT, hroot⟩
    exact ⟨T.induce U, isSubhypertree_iff.mpr ⟨T.isSubhypergraph_induce U, hHT⟩, hroot⟩

/-- For a finite `k`-uniform hypertree `T` (`3 ≤ k`) with `V(T) = Set.univ`, the canonical spectral
radius `T.spectralRadius k` is the greatest real root of `unweightedMatchingPoly T ℝ k`. -/
theorem isGreatest_isRoot_unweightedMatchingPoly_spectralRadius
    {V : Type*} [Fintype V] {T : Hypergraph V} (hV : V(T) = Set.univ) {k : ℕ}
    (hk : 3 ≤ k) (hu : T.IsUniform k) (hT : T.IsHypertree) :
    IsGreatest { r : ℝ | (unweightedMatchingPoly T ℝ k).IsRoot r } (T.spectralRadius k) := by
  classical
  let _ : Fintype V(T) := Fintype.ofFinite V(T)
  rw [← spectralRadius_weightedAdjTensor_unweightedWeighting hV k, unweightedMatchingPoly_def]
  exact isGreatest_isRoot_weightedMatchingPoly_spectralRadius hk hu hT
    (isNonnegWeighting_unweightedWeighting T)

end ClarkCooperUnweightedSpectrum

section LaplacianAndSignlessLaplacianCorollaries

/-- Every vertex degree `(T.degree v : R)` (`v ∈ V(T)`) is an eigenvalue of the order-`k` (`3 ≤ k`)
Laplacian tensor `weightedAdjTensor T k (lapWeighting T R)` of a `k`-uniform hypergraph `T`. -/
theorem isEigenvalue_lapWeighting_degree
    {V R : Type*} [Field R] [CharZero R] {T : Hypergraph V} {k : ℕ} (hk : 3 ≤ k)
    [Fintype V(T)] (hu : T.IsUniform k) {v : V} (hv : v ∈ V(T)) :
    (weightedAdjTensor T k (lapWeighting T R)).IsEigenvalue (T.degree v : R) := by
  simpa only [lapWeighting_vertex] using
    isEigenvalue_weightedAdjTensor_vertex hk hu (lapWeighting T R) hv

/-- Every vertex degree `(T.degree v : R)` (`v ∈ V(T)`) is an eigenvalue of the order-`k` (`3 ≤ k`)
signless Laplacian tensor `weightedAdjTensor T k (signlessLapWeighting T R)` of a `k`-uniform
hypergraph `T`. -/
theorem isEigenvalue_signlessLapWeighting_degree
    {V R : Type*} [Field R] [CharZero R] {T : Hypergraph V} {k : ℕ} (hk : 3 ≤ k)
    [Fintype V(T)] (hu : T.IsUniform k) {v : V} (hv : v ∈ V(T)) :
    (weightedAdjTensor T k (signlessLapWeighting T R)).IsEigenvalue (T.degree v : R) := by
  simpa only [signlessLapWeighting_vertex] using
    isEigenvalue_weightedAdjTensor_vertex hk hu (signlessLapWeighting T R) hv

/-- **Laplacian hypertree spectrum (`weightedAdjTensor` form)**: for a finite `k`-uniform hypertree
`T` (`3 ≤ k`) over an algebraically closed field `R` of characteristic zero and any scalar `lam : R`
distinct from `(T.degree v : R)` for all `v ∈ V(T)`, `lam` is an eigenvalue of
`weightedAdjTensor T k (lapWeighting T R)` if and only if `T` contains a subhypertree `T'` such that
`lam` is a root of `lapMatchingPoly T' T R k`. -/
theorem isEigenvalue_lapWeighting_iff_exists_isSubhypertree_isRoot_lapMatchingPoly
    {V R : Type*} [Field R] [CharZero R] [IsAlgClosed R] {T : Hypergraph V} {k : ℕ} (hk : 3 ≤ k)
    [Fintype V(T)] (hu : T.IsUniform k) (hT : T.IsHypertree) {lam : R}
    (hlam : ∀ v ∈ V(T), lam ≠ (T.degree v : R)) :
    (weightedAdjTensor T k (lapWeighting T R)).IsEigenvalue lam ↔
      ∃ T' : Hypergraph V, IsSubhypertree T' T ∧ (lapMatchingPoly T' T R k).IsRoot lam := by
  have hlam' : ∀ v ∈ V(T), lam ≠ (lapWeighting T R).vertex v := by
    simpa only [lapWeighting_vertex] using hlam
  simp only [lapMatchingPoly_def]
  exact isEigenvalue_weightedAdjTensor_iff_exists_isSubhypertree_isRoot_weightedMatchingPoly
    hk hu hT (lapWeighting T R) hlam'

/-- **Signless Laplacian hypertree spectrum (`weightedAdjTensor` form)**: for a finite `k`-uniform
hypertree `T` (`3 ≤ k`) over an algebraically closed field `R` of characteristic zero and any scalar
`lam : R` distinct from `(T.degree v : R)` for all `v ∈ V(T)`, `lam` is an eigenvalue of
`weightedAdjTensor T k (signlessLapWeighting T R)` if and only if `T` contains a subhypertree `T'`
such that `lam` is a root of `signlessLapMatchingPoly T' T R k`. -/
theorem isEigenvalue_signlessLapWeighting_iff_exists_isSubhypertree_isRoot_signlessLapMatchingPoly
    {V R : Type*} [Field R] [CharZero R] [IsAlgClosed R] {T : Hypergraph V} {k : ℕ} (hk : 3 ≤ k)
    [Fintype V(T)] (hu : T.IsUniform k) (hT : T.IsHypertree) {lam : R}
    (hlam : ∀ v ∈ V(T), lam ≠ (T.degree v : R)) :
    (weightedAdjTensor T k (signlessLapWeighting T R)).IsEigenvalue lam ↔
      ∃ T' : Hypergraph V,
        IsSubhypertree T' T ∧ (signlessLapMatchingPoly T' T R k).IsRoot lam := by
  have hlam' : ∀ v ∈ V(T), lam ≠ (signlessLapWeighting T R).vertex v := by
    simpa only [signlessLapWeighting_vertex] using hlam
  simp only [signlessLapMatchingPoly_def]
  exact isEigenvalue_weightedAdjTensor_iff_exists_isSubhypertree_isRoot_weightedMatchingPoly
    hk hu hT (signlessLapWeighting T R) hlam'

/-- For a finite `k`-uniform hypertree `T` (`3 ≤ k`), the signless Laplacian spectral radius
`(weightedAdjTensor T k (signlessLapWeighting T ℝ)).spectralRadius` is the greatest real root of
`signlessLapMatchingPoly T T ℝ k`. -/
theorem isGreatest_isRoot_signlessLapMatchingPoly_spectralRadius
    {V : Type*} {T : Hypergraph V} {k : ℕ} (hk : 3 ≤ k) [Fintype V(T)] (hu : T.IsUniform k)
    (hT : T.IsHypertree) :
    IsGreatest { r : ℝ | (signlessLapMatchingPoly T T ℝ k).IsRoot r }
      (weightedAdjTensor T k (signlessLapWeighting T ℝ)).spectralRadius := by
  rw [signlessLapMatchingPoly_def]
  exact isGreatest_isRoot_weightedMatchingPoly_spectralRadius hk hu hT
    (isNonnegWeighting_signlessLapWeighting T)

/-- For a finite `k`-uniform hypergraph `T` (`3 ≤ k`) with `V(T) = Set.univ`, every vertex degree
`(T.degree v : ℂ)` is an eigenvalue of `(T.lapTensor k).toComplex`. -/
theorem isEigenvalue_lapTensor_toComplex_degree
    {V : Type*} [Fintype V] {T : Hypergraph V} (hV : V(T) = Set.univ) {k : ℕ}
    (hk : 3 ≤ k) (hu : T.IsUniform k) (v : V) :
    ((T.lapTensor k).toComplex).IsEigenvalue (T.degree v : ℂ) := by
  classical
  let _ : Fintype V(T) := Fintype.ofFinite V(T)
  rw [← isEigenvalue_toComplex_weightedAdjTensor_lapWeighting_iff hV k (T.degree v : ℂ),
    toComplex_weightedAdjTensor, toComplex_lapWeighting]
  exact isEigenvalue_lapWeighting_degree hk hu (hV ▸ Set.mem_univ v)

/-- For a finite `k`-uniform hypergraph `T` (`3 ≤ k`) with `V(T) = Set.univ`, every vertex degree
`(T.degree v : ℂ)` is an eigenvalue of `(T.signlessLapTensor k).toComplex`. -/
theorem isEigenvalue_signlessLapTensor_toComplex_degree
    {V : Type*} [Fintype V] {T : Hypergraph V} (hV : V(T) = Set.univ) {k : ℕ}
    (hk : 3 ≤ k) (hu : T.IsUniform k) (v : V) :
    ((T.signlessLapTensor k).toComplex).IsEigenvalue (T.degree v : ℂ) := by
  classical
  let _ : Fintype V(T) := Fintype.ofFinite V(T)
  rw [← isEigenvalue_toComplex_weightedAdjTensor_signlessLapWeighting_iff hV k (T.degree v : ℂ),
    toComplex_weightedAdjTensor, toComplex_signlessLapWeighting]
  exact isEigenvalue_signlessLapWeighting_degree hk hu (hV ▸ Set.mem_univ v)

/-- **Laplacian hypertree spectrum (`Hypergraph.lapTensor` form)**: for a finite `k`-uniform
hypertree `T` (`3 ≤ k`) with `V(T) = Set.univ` and any complex number `lam` distinct from all vertex
degrees `(T.degree v : ℂ)`, `lam` is an eigenvalue of `(T.lapTensor k).toComplex` if and only if `T`
contains a subhypertree `T'` such that `lam` is a root of `lapMatchingPoly T' T ℂ k`. -/
theorem isEigenvalue_lapTensor_toComplex_iff_exists_isSubhypertree
    {V : Type*} [Fintype V] {T : Hypergraph V} (hV : V(T) = Set.univ) {k : ℕ}
    (hk : 3 ≤ k) (hu : T.IsUniform k) (hT : T.IsHypertree) {lam : ℂ}
    (hlam : ∀ v : V, lam ≠ (T.degree v : ℂ)) :
    ((T.lapTensor k).toComplex).IsEigenvalue lam ↔
      ∃ T' : Hypergraph V, IsSubhypertree T' T ∧ (lapMatchingPoly T' T ℂ k).IsRoot lam := by
  classical
  let _ : Fintype V(T) := Fintype.ofFinite V(T)
  rw [← isEigenvalue_toComplex_weightedAdjTensor_lapWeighting_iff hV k lam,
    toComplex_weightedAdjTensor, toComplex_lapWeighting]
  exact isEigenvalue_lapWeighting_iff_exists_isSubhypertree_isRoot_lapMatchingPoly hk hu hT
    fun v _ ↦ hlam v

/-- **Signless Laplacian hypertree spectrum (`Hypergraph.signlessLapTensor` form)**: for a finite
`k`-uniform hypertree `T` (`3 ≤ k`) with `V(T) = Set.univ` and any complex number `lam` distinct
from all vertex degrees `(T.degree v : ℂ)`, `lam` is an eigenvalue of
`(T.signlessLapTensor k).toComplex` if and only if `T` contains a subhypertree `T'` such that `lam`
is a root of `signlessLapMatchingPoly T' T ℂ k`. -/
theorem isEigenvalue_signlessLapTensor_toComplex_iff_exists_isSubhypertree
    {V : Type*} [Fintype V] {T : Hypergraph V} (hV : V(T) = Set.univ) {k : ℕ}
    (hk : 3 ≤ k) (hu : T.IsUniform k) (hT : T.IsHypertree) {lam : ℂ}
    (hlam : ∀ v : V, lam ≠ (T.degree v : ℂ)) :
    ((T.signlessLapTensor k).toComplex).IsEigenvalue lam ↔
      ∃ T' : Hypergraph V,
        IsSubhypertree T' T ∧ (signlessLapMatchingPoly T' T ℂ k).IsRoot lam := by
  classical
  let _ : Fintype V(T) := Fintype.ofFinite V(T)
  rw [← isEigenvalue_toComplex_weightedAdjTensor_signlessLapWeighting_iff hV k lam,
    toComplex_weightedAdjTensor, toComplex_signlessLapWeighting]
  exact isEigenvalue_signlessLapWeighting_iff_exists_isSubhypertree_isRoot_signlessLapMatchingPoly
    hk hu hT fun v _ ↦ hlam v

/-- For a finite `k`-uniform hypertree `T` (`3 ≤ k`) with `V(T) = Set.univ`, the canonical signless
Laplacian spectral radius `T.signlessLapSpectralRadius k` is the greatest real root of
`signlessLapMatchingPoly T T ℝ k`. -/
theorem isGreatest_isRoot_signlessLapMatchingPoly_signlessLapSpectralRadius
    {V : Type*} [Fintype V] {T : Hypergraph V} (hV : V(T) = Set.univ) {k : ℕ}
    (hk : 3 ≤ k) (hu : T.IsUniform k) (hT : T.IsHypertree) :
    IsGreatest { r : ℝ | (signlessLapMatchingPoly T T ℝ k).IsRoot r }
      (T.signlessLapSpectralRadius k) := by
  classical
  let _ : Fintype V(T) := Fintype.ofFinite V(T)
  rw [← spectralRadius_weightedAdjTensor_signlessLapWeighting hV k]
  exact isGreatest_isRoot_signlessLapMatchingPoly_spectralRadius hk hu hT

end LaplacianAndSignlessLaplacianCorollaries

section NonVacuityFinFive

private abbrev p2Edge0 : Set (Fin 5) := {0, 1, 2}
private abbrev p2Edge1 : Set (Fin 5) := {2, 3, 4}

/-- The `2`-edge `3`-uniform loose path `P_2^{(3)}` on `Fin 5` with hyperedges `{0, 1, 2}` and
`{2, 3, 4}`. -/
def twoEdgeThreeFinFive : Hypergraph (Fin 5) where
  vertexSet := Set.univ
  edgeSet := {{0, 1, 2}, {2, 3, 4}}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

lemma twoEdgeThreeFinFive_def :
    twoEdgeThreeFinFive =
      { vertexSet := Set.univ
        edgeSet := {{0, 1, 2}, {2, 3, 4}}
        subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ } := by rfl

@[simp, grind =] theorem twoEdgeThreeFinFive_vertexSet :
    V(twoEdgeThreeFinFive) = Set.univ := by rfl

@[simp, grind =] theorem twoEdgeThreeFinFive_edgeSet :
    E(twoEdgeThreeFinFive) = {{0, 1, 2}, {2, 3, 4}} := by rfl

/-- Canonical `Fintype` instance on `V(twoEdgeThreeFinFive)` via equivalence with `Fin 5`. -/
local instance instFintypeTwoEdgeThreeFinFive : Fintype V(twoEdgeThreeFinFive) :=
  Fintype.ofEquiv (Fin 5)
    ⟨fun i ↦ ⟨i, twoEdgeThreeFinFive_vertexSet ▸ Set.mem_univ i⟩,
     fun v ↦ v.1, fun _ ↦ rfl, fun _ ↦ rfl⟩

private lemma p2Edge0_ne_p2Edge1 : p2Edge0 ≠ p2Edge1 := fun h ↦ by
  have h0 : (0 : Fin 5) ∈ p2Edge1 := h ▸ (by simp [p2Edge0])
  simp [p2Edge1] at h0

/-- `twoEdgeThreeFinFive` is `3`-uniform. -/
theorem isUniform_twoEdgeThreeFinFive : twoEdgeThreeFinFive.IsUniform 3 := by
  rw [isUniform_def]
  intro e he
  rw [twoEdgeThreeFinFive_edgeSet] at he
  rcases he with rfl | rfl
  · exact ⟨Set.toFinite _, by
      rw [← (by simp : (({0, 1, 2} : Finset (Fin 5)) : Set (Fin 5)) = {0, 1, 2}),
        Set.ncard_coe_finset]
      decide⟩
  · exact ⟨Set.toFinite _, by
      rw [← (by simp : (({2, 3, 4} : Finset (Fin 5)) : Set (Fin 5)) = {2, 3, 4}),
        Set.ncard_coe_finset]
      decide⟩

private lemma vertReachable_two_twoEdgeThreeFinFive (u : Fin 5) :
    twoEdgeThreeFinFive.VertReachable u 2 := by
  fin_cases u
  · exact VertReachable.of_mem_edgeSet (Or.inl rfl) (by decide) (by decide)
  · exact VertReachable.of_mem_edgeSet (Or.inl rfl) (by decide) (by decide)
  · exact VertReachable.refl (Set.mem_univ 2)
  · exact VertReachable.of_mem_edgeSet (Or.inr rfl) (by decide) (by decide)
  · exact VertReachable.of_mem_edgeSet (Or.inr rfl) (by decide) (by decide)

/-- `twoEdgeThreeFinFive` is a hypertree. -/
theorem isHypertree_twoEdgeThreeFinFive : twoEdgeThreeFinFive.IsHypertree := by
  rw [isHypertree_def]
  refine ⟨?_, isUniform_twoEdgeThreeFinFive.hasNonemptyEdges (by omega), ?_⟩
  · rw [isConnected_def]
    exact ⟨⟨0, Set.mem_univ 0⟩, fun u _ v _ ↦
      (vertReachable_two_twoEdgeThreeFinFive u).trans
        (vertReachable_two_twoEdgeThreeFinFive v).symm⟩
  · rw [isAcyclic_def]
    intro u w hw
    rcases Walk.isCycle_iff.mp hw with ⟨hlen, -, hnd⟩
    cases w with
    | nil _ => simp at hlen
    | @cons _ x _ f₁ hf₁ hu₁ hx₁ hux w₁ =>
      cases w₁ with
      | nil _ => simp at hlen
      | @cons _ y _ f₂ hf₂ hx₂ hy₂ _ w₂ =>
        cases w₂ with
        | nil _ =>
          rw [twoEdgeThreeFinFive_edgeSet] at hf₁ hf₂
          simp only [Walk.edges_cons, Walk.edges_nil, List.nodup_cons, List.mem_singleton,
            List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_self, and_true] at hnd
          rcases hf₁ with rfl | rfl <;> rcases hf₂ with rfl | rfl
          · exact hnd rfl
          · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu₁ hy₂ hx₁ hx₂
            rcases hu₁ with rfl | rfl | rfl <;> simp at hy₂
            rcases hx₁ with rfl | rfl | rfl <;> simp at hx₂
            exact hux rfl
          · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu₁ hy₂ hx₁ hx₂
            rcases hy₂ with rfl | rfl | rfl <;> simp at hu₁
            rcases hx₂ with rfl | rfl | rfl <;> simp at hx₁
            exact hux rfl
          · exact hnd rfl
        | @cons _ _ _ f₃ hf₃ _ _ _ _ =>
          rw [twoEdgeThreeFinFive_edgeSet] at hf₁ hf₂ hf₃
          rcases hf₁ with rfl | rfl <;> rcases hf₂ with rfl | rfl <;>
            rcases hf₃ with rfl | rfl <;> simp at hnd

private lemma isMatching_singleton_p2Edge0 : twoEdgeThreeFinFive.IsMatching {p2Edge0} :=
  isMatching_iff.mpr ⟨Set.singleton_subset_iff.mpr (Or.inl rfl), Set.pairwise_singleton _ _⟩

private lemma isMatching_singleton_p2Edge1 : twoEdgeThreeFinFive.IsMatching {p2Edge1} :=
  isMatching_iff.mpr ⟨Set.singleton_subset_iff.mpr (Or.inr rfl), Set.pairwise_singleton _ _⟩

private lemma setOf_isMatching_twoEdgeThreeFinFive :
    {M : Set (Set (Fin 5)) | twoEdgeThreeFinFive.IsMatching M} = {∅, {p2Edge0}, {p2Edge1}} := by
  ext M
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun hM ↦ ?_, ?_⟩
  · rcases isMatching_iff.mp hM with ⟨hsub, hpw⟩
    by_cases h0 : p2Edge0 ∈ M <;> by_cases h1 : p2Edge1 ∈ M
    · exact (Set.disjoint_left.mp (hpw h0 h1 p2Edge0_ne_p2Edge1)
        (by simp : (2 : Fin 5) ∈ p2Edge0) (by simp : (2 : Fin 5) ∈ p2Edge1)).elim
    · refine Or.inr (Or.inl (Set.Subset.antisymm (fun e he ↦ ?_)
        (Set.singleton_subset_iff.mpr h0)))
      rcases hsub he with rfl | rfl <;> [exact rfl; exact (h1 he).elim]
    · refine Or.inr (Or.inr (Set.Subset.antisymm (fun e he ↦ ?_)
        (Set.singleton_subset_iff.mpr h1)))
      rcases hsub he with rfl | rfl <;> [exact (h0 he).elim; exact rfl]
    · refine Or.inl (Set.eq_empty_iff_forall_notMem.mpr fun e he ↦ ?_)
      rcases hsub he with rfl | rfl <;> [exact h0 he; exact h1 he]
  · rintro (rfl | rfl | rfl)
    · exact twoEdgeThreeFinFive.isMatching_empty
    · exact isMatching_singleton_p2Edge0
    · exact isMatching_singleton_p2Edge1

private lemma finMatchingNum_twoEdgeThreeFinFive : finMatchingNum twoEdgeThreeFinFive = 1 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨M, hM, hcard⟩ :=
      exists_isMatching_ncard_eq_finMatchingNum (H := twoEdgeThreeFinFive) (Set.toFinite _)
    have hmem : M ∈ ({∅, {p2Edge0}, {p2Edge1}} : Set (Set (Set (Fin 5)))) := by
      rwa [← setOf_isMatching_twoEdgeThreeFinFive]
    rcases hmem with rfl | rfl | rfl <;> simp at hcard <;> omega
  · simpa using
      ncard_le_finMatchingNum_of_isMatching (Set.toFinite _) isMatching_singleton_p2Edge0

private lemma matchingCount_one_twoEdgeThreeFinFive :
    matchingCount twoEdgeThreeFinFive 1 = 2 := by
  have hset : {M : Set (Set (Fin 5)) |
      twoEdgeThreeFinFive.IsMatching M ∧ M.Finite ∧ M.ncard = 1} = {{p2Edge0}, {p2Edge1}} := by
    ext M
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hM, _, hc⟩ ↦ ?_, ?_⟩
    · have hmem : M ∈ ({∅, {p2Edge0}, {p2Edge1}} : Set (Set (Set (Fin 5)))) := by
        rwa [← setOf_isMatching_twoEdgeThreeFinFive]
      rcases hmem with rfl | rfl | rfl
      · simp at hc
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨isMatching_singleton_p2Edge0, Set.finite_singleton _, Set.ncard_singleton _⟩
      · exact ⟨isMatching_singleton_p2Edge1, Set.finite_singleton _, Set.ncard_singleton _⟩
  have hne : ({p2Edge0} : Set (Set (Fin 5))) ≠ {p2Edge1} :=
    fun h ↦ p2Edge0_ne_p2Edge1 (Set.singleton_eq_singleton_iff.mp h)
  rw [matchingCount_def, hset, Set.ncard_pair hne]

private lemma clarkCooperPoly_twoEdgeThreeFinFive_ring (R : Type*) [CommRing R] :
    clarkCooperPoly twoEdgeThreeFinFive R 3 = Polynomial.X ^ 3 - 2 := by
  rw [clarkCooperPoly_def, finMatchingNum_twoEdgeThreeFinFive, Finset.sum_range_succ,
    Finset.sum_range_one, matchingCount_zero, matchingCount_one_twoEdgeThreeFinFive]
  push_cast
  ring

private lemma unweightedMatchingPoly_twoEdgeThreeFinFive_ring (R : Type*) [CommRing R] :
    unweightedMatchingPoly twoEdgeThreeFinFive R 3 = Polynomial.X ^ 5 - 2 * Polynomial.X ^ 2 := by
  have horder : twoEdgeThreeFinFive.order = 5 := by
    rw [order_def, twoEdgeThreeFinFive_vertexSet, Set.ncard_univ, Nat.card_fin]
  rw [unweightedMatchingPoly_eq_X_pow_mul_clarkCooperPoly (Set.toFinite _)
      isUniform_twoEdgeThreeFinFive R,
    horder, finMatchingNum_twoEdgeThreeFinFive, clarkCooperPoly_twoEdgeThreeFinFive_ring R]
  ring

/-- Explicit Clark–Cooper polynomial `X ^ 3 - 2` of `twoEdgeThreeFinFive` at uniformity `k = 3`. -/
theorem clarkCooperPoly_twoEdgeThreeFinFive :
    clarkCooperPoly twoEdgeThreeFinFive ℂ 3 = Polynomial.X ^ 3 - 2 :=
  clarkCooperPoly_twoEdgeThreeFinFive_ring ℂ

/-- Explicit unweighted matching polynomial `X ^ 5 - 2 * X ^ 2` of `twoEdgeThreeFinFive` at
uniformity `k = 3`. -/
theorem unweightedMatchingPoly_twoEdgeThreeFinFive :
    unweightedMatchingPoly twoEdgeThreeFinFive ℂ 3 = Polynomial.X ^ 5 - 2 * Polynomial.X ^ 2 :=
  unweightedMatchingPoly_twoEdgeThreeFinFive_ring ℂ

private lemma induce_p2Edge0_edgeSet :
    E(twoEdgeThreeFinFive.induce p2Edge0) = {p2Edge0} := by
  ext e
  rw [mem_induce_edgeSet_iff, twoEdgeThreeFinFive_edgeSet, Set.mem_singleton_iff]
  refine ⟨fun ⟨he, hsub⟩ ↦ ?_, fun he ↦ ⟨Or.inl he, he ▸ Set.Subset.rfl⟩⟩
  rcases he with rfl | rfl
  · exact rfl
  · exfalso
    have h3 : (3 : Fin 5) ∈ p2Edge0 := hsub (by simp)
    simp at h3

private lemma isHypertree_induce_p2Edge0 :
    (twoEdgeThreeFinFive.induce p2Edge0).IsHypertree := by
  have hV : V(twoEdgeThreeFinFive.induce p2Edge0) = p2Edge0 := by
    rw [induce_vertexSet, twoEdgeThreeFinFive_vertexSet, Set.univ_inter]
  have he₀ : p2Edge0 ∈ E(twoEdgeThreeFinFive.induce p2Edge0) := by
    rw [induce_p2Edge0_edgeSet]
    exact Set.mem_singleton p2Edge0
  rw [isHypertree_def]
  refine ⟨?_, ?_, isAcyclic_of_isSubhypergraph isHypertree_twoEdgeThreeFinFive.isAcyclic
    (twoEdgeThreeFinFive.isSubhypergraph_induce p2Edge0)⟩
  · rw [isConnected_def, hV]
    exact ⟨⟨0, by simp⟩, fun u hu v hv ↦ VertReachable.of_mem_edgeSet he₀ hu hv⟩
  · rw [hasNonemptyEdges_def]
    intro e he
    rw [induce_p2Edge0_edgeSet, Set.mem_singleton_iff] at he
    subst he
    exact ⟨0, by simp⟩

private lemma isRoot_clarkCooperPoly_induce_p2Edge0_one :
    (clarkCooperPoly (twoEdgeThreeFinFive.induce p2Edge0) ℂ 3).IsRoot 1 := by
  let T' := twoEdgeThreeFinFive.induce p2Edge0
  have hsub : IsSubhypertree T' twoEdgeThreeFinFive :=
    isSubhypertree_iff.mpr ⟨twoEdgeThreeFinFive.isSubhypergraph_induce p2Edge0,
      isHypertree_induce_p2Edge0⟩
  rw [← isRoot_unweightedMatchingPoly_iff_isRoot_clarkCooperPoly
    (hsub.finite_vertexSet (Set.toFinite _))
    (hsub.isUniform isUniform_twoEdgeThreeFinFive) one_ne_zero,
    unweightedMatchingPoly_def, Polynomial.IsRoot.def,
    eval_weightedMatchingPoly (hsub.finite_vertexSet (Set.toFinite _)) 3 _ 1]
  have hmatch : {M : Set (Set (Fin 5)) | T'.IsMatching M} = {∅, {p2Edge0}} := by
    ext M
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun hM ↦ ?_, ?_⟩
    · have hm : M ⊆ {p2Edge0} := induce_p2Edge0_edgeSet ▸ (isMatching_iff.mp hM).1
      exact Set.subset_singleton_iff_eq.mp hm
    · rintro (rfl | rfl)
      · exact T'.isMatching_empty
      · exact isMatching_iff.mpr
          ⟨induce_p2Edge0_edgeSet ▸ Set.Subset.rfl, Set.pairwise_singleton _ _⟩
  have hne : (∅ : Set (Set (Fin 5))) ∉ ({({p2Edge0} : Set (Set (Fin 5)))} : Set _) :=
    Set.mem_singleton_iff.not.mpr (Set.singleton_ne_empty _).symm
  rw [hmatch, finsum_mem_insert _ hne (Set.finite_singleton _), finsum_mem_singleton]
  simp

/-- **Intended-domain non-vacuity and proper-subhypertree spectrum witness (`Fin 5`)**: the `2`-edge
`3`-uniform loose path `twoEdgeThreeFinFive` on `Fin 5` is a `3`-uniform hypertree whose canonical
order-`3` adjacency tensor satisfies:
1. `0` is an eigenvalue (witnessing the vertex-weight spectrum),
2. `1` is a nonzero eigenvalue arising strictly from the proper `1`-edge subhypertree `{0, 1, 2}`
   while `1` is not a root of `unweightedMatchingPoly twoEdgeThreeFinFive ℂ 3` (demonstrating that
   quantification over proper subhypertrees is essential for `3 ≤ k`), and
3. the spectral radius satisfies `(twoEdgeThreeFinFive.spectralRadius 3) ^ 3 = 2`. -/
theorem twoEdgeThreeFinFive_spectrum_witness :
    (twoEdgeThreeFinFive.IsUniform 3 ∧ twoEdgeThreeFinFive.IsHypertree) ∧
      ((twoEdgeThreeFinFive.adjTensor 3).toComplex).IsEigenvalue 0 ∧
      (((twoEdgeThreeFinFive.adjTensor 3).toComplex).IsEigenvalue 1 ∧
        ¬ (unweightedMatchingPoly twoEdgeThreeFinFive ℂ 3).IsRoot 1) ∧
      (twoEdgeThreeFinFive.spectralRadius 3) ^ 3 = 2 := by
  refine ⟨⟨isUniform_twoEdgeThreeFinFive, isHypertree_twoEdgeThreeFinFive⟩, ?_, ⟨?_, ?_⟩, ?_⟩
  · rw [← isEigenvalue_toComplex_weightedAdjTensor_unweightedWeighting_iff
        twoEdgeThreeFinFive_vertexSet 3 0,
      toComplex_weightedAdjTensor, toComplex_unweightedWeighting]
    simpa using (weighted_hypertree_spectrum (by omega) isUniform_twoEdgeThreeFinFive
      isHypertree_twoEdgeThreeFinFive (unweightedWeighting (Fin 5) ℂ)).1 0 (Set.mem_univ 0)
  · rw [isEigenvalue_adjTensor_toComplex_iff_exists_induce_isRoot_clarkCooperPoly
        twoEdgeThreeFinFive_vertexSet (by omega) isUniform_twoEdgeThreeFinFive
        isHypertree_twoEdgeThreeFinFive one_ne_zero]
    exact ⟨p2Edge0, Set.subset_univ _, isHypertree_induce_p2Edge0,
      isRoot_clarkCooperPoly_induce_p2Edge0_one⟩
  · rw [unweightedMatchingPoly_twoEdgeThreeFinFive, Polynomial.IsRoot.def]
    norm_num
  · let ρ : ℝ := twoEdgeThreeFinFive.spectralRadius 3
    have hroot : (unweightedMatchingPoly twoEdgeThreeFinFive ℝ 3).IsRoot ρ :=
      (isGreatest_isRoot_unweightedMatchingPoly_spectralRadius twoEdgeThreeFinFive_vertexSet
        (by omega) isUniform_twoEdgeThreeFinFive isHypertree_twoEdgeThreeFinFive).1
    rw [unweightedMatchingPoly_twoEdgeThreeFinFive_ring ℝ] at hroot
    simp only [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X] at hroot
    have hρ_pos : 0 < ρ := by
      dsimp only [ρ]
      rw [← spectralRadius_weightedAdjTensor_unweightedWeighting twoEdgeThreeFinFive_vertexSet 3]
      simpa using vertex_lt_spectralRadius_weightedAdjTensor_of_edgeSet_nonempty (by omega)
        isUniform_twoEdgeThreeFinFive isHypertree_twoEdgeThreeFinFive.isConnected
        (isNonnegWeighting_unweightedWeighting twoEdgeThreeFinFive) ⟨p2Edge0, Or.inl rfl⟩ 0
        (Set.mem_univ 0)
    have hfac : (ρ ^ 3 - 2) * ρ ^ 2 = 0 := by linear_combination hroot
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right (pow_ne_zero 2 hρ_pos.ne'))

end NonVacuityFinFive

end Papers.arxiv_2203_15339

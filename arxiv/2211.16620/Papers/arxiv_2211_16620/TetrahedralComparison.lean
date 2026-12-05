module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alvise Sommariva, Marco Vianello,
   "TetraFreeQ: tetrahedra-free quadrature on polyhedral elements", arXiv:2211.16620 (v1),
   https://arxiv.org/abs/2211.16620. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.Tetrahedron
public import PaperLib.NumericalAnalysis.Approximation.Wilhelmsen
public import PaperLib.NumericalAnalysis.Quadrature.SimplexPrism
public import PaperLib.Optimization.Conic.NonnegativeLeastSquares
public import Papers.arxiv_2211_16620.ChebyshevMoments
public import Papers.arxiv_2211_16620.FaceQuadrature
public import Papers.arxiv_2211_16620.TetraFreeQ

import PaperLib.NumericalAnalysis.FiniteElement.SimplicialTrace
import PaperLib.Optimization.Conic.SparseNNLS
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.Geometry.Euclidean.Volume.MeasureSimplex

/-!
# Wilhelmsen Convergence, Iterative Cycle `(ii1)–(ii4)`, and Tetrahedral Comparison

Formalizes Section 2.2 (`lines 318–372`) and Remark 2.2 (`lines 373–454`) of
`polyhedra_APNUM.tex` (`arXiv:2211.16620v1`) under standard Lean
axioms:

1. **Wilhelmsen threshold monotonicity, distinct-node Tchakaloff rules, and iterative `(ii1)–(ii4)`
   termination**: `wilhelmsen_tchakaloff_set`, `wilhelmsen_tchakaloff_set_of_krein`,
   `eventually_tchakaloffSet_of_dense`, `eventually_nnls_quadrature_of_dense`,
   `exists_strictInterior_tetrafreeQ_quadrature`, `geomSampleSize` (`strictMono_geomSampleSize`),
   `tetrafreeQ_iter_termination_of_dense`, and filtered bounding-box termination
   (`filteredBoxSample`, `tetrafreeQ_box_iter_termination`,
   `tetrafreeQ_boundingBox_iter_termination`).
2. **Exact-degree Stroud tetrahedral rule and barycentric formulation**: `stroudDegreeCount`
   (`⌈(n + 1)/2⌉ = (n + 2)/2`), `nat_ceil_succ_div_two_eq`, `tetrahedron_stroud_exact_deg`, and
   barycentric coordinates `tetStroudBarycentric`.
3. **Composite tetrahedral rule `Q_T`, Carathéodory–Tchakaloff compression `Q_{TC}`, and comparison
   with `Q_{TF}`**: `compositeTetNodes`, `compositeTetWeights`, `compositeTet_exact_deg`,
   `exists_compressedTet_quadrature`, `exists_compressedTet_quadrature_of_iUnion`,
   `tetrafreeQ_vs_compositeTet_and_compressedTet`, and `tetrafreeQ_vs_tetMesh`.

## Main declarations

* `wilhelmsen_tchakaloff_set`, `wilhelmsen_tchakaloff_set_of_krein`,
  `wilhelmsen_tchakaloff_set_of_pos_krein`, `eventually_tchakaloffSet_of_dense`,
  `eventually_nnls_quadrature_of_dense`, `exists_strictInterior_tetrafreeQ_quadrature`,
  `geomSampleSize`, `strictMono_geomSampleSize`, `tetrafreeQ_iter_termination_of_dense`,
  `boundingBox`, `filteredBoxIndices`, `filteredBoxCard`, `filteredBoxSample`,
  `tetrafreeQ_box_iter_termination`, `tetrafreeQ_boundingBox_iter_termination`.
* `stroudDegreeCount`, `nat_ceil_succ_div_two_eq`, `tetrahedron_stroud_exact_deg`,
  `tetStroudBarycentric`, `affineCombination_tetStroudBarycentric`,
  `sum_smul_tetStroudBarycentric`.
* `compositeTetIndexEquiv`, `compositeTetNodes`, `compositeTetWeights`,
  `compositeTetNodesFin`, `compositeTetWeightsFin`, `compositeTet_exact_deg`,
  `exists_compressedTet_quadrature`, `exists_compressedTet_quadrature_of_iUnion`,
  `tetrafreeQ_vs_compositeTet_and_compressedTet`, `tetrafreeQ_vs_tetMesh`.
* Concrete witnesses: `stroudDegreeCount_witness`, `tetStroudBarycentric_one_eq`, and
  `tetrafreeQ_boundingBox_iter_termination_unitCube_witness` (multi-tetrahedron `T = 2` witnesses
  live in `Papers/arxiv-2211.16620/MeshAndUnionWitnesses.lean`).

## Source correspondence

`polyhedra_APNUM.tex` (`arXiv:2211.16620v1`):
* Section 2.2 Wilhelmsen theorem, monotonicity, and iterative `(ii1)–(ii4)` (`lines 318–372`):
  `wilhelmsen_tchakaloff_set`, `wilhelmsen_tchakaloff_set_of_krein`,
  `wilhelmsen_tchakaloff_set_of_pos_krein`, `eventually_tchakaloffSet_of_dense`,
  `eventually_nnls_quadrature_of_dense`, `exists_strictInterior_tetrafreeQ_quadrature`,
  `geomSampleSize`, `tetrafreeQ_iter_termination_of_dense`, `filteredBoxSample`,
  `tetrafreeQ_box_iter_termination`, `tetrafreeQ_boundingBox_iter_termination`.
* Remark 2.2 Stroud rule and barycentric coordinates (`lines 401–413`):
  `stroudDegreeCount`, `nat_ceil_succ_div_two_eq`, `tetrahedron_stroud_exact_deg`,
  `tetStroudBarycentric`.
* Remark 2.2 composite tetrahedral rule `Q_T`, compressed rule `Q_{TC}`, and comparison with
  `Q_{TF}` (`lines 378–381, 436–454`): `compositeTet_exact_deg`,
  `exists_compressedTet_quadrature`, `tetrafreeQ_vs_compositeTet_and_compressedTet`.

## Formalization notes

None in the results formalized here; see `Papers/arxiv-2211.16620/README.md`
(`## Formalization Notes`) and `Papers/arxiv-2211.16620/Errata.lean` for Section 2.1 Eq. `(mc3)`,
lines 261–270 (preceding Eq. `(mc5)`), and Remark 2.1.
-/

@[expose] public section

namespace Papers.arxiv_2211_16620

open EuclideanGeometry Filter MeasureTheory MvPolynomial Set Topology
open scoped EuclideanGeometry Matrix RealInnerProductSpace

noncomputable section

/-! ### 1. Wilhelmsen Threshold Monotonicity and Iterative `(ii1)–(ii4)` Cycle -/

section WilhelmsenIteration

/-- Monotonicity of Wilhelmsen's theorem: once a prefix of a dense sequence `P : ℕ → X` is a
Tchakaloff set for `(V, L)`, every longer prefix is also a Tchakaloff set. -/
theorem eventually_tchakaloffSet_of_dense {X : Type*} [TopologicalSpace X]
    (V : Submodule ℝ C(X, ℝ)) [FiniteDimensional ℝ V] (L : V →ₗ[ℝ] ℝ)
    (hL_pos : ∀ f : V, (∀ x : X, 0 ≤ f.1 x) → f ≠ 0 → 0 < L f)
    {P : ℕ → X} (hP : DenseRange P) :
    ∀ᶠ K in Filter.atTop, Quadrature.IsTchakaloffSet V L (P '' Set.Iio K) := by
  obtain ⟨K₀, hK₀⟩ := Quadrature.exists_tchakaloffSet_of_dense V L hL_pos hP
  exact Filter.eventually_atTop.mpr
    ⟨K₀, fun _ hK ↦ hK₀.mono (Set.image_mono (Set.Iio_subset_Iio hK))⟩

private lemma deduplicate_pos_quadrature {α : Type*} {ν₀ : ℕ} (Q₀ : Fin ν₀ → α)
    (w₀ : Fin ν₀ → ℝ) (hw₀ : ∀ j, 0 < w₀ j) :
    ∃ (ν : ℕ) (Q : Fin ν → α) (w : Fin ν → ℝ),
      ν ≤ ν₀ ∧ (ν₀ ≠ 0 → 1 ≤ ν) ∧ Function.Injective Q ∧
      (∀ j, Q j ∈ Set.range Q₀) ∧ (∀ j, 0 < w j) ∧
      ∀ g : α → ℝ, ∑ j : Fin ν, w j * g (Q j) = ∑ i : Fin ν₀, w₀ i * g (Q₀ i) := by
  classical
  let img : Finset α := Finset.univ.image Q₀
  let ν : ℕ := img.card
  let e : Fin ν ≃ img := img.equivFin.symm
  let Q : Fin ν → α := fun j ↦ (e j).1
  let w : Fin ν → ℝ := fun j ↦ ∑ i ∈ Finset.univ.filter (fun i ↦ Q₀ i = Q j), w₀ i
  have hle : ν ≤ ν₀ := Finset.card_image_le.trans_eq (Fintype.card_fin ν₀)
  have h1 : ν₀ ≠ 0 → 1 ≤ ν := fun hne ↦ by
    have : Nonempty (Fin ν₀) := ⟨⟨0, Nat.pos_of_ne_zero hne⟩⟩
    exact (Finset.univ_nonempty.image Q₀).card_pos
  have hinj : Function.Injective Q := Subtype.val_injective.comp e.injective
  have hmem : ∀ j, Q j ∈ Set.range Q₀ := fun j ↦ by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (e j).2
    exact ⟨i, hi⟩
  have hw_pos : ∀ j, 0 < w j := fun j ↦ by
    obtain ⟨i, hi⟩ := hmem j
    exact Finset.sum_pos (fun k _ ↦ hw₀ k) ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  refine ⟨ν, Q, w, hle, h1, hinj, hmem, hw_pos, fun g ↦ ?_⟩
  have hsum_img : ∑ j : Fin ν, w j * g (Q j) =
      ∑ a ∈ img, (∑ i ∈ Finset.univ.filter (fun i ↦ Q₀ i = a), w₀ i * g (Q₀ i)) := by
    have h1_eq : ∑ j : Fin ν, w j * g (Q j) =
        ∑ x : img, (∑ i ∈ Finset.univ.filter (fun i ↦ Q₀ i = x.1), w₀ i) * g x.1 :=
      Fintype.sum_equiv e _ _ fun _ ↦ rfl
    rw [h1_eq, ← Finset.sum_coe_sort img]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
  rw [hsum_img]
  exact Finset.sum_fiberwise_of_maps_to (fun i _ ↦ Finset.mem_image_of_mem Q₀ (Finset.mem_univ i)) _

/-- **Wilhelmsen's Theorem (1976) on Distinct-Node Tchakaloff Sets**: for a finite-dimensional span
`Ψ = span {φ_k}` of `N` linearly independent continuous functions on `Ω ⊆ ℝ^d`, a positive linear
functional `L : Ψ →ₗ[ℝ] ℝ`, and a dense sequence `P : ℕ → Ω`, for all sufficiently large `M` the
initial segment `P '' Set.Iio M` contains `ν ≤ N` pairwise distinct nodes `Q` with strictly positive
weights `w` matching `L` on `Ψ`. -/
theorem wilhelmsen_tchakaloff_set {d N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (φ : Fin N → C(Ω, ℝ)) (hli : LinearIndependent ℝ φ)
    (L : Submodule.span ℝ (Set.range φ) →ₗ[ℝ] ℝ)
    (hL_pos : ∀ f : Submodule.span ℝ (Set.range φ), (∀ x : Ω, 0 ≤ f.1 x) → f ≠ 0 → 0 < L f)
    {P : ℕ → Ω} (hP : DenseRange P) :
    ∃ M₀ : ℕ, ∀ M ≥ M₀,
      ∃ (ν : ℕ) (Q : Fin ν → Ω) (w : Fin ν → ℝ),
        ν ≤ N ∧ Function.Injective Q ∧
        (∀ j, Q j ∈ P '' Set.Iio M) ∧ (∀ j, 0 < w j) ∧
        ∀ f : Submodule.span ℝ (Set.range φ), L f = ∑ j : Fin ν, w j * f.1 (Q j) := by
  let Ψ := Submodule.span ℝ (Set.range φ)
  have hfin : FiniteDimensional ℝ Ψ := FiniteDimensional.span_of_finite ℝ (Set.finite_range φ)
  have hdim : Module.finrank ℝ Ψ = N := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp (eventually_tchakaloffSet_of_dense Ψ L hL_pos hP)
  refine ⟨M₀, fun M hM ↦ ?_⟩
  rcases hM₀ M hM with ⟨ν₀, Q₀, w₀, hle₀, hQ₀, hw₀, hrep₀⟩
  obtain ⟨ν, Q, w, hle, _, hinj, hQ_sub, hw, hsum⟩ := deduplicate_pos_quadrature Q₀ w₀ hw₀
  refine ⟨ν, Q, w, hle.trans (hle₀.trans_eq hdim), hinj, fun j ↦ ?_, hw,
    fun f ↦ (hrep₀ f).trans (hsum f.1).symm⟩
  obtain ⟨i, hi⟩ := hQ_sub j
  exact hi ▸ hQ₀ i

/-- **Wilhelmsen's Theorem under Nonvanishing Krein Condition on Connected Compact Domains**:
when `Ω ⊆ ℝ^d` is nonempty and preconnected (or `Ψ` contains a strictly positive function), any
nonvanishing `g ∈ Ψ` has constant strict sign on `Ω`, forcing `L ≠ 0` and `1 ≤ ν ≤ N` pairwise
distinct nodes. -/
theorem wilhelmsen_tchakaloff_set_of_krein {d N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_ne : Ω.Nonempty) (hΩ_conn : IsPreconnected Ω)
    (φ : Fin N → C(Ω, ℝ)) (hli : LinearIndependent ℝ φ)
    (hkrein : ∃ g ∈ Submodule.span ℝ (Set.range φ), ∀ x : Ω, g x ≠ 0)
    (L : Submodule.span ℝ (Set.range φ) →ₗ[ℝ] ℝ)
    (hL_pos : ∀ f : Submodule.span ℝ (Set.range φ), (∀ x : Ω, 0 ≤ f.1 x) → f ≠ 0 → 0 < L f)
    {P : ℕ → Ω} (hP : DenseRange P) :
    ∃ M₀ : ℕ, ∀ M ≥ M₀,
      ∃ (ν : ℕ) (Q : Fin ν → Ω) (w : Fin ν → ℝ),
        1 ≤ ν ∧ ν ≤ N ∧ Function.Injective Q ∧
        (∀ j, Q j ∈ P '' Set.Iio M) ∧ (∀ j, 0 < w j) ∧
        ∀ f : Submodule.span ℝ (Set.range φ), L f = ∑ j : Fin ν, w j * f.1 (Q j) := by
  obtain ⟨M₀, hM₀⟩ := wilhelmsen_tchakaloff_set φ hli L hL_pos hP
  obtain ⟨x₀, hx₀⟩ := hΩ_ne
  obtain ⟨g, hg_mem, hg_nz⟩ := hkrein
  have hpre : PreconnectedSpace Ω := Subtype.preconnectedSpace hΩ_conn
  have hg_sign : (∀ x : Ω, 0 < g x) ∨ (∀ x : Ω, g x < 0) := by
    rcases lt_or_gt_of_ne (hg_nz ⟨x₀, hx₀⟩) with hneg | hpos
    · refine Or.inr fun x ↦ ?_
      by_contra hge
      have h0 : (0 : ℝ) ∈ g '' Set.univ :=
        (isPreconnected_univ.image g g.continuous.continuousOn).Icc_subset
          ⟨⟨x₀, hx₀⟩, Set.mem_univ _, rfl⟩ ⟨x, Set.mem_univ _, rfl⟩
          ⟨hneg.le, not_lt.mp hge⟩
      rcases h0 with ⟨y, _, hy0⟩
      exact hg_nz y hy0
    · refine Or.inl fun x ↦ ?_
      by_contra hle
      have h0 : (0 : ℝ) ∈ g '' Set.univ :=
        (isPreconnected_univ.image g g.continuous.continuousOn).Icc_subset
          ⟨x, Set.mem_univ _, rfl⟩ ⟨⟨x₀, hx₀⟩, Set.mem_univ _, rfl⟩
          ⟨not_lt.mp hle, hpos.le⟩
      rcases h0 with ⟨y, _, hy0⟩
      exact hg_nz y hy0
  have hL_ne : ∃ f : Submodule.span ℝ (Set.range φ), L f ≠ 0 := by
    rcases hg_sign with hpos | hneg
    · refine ⟨⟨g, hg_mem⟩, (hL_pos ⟨g, hg_mem⟩ (fun x ↦ (hpos x).le) ?_).ne'⟩
      intro h0
      exact (hpos ⟨x₀, hx₀⟩).ne' (congrArg (fun h : C(Ω, ℝ) ↦ h ⟨x₀, hx₀⟩)
        (congrArg Subtype.val h0))
    · refine ⟨⟨-g, Submodule.neg_mem _ hg_mem⟩,
        (hL_pos ⟨-g, Submodule.neg_mem _ hg_mem⟩ (fun x ↦ neg_nonneg.mpr (hneg x).le) ?_).ne'⟩
      intro h0
      have hval := congrArg (fun h : C(Ω, ℝ) ↦ h ⟨x₀, hx₀⟩) (congrArg Subtype.val h0)
      change -g ⟨x₀, hx₀⟩ = 0 at hval
      linarith [hneg ⟨x₀, hx₀⟩]
  refine ⟨M₀, fun M hM ↦ ?_⟩
  obtain ⟨ν, Q, w, hle, hinj, hQ, hw, hrep⟩ := hM₀ M hM
  refine ⟨ν, Q, w, ?_, hle, hinj, hQ, hw, hrep⟩
  by_contra h0
  have hν0 : ν = 0 := by omega
  subst hν0
  obtain ⟨f, hf⟩ := hL_ne
  exact hf (by simpa using hrep f)

/-- **Wilhelmsen's Theorem under Classical Positive Krein Condition**: when `Ω ⊆ ℝ^d` is nonempty
(connected or disconnected) and `Ψ = span {φ_k}` contains a strictly positive function
`g > 0` on `Ω`, `L g > 0` forces `L ≠ 0`, yielding `1 ≤ ν ≤ N` pairwise distinct nodes. -/
theorem wilhelmsen_tchakaloff_set_of_pos_krein {d N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_ne : Ω.Nonempty)
    (φ : Fin N → C(Ω, ℝ)) (hli : LinearIndependent ℝ φ)
    (hkrein : ∃ g ∈ Submodule.span ℝ (Set.range φ), ∀ x : Ω, 0 < g x)
    (L : Submodule.span ℝ (Set.range φ) →ₗ[ℝ] ℝ)
    (hL_pos : ∀ f : Submodule.span ℝ (Set.range φ), (∀ x : Ω, 0 ≤ f.1 x) → f ≠ 0 → 0 < L f)
    {P : ℕ → Ω} (hP : DenseRange P) :
    ∃ M₀ : ℕ, ∀ M ≥ M₀,
      ∃ (ν : ℕ) (Q : Fin ν → Ω) (w : Fin ν → ℝ),
        1 ≤ ν ∧ ν ≤ N ∧ Function.Injective Q ∧
        (∀ j, Q j ∈ P '' Set.Iio M) ∧ (∀ j, 0 < w j) ∧
        ∀ f : Submodule.span ℝ (Set.range φ), L f = ∑ j : Fin ν, w j * f.1 (Q j) := by
  obtain ⟨M₀, hM₀⟩ := wilhelmsen_tchakaloff_set φ hli L hL_pos hP
  obtain ⟨x₀, hx₀⟩ := hΩ_ne
  obtain ⟨g, hg_mem, hg_pos⟩ := hkrein
  have hg_ne : (⟨g, hg_mem⟩ : Submodule.span ℝ (Set.range φ)) ≠ 0 := fun h0 ↦
    (hg_pos ⟨x₀, hx₀⟩).ne'
      (congrArg (fun h : C(Ω, ℝ) ↦ h ⟨x₀, hx₀⟩) (congrArg Subtype.val h0))
  have hLg : L ⟨g, hg_mem⟩ ≠ 0 := (hL_pos ⟨g, hg_mem⟩ (fun x ↦ (hg_pos x).le) hg_ne).ne'
  refine ⟨M₀, fun M hM ↦ ?_⟩
  obtain ⟨ν, Q, w, hle, hinj, hQ, hw, hrep⟩ := hM₀ M hM
  refine ⟨ν, Q, w, ?_, hle, hinj, hQ, hw, hrep⟩
  by_contra h0
  have hν0 : ν = 0 := by omega
  subst hν0
  exact hLg (by simpa using hrep ⟨g, hg_mem⟩)

private lemma exists_nnls_quadrature_of_tchakaloff_le {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ_comp : IsCompact Ω) (hΩ_int : (interior Ω).Nonempty)
    (a b : Fin 3 → ℝ) (hab : ∀ i, a i ≠ b i) (n : ℕ) {L : ℕ} (X : Fin L → Ω)
    (hTch : Quadrature.IsTchakaloffSet (polyDomainSubmodule Ω n)
      (polyDomainIntegral Ω hΩ_comp n) (Set.range X)) :
    ∃ (u : EuclideanSpace ℝ (Fin L)) (ν : ℕ) (Q : Fin ν → Ω) (w : Fin ν → ℝ),
      NNLS.IsPrimalOptimal (chebyshevVandermonde a b n X)ᵀ (chebyshevMoments Ω a b n) u ∧
      NNLS.IsKKT (chebyshevVandermonde a b n X)ᵀ (chebyshevMoments Ω a b n) u 0 ∧
      WithLp.toLp 2 ((chebyshevVandermonde a b n X)ᵀ *ᵥ u.ofLp) = chebyshevMoments Ω a b n ∧
      1 ≤ ν ∧ ν ≤ (n + 1) * (n + 2) * (n + 3) / 6 ∧ ν ≤ L ∧
      (∀ j, Q j ∈ Set.range X) ∧ (∀ j, 0 < w j) ∧ quadConditioning w = 1 ∧
      ∀ p ∈ TauCeti.polynomialsDegLE (Fin 3) n,
        ∫ x in Ω, p x = ∑ j : Fin ν, w j * p (Q j).1 := by
  classical
  obtain ⟨u, hu_opt, hu_kkt, hu_nn, hu_eq, hu_card⟩ :=
    exists_nnls_kkt_of_tchakaloffPrefix hΩ_comp a b n X hTch
  let S : Finset (Fin L) := Finset.univ.filter fun l ↦ u l ≠ 0
  let ν : ℕ := S.card
  let e : Fin ν ≃ S := S.equivFin.symm
  let Q : Fin ν → Ω := fun j ↦ X (e j).1
  let w : Fin ν → ℝ := fun j ↦ u (e j).1
  have hw_pos : ∀ j : Fin ν, 0 < w j := fun j ↦
    lt_of_le_of_ne (hu_nn (e j).1) (Ne.symm (Finset.mem_filter.mp (e j).2).2)
  have hmom : ∀ α : MultiIndex3 n,
      ∑ j : Fin ν, w j * MvPolynomial.eval (Q j).1.ofLp (prodChebyshevPoly a b α.1) =
        chebyshevMoments Ω a b n α := fun α ↦ by
    have hα := congrArg (fun v : EuclideanSpace ℝ (MultiIndex3 n) ↦ v α) hu_eq
    have hsum_S : ∑ l : Fin L, MvPolynomial.eval (X l).1.ofLp (prodChebyshevPoly a b α.1) *
        u.ofLp l =
        ∑ l ∈ S, MvPolynomial.eval (X l).1.ofLp (prodChebyshevPoly a b α.1) * u.ofLp l := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun l : Fin L ↦ u l ≠ 0)]
      have hzero : ∑ l ∈ Finset.univ.filter (fun l : Fin L ↦ ¬ u l ≠ 0),
          MvPolynomial.eval (X l).1.ofLp (prodChebyshevPoly a b α.1) * u.ofLp l = 0 :=
        Finset.sum_eq_zero fun l hl ↦ by simp [not_not.mp (Finset.mem_filter.mp hl).2]
      rw [hzero, add_zero]
    have hequiv : ∑ j : Fin ν, w j * MvPolynomial.eval (Q j).1.ofLp (prodChebyshevPoly a b α.1) =
        ∑ l ∈ S, MvPolynomial.eval (X l).1.ofLp (prodChebyshevPoly a b α.1) * u.ofLp l := by
      have hswap : ∑ j : Fin ν, w j * MvPolynomial.eval (Q j).1.ofLp (prodChebyshevPoly a b α.1) =
          ∑ j : Fin ν, MvPolynomial.eval (X (e j).1).1.ofLp (prodChebyshevPoly a b α.1) *
            u.ofLp (e j).1 :=
        Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      rw [hswap, Fintype.sum_equiv e _ (fun s : S ↦
          MvPolynomial.eval (X s.1).1.ofLp (prodChebyshevPoly a b α.1) * u.ofLp s.1)
          (fun _ ↦ rfl)]
      exact Finset.sum_coe_sort S fun l ↦
        MvPolynomial.eval (X l).1.ofLp (prodChebyshevPoly a b α.1) * u.ofLp l
    exact hequiv.trans (hsum_S.symm.trans hα)
  have hex := exact_of_eq_chebyshevMoments hΩ_comp hab n Q w hmom
  have h1_le : 1 ≤ ν := by
    by_contra h0
    have hν0 : ν = 0 := by omega
    have : IsEmpty (Fin ν) := by rw [hν0]; infer_instance
    have hvol_pos : 0 < volume.real Ω := ENNReal.toReal_pos
      ((isOpen_interior.measure_pos volume hΩ_int).trans_le (measure_mono interior_subset)).ne'
      hΩ_comp.measure_lt_top.ne
    have hconst := hex (fun _ ↦ (1 : ℝ)) (TauCeti.const_mem_polynomialsDegLE (Fin 3) n 1)
    rw [setIntegral_one_eq_measureReal, Fintype.sum_empty] at hconst
    linarith
  have hle_L : ν ≤ L := (Finset.card_le_univ S).trans_eq (Fintype.card_fin L)
  exact ⟨u, ν, Q, w, hu_opt, hu_kkt, hu_eq, h1_le, hu_card, hle_L,
    fun j ↦ Set.mem_range_self (e j).1, hw_pos, quadConditioning_eq_one_of_pos h1_le hw_pos, hex⟩

/-- For any compact regular-closed domain `Ω ⊆ ℝ³` with nonempty interior and dense sequence
`P : ℕ → Ω`, there is a threshold `K₀` such that EVERY prefix `P '' Set.Iio K` (`K ≥ K₀`) is a
Tchakaloff set and supports a zero-residual NNLS KKT solution and exact positive PI rule. -/
theorem eventually_nnls_quadrature_of_dense {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ_comp : IsCompact Ω) (hΩ_int : (interior Ω).Nonempty)
    (hΩ_reg : closure (interior Ω) = Ω) (a b : Fin 3 → ℝ) (hab : ∀ i, a i ≠ b i) (n : ℕ)
    {P : ℕ → Ω} (hP : DenseRange P) :
    ∃ K₀ : ℕ, ∀ K ≥ K₀,
      let X : Fin K → Ω := fun l ↦ P l.1
      Quadrature.IsTchakaloffSet (polyDomainSubmodule Ω n) (polyDomainIntegral Ω hΩ_comp n)
        (P '' Set.Iio K) ∧
      ∃ (u : EuclideanSpace ℝ (Fin K)) (ν : ℕ) (Q : Fin ν → Ω) (w : Fin ν → ℝ),
        NNLS.IsPrimalOptimal (chebyshevVandermonde a b n X)ᵀ (chebyshevMoments Ω a b n) u ∧
        NNLS.IsKKT (chebyshevVandermonde a b n X)ᵀ (chebyshevMoments Ω a b n) u 0 ∧
        WithLp.toLp 2 ((chebyshevVandermonde a b n X)ᵀ *ᵥ u.ofLp) = chebyshevMoments Ω a b n ∧
        1 ≤ ν ∧ ν ≤ (n + 1) * (n + 2) * (n + 3) / 6 ∧
        (∀ j, Q j ∈ Set.range X) ∧ (∀ j, 0 < w j) ∧ quadConditioning w = 1 ∧
        ∀ p ∈ TauCeti.polynomialsDegLE (Fin 3) n,
          ∫ x in Ω, p x = ∑ j : Fin ν, w j * p (Q j).1 := by
  obtain ⟨x₀, hx₀⟩ := id hΩ_int
  have hcomp_sp : CompactSpace Ω := isCompact_iff_compactSpace.mp hΩ_comp
  have hne_sp : Nonempty Ω := ⟨⟨x₀, interior_subset hx₀⟩⟩
  have hfin_m : IsFiniteMeasure (domainMeasure Ω) := isFiniteMeasure_domainMeasure hΩ_comp
  have hop_m : (domainMeasure Ω).IsOpenPosMeasure := isOpenPosMeasure_domainMeasure hΩ_reg
  obtain ⟨K₀, ν₀, Q₀, w₀, _, hle_dim, hQ₀, hw₀, hex₀⟩ := Quadrature.exists_tchakaloffSet_integral
    (μ := domainMeasure Ω) (polyDomainSubmodule Ω n) (one_mem_polyDomainSubmodule Ω n) hP
  have hTch₀ : Quadrature.IsTchakaloffSet (polyDomainSubmodule Ω n)
      (polyDomainIntegral Ω hΩ_comp n) (P '' Set.Iio K₀) :=
    ⟨ν₀, Q₀, w₀, hle_dim, hQ₀, hw₀, fun f ↦ (hex₀ f.1 f.2).symm⟩
  refine ⟨K₀, fun K hK ↦ ?_⟩
  intro X
  have hTchK : Quadrature.IsTchakaloffSet (polyDomainSubmodule Ω n)
      (polyDomainIntegral Ω hΩ_comp n) (P '' Set.Iio K) :=
    hTch₀.mono (Set.image_mono (Set.Iio_subset_Iio hK))
  have hsubX : P '' Set.Iio K ⊆ Set.range X := by
    rintro _ ⟨l, hl, rfl⟩; exact ⟨⟨l, hl⟩, rfl⟩
  obtain ⟨u, ν, Q, w, hu_opt, hu_kkt, hu_eq, h1_le, hle_dim, _, hQ_mem, hw_pos, hcond, hex⟩ :=
    exists_nnls_quadrature_of_tchakaloff_le hΩ_comp hΩ_int a b hab n X (hTchK.mono hsubX)
  exact ⟨hTchK, u, ν, Q, w, hu_opt, hu_kkt, hu_eq, h1_le, hle_dim, hQ_mem, hw_pos, hcond, hex⟩

/-- **Strict-interior Positive Interior (PI) quadrature existence**: on any compact regular-closed
domain `Ω ⊆ ℝ³` (`closure (interior Ω) = Ω`) with nonempty interior, sampling a dense sequence in
`interior Ω` produces `1 ≤ ν ≤ (n + 1)(n + 2)(n + 3)/6` pairwise distinct nodes strictly inside
`interior Ω`, with strictly positive weights, conditioning `1`, and exactness up to degree `n`. -/
theorem exists_strictInterior_tetrafreeQ_quadrature {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ_comp : IsCompact Ω) (hΩ_int : (interior Ω).Nonempty)
    (hΩ_reg : closure (interior Ω) = Ω) (n : ℕ) :
    ∃ (ν : ℕ) (Q : Fin ν → EuclideanSpace ℝ (Fin 3)) (w : Fin ν → ℝ),
      1 ≤ ν ∧ ν ≤ (n + 1) * (n + 2) * (n + 3) / 6 ∧
      Function.Injective Q ∧ (∀ j, Q j ∈ interior Ω) ∧ (∀ j, 0 < w j) ∧
      quadConditioning w = 1 ∧
      ∀ p ∈ TauCeti.polynomialsDegLE (Fin 3) n,
        ∫ x in Ω, p x = ∑ j : Fin ν, w j * p (Q j) := by
  obtain ⟨x₀, hx₀⟩ := id hΩ_int
  have : Nonempty (interior Ω) := ⟨⟨x₀, hx₀⟩⟩
  obtain ⟨P₀, hP₀⟩ := TopologicalSpace.exists_dense_seq (interior Ω)
  let P : ℕ → Ω := fun k ↦ ⟨(P₀ k).1, interior_subset (P₀ k).2⟩
  have hP : DenseRange P := by
    rw [denseRange_iff_closure_range]
    ext x
    refine ⟨fun _ ↦ Set.mem_univ x, fun _ ↦ ?_⟩
    rw [Metric.mem_closure_iff]
    intro δ hδ
    have hxcl : x.1 ∈ closure (interior Ω) := hΩ_reg.symm ▸ x.2
    obtain ⟨y, hy_int, hxy⟩ := Metric.mem_closure_iff.mp hxcl (δ / 2) (half_pos hδ)
    have hy_cl : (⟨y, hy_int⟩ : interior Ω) ∈ closure (Set.range P₀) := by
      rw [hP₀.closure_eq]; exact Set.mem_univ _
    obtain ⟨z, ⟨k, rfl⟩, hyz⟩ := Metric.mem_closure_iff.mp hy_cl (δ / 2) (half_pos hδ)
    refine ⟨P k, Set.mem_range_self k, ?_⟩
    change dist x.1 (P₀ k).1 < δ
    have hyz' : dist y (P₀ k).1 < δ / 2 := hyz
    exact (dist_triangle x.1 y (P₀ k).1).trans_lt (by linarith)
  obtain ⟨K, ν₀, Q₀, w₀, h1_le₀, hle₀, hQ₀, hw₀, _, hex₀⟩ :=
    exists_tetrafreeQ_quadrature_of_dense hΩ_comp hΩ_int hΩ_reg n hP
  obtain ⟨ν, Q, w, hle, h1, hinj, hQ_sub, hw, hsum⟩ :=
    deduplicate_pos_quadrature (fun j ↦ (Q₀ j).1) w₀ hw₀
  have h1_le : 1 ≤ ν := h1 (by omega)
  refine ⟨ν, Q, w, h1_le, hle.trans hle₀, hinj, fun j ↦ ?_, hw,
    quadConditioning_eq_one_of_pos h1_le hw, fun p hp ↦ (hex₀ p hp).trans (hsum p).symm⟩
  obtain ⟨i, hi⟩ := hQ_sub j
  obtain ⟨k, _, hk⟩ := hQ₀ i
  dsimp only at hi
  rw [← hi, ← congrArg Subtype.val hk]
  exact (P₀ k).2

/-- Geometric sample-size schedule `K_{r+1} = ⌈θ K_r⌉` for the iterative loop `(ii1)–(ii4)`
with growth factor `θ > 1` and initial sample size `K₀`. -/
def geomSampleSize (θ : ℝ) (K₀ : ℕ) : ℕ → ℕ :=
  Nat.rec K₀ fun _ k ↦ Nat.ceil (θ * (k : ℝ))

theorem geomSampleSize_def (θ : ℝ) (K₀ r : ℕ) :
    geomSampleSize θ K₀ r = Nat.rec K₀ (fun _ k ↦ Nat.ceil (θ * (k : ℝ))) r := rfl

@[simp, grind =]
theorem geomSampleSize_zero (θ : ℝ) (K₀ : ℕ) : geomSampleSize θ K₀ 0 = K₀ := rfl

@[simp, grind =]
theorem geomSampleSize_succ (θ : ℝ) (K₀ r : ℕ) :
    geomSampleSize θ K₀ (r + 1) = Nat.ceil (θ * (geomSampleSize θ K₀ r : ℝ)) := rfl

theorem one_le_geomSampleSize {θ : ℝ} (hθ : 1 < θ) {K₀ : ℕ} (hK₀ : 1 ≤ K₀) (r : ℕ) :
    1 ≤ geomSampleSize θ K₀ r := by
  induction r with
  | zero => exact hK₀
  | succ r ih =>
    rw [geomSampleSize_succ]
    have hpos : (0 : ℝ) < (geomSampleSize θ K₀ r : ℝ) := by exact_mod_cast ih
    have hlt : (geomSampleSize θ K₀ r : ℝ) < θ * (geomSampleSize θ K₀ r : ℝ) :=
      lt_mul_of_one_lt_left hpos hθ
    exact ih.trans (Nat.lt_ceil.mpr hlt).le

theorem geomSampleSize_lt_succ {θ : ℝ} (hθ : 1 < θ) {K₀ : ℕ} (hK₀ : 1 ≤ K₀) (r : ℕ) :
    geomSampleSize θ K₀ r < geomSampleSize θ K₀ (r + 1) := by
  rw [geomSampleSize_succ, Nat.lt_ceil]
  have hpos : (0 : ℝ) < (geomSampleSize θ K₀ r : ℝ) := by
    exact_mod_cast one_le_geomSampleSize hθ hK₀ r
  exact lt_mul_of_one_lt_left hpos hθ

/-- Whenever `θ > 1` and `1 ≤ K₀`, `geomSampleSize θ K₀` is strictly increasing. -/
theorem strictMono_geomSampleSize {θ : ℝ} (hθ : 1 < θ) {K₀ : ℕ} (hK₀ : 1 ≤ K₀) :
    StrictMono (geomSampleSize θ K₀) :=
  strictMono_nat_of_lt_succ (geomSampleSize_lt_succ hθ hK₀)

theorem exists_le_geomSampleSize {θ : ℝ} (hθ : 1 < θ) {K₀ : ℕ} (hK₀ : 1 ≤ K₀) (M : ℕ) :
    ∃ r : ℕ, M ≤ geomSampleSize θ K₀ r :=
  ⟨M, (strictMono_geomSampleSize hθ hK₀).id_le M⟩

/-- Finite termination of the `(ii1)–(ii4)` geometric sample-size loop for any dense sequence
`P : ℕ → Ω` and any residual tolerance `ε > 0`. -/
theorem tetrafreeQ_iter_termination_of_dense {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ_comp : IsCompact Ω) (hΩ_int : (interior Ω).Nonempty)
    (hΩ_reg : closure (interior Ω) = Ω) (a b : Fin 3 → ℝ) (hab : ∀ i, a i ≠ b i) (n : ℕ)
    {P : ℕ → Ω} (hP : DenseRange P) {θ : ℝ} (hθ : 1 < θ) {K₀ : ℕ} (hK₀ : 1 ≤ K₀)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℕ, ∀ r' ≥ r,
      let K := geomSampleSize θ K₀ r'
      let X : Fin K → Ω := fun l ↦ P l.1
      Quadrature.IsTchakaloffSet (polyDomainSubmodule Ω n) (polyDomainIntegral Ω hΩ_comp n)
        (P '' Set.Iio K) ∧
      ∃ (u : EuclideanSpace ℝ (Fin K)) (ν : ℕ) (Q : Fin ν → Ω) (w : Fin ν → ℝ),
        NNLS.IsPrimalOptimal (chebyshevVandermonde a b n X)ᵀ (chebyshevMoments Ω a b n) u ∧
        NNLS.IsKKT (chebyshevVandermonde a b n X)ᵀ (chebyshevMoments Ω a b n) u 0 ∧
        WithLp.toLp 2 ((chebyshevVandermonde a b n X)ᵀ *ᵥ u.ofLp) = chebyshevMoments Ω a b n ∧
        ‖WithLp.toLp 2 ((chebyshevVandermonde a b n X)ᵀ *ᵥ u.ofLp) -
          chebyshevMoments Ω a b n‖ = 0 ∧
        ‖WithLp.toLp 2 ((chebyshevVandermonde a b n X)ᵀ *ᵥ u.ofLp) -
          chebyshevMoments Ω a b n‖ < ε ∧
        1 ≤ ν ∧ ν ≤ (n + 1) * (n + 2) * (n + 3) / 6 ∧
        (∀ j, Q j ∈ Set.range X) ∧ (∀ j, 0 < w j) ∧ quadConditioning w = 1 ∧
        ∀ p ∈ TauCeti.polynomialsDegLE (Fin 3) n,
          ∫ x in Ω, p x = ∑ j : Fin ν, w j * p (Q j).1 := by
  obtain ⟨M, hM⟩ := eventually_nnls_quadrature_of_dense hΩ_comp hΩ_int hΩ_reg a b hab n hP
  obtain ⟨r, hr⟩ := exists_le_geomSampleSize hθ hK₀ M
  refine ⟨r, fun r' hr' ↦ ?_⟩
  have hKM : M ≤ geomSampleSize θ K₀ r' :=
    hr.trans ((strictMono_geomSampleSize hθ hK₀).monotone hr')
  obtain ⟨hTch, u, ν, Q, w, hu_opt, hu_kkt, hu_eq, h1_le, hle_dim, hQ_mem, hw_pos, hcond, hex⟩ :=
    hM (geomSampleSize θ K₀ r') hKM
  have hres0 : ‖WithLp.toLp 2 ((chebyshevVandermonde a b n (fun l ↦ P l.1))ᵀ *ᵥ u.ofLp) -
      chebyshevMoments Ω a b n‖ = 0 := by rw [hu_eq, sub_self, norm_zero]
  exact ⟨hTch, u, ν, Q, w, hu_opt, hu_kkt, hu_eq, hres0, hres0 ▸ hε,
    h1_le, hle_dim, hQ_mem, hw_pos, hcond, hex⟩

/-- 3D axis-aligned bounding box `[a₀, b₀] × [a₁, b₁] × [a₂, b₂]`. -/
def boundingBox (a b : Fin 3 → ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | ∀ i, x i ∈ Set.Icc (a i) (b i)}

theorem boundingBox_def (a b : Fin 3 → ℝ) :
    boundingBox a b = {x | ∀ i, x i ∈ Set.Icc (a i) (b i)} := rfl

@[simp, grind =]
theorem mem_boundingBox_iff {a b : Fin 3 → ℝ} {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ boundingBox a b ↔ ∀ i, x i ∈ Set.Icc (a i) (b i) := Iff.rfl

theorem lt_of_interior_nonempty_subset_boundingBox {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ_int : (interior Ω).Nonempty) {a b : Fin 3 → ℝ} (hsub : Ω ⊆ boundingBox a b) :
    ∀ i : Fin 3, a i < b i := by
  obtain ⟨x₀, hx₀⟩ := hΩ_int
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
  intro i
  let v : EuclideanSpace ℝ (Fin 3) := (δ / 2) • EuclideanSpace.single i (1 : ℝ)
  have hv_norm : ‖v‖ = δ / 2 := by
    simp [v, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ δ / 2)]
  have hminus : x₀ - v ∈ boundingBox a b := hsub (interior_subset (hball (by
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, hv_norm]; linarith)))
  have hplus : x₀ + v ∈ boundingBox a b := hsub (interior_subset (hball (by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, hv_norm]; linarith)))
  have ha : a i ≤ x₀ i - δ / 2 := by
    simpa [v] using (mem_boundingBox_iff.mp hminus i).1
  have hb : x₀ i + δ / 2 ≤ b i := by
    simpa [v] using (mem_boundingBox_iff.mp hplus i).2
  linarith

section FilteredBoxSample

/-- Indices `< K` of ambient points `P k` lying in `Ω` (in-polyhedron filter `(ii2)`). -/
def filteredBoxIndices (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (P : ℕ → EuclideanSpace ℝ (Fin 3)) (K : ℕ) : Finset ℕ :=
  @Finset.filter ℕ (fun k ↦ P k ∈ Ω) (fun _ ↦ Classical.propDecidable _) (Finset.range K)

theorem filteredBoxIndices_def (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (P : ℕ → EuclideanSpace ℝ (Fin 3)) (K : ℕ) :
    filteredBoxIndices Ω P K =
      @Finset.filter ℕ (fun k ↦ P k ∈ Ω) (fun _ ↦ Classical.propDecidable _)
        (Finset.range K) := rfl

@[simp, grind =]
theorem mem_filteredBoxIndices_iff {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {P : ℕ → EuclideanSpace ℝ (Fin 3)} {K k : ℕ} :
    k ∈ filteredBoxIndices Ω P K ↔ k < K ∧ P k ∈ Ω := by
  rw [filteredBoxIndices_def, @Finset.mem_filter _ _ (fun _ ↦ Classical.propDecidable _),
    Finset.mem_range]

/-- Filtered sample cardinality `L ≤ K` in step `(ii2)`. -/
def filteredBoxCard (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (P : ℕ → EuclideanSpace ℝ (Fin 3)) (K : ℕ) : ℕ :=
  (filteredBoxIndices Ω P K).card

theorem filteredBoxCard_def (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (P : ℕ → EuclideanSpace ℝ (Fin 3)) (K : ℕ) :
    filteredBoxCard Ω P K = (filteredBoxIndices Ω P K).card := rfl

theorem filteredBoxCard_le (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (P : ℕ → EuclideanSpace ℝ (Fin 3)) (K : ℕ) :
    filteredBoxCard Ω P K ≤ K := by
  rw [filteredBoxCard_def, filteredBoxIndices_def]
  exact (@Finset.card_filter_le _ _ _ (fun _ ↦ Classical.propDecidable _)).trans_eq
    (Finset.card_range K)

/-- Order-preserving filtered sequence `X : Fin L → Ω` enumerating `(P '' Set.Iio K) ∩ Ω`. -/
def filteredBoxSample (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (P : ℕ → EuclideanSpace ℝ (Fin 3)) (K : ℕ) : Fin (filteredBoxCard Ω P K) → Ω :=
  fun l ↦
    let idx := (filteredBoxIndices Ω P K).orderIsoOfFin rfl l
    ⟨P idx.1, (mem_filteredBoxIndices_iff.mp idx.2).2⟩

theorem filteredBoxSample_def (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (P : ℕ → EuclideanSpace ℝ (Fin 3)) (K : ℕ) (l : Fin (filteredBoxCard Ω P K)) :
    filteredBoxSample Ω P K l =
      let idx := (filteredBoxIndices Ω P K).orderIsoOfFin rfl l
      ⟨P idx.1, (mem_filteredBoxIndices_iff.mp idx.2).2⟩ := rfl

@[simp, grind =]
theorem range_filteredBoxSample (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (P : ℕ → EuclideanSpace ℝ (Fin 3)) (K : ℕ) :
    Set.range (filteredBoxSample Ω P K) = Subtype.val ⁻¹' (P '' Set.Iio K) := by
  ext x
  simp only [Set.mem_range, Set.mem_preimage, Set.mem_image, Set.mem_Iio]
  constructor
  · rintro ⟨l, rfl⟩
    let idx := (filteredBoxIndices Ω P K).orderIsoOfFin rfl l
    exact ⟨idx.1, (mem_filteredBoxIndices_iff.mp idx.2).1, rfl⟩
  · rintro ⟨k, hk, hkx⟩
    have hk_mem : k ∈ filteredBoxIndices Ω P K :=
      mem_filteredBoxIndices_iff.mpr ⟨hk, hkx.symm ▸ x.2⟩
    let l := ((filteredBoxIndices Ω P K).orderIsoOfFin rfl).symm ⟨k, hk_mem⟩
    refine ⟨l, Subtype.ext ?_⟩
    change P ((filteredBoxIndices Ω P K).orderIsoOfFin rfl l).1 = x.1
    rw [OrderIso.apply_symm_apply]
    exact hkx

theorem image_val_range_filteredBoxSample (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (P : ℕ → EuclideanSpace ℝ (Fin 3)) (K : ℕ) :
    Subtype.val '' Set.range (filteredBoxSample Ω P K) = (P '' Set.Iio K) ∩ Ω := by
  rw [range_filteredBoxSample]
  ext y
  simp only [Set.mem_image, Set.mem_preimage, Set.mem_inter_iff, Subtype.exists]
  exact ⟨fun ⟨x, hx, hxp, hxy⟩ ↦ hxy ▸ ⟨hxp, hx⟩, fun ⟨hyp, hy⟩ ↦ ⟨y, hy, hyp, rfl⟩⟩

end FilteredBoxSample

/-- If `closure (interior Ω) = Ω`, `Ω ⊆ B`, and `P` is dense in `B`, then `P` has dense
intersection with `Ω`. -/
theorem subset_closure_range_inter_of_dense {Ω B : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ_reg : closure (interior Ω) = Ω) (hΩB : Ω ⊆ B)
    {P : ℕ → EuclideanSpace ℝ (Fin 3)} (hP : B ⊆ closure (Set.range P)) :
    Ω ⊆ closure (Set.range P ∩ Ω) := by
  intro x hx
  rw [Metric.mem_closure_iff]
  intro δ hδ
  have hxcl : x ∈ closure (interior Ω) := hΩ_reg.symm ▸ hx
  obtain ⟨y, hy_int, hxy⟩ := Metric.mem_closure_iff.mp hxcl (δ / 2) (half_pos hδ)
  obtain ⟨r, hr, hrball⟩ := Metric.isOpen_iff.mp isOpen_interior y hy_int
  have hyB : y ∈ closure (Set.range P) := hP (hΩB (interior_subset hy_int))
  obtain ⟨z, hz_range, hyz⟩ :=
    Metric.mem_closure_iff.mp hyB (min r (δ / 2)) (lt_min hr (half_pos hδ))
  have hzΩ : z ∈ Ω := interior_subset (hrball (Metric.mem_ball.mpr
    (dist_comm y z ▸ hyz.trans_le (min_le_left _ _))))
  refine ⟨z, ⟨hz_range, hzΩ⟩, ?_⟩
  exact (dist_triangle x y z).trans_lt (by linarith [hyz.trans_le (min_le_right r (δ / 2))])

private lemma filteredBox_nnls_residual_zero {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (a b : Fin 3 → ℝ) (n : ℕ) {L : ℕ} (X : Fin L → Ω)
    {u : EuclideanSpace ℝ (Fin L)}
    (hu_eq : WithLp.toLp 2 ((chebyshevVandermonde a b n X)ᵀ *ᵥ u.ofLp) =
      chebyshevMoments Ω a b n) {ε : ℝ} (hε : 0 < ε) :
    ‖WithLp.toLp 2 ((chebyshevVandermonde a b n X)ᵀ *ᵥ u.ofLp) -
        chebyshevMoments Ω a b n‖ = 0 ∧
      ‖WithLp.toLp 2 ((chebyshevVandermonde a b n X)ᵀ *ᵥ u.ofLp) -
        chebyshevMoments Ω a b n‖ < ε := by
  have hres0 : ‖WithLp.toLp 2 ((chebyshevVandermonde a b n X)ᵀ *ᵥ u.ofLp) -
      chebyshevMoments Ω a b n‖ = 0 := by rw [hu_eq, sub_self, norm_zero]
  exact ⟨hres0, hres0 ▸ hε⟩

/-- Finite termination of the full `(ii1)–(ii4)` bounding-box filtering loop: for any sequence
`P : ℕ → EuclideanSpace ℝ (Fin 3)` with `Ω ⊆ closure (Set.range P ∩ Ω)` and tolerance `ε > 0`,
for sufficiently large `r` the filtered sample `X_r` (`L ≤ K`) is a Tchakaloff set and produces
a zero-residual NNLS KKT solution and exact positive PI rule. -/
theorem tetrafreeQ_box_iter_termination {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ_comp : IsCompact Ω) (hΩ_int : (interior Ω).Nonempty)
    (hΩ_reg : closure (interior Ω) = Ω) (a b : Fin 3 → ℝ) (hab : ∀ i, a i ≠ b i) (n : ℕ)
    {P : ℕ → EuclideanSpace ℝ (Fin 3)} (hP_dense : Ω ⊆ closure (Set.range P ∩ Ω))
    {θ : ℝ} (hθ : 1 < θ) {K₀ : ℕ} (hK₀ : 1 ≤ K₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℕ, ∀ r' ≥ r,
      let K := geomSampleSize θ K₀ r'
      let L := filteredBoxCard Ω P K
      let X := filteredBoxSample Ω P K
      L ≤ K ∧
      Quadrature.IsTchakaloffSet (polyDomainSubmodule Ω n) (polyDomainIntegral Ω hΩ_comp n)
        (Set.range X) ∧
      ∃ (u : EuclideanSpace ℝ (Fin L)) (ν : ℕ) (Q : Fin ν → Ω) (w : Fin ν → ℝ),
        NNLS.IsPrimalOptimal (chebyshevVandermonde a b n X)ᵀ (chebyshevMoments Ω a b n) u ∧
        NNLS.IsKKT (chebyshevVandermonde a b n X)ᵀ (chebyshevMoments Ω a b n) u 0 ∧
        WithLp.toLp 2 ((chebyshevVandermonde a b n X)ᵀ *ᵥ u.ofLp) = chebyshevMoments Ω a b n ∧
        ‖WithLp.toLp 2 ((chebyshevVandermonde a b n X)ᵀ *ᵥ u.ofLp) -
          chebyshevMoments Ω a b n‖ = 0 ∧
        ‖WithLp.toLp 2 ((chebyshevVandermonde a b n X)ᵀ *ᵥ u.ofLp) -
          chebyshevMoments Ω a b n‖ < ε ∧
        1 ≤ ν ∧ ν ≤ (n + 1) * (n + 2) * (n + 3) / 6 ∧ ν ≤ L ∧
        (∀ j, Q j ∈ Set.range X) ∧ (∀ j, (Q j).1 ∈ (P '' Set.Iio K) ∩ Ω) ∧
        (∀ j, 0 < w j) ∧ quadConditioning w = 1 ∧
        ∀ p ∈ TauCeti.polynomialsDegLE (Fin 3) n,
          ∫ x in Ω, p x = ∑ j : Fin ν, w j * p (Q j).1 := by
  classical
  obtain ⟨x₀, hx₀⟩ := id hΩ_int
  obtain ⟨y₀, ⟨⟨k₀, hk₀_eq⟩, hy₀Ω⟩, _⟩ :=
    Metric.mem_closure_iff.mp (hP_dense (interior_subset hx₀)) 1 one_pos
  have hk₀ : P k₀ ∈ Ω := hk₀_eq ▸ hy₀Ω
  let seq : ℕ → Ω := fun k ↦ if hk : P k ∈ Ω then ⟨P k, hk⟩ else ⟨P k₀, hk₀⟩
  have hseq_dense : DenseRange seq := by
    rw [denseRange_iff_closure_range]; ext x; refine ⟨fun _ ↦ Set.mem_univ x, fun _ ↦ ?_⟩
    rw [Metric.mem_closure_iff]; intro δ hδ
    obtain ⟨z, ⟨⟨k, hkz⟩, hzΩ⟩, hxz⟩ := Metric.mem_closure_iff.mp (hP_dense x.2) δ hδ
    have hkΩ : P k ∈ Ω := hkz ▸ hzΩ
    have hseqk : seq k = ⟨P k, hkΩ⟩ := by simp only [seq, hkΩ, ↓reduceDIte]
    exact ⟨seq k, Set.mem_range_self k, by simpa [Subtype.dist_eq, hseqk, hkz] using hxz⟩
  obtain ⟨M₀, hM₀⟩ := eventually_nnls_quadrature_of_dense hΩ_comp hΩ_int hΩ_reg a b hab n hseq_dense
  obtain ⟨r, hr⟩ := exists_le_geomSampleSize hθ hK₀ (max M₀ (k₀ + 1))
  refine ⟨r, fun r' hr' ↦ ?_⟩; intro K L X
  have hK_ge : max M₀ (k₀ + 1) ≤ K := hr.trans ((strictMono_geomSampleSize hθ hK₀).monotone hr')
  have hTch_seq : Quadrature.IsTchakaloffSet (polyDomainSubmodule Ω n)
      (polyDomainIntegral Ω hΩ_comp n) (seq '' Set.Iio K) :=
    (hM₀ K ((le_max_left _ _).trans hK_ge)).1
  have hsub_seq : seq '' Set.Iio K ⊆ Set.range X := by
    rintro _ ⟨k, hkK, rfl⟩; rw [range_filteredBoxSample]
    by_cases hkΩ : P k ∈ Ω
    · simp only [seq, hkΩ, ↓reduceDIte, Set.mem_preimage]; exact ⟨k, hkK, rfl⟩
    · simp only [seq, hkΩ, ↓reduceDIte, Set.mem_preimage]
      exact ⟨k₀, lt_of_lt_of_le (Nat.lt_succ_self k₀) ((le_max_right _ _).trans hK_ge), rfl⟩
  have hTch_X : Quadrature.IsTchakaloffSet (polyDomainSubmodule Ω n)
      (polyDomainIntegral Ω hΩ_comp n) (Set.range X) := hTch_seq.mono hsub_seq
  obtain ⟨u, ν, Q, w, hu_opt, hu_kkt, hu_eq, h1_le, hle_dim, hle_L, hQ_mem, hw_pos, hcond, hex⟩ :=
    exists_nnls_quadrature_of_tchakaloff_le hΩ_comp hΩ_int a b hab n X hTch_X
  obtain ⟨hres0, hres_lt⟩ := filteredBox_nnls_residual_zero a b n X hu_eq hε
  have hQ_box : ∀ j : Fin ν, (Q j).1 ∈ (P '' Set.Iio K) ∩ Ω := fun j ↦ by
    rw [← image_val_range_filteredBoxSample]; exact ⟨Q j, hQ_mem j, rfl⟩
  exact ⟨filteredBoxCard_le Ω P K, hTch_X, u, ν, Q, w, hu_opt, hu_kkt, hu_eq, hres0, hres_lt,
    h1_le, hle_dim, hle_L, hQ_mem, hQ_box, hw_pos, hcond, hex⟩

/-- Bounding-box `(ii1)–(ii4)` termination specialization for `Ω ⊆ boundingBox a b` and any
ambient sequence `P : ℕ → EuclideanSpace ℝ (Fin 3)` dense in `boundingBox a b`. -/
theorem tetrafreeQ_boundingBox_iter_termination {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ_comp : IsCompact Ω) (hΩ_int : (interior Ω).Nonempty)
    (hΩ_reg : closure (interior Ω) = Ω) {a b : Fin 3 → ℝ} (hΩ_box : Ω ⊆ boundingBox a b)
    (n : ℕ) {P : ℕ → EuclideanSpace ℝ (Fin 3)} (hP_box : boundingBox a b ⊆ closure (Set.range P))
    {θ : ℝ} (hθ : 1 < θ) {K₀ : ℕ} (hK₀ : 1 ≤ K₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℕ, ∀ r' ≥ r,
      let K := geomSampleSize θ K₀ r'
      let L := filteredBoxCard Ω P K
      let X := filteredBoxSample Ω P K
      L ≤ K ∧
      ∃ (u : EuclideanSpace ℝ (Fin L)) (ν : ℕ) (Q : Fin ν → Ω) (w : Fin ν → ℝ),
        NNLS.IsPrimalOptimal (chebyshevVandermonde a b n X)ᵀ (chebyshevMoments Ω a b n) u ∧
        NNLS.IsKKT (chebyshevVandermonde a b n X)ᵀ (chebyshevMoments Ω a b n) u 0 ∧
        WithLp.toLp 2 ((chebyshevVandermonde a b n X)ᵀ *ᵥ u.ofLp) = chebyshevMoments Ω a b n ∧
        ‖WithLp.toLp 2 ((chebyshevVandermonde a b n X)ᵀ *ᵥ u.ofLp) -
          chebyshevMoments Ω a b n‖ < ε ∧
        1 ≤ ν ∧ ν ≤ (n + 1) * (n + 2) * (n + 3) / 6 ∧ ν ≤ L ∧
        (∀ j, (Q j).1 ∈ (P '' Set.Iio K) ∩ Ω) ∧ (∀ j, 0 < w j) ∧ quadConditioning w = 1 ∧
        ∀ p ∈ TauCeti.polynomialsDegLE (Fin 3) n,
          ∫ x in Ω, p x = ∑ j : Fin ν, w j * p (Q j).1 := by
  have hab : ∀ i : Fin 3, a i ≠ b i :=
    fun i ↦ (lt_of_interior_nonempty_subset_boundingBox hΩ_int hΩ_box i).ne
  have hP_dense := subset_closure_range_inter_of_dense hΩ_reg hΩ_box hP_box
  obtain ⟨r, hr⟩ := tetrafreeQ_box_iter_termination hΩ_comp hΩ_int hΩ_reg a b hab n hP_dense
    hθ hK₀ hε
  refine ⟨r, fun r' hr' ↦ ?_⟩
  obtain ⟨hL, _, u, ν, Q, w, hu_opt, hu_kkt, hu_eq, _, hres_lt, h1_le, hle_dim, hle_L,
    _, hQ_box, hw_pos, hcond, hex⟩ := hr r' hr'
  exact ⟨hL, u, ν, Q, w, hu_opt, hu_kkt, hu_eq, hres_lt, h1_le, hle_dim, hle_L,
    hQ_box, hw_pos, hcond, hex⟩

end WilhelmsenIteration

/-! ### 2. Remark 2.2: Exact-Degree Stroud Tetrahedral Rule and Barycentric Coordinates -/

section StroudTetrahedron

/-- Per-axis Stroud node count `m = ⌈(n + 1) / 2⌉ = (n + 2) / 2` for exactness up to degree `n`. -/
def stroudDegreeCount (n : ℕ) : ℕ := (n + 2) / 2

theorem stroudDegreeCount_def (n : ℕ) : stroudDegreeCount n = (n + 2) / 2 := rfl

theorem nat_ceil_succ_div_two_eq (n : ℕ) : Nat.ceil (((n : ℝ) + 1) / 2) = (n + 2) / 2 := by
  have hne : (n + 2) / 2 ≠ 0 := by omega
  rw [Nat.ceil_eq_iff hne]
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have hdiv : (2 * k + 2) / 2 = k + 1 := by omega
    rw [hdiv, Nat.add_sub_cancel]
    push_cast
    constructor <;> linarith
  · have hdiv : (2 * k + 1 + 2) / 2 = k + 1 := by omega
    rw [hdiv, Nat.add_sub_cancel]
    push_cast
    constructor <;> linarith

theorem stroudDegreeCount_pos (n : ℕ) : 0 < stroudDegreeCount n := by
  rw [stroudDegreeCount_def]; omega

theorem lt_two_mul_stroudDegreeCount (n : ℕ) : n < 2 * stroudDegreeCount n := by
  rw [stroudDegreeCount_def]; omega

theorem card_stroudDegreeCount_cube (n : ℕ) :
    Fintype.card (Fin (stroudDegreeCount n) × Fin (stroudDegreeCount n) ×
      Fin (stroudDegreeCount n)) = ((n + 2) / 2) ^ 3 := by
  rw [Quadrature.card_tetraStroudIndex, stroudDegreeCount_def]

private def tetCoordMap (M : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) :
    (Fin 3 → ℝ) →ᵃ[ℝ] (Fin 3 → ℝ) where
  toFun u := (tetAffineMap M u).ofLp
  linear :=
    { toFun u := ((tetAffineMap M).linear u).ofLp
      map_add' u v := by rw [map_add]; rfl
      map_smul' c u := by rw [map_smul]; rfl }
  map_vadd' u v := by
    change (tetAffineMap M (v +ᵥ u)).ofLp =
      ((tetAffineMap M).linear v).ofLp + (tetAffineMap M u).ofLp
    rw [(tetAffineMap M).map_vadd]; rfl

/-- **Exact-degree Stroud tetrahedral PI quadrature (Remark 2.2)**: on any 3-simplex `M` in `ℝ³`,
the `⌈(n + 1)/2⌉³ = ((n + 2)/2)³`-point Stroud rule has all nodes strictly in `M.interior`,
strictly positive weights, and integrates every polynomial of degree `≤ n` exactly. -/
theorem tetrahedron_stroud_exact_deg (M : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3)
    (n : ℕ) :
    let m := stroudDegreeCount n
    let nodes : Fin m × Fin m × Fin m → EuclideanSpace ℝ (Fin 3) :=
      fun q ↦ tetAffineMap M (Quadrature.tetraStroudNode m q)
    let weights : Fin m × Fin m × Fin m → ℝ :=
      fun q ↦ (6 * M.volume) * Quadrature.tetraStroudWeight m q
    Fintype.card (Fin m × Fin m × Fin m) = ((n + 2) / 2) ^ 3 ∧
    Function.Injective nodes ∧
    (∀ q, nodes q ∈ M.interior) ∧ (∀ q, 0 < weights q) ∧
    (∀ p : MvPolynomial (Fin 3) ℝ, p.totalDegree ≤ n →
      ∫ x in M.closedInterior, MvPolynomial.eval x.ofLp p =
        ∑ q : Fin m × Fin m × Fin m, weights q * MvPolynomial.eval (nodes q).ofLp p) ∧
    (∀ f ∈ TauCeti.polynomialsDegLE (Fin 3) n,
      ∫ x in M.closedInterior, f x = ∑ q : Fin m × Fin m × Fin m, weights q * f (nodes q)) := by
  intro m nodes weights
  have hex_mv : ∀ p : MvPolynomial (Fin 3) ℝ, p.totalDegree ≤ n →
      ∫ x in M.closedInterior, MvPolynomial.eval x.ofLp p =
        ∑ q : Fin m × Fin m × Fin m, weights q * MvPolynomial.eval (nodes q).ofLp p := by
    intro p hp
    let p' := affinePullbackPoly (tetCoordMap M) p
    have hp'_deg : p'.totalDegree < 2 * m :=
      (totalDegree_affinePullbackPoly_le _ p).trans hp |>.trans_lt (lt_two_mul_stroudDegreeCount n)
    have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦ MvPolynomial.eval x.ofLp p) :=
      continuous_eval_mvPoly_fin3 p
    rw [integral_closedInterior_tetrahedron_eq M hcont]
    have hpt : ∀ u : Fin 3 → ℝ,
        MvPolynomial.eval (tetAffineMap M u).ofLp p = MvPolynomial.eval u p' := fun u ↦ by
      rw [eval_affinePullbackPoly]; rfl
    have hfun : (fun u : Fin 3 → ℝ ↦ MvPolynomial.eval (tetAffineMap M u).ofLp p) =
        fun u ↦ MvPolynomial.eval u p' := funext hpt
    rw [hfun, Quadrature.tetraIntegral_mvPolynomial_eq_stroudQuad hp'_deg,
      Quadrature.tetraStroudQuad_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [← hpt]
    dsimp [nodes, weights]
    ring
  refine ⟨card_stroudDegreeCount_cube n,
    (injective_tetAffineMap M).comp (Quadrature.tetraStroudNode_injective m),
    fun q ↦ image_tetAffineMap_openRefTetSet M ▸
      ⟨_, Quadrature.tetraStroudNode_mem_interior m q, rfl⟩,
    fun q ↦ mul_pos (mul_pos (by norm_num) M.volume_pos) (Quadrature.tetraStroudWeight_pos m q),
    hex_mv, fun f hf ↦ ?_⟩
  obtain ⟨p, hp, hpe⟩ := (TauCeti.mem_polynomialsDegLE_iff (Fin 3)).mp hf
  have hfeq : ∀ x : EuclideanSpace ℝ (Fin 3), f x = MvPolynomial.eval x.ofLp p := fun x ↦ by
    rw [← hpe, TauCeti.polynomialEvalₗ_apply]
  simp_rw [hfeq]
  exact hex_mv p hp

/-- Barycentric coordinate tuple `(λ₀, λ₁, λ₂, λ₃)` of the `q`-th Stroud tetrahedral node. -/
def tetStroudBarycentric (m : ℕ) (q : Fin m × Fin m × Fin m) : Fin 4 → ℝ :=
  let u := Quadrature.tetraStroudNode m q
  ![1 - u 0 - u 1 - u 2, u 0, u 1, u 2]

theorem tetStroudBarycentric_def (m : ℕ) (q : Fin m × Fin m × Fin m) :
    tetStroudBarycentric m q =
      let u := Quadrature.tetraStroudNode m q
      ![1 - u 0 - u 1 - u 2, u 0, u 1, u 2] := rfl

@[simp, grind =]
theorem tetStroudBarycentric_zero (m : ℕ) (q : Fin m × Fin m × Fin m) :
    tetStroudBarycentric m q 0 =
      1 - Quadrature.tetraStroudNode m q 0 - Quadrature.tetraStroudNode m q 1 -
        Quadrature.tetraStroudNode m q 2 := rfl

@[simp, grind =]
theorem tetStroudBarycentric_one (m : ℕ) (q : Fin m × Fin m × Fin m) :
    tetStroudBarycentric m q 1 = Quadrature.tetraStroudNode m q 0 := rfl

@[simp, grind =]
theorem tetStroudBarycentric_two (m : ℕ) (q : Fin m × Fin m × Fin m) :
    tetStroudBarycentric m q 2 = Quadrature.tetraStroudNode m q 1 := rfl

@[simp, grind =]
theorem tetStroudBarycentric_three (m : ℕ) (q : Fin m × Fin m × Fin m) :
    tetStroudBarycentric m q 3 = Quadrature.tetraStroudNode m q 2 := rfl

theorem tetStroudBarycentric_pos (m : ℕ) (q : Fin m × Fin m × Fin m) (k : Fin 4) :
    0 < tetStroudBarycentric m q k := by
  obtain ⟨h0, h1, h2, hsum⟩ := Quadrature.tetraStroudNode_mem_interior m q
  fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      tetStroudBarycentric_zero, tetStroudBarycentric_one,
      tetStroudBarycentric_two, tetStroudBarycentric_three] <;>
    linarith

theorem sum_tetStroudBarycentric (m : ℕ) (q : Fin m × Fin m × Fin m) :
    ∑ k : Fin 4, tetStroudBarycentric m q k = 1 := by
  rw [Fin.sum_univ_four]
  simp only [Fin.isValue, tetStroudBarycentric_zero, tetStroudBarycentric_one,
    tetStroudBarycentric_two, tetStroudBarycentric_three]
  ring

/-- Explicit vertex linear combination `λ₀ A + λ₁ B + λ₂ C + λ₃ D` for the Stroud node. -/
theorem sum_smul_tetStroudBarycentric (M : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3)
    (m : ℕ) (q : Fin m × Fin m × Fin m) :
    ∑ k : Fin 4, tetStroudBarycentric m q k • M.points k =
      tetAffineMap M (Quadrature.tetraStroudNode m q) := by
  rw [Fin.sum_univ_four, tetAffineMap_apply]
  have hsum := sum_tetStroudBarycentric m q
  rw [Fin.sum_univ_four] at hsum
  have h0 : tetStroudBarycentric m q 0 = 1 - tetStroudBarycentric m q 1 -
      tetStroudBarycentric m q 2 - tetStroudBarycentric m q 3 := by linarith
  rw [h0]
  simp only [Fin.isValue, tetStroudBarycentric_one, tetStroudBarycentric_two,
    tetStroudBarycentric_three]
  module

/-- Barycentric affine-combination identity: the Stroud tetrahedral node equals
`Finset.univ.affineCombination ℝ M.points (tetStroudBarycentric m q)`. -/
theorem affineCombination_tetStroudBarycentric
    (M : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3)
    (m : ℕ) (q : Fin m × Fin m × Fin m) :
    Finset.univ.affineCombination ℝ M.points (tetStroudBarycentric m q) =
      tetAffineMap M (Quadrature.tetraStroudNode m q) := by
  rw [Finset.affineCombination_eq_linear_combination _ _ _ (sum_tetStroudBarycentric m q)]
  exact sum_smul_tetStroudBarycentric M m q

end StroudTetrahedron

/-! ### 3. Remark 2.2: Composite Tetrahedral Rule `Q_T`, Compression `Q_{TC}`, and `Q_{TF}` -/

section CompositeAndCompressedTet

/-- Canonical equivalence indexing the `T * ((n + 2) / 2)^3` composite Stroud tetrahedral nodes
as `Fin (T * (stroudDegreeCount n) ^ 3)`. -/
def compositeTetIndexEquiv (T n : ℕ) :
    Fin (T * (stroudDegreeCount n) ^ 3) ≃
      Fin T × (Fin (stroudDegreeCount n) × Fin (stroudDegreeCount n) ×
        Fin (stroudDegreeCount n)) :=
  (Fintype.equivFinOfCardEq (by simp [stroudDegreeCount_def, pow_succ, mul_assoc])).symm

/-- Ambient point in `ℝ³` of the `idx`-th composite Stroud node on a tetrahedralization `M`. -/
def compositeTetPoint {T : ℕ} (M : Fin T → Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3)
    (n : ℕ) :
    Fin T × (Fin (stroudDegreeCount n) × Fin (stroudDegreeCount n) ×
      Fin (stroudDegreeCount n)) → EuclideanSpace ℝ (Fin 3) :=
  fun idx ↦ tetAffineMap (M idx.1) (Quadrature.tetraStroudNode (stroudDegreeCount n) idx.2)

theorem compositeTetPoint_def {T : ℕ} (M : Fin T → Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3)
    (n : ℕ) :
    compositeTetPoint M n = fun idx ↦
      tetAffineMap (M idx.1) (Quadrature.tetraStroudNode (stroudDegreeCount n) idx.2) := rfl

@[simp, grind =]
theorem compositeTetPoint_apply {T : ℕ}
    (M : Fin T → Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) (n : ℕ)
    (idx : Fin T × (Fin (stroudDegreeCount n) × Fin (stroudDegreeCount n) ×
      Fin (stroudDegreeCount n))) :
    compositeTetPoint M n idx =
      tetAffineMap (M idx.1) (Quadrature.tetraStroudNode (stroudDegreeCount n) idx.2) := rfl

/-- Composite Stroud tetrahedral node valued in `Ω`, when each `(M t).closedInterior ⊆ Ω`. -/
def compositeTetNodes {T : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (M : Fin T → Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3)
    (hsub : ∀ t, (M t).closedInterior ⊆ Ω) (n : ℕ) :
    Fin T × (Fin (stroudDegreeCount n) × Fin (stroudDegreeCount n) ×
      Fin (stroudDegreeCount n)) → Ω :=
  fun idx ↦ ⟨compositeTetPoint M n idx,
    hsub idx.1 ((M idx.1).interior_subset_closedInterior
      ((tetrahedron_stroud_exact_deg (M idx.1) n).2.2.1 idx.2))⟩

theorem compositeTetNodes_def {T : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (M : Fin T → Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3)
    (hsub : ∀ t, (M t).closedInterior ⊆ Ω) (n : ℕ) :
    compositeTetNodes M hsub n = fun idx ↦
      ⟨compositeTetPoint M n idx,
        hsub idx.1 ((M idx.1).interior_subset_closedInterior
          ((tetrahedron_stroud_exact_deg (M idx.1) n).2.2.1 idx.2))⟩ := rfl

@[simp, grind =]
theorem coe_compositeTetNodes_apply {T : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (M : Fin T → Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3)
    (hsub : ∀ t, (M t).closedInterior ⊆ Ω) (n : ℕ)
    (idx : Fin T × (Fin (stroudDegreeCount n) × Fin (stroudDegreeCount n) ×
      Fin (stroudDegreeCount n))) :
    (compositeTetNodes M hsub n idx).1 = compositeTetPoint M n idx := rfl

/-- Composite Stroud tetrahedral weights `(6 * vol(M_t)) * w_q` on the mesh `M`. -/
def compositeTetWeights {T : ℕ} (M : Fin T → Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3)
    (n : ℕ) :
    Fin T × (Fin (stroudDegreeCount n) × Fin (stroudDegreeCount n) ×
      Fin (stroudDegreeCount n)) → ℝ :=
  fun idx ↦ (6 * (M idx.1).volume) * Quadrature.tetraStroudWeight (stroudDegreeCount n) idx.2

theorem compositeTetWeights_def {T : ℕ}
    (M : Fin T → Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) (n : ℕ) :
    compositeTetWeights M n = fun idx ↦
      (6 * (M idx.1).volume) * Quadrature.tetraStroudWeight (stroudDegreeCount n) idx.2 := rfl

@[simp, grind =]
theorem compositeTetWeights_apply {T : ℕ}
    (M : Fin T → Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) (n : ℕ)
    (idx : Fin T × (Fin (stroudDegreeCount n) × Fin (stroudDegreeCount n) ×
      Fin (stroudDegreeCount n))) :
    compositeTetWeights M n idx =
      (6 * (M idx.1).volume) * Quadrature.tetraStroudWeight (stroudDegreeCount n) idx.2 := rfl

/-- `Fin`-indexed composite Stroud tetrahedral nodes on `Ω`. -/
def compositeTetNodesFin {T : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (M : Fin T → Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3)
    (hsub : ∀ t, (M t).closedInterior ⊆ Ω) (n : ℕ) :
    Fin (T * (stroudDegreeCount n) ^ 3) → Ω :=
  compositeTetNodes M hsub n ∘ compositeTetIndexEquiv T n

@[simp, grind =]
theorem compositeTetNodesFin_apply {T : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (M : Fin T → Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3)
    (hsub : ∀ t, (M t).closedInterior ⊆ Ω) (n : ℕ)
    (j : Fin (T * (stroudDegreeCount n) ^ 3)) :
    compositeTetNodesFin M hsub n j =
      compositeTetNodes M hsub n (compositeTetIndexEquiv T n j) := rfl

/-- `Fin`-indexed composite Stroud tetrahedral weights. -/
def compositeTetWeightsFin {T : ℕ} (M : Fin T → Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3)
    (n : ℕ) : Fin (T * (stroudDegreeCount n) ^ 3) → ℝ :=
  compositeTetWeights M n ∘ compositeTetIndexEquiv T n

@[simp, grind =]
theorem compositeTetWeightsFin_apply {T : ℕ}
    (M : Fin T → Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) (n : ℕ)
    (j : Fin (T * (stroudDegreeCount n) ^ 3)) :
    compositeTetWeightsFin M n j =
      compositeTetWeights M n (compositeTetIndexEquiv T n j) := rfl

theorem isOpen_simplex_interior (M : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) :
    IsOpen M.interior := by
  let e := EuclideanSpace.equiv (Fin 3) ℝ
  let Φ : EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (tetAffineMap M).comp e.toLinearEquiv.toAffineEquiv.toAffineMap
  have hΦ_inj : Function.Injective Φ := (injective_tetAffineMap M).comp e.injective
  have hlin_inj : Function.Injective Φ.linear := fun x y h ↦ hΦ_inj (by
    have h1 := Φ.map_vadd 0 x
    have h2 := Φ.map_vadd 0 y
    rw [vadd_eq_add, add_zero] at h1 h2
    rw [h1, h2, h])
  let hΦ_homeo : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3) :=
    (LinearEquiv.ofInjectiveEndo Φ.linear hlin_inj).toContinuousLinearEquiv.toHomeomorph.trans
      (Homeomorph.addLeft (Φ 0))
  have hΦ_eq : ∀ v : EuclideanSpace ℝ (Fin 3), hΦ_homeo v = Φ v := fun v ↦ by
    have hv := Φ.map_vadd 0 v
    simpa [hΦ_homeo, vadd_eq_add, add_comm] using hv.symm
  have hopen_ref : IsOpen openRefTetSet :=
    (isOpen_lt continuous_const (continuous_apply 0)).inter
      ((isOpen_lt continuous_const (continuous_apply 1)).inter
        ((isOpen_lt continuous_const (continuous_apply 2)).inter
          (isOpen_lt (((continuous_apply 0).add (continuous_apply 1)).add (continuous_apply 2))
            continuous_const)))
  have hopen_lp : IsOpen (e ⁻¹' openRefTetSet) := hopen_ref.preimage e.continuous
  have himg : M.interior = hΦ_homeo '' (e ⁻¹' openRefTetSet) := by
    rw [← image_tetAffineMap_openRefTetSet M]
    ext x
    simp only [Set.mem_image, Set.mem_preimage]
    exact ⟨fun ⟨u, hu, hux⟩ ↦ ⟨e.symm u, show e (e.symm u) ∈ openRefTetSet by simpa using hu, by
        simpa [hΦ_eq, Φ, e] using hux⟩,
      fun ⟨v, hv, hvx⟩ ↦ ⟨e v, hv, by simpa [hΦ_eq, Φ, e] using hvx⟩⟩
  rw [himg]
  exact hΦ_homeo.isOpen_image.mpr hopen_lp

theorem simplex_interior_subset_interior {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {M : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3} (hsub : M.closedInterior ⊆ Ω) :
    M.interior ⊆ interior Ω :=
  interior_maximal (M.interior_subset_closedInterior.trans hsub) (isOpen_simplex_interior M)

theorem isCompact_iUnion_closedInterior {T : ℕ}
    (M : Fin T → Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) :
    IsCompact (⋃ t : Fin T, (M t).closedInterior) :=
  isCompact_iUnion fun t ↦ (M t).isCompact_closedInterior

theorem nonempty_interior_of_tetMesh {T : ℕ} (hT : 0 < T)
    {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (M : Fin T → Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3)
    (hsub : ∀ t, (M t).closedInterior ⊆ Ω) : (interior Ω).Nonempty := by
  let t₀ : Fin T := ⟨0, hT⟩
  obtain ⟨x, hx⟩ := FiniteElement.nonempty_interior_closedInterior (M t₀)
  exact ⟨x, interior_mono (hsub t₀) hx⟩

theorem closure_interior_iUnion_closedInterior {T : ℕ}
    (M : Fin T → Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) :
    closure (interior (⋃ t : Fin T, (M t).closedInterior)) =
      ⋃ t : Fin T, (M t).closedInterior := by
  have hclosed : IsClosed (⋃ t : Fin T, (M t).closedInterior) :=
    isClosed_iUnion_of_finite fun t ↦ (M t).isClosed_closedInterior
  refine Subset.antisymm (closure_minimal interior_subset hclosed) ?_
  refine iUnion_subset fun t ↦ ?_
  rw [← FiniteElement.closure_interior_closedInterior (M t)]
  exact closure_mono (interior_mono (subset_iUnion (fun s ↦ (M s).closedInterior) t))

/-- **Composite tetrahedral PI rule `Q_T` (Remark 2.2)**: summing the exact-degree Stroud
rules over an almost-disjoint tetrahedralization `M` of `Ω` produces a `T * ((n + 2) / 2)^3`-node
interior positive rule with optimal conditioning `1`, exact on `TauCeti.polynomialsDegLE (Fin 3) n`.
-/
theorem compositeTet_exact_deg {T : ℕ} (hT : 0 < T)
    {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (M : Fin T → Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3)
    (hdisj : Pairwise (Function.onFun (AEDisjoint volume) fun t ↦ (M t).closedInterior))
    (hcov : Ω =ᵐ[volume] ⋃ t : Fin T, (M t).closedInterior)
    (hsub : ∀ t, (M t).closedInterior ⊆ Ω) (n : ℕ) :
    Fintype.card (Fin T × (Fin (stroudDegreeCount n) × Fin (stroudDegreeCount n) ×
        Fin (stroudDegreeCount n))) = T * ((n + 2) / 2) ^ 3 ∧
    (∀ idx, (compositeTetNodes M hsub n idx).1 ∈ ⋃ t, (M t).interior) ∧
    (∀ idx, (compositeTetNodes M hsub n idx).1 ∈ interior Ω) ∧
    (∀ idx, 0 < compositeTetWeights M n idx) ∧
    quadConditioning (compositeTetWeightsFin M n) = 1 ∧
    (∀ p ∈ TauCeti.polynomialsDegLE (Fin 3) n,
      ∫ x in Ω, p x = ∑ idx, compositeTetWeights M n idx * p (compositeTetNodes M hsub n idx).1) ∧
    (∀ p ∈ TauCeti.polynomialsDegLE (Fin 3) n,
      ∫ x in Ω, p x =
        ∑ j : Fin (T * (stroudDegreeCount n) ^ 3),
          compositeTetWeightsFin M n j * p (compositeTetNodesFin M hsub n j).1) := by
  have hcard : Fintype.card (Fin T × (Fin (stroudDegreeCount n) × Fin (stroudDegreeCount n) ×
      Fin (stroudDegreeCount n))) = T * ((n + 2) / 2) ^ 3 := by
    rw [Fintype.card_prod, Fintype.card_fin, card_stroudDegreeCount_cube]
  have hmem_int : ∀ idx, (compositeTetNodes M hsub n idx).1 ∈ ⋃ t, (M t).interior := fun idx ↦
    Set.mem_iUnion.mpr ⟨idx.1, (tetrahedron_stroud_exact_deg (M idx.1) n).2.2.1 idx.2⟩
  have hmem_Ωint : ∀ idx, (compositeTetNodes M hsub n idx).1 ∈ interior Ω := fun idx ↦
    simplex_interior_subset_interior (hsub idx.1)
      ((tetrahedron_stroud_exact_deg (M idx.1) n).2.2.1 idx.2)
  have hpos : ∀ idx, 0 < compositeTetWeights M n idx := fun idx ↦
    (tetrahedron_stroud_exact_deg (M idx.1) n).2.2.2.1 idx.2
  have hpos_fin : ∀ j : Fin (T * (stroudDegreeCount n) ^ 3),
      0 < compositeTetWeightsFin M n j := fun j ↦ hpos _
  have hN_pos : 0 < T * (stroudDegreeCount n) ^ 3 :=
    Nat.mul_pos hT (pow_pos (stroudDegreeCount_pos n) 3)
  have hcond : quadConditioning (compositeTetWeightsFin M n) = 1 :=
    quadConditioning_eq_one_of_pos hN_pos hpos_fin
  have hex_prod : ∀ p ∈ TauCeti.polynomialsDegLE (Fin 3) n,
      ∫ x in Ω, p x =
        ∑ idx, compositeTetWeights M n idx * p (compositeTetNodes M hsub n idx).1 := by
    intro p hp
    have hint : IntegrableOn p (⋃ t : Fin T, (M t).closedInterior) :=
      (continuous_of_mem_polynomialsDegLE hp).continuousOn.integrableOn_compact
        (isCompact_iUnion_closedInterior M)
    rw [setIntegral_congr_set hcov,
      integral_iUnion_ae (fun t ↦ (M t).isClosed_closedInterior.measurableSet.nullMeasurableSet)
        hdisj hint, tsum_fintype]
    have hpiece : ∀ t : Fin T, ∫ x in (M t).closedInterior, p x =
        ∑ q : Fin (stroudDegreeCount n) × Fin (stroudDegreeCount n) ×
          Fin (stroudDegreeCount n),
          compositeTetWeights M n (t, q) * p (compositeTetNodes M hsub n (t, q)).1 := fun t ↦
      (tetrahedron_stroud_exact_deg (M t) n).2.2.2.2.2 p hp
    rw [Finset.sum_congr rfl fun t _ ↦ hpiece t]
    exact (Fintype.sum_prod_type fun idx ↦
      compositeTetWeights M n idx * p (compositeTetNodes M hsub n idx).1).symm
  have hex_fin : ∀ p ∈ TauCeti.polynomialsDegLE (Fin 3) n,
      ∫ x in Ω, p x =
        ∑ j : Fin (T * (stroudDegreeCount n) ^ 3),
          compositeTetWeightsFin M n j * p (compositeTetNodesFin M hsub n j).1 := fun p hp ↦ by
    rw [hex_prod p hp]
    exact (Fintype.sum_equiv (compositeTetIndexEquiv T n)
      (fun j ↦ compositeTetWeightsFin M n j * p (compositeTetNodesFin M hsub n j).1)
      (fun idx ↦ compositeTetWeights M n idx * p (compositeTetNodes M hsub n idx).1)
      fun _ ↦ rfl).symm
  exact ⟨hcard, hmem_int, hmem_Ωint, hpos, hcond, hex_prod, hex_fin⟩

/-- **Carathéodory–Tchakaloff discrete measure compression `Q_{TC}` (Remark 2.2)**:
compressing the composite tetrahedral rule `Q_T` via NNLS produces a zero-residual KKT solution
and an exact positive sub-rule `(ν, Q_TC, w_TC)` supported on a subset of the `Q_T` nodes, with
`1 ≤ ν ≤ (n + 1)(n + 2)(n + 3)/6`, `ν ≤ T * ((n + 2)/2)^3`, and `quadConditioning w_TC = 1`. -/
theorem exists_compressedTet_quadrature {T : ℕ} (hT : 0 < T)
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ_comp : IsCompact Ω)
    (M : Fin T → Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3)
    (hdisj : Pairwise (Function.onFun (AEDisjoint volume) fun t ↦ (M t).closedInterior))
    (hcov : Ω =ᵐ[volume] ⋃ t : Fin T, (M t).closedInterior)
    (hsub : ∀ t, (M t).closedInterior ⊆ Ω)
    (a b : Fin 3 → ℝ) (hab : ∀ i, a i ≠ b i) (n : ℕ) :
    let X_T := compositeTetNodesFin M hsub n
    ∃ (u : EuclideanSpace ℝ (Fin (T * (stroudDegreeCount n) ^ 3)))
      (ν : ℕ) (Q_TC : Fin ν → Ω) (w_TC : Fin ν → ℝ),
      NNLS.IsPrimalOptimal (chebyshevVandermonde a b n X_T)ᵀ (chebyshevMoments Ω a b n) u ∧
      NNLS.IsKKT (chebyshevVandermonde a b n X_T)ᵀ (chebyshevMoments Ω a b n) u 0 ∧
      WithLp.toLp 2 ((chebyshevVandermonde a b n X_T)ᵀ *ᵥ u.ofLp) = chebyshevMoments Ω a b n ∧
      1 ≤ ν ∧ ν ≤ (n + 1) * (n + 2) * (n + 3) / 6 ∧ ν ≤ T * ((n + 2) / 2) ^ 3 ∧
      (∀ j, Q_TC j ∈ Set.range X_T) ∧
      (∀ j, (Q_TC j).1 ∈ ⋃ t, (M t).interior) ∧ (∀ j, (Q_TC j).1 ∈ interior Ω) ∧
      (∀ j, 0 < w_TC j) ∧ quadConditioning w_TC = 1 ∧
      ∀ p ∈ TauCeti.polynomialsDegLE (Fin 3) n,
        ∫ x in Ω, p x = ∑ j : Fin ν, w_TC j * p (Q_TC j).1 ∧
        ∑ j : Fin ν, w_TC j * p (Q_TC j).1 =
          ∑ idx, compositeTetWeights M n idx * p (compositeTetNodes M hsub n idx).1 := by
  intro X_T
  have hcomp := compositeTet_exact_deg hT M hdisj hcov hsub n
  have hrep : ∀ f : polyDomainSubmodule Ω n,
      polyDomainIntegral Ω hΩ_comp n f =
        ∑ j : Fin (T * (stroudDegreeCount n) ^ 3),
          compositeTetWeightsFin M n j * f.1 (X_T j) := by
    intro f
    obtain ⟨p, hp, hfp⟩ := mem_polyDomainSubmodule_iff.mp f.2
    have hcont : Continuous p := continuous_of_mem_polynomialsDegLE hp
    have hint : polyDomainIntegral Ω hΩ_comp n f = ∫ x in Ω, p x := by
      rw [polyDomainIntegral_apply, domainMeasure_def]
      have heq_on : (fun x : Ω ↦ f.1 x) = fun x : Ω ↦ p x.1 := funext hfp
      rw [heq_on]
      exact integral_subtype_comap hΩ_comp.isClosed.measurableSet p
    rw [hint, hcomp.2.2.2.2.2.2 p hp]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hfp (X_T j)]
  have hTch : Quadrature.IsTchakaloffSet (polyDomainSubmodule Ω n)
      (polyDomainIntegral Ω hΩ_comp n) (Set.range X_T) :=
    Quadrature.exists_tchakaloffSet_of_nonneg_rule X_T (compositeTetWeightsFin M n)
      (fun j ↦ (hcomp.2.2.2.1 (compositeTetIndexEquiv T n j)).le) hrep
  have hΩ_int := nonempty_interior_of_tetMesh hT M hsub
  obtain ⟨u, ν, Q_TC, w_TC, hu_opt, hu_kkt, hu_eq, h1_le, hle_dim, hle_L, hQ_mem, hw_pos,
      hcond, hex⟩ :=
    exists_nnls_quadrature_of_tchakaloff_le hΩ_comp hΩ_int a b hab n X_T hTch
  have hle_card : ν ≤ T * ((n + 2) / 2) ^ 3 := by simpa [stroudDegreeCount_def] using hle_L
  have hQ_int : ∀ j, (Q_TC j).1 ∈ ⋃ t, (M t).interior := fun j ↦ by
    obtain ⟨k, hk⟩ := hQ_mem j
    rw [← hk]
    exact hcomp.2.1 (compositeTetIndexEquiv T n k)
  have hQ_Ωint : ∀ j, (Q_TC j).1 ∈ interior Ω := fun j ↦ by
    obtain ⟨k, hk⟩ := hQ_mem j
    rw [← hk]
    exact hcomp.2.2.1 (compositeTetIndexEquiv T n k)
  refine ⟨u, ν, Q_TC, w_TC, hu_opt, hu_kkt, hu_eq, h1_le, hle_dim, hle_card,
    hQ_mem, hQ_int, hQ_Ωint, hw_pos, hcond, fun p hp ↦ ?_⟩
  exact ⟨hex p hp, (hex p hp).symm.trans (hcomp.2.2.2.2.2.1 p hp)⟩

/-- Mesh specialization of Carathéodory–Tchakaloff compression when
`Ω = ⋃ t : Fin T, (M t).closedInterior`. -/
theorem exists_compressedTet_quadrature_of_iUnion {T : ℕ} (hT : 0 < T)
    (M : Fin T → Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3)
    (hdisj : Pairwise (Function.onFun (AEDisjoint volume) fun t ↦ (M t).closedInterior))
    (a b : Fin 3 → ℝ) (hab : ∀ i, a i ≠ b i) (n : ℕ) :
    let Ω : Set (EuclideanSpace ℝ (Fin 3)) := ⋃ t : Fin T, (M t).closedInterior
    let hsub : ∀ t, (M t).closedInterior ⊆ Ω :=
      fun t ↦ subset_iUnion (fun s ↦ (M s).closedInterior) t
    let X_T := compositeTetNodesFin M hsub n
    ∃ (u : EuclideanSpace ℝ (Fin (T * (stroudDegreeCount n) ^ 3)))
      (ν : ℕ) (Q_TC : Fin ν → Ω) (w_TC : Fin ν → ℝ),
      NNLS.IsPrimalOptimal (chebyshevVandermonde a b n X_T)ᵀ (chebyshevMoments Ω a b n) u ∧
      NNLS.IsKKT (chebyshevVandermonde a b n X_T)ᵀ (chebyshevMoments Ω a b n) u 0 ∧
      WithLp.toLp 2 ((chebyshevVandermonde a b n X_T)ᵀ *ᵥ u.ofLp) = chebyshevMoments Ω a b n ∧
      1 ≤ ν ∧ ν ≤ (n + 1) * (n + 2) * (n + 3) / 6 ∧ ν ≤ T * ((n + 2) / 2) ^ 3 ∧
      (∀ j, Q_TC j ∈ Set.range X_T) ∧ (∀ j, 0 < w_TC j) ∧ quadConditioning w_TC = 1 ∧
      ∀ p ∈ TauCeti.polynomialsDegLE (Fin 3) n,
        ∫ x in Ω, p x = ∑ j : Fin ν, w_TC j * p (Q_TC j).1 ∧
        ∑ j : Fin ν, w_TC j * p (Q_TC j).1 =
          ∑ idx, compositeTetWeights M n idx * p (compositeTetNodes M hsub n idx).1 := by
  intro Ω hsub X_T
  obtain ⟨u, ν, Q_TC, w_TC, hu_opt, hu_kkt, hu_eq, h1_le, hle_dim, hle_card, hQ_mem,
      _, _, hw_pos, hcond, hex⟩ :=
    exists_compressedTet_quadrature hT (isCompact_iUnion_closedInterior M) M hdisj
      (ae_eq_set.mpr ⟨by rw [sdiff_self, measure_empty], by rw [sdiff_self, measure_empty]⟩)
      hsub a b hab n
  exact ⟨u, ν, Q_TC, w_TC, hu_opt, hu_kkt, hu_eq, h1_le, hle_dim, hle_card,
    hQ_mem, hw_pos, hcond, hex⟩

/-- **Comparison of `Q_T`, `Q_{TC}`, and `Q_{TF}` (Remark 2.2)**: on any compact regular-closed
polyhedral domain `Ω` with tetrahedralization `M` and dense sample sequence `P : ℕ → Ω`, both the
compressed tetrahedral rule `Q_{TC}` and the tetrahedra-free rule `Q_{TF}` satisfy
`1 ≤ ν ≤ (n + 1)(n + 2)(n + 3)/6`, have optimal conditioning `1`, are backed by zero-residual NNLS
KKT solutions, and agree identically with `Q_T` and `∫_Ω` on `TauCeti.polynomialsDegLE (Fin 3) n`.
-/
theorem tetrafreeQ_vs_compositeTet_and_compressedTet {T : ℕ} (hT : 0 < T)
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ_comp : IsCompact Ω)
    (hΩ_reg : closure (interior Ω) = Ω)
    (M : Fin T → Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3)
    (hdisj : Pairwise (Function.onFun (AEDisjoint volume) fun t ↦ (M t).closedInterior))
    (hcov : Ω =ᵐ[volume] ⋃ t : Fin T, (M t).closedInterior)
    (hsub : ∀ t, (M t).closedInterior ⊆ Ω)
    (a b : Fin 3 → ℝ) (hab : ∀ i, a i ≠ b i) (n : ℕ) {P : ℕ → Ω} (hP : DenseRange P) :
    let X_T := compositeTetNodesFin M hsub n
    ∃ (u_TC : EuclideanSpace ℝ (Fin (T * (stroudDegreeCount n) ^ 3)))
      (ν_TC : ℕ) (Q_TC : Fin ν_TC → Ω) (w_TC : Fin ν_TC → ℝ)
      (K : ℕ) (u_TF : EuclideanSpace ℝ (Fin K))
      (ν_TF : ℕ) (Q_TF : Fin ν_TF → Ω) (w_TF : Fin ν_TF → ℝ),
      NNLS.IsPrimalOptimal (chebyshevVandermonde a b n X_T)ᵀ (chebyshevMoments Ω a b n) u_TC ∧
      NNLS.IsKKT (chebyshevVandermonde a b n X_T)ᵀ (chebyshevMoments Ω a b n) u_TC 0 ∧
      1 ≤ ν_TC ∧ ν_TC ≤ (n + 1) * (n + 2) * (n + 3) / 6 ∧ ν_TC ≤ T * ((n + 2) / 2) ^ 3 ∧
      (∀ j, Q_TC j ∈ Set.range X_T) ∧ (∀ j, 0 < w_TC j) ∧ quadConditioning w_TC = 1 ∧
      NNLS.IsPrimalOptimal (chebyshevVandermonde a b n (fun l : Fin K ↦ P l.1))ᵀ
        (chebyshevMoments Ω a b n) u_TF ∧
      NNLS.IsKKT (chebyshevVandermonde a b n (fun l : Fin K ↦ P l.1))ᵀ
        (chebyshevMoments Ω a b n) u_TF 0 ∧
      1 ≤ ν_TF ∧ ν_TF ≤ (n + 1) * (n + 2) * (n + 3) / 6 ∧
      (∀ j, Q_TF j ∈ P '' Set.Iio K) ∧ (∀ j, 0 < w_TF j) ∧ quadConditioning w_TF = 1 ∧
      ∀ p ∈ TauCeti.polynomialsDegLE (Fin 3) n,
        ∑ j : Fin ν_TF, w_TF j * p (Q_TF j).1 =
          ∑ j : Fin ν_TC, w_TC j * p (Q_TC j).1 ∧
        ∑ j : Fin ν_TC, w_TC j * p (Q_TC j).1 =
          ∑ idx, compositeTetWeights M n idx * p (compositeTetNodes M hsub n idx).1 ∧
        ∑ idx, compositeTetWeights M n idx * p (compositeTetNodes M hsub n idx).1 =
          ∫ x in Ω, p x := by
  intro X_T
  have hΩ_int := nonempty_interior_of_tetMesh hT M hsub
  obtain ⟨u_TC, ν_TC, Q_TC, w_TC, huTC_opt, huTC_kkt, _, h1_TC, hdim_TC, hcard_TC,
      hQ_TC, _, _, hw_TC, hcond_TC, hex_TC⟩ :=
    exists_compressedTet_quadrature hT hΩ_comp M hdisj hcov hsub a b hab n
  obtain ⟨K, hK⟩ := eventually_nnls_quadrature_of_dense hΩ_comp hΩ_int hΩ_reg a b hab n hP
  obtain ⟨_, u_TF, ν_TF, Q_TF, w_TF, huTF_opt, huTF_kkt, _, h1_TF, hdim_TF, hQ_TF,
      hw_TF, hcond_TF, hex_TF⟩ := hK K le_rfl
  have hcomp := compositeTet_exact_deg hT M hdisj hcov hsub n
  refine ⟨u_TC, ν_TC, Q_TC, w_TC, K, u_TF, ν_TF, Q_TF, w_TF,
    huTC_opt, huTC_kkt, h1_TC, hdim_TC, hcard_TC, hQ_TC, hw_TC, hcond_TC,
    huTF_opt, huTF_kkt, h1_TF, hdim_TF, fun j ↦ ?_, hw_TF, hcond_TF, fun p hp ↦ ?_⟩
  · obtain ⟨l, hl⟩ := hQ_TF j
    exact ⟨l.1, l.2, hl⟩
  · obtain ⟨h_int_TC, h_TC_T⟩ := hex_TC p hp
    have h_int_TF := hex_TF p hp
    have h_int_T := hcomp.2.2.2.2.2.1 p hp
    exact ⟨by linarith, h_TC_T, h_int_T.symm⟩

/-- Mesh specialization of the `Q_T` / `Q_{TC}` / `Q_{TF}` comparison theorem on
`Ω = ⋃ t : Fin T, (M t).closedInterior`. -/
theorem tetrafreeQ_vs_tetMesh {T : ℕ} (hT : 0 < T)
    (M : Fin T → Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3)
    (hdisj : Pairwise (Function.onFun (AEDisjoint volume) fun t ↦ (M t).closedInterior))
    (a b : Fin 3 → ℝ) (hab : ∀ i, a i ≠ b i) (n : ℕ)
    {P : ℕ → ↥(⋃ t : Fin T, (M t).closedInterior)} (hP : DenseRange P) :
    let Ω : Set (EuclideanSpace ℝ (Fin 3)) := ⋃ t : Fin T, (M t).closedInterior
    let hsub : ∀ t, (M t).closedInterior ⊆ Ω :=
      fun t ↦ subset_iUnion (fun s ↦ (M s).closedInterior) t
    let X_T := compositeTetNodesFin M hsub n
    ∃ (ν_TC : ℕ) (Q_TC : Fin ν_TC → Ω) (w_TC : Fin ν_TC → ℝ)
      (K : ℕ) (ν_TF : ℕ) (Q_TF : Fin ν_TF → Ω) (w_TF : Fin ν_TF → ℝ),
      1 ≤ ν_TC ∧ ν_TC ≤ (n + 1) * (n + 2) * (n + 3) / 6 ∧ ν_TC ≤ T * ((n + 2) / 2) ^ 3 ∧
      (∀ j, Q_TC j ∈ Set.range X_T) ∧ (∀ j, 0 < w_TC j) ∧ quadConditioning w_TC = 1 ∧
      1 ≤ ν_TF ∧ ν_TF ≤ (n + 1) * (n + 2) * (n + 3) / 6 ∧
      (∀ j, Q_TF j ∈ P '' Set.Iio K) ∧ (∀ j, 0 < w_TF j) ∧ quadConditioning w_TF = 1 ∧
      ∀ p ∈ TauCeti.polynomialsDegLE (Fin 3) n,
        ∑ j : Fin ν_TF, w_TF j * p (Q_TF j).1 =
          ∑ j : Fin ν_TC, w_TC j * p (Q_TC j).1 ∧
        ∑ j : Fin ν_TC, w_TC j * p (Q_TC j).1 =
          ∑ idx, compositeTetWeights M n idx * p (compositeTetNodes M hsub n idx).1 ∧
        ∑ idx, compositeTetWeights M n idx * p (compositeTetNodes M hsub n idx).1 =
          ∫ x in Ω, p x := by
  intro Ω hsub X_T
  obtain ⟨_, ν_TC, Q_TC, w_TC, K, _, ν_TF, Q_TF, w_TF, _, _, h1_TC, hdim_TC, hcard_TC,
      hQ_TC, hw_TC, hcond_TC, _, _, h1_TF, hdim_TF, hQ_TF, hw_TF, hcond_TF, hag⟩ :=
    tetrafreeQ_vs_compositeTet_and_compressedTet hT (isCompact_iUnion_closedInterior M)
      (closure_interior_iUnion_closedInterior M) M hdisj
      (ae_eq_set.mpr ⟨by rw [sdiff_self, measure_empty], by rw [sdiff_self, measure_empty]⟩)
      hsub a b hab n hP
  exact ⟨ν_TC, Q_TC, w_TC, K, ν_TF, Q_TF, w_TF,
    h1_TC, hdim_TC, hcard_TC, hQ_TC, hw_TC, hcond_TC,
    h1_TF, hdim_TF, hQ_TF, hw_TF, hcond_TF, hag⟩

end CompositeAndCompressedTet

/-! ### 4. Concrete Stroud and Bounding-Box Iteration Witnesses -/

section Witnesses

/-- Concrete Stroud per-axis degree counts for `n = 0, 1, 2, 20, 21`. -/
theorem stroudDegreeCount_witness :
    stroudDegreeCount 0 = 1 ∧ stroudDegreeCount 1 = 1 ∧ stroudDegreeCount 2 = 2 ∧
      stroudDegreeCount 20 = 11 ∧ stroudDegreeCount 21 = 11 := by
  simp [stroudDegreeCount_def]

/-- For `m = 1` (`n = 0, 1`), the single Stroud barycentric coordinate tuple is
`(1/4, 1/4, 1/4, 1/4)`. -/
theorem tetStroudBarycentric_one_eq :
    tetStroudBarycentric 1 (0, 0, 0) = ![1 / 4, 1 / 4, 1 / 4, 1 / 4] := by
  ext k
  have h0 : Quadrature.tetraStroudNode 1 (0, 0, 0) 0 = 1 / 4 := by
    simp [Quadrature.tetraStroudNode_zero, Quadrature.unitJacobiNode_one]; norm_num
  have h1 : Quadrature.tetraStroudNode 1 (0, 0, 0) 1 = 1 / 4 := by
    simp [Quadrature.tetraStroudNode_one, Quadrature.unitJacobiNode_one]; norm_num
  have h2 : Quadrature.tetraStroudNode 1 (0, 0, 0) 2 = 1 / 4 := by
    simp [Quadrature.tetraStroudNode_two, Quadrature.unitJacobiNode_one]; norm_num
  fin_cases k
  · simp [tetStroudBarycentric_zero, h0, h1, h2]; norm_num
  · simp [tetStroudBarycentric_one, h0]
  · simp [tetStroudBarycentric_two, h1]
  · simp [tetStroudBarycentric_three, h2]

/-- Joint non-vacuity instantiation of `tetrafreeQ_boundingBox_iter_termination` on the unit cube
`[0, 1]^3` with exact Section 3 parameters (`θ = 4`, `K₀ = 8 * N = ⌈8 N vol(B) / vol(Ω)⌉`,
`ε = 10⁻¹⁴`, `line 476`) for all `n : ℕ`. -/
theorem tetrafreeQ_boundingBox_iter_termination_unitCube_witness (n : ℕ) :
    let Ω : Set (EuclideanSpace ℝ (Fin 3)) :=
      TauCeti.closedPolyhedron (TauCeti.unitCubeNormal 3) (TauCeti.unitCubeThreshold 3)
    let a : Fin 3 → ℝ := fun _ ↦ 0
    let b : Fin 3 → ℝ := fun _ ↦ 1
    let θ : ℝ := 4
    let N : ℕ := (n + 1) * (n + 2) * (n + 3) / 6
    let K₀ : ℕ := 8 * N
    let ε : ℝ := (10 : ℝ) ^ (-14 : ℤ)
    IsCompact Ω ∧ (interior Ω).Nonempty ∧ closure (interior Ω) = Ω ∧ Ω = boundingBox a b ∧
    1 ≤ K₀ ∧ K₀ = Nat.ceil (8 * (N : ℝ) * volume.real (boundingBox a b) / volume.real Ω) ∧
    ∃ P : ℕ → EuclideanSpace ℝ (Fin 3), boundingBox a b ⊆ closure (Set.range P) ∧
    ∃ r : ℕ, ∀ r' ≥ r,
      let K := geomSampleSize θ K₀ r'
      let L := filteredBoxCard Ω P K
      let X := filteredBoxSample Ω P K
      L ≤ K ∧ ∃ (u : EuclideanSpace ℝ (Fin L)) (ν : ℕ) (Q : Fin ν → Ω) (w : Fin ν → ℝ),
        1 ≤ ν ∧ ν ≤ (n + 1) * (n + 2) * (n + 3) / 6 ∧ ν ≤ L ∧
        (∀ j, (Q j).1 ∈ (P '' Set.Iio K) ∩ Ω) ∧ (∀ j, 0 < w j) ∧ quadConditioning w = 1 ∧
        NNLS.IsPrimalOptimal (chebyshevVandermonde a b n X)ᵀ (chebyshevMoments Ω a b n) u ∧
        NNLS.IsKKT (chebyshevVandermonde a b n X)ᵀ (chebyshevMoments Ω a b n) u 0 ∧
        WithLp.toLp 2 ((chebyshevVandermonde a b n X)ᵀ *ᵥ u.ofLp) = chebyshevMoments Ω a b n ∧
        ‖WithLp.toLp 2 ((chebyshevVandermonde a b n X)ᵀ *ᵥ u.ofLp) -
          chebyshevMoments Ω a b n‖ < ε ∧
        ∀ p ∈ TauCeti.polynomialsDegLE (Fin 3) n,
          ∑ j : Fin ν, w j * p (Q j).1 = ∫ x in Ω, p x := by
  intro Ω a b θ N K₀ ε
  have hunit := TauCeti.nonempty_and_isBounded_openPolyhedron_unitCube 3
  have hν0 : ∀ i, TauCeti.unitCubeNormal 3 i ≠ 0 := fun i ↦
    norm_ne_zero_iff.mp (by rw [TauCeti.norm_unitCubeNormal]; exact one_ne_zero)
  have hΩ_comp : IsCompact Ω := isCompact_closedPolyhedron_of_bounded_nonempty hunit.2 hunit.1
  have hΩ_int : (interior Ω).Nonempty := by
    rw [TauCeti.interior_closedPolyhedron hν0]; exact hunit.1
  have hΩ_reg : closure (interior Ω) = Ω := closure_interior_closedPolyhedron_eq hν0 hunit.1
  have hΩ_eq : Ω = boundingBox a b := by
    dsimp only [Ω]; rw [TauCeti.closedPolyhedron_unitCube 3]; ext x; simp [boundingBox, a, b]
  have hN_pos : 1 ≤ N := by
    have h6 : 1 * 6 ≤ (n + 1) * (n + 2) * (n + 3) := by
      calc 1 * 6 = 1 * 2 * 3 := rfl
        _ ≤ (n + 1) * (n + 2) * (n + 3) :=
          Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
    exact (Nat.le_div_iff_mul_le (by decide)).mpr h6
  have hK₀_pos : 1 ≤ K₀ := by
    dsimp only [K₀]
    omega
  have hvol_pos : 0 < volume.real Ω := ENNReal.toReal_pos
    ((isOpen_interior.measure_pos volume hΩ_int).trans_le (measure_mono interior_subset)).ne'
    hΩ_comp.measure_lt_top.ne
  have hK₀_ceil :
      K₀ = Nat.ceil (8 * (N : ℝ) * volume.real (boundingBox a b) / volume.real Ω) := by
    rw [← hΩ_eq, mul_div_cancel_right₀ _ hvol_pos.ne']
    have hcast : 8 * (N : ℝ) = ((K₀ : ℕ) : ℝ) := by
      dsimp only [K₀]
      push_cast
      ring
    rw [hcast, Nat.ceil_natCast]
  have hcomp_box : CompactSpace (boundingBox a b) := isCompact_iff_compactSpace.mp (hΩ_eq ▸ hΩ_comp)
  have hne_box : Nonempty (boundingBox a b) :=
    ⟨⟨hΩ_int.some, hΩ_eq.subset (interior_subset hΩ_int.some_mem)⟩⟩
  obtain ⟨P₀, hP₀⟩ := TopologicalSpace.exists_dense_seq (boundingBox a b)
  let P : ℕ → EuclideanSpace ℝ (Fin 3) := fun k ↦ (P₀ k).1
  have hP_box : boundingBox a b ⊆ closure (Set.range P) := fun x hx ↦ by
    have hx_cl : (⟨x, hx⟩ : boundingBox a b) ∈ closure (Set.range P₀) :=
      hP₀.closure_eq ▸ Set.mem_univ _
    have himg := image_closure_subset_closure_image continuous_subtype_val ⟨⟨x, hx⟩, hx_cl, rfl⟩
    rwa [← Set.range_comp] at himg
  obtain ⟨r, hr⟩ := tetrafreeQ_boundingBox_iter_termination hΩ_comp hΩ_int hΩ_reg hΩ_eq.subset n
    hP_box (by norm_num : (1 : ℝ) < θ) hK₀_pos (by positivity : 0 < ε)
  refine ⟨hΩ_comp, hΩ_int, hΩ_reg, hΩ_eq, hK₀_pos, hK₀_ceil, P, hP_box, r, fun r' hr' ↦ ?_⟩
  obtain ⟨hL, u, ν, Q, w, hu_opt, hu_kkt, hu_eq, hres_lt, h1_le, hle_dim, hle_L,
    hQ_box, hw_pos, hcond, hex⟩ := hr r' hr'
  exact ⟨hL, u, ν, Q, w, h1_le, hle_dim, hle_L, hQ_box, hw_pos, hcond,
    hu_opt, hu_kkt, hu_eq, hres_lt, fun p hp ↦ (hex p hp).symm⟩

end Witnesses

end

end Papers.arxiv_2211_16620

end

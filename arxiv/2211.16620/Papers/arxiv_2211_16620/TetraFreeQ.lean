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

public import PaperLib.Analysis.ConvexPolyhedronSobolev.FacetGaussGreen
public import PaperLib.NumericalAnalysis.Approximation.Wilhelmsen
public import PaperLib.Optimization.Conic.NonnegativeLeastSquares
import PaperLib.Optimization.Conic.SparseNNLS
public import Papers.arxiv_2211_16620.ChebyshevMoments
public import Papers.arxiv_2211_16620.FaceQuadrature
public import TauCeti.Analysis.BoundedVariation.ReducedBoundary

import PaperLib.AlgebraicGeometry.Variety.AffineZariski
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.InnerProductSpace.ProdL2
import TauCeti.Analysis.BoundedVariation.Convex
import TauCeti.Analysis.BoundedVariation.Submodularity
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# TetraFreeQ: Core Moment Reduction, Wilhelmsen Existence, and NNLS Quadrature

Core formalization of Sections 1--2.2 of `polyhedra_APNUM.tex`
(`arXiv:2211.16620v1`) under standard Lean axioms: conditioning of positive quadrature rules,
trivariate polynomial spaces on domains $\Omega \subset \mathbb{R}^3$, Gauss--Green moment
reduction without tetrahedralization on bounded convex polyhedra, bounded sets of finite perimeter,
and polyhedral cavity/union combinations, Wilhelmsen's theorem from dense sequences, and NNLS
sparse KKT moment-matching. Companion modules `Papers/arxiv-2211.16620/TetrahedralComparison.lean`
and `Papers/arxiv-2211.16620/PolyhedralWitnesses.lean` (exported via `Papers/arxiv-2211.16620.lean`)
cover Remark 2.2's Stroud tetrahedral comparison / Carathéodory--Tchakaloff compression and
Section 3 analytical definitions and concrete 3D polyhedral witnesses.

## Main declarations

* Conditioning & polynomial spaces: `quadConditioning`, `one_le_quadConditioning`,
  `quadConditioning_eq_one_of_nonneg`, `quadConditioning_eq_one_of_pos`,
  `quadConditioning_witness_nonpos`, `polyRestrict`, `polyDomainMap`, `polyDomainSubmodule`,
  `polyDomainEquiv`, `finrank_polyDomainSubmodule`, `contDiff_eval_mvPoly_fin3`,
  `continuous_eval_mvPoly_fin3`.
* Moment reduction without tetrahedralization: `chebyshevMoments`, `card_multiIndex3_eq`,
  `isCompact_closedPolyhedron_of_bounded_nonempty`, `ae_eq_volume_openPolyhedron_closedPolyhedron`,
  `closure_interior_closedPolyhedron_eq`, `setIntegral_closedPolyhedron_trace_fderiv`,
  `setIntegral_closedPolyhedron_fderiv_apply`,
  `integral_closedPolyhedron_prodChebyshev_eq_face_sum`,
  `integral_closedPolyhedron_prodChebyshev_eq_face_quadrature`,
  `bv_setIntegral_trace_fderiv`, `bv_setIntegral_fderiv_apply`, `bv_integral_prodChebyshev`,
  `bv_integral_prodChebyshev_eq_face_quadrature`, `cavityPolyhedron_regular`,
  `iUnionPolyhedron_regular`, `integral_diff_closedPolyhedron_prodChebyshev_eq_face_quadrature`,
  `integral_iUnion_closedPolyhedron_prodChebyshev_eq_face_quadrature`.
* Wilhelmsen & NNLS moment-matching: `domainMeasure`, `isOpenPosMeasure_domainMeasure`,
  `isFiniteMeasure_domainMeasure`, `domainIntegralLinear`, `polyDomainIntegral`,
  `exact_of_eq_chebyshevMoments`, `exists_tetrafreeQ_quadrature_of_dense`,
  `exists_tetrafreeQ_quadrature`, `chebyshevVandermonde`,
  `exists_nnls_kkt_of_tchakaloffPrefix`, `exists_nnls_quadrature_of_tchakaloffPrefix`,
  `tetrafreeQ_convexPolyhedron`, `tetrafreeQ_diff_convexPolyhedron`,
  `tetrafreeQ_iUnion_convexPolyhedron`, `tetrafreeQ_bvDomain`.

## Source correspondence

`polyhedra_APNUM.tex` (`arXiv:2211.16620v1`):
* Section 1 Eq. `(qformula)` (lines 153--194): `quadConditioning`,
  `quadConditioning_eq_one_of_nonneg`, `polyDomainSubmodule`, `finrank_polyDomainSubmodule`.
* Section 2.1 Eqs. `(moms)`, `(mc1)`, `(mc2)`, `(mc6)` (lines 232--304):
  `setIntegral_closedPolyhedron_trace_fderiv`,
  `integral_closedPolyhedron_prodChebyshev_eq_face_sum`,
  `integral_closedPolyhedron_prodChebyshev_eq_face_quadrature`, `bv_setIntegral_trace_fderiv`,
  `bv_integral_prodChebyshev`, `bv_integral_prodChebyshev_eq_face_quadrature`,
  `integral_diff_closedPolyhedron_prodChebyshev_eq_face_quadrature`,
  `integral_iUnion_closedPolyhedron_prodChebyshev_eq_face_quadrature`.
* Section 2.2 Wilhelmsen & NNLS (lines 207--227, 318--372): `isOpenPosMeasure_domainMeasure`,
  `exists_tetrafreeQ_quadrature_of_dense`, `exists_tetrafreeQ_quadrature`,
  `chebyshevVandermonde`, `exists_nnls_kkt_of_tchakaloffPrefix`,
  `exists_nnls_quadrature_of_tchakaloffPrefix`, `tetrafreeQ_convexPolyhedron`,
  `tetrafreeQ_diff_convexPolyhedron`, `iUnionPolyhedron_regular`,
  `tetrafreeQ_iUnion_convexPolyhedron`, `tetrafreeQ_bvDomain`.

## Formalization notes

None in this module; see `Papers/arxiv-2211.16620/README.md` (`## Formalization Notes`) and
`Papers/arxiv-2211.16620/Errata.lean` for Section 2.1 Eq. `(mc3)`, lines 261--270
(preceding Eq. `(mc5)`), and Remark 2.1.
-/

@[expose] public section

namespace Papers.arxiv_2211_16620

open Bornology EuclideanGeometry Filter MeasureTheory Metric Module Set TauCeti TopologicalSpace
open scoped ENNReal Matrix RealInnerProductSpace Topology

noncomputable section

/-- Every trivariate polynomial evaluates to a `C¹` function on `EuclideanSpace ℝ (Fin 3)`. -/
theorem contDiff_eval_mvPoly_fin3 (p : MvPolynomial (Fin 3) ℝ) :
    ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 3) ↦ MvPolynomial.eval x.ofLp p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa using contDiff_const
  | add p q hp hq => simpa [map_add] using hp.add hq
  | mul_X p j hp =>
    have hproj : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 3) ↦ x j) :=
      (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) j).contDiff
    simpa [map_mul, MvPolynomial.eval_X] using hp.mul hproj

/-- Every trivariate polynomial evaluates to a continuous function on `EuclideanSpace ℝ (Fin 3)`. -/
theorem continuous_eval_mvPoly_fin3 (p : MvPolynomial (Fin 3) ℝ) :
    Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦ MvPolynomial.eval x.ofLp p) :=
  (contDiff_eval_mvPoly_fin3 p).continuous

/-! ### 1. Quadrature Conditioning and Domain Polynomial Subspaces -/

section ConditioningAndPolySpace

/-- Conditioning index `∑ |w_j| / |∑ w_j|` of a finite quadrature rule with weights `w`
(totalized to `0` if `∑ w_j = 0`). -/
def quadConditioning {ν : ℕ} (w : Fin ν → ℝ) : ℝ :=
  (∑ j : Fin ν, |w j|) / |∑ j : Fin ν, w j|

theorem quadConditioning_def {ν : ℕ} (w : Fin ν → ℝ) :
    quadConditioning w = (∑ j : Fin ν, |w j|) / |∑ j : Fin ν, w j| := rfl

/-- Conditioning index is at least `1` whenever the weights have nonzero sum. -/
theorem one_le_quadConditioning {ν : ℕ} {w : Fin ν → ℝ} (hsum : ∑ j : Fin ν, w j ≠ 0) :
    1 ≤ quadConditioning w := by
  rw [quadConditioning_def, one_le_div (abs_pos.mpr hsum)]
  exact Finset.abs_sum_le_sum_abs w Finset.univ

/-- Any rule with nonnegative weights and strictly positive weight sum has conditioning `1`. -/
theorem quadConditioning_eq_one_of_nonneg {ν : ℕ} {w : Fin ν → ℝ} (hw : ∀ j, 0 ≤ w j)
    (hsum : 0 < ∑ j : Fin ν, w j) : quadConditioning w = 1 := by
  rw [quadConditioning_def, Finset.sum_congr rfl (fun j _ ↦ abs_of_nonneg (hw j)),
    abs_of_pos hsum, div_self hsum.ne']

/-- Any nonempty rule with strictly positive weights has optimal conditioning index `1`. -/
theorem quadConditioning_eq_one_of_pos {ν : ℕ} (hν : 0 < ν) {w : Fin ν → ℝ}
    (hw : ∀ j, 0 < w j) : quadConditioning w = 1 := by
  have : Nonempty (Fin ν) := ⟨⟨0, hν⟩⟩
  exact quadConditioning_eq_one_of_nonneg (fun j ↦ (hw j).le)
    (Finset.sum_pos (fun j _ ↦ hw j) Finset.univ_nonempty)

/-- Negative-weight conditioning contrast: `(1, -1/2)` has conditioning index `3 > 1`. -/
theorem quadConditioning_witness_nonpos :
    quadConditioning (![1, -1 / 2] : Fin 2 → ℝ) = 3 ∧
      1 < quadConditioning (![1, -1 / 2] : Fin 2 → ℝ) := by
  have hval : quadConditioning (![1, -1 / 2] : Fin 2 → ℝ) = 3 := by
    rw [quadConditioning_def, Fin.sum_univ_two, Fin.sum_univ_two]; norm_num
  exact ⟨hval, by linarith⟩

/-- Restriction of a trivariate polynomial to `Ω ⊆ ℝ^3` as a continuous function. -/
def polyRestrict (Ω : Set (EuclideanSpace ℝ (Fin 3))) (p : MvPolynomial (Fin 3) ℝ) : C(Ω, ℝ) :=
  ⟨fun x : Ω ↦ MvPolynomial.eval x.1.ofLp p,
    (continuous_eval_mvPoly_fin3 p).comp continuous_subtype_val⟩

@[simp, grind =]
theorem polyRestrict_apply (Ω : Set (EuclideanSpace ℝ (Fin 3))) (p : MvPolynomial (Fin 3) ℝ)
    (x : Ω) : polyRestrict Ω p x = MvPolynomial.eval x.1.ofLp p := rfl

@[simp]
theorem polyRestrict_one (Ω : Set (EuclideanSpace ℝ (Fin 3))) : polyRestrict Ω 1 = 1 := by
  ext x; simp

/-- Every function in `TauCeti.polynomialsDegLE (Fin 3) n` is continuous on `ℝ^3`. -/
theorem continuous_of_mem_polynomialsDegLE {n : ℕ} {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : f ∈ TauCeti.polynomialsDegLE (Fin 3) n) : Continuous f := by
  obtain ⟨p, _, hp⟩ := (TauCeti.mem_polynomialsDegLE_iff (Fin 3)).mp hf
  have hfn : f = fun x : EuclideanSpace ℝ (Fin 3) ↦ MvPolynomial.eval x.ofLp p :=
    funext fun x ↦ by rw [← hp, TauCeti.polynomialEvalₗ_apply]
  exact hfn ▸ continuous_eval_mvPoly_fin3 p

/-- Linear restriction map from `TauCeti.polynomialsDegLE (Fin 3) n` into `C(Ω, ℝ)`. -/
def polyDomainMap (Ω : Set (EuclideanSpace ℝ (Fin 3))) (n : ℕ) :
    TauCeti.polynomialsDegLE (Fin 3) n →ₗ[ℝ] C(Ω, ℝ) where
  toFun f := ⟨fun x : Ω ↦ f.1 x.1,
    (continuous_of_mem_polynomialsDegLE f.2).comp continuous_subtype_val⟩
  map_add' _ _ := by ext x; rfl
  map_smul' _ _ := by ext x; rfl

@[simp, grind =]
theorem polyDomainMap_apply (Ω : Set (EuclideanSpace ℝ (Fin 3))) (n : ℕ)
    (f : TauCeti.polynomialsDegLE (Fin 3) n) (x : Ω) : polyDomainMap Ω n f x = f.1 x.1 := rfl

/-- Subspace of degree-`≤ n` trivariate polynomial functions restricted to `Ω`. -/
def polyDomainSubmodule (Ω : Set (EuclideanSpace ℝ (Fin 3))) (n : ℕ) : Submodule ℝ C(Ω, ℝ) :=
  LinearMap.range (polyDomainMap Ω n)

theorem polyDomainSubmodule_def (Ω : Set (EuclideanSpace ℝ (Fin 3))) (n : ℕ) :
    polyDomainSubmodule Ω n = LinearMap.range (polyDomainMap Ω n) := rfl

@[simp, grind =]
theorem mem_polyDomainSubmodule_iff {Ω : Set (EuclideanSpace ℝ (Fin 3))} {n : ℕ} {g : C(Ω, ℝ)} :
    g ∈ polyDomainSubmodule Ω n ↔
      ∃ f ∈ TauCeti.polynomialsDegLE (Fin 3) n, ∀ x : Ω, g x = f x.1 := by
  rw [polyDomainSubmodule_def, LinearMap.mem_range]
  exact ⟨fun ⟨f, hf⟩ ↦ ⟨f.1, f.2, fun x ↦ by rw [← hf]; rfl⟩,
    fun ⟨f, hf, hfg⟩ ↦ ⟨⟨f, hf⟩, by ext x; exact (hfg x).symm⟩⟩

theorem mem_polyDomainSubmodule_iff_mvPolynomial {Ω : Set (EuclideanSpace ℝ (Fin 3))} {n : ℕ}
    {g : C(Ω, ℝ)} :
    g ∈ polyDomainSubmodule Ω n ↔
      ∃ p : MvPolynomial (Fin 3) ℝ, p.totalDegree ≤ n ∧
        ∀ x : Ω, g x = MvPolynomial.eval x.1.ofLp p := by
  rw [mem_polyDomainSubmodule_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨f, hf, hfg⟩
    obtain ⟨p, hp, hpe⟩ := (TauCeti.mem_polynomialsDegLE_iff (Fin 3)).mp hf
    exact ⟨p, hp, fun x ↦ by rw [hfg x, ← hpe, TauCeti.polynomialEvalₗ_apply]⟩
  · rintro ⟨p, hp, hpg⟩
    refine ⟨TauCeti.polynomialEvalₗ (Fin 3) p,
      (TauCeti.polynomialEvalₗ_mem_polynomialsDegLE_iff (Fin 3) n p).mpr hp,
      fun x ↦ by rw [hpg x, TauCeti.polynomialEvalₗ_apply]⟩

theorem polyRestrict_mem_polyDomainSubmodule {Ω : Set (EuclideanSpace ℝ (Fin 3))} {n : ℕ}
    {p : MvPolynomial (Fin 3) ℝ} (hp : p.totalDegree ≤ n) :
    polyRestrict Ω p ∈ polyDomainSubmodule Ω n :=
  mem_polyDomainSubmodule_iff_mvPolynomial.mpr ⟨p, hp, fun _ ↦ rfl⟩

theorem one_mem_polyDomainSubmodule (Ω : Set (EuclideanSpace ℝ (Fin 3))) (n : ℕ) :
    (1 : C(Ω, ℝ)) ∈ polyDomainSubmodule Ω n := by
  simpa using polyRestrict_mem_polyDomainSubmodule (Ω := Ω) (n := n) (p := 1) (by simp)

scoped instance instFiniteDimensional_polyDomainSubmodule (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (n : ℕ) : FiniteDimensional ℝ (polyDomainSubmodule Ω n) := by
  rw [polyDomainSubmodule_def]; infer_instance

/-- On any domain `Ω ⊆ ℝ^3` with nonempty interior, restriction of degree-`≤ n` polynomials
is injective. -/
theorem injective_polyDomainMap {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : (interior Ω).Nonempty)
    (n : ℕ) : Function.Injective (polyDomainMap Ω n) := by
  intro f₁ f₂ hfeq
  obtain ⟨p₁, _, hp₁⟩ := (TauCeti.mem_polynomialsDegLE_iff (Fin 3)).mp f₁.2
  obtain ⟨p₂, _, hp₂⟩ := (TauCeti.mem_polynomialsDegLE_iff (Fin 3)).mp f₂.2
  let e : EuclideanSpace ℝ (Fin 3) ≃ₜ (Fin 3 → ℝ) :=
    (EuclideanSpace.equiv (Fin 3) ℝ).toHomeomorph
  have hint : (interior (e '' Ω)).Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hΩ
    exact ⟨e x₀, (e.image_interior Ω) ▸ ⟨x₀, hx₀, rfl⟩⟩
  have hagree : ∀ u ∈ e '' Ω, MvPolynomial.eval u p₁ = MvPolynomial.eval u p₂ := by
    rintro u ⟨x, hx, rfl⟩
    have hpt := congrArg (fun g : C(Ω, ℝ) ↦ g ⟨x, hx⟩) hfeq
    change f₁.1 x = f₂.1 x at hpt
    rw [← hp₁, ← hp₂, TauCeti.polynomialEvalₗ_apply, TauCeti.polynomialEvalₗ_apply] at hpt
    exact hpt
  exact Subtype.ext (by
    rw [← hp₁, ← hp₂, MvPolynomial.eval_eq_of_eq_on_nonempty_interior hint hagree])

/-- Linear isomorphism between `TauCeti.polynomialsDegLE (Fin 3) n` and `polyDomainSubmodule Ω n`
when `Ω` has nonempty interior. -/
def polyDomainEquiv {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : (interior Ω).Nonempty) (n : ℕ) :
    TauCeti.polynomialsDegLE (Fin 3) n ≃ₗ[ℝ] polyDomainSubmodule Ω n :=
  LinearEquiv.ofInjective (polyDomainMap Ω n) (injective_polyDomainMap hΩ n)

/-- Dimension formula `dim ℝ P_n^3(Ω) = (n + 1)(n + 2)(n + 3)/6` for any domain `Ω ⊆ ℝ^3`
with nonempty interior. -/
theorem finrank_polyDomainSubmodule {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : (interior Ω).Nonempty) (n : ℕ) :
    Module.finrank ℝ (polyDomainSubmodule Ω n) = (n + 1) * (n + 2) * (n + 3) / 6 := by
  rw [← (polyDomainEquiv hΩ n).finrank_eq, finrank_polynomialsDegLE_fin_three]

end ConditioningAndPolySpace

/-! ### 2. Chebyshev Moments and Gauss--Green Moment Reduction Without Tetrahedralization -/

section MomentReduction

/-- Scoped `Fintype` instance on bounded-degree trivariate multi-indices `MultiIndex3 n`. -/
scoped instance instFintypeMultiIndex3 (n : ℕ) : Fintype (MultiIndex3 n) :=
  Fintype.ofFinite (MultiIndex3 n)

theorem card_multiIndex3_eq (n : ℕ) :
    Fintype.card (MultiIndex3 n) = (n + 1) * (n + 2) * (n + 3) / 6 := by
  let _ := instFintypeMultiIndex3 n
  rw [← Module.finrank_eq_card_basis (prodChebyshevBasis (a := 0) (b := 1) (fun _ ↦ zero_ne_one) n),
    finrank_restrictTotalDegree_fin_three]

/-- Exact scaled Chebyshev moment vector `γ_α = ∫_Ω T̃_{α₀} T̃_{α₁} T̃_{α₂}` over `Ω ⊆ ℝ^3`. -/
def chebyshevMoments (Ω : Set (EuclideanSpace ℝ (Fin 3))) (a b : Fin 3 → ℝ) (n : ℕ) :
    EuclideanSpace ℝ (MultiIndex3 n) :=
  WithLp.toLp 2 fun α : MultiIndex3 n ↦
    ∫ x in Ω, MvPolynomial.eval x.ofLp (prodChebyshevPoly a b α.1)

theorem chebyshevMoments_def (Ω : Set (EuclideanSpace ℝ (Fin 3))) (a b : Fin 3 → ℝ) (n : ℕ) :
    chebyshevMoments Ω a b n =
      WithLp.toLp 2 fun α : MultiIndex3 n ↦
        ∫ x in Ω, MvPolynomial.eval x.ofLp (prodChebyshevPoly a b α.1) := rfl

@[simp, grind =]
theorem chebyshevMoments_apply (Ω : Set (EuclideanSpace ℝ (Fin 3))) (a b : Fin 3 → ℝ) (n : ℕ)
    (α : MultiIndex3 n) :
    chebyshevMoments Ω a b n α =
      ∫ x in Ω, MvPolynomial.eval x.ofLp (prodChebyshevPoly a b α.1) := rfl

private lemma trace_fderiv_smul_const {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {g : E → ℝ} (hg : ContDiff ℝ 1 g) (v x : E) :
    LinearMap.trace ℝ E (fderiv ℝ (fun y ↦ g y • v) x : E →ₗ[ℝ] E) = fderiv ℝ g x v := by
  let b := stdOrthonormalBasis ℝ E
  have hd : DifferentiableAt ℝ g x := hg.differentiable one_ne_zero x
  rw [fderiv_smul_const hd, LinearMap.trace_eq_sum_inner _ b]
  simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.smulRight_apply,
    real_inner_smul_right]
  have hcomm : ∑ i, fderiv ℝ g x (b i) * ⟪b i, v⟫ = ∑ i, ⟪b i, v⟫ * fderiv ℝ g x (b i) :=
    Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hlin : ∑ i, ⟪b i, v⟫ * fderiv ℝ g x (b i) = fderiv ℝ g x (∑ i, ⟪b i, v⟫ • b i) := by
    rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [map_smul, smul_eq_mul]
  rw [hcomm, hlin, b.sum_repr']

/-! #### 2A. Bounded Convex Polyhedra -/

section ConvexPolyhedronMoments

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {ι : Type*}

/-- For nonzero normals and nonempty open polyhedron, `closedPolyhedron ν c` is the closure of its
interior. -/
theorem closure_interior_closedPolyhedron_eq [Finite ι] {ν : ι → F} (hν : ∀ i, ν i ≠ 0)
    {c : ι → ℝ} (hne : (openPolyhedron ν c).Nonempty) :
    closure (interior (closedPolyhedron ν c)) = closedPolyhedron ν c := by
  rw [interior_closedPolyhedron hν c, closure_openPolyhedron_eq_closedPolyhedron hne]

variable [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

/-- For any finite half-space presentation whose open polyhedron is nonempty, `openPolyhedron ν c`
and `closedPolyhedron ν c` agree almost everywhere with respect to Lebesgue measure. -/
theorem ae_eq_volume_openPolyhedron_closedPolyhedron [Finite ι] {ν : ι → F} {c : ι → ℝ}
    (hne : (openPolyhedron ν c).Nonempty) :
    openPolyhedron ν c =ᵐ[volume] closedPolyhedron ν c := by
  have hsub : openPolyhedron ν c ⊆ closedPolyhedron ν c := fun _ hx i ↦ (hx i).le
  have hdiff : closedPolyhedron ν c \ openPolyhedron ν c = frontier (openPolyhedron ν c) := by
    rw [(isOpen_openPolyhedron ν c).frontier_eq, closure_openPolyhedron_eq_closedPolyhedron hne]
  have hnull : volume (closedPolyhedron ν c \ openPolyhedron ν c) = 0 := by
    rw [hdiff]; exact (convex_openPolyhedron ν c).addHaar_frontier volume
  exact ae_eq_set.mpr ⟨by rw [sdiff_eq_empty.mpr hsub, measure_empty], hnull⟩

/-- Divergence theorem on a bounded nonempty closed convex polyhedron for any `C¹` vector field. -/
theorem setIntegral_closedPolyhedron_trace_fderiv [Fintype ι] {ν : ι → F} (hν : ∀ i, ‖ν i‖ = 1)
    (hdist : Pairwise fun i j ↦ ν i ≠ ν j) (c : ι → ℝ)
    (hbdd : IsBounded (openPolyhedron ν c)) (hne : (openPolyhedron ν c).Nonempty)
    {Φ : F → F} (hΦ : ContDiff ℝ 1 Φ) :
    ∫ x in closedPolyhedron ν c, LinearMap.trace ℝ F (fderiv ℝ Φ x : F →ₗ[ℝ] F) =
      ∑ i : ι, ∫ x in polyhedronFacet ν c i, ⟪Φ x, ν i⟫ ∂μHE[finrank ℝ F - 1] := by
  rw [← setIntegral_congr_set (ae_eq_volume_openPolyhedron_closedPolyhedron hne)]
  exact setIntegral_openPolyhedron_trace_fderiv hν hdist c hbdd hΦ

/-- Scalar directional divergence formula on a bounded nonempty closed convex polyhedron. -/
theorem setIntegral_closedPolyhedron_fderiv_apply [Fintype ι] {ν : ι → F} (hν : ∀ i, ‖ν i‖ = 1)
    (hdist : Pairwise fun i j ↦ ν i ≠ ν j) (c : ι → ℝ)
    (hbdd : IsBounded (openPolyhedron ν c)) (hne : (openPolyhedron ν c).Nonempty)
    {g : F → ℝ} (hg : ContDiff ℝ 1 g) (v : F) :
    ∫ x in closedPolyhedron ν c, fderiv ℝ g x v =
      ∑ i : ι, ⟪v, ν i⟫ * ∫ x in polyhedronFacet ν c i, g x ∂μHE[finrank ℝ F - 1] := by
  rw [← setIntegral_congr_set (ae_eq_volume_openPolyhedron_closedPolyhedron hne)]
  exact setIntegral_openPolyhedron_fderiv_apply hν hdist c hbdd hg v

/-- Exact boundary facet formula for scaled Chebyshev moments on any bounded nonempty 3D convex
polyhedron without tetrahedralization. -/
theorem integral_closedPolyhedron_prodChebyshev_eq_face_sum [Fintype ι]
    {ν : ι → EuclideanSpace ℝ (Fin 3)} (hν : ∀ i, ‖ν i‖ = 1)
    (hdist : Pairwise fun i j ↦ ν i ≠ ν j) (c : ι → ℝ)
    (hbdd : IsBounded (openPolyhedron ν c)) (hne : (openPolyhedron ν c).Nonempty)
    (a b : Fin 3 → ℝ) (hab0 : a 0 ≠ b 0) (α : Fin 3 → ℕ) :
    ∫ x in closedPolyhedron ν c, MvPolynomial.eval x.ofLp (prodChebyshevPoly a b α) =
      ∑ i : ι, (ν i 0) * ∫ x in polyhedronFacet ν c i,
        MvPolynomial.eval x.ofLp (prodChebyshevAntideriv a b α) ∂μHE[2] := by
  have h1 := setIntegral_closedPolyhedron_fderiv_apply hν hdist c hbdd hne
    (contDiff_eval_prodChebyshevAntideriv a b α) (EuclideanSpace.single 0 (1 : ℝ))
  have hfin : finrank ℝ (EuclideanSpace ℝ (Fin 3)) - 1 = 2 := by
    rw [finrank_euclideanSpace_fin]
  simp_rw [fderiv_eval_prodChebyshevAntideriv_e0 a b hab0 α,
    EuclideanSpace.inner_single_left, map_one, one_mul, hfin] at h1
  exact h1

/-- TetraFreeQ moment-reduction theorem on a bounded nonempty 3D convex polyhedron with polygonal
facets, expressing all scaled Chebyshev moments up to degree `n` purely via positive face
interior quadratures of degree `n + 1`. -/
theorem integral_closedPolyhedron_prodChebyshev_eq_face_quadrature [Fintype ι]
    {ν : ι → EuclideanSpace ℝ (Fin 3)} (hν : ∀ i, ‖ν i‖ = 1)
    (hdist : Pairwise fun i j ↦ ν i ≠ ν j) (c : ι → ℝ)
    (hbdd : IsBounded (openPolyhedron ν c)) (hne : (openPolyhedron ν c).Nonempty)
    {m : ι → ℕ} [∀ i, NeZero (m i)]
    (poly : ∀ i, Polygon (EuclideanSpace ℝ (Fin 2)) (m i)) (hsim : ∀ i, (poly i).IsSimple ℝ)
    (hface : ∀ i, polyhedronFacet ν c i =ᵐ[μHE[2]]
      (faceRototranslation (hν i) (c i)).symm '' (planeEmbed3 '' (poly i).enclosedRegion))
    (a b : Fin 3 → ℝ) (hab0 : a 0 ≠ b 0) (n : ℕ) :
    ∃ (ν_f : ι → ℕ) (nodes : ∀ i : ι, Fin (ν_f i) → EuclideanSpace ℝ (Fin 3))
      (weights : ∀ i : ι, Fin (ν_f i) → ℝ),
      (∀ i, 1 ≤ ν_f i) ∧
      (∀ i j, nodes i j ∈
        (faceRototranslation (hν i) (c i)).symm '' (planeEmbed3 '' (poly i).openEnclosedRegion)) ∧
      (∀ i j, 0 < weights i j) ∧
      ∀ α : MultiIndex3 n,
        ∫ x in closedPolyhedron ν c, MvPolynomial.eval x.ofLp (prodChebyshevPoly a b α.1) =
          ∑ i : ι, (ν i 0) * ∑ j : Fin (ν_f i), weights i j *
            MvPolynomial.eval (nodes i j).ofLp (prodChebyshevAntideriv a b α.1) := by
  classical
  have hq : ∀ i : ι, ∃ (νi : ℕ) (ni : Fin νi → EuclideanSpace ℝ (Fin 3)) (wi : Fin νi → ℝ),
      1 ≤ νi ∧ (∀ j, ni j ∈ (faceRototranslation (hν i) (c i)).symm ''
        (planeEmbed3 '' (poly i).openEnclosedRegion)) ∧ (∀ j, 0 < wi j) ∧
      ∀ p : MvPolynomial (Fin 3) ℝ, p.totalDegree ≤ n + 1 →
        ∫ x in (faceRototranslation (hν i) (c i)).symm ''
            (planeEmbed3 '' (poly i).enclosedRegion), MvPolynomial.eval x.ofLp p ∂μHE[2] =
          ∑ j : Fin νi, wi j * MvPolynomial.eval (ni j).ofLp p := fun i ↦
    exists_face_interior_quadrature_deg_succ (hν i) (c i) (poly i) (hsim i) n
  choose ν_f nodes weights h1 hmem hpos hex using hq
  refine ⟨ν_f, nodes, weights, h1, hmem, hpos, fun α ↦ ?_⟩
  rw [integral_closedPolyhedron_prodChebyshev_eq_face_sum hν hdist c hbdd hne a b hab0 α.1]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [setIntegral_congr_set (hface i), hex i (prodChebyshevAntideriv a b α.1)
    ((totalDegree_prodChebyshevAntideriv_le a b α.1).trans (Nat.add_le_add_right α.2 1))]

end ConvexPolyhedronMoments

/-! #### 2B. General Bounded Sets of Finite Perimeter (BV Gauss--Green) -/

section BoundedVariationMoments

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Any null-measurable set has locally integrable indicator on the whole space. -/
theorem locallyIntegrableOn_indicator_of_nullMeasurable {s : Set E}
    (hs : NullMeasurableSet s volume) :
    LocallyIntegrableOn (s.indicator (1 : E → ℝ)) (⊤ : Opens E) volume :=
  locallyIntegrableOn_indicator_const (hs.mono Measure.restrict_le_self) 1

/-- Finite global perimeter implies local finiteness of total variation on every compact set. -/
theorem totalVariationOn_lt_top_of_perimeter_lt_top {s : Set E}
    (hs : TauCeti.perimeter volume (⊤ : Opens E) s < ⊤) :
    ∀ K : Set E, IsCompact K → K ⊆ ((⊤ : Opens E) : Set E) →
      ∃ U : Opens E, K ⊆ (U : Set E) ∧ TauCeti.totalVariationOn volume U (s.indicator 1) ≠ ⊤ :=
  fun _ _ hK ↦ ⟨⊤, hK, by rw [← TauCeti.perimeter_def]; exact hs.ne⟩

/-- **BV Gauss--Green divergence theorem without compact support** on any bounded null-measurable
finite-perimeter set `s ⊆ E` for any `C¹` vector field `Φ : E → E`. -/
theorem bv_setIntegral_trace_fderiv {s : Set E} (hs_meas : NullMeasurableSet s volume)
    (hs_bdd : IsBounded s) (hs_per : TauCeti.perimeter volume (⊤ : Opens E) s < ⊤)
    {Φ : E → E} (hΦ : ContDiff ℝ 1 Φ) :
    ∫ x in s, LinearMap.trace ℝ E (fderiv ℝ Φ x : E →ₗ[ℝ] E) =
      ∫ y : (⊤ : Opens E), ⟪Φ y.1, TauCeti.outerNormal volume ⊤ s y.1⟫
        ∂TauCeti.variationMeasure volume ⊤ (s.indicator 1) := by
  obtain ⟨χ, hχ, -, hχ1, hχc, -⟩ :=
    hs_bdd.isCompact_closure.exists_contDiff_cutoff_eventuallyEq_one isOpen_univ (subset_univ _)
  let Ψ : E → E := fun x ↦ χ x • Φ x
  have hgg := TauCeti.integral_trace_fderiv_mul_indicator_eq_integral_inner_outerNormal
    (locallyIntegrableOn_indicator_of_nullMeasurable hs_meas)
    (totalVariationOn_lt_top_of_perimeter_lt_top hs_per) ((hχ.of_le (by simp)).smul hΦ)
    hχc.smul_right (subset_univ _)
  change ∫ x, LinearMap.trace ℝ E (fderiv ℝ Ψ x : E →ₗ[ℝ] E) * s.indicator 1 x =
    ∫ y : (⊤ : Opens E), ⟪Ψ y.1, TauCeti.outerNormal volume ⊤ s y.1⟫
      ∂TauCeti.variationMeasure volume ⊤ (s.indicator 1) at hgg
  have hlhs_ind : (fun x ↦ LinearMap.trace ℝ E (fderiv ℝ Ψ x : E →ₗ[ℝ] E) * s.indicator 1 x) =
      s.indicator (fun x ↦ LinearMap.trace ℝ E (fderiv ℝ Ψ x : E →ₗ[ℝ] E)) := by
    ext x; by_cases hx : x ∈ s <;> simp [hx]
  have hlhs : ∫ x, LinearMap.trace ℝ E (fderiv ℝ Ψ x : E →ₗ[ℝ] E) * s.indicator 1 x =
      ∫ x in s, LinearMap.trace ℝ E (fderiv ℝ Φ x : E →ₗ[ℝ] E) := by
    rw [hlhs_ind, integral_indicator₀ hs_meas]
    refine setIntegral_congr_fun₀ hs_meas fun x hx ↦ ?_
    have hev : Ψ =ᶠ[𝓝 x] Φ := by
      filter_upwards [hχ1 x (subset_closure hx)] with y hy; simp [Ψ, hy]
    rw [hev.fderiv_eq]
  have hrhs : ∫ y : (⊤ : Opens E), ⟪Ψ y.1, TauCeti.outerNormal volume ⊤ s y.1⟫
        ∂TauCeti.variationMeasure volume ⊤ (s.indicator 1) =
      ∫ y : (⊤ : Opens E), ⟪Φ y.1, TauCeti.outerNormal volume ⊤ s y.1⟫
        ∂TauCeti.variationMeasure volume ⊤ (s.indicator 1) := by
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.ae_mem_reducedBoundary
      (μ := (volume : Measure E)) (Ω := (⊤ : Opens E)) (s := s)] with y hy
    have h1 : χ y.1 = 1 :=
      (hχ1 y.1 (frontier_subset_closure (TauCeti.reducedBoundary_subset_frontier hy))).self_of_nhds
    simp [Ψ, h1]
  rw [← hlhs, hgg, hrhs]

/-- Scalar directional BV Gauss--Green formula on any bounded null-measurable finite-perimeter
set `s ⊆ E` for any `C¹` scalar function `g : E → ℝ` and direction `v : E`. -/
theorem bv_setIntegral_fderiv_apply {s : Set E} (hs_meas : NullMeasurableSet s volume)
    (hs_bdd : IsBounded s) (hs_per : TauCeti.perimeter volume (⊤ : Opens E) s < ⊤)
    {g : E → ℝ} (hg : ContDiff ℝ 1 g) (v : E) :
    ∫ x in s, fderiv ℝ g x v =
      ∫ y : (⊤ : Opens E), g y.1 * ⟪v, TauCeti.outerNormal volume ⊤ s y.1⟫
        ∂TauCeti.variationMeasure volume ⊤ (s.indicator 1) := by
  have hgg := bv_setIntegral_trace_fderiv hs_meas hs_bdd hs_per (hg.smul contDiff_const)
    (Φ := fun x ↦ g x • v)
  simp_rw [trace_fderiv_smul_const hg v, real_inner_smul_left] at hgg; exact hgg

/-- BV Chebyshev moment reduction on any bounded null-measurable finite-perimeter set in `ℝ^3`. -/
theorem bv_integral_prodChebyshev {s : Set (EuclideanSpace ℝ (Fin 3))}
    (hs_meas : NullMeasurableSet s volume) (hs_bdd : IsBounded s)
    (hs_per : TauCeti.perimeter volume (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) s < ⊤)
    (a b : Fin 3 → ℝ) (hab0 : a 0 ≠ b 0) (α : Fin 3 → ℕ) :
    ∫ x in s, MvPolynomial.eval x.ofLp (prodChebyshevPoly a b α) =
      ∫ y : (⊤ : Opens (EuclideanSpace ℝ (Fin 3))),
        MvPolynomial.eval y.1.ofLp (prodChebyshevAntideriv a b α) *
          (TauCeti.outerNormal volume ⊤ s y.1) 0
        ∂TauCeti.variationMeasure volume ⊤ (s.indicator 1) := by
  have h1 := bv_setIntegral_fderiv_apply hs_meas hs_bdd hs_per
    (contDiff_eval_prodChebyshevAntideriv a b α) (EuclideanSpace.single 0 (1 : ℝ))
  simp_rw [fderiv_eval_prodChebyshevAntideriv_e0 a b hab0 α,
    EuclideanSpace.inner_single_left, map_one, one_mul] at h1
  exact h1

private lemma isCompact_enclosedRegion {m : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) m) :
    IsCompact poly.enclosedRegion := by
  let polyC : Polygon ℂ m := poly.map planeToComplexL2
  have hbdd : IsBounded poly.enclosedRegion := by
    rw [Polygon.enclosedRegion_eq_preimage_filledHull, show planeToComplexL2 ⁻¹'
        TauCeti.filledHull (polyC.boundary ℝ) =
        planeToComplexL2.symm '' TauCeti.filledHull (polyC.boundary ℝ) from
      Set.ext fun x ↦ ⟨fun hx ↦ ⟨planeToComplexL2 x, hx, planeToComplexL2.symm_apply_apply x⟩,
        fun ⟨z, hz, hzx⟩ ↦ hzx ▸ by simpa using hz⟩]
    exact planeToComplexL2.symm.lipschitzWith.isBounded_image
      (TauCeti.isBounded_filledHull.mpr polyC.isBounded_boundary)
  exact Metric.isCompact_of_isClosed_isBounded poly.isClosed_enclosedRegion hbdd

/-- When the pushed-forward BV variation measure of a bounded finite-perimeter domain `s ⊆ ℝ^3`
agrees with the sum of 2-Hausdorff restrictions on polygonal facets `(F_i, ν_i)`, all Chebyshev
moments up to degree `n` reduce unconditionally to positive face interior quadratures. -/
theorem bv_integral_prodChebyshev_eq_face_quadrature {ι : Type*} [Fintype ι]
    {s : Set (EuclideanSpace ℝ (Fin 3))} (hs_meas : NullMeasurableSet s volume)
    (hs_bdd : IsBounded s)
    (hs_per : TauCeti.perimeter volume (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) s < ⊤)
    {ν : ι → EuclideanSpace ℝ (Fin 3)} (hν : ∀ i, ‖ν i‖ = 1) (c : ι → ℝ)
    {m : ι → ℕ} [∀ i, NeZero (m i)]
    (poly : ∀ i, Polygon (EuclideanSpace ℝ (Fin 2)) (m i)) (hsim : ∀ i, (poly i).IsSimple ℝ)
    (hmeasure : (TauCeti.variationMeasure volume (⊤ : Opens (EuclideanSpace ℝ (Fin 3)))
        (s.indicator 1)).map Subtype.val =
      ∑ i : ι, (μHE[2]).restrict ((faceRototranslation (hν i) (c i)).symm ''
        (planeEmbed3 '' (poly i).enclosedRegion)))
    (hnormal : ∀ i, ∀ᵐ x ∂((μHE[2]).restrict ((faceRototranslation (hν i) (c i)).symm ''
        (planeEmbed3 '' (poly i).enclosedRegion))),
      TauCeti.outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) s x = ν i)
    (a b : Fin 3 → ℝ) (hab0 : a 0 ≠ b 0) (n : ℕ) :
    ∃ (ν_f : ι → ℕ) (nodes : ∀ i : ι, Fin (ν_f i) → EuclideanSpace ℝ (Fin 3))
      (weights : ∀ i : ι, Fin (ν_f i) → ℝ),
      (∀ i, 1 ≤ ν_f i) ∧
      (∀ i j, nodes i j ∈
        (faceRototranslation (hν i) (c i)).symm '' (planeEmbed3 '' (poly i).openEnclosedRegion)) ∧
      (∀ i j, 0 < weights i j) ∧
      ∀ α : MultiIndex3 n,
        ∫ x in s, MvPolynomial.eval x.ofLp (prodChebyshevPoly a b α.1) =
          ∑ i : ι, (ν i 0) * ∑ j : Fin (ν_f i), weights i j *
            MvPolynomial.eval (nodes i j).ofLp (prodChebyshevAntideriv a b α.1) := by
  classical
  let F : ι → Set (EuclideanSpace ℝ (Fin 3)) := fun i ↦
    (faceRototranslation (hν i) (c i)).symm '' (planeEmbed3 '' (poly i).enclosedRegion)
  have hF_comp : ∀ i, IsCompact (F i) := fun i ↦
    ((isCompact_enclosedRegion (poly i)).image planeEmbed3.continuous).image
      (faceRototranslation (hν i) (c i)).symm.continuous
  have hq : ∀ i : ι, ∃ (νi : ℕ) (ni : Fin νi → EuclideanSpace ℝ (Fin 3)) (wi : Fin νi → ℝ),
      1 ≤ νi ∧ (∀ j, ni j ∈ (faceRototranslation (hν i) (c i)).symm ''
        (planeEmbed3 '' (poly i).openEnclosedRegion)) ∧ (∀ j, 0 < wi j) ∧
      ∀ p : MvPolynomial (Fin 3) ℝ, p.totalDegree ≤ n + 1 →
        ∫ x in F i, MvPolynomial.eval x.ofLp p ∂μHE[2] =
          ∑ j : Fin νi, wi j * MvPolynomial.eval (ni j).ofLp p := fun i ↦
    exists_face_interior_quadrature_deg_succ (hν i) (c i) (poly i) (hsim i) n
  choose ν_f nodes weights h1 hmem hpos hex using hq
  refine ⟨ν_f, nodes, weights, h1, hmem, hpos, fun α ↦ ?_⟩
  rw [bv_integral_prodChebyshev hs_meas hs_bdd hs_per a b hab0 α.1]
  let g : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦
    MvPolynomial.eval x.ofLp (prodChebyshevAntideriv a b α.1) *
      (TauCeti.outerNormal volume ⊤ s x) 0
  have hemb : MeasurableEmbedding
      (Subtype.val : (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) → EuclideanSpace ℝ (Fin 3)) :=
    (⊤ : Opens (EuclideanSpace ℝ (Fin 3))).isOpen.isOpenEmbedding_subtypeVal.measurableEmbedding
  rw [← hemb.integral_map g, hmeasure]
  have hint : ∀ i ∈ Finset.univ, Integrable g ((μHE[2]).restrict (F i)) := fun i _ ↦ by
    have hcont : Continuous fun x : EuclideanSpace ℝ (Fin 3) ↦
        MvPolynomial.eval x.ofLp (prodChebyshevAntideriv a b α.1) * (ν i) 0 :=
      (contDiff_eval_prodChebyshevAntideriv a b α.1).continuous.mul continuous_const
    have hFi_sub : F i ⊆ {x : EuclideanSpace ℝ (Fin 3) | ⟪x, ν i⟫ = c i} := by
      rintro x ⟨_, ⟨y, _, rfl⟩, rfl⟩
      rw [← symm_image_faceRototranslation_planeEmbed3 (hν i) (c i)]
      exact ⟨y, Set.mem_univ y, rfl⟩
    have hint0 : Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦
        MvPolynomial.eval x.ofLp (prodChebyshevAntideriv a b α.1) * (ν i) 0)
        ((μHE[2]).restrict (F i)) := by
      change IntegrableOn _ (F i) μHE[2]
      rw [integrableOn_euclideanHausdorffMeasure_two_iff (hν i) (c i)
        (hF_comp i).isClosed.measurableSet hFi_sub]
      let ψ := fun y : EuclideanSpace ℝ (Fin 2) ↦
        (faceRototranslation (hν i) (c i)).symm (planeEmbed3 y)
      have hpre : {y : EuclideanSpace ℝ (Fin 2) | ψ y ∈ F i} = (poly i).enclosedRegion := by
        ext y; simp only [Set.mem_ofPred_eq, F, ψ, Set.mem_image]
        exact ⟨fun ⟨_, ⟨z, hz, rfl⟩, hzy⟩ ↦
          planeEmbed3.injective ((faceRototranslation (hν i) (c i)).symm.injective hzy) ▸ hz,
          fun hy ↦ ⟨planeEmbed3 y, ⟨y, hy, rfl⟩, rfl⟩⟩
      rw [hpre]
      exact (hcont.comp ((faceRototranslation (hν i) (c i)).symm.continuous.comp
        planeEmbed3.continuous)).continuousOn.integrableOn_compact
        (isCompact_enclosedRegion (poly i))
    refine hint0.congr ?_
    filter_upwards [hnormal i] with x hx; simp [g, hx]
  rw [integral_finsetSum_measure hint]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcongr : ∫ x in F i, g x ∂μHE[2] =
      ∫ x in F i, MvPolynomial.eval x.ofLp (prodChebyshevAntideriv a b α.1) * (ν i) 0 ∂μHE[2] :=
    integral_congr_ae ((hnormal i).mono fun x hx ↦ by simp [g, hx])
  rw [hcongr, integral_mul_const, mul_comm _ ((ν i) 0),
    hex i (prodChebyshevAntideriv a b α.1)
      ((totalDegree_prodChebyshevAntideriv_le a b α.1).trans (Nat.add_le_add_right α.2 1))]

end BoundedVariationMoments

/-! #### 2C. Unconditional Boolean-Combination Moment Reduction (Cavities and Unions) -/

section BooleanPolyhedronMoments

/-- Any closed polyhedron whose open interior is bounded and nonempty is compact. -/
theorem isCompact_closedPolyhedron_of_bounded_nonempty {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {ι : Type*} {ν : ι → F} {c : ι → ℝ}
    (hbdd : IsBounded (openPolyhedron ν c)) (hne : (openPolyhedron ν c).Nonempty) :
    IsCompact (closedPolyhedron ν c) := by
  rw [← closure_openPolyhedron_eq_closedPolyhedron hne]; exact hbdd.isCompact_closure

/-- Compactness, closure-of-interior regularity, and finite perimeter of a polyhedral cavity
domain `closedPolyhedron νK cK \ openPolyhedron νH cH`. -/
theorem cavityPolyhedron_regular {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] {ιK ιH : Type*}
    [Finite ιK] [Finite ιH] {νK : ιK → F} {νH : ιH → F} (hνH : ∀ j, νH j ≠ 0)
    {cK : ιK → ℝ} {cH : ιH → ℝ}
    (hbddK : IsBounded (openPolyhedron νK cK)) (hneK : (openPolyhedron νK cK).Nonempty)
    (hHK : closedPolyhedron νH cH ⊆ openPolyhedron νK cK) :
    let Ω : Set F := closedPolyhedron νK cK \ openPolyhedron νH cH
    IsCompact Ω ∧ closure (interior Ω) = Ω ∧ TauCeti.perimeter volume (⊤ : Opens F) Ω < ⊤ := by
  intro Ω
  have hcompK : IsCompact (closedPolyhedron νK cK) :=
    isCompact_closedPolyhedron_of_bounded_nonempty hbddK hneK
  have hcomp : IsCompact Ω := hcompK.diff (isOpen_openPolyhedron νH cH)
  have hreg : closure (interior Ω) = Ω := by
    refine Subset.antisymm (closure_minimal interior_subset hcomp.isClosed) fun x hx ↦ ?_
    rw [Metric.mem_closure_iff]
    intro ε hε
    by_cases hxH : x ∈ closedPolyhedron νH cH
    · obtain ⟨δ₁, hδ₁, hballK⟩ := Metric.isOpen_iff.mp (isOpen_openPolyhedron νK cK) x (hHK hxH)
      have hnotInt : ¬ ball x (min δ₁ ε) ⊆ closedPolyhedron νH cH := fun hsub ↦ hx.2 <| by
        rw [← interior_closedPolyhedron hνH cH]
        exact mem_interior.mpr ⟨ball x (min δ₁ ε), hsub, isOpen_ball,
          mem_ball_self (lt_min hδ₁ hε)⟩
      obtain ⟨y, hyB, hyH⟩ := Set.not_subset.mp hnotInt
      have hy_int : y ∈ interior Ω := mem_interior.mpr
        ⟨openPolyhedron νK cK \ closedPolyhedron νH cH,
          fun z hz ↦ ⟨fun i ↦ (hz.1 i).le, fun hzH ↦ hz.2 fun j ↦ (hzH j).le⟩,
          (isOpen_openPolyhedron νK cK).sdiff (isClosed_closedPolyhedron νH cH),
          ⟨hballK (mem_ball.mpr ((mem_ball.mp hyB).trans_le (min_le_left δ₁ ε))), hyH⟩⟩
      exact ⟨y, hy_int, dist_comm x y ▸ (mem_ball.mp hyB).trans_le (min_le_right δ₁ ε)⟩
    · obtain ⟨δ₁, hδ₁, hballHc⟩ :=
        Metric.isOpen_iff.mp (isClosed_closedPolyhedron νH cH).isOpen_compl x hxH
      have hxcl : x ∈ closure (openPolyhedron νK cK) := by
        rw [closure_openPolyhedron_eq_closedPolyhedron hneK]; exact hx.1
      obtain ⟨y, hyK, hydist⟩ := Metric.mem_closure_iff.mp hxcl (min δ₁ ε) (lt_min hδ₁ hε)
      have hy_int : y ∈ interior Ω := mem_interior.mpr
        ⟨openPolyhedron νK cK \ closedPolyhedron νH cH,
          fun z hz ↦ ⟨fun i ↦ (hz.1 i).le, fun hzH ↦ hz.2 fun j ↦ (hzH j).le⟩,
          (isOpen_openPolyhedron νK cK).sdiff (isClosed_closedPolyhedron νH cH),
          ⟨hyK, hballHc (mem_ball.mpr (dist_comm x y ▸ hydist.trans_le (min_le_left δ₁ ε)))⟩⟩
      exact ⟨y, hy_int, hydist.trans_le (min_le_right δ₁ ε)⟩
  have hbddH : IsBounded (openPolyhedron νH cH) :=
    hbddK.subset (fun x hx ↦ hHK fun j ↦ (hx j).le)
  have hper : TauCeti.perimeter volume (⊤ : Opens F) Ω < ⊤ :=
    (TauCeti.perimeter_diff_le (isClosed_closedPolyhedron νK cK).measurableSet.nullMeasurableSet
      (isOpen_openPolyhedron νH cH).measurableSet.nullMeasurableSet).trans_lt
      (ENNReal.add_lt_top.mpr ⟨(convex_closedPolyhedron νK cK).perimeter_lt_top hcompK.isBounded,
        (convex_openPolyhedron νH cH).perimeter_lt_top hbddH⟩)
  exact ⟨hcomp, hreg, hper⟩

/-- Unconditional TetraFreeQ moment-reduction theorem on a nonconvex multiply-connected
polyhedron with a convex polyhedral cavity `closedPolyhedron νK cK \ openPolyhedron νH cH`. -/
theorem integral_diff_closedPolyhedron_prodChebyshev_eq_face_quadrature
    {ιK ιH : Type*} [Fintype ιK] [Fintype ιH]
    {νK : ιK → EuclideanSpace ℝ (Fin 3)} (hνK : ∀ i, ‖νK i‖ = 1)
    (hdistK : Pairwise fun i j ↦ νK i ≠ νK j) (cK : ιK → ℝ)
    (hbddK : IsBounded (openPolyhedron νK cK)) (hneK : (openPolyhedron νK cK).Nonempty)
    {νH : ιH → EuclideanSpace ℝ (Fin 3)} (hνH : ∀ j, ‖νH j‖ = 1)
    (hdistH : Pairwise fun i j ↦ νH i ≠ νH j) (cH : ιH → ℝ)
    (hneH : (openPolyhedron νH cH).Nonempty)
    (hHK : closedPolyhedron νH cH ⊆ openPolyhedron νK cK)
    {mK : ιK → ℕ} [∀ i, NeZero (mK i)]
    (polyK : ∀ i, Polygon (EuclideanSpace ℝ (Fin 2)) (mK i)) (hsimK : ∀ i, (polyK i).IsSimple ℝ)
    (hfaceK : ∀ i, polyhedronFacet νK cK i =ᵐ[μHE[2]]
      (faceRototranslation (hνK i) (cK i)).symm '' (planeEmbed3 '' (polyK i).enclosedRegion))
    {mH : ιH → ℕ} [∀ j, NeZero (mH j)]
    (polyH : ∀ j, Polygon (EuclideanSpace ℝ (Fin 2)) (mH j)) (hsimH : ∀ j, (polyH j).IsSimple ℝ)
    (hfaceH : ∀ j, polyhedronFacet νH cH j =ᵐ[μHE[2]]
      (faceRototranslation (hνH j) (cH j)).symm '' (planeEmbed3 '' (polyH j).enclosedRegion))
    (a b : Fin 3 → ℝ) (hab0 : a 0 ≠ b 0) (n : ℕ) :
    ∃ (ν_fK : ιK → ℕ) (nodesK : ∀ i : ιK, Fin (ν_fK i) → EuclideanSpace ℝ (Fin 3))
      (weightsK : ∀ i : ιK, Fin (ν_fK i) → ℝ)
      (ν_fH : ιH → ℕ) (nodesH : ∀ j : ιH, Fin (ν_fH j) → EuclideanSpace ℝ (Fin 3))
      (weightsH : ∀ j : ιH, Fin (ν_fH j) → ℝ),
      (∀ i, 1 ≤ ν_fK i) ∧
      (∀ i l, nodesK i l ∈ (faceRototranslation (hνK i) (cK i)).symm ''
        (planeEmbed3 '' (polyK i).openEnclosedRegion)) ∧
      (∀ i l, 0 < weightsK i l) ∧
      (∀ j, 1 ≤ ν_fH j) ∧
      (∀ j l, nodesH j l ∈ (faceRototranslation (hνH j) (cH j)).symm ''
        (planeEmbed3 '' (polyH j).openEnclosedRegion)) ∧
      (∀ j l, 0 < weightsH j l) ∧
      ∀ α : MultiIndex3 n,
        ∫ x in closedPolyhedron νK cK \ openPolyhedron νH cH,
            MvPolynomial.eval x.ofLp (prodChebyshevPoly a b α.1) =
          (∑ i : ιK, (νK i 0) * ∑ l : Fin (ν_fK i), weightsK i l *
            MvPolynomial.eval (nodesK i l).ofLp (prodChebyshevAntideriv a b α.1)) -
          (∑ j : ιH, (νH j 0) * ∑ l : Fin (ν_fH j), weightsH j l *
            MvPolynomial.eval (nodesH j l).ofLp (prodChebyshevAntideriv a b α.1)) := by
  have hbddH : IsBounded (openPolyhedron νH cH) :=
    hbddK.subset (fun x hx ↦ hHK fun j ↦ (hx j).le)
  obtain ⟨ν_fK, nodesK, weightsK, h1K, hmemK, hposK, hexK⟩ :=
    integral_closedPolyhedron_prodChebyshev_eq_face_quadrature hνK hdistK cK hbddK hneK
      polyK hsimK hfaceK a b hab0 n
  obtain ⟨ν_fH, nodesH, weightsH, h1H, hmemH, hposH, hexH⟩ :=
    integral_closedPolyhedron_prodChebyshev_eq_face_quadrature hνH hdistH cH hbddH hneH
      polyH hsimH hfaceH a b hab0 n
  refine ⟨ν_fK, nodesK, weightsK, ν_fH, nodesH, weightsH,
    h1K, hmemK, hposK, h1H, hmemH, hposH, fun α ↦ ?_⟩
  have hintK : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 3) ↦
      MvPolynomial.eval x.ofLp (prodChebyshevPoly a b α.1)) (closedPolyhedron νK cK) :=
    (continuous_eval_mvPoly_fin3 (prodChebyshevPoly a b α.1)).continuousOn.integrableOn_compact
      (isCompact_closedPolyhedron_of_bounded_nonempty hbddK hneK)
  have hsub : openPolyhedron νH cH ⊆ closedPolyhedron νK cK := fun x hx i ↦
    (hHK (fun j ↦ (hx j).le) i).le
  rw [setIntegral_sdiff (isOpen_openPolyhedron νH cH).measurableSet hintK hsub,
    setIntegral_congr_set (ae_eq_volume_openPolyhedron_closedPolyhedron hneH), hexK α, hexH α]

/-- Unconditional TetraFreeQ moment-reduction theorem on an almost-disjoint finite union of
bounded nonempty convex polyhedra (covering arbitrary nonconvex polyhedral decompositions). -/
theorem integral_iUnion_closedPolyhedron_prodChebyshev_eq_face_quadrature
    {r : ℕ} {ι : Fin r → Type*} [∀ t, Fintype (ι t)]
    {ν : ∀ t, ι t → EuclideanSpace ℝ (Fin 3)} (hν : ∀ t i, ‖ν t i‖ = 1)
    (hdist : ∀ t, Pairwise fun i j ↦ ν t i ≠ ν t j) (c : ∀ t, ι t → ℝ)
    (hbdd : ∀ t, IsBounded (openPolyhedron (ν t) (c t)))
    (hne : ∀ t, (openPolyhedron (ν t) (c t)).Nonempty)
    (hdisj : Pairwise (Function.onFun (AEDisjoint volume) fun t ↦ closedPolyhedron (ν t) (c t)))
    {m : ∀ t, ι t → ℕ} [∀ t i, NeZero (m t i)]
    (poly : ∀ t i, Polygon (EuclideanSpace ℝ (Fin 2)) (m t i))
    (hsim : ∀ t i, (poly t i).IsSimple ℝ)
    (hface : ∀ t i, polyhedronFacet (ν t) (c t) i =ᵐ[μHE[2]]
      (faceRototranslation (hν t i) (c t i)).symm '' (planeEmbed3 '' (poly t i).enclosedRegion))
    (a b : Fin 3 → ℝ) (hab0 : a 0 ≠ b 0) (n : ℕ) :
    ∃ (ν_f : ∀ t, ι t → ℕ)
      (nodes : ∀ t i, Fin (ν_f t i) → EuclideanSpace ℝ (Fin 3))
      (weights : ∀ t i, Fin (ν_f t i) → ℝ),
      (∀ t i, 1 ≤ ν_f t i) ∧
      (∀ t i j, nodes t i j ∈ (faceRototranslation (hν t i) (c t i)).symm ''
        (planeEmbed3 '' (poly t i).openEnclosedRegion)) ∧
      (∀ t i j, 0 < weights t i j) ∧
      ∀ α : MultiIndex3 n,
        ∫ x in ⋃ t : Fin r, closedPolyhedron (ν t) (c t),
            MvPolynomial.eval x.ofLp (prodChebyshevPoly a b α.1) =
          ∑ t : Fin r, ∑ i : ι t, (ν t i 0) *
            ∑ j : Fin (ν_f t i), weights t i j *
              MvPolynomial.eval (nodes t i j).ofLp (prodChebyshevAntideriv a b α.1) := by
  classical
  have hpiece : ∀ t : Fin r, ∃ (ν_ft : ι t → ℕ)
      (nodest : ∀ i, Fin (ν_ft i) → EuclideanSpace ℝ (Fin 3))
      (weightst : ∀ i, Fin (ν_ft i) → ℝ),
      (∀ i, 1 ≤ ν_ft i) ∧ (∀ i j, nodest i j ∈ (faceRototranslation (hν t i) (c t i)).symm ''
        (planeEmbed3 '' (poly t i).openEnclosedRegion)) ∧ (∀ i j, 0 < weightst i j) ∧
      ∀ α : MultiIndex3 n,
        ∫ x in closedPolyhedron (ν t) (c t),
            MvPolynomial.eval x.ofLp (prodChebyshevPoly a b α.1) =
          ∑ i : ι t, (ν t i 0) * ∑ j : Fin (ν_ft i), weightst i j *
            MvPolynomial.eval (nodest i j).ofLp (prodChebyshevAntideriv a b α.1) := fun t ↦
    integral_closedPolyhedron_prodChebyshev_eq_face_quadrature (hν t) (hdist t) (c t) (hbdd t)
      (hne t) (poly t) (hsim t) (hface t) a b hab0 n
  choose ν_f nodes weights h1 hmem hpos hex using hpiece
  refine ⟨ν_f, nodes, weights, h1, hmem, hpos, fun α ↦ ?_⟩
  have hint : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 3) ↦
      MvPolynomial.eval x.ofLp (prodChebyshevPoly a b α.1))
      (⋃ t ∈ (Finset.univ : Finset (Fin r)), closedPolyhedron (ν t) (c t)) :=
    integrableOn_finset_iUnion.mpr fun t _ ↦
      (continuous_eval_mvPoly_fin3 (prodChebyshevPoly a b α.1)).continuousOn.integrableOn_compact
        (isCompact_closedPolyhedron_of_bounded_nonempty (hbdd t) (hne t))
  simp only [Finset.mem_univ, Set.iUnion_true] at hint
  rw [integral_iUnion_ae (fun t ↦ (isClosed_closedPolyhedron (ν t) (c t)).nullMeasurableSet)
    hdisj hint, tsum_fintype]
  exact Finset.sum_congr rfl fun t _ ↦ hex t α

end BooleanPolyhedronMoments

end MomentReduction

/-! ### 3. Wilhelmsen Theorem, Tchakaloff Sets, and NNLS Moment-Matching -/

section WilhelmsenAndNNLS

/-- Canonical restricted Lebesgue measure on a domain `Ω ⊆ ℝ^3`. -/
def domainMeasure (Ω : Set (EuclideanSpace ℝ (Fin 3))) : Measure Ω :=
  Measure.comap Subtype.val volume

theorem domainMeasure_def (Ω : Set (EuclideanSpace ℝ (Fin 3))) :
    domainMeasure Ω = Measure.comap Subtype.val volume := rfl

/-- When `closure (interior Ω) = Ω`, `domainMeasure Ω` charges every nonempty relatively open
subset of `Ω`. -/
theorem isOpenPosMeasure_domainMeasure {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hreg : closure (interior Ω) = Ω) :
    (domainMeasure Ω).IsOpenPosMeasure := by
  have hΩ_closed : IsClosed Ω := hreg ▸ isClosed_closure
  refine ⟨fun U hU hUne ↦ ?_⟩
  rw [domainMeasure_def, (MeasurableEmbedding.subtype_coe hΩ_closed.measurableSet).comap_apply]
  obtain ⟨V, hVopen, hVU⟩ := isOpen_induced_iff.mp hU
  obtain ⟨x, hxU⟩ := hUne
  have hxV : x.1 ∈ V := by rw [← Set.mem_preimage, hVU]; exact hxU
  have hxcl : x.1 ∈ closure (interior Ω) := by simp [hreg]
  obtain ⟨w, hw_V, hw_int⟩ := _root_.mem_closure_iff.mp hxcl V hVopen hxV
  have hW_sub : V ∩ interior Ω ⊆ Subtype.val '' U := fun z hz ↦
    ⟨⟨z, interior_subset hz.2⟩, by rw [← hVU]; exact hz.1, rfl⟩
  exact ne_of_gt (((hVopen.inter isOpen_interior).measure_pos volume ⟨w, hw_V, hw_int⟩).trans_le
    (measure_mono hW_sub))

/-- When `Ω ⊆ ℝ^3` is compact, `domainMeasure Ω` is a finite measure. -/
theorem isFiniteMeasure_domainMeasure {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsCompact Ω) :
    IsFiniteMeasure (domainMeasure Ω) := ⟨by
  rw [domainMeasure_def, (MeasurableEmbedding.subtype_coe hΩ.isClosed.measurableSet).comap_apply,
    Set.image_univ, Subtype.range_coe_subtype]
  exact hΩ.measure_lt_top⟩

/-- Volume integral functional on `C(Ω, ℝ)` for compact `Ω ⊆ ℝ^3`. -/
def domainIntegralLinear (Ω : Set (EuclideanSpace ℝ (Fin 3))) (hΩ : IsCompact Ω) :
    C(Ω, ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∫ x : Ω, f x ∂domainMeasure Ω
  map_add' f g := by
    have : CompactSpace Ω := isCompact_iff_compactSpace.mp hΩ
    have : IsFiniteMeasure (domainMeasure Ω) := isFiniteMeasure_domainMeasure hΩ
    exact integral_add
      (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f))
      (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g))
  map_smul' c f := by simpa using integral_const_mul (μ := domainMeasure Ω) c f

@[simp, grind =]
theorem domainIntegralLinear_apply (Ω : Set (EuclideanSpace ℝ (Fin 3))) (hΩ : IsCompact Ω)
    (f : C(Ω, ℝ)) :
    domainIntegralLinear Ω hΩ f = ∫ x : Ω, f x ∂domainMeasure Ω := rfl

theorem domainIntegralLinear_eq_setIntegral (Ω : Set (EuclideanSpace ℝ (Fin 3))) (hΩ : IsCompact Ω)
    (g : EuclideanSpace ℝ (Fin 3) → ℝ) (hg : Continuous g) :
    domainIntegralLinear Ω hΩ ⟨fun x : Ω ↦ g x.1, hg.comp continuous_subtype_val⟩ =
      ∫ x in Ω, g x := by
  rw [domainIntegralLinear_apply, domainMeasure_def]
  exact integral_subtype_comap hΩ.isClosed.measurableSet g

/-- Restriction of the volume integral functional to `polyDomainSubmodule Ω n`. -/
def polyDomainIntegral (Ω : Set (EuclideanSpace ℝ (Fin 3))) (hΩ : IsCompact Ω) (n : ℕ) :
    polyDomainSubmodule Ω n →ₗ[ℝ] ℝ :=
  (domainIntegralLinear Ω hΩ).comp (polyDomainSubmodule Ω n).subtype

@[simp, grind =]
theorem polyDomainIntegral_apply (Ω : Set (EuclideanSpace ℝ (Fin 3))) (hΩ : IsCompact Ω) (n : ℕ)
    (f : polyDomainSubmodule Ω n) :
    polyDomainIntegral Ω hΩ n f = ∫ x : Ω, f.1 x ∂domainMeasure Ω := rfl

/-- Exactness equivalence: matching all box-Chebyshev moments up to degree `n` on a compact
domain `Ω` implies exact integration of every polynomial in `TauCeti.polynomialsDegLE (Fin 3) n`. -/
theorem exact_of_eq_chebyshevMoments {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsCompact Ω)
    {a b : Fin 3 → ℝ} (hab : ∀ i, a i ≠ b i) (n : ℕ) {ν : ℕ} (Q : Fin ν → Ω) (w : Fin ν → ℝ)
    (hmom : ∀ α : MultiIndex3 n,
      ∑ j : Fin ν, w j * MvPolynomial.eval (Q j).1.ofLp (prodChebyshevPoly a b α.1) =
        chebyshevMoments Ω a b n α) :
    ∀ p ∈ TauCeti.polynomialsDegLE (Fin 3) n,
      ∫ x in Ω, p x = ∑ j : Fin ν, w j * p (Q j).1 := by
  intro p hp
  obtain ⟨P, hP_deg, hP_eq⟩ := (TauCeti.mem_polynomialsDegLE_iff (Fin 3)).mp hp
  have hmemP : P ∈ MvPolynomial.restrictTotalDegree (Fin 3) ℝ n :=
    (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr hP_deg
  let basis := prodChebyshevBasis hab n
  have hP_sum : P = ∑ α : MultiIndex3 n,
      basis.repr ⟨P, hmemP⟩ α • prodChebyshevPoly a b α.1 := by
    have h1 := congrArg (MvPolynomial.restrictTotalDegree (Fin 3) ℝ n).subtype
      (basis.sum_repr ⟨P, hmemP⟩).symm
    rw [map_sum] at h1
    simpa [basis] using h1
  have hpt : ∀ x : EuclideanSpace ℝ (Fin 3), p x = ∑ α : MultiIndex3 n,
      basis.repr ⟨P, hmemP⟩ α * MvPolynomial.eval x.ofLp (prodChebyshevPoly a b α.1) := by
    intro x; rw [← hP_eq, TauCeti.polynomialEvalₗ_apply]
    change MvPolynomial.eval x.ofLp P = _
    conv_lhs => rw [hP_sum]
    simp [map_sum]
  have hint : ∀ α ∈ (Finset.univ : Finset (MultiIndex3 n)),
      IntegrableOn (fun x : EuclideanSpace ℝ (Fin 3) ↦
        basis.repr ⟨P, hmemP⟩ α * MvPolynomial.eval x.ofLp (prodChebyshevPoly a b α.1)) Ω :=
    fun α _ ↦ ((continuous_eval_mvPoly_fin3 _).const_mul _).continuousOn.integrableOn_compact hΩ
  calc ∫ x in Ω, p x
      = ∫ x in Ω, ∑ α : MultiIndex3 n,
          basis.repr ⟨P, hmemP⟩ α * MvPolynomial.eval x.ofLp (prodChebyshevPoly a b α.1) :=
        setIntegral_congr_fun hΩ.isClosed.measurableSet fun x _ ↦ hpt x
    _ = ∑ α : MultiIndex3 n, basis.repr ⟨P, hmemP⟩ α *
          ∫ x in Ω, MvPolynomial.eval x.ofLp (prodChebyshevPoly a b α.1) := by
        rw [integral_finsetSum _ hint]
        exact Finset.sum_congr rfl fun α _ ↦ integral_const_mul _ _
    _ = ∑ α : MultiIndex3 n, basis.repr ⟨P, hmemP⟩ α *
          ∑ j : Fin ν, w j * MvPolynomial.eval (Q j).1.ofLp (prodChebyshevPoly a b α.1) :=
        Finset.sum_congr rfl fun α _ ↦ by rw [← chebyshevMoments_apply Ω a b n α, hmom α]
    _ = ∑ j : Fin ν, w j * p (Q j).1 := by
        simp_rw [hpt, Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- **TetraFreeQ positive quadrature existence from any dense sequence** via Wilhelmsen's theorem
on `Ω` (with compact regular-closed geometry `closure (interior Ω) = Ω` and nonempty interior). -/
theorem exists_tetrafreeQ_quadrature_of_dense {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ_comp : IsCompact Ω) (hΩ_int : (interior Ω).Nonempty)
    (hΩ_reg : closure (interior Ω) = Ω) (n : ℕ) {P : ℕ → Ω} (hP : DenseRange P) :
    ∃ (K ν : ℕ) (Q : Fin ν → Ω) (w : Fin ν → ℝ),
      1 ≤ ν ∧ ν ≤ (n + 1) * (n + 2) * (n + 3) / 6 ∧
      (∀ j, Q j ∈ P '' Set.Iio K) ∧ (∀ j, 0 < w j) ∧ quadConditioning w = 1 ∧
      ∀ p ∈ TauCeti.polynomialsDegLE (Fin 3) n,
        ∫ x in Ω, p x = ∑ j : Fin ν, w j * p (Q j).1 := by
  have ⟨x₀, hx₀⟩ := hΩ_int
  have hcomp_sp : CompactSpace Ω := isCompact_iff_compactSpace.mp hΩ_comp
  have hne_sp : Nonempty Ω := ⟨⟨x₀, interior_subset hx₀⟩⟩
  have hfin_m : IsFiniteMeasure (domainMeasure Ω) := isFiniteMeasure_domainMeasure hΩ_comp
  have hop_m : (domainMeasure Ω).IsOpenPosMeasure := isOpenPosMeasure_domainMeasure hΩ_reg
  obtain ⟨K, ν, Q, w, h1_le, hle_dim, hQ, hw, hex⟩ := Quadrature.exists_tchakaloffSet_integral
    (μ := domainMeasure Ω) (polyDomainSubmodule Ω n) (one_mem_polyDomainSubmodule Ω n) hP
  refine ⟨K, ν, Q, w, h1_le, hle_dim.trans_eq (finrank_polyDomainSubmodule hΩ_int n),
    hQ, hw, quadConditioning_eq_one_of_pos h1_le hw, fun p hp ↦ ?_⟩
  let g : C(Ω, ℝ) := ⟨fun x : Ω ↦ p x.1,
    (continuous_of_mem_polynomialsDegLE hp).comp continuous_subtype_val⟩
  have hq := (hex g (mem_polyDomainSubmodule_iff.mpr ⟨p, hp, fun _ ↦ rfl⟩)).symm
  have hint : ∫ x : Ω, g x ∂domainMeasure Ω = ∫ x in Ω, p x := by
    rw [domainMeasure_def]
    exact integral_subtype_comap hΩ_comp.isClosed.measurableSet p
  rw [← hint, hq]
  simp [g]

/-- Unconditional TetraFreeQ existence of an exact positive quadrature rule of cardinality
`1 ≤ ν ≤ (n + 1)(n + 2)(n + 3)/6` on any compact regular-closed 3D domain with nonempty
interior. -/
theorem exists_tetrafreeQ_quadrature {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ_comp : IsCompact Ω) (hΩ_int : (interior Ω).Nonempty)
    (hΩ_reg : closure (interior Ω) = Ω) (n : ℕ) :
    ∃ (ν : ℕ) (Q : Fin ν → Ω) (w : Fin ν → ℝ),
      1 ≤ ν ∧ ν ≤ (n + 1) * (n + 2) * (n + 3) / 6 ∧
      (∀ j, 0 < w j) ∧ quadConditioning w = 1 ∧
      ∀ p ∈ TauCeti.polynomialsDegLE (Fin 3) n,
        ∫ x in Ω, p x = ∑ j : Fin ν, w j * p (Q j).1 := by
  have ⟨x₀, hx₀⟩ := hΩ_int
  have : Nonempty Ω := ⟨⟨x₀, interior_subset hx₀⟩⟩
  obtain ⟨P, hP⟩ := TopologicalSpace.exists_dense_seq Ω
  obtain ⟨_, ν, Q, w, h1, hle, _, hw, hcond, hex⟩ :=
    exists_tetrafreeQ_quadrature_of_dense hΩ_comp hΩ_int hΩ_reg n hP
  exact ⟨ν, Q, w, h1, hle, hw, hcond, hex⟩

/-- Scaled Chebyshev Vandermonde matrix `V_{l, α} = T̃_{α₀}(x_l) T̃_{α₁}(y_l) T̃_{α₂}(z_l)` for a
finite point sample `X : Fin L → Ω`. -/
def chebyshevVandermonde (a b : Fin 3 → ℝ) (n : ℕ) {L : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (X : Fin L → Ω) :
    Matrix (Fin L) (MultiIndex3 n) ℝ :=
  fun l α ↦ MvPolynomial.eval (X l).1.ofLp (prodChebyshevPoly a b α.1)

theorem chebyshevVandermonde_def (a b : Fin 3 → ℝ) (n : ℕ) {L : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (X : Fin L → Ω) :
    chebyshevVandermonde a b n X =
      fun l α ↦ MvPolynomial.eval (X l).1.ofLp (prodChebyshevPoly a b α.1) := rfl

@[simp, grind =]
theorem chebyshevVandermonde_apply (a b : Fin 3 → ℝ) (n : ℕ) {L : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (X : Fin L → Ω) (l : Fin L) (α : MultiIndex3 n) :
    chebyshevVandermonde a b n X l α =
      MvPolynomial.eval (X l).1.ofLp (prodChebyshevPoly a b α.1) := rfl

/-- **NNLS sparse KKT moment-matching theorem**: whenever `Set.range X` is a Tchakaloff set for
`polyDomainSubmodule Ω n`, the NNLS problem `min_{u ≥ 0} ‖Vᵀ u - γ‖_2^2` admits a global
primal-optimal KKT solution `(u, 0)` with zero residual (`Vᵀ u = γ`) and support cardinality at
most `(n + 1)(n + 2)(n + 3)/6`. -/
theorem exists_nnls_kkt_of_tchakaloffPrefix {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ_comp : IsCompact Ω) (a b : Fin 3 → ℝ) (n : ℕ) {L : ℕ} (X : Fin L → Ω)
    (hTch : Quadrature.IsTchakaloffSet (polyDomainSubmodule Ω n)
      (polyDomainIntegral Ω hΩ_comp n) (Set.range X)) :
    ∃ u : EuclideanSpace ℝ (Fin L),
      NNLS.IsPrimalOptimal (chebyshevVandermonde a b n X)ᵀ (chebyshevMoments Ω a b n) u ∧
      NNLS.IsKKT (chebyshevVandermonde a b n X)ᵀ (chebyshevMoments Ω a b n) u 0 ∧
      (∀ l, 0 ≤ u l) ∧
      WithLp.toLp 2 ((chebyshevVandermonde a b n X)ᵀ *ᵥ u.ofLp) = chebyshevMoments Ω a b n ∧
      (Finset.univ.filter fun l ↦ u l ≠ 0).card ≤ (n + 1) * (n + 2) * (n + 3) / 6 := by
  classical
  let _ := instFintypeMultiIndex3 n
  rcases hTch with ⟨ν₀, Q₀, w₀, _, hQ₀_mem, hw₀_pos, hrep₀⟩
  choose idx hidx using fun j ↦ hQ₀_mem j
  let y : EuclideanSpace ℝ (Fin L) :=
    WithLp.toLp 2 fun l : Fin L ↦ ∑ j : Fin ν₀ with idx j = l, w₀ j
  have hy_nn : y ∈ ProperCone.nonnegOrthant (Fin L) := fun l ↦ by
    change 0 ≤ ∑ j : Fin ν₀ with idx j = l, w₀ j
    exact Finset.sum_nonneg fun j _ ↦ (hw₀_pos j).le
  have hy_eq : WithLp.toLp 2 ((chebyshevVandermonde a b n X)ᵀ *ᵥ y.ofLp) =
      chebyshevMoments Ω a b n := by
    ext α
    have hg_mem : polyRestrict Ω (prodChebyshevPoly a b α.1) ∈ polyDomainSubmodule Ω n :=
      polyRestrict_mem_polyDomainSubmodule ((totalDegree_prodChebyshevPoly_le a b α.1).trans α.2)
    have hL_eq : polyDomainIntegral Ω hΩ_comp n
        ⟨polyRestrict Ω (prodChebyshevPoly a b α.1), hg_mem⟩ = chebyshevMoments Ω a b n α := by
      rw [polyDomainIntegral_apply, domainMeasure_def, chebyshevMoments_apply]
      exact integral_subtype_comap hΩ_comp.isClosed.measurableSet
        (fun x : EuclideanSpace ℝ (Fin 3) ↦ MvPolynomial.eval x.ofLp (prodChebyshevPoly a b α.1))
    have hrep_α := (hrep₀ ⟨polyRestrict Ω (prodChebyshevPoly a b α.1), hg_mem⟩).symm.trans hL_eq
    change ∑ l : Fin L, MvPolynomial.eval (X l).1.ofLp (prodChebyshevPoly a b α.1) *
        (∑ j : Fin ν₀ with idx j = l, w₀ j) = chebyshevMoments Ω a b n α
    simp_rw [Finset.mul_sum]
    have hcon : ∀ l : Fin L,
        (∑ j ∈ Finset.univ with idx j = l,
          MvPolynomial.eval (X l).1.ofLp (prodChebyshevPoly a b α.1) * w₀ j) =
        ∑ j ∈ Finset.univ with idx j = l,
          w₀ j * MvPolynomial.eval (Q₀ j).1.ofLp (prodChebyshevPoly a b α.1) := fun l ↦
      Finset.sum_congr rfl fun j hj ↦ by
        rw [← (Finset.mem_filter.mp hj).2, hidx j, mul_comm]
    simp_rw [hcon]
    exact (Finset.sum_fiberwise Finset.univ idx
      (fun j ↦ w₀ j * MvPolynomial.eval (Q₀ j).1.ofLp (prodChebyshevPoly a b α.1))).trans hrep_α
  obtain ⟨u, hu_opt, hu_eq, hu_card⟩ := NNLS.exists_isPrimalOptimal_eq_of_mem_cone
    (chebyshevVandermonde a b n X)ᵀ ⟨y, hy_nn, hy_eq⟩
  have hu_kkt := (NNLS.isPrimalOptimal_iff_isKKT_residual
    (chebyshevVandermonde a b n X)ᵀ (chebyshevMoments Ω a b n) u).mp hu_opt
  rw [hu_eq, sub_self] at hu_kkt
  exact ⟨u, hu_opt, hu_kkt, hu_opt.1, hu_eq, hu_card.trans_eq (card_multiIndex3_eq n)⟩

/-- **NNLS sparse positive quadrature extraction theorem**: extracting the nonzero support of an
NNLS optimal KKT solution gives a positive exact quadrature rule of degree `n` with `1 ≤ ν ≤ N_n`
nodes inside `Set.range X` and optimal conditioning `1`. -/
theorem exists_nnls_quadrature_of_tchakaloffPrefix {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ_comp : IsCompact Ω) (hΩ_int : (interior Ω).Nonempty)
    (a b : Fin 3 → ℝ) (hab : ∀ i, a i ≠ b i) (n : ℕ) {L : ℕ} (X : Fin L → Ω)
    (hTch : Quadrature.IsTchakaloffSet (polyDomainSubmodule Ω n)
      (polyDomainIntegral Ω hΩ_comp n) (Set.range X)) :
    ∃ (u : EuclideanSpace ℝ (Fin L)) (ν : ℕ) (Q : Fin ν → Ω) (w : Fin ν → ℝ),
      NNLS.IsPrimalOptimal (chebyshevVandermonde a b n X)ᵀ (chebyshevMoments Ω a b n) u ∧
      NNLS.IsKKT (chebyshevVandermonde a b n X)ᵀ (chebyshevMoments Ω a b n) u 0 ∧
      WithLp.toLp 2 ((chebyshevVandermonde a b n X)ᵀ *ᵥ u.ofLp) = chebyshevMoments Ω a b n ∧
      1 ≤ ν ∧ ν ≤ (n + 1) * (n + 2) * (n + 3) / 6 ∧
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
  exact ⟨u, ν, Q, w, hu_opt, hu_kkt, hu_eq, h1_le, hu_card,
    fun j ↦ Set.mem_range_self (e j).1, hw_pos, quadConditioning_eq_one_of_pos h1_le hw_pos, hex⟩

private lemma exists_tchakaloffPrefix_of_dense {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ_comp : IsCompact Ω) (hΩ_int : (interior Ω).Nonempty)
    (hΩ_reg : closure (interior Ω) = Ω) (n : ℕ) {P : ℕ → Ω} (hP : DenseRange P) :
    ∃ (K : ℕ) (X : Fin K → Ω), (∀ l, X l = P l) ∧
      Quadrature.IsTchakaloffSet (polyDomainSubmodule Ω n)
        (polyDomainIntegral Ω hΩ_comp n) (Set.range X) := by
  obtain ⟨x₀, hx₀⟩ := hΩ_int
  have hcomp_sp : CompactSpace Ω := isCompact_iff_compactSpace.mp hΩ_comp
  have hne_sp : Nonempty Ω := ⟨⟨x₀, interior_subset hx₀⟩⟩
  have hfin_m : IsFiniteMeasure (domainMeasure Ω) := isFiniteMeasure_domainMeasure hΩ_comp
  have hop_m : (domainMeasure Ω).IsOpenPosMeasure := isOpenPosMeasure_domainMeasure hΩ_reg
  obtain ⟨K, ν, Q, w, _, hle_dim, hQ_mem, hw_pos, hex⟩ := Quadrature.exists_tchakaloffSet_integral
    (μ := domainMeasure Ω) (polyDomainSubmodule Ω n) (one_mem_polyDomainSubmodule Ω n) hP
  refine ⟨K, fun l : Fin K ↦ P l, fun _ ↦ rfl, ν, Q, w, hle_dim, fun j ↦ ?_, hw_pos, fun f ↦ ?_⟩
  · obtain ⟨l, hl, hQl⟩ := hQ_mem j; exact ⟨⟨l, hl⟩, hQl⟩
  · exact (hex f.1 f.2).symm

/-- **End-to-end Algorithm TetraFreeQ on bounded convex polyhedra**: combines boundary face
interior quadratures computing `chebyshevMoments` without tetrahedralization, Wilhelmsen
sample-prefix existence from any dense sequence, and NNLS sparse KKT moment-matching into a
degree-`n` positive PI quadrature rule. -/
theorem tetrafreeQ_convexPolyhedron {ι : Type*} [Fintype ι]
    {νf : ι → EuclideanSpace ℝ (Fin 3)} (hνf : ∀ i, ‖νf i‖ = 1)
    (hdist : Pairwise fun i j ↦ νf i ≠ νf j) (cf : ι → ℝ)
    (hbdd : IsBounded (openPolyhedron νf cf)) (hne : (openPolyhedron νf cf).Nonempty)
    {m : ι → ℕ} [∀ i, NeZero (m i)]
    (poly : ∀ i, Polygon (EuclideanSpace ℝ (Fin 2)) (m i)) (hsim : ∀ i, (poly i).IsSimple ℝ)
    (hface : ∀ i, polyhedronFacet νf cf i =ᵐ[μHE[2]]
      (faceRototranslation (hνf i) (cf i)).symm '' (planeEmbed3 '' (poly i).enclosedRegion))
    (a b : Fin 3 → ℝ) (hab : ∀ i, a i ≠ b i) (n : ℕ)
    {P : ℕ → closedPolyhedron νf cf} (hP : DenseRange P) :
    ∃ (ν_face : ι → ℕ) (nodes_face : ∀ i : ι, Fin (ν_face i) → EuclideanSpace ℝ (Fin 3))
      (weights_face : ∀ i : ι, Fin (ν_face i) → ℝ)
      (K : ℕ) (X : Fin K → closedPolyhedron νf cf) (u : EuclideanSpace ℝ (Fin K))
      (ν : ℕ) (Q : Fin ν → closedPolyhedron νf cf) (w : Fin ν → ℝ),
      (∀ i, 1 ≤ ν_face i) ∧
      (∀ i j, nodes_face i j ∈ (faceRototranslation (hνf i) (cf i)).symm ''
        (planeEmbed3 '' (poly i).openEnclosedRegion)) ∧
      (∀ i j, 0 < weights_face i j) ∧
      (∀ α : MultiIndex3 n, chebyshevMoments (closedPolyhedron νf cf) a b n α =
        ∑ i : ι, (νf i 0) * ∑ j : Fin (ν_face i), weights_face i j *
          MvPolynomial.eval (nodes_face i j).ofLp (prodChebyshevAntideriv a b α.1)) ∧
      (∀ l, X l = P l) ∧
      NNLS.IsPrimalOptimal (chebyshevVandermonde a b n X)ᵀ
        (chebyshevMoments (closedPolyhedron νf cf) a b n) u ∧
      NNLS.IsKKT (chebyshevVandermonde a b n X)ᵀ
        (chebyshevMoments (closedPolyhedron νf cf) a b n) u 0 ∧
      WithLp.toLp 2 ((chebyshevVandermonde a b n X)ᵀ *ᵥ u.ofLp) =
        chebyshevMoments (closedPolyhedron νf cf) a b n ∧
      1 ≤ ν ∧ ν ≤ (n + 1) * (n + 2) * (n + 3) / 6 ∧
      (∀ j, Q j ∈ P '' Set.Iio K) ∧ (∀ j, 0 < w j) ∧ quadConditioning w = 1 ∧
      ∀ p ∈ TauCeti.polynomialsDegLE (Fin 3) n,
        ∫ x in closedPolyhedron νf cf, p x = ∑ j : Fin ν, w j * p (Q j).1 := by
  have hcomp := isCompact_closedPolyhedron_of_bounded_nonempty hbdd hne
  have hνf0 : ∀ i, νf i ≠ 0 := fun i ↦ norm_ne_zero_iff.mp (hνf i ▸ one_ne_zero)
  have hint : (interior (closedPolyhedron νf cf)).Nonempty := by
    rwa [interior_closedPolyhedron hνf0 cf]
  have hreg := closure_interior_closedPolyhedron_eq hνf0 hne
  obtain ⟨ν_face, nodes_face, weights_face, h1f, hmemf, hposf, hmom⟩ :=
    integral_closedPolyhedron_prodChebyshev_eq_face_quadrature hνf hdist cf hbdd hne
      poly hsim hface a b (hab 0) n
  obtain ⟨K, X, hXP, hTch⟩ := exists_tchakaloffPrefix_of_dense hcomp hint hreg n hP
  obtain ⟨u, ν, Q, w, hu_opt, hu_kkt, hu_eq, h1_le, hle, hQ_mem, hw_pos, hcond, hex⟩ :=
    exists_nnls_quadrature_of_tchakaloffPrefix hcomp hint a b hab n X hTch
  exact ⟨ν_face, nodes_face, weights_face, K, X, u, ν, Q, w, h1f, hmemf, hposf, hmom,
    hXP, hu_opt, hu_kkt, hu_eq, h1_le, hle, fun j ↦
      let ⟨l, hl⟩ := hQ_mem j; ⟨l.1, l.2, by rw [← hXP l, hl]⟩, hw_pos, hcond, hex⟩

/-- **End-to-end Algorithm TetraFreeQ on nonconvex cavity polyhedra**
`Ω = closedPolyhedron νK cK \ openPolyhedron νH cH`: boundary face quadratures compute
`chebyshevMoments Ω`, a dense sample prefix is Tchakaloff-sufficient, and NNLS produces a sparse
positive PI rule on `Ω`. -/
theorem tetrafreeQ_diff_convexPolyhedron {ιK ιH : Type*} [Fintype ιK] [Fintype ιH]
    {νK : ιK → EuclideanSpace ℝ (Fin 3)} (hνK : ∀ i, ‖νK i‖ = 1)
    (hdistK : Pairwise fun i j ↦ νK i ≠ νK j) (cK : ιK → ℝ)
    (hbddK : IsBounded (openPolyhedron νK cK)) (hneK : (openPolyhedron νK cK).Nonempty)
    {νH : ιH → EuclideanSpace ℝ (Fin 3)} (hνH : ∀ j, ‖νH j‖ = 1)
    (hdistH : Pairwise fun i j ↦ νH i ≠ νH j) (cH : ιH → ℝ)
    (hneH : (openPolyhedron νH cH).Nonempty)
    (hHK : closedPolyhedron νH cH ⊆ openPolyhedron νK cK)
    {mK : ιK → ℕ} [∀ i, NeZero (mK i)]
    (polyK : ∀ i, Polygon (EuclideanSpace ℝ (Fin 2)) (mK i)) (hsimK : ∀ i, (polyK i).IsSimple ℝ)
    (hfaceK : ∀ i, polyhedronFacet νK cK i =ᵐ[μHE[2]]
      (faceRototranslation (hνK i) (cK i)).symm '' (planeEmbed3 '' (polyK i).enclosedRegion))
    {mH : ιH → ℕ} [∀ j, NeZero (mH j)]
    (polyH : ∀ j, Polygon (EuclideanSpace ℝ (Fin 2)) (mH j)) (hsimH : ∀ j, (polyH j).IsSimple ℝ)
    (hfaceH : ∀ j, polyhedronFacet νH cH j =ᵐ[μHE[2]]
      (faceRototranslation (hνH j) (cH j)).symm '' (planeEmbed3 '' (polyH j).enclosedRegion))
    (a b : Fin 3 → ℝ) (hab : ∀ i, a i ≠ b i) (n : ℕ)
    {P : ℕ → ↥(closedPolyhedron νK cK \ openPolyhedron νH cH)} (hP : DenseRange P) :
    let Ω : Set (EuclideanSpace ℝ (Fin 3)) := closedPolyhedron νK cK \ openPolyhedron νH cH
    ∃ (ν_fK : ιK → ℕ) (nodesK : ∀ i, Fin (ν_fK i) → EuclideanSpace ℝ (Fin 3))
      (weightsK : ∀ i, Fin (ν_fK i) → ℝ)
      (ν_fH : ιH → ℕ) (nodesH : ∀ j, Fin (ν_fH j) → EuclideanSpace ℝ (Fin 3))
      (weightsH : ∀ j, Fin (ν_fH j) → ℝ)
      (K : ℕ) (X : Fin K → Ω) (u : EuclideanSpace ℝ (Fin K))
      (ν : ℕ) (Q : Fin ν → Ω) (w : Fin ν → ℝ),
      (∀ i, 1 ≤ ν_fK i) ∧
      (∀ i l, nodesK i l ∈ (faceRototranslation (hνK i) (cK i)).symm ''
        (planeEmbed3 '' (polyK i).openEnclosedRegion)) ∧
      (∀ i l, 0 < weightsK i l) ∧ (∀ j, 1 ≤ ν_fH j) ∧
      (∀ j l, nodesH j l ∈ (faceRototranslation (hνH j) (cH j)).symm ''
        (planeEmbed3 '' (polyH j).openEnclosedRegion)) ∧
      (∀ j l, 0 < weightsH j l) ∧
      (∀ α : MultiIndex3 n, chebyshevMoments Ω a b n α =
        (∑ i : ιK, (νK i 0) * ∑ l : Fin (ν_fK i), weightsK i l *
          MvPolynomial.eval (nodesK i l).ofLp (prodChebyshevAntideriv a b α.1)) -
        (∑ j : ιH, (νH j 0) * ∑ l : Fin (ν_fH j), weightsH j l *
          MvPolynomial.eval (nodesH j l).ofLp (prodChebyshevAntideriv a b α.1))) ∧
      (∀ l, X l = P l) ∧
      NNLS.IsPrimalOptimal (chebyshevVandermonde a b n X)ᵀ (chebyshevMoments Ω a b n) u ∧
      NNLS.IsKKT (chebyshevVandermonde a b n X)ᵀ (chebyshevMoments Ω a b n) u 0 ∧
      WithLp.toLp 2 ((chebyshevVandermonde a b n X)ᵀ *ᵥ u.ofLp) = chebyshevMoments Ω a b n ∧
      1 ≤ ν ∧ ν ≤ (n + 1) * (n + 2) * (n + 3) / 6 ∧
      (∀ j, Q j ∈ P '' Set.Iio K) ∧ (∀ j, 0 < w j) ∧ quadConditioning w = 1 ∧
      ∀ p ∈ TauCeti.polynomialsDegLE (Fin 3) n,
        ∫ x in Ω, p x = ∑ j : Fin ν, w j * p (Q j).1 := by
  intro Ω
  have hνH0 : ∀ j, νH j ≠ 0 := fun j ↦ norm_ne_zero_iff.mp (hνH j ▸ one_ne_zero)
  obtain ⟨hcomp, hreg, _⟩ := cavityPolyhedron_regular hνH0 hbddK hneK hHK
  have hne_diff : (openPolyhedron νK cK \ closedPolyhedron νH cH).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at h
    have heq : openPolyhedron νK cK = closedPolyhedron νH cH := Subset.antisymm h hHK
    have hclopen : IsClopen (openPolyhedron νK cK) :=
      ⟨heq ▸ isClosed_closedPolyhedron νH cH, isOpen_openPolyhedron νK cK⟩
    have h_univ : openPolyhedron νK cK = Set.univ := hclopen.eq_univ hneK
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp (h_univ ▸ hbddK)
    have hnorm := hC ((|C| + 1) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) (Set.mem_univ _)
    rw [norm_smul, PiLp.norm_single, norm_one, mul_one,
      Real.norm_of_nonneg (by positivity)] at hnorm
    linarith [le_abs_self C]
  have hint : (interior Ω).Nonempty := by
    obtain ⟨x, hx⟩ := hne_diff
    exact ⟨x, mem_interior.mpr ⟨openPolyhedron νK cK \ closedPolyhedron νH cH,
      fun z hz ↦ ⟨fun i ↦ (hz.1 i).le, fun hzH ↦ hz.2 fun j ↦ (hzH j).le⟩,
      (isOpen_openPolyhedron νK cK).sdiff (isClosed_closedPolyhedron νH cH), hx⟩⟩
  obtain ⟨ν_fK, nodesK, weightsK, ν_fH, nodesH, weightsH, h1K, hmemK, hposK,
      h1H, hmemH, hposH, hmom⟩ :=
    integral_diff_closedPolyhedron_prodChebyshev_eq_face_quadrature hνK hdistK cK hbddK hneK
      hνH hdistH cH hneH hHK polyK hsimK hfaceK polyH hsimH hfaceH a b (hab 0) n
  obtain ⟨K, X, hXP, hTch⟩ := exists_tchakaloffPrefix_of_dense hcomp hint hreg n hP
  obtain ⟨u, ν, Q, w, hu_opt, hu_kkt, hu_eq, h1_le, hle, hQ_mem, hw_pos, hcond, hex⟩ :=
    exists_nnls_quadrature_of_tchakaloffPrefix hcomp hint a b hab n X hTch
  exact ⟨ν_fK, nodesK, weightsK, ν_fH, nodesH, weightsH, K, X, u, ν, Q, w,
    h1K, hmemK, hposK, h1H, hmemH, hposH, hmom, hXP, hu_opt, hu_kkt, hu_eq, h1_le, hle,
    fun j ↦ let ⟨l, hl⟩ := hQ_mem j; ⟨l.1, l.2, by rw [← hXP l, hl]⟩, hw_pos, hcond, hex⟩

/-- Compactness, nonempty interior, and closure-of-interior regularity of a nonempty finite union
of bounded nonempty closed convex polyhedra. -/
theorem iUnionPolyhedron_regular {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {r : ℕ} (hr : 0 < r) {ι : Fin r → Type*} [∀ t, Finite (ι t)]
    {ν : ∀ t, ι t → F} (hν : ∀ t i, ν t i ≠ 0) (c : ∀ t, ι t → ℝ)
    (hbdd : ∀ t, IsBounded (openPolyhedron (ν t) (c t)))
    (hne : ∀ t, (openPolyhedron (ν t) (c t)).Nonempty) :
    let Ω : Set F := ⋃ t : Fin r, closedPolyhedron (ν t) (c t)
    IsCompact Ω ∧ (interior Ω).Nonempty ∧ closure (interior Ω) = Ω := by
  intro Ω
  have hcomp : IsCompact Ω :=
    isCompact_iUnion fun t ↦ isCompact_closedPolyhedron_of_bounded_nonempty (hbdd t) (hne t)
  have hint : (interior Ω).Nonempty := by
    let t₀ : Fin r := ⟨0, hr⟩
    obtain ⟨x₀, hx₀⟩ := hne t₀
    have hx₀_int : x₀ ∈ interior (closedPolyhedron (ν t₀) (c t₀)) := by
      rwa [interior_closedPolyhedron (hν t₀) (c t₀)]
    exact ⟨x₀,
      interior_mono (Set.subset_iUnion (fun t ↦ closedPolyhedron (ν t) (c t)) t₀) hx₀_int⟩
  have hreg : closure (interior Ω) = Ω := by
    refine Subset.antisymm (closure_minimal interior_subset hcomp.isClosed) fun x hx ↦ ?_
    obtain ⟨t, ht⟩ := Set.mem_iUnion.mp hx
    have hx_cl : x ∈ closure (interior (closedPolyhedron (ν t) (c t))) := by
      rwa [closure_interior_closedPolyhedron_eq (hν t) (hne t)]
    exact closure_mono
      (interior_mono (Set.subset_iUnion (fun s ↦ closedPolyhedron (ν s) (c s)) t)) hx_cl
  exact ⟨hcomp, hint, hreg⟩

/-- **End-to-end Algorithm TetraFreeQ on almost-disjoint finite unions of convex polyhedra**
`Ω = ⋃ t : Fin r, closedPolyhedron (νf t) (cf t)` (`0 < r`): boundary face quadratures compute
`chebyshevMoments Ω` without tetrahedralization, a dense sample prefix is Tchakaloff-sufficient,
and NNLS produces a sparse positive PI rule on `Ω`. -/
theorem tetrafreeQ_iUnion_convexPolyhedron {r : ℕ} (hr : 0 < r) {ι : Fin r → Type*}
    [∀ t, Fintype (ι t)] {νf : ∀ t, ι t → EuclideanSpace ℝ (Fin 3)} (hνf : ∀ t i, ‖νf t i‖ = 1)
    (hdist : ∀ t, Pairwise fun i j ↦ νf t i ≠ νf t j) (cf : ∀ t, ι t → ℝ)
    (hbdd : ∀ t, IsBounded (openPolyhedron (νf t) (cf t)))
    (hne : ∀ t, (openPolyhedron (νf t) (cf t)).Nonempty)
    (hdisj : Pairwise (Function.onFun (AEDisjoint volume) fun t ↦ closedPolyhedron (νf t) (cf t)))
    {m : ∀ t, ι t → ℕ} [∀ t i, NeZero (m t i)]
    (poly : ∀ t i, Polygon (EuclideanSpace ℝ (Fin 2)) (m t i))
    (hsim : ∀ t i, (poly t i).IsSimple ℝ)
    (hface : ∀ t i, polyhedronFacet (νf t) (cf t) i =ᵐ[μHE[2]]
      (faceRototranslation (hνf t i) (cf t i)).symm '' (planeEmbed3 '' (poly t i).enclosedRegion))
    (a b : Fin 3 → ℝ) (hab : ∀ i, a i ≠ b i) (n : ℕ)
    {P : ℕ → ↥(⋃ t : Fin r, closedPolyhedron (νf t) (cf t))} (hP : DenseRange P) :
    let Ω : Set (EuclideanSpace ℝ (Fin 3)) := ⋃ t : Fin r, closedPolyhedron (νf t) (cf t)
    ∃ (ν_f : ∀ t, ι t → ℕ)
      (nodes : ∀ t i, Fin (ν_f t i) → EuclideanSpace ℝ (Fin 3))
      (weights : ∀ t i, Fin (ν_f t i) → ℝ)
      (K : ℕ) (X : Fin K → Ω) (u : EuclideanSpace ℝ (Fin K))
      (ν : ℕ) (Q : Fin ν → Ω) (w : Fin ν → ℝ),
      (∀ t i, 1 ≤ ν_f t i) ∧
      (∀ t i j, nodes t i j ∈ (faceRototranslation (hνf t i) (cf t i)).symm ''
        (planeEmbed3 '' (poly t i).openEnclosedRegion)) ∧
      (∀ t i j, 0 < weights t i j) ∧
      (∀ α : MultiIndex3 n, chebyshevMoments Ω a b n α =
        ∑ t : Fin r, ∑ i : ι t, (νf t i 0) * ∑ j : Fin (ν_f t i), weights t i j *
          MvPolynomial.eval (nodes t i j).ofLp (prodChebyshevAntideriv a b α.1)) ∧
      (∀ l : Fin K, X l = P l) ∧
      NNLS.IsPrimalOptimal (chebyshevVandermonde a b n X)ᵀ (chebyshevMoments Ω a b n) u ∧
      NNLS.IsKKT (chebyshevVandermonde a b n X)ᵀ (chebyshevMoments Ω a b n) u 0 ∧
      WithLp.toLp 2 ((chebyshevVandermonde a b n X)ᵀ *ᵥ u.ofLp) = chebyshevMoments Ω a b n ∧
      1 ≤ ν ∧ ν ≤ (n + 1) * (n + 2) * (n + 3) / 6 ∧
      (∀ j : Fin ν, Q j ∈ P '' Set.Iio K) ∧ (∀ j : Fin ν, 0 < w j) ∧ quadConditioning w = 1 ∧
      ∀ p ∈ TauCeti.polynomialsDegLE (Fin 3) n,
        ∑ j : Fin ν, w j * p (Q j).1 = ∫ x in Ω, p x := by
  intro Ω
  have hνf0 : ∀ t i, νf t i ≠ 0 := fun t i ↦ norm_ne_zero_iff.mp (hνf t i ▸ one_ne_zero)
  obtain ⟨hcomp, hint, hreg⟩ := iUnionPolyhedron_regular hr hνf0 cf hbdd hne
  obtain ⟨ν_f, nodes, weights, h1f, hmemf, hposf, hmom⟩ :=
    integral_iUnion_closedPolyhedron_prodChebyshev_eq_face_quadrature hνf hdist cf hbdd hne hdisj
      poly hsim hface a b (hab 0) n
  obtain ⟨K, X, hXP, hTch⟩ := exists_tchakaloffPrefix_of_dense hcomp hint hreg n hP
  obtain ⟨u, ν, Q, w, hu_opt, hu_kkt, hu_eq, h1_le, hle, hQ_mem, hw_pos, hcond, hex⟩ :=
    exists_nnls_quadrature_of_tchakaloffPrefix hcomp hint a b hab n X hTch
  exact ⟨ν_f, nodes, weights, K, X, u, ν, Q, w, h1f, hmemf, hposf, hmom, hXP, hu_opt, hu_kkt,
    hu_eq, h1_le, hle, fun j ↦ let ⟨l, hl⟩ := hQ_mem j; ⟨l.1, l.2, by rw [← hXP l, hl]⟩,
    hw_pos, hcond, fun p hp ↦ (hex p hp).symm⟩

/-- **End-to-end Algorithm TetraFreeQ on bounded polygonal BV domains**: combines BV polygonal
moment reduction, Wilhelmsen's theorem, and NNLS sparse KKT moment-matching. -/
theorem tetrafreeQ_bvDomain {ι : Type*} [Fintype ι] {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ_comp : IsCompact Ω) (hΩ_int : (interior Ω).Nonempty)
    (hΩ_reg : closure (interior Ω) = Ω)
    (hΩ_per : TauCeti.perimeter volume (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) Ω < ⊤)
    {νf : ι → EuclideanSpace ℝ (Fin 3)} (hνf : ∀ i, ‖νf i‖ = 1) (cf : ι → ℝ)
    {m : ι → ℕ} [∀ i, NeZero (m i)]
    (poly : ∀ i, Polygon (EuclideanSpace ℝ (Fin 2)) (m i)) (hsim : ∀ i, (poly i).IsSimple ℝ)
    (hmeasure : (TauCeti.variationMeasure volume (⊤ : Opens (EuclideanSpace ℝ (Fin 3)))
        (Ω.indicator 1)).map Subtype.val =
      ∑ i : ι, (μHE[2]).restrict ((faceRototranslation (hνf i) (cf i)).symm ''
        (planeEmbed3 '' (poly i).enclosedRegion)))
    (hnormal : ∀ i, ∀ᵐ x ∂((μHE[2]).restrict ((faceRototranslation (hνf i) (cf i)).symm ''
        (planeEmbed3 '' (poly i).enclosedRegion))),
      TauCeti.outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) Ω x = νf i)
    (a b : Fin 3 → ℝ) (hab : ∀ i, a i ≠ b i) (n : ℕ) {P : ℕ → Ω} (hP : DenseRange P) :
    ∃ (ν_face : ι → ℕ) (nodes_face : ∀ i : ι, Fin (ν_face i) → EuclideanSpace ℝ (Fin 3))
      (weights_face : ∀ i : ι, Fin (ν_face i) → ℝ)
      (K : ℕ) (X : Fin K → Ω) (u : EuclideanSpace ℝ (Fin K))
      (ν : ℕ) (Q : Fin ν → Ω) (w : Fin ν → ℝ),
      (∀ i, 1 ≤ ν_face i) ∧
      (∀ i j, nodes_face i j ∈ (faceRototranslation (hνf i) (cf i)).symm ''
        (planeEmbed3 '' (poly i).openEnclosedRegion)) ∧
      (∀ i j, 0 < weights_face i j) ∧
      (∀ α : MultiIndex3 n, chebyshevMoments Ω a b n α =
        ∑ i : ι, (νf i 0) * ∑ j : Fin (ν_face i), weights_face i j *
          MvPolynomial.eval (nodes_face i j).ofLp (prodChebyshevAntideriv a b α.1)) ∧
      (∀ l, X l = P l) ∧
      NNLS.IsPrimalOptimal (chebyshevVandermonde a b n X)ᵀ (chebyshevMoments Ω a b n) u ∧
      NNLS.IsKKT (chebyshevVandermonde a b n X)ᵀ (chebyshevMoments Ω a b n) u 0 ∧
      WithLp.toLp 2 ((chebyshevVandermonde a b n X)ᵀ *ᵥ u.ofLp) = chebyshevMoments Ω a b n ∧
      1 ≤ ν ∧ ν ≤ (n + 1) * (n + 2) * (n + 3) / 6 ∧
      (∀ j, Q j ∈ P '' Set.Iio K) ∧ (∀ j, 0 < w j) ∧ quadConditioning w = 1 ∧
      ∀ p ∈ TauCeti.polynomialsDegLE (Fin 3) n,
        ∫ x in Ω, p x = ∑ j : Fin ν, w j * p (Q j).1 := by
  obtain ⟨ν_face, nodes_face, weights_face, h1f, hmemf, hposf, hmom⟩ :=
    bv_integral_prodChebyshev_eq_face_quadrature hΩ_comp.isClosed.measurableSet.nullMeasurableSet
      hΩ_comp.isBounded hΩ_per hνf cf poly hsim hmeasure hnormal a b (hab 0) n
  obtain ⟨K, X, hXP, hTch⟩ := exists_tchakaloffPrefix_of_dense hΩ_comp hΩ_int hΩ_reg n hP
  obtain ⟨u, ν, Q, w, hu_opt, hu_kkt, hu_eq, h1_le, hle, hQ_mem, hw_pos, hcond, hex⟩ :=
    exists_nnls_quadrature_of_tchakaloffPrefix hΩ_comp hΩ_int a b hab n X hTch
  exact ⟨ν_face, nodes_face, weights_face, K, X, u, ν, Q, w, h1f, hmemf, hposf, hmom,
    hXP, hu_opt, hu_kkt, hu_eq, h1_le, hle, fun j ↦
      let ⟨l, hl⟩ := hQ_mem j; ⟨l.1, l.2, by rw [← hXP l, hl]⟩, hw_pos, hcond, hex⟩

end WilhelmsenAndNNLS

end

end Papers.arxiv_2211_16620

end

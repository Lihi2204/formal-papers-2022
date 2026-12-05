module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zewen Shen, Kirill Serkh, "Rapid evaluation
   of Newtonian potentials on planar domains", arXiv:2208.10443,
   https://arxiv.org/abs/2208.10443, DOI: https://doi.org/10.1137/22M1526666. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.MvPolynomial.AntiLaplacian
public import Mathlib.LinearAlgebra.Lagrange
public import Papers.arxiv_2208_10443.HelsingOjala
public import Papers.arxiv_2208_10443.PoissonGreenIdentity

import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Algebra.MvPolynomial.PDeriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.DistributionalLaplacian

/-!
# Planar Newtonian Potential Algorithm: Anti-Laplacian, Trace Reduction, and Mesh Assembly

Formalization of Sections 4.1, 4.2, 4.3, and 4.4 of `arXiv:2208.10443v4` on evaluating
two-dimensional Newtonian potentials via polynomial anti-Laplacians, Green's third identity,
straight-edge 1-D trace interpolation, affine bounding-disk rescaling, multi-element mesh assembly,
and shared-edge layer-potential merging, together with compiling counterexamples and sharp repairs
for both Section 4.1 statement discrepancies. All declarations live in
`namespace Papers.arxiv_2208_10443`.

## Main declarations

* **Section 4.1 — Monomial anti-Laplacian evaluation, sparsity, and 2-term DP**:
  `evalMvPolyE`, `evalMvPolyC`, `contDiff_evalMvPolyE`, `contDiff_evalMvPolyC`,
  `laplacian_evalMvPolyE_antiLaplacianBalanced`, `laplacian_evalMvPolyC_antiLaplacianBalanced`,
  `evalMvPolyE_antiLaplacianMonomX_sub_Y_two_zero`, `evalMvPolyE_antiLaplacianMonomX_two_zero_ne_Y`,
  `bidegreesLE`, `card_bidegreesLE`, `antiLaplacianMatrixNnz`, `antiLaplacianMatrixNnz_eq_sum`,
  `antiLaplacianMatrixNnz_le`, `antiLaplacianMatrixNnz_four_mul_ge`,
  `cubic_le_antiLaplacianMatrixNnz`, `not_antiLaplacianMatrixNnz_bigO_sq`,
  `antiLaplacianCoeffDPX`, `antiLaplacianCoeffDPX_poisson_eq`,
  `antiLaplacianCoeffDPX_eq_coeff_antiLaplacianX`.
* **Section 4.2 — Bivariate Horner, edge trace interpolation, Green's identity, affine rescaling**:
  `evalHorner1D`, `evalBivariateHorner`, `evalBivariateHorner_eq_sum`, `bivariateHornerMulCount`,
  `edgeTracePoly`, `edgeNormalDerivPoly`, `eval_edgeTracePoly`, `eval_edgeNormalDerivPoly`,
  `natDegree_edgeTracePoly_antiLaplacianBalanced_le`,
  `natDegree_edgeNormalDerivPoly_antiLaplacianBalanced_le`,
  `interpolate_edgeTracePoly_antiLaplacianBalanced`,
  `interpolate_edgeNormalDerivPoly_antiLaplacianBalanced`,
  `planarNewtonianPotential_mvPoly_eq_green`, `planarNewtonianPotential_const_one_unitDisk_zero`,
  `planarNewtonianPotential_const_one_unitDisk_two`, `boundingDiskMap`, `boundingDiskMapInv`,
  `boundingDiskMap_mapsTo_closedBall`, `planarNewtonianPotential_eq_rescaled`,
  `planarNewtonianPotential_eq_rescaled_factor`, `integral_laplacian_eq_boundary_normal_deriv`,
  `planarNewtonianPotential_eq_rescaled_boundary_flux`.
* **Section 4.3 — Multi-element mesh decomposition, interface jump, and shared-edge merging**:
  `planarNewtonianPotential_biUnion_finset`, `planarNewtonianPotential_mesh_green`,
  `interface_jump_unitDisk_annulus_zero`, `reverseCurve`, `deriv_reverseCurve`,
  `curveSpeed_reverseCurve`, `outerUnitNormalParam_reverseCurve`,
  `singleLayerPot_add_reverseCurve`, `doubleLayerPot_add_reverseCurve`,
  `singleLayerPot_add_reverseCurve_eq_zero`, `doubleLayerPot_add_reverseCurve_eq_zero`.
* **Section 4.4 — Time complexity and FMM quadrature source reduction**:
  `bivariateMonomialCount`, `card_bidegreesLE_eq_bivariateMonomialCount`,
  `finrank_restrictTotalDegree_fin_two`, `meshPrecomputationCube_eq_totNodes_mul_sq`,
  `edgeQuadratureNodes_lt_volumeMonomialNodes`, `edgeToVolumeNodeRatio_le`,
  `tendsto_edgeToVolumeNodeRatio_zero`.

## Source correspondence

* `test225.tex` (`arXiv:2208.10443v4`):
  - Section 4.1 (`\label{sec:antilap}`, lines 774–825;
    see `Papers.arxiv_2208_10443.ScaledAntiLaplacian` for the scaled `v4` recurrences):
    `evalMvPolyE`, `evalMvPolyC`, `laplacian_evalMvPolyC_antiLaplacianBalanced`,
    `evalMvPolyE_antiLaplacianMonomX_sub_Y_two_zero`, `bidegreesLE`, `antiLaplacianMatrixNnz`,
    `not_antiLaplacianMatrixNnz_bigO_sq`, `antiLaplacianCoeffDPX`.
  - Section 4.2 (`\label{sec:neareval}`, lines 834–869; affine bounding-disk
    rescaling and boundary flux reduction): `evalBivariateHorner`, `evalBivariateHorner_eq_sum`,
    `edgeTracePoly`, `edgeNormalDerivPoly`, `interpolate_edgeTracePoly_antiLaplacianBalanced`,
    `interpolate_edgeNormalDerivPoly_antiLaplacianBalanced`,
    `planarNewtonianPotential_mvPoly_eq_green`, `boundingDiskMap`, `boundingDiskMapInv`,
    `planarNewtonianPotential_eq_rescaled`, `integral_laplacian_eq_boundary_normal_deriv`,
    `planarNewtonianPotential_eq_rescaled_boundary_flux`.
  - Section 4.3 (`\label{rem:edge}`, lines 885–925): `planarNewtonianPotential_biUnion_finset`,
    `planarNewtonianPotential_mesh_green`, `interface_jump_unitDisk_annulus_zero`, `reverseCurve`,
    `singleLayerPot_add_reverseCurve`, `doubleLayerPot_add_reverseCurve`.
  - Section 4.4 (lines 932–988): `bivariateMonomialCount`,
    `finrank_restrictTotalDegree_fin_two`, `meshPrecomputationCube_eq_totNodes_mul_sq`,
    `edgeQuadratureNodes_lt_volumeMonomialNodes`, `tendsto_edgeToVolumeNodeRatio_zero`.

## Formalization notes

1. **Chained anti-Laplacian equality at `(m, n) = (2, 0)` (`\label{for:antix}` vs
   `\label{for:antiy}`, `test225.tex:780–820`)**: For `(c, d, s, t) = (0, 0, 1, 1)`, at
   `(m, n) = (2, 0)` the `x`-swept recurrence yields $x^4 / 12$ while the `y`-swept recurrence
   yields $x^2 y^2 / 2 - y^4 / 12$, differing by the nonzero harmonic polynomial
   $(x^4 - 6 x^2 y^2 + y^4) / 12$ (`evalMvPolyE_antiLaplacianMonomX_sub_Y_two_zero`); see
   `Papers.arxiv_2208_10443.ScaledAntiLaplacian` for the scaled `(0, 0)` and `(2, 2)`
   disproofs (`m ≥ 2, n ≥ 2`).
2. **Sparsity of the precomputed anti-Laplacian matrix (`test225.tex:819`, within lines
   780–820)**: `test225.tex:819` states $O(N^2)$ nonzeros, whereas even
   `MvPolynomial.antiLaplacianMonomBalanced` has
   $\sum_{m + n \le N} (\lfloor \min(m, n) / 2 \rfloor + 1) = \Theta(N^3)$ nonzeros
   (`not_antiLaplacianMatrixNnz_bigO_sq`). The two-term dynamic-programming recurrence
   `antiLaplacianCoeffDPX` nevertheless evaluates the coefficients in $O(N^2)$ time ($O(1)$
   operations per output bidegree).
-/

@[expose] public section

namespace Papers.arxiv_2208_10443

open MeasureTheory Set
open scoped Pointwise Polynomial Topology

/-! ### Polynomial Anti-Laplacian Evaluation, Sparsity Bounds, and 2-Term DP -/

section AntiLaplacianAlgorithm

/-- Evaluation of a real bivariate polynomial `p : MvPolynomial (Fin 2) ℝ` on
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def evalMvPolyE (p : MvPolynomial (Fin 2) ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  MvPolynomial.eval x p

/-- Definitional expansion of `evalMvPolyE`. -/
theorem evalMvPolyE_def (p : MvPolynomial (Fin 2) ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    evalMvPolyE p x = MvPolynomial.eval x p := rfl

@[simp, grind =]
theorem evalMvPolyE_apply (p : MvPolynomial (Fin 2) ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    evalMvPolyE p x = MvPolynomial.eval x p := rfl

/-- Evaluation of a real bivariate polynomial `p : MvPolynomial (Fin 2) ℝ` on `ℂ` via
`toComplexLinearIsometryEquiv.symm`. -/
noncomputable def evalMvPolyC (p : MvPolynomial (Fin 2) ℝ) (z : ℂ) : ℝ :=
  MvPolynomial.eval (toComplexLinearIsometryEquiv.symm z) p

/-- Definitional expansion of `evalMvPolyC`. -/
theorem evalMvPolyC_def (p : MvPolynomial (Fin 2) ℝ) (z : ℂ) :
    evalMvPolyC p z =
      MvPolynomial.eval (toComplexLinearIsometryEquiv.symm z) p := rfl

@[simp, grind =]
theorem evalMvPolyC_apply (p : MvPolynomial (Fin 2) ℝ) (z : ℂ) :
    evalMvPolyC p z =
      MvPolynomial.eval (toComplexLinearIsometryEquiv.symm z) p := rfl

/-- Compatibility of `evalMvPolyC` with `evalMvPolyE` under `BoundaryElement.toComplex`. -/
@[grind =]
theorem evalMvPolyC_toComplex (p : MvPolynomial (Fin 2) ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    evalMvPolyC p (BoundaryElement.toComplex x) = evalMvPolyE p x := by
  rw [evalMvPolyC_def, evalMvPolyE_def, symm_toComplex_apply]

/-- Arbitrary-order smoothness of `evalMvPolyE p` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_evalMvPolyE {n : WithTop ℕ∞} (p : MvPolynomial (Fin 2) ℝ) :
    ContDiff ℝ n (evalMvPolyE p) :=
  (AnalyticOnNhd.eval_continuousLinearMap
    (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap p).contDiff

/-- Arbitrary-order smoothness of `evalMvPolyC p` on `ℂ`. -/
theorem contDiff_evalMvPolyC {n : WithTop ℕ∞} (p : MvPolynomial (Fin 2) ℝ) :
    ContDiff ℝ n (evalMvPolyC p) :=
  (contDiff_evalMvPolyE p).comp toComplexLinearIsometryEquiv.symm.contDiff

/-- Euclidean differential Laplacian identity for `MvPolynomial.antiLaplacianBalanced`:
$\Delta(\mathrm{evalMvPolyE}(\nabla^{-2} f)) = \mathrm{evalMvPolyE}(f)$. -/
@[simp, grind =]
theorem laplacian_evalMvPolyE_antiLaplacianBalanced (f : MvPolynomial (Fin 2) ℝ) :
    Laplacian.laplacian (evalMvPolyE (MvPolynomial.antiLaplacianBalanced f)) =
      evalMvPolyE f :=
  MvPolynomial.laplacian_eval_antiLaplacianBalanced f

/-- Complex-plane differential Laplacian identity for `MvPolynomial.antiLaplacianBalanced`:
$\Delta(\mathrm{evalMvPolyC}(\nabla^{-2} f)) = \mathrm{evalMvPolyC}(f)$. -/
@[simp, grind =]
theorem laplacian_evalMvPolyC_antiLaplacianBalanced (f : MvPolynomial (Fin 2) ℝ) :
    Laplacian.laplacian (evalMvPolyC (MvPolynomial.antiLaplacianBalanced f)) =
      evalMvPolyC f := by
  have heq : evalMvPolyC (MvPolynomial.antiLaplacianBalanced f) =
      evalMvPolyE (MvPolynomial.antiLaplacianBalanced f) ∘
        toComplexLinearIsometryEquiv.symm := rfl
  rw [heq, TauCeti.laplacian_comp_linearIsometryEquiv_right,
    laplacian_evalMvPolyE_antiLaplacianBalanced]
  rfl

/-- Difference between the `x`-swept and `y`-swept monomial anti-Laplacians at bidegree `(2, 0)`:
at any `x : EuclideanSpace ℝ (Fin 2)`, `antiLaplacianMonomX ℝ 2 0` evaluates to $x_0^4 / 12$
whereas `antiLaplacianMonomY ℝ 2 0` evaluates to $x_0^2 x_1^2 / 2 - x_1^4 / 12$, differing by the
degree-$4$ harmonic polynomial $(x_0^4 - 6 x_0^2 x_1^2 + x_1^4) / 12$. -/
theorem evalMvPolyE_antiLaplacianMonomX_sub_Y_two_zero (x : EuclideanSpace ℝ (Fin 2)) :
    evalMvPolyE (MvPolynomial.antiLaplacianMonomX ℝ 2 0) x -
        evalMvPolyE (MvPolynomial.antiLaplacianMonomY ℝ 2 0) x =
      (x 0 ^ 4 - 6 * x 0 ^ 2 * x 1 ^ 2 + x 1 ^ 4) / 12 := by
  rw [evalMvPolyE_def, evalMvPolyE_def, MvPolynomial.antiLaplacianMonomX_two_zero,
    MvPolynomial.antiLaplacianMonomY_two_zero]
  simp only [Algebra.smul_def, ← MvPolynomial.C_eq_algebraMap, map_sub, map_mul, map_pow,
    MvPolynomial.eval_C, MvPolynomial.eval_X]
  norm_num
  ring

/-- Non-coincidence of the `x`-swept and `y`-swept monomial anti-Laplacian polynomial functions at
bidegree `(2, 0)` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem evalMvPolyE_antiLaplacianMonomX_two_zero_ne_Y :
    evalMvPolyE (MvPolynomial.antiLaplacianMonomX ℝ 2 0) ≠
      evalMvPolyE (MvPolynomial.antiLaplacianMonomY ℝ 2 0) := by
  intro h
  have hval := congrFun h !₂[(1 : ℝ), 0]
  have hdiff := evalMvPolyE_antiLaplacianMonomX_sub_Y_two_zero !₂[(1 : ℝ), 0]
  rw [hval, sub_self] at hdiff
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hdiff
  norm_num at hdiff

/-- Finite set of nonnegative integer bidegrees `(m, n)` of total degree `m + n ≤ N`. -/
def bidegreesLE (N : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter fun mn ↦ mn.1 + mn.2 ≤ N

/-- Definitional expansion of `bidegreesLE`. -/
theorem bidegreesLE_def (N : ℕ) :
    bidegreesLE N =
      (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter fun mn ↦ mn.1 + mn.2 ≤ N :=
  rfl

@[simp, grind =]
theorem mem_bidegreesLE_iff {N : ℕ} {mn : ℕ × ℕ} :
    mn ∈ bidegreesLE N ↔ mn.1 + mn.2 ≤ N := by
  rw [bidegreesLE_def, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  omega

/-- Number of bivariate monomials of total degree at most `N`: $(N + 1)(N + 2) / 2$. -/
def bivariateMonomialCount (N : ℕ) : ℕ :=
  (N + 1) * (N + 2) / 2

/-- Definitional expansion of `bivariateMonomialCount`. -/
theorem bivariateMonomialCount_def (N : ℕ) :
    bivariateMonomialCount N = (N + 1) * (N + 2) / 2 := rfl

@[simp, grind =]
theorem bivariateMonomialCount_zero : bivariateMonomialCount 0 = 1 := rfl

/-- Step identity `bivariateMonomialCount (N + 1) = bivariateMonomialCount N + (N + 2)`. -/
theorem bivariateMonomialCount_succ (N : ℕ) :
    bivariateMonomialCount (N + 1) = bivariateMonomialCount N + (N + 2) := by
  rw [bivariateMonomialCount_def, bivariateMonomialCount_def]
  have heq : (N + 1 + 1) * (N + 1 + 2) = (N + 1) * (N + 2) + 2 * (N + 2) := by ring
  rw [heq, Nat.add_mul_div_left _ _ two_pos]

/-- Exact cardinality of `bidegreesLE N`: `#(bidegreesLE N) = (N + 1)(N + 2) / 2`. -/
@[simp, grind =]
theorem card_bidegreesLE (N : ℕ) : (bidegreesLE N).card = (N + 1) * (N + 2) / 2 := by
  induction N with
  | zero =>
    have h0 : bidegreesLE 0 = {(0, 0)} := by
      ext ⟨m, n⟩
      simp only [mem_bidegreesLE_iff, Finset.mem_singleton, Prod.mk.injEq]
      omega
    simp [h0]
  | succ N ih =>
    have hpart : bidegreesLE (N + 1) =
        bidegreesLE N ∪ (Finset.range (N + 2)).image (fun m ↦ (m, N + 1 - m)) := by
      ext ⟨m, n⟩
      simp only [Finset.mem_union, mem_bidegreesLE_iff, Finset.mem_image, Finset.mem_range,
        Prod.mk.injEq]
      constructor
      · intro hle
        rcases lt_or_eq_of_le hle with hlt | heq
        · exact Or.inl (by omega)
        · exact Or.inr ⟨m, by omega, rfl, by omega⟩
      · rintro (hle | ⟨k, hk, rfl, rfl⟩) <;> omega
    have hdisj : Disjoint (bidegreesLE N)
        ((Finset.range (N + 2)).image (fun m ↦ (m, N + 1 - m))) := by
      rw [Finset.disjoint_left]
      rintro ⟨m, n⟩ h1 h2
      simp only [mem_bidegreesLE_iff, Finset.mem_image, Finset.mem_range, Prod.mk.injEq] at h1 h2
      rcases h2 with ⟨k, hk, rfl, rfl⟩
      omega
    have hinj : Function.Injective (fun m : ℕ ↦ (m, N + 1 - m)) :=
      fun _ _ h ↦ (Prod.mk.inj h).1
    rw [hpart, Finset.card_union_of_disjoint hdisj, ih, Finset.card_image_of_injective _ hinj,
      Finset.card_range, ← bivariateMonomialCount_def, ← bivariateMonomialCount_succ,
      bivariateMonomialCount_def]

/-- Total number of nonzero entries in the balanced monomial anti-Laplacian matrix mapping degree
`≤ N` bivariate monomials to degree `≤ N + 2` bivariate monomials. -/
noncomputable def antiLaplacianMatrixNnz (N : ℕ) : ℕ :=
  ∑ mn ∈ bidegreesLE N, (MvPolynomial.antiLaplacianMonomBalanced ℝ mn.1 mn.2).support.card

/-- Definitional expansion of `antiLaplacianMatrixNnz`. -/
theorem antiLaplacianMatrixNnz_def (N : ℕ) :
    antiLaplacianMatrixNnz N =
      ∑ mn ∈ bidegreesLE N, (MvPolynomial.antiLaplacianMonomBalanced ℝ mn.1 mn.2).support.card :=
  rfl

/-- Exact combinatorial formula for `antiLaplacianMatrixNnz N`:
$\sum_{m + n \le N} (\lfloor \min(m, n) / 2 \rfloor + 1)$. -/
theorem antiLaplacianMatrixNnz_eq_sum (N : ℕ) :
    antiLaplacianMatrixNnz N = ∑ mn ∈ bidegreesLE N, (min mn.1 mn.2 / 2 + 1) := by
  rw [antiLaplacianMatrixNnz_def]
  exact Finset.sum_congr rfl fun mn _ ↦
    MvPolynomial.card_support_antiLaplacianMonomBalanced ℝ mn.1 mn.2

/-- Cubic upper bound on `antiLaplacianMatrixNnz N`:
$\mathrm{nnz}(N) \le (N / 2 + 1) \cdot \frac{(N + 1)(N + 2)}{2}$. -/
theorem antiLaplacianMatrixNnz_le (N : ℕ) :
    antiLaplacianMatrixNnz N ≤ (N / 2 + 1) * ((N + 1) * (N + 2) / 2) := by
  rw [antiLaplacianMatrixNnz_eq_sum]
  calc ∑ mn ∈ bidegreesLE N, (min mn.1 mn.2 / 2 + 1)
      ≤ ∑ _mn ∈ bidegreesLE N, (N / 2 + 1) := by
        refine Finset.sum_le_sum fun mn hmn ↦ ?_
        rw [mem_bidegreesLE_iff] at hmn
        have hmin : min mn.1 mn.2 ≤ N := (min_le_left _ _).trans (by omega)
        exact Nat.add_le_add_right (Nat.div_le_div_right hmin) 1
    _ = (bidegreesLE N).card * (N / 2 + 1) := by rw [Finset.sum_const, smul_eq_mul]
    _ = (N / 2 + 1) * ((N + 1) * (N + 2) / 2) := by rw [card_bidegreesLE, mul_comm]

/-- Monotonicity of `antiLaplacianMatrixNnz`. -/
theorem antiLaplacianMatrixNnz_mono {M N : ℕ} (h : M ≤ N) :
    antiLaplacianMatrixNnz M ≤ antiLaplacianMatrixNnz N := by
  rw [antiLaplacianMatrixNnz_eq_sum, antiLaplacianMatrixNnz_eq_sum]
  refine Finset.sum_le_sum_of_subset fun mn hmn ↦ ?_
  rw [mem_bidegreesLE_iff] at hmn ⊢
  omega

/-- Cubic lower bound on `antiLaplacianMatrixNnz (4 * k)`: the central square
$[k, 2k] \times [k, 2k] \subseteq \mathrm{bidegreesLE}(4k)$ contributes at least
$(k + 1)^2 (k / 2 + 1)$ nonzero entries. -/
theorem antiLaplacianMatrixNnz_four_mul_ge (k : ℕ) :
    (k + 1) * (k + 1) * (k / 2 + 1) ≤ antiLaplacianMatrixNnz (4 * k) := by
  rw [antiLaplacianMatrixNnz_eq_sum]
  let box : Finset (ℕ × ℕ) := Finset.Icc k (2 * k) ×ˢ Finset.Icc k (2 * k)
  have hsub : box ⊆ bidegreesLE (4 * k) := fun mn hmn ↦ by
    simp only [box, Finset.mem_product, Finset.mem_Icc] at hmn
    rw [mem_bidegreesLE_iff]
    omega
  have hcard : box.card = (k + 1) * (k + 1) := by
    have hk : 2 * k + 1 - k = k + 1 := by omega
    simp only [box, Finset.card_product, Nat.card_Icc, hk]
  calc (k + 1) * (k + 1) * (k / 2 + 1)
      = ∑ _mn ∈ box, (k / 2 + 1) := by rw [Finset.sum_const, hcard, smul_eq_mul]
    _ ≤ ∑ mn ∈ box, (min mn.1 mn.2 / 2 + 1) := by
        refine Finset.sum_le_sum fun mn hmn ↦ ?_
        simp only [box, Finset.mem_product, Finset.mem_Icc] at hmn
        have hmin : k ≤ min mn.1 mn.2 := le_min hmn.1.1 hmn.2.1
        exact Nat.add_le_add_right (Nat.div_le_div_right hmin) 1
    _ ≤ ∑ mn ∈ bidegreesLE (4 * k), (min mn.1 mn.2 / 2 + 1) :=
        Finset.sum_le_sum_of_subset hsub

/-- Uniform cubic lower bound `(N / 4) ^ 3 / 2 ≤ antiLaplacianMatrixNnz N` for every `N : ℕ`. -/
theorem cubic_le_antiLaplacianMatrixNnz (N : ℕ) :
    (N / 4) ^ 3 / 2 ≤ antiLaplacianMatrixNnz N := by
  set k := N / 4
  have h1 : k ^ 3 / 2 ≤ (k + 1) * (k + 1) * (k / 2 + 1) := by
    have hk2 : k ≤ 2 * (k / 2 + 1) := by omega
    have hmul : k ^ 3 ≤ 2 * ((k + 1) * (k + 1) * (k / 2 + 1)) := by nlinarith
    omega
  exact h1.trans ((antiLaplacianMatrixNnz_four_mul_ge k).trans
    (antiLaplacianMatrixNnz_mono (Nat.mul_div_le N 4)))

/-- Non-quadratic growth of `antiLaplacianMatrixNnz`: there exists no constant `C : ℝ` bounding
`antiLaplacianMatrixNnz N` by `C * (N + 1) ^ 2` for all `N : ℕ`, because `antiLaplacianMatrixNnz`
grows cubically as $\Theta(N^3)$. -/
theorem not_antiLaplacianMatrixNnz_bigO_sq :
    ¬ ∃ C : ℝ, ∀ N : ℕ, (antiLaplacianMatrixNnz N : ℝ) ≤ C * ((N : ℝ) + 1) ^ 2 := by
  rintro ⟨C, hC⟩
  have hC_nonneg : 0 ≤ C := by
    have h0 := hC 0
    have hnnz0 : (0 : ℝ) ≤ antiLaplacianMatrixNnz 0 := Nat.cast_nonneg _
    simpa using hnnz0.trans h0
  set k : ℕ := Nat.ceil (50 * (C + 1)) + 2
  have hk_gt : 50 * (C + 1) < (k : ℝ) := by
    have hle : 50 * (C + 1) ≤ (Nat.ceil (50 * (C + 1)) : ℝ) := Nat.le_ceil _
    push_cast [k]; linarith
  have hge_nat := antiLaplacianMatrixNnz_four_mul_ge k
  have hk_div : k ≤ 2 * (k / 2 + 1) := by omega
  have hge_real : ((k : ℝ) + 1) ^ 2 * ((k : ℝ) / 2) ≤ (antiLaplacianMatrixNnz (4 * k) : ℝ) := by
    have hge_cast : (((k + 1) * (k + 1) * (k / 2 + 1) : ℕ) : ℝ) ≤
        (antiLaplacianMatrixNnz (4 * k) : ℝ) := Nat.cast_le.mpr hge_nat
    have hk_half : (k : ℝ) / 2 ≤ ((k / 2 + 1 : ℕ) : ℝ) := by
      have : (k : ℝ) ≤ 2 * ((k / 2 + 1 : ℕ) : ℝ) := by exact_mod_cast hk_div
      linarith
    have hprod : ((k : ℝ) + 1) ^ 2 * ((k : ℝ) / 2) ≤
        (((k + 1) * (k + 1) * (k / 2 + 1) : ℕ) : ℝ) := by
      have h1 : (((k + 1) * (k + 1) * (k / 2 + 1) : ℕ) : ℝ) =
          ((k : ℝ) + 1) ^ 2 * ((k / 2 + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [h1]
      exact mul_le_mul_of_nonneg_left hk_half (sq_nonneg _)
    exact hprod.trans hge_cast
  have hle_real := hC (4 * k)
  push_cast at hle_real
  have hquad : (4 * (k : ℝ) + 1) ^ 2 ≤ 25 * ((k : ℝ) + 1) ^ 2 := by
    nlinarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k]
  have hub : C * (4 * (k : ℝ) + 1) ^ 2 ≤ 25 * C * ((k : ℝ) + 1) ^ 2 := by nlinarith
  have hpos_sq : 0 < ((k : ℝ) + 1) ^ 2 := by positivity
  nlinarith

/-- Two-term dynamic-programming recurrence computing the `x`-swept anti-Laplacian monomial
coefficients of a bivariate polynomial with coefficient table `c : ℕ → ℕ → ℝ` in $O(1)$ arithmetic
operations per output bidegree `(p, q)`. -/
noncomputable def antiLaplacianCoeffDPX (c : ℕ → ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | 1, _ => 0
  | p + 2, q =>
      (c p q - ((q : ℝ) + 2) * ((q : ℝ) + 1) * antiLaplacianCoeffDPX c p (q + 2)) /
        (((p : ℝ) + 2) * ((p : ℝ) + 1))

/-- Definitional vanishing of `antiLaplacianCoeffDPX` at `p = 0`. -/
theorem antiLaplacianCoeffDPX_def_zero (c : ℕ → ℕ → ℝ) (q : ℕ) :
    antiLaplacianCoeffDPX c 0 q = 0 := rfl

@[simp, grind =]
theorem antiLaplacianCoeffDPX_zero (c : ℕ → ℕ → ℝ) (q : ℕ) :
    antiLaplacianCoeffDPX c 0 q = 0 := rfl

@[simp, grind =]
theorem antiLaplacianCoeffDPX_one (c : ℕ → ℕ → ℝ) (q : ℕ) :
    antiLaplacianCoeffDPX c 1 q = 0 := rfl

/-- Constant-time ($O(1)$) recurrence step of `antiLaplacianCoeffDPX` at `(p + 2, q)`. -/
@[simp, grind =]
theorem antiLaplacianCoeffDPX_add_two (c : ℕ → ℕ → ℝ) (p q : ℕ) :
    antiLaplacianCoeffDPX c (p + 2) q =
      (c p q - ((q : ℝ) + 2) * ((q : ℝ) + 1) * antiLaplacianCoeffDPX c p (q + 2)) /
        (((p : ℝ) + 2) * ((p : ℝ) + 1)) := rfl

/-- Exact discrete Poisson equation satisfied by `antiLaplacianCoeffDPX`: for all `m, n : ℕ`,
$(m + 2)(m + 1)\,u(m + 2, n) + (n + 2)(n + 1)\,u(m, n + 2) = c(m, n)$. -/
theorem antiLaplacianCoeffDPX_poisson_eq (c : ℕ → ℕ → ℝ) (m n : ℕ) :
    ((m : ℝ) + 2) * ((m : ℝ) + 1) * antiLaplacianCoeffDPX c (m + 2) n +
        ((n : ℝ) + 2) * ((n : ℝ) + 1) * antiLaplacianCoeffDPX c m (n + 2) =
      c m n := by
  rw [antiLaplacianCoeffDPX_add_two]
  have hm : (((m : ℝ) + 2) * ((m : ℝ) + 1)) ≠ 0 := by positivity
  field_simp [hm]
  ring

private lemma coeff_laplacian_fin_two (u : MvPolynomial (Fin 2) ℝ) (m n : ℕ) :
    (MvPolynomial.laplacian u).coeff (Finsupp.single 0 m + Finsupp.single 1 n) =
      ((m : ℝ) + 2) * ((m : ℝ) + 1) *
          u.coeff (Finsupp.single 0 (m + 2) + Finsupp.single 1 n) +
        ((n : ℝ) + 2) * ((n : ℝ) + 1) *
          u.coeff (Finsupp.single 0 m + Finsupp.single 1 (n + 2)) := by
  let s : Fin 2 →₀ ℕ := Finsupp.single 0 m + Finsupp.single 1 n
  have hadd : (MvPolynomial.laplacian u).coeff s =
      ((MvPolynomial.pderiv 0) ((MvPolynomial.pderiv 0) u)).coeff s +
        ((MvPolynomial.pderiv 1) ((MvPolynomial.pderiv 1) u)).coeff s := by
    rw [MvPolynomial.laplacian_apply, Fin.sum_univ_two]
    exact congrArg (fun f : (Fin 2 →₀ ℕ) →₀ ℝ ↦ f s)
      (AddMonoidAlgebra.coeff_add
        ((MvPolynomial.pderiv 0) ((MvPolynomial.pderiv 0) u))
        ((MvPolynomial.pderiv 1) ((MvPolynomial.pderiv 1) u)))
  rw [hadd, MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv,
    MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv]
  have hs0 : s + Finsupp.single (0 : Fin 2) 1 + Finsupp.single (0 : Fin 2) 1 =
      Finsupp.single 0 (m + 2) + Finsupp.single 1 n := by ext i; fin_cases i <;> simp [s]
  have hs1 : s + Finsupp.single (1 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1 =
      Finsupp.single 0 m + Finsupp.single 1 (n + 2) := by ext i; fin_cases i <;> simp [s]
  have ha0 : (s + Finsupp.single (0 : Fin 2) (1 : ℕ)) 0 = m + 1 := by simp [s]
  have hb0 : s 0 = m := by simp [s]
  have ha1 : (s + Finsupp.single (1 : Fin 2) (1 : ℕ)) 1 = n + 1 := by simp [s]
  have hb1 : s 1 = n := by simp [s]
  rw [hs0, hs1, ha0, hb0, ha1, hb1]; push_cast; ring

private lemma coeff_antiLaplacianMonomX_lt_two {m n p q : ℕ} (hp : p < 2) :
    (MvPolynomial.antiLaplacianMonomX ℝ m n).coeff
      (Finsupp.single 0 p + Finsupp.single 1 q) = 0 := by
  rw [MvPolynomial.antiLaplacianMonomX_def, MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [MvPolynomial.coeff_smul, smul_eq_mul, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul,
    MvPolynomial.coeff_monomial]
  split_ifs with heq
  · have h0 := congrArg (fun s : Fin 2 →₀ ℕ ↦ s 0) heq
    simp only [Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (show (0 : Fin 2) ≠ 1 by decide)] at h0
    omega
  · simp

private lemma coeff_antiLaplacianX_lt_two (f : MvPolynomial (Fin 2) ℝ) {p q : ℕ} (hp : p < 2) :
    (MvPolynomial.antiLaplacianX f).coeff (Finsupp.single 0 p + Finsupp.single 1 q) = 0 := by
  rw [MvPolynomial.antiLaplacianX_apply, MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  rw [MvPolynomial.coeff_smul, coeff_antiLaplacianMonomX_lt_two hp, smul_zero]

/-- Exact equivalence between `antiLaplacianCoeffDPX` and `MvPolynomial.antiLaplacianX`: for every
bivariate polynomial `f : MvPolynomial (Fin 2) ℝ` and every bidegree `(p, q)`,
`antiLaplacianCoeffDPX` applied to `f`'s monomial coefficients equals the `(p, q)` monomial
coefficient of `MvPolynomial.antiLaplacianX f`. -/
theorem antiLaplacianCoeffDPX_eq_coeff_antiLaplacianX (f : MvPolynomial (Fin 2) ℝ) :
    ∀ p q : ℕ,
      antiLaplacianCoeffDPX (fun m n ↦ f.coeff (Finsupp.single 0 m + Finsupp.single 1 n)) p q =
        (MvPolynomial.antiLaplacianX f).coeff (Finsupp.single 0 p + Finsupp.single 1 q)
  | 0, q => (coeff_antiLaplacianX_lt_two f (by omega)).symm
  | 1, q => (coeff_antiLaplacianX_lt_two f (by omega)).symm
  | p + 2, q => by
      have hlap := coeff_laplacian_fin_two (MvPolynomial.antiLaplacianX f) p q
      rw [MvPolynomial.laplacian_antiLaplacianX] at hlap
      have ih := antiLaplacianCoeffDPX_eq_coeff_antiLaplacianX f p (q + 2)
      rw [antiLaplacianCoeffDPX_add_two, ih, hlap]
      have hp : (((p : ℝ) + 2) * ((p : ℝ) + 1)) ≠ 0 := by positivity
      field_simp [hp]
      ring

end AntiLaplacianAlgorithm

/-! ### Bivariate Horner Evaluation, Edge Trace Interpolation, and Affine Rescaling -/

section NearEvaluationAndRescaling

/-- Inner 1-D Horner scheme evaluating $\sum_{n=0}^{M} b(n)\,y^n$ using $M$ multiplications. -/
def evalHorner1D (b : ℕ → ℝ) (y : ℝ) : ℕ → ℝ
  | 0 => b 0
  | k + 1 => b 0 + y * evalHorner1D (fun j ↦ b (j + 1)) y k

/-- Definitional base case of `evalHorner1D`. -/
theorem evalHorner1D_def_zero (b : ℕ → ℝ) (y : ℝ) :
    evalHorner1D b y 0 = b 0 := rfl

@[simp, grind =]
theorem evalHorner1D_zero (b : ℕ → ℝ) (y : ℝ) :
    evalHorner1D b y 0 = b 0 := rfl

@[simp, grind =]
theorem evalHorner1D_succ (b : ℕ → ℝ) (y : ℝ) (k : ℕ) :
    evalHorner1D b y (k + 1) = b 0 + y * evalHorner1D (fun j ↦ b (j + 1)) y k := rfl

/-- Exact equivalence between `evalHorner1D` and the 1-D monomial sum $\sum_{n=0}^M b(n)\,y^n$. -/
theorem evalHorner1D_eq_sum (b : ℕ → ℝ) (y : ℝ) :
    ∀ M : ℕ, evalHorner1D b y M = ∑ n ∈ Finset.range (M + 1), b n * y ^ n
  | 0 => by simp
  | k + 1 => by
      rw [evalHorner1D_succ, evalHorner1D_eq_sum (fun j ↦ b (j + 1)) y k, Finset.mul_sum,
        Finset.sum_range_succ' (fun n ↦ b n * y ^ n) (k + 1), pow_zero, mul_one, add_comm (b 0)]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [pow_succ']
      ring

/-- Nested bivariate Horner scheme evaluating a bivariate polynomial of total degree at most `N`,
$\sum_{m + n \le N} c(m, n)\,x^m y^n = \sum_{m=0}^N x^m \sum_{n=0}^{N - m} c(m, n)\,y^n$. -/
def evalBivariateHorner (N : ℕ) (c : ℕ → ℕ → ℝ) (x y : ℝ) : ℝ :=
  evalHorner1D (fun m ↦ evalHorner1D (c m) y (N - m)) x N

/-- Definitional expansion of `evalBivariateHorner`. -/
theorem evalBivariateHorner_def (N : ℕ) (c : ℕ → ℕ → ℝ) (x y : ℝ) :
    evalBivariateHorner N c x y =
      evalHorner1D (fun m ↦ evalHorner1D (c m) y (N - m)) x N := rfl

@[simp, grind =]
theorem evalBivariateHorner_apply (N : ℕ) (c : ℕ → ℕ → ℝ) (x y : ℝ) :
    evalBivariateHorner N c x y =
      evalHorner1D (fun m ↦ evalHorner1D (c m) y (N - m)) x N := rfl

/-- Exactness of nested bivariate Horner evaluation: `evalBivariateHorner N c x y` equals the
bivariate monomial sum $\sum_{(m, n) \in \mathrm{bidegreesLE}(N)} c(m, n)\,x^m y^n$. -/
theorem evalBivariateHorner_eq_sum (N : ℕ) (c : ℕ → ℕ → ℝ) (x y : ℝ) :
    evalBivariateHorner N c x y =
      ∑ mn ∈ bidegreesLE N, c mn.1 mn.2 * x ^ mn.1 * y ^ mn.2 := by
  rw [evalBivariateHorner_def, evalHorner1D_eq_sum]
  have h1 :
      (∑ m ∈ Finset.range (N + 1), evalHorner1D (c m) y (N - m) * x ^ m) =
        ∑ m ∈ Finset.range (N + 1),
          ∑ n ∈ Finset.range (N - m + 1), c m n * x ^ m * y ^ n := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [evalHorner1D_eq_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun n _ ↦ by ring
  have hsig :
      (∑ m ∈ Finset.range (N + 1), ∑ n ∈ Finset.range (N - m + 1), c m n * x ^ m * y ^ n) =
        ∑ p ∈ (Finset.range (N + 1)).sigma (fun m ↦ Finset.range (N - m + 1)),
          c p.1 p.2 * x ^ p.1 * y ^ p.2 :=
    Finset.sum_sigma' (Finset.range (N + 1)) (fun m ↦ Finset.range (N - m + 1))
      (fun m n ↦ c m n * x ^ m * y ^ n)
  rw [h1, hsig]
  refine Finset.sum_nbij' (fun p ↦ (p.1, p.2)) (fun mn ↦ ⟨mn.1, mn.2⟩)
    (fun p hp ↦ by
      simp only [Finset.mem_sigma, Finset.mem_range] at hp
      rw [mem_bidegreesLE_iff]
      omega)
    (fun mn hmn ↦ by
      rw [mem_bidegreesLE_iff] at hmn
      simp only [Finset.mem_sigma, Finset.mem_range]
      omega)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Total multiplication count of `evalBivariateHorner`: `N` outer multiplications plus
$\sum_{m=0}^N (N - m) = N(N + 1)/2$ inner multiplications, totaling $O(N^2)$ rather than naive
$\Theta(N^3)$. -/
def bivariateHornerMulCount (N : ℕ) : ℕ :=
  N + ∑ m ∈ Finset.range (N + 1), (N - m)

/-- Definitional expansion of `bivariateHornerMulCount`. -/
theorem bivariateHornerMulCount_def (N : ℕ) :
    bivariateHornerMulCount N = N + ∑ m ∈ Finset.range (N + 1), (N - m) := rfl

/-- Closed-form $O(N^2)$ multiplication count of nested bivariate Horner evaluation:
`bivariateHornerMulCount N = N * (N + 3) / 2`. -/
@[simp, grind =]
theorem bivariateHornerMulCount_eq (N : ℕ) :
    bivariateHornerMulCount N = N * (N + 3) / 2 := by
  rw [bivariateHornerMulCount_def]
  induction N with
  | zero => simp
  | succ k ih =>
    have hsum : (∑ m ∈ Finset.range (k + 2), (k + 1 - m)) =
        (k + 1) + ∑ m ∈ Finset.range (k + 1), (k - m) := by
      rw [Finset.sum_range_succ']
      simp [add_comm]
    have hprev : k + ∑ m ∈ Finset.range (k + 1), (k - m) = k * (k + 3) / 2 := ih
    have hstep : (k + 1) * (k + 1 + 3) = k * (k + 3) + 2 * (k + 2) := by ring
    rw [hsum, show k + 1 + (k + 1 + ∑ m ∈ Finset.range (k + 1), (k - m)) =
        (k + ∑ m ∈ Finset.range (k + 1), (k - m)) + (k + 2) by omega,
      hprev, hstep, Nat.add_mul_div_left _ _ two_pos]

/-- Restriction of a bivariate polynomial `φ : MvPolynomial (Fin 2) ℝ` to a straight line
$t \mapsto p_0 + t v$, represented as a univariate polynomial in `ℝ[X]`. -/
noncomputable def edgeTracePoly (φ : MvPolynomial (Fin 2) ℝ)
    (p₀ v : EuclideanSpace ℝ (Fin 2)) : ℝ[X] :=
  MvPolynomial.aeval (fun i : Fin 2 ↦ Polynomial.C (p₀ i) + Polynomial.C (v i) * Polynomial.X) φ

/-- Definitional expansion of `edgeTracePoly`. -/
theorem edgeTracePoly_def (φ : MvPolynomial (Fin 2) ℝ) (p₀ v : EuclideanSpace ℝ (Fin 2)) :
    edgeTracePoly φ p₀ v =
      MvPolynomial.aeval
        (fun i : Fin 2 ↦ Polynomial.C (p₀ i) + Polynomial.C (v i) * Polynomial.X) φ := rfl

/-- Restriction of the directional derivative $\nabla \varphi \cdot n$ along a constant normal
vector `n` to a straight line $t \mapsto p_0 + t v$, represented as a univariate polynomial in
`ℝ[X]`. -/
noncomputable def edgeNormalDerivPoly (φ : MvPolynomial (Fin 2) ℝ)
    (p₀ v n : EuclideanSpace ℝ (Fin 2)) : ℝ[X] :=
  edgeTracePoly (n 0 • MvPolynomial.pderiv 0 φ + n 1 • MvPolynomial.pderiv 1 φ) p₀ v

/-- Definitional expansion of `edgeNormalDerivPoly`. -/
theorem edgeNormalDerivPoly_def (φ : MvPolynomial (Fin 2) ℝ)
    (p₀ v n : EuclideanSpace ℝ (Fin 2)) :
    edgeNormalDerivPoly φ p₀ v n =
      edgeTracePoly (n 0 • MvPolynomial.pderiv 0 φ + n 1 • MvPolynomial.pderiv 1 φ) p₀ v := rfl

/-- Evaluating `edgeTracePoly φ p₀ v` at `t : ℝ` coincides with `evalMvPolyE φ (p₀ + t • v)`. -/
@[simp, grind =]
theorem eval_edgeTracePoly (φ : MvPolynomial (Fin 2) ℝ)
    (p₀ v : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    (edgeTracePoly φ p₀ v).eval t = evalMvPolyE φ (p₀ + t • v) := by
  rw [edgeTracePoly_def, evalMvPolyE_def]
  induction φ using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, mul_comm t (v i)]

/-- Evaluating `edgeNormalDerivPoly φ p₀ v n` at `t : ℝ` coincides with the directional Fréchet
derivative `fderiv ℝ (evalMvPolyE φ) (p₀ + t • v) n`. -/
@[simp, grind =]
theorem eval_edgeNormalDerivPoly (φ : MvPolynomial (Fin 2) ℝ)
    (p₀ v n : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    (edgeNormalDerivPoly φ p₀ v n).eval t = fderiv ℝ (evalMvPolyE φ) (p₀ + t • v) n := by
  rw [edgeNormalDerivPoly_def, eval_edgeTracePoly, evalMvPolyE_def]
  have hf := MvPolynomial.fderiv_eval_euclidean_apply φ (p₀ + t • v) n
  have hfun : evalMvPolyE φ = fun y : EuclideanSpace ℝ (Fin 2) ↦ MvPolynomial.eval y φ := rfl
  have hsmul : ∀ (r : ℝ) (q : MvPolynomial (Fin 2) ℝ),
      MvPolynomial.eval (p₀ + t • v) (r • q) = r * MvPolynomial.eval (p₀ + t • v) q :=
    fun r q ↦ by simp [Algebra.smul_def]
  rw [hfun, hf, Fin.sum_univ_two, map_add, hsmul, hsmul]; ring

/-- Univariate degree bound: restricting any bivariate polynomial `φ` to an affine line produces a
1-D polynomial of `natDegree ≤ φ.totalDegree`. -/
theorem natDegree_edgeTracePoly_le (φ : MvPolynomial (Fin 2) ℝ)
    (p₀ v : EuclideanSpace ℝ (Fin 2)) :
    (edgeTracePoly φ p₀ v).natDegree ≤ φ.totalDegree := by
  rw [edgeTracePoly_def]
  conv_lhs => rw [φ.as_sum]
  rw [map_sum]
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun s hs ↦ ?_⟩
  dsimp only [Function.comp_apply]
  rw [MvPolynomial.aeval_monomial, Polynomial.algebraMap_eq]
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  rw [Finsupp.prod]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  have hterm : ∀ i ∈ s.support,
      ((Polynomial.C (p₀ i) + Polynomial.C (v i) * Polynomial.X) ^ s i).natDegree ≤ s i := by
    intro i _
    refine (Polynomial.natDegree_pow_le).trans ?_
    have h1 : (Polynomial.C (p₀ i) + Polynomial.C (v i) * Polynomial.X).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
      exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    simpa using Nat.mul_le_mul_left (s i) h1
  exact (Finset.sum_le_sum hterm).trans (MvPolynomial.le_totalDegree hs)

/-- Univariate degree bound on `edgeNormalDerivPoly`:
`(edgeNormalDerivPoly φ p₀ v n).natDegree ≤ φ.totalDegree - 1`. -/
theorem natDegree_edgeNormalDerivPoly_le (φ : MvPolynomial (Fin 2) ℝ)
    (p₀ v n : EuclideanSpace ℝ (Fin 2)) :
    (edgeNormalDerivPoly φ p₀ v n).natDegree ≤ φ.totalDegree - 1 := by
  rw [edgeNormalDerivPoly_def]
  refine (natDegree_edgeTracePoly_le _ p₀ v).trans ?_
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  · exact (MvPolynomial.totalDegree_smul_le _ _).trans (MvPolynomial.totalDegree_pderiv_le 0 φ)
  · exact (MvPolynomial.totalDegree_smul_le _ _).trans (MvPolynomial.totalDegree_pderiv_le 1 φ)

/-- Edge-trace degree bound for `MvPolynomial.antiLaplacianBalanced`: when `f.totalDegree ≤ N`,
its restriction to any affine line has `natDegree ≤ N + 2`. -/
theorem natDegree_edgeTracePoly_antiLaplacianBalanced_le
    {f : MvPolynomial (Fin 2) ℝ} {N : ℕ} (hf : f.totalDegree ≤ N)
    (p₀ v : EuclideanSpace ℝ (Fin 2)) :
    (edgeTracePoly (MvPolynomial.antiLaplacianBalanced f) p₀ v).natDegree ≤ N + 2 :=
  (natDegree_edgeTracePoly_le _ p₀ v).trans
    ((MvPolynomial.totalDegree_antiLaplacianBalanced_le f).trans (Nat.add_le_add_right hf 2))

/-- Normal-derivative trace degree bound for `MvPolynomial.antiLaplacianBalanced`: when
`f.totalDegree ≤ N`, its directional derivative along `n` restricted to any affine line has
`natDegree ≤ N + 1`. -/
theorem natDegree_edgeNormalDerivPoly_antiLaplacianBalanced_le
    {f : MvPolynomial (Fin 2) ℝ} {N : ℕ} (hf : f.totalDegree ≤ N)
    (p₀ v n : EuclideanSpace ℝ (Fin 2)) :
    (edgeNormalDerivPoly (MvPolynomial.antiLaplacianBalanced f) p₀ v n).natDegree ≤ N + 1 := by
  refine (natDegree_edgeNormalDerivPoly_le _ p₀ v n).trans ?_
  have hdeg := MvPolynomial.totalDegree_antiLaplacianBalanced_le f
  omega

/-- Exact reproduction of affine-line traces of `MvPolynomial.antiLaplacianBalanced f` (for
`f.totalDegree ≤ N`) by Lagrange interpolation on at least `N + 3` distinct nodes. -/
theorem interpolate_edgeTracePoly_antiLaplacianBalanced
    {ι : Type*} [DecidableEq ι] {s : Finset ι} {ξ : ι → ℝ}
    {f : MvPolynomial (Fin 2) ℝ} {N : ℕ}
    (hf : f.totalDegree ≤ N) (hcard : N + 3 ≤ s.card) (hξ : Set.InjOn ξ s)
    (p₀ v : EuclideanSpace ℝ (Fin 2)) :
    Lagrange.interpolate s ξ
        (fun i ↦ evalMvPolyE (MvPolynomial.antiLaplacianBalanced f) (p₀ + ξ i • v)) =
      edgeTracePoly (MvPolynomial.antiLaplacianBalanced f) p₀ v := by
  symm
  refine Lagrange.eq_interpolate_of_eval_eq _ hξ ?_ fun i _ ↦ eval_edgeTracePoly _ p₀ v (ξ i)
  refine (Polynomial.degree_le_natDegree).trans_lt ?_
  rw [Nat.cast_lt]
  have hdeg := natDegree_edgeTracePoly_antiLaplacianBalanced_le hf p₀ v
  omega

/-- Exact reproduction of affine-line directional-derivative traces of
`MvPolynomial.antiLaplacianBalanced f` (for `f.totalDegree ≤ N`) by Lagrange interpolation on at
least `N + 3` distinct nodes. -/
theorem interpolate_edgeNormalDerivPoly_antiLaplacianBalanced
    {ι : Type*} [DecidableEq ι] {s : Finset ι} {ξ : ι → ℝ}
    {f : MvPolynomial (Fin 2) ℝ} {N : ℕ}
    (hf : f.totalDegree ≤ N) (hcard : N + 3 ≤ s.card) (hξ : Set.InjOn ξ s)
    (p₀ v n : EuclideanSpace ℝ (Fin 2)) :
    Lagrange.interpolate s ξ
        (fun i ↦ fderiv ℝ (evalMvPolyE (MvPolynomial.antiLaplacianBalanced f))
          (p₀ + ξ i • v) n) =
      edgeNormalDerivPoly (MvPolynomial.antiLaplacianBalanced f) p₀ v n := by
  symm
  refine Lagrange.eq_interpolate_of_eval_eq _ hξ ?_ fun i _ ↦
    eval_edgeNormalDerivPoly _ p₀ v n (ξ i)
  refine (Polynomial.degree_le_natDegree).trans_lt ?_
  rw [Nat.cast_lt]
  have hdeg := natDegree_edgeNormalDerivPoly_antiLaplacianBalanced_le hf p₀ v n
  omega

/-- Polynomial planar Newtonian potential via Green's third identity: for any positively oriented
simple closed absolutely continuous Jordan curve `γ` on `[a, b]`, bivariate polynomial `f`, and
`x ∉ γ '' uIcc a b`, the Newtonian potential over the interior Jordan domain equals the interior
indicator of `MvPolynomial.antiLaplacianBalanced f` plus its boundary Green flux integral. -/
theorem planarNewtonianPotential_mvPoly_eq_green
    {γ : ℝ → ℂ} {a b : ℝ} {x : ℂ}
    (hab : a < b) (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hclosed : γ a = γ b) (hinj : InjOn γ (Ico a b))
    (hjordan : TauCeti.Contour.jordanSign γ a b = 1)
    (f : MvPolynomial (Fin 2) ℝ) (hx : x ∉ γ '' uIcc a b) :
    planarNewtonianPotential (TauCeti.filledHull (γ '' uIcc a b) \ (γ '' uIcc a b))
        (evalMvPolyC f) x =
      (TauCeti.filledHull (γ '' uIcc a b) \ (γ '' uIcc a b)).indicator
          (evalMvPolyC (MvPolynomial.antiLaplacianBalanced f)) x +
        ∫ t in a..b,
          poissonGreenBoundaryFlux (evalMvPolyC (MvPolynomial.antiLaplacianBalanced f)) γ x t :=
  green_third_identity_poisson_of_laplacian_eq hab hγ hclosed hinj hjordan isOpen_univ
    (subset_univ _) (contDiff_evalMvPolyC _).contDiffOn hx fun z _ ↦
      congrFun (laplacian_evalMvPolyC_antiLaplacianBalanced f) z

/-- Concrete interior non-vacuity witness on the unit disk (`x = 0`, `f = 1`) for the polynomial
anti-Laplacian Green reduction. -/
theorem planarNewtonianPotential_const_one_unitDisk_zero :
    planarNewtonianPotential (Metric.ball (0 : ℂ) 1) (evalMvPolyC 1) 0 =
      ∫ t in (0 : ℝ)..1,
        poissonGreenBoundaryFlux (evalMvPolyC (MvPolynomial.antiLaplacianBalanced 1))
          (BoundaryElement.toComplex ∘ BoundaryElement.unitCircleCurve) 0 t := by
  have h := green_third_identity_poisson_unitCircle_zero
    (contDiff_evalMvPolyC (n := 2) (MvPolynomial.antiLaplacianBalanced 1))
  rw [laplacian_evalMvPolyC_antiLaplacianBalanced] at h
  have h0 : evalMvPolyC (MvPolynomial.antiLaplacianBalanced 1) 0 = 0 := by
    rw [evalMvPolyC_def, MvPolynomial.antiLaplacianBalanced_one,
      MvPolynomial.antiLaplacianMonomBalanced_zero_zero]
    have hsymm0 : toComplexLinearIsometryEquiv.symm 0 = 0 := map_zero _
    simp [hsymm0]
  rw [h, h0, zero_add]

/-- Concrete exterior non-vacuity witness on the unit disk (`x = 2`, `f = 1`) for the polynomial
anti-Laplacian Green reduction. -/
theorem planarNewtonianPotential_const_one_unitDisk_two :
    planarNewtonianPotential (Metric.ball (0 : ℂ) 1) (evalMvPolyC 1) 2 =
      ∫ t in (0 : ℝ)..1,
        poissonGreenBoundaryFlux (evalMvPolyC (MvPolynomial.antiLaplacianBalanced 1))
          (BoundaryElement.toComplex ∘ BoundaryElement.unitCircleCurve) 2 t := by
  have h := green_third_identity_poisson_unitCircle_two
    (contDiff_evalMvPolyC (n := 2) (MvPolynomial.antiLaplacianBalanced 1))
  rwa [laplacian_evalMvPolyC_antiLaplacianBalanced] at h

/-- Affine disk-rescaling map `T(x) = R⁻¹ * (x - C)` sending `Metric.closedBall C R` into
`Metric.closedBall 0 1` when `0 < R`. -/
noncomputable def boundingDiskMap (C : ℂ) (R : ℝ) (x : ℂ) : ℂ :=
  (R : ℂ)⁻¹ * (x - C)

/-- Definitional expansion of `boundingDiskMap`. -/
theorem boundingDiskMap_def (C : ℂ) (R : ℝ) (x : ℂ) :
    boundingDiskMap C R x = (R : ℂ)⁻¹ * (x - C) := rfl

@[simp, grind =]
theorem boundingDiskMap_apply (C : ℂ) (R : ℝ) (x : ℂ) :
    boundingDiskMap C R x = (R : ℂ)⁻¹ * (x - C) := rfl

/-- Inverse affine disk-rescaling map `T⁻¹(y) = R * y + C`. -/
noncomputable def boundingDiskMapInv (C : ℂ) (R : ℝ) (y : ℂ) : ℂ :=
  (R : ℂ) * y + C

/-- Definitional expansion of `boundingDiskMapInv`. -/
theorem boundingDiskMapInv_def (C : ℂ) (R : ℝ) (y : ℂ) :
    boundingDiskMapInv C R y = (R : ℂ) * y + C := rfl

@[simp, grind =]
theorem boundingDiskMapInv_apply (C : ℂ) (R : ℝ) (y : ℂ) :
    boundingDiskMapInv C R y = (R : ℂ) * y + C := rfl

/-- Left inverse identity `boundingDiskMapInv C R (boundingDiskMap C R x) = x` for `R ≠ 0`. -/
@[grind =]
theorem boundingDiskMapInv_boundingDiskMap {C : ℂ} {R : ℝ} (hR : R ≠ 0) (x : ℂ) :
    boundingDiskMapInv C R (boundingDiskMap C R x) = x := by
  have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR
  rw [boundingDiskMapInv_def, boundingDiskMap_def, ← mul_assoc, mul_inv_cancel₀ hRc, one_mul,
    sub_add_cancel]

/-- Right inverse identity `boundingDiskMap C R (boundingDiskMapInv C R y) = y` for `R ≠ 0`. -/
@[grind =]
theorem boundingDiskMap_boundingDiskMapInv {C : ℂ} {R : ℝ} (hR : R ≠ 0) (y : ℂ) :
    boundingDiskMap C R (boundingDiskMapInv C R y) = y := by
  have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR
  rw [boundingDiskMap_def, boundingDiskMapInv_def, add_sub_cancel_right, ← mul_assoc,
    inv_mul_cancel₀ hRc, one_mul]

/-- `boundingDiskMap C R` maps `Metric.closedBall C R` into `Metric.closedBall 0 1` when `0 < R`. -/
theorem boundingDiskMap_mapsTo_closedBall (C : ℂ) {R : ℝ} (hR : 0 < R) :
    MapsTo (boundingDiskMap C R) (Metric.closedBall C R) (Metric.closedBall 0 1) := by
  intro x hx
  rw [Metric.mem_closedBall, dist_eq_norm] at hx
  rw [Metric.mem_closedBall, dist_zero_right, boundingDiskMap_def, norm_mul, norm_inv,
    Complex.norm_real, Real.norm_of_nonneg hR.le]
  exact inv_mul_le_one_of_le₀ hx hR.le

private lemma measurableSet_image_boundingDiskMap
    {C : ℂ} {R : ℝ} (hR : 0 < R) {Δ : Set ℂ} (hΔ : MeasurableSet Δ) :
    MeasurableSet (boundingDiskMap C R '' Δ) := by
  let e : ℂ ≃ₜ ℂ := (Homeomorph.addRight (-C)).trans
    (Homeomorph.smul (Units.mk0 R⁻¹ (inv_ne_zero hR.ne')))
  have heq : boundingDiskMap C R = ⇑e := by
    funext z
    simp only [e, Homeomorph.trans_apply, Homeomorph.coe_addRight, Homeomorph.smul_apply,
      Units.smul_def, Units.val_mk0, boundingDiskMap_def, Complex.real_smul, Complex.ofReal_inv,
      sub_eq_add_neg]
  rw [heq]
  exact e.toMeasurableEquiv.measurableEmbedding.measurableSet_image.mpr hΔ

private lemma smul_image_sub_eq_image_boundingDiskMap
    (C : ℂ) {R : ℝ} (hR : 0 < R) (Δ : Set ℂ) :
    ((R⁻¹ : ℝ) • ((fun z : ℂ ↦ z - C) '' Δ)) = boundingDiskMap C R '' Δ := by
  ext w
  rw [mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hR.ne'), inv_inv]
  simp only [mem_image, boundingDiskMap_def]
  constructor
  · rintro ⟨x, hx, hwx⟩
    refine ⟨x, hx, ?_⟩
    rw [hwx, Complex.real_smul, ← mul_assoc,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hR.ne'), one_mul]
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x, hx, ?_⟩
    rw [Complex.real_smul, ← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hR.ne'),
      one_mul]

private lemma setIntegral_comp_boundingDiskMapInv
    {C : ℂ} {R : ℝ} (hR : 0 < R) (Δ : Set ℂ) (g : ℂ → ℝ) :
    ∫ y in Δ, g y = R ^ 2 * ∫ y' in boundingDiskMap C R '' Δ, g (boundingDiskMapInv C R y') := by
  have hshift := (measurePreserving_add_right (volume : Measure ℂ) C).setIntegral_preimage_emb
    (measurableEmbedding_addRight C) g Δ
  have hpre : (fun z : ℂ ↦ z + C) ⁻¹' Δ = (fun z : ℂ ↦ z - C) '' Δ := by
    ext z
    simp [sub_eq_iff_eq_add]
  rw [hpre] at hshift
  have hsmul := Measure.setIntegral_comp_smul_of_pos (μ := (volume : Measure ℂ))
    (fun z : ℂ ↦ g (z + C)) ((R⁻¹ : ℝ) • ((fun z : ℂ ↦ z - C) '' Δ)) hR
  have hsmul_set : R • ((R⁻¹ : ℝ) • ((fun z : ℂ ↦ z - C) '' Δ)) = (fun z : ℂ ↦ z - C) '' Δ :=
    smul_inv_smul₀ hR.ne' _
  rw [hsmul_set, smul_image_sub_eq_image_boundingDiskMap C hR Δ, Complex.finrank_real_complex,
    smul_eq_mul] at hsmul
  have hcomp : (fun x : ℂ ↦ g (R • x + C)) = fun y' : ℂ ↦ g (boundingDiskMapInv C R y') := by
    funext y'
    rw [boundingDiskMapInv_def, Complex.real_smul]
  rw [hcomp] at hsmul
  rw [← hshift]
  have hR2 : R ^ 2 ≠ 0 := pow_ne_zero 2 hR.ne'
  rw [hsmul, ← mul_assoc, mul_inv_cancel₀ hR2, one_mul]

private lemma integrableOn_comp_boundingDiskMapInv
    {C : ℂ} {R : ℝ} (hR : 0 < R) {Δ : Set ℂ} (hΔ : MeasurableSet Δ)
    {g : ℂ → ℝ} (hg : IntegrableOn g Δ) :
    IntegrableOn (fun y' ↦ g (boundingDiskMapInv C R y')) (boundingDiskMap C R '' Δ) := by
  have hΔ' : MeasurableSet (boundingDiskMap C R '' Δ) := measurableSet_image_boundingDiskMap hR hΔ
  rw [← integrable_indicator_iff hΔ']
  have hg_ind : Integrable (Δ.indicator g) volume := (integrable_indicator_iff hΔ).mpr hg
  let e2 : ℂ ≃ᵐ ℂ := (Homeomorph.addRight C).toMeasurableEquiv
  have hg_shift : Integrable (fun z : ℂ ↦ Δ.indicator g (z + C)) volume :=
    ((measurePreserving_add_right volume C).integrable_comp_emb e2.measurableEmbedding).mpr hg_ind
  have hg_smul : Integrable (fun y' : ℂ ↦ Δ.indicator g (R • y' + C)) volume :=
    hg_shift.comp_smul hR.ne'
  refine hg_smul.congr (Filter.Eventually.of_forall fun y' ↦ ?_)
  dsimp only
  have hinv : R • y' + C = boundingDiskMapInv C R y' := by
    rw [boundingDiskMapInv_def, Complex.real_smul]
  rw [hinv]
  have hmem : boundingDiskMapInv C R y' ∈ Δ ↔ y' ∈ boundingDiskMap C R '' Δ := by
    constructor
    · intro hy
      exact ⟨boundingDiskMapInv C R y', hy, boundingDiskMap_boundingDiskMapInv hR.ne' y'⟩
    · rintro ⟨x, hx, rfl⟩
      rwa [boundingDiskMapInv_boundingDiskMap hR.ne']
  by_cases hy' : y' ∈ boundingDiskMap C R '' Δ
  · rw [indicator_of_mem (hmem.mpr hy'), indicator_of_mem hy']
  · rw [indicator_of_notMem (mt hmem.mp hy'), indicator_of_notMem hy']

private lemma planarPoissonGreenC_boundingDiskMapInv
    {C x y' : ℂ} {R : ℝ} (hR : 0 < R) (hne : boundingDiskMap C R x ≠ y') :
    planarPoissonGreenC x (boundingDiskMapInv C R y') =
      planarPoissonGreenC (boundingDiskMap C R x) y' +
        (1 / (2 * Real.pi)) * Real.log R := by
  have hdiff : x - boundingDiskMapInv C R y' = (R : ℂ) * (boundingDiskMap C R x - y') := by
    have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
    rw [boundingDiskMapInv_def, boundingDiskMap_def]
    field_simp [hRc]
    ring
  have hnorm_ne : ‖boundingDiskMap C R x - y'‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
  rw [planarPoissonGreenC_def, planarPoissonGreenC_def, hdiff, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hR.le, Real.log_mul hR.ne' hnorm_ne]
  ring

/-- Affine change of variables for the planar Newtonian potential (expanded additive form): for any
`C : ℂ`, `R > 0`, measurable `Δ ⊆ ℂ`, and density `f : ℂ → ℝ` with `f` and `y ↦ G(x, y) * f y`
integrable on `Δ`, `planarNewtonianPotential Δ f x` equals $R^2$ times the rescaled potential on
`boundingDiskMap C R '' Δ` plus $\frac{R^2 \log R}{2\pi} \int_{T(\Delta)} f(T^{-1}(y'))\,dy'$. -/
theorem planarNewtonianPotential_eq_rescaled
    {C : ℂ} {R : ℝ} (hR : 0 < R) {Δ : Set ℂ} (hΔ : MeasurableSet Δ)
    {f : ℂ → ℝ} {x : ℂ} (hf : IntegrableOn f Δ)
    (hGf : IntegrableOn (fun y ↦ planarPoissonGreenC x y * f y) Δ) :
    planarNewtonianPotential Δ f x =
      R ^ 2 * planarNewtonianPotential (boundingDiskMap C R '' Δ)
          (fun y' ↦ f (boundingDiskMapInv C R y')) (boundingDiskMap C R x) +
        R ^ 2 * ((1 / (2 * Real.pi)) * Real.log R) *
          ∫ y' in boundingDiskMap C R '' Δ, f (boundingDiskMapInv C R y') := by
  rw [planarNewtonianPotential_def, planarNewtonianPotential_def,
    setIntegral_comp_boundingDiskMapInv (C := C) hR Δ (fun y ↦ planarPoissonGreenC x y * f y)]
  have hΔ' : MeasurableSet (boundingDiskMap C R '' Δ) := measurableSet_image_boundingDiskMap hR hΔ
  have hae : ∀ᵐ y' ∂volume.restrict (boundingDiskMap C R '' Δ),
      planarPoissonGreenC x (boundingDiskMapInv C R y') * f (boundingDiskMapInv C R y') =
        planarPoissonGreenC (boundingDiskMap C R x) y' * f (boundingDiskMapInv C R y') +
          ((1 / (2 * Real.pi)) * Real.log R) * f (boundingDiskMapInv C R y') := by
    rw [ae_restrict_iff' hΔ']
    have hne : ∀ᵐ y' ∂(volume : Measure ℂ), y' ≠ boundingDiskMap C R x := by rw [ae_iff]; simp
    filter_upwards [hne] with y' hy' _
    rw [planarPoissonGreenC_boundingDiskMapInv hR hy'.symm]
    ring
  have hint_total : IntegrableOn
      (fun y' ↦ planarPoissonGreenC x (boundingDiskMapInv C R y') * f (boundingDiskMapInv C R y'))
      (boundingDiskMap C R '' Δ) :=
    integrableOn_comp_boundingDiskMapInv hR hΔ hGf
  have hint_log : IntegrableOn
      (fun y' ↦ ((1 / (2 * Real.pi)) * Real.log R) * f (boundingDiskMapInv C R y'))
      (boundingDiskMap C R '' Δ) :=
    (integrableOn_comp_boundingDiskMapInv hR hΔ hf).const_mul _
  have hint_G' : IntegrableOn
      (fun y' ↦ planarPoissonGreenC (boundingDiskMap C R x) y' * f (boundingDiskMapInv C R y'))
      (boundingDiskMap C R '' Δ) := by
    refine Integrable.congr (hint_total.sub hint_log) ?_
    filter_upwards [hae] with y' hy'
    dsimp only [Pi.sub_apply]
    linarith
  rw [integral_congr_ae hae, integral_add hint_G' hint_log, integral_const_mul]
  ring

/-- Factored form of `planarNewtonianPotential_eq_rescaled` with overall prefactor $R^2$. -/
theorem planarNewtonianPotential_eq_rescaled_factor
    {C : ℂ} {R : ℝ} (hR : 0 < R) {Δ : Set ℂ} (hΔ : MeasurableSet Δ)
    {f : ℂ → ℝ} {x : ℂ} (hf : IntegrableOn f Δ)
    (hGf : IntegrableOn (fun y ↦ planarPoissonGreenC x y * f y) Δ) :
    planarNewtonianPotential Δ f x =
      R ^ 2 *
        (planarNewtonianPotential (boundingDiskMap C R '' Δ)
            (fun y' ↦ f (boundingDiskMapInv C R y')) (boundingDiskMap C R x) +
          ((1 / (2 * Real.pi)) * Real.log R) *
            ∫ y' in boundingDiskMap C R '' Δ, f (boundingDiskMapInv C R y')) := by
  rw [planarNewtonianPotential_eq_rescaled hR hΔ hf hGf]; ring

/-- Divergence-theorem reduction of the interior Laplacian integral: for any positively oriented
simple closed absolutely continuous Jordan curve `γ` on `[a, b]` and `C²` function `u` on an open
neighborhood `U` of `filledHull (γ '' uIcc a b)`, the area integral of `Laplacian.laplacian u` over
the interior Jordan domain equals $\int_a^b Du(\gamma(t))(-i \gamma'(t))\,dt$. -/
theorem integral_laplacian_eq_boundary_normal_deriv
    {γ : ℝ → ℂ} {a b : ℝ} {U : Set ℂ} {u : ℂ → ℝ}
    (hab : a < b) (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hclosed : γ a = γ b) (hinj : InjOn γ (Ico a b))
    (hjordan : TauCeti.Contour.jordanSign γ a b = 1)
    (hU : IsOpen U) (hregion : TauCeti.filledHull (γ '' uIcc a b) ⊆ U)
    (hu : ContDiffOn ℝ 2 u U) :
    (∫ z in TauCeti.filledHull (γ '' uIcc a b) \ (γ '' uIcc a b),
        Laplacian.laplacian u z) =
      ∫ t in a..b, fderiv ℝ u (γ t) (-Complex.I * deriv γ t) := by
  have hX : ContDiffOn ℝ 1 (fun z ↦ fderiv ℝ u z 1) U :=
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).contDiff.comp_contDiffOn
      (hu.fderiv_of_isOpen hU (by norm_num))
  have hY : ContDiffOn ℝ 1 (fun z ↦ fderiv ℝ u z Complex.I) U :=
    (ContinuousLinearMap.apply ℝ ℝ Complex.I).contDiff.comp_contDiffOn
      (hu.fderiv_of_isOpen hU (by norm_num))
  have hflux := (TauCeti.Green.green_ac_flux_jordan hab hγ hclosed hinj hU hregion hX hY).2.2
  rw [hjordan, Int.cast_one, one_mul] at hflux
  have hD_meas : MeasurableSet (TauCeti.filledHull (γ '' uIcc a b) \ (γ '' uIcc a b)) :=
    (IsClosed.isOpen_filledHull_sdiff
      (isCompact_uIcc.image_of_continuousOn hγ.continuousOn).isClosed).measurableSet
  have hDU : TauCeti.filledHull (γ '' uIcc a b) \ (γ '' uIcc a b) ⊆ U :=
    sdiff_subset.trans hregion
  have hdiv : EqOn
      (fun z ↦ fderiv ℝ (fun w ↦ fderiv ℝ u w 1) z 1 +
        fderiv ℝ (fun w ↦ fderiv ℝ u w Complex.I) z Complex.I)
      (Laplacian.laplacian u)
      (TauCeti.filledHull (γ '' uIcc a b) \ (γ '' uIcc a b)) := by
    intro z hz
    have hdu : DifferentiableAt ℝ (fderiv ℝ u) z :=
      ((hu.contDiffAt (hU.mem_nhds (hDU hz))).fderiv_right (m := 1) (by norm_num)).differentiableAt
        one_ne_zero
    exact (TauCeti.laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I hdu).symm
  rw [setIntegral_congr_fun hD_meas hdiv] at hflux
  rw [← hflux]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have hw : -Complex.I * deriv γ t = (deriv γ t).im • (1 : ℂ) - (deriv γ t).re • Complex.I := by
    apply Complex.ext <;> simp
  rw [hw, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  ring

/-- Combined rescaled Green boundary-flux identity: when `boundingDiskMap C R '' Δ` is the interior
Jordan domain of a positively oriented simple closed absolutely continuous curve `γ'` and `u'` is
`C²` on an open neighborhood of its filled hull with $\Delta u' = f \circ T^{-1}$ on the interior,
both the rescaled Newtonian potential and the logarithmic mass shift reduce to 1-D boundary
integrals along `γ'`. -/
theorem planarNewtonianPotential_eq_rescaled_boundary_flux
    {C : ℂ} {R : ℝ} (hR : 0 < R) {Δ : Set ℂ} (hΔ : MeasurableSet Δ)
    {γ' : ℝ → ℂ} {a b : ℝ} {U' : Set ℂ} {f u' : ℂ → ℝ} {x : ℂ}
    (hab : a < b) (hγ' : AbsolutelyContinuousOnInterval γ' a b)
    (hclosed : γ' a = γ' b) (hinj : InjOn γ' (Ico a b))
    (hjordan : TauCeti.Contour.jordanSign γ' a b = 1)
    (hU' : IsOpen U') (hregion : TauCeti.filledHull (γ' '' uIcc a b) ⊆ U')
    (hu' : ContDiffOn ℝ 2 u' U')
    (himg : boundingDiskMap C R '' Δ = TauCeti.filledHull (γ' '' uIcc a b) \ (γ' '' uIcc a b))
    (hx' : boundingDiskMap C R x ∉ γ' '' uIcc a b)
    (hf : IntegrableOn f Δ)
    (hGf : IntegrableOn (fun y ↦ planarPoissonGreenC x y * f y) Δ)
    (hΔu : ∀ y' ∈ TauCeti.filledHull (γ' '' uIcc a b) \ (γ' '' uIcc a b),
      Laplacian.laplacian u' y' = f (boundingDiskMapInv C R y')) :
    planarNewtonianPotential Δ f x =
      R ^ 2 *
        ((TauCeti.filledHull (γ' '' uIcc a b) \ (γ' '' uIcc a b)).indicator u'
            (boundingDiskMap C R x) +
          (∫ t in a..b, poissonGreenBoundaryFlux u' γ' (boundingDiskMap C R x) t) +
          ((1 / (2 * Real.pi)) * Real.log R) *
            ∫ t in a..b, fderiv ℝ u' (γ' t) (-Complex.I * deriv γ' t)) := by
  have hD'_meas : MeasurableSet (TauCeti.filledHull (γ' '' uIcc a b) \ (γ' '' uIcc a b)) :=
    (IsClosed.isOpen_filledHull_sdiff
      (isCompact_uIcc.image_of_continuousOn hγ'.continuousOn).isClosed).measurableSet
  have hmass_eq :
      (∫ y' in TauCeti.filledHull (γ' '' uIcc a b) \ (γ' '' uIcc a b),
        f (boundingDiskMapInv C R y')) =
      ∫ y' in TauCeti.filledHull (γ' '' uIcc a b) \ (γ' '' uIcc a b),
        Laplacian.laplacian u' y' :=
    setIntegral_congr_fun hD'_meas fun y' hy' ↦ (hΔu y' hy').symm
  rw [planarNewtonianPotential_eq_rescaled_factor hR hΔ hf hGf, himg,
    green_third_identity_poisson_of_laplacian_eq hab hγ' hclosed hinj hjordan hU' hregion hu' hx'
      hΔu,
    hmass_eq, integral_laplacian_eq_boundary_normal_deriv hab hγ' hclosed hinj hjordan hU' hregion
      hu']

end NearEvaluationAndRescaling

/-! ### Multi-Element Mesh Decomposition, Interface Jump, and Shared-Edge Merging -/

section MeshAndSharedEdges

/-- Finite domain decomposition of the planar Newtonian potential over pairwise disjoint measurable
sets $\{\Omega_i\}_{i \in I}$. -/
theorem planarNewtonianPotential_biUnion_finset
    {ι : Type*} (I : Finset ι) {Ω : ι → Set ℂ} {f : ℂ → ℝ} {x : ℂ}
    (hmeas : ∀ i ∈ I, MeasurableSet (Ω i))
    (hdisj : PairwiseDisjoint (I : Set ι) Ω)
    (hint : ∀ i ∈ I, IntegrableOn (fun y ↦ planarPoissonGreenC x y * f y) (Ω i)) :
    planarNewtonianPotential (⋃ i ∈ I, Ω i) f x =
      ∑ i ∈ I, planarNewtonianPotential (Ω i) f x :=
  integral_biUnion_finset I hmeas hdisj hint

/-- Multi-element piecewise-smooth anti-Laplacian Green decomposition: given a finite family of
pairwise disjoint interior Jordan domains enclosed by positively oriented simple closed absolutely
continuous curves `γ i` and elementwise `C²` functions `φ i` satisfying $\Delta \varphi_i = f$ on
each element interior, the Newtonian potential on the union equals the sum of elementwise interior
indicators and boundary Green fluxes. -/
theorem planarNewtonianPotential_mesh_green
    {ι : Type*} (I : Finset ι) {γ : ι → ℝ → ℂ} {a b : ι → ℝ} {U : ι → Set ℂ}
    {φ : ι → ℂ → ℝ} {f : ℂ → ℝ} {x : ℂ}
    (hab : ∀ i ∈ I, a i < b i)
    (hγ : ∀ i ∈ I, AbsolutelyContinuousOnInterval (γ i) (a i) (b i))
    (hclosed : ∀ i ∈ I, γ i (a i) = γ i (b i))
    (hinj : ∀ i ∈ I, InjOn (γ i) (Ico (a i) (b i)))
    (hjordan : ∀ i ∈ I, TauCeti.Contour.jordanSign (γ i) (a i) (b i) = 1)
    (hU : ∀ i ∈ I, IsOpen (U i))
    (hregion : ∀ i ∈ I, TauCeti.filledHull ((γ i) '' uIcc (a i) (b i)) ⊆ U i)
    (hφ : ∀ i ∈ I, ContDiffOn ℝ 2 (φ i) (U i))
    (hdisj : PairwiseDisjoint (I : Set ι)
      (fun i ↦ TauCeti.filledHull ((γ i) '' uIcc (a i) (b i)) \ ((γ i) '' uIcc (a i) (b i))))
    (hx : ∀ i ∈ I, x ∉ (γ i) '' uIcc (a i) (b i))
    (hΔ : ∀ i ∈ I,
      ∀ z ∈ TauCeti.filledHull ((γ i) '' uIcc (a i) (b i)) \ ((γ i) '' uIcc (a i) (b i)),
        Laplacian.laplacian (φ i) z = f z) :
    planarNewtonianPotential
        (⋃ i ∈ I,
          TauCeti.filledHull ((γ i) '' uIcc (a i) (b i)) \ ((γ i) '' uIcc (a i) (b i)))
        f x =
      ∑ i ∈ I,
        ((TauCeti.filledHull ((γ i) '' uIcc (a i) (b i)) \
            ((γ i) '' uIcc (a i) (b i))).indicator (φ i) x +
          ∫ t in a i..b i, poissonGreenBoundaryFlux (φ i) (γ i) x t) := by
  let D : ι → Set ℂ := fun i ↦
    TauCeti.filledHull ((γ i) '' uIcc (a i) (b i)) \ ((γ i) '' uIcc (a i) (b i))
  have hmeas : ∀ i ∈ I, MeasurableSet (D i) := fun i hi ↦
    (IsClosed.isOpen_filledHull_sdiff
      (isCompact_uIcc.image_of_continuousOn (hγ i hi).continuousOn).isClosed).measurableSet
  have hint : ∀ i ∈ I, IntegrableOn (fun y ↦ planarPoissonGreenC x y * f y) (D i) := by
    intro i hi
    have hint_neg := integrableOn_planarNewtonianKernel_mul_laplacian
      (hab i hi) (hγ i hi) (hclosed i hi) (hinj i hi) (hU i hi) (hregion i hi) (hφ i hi) (hx i hi)
    refine (hint_neg.neg).congr_fun (fun y hy ↦ ?_) (hmeas i hi)
    rw [Pi.neg_apply, planarPoissonGreenC_def, TauCeti.planarNewtonianKernel_def, one_div,
      ← hΔ i hi y hy]
    ring
  rw [planarNewtonianPotential_biUnion_finset I hmeas hdisj hint]
  exact Finset.sum_congr rfl fun i hi ↦
    green_third_identity_poisson_of_laplacian_eq (hab i hi) (hγ i hi) (hclosed i hi) (hinj i hi)
      (hjordan i hi) (hU i hi) (hregion i hi) (hφ i hi) (hx i hi) (hΔ i hi)

/-- Concrete discontinuous-interface witness on the unit disk $D_1 = \mathrm{ball}(0, 1)$ and
annulus $A = \mathrm{ball}(0, 2) \setminus \mathrm{closedBall}(0, 1)$: the elementwise
anti-Laplacians $\varphi_1(z) = \frac{1}{4}\|z\|^2$ and $\varphi_2(z) = \frac{1}{4}\|z\|^2 + 1$
jump by $1$ across $\|z\| = 1$, satisfy $\Delta \varphi_i = 1$, and decompose
`planarNewtonianPotential (Metric.ball 0 2) (fun _ ↦ 1) 0`. -/
theorem interface_jump_unitDisk_annulus_zero :
    let φ₁ : ℂ → ℝ := fun z ↦ (1 / 4 : ℝ) * ‖z‖ ^ 2
    let φ₂ : ℂ → ℝ := fun z ↦ (1 / 4 : ℝ) * ‖z‖ ^ 2 + 1
    (∀ z ∈ Metric.sphere (0 : ℂ) 1, φ₂ z - φ₁ z = 1) ∧
      (∀ z : ℂ, Laplacian.laplacian φ₁ z = 1 ∧ Laplacian.laplacian φ₂ z = 1) ∧
      planarNewtonianPotential (Metric.ball (0 : ℂ) 2) (fun _ ↦ 1) 0 =
        (φ₁ 0 + ∫ t in (0 : ℝ)..1,
          poissonGreenBoundaryFlux φ₁
            (BoundaryElement.toComplex ∘ BoundaryElement.unitCircleCurve) 0 t) +
          planarNewtonianPotential
            (Metric.ball (0 : ℂ) 2 \ Metric.closedBall (0 : ℂ) 1) (fun _ ↦ 1) 0 := by
  intro φ₁ φ₂
  have hφ₁_cd : ContDiff ℝ 2 φ₁ := contDiff_const.mul (contDiff_norm_sq ℝ)
  have hlap₁ : ∀ z : ℂ, Laplacian.laplacian φ₁ z = 1 := fun z ↦ by
    have hsmul : Laplacian.laplacian φ₁ z =
        (1 / 4 : ℝ) • Laplacian.laplacian (fun w : ℂ ↦ ‖w‖ ^ 2) z :=
      InnerProductSpace.laplacian_smul (1 / 4 : ℝ) (contDiff_norm_sq ℝ).contDiffAt
    rw [hsmul, TauCeti.laplacian_norm_sq, Complex.finrank_real_complex, smul_eq_mul]
    norm_num
  have hlap₂ : ∀ z : ℂ, Laplacian.laplacian φ₂ z = 1 := fun z ↦ by
    have hadd : Laplacian.laplacian φ₂ z =
        Laplacian.laplacian φ₁ z + Laplacian.laplacian (fun _ : ℂ ↦ (1 : ℝ)) z :=
      hφ₁_cd.contDiffAt.laplacian_add contDiffAt_const
    rw [hadd, hlap₁ z, InnerProductSpace.laplacian_const, Pi.zero_apply, add_zero]
  refine ⟨fun z _ ↦ by simp [φ₁, φ₂], fun z ↦ ⟨hlap₁ z, hlap₂ z⟩, ?_⟩
  have hgreen₁ := green_third_identity_poisson_unitCircle_zero hφ₁_cd
  rw [funext hlap₁] at hgreen₁
  rw [← hgreen₁]
  have hint_ball2 : IntegrableOn (fun y ↦ planarPoissonGreenC 0 y * 1) (Metric.ball (0 : ℂ) 2) := by
    have hball : IntegrableOn TauCeti.planarNewtonianKernel (Metric.ball (0 : ℂ) 2) :=
      (TauCeti.locallyIntegrable_planarNewtonianKernel.integrableOn_isCompact
        (isCompact_closedBall (0 : ℂ) 2)).mono_set Metric.ball_subset_closedBall
    have hneg : IntegrableOn (fun y ↦ -TauCeti.planarNewtonianKernel (-y))
        (Metric.ball (0 : ℂ) 2) := by
      have heq_ball : (Homeomorph.neg ℂ) ⁻¹' Metric.ball (0 : ℂ) 2 = Metric.ball (0 : ℂ) 2 := by
        ext z; simp
      have hmp : MeasurePreserving (Homeomorph.neg ℂ) volume volume :=
        Measure.measurePreserving_neg volume
      have hcomp := (hmp.integrableOn_comp_preimage
        (Homeomorph.neg ℂ).toMeasurableEquiv.measurableEmbedding).mpr hball
      rw [heq_ball] at hcomp
      exact hcomp.neg
    refine hneg.congr_fun (fun y _ ↦ ?_) measurableSet_ball
    dsimp only
    rw [planarPoissonGreenC_eq_neg_planarNewtonianKernel, zero_sub, mul_one]
  have hae : (Metric.ball (0 : ℂ) 1 ∪ (Metric.ball (0 : ℂ) 2 \ Metric.closedBall (0 : ℂ) 1))
      =ᵐ[volume] Metric.ball (0 : ℂ) 2 := by
    refine ae_eq_set.mpr ⟨measure_mono_null (fun z hz ↦ ?_) (measure_empty (μ := volume)),
      measure_mono_null (fun z hz ↦ ?_) (Measure.addHaar_sphere volume (0 : ℂ) 1)⟩
    · rcases hz.1 with h1 | h2
      · exact absurd (Metric.ball_subset_ball (by norm_num : (1 : ℝ) ≤ 2) h1) hz.2
      · exact absurd h2.1 hz.2
    · have hnot : ¬ (z ∈ Metric.ball (0 : ℂ) 1 ∨
          (z ∈ Metric.ball (0 : ℂ) 2 ∧ z ∉ Metric.closedBall (0 : ℂ) 1)) := hz.2
      push Not at hnot
      have hcb : z ∈ Metric.closedBall (0 : ℂ) 1 := hnot.2 hz.1
      rw [Metric.mem_closedBall] at hcb
      rw [Metric.mem_ball, not_lt] at hnot
      exact Metric.mem_sphere.mpr (le_antisymm hcb hnot.1)
  have hdisj : Disjoint (Metric.ball (0 : ℂ) 1)
      (Metric.ball (0 : ℂ) 2 \ Metric.closedBall (0 : ℂ) 1) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 (Metric.ball_subset_closedBall h1)
  rw [planarNewtonianPotential_def, ← setIntegral_congr_set hae,
    setIntegral_union hdisj (measurableSet_ball.diff measurableSet_closedBall)
      (hint_ball2.mono_set (Metric.ball_subset_ball (by norm_num)))
      (hint_ball2.mono_set sdiff_subset),
    ← planarNewtonianPotential_def, ← planarNewtonianPotential_def]

/-- Orientation-reversed curve parametrization $\tilde\gamma(t) = \gamma(a + b - t)$. -/
def reverseCurve (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (a b t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  γ (a + b - t)

/-- Definitional expansion of `reverseCurve`. -/
theorem reverseCurve_def (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (a b t : ℝ) :
    reverseCurve γ a b t = γ (a + b - t) := rfl

@[simp, grind =]
theorem reverseCurve_apply (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (a b t : ℝ) :
    reverseCurve γ a b t = γ (a + b - t) := rfl

/-- Reversing a curve twice recovers the original curve. -/
@[grind =]
theorem reverseCurve_reverseCurve (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (a b t : ℝ) :
    reverseCurve (reverseCurve γ a b) a b t = γ t := by simp

/-- Velocity reversal identity: `(reverseCurve γ a b)'(t) = -γ'(a + b - t)` unconditionally. -/
theorem deriv_reverseCurve (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (a b t : ℝ) :
    deriv (reverseCurve γ a b) t = -deriv γ (a + b - t) := by
  change deriv (fun s ↦ γ ((a + b) - s)) t = -deriv γ ((a + b) - t)
  exact deriv_comp_const_sub (f := γ) (a := a + b) (x := t)

/-- Speed invariance under orientation reversal. -/
@[grind =]
theorem curveSpeed_reverseCurve (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (a b t : ℝ) :
    BoundaryElement.curveSpeed (deriv (reverseCurve γ a b)) t =
      BoundaryElement.curveSpeed (deriv γ) (a + b - t) := by
  rw [BoundaryElement.curveSpeed_def, BoundaryElement.curveSpeed_def, deriv_reverseCurve, norm_neg]

/-- Outward unit normal negation under orientation reversal: reversing the parametrization via
`reverseCurve` negates `BoundaryElement.outerUnitNormalParam` unconditionally. -/
@[grind =]
theorem outerUnitNormalParam_reverseCurve (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (a b t : ℝ) :
    BoundaryElement.outerUnitNormalParam (deriv (reverseCurve γ a b)) t =
      -BoundaryElement.outerUnitNormalParam (deriv γ) (a + b - t) := by
  have hrot : ∀ v : EuclideanSpace ℝ (Fin 2),
      BoundaryElement.clockwiseRot2D (-v) = -BoundaryElement.clockwiseRot2D v := fun v ↦ by
    ext i; fin_cases i <;> simp
  rw [BoundaryElement.outerUnitNormalParam_def, BoundaryElement.outerUnitNormalParam_def,
    deriv_reverseCurve, norm_neg, hrot, smul_neg]

private lemma intervalIntegral_comp_reverse (g : ℝ → ℝ) (a b : ℝ) :
    (∫ t in a..b, g (a + b - t)) = ∫ t in a..b, g t := by
  rw [intervalIntegral.integral_comp_sub_left g (a + b)]
  have ha : a + b - b = a := by ring
  have hb : a + b - a = b := by ring
  rw [ha, hb]

private lemma doubleLayerKernel_neg_normal (x y ν : EuclideanSpace ℝ (Fin 2)) :
    BoundaryElement.doubleLayerKernel x y (-ν) = -BoundaryElement.doubleLayerKernel x y ν := by
  rw [BoundaryElement.doubleLayerKernel_def, BoundaryElement.doubleLayerKernel_def,
    inner_neg_right, neg_div, mul_neg]

/-- Shared-edge single-layer potential merging: under interval integrability on `[a, b]`, summing
the single-layer potential on `γ` with density `σ₁` and on `reverseCurve γ a b` with density
`t ↦ σ₂ (a + b - t)` equals `singleLayerPot γ (σ₁ + σ₂) a b x`. -/
theorem singleLayerPot_add_reverseCurve
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {σ₁ σ₂ : ℝ → ℝ} {a b : ℝ}
    {x : EuclideanSpace ℝ (Fin 2)}
    (h₁ : IntervalIntegrable
      (fun t ↦ planarPoissonGreen x (γ t) * σ₁ t * BoundaryElement.curveSpeed (deriv γ) t)
      volume a b)
    (h₂ : IntervalIntegrable
      (fun t ↦ planarPoissonGreen x (γ t) * σ₂ t * BoundaryElement.curveSpeed (deriv γ) t)
      volume a b) :
    singleLayerPot γ σ₁ a b x +
        singleLayerPot (reverseCurve γ a b) (fun t ↦ σ₂ (a + b - t)) a b x =
      singleLayerPot γ (σ₁ + σ₂) a b x := by
  have hrev : singleLayerPot (reverseCurve γ a b) (fun t ↦ σ₂ (a + b - t)) a b x =
      singleLayerPot γ σ₂ a b x := by
    rw [singleLayerPot_def, singleLayerPot_def, ← intervalIntegral_comp_reverse
      (fun s ↦ planarPoissonGreen x (γ s) * σ₂ s * BoundaryElement.curveSpeed (deriv γ) s) a b]
    exact intervalIntegral.integral_congr fun t _ ↦ by
      rw [reverseCurve_def, curveSpeed_reverseCurve]
  rw [hrev, singleLayerPot_def, singleLayerPot_def, singleLayerPot_def,
    ← intervalIntegral.integral_add h₁ h₂]
  exact intervalIntegral.integral_congr fun t _ ↦ by simp only [Pi.add_apply]; ring

/-- Exact cancellation of opposite-density single-layer potentials under orientation reversal:
summing `singleLayerPot γ σ a b x` and
`singleLayerPot (reverseCurve γ a b) (fun t ↦ -σ (a + b - t)) a b x` vanishes identically without
any integrability hypothesis. -/
theorem singleLayerPot_add_reverseCurve_eq_zero
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (σ : ℝ → ℝ) (a b : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    singleLayerPot γ σ a b x +
        singleLayerPot (reverseCurve γ a b) (fun t ↦ -σ (a + b - t)) a b x = 0 := by
  rw [singleLayerPot_def, singleLayerPot_def]
  have hfun : (fun t ↦ planarPoissonGreen x (reverseCurve γ a b t) * (-σ (a + b - t)) *
      BoundaryElement.curveSpeed (deriv (reverseCurve γ a b)) t) =
      fun t ↦ -((fun s ↦ planarPoissonGreen x (γ s) * σ s *
        BoundaryElement.curveSpeed (deriv γ) s) (a + b - t)) := by
    funext t; rw [reverseCurve_def, curveSpeed_reverseCurve]; ring
  rw [hfun, intervalIntegral.integral_neg, intervalIntegral_comp_reverse
    (fun s ↦ planarPoissonGreen x (γ s) * σ s * BoundaryElement.curveSpeed (deriv γ) s) a b,
    add_neg_cancel]

/-- Shared-edge double-layer potential merging: under interval integrability on `[a, b]`, summing
the double-layer potential on `γ` with density `φ₁` and on `reverseCurve γ a b` with density
`t ↦ φ₂ (a + b - t)` equals `doubleLayerPot γ (φ₁ - φ₂) a b x`. -/
theorem doubleLayerPot_add_reverseCurve
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {φ₁ φ₂ : ℝ → ℝ} {a b : ℝ}
    {x : EuclideanSpace ℝ (Fin 2)}
    (h₁ : IntervalIntegrable
      (fun t ↦ (-BoundaryElement.doubleLayerKernel x (γ t)
          (BoundaryElement.outerUnitNormalParam (deriv γ) t)) *
        φ₁ t * BoundaryElement.curveSpeed (deriv γ) t)
      volume a b)
    (h₂ : IntervalIntegrable
      (fun t ↦ (-BoundaryElement.doubleLayerKernel x (γ t)
          (BoundaryElement.outerUnitNormalParam (deriv γ) t)) *
        φ₂ t * BoundaryElement.curveSpeed (deriv γ) t)
      volume a b) :
    doubleLayerPot γ φ₁ a b x +
        doubleLayerPot (reverseCurve γ a b) (fun t ↦ φ₂ (a + b - t)) a b x =
      doubleLayerPot γ (φ₁ - φ₂) a b x := by
  have hrev : doubleLayerPot (reverseCurve γ a b) (fun t ↦ φ₂ (a + b - t)) a b x =
      -doubleLayerPot γ φ₂ a b x := by
    rw [doubleLayerPot_def, doubleLayerPot_def]
    have hfun : (fun t ↦ (-BoundaryElement.doubleLayerKernel x (reverseCurve γ a b t)
          (BoundaryElement.outerUnitNormalParam (deriv (reverseCurve γ a b)) t)) *
        φ₂ (a + b - t) * BoundaryElement.curveSpeed (deriv (reverseCurve γ a b)) t) =
        fun t ↦ -((fun s ↦ (-BoundaryElement.doubleLayerKernel x (γ s)
            (BoundaryElement.outerUnitNormalParam (deriv γ) s)) *
          φ₂ s * BoundaryElement.curveSpeed (deriv γ) s) (a + b - t)) := by
      funext t
      rw [reverseCurve_def, outerUnitNormalParam_reverseCurve, curveSpeed_reverseCurve,
        doubleLayerKernel_neg_normal]
      ring
    rw [hfun, intervalIntegral.integral_neg, intervalIntegral_comp_reverse
      (fun s ↦ (-BoundaryElement.doubleLayerKernel x (γ s)
          (BoundaryElement.outerUnitNormalParam (deriv γ) s)) *
        φ₂ s * BoundaryElement.curveSpeed (deriv γ) s) a b]
  rw [hrev, ← sub_eq_add_neg, doubleLayerPot_def, doubleLayerPot_def, doubleLayerPot_def,
    ← intervalIntegral.integral_sub h₁ h₂]
  exact intervalIntegral.integral_congr fun t _ ↦ by simp only [Pi.sub_apply]; ring

/-- Exact cancellation of matching-density double-layer potentials under orientation reversal:
summing `doubleLayerPot γ φ a b x` and
`doubleLayerPot (reverseCurve γ a b) (fun t ↦ φ (a + b - t)) a b x` vanishes identically without
any integrability hypothesis. -/
theorem doubleLayerPot_add_reverseCurve_eq_zero
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (φ : ℝ → ℝ) (a b : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    doubleLayerPot γ φ a b x +
        doubleLayerPot (reverseCurve γ a b) (fun t ↦ φ (a + b - t)) a b x = 0 := by
  rw [doubleLayerPot_def, doubleLayerPot_def]
  have hfun : (fun t ↦ (-BoundaryElement.doubleLayerKernel x (reverseCurve γ a b t)
        (BoundaryElement.outerUnitNormalParam (deriv (reverseCurve γ a b)) t)) *
      φ (a + b - t) * BoundaryElement.curveSpeed (deriv (reverseCurve γ a b)) t) =
      fun t ↦ -((fun s ↦ (-BoundaryElement.doubleLayerKernel x (γ s)
          (BoundaryElement.outerUnitNormalParam (deriv γ) s)) *
        φ s * BoundaryElement.curveSpeed (deriv γ) s) (a + b - t)) := by
    funext t
    rw [reverseCurve_def, outerUnitNormalParam_reverseCurve, curveSpeed_reverseCurve,
      doubleLayerKernel_neg_normal]
    ring
  rw [hfun, intervalIntegral.integral_neg, intervalIntegral_comp_reverse
    (fun s ↦ (-BoundaryElement.doubleLayerKernel x (γ s)
        (BoundaryElement.outerUnitNormalParam (deriv γ) s)) *
      φ s * BoundaryElement.curveSpeed (deriv γ) s) a b,
    add_neg_cancel]

end MeshAndSharedEdges

/-! ### Polynomial Basis Dimension and Boundary-to-Volume Node Ratio -/

section ComplexityBounds

/-- Identification of `(bidegreesLE N).card` with `bivariateMonomialCount N`. -/
theorem card_bidegreesLE_eq_bivariateMonomialCount (N : ℕ) :
    (bidegreesLE N).card = bivariateMonomialCount N := by
  rw [card_bidegreesLE, bivariateMonomialCount_def]

/-- Exact vector-space dimension of bivariate polynomials of total degree at most `N`
(`MvPolynomial.restrictTotalDegree (Fin 2) ℝ N`):
$\dim \mathcal{P}_N(\mathbb{R}^2) = \binom{N + 2}{2} = \frac{(N + 1)(N + 2)}{2}$. -/
theorem finrank_restrictTotalDegree_fin_two (N : ℕ) :
    Module.finrank ℝ (MvPolynomial.restrictTotalDegree (Fin 2) ℝ N) =
      bivariateMonomialCount N := by
  rw [TauCeti.finrank_restrictTotalDegree, Fintype.card_fin, Nat.choose_two_right,
    bivariateMonomialCount_def]
  have hsub : N + 2 - 1 = N + 1 := by omega
  rw [hsub, mul_comm]

/-- Associative identity $K \cdot M^3 = (K \cdot M) \cdot M^2$ with
$M = \mathrm{bivariateMonomialCount}(N) = (N + 1)(N + 2) / 2$ refactoring cubic elementwise
precomputation work in terms of the total volume node count $N_{\mathrm{tot}} = K \cdot M$. -/
theorem meshPrecomputationCube_eq_totNodes_mul_sq (K N : ℕ) :
    K * (bivariateMonomialCount N) ^ 3 =
      (K * bivariateMonomialCount N) * (bivariateMonomialCount N) ^ 2 := by ring

/-- Strict inequality $3(N + 3) < \mathrm{bivariateMonomialCount}(N)$ for every degree bound
$N \ge 7$. -/
theorem edgeQuadratureNodes_lt_volumeMonomialNodes {N : ℕ} (hN : 7 ≤ N) :
    3 * (N + 3) < bivariateMonomialCount N := by
  rw [bivariateMonomialCount_def]
  have heven : 2 ∣ (N + 1) * (N + 2) := by
    rcases Nat.even_or_odd N with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨(2 * k + 1) * (k + 1), by ring⟩
    · exact ⟨(k + 1) * (2 * k + 3), by ring⟩
  obtain ⟨m, hm⟩ := heven
  have hm_eq : (N + 1) * (N + 2) / 2 = m := by rw [hm, Nat.mul_div_right m two_pos]
  rw [hm_eq]
  nlinarith

/-- Ratio bound between the 1-D boundary quadrature source count $3(N + 3)$ and the 2-D volume
polynomial basis size $(N + 1)(N + 2) / 2$ for $N \ge 1$:
$\frac{3(N + 3)}{(N + 1)(N + 2) / 2} \le \frac{12}{N + 1}$. -/
theorem edgeToVolumeNodeRatio_le {N : ℕ} (hN : 1 ≤ N) :
    (3 * ((N : ℝ) + 3)) / (bivariateMonomialCount N : ℝ) ≤ 12 / ((N : ℝ) + 1) := by
  have heven : 2 ∣ (N + 1) * (N + 2) := by
    rcases Nat.even_or_odd N with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨(2 * k + 1) * (k + 1), by ring⟩
    · exact ⟨(k + 1) * (2 * k + 3), by ring⟩
  have hcast : (bivariateMonomialCount N : ℝ) = (((N : ℝ) + 1) * ((N : ℝ) + 2)) / 2 := by
    rw [bivariateMonomialCount_def, Nat.cast_div heven (by norm_num)]
    push_cast; rfl
  rw [hcast]
  have hpos1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hpos2 : (0 : ℝ) < (((N : ℝ) + 1) * ((N : ℝ) + 2)) / 2 := by positivity
  rw [div_le_div_iff₀ hpos2 hpos1]
  have hN_real : (1 : ℝ) ≤ N := by exact_mod_cast hN
  nlinarith

/-- Convergence to zero of the ratio $3(N + 3) / \mathrm{bivariateMonomialCount}(N)$ as
$N \to \infty$. -/
theorem tendsto_edgeToVolumeNodeRatio_zero :
    Filter.Tendsto
      (fun N : ℕ ↦ (3 * ((N : ℝ) + 3)) / (bivariateMonomialCount N : ℝ))
      Filter.atTop (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun N : ℕ ↦ 12 / ((N : ℝ) + 1)) ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hnonneg : 0 ≤ (3 * ((N : ℝ) + 3)) / (bivariateMonomialCount N : ℝ) := by positivity
    rw [Real.norm_of_nonneg hnonneg]
    exact edgeToVolumeNodeRatio_le hN
  · have hinv : Filter.Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1)⁻¹) Filter.atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (Filter.tendsto_atTop_add_const_right Filter.atTop 1 tendsto_natCast_atTop_atTop)
    simpa [div_eq_mul_inv] using hinv.const_mul (12 : ℝ)

end ComplexityBounds

end Papers.arxiv_2208_10443

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steffen Schotthöfer, Tianbai Xiao, Martin
   Frank, Cory D. Hauck, "Neural network-based, structure-preserving entropy closures for the
   Boltzmann moment system", arXiv:2201.10364, https://arxiv.org/abs/2201.10364. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_10364.GeneralizationBound
public import Papers.arxiv_2201_10364.RealizabilityAndScaling

import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Lp.WithLp
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Intended-Domain Non-Vacuity Witnesses and Statement-Errata Counterexamples

This module provides concrete, non-degenerate intended-domain instantiations of the main
theorems of `arxiv-2201.10364` (2D simplex geometry, strictly convex quadratic and piecewise-affine
Sobolev interpolants, a nontrivial 2D softplus ICNN entropy closure, and the 1D `M₁`
Maxwell–Boltzmann closure on `[-1, 1]`), together with compiling counterexamples under standard
Lean axioms for the source-paper statement discrepancies documented in
`README.md#formalization-notes`.

## Main declarations

* **2D triangle, quadratic, and softplus ICNN witnesses**: `witnessTriangle`,
  `witnessTriangleWeights`, `witnessTriangle_mem_interior_convexHull`,
  `witness_feasibleGradientPolyhedron_2D`, `pwAffineNet`,
  `witness_sobolev_generalization_gap_nonzero`, `witnessFicnn`, `witness_icnn_sobolev_gap_2D`.
* **1D `M₁` Maxwell–Boltzmann closure witness**: `m1Basis1D`, `witness_1D_M1_legendre_and_hessian`,
  `witness_samplingSet_nonempty_1D_M1`, `linearBoltzmannScattering`,
  `collisionInvariantSubmodule`, `witness_1D_M1_structurePreservation`,
  `witness_1D_M1_equilibrium_and_nonequilibrium`.
* **Source-errata counterexamples (`README.md#formalization-notes`)**:
  `erratum_strict_inequality_counterexample`,
  `erratum_linearIndependent_counterexample`, `thinTriangle`,
  `erratum_arbitrary_pair_diam_counterexample`.

## Source correspondence

Read against `main.tex` (arXiv:2201.10364):
* Section 2.1, 2.2, 3.1, 4.2, and 4.4: 1D `M₁` Maxwell–Boltzmann
  closure, linear isotropic Boltzmann scattering conservation/dissipation/H-theorem, and
  nonempty eigenvalue-bounded sampling set.
* Section 4.3: non-degenerate 2D triangle and ICNN witnesses,
  and counterexamples to lines 631/653/657, line 688, and lines 744–745.

## Formalization Notes

* `erratum_strict_inequality_counterexample`: refutes `v_i · x_i < ∇f*(x_i) · x_i` (line 688)
  under convexity alone.
* `erratum_linearIndependent_counterexample`: refutes linear independence of `X_d` (`d + 1` points
  in `ℝ^d`, lines 631, 653, 657).
* `erratum_arbitrary_pair_diam_counterexample`: refutes `diam(A) ≤ (‖X_i⁻¹‖ + ‖X_j⁻¹‖) C_{x*}`
  (lines 744–745) for arbitrary unquantified indices `i, j`.
-/

public section

noncomputable section

open MeasureTheory Metric Set Topology
open PaperLib.Optimization.FirstOrder
open scoped InnerProductSpace

namespace Papers.arxiv_2201_10364

/-! ### 1. Non-Degenerate 2D Triangle, Quadratic, and Softplus ICNN Witnesses -/

section TriangleAndIcnnWitnesses

private lemma abs_apply_le_norm_euclid2 (y : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    |y i| ≤ ‖y‖ := by
  have hsq : y i ^ 2 ≤ ‖y‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc y i ^ 2 = ‖y i‖ ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
      _ ≤ ∑ j : Fin 2, ‖y j‖ ^ 2 :=
          Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖y j‖) (Finset.mem_univ i)
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (norm_nonneg y))

/-- Non-degenerate 2D triangle vertices `{(1, 0), (-1, 1), (-1, -1)}` enclosing the origin. -/
def witnessTriangle : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![-1, 1], WithLp.toLp 2 ![-1, -1]]

theorem witnessTriangle_def :
    witnessTriangle =
      ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![-1, 1], WithLp.toLp 2 ![-1, -1]] := by rfl

/-- Positive barycentric weights `[1/2, 1/4, 1/4]` expressing `0` in `witnessTriangle`. -/
def witnessTriangleWeights : Fin 3 → ℝ := ![1 / 2, 1 / 4, 1 / 4]

/-- Every barycentric weight in `witnessTriangleWeights` is strictly positive. -/
theorem witnessTriangleWeights_pos (i : Fin 3) : 0 < witnessTriangleWeights i := by
  fin_cases i <;> simp [witnessTriangleWeights]

/-- The barycentric weights `witnessTriangleWeights` sum to `1`. -/
theorem witnessTriangleWeights_sum : ∑ i, witnessTriangleWeights i = 1 := by
  simp [witnessTriangleWeights, Fin.sum_univ_three]
  norm_num

/-- `witnessTriangleWeights` expresses `0` as a convex combination of `witnessTriangle`. -/
theorem witnessTriangleWeights_comb : ∑ i, witnessTriangleWeights i • witnessTriangle i = 0 := by
  ext j
  fin_cases j <;> simp [witnessTriangleWeights, witnessTriangle, Fin.sum_univ_three]; norm_num

/-- Helper constructing convex combinations inside `witnessTriangle` on `Metric.ball 0 (1 / 8)`. -/
private lemma mem_convexHull_witnessTriangle_of_norm_lt {y : EuclideanSpace ℝ (Fin 2)}
    (hy : ‖y‖ < 1 / 8) : y ∈ convexHull ℝ (Set.range witnessTriangle) := by
  have h0b := abs_lt.mp ((abs_apply_le_norm_euclid2 y 0).trans_lt hy)
  have h1b := abs_lt.mp ((abs_apply_le_norm_euclid2 y 1).trans_lt hy)
  let w : Fin 3 → ℝ :=
    ![1 / 2 + y 0 / 2, 1 / 4 - y 0 / 4 + y 1 / 2, 1 / 4 - y 0 / 4 - y 1 / 2]
  have hw_nn : ∀ i : Fin 3, 0 ≤ w i := fun i ↦ by
    fin_cases i <;> dsimp [w] <;> linarith
  have hw_sum : ∑ i : Fin 3, w i = 1 := by
    simp [w, Fin.sum_univ_three]; ring
  have hw_comb : Finset.univ.centerMass w witnessTriangle = y := by
    simp only [Finset.centerMass, hw_sum, inv_one, one_smul]
    ext j
    fin_cases j <;> simp [w, witnessTriangle, Fin.sum_univ_three] <;> ring
  rw [← hw_comb]
  exact Finset.centerMass_mem_convexHull Finset.univ (fun i _ ↦ hw_nn i) (by linarith)
    fun i _ ↦ Set.mem_range_self i

/-- `0` lies strictly in the interior of the convex hull of `witnessTriangle`. -/
theorem witnessTriangle_mem_interior_convexHull :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (convexHull ℝ (Set.range witnessTriangle)) :=
  mem_interior.mpr ⟨Metric.ball 0 (1 / 8), fun _ hy ↦
    mem_convexHull_witnessTriangle_of_norm_lt
      (by simpa [Metric.mem_ball, dist_zero_right] using hy),
    Metric.isOpen_ball, Metric.mem_ball_self (by norm_num)⟩

private lemma hasGradientAt_norm_sq_euclid {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2) ((2 : ℝ) • v) v := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hasStrictFDerivAt_norm_sq v).hasFDerivAt.congr_fderiv
    (ContinuousLinearMap.ext fun y ↦ ?_)
  simp [InnerProductSpace.toDual_apply_apply, nsmul_eq_mul]

private lemma strictConvexOn_norm_sq_euclid {d : ℕ} :
    StrictConvexOn ℝ Set.univ (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2) := by
  refine (strictConvexOn_iff_inner_sub_pos_of_hasGradientAt convex_univ
    fun z _ ↦ hasGradientAt_norm_sq_euclid z).mpr fun u _ v _ huv ↦ ?_
  have hdiff : ⟪(2 : ℝ) • v - (2 : ℝ) • u, v - u⟫_ℝ = 2 * ‖v - u‖ ^ 2 := by
    rw [← smul_sub, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
  rw [hdiff]
  exact mul_pos zero_lt_two (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr huv.symm)))

/-- Joint non-vacuity witness for Theorem 1 (`theorem_feasibleGradientPolyhedron` and
`theorem_feasibleGradientPolyhedron_strict`) and Theorem 2 (`theorem_vertexDistanceBoundAt`)
on `witnessTriangle` and the strictly convex quadratic `v ↦ ‖v‖ ^ 2`. -/
theorem witness_feasibleGradientPolyhedron_2D :
    let fStar : EuclideanSpace ℝ (Fin 2) → ℝ := fun v ↦ ‖v‖ ^ 2
    let g := fun i ↦ gradient fStar (witnessTriangle i)
    let v := polyhedronVertex witnessTriangle witnessTriangle_mem_interior_convexHull g
    TauCeti.IsConvexPolyhedron (feasibleGradientSet witnessTriangle g) ∧
      Bornology.IsBounded (feasibleGradientSet witnessTriangle g) ∧
      feasibleGradientSet witnessTriangle g = convexHull ℝ (Set.range v) ∧
      0 < feasibleSlack witnessTriangleWeights witnessTriangle g ∧
      Function.Injective v ∧
      (∀ i j, ‖polyhedronVertexAt 0 witnessTriangle witnessTriangle_mem_interior_convexHull g i -
          polyhedronVertexAt 0 witnessTriangle witnessTriangle_mem_interior_convexHull g j‖ ≤
        (‖((faceNormalizedEquivAt 0 witnessTriangle witnessTriangle_mem_interior_convexHull
            (by decide) i).symm : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖ +
          ‖((faceNormalizedEquivAt 0 witnessTriangle witnessTriangle_mem_interior_convexHull
            (by decide) j).symm :
            (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖) * gradSpread g) := by
  intro fStar g v
  have hf : ConvexOn ℝ (convexHull ℝ (Set.range witnessTriangle)) fStar :=
    strictConvexOn_norm_sq_euclid.convexOn.subset (Set.subset_univ _) (convex_convexHull ℝ _)
  have hsc : StrictConvexOn ℝ (convexHull ℝ (Set.range witnessTriangle)) fStar :=
    strictConvexOn_norm_sq_euclid.subset (Set.subset_univ _) (convex_convexHull ℝ _)
  have hdiff : Differentiable ℝ fStar := fun z ↦ (hasGradientAt_norm_sq_euclid z).differentiableAt
  have h1 := theorem_feasibleGradientPolyhedron witnessTriangle_mem_interior_convexHull
    hf (hdiff 0) (fun i ↦ hdiff (witnessTriangle i))
  have h2 := theorem_feasibleGradientPolyhedron_strict witnessTriangle_mem_interior_convexHull
    witnessTriangleWeights_pos witnessTriangleWeights_comb hf (hdiff 0)
    (fun i ↦ hdiff (witnessTriangle i))
  have hS : 0 < feasibleSlack witnessTriangleWeights witnessTriangle g := h2.2.2.2 hsc (by decide)
  have h3 := theorem_vertexDistanceBoundAt (by decide : 1 ≤ 2)
    witnessTriangle_mem_interior_convexHull g
  exact ⟨h1.1, h1.2.1, h1.2.2.2.2.2, hS, (h2.2.2.1 hS).2.1, h3.2⟩

/-- Piecewise-affine convex interpolant matching `v ↦ ‖v‖^2` in value and gradient at the three
vertices of `witnessTriangle`, while having nonzero gradient `(2, 0)` at the origin. -/
def pwAffineNet (v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  max (2 * v 0 - 1) (max (-2 * v 0 + 2 * v 1 - 2) (-2 * v 0 - 2 * v 1 - 2))

theorem pwAffineNet_def (v : EuclideanSpace ℝ (Fin 2)) :
    pwAffineNet v =
      max (2 * v 0 - 1) (max (-2 * v 0 + 2 * v 1 - 2) (-2 * v 0 - 2 * v 1 - 2)) := by rfl

private lemma convexOn_linear_comb2 (c₀ c₁ c₂ : ℝ) :
    ConvexOn ℝ Set.univ (fun v : EuclideanSpace ℝ (Fin 2) ↦ c₀ * v 0 + c₁ * v 1 + c₂) :=
  ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hc₂ : a * c₂ + b * c₂ = c₂ := by rw [← add_mul, hab, one_mul]
    linarith⟩

private lemma convexOn_pwAffineNet : ConvexOn ℝ Set.univ pwAffineNet := by
  have h0 := convexOn_linear_comb2 2 0 (-1)
  have h1 := convexOn_linear_comb2 (-2) 2 (-2)
  have h2 := convexOn_linear_comb2 (-2) (-2) (-2)
  have heq : pwAffineNet =
      (fun v ↦ 2 * v 0 + 0 * v 1 + (-1)) ⊔
        ((fun v ↦ -2 * v 0 + 2 * v 1 + (-2)) ⊔ (fun v ↦ -2 * v 0 + (-2) * v 1 + (-2))) := by
    ext v
    simp only [pwAffineNet_def, Pi.sup_apply, zero_mul, add_zero, neg_mul, ← sub_eq_add_neg]
  rw [heq]
  exact h0.sup (h1.sup h2)

private lemma hasGradientAt_affine2 (c₀ c₁ c₂ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ c₀ * z 0 + c₁ * z 1 + c₂)
      (WithLp.toLp 2 ![c₀, c₁]) v := by
  have h0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) v :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1)
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) v :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
  have hfd : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ c₀ * z 0 + c₁ * z 1 + c₂)
      (c₀ • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        c₁ • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) v :=
    ((h0.const_mul c₀).add (h1.const_mul c₁)).add_const c₂
  rw [hasGradientAt_iff_hasFDerivAt_innerSL]
  refine hfd.congr_fderiv (ContinuousLinearMap.ext fun z ↦ ?_)
  simp [PiLp.inner_apply, Fin.sum_univ_two]
  ring

private lemma continuous_pwPiece0 :
    Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦ 2 * z 0 - 1) :=
  ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.const_mul 2).sub continuous_const

private lemma continuous_pwPiece1 :
    Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦ -2 * z 0 + 2 * z 1 - 2) :=
  (((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.const_mul (-2)).add
    ((EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.const_mul 2)).sub continuous_const

private lemma continuous_pwPiece2 :
    Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦ -2 * z 0 - 2 * z 1 - 2) :=
  (((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.const_mul (-2)).sub
    ((EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.const_mul 2)).sub continuous_const

private lemma pwAffineNet_eventually_eq_piece0 {p : EuclideanSpace ℝ (Fin 2)}
    (hp : ‖p‖ = 0 ∨ p = witnessTriangle 0) :
    pwAffineNet =ᶠ[𝓝 p] fun z ↦ 2 * z 0 + 0 * z 1 + (-1) := by
  have hlt1 : 2 * p 0 - 1 > -2 * p 0 + 2 * p 1 - 2 := by
    rcases hp with h0 | rfl
    · have hp0 : p = 0 := norm_eq_zero.mp h0; subst hp0; norm_num
    · simp [witnessTriangle]; norm_num
  have hlt2 : 2 * p 0 - 1 > -2 * p 0 - 2 * p 1 - 2 := by
    rcases hp with h0 | rfl
    · have hp0 : p = 0 := norm_eq_zero.mp h0; subst hp0; norm_num
    · simp [witnessTriangle]; norm_num
  filter_upwards [(isOpen_lt continuous_pwPiece1 continuous_pwPiece0).mem_nhds hlt1,
      (isOpen_lt continuous_pwPiece2 continuous_pwPiece0).mem_nhds hlt2]
    with z hz1 hz2
  simp only [pwAffineNet_def, zero_mul, add_zero, ← sub_eq_add_neg]
  rw [max_eq_left (max_le hz1.le hz2.le)]

private lemma pwAffineNet_eventually_eq_piece1 :
    pwAffineNet =ᶠ[𝓝 (witnessTriangle 1)] fun z ↦ -2 * z 0 + 2 * z 1 + (-2) := by
  have hlt0 :
      2 * witnessTriangle 1 0 - 1 < -2 * witnessTriangle 1 0 + 2 * witnessTriangle 1 1 - 2 := by
    simp [witnessTriangle]
    norm_num
  have hlt2 : -2 * witnessTriangle 1 0 - 2 * witnessTriangle 1 1 - 2 <
      -2 * witnessTriangle 1 0 + 2 * witnessTriangle 1 1 - 2 := by
    simp [witnessTriangle]
  filter_upwards [(isOpen_lt continuous_pwPiece0 continuous_pwPiece1).mem_nhds hlt0,
      (isOpen_lt continuous_pwPiece2 continuous_pwPiece1).mem_nhds hlt2]
    with z hz0 hz2
  simp only [pwAffineNet_def, ← sub_eq_add_neg]
  rw [max_eq_left hz2.le, max_eq_right hz0.le]

private lemma pwAffineNet_eventually_eq_piece2 :
    pwAffineNet =ᶠ[𝓝 (witnessTriangle 2)] fun z ↦ -2 * z 0 + (-2) * z 1 + (-2) := by
  have hlt0 :
      2 * witnessTriangle 2 0 - 1 < -2 * witnessTriangle 2 0 - 2 * witnessTriangle 2 1 - 2 := by
    simp [witnessTriangle]
    norm_num
  have hlt1 : -2 * witnessTriangle 2 0 + 2 * witnessTriangle 2 1 - 2 <
      -2 * witnessTriangle 2 0 - 2 * witnessTriangle 2 1 - 2 := by
    simp [witnessTriangle]
  filter_upwards [(isOpen_lt continuous_pwPiece0 continuous_pwPiece2).mem_nhds hlt0,
      (isOpen_lt continuous_pwPiece1 continuous_pwPiece2).mem_nhds hlt1]
    with z hz0 hz1
  simp only [pwAffineNet_def]
  rw [max_eq_right hz1.le, max_eq_right hz0.le]
  ring

/-- Non-trivial Sobolev generalization gap witness: `fStar v = ‖v‖^2` and `pwAffineNet` are
convex and match identically in both value and gradient at all three vertices of
`witnessTriangle` (`sobolevLoss = 0`), while `‖∇f*(0) - ∇pwAffineNet(0)‖ = 2 > 0` and stays
bounded by `diam A_{0}` via `sobolev_generalization_gap_bound`. -/
theorem witness_sobolev_generalization_gap_nonzero :
    let fStar : EuclideanSpace ℝ (Fin 2) → ℝ := fun v ↦ ‖v‖ ^ 2
    sobolevLoss Finset.univ witnessTriangle fStar pwAffineNet = 0 ∧
      ‖gradient fStar 0 - gradient pwAffineNet 0‖ = 2 ∧
      ‖gradient fStar 0 - gradient pwAffineNet 0‖ ≤
        Metric.diam (feasibleGradientSetAt 0 witnessTriangle
          fun i ↦ gradient fStar (witnessTriangle i)) := by
  intro fStar
  have hf : ConvexOn ℝ (convexHull ℝ (Set.range witnessTriangle)) fStar :=
    strictConvexOn_norm_sq_euclid.convexOn.subset (Set.subset_univ _) (convex_convexHull ℝ _)
  have hnet : ConvexOn ℝ (convexHull ℝ (Set.range witnessTriangle)) pwAffineNet :=
    convexOn_pwAffineNet.subset (Set.subset_univ _) (convex_convexHull ℝ _)
  have hdf : Differentiable ℝ fStar := fun z ↦ (hasGradientAt_norm_sq_euclid z).differentiableAt
  have hg0 : HasGradientAt pwAffineNet (WithLp.toLp 2 ![2, 0]) 0 :=
    (hasGradientAt_affine2 2 0 (-1) 0).congr_of_eventuallyEq
      (pwAffineNet_eventually_eq_piece0 (Or.inl norm_zero))
  have hgx0 : HasGradientAt pwAffineNet (WithLp.toLp 2 ![2, 0]) (witnessTriangle 0) :=
    (hasGradientAt_affine2 2 0 (-1) (witnessTriangle 0)).congr_of_eventuallyEq
      (pwAffineNet_eventually_eq_piece0 (Or.inr rfl))
  have hgx1 : HasGradientAt pwAffineNet (WithLp.toLp 2 ![-2, 2]) (witnessTriangle 1) :=
    (hasGradientAt_affine2 (-2) 2 (-2) (witnessTriangle 1)).congr_of_eventuallyEq
      pwAffineNet_eventually_eq_piece1
  have hgx2 : HasGradientAt pwAffineNet (WithLp.toLp 2 ![-2, -2]) (witnessTriangle 2) :=
    (hasGradientAt_affine2 (-2) (-2) (-2) (witnessTriangle 2)).congr_of_eventuallyEq
      pwAffineNet_eventually_eq_piece2
  have hdnx : ∀ i, DifferentiableAt ℝ pwAffineNet (witnessTriangle i) := fun i ↦ by
    fin_cases i
    · exact hgx0.differentiableAt
    · exact hgx1.differentiableAt
    · exact hgx2.differentiableAt
  have hval : ∀ i : Fin 3, fStar (witnessTriangle i) = pwAffineNet (witnessTriangle i) := fun i ↦ by
    fin_cases i <;>
      simp [fStar, pwAffineNet_def, witnessTriangle, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_two] <;>
      norm_num
  have hgrad_eq : ∀ i : Fin 3,
      gradient fStar (witnessTriangle i) = gradient pwAffineNet (witnessTriangle i) := fun i ↦ by
    fin_cases i
    · change gradient fStar (witnessTriangle 0) = gradient pwAffineNet (witnessTriangle 0)
      rw [(hasGradientAt_norm_sq_euclid (witnessTriangle 0)).gradient, hgx0.gradient]
      ext j; fin_cases j <;> simp [witnessTriangle]
    · change gradient fStar (witnessTriangle 1) = gradient pwAffineNet (witnessTriangle 1)
      rw [(hasGradientAt_norm_sq_euclid (witnessTriangle 1)).gradient, hgx1.gradient]
      ext j; fin_cases j <;> simp [witnessTriangle]
    · change gradient fStar (witnessTriangle 2) = gradient pwAffineNet (witnessTriangle 2)
      rw [(hasGradientAt_norm_sq_euclid (witnessTriangle 2)).gradient, hgx2.gradient]
      ext j; fin_cases j <;> simp [witnessTriangle]
  have hloss : sobolevLoss Finset.univ witnessTriangle fStar pwAffineNet = 0 :=
    (sobolevLoss_eq_zero_iff Finset.univ_nonempty witnessTriangle fStar pwAffineNet).mpr
      fun i _ ↦ ⟨hval i, hgrad_eq i⟩
  have hgap := sobolev_generalization_gap_bound (by decide : 1 ≤ 2)
    witnessTriangle_mem_interior_convexHull hf hnet (hdf 0) hg0.differentiableAt
    (fun i ↦ hdf (witnessTriangle i)) hdnx hloss
  have hnorm2 : ‖gradient fStar 0 - gradient pwAffineNet 0‖ = 2 := by
    rw [(hasGradientAt_norm_sq_euclid 0).gradient, hg0.gradient, smul_zero, zero_sub, norm_neg,
      EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two]
  exact ⟨hloss, hnorm2, hgap.1⟩

/-- Nontrivial 2D 1-hidden-layer ICNN with nonnegative hidden/output weights. -/
def witnessFicnn : Optimization.Ficnn (k := 1) 2 1 (fun _ ↦ 2) where
  firstSkip := 1
  firstBias := 0
  interWeight := fun _ ↦ Matrix.of ![![1, 0], ![0, 1]]
  interSkip := fun _ ↦ 0
  interBias := fun _ ↦ 0
  outWeight := Matrix.of ![![1, 1]]
  outSkip := 0
  outBias := 0

/-- `witnessFicnn` has nonnegative inter-layer and output hidden weights. -/
theorem witnessFicnn_isNonnegWeights : witnessFicnn.IsNonnegWeights := by
  refine ⟨fun _ i j ↦ ?_, fun i j ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [witnessFicnn]
  · fin_cases i; fin_cases j <;> simp [witnessFicnn]

/-- Joint instantiation of the softplus ICNN pipeline (`contDiff_two`, `ConvexOn`,
`IsMonotoneOperatorOn`, `monotonicityLoss = 0`, and `icnn_sobolev_generalization_gap_bound`)
on `witnessFicnn` and `witnessTriangle`. -/
theorem witness_icnn_sobolev_gap_2D :
    let net := icnnEntropyClosure witnessFicnn 0 (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1
    ContDiff ℝ 2 net ∧ ConvexOn ℝ Set.univ net ∧
      GameTheory.IsMonotoneOperatorOn Set.univ (gradient net) ∧
      monotonicityLoss Finset.univ witnessTriangle (gradient net) = 0 ∧
      ‖gradient net 0 - gradient net 0‖ ≤
        Metric.diam (feasibleGradientSetAt 0 witnessTriangle
          fun i ↦ gradient net (witnessTriangle i)) := by
  intro net
  have hW := witnessFicnn_isNonnegWeights
  have hdiff : Differentiable ℝ net :=
    differentiable_icnnEntropyClosure witnessFicnn 0 1 0 1
  have hconv : ConvexOn ℝ (convexHull ℝ (Set.range witnessTriangle)) net :=
    (convexOn_icnnEntropyClosure hW 0 1 (by norm_num)).subset (Set.subset_univ _)
      (convex_convexHull ℝ _)
  have hloss : sobolevLoss Finset.univ witnessTriangle net net = 0 := by
    rw [sobolevLoss_eq_zero_iff Finset.univ_nonempty]
    intro i _; exact ⟨rfl, rfl⟩
  have hgap := icnn_sobolev_generalization_gap_bound (by decide : 1 ≤ 2) hW 0 1
    (by norm_num : (0 : ℝ) ≤ 1) witnessTriangle_mem_interior_convexHull hconv (hdiff 0)
    (fun i ↦ hdiff (witnessTriangle i)) hloss
  exact ⟨contDiff_two_icnnEntropyClosure witnessFicnn 0 1 0 1,
    convexOn_icnnEntropyClosure hW 0 1 (by norm_num),
    isMonotoneOperatorOn_gradient_icnnEntropyClosure hW 0 1 (by norm_num),
    monotonicityLoss_eq_zero_gradient_icnnEntropyClosure hW 0 1 (by norm_num) _ _, hgap.1⟩

end TriangleAndIcnnWitnesses

/-! ### 2. Concrete 1D `M₁` Maxwell–Boltzmann Closure Witness -/

section M1ClosureWitness

/-- The 1D `M₁` monomial moment basis `v ↦ [1, v]` on `[-1, 1]`. -/
def m1Basis1D (v : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1, v]

/-- The 1D `M₁` monomial basis `m1Basis1D` is continuous on `[-1, 1]`. -/
theorem m1Basis1D_continuousOn : ContinuousOn m1Basis1D (Icc (-1 : ℝ) 1) := by
  have hfun : m1Basis1D = fun v : ℝ ↦
      WithLp.toLp 2 ![1, 0] + v • WithLp.toLp 2 ![0, 1] := by
    funext v; ext i; fin_cases i <;> simp [m1Basis1D]
  rw [hfun]
  exact (continuous_const.add (continuous_id.smul continuous_const)).continuousOn

/-- Lebesgue measure charges every nonempty relatively open subset of `[-1, 1]`. -/
theorem volume_inter_Icc_pos (U : Set ℝ) (hU : IsOpen U) (hne : (U ∩ Icc (-1 : ℝ) 1).Nonempty) :
    0 < volume (U ∩ Icc (-1 : ℝ) 1) := by
  obtain ⟨v₀, hv₀U, hv₀I⟩ := hne
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hU v₀ hv₀U
  by_cases hle : v₀ ≤ 0
  · let δ := min (r / 2) 1
    have hδ : 0 < δ := lt_min (half_pos hr_pos) zero_lt_one
    have hsub : Icc v₀ (v₀ + δ) ⊆ U ∩ Icc (-1 : ℝ) 1 := fun x hx ↦
      ⟨hr_ball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;>
          linarith [hx.1, hx.2, min_le_left (r / 2) 1]),
        ⟨hv₀I.1.trans hx.1, hx.2.trans (by linarith [min_le_right (r / 2) 1])⟩⟩
    calc (0 : ENNReal) < ENNReal.ofReal (v₀ + δ - v₀) := by simp [hδ]
      _ = volume (Icc v₀ (v₀ + δ)) := (Real.volume_Icc).symm
      _ ≤ volume (U ∩ Icc (-1 : ℝ) 1) := measure_mono hsub
  · let δ := min (r / 2) 1
    have hδ : 0 < δ := lt_min (half_pos hr_pos) zero_lt_one
    have hsub : Icc (v₀ - δ) v₀ ⊆ U ∩ Icc (-1 : ℝ) 1 := fun x hx ↦
      ⟨hr_ball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;>
          linarith [hx.1, hx.2, min_le_left (r / 2) 1]),
        ⟨by linarith [hx.1, min_le_right (r / 2) 1], hx.2.trans hv₀I.2⟩⟩
    calc (0 : ENNReal) < ENNReal.ofReal (v₀ - (v₀ - δ)) := by simp [hδ]
      _ = volume (Icc (v₀ - δ) v₀) := (Real.volume_Icc).symm
      _ ≤ volume (U ∩ Icc (-1 : ℝ) 1) := measure_mono hsub

/-- The image of `[-1, 1]` under `m1Basis1D` spans `EuclideanSpace ℝ (Fin 2)`. -/
theorem span_m1Basis1D_eq_top : Submodule.span ℝ (m1Basis1D '' Icc (-1 : ℝ) 1) = ⊤ := by
  rw [eq_top_iff]
  intro z _
  have h0 : m1Basis1D 0 ∈ Submodule.span ℝ (m1Basis1D '' Icc (-1 : ℝ) 1) :=
    Submodule.subset_span ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩
  have h1 : m1Basis1D 1 ∈ Submodule.span ℝ (m1Basis1D '' Icc (-1 : ℝ) 1) :=
    Submodule.subset_span ⟨1, ⟨by norm_num, by norm_num⟩, rfl⟩
  have he1 : m1Basis1D 1 - m1Basis1D 0 ∈ Submodule.span ℝ (m1Basis1D '' Icc (-1 : ℝ) 1) :=
    Submodule.sub_mem _ h1 h0
  have hz : z = z 0 • m1Basis1D 0 + z 1 • (m1Basis1D 1 - m1Basis1D 0) := by
    ext i; fin_cases i <;> simp [m1Basis1D]
  rw [hz]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ h0) (Submodule.smul_mem _ _ he1)

/-- Joint inhabitation of the Legendre duality, gradient inversion, strict convexity, and dual
Hessian positive-definiteness theorems on the genuine 1D `M₁` Maxwell–Boltzmann closure over
`[-1, 1]`. -/
theorem witness_1D_M1_legendre_and_hessian (α : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (minimalEntropy volume (Icc (-1 : ℝ) 1) m1Basis1D) α
        (momentVec volume (Icc (-1 : ℝ) 1) m1Basis1D (entropyReconstruction m1Basis1D α)) ∧
      gradient (minimalEntropy volume (Icc (-1 : ℝ) 1) m1Basis1D)
        (momentVec volume (Icc (-1 : ℝ) 1) m1Basis1D (entropyReconstruction m1Basis1D α)) = α ∧
      StrictConvexOn ℝ (range fun β ↦
        momentVec volume (Icc (-1 : ℝ) 1) m1Basis1D (entropyReconstruction m1Basis1D β))
        (minimalEntropy volume (Icc (-1 : ℝ) 1) m1Basis1D) ∧
      (dualHessian volume (Icc (-1 : ℝ) 1) m1Basis1D α).PosDef := by
  have : IsFiniteMeasure (volume.restrict (Icc (-1 : ℝ) 1)) := isFiniteMeasure_restrict.mpr (by
    rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne)
  exact ⟨hasGradientAt_minimalEntropy isCompact_Icc measurableSet_Icc m1Basis1D_continuousOn
      volume_inter_Icc_pos span_m1Basis1D_eq_top α,
    gradient_minimalEntropy_eq_multiplier isCompact_Icc measurableSet_Icc m1Basis1D_continuousOn
      volume_inter_Icc_pos span_m1Basis1D_eq_top α,
    strictConvexOn_minimalEntropy isCompact_Icc measurableSet_Icc m1Basis1D_continuousOn
      volume_inter_Icc_pos span_m1Basis1D_eq_top,
    dualHessian_posDef isCompact_Icc measurableSet_Icc m1Basis1D_continuousOn
      volume_inter_Icc_pos span_m1Basis1D_eq_top α⟩

/-- Nonemptiness of `samplingSet` at `αʳ = 0` for the 1D `M₁` closure with `M_bound = 1, τ = 0`. -/
theorem witness_samplingSet_nonempty_1D_M1 :
    (0 : EuclideanSpace ℝ (Fin 1)) ∈
      samplingSet volume (Icc (-1 : ℝ) 1)
        (fun v : ℝ ↦ WithLp.toLp 2 ![v]) 1 0 := by
  have hm : (fun v : ℝ ↦ joinMoment 1 (WithLp.toLp 2 ![v])) = m1Basis1D := by
    ext v i
    fin_cases i
    · simp [m1Basis1D]
    · simp [m1Basis1D, joinMoment_def]
  have hpos := (witness_1D_M1_legendre_and_hessian
    (normalizedMultiplier volume (Icc (-1 : ℝ) 1)
      (fun v : ℝ ↦ WithLp.toLp 2 ![v]) 0)).2.2.2
  rw [mem_samplingSet_iff]
  refine ⟨by norm_num, ?_⟩
  simp only [hm]
  let j₀ : Fin (Fintype.card (Fin (1 + 1))) := ⟨0, by simp⟩
  let e : Fin (Fintype.card (Fin (1 + 1))) ≃ Fin (1 + 1) :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin (1 + 1))))
  have h0 : 0 < hpos.1.eigenvalues (e j₀.rev) := hpos.eigenvalues_pos (e j₀.rev)
  change 0 < hpos.1.eigenvalues₀ (e.symm (e j₀.rev)) at h0
  rw [e.symm_apply_apply] at h0
  simpa only [Matrix.IsHermitian.eigenvaluesInc_def, j₀] using h0

end M1ClosureWitness

/-! ### 3. Compiling Counterexamples for Source Statement Errata
(`README.md#formalization-notes`) -/

section ErrataCounterexamples

/-- **Erratum 1 (`main.tex:688`, )**: under convexity (without strict convexity),
the strict face inequality `⟪v_i, x_i⟫_ℝ < ⟪∇f*(x_i), x_i⟫_ℝ` fails and all `d + 1` vertices
collapse to a single point. Here `witnessTriangle` encloses `0`, `fStar = 0` is convex and
smooth, yet `feasibleSlack = 0`, equality `⟪v_i, x_i⟫_ℝ = ⟪∇f*(x_i), x_i⟫_ℝ` holds for every `i`,
and `feasibleGradientSet = {0}`. -/
theorem erratum_strict_inequality_counterexample :
    let fStar : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 0
    let g := fun i ↦ gradient fStar (witnessTriangle i)
    let v := polyhedronVertex witnessTriangle witnessTriangle_mem_interior_convexHull g
    ConvexOn ℝ (convexHull ℝ (Set.range witnessTriangle)) fStar ∧
      Differentiable ℝ fStar ∧
      feasibleSlack witnessTriangleWeights witnessTriangle g = 0 ∧
      (∀ i, ⟪v i, witnessTriangle i⟫_ℝ = ⟪g i, witnessTriangle i⟫_ℝ) ∧
      (∀ i, ¬ ⟪v i, witnessTriangle i⟫_ℝ < ⟪g i, witnessTriangle i⟫_ℝ) ∧
      (∀ i, v i = 0) ∧
      feasibleGradientSet witnessTriangle g = {0} := by
  intro fStar g v
  have hf : ConvexOn ℝ (convexHull ℝ (Set.range witnessTriangle)) fStar :=
    (convexOn_const (0 : ℝ) convex_univ).subset (Set.subset_univ _) (convex_convexHull ℝ _)
  have hg : ∀ i, g i = 0 := fun i ↦ by simp [g, fStar]
  have hv : ∀ i, v i = 0 := fun i ↦ by
    refine (existsUnique_mem_gradientFaceHyperplane_of_ne witnessTriangle g
      witnessTriangle_mem_interior_convexHull i).unique
      (fun j hji ↦ polyhedronVertex_inner_of_ne witnessTriangle
        witnessTriangle_mem_interior_convexHull g hji)
      fun j _ ↦ by simp [hg]
  refine ⟨hf, differentiable_const 0, by simp [feasibleSlack_def, hg], fun i ↦ by simp [hv, hg],
    fun i hlt ↦ by simp [hv, hg] at hlt, hv, ?_⟩
  ext w
  simp only [mem_feasibleGradientSet, hg, inner_zero_left, Set.mem_singleton_iff]
  refine ⟨fun hw ↦ ?_, fun h0 i ↦ by rw [h0, inner_zero_left]⟩
  have hneg : ∀ i, ⟪w, witnessTriangle i⟫_ℝ = 0 := fun i ↦ by
    have hsum0 : ∑ m, witnessTriangleWeights m * ⟪w, witnessTriangle m⟫_ℝ = 0 := by
      have h : ∑ m, witnessTriangleWeights m * ⟪w, witnessTriangle m⟫_ℝ =
          ⟪w, ∑ m, witnessTriangleWeights m • witnessTriangle m⟫_ℝ := by
        rw [inner_sum]; exact Finset.sum_congr rfl fun m _ ↦ (inner_smul_right _ _ _).symm
      rw [h, witnessTriangleWeights_comb, inner_zero_right]
    have hle : ∀ m ∈ Finset.univ, 0 ≤ witnessTriangleWeights m * (-⟪w, witnessTriangle m⟫_ℝ) :=
      fun m _ ↦ mul_nonneg (witnessTriangleWeights_pos m).le (neg_nonneg.mpr (hw m))
    have hsum_neg : ∑ m ∈ Finset.univ, witnessTriangleWeights m * (-⟪w, witnessTriangle m⟫_ℝ) =
        0 := by
      simp only [mul_neg, Finset.sum_neg_distrib, hsum0, neg_zero]
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg hle).mp hsum_neg i (Finset.mem_univ i)
    linarith [(mul_eq_zero.mp hterm).resolve_left (witnessTriangleWeights_pos i).ne']
  exact (existsUnique_mem_gradientFaceHyperplane_of_ne witnessTriangle g
    witnessTriangle_mem_interior_convexHull 0).unique
    (fun j _ ↦ by simp [hg, hneg j])
    fun j _ ↦ by simp [hg]

/-- **Erratum 2 (`main.tex:631, 653, 657`,  proof)**: `d + 1` points enclosing
`0` in `ℝ^d` are never linearly independent; rather they are affinely independent and every
`d`-element subset is linearly independent. -/
theorem erratum_linearIndependent_counterexample :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (convexHull ℝ (Set.range witnessTriangle)) ∧
      ¬ LinearIndependent ℝ witnessTriangle ∧
      AffineIndependent ℝ witnessTriangle ∧
      ∀ i : Fin 3, LinearIndependent ℝ (witnessTriangle ∘ i.succAbove) :=
  ⟨witnessTriangle_mem_interior_convexHull,
    fun hli ↦ by
      have hzero := (Fintype.linearIndependent_iff.mp hli)
        witnessTriangleWeights witnessTriangleWeights_comb 0
      linarith [witnessTriangleWeights_pos 0],
    affineIndependent_of_mem_interior_convexHull witnessTriangle_mem_interior_convexHull,
    fun i ↦ linearIndependent_succAbove_of_zero_mem_interior_convexHull
      witnessTriangle_mem_interior_convexHull i⟩

/-- Thin 2D unit-vector triangle showing arbitrary index pairs `(i, j)` fail Eq. (95). -/
def thinTriangle : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![399 / 401, 40 / 401],
    WithLp.toLp 2 ![-399 / 401, 40 / 401],
    WithLp.toLp 2 ![0, -1]]

/-- Every vertex of `thinTriangle` has unit Euclidean norm. -/
theorem thinTriangle_norm (i : Fin 3) : ‖thinTriangle i‖ = 1 := by
  have hsq : ‖thinTriangle i‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    fin_cases i <;> simp [thinTriangle] <;> norm_num
  exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg (thinTriangle i)])

/-- `0` lies strictly in the interior of the convex hull of `thinTriangle`. -/
theorem thinTriangle_mem_interior_convexHull :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (convexHull ℝ (Set.range thinTriangle)) := by
  refine mem_interior.mpr ⟨Metric.ball 0 (1 / 40), fun y hy ↦ ?_,
    Metric.isOpen_ball, Metric.mem_ball_self (by norm_num)⟩
  rw [Metric.mem_ball, dist_zero_right] at hy
  have hy0 := abs_lt.mp ((abs_apply_le_norm_euclid2 y 0).trans_lt hy)
  have hy1 := abs_lt.mp ((abs_apply_le_norm_euclid2 y 1).trans_lt hy)
  let w : Fin 3 → ℝ :=
    ![401 / 882 * (1 + y 1) + 401 / 798 * y 0,
      401 / 882 * (1 + y 1) - 401 / 798 * y 0,
      40 / 441 - 401 / 441 * y 1]
  have hw_nn : ∀ i : Fin 3, 0 ≤ w i := fun i ↦ by
    fin_cases i <;> dsimp [w] <;> linarith
  have hw_sum : ∑ i : Fin 3, w i = 1 := by
    simp [w, Fin.sum_univ_three]; ring
  have hw_comb : Finset.univ.centerMass w thinTriangle = y := by
    simp only [Finset.centerMass, hw_sum, inv_one, one_smul]
    ext j
    fin_cases j <;> simp [w, thinTriangle, Fin.sum_univ_three] <;> ring
  rw [← hw_comb]
  exact Finset.centerMass_mem_convexHull Finset.univ (fun i _ ↦ hw_nn i) (by linarith)
    fun i _ ↦ Set.mem_range_self i

/-- **Erratum 3 (`main.tex:744–745`, Eq. (95))**: for arbitrary unquantified face indices `(0, 1)`,
the diameter `diam(A)` strictly exceeds `(‖X₀⁻¹‖ + ‖X₁⁻¹‖) C_{x*}`, showing Eq. (95) holds only
for a diameter-attaining pair `(i, j)` (or with `max_{i,j}`). -/
theorem erratum_arbitrary_pair_diam_counterexample :
    let fStar : EuclideanSpace ℝ (Fin 2) → ℝ := fun v ↦ (1 / 2 : ℝ) * ‖v‖ ^ 2
    let g := fun i ↦ gradient fStar (thinTriangle i)
    ConvexOn ℝ (convexHull ℝ (Set.range thinTriangle)) fStar ∧
      Differentiable ℝ fStar ∧
      (∀ i, ‖thinTriangle i‖ = 1) ∧
      (‖((faceNormalizedEquivAt 0 thinTriangle thinTriangle_mem_interior_convexHull
          (by decide) 0).symm : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖ +
        ‖((faceNormalizedEquivAt 0 thinTriangle thinTriangle_mem_interior_convexHull
          (by decide) 1).symm : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖) * gradSpread g <
        Metric.diam (feasibleGradientSetAt 0 thinTriangle g) := by
  intro fStar g
  have hf_grad : ∀ v : EuclideanSpace ℝ (Fin 2), HasGradientAt fStar v v := fun v ↦ by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine ((hasStrictFDerivAt_norm_sq v).hasFDerivAt.const_mul (1 / 2 : ℝ)).congr_fderiv
      (ContinuousLinearMap.ext fun y ↦ ?_)
    simp [InnerProductSpace.toDual_apply_apply, nsmul_eq_mul]
  have hg : ∀ i, g i = thinTriangle i := fun i ↦ (hf_grad (thinTriangle i)).gradient
  have hf_conv : ConvexOn ℝ (convexHull ℝ (Set.range thinTriangle)) fStar :=
    (strictConvexOn_norm_sq_euclid.convexOn.smul (by norm_num : (0 : ℝ) ≤ 1 / 2)).subset
      (Set.subset_univ _) (convex_convexHull ℝ _)
  have hdiff : Differentiable ℝ fStar := fun z ↦ (hf_grad z).differentiableAt
  have hop0 : ‖((faceNormalizedEquivAt 0 thinTriangle thinTriangle_mem_interior_convexHull
      (by decide) 0).symm : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖ ≤ 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun y ↦ ?_
    set e := faceNormalizedEquivAt 0 thinTriangle thinTriangle_mem_interior_convexHull (by decide) 0
    set v := e.symm y
    have hy0 : ⟪v, unitRelVec 0 thinTriangle 1⟫_ℝ = y 0 := by
      simpa [e, v, faceNormalizedEquivAt_apply] using congrFun (e.apply_symm_apply y) 0
    have hy1 : ⟪v, unitRelVec 0 thinTriangle 2⟫_ℝ = y 1 := by
      simpa [e, v, faceNormalizedEquivAt_apply] using congrFun (e.apply_symm_apply y) 1
    have hu1 : unitRelVec 0 thinTriangle 1 = thinTriangle 1 := by
      rw [unitRelVec_def, sub_zero, thinTriangle_norm 1, inv_one, one_smul]
    have hu2 : unitRelVec 0 thinTriangle 2 = thinTriangle 2 := by
      rw [unitRelVec_def, sub_zero, thinTriangle_norm 2, inv_one, one_smul]
    rw [hu1] at hy0
    rw [hu2] at hy1
    have hv1 : v 1 = -y 1 := by
      simp [thinTriangle, PiLp.inner_apply, Fin.sum_univ_two] at hy1; linarith
    have hv0 : v 0 = -(401 / 399) * y 0 - (40 / 399) * y 1 := by
      simp [thinTriangle, PiLp.inner_apply, Fin.sum_univ_two] at hy0
      linarith
    have hy0_le : |y 0| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm y 0
    have hy1_le : |y 1| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm y 1
    have hsq : ‖v‖ ^ 2 ≤ (2 * ‖y‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      have h0_abs : |v 0| ≤ (441 / 399) * ‖y‖ := by
        rw [hv0]
        calc |-(401 / 399) * y 0 - (40 / 399) * y 1|
            ≤ |-(401 / 399) * y 0| + |(40 / 399) * y 1| := abs_sub _ _
          _ = (401 / 399) * |y 0| + (40 / 399) * |y 1| := by
              rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 401 / 399), abs_mul,
                abs_of_pos (by norm_num : (0 : ℝ) < 40 / 399)]
          _ ≤ (401 / 399) * ‖y‖ + (40 / 399) * ‖y‖ := by linarith
          _ = (441 / 399) * ‖y‖ := by ring
      have h0_sq : v 0 ^ 2 ≤ ((441 / 399) * ‖y‖) ^ 2 := by
        nlinarith [sq_abs (v 0), abs_nonneg (v 0)]
      have h1_sq : v 1 ^ 2 ≤ ‖y‖ ^ 2 := by
        rw [hv1, neg_sq]; nlinarith [sq_abs (y 1), abs_nonneg (y 1)]
      nlinarith [sq_nonneg ‖y‖]
    exact le_of_sq_le_sq hsq (by positivity)
  have hop1 : ‖((faceNormalizedEquivAt 0 thinTriangle thinTriangle_mem_interior_convexHull
      (by decide) 1).symm : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖ ≤ 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun y ↦ ?_
    set e := faceNormalizedEquivAt 0 thinTriangle thinTriangle_mem_interior_convexHull (by decide) 1
    set v := e.symm y
    have hy0 : ⟪v, unitRelVec 0 thinTriangle 0⟫_ℝ = y 0 := by
      simpa [e, v, faceNormalizedEquivAt_apply] using congrFun (e.apply_symm_apply y) 0
    have hy1 : ⟪v, unitRelVec 0 thinTriangle 2⟫_ℝ = y 1 := by
      simpa [e, v, faceNormalizedEquivAt_apply] using congrFun (e.apply_symm_apply y) 1
    have hu0 : unitRelVec 0 thinTriangle 0 = thinTriangle 0 := by
      rw [unitRelVec_def, sub_zero, thinTriangle_norm 0, inv_one, one_smul]
    have hu2 : unitRelVec 0 thinTriangle 2 = thinTriangle 2 := by
      rw [unitRelVec_def, sub_zero, thinTriangle_norm 2, inv_one, one_smul]
    rw [hu0] at hy0
    rw [hu2] at hy1
    have hv1 : v 1 = -y 1 := by
      simp [thinTriangle, PiLp.inner_apply, Fin.sum_univ_two] at hy1; linarith
    have hv0 : v 0 = (401 / 399) * y 0 + (40 / 399) * y 1 := by
      simp [thinTriangle, PiLp.inner_apply, Fin.sum_univ_two] at hy0
      linarith
    have hy0_le : |y 0| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm y 0
    have hy1_le : |y 1| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm y 1
    have hsq : ‖v‖ ^ 2 ≤ (2 * ‖y‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      have h0_abs : |v 0| ≤ (441 / 399) * ‖y‖ := by
        rw [hv0]
        calc |(401 / 399) * y 0 + (40 / 399) * y 1|
            ≤ |(401 / 399) * y 0| + |(40 / 399) * y 1| := abs_add_le _ _
          _ = (401 / 399) * |y 0| + (40 / 399) * |y 1| := by
              rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 401 / 399), abs_mul,
                abs_of_pos (by norm_num : (0 : ℝ) < 40 / 399)]
          _ ≤ (401 / 399) * ‖y‖ + (40 / 399) * ‖y‖ := by linarith
          _ = (441 / 399) * ‖y‖ := by ring
      have h0_sq : v 0 ^ 2 ≤ ((441 / 399) * ‖y‖) ^ 2 := by
        nlinarith [sq_abs (v 0), abs_nonneg (v 0)]
      have h1_sq : v 1 ^ 2 ≤ ‖y‖ ^ 2 := by
        rw [hv1, neg_sq]; nlinarith [sq_abs (y 1), abs_nonneg (y 1)]
      nlinarith [sq_nonneg ‖y‖]
    exact le_of_sq_le_sq hsq (by positivity)
  have hgs : gradSpread g ≤ 2 := by
    rw [gradSpread_def]
    refine Finset.sup'_le Finset.univ_nonempty _ fun p _ ↦ ?_
    rw [hg p.1, hg p.2]
    calc ‖thinTriangle p.1 - thinTriangle p.2‖ ≤ ‖thinTriangle p.1‖ + ‖thinTriangle p.2‖ :=
          norm_sub_le _ _
      _ = 2 := by rw [thinTriangle_norm, thinTriangle_norm]; norm_num
  have hlhs_le : (‖((faceNormalizedEquivAt 0 thinTriangle thinTriangle_mem_interior_convexHull
      (by decide) 0).symm : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖ +
      ‖((faceNormalizedEquivAt 0 thinTriangle thinTriangle_mem_interior_convexHull
      (by decide) 1).symm : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖) * gradSpread g ≤ 8 := by
    have hgs_nn : 0 ≤ gradSpread g := (norm_nonneg _).trans (norm_sub_le_gradSpread g 0 0)
    nlinarith [norm_nonneg ((faceNormalizedEquivAt 0 thinTriangle
      thinTriangle_mem_interior_convexHull (by decide) 0).symm :
      (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2))]
  let w₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 401 / 40]
  let w₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-441 / 399, -1]
  have hinner : ∀ i : Fin 3, ⟪thinTriangle i, thinTriangle i⟫_ℝ = 1 := fun i ↦ by
    rw [real_inner_self_eq_norm_sq, thinTriangle_norm, one_pow]
  have hw₂ : w₂ ∈ feasibleGradientSetAt 0 thinTriangle g := fun i ↦ by
    rw [sub_zero, hg i, hinner i]
    fin_cases i <;>
      simp only [w₂, thinTriangle, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
      norm_num
  have hw₀ : w₀ ∈ feasibleGradientSetAt 0 thinTriangle g := fun i ↦ by
    rw [sub_zero, hg i, hinner i]
    fin_cases i <;>
      simp only [w₀, thinTriangle, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
      norm_num
  have hbd : Bornology.IsBounded (feasibleGradientSetAt 0 thinTriangle g) :=
    isBounded_feasibleGradientSet (zero_mem_interior_convexHull_sub
      thinTriangle_mem_interior_convexHull) ⟨w₂, hw₂⟩
  have hdiam_ge : (11 : ℝ) ≤ Metric.diam (feasibleGradientSetAt 0 thinTriangle g) := by
    have hdist_ge : (11 : ℝ) ≤ dist w₂ w₀ := by
      rw [dist_eq_norm]
      have hcomp : (11 : ℝ) ≤ |w₂ 1 - w₀ 1| := by
        simp [w₂, w₀]; norm_num
      exact hcomp.trans (abs_apply_le_norm_euclid2 (w₂ - w₀) 1)
    exact hdist_ge.trans (Metric.dist_le_diam_of_mem hbd hw₂ hw₀)
  exact ⟨hf_conv, hdiff, thinTriangle_norm, by linarith⟩

end ErrataCounterexamples

/-! ### 4. Structure-Preservation Witness for 1D Linear Boltzmann Scattering -/

section StructurePreservationWitness

/-- The 1D linear isotropic Boltzmann scattering collision operator on `[-1, 1]`
(`main.tex:180, 882` with constant kernel `1 / 2`). -/
def linearBoltzmannScattering (g : ℝ → ℝ) (v : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ u in Icc (-1 : ℝ) 1, (g u - g v) ∂volume

theorem linearBoltzmannScattering_def (g : ℝ → ℝ) (v : ℝ) :
    linearBoltzmannScattering g v =
      (1 / 2 : ℝ) * ∫ u in Icc (-1 : ℝ) 1, (g u - g v) ∂volume := by rfl

/-- The collision-invariant subspace `E` for `linearBoltzmannScattering` on `[-1, 1]`,
consisting of functions equal `volume`-a.e. to a constant on `Icc (-1 : ℝ) 1`. -/
def collisionInvariantSubmodule : Submodule ℝ (ℝ → ℝ) where
  carrier := {φ : ℝ → ℝ | ∃ c : ℝ, ∀ᵐ v ∂volume.restrict (Icc (-1 : ℝ) 1), φ v = c}
  zero_mem' := ⟨0, Filter.Eventually.of_forall fun _ ↦ rfl⟩
  add_mem' := by
    rintro φ ψ ⟨c₁, h₁⟩ ⟨c₂, h₂⟩
    refine ⟨c₁ + c₂, ?_⟩
    filter_upwards [h₁, h₂] with v hv₁ hv₂
    simp [hv₁, hv₂]
  smul_mem' := by
    rintro r φ ⟨c, h⟩
    refine ⟨r * c, ?_⟩
    filter_upwards [h] with v hv
    simp [hv]

@[simp]
theorem mem_collisionInvariantSubmodule_iff {φ : ℝ → ℝ} :
    φ ∈ collisionInvariantSubmodule ↔
      ∃ c : ℝ, ∀ᵐ v ∂volume.restrict (Icc (-1 : ℝ) 1), φ v = c := by rfl

private lemma volume_real_Icc_neg_one_one : volume.real (Icc (-1 : ℝ) 1) = 2 := by
  simp only [Measure.real, Real.volume_Icc]
  norm_num

private lemma linearBoltzmannScattering_eq {g : ℝ → ℝ}
    (hg_int : IntegrableOn g (Icc (-1 : ℝ) 1) volume) (v : ℝ) :
    linearBoltzmannScattering g v =
      (1 / 2 : ℝ) * (∫ u in Icc (-1 : ℝ) 1, g u ∂volume) - g v := by
  have hconst : IntegrableOn (fun _ : ℝ ↦ g v) (Icc (-1 : ℝ) 1) volume :=
    continuousOn_const.integrableOn_compact isCompact_Icc
  rw [linearBoltzmannScattering_def, integral_sub hg_int hconst, setIntegral_const,
    volume_real_Icc_neg_one_one, smul_eq_mul]
  ring

private lemma linearBoltzmannScattering_integrableOn {g : ℝ → ℝ}
    (hg_int : IntegrableOn g (Icc (-1 : ℝ) 1) volume) :
    IntegrableOn (linearBoltzmannScattering g) (Icc (-1 : ℝ) 1) volume := by
  have hfun : linearBoltzmannScattering g =
      fun v ↦ (1 / 2 : ℝ) * (∫ u in Icc (-1 : ℝ) 1, g u ∂volume) - g v :=
    funext (linearBoltzmannScattering_eq hg_int)
  rw [hfun]
  exact (continuousOn_const.integrableOn_compact isCompact_Icc).sub hg_int

private lemma linearBoltzmannScattering_integral_eq_zero {g : ℝ → ℝ}
    (hg_int : IntegrableOn g (Icc (-1 : ℝ) 1) volume) :
    ∫ v in Icc (-1 : ℝ) 1, linearBoltzmannScattering g v ∂volume = 0 := by
  have hfun : linearBoltzmannScattering g =
      fun v ↦ (1 / 2 : ℝ) * (∫ u in Icc (-1 : ℝ) 1, g u ∂volume) - g v :=
    funext (linearBoltzmannScattering_eq hg_int)
  rw [hfun]
  have hconst : IntegrableOn
      (fun _ : ℝ ↦ (1 / 2 : ℝ) * ∫ u in Icc (-1 : ℝ) 1, g u ∂volume)
      (Icc (-1 : ℝ) 1) volume :=
    continuousOn_const.integrableOn_compact isCompact_Icc
  rw [integral_sub hconst hg_int, setIntegral_const, volume_real_Icc_neg_one_one, smul_eq_mul]
  ring

private lemma linearBoltzmann_half_integral_pos {g : ℝ → ℝ}
    (hg_pos : ∀ v ∈ Icc (-1 : ℝ) 1, 0 < g v)
    (hg_int : IntegrableOn g (Icc (-1 : ℝ) 1) volume) :
    0 < (1 / 2 : ℝ) * ∫ u in Icc (-1 : ℝ) 1, g u ∂volume := by
  have hnn : 0 ≤ᵐ[volume.restrict (Icc (-1 : ℝ) 1)] g := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
    exact (hg_pos v hv).le
  have hsupp : Icc (-1 : ℝ) 1 ⊆ Function.support g := fun v hv ↦ (hg_pos v hv).ne'
  have hmeas_pos : 0 < (volume.restrict (Icc (-1 : ℝ) 1)) (Function.support g) := by
    rw [Measure.restrict_apply' measurableSet_Icc, Set.inter_eq_right.mpr hsupp, Real.volume_Icc]
    norm_num
  have hint_pos : 0 < ∫ u in Icc (-1 : ℝ) 1, g u ∂volume :=
    (integral_pos_iff_support_of_nonneg_ae hnn hg_int).mpr hmeas_pos
  positivity

private lemma log_sub_mul_sub_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 ≤ (Real.log a - Real.log b) * (a - b) := by
  rcases le_total a b with hab | hba
  · exact mul_nonneg_of_nonpos_of_nonpos
      (sub_nonpos.mpr (Real.log_le_log ha hab)) (sub_nonpos.mpr hab)
  · exact mul_nonneg (sub_nonneg.mpr (Real.log_le_log hb hba)) (sub_nonneg.mpr hba)

private lemma eq_of_log_sub_mul_sub_eq_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : (Real.log a - Real.log b) * (a - b) = 0) : a = b := by
  rcases mul_eq_zero.mp h with hlog | hab
  · exact Real.log_injOn_pos ha hb (sub_eq_zero.mp hlog)
  · exact sub_eq_zero.mp hab

/-- Mass `m1Basis1D · 0 = 1` is a collision invariant for `linearBoltzmannScattering` on
`[-1, 1]`. -/
theorem linearBoltzmannScattering_collisionInvariant (g : ℝ → ℝ)
    (hg_int : IntegrableOn g (Icc (-1 : ℝ) 1) volume) :
    ∫ v in Icc (-1 : ℝ) 1, m1Basis1D v 0 * linearBoltzmannScattering g v ∂volume = 0 := by
  have hm0 : ∀ v, m1Basis1D v 0 = 1 := fun v ↦ by simp [m1Basis1D]
  simp_rw [hm0, one_mul]
  exact linearBoltzmannScattering_integral_eq_zero hg_int

/-- Kinetic entropy dissipation holds for `linearBoltzmannScattering` on `[-1, 1]`. -/
theorem linearBoltzmannScattering_entropyDissipation (g : ℝ → ℝ)
    (hg_pos : ∀ v ∈ Icc (-1 : ℝ) 1, 0 < g v)
    (hg_int : IntegrableOn g (Icc (-1 : ℝ) 1) volume)
    (hlog_int : IntegrableOn
      (fun v ↦ Real.log (g v) * linearBoltzmannScattering g v) (Icc (-1 : ℝ) 1) volume) :
    ∫ v in Icc (-1 : ℝ) 1, Real.log (g v) * linearBoltzmannScattering g v ∂volume ≤ 0 := by
  set c₀ : ℝ := (1 / 2 : ℝ) * ∫ u in Icc (-1 : ℝ) 1, g u ∂volume
  have hc0 : 0 < c₀ := linearBoltzmann_half_integral_pos hg_pos hg_int
  have hle : ∀ v ∈ Icc (-1 : ℝ) 1,
      Real.log (g v) * linearBoltzmannScattering g v ≤
        Real.log c₀ * linearBoltzmannScattering g v := by
    intro v hv
    have hnn := log_sub_mul_sub_nonneg hc0 (hg_pos v hv)
    have hq : linearBoltzmannScattering g v = c₀ - g v :=
      linearBoltzmannScattering_eq hg_int v
    rw [hq]
    linarith
  have hconst_int : IntegrableOn
      (fun v ↦ Real.log c₀ * linearBoltzmannScattering g v) (Icc (-1 : ℝ) 1) volume :=
    (linearBoltzmannScattering_integrableOn hg_int).const_mul (Real.log c₀)
  have hmono := setIntegral_mono_on hlog_int hconst_int measurableSet_Icc hle
  rw [integral_const_mul, linearBoltzmannScattering_integral_eq_zero hg_int, mul_zero] at hmono
  exact hmono

/-- Three-way kinetic H-theorem for `linearBoltzmannScattering` on `[-1, 1]` relative to the
collision-invariant subspace `collisionInvariantSubmodule`. -/
theorem linearBoltzmannScattering_hTheorem_tfae (g : ℝ → ℝ)
    (hg_pos : ∀ v ∈ Icc (-1 : ℝ) 1, 0 < g v)
    (hg_int : IntegrableOn g (Icc (-1 : ℝ) 1) volume)
    (hlog_int : IntegrableOn
      (fun v ↦ Real.log (g v) * linearBoltzmannScattering g v) (Icc (-1 : ℝ) 1) volume) :
    [∫ v in Icc (-1 : ℝ) 1, Real.log (g v) * linearBoltzmannScattering g v ∂volume = 0,
     ∀ᵐ v ∂volume.restrict (Icc (-1 : ℝ) 1), linearBoltzmannScattering g v = 0,
     (fun v ↦ Real.log (g v)) ∈ collisionInvariantSubmodule].TFAE := by
  set M := Icc (-1 : ℝ) 1
  set Q := linearBoltzmannScattering
  set c₀ : ℝ := (1 / 2 : ℝ) * ∫ u in M, g u ∂volume
  have hc0 : 0 < c₀ := linearBoltzmann_half_integral_pos hg_pos hg_int
  have h12 : (∫ v in M, Real.log (g v) * Q g v ∂volume = 0) →
      ∀ᵐ v ∂volume.restrict M, Q g v = 0 := by
    intro h0
    let hdiff : ℝ → ℝ := fun v ↦ Real.log c₀ * Q g v - Real.log (g v) * Q g v
    have hdiff_nn : 0 ≤ᵐ[volume.restrict M] hdiff := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
      have hq : Q g v = c₀ - g v := linearBoltzmannScattering_eq hg_int v
      have hmul : hdiff v = (Real.log c₀ - Real.log (g v)) * (c₀ - g v) := by
        dsimp [hdiff]; rw [hq]; ring
      rw [hmul]
      exact log_sub_mul_sub_nonneg hc0 (hg_pos v hv)
    have hdiff_int : IntegrableOn hdiff M volume :=
      ((linearBoltzmannScattering_integrableOn hg_int).const_mul (Real.log c₀)).sub hlog_int
    have hdiff_zero : ∫ v in M, hdiff v ∂volume = 0 := by
      dsimp [hdiff]
      rw [integral_sub ((linearBoltzmannScattering_integrableOn hg_int).const_mul (Real.log c₀))
          hlog_int,
        integral_const_mul, linearBoltzmannScattering_integral_eq_zero hg_int, mul_zero,
        zero_sub, h0, neg_zero]
    have hae0 : ∀ᵐ v ∂volume.restrict M, hdiff v = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hdiff_nn hdiff_int).mp hdiff_zero
    filter_upwards [ae_restrict_mem measurableSet_Icc, hae0] with v hv hdv
    have hq : Q g v = c₀ - g v := linearBoltzmannScattering_eq hg_int v
    have hmul : (Real.log c₀ - Real.log (g v)) * (c₀ - g v) = 0 := by
      calc (Real.log c₀ - Real.log (g v)) * (c₀ - g v) = hdiff v := by
            dsimp [hdiff]; rw [hq]; ring
        _ = 0 := hdv
    have hceq := eq_of_log_sub_mul_sub_eq_zero hc0 (hg_pos v hv) hmul
    rw [hq, hceq, sub_self]
  have h23 : (∀ᵐ v ∂volume.restrict M, Q g v = 0) →
      (fun v ↦ Real.log (g v)) ∈ collisionInvariantSubmodule := by
    intro hae
    rw [mem_collisionInvariantSubmodule_iff]
    refine ⟨Real.log c₀, ?_⟩
    filter_upwards [hae] with v hv
    have hq : Q g v = c₀ - g v := linearBoltzmannScattering_eq hg_int v
    rw [hq, sub_eq_zero] at hv
    rw [← hv]
  have h31 : (fun v ↦ Real.log (g v)) ∈ collisionInvariantSubmodule →
      ∫ v in M, Real.log (g v) * Q g v ∂volume = 0 := by
    intro hmem
    obtain ⟨c, hc⟩ := (mem_collisionInvariantSubmodule_iff).mp hmem
    have hae : (fun v ↦ Real.log (g v) * Q g v) =ᵐ[volume.restrict M] fun v ↦ c * Q g v := by
      filter_upwards [hc] with v hv
      rw [hv]
    rw [integral_congr_ae hae, integral_const_mul,
      linearBoltzmannScattering_integral_eq_zero hg_int, mul_zero]
  tfae_have 1 → 2 := h12
  tfae_have 2 → 3 := h23
  tfae_have 3 → 1 := h31
  tfae_finish

private lemma continuousOn_entropyReconstruction_m1 (α : EuclideanSpace ℝ (Fin 2)) :
    ContinuousOn (entropyReconstruction m1Basis1D α) (Icc (-1 : ℝ) 1) := by
  have hcont : Continuous (entropyReconstruction m1Basis1D α) := by
    have hm : Continuous m1Basis1D := by
      have hfun : m1Basis1D = fun v : ℝ ↦
          WithLp.toLp 2 ![1, 0] + v • WithLp.toLp 2 ![0, 1] := by
        funext v; ext i; fin_cases i <;> simp [m1Basis1D]
      rw [hfun]
      exact continuous_const.add (continuous_id.smul continuous_const)
    have hfun : entropyReconstruction m1Basis1D α = fun v ↦ Real.exp ⟪α, m1Basis1D v⟫_ℝ :=
      funext (entropyReconstruction_def m1Basis1D α)
    rw [hfun]
    exact Real.continuous_exp.comp (continuous_const.inner hm)
  exact hcont.continuousOn

/-- Joint intended-domain witness for `momentVec_collisionInvariant_eq_zero`,
`entropyDissipation_entropyReconstruction`, and `hTheorem_entropyReconstruction_tfae` on `[-1, 1]`
with `m1Basis1D`, `linearBoltzmannScattering` (`main.tex:180, 882`), and
`collisionInvariantSubmodule`. -/
theorem witness_1D_M1_structurePreservation (α : EuclideanSpace ℝ (Fin 2)) :
    let M : Set ℝ := Icc (-1 : ℝ) 1
    let Q := linearBoltzmannScattering
    let E := collisionInvariantSubmodule
    let f := entropyReconstruction m1Basis1D α
    momentVec volume M m1Basis1D (Q f) 0 = 0 ∧
      ⟪α, momentVec volume M m1Basis1D (Q f)⟫_ℝ ≤ 0 ∧
      [⟪α, momentVec volume M m1Basis1D (Q f)⟫_ℝ = 0,
       momentVec volume M m1Basis1D (Q f) = 0,
       (fun v ↦ ⟪α, m1Basis1D v⟫_ℝ) ∈ E,
       ∀ᵐ v ∂volume.restrict M, Q f v = 0].TFAE := by
  intro M Q E f
  have hf_int : IntegrableOn f M volume :=
    (continuousOn_entropyReconstruction_m1 α).integrableOn_compact isCompact_Icc
  have hQ_cont : ContinuousOn (Q f) M := by
    have hfun : Q f = fun v ↦ (1 / 2 : ℝ) * (∫ u in M, f u ∂volume) - f v :=
      funext (linearBoltzmannScattering_eq hf_int)
    rw [hfun]
    exact continuousOn_const.sub (continuousOn_entropyReconstruction_m1 α)
  have hInt : IntegrableOn (fun v ↦ Q f v • m1Basis1D v) M volume :=
    (hQ_cont.smul m1Basis1D_continuousOn).integrableOn_compact isCompact_Icc
  refine ⟨?_, ?_, ?_⟩
  · exact momentVec_collisionInvariant_eq_zero Q 0
      (fun g hg _ ↦ linearBoltzmannScattering_collisionInvariant g hg) f hf_int hInt
  · exact entropyDissipation_entropyReconstruction measurableSet_Icc Q
      linearBoltzmannScattering_entropyDissipation α hf_int hInt
  · exact hTheorem_entropyReconstruction_tfae measurableSet_Icc Q E
      linearBoltzmannScattering_hTheorem_tfae α hf_int hInt

/-- Positive (equilibrium `α = 0`) and negative (non-equilibrium `α = ![0, 1]`, with strictly
negative entropy dissipation and nonzero moment source/collision) benchmark instantiations of
`witness_1D_M1_structurePreservation`. -/
theorem witness_1D_M1_equilibrium_and_nonequilibrium :
    let M : Set ℝ := Icc (-1 : ℝ) 1
    let Q := linearBoltzmannScattering
    let αeq : EuclideanSpace ℝ (Fin 2) := 0
    let αneq : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    (⟪αeq, momentVec volume M m1Basis1D (Q (entropyReconstruction m1Basis1D αeq))⟫_ℝ = 0 ∧
      momentVec volume M m1Basis1D (Q (entropyReconstruction m1Basis1D αeq)) = 0 ∧
      ∀ᵐ v ∂volume.restrict M, Q (entropyReconstruction m1Basis1D αeq) v = 0) ∧
    ((fun v ↦ ⟪αneq, m1Basis1D v⟫_ℝ) ∉ collisionInvariantSubmodule ∧
      ⟪αneq, momentVec volume M m1Basis1D (Q (entropyReconstruction m1Basis1D αneq))⟫_ℝ < 0 ∧
      momentVec volume M m1Basis1D (Q (entropyReconstruction m1Basis1D αneq)) ≠ 0 ∧
      ¬ ∀ᵐ v ∂volume.restrict M, Q (entropyReconstruction m1Basis1D αneq) v = 0) := by
  intro M Q αeq αneq
  have heq_tfae := (witness_1D_M1_structurePreservation αeq).2.2
  have heq_mem : (fun v ↦ ⟪αeq, m1Basis1D v⟫_ℝ) ∈ collisionInvariantSubmodule := by
    rw [mem_collisionInvariantSubmodule_iff]
    exact ⟨0, Filter.Eventually.of_forall fun v ↦ by simp [αeq]⟩
  have heq : ⟪αeq, momentVec volume M m1Basis1D (Q (entropyReconstruction m1Basis1D αeq))⟫_ℝ = 0 ∧
      momentVec volume M m1Basis1D (Q (entropyReconstruction m1Basis1D αeq)) = 0 ∧
      ∀ᵐ v ∂volume.restrict M, Q (entropyReconstruction m1Basis1D αeq) v = 0 :=
    ⟨(heq_tfae.out 3 1).mp heq_mem,
      (heq_tfae.out 3 2).mp heq_mem,
      (heq_tfae.out 3 4).mp heq_mem⟩
  have hneq_not_mem : (fun v ↦ ⟪αneq, m1Basis1D v⟫_ℝ) ∉ collisionInvariantSubmodule := by
    intro hmem
    obtain ⟨c, hc⟩ := (mem_collisionInvariantSubmodule_iff).mp hmem
    have hc' : ∀ᵐ v ∂volume.restrict M, v = c := by
      filter_upwards [hc] with v hv
      simpa [αneq, m1Basis1D, PiLp.inner_apply, Fin.sum_univ_two] using hv
    have hne_c : (volume.restrict M) {v : ℝ | v ≠ c} = 0 := ae_iff.mp hc'
    have hc_zero : (volume.restrict M) {c} = 0 := by
      rw [Measure.restrict_apply (measurableSet_singleton c)]
      exact measure_mono_null Set.inter_subset_left Real.volume_singleton
    have huniv_zero : (volume.restrict M) Set.univ = 0 := by
      have hsub : (Set.univ : Set ℝ) ⊆ {c} ∪ {v : ℝ | v ≠ c} := fun v _ ↦ by
        by_cases hvc : v = c <;> simp [hvc]
      rw [← le_zero_iff]
      exact (measure_mono hsub).trans
        ((measure_union_le _ _).trans (by rw [hc_zero, hne_c, add_zero]))
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc] at huniv_zero
    norm_num at huniv_zero
  have hneq_diss := (witness_1D_M1_structurePreservation αneq).2.1
  have hneq_tfae := (witness_1D_M1_structurePreservation αneq).2.2
  have hneq_ne0 :
      ⟪αneq, momentVec volume M m1Basis1D (Q (entropyReconstruction m1Basis1D αneq))⟫_ℝ ≠ 0 :=
    fun h0 ↦ hneq_not_mem ((hneq_tfae.out 1 3).mp h0)
  have hneq_mom :
      momentVec volume M m1Basis1D (Q (entropyReconstruction m1Basis1D αneq)) ≠ 0 :=
    fun h0 ↦ hneq_not_mem ((hneq_tfae.out 2 3).mp h0)
  have hneq_q :
      ¬ ∀ᵐ v ∂volume.restrict M, Q (entropyReconstruction m1Basis1D αneq) v = 0 :=
    fun h0 ↦ hneq_not_mem ((hneq_tfae.out 4 3).mp h0)
  exact ⟨heq, hneq_not_mem, lt_of_le_of_ne hneq_diss hneq_ne0, hneq_mom, hneq_q⟩

end StructurePreservationWitness

end Papers.arxiv_2201_10364

end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronaldas Paulius Lencevičius, "An Empirical
   Analysis of the Laplace and Neural Tangent Kernels", arXiv:2208.03761 (v1),
   https://arxiv.org/abs/2208.03761. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.GoodnessOfFit.VarianceAccountedFor
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Probability.Moments.Covariance
public import Papers.arxiv_2208_03761.Kernels

/-!
# Synthetic and Real-World Gaussian Process Experiments, Data Transformations, and Benchmarks

This module formalizes the experimental data transformations, Gaussian process covariance scaling
and additive white-noise identities, posterior mean matching $L_2$ objective, 2D parametric curve,
2D synthetic benchmark functions (Ackley, Franke, Welch nonpolynomial), high-dimensional Friedman
benchmark functions, coefficient of determination $R^2$, and forest-fire logarithmic response
transform from Chapters 5 and 6 of Ronaldas Paulius Lencevičius, *An Empirical Analysis of the
Laplace and Neural Tangent Kernels* (arXiv:2208.03761v1), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2208.03761».sphereNormalize`, `Papers.«arxiv-2208.03761».variableRescale`,
  `Papers.«arxiv-2208.03761».vectorRescale`,
  `Papers.«arxiv-2208.03761».sphereNormalize_vectorRescale_mem_unitSphere`,
  `Papers.«arxiv-2208.03761».exists_rescaled_unitSphere_notMem_unitSphere`:
  Euclidean unit-sphere normalization $\mathbf{x} \mapsto \mathbf{x} / \|\mathbf{x}\|$, variable
  rescaling $(\mathbf{x} - m) / s^2$, positive scale invariance, and the non-commutativity of
  rescaling and sphere normalization explaining why rescaling must precede normalization to
  guarantee outputs in $\mathbb{S}^{d-1}$.
* `Papers.«arxiv-2208.03761».posteriorMeanMatchL2`,
  `Papers.«arxiv-2208.03761».covariance_sqrt_mul_eq_sq_mul`,
  `Papers.«arxiv-2208.03761».covariance_sqrt_mul_eq`,
  `Papers.«arxiv-2208.03761».whiteNoiseKernel`,
  `Papers.«arxiv-2208.03761».posSemidef_whiteNoiseKernel`,
  `Papers.«arxiv-2208.03761».covariance_add_whiteNoise_eq`:
  posterior mean matching $L_2$ objective, scaled Gaussian process covariance identity
  $\mathrm{Cov}(\sqrt{c}\,f(\mathbf{s}), \sqrt{c}\,f(\mathbf{t})) = c\,k(\mathbf{s}, \mathbf{t})$,
  positive semidefiniteness of the white-noise kernel $\sigma^2 \delta_{\mathbf{s}=\mathbf{t}}$, and
  additive white-noise covariance identity
  $\mathrm{Cov}(f(\mathbf{s}) + \epsilon(\mathbf{s}), f(\mathbf{t}) + \epsilon(\mathbf{t})) =
  k(\mathbf{s}, \mathbf{t}) + \sigma^2 \delta_{\mathbf{s}=\mathbf{t}}$.
* `Papers.«arxiv-2208.03761».parametricCurve`,
  `Papers.«arxiv-2208.03761».norm_parametricCurve`,
  `Papers.«arxiv-2208.03761».sphereNormalize_parametricCurve`:
  2D illustrative parametric curve $((y^2 + 1)\sin t, (y^2 + 1)\cos t)$ and its $y$-independent
  projection $(\sin t, \cos t) \in \mathbb{S}^1$ under sphere normalization.
* `Papers.«arxiv-2208.03761».ackley2D`, `Papers.«arxiv-2208.03761».franke2D`,
  `Papers.«arxiv-2208.03761».welchNonpoly2D`:
  synthetic 2D benchmark functions, including global nonnegativity and unique origin minimum
  `ackley2D 0 0 = 0` of the 2D Ackley surface.
* `Papers.«arxiv-2208.03761».friedman1`, `Papers.«arxiv-2208.03761».friedman2`,
  `Papers.«arxiv-2208.03761».friedman3`, `Papers.«arxiv-2208.03761».coeffOfDetermination`:
  high-dimensional Friedman benchmark surfaces, independence of `friedman1` from its last five
  coordinates, and the coefficient of determination $R^2$ (bridged to
  `Statistics.varianceAccountedFor`) with its sharp upper bound $R^2 \le 1$, perfect-interpolation
  characterization $R^2 = 1 \leftrightarrow f_* = y_*$, baseline mean performance $R^2 = 0$, and
  attainment of arbitrary negative values.
* `Papers.«arxiv-2208.03761».fireAreaLogTransform`,
  `Papers.«arxiv-2208.03761».fireAreaLogInverse`:
  forest-fire burned-area logarithmic response transformation $y \mapsto \log(y + 1)$ and its exact
  inverse $z \mapsto \exp(z) - 1$ on $(-1, \infty)$.

## Source correspondence

* Chapter 5, Section 5.1 (lines 841–979): `sphereNormalize`, `norm_sphereNormalize`,
  `sphereNormalize_mem_unitSphere`, `variableRescale`, `vectorRescale`,
  `posteriorMeanMatchL2`, `covariance_sqrt_mul_eq_sq_mul`, `covariance_sqrt_mul_eq`,
  `whiteNoiseKernel`, `posSemidef_whiteNoiseKernel`, `covariance_add_whiteNoise_eq`.
* Chapter 5, Section 5.2 (lines 980–999): `parametricCurve`, `norm_parametricCurve`,
  `parametricCurve_ne_zero`, `sphereNormalize_parametricCurve`,
  `sphereNormalize_parametricCurve_mem_unitSphere`.
* Chapter 5, Section 5.3 (lines 1056–1089): `ackley2D`, `ackley2D_zero`, `ackley2D_symm`,
  `ackley2D_neg`, `ackley2D_nonneg`, `franke2D`, `welchNonpoly2D`, `welchNonpoly2D_zero`.
* Chapter 5, Section 5.4 (lines 1154–1201): `friedman1`, `friedman1_indep_last_five`,
  `friedman2`, `friedman2_nonneg`, `friedman3`, `abs_friedman3_le_pi_div_two`,
  `coeffOfDetermination`, `coeffOfDetermination_eq_varianceAccountedFor`,
  `coeffOfDetermination_le_one`, `coeffOfDetermination_eq_one_iff`,
  `coeffOfDetermination_const_sampleMean`, `exists_coeffOfDetermination_eq_neg`,
  `sphereNormalize_vectorRescale_mem_unitSphere`,
  `exists_rescaled_unitSphere_notMem_unitSphere`.
* Chapter 6, Sections 6.1–6.2 (lines 1277–1402): `fireAreaLogTransform`, `fireAreaLogInverse`,
  `fireAreaLogTransform_zero`, `fireAreaLogTransform_nonneg`, `fireAreaLogInverse_comp`,
  `fireAreaLogTransform_comp`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology Real InnerProductSpace Matrix

namespace Papers.arxiv_2208_03761

/-! ### Section 5.1: Data Transformations, Objective Function, and GP Covariance Identities -/

/-- Sphere normalization mapping an input vector `x : E` to `(‖x‖⁻¹) • x` (`x / ‖x‖_{L_2}`). -/
def sphereNormalize {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : E) : E :=
  (‖x‖⁻¹) • x

/-- Unfolds `sphereNormalize`. -/
theorem sphereNormalize_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : E) :
    sphereNormalize x = (‖x‖⁻¹) • x := by rfl

@[simp, grind =]
theorem sphereNormalize_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    sphereNormalize (0 : E) = 0 := by
  simp [sphereNormalize_def]

/-- For every nonzero vector `x ≠ 0`, `sphereNormalize x` has unit norm
`‖sphereNormalize x‖ = 1`. -/
theorem norm_sphereNormalize {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} (hx : x ≠ 0) :
    ‖sphereNormalize x‖ = 1 := by
  have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [sphereNormalize_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hnorm,
    inv_mul_cancel₀ hnorm.ne']

/-- For every nonzero vector `x ∈ ℝ^d`, `sphereNormalize x` lies in `unitSphere d`. -/
theorem sphereNormalize_mem_unitSphere {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    sphereNormalize x ∈ unitSphere d :=
  mem_unitSphere_iff.mpr (norm_sphereNormalize hx)

/-- Positive scale invariance of `sphereNormalize`: for `0 < c`,
`sphereNormalize (c • x) = sphereNormalize x`. -/
theorem sphereNormalize_smul_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : ℝ} (hc : 0 < c) (x : E) :
    sphereNormalize (c • x) = sphereNormalize x := by
  rw [sphereNormalize_def, sphereNormalize_def, norm_smul, Real.norm_eq_abs, abs_of_pos hc,
    mul_inv, mul_comm c⁻¹, ← smul_smul, smul_smul c⁻¹, inv_mul_cancel₀ hc.ne', one_smul]

/-- Scalar variable rescaling `(x - m) / s^2` subtracting sample mean `m` and dividing by sample
variance `s^2`. -/
def variableRescale (m s x : ℝ) : ℝ :=
  (x - m) / s ^ 2

/-- Unfolds `variableRescale`. -/
theorem variableRescale_def (m s x : ℝ) :
    variableRescale m s x = (x - m) / s ^ 2 := by rfl

/-- Coordinatewise feature rescaling `(x_j - m_j) / s_j^2` across feature indices `j : d`. -/
def vectorRescale {d : Type*} (m s x : d → ℝ) : d → ℝ :=
  fun j ↦ (x j - m j) / (s j) ^ 2

/-- Unfolds `vectorRescale`. -/
theorem vectorRescale_def {d : Type*} (m s x : d → ℝ) :
    vectorRescale m s x = fun j ↦ (x j - m j) / (s j) ^ 2 := by rfl

@[simp, grind =]
theorem vectorRescale_apply {d : Type*} (m s x : d → ℝ) (j : d) :
    vectorRescale m s x j = (x j - m j) / (s j) ^ 2 := by rfl

/-- Rescaling first and then applying `sphereNormalize` guarantees that any non-degenerate rescaled
input (`vectorRescale m s x ≠ 0`) lies in `unitSphere d`. -/
theorem sphereNormalize_vectorRescale_mem_unitSphere {d : ℕ} {m s x : Fin d → ℝ}
    (h : vectorRescale m s x ≠ 0) :
    sphereNormalize (WithLp.toLp 2 (vectorRescale m s x)) ∈ unitSphere d := by
  refine sphereNormalize_mem_unitSphere ?_
  intro h0
  exact h (congrArg WithLp.ofLp h0)

/-- Applying `vectorRescale` after normalizing to `unitSphere 2` does not preserve membership in
`unitSphere 2`: there exist `x ∈ unitSphere 2`, means `m`, and nonzero scales `s` such that the
rescaled vector does not lie in `unitSphere 2`. -/
theorem exists_rescaled_unitSphere_notMem_unitSphere :
    ∃ (x : EuclideanSpace ℝ (Fin 2)) (m s : Fin 2 → ℝ),
      x ∈ unitSphere 2 ∧ (∀ j, s j ≠ 0) ∧
      WithLp.toLp 2 (vectorRescale m s x.ofLp) ∉ unitSphere 2 := by
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let m : Fin 2 → ℝ := ![1, 0]
  let s : Fin 2 → ℝ := ![1, 1]
  have hx : x ∈ unitSphere 2 := by
    rw [mem_unitSphere_iff, EuclideanSpace.norm_eq]
    simp [x, Fin.sum_univ_two]
  have hs : ∀ j : Fin 2, s j ≠ 0 := by
    intro j
    fin_cases j <;> simp [s]
  refine ⟨x, m, s, hx, hs, ?_⟩
  rw [mem_unitSphere_iff, EuclideanSpace.norm_eq]
  simp [vectorRescale_apply, x, m, s]

/-- Posterior mean matching $L_2$ objective
`‖f̄_{NTK_*} - f̄_{Mat_*}‖_{L_2} = √(∑_{i ∈ m} (f_{NTK}(i) - f_{Mat}(i))^2)`. -/
def posteriorMeanMatchL2 {m : Type*} [Fintype m] (fNTK fMat : m → ℝ) : ℝ :=
  Real.sqrt (∑ i : m, (fNTK i - fMat i) ^ 2)

/-- Unfolds `posteriorMeanMatchL2`. -/
theorem posteriorMeanMatchL2_def {m : Type*} [Fintype m] (fNTK fMat : m → ℝ) :
    posteriorMeanMatchL2 fNTK fMat = Real.sqrt (∑ i : m, (fNTK i - fMat i) ^ 2) := by rfl

/-- `posteriorMeanMatchL2` is the square root of `Statistics.residualSumSquares`. -/
theorem posteriorMeanMatchL2_eq_sqrt_residualSumSquares {m : Type*} [Fintype m]
    (fNTK fMat : m → ℝ) :
    posteriorMeanMatchL2 fNTK fMat =
      Real.sqrt (Statistics.residualSumSquares fNTK fMat) := by rfl

/-- `posteriorMeanMatchL2` coincides with the Euclidean norm on `EuclideanSpace ℝ m`. -/
theorem posteriorMeanMatchL2_eq_euclidean_norm {m : Type*} [Fintype m] (fNTK fMat : m → ℝ) :
    posteriorMeanMatchL2 fNTK fMat =
      ‖WithLp.toLp 2 fNTK - WithLp.toLp 2 fMat‖ := by
  rw [EuclideanSpace.norm_eq, posteriorMeanMatchL2_def]
  simp [Real.norm_eq_abs, sq_abs]

/-- Nonnegativity of `posteriorMeanMatchL2`. -/
theorem posteriorMeanMatchL2_nonneg {m : Type*} [Fintype m] (fNTK fMat : m → ℝ) :
    0 ≤ posteriorMeanMatchL2 fNTK fMat :=
  Real.sqrt_nonneg _

@[simp, grind =]
theorem posteriorMeanMatchL2_self {m : Type*} [Fintype m] (f : m → ℝ) :
    posteriorMeanMatchL2 f f = 0 := by
  simp [posteriorMeanMatchL2_def]

/-- Symmetry of `posteriorMeanMatchL2`. -/
theorem posteriorMeanMatchL2_symm {m : Type*} [Fintype m] (fNTK fMat : m → ℝ) :
    posteriorMeanMatchL2 fNTK fMat = posteriorMeanMatchL2 fMat fNTK := by
  rw [posteriorMeanMatchL2_eq_sqrt_residualSumSquares,
    posteriorMeanMatchL2_eq_sqrt_residualSumSquares, Statistics.residualSumSquares_symm]

/-- `posteriorMeanMatchL2 fNTK fMat = 0` holds if and only if `fNTK = fMat`. -/
theorem posteriorMeanMatchL2_eq_zero_iff {m : Type*} [Fintype m] (fNTK fMat : m → ℝ) :
    posteriorMeanMatchL2 fNTK fMat = 0 ↔ fNTK = fMat := by
  rw [posteriorMeanMatchL2_eq_sqrt_residualSumSquares,
    Real.sqrt_eq_zero (Statistics.residualSumSquares_nonneg fNTK fMat),
    Statistics.residualSumSquares_eq_zero_iff]

/-- Triangle inequality for `posteriorMeanMatchL2`. -/
theorem posteriorMeanMatchL2_triangle {m : Type*} [Fintype m] (f₁ f₂ f₃ : m → ℝ) :
    posteriorMeanMatchL2 f₁ f₃ ≤ posteriorMeanMatchL2 f₁ f₂ + posteriorMeanMatchL2 f₂ f₃ := by
  simp only [posteriorMeanMatchL2_eq_euclidean_norm]
  exact norm_sub_le_norm_sub_add_norm_sub (WithLp.toLp 2 f₁) (WithLp.toLp 2 f₂) (WithLp.toLp 2 f₃)

/-- **Scaled GP covariance factor identity**:
`Cov(√c * f(s), √c * f(t)) = (√c)^2 * Cov(f(s), f(t))`. -/
theorem covariance_sqrt_mul_eq_sq_mul {Ω X : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (f : X → Ω → ℝ) (c : ℝ) (s t : X) :
    covariance (fun ω ↦ Real.sqrt c * f s ω) (fun ω ↦ Real.sqrt c * f t ω) P =
      (Real.sqrt c) ^ 2 * covariance (f s) (f t) P := by
  rw [covariance_const_mul_left, covariance_const_mul_right, sq, mul_assoc]

/-- **Scaled GP kernel identity**: if `Cov(f(s), f(t)) = k(s, t)` and `0 ≤ c`, then
`Cov(√c * f(s), √c * f(t)) = c * k(s, t)`. -/
theorem covariance_sqrt_mul_eq {Ω X : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (f : X → Ω → ℝ) (k : X → X → ℝ)
    (hk : ∀ s t, covariance (f s) (f t) P = k s t)
    {c : ℝ} (hc : 0 ≤ c) (s t : X) :
    covariance (fun ω ↦ Real.sqrt c * f s ω) (fun ω ↦ Real.sqrt c * f t ω) P =
      c * k s t := by
  rw [covariance_sqrt_mul_eq_sq_mul, Real.sq_sqrt hc, hk]

/-- The white-noise kernel `σ^2 * δ_{s = t}` with variance `σ^2` on the diagonal and `0` off the
diagonal. -/
def whiteNoiseKernel {X : Type*} [DecidableEq X] (σSq : ℝ) (s t : X) : ℝ :=
  if s = t then σSq else 0

/-- Unfolds `whiteNoiseKernel`. -/
theorem whiteNoiseKernel_def {X : Type*} [DecidableEq X] (σSq : ℝ) (s t : X) :
    whiteNoiseKernel σSq s t = if s = t then σSq else 0 := by rfl

@[simp, grind =]
theorem whiteNoiseKernel_self {X : Type*} [DecidableEq X] (σSq : ℝ) (s : X) :
    whiteNoiseKernel σSq s s = σSq :=
  ite_eq_left rfl

theorem whiteNoiseKernel_of_ne {X : Type*} [DecidableEq X] (σSq : ℝ) {s t : X} (h : s ≠ t) :
    whiteNoiseKernel σSq s t = 0 :=
  ite_eq_right h

/-- Symmetry of `whiteNoiseKernel`. -/
theorem whiteNoiseKernel_symm {X : Type*} [DecidableEq X] (σSq : ℝ) (s t : X) :
    whiteNoiseKernel σSq s t = whiteNoiseKernel σSq t s := by
  simp only [whiteNoiseKernel_def, eq_comm]

/-- `Matrix.of (whiteNoiseKernel σSq)` is the scalar diagonal matrix
`Matrix.diagonal (fun _ ↦ σSq)`. -/
theorem whiteNoiseKernel_eq_diagonal {X : Type*} [DecidableEq X] (σSq : ℝ) :
    Matrix.of (whiteNoiseKernel (X := X) σSq) = Matrix.diagonal (fun _ : X ↦ σSq) := by
  ext s t
  simp [whiteNoiseKernel_def, Matrix.diagonal_apply]

/-- For `0 ≤ σ^2`, the white-noise kernel matrix is positive semidefinite. -/
theorem posSemidef_whiteNoiseKernel {X : Type*} [DecidableEq X] {σSq : ℝ} (hσ : 0 ≤ σSq) :
    Matrix.PosSemidef (Matrix.of (whiteNoiseKernel (X := X) σSq)) := by
  refine ⟨?_, fun v ↦ ?_⟩
  · ext s t
    simp [whiteNoiseKernel_def, eq_comm]
  · refine Finsupp.sum_nonneg fun i _ ↦ Finsupp.sum_nonneg fun j _ ↦ ?_
    simp only [star_trivial, Matrix.of_apply, whiteNoiseKernel_def]
    split_ifs with hij
    · subst hij
      have hsq : 0 ≤ v i * v i := mul_self_nonneg (v i)
      nlinarith
    · simp

/-- **Additive white-noise GP covariance identity**: if `f` has covariance kernel `k`, `ε` has
white-noise covariance `whiteNoiseKernel σSq`, and `f(s)` and `ε(t)` are uncorrelated for all
`s, t`, then `Cov(f(s) + ε(s), f(t) + ε(t)) = k(s, t) + σ^2 * δ_{s = t}`. -/
theorem covariance_add_whiteNoise_eq {Ω X : Type*} [MeasurableSpace Ω] [DecidableEq X]
    (P : Measure Ω) [IsFiniteMeasure P]
    (f ε : X → Ω → ℝ) (k : X → X → ℝ) (σSq : ℝ)
    (hf : ∀ s, MemLp (f s) 2 P) (hε : ∀ s, MemLp (ε s) 2 P)
    (hk : ∀ s t, covariance (f s) (f t) P = k s t)
    (hwn : ∀ s t, covariance (ε s) (ε t) P = whiteNoiseKernel σSq s t)
    (huncorr : ∀ s t, covariance (f s) (ε t) P = 0)
    (s t : X) :
    covariance (f s + ε s) (f t + ε t) P = k s t + whiteNoiseKernel σSq s t := by
  rw [covariance_add_left (hf s) (hε s) ((hf t).add (hε t)),
    covariance_add_right (hf s) (hf t) (hε t),
    covariance_add_right (hε s) (hf t) (hε t),
    covariance_comm (ε s) (f t),
    hk s t, hwn s t, huncorr s t, huncorr t s, add_zero, zero_add]

/-! ### Section 5.2: Illustrative 2D Parametric Curve -/

/-- The 2D illustrative parametric curve
`x(y, t) = ((y^2 + 1) * sin t, (y^2 + 1) * cos t)` in `EuclideanSpace ℝ (Fin 2)`. -/
def parametricCurve (y t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(y ^ 2 + 1) * Real.sin t, (y ^ 2 + 1) * Real.cos t]

/-- Unfolds `parametricCurve`. -/
theorem parametricCurve_def (y t : ℝ) :
    parametricCurve y t =
      WithLp.toLp 2 ![(y ^ 2 + 1) * Real.sin t, (y ^ 2 + 1) * Real.cos t] := by rfl

/-- Factorization `parametricCurve y t = (y^2 + 1) • ![sin t, cos t]`. -/
theorem parametricCurve_eq_smul (y t : ℝ) :
    parametricCurve y t = (y ^ 2 + 1) • WithLp.toLp 2 ![Real.sin t, Real.cos t] := by
  ext i
  fin_cases i <;> simp [parametricCurve_def]

/-- Norm of the unit circle point `![sin t, cos t]` in `EuclideanSpace ℝ (Fin 2)`. -/
private lemma norm_sin_cos (t : ℝ) :
    ‖(WithLp.toLp 2 ![Real.sin t, Real.cos t] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_two, Real.sin_sq_add_cos_sq]

/-- Exact Euclidean norm `‖parametricCurve y t‖ = y^2 + 1`. -/
@[simp, grind =]
theorem norm_parametricCurve (y t : ℝ) :
    ‖parametricCurve y t‖ = y ^ 2 + 1 := by
  have hy : 0 < y ^ 2 + 1 := by positivity
  rw [parametricCurve_eq_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hy, norm_sin_cos, mul_one]

/-- `parametricCurve y t` is strictly nonzero for all `y, t : ℝ`. -/
theorem parametricCurve_ne_zero (y t : ℝ) : parametricCurve y t ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_parametricCurve]
  positivity

/-- Sphere normalization of `parametricCurve y t` projects onto `![sin t, cos t]`, eliminating the
radial dependence on `y`. -/
@[simp, grind =]
theorem sphereNormalize_parametricCurve (y t : ℝ) :
    sphereNormalize (parametricCurve y t) =
      WithLp.toLp 2 ![Real.sin t, Real.cos t] := by
  have hy : 0 < y ^ 2 + 1 := by positivity
  rw [parametricCurve_eq_smul, sphereNormalize_smul_pos hy, sphereNormalize_def,
    norm_sin_cos, inv_one, one_smul]

/-- The sphere-normalized parametric curve lies on the unit circle `unitSphere 2`. -/
theorem sphereNormalize_parametricCurve_mem_unitSphere (y t : ℝ) :
    sphereNormalize (parametricCurve y t) ∈ unitSphere 2 :=
  sphereNormalize_mem_unitSphere (parametricCurve_ne_zero y t)

/-! ### Section 5.3: Synthetic 2D Benchmark Functions -/

/-- The 2D Ackley benchmark function:
`f(x_1, x_2) = -20 * exp(-(1/5) * √((1/2) * (x_1^2 + x_2^2))) -
  exp((1/2) * (cos(2π x_1) + cos(2π x_2))) + e + 20`. -/
def ackley2D (x₁ x₂ : ℝ) : ℝ :=
  -20 * Real.exp (-(1 / 5 : ℝ) * Real.sqrt ((1 / 2 : ℝ) * (x₁ ^ 2 + x₂ ^ 2))) -
    Real.exp ((1 / 2 : ℝ) * (Real.cos (2 * Real.pi * x₁) + Real.cos (2 * Real.pi * x₂))) +
    Real.exp 1 + 20

/-- Unfolds `ackley2D`. -/
theorem ackley2D_def (x₁ x₂ : ℝ) :
    ackley2D x₁ x₂ =
      -20 * Real.exp (-(1 / 5 : ℝ) * Real.sqrt ((1 / 2 : ℝ) * (x₁ ^ 2 + x₂ ^ 2))) -
        Real.exp ((1 / 2 : ℝ) * (Real.cos (2 * Real.pi * x₁) + Real.cos (2 * Real.pi * x₂))) +
        Real.exp 1 + 20 := by rfl

/-- `ackley2D` vanishes at the origin `(0, 0)`. -/
@[simp, grind =]
theorem ackley2D_zero : ackley2D 0 0 = 0 := by
  rw [ackley2D_def]
  norm_num

/-- Coordinate-swap symmetry `ackley2D x₁ x₂ = ackley2D x₂ x₁`. -/
theorem ackley2D_symm (x₁ x₂ : ℝ) : ackley2D x₁ x₂ = ackley2D x₂ x₁ := by
  simp only [ackley2D_def, add_comm (x₁ ^ 2), add_comm (Real.cos (2 * Real.pi * x₁))]

/-- Origin-reflection symmetry `ackley2D (-x₁) (-x₂) = ackley2D x₁ x₂`. -/
@[simp, grind =]
theorem ackley2D_neg (x₁ x₂ : ℝ) : ackley2D (-x₁) (-x₂) = ackley2D x₁ x₂ := by
  simp only [ackley2D_def, even_two.neg_pow, mul_neg, Real.cos_neg]

/-- Global nonnegativity `0 ≤ ackley2D x₁ x₂` (confirming `(0, 0)` is a global minimum). -/
theorem ackley2D_nonneg (x₁ x₂ : ℝ) : 0 ≤ ackley2D x₁ x₂ := by
  rw [ackley2D_def]
  have hexp1 : Real.exp (-(1 / 5 : ℝ) * Real.sqrt ((1 / 2 : ℝ) * (x₁ ^ 2 + x₂ ^ 2))) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have hsqrt : 0 ≤ Real.sqrt ((1 / 2 : ℝ) * (x₁ ^ 2 + x₂ ^ 2)) := Real.sqrt_nonneg _
    linarith
  have hexp2 :
      Real.exp ((1 / 2 : ℝ) * (Real.cos (2 * Real.pi * x₁) + Real.cos (2 * Real.pi * x₂))) ≤
        Real.exp 1 := by
    rw [Real.exp_le_exp]
    linarith [Real.cos_le_one (2 * Real.pi * x₁), Real.cos_le_one (2 * Real.pi * x₂)]
  linarith

/-- The 2D Franke benchmark function:
`0.75 * exp(-(9x_1 - 2)^2 / 4 - (9x_2 - 2)^2 / 4) +
 0.75 * exp(-(9x_1 + 1)^2 / 49 - (9x_2 + 1) / 10) +
 0.5  * exp(-(9x_1 - 7)^2 / 4 - (9x_2 - 3)^2 / 4) -
 0.2  * exp(-(9x_1 - 4)^2 - (9x_2 - 7)^2)`. -/
def franke2D (x₁ x₂ : ℝ) : ℝ :=
  (3 / 4 : ℝ) * Real.exp (-(9 * x₁ - 2) ^ 2 / 4 - (9 * x₂ - 2) ^ 2 / 4) +
    (3 / 4 : ℝ) * Real.exp (-(9 * x₁ + 1) ^ 2 / 49 - (9 * x₂ + 1) / 10) +
    (1 / 2 : ℝ) * Real.exp (-(9 * x₁ - 7) ^ 2 / 4 - (9 * x₂ - 3) ^ 2 / 4) -
    (1 / 5 : ℝ) * Real.exp (-(9 * x₁ - 4) ^ 2 - (9 * x₂ - 7) ^ 2)

/-- Unfolds `franke2D`. -/
theorem franke2D_def (x₁ x₂ : ℝ) :
    franke2D x₁ x₂ =
      (3 / 4 : ℝ) * Real.exp (-(9 * x₁ - 2) ^ 2 / 4 - (9 * x₂ - 2) ^ 2 / 4) +
        (3 / 4 : ℝ) * Real.exp (-(9 * x₁ + 1) ^ 2 / 49 - (9 * x₂ + 1) / 10) +
        (1 / 2 : ℝ) * Real.exp (-(9 * x₁ - 7) ^ 2 / 4 - (9 * x₂ - 3) ^ 2 / 4) -
        (1 / 5 : ℝ) * Real.exp (-(9 * x₁ - 4) ^ 2 - (9 * x₂ - 7) ^ 2) := by rfl

/-- The 2D Welch nonpolynomial benchmark function:
`f(x_1, x_2) = (1 / 6) * ((30 + 5 * x_1 * sin(5 * x_1)) * (4 + exp(-5 * x_2)) - 100)`. -/
def welchNonpoly2D (x₁ x₂ : ℝ) : ℝ :=
  (1 / 6 : ℝ) * ((30 + 5 * x₁ * Real.sin (5 * x₁)) * (4 + Real.exp (-5 * x₂)) - 100)

/-- Unfolds `welchNonpoly2D`. -/
theorem welchNonpoly2D_def (x₁ x₂ : ℝ) :
    welchNonpoly2D x₁ x₂ =
      (1 / 6 : ℝ) * ((30 + 5 * x₁ * Real.sin (5 * x₁)) * (4 + Real.exp (-5 * x₂)) - 100) := by
  rfl

/-- Evaluation of `welchNonpoly2D` at the origin `(0, 0)`. -/
@[simp, grind =]
theorem welchNonpoly2D_zero : welchNonpoly2D 0 0 = 25 / 3 := by
  rw [welchNonpoly2D_def]
  simp
  norm_num

/-! ### Section 5.4: High-Dimensional Friedman Functions and Coefficient of Determination $R^2$ -/

/-- The 10-dimensional Friedman 1 benchmark function:
`f(x) = 10 * sin(π * x_1 * x_2) + 20 * (x_3 - 1/2)^2 + 10 * x_4 + 5 * x_5`. -/
def friedman1 (x : Fin 10 → ℝ) : ℝ :=
  10 * Real.sin (Real.pi * x 0 * x 1) + 20 * (x 2 - 1 / 2) ^ 2 + 10 * x 3 + 5 * x 4

/-- Unfolds `friedman1`. -/
theorem friedman1_def (x : Fin 10 → ℝ) :
    friedman1 x =
      10 * Real.sin (Real.pi * x 0 * x 1) + 20 * (x 2 - 1 / 2) ^ 2 + 10 * x 3 + 5 * x 4 := by
  rfl

/-- `friedman1` depends only on the first five coordinates (`0, 1, 2, 3, 4`) and is completely
independent of the last five input variables (`5, 6, 7, 8, 9`). -/
theorem friedman1_indep_last_five {x z : Fin 10 → ℝ}
    (h : ∀ i : Fin 5, x (Fin.castAdd 5 i) = z (Fin.castAdd 5 i)) :
    friedman1 x = friedman1 z := by
  have h0 : x 0 = z 0 := h 0
  have h1 : x 1 = z 1 := h 1
  have h2 : x 2 = z 2 := h 2
  have h3 : x 3 = z 3 := h 3
  have h4 : x 4 = z 4 := h 4
  simp only [friedman1_def, h0, h1, h2, h3, h4]

/-- The 4-dimensional Friedman 2 benchmark function:
`f(x) = (x_1^2 + (x_2 * x_3 - (x_2 * x_4)^(-2))^2)^(1/2)`. -/
def friedman2 (x : Fin 4 → ℝ) : ℝ :=
  Real.sqrt ((x 0) ^ 2 + (x 1 * x 2 - (x 1 * x 3) ^ (-2 : ℤ)) ^ 2)

/-- Unfolds `friedman2`. -/
theorem friedman2_def (x : Fin 4 → ℝ) :
    friedman2 x = Real.sqrt ((x 0) ^ 2 + (x 1 * x 2 - (x 1 * x 3) ^ (-2 : ℤ)) ^ 2) := by rfl

/-- Nonnegativity of `friedman2`. -/
theorem friedman2_nonneg (x : Fin 4 → ℝ) : 0 ≤ friedman2 x :=
  Real.sqrt_nonneg _

/-- The 4-dimensional Friedman 3 benchmark function:
`f(x) = arctan((x_2 * x_3 - (x_2 * x_4)⁻¹) / x_1)`. -/
def friedman3 (x : Fin 4 → ℝ) : ℝ :=
  Real.arctan ((x 1 * x 2 - (x 1 * x 3)⁻¹) / x 0)

/-- Unfolds `friedman3`. -/
theorem friedman3_def (x : Fin 4 → ℝ) :
    friedman3 x = Real.arctan ((x 1 * x 2 - (x 1 * x 3)⁻¹) / x 0) := by rfl

/-- Strict range bound `|friedman3 x| < π / 2`. -/
theorem abs_friedman3_lt_pi_div_two (x : Fin 4 → ℝ) :
    |friedman3 x| < Real.pi / 2 := by
  rw [friedman3_def, abs_lt]
  exact ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩

/-- Range bound `|friedman3 x| ≤ π / 2`. -/
theorem abs_friedman3_le_pi_div_two (x : Fin 4 → ℝ) :
    |friedman3 x| ≤ Real.pi / 2 :=
  (abs_friedman3_lt_pi_div_two x).le

/-- The coefficient of determination
`R^2 = 1 - (∑_i (y_{*_i} - f_{*_i})^2) / (∑_i (y_{*_i} - ȳ_*)^2)`
for ground-truth test targets `yStar` and predicted test values `fStar`. -/
def coeffOfDetermination {m : Type*} [Fintype m] (yStar fStar : m → ℝ) : ℝ :=
  1 - (∑ i : m, (yStar i - fStar i) ^ 2) / (∑ i : m, (yStar i - Statistics.sampleMean yStar) ^ 2)

/-- Unfolds `coeffOfDetermination`. -/
theorem coeffOfDetermination_def {m : Type*} [Fintype m] (yStar fStar : m → ℝ) :
    coeffOfDetermination yStar fStar =
      1 - (∑ i : m, (yStar i - fStar i) ^ 2) /
        (∑ i : m, (yStar i - Statistics.sampleMean yStar) ^ 2) := by rfl

/-- `coeffOfDetermination yStar fStar` coincides with
`Statistics.varianceAccountedFor fStar yStar`. -/
theorem coeffOfDetermination_eq_varianceAccountedFor {m : Type*} [Fintype m]
    (yStar fStar : m → ℝ) :
    coeffOfDetermination yStar fStar = Statistics.varianceAccountedFor fStar yStar := by
  rw [coeffOfDetermination_def, Statistics.varianceAccountedFor_def,
    Statistics.residualSumSquares_symm, Statistics.residualSumSquares_def,
    Statistics.totalSumSquares_def]

/-- Upper bound `R^2 ≤ 1`: `coeffOfDetermination` never exceeds `1`. -/
theorem coeffOfDetermination_le_one {m : Type*} [Fintype m] (yStar fStar : m → ℝ) :
    coeffOfDetermination yStar fStar ≤ 1 := by
  rw [coeffOfDetermination_eq_varianceAccountedFor]
  exact Statistics.varianceAccountedFor_le_one fStar yStar

/-- For any nonconstant ground-truth sample (`Statistics.totalSumSquares yStar ≠ 0`),
`coeffOfDetermination yStar fStar = 1` holds if and only if `fStar = yStar` (perfect
interpolation). -/
theorem coeffOfDetermination_eq_one_iff {m : Type*} [Fintype m] {yStar fStar : m → ℝ}
    (htss : Statistics.totalSumSquares yStar ≠ 0) :
    coeffOfDetermination yStar fStar = 1 ↔ fStar = yStar := by
  have hpos : 0 < Statistics.totalSumSquares yStar :=
    lt_of_le_of_ne (Statistics.totalSumSquares_nonneg yStar) (Ne.symm htss)
  rw [coeffOfDetermination_eq_varianceAccountedFor]
  exact Statistics.varianceAccountedFor_eq_one_iff hpos

/-- For any nonconstant ground-truth sample (`Statistics.totalSumSquares yStar ≠ 0`), predicting
the constant ground-truth sample mean `ȳ_*` yields `R^2 = 0`. -/
theorem coeffOfDetermination_const_sampleMean {m : Type*} [Fintype m] {yStar : m → ℝ}
    (htss : Statistics.totalSumSquares yStar ≠ 0) :
    coeffOfDetermination yStar (fun _ ↦ Statistics.sampleMean yStar) = 0 := by
  have hpos : 0 < Statistics.totalSumSquares yStar :=
    lt_of_le_of_ne (Statistics.totalSumSquares_nonneg yStar) (Ne.symm htss)
  rw [coeffOfDetermination_eq_varianceAccountedFor]
  exact Statistics.varianceAccountedFor_const_sampleMean hpos

/-- `coeffOfDetermination` can attain arbitrary negative values: for every `0 < M`, there exist
ground-truth targets `yStar : Fin 2 → ℝ` with positive total sum of squares and predictions `fStar`
such that `coeffOfDetermination yStar fStar = -M`. -/
theorem exists_coeffOfDetermination_eq_neg (M : ℝ) (hM : 0 < M) :
    ∃ yStar fStar : Fin 2 → ℝ,
      0 < Statistics.totalSumSquares yStar ∧ coeffOfDetermination yStar fStar = -M := by
  let yStar : Fin 2 → ℝ := ![-1, 1]
  let fStar : Fin 2 → ℝ := fun _ ↦ Real.sqrt M
  have hmean : Statistics.sampleMean yStar = 0 := by
    simp [Statistics.sampleMean_def, yStar, Fin.sum_univ_two]
  have htss : Statistics.totalSumSquares yStar = 2 := by
    simp [Statistics.totalSumSquares_def, hmean, yStar, Fin.sum_univ_two]
    norm_num
  have hrss : ∑ i : Fin 2, (yStar i - fStar i) ^ 2 = 2 * (M + 1) := by
    simp only [yStar, fStar, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hsq : Real.sqrt M ^ 2 = M := Real.sq_sqrt hM.le
    linear_combination 2 * hsq
  refine ⟨yStar, fStar, by rw [htss]; exact two_pos, ?_⟩
  rw [coeffOfDetermination_def, hrss, ← Statistics.totalSumSquares_def, htss]
  ring

/-! ### Chapter 6: Real-World Forest Fire Burned-Area Logarithmic Transformation -/

/-- Logarithmic response transformation `y_area := log(y + 1)` used for the right-skewed forest
fire burned-area target variable. -/
def fireAreaLogTransform (y : ℝ) : ℝ :=
  Real.log (y + 1)

/-- Unfolds `fireAreaLogTransform`. -/
theorem fireAreaLogTransform_def (y : ℝ) :
    fireAreaLogTransform y = Real.log (y + 1) := by rfl

/-- Inverse response transformation `z ↦ exp(z) - 1` used to invert `fireAreaLogTransform` before
computing evaluation metrics on the forest fire dataset. -/
def fireAreaLogInverse (z : ℝ) : ℝ :=
  Real.exp z - 1

/-- Unfolds `fireAreaLogInverse`. -/
theorem fireAreaLogInverse_def (z : ℝ) :
    fireAreaLogInverse z = Real.exp z - 1 := by rfl

@[simp, grind =]
theorem fireAreaLogTransform_zero : fireAreaLogTransform 0 = 0 := by
  simp [fireAreaLogTransform_def]

@[simp, grind =]
theorem fireAreaLogInverse_zero : fireAreaLogInverse 0 = 0 := by
  simp [fireAreaLogInverse_def]

/-- For nonnegative burned area `0 ≤ y`, `0 ≤ fireAreaLogTransform y`. -/
theorem fireAreaLogTransform_nonneg {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ fireAreaLogTransform y := by
  rw [fireAreaLogTransform_def]
  exact Real.log_nonneg (by linarith)

/-- Left inverse identity `fireAreaLogInverse (fireAreaLogTransform y) = y` for `-1 < y`. -/
@[simp, grind =]
theorem fireAreaLogInverse_comp {y : ℝ} (hy : -1 < y) :
    fireAreaLogInverse (fireAreaLogTransform y) = y := by
  rw [fireAreaLogInverse_def, fireAreaLogTransform_def, Real.exp_log (by linarith),
    add_sub_cancel_right]

/-- Right inverse identity `fireAreaLogTransform (fireAreaLogInverse z) = z` for all `z : ℝ`. -/
@[simp, grind =]
theorem fireAreaLogTransform_comp (z : ℝ) :
    fireAreaLogTransform (fireAreaLogInverse z) = z := by
  rw [fireAreaLogTransform_def, fireAreaLogInverse_def, sub_add_cancel, Real.log_exp]

end Papers.arxiv_2208_03761

end

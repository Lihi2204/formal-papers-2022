module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Firas Laakom, Jenni Raitoharju, Nikolaos
   Passalis, Alexandros Iosifidis, Moncef Gabbouj, "Non-Linear Spectral Dimensionality Reduction
   Under Uncertainty", arXiv:2202.04678 (v1), https://arxiv.org/abs/2202.04678. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PositiveDefinite.HilbertKernelRidge
public import PaperLib.Analysis.PositiveDefinite.KernelMeanEmbedding
public import PaperLib.NumericalAnalysis.Approximation.Kernel
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import TauCeti.Probability.Moments.Covariance

import PaperLib.Analysis.PositiveDefinite.Aronszajn
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Kernel Mean Embeddings, Second-Level Kernels, and Total Variance

Formalizes the Kernel Mean Embedding (KME) primitives, second-level kernels, linear RKHS
specialization, and trace covariance identities for `arXiv:2202.04678v1` (Section III.A) on top
of `Mathlib`'s `RKHS` and `Matrix.gram`, `PaperLib`'s `RKHS.meanEmbedding` and
`RKHS.IsScalarIdKernel`, `TauCeti`'s `Matrix.PosSemidef.kernelMeanEmbedding`, and
`TauCeti.covMatrix`.

## Main declarations

- `rkhsMeanEmbedding`: abbreviation for `RKHS.meanEmbedding H`, the Bochner integral
  `∫ x, RKHS.kerFun H x 1 ∂P` in an RKHS `H`.
- `rkhsMeanEmbedding_kolmogorovSpace_eq`: equality with `Matrix.PosSemidef.kernelMeanEmbedding`.
- `inner_rkhsMeanEmbedding_eq_integral`: reproducing identity `⟪μ(P), f⟫_ℝ = ∫ x, f x ∂P`.
- `secondLevelKernel`, `secondLevelKernelMatrix`: second-level kernel `𝒦(P, Q) = ⟪μ(P), μ(Q)⟫_ℝ`
  and its Gram matrix (`Matrix.gram`), with double-integral and positive-semidefiniteness
  (`posSemidef_secondLevelKernel`, `posSemidef_secondLevelKernelMatrix`) properties.
- `linearRKHS`, `isScalarIdKernel_linearRKHS`: canonical RKHS structure of the linear kernel
  `⟪x, y⟫_ℝ` on a real Hilbert space and its `RKHS.IsScalarIdKernel` characterization.
- `traceVariance`: trace of the covariance matrix `Matrix.trace (TauCeti.covMatrix P)` and
  proof that `0 < traceVariance P` for every non-Dirac Borel probability measure with finite 2nd
  moment.

## Source correspondence

`my_bib.tex` (`arXiv:2202.04678v1`):
- Section III.A (`\eqref{Eq:fmean}`, `\eqref{Eq:product}`, Eq. (7)): `rkhsMeanEmbedding`,
  `inner_rkhsMeanEmbedding_eq_integral`, `secondLevelKernel`, `secondLevelKernel_eq_integral`,
  `posSemidef_secondLevelKernel`, `secondLevelKernelMatrix`, `posSemidef_secondLevelKernelMatrix`.
- Section III.B (`line 743`) & Theorem 3/6 variance term: `linearRKHS`,
  `isScalarIdKernel_linearRKHS`, `linearRKHS_secondLevelKernel_eq`, `traceVariance`,
  `traceVariance_pos_of_ne_dirac`.

## Formalization notes

See `Papers/arxiv_2202_04678/README.md` (`## Formalization Notes`): for the linear kernel,
`secondLevelKernel` equals `⟪∫ x, x ∂P, ∫ z, z ∂Q⟫_ℝ` without a diagonal `+ Tr(Var(P_i))` term.
-/

public section

namespace Papers.arxiv_2202_04678

open MeasureTheory InnerProductSpace Real
open scoped BigOperators InnerProductSpace

section KernelMeanEmbedding

variable {χ : Type*} [MeasurableSpace χ]
variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable [RKHS ℝ H χ ℝ]

/-- The kernel mean embedding
$\mu(\mathbb{P}) = \int_\chi k(\mathbf{x}, \cdot)\,d\mathbb{P}(\mathbf{x})$
of a measure $\mathbb{P}$ into a real reproducing kernel Hilbert space `H`. -/
noncomputable abbrev rkhsMeanEmbedding (P : Measure χ) : H :=
  RKHS.meanEmbedding H P

/-- Unfolding lemma for `rkhsMeanEmbedding`. -/
lemma rkhsMeanEmbedding_def (P : Measure χ) :
    rkhsMeanEmbedding H P = ∫ x, RKHS.kerFun H x 1 ∂P :=
  RKHS.meanEmbedding_def H P

/-- The kernel mean embedding of the zero measure is zero. -/
lemma rkhsMeanEmbedding_zero : rkhsMeanEmbedding H (0 : Measure χ) = 0 :=
  RKHS.meanEmbedding_zero

/-- The kernel mean embedding of a Dirac measure is the kernel section at that point. -/
lemma rkhsMeanEmbedding_dirac [MeasurableSingletonClass χ] (x : χ) :
    rkhsMeanEmbedding H (Measure.dirac x) = RKHS.kerFun H x 1 :=
  RKHS.meanEmbedding_dirac x

/-- Scaling a measure scales its kernel mean embedding by `c.toReal`. -/
lemma rkhsMeanEmbedding_smul_measure (c : ENNReal) (P : Measure χ) :
    rkhsMeanEmbedding H (c • P) = c.toReal • rkhsMeanEmbedding H P :=
  RKHS.meanEmbedding_smul_measure c P

/-- Additivity of `rkhsMeanEmbedding` on integrable measures. -/
lemma rkhsMeanEmbedding_add_measure {P Q : Measure χ}
    (hP : Integrable (fun x ↦ RKHS.kerFun H x 1) P)
    (hQ : Integrable (fun x ↦ RKHS.kerFun H x 1) Q) :
    rkhsMeanEmbedding H (P + Q) = rkhsMeanEmbedding H P + rkhsMeanEmbedding H Q :=
  RKHS.meanEmbedding_add_measure hP hQ

variable {H}

/-- Reproducing property of the kernel mean embedding (Eq. (7)):
$\langle \mu(\mathbb{P}), f \rangle_{\mathcal{H}} =
\int_\chi f(\mathbf{x})\,d\mathbb{P}(\mathbf{x})$. -/
lemma inner_rkhsMeanEmbedding_eq_integral {P : Measure χ}
    (hP : Integrable (fun x ↦ RKHS.kerFun H x 1) P) (f : H) :
    ⟪rkhsMeanEmbedding H P, f⟫_ℝ = ∫ x, f x ∂P := by
  rw [real_inner_comm]
  exact RKHS.inner_meanEmbedding f hP

/-- Right-inner-product reproducing property of the kernel mean embedding. -/
lemma inner_right_rkhsMeanEmbedding_eq_integral {P : Measure χ}
    (hP : Integrable (fun x ↦ RKHS.kerFun H x 1) P) (f : H) :
    ⟪f, rkhsMeanEmbedding H P⟫_ℝ = ∫ x, f x ∂P :=
  RKHS.inner_meanEmbedding f hP

variable (H)

/-- Second-level kernel $\mathcal{K}(\mathbb{P}, \mathbb{Q}) =
\langle \mu(\mathbb{P}), \mu(\mathbb{Q}) \rangle_{\mathcal{H}}$. -/
noncomputable def secondLevelKernel (P Q : Measure χ) : ℝ :=
  ⟪rkhsMeanEmbedding H P, rkhsMeanEmbedding H Q⟫_ℝ

/-- Unfolding lemma for `secondLevelKernel`. -/
lemma secondLevelKernel_def (P Q : Measure χ) :
    secondLevelKernel H P Q = ⟪rkhsMeanEmbedding H P, rkhsMeanEmbedding H Q⟫_ℝ := by
  rfl

/-- Symmetry of the second-level kernel. -/
lemma secondLevelKernel_symm (P Q : Measure χ) :
    secondLevelKernel H P Q = secondLevelKernel H Q P :=
  real_inner_comm _ _

/-- Double-integral formula for the second-level kernel (Eq. (8)):
$\mathcal{K}(\mathbb{P}, \mathbb{Q}) =
\int\!\!\int k(\mathbf{x}, \mathbf{z})\,d\mathbb{P}(\mathbf{x})\,d\mathbb{Q}(\mathbf{z})$. -/
lemma secondLevelKernel_eq_integral {P Q : Measure χ}
    (hP : Integrable (fun x ↦ RKHS.kerFun H x 1) P)
    (hQ : Integrable (fun z ↦ RKHS.kerFun H z 1) Q) :
    secondLevelKernel H P Q = ∫ z, ∫ x, RKHS.kernel H x z 1 ∂P ∂Q :=
  RKHS.inner_meanEmbedding_eq_double_integral hP hQ

/-- Positive semidefiniteness of the second-level kernel `secondLevelKernel H`. -/
lemma posSemidef_secondLevelKernel :
    Matrix.PosSemidef (secondLevelKernel (χ := χ) H) :=
  TauCeti.posSemidef_of_inner_eq (Φ₀ := rkhsMeanEmbedding H) (K := secondLevelKernel H)
    fun P Q ↦ (secondLevelKernel_def H P Q).symm

/-- Gram matrix $\mathbf{K}_{ij} = \mathcal{K}(\mathbb{P}_i, \mathbb{P}_j)$ of the second-level
kernel on a finite family of probability distributions, defined as the Gram matrix of the kernel
mean embeddings `rkhsMeanEmbedding H (P i : Measure χ)`. -/
noncomputable def secondLevelKernelMatrix {N : ℕ} (P : Fin N → ProbabilityMeasure χ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.gram ℝ fun i : Fin N ↦ rkhsMeanEmbedding H (P i : Measure χ)

/-- Definitional unfolding lemma for `secondLevelKernelMatrix`. -/
lemma secondLevelKernelMatrix_def {N : ℕ} (P : Fin N → ProbabilityMeasure χ) :
    secondLevelKernelMatrix H P =
      Matrix.gram ℝ fun i : Fin N ↦ rkhsMeanEmbedding H (P i : Measure χ) := by
  rfl

/-- Unfolding lemma for `secondLevelKernelMatrix`. -/
@[simp]
lemma secondLevelKernelMatrix_apply {N : ℕ} (P : Fin N → ProbabilityMeasure χ) (i j : Fin N) :
    secondLevelKernelMatrix H P i j = secondLevelKernel H (P i : Measure χ) (P j : Measure χ) := by
  rfl

/-- Symmetry of the second-level kernel matrix. -/
lemma secondLevelKernelMatrix_isSymm {N : ℕ} (P : Fin N → ProbabilityMeasure χ) :
    (secondLevelKernelMatrix H P).IsSymm := by
  rw [secondLevelKernelMatrix_def]
  exact Matrix.isHermitian_iff_isSymm.mp
    (Matrix.isHermitian_gram ℝ fun i : Fin N ↦ rkhsMeanEmbedding H (P i : Measure χ))

/-- Positive semidefiniteness of the second-level kernel matrix. -/
lemma posSemidef_secondLevelKernelMatrix {N : ℕ} (P : Fin N → ProbabilityMeasure χ) :
    (secondLevelKernelMatrix H P).PosSemidef := by
  rw [secondLevelKernelMatrix_def]
  exact Matrix.posSemidef_gram ℝ fun i : Fin N ↦ rkhsMeanEmbedding H (P i : Measure χ)

/-- On Dirac measures $\mathbb{P} = \delta_{\mathbf{x}}$ and $\mathbb{Q} = \delta_{\mathbf{z}}$,
the second-level kernel reduces to the first-level kernel $k(\mathbf{x}, \mathbf{z})$
(line 743). -/
@[simp]
lemma secondLevelKernel_dirac [MeasurableSingletonClass χ] (x z : χ) :
    secondLevelKernel H (Measure.dirac x) (Measure.dirac z) = RKHS.kernel H x z 1 := by
  rw [secondLevelKernel_def, rkhsMeanEmbedding_dirac, rkhsMeanEmbedding_dirac,
    RKHS.kerFun_inner, RKHS.kerFun_apply]
  simp

/-- On Dirac distributions $\mathbb{P}_i = \delta_{\mathbf{x}_i}$, the second-level kernel
matrix reduces to the classical kernel Gram matrix $\mathbf{K}_{ij} = k(\mathbf{x}_i, \mathbf{x}_j)$
(line 743). -/
lemma secondLevelKernelMatrix_dirac [MeasurableSingletonClass χ] {N : ℕ} (x : Fin N → χ) :
    secondLevelKernelMatrix H
        (fun i ↦ (⟨Measure.dirac (x i), inferInstance⟩ : ProbabilityMeasure χ)) =
      Matrix.of fun i j ↦ RKHS.kernel H (x i) (x j) 1 :=
  Matrix.ext fun i j ↦ by
    change secondLevelKernel H (Measure.dirac (x i)) (Measure.dirac (x j)) =
      RKHS.kernel H (x i) (x j) 1
    exact secondLevelKernel_dirac H (x i) (x j)

end KernelMeanEmbedding

section KolmogorovBridge

/-- Bridge from `rkhsMeanEmbedding` in the Kolmogorov RKHS `hk.KolmogorovSpace` to
`Matrix.PosSemidef.kernelMeanEmbedding` from `TauCeti`. -/
lemma rkhsMeanEmbedding_kolmogorovSpace_eq {χ : Type*} [MeasurableSpace χ]
    {k : χ → χ → ℝ} (hk : Matrix.PosSemidef k) (P : Measure χ) :
    let : RKHS ℝ hk.KolmogorovSpace χ ℝ := hk.rkhs
    rkhsMeanEmbedding hk.KolmogorovSpace P = hk.kernelMeanEmbedding P := by
  intro
  rw [rkhsMeanEmbedding_def, hk.kernelMeanEmbedding_def]
  simp only [hk.rkhs_kerFun_one]

/-- Second-level kernel on `hk.KolmogorovSpace` agrees with `⟪hk.kernelMeanEmbedding P,
hk.kernelMeanEmbedding Q⟫_ℝ`. -/
lemma secondLevelKernel_kolmogorovSpace_eq {χ : Type*} [MeasurableSpace χ]
    {k : χ → χ → ℝ} (hk : Matrix.PosSemidef k) (P Q : Measure χ) :
    let : RKHS ℝ hk.KolmogorovSpace χ ℝ := hk.rkhs
    secondLevelKernel hk.KolmogorovSpace P Q =
      ⟪hk.kernelMeanEmbedding P, hk.kernelMeanEmbedding Q⟫_ℝ := by
  intro
  rw [secondLevelKernel_def, rkhsMeanEmbedding_kolmogorovSpace_eq hk P,
    rkhsMeanEmbedding_kolmogorovSpace_eq hk Q]

end KolmogorovBridge

section LinearRKHS

/-- Canonical RKHS structure of the linear kernel $k(x, y) = \langle x, y \rangle_{\mathbb{R}}$ on
a real inner product space `E`. -/
@[instance_reducible]
noncomputable def linearRKHS (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    RKHS ℝ E E ℝ where
  coeCLM := ContinuousLinearMap.pi fun x : E ↦ innerSL ℝ x
  coeCLM_injective := by
    intro w₁ w₂ h
    have hpt := congrFun h (w₁ - w₂)
    change ⟪w₁ - w₂, w₁⟫_ℝ = ⟪w₁ - w₂, w₂⟫_ℝ at hpt
    have hzero : ⟪w₁ - w₂, w₁ - w₂⟫_ℝ = 0 := by
      rw [inner_sub_right, hpt, sub_self]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hzero)

/-- Evaluation of elements in `linearRKHS E` is the inner product `⟪w, x⟫_ℝ`. -/
@[simp]
lemma linearRKHS_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (w x : E) :
    let : RKHS ℝ E E ℝ := linearRKHS E
    (w : E) x = ⟪w, x⟫_ℝ := by
  intro
  change ((linearRKHS E).coeCLM w) x = ⟪w, x⟫_ℝ
  change ⟪x, w⟫_ℝ = ⟪w, x⟫_ℝ
  exact real_inner_comm w x

/-- In `linearRKHS E`, the kernel section `RKHS.kerFun E x 1` is `x` itself. -/
@[simp]
lemma linearRKHS_kerFun_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (x : E) :
    let : RKHS ℝ E E ℝ := linearRKHS E
    RKHS.kerFun E x 1 = x := by
  intro
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [RKHS.kerFun_inner, linearRKHS_apply]
  simp [real_inner_comm]

/-- In `linearRKHS E`, the reproducing kernel evaluates to the inner product `⟪x, y⟫_ℝ`. -/
@[simp]
lemma linearRKHS_kernel_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (x y : E) :
    let : RKHS ℝ E E ℝ := linearRKHS E
    RKHS.kernel E x y 1 = ⟪x, y⟫_ℝ := by
  intro
  rw [← RKHS.kerFun_apply, linearRKHS_kerFun_one, linearRKHS_apply, real_inner_comm]

/-- `linearRKHS E` has the scalar-identity kernel associated with `fun x y : E ↦ ⟪x, y⟫_ℝ`. -/
lemma isScalarIdKernel_linearRKHS (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] :
    let : RKHS ℝ E E ℝ := linearRKHS E
    RKHS.IsScalarIdKernel E (fun x y : E ↦ ⟪x, y⟫_ℝ) := by
  intro
  refine (RKHS.isScalarIdKernel_iff E _).mpr fun x y ↦ ?_
  ext
  simp [linearRKHS_kernel_one]

/-- In `linearRKHS E`, the kernel mean embedding of `P` is the mean vector `∫ x, x ∂P`. -/
lemma linearRKHS_rkhsMeanEmbedding_eq_integral {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] (P : Measure E) :
    let : RKHS ℝ E E ℝ := linearRKHS E
    rkhsMeanEmbedding E P = ∫ x, x ∂P := by
  intro
  rw [rkhsMeanEmbedding_def]
  simp only [linearRKHS_kerFun_one]

/-- In `linearRKHS E`, the second-level kernel $\mathcal{K}(P, Q)$ equals
$\langle \mathbb{E}_P[X], \mathbb{E}_Q[Z] \rangle_{\mathbb{R}}$ identically (without a diagonal
trace-variance term). -/
lemma linearRKHS_secondLevelKernel_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] (P Q : Measure E) :
    let : RKHS ℝ E E ℝ := linearRKHS E
    secondLevelKernel E P Q = ⟪∫ x, x ∂P, ∫ z, z ∂Q⟫_ℝ := by
  intro
  rw [secondLevelKernel_def, linearRKHS_rkhsMeanEmbedding_eq_integral,
    linearRKHS_rkhsMeanEmbedding_eq_integral]

end LinearRKHS

section TraceVariance

open ProbabilityTheory

variable {D : ℕ}

/-- The total variance $\mathrm{Tr}(\Sigma)$ of a measure `P` on `EuclideanSpace ℝ (Fin D)`, defined
as the trace of the covariance matrix `TauCeti.covMatrix P`. -/
noncomputable def traceVariance (P : Measure (EuclideanSpace ℝ (Fin D))) : ℝ :=
  Matrix.trace (TauCeti.covMatrix P)

/-- Unfolding lemma for `traceVariance`. -/
lemma traceVariance_def (P : Measure (EuclideanSpace ℝ (Fin D))) :
    traceVariance P = Matrix.trace (TauCeti.covMatrix P) := by
  rfl

/-- `traceVariance` is always nonnegative, without any moment or finiteness assumption. -/
lemma traceVariance_nonneg (P : Measure (EuclideanSpace ℝ (Fin D))) : 0 ≤ traceVariance P := by
  rw [traceVariance_def, Matrix.trace]
  refine Finset.sum_nonneg fun a _ ↦ ?_
  simp only [Matrix.diag_apply, TauCeti.covMatrix_apply, covariance]
  exact integral_nonneg fun z ↦ mul_self_nonneg _

/-- Under finite second moment on a probability measure, `traceVariance P` equals
`∫ x, ‖x - ∫ y, y ∂P‖ ^ 2 ∂P`. -/
lemma traceVariance_eq_integral_norm_sub_sq {P : Measure (EuclideanSpace ℝ (Fin D))}
    [IsProbabilityMeasure P] (hP : MemLp id 2 P) :
    traceVariance P = ∫ x, ‖x - ∫ y, y ∂P‖ ^ 2 ∂P := by
  have h := TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix
    P hP (∫ y, y ∂P)
  rw [sub_self, norm_zero, zero_pow (NeZero.ne 2), zero_add, ← traceVariance_def] at h
  exact h.symm

/-- Under finite second moment on a probability measure,
$\mathrm{Tr}(\Sigma) = \int \|x\|^2\,dP(x) - \|\mathbb{E}_P[X]\|^2$. -/
lemma traceVariance_eq_integral_norm_sq_sub {P : Measure (EuclideanSpace ℝ (Fin D))}
    [IsProbabilityMeasure P] (hP : MemLp id 2 P) :
    traceVariance P = (∫ x, ‖x‖ ^ 2 ∂P) - ‖∫ y, y ∂P‖ ^ 2 := by
  have h := TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix P hP 0
  simp only [sub_zero, ← traceVariance_def] at h
  linarith

/-- The trace variance of a Dirac probability measure is zero. -/
@[simp]
lemma traceVariance_dirac (z : EuclideanSpace ℝ (Fin D)) :
    traceVariance (Measure.dirac z) = 0 := by
  have hmem :
      MemLp (id : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)) 2 (Measure.dirac z) :=
    memLp_dirac (by simp)
  rw [traceVariance_eq_integral_norm_sub_sq hmem]
  simp

/-- For every non-Dirac Borel probability measure on `EuclideanSpace ℝ (Fin D)` with finite second
moment, the total variance `traceVariance P` is strictly positive. -/
lemma traceVariance_pos_of_ne_dirac {P : Measure (EuclideanSpace ℝ (Fin D))}
    [IsProbabilityMeasure P] (hP : MemLp id 2 P)
    (hne : ∀ z : EuclideanSpace ℝ (Fin D), P ≠ Measure.dirac z) :
    0 < traceVariance P := by
  refine lt_of_le_of_ne (traceVariance_nonneg P) (fun hzero ↦ ?_)
  have hzero' : traceVariance P = 0 := hzero.symm
  rw [traceVariance_eq_integral_norm_sub_sq hP] at hzero'
  have hint : Integrable (fun x : EuclideanSpace ℝ (Fin D) ↦ ‖x - ∫ y, y ∂P‖ ^ 2) P :=
    (hP.sub (memLp_const _)).integrable_norm_pow (by norm_num)
  have hae : ∀ᵐ x ∂P, ‖x - ∫ y, y ∂P‖ ^ 2 = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun x ↦ sq_nonneg _) hint).mp hzero'
  have hae_eq : ∀ᵐ x ∂P, x = ∫ y, y ∂P := by
    filter_upwards [hae] with x hx
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hx))
  refine hne (∫ y, y ∂P) ?_
  ext s hs
  rw [Measure.dirac_apply' _ hs]
  by_cases hmem : (∫ y, y ∂P) ∈ s
  · rw [Set.indicator_of_mem hmem, Pi.one_apply]
    have hs_ae : (∀ᵐ x ∂P, x ∈ s) := by
      filter_upwards [hae_eq] with x hx
      rwa [hx]
    have hcompl : P sᶜ = 0 := ae_iff.mp (by simpa using hs_ae)
    have hsum := measure_add_measure_compl (μ := P) hs
    rw [hcompl, add_zero, measure_univ] at hsum
    exact hsum
  · rw [Set.indicator_of_notMem hmem]
    have hs_ae : (∀ᵐ x ∂P, x ∉ s) := by
      filter_upwards [hae_eq] with x hx
      rwa [hx]
    simpa using ae_iff.mp hs_ae

end TraceVariance

end Papers.arxiv_2202_04678

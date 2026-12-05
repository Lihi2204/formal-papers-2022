module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aldo Gardini, Fedele Greco, Carlo
   Trivisano, "Design and Structure Dependent Priors for Scale Parameters in Latent Gaussian
   Models", arXiv:2212.09544 (v1), https://arxiv.org/abs/2212.09544, DOI:
   https://doi.org/10.1214/24-BA1454. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2212_09544.Defs
public import TauCeti.Analysis.Matrix.Spectrum
public import TauCeti.Analysis.Matrix.Sqrt
public import TauCeti.Probability.Distributions.ChiSquared.Basic

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Gaussian Quadratic Forms and Box Approximation

Formalizes the quadratic-form theory of Gardini, Greco, and Trivisano (`arXiv:2212.09544v1`):
* Centering matrix `M = I - n⁻¹ 1 1ᵀ` and the quadratic-form representation of `samplingVariance`
  (Section 3.1, `\eqref{eq:var_nu}`).
* Spectral representation of quadratic forms `xᵀ A x` under `𝒩_p(0, Σ)` with `Σ = Lᵀ L` as
  weighted sums of independent `χ²_1` variables, restriction to positive eigenvalues, and trace /
  nonzero-eigenvalue coincidence between `L M Lᵀ`, `√Σ M √Σ`, and `Zᵀ M Z K⁻¹`
  (Appendix B, `\eqref{eq:can_QF}`–`\eqref{eq:c_lin_QF}`, and Section 3.1).
* Conditional law, expectation, and variance of `V_ν | σ²`, existence of a zero eigenvalue, the
  i.i.d. benchmark model `K_ν = I_n` (`V | σ² ~ Gamma((n-1)/2, ((n-1)/2) / σ²)` and
  `𝔼[V | σ²] = σ²`, Section 3.2), and the Sørbye–Rue counterexample showing that scalar
  normalization of `K_ν` equates conditional means while leaving conditional variances and marginal
  distributions distinct (Section 3.1, `\eqref{eq:qf}`).
* Box (1954) two-moment Gamma approximation parameters `α̃ ≥ 1/2` and exact first-two-moment
  matching (Section 3.2, `\eqref{eq:approx_qf}`–`\eqref{eq:tildes}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2212_09544

open MeasureTheory ProbabilityTheory Real Set Filter Matrix
open scoped ENNReal NNReal RealInnerProductSpace MatrixOrder

private lemma pi_chiSquared_one_eq_map_sq (α : Type*) [Fintype α] :
    (Measure.pi fun _ : α ↦ TauCeti.Probability.chiSquaredMeasure 1) =
      (Measure.pi fun _ : α ↦ gaussianReal 0 1).map (fun c : α → ℝ ↦ fun j ↦ c j ^ 2) := by
  have : ∀ _ : α, IsProbabilityMeasure ((gaussianReal (0 : ℝ) 1).map (fun x : ℝ ↦ x ^ 2)) :=
    fun _ ↦ by
      rw [TauCeti.Probability.gaussianReal_map_sq]
      exact TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure zero_le_one
  simp only [← TauCeti.Probability.gaussianReal_map_sq]
  exact (Measure.pi_map_pi fun _ ↦ (measurable_id.pow_const 2).aemeasurable).symm

private lemma measurable_linear_pi {α : Type*} [Fintype α] (c : α → ℝ) :
    Measurable (fun w : α → ℝ ↦ ∑ k : α, c k * w k) :=
  Finset.measurable_fun_sum _ fun k _ ↦ measurable_const.mul (measurable_pi_apply k)

/-! ### 1. Centering matrix and sampling variance quadratic form -/

section CenteringMatrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The centering matrix `centeringMatrix ι` is symmetric (Hermitian over `ℝ`). -/
lemma isHermitian_centeringMatrix : (centeringMatrix ι).IsHermitian := by
  ext i j; simp [Matrix.conjTranspose_apply, eq_comm]

/-- `centeringMatrix ι` is idempotent: `M * M = M`. -/
lemma centeringMatrix_mul_self : centeringMatrix ι * centeringMatrix ι = centeringMatrix ι := by
  ext i j
  rcases isEmpty_or_nonempty ι with hemp | _
  · exact hemp.elim i
  · have hne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp only [Matrix.mul_apply, centeringMatrix_apply, sub_mul, mul_sub,
      Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    field_simp; ring

/-- The quadratic form `x ⬝ᵥ (M *ᵥ x)` equals the centered sum of squares
`∑ i, (x i - sampleMean x) ^ 2`. -/
lemma dotProduct_centeringMatrix_mulVec (x : ι → ℝ) :
    x ⬝ᵥ ((centeringMatrix ι) *ᵥ x) = ∑ i : ι, (x i - sampleMean x) ^ 2 := by
  rcases isEmpty_or_nonempty ι with hemp | _
  · simp
  · have hne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp only [dotProduct, Matrix.mulVec, centeringMatrix_apply, sub_mul, mul_sub,
      Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, ← Finset.mul_sum, sub_sq, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, sampleMean_apply]
    simp_rw [← Finset.sum_mul, ← Finset.mul_sum]; field_simp; ring

/-- `centeringMatrix ι` is positive semidefinite. -/
lemma posSemidef_centeringMatrix : (centeringMatrix ι).PosSemidef := by
  rw [← show (centeringMatrix ι)ᴴ * centeringMatrix ι = centeringMatrix ι by
    rw [isHermitian_centeringMatrix.eq, centeringMatrix_mul_self]]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- Constant vectors lie in the kernel of `centeringMatrix ι`. -/
lemma centeringMatrix_mulVec_const (c : ℝ) : (centeringMatrix ι) *ᵥ (fun _ : ι ↦ c) = 0 := by
  ext i
  rcases isEmpty_or_nonempty ι with hemp | _
  · exact hemp.elim i
  · have hne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp only [Matrix.mulVec, dotProduct, centeringMatrix_apply, sub_mul, Finset.sum_sub_distrib,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Pi.zero_apply]
    field_simp; ring

/-- For nonempty `ι`, the trace of `centeringMatrix ι` is `Fintype.card ι - 1`. -/
lemma trace_centeringMatrix [Nonempty ι] :
    (centeringMatrix ι).trace = (Fintype.card ι : ℝ) - 1 := by
  have hne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [Matrix.trace, Matrix.diag_apply, centeringMatrix_apply, ↓reduceIte,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  field_simp

/-- Quadratic-form expression for `samplingVariance ν` (`\eqref{eq:var_nu}`). -/
lemma samplingVariance_eq_inner_centeringMatrix (ν : EuclideanSpace ℝ ι) :
    samplingVariance ν.ofLp =
      ⟪ν, (centeringMatrix ι).toEuclideanLin ν⟫ / ((Fintype.card ι : ℝ) - 1) := by
  rw [samplingVariance_def, ProbabilityTheory.unbiasedSampleVariance_def,
    ← dotProduct_centeringMatrix_mulVec]
  congr 1
  simp [PiLp.inner_apply, dotProduct, Matrix.toEuclideanLin, Matrix.toLpLin_apply, mul_comm]

/-- Design-matrix pullback of `samplingVariance (Z.toEuclideanLin γ)` (`\eqref{eq:var_nu}`). -/
lemma samplingVariance_mulVec_eq {κ : Type*} [Fintype κ] [DecidableEq κ]
    (Z : Matrix ι κ ℝ) (γ : EuclideanSpace ℝ κ) :
    samplingVariance (Z.toEuclideanLin γ).ofLp =
      ⟪γ, (Zᵀ * centeringMatrix ι * Z).toEuclideanLin γ⟫ / ((Fintype.card ι : ℝ) - 1) := by
  rw [samplingVariance_eq_inner_centeringMatrix]
  congr 1
  have hadj := Matrix.inner_toEuclideanLin_toEuclideanLin Z (centeringMatrix ι) γ
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at hadj

end CenteringMatrix

/-! ### 2. Quadratic forms in multivariate Gaussian variables (`appendices.tex` §B) -/

section GaussianQuadraticForm

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- A centred multivariate Gaussian `𝒩(0, Lᵀ * L)` is the pushforward of the standard Gaussian
under `Lᵀ.toEuclideanLin` (`appendices.tex` §B). -/
theorem multivariateGaussian_zero_eq_map_transpose (L : Matrix κ ι ℝ) :
    ProbabilityTheory.multivariateGaussian 0 (Lᵀ * L) =
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ κ)).map Lᵀ.toEuclideanLin := by
  have hL : Measurable (Lᵀ.toEuclideanLin : EuclideanSpace ℝ κ → EuclideanSpace ℝ ι) :=
    Lᵀ.toEuclideanLin.continuous_of_finiteDimensional.measurable
  have hS : (Lᵀ * L).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self L
  apply Measure.ext_of_charFun; ext t
  rw [ProbabilityTheory.charFun_multivariateGaussian hS t, inner_zero_right, Complex.ofReal_zero,
    zero_mul, zero_sub, charFun_apply, integral_map hL.aemeasurable (by fun_prop)]
  have hinner : ∀ x : EuclideanSpace ℝ κ, ⟪Lᵀ.toEuclideanLin x, t⟫ = ⟪x, L.toEuclideanLin t⟫ :=
    fun x ↦ by
      simp only [PiLp.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
        dotProduct, RCLike.inner_apply, conj_trivial, Matrix.transpose_apply,
        Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  simp_rw [hinner]
  rw [← charFun_apply, ProbabilityTheory.charFun_stdGaussian]
  have hnorm : ‖L.toEuclideanLin t‖ ^ 2 = t.ofLp ⬝ᵥ ((Lᵀ * L) *ᵥ t.ofLp) := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Matrix.mul_apply, Matrix.transpose_apply, sq, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  congr 2; rw [← Complex.ofReal_pow, hnorm]; push_cast; ring

/-- Spectral representation of a Gaussian quadratic form: for `Σ = Lᵀ * L` and symmetric `A`,
`x ↦ ⟪x, A x⟫` under `𝒩(0, Σ)` has the law of `∑ i, λ_i W_i` with `W_i ~ χ²_1` i.i.d. and
`λ = eig(L * A * Lᵀ)` (`\eqref{eq:c_lin_QF}`). -/
theorem multivariateGaussian_map_inner_eq_sum_chiSquared (L : Matrix κ ι ℝ)
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    let B := L * A * Lᵀ
    let hB : B.IsHermitian := by
      simpa [B, Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.isHermitian_mul_mul_conjTranspose L hA
    (ProbabilityTheory.multivariateGaussian 0 (Lᵀ * L)).map
        (fun x : EuclideanSpace ℝ ι ↦ ⟪x, A.toEuclideanLin x⟫) =
      (Measure.pi fun _ : κ ↦ TauCeti.Probability.chiSquaredMeasure 1).map
        (fun w ↦ ∑ i : κ, hB.eigenvalues i * w i) := by
  intro B hB
  have hL : Measurable (Lᵀ.toEuclideanLin : EuclideanSpace ℝ κ → EuclideanSpace ℝ ι) :=
    Lᵀ.toEuclideanLin.continuous_of_finiteDimensional.measurable
  rw [multivariateGaussian_zero_eq_map_transpose L, Measure.map_map (by fun_prop) hL]
  have hquad :
      (fun x : EuclideanSpace ℝ ι ↦ ⟪x, A.toEuclideanLin x⟫) ∘ Lᵀ.toEuclideanLin =
        fun y : EuclideanSpace ℝ κ ↦ ⟪y, B.toEuclideanLin y⟫ := by
    funext y; simp only [Function.comp_apply, B]
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.inner_toEuclideanLin_toEuclideanLin Lᵀ A y
  rw [hquad, stdGaussian_eq_map_pi_orthonormalBasis hB.eigenvectorBasis,
    Measure.map_map (by fun_prop) (by fun_prop)]
  have heig :
      (fun y : EuclideanSpace ℝ κ ↦ ⟪y, B.toEuclideanLin y⟫) ∘
          (fun c : κ → ℝ ↦ ∑ j, c j • hB.eigenvectorBasis j) =
        (fun w : κ → ℝ ↦ ∑ j, hB.eigenvalues j * w j) ∘ (fun c : κ → ℝ ↦ fun j ↦ c j ^ 2) := by
    funext c
    simp only [Function.comp_apply]
    rw [Matrix.IsHermitian.inner_toEuclideanLin_sum_smul_eigenvectorBasis hB]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [RCLike.ofReal_real_eq_id, sq_abs, mul_comm]
  rw [heig, ← Measure.map_map (measurable_linear_pi _) (by fun_prop),
    pi_chiSquared_one_eq_map_sq κ]

omit [DecidableEq ι] in
/-- When `A` is positive semidefinite, `L * A * Lᵀ` is positive semidefinite and all its
eigenvalues are nonnegative. -/
lemma eigenvalues_nonneg_of_posSemidef (L : Matrix κ ι ℝ) {A : Matrix ι ι ℝ} (hA : A.PosSemidef) :
    let B := L * A * Lᵀ
    let hB : B.IsHermitian := by
      simpa [B, Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.isHermitian_mul_mul_conjTranspose L hA.1
    ∀ i : κ, 0 ≤ hB.eigenvalues i := by
  intro B hB i
  have hBpsd : B.PosSemidef := by
    simpa [B, Matrix.conjTranspose_eq_transpose_of_trivial] using hA.mul_mul_conjTranspose_same L
  exact hBpsd.eigenvalues_nonneg i

/-- Positive-eigenvalue restriction of the quadratic-form law (`\eqref{eq:c_lin_QF}`):
when `A.PosSemidef`, the sum over all `κ` reduces to the sum over the positive-eigenvalue
subtype `{i : κ // 0 < hB.eigenvalues i}`. -/
theorem multivariateGaussian_map_inner_eq_sum_pos_chiSquared (L : Matrix κ ι ℝ)
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) :
    let B := L * A * Lᵀ
    let hB : B.IsHermitian := by
      simpa [B, Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.isHermitian_mul_mul_conjTranspose L hA.1
    (ProbabilityTheory.multivariateGaussian 0 (Lᵀ * L)).map
        (fun x : EuclideanSpace ℝ ι ↦ ⟪x, A.toEuclideanLin x⟫) =
      (Measure.pi fun _ : {i : κ // 0 < hB.eigenvalues i} ↦
          TauCeti.Probability.chiSquaredMeasure 1).map
        (fun w ↦ ∑ i : {i : κ // 0 < hB.eigenvalues i}, hB.eigenvalues i.1 * w i) := by
  intro B hB
  rw [multivariateGaussian_map_inner_eq_sum_chiSquared L hA.1]
  have hnn := eigenvalues_nonneg_of_posSemidef L hA
  let P : κ → Prop := fun i ↦ 0 < hB.eigenvalues i
  have : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure 1) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure zero_le_one
  have hmp := MeasureTheory.measurePreserving_fst.comp
    (MeasureTheory.measurePreserving_piEquivPiSubtypeProd
      (fun _ : κ ↦ TauCeti.Probability.chiSquaredMeasure 1) P)
  rw [← hmp.map_eq, Measure.map_map (measurable_linear_pi _) (by fun_prop)]
  congr 1; funext w
  simp only [Function.comp_apply, MeasurableEquiv.piEquivPiSubtypeProd_apply]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ P]
  have hzero : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬P i), hB.eigenvalues i * w i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, not_lt] at hi
      simp [le_antisymm hi (hnn i)]
  rw [hzero, add_zero]
  refine Finset.sum_bij (fun i hi ↦ ⟨i, (Finset.mem_filter.mp hi).2⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ hab ↦ Subtype.mk.inj hab)
    (fun b _ ↦ ⟨b.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩) (fun _ _ ↦ rfl)

private lemma trace_mul_pow_comm {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (U : Matrix m n ℝ) (V : Matrix n m ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ((U * V) ^ k).trace = ((V * U) ^ k).trace := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
  have hpow : ∀ j : ℕ, (U * V) ^ (j + 1) = U * ((V * U) ^ j) * V := by
    intro j; induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, ih, pow_succ (V * U) j]; simp only [Matrix.mul_assoc]
  rw [hpow d, Matrix.trace_mul_cycle, ← pow_succ']

/-- Trace coincidence for every power `k ≥ 1` between `L * M * Lᵀ`, `M * S`, and
`Zᵀ * M * Z * K⁻¹` when `S = Z * K⁻¹ * Zᵀ` and `L = (CFC.sqrt K⁻¹) * Zᵀ` (`\eqref{eq:qf}`). -/
theorem trace_pow_eq_trace_pow {p : Type*} [Fintype p] [DecidableEq p]
    (M : Matrix ι ι ℝ) (Z : Matrix ι p ℝ) {K : Matrix p p ℝ} (hK : K.PosDef)
    {k : ℕ} (hk : 1 ≤ k) :
    let L : Matrix p ι ℝ := (CFC.sqrt K⁻¹) * Zᵀ
    let S : Matrix ι ι ℝ := Z * K⁻¹ * Zᵀ
    ((L * M * Lᵀ) ^ k).trace = ((M * S) ^ k).trace ∧
      ((M * S) ^ k).trace = ((Zᵀ * M * Z * K⁻¹) ^ k).trace := by
  intro L S
  have hsqrt : (CFC.sqrt K⁻¹)ᵀ * CFC.sqrt K⁻¹ = K⁻¹ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
      (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg K⁻¹)).isHermitian.eq]
    exact CFC.sqrt_mul_sqrt_self K⁻¹ hK.inv.posSemidef.nonneg
  have hS : Lᵀ * L = S := by
    simp only [L, S, Matrix.transpose_mul, Matrix.mul_assoc]
    rw [Matrix.transpose_transpose, ← Matrix.mul_assoc (CFC.sqrt K⁻¹)ᵀ, hsqrt]
  refine ⟨?_, ?_⟩
  · calc ((L * M * Lᵀ) ^ k).trace = ((L * (M * Lᵀ)) ^ k).trace := by simp only [Matrix.mul_assoc]
      _ = ((M * Lᵀ * L) ^ k).trace := trace_mul_pow_comm L (M * Lᵀ) hk
      _ = ((M * S) ^ k).trace := by rw [Matrix.mul_assoc M, hS]
  · calc ((M * S) ^ k).trace = (((M * Z * K⁻¹) * Zᵀ) ^ k).trace := by
          simp only [S, Matrix.mul_assoc]
      _ = ((Zᵀ * (M * Z * K⁻¹)) ^ k).trace := trace_mul_pow_comm (M * Z * K⁻¹) Zᵀ hk
      _ = ((Zᵀ * M * Z * K⁻¹) ^ k).trace := by simp only [Matrix.mul_assoc]

/-- Nonzero eigenvalue multiset coincidence between `L * M * Lᵀ` and `CFC.sqrt S * M * CFC.sqrt S`
whenever `M.PosSemidef` and `S = Lᵀ * L` (`3_Balanced_priors.tex` L32, L183). -/
theorem filter_map_eigenvalues_sandwich_eq_sqrt (L : Matrix κ ι ℝ)
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) :
    let S := Lᵀ * L
    (Finset.univ.val.map (Matrix.isHermitian_mul_mul_conjTranspose L hM.1).eigenvalues).filter
        (· ≠ 0) =
      (Finset.univ.val.map (Matrix.isHermitian_sqrt_mul_mul_sqrt S hM.1).eigenvalues).filter
        (· ≠ 0) := by
  intro S
  have hS : S.PosSemidef := by
    simpa [S, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self L
  have hsqrtM : (CFC.sqrt M)ᵀ = CFC.sqrt M := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
      (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg M)).isHermitian.eq]
  have hsqrtS : (CFC.sqrt S)ᵀ = CFC.sqrt S := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
      (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg S)).isHermitian.eq]
  have hMfac : (CFC.sqrt M)ᵀ * CFC.sqrt M = M := by
    rw [hsqrtM]; exact CFC.sqrt_mul_sqrt_self M hM.nonneg
  let U : Matrix κ ι ℝ := L * (CFC.sqrt M)ᵀ
  let V : Matrix ι ι ℝ := CFC.sqrt S * (CFC.sqrt M)ᵀ
  have hU1 : L * M * Lᴴ = U * Uᴴ := by
    simp only [U, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.mul_assoc]; rw [← Matrix.mul_assoc (CFC.sqrt M)ᵀ, hMfac]
  have hU2 : Uᴴ * U = CFC.sqrt M * S * CFC.sqrt M := by
    simp only [U, S, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      hsqrtM, Matrix.mul_assoc]
  have hV1 : V * Vᴴ = CFC.sqrt S * M * (CFC.sqrt S)ᴴ := by
    simp only [V, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.mul_assoc]; rw [← Matrix.mul_assoc (CFC.sqrt M)ᵀ, hMfac]
  have hV2 : Vᴴ * V = CFC.sqrt M * S * CFC.sqrt M := by
    simp only [V, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      hsqrtM, hsqrtS, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (CFC.sqrt S) (CFC.sqrt S) (CFC.sqrt M),
      CFC.sqrt_mul_sqrt_self S hS.nonneg]
  have hU1' :
      Finset.univ.val.map (Matrix.isHermitian_mul_mul_conjTranspose L hM.1).eigenvalues =
        Finset.univ.val.map (Matrix.isHermitian_mul_conjTranspose_self U).eigenvalues := by
    simpa using
      (Matrix.isHermitian_mul_mul_conjTranspose L hM.1).map_eigenvalues_of_charpoly_eq_X_pow_mul
        (Matrix.isHermitian_mul_conjTranspose_self U) (k := 0) (by rw [hU1]; simp)
  have hV1' :
      Finset.univ.val.map (Matrix.isHermitian_mul_conjTranspose_self V).eigenvalues =
        Finset.univ.val.map (Matrix.isHermitian_sqrt_mul_mul_sqrt S hM.1).eigenvalues := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial, hsqrtS] using
      (Matrix.isHermitian_mul_conjTranspose_self V).map_eigenvalues_of_charpoly_eq_X_pow_mul
        (Matrix.isHermitian_sqrt_mul_mul_sqrt S hM.1) (k := 0)
        (by rw [hV1]; simp [Matrix.conjTranspose_eq_transpose_of_trivial, hsqrtS])
  have hUV' :
      Finset.univ.val.map (Matrix.isHermitian_conjTranspose_mul_self U).eigenvalues =
        Finset.univ.val.map (Matrix.isHermitian_conjTranspose_mul_self V).eigenvalues := by
    simpa using
      (Matrix.isHermitian_conjTranspose_mul_self U).map_eigenvalues_of_charpoly_eq_X_pow_mul
        (Matrix.isHermitian_conjTranspose_mul_self V) (k := 0)
        (by rw [hU2.trans hV2.symm]; simp)
  rw [hU1', ← Matrix.filter_map_eigenvalues_conjTranspose_mul_self U, hUV',
    Matrix.filter_map_eigenvalues_conjTranspose_mul_self V, hV1']

end GaussianQuadraticForm

/-! ### 3. Conditional distribution, moments, and Sørbye–Rue limitation (`sec:distr_V`) -/

section ConditionalMoments

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- At least one eigenvalue of `(CFC.sqrt S) * centeringMatrix ι * (CFC.sqrt S)` vanishes when
`ι` is nonempty, because `M *ᵥ 1 = 0` (`3_Balanced_priors.tex` L36). -/
theorem exists_zero_eigenvalue_centering_mul [Nonempty ι] (S : Matrix ι ι ℝ) :
    let B := (CFC.sqrt S) * centeringMatrix ι * (CFC.sqrt S)
    let hB : B.IsHermitian := Matrix.isHermitian_sqrt_mul_mul_sqrt S isHermitian_centeringMatrix
    0 ∈ Set.range hB.eigenvalues := by
  intro B hB
  have hMdet : (centeringMatrix ι).det = 0 := by
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨fun _ ↦ 1, ?_, centeringMatrix_mulVec_const 1⟩
    intro h0; obtain ⟨i₀⟩ := ‹Nonempty ι›; exact one_ne_zero (congrFun h0 i₀)
  have hdet : B.det = 0 := by simp [B, Matrix.det_mul, hMdet]
  rw [hB.det_eq_prod_eigenvalues] at hdet; norm_cast at hdet
  obtain ⟨k, _, hk⟩ := Finset.prod_eq_zero_iff.mp hdet; exact ⟨k, hk⟩

/-- Conditional distribution of the sampling variance `V_ν | σ²` as a weighted sum of independent
`χ²_1` variables with weights `(σ² / (n - 1)) λ_k`, where `λ_k` are the eigenvalues of
`√S M √S` (`3_Balanced_priors.tex` L29–30, `\eqref{eq:qf}`). -/
theorem map_samplingVariance_multivariateGaussian {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    {σSq : ℝ} (hσ : 0 < σSq) :
    let B := (CFC.sqrt S) * centeringMatrix ι * (CFC.sqrt S)
    let hB : B.IsHermitian := Matrix.isHermitian_sqrt_mul_mul_sqrt S isHermitian_centeringMatrix
    (ProbabilityTheory.multivariateGaussian 0 (σSq • S)).map
        (fun x : EuclideanSpace ℝ ι ↦ samplingVariance x.ofLp) =
      (Measure.pi fun _ : ι ↦ TauCeti.Probability.chiSquaredMeasure 1).map
        (fun w ↦ ∑ k : ι, (σSq / ((Fintype.card ι : ℝ) - 1) * hB.eigenvalues k) * w k) := by
  intro B hB
  let L : Matrix ι ι ℝ := √σSq • (CFC.sqrt S)ᵀ
  have hsqrtS : (CFC.sqrt S)ᵀ = CFC.sqrt S := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
      (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg S)).isHermitian.eq]
  have hfac : Lᵀ * L = σSq • S := by
    simp only [L, Matrix.transpose_smul, Matrix.transpose_transpose, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, ← sq, Real.sq_sqrt hσ.le, hS.sqrt_mul_transpose_sqrt]
  have hB' : L * centeringMatrix ι * Lᵀ = σSq • B := by
    simp only [L, B, hsqrtS, Matrix.transpose_smul, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, ← sq, Real.sq_sqrt hσ.le]
  rw [← hfac, multivariateGaussian_zero_eq_map_transpose L]
  have hL : Measurable (Lᵀ.toEuclideanLin : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) :=
    Lᵀ.toEuclideanLin.continuous_of_finiteDimensional.measurable
  have hsv : Measurable (fun x : EuclideanSpace ℝ ι ↦ samplingVariance x.ofLp) :=
    measurable_samplingVariance.comp (by fun_prop)
  rw [Measure.map_map hsv hL]
  have hcomp : (fun x : EuclideanSpace ℝ ι ↦ samplingVariance x.ofLp) ∘ Lᵀ.toEuclideanLin =
      fun y : EuclideanSpace ℝ ι ↦
        (σSq / ((Fintype.card ι : ℝ) - 1)) * ⟪y, B.toEuclideanLin y⟫ := by
    funext y; simp only [Function.comp_apply, samplingVariance_eq_inner_centeringMatrix]
    have h1 := Matrix.inner_toEuclideanLin_toEuclideanLin Lᵀ (centeringMatrix ι) y
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose, hB'] at h1
    rw [h1, Matrix.toEuclideanLin.map_smul, LinearMap.smul_apply, inner_smul_right]; ring
  rw [hcomp, stdGaussian_eq_map_pi_orthonormalBasis hB.eigenvectorBasis,
    Measure.map_map (by fun_prop) (by fun_prop), pi_chiSquared_one_eq_map_sq ι,
    Measure.map_map (measurable_linear_pi _) (by fun_prop)]
  congr 1; funext c
  simp only [Function.comp_apply, hB.inner_toEuclideanLin_sum_smul_eigenvectorBasis,
    RCLike.ofReal_real_eq_id, id_eq, Real.norm_eq_abs, sq_abs, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma memLp_id_chiSquared_one :
    MemLp (id : ℝ → ℝ) 2 (TauCeti.Probability.chiSquaredMeasure 1) := by
  rw [TauCeti.Probability.chiSquaredMeasure_eq_gammaMeasure zero_lt_one]
  exact TauCeti.Probability.memLp_id_gammaMeasure (by positivity) (by positivity)

/-- Conditional expectation `𝔼[V_ν | σ²] = (σ² / (n - 1)) ∑_k λ_k` (`\eqref{eq:qf}`). -/
theorem integral_samplingVariance_multivariateGaussian {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    {σSq : ℝ} (hσ : 0 < σSq) :
    let B := (CFC.sqrt S) * centeringMatrix ι * (CFC.sqrt S)
    let hB : B.IsHermitian := Matrix.isHermitian_sqrt_mul_mul_sqrt S isHermitian_centeringMatrix
    ∫ x : EuclideanSpace ℝ ι, samplingVariance x.ofLp
        ∂ProbabilityTheory.multivariateGaussian 0 (σSq • S) =
      (σSq / ((Fintype.card ι : ℝ) - 1)) * ∑ k : ι, hB.eigenvalues k := by
  intro B hB
  let Pπ := Measure.pi fun _ : ι ↦ TauCeti.Probability.chiSquaredMeasure 1
  have : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure 1) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure zero_le_one
  have hint1 (k : ι) : Integrable (fun w : ι → ℝ ↦ w k) Pπ :=
    (memLp_id_chiSquared_one.comp_measurePreserving
      (MeasureTheory.measurePreserving_eval _ k)).integrable one_le_two
  have hint_ev (k : ι) : ∫ w : ι → ℝ, w k ∂Pπ = 1 := by
    have h1 : ∫ y : ℝ, y ∂(Pπ.map fun w : ι → ℝ ↦ w k) = ∫ w : ι → ℝ, w k ∂Pπ :=
      integral_map (measurable_pi_apply k).aemeasurable aemeasurable_id.aestronglyMeasurable
    rw [← h1, (MeasureTheory.measurePreserving_eval
      (fun _ : ι ↦ TauCeti.Probability.chiSquaredMeasure 1) k).map_eq]
    exact TauCeti.Probability.integral_id_chiSquaredMeasure zero_le_one
  have hsv : Measurable (fun x : EuclideanSpace ℝ ι ↦ samplingVariance x.ofLp) :=
    measurable_samplingVariance.comp (by fun_prop)
  let c : ι → ℝ := fun k ↦ σSq / ((Fintype.card ι : ℝ) - 1) * hB.eigenvalues k
  have hsum_int : ∀ s : Finset ι,
      Integrable (fun w : ι → ℝ ↦ ∑ k ∈ s, c k * w k) Pπ ∧
        ∫ w, ∑ k ∈ s, c k * w k ∂Pπ = ∑ k ∈ s, c k * ∫ w, w k ∂Pπ := by
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact ⟨((hint1 a).const_mul _).add ih.1,
        (integral_add ((hint1 a).const_mul _) ih.1).trans (by rw [integral_const_mul, ih.2])⟩
  have hmap_int : ∫ v : ℝ, v ∂((ProbabilityTheory.multivariateGaussian 0 (σSq • S)).map
      (fun x : EuclideanSpace ℝ ι ↦ samplingVariance x.ofLp)) =
      ∫ x : EuclideanSpace ℝ ι, samplingVariance x.ofLp
        ∂ProbabilityTheory.multivariateGaussian 0 (σSq • S) :=
    integral_map hsv.aemeasurable aemeasurable_id.aestronglyMeasurable
  rw [← hmap_int, map_samplingVariance_multivariateGaussian hS hσ,
    integral_map (measurable_linear_pi _).aemeasurable (by fun_prop), (hsum_int Finset.univ).2]
  simp_rw [c, hint_ev, mul_one, ← Finset.mul_sum]

/-- Conditional variance `𝕍[V_ν | σ²] = (σ² / (n - 1))² ∑_k 2 λ_k²` (`\eqref{eq:qf}`). -/
theorem variance_samplingVariance_multivariateGaussian {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    {σSq : ℝ} (hσ : 0 < σSq) :
    let B := (CFC.sqrt S) * centeringMatrix ι * (CFC.sqrt S)
    let hB : B.IsHermitian := Matrix.isHermitian_sqrt_mul_mul_sqrt S isHermitian_centeringMatrix
    ProbabilityTheory.variance (fun x : EuclideanSpace ℝ ι ↦ samplingVariance x.ofLp)
        (ProbabilityTheory.multivariateGaussian 0 (σSq • S)) =
      (σSq / ((Fintype.card ι : ℝ) - 1)) ^ 2 * ∑ k : ι, 2 * hB.eigenvalues k ^ 2 := by
  intro B hB
  let Pπ := Measure.pi fun _ : ι ↦ TauCeti.Probability.chiSquaredMeasure 1
  have : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure 1) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure zero_le_one
  let c : ι → ℝ := fun k ↦ σSq / ((Fintype.card ι : ℝ) - 1) * hB.eigenvalues k
  have hsv : Measurable (fun x : EuclideanSpace ℝ ι ↦ samplingVariance x.ofLp) :=
    measurable_samplingVariance.comp (by fun_prop)
  calc
    ProbabilityTheory.variance (fun x : EuclideanSpace ℝ ι ↦ samplingVariance x.ofLp)
        (ProbabilityTheory.multivariateGaussian 0 (σSq • S))
      = ProbabilityTheory.variance id
          ((ProbabilityTheory.multivariateGaussian 0 (σSq • S)).map
            (fun x : EuclideanSpace ℝ ι ↦ samplingVariance x.ofLp)) := by
          rw [variance_map (by fun_prop) hsv.aemeasurable]; rfl
    _ = ProbabilityTheory.variance (∑ k : ι, fun w : ι → ℝ ↦ c k * w k) Pπ := by
          rw [map_samplingVariance_multivariateGaussian hS hσ,
            variance_map (by fun_prop) (measurable_linear_pi c).aemeasurable]
          congr 1; funext w; simp
    _ = ∑ k : ι, ProbabilityTheory.variance (fun w : ι → ℝ ↦ c k * w k) Pπ := by
          refine ProbabilityTheory.IndepFun.variance_sum ?_ ?_
          · intro k _
            exact (memLp_id_chiSquared_one.comp_measurePreserving
              (MeasureTheory.measurePreserving_eval _ k)).const_mul (c k)
          · intro i _ j _ hij
            exact ((iIndepFun_pi (μ := fun _ : ι ↦ TauCeti.Probability.chiSquaredMeasure 1)
              (X := fun _ ↦ (id : ℝ → ℝ)) (fun _ ↦ aemeasurable_id)).indepFun hij).comp
              (measurable_const_mul (c i)) (measurable_const_mul (c j))
    _ = ∑ k : ι, c k ^ 2 * 2 := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [variance_const_mul]
          have hmp := MeasureTheory.measurePreserving_eval
            (fun _ : ι ↦ TauCeti.Probability.chiSquaredMeasure 1) k
          have hv : ProbabilityTheory.variance (fun w : ι → ℝ ↦ w k) Pπ = 2 := by
            change ProbabilityTheory.variance (id ∘ fun w : ι → ℝ ↦ w k) Pπ = 2
            rw [← variance_map aemeasurable_id (measurable_pi_apply k).aemeasurable,
              hmp.map_eq, TauCeti.Probability.variance_id_chiSquaredMeasure zero_le_one, mul_one]
          rw [hv]
    _ = (σSq / ((Fintype.card ι : ℝ) - 1)) ^ 2 * ∑ k : ι, 2 * hB.eigenvalues k ^ 2 := by
          simp_rw [c, mul_pow, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Benchmark i.i.d. sampling variance law (`3_Balanced_priors.tex` Section 3.2, L59–60): when
`K_ν = I_n`, `V | σ² ~ Gamma((n - 1) / 2, ((n - 1) / 2) / σ²)`. -/
theorem iid_samplingVariance_law (hcard : 2 ≤ Fintype.card ι) {σSq : ℝ} (hσ : 0 < σSq) :
    (ProbabilityTheory.multivariateGaussian 0 (σSq • (1 : Matrix ι ι ℝ))).map
        (fun x : EuclideanSpace ℝ ι ↦ samplingVariance x.ofLp) =
      ProbabilityTheory.gammaMeasure (((Fintype.card ι : ℝ) - 1) / 2)
        ((((Fintype.card ι : ℝ) - 1) / 2) / σSq) := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hn1 : 0 < (Fintype.card ι : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card ι := Nat.cast_le.mpr hcard; linarith
  let B := CFC.sqrt (1 : Matrix ι ι ℝ) * centeringMatrix ι * CFC.sqrt (1 : Matrix ι ι ℝ)
  let hB : B.IsHermitian :=
    Matrix.isHermitian_sqrt_mul_mul_sqrt (1 : Matrix ι ι ℝ) isHermitian_centeringMatrix
  have hB_eq : B = centeringMatrix ι := by simp [B, CFC.sqrt_one]
  have hB_idem : B * B = B := by rw [hB_eq, centeringMatrix_mul_self]
  have heig_idemp : ∀ k : ι, hB.eigenvalues k = 0 ∨ hB.eigenvalues k = 1 := fun k ↦ by
    let v : ι → ℝ := (hB.eigenvectorBasis k).ofLp
    have hv : B *ᵥ v = hB.eigenvalues k • v := hB.mulVec_eigenvectorBasis k
    have hmul : (hB.eigenvalues k * hB.eigenvalues k) • v = hB.eigenvalues k • v := by
      calc (hB.eigenvalues k * hB.eigenvalues k) • v
          = hB.eigenvalues k • (hB.eigenvalues k • v) := mul_smul _ _ _
        _ = hB.eigenvalues k • (B *ᵥ v) := by rw [hv]
        _ = B *ᵥ (hB.eigenvalues k • v) := (Matrix.mulVec_smul B _ _).symm
        _ = B *ᵥ (B *ᵥ v) := by rw [hv]
        _ = (B * B) *ᵥ v := Matrix.mulVec_mulVec v B B
        _ = B *ᵥ v := by rw [hB_idem]
        _ = hB.eigenvalues k • v := hv
    have hv_ne : v ≠ 0 := by
      intro h0
      have hnorm := hB.eigenvectorBasis.orthonormal.1 k
      have hvec : hB.eigenvectorBasis k = 0 := by ext i; exact congrFun h0 i
      simp [hvec] at hnorm
    have hsub : (hB.eigenvalues k * hB.eigenvalues k - hB.eigenvalues k) • v = 0 := by
      rw [sub_smul, hmul, sub_self]
    have hcoeff : hB.eigenvalues k * hB.eigenvalues k - hB.eigenvalues k = 0 :=
      (smul_eq_zero.mp hsub).resolve_right hv_ne
    have hfac : hB.eigenvalues k * (hB.eigenvalues k - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  have hsum_eig : ∑ k : ι, hB.eigenvalues k = (Fintype.card ι : ℝ) - 1 := by
    have ht := hB.trace_pow_eq_sum_eigenvalues_pow 1
    simp only [pow_one, RCLike.ofReal_real_eq_id, id_eq] at ht
    rw [← ht, hB_eq, trace_centeringMatrix]
  let Pπ := Measure.pi fun _ : ι ↦ TauCeti.Probability.chiSquaredMeasure 1
  have : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure 1) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure zero_le_one
  have hindep : ProbabilityTheory.iIndepFun (fun k (w : ι → ℝ) ↦ hB.eigenvalues k * w k) Pπ :=
    (iIndepFun_pi (μ := fun _ : ι ↦ TauCeti.Probability.chiSquaredMeasure 1)
      (X := fun _ ↦ (id : ℝ → ℝ)) (fun _ ↦ aemeasurable_id)).comp
      (fun k ↦ (hB.eigenvalues k * ·)) (fun k ↦ measurable_const_mul _)
  have hlaw : ∀ k : ι, ProbabilityTheory.HasLaw (fun w : ι → ℝ ↦ hB.eigenvalues k * w k)
      (TauCeti.Probability.chiSquaredMeasure (hB.eigenvalues k)) Pπ := fun k ↦ by
    rcases heig_idemp k with h0 | h1
    · rw [h0]
      refine ⟨(measurable_const_mul 0 |>.comp (measurable_pi_apply k)).aemeasurable, ?_⟩
      simp only [zero_mul, Measure.map_const, measure_univ, one_smul,
        TauCeti.Probability.chiSquaredMeasure_zero]
    · rw [h1]
      refine ⟨(measurable_const_mul 1 |>.comp (measurable_pi_apply k)).aemeasurable, ?_⟩
      simpa only [one_mul] using
        (MeasureTheory.measurePreserving_eval
          (fun _ : ι ↦ TauCeti.Probability.chiSquaredMeasure 1) k).map_eq
  have hsum_law := TauCeti.Probability.iIndepFun.hasLaw_sum_chiSquared hindep hlaw
  let c : ℝ := σSq / ((Fintype.card ι : ℝ) - 1)
  have hc : 0 < c := div_pos hσ hn1
  rw [map_samplingVariance_multivariateGaussian Matrix.PosDef.one.posSemidef hσ]
  have hcomp :
      (fun w : ι → ℝ ↦ ∑ k : ι, (c * hB.eigenvalues k) * w k) =
        (fun x : ℝ ↦ c * x) ∘ (fun w : ι → ℝ ↦ ∑ k : ι, hB.eigenvalues k * w k) := by
    funext w; simp only [Function.comp_apply, Finset.mul_sum, mul_assoc]
  change Pπ.map (fun w : ι → ℝ ↦ ∑ k : ι, (c * hB.eigenvalues k) * w k) = _
  rw [hcomp, ← Measure.map_map (measurable_const_mul c) (measurable_linear_pi _),
    hsum_law.map_eq, hsum_eig, TauCeti.Probability.chiSquaredMeasure_eq_gammaMeasure hn1,
    TauCeti.Probability.gammaMeasure_map_const_mul hc]
  congr 1; simp only [c]; field_simp

/-- Benchmark i.i.d. conditional expectation (`3_Balanced_priors.tex` Section 3.2, L60): when
`K_ν = I_n` and `n ≥ 2`, `𝔼[V | σ²] = σ²`. -/
theorem iid_samplingVariance_integral (hcard : 2 ≤ Fintype.card ι) {σSq : ℝ} (hσ : 0 < σSq) :
    ∫ x : EuclideanSpace ℝ ι, samplingVariance x.ofLp
        ∂ProbabilityTheory.multivariateGaussian 0 (σSq • (1 : Matrix ι ι ℝ)) = σSq := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hn1 : (Fintype.card ι : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ Fintype.card ι := Nat.cast_le.mpr hcard; linarith
  rw [integral_samplingVariance_multivariateGaussian Matrix.PosDef.one.posSemidef hσ]
  have ht := (Matrix.isHermitian_sqrt_mul_mul_sqrt (1 : Matrix ι ι ℝ)
    isHermitian_centeringMatrix).trace_pow_eq_sum_eigenvalues_pow 1
  simp only [pow_one, RCLike.ofReal_real_eq_id, id_eq] at ht
  rw [← ht]
  have hB : CFC.sqrt (1 : Matrix ι ι ℝ) * centeringMatrix ι * CFC.sqrt (1 : Matrix ι ι ℝ) =
      centeringMatrix ι := by simp [CFC.sqrt_one]
  rw [hB, trace_centeringMatrix, div_mul_cancel₀ _ hn1]

private lemma lintegral_exp_neg_samplingVariance_fin3
    {S : Matrix (Fin 3) (Fin 3) ℝ} (hS : S.PosSemidef) {s : ℝ} (hs : 0 < s) :
    ∫⁻ v, ENNReal.ofReal (Real.exp (-max v 0))
        ∂((ProbabilityTheory.multivariateGaussian 0 (s • S)).map
          (fun x : EuclideanSpace ℝ (Fin 3) ↦ samplingVariance x.ofLp)) =
      ENNReal.ofReal (((1 - (-s) • (centeringMatrix (Fin 3) * S)).det) ^ (-1 / 2 : ℝ)) := by
  have hsv : Measurable (fun x : EuclideanSpace ℝ (Fin 3) ↦ samplingVariance x.ofLp) :=
    measurable_samplingVariance.comp (by fun_prop)
  have hsupp : ∀ᵐ v ∂((ProbabilityTheory.multivariateGaussian 0 (s • S)).map
      (fun x : EuclideanSpace ℝ (Fin 3) ↦ samplingVariance x.ofLp)), 0 ≤ v := by
    rw [ae_map_iff hsv.aemeasurable measurableSet_Ici]
    exact Filter.Eventually.of_forall fun x ↦ samplingVariance_nonneg x.ofLp
  have hae : (fun v ↦ ENNReal.ofReal (Real.exp (-max v 0))) =ᵐ[
      (ProbabilityTheory.multivariateGaussian 0 (s • S)).map
        (fun x : EuclideanSpace ℝ (Fin 3) ↦ samplingVariance x.ofLp)]
      fun v ↦ ENNReal.ofReal (Real.exp (-v)) := by
    filter_upwards [hsupp] with v hv; simp [max_eq_left hv]
  have hint_exp : Integrable (fun v ↦ Real.exp (-v))
      ((ProbabilityTheory.multivariateGaussian 0 (s • S)).map
        (fun x : EuclideanSpace ℝ (Fin 3) ↦ samplingVariance x.ofLp)) := by
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) ?_
    filter_upwards [hsupp] with v hv
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]; linarith
  rw [lintegral_congr_ae hae, ← ofReal_integral_eq_lintegral_ofReal hint_exp
    (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)]
  congr 1
  let B := CFC.sqrt S * centeringMatrix (Fin 3) * CFC.sqrt S
  have hB : B.IsHermitian := Matrix.isHermitian_sqrt_mul_mul_sqrt S isHermitian_centeringMatrix
  have hBpsd : B.PosSemidef := by
    have hsqrtS : (CFC.sqrt S)ᵀ = CFC.sqrt S := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
        (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg S)).isHermitian.eq]
    have h1 := posSemidef_centeringMatrix.mul_mul_conjTranspose_same (CFC.sqrt S)
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial, hsqrtS] at h1
  have hnn : ∀ k, 0 ≤ hB.eigenvalues k := hBpsd.eigenvalues_nonneg
  rw [map_samplingVariance_multivariateGaussian hS hs,
    pi_chiSquared_one_eq_map_sq (Fin 3),
    Measure.map_map (measurable_linear_pi _) (by fun_prop),
    integral_map ((measurable_linear_pi _).aemeasurable.comp_measurable (by fun_prop))
      (by fun_prop)]
  have hmgf := TauCeti.Probability.mgf_sum_mul_sq_pi_gaussianReal
    (w := fun k : Fin 3 ↦ -(s / ((Fintype.card (Fin 3) : ℝ) - 1) * hB.eigenvalues k))
    (t := 1) (fun k ↦ by
      have hk := hnn k
      simp only [Fintype.card_fin]
      linarith [div_nonneg (mul_nonneg hs.le hk) (by norm_num : (0 : ℝ) ≤ (3 : ℝ) - 1)])
  simp only [mgf, one_mul, Function.comp_apply] at hmgf ⊢
  rw [show (fun c : Fin 3 → ℝ ↦ Real.exp (-(∑ k : Fin 3,
      (s / ((Fintype.card (Fin 3) : ℝ) - 1) * hB.eigenvalues k) * c k ^ 2))) =
    fun c : Fin 3 → ℝ ↦ Real.exp (∑ k : Fin 3,
      -(s / ((Fintype.card (Fin 3) : ℝ) - 1) * hB.eigenvalues k) * c k ^ 2) by
    funext c; congr 1; simp [Finset.sum_neg_distrib], hmgf]
  have hdet := hB.det_one_sub_smul (-s)
  simp only [RCLike.ofReal_real_eq_id, id_eq] at hdet
  have hprod : (∏ j : Fin 3,
      (1 - 2 * 1 * -(s / ((Fintype.card (Fin 3) : ℝ) - 1) * hB.eigenvalues j)) ^
        (-1 / 2 : ℝ)) =
      ((1 - (-s) • B).det) ^ (-1 / 2 : ℝ) := by
    rw [hdet, Real.finsetProd_rpow _ _ (fun j _ ↦ by
      have hk := hnn j
      simp only [Fintype.card_fin]
      linarith [div_nonneg (mul_nonneg hs.le hk) (by norm_num : (0 : ℝ) ≤ (3 : ℝ) - 1)])]
    congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_; norm_num; ring
  rw [hprod, hS.det_one_sub_smul_sqrt_mul_mul_sqrt_eq_det_one_sub_smul_mul]

/-- Sørbye–Rue scaling (`sec:distr_V`, L38–50): two `3 × 3` PSD matrices normalized so that
`𝔼[V_ν | σ²] = σ²` identically have strictly different conditional variances (`σ⁴` vs `2 σ⁴`)
and distinct marginal laws under any `B2(b, p, q)` prior on `σ²`. -/
theorem sorbyeRue_different_variances_and_marginals :
    ∃ (S₁ S₂ : Matrix (Fin 3) (Fin 3) ℝ),
      S₁.PosSemidef ∧ S₂.PosSemidef ∧
      (∀ {σSq : ℝ}, 0 < σSq →
        ∫ x : EuclideanSpace ℝ (Fin 3), samplingVariance x.ofLp
          ∂ProbabilityTheory.multivariateGaussian 0 (σSq • S₁) = σSq) ∧
      (∀ {σSq : ℝ}, 0 < σSq →
        ∫ x : EuclideanSpace ℝ (Fin 3), samplingVariance x.ofLp
          ∂ProbabilityTheory.multivariateGaussian 0 (σSq • S₂) = σSq) ∧
      (∀ {σSq : ℝ}, 0 < σSq →
        ProbabilityTheory.variance (fun x : EuclideanSpace ℝ (Fin 3) ↦ samplingVariance x.ofLp)
            (ProbabilityTheory.multivariateGaussian 0 (σSq • S₁)) = σSq ^ 2 ∧
          ProbabilityTheory.variance (fun x : EuclideanSpace ℝ (Fin 3) ↦ samplingVariance x.ofLp)
            (ProbabilityTheory.multivariateGaussian 0 (σSq • S₂)) = 2 * σSq ^ 2) ∧
      (∀ {b p q : ℝ}, 0 < b → 0 < p → 0 < q →
        (b2Measure b p q).bind
            (fun s ↦ (ProbabilityTheory.multivariateGaussian 0 (s • S₁)).map
              (fun x : EuclideanSpace ℝ (Fin 3) ↦ samplingVariance x.ofLp)) ≠
          (b2Measure b p q).bind
            (fun s ↦ (ProbabilityTheory.multivariateGaussian 0 (s • S₂)).map
              (fun x : EuclideanSpace ℝ (Fin 3) ↦ samplingVariance x.ofLp))) := by
  let S₁ : Matrix (Fin 3) (Fin 3) ℝ := 1
  let S₂ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![3, 0, 0]
  have hS₁ : S₁.PosSemidef := Matrix.PosDef.one.posSemidef
  have hS₂ : S₂.PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hB₁_eq :
      CFC.sqrt S₁ * centeringMatrix (Fin 3) * CFC.sqrt S₁ = centeringMatrix (Fin 3) := by
    simp [S₁, CFC.sqrt_one]
  let eig₁ := (Matrix.isHermitian_sqrt_mul_mul_sqrt S₁ isHermitian_centeringMatrix).eigenvalues
  let eig₂ := (Matrix.isHermitian_sqrt_mul_mul_sqrt S₂ isHermitian_centeringMatrix).eigenvalues
  have htr₁ : ∑ k : Fin 3, eig₁ k = 2 := by
    have ht := (Matrix.isHermitian_sqrt_mul_mul_sqrt S₁
      isHermitian_centeringMatrix).trace_pow_eq_sum_eigenvalues_pow 1
    simp only [pow_one, RCLike.ofReal_real_eq_id, id_eq] at ht
    rw [← ht, hB₁_eq, trace_centeringMatrix]; norm_num
  have htr₁_sq : ∑ k : Fin 3, eig₁ k ^ 2 = 2 := by
    have ht := (Matrix.isHermitian_sqrt_mul_mul_sqrt S₁
      isHermitian_centeringMatrix).trace_pow_eq_sum_eigenvalues_pow 2
    simp only [RCLike.ofReal_real_eq_id, id_eq] at ht
    rw [← ht, hB₁_eq, sq, centeringMatrix_mul_self, trace_centeringMatrix]; norm_num
  have htr₂ : ∑ k : Fin 3, eig₂ k = 2 := by
    have ht := (Matrix.isHermitian_sqrt_mul_mul_sqrt S₂
      isHermitian_centeringMatrix).trace_pow_eq_sum_eigenvalues_pow 1
    simp only [pow_one, RCLike.ofReal_real_eq_id, id_eq] at ht
    rw [← ht, hS₂.trace_sqrt_mul_mul_sqrt]
    simp [S₂, Matrix.trace, Fin.sum_univ_three, centeringMatrix_apply]; norm_num
  have htr₂_sq : ∑ k : Fin 3, eig₂ k ^ 2 = 4 := by
    have ht := (Matrix.isHermitian_sqrt_mul_mul_sqrt S₂
      isHermitian_centeringMatrix).trace_pow_eq_sum_eigenvalues_pow 2
    simp only [RCLike.ofReal_real_eq_id, id_eq] at ht
    rw [← ht, sq, hS₂.trace_sqrt_mul_mul_sqrt_mul_self]
    simp [S₂, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_three, centeringMatrix_apply]; norm_num
  refine ⟨S₁, S₂, hS₁, hS₂, ?_, ?_, ?_, ?_⟩
  · intro σSq hσ
    rw [integral_samplingVariance_multivariateGaussian hS₁ hσ, htr₁]; norm_num
  · intro σSq hσ
    rw [integral_samplingVariance_multivariateGaussian hS₂ hσ, htr₂]; norm_num
  · intro σSq hσ
    refine ⟨?_, ?_⟩
    · rw [variance_samplingVariance_multivariateGaussian hS₁ hσ,
        ← Finset.mul_sum, htr₁_sq]; norm_num; ring
    · rw [variance_samplingVariance_multivariateGaussian hS₂ hσ,
        ← Finset.mul_sum, htr₂_sq]; norm_num; ring
  · intro b p q hb hp hq heq
    have : IsProbabilityMeasure (b2Measure b p q) := by
      rw [b2Measure_def]
      exact ProbabilityTheory.isProbabilityMeasure_generalizedBetaPrimeMeasure
        hp hq zero_lt_one hb
    have hsv : Measurable (fun x : EuclideanSpace ℝ (Fin 3) ↦ samplingVariance x.ofLp) :=
      measurable_samplingVariance.comp (by fun_prop)
    have hmeas : ∀ S : Matrix (Fin 3) (Fin 3) ℝ, Measurable fun s : ℝ ↦
        (ProbabilityTheory.multivariateGaussian 0 (s • S)).map
          (fun x : EuclideanSpace ℝ (Fin 3) ↦ samplingVariance x.ofLp) := fun S ↦
      (Measure.measurable_map _ hsv).comp
        (ProbabilityTheory.measurable_multivariateGaussian.comp
          (measurable_const.prodMk (measurable_id.smul_const S)))
    let g : ℝ → ℝ≥0∞ := fun v ↦ ENNReal.ofReal (Real.exp (-max v 0))
    have h1 := congrArg (fun μ ↦ ∫⁻ v, g v ∂μ) heq
    dsimp only at h1
    rw [Measure.lintegral_bind (hmeas S₁).aemeasurable (by fun_prop : Measurable g).aemeasurable,
      Measure.lintegral_bind (hmeas S₂).aemeasurable
        (by fun_prop : Measurable g).aemeasurable] at h1
    let φ₁ : ℝ → ℝ := fun s ↦ if 0 < s then (1 + s)⁻¹ else 0
    let φ₂ : ℝ → ℝ := fun s ↦ if 0 < s then (1 + 2 * s) ^ (-1 / 2 : ℝ) else 0
    have hae_b2 : ∀ᵐ s ∂b2Measure b p q, 0 < s := by
      rw [b2Measure_def]; exact ProbabilityTheory.ae_mem_Ioi_generalizedBetaPrimeMeasure p q 1 b
    have hae₁ : (fun s ↦ ∫⁻ v, g v ∂((ProbabilityTheory.multivariateGaussian 0 (s • S₁)).map
        (fun x : EuclideanSpace ℝ (Fin 3) ↦ samplingVariance x.ofLp))) =ᵐ[b2Measure b p q]
        fun s ↦ ENNReal.ofReal (φ₁ s) := by
      filter_upwards [hae_b2] with s hpos
      rw [lintegral_exp_neg_samplingVariance_fin3 hS₁ hpos]
      have hdet1 : (1 - (-s) • (centeringMatrix (Fin 3) * S₁)).det = (1 + s) ^ 2 := by
        rw [Matrix.det_fin_three]; simp [S₁, centeringMatrix_apply]; ring
      dsimp only [φ₁]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hpos h), hdet1, ← Real.rpow_natCast,
        ← Real.rpow_mul (by linarith)]
      norm_num [Real.rpow_neg_one]
    have hae₂ : (fun s ↦ ∫⁻ v, g v ∂((ProbabilityTheory.multivariateGaussian 0 (s • S₂)).map
        (fun x : EuclideanSpace ℝ (Fin 3) ↦ samplingVariance x.ofLp))) =ᵐ[b2Measure b p q]
        fun s ↦ ENNReal.ofReal (φ₂ s) := by
      filter_upwards [hae_b2] with s hpos
      rw [lintegral_exp_neg_samplingVariance_fin3 hS₂ hpos]
      have hdet2 : (1 - (-s) • (centeringMatrix (Fin 3) * S₂)).det = 1 + 2 * s := by
        rw [Matrix.det_fin_three]
        simp [S₂, centeringMatrix_apply, Matrix.mul_apply, Fin.sum_univ_three]; ring
      dsimp only [φ₂]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hpos h), hdet2]
    rw [lintegral_congr_ae hae₁, lintegral_congr_ae hae₂] at h1
    have hint_φ₁ : Integrable φ₁ (b2Measure b p q) := by
      have hm : Measurable φ₁ := Measurable.ite measurableSet_Ioi
        (continuous_const.add continuous_id).measurable.inv measurable_const
      refine (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable
        (Filter.Eventually.of_forall fun s ↦ ?_)
      dsimp only [φ₁]; split_ifs with hs
      · rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by linarith))]
        exact inv_le_one_of_one_le₀ (by linarith)
      · simp
    have hint_φ₂ : Integrable φ₂ (b2Measure b p q) := by
      have hm : Measurable φ₂ := Measurable.ite measurableSet_Ioi
        ((continuous_const.add (continuous_const.mul continuous_id)).measurable.pow
          measurable_const) measurable_const
      refine (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable
        (Filter.Eventually.of_forall fun s ↦ ?_)
      dsimp only [φ₂]; split_ifs with hs
      · rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (by linarith) _)]
        exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
      · simp
    have hlt_rpow : ∀ s : ℝ, 0 < s → (1 + s)⁻¹ < (1 + 2 * s) ^ (-1 / 2 : ℝ) := fun s hs ↦ by
      have hsq : (1 + 2 * s) ^ (1 / 2 : ℝ) < 1 + s := by
        rw [← Real.sqrt_eq_rpow, Real.sqrt_lt' (by linarith)]; nlinarith
      have hinv := inv_strictAnti₀ (Real.rpow_pos_of_pos (by linarith : 0 < 1 + 2 * s) _) hsq
      rwa [← Real.rpow_neg (by linarith : 0 ≤ 1 + 2 * s), show -(1 / 2 : ℝ) = -1 / 2 by ring]
        at hinv
    have hdiff_nonneg : ∀ s, 0 ≤ φ₂ s - φ₁ s := fun s ↦ by
      dsimp only [φ₁, φ₂]; split_ifs with hs
      · exact sub_nonneg.mpr (hlt_rpow s hs).le
      · simp
    have hdiff_pos : ∀ s ∈ Ioi (0 : ℝ), 0 < φ₂ s - φ₁ s := fun s (hs : 0 < s) ↦ by
      dsimp only [φ₁, φ₂]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hs h), ite_eq_left_iff.mpr (fun h ↦ absurd hs h)]
      exact sub_pos.mpr (hlt_rpow s hs)
    have hmeas_pos : 0 < (b2Measure b p q) (Function.support (fun s ↦ φ₂ s - φ₁ s)) := by
      have huniv : (b2Measure b p q) (Ioi 0) = 1 := by
        rw [← prob_compl_eq_zero_iff measurableSet_Ioi]; exact hae_b2
      exact lt_of_lt_of_le (by simp [huniv]) (measure_mono fun s hs ↦ ne_of_gt (hdiff_pos s hs))
    have hpos_int : 0 < ∫ s, (φ₂ s - φ₁ s) ∂b2Measure b p q :=
      (MeasureTheory.integral_pos_iff_support_of_nonneg hdiff_nonneg
        (hint_φ₂.sub hint_φ₁)).mpr hmeas_pos
    have heq_int : ∫ s, φ₁ s ∂b2Measure b p q = ∫ s, φ₂ s ∂b2Measure b p q := by
      have ha := ofReal_integral_eq_lintegral_ofReal hint_φ₁
        (Filter.Eventually.of_forall fun s ↦ by dsimp only [φ₁]; split_ifs <;> positivity)
      have hb' := ofReal_integral_eq_lintegral_ofReal hint_φ₂
        (Filter.Eventually.of_forall fun s ↦ by dsimp only [φ₂]; split_ifs <;> positivity)
      rw [← ha, ← hb', ENNReal.ofReal_eq_ofReal_iff
        (integral_nonneg fun s ↦ by dsimp only [φ₁]; split_ifs <;> positivity)
        (integral_nonneg fun s ↦ by dsimp only [φ₂]; split_ifs <;> positivity)] at h1
      exact h1
    rw [integral_sub hint_φ₂ hint_φ₁, heq_int, sub_self] at hpos_int
    exact lt_irrefl 0 hpos_int

end ConditionalMoments

/-! ### 4. Box (1954) Gamma approximation (`eq:approx_qf`, `eq:tildes`) -/

section BoxApproximation

variable {ι : Type*} [Fintype ι]

/-- Box's shape parameter satisfies `α̃ ≥ 1 / 2` whenever `λ_i ≥ 0` and at least one `λ_i > 0`
(`3_Balanced_priors.tex` L124). -/
theorem half_le_boxTildeAlpha {lam : ι → ℝ}
    (hnonneg : ∀ i, 0 ≤ lam i) (hpos : ∃ i, 0 < lam i) :
    1 / 2 ≤ boxTildeAlpha lam := by
  classical
  obtain ⟨i₀, hi₀⟩ := hpos
  have hq_pos : 0 < ∑ i, lam i ^ 2 :=
    Finset.sum_pos' (fun i _ ↦ sq_nonneg _) ⟨i₀, Finset.mem_univ i₀, sq_pos_of_pos hi₀⟩
  have hle : ∑ i, lam i ^ 2 ≤ (∑ i, lam i) ^ 2 := by
    rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), sq]
    linarith [Finset.sum_nonneg (s := Finset.univ.erase i) fun j _ ↦
      mul_nonneg (hnonneg i) (hnonneg j)]
  rw [boxTildeAlpha_def, le_div_iff₀ (by positivity)]; linarith

/-- Strict inequality `1 / 2 < boxTildeAlpha lam` holds iff at least two weights are strictly
positive. -/
theorem half_lt_boxTildeAlpha_iff {lam : ι → ℝ}
    (hnonneg : ∀ i, 0 ≤ lam i) (hpos : ∃ i, 0 < lam i) :
    1 / 2 < boxTildeAlpha lam ↔ ∃ i j, i ≠ j ∧ 0 < lam i ∧ 0 < lam j := by
  classical
  obtain ⟨i₀, hi₀⟩ := hpos
  have hq_pos : 0 < ∑ i, lam i ^ 2 :=
    Finset.sum_pos' (fun i _ ↦ sq_nonneg _) ⟨i₀, Finset.mem_univ i₀, sq_pos_of_pos hi₀⟩
  have hdiff : (∑ i, lam i) ^ 2 - ∑ i, lam i ^ 2 =
      ∑ i, ∑ j ∈ Finset.univ.erase i, lam i * lam j := by
    rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]; rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), sq]; ring
  rw [boxTildeAlpha_def, div_lt_div_iff₀ (by norm_num) (by positivity), one_mul, ← sub_pos,
    show (∑ i, lam i) ^ 2 * 2 - 2 * ∑ i, lam i ^ 2 =
      2 * ((∑ i, lam i) ^ 2 - ∑ i, lam i ^ 2) by ring, hdiff]
  constructor
  · intro h
    obtain ⟨i, _, hi⟩ := (Finset.sum_pos_iff_of_nonneg
      (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (hnonneg i) (hnonneg j))).mp
      (by linarith : 0 < ∑ i, ∑ j ∈ Finset.univ.erase i, lam i * lam j)
    obtain ⟨j, hjmem, hij⟩ := (Finset.sum_pos_iff_of_nonneg
      (fun j _ ↦ mul_nonneg (hnonneg i) (hnonneg j))).mp hi
    refine ⟨i, j, (Finset.ne_of_mem_erase hjmem).symm, ?_, ?_⟩
    · by_contra hle; simp [le_antisymm (not_lt.mp hle) (hnonneg i)] at hij
    · by_contra hle; simp [le_antisymm (not_lt.mp hle) (hnonneg j)] at hij
  · rintro ⟨i, j, hij, hi, hj⟩
    have hinner : 0 < ∑ j' ∈ Finset.univ.erase i, lam i * lam j' :=
      Finset.sum_pos' (fun j' _ ↦ mul_nonneg (hnonneg i) (hnonneg j'))
        ⟨j, Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩, mul_pos hi hj⟩
    have houter : 0 < ∑ i', ∑ j' ∈ Finset.univ.erase i', lam i' * lam j' :=
      Finset.sum_pos'
        (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ mul_nonneg (hnonneg i') (hnonneg j'))
        ⟨i, Finset.mem_univ i, hinner⟩
    linarith

/-- Boundary characterization: `boxTildeAlpha lam = 1 / 2` iff at most one weight `lam i` is
strictly positive. -/
theorem boxTildeAlpha_eq_half_iff {lam : ι → ℝ}
    (hnonneg : ∀ i, 0 ≤ lam i) (hpos : ∃ i, 0 < lam i) :
    boxTildeAlpha lam = 1 / 2 ↔ ∀ i j, 0 < lam i → 0 < lam j → i = j := by
  have hge := half_le_boxTildeAlpha hnonneg hpos
  rw [le_iff_eq_or_lt] at hge
  constructor
  · intro heq i j hi hj
    by_contra hne
    have hlt := (half_lt_boxTildeAlpha_iff hnonneg hpos).mpr ⟨i, j, hne, hi, hj⟩; linarith
  · intro huniq
    have hnot : ¬ (1 / 2 < boxTildeAlpha lam) := by
      rw [half_lt_boxTildeAlpha_iff hnonneg hpos]
      rintro ⟨i, j, hne, hi, hj⟩; exact hne (huniq i j hi hj)
    rcases hge with h | h
    · exact h.symm
    · exact absurd h hnot

/-- Exact first-two-moment matching of Box's (1954) `Gamma(α̃, β̃ / σ²)` approximation
(`eq:approx_qf`–`eq:tildes`). -/
theorem boxGamma_moment_match {n : ℕ} (hn : 2 ≤ n) {σSq : ℝ} (hσ : 0 < σSq)
    {lam : ι → ℝ} (hnonneg : ∀ i, 0 ≤ lam i) (hpos : ∃ i, 0 < lam i) :
    ∫ v, v ∂ProbabilityTheory.gammaMeasure (boxTildeAlpha lam) (boxTildeBeta n lam / σSq) =
        (σSq / ((n : ℝ) - 1)) * ∑ i, lam i ∧
      ProbabilityTheory.variance id
          (ProbabilityTheory.gammaMeasure (boxTildeAlpha lam) (boxTildeBeta n lam / σSq)) =
        (σSq / ((n : ℝ) - 1)) ^ 2 * ∑ i, 2 * lam i ^ 2 := by
  obtain ⟨i₀, hi₀⟩ := hpos
  have hn1 : 0 < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith
  have hs_pos : 0 < ∑ i, lam i :=
    Finset.sum_pos' (fun i _ ↦ hnonneg i) ⟨i₀, Finset.mem_univ i₀, hi₀⟩
  have hq_pos : 0 < ∑ i, lam i ^ 2 :=
    Finset.sum_pos' (fun i _ ↦ sq_nonneg _) ⟨i₀, Finset.mem_univ i₀, sq_pos_of_pos hi₀⟩
  have hα : 0 < boxTildeAlpha lam := by linarith [half_le_boxTildeAlpha hnonneg ⟨i₀, hi₀⟩]
  have hβ : 0 < boxTildeBeta n lam / σSq := by rw [boxTildeBeta_def]; positivity
  refine ⟨?_, ?_⟩
  · rw [TauCeti.Probability.integral_id_gammaMeasure hα hβ, boxTildeAlpha_def, boxTildeBeta_def]
    field_simp
  · rw [TauCeti.Probability.variance_id_gammaMeasure hα hβ, boxTildeAlpha_def, boxTildeBeta_def]
    simp_rw [← Finset.mul_sum]; field_simp

end BoxApproximation

end Papers.arxiv_2212_09544

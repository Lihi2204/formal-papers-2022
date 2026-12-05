module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. R. Mirotin, "$\mu$-Hankel Operators on
   Compact Abelian Groups", arXiv:2208.06215, https://arxiv.org/abs/2208.06215. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.MeasureTheory.VectorMeasure.SetIntegral
public import Mathlib.MeasureTheory.VectorMeasure.Variation.Defs
public import Papers.arxiv_2208_06215.Unimodular

import PaperLib.Analysis.Fourier.HilbertInequality
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.VectorMeasure.Integral
import TauCeti.MeasureTheory.VectorMeasure.ScalarIntegral

/-!
# Example 2: Unimodular Factorization, Integral Representations, and Szegő Vectors

Unconditional Lean 4 formalization of the first half of Example 2 (`arXiv:2208.06215v1`,
`main.tex:639-651`) on `Circle` (`|q| = 1`, `qCircle : Circle`) under standard Lean axioms
(continued with Widom's theorem and Carleson sufficiency in `ExampleTwoApplications`):

1. **Factorization (`A = H U = J Γ U`)**:
   `example2DiskMoment`, `example2Form`, `IsBoundedGammaSymbol`, `circleEvalSemichar`,
   `example2HankelFromGamma`, `example2OpFromGamma`, `example2_op_factorization`, and
   `example2_isBoundedGammaSymbol_iff_exists_isMuHankel`.
2. **Szegő vectors & Cauchy integral representations**:
   `szegoVec`, `exists_circleGamma_of_fourier_bound`,
   `example2_isBoundedGammaSymbol_of_integrableOn`, `example2_gamma_integral_rep_ae`,
   `circleDiskFunction_translateHardy`, `example2_hankel_integral_rep_ae`, and
   `example2_op_integral_rep_ae` under $\int_{\mathbb{D}} (1 - |\zeta|)^{-1}\,d|\sigma| <
   \infty$.
-/

public section

noncomputable section

namespace Papers.arxiv_2208_06215

open CompactAbelianHardy MeasureTheory InnerProductSpace Filter Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal Papers.arxiv_2208_06215

private lemma mem_ball0 {ζ : ℂ} (h : ζ ∈ Metric.ball (0 : ℂ) 1) : ‖ζ‖ < 1 := by
  simpa only [Metric.mem_ball, dist_zero_right] using h

/-! ### 1. Disk Moments, Sesquilinear Form, and Unimodular Factorization (`A = H U = J Γ U`) -/

section Factorization

/-- The $n$-th moment $\gamma_n(\sigma) := \int_{\mathbb{D}} \zeta^n \, d\sigma(\zeta)$ of a
complex Borel measure `σ` on `ℂ`. -/
def example2DiskMoment (σ : ComplexMeasure ℂ) (n : ℕ) : ℂ :=
  ∫ᵛ ζ in Metric.ball (0 : ℂ) 1, ζ ^ n ∂[ContinuousLinearMap.mul ℝ ℂ; σ]

/-- Definitional unfolding of `example2DiskMoment`. -/
theorem example2DiskMoment_def (σ : ComplexMeasure ℂ) (n : ℕ) :
    example2DiskMoment σ n =
      ∫ᵛ ζ in Metric.ball (0 : ℂ) 1, ζ ^ n ∂[ContinuousLinearMap.mul ℝ ℂ; σ] := by rfl

/-- Evaluation of `example2DiskMoment` for the Dirac complex measure at the origin. -/
@[simp]
theorem example2DiskMoment_dirac_zero (c : ℂ) (n : ℕ) :
    example2DiskMoment (VectorMeasure.dirac (0 : ℂ) c) n = if n = 0 then c else 0 := by
  classical
  rw [example2DiskMoment_def, VectorMeasure.setIntegral_dirac measurableSet_ball]
  simp only [Metric.mem_ball_self zero_lt_one, ↓reduceIte, ContinuousLinearMap.mul_apply']
  rcases n with _ | n <;> simp

/-- Exact sesquilinear form associated with Example 2 on `HardySpace Circle`:
`(g, f) ↦ ∫_𝔻 conj(g(conj ζ)) f(ζ) dσ(ζ)`. -/
def example2Form (σ : ComplexMeasure ℂ) (g f : HardySpace Circle) : ℂ :=
  ∫ᵛ ζ in Metric.ball (0 : ℂ) 1,
    star (circleDiskFunction g (star ζ)) * circleDiskFunction f ζ
    ∂[ContinuousLinearMap.mul ℝ ℂ; σ]

/-- Definitional unfolding of `example2Form`. -/
theorem example2Form_def (σ : ComplexMeasure ℂ) (g f : HardySpace Circle) :
    example2Form σ g f =
      ∫ᵛ ζ in Metric.ball (0 : ℂ) 1,
        star (circleDiskFunction g (star ζ)) * circleDiskFunction f ζ
        ∂[ContinuousLinearMap.mul ℝ ℂ; σ] := by rfl

/-- On Hardy basis vectors, `example2Form σ` reproduces `example2DiskMoment σ (j + k)`. -/
@[simp]
theorem example2Form_hardyBasis (σ : ComplexMeasure ℂ) (j k : ℕ) :
    example2Form σ (hardyBasis Circle (circlePosChar j))
      (hardyBasis Circle (circlePosChar k)) = example2DiskMoment σ (j + k) := by
  simp only [example2Form_def, example2DiskMoment_def, circleDiskFunction_hardyBasis, star_pow,
    star_star, pow_add]

/-- Right-additivity of `example2Form` under integrability on `Metric.ball 0 1`. -/
theorem example2Form_add_right {σ : ComplexMeasure ℂ} {g f₁ f₂ : HardySpace Circle}
    (h1 : σ.IntegrableOn
      (fun ζ ↦ star (circleDiskFunction g (star ζ)) * circleDiskFunction f₁ ζ)
      (Metric.ball (0 : ℂ) 1))
    (h2 : σ.IntegrableOn
      (fun ζ ↦ star (circleDiskFunction g (star ζ)) * circleDiskFunction f₂ ζ)
      (Metric.ball (0 : ℂ) 1)) :
    example2Form σ g (f₁ + f₂) = example2Form σ g f₁ + example2Form σ g f₂ := by
  rw [example2Form_def, example2Form_def, example2Form_def,
    ← VectorMeasure.integral_add (B := ContinuousLinearMap.mul ℝ ℂ) h1 h2]
  exact VectorMeasure.setIntegral_congr_fun fun ζ hζ ↦ by
    rw [Pi.add_apply, circleDiskFunction_add f₁ f₂ (mem_ball0 hζ), mul_add]

/-- Right complex homogeneity of `example2Form`. -/
theorem example2Form_smul_right (σ : ComplexMeasure ℂ) (c : ℂ)
    (g f : HardySpace Circle) :
    example2Form σ g (c • f) = c * example2Form σ g f := by
  rw [example2Form_def, example2Form_def, ← VectorMeasure.integral_const_mul]
  exact VectorMeasure.setIntegral_congr_fun fun ζ _ ↦ by rw [circleDiskFunction_smul, mul_left_comm]

/-- Left-additivity of `example2Form` under integrability on `Metric.ball 0 1`. -/
theorem example2Form_add_left {σ : ComplexMeasure ℂ} {g₁ g₂ f : HardySpace Circle}
    (h1 : σ.IntegrableOn
      (fun ζ ↦ star (circleDiskFunction g₁ (star ζ)) * circleDiskFunction f ζ)
      (Metric.ball (0 : ℂ) 1))
    (h2 : σ.IntegrableOn
      (fun ζ ↦ star (circleDiskFunction g₂ (star ζ)) * circleDiskFunction f ζ)
      (Metric.ball (0 : ℂ) 1)) :
    example2Form σ (g₁ + g₂) f = example2Form σ g₁ f + example2Form σ g₂ f := by
  rw [example2Form_def, example2Form_def, example2Form_def,
    ← VectorMeasure.integral_add (B := ContinuousLinearMap.mul ℝ ℂ) h1 h2]
  exact VectorMeasure.setIntegral_congr_fun fun ζ hζ ↦ by
    rw [Pi.add_apply, circleDiskFunction_add g₁ g₂ (by simpa using mem_ball0 hζ), star_add, add_mul]

/-- Left conjugate-homogeneity of `example2Form`. -/
theorem example2Form_smul_left (σ : ComplexMeasure ℂ) (c : ℂ) (g f : HardySpace Circle) :
    example2Form σ (c • g) f = star c * example2Form σ g f := by
  rw [example2Form_def, example2Form_def, ← VectorMeasure.integral_const_mul]
  exact VectorMeasure.setIntegral_congr_fun fun ζ _ ↦ by
    rw [circleDiskFunction_smul, star_mul', mul_assoc]

/-- A sequence `γ : ℕ → ℂ` defines a bounded Hankel operator $\Gamma$ on `HardySpace Circle` if
there exists `Γ : HardySpace Circle →L[ℂ] HardySpace Circle` with
`⟪χ_j, Γ χ_k⟫_ℂ = γ (j + k)`. -/
def IsBoundedGammaSymbol (γ : ℕ → ℂ) : Prop :=
  ∃ Γ : HardySpace Circle →L[ℂ] HardySpace Circle,
    ∀ j k : ℕ, ⟪hardyBasis Circle (circlePosChar j), Γ (hardyBasis Circle (circlePosChar k))⟫_ℂ =
      γ (j + k)

/-- Definitional unfolding of `IsBoundedGammaSymbol`. -/
theorem isBoundedGammaSymbol_def (γ : ℕ → ℂ) :
    IsBoundedGammaSymbol γ ↔ ∃ Γ : HardySpace Circle →L[ℂ] HardySpace Circle, ∀ j k : ℕ,
      ⟪hardyBasis Circle (circlePosChar j), Γ (hardyBasis Circle (circlePosChar k))⟫_ℂ =
        γ (j + k) := by rfl

/-- Matrix-entry characterization of `IsBoundedGammaSymbol`. -/
@[simp]
theorem isBoundedGammaSymbol_iff (γ : ℕ → ℂ) :
    IsBoundedGammaSymbol γ ↔ ∃ Γ : HardySpace Circle →L[ℂ] HardySpace Circle, ∀ j k : ℕ,
      ⟪hardyBasis Circle (circlePosChar j), Γ (hardyBasis Circle (circlePosChar k))⟫_ℂ =
        γ (j + k) := by rfl

/-- Unimodular evaluation semicharacter $\mu_q(\chi) := \chi(q)$ on `positiveCone Circle` for
`qCircle : Circle` ($|q| = 1$). -/
def circleEvalSemichar (qCircle : Circle) : positiveCone Circle → ℂ :=
  fun χ ↦ ((χ.1 qCircle : Circle) : ℂ)

/-- Definitional unfolding of `circleEvalSemichar`. -/
theorem circleEvalSemichar_def (qCircle : Circle) :
    circleEvalSemichar qCircle =
      fun χ : positiveCone Circle ↦ ((χ.1 qCircle : Circle) : ℂ) := by rfl

/-- Evaluation of `circleEvalSemichar`. -/
@[simp]
theorem circleEvalSemichar_apply (qCircle : Circle) (χ : positiveCone Circle) :
    circleEvalSemichar qCircle χ = ((χ.1 qCircle : Circle) : ℂ) := by rfl

/-- On $\chi_k$, `circleEvalSemichar qCircle` evaluates to $q^k$. -/
theorem circleEvalSemichar_circlePosChar (qCircle : Circle) (k : ℕ) :
    circleEvalSemichar qCircle (circlePosChar k) = (qCircle : ℂ) ^ k := by
  rw [circleEvalSemichar_apply, coe_circlePosChar, PontryaginDual.zpowHom_apply, zpow_natCast,
    Circle.coe_pow]

/-- `circleEvalSemichar qCircle` is a generalized semicharacter on `positiveCone Circle`. -/
theorem isSemiCharacter_circleEvalSemichar (qCircle : Circle) :
    IsSemiCharacter (circleEvalSemichar qCircle) :=
  (isSemiCharacter_iff _).mpr
    ⟨by simp, fun _ _ ↦ by simp [PontryaginDual.mul_apply, Circle.coe_mul]⟩

/-- Every value of `circleEvalSemichar qCircle` has modulus `1`. -/
theorem norm_circleEvalSemichar (qCircle : Circle) (χ : positiveCone Circle) :
    ‖circleEvalSemichar qCircle χ‖ = 1 := Circle.norm_coe _

/-- The Hankel operator `H := J ∘L Γ` from `HardySpace Circle` to `NegHardySpace Circle` via
`circleFlip.symm`. -/
def example2HankelFromGamma (Γ : HardySpace Circle →L[ℂ] HardySpace Circle) :
    HardySpace Circle →L[ℂ] NegHardySpace Circle :=
  circleFlip.symm.toLinearIsometry.toContinuousLinearMap ∘L Γ

/-- Definitional unfolding of `example2HankelFromGamma`. -/
theorem example2HankelFromGamma_def (Γ : HardySpace Circle →L[ℂ] HardySpace Circle) :
    example2HankelFromGamma Γ =
      circleFlip.symm.toLinearIsometry.toContinuousLinearMap ∘L Γ := by rfl

/-- Pointwise evaluation of `example2HankelFromGamma`. -/
@[simp]
theorem example2HankelFromGamma_apply (Γ : HardySpace Circle →L[ℂ] HardySpace Circle)
    (f : HardySpace Circle) : example2HankelFromGamma Γ f = circleFlip.symm (Γ f) := by rfl

/-- The operator `A := H ∘L U_q = J ∘L Γ ∘L U_q` from `HardySpace Circle` to
`NegHardySpace Circle` for `|q| = 1`. -/
def example2OpFromGamma (qCircle : Circle) (Γ : HardySpace Circle →L[ℂ] HardySpace Circle) :
    HardySpace Circle →L[ℂ] NegHardySpace Circle :=
  example2HankelFromGamma Γ ∘L
    (translateHardy Circle qCircle).toLinearIsometry.toContinuousLinearMap

/-- Definitional unfolding of `example2OpFromGamma`. -/
theorem example2OpFromGamma_def (qCircle : Circle)
    (Γ : HardySpace Circle →L[ℂ] HardySpace Circle) :
    example2OpFromGamma qCircle Γ =
      example2HankelFromGamma Γ ∘L
        (translateHardy Circle qCircle).toLinearIsometry.toContinuousLinearMap := by rfl

/-- Pointwise evaluation of `example2OpFromGamma`. -/
@[simp]
theorem example2OpFromGamma_apply (qCircle : Circle)
    (Γ : HardySpace Circle →L[ℂ] HardySpace Circle) (f : HardySpace Circle) :
    example2OpFromGamma qCircle Γ f =
      circleFlip.symm (Γ (translateHardy Circle qCircle f)) := by rfl

private lemma norm_linearIsometryEquiv_comp {E F H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup H] [NormedSpace ℂ H] (U : F ≃ₗᵢ[ℂ] H) (T : E →L[ℂ] F) :
    ‖U.toLinearIsometry.toContinuousLinearMap ∘L T‖ = ‖T‖ :=
  le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun x ↦ by
      simpa [U.norm_map] using T.le_opNorm x)
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ by
      simpa [U.norm_map] using (U.toLinearIsometry.toContinuousLinearMap ∘L T).le_opNorm x)

private lemma norm_comp_linearIsometryEquiv_right {E F H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup H] [NormedSpace ℂ H] (T : F →L[ℂ] H) (U : E ≃ₗᵢ[ℂ] F) :
    ‖T ∘L U.toLinearIsometry.toContinuousLinearMap‖ = ‖T‖ :=
  le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun x ↦ by
      simpa [U.norm_map] using T.le_opNorm (U x))
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ by
      simpa [U.symm.norm_map] using
        (T ∘L U.toLinearIsometry.toContinuousLinearMap).le_opNorm (U.symm y))

/-- `example2HankelFromGamma Γ` has the same operator norm as `Γ`. -/
@[simp]
theorem norm_example2HankelFromGamma (Γ : HardySpace Circle →L[ℂ] HardySpace Circle) :
    ‖example2HankelFromGamma Γ‖ = ‖Γ‖ := norm_linearIsometryEquiv_comp circleFlip.symm Γ

/-- `example2OpFromGamma qCircle Γ` has the same operator norm as `Γ`. -/
@[simp]
theorem norm_example2OpFromGamma (qCircle : Circle)
    (Γ : HardySpace Circle →L[ℂ] HardySpace Circle) :
    ‖example2OpFromGamma qCircle Γ‖ = ‖Γ‖ := by
  rw [example2OpFromGamma_def, norm_comp_linearIsometryEquiv_right, norm_example2HankelFromGamma]

/-- Matrix entries of `example2HankelFromGamma Γ` coincide with those of `Γ`. -/
theorem inner_example2HankelFromGamma (Γ : HardySpace Circle →L[ℂ] HardySpace Circle) (j k : ℕ) :
    ⟪negHardyBasis Circle (circleStrictChar j),
      example2HankelFromGamma Γ (hardyBasis Circle (circlePosChar k))⟫_ℂ =
      ⟪hardyBasis Circle (circlePosChar j), Γ (hardyBasis Circle (circlePosChar k))⟫_ℂ := by
  rw [example2HankelFromGamma_apply, ← circleFlip_symm_posBasis j, circleFlip.symm.inner_map_map]

/-- Product of `circlePosChar k` and `circleStrictChar j` is `circleStrictChar (k + j)`. -/
theorem posConeMulStrict_circlePosChar_circleStrictChar (k j : ℕ) :
    posConeMulStrict (circlePosChar k) (circleStrictChar j) = circleStrictChar (k + j) :=
  Subtype.ext <| by
    simp only [coe_posConeMulStrict, coe_circlePosChar, coe_circleStrictChar,
      ← PontryaginDual.zpowHom_add]; congr 1

private lemma translateHardy_symm_hardyBasis (qCircle : Circle) (k : ℕ) :
    (translateHardy Circle qCircle).symm (hardyBasis Circle (circlePosChar k)) =
      star ((qCircle : ℂ) ^ k) • hardyBasis Circle (circlePosChar k) := by
  refine (translateHardy Circle qCircle).injective ?_
  rw [LinearIsometryEquiv.apply_symm_apply, map_smul, translateHardy_hardyBasis,
    show ((circlePosChar k).1 qCircle : ℂ) = (qCircle : ℂ) ^ k from
      circleEvalSemichar_circlePosChar qCircle k,
    smul_smul, Complex.star_def, Complex.conj_mul', norm_pow, Circle.norm_coe, one_pow,
    Complex.ofReal_one, one_pow, one_smul]

/-- If `Γ` has Hankel matrix entries `γ (j + k)`, then `H := J ∘L Γ` satisfies `IsHankelEq H`. -/
theorem isHankelEq_example2HankelFromGamma {γ : ℕ → ℂ}
    {Γ : HardySpace Circle →L[ℂ] HardySpace Circle}
    (hΓ : ∀ j k : ℕ,
      ⟪hardyBasis Circle (circlePosChar j), Γ (hardyBasis Circle (circlePosChar k))⟫_ℂ =
        γ (j + k)) :
    IsHankelEq (example2HankelFromGamma Γ) := by
  rw [isHankelEq_def]; intro χ; obtain ⟨k, rfl⟩ := circlePosChar_surjective χ
  refine (hardyBasis Circle).ext_inner_apply (negHardyBasis Circle) fun ξ ψ ↦ ?_
  obtain ⟨j, rfl⟩ := circleStrictChar_surjective ξ; obtain ⟨m, rfl⟩ := circlePosChar_surjective ψ
  have hmul_pos : circlePosChar k * circlePosChar m = circlePosChar (k + m) :=
    Subtype.ext (by simp [← PontryaginDual.zpowHom_add])
  rw [ContinuousLinearMap.comp_apply, posShift_hardyBasis, hmul_pos,
    inner_example2HankelFromGamma, hΓ j (k + m), show
      (projMinus Circle ∘L bilateralShift (circlePosChar k).1 ∘L
          (negHardySubmodule Circle).subtypeL ∘L example2HankelFromGamma Γ)
        (hardyBasis Circle (circlePosChar m)) = (ContinuousLinearMap.adjoint
          (negShift (circlePosChar k)))
          (example2HankelFromGamma Γ (hardyBasis Circle (circlePosChar m))) from by
        rw [adjoint_negShift (circlePosChar k)]; rfl,
    ContinuousLinearMap.adjoint_inner_right, negShift_negHardyBasis, show
      (⟨(circlePosChar k).1 * (circleStrictChar j).1,
        lt_of_lt_of_le (circleStrictChar j).2 (le_mul_of_one_le_left'
          ((mem_positiveCone_iff Circle _).mp (circlePosChar k).2))⟩ :
        {ζ : PontryaginDual Circle // 1 < ζ}) = circleStrictChar (k + j) from
      Subtype.ext (by simp [← PontryaginDual.zpowHom_add, add_assoc]),
    inner_example2HankelFromGamma, hΓ (k + j) m]
  congr 1; omega

/-- If `Γ` has Hankel matrix entries `γ (j + k)`, then `A := H ∘L U_q` is `μ_q`-Hankel with
`μ_q(χ_k) = q^k` and symbol `ξ ↦ γ (circleStrictCharEquiv.symm ξ)`. -/
theorem isMuHankel_example2OpFromGamma (qCircle : Circle) {γ : ℕ → ℂ}
    {Γ : HardySpace Circle →L[ℂ] HardySpace Circle}
    (hΓ : ∀ j k : ℕ,
      ⟪hardyBasis Circle (circlePosChar j), Γ (hardyBasis Circle (circlePosChar k))⟫_ℂ =
        γ (j + k)) :
    IsMuHankel (circleEvalSemichar qCircle) (fun ξ ↦ γ (circleStrictCharEquiv.symm ξ))
      (example2OpFromGamma qCircle Γ) := by
  rw [isMuHankel_iff]; intro χ ξ
  obtain ⟨k, rfl⟩ := circlePosChar_surjective χ; obtain ⟨j, rfl⟩ := circleStrictChar_surjective ξ
  rw [show example2OpFromGamma qCircle Γ (hardyBasis Circle (circlePosChar k)) =
      circleEvalSemichar qCircle (circlePosChar k) •
        example2HankelFromGamma Γ (hardyBasis Circle (circlePosChar k)) from by
      rw [example2OpFromGamma_apply, translateHardy_hardyBasis, map_smul, map_smul]; rfl,
    inner_smul_right (𝕜 := ℂ) (negHardyBasis Circle (circleStrictChar j)) _ _,
    inner_example2HankelFromGamma, hΓ j k, posConeMulStrict_circlePosChar_circleStrictChar,
    ← circleStrictCharEquiv_apply, circleStrictCharEquiv.symm_apply_apply]
  congr 2; omega

/-- Unconditional equivalence between boundedness of `γ (j + k)` on `HardySpace Circle` and
existence of a bounded `μ_q`-Hankel operator `A` (`|q| = 1`). -/
theorem example2_isBoundedGammaSymbol_iff_exists_isMuHankel (γ : ℕ → ℂ) (qCircle : Circle) :
    IsBoundedGammaSymbol γ ↔
      ∃ A : HardySpace Circle →L[ℂ] NegHardySpace Circle,
        IsMuHankel (circleEvalSemichar qCircle) (fun ξ ↦ γ (circleStrictCharEquiv.symm ξ)) A := by
  constructor
  · rintro ⟨Γ, hΓ⟩
    exact ⟨example2OpFromGamma qCircle Γ, isMuHankel_example2OpFromGamma qCircle hΓ⟩
  · rintro ⟨A, hA⟩
    let Γ : HardySpace Circle →L[ℂ] HardySpace Circle :=
      circleFlip.toLinearIsometry.toContinuousLinearMap ∘L A ∘L
        (translateHardy Circle qCircle).symm.toLinearIsometry.toContinuousLinearMap
    refine ⟨Γ, fun j k ↦ ?_⟩
    have happly : Γ (hardyBasis Circle (circlePosChar k)) =
        star ((qCircle : ℂ) ^ k) • circleFlip (A (hardyBasis Circle (circlePosChar k))) := by
      change circleFlip (A ((translateHardy Circle qCircle).symm
        (hardyBasis Circle (circlePosChar k)))) = _
      rw [translateHardy_symm_hardyBasis, map_smul, map_smul]
    rw [happly, inner_smul_right (𝕜 := ℂ) (hardyBasis Circle (circlePosChar j)) _ _,
      ← circleFlip_negBasis j, circleFlip.inner_map_map,
      (isMuHankel_iff _ _ A).mp hA (circlePosChar k) (circleStrictChar j),
      circleEvalSemichar_circlePosChar, posConeMulStrict_circlePosChar_circleStrictChar,
      ← circleStrictCharEquiv_apply, circleStrictCharEquiv.symm_apply_apply, ← mul_assoc,
      Complex.star_def, Complex.conj_mul', norm_pow, Circle.norm_coe, one_pow, Complex.ofReal_one,
      one_pow, one_mul, add_comm]

/-- Full Example 2 factorization package (`A = H U = J Γ U`): whenever `Γ` represents `γ (j + k)`,
setting `H := J ∘L Γ` and `A := H ∘L U_q` yields a Hankel operator `H = hankelOp Circle φ` and
a `μ_q`-Hankel operator `A` with `‖A‖ = ‖H‖ = ‖Γ‖`. -/
theorem example2_op_factorization (qCircle : Circle) {γ : ℕ → ℂ}
    {Γ : HardySpace Circle →L[ℂ] HardySpace Circle}
    (hΓ : ∀ j k : ℕ,
      ⟪hardyBasis Circle (circlePosChar j), Γ (hardyBasis Circle (circlePosChar k))⟫_ℂ =
        γ (j + k)) :
    let H : HardySpace Circle →L[ℂ] NegHardySpace Circle := example2HankelFromGamma Γ
    let A : HardySpace Circle →L[ℂ] NegHardySpace Circle := example2OpFromGamma qCircle Γ
    IsHankelEq H ∧ (∃ φ : Lp ℂ ∞ (TauCeti.haarProb Circle), H = hankelOp Circle φ) ∧
      IsMuHankel (circleEvalSemichar qCircle) (fun ξ ↦ γ (circleStrictCharEquiv.symm ξ)) A ∧
      ‖A‖ = ‖Γ‖ ∧ ‖H‖ = ‖Γ‖ := by
  dsimp only
  have hHeq := isHankelEq_example2HankelFromGamma hΓ
  obtain ⟨φ, hφ, -⟩ := exists_hankelOp_eq_of_hankelEq hHeq
  exact ⟨hHeq, ⟨φ, hφ.symm⟩, isMuHankel_example2OpFromGamma qCircle hΓ,
    norm_example2OpFromGamma qCircle Γ, norm_example2HankelFromGamma Γ⟩

end Factorization

/-! ### 2. Integral Representations under $(1 - |\zeta|)^{-1} \in L^1(|\sigma|)$ -/

section IntegralRepresentation

private lemma one_sub_circle_mul_ne_zero (z : Circle) {ζ : ℂ} (hζ : ‖ζ‖ < 1) :
    1 - (z : ℂ) * ζ ≠ 0 := fun h0 ↦ by
  have h1 := congrArg norm (sub_eq_zero.mp h0).symm
  rw [norm_mul, Circle.norm_coe, one_mul, norm_one] at h1; linarith

private lemma enorm_setIntegral_ball_le (σ : ComplexMeasure ℂ) (f : ℂ → ℂ) :
    ‖∫ᵛ ζ in Metric.ball (0 : ℂ) 1, f ζ ∂[ContinuousLinearMap.mul ℝ ℂ; σ]‖ₑ ≤
      ∫⁻ ζ in Metric.ball (0 : ℂ) 1, ‖f ζ‖ₑ ∂σ.variation := by
  refine (MeasureTheory.VectorMeasure.eNorm_setIntegral_le_lintegral_eNorm
    (μ := σ) (s := Metric.ball (0 : ℂ) 1) (B := ContinuousLinearMap.mul ℝ ℂ) (f := f)).trans ?_
  refine (mul_le_mul' ?_ le_rfl).trans_eq (one_mul _)
  rw [← ofReal_norm, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (ContinuousLinearMap.opNorm_mul_le ℝ ℂ)

private lemma norm_example2DiskMoment_le_of_integrableOn {σ : ComplexMeasure ℂ}
    (hσ_int : IntegrableOn (fun ζ : ℂ ↦ (1 - ‖ζ‖)⁻¹) (Metric.ball (0 : ℂ) 1) σ.variation)
    (n : ℕ) : ‖example2DiskMoment σ n‖ ≤
      (∫ ζ in Metric.ball (0 : ℂ) 1, (1 - ‖ζ‖)⁻¹ ∂σ.variation) / ((n : ℝ) + 1) := by
  have hmul_le : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, ‖ζ ^ n‖ ≤ (1 - ‖ζ‖)⁻¹ / ((n : ℝ) + 1) := by
    intro ζ hζ; have hζ' := mem_ball0 hζ; have h1 : 0 < 1 - ‖ζ‖ := sub_pos.mpr hζ'
    have hsum_le : ((n : ℝ) + 1) * ‖ζ‖ ^ n ≤ ∑ k ∈ Finset.range (n + 1), ‖ζ‖ ^ k := by
      simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using Finset.sum_le_sum fun k hk ↦
        pow_le_pow_of_le_one (norm_nonneg _) hζ'.le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    rw [norm_pow, le_div_iff₀ (by positivity)]
    calc ‖ζ‖ ^ n * ((n : ℝ) + 1)
        = (1 - ‖ζ‖)⁻¹ * ((1 - ‖ζ‖) * (((n : ℝ) + 1) * ‖ζ‖ ^ n)) := by field_simp [h1.ne']
      _ ≤ (1 - ‖ζ‖)⁻¹ * ((1 - ‖ζ‖) * ∑ k ∈ Finset.range (n + 1), ‖ζ‖ ^ k) := by gcongr
      _ = (1 - ‖ζ‖)⁻¹ * (1 - ‖ζ‖ ^ (n + 1)) := by rw [mul_comm (1 - ‖ζ‖), ← geom_sum_mul_neg]
      _ ≤ (1 - ‖ζ‖)⁻¹ := mul_le_of_le_one_right (inv_nonneg.mpr h1.le)
          (by linarith [pow_nonneg (norm_nonneg ζ) (n + 1)])
  have hint_pow : IntegrableOn (fun ζ : ℂ ↦ ‖ζ ^ n‖) (Metric.ball (0 : ℂ) 1) σ.variation :=
    Integrable.mono' (hσ_int.div_const ((n : ℝ) + 1))
      ((continuous_id.pow n).norm.aestronglyMeasurable).restrict (by
        filter_upwards [ae_restrict_mem measurableSet_ball] with ζ hζ
        rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hmul_le ζ hζ)
  have hle := VectorMeasure.norm_integral_le_integral_norm
    (μ := σ.restrict (Metric.ball (0 : ℂ) 1)) (B := ContinuousLinearMap.mul ℝ ℂ)
    (f := fun ζ : ℂ ↦ ζ ^ n)
  rw [VectorMeasure.variation_restrict measurableSet_ball] at hle
  rw [example2DiskMoment_def]
  refine (hle.trans <| (mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_mul_le ℝ ℂ)
    (integral_nonneg fun _ ↦ norm_nonneg _)).trans_eq <| one_mul _).trans ?_
  rw [← integral_div ((n : ℝ) + 1) _]
  exact setIntegral_mono_on hint_pow (hσ_int.div_const _) measurableSet_ball hmul_le

/-- Bounded Hankel operator `Γ` on `HardySpace Circle` from `‖γ n‖ ≤ C / (n + 1)`. -/
theorem exists_circleGamma_of_fourier_bound (γ : ℕ → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hγ : ∀ n : ℕ, ‖γ n‖ ≤ C / ((n : ℝ) + 1)) :
    ∃ Γ : HardySpace Circle →L[ℂ] HardySpace Circle, (∀ j k : ℕ,
      ⟪hardyBasis Circle (circlePosChar j), Γ (hardyBasis Circle (circlePosChar k))⟫_ℂ =
        γ (j + k)) ∧ ‖Γ‖ ≤ C * Real.pi := by
  obtain ⟨Γ₀, hΓ₀_entry, hΓ₀_norm⟩ := Fourier.exists_hardySpace_hankel_of_bound γ C hC hγ
  refine ⟨circleHardyEquiv.symm.toLinearIsometry.toContinuousLinearMap ∘L
      (Γ₀ ∘L circleHardyEquiv.toLinearIsometry.toContinuousLinearMap), fun j k ↦ ?_, ?_⟩
  · change ⟪hardyBasis Circle (circlePosChar j),
        circleHardyEquiv.symm (Γ₀ (circleHardyEquiv (hardyBasis Circle (circlePosChar k))))⟫_ℂ =
      γ (j + k)
    rw [circleHardyEquiv_circlePosBasis, ← circleHardyEquiv_symm_hardyBasis j,
      circleHardyEquiv.symm.inner_map_map, hΓ₀_entry j k]
  · rw [norm_linearIsometryEquiv_comp, norm_comp_linearIsometryEquiv_right]; exact hΓ₀_norm

/-- If $\int_{\mathbb{D}} (1 - |\zeta|)^{-1}\,d|\sigma|(\zeta) < \infty$, then
`example2DiskMoment σ` defines a bounded Hankel operator `Γ` on `HardySpace Circle` with
`‖Γ‖ ≤ (∫ ζ in Metric.ball (0 : ℂ) 1, (1 - ‖ζ‖)⁻¹ ∂σ.variation) * Real.pi`. -/
theorem example2_isBoundedGammaSymbol_of_integrableOn {σ : ComplexMeasure ℂ}
    (hσ_int : IntegrableOn (fun ζ : ℂ ↦ (1 - ‖ζ‖)⁻¹) (Metric.ball (0 : ℂ) 1) σ.variation) :
    ∃ Γ : HardySpace Circle →L[ℂ] HardySpace Circle,
      (∀ j k : ℕ,
        ⟪hardyBasis Circle (circlePosChar j), Γ (hardyBasis Circle (circlePosChar k))⟫_ℂ =
          example2DiskMoment σ (j + k)) ∧
      ‖Γ‖ ≤ (∫ ζ in Metric.ball (0 : ℂ) 1, (1 - ‖ζ‖)⁻¹ ∂σ.variation) * Real.pi :=
  exists_circleGamma_of_fourier_bound (example2DiskMoment σ)
    (setIntegral_nonneg measurableSet_ball fun _ hζ ↦ inv_nonneg.mpr (sub_nonneg.mpr
      (mem_ball0 hζ).le)) (norm_example2DiskMoment_le_of_integrableOn hσ_int)

private lemma lintegral_enorm_lp_le_enorm (g : Lp ℂ 2 (TauCeti.haarProb Circle)) :
    ∫⁻ z : Circle, ‖(g : Circle → ℂ) z‖ₑ ∂TauCeti.haarProb Circle ≤ ‖g‖ₑ := by
  rw [← eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable g)]
  refine (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans_eq ?_
  rw [← ofReal_norm, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top g)]

/-- The power series defining `szegoVec ζ` converges unconditionally in `HardySpace Circle`. -/
theorem summable_szegoVec {ζ : ℂ} (hζ : ‖ζ‖ < 1) :
    Summable fun m : ℕ ↦ (ζ ^ m) • hardyBasis Circle (circlePosChar m) :=
  Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg ζ) hζ) fun m ↦ by
    rw [norm_smul, norm_pow, (hardyBasis Circle).orthonormal.1, mul_one]

/-- Szegő kernel vector `k_ζ := ∑' m, ζ ^ m • χ_m` in `HardySpace Circle` for `ζ : ℂ`. -/
def szegoVec (ζ : ℂ) : HardySpace Circle :=
  ∑' m : ℕ, (ζ ^ m) • hardyBasis Circle (circlePosChar m)

/-- Definitional unfolding of `szegoVec`. -/
theorem szegoVec_def (ζ : ℂ) :
    szegoVec ζ = ∑' m : ℕ, (ζ ^ m) • hardyBasis Circle (circlePosChar m) := by rfl

/-- Fourier inner product of `hardyBasis Circle (circlePosChar m)` with `szegoVec ζ`. -/
theorem inner_hardyBasis_szegoVec {ζ : ℂ} (hζ : ‖ζ‖ < 1) (m : ℕ) :
    ⟪hardyBasis Circle (circlePosChar m), szegoVec ζ⟫_ℂ = ζ ^ m := by
  rw [szegoVec_def, ← innerSL_apply_apply ℂ,
    ContinuousLinearMap.map_tsum _ (summable_szegoVec hζ), tsum_eq_single m]
  · rw [innerSL_apply_apply, inner_smul_right (𝕜 := ℂ) (hardyBasis Circle (circlePosChar m)) _ _,
      inner_self_eq_one_of_norm_eq_one ((hardyBasis Circle).orthonormal.1 _), mul_one]
  · intro j hj
    have hne : circlePosChar m ≠ circlePosChar j :=
      fun heq ↦ hj (circlePosChar_injective heq).symm
    rw [innerSL_apply_apply, inner_smul_right (𝕜 := ℂ) (hardyBasis Circle (circlePosChar m)) _ _,
      orthonormal_iff_ite.mp (hardyBasis Circle).orthonormal (circlePosChar m) (circlePosChar j),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hne), mul_zero]

/-- Squared norm of the Szegő kernel vector `szegoVec ζ` for `‖ζ‖ < 1`. -/
theorem norm_sq_szegoVec {ζ : ℂ} (hζ : ‖ζ‖ < 1) : ‖szegoVec ζ‖ ^ 2 = (1 - ‖ζ‖ ^ 2)⁻¹ := by
  have hlp := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) ((hardyBasis Circle).repr (szegoVec ζ))
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map] at hlp
  rw [hlp, ← circlePosCharEquiv.tsum_eq]
  refine (tsum_congr fun m ↦ ?_).trans
    (tsum_geometric_of_lt_one (sq_nonneg _) (by nlinarith [norm_nonneg ζ]))
  rw [circlePosCharEquiv_apply, HilbertBasis.repr_apply_apply, inner_hardyBasis_szegoVec hζ m,
    norm_pow, ← pow_mul, mul_comm m 2, pow_mul]

private lemma coeFn_tsum_smul_hardyBasis {c : ℕ → ℂ} (hc : Summable fun m : ℕ ↦ ‖c m‖) :
    ((∑' m : ℕ, c m • hardyBasis Circle (circlePosChar m) : HardySpace Circle) : Circle → ℂ)
      =ᵐ[TauCeti.haarProb Circle] fun z : Circle ↦ ∑' m : ℕ, c m * (z : ℂ) ^ m := by
  let ser : ℕ → C(Circle, ℂ) :=
    fun m ↦ c m • PontryaginDual.toContinuousMap (PontryaginDual.zpowHom m)
  have hser_sum : Summable ser := Summable.of_norm_bounded hc fun m ↦ by
    rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) <| (ContinuousMap.norm_le _ zero_le_one).mpr
      fun z ↦ by rw [PontryaginDual.toContinuousMap_apply, Circle.norm_coe]
  have hc_sum : Summable fun m : ℕ ↦ c m • hardyBasis Circle (circlePosChar m) :=
    Summable.of_norm_bounded hc fun m ↦ by
      rw [norm_smul, (hardyBasis Circle).orthonormal.1, mul_one]
  have hcoe_lp : ((∑' m : ℕ, c m • hardyBasis Circle (circlePosChar m) : HardySpace Circle) :
      Lp ℂ 2 (TauCeti.haarProb Circle)) =
      ContinuousMap.toLp 2 (TauCeti.haarProb Circle) ℂ (∑' m : ℕ, ser m) := by
    change (hardySubmodule Circle).subtypeL
      (∑' m : ℕ, c m • hardyBasis Circle (circlePosChar m)) = _
    rw [ContinuousLinearMap.map_tsum _ hc_sum, ContinuousLinearMap.map_tsum _ hser_sum]
    refine tsum_congr fun m ↦ ?_
    change c m • ((hardyBasis Circle (circlePosChar m) : Lp ℂ 2 _)) =
      ContinuousMap.toLp 2 (TauCeti.haarProb Circle) ℂ (ser m)
    rw [coe_hardyBasis, coe_circlePosChar, PontryaginDual.toLp_def]
    exact (map_smul (ContinuousMap.toLp 2 (TauCeti.haarProb Circle) ℂ) (c m) _).symm
  rw [hcoe_lp]
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (TauCeti.haarProb Circle)
    (∑' m : ℕ, ser m)] with z hz
  rw [hz]; change (∑' m : ℕ, ser m) z = _
  rw [← ContinuousMap.tsum_apply hser_sum]; exact tsum_congr fun m ↦ by simp [ser]

private lemma coeFn_szegoVec {ζ : ℂ} (hζ : ‖ζ‖ < 1) :
    (szegoVec ζ : Circle → ℂ) =ᵐ[TauCeti.haarProb Circle]
      fun z : Circle ↦ (1 - (z : ℂ) * ζ)⁻¹ := by
  have hae := coeFn_tsum_smul_hardyBasis (c := fun m ↦ ζ ^ m) <| by
    simpa only [norm_pow] using summable_geometric_of_lt_one (norm_nonneg ζ) hζ
  rw [← szegoVec_def] at hae
  refine hae.mono fun z hz ↦ ?_; dsimp only at hz ⊢; rw [hz]
  have hlt : ‖(z : ℂ) * ζ‖ < 1 := by rw [norm_mul, Circle.norm_coe, one_mul]; exact hζ
  rw [← tsum_geometric_of_norm_lt_one hlt]; exact tsum_congr fun m ↦ by rw [mul_pow, mul_comm]

private lemma lintegral_inv_one_sub_circle_mul_le {ζ : ℂ} (hζ : ‖ζ‖ < 1) :
    ∫⁻ z : Circle, ‖(1 - (z : ℂ) * ζ)⁻¹‖ₑ ∂TauCeti.haarProb Circle ≤
      ENNReal.ofReal (1 / Real.sqrt (1 - ‖ζ‖ ^ 2)) := by
  have hk_norm : ‖szegoVec ζ‖ = 1 / Real.sqrt (1 - ‖ζ‖ ^ 2) := by
    rw [one_div, ← Real.sqrt_inv, ← norm_sq_szegoVec hζ, Real.sqrt_sq (norm_nonneg _)]
  rw [lintegral_congr_ae ((coeFn_szegoVec hζ).symm.mono fun z hz ↦ congrArg (‖·‖ₑ) hz)]
  exact (lintegral_enorm_lp_le_enorm _).trans_eq <| by
    rw [← ofReal_norm, Submodule.norm_coe, hk_norm]

private lemma lintegral_ofReal_one_sub_inv_lt_top {σ : ComplexMeasure ℂ}
    (hσ_int : IntegrableOn (fun ζ : ℂ ↦ (1 - ‖ζ‖)⁻¹) (Metric.ball (0 : ℂ) 1) σ.variation) :
    ∫⁻ ζ in Metric.ball (0 : ℂ) 1, ENNReal.ofReal (1 - ‖ζ‖)⁻¹ ∂σ.variation < ⊤ := by
  refine (lintegral_congr_ae ?_).symm.trans_lt hσ_int.hasFiniteIntegral
  filter_upwards [ae_restrict_mem measurableSet_ball] with ζ hζ
  rw [← ofReal_norm, Real.norm_of_nonneg (inv_nonneg.mpr (sub_nonneg.mpr (mem_ball0 hζ).le))]

private lemma diskFunction_div_aemeasurable_prod (h : HardySpace Circle) (σ : ComplexMeasure ℂ) :
    AEMeasurable (fun p : Circle × ℂ ↦ ‖circleDiskFunction h p.2 / (1 - (p.1 : ℂ) * p.2)‖ₑ)
      ((TauCeti.haarProb Circle).prod (σ.variation.restrict (Metric.ball (0 : ℂ) 1))) := by
  have hcont : ContinuousOn (fun p : Circle × ℂ ↦
      circleDiskFunction h p.2 / (1 - (p.1 : ℂ) * p.2)) (Set.univ ×ˢ Metric.ball (0 : ℂ) 1) :=
    ContinuousOn.div
      ((analyticOnNhd_circleDiskFunction h).continuousOn.comp continuousOn_snd fun _ q ↦ q.2)
      (Continuous.continuousOn (by fun_prop))
      fun ⟨z, _⟩ ⟨_, hζ⟩ h0 ↦ one_sub_circle_mul_ne_zero z (mem_ball0 hζ) h0
  rw [← Measure.restrict_univ (μ := TauCeti.haarProb Circle), Measure.prod_restrict]
  exact (hcont.aestronglyMeasurable (MeasurableSet.univ.prod measurableSet_ball)).eNorm

private lemma lintegral_circle_lintegral_diskFunction_div_le (h : HardySpace Circle)
    {σ : ComplexMeasure ℂ} :
    ∫⁻ z : Circle, ∫⁻ ζ in Metric.ball (0 : ℂ) 1,
        ‖circleDiskFunction h ζ / (1 - (z : ℂ) * ζ)‖ₑ ∂σ.variation ∂TauCeti.haarProb Circle ≤
      ENNReal.ofReal ‖h‖ *
        ∫⁻ ζ in Metric.ball (0 : ℂ) 1, ENNReal.ofReal (1 - ‖ζ‖)⁻¹ ∂σ.variation := by
  have hmeas_ind := diskFunction_div_aemeasurable_prod h σ
  have hmul : ENNReal.ofReal ‖h‖ *
      ∫⁻ ζ in Metric.ball (0 : ℂ) 1, ENNReal.ofReal (1 - ‖ζ‖)⁻¹ ∂σ.variation =
      ∫⁻ ζ in Metric.ball (0 : ℂ) 1,
        ENNReal.ofReal ‖h‖ * ENNReal.ofReal (1 - ‖ζ‖)⁻¹ ∂σ.variation :=
    (lintegral_const_mul _
      (continuous_const.sub continuous_norm).measurable.inv.ennreal_ofReal).symm
  rw [← lintegral_prod _ hmeas_ind, MeasureTheory.lintegral_prod_symm _ hmeas_ind, hmul]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with ζ hζ
  have hζ' := mem_ball0 hζ
  have hmeas_c : Measurable (fun z : Circle ↦ ‖(1 - (z : ℂ) * ζ)⁻¹‖ₑ) := by
    have hc : Continuous (fun z : Circle ↦ (1 - (z : ℂ) * ζ)⁻¹) := Continuous.inv₀
      (continuous_const.sub ((by fun_prop : Continuous fun z : Circle ↦ (z : ℂ)).mul
        continuous_const)) fun z ↦ one_sub_circle_mul_ne_zero z hζ'
    simpa only [ofReal_norm] using hc.norm.measurable.ennreal_ofReal
  rw [show (fun z : Circle ↦ ‖circleDiskFunction h ζ / (1 - (z : ℂ) * ζ)‖ₑ) =
      fun z : Circle ↦ ‖circleDiskFunction h ζ‖ₑ * ‖(1 - (z : ℂ) * ζ)⁻¹‖ₑ by
    funext z; simp [div_eq_mul_inv, eNorm_mul], lintegral_const_mul _ hmeas_c]
  calc ‖circleDiskFunction h ζ‖ₑ * ∫⁻ z : Circle, ‖(1 - (z : ℂ) * ζ)⁻¹‖ₑ ∂TauCeti.haarProb Circle
      ≤ ENNReal.ofReal (‖h‖ / Real.sqrt (1 - ‖ζ‖ ^ 2)) *
          ENNReal.ofReal (1 / Real.sqrt (1 - ‖ζ‖ ^ 2)) :=
        mul_le_mul' (by
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (norm_circleDiskFunction_le h hζ'))
          (lintegral_inv_one_sub_circle_mul_le hζ')
    _ = ENNReal.ofReal ((‖h‖ / Real.sqrt (1 - ‖ζ‖ ^ 2)) * (1 / Real.sqrt (1 - ‖ζ‖ ^ 2))) :=
        (ENNReal.ofReal_mul (by positivity)).symm
    _ ≤ ENNReal.ofReal (‖h‖ * (1 - ‖ζ‖)⁻¹) := ENNReal.ofReal_le_ofReal <| by
        have hsq_pos : 0 < 1 - ‖ζ‖ ^ 2 := sub_pos.mpr (by nlinarith [norm_nonneg ζ])
        rw [div_mul_div_comm, mul_one, ← sq, Real.sq_sqrt hsq_pos.le, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left
          (inv_anti₀ (sub_pos.mpr hζ') (by nlinarith [norm_nonneg ζ])) (norm_nonneg _)
    _ = ENNReal.ofReal ‖h‖ * ENNReal.ofReal (1 - ‖ζ‖)⁻¹ := ENNReal.ofReal_mul (norm_nonneg _)

private lemma summable_norm_example2DiskMoment {σ : ComplexMeasure ℂ}
    (hσ_int : IntegrableOn (fun ζ : ℂ ↦ (1 - ‖ζ‖)⁻¹) (Metric.ball (0 : ℂ) 1) σ.variation)
    (k : ℕ) : Summable fun m : ℕ ↦ ‖example2DiskMoment σ (m + k)‖ := by
  have hle_m : ∀ m : ℕ, ‖example2DiskMoment σ (m + k)‖ₑ ≤
      ∫⁻ ζ in Metric.ball (0 : ℂ) 1, ‖ζ‖ₑ ^ m ∂σ.variation := fun m ↦
    (enorm_setIntegral_ball_le σ _).trans <| lintegral_mono_ae <| by
      filter_upwards [ae_restrict_mem measurableSet_ball] with ζ hζ
      rw [eNorm_pow, ← ofReal_norm]
      exact pow_le_pow_of_le_one bot_le (ENNReal.ofReal_le_one.mpr (mem_ball0 hζ).le)
        (Nat.le_add_right m k)
  have hsum_le : ∑' m : ℕ, ‖example2DiskMoment σ (m + k)‖ₑ ≤
      ∫⁻ ζ in Metric.ball (0 : ℂ) 1, ENNReal.ofReal (1 - ‖ζ‖)⁻¹ ∂σ.variation := by
    calc ∑' m : ℕ, ‖example2DiskMoment σ (m + k)‖ₑ
        ≤ ∑' m : ℕ, ∫⁻ ζ in Metric.ball (0 : ℂ) 1, ‖ζ‖ₑ ^ m ∂σ.variation := tsum_le_tsum hle_m
      _ = ∫⁻ ζ in Metric.ball (0 : ℂ) 1, ∑' m : ℕ, ‖ζ‖ₑ ^ m ∂σ.variation := (lintegral_tsum
          fun m ↦ (continuous_norm.pow m).measurable.ennreal_ofReal.aemeasurable.congr
            (Eventually.of_forall fun ζ ↦ by simp [ofReal_norm])).symm
      _ = ∫⁻ ζ in Metric.ball (0 : ℂ) 1, ENNReal.ofReal (1 - ‖ζ‖)⁻¹ ∂σ.variation := by
          refine lintegral_congr_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_ball] with ζ hζ
          have hζ' := mem_ball0 hζ
          rw [← tsum_geometric_of_lt_one (norm_nonneg ζ) hζ',
            ENNReal.ofReal_tsum_of_nonneg (fun m ↦ pow_nonneg (norm_nonneg _) m)
              (summable_geometric_of_lt_one (norm_nonneg _) hζ')]
          exact tsum_congr fun m ↦ by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  exact NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp (by
    simpa only [eNorm_eq_nnNorm] using
      (lt_of_le_of_lt hsum_le (lintegral_ofReal_one_sub_inv_lt_top hσ_int)).ne))

private lemma aesm_diskFunction_div (h : HardySpace Circle) (z : Circle) (ν : Measure ℂ) :
    AEStronglyMeasurable (fun ζ ↦ circleDiskFunction h ζ / (1 - (z : ℂ) * ζ))
      (ν.restrict (Metric.ball (0 : ℂ) 1)) :=
  ContinuousOn.aestronglyMeasurable (ContinuousOn.div
    (analyticOnNhd_circleDiskFunction h).continuousOn
    (Continuous.continuousOn (by fun_prop : Continuous fun ζ : ℂ ↦ 1 - (z : ℂ) * ζ))
    fun _ hζ h0 ↦ one_sub_circle_mul_ne_zero z (mem_ball0 hζ) h0) measurableSet_ball

/-- Every analytic trigonometric polynomial `h ∈ hardyTrigSpan Circle` is uniformly bounded
on `Metric.ball 0 1`. -/
theorem exists_bound_circleDiskFunction_hardyTrigSpan {h : HardySpace Circle}
    (hh : h ∈ hardyTrigSpan Circle) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ζ ∈ Metric.ball (0 : ℂ) 1, ‖circleDiskFunction h ζ‖ ≤ C := by
  rw [hardyTrigSpan_def] at hh
  induction hh using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨χ, rfl⟩ := hx; obtain ⟨k, rfl⟩ := circlePosChar_surjective χ
    exact ⟨1, zero_le_one, fun ζ hζ ↦ by
      rw [circleDiskFunction_hardyBasis, norm_pow]; exact pow_le_one₀ (norm_nonneg _)
        (mem_ball0 hζ).le⟩
  | zero => exact ⟨0, le_rfl, fun _ _ ↦ by simp⟩
  | add x y _ _ ihx ihy =>
    rcases ihx with ⟨Cx, hCx, hx⟩; rcases ihy with ⟨Cy, hCy, hy⟩
    exact ⟨Cx + Cy, add_nonneg hCx hCy, fun ζ hζ ↦ by
      rw [circleDiskFunction_add x y (mem_ball0 hζ)]
      exact (norm_add_le _ _).trans (add_le_add (hx ζ hζ) (hy ζ hζ))⟩
  | smul c x _ ihx =>
    rcases ihx with ⟨Cx, hCx, hx⟩
    exact ⟨‖c‖ * Cx, mul_nonneg (norm_nonneg _) hCx, fun ζ hζ ↦ by
      rw [circleDiskFunction_smul, norm_mul]
      exact mul_le_mul_of_nonneg_left (hx ζ hζ) (norm_nonneg _)⟩

private lemma integrableOn_diskFunction_div_hardyTrigSpan {σ : ComplexMeasure ℂ}
    (hσ_int : IntegrableOn (fun ζ : ℂ ↦ (1 - ‖ζ‖)⁻¹) (Metric.ball (0 : ℂ) 1) σ.variation)
    {h : HardySpace Circle} (hh : h ∈ hardyTrigSpan Circle) (z : Circle) :
    σ.IntegrableOn (fun ζ ↦ circleDiskFunction h ζ / (1 - (z : ℂ) * ζ))
      (Metric.ball (0 : ℂ) 1) := by
  obtain ⟨C, hC, hbd⟩ := exists_bound_circleDiskFunction_hardyTrigSpan hh
  rw [VectorMeasure.IntegrableOn, VectorMeasure.Integrable,
    VectorMeasure.variation_restrict measurableSet_ball]
  refine Integrable.mono' (hσ_int.const_mul C) (aesm_diskFunction_div h z σ.variation) ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with ζ hζ
  have hζ' := mem_ball0 hζ
  rw [norm_div, ← div_eq_mul_inv]
  exact div_le_div₀ hC (hbd ζ hζ) (sub_pos.mpr hζ')
    (by simpa [norm_one, norm_mul, Circle.norm_coe] using norm_sub_norm_le (1 : ℂ) ((z : ℂ) * ζ))

private lemma gamma_hardyBasis_integral_rep_ae {σ : ComplexMeasure ℂ}
    (hσ_int : IntegrableOn (fun ζ : ℂ ↦ (1 - ‖ζ‖)⁻¹) (Metric.ball (0 : ℂ) 1) σ.variation)
    {Γ : HardySpace Circle →L[ℂ] HardySpace Circle}
    (hΓ : ∀ j k : ℕ,
      ⟪hardyBasis Circle (circlePosChar j), Γ (hardyBasis Circle (circlePosChar k))⟫_ℂ =
        example2DiskMoment σ (j + k)) (k : ℕ) :
    (Γ (hardyBasis Circle (circlePosChar k)) : Circle → ℂ) =ᵐ[TauCeti.haarProb Circle]
      fun z : Circle ↦ ∫ᵛ ζ in Metric.ball (0 : ℂ) 1,
        circleDiskFunction (hardyBasis Circle (circlePosChar k)) ζ / (1 - (z : ℂ) * ζ)
        ∂[ContinuousLinearMap.mul ℝ ℂ; σ] := by
  have hrepr : Γ (hardyBasis Circle (circlePosChar k)) =
      ∑' m : ℕ, example2DiskMoment σ (m + k) • hardyBasis Circle (circlePosChar m) := by
    have h0 := (hardyBasis Circle).hasSum_repr (Γ (hardyBasis Circle (circlePosChar k)))
    rw [← circlePosCharEquiv.hasSum_iff] at h0
    exact (h0.congr_fun fun m ↦ by
      dsimp only [Function.comp_apply]
      rw [circlePosCharEquiv_apply, HilbertBasis.repr_apply_apply, hΓ m k]).tsum_eq.symm
  refine ((hrepr ▸ coeFn_tsum_smul_hardyBasis
      (summable_norm_example2DiskMoment hσ_int k))).mono fun z hz ↦ ?_
  dsimp only at hz ⊢; rw [hz]
  let σb := σ.restrict (Metric.ball (0 : ℂ) 1)
  have hvar : σb.variation = σ.variation.restrict (Metric.ball (0 : ℂ) 1) :=
    VectorMeasure.variation_restrict measurableSet_ball
  have hdom : HasSum
      (fun m : ℕ ↦ ∫ᵛ ζ, (z : ℂ) ^ m * ζ ^ (m + k) ∂[ContinuousLinearMap.mul ℝ ℂ; σb])
      (∫ᵛ ζ, ζ ^ k / (1 - (z : ℂ) * ζ) ∂[ContinuousLinearMap.mul ℝ ℂ; σb]) := by
    refine VectorMeasure.hasSum_integral_of_dominated_convergence (fun m ζ ↦ ‖ζ‖ ^ m)
      (fun m ↦ (continuous_const.mul (continuous_id.pow (m + k))).aestronglyMeasurable)
      (fun m ↦ ?_) ?_ ?_ ?_
    · rw [hvar]; filter_upwards [ae_restrict_mem measurableSet_ball] with ζ hζ
      rw [norm_mul, norm_pow, Circle.norm_coe, one_pow, one_mul, norm_pow]
      exact pow_le_pow_of_le_one (norm_nonneg _) (mem_ball0 hζ).le (Nat.le_add_right m k)
    · rw [hvar]; filter_upwards [ae_restrict_mem measurableSet_ball] with ζ hζ
      exact summable_geometric_of_lt_one (norm_nonneg ζ) (mem_ball0 hζ)
    · rw [hvar]; exact hσ_int.congr_fun
        (fun ζ hζ ↦ (tsum_geometric_of_lt_one (norm_nonneg ζ) (mem_ball0 hζ)).symm)
        measurableSet_ball
    · rw [hvar]; filter_upwards [ae_restrict_mem measurableSet_ball] with ζ hζ
      have hlt : ‖(z : ℂ) * ζ‖ < 1 := by
        rw [norm_mul, Circle.norm_coe, one_mul]; exact mem_ball0 hζ
      have hhas := (hasSum_geometric_of_norm_lt_one hlt).mul_right (ζ ^ k)
      rw [← div_eq_inv_mul] at hhas
      exact hhas.congr_fun fun m ↦ by rw [mul_pow, mul_assoc, ← pow_add]
  rw [show (fun m : ℕ ↦ ∫ᵛ ζ, (z : ℂ) ^ m * ζ ^ (m + k) ∂[ContinuousLinearMap.mul ℝ ℂ; σb]) =
      fun m : ℕ ↦ example2DiskMoment σ (m + k) * (z : ℂ) ^ m from
    funext fun m ↦ by rw [VectorMeasure.integral_const_mul, mul_comm]; rfl] at hdom
  exact hdom.tsum_eq.trans <|
    VectorMeasure.setIntegral_congr_fun fun ζ _ ↦ by rw [circleDiskFunction_hardyBasis]

private lemma hardyTrigSpan_integral_rep_ae {σ : ComplexMeasure ℂ}
    (hσ_int : IntegrableOn (fun ζ : ℂ ↦ (1 - ‖ζ‖)⁻¹) (Metric.ball (0 : ℂ) 1) σ.variation)
    {Γ : HardySpace Circle →L[ℂ] HardySpace Circle}
    (hΓ : ∀ j k : ℕ,
      ⟪hardyBasis Circle (circlePosChar j), Γ (hardyBasis Circle (circlePosChar k))⟫_ℂ =
        example2DiskMoment σ (j + k))
    {h : HardySpace Circle} (hh : h ∈ hardyTrigSpan Circle) :
    (Γ h : Circle → ℂ) =ᵐ[TauCeti.haarProb Circle] fun z : Circle ↦
      ∫ᵛ ζ in Metric.ball (0 : ℂ) 1, circleDiskFunction h ζ / (1 - (z : ℂ) * ζ)
        ∂[ContinuousLinearMap.mul ℝ ℂ; σ] := by
  rw [hardyTrigSpan_def] at hh
  induction hh using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨χ, rfl⟩ := hx; obtain ⟨k, rfl⟩ := circlePosChar_surjective χ
    exact gamma_hardyBasis_integral_rep_ae hσ_int hΓ k
  | zero =>
    simp only [map_zero, ZeroMemClass.coe_zero, circleDiskFunction_zero, zero_div,
      VectorMeasure.integral_zero]; exact Lp.coeFn_zero ℂ 2 (TauCeti.haarProb Circle)
  | add x y hx hy ihx ihy =>
    filter_upwards [Lp.coeFn_add (Γ x : Lp ℂ 2 (TauCeti.haarProb Circle)) (Γ y), ihx, ihy]
      with z hcoe hzx hzy
    rw [map_add, Submodule.coe_add, hcoe, Pi.add_apply, hzx, hzy]
    refine (VectorMeasure.integral_add (B := ContinuousLinearMap.mul ℝ ℂ)
      (integrableOn_diskFunction_div_hardyTrigSpan hσ_int (by rw [hardyTrigSpan_def]; exact hx) z)
      (integrableOn_diskFunction_div_hardyTrigSpan hσ_int (by rw [hardyTrigSpan_def]; exact hy)
        z)).symm.trans (VectorMeasure.setIntegral_congr_fun fun ζ hζ ↦ ?_)
    rw [Pi.add_apply, circleDiskFunction_add x y (mem_ball0 hζ), add_div]
  | smul c x _ ihx =>
    filter_upwards [Lp.coeFn_smul c (Γ x : Lp ℂ 2 (TauCeti.haarProb Circle)), ihx]
      with z hcoe hzx
    rw [map_smul, SetLike.val_smul, hcoe, Pi.smul_apply, smul_eq_mul, hzx,
      ← VectorMeasure.integral_const_mul]
    exact VectorMeasure.setIntegral_congr_fun fun ζ _ ↦ by
      rw [circleDiskFunction_smul, mul_div_assoc]

/-- Whenever $\int_{\mathbb{D}} (1 - |\zeta|)^{-1}\,d|\sigma|(\zeta) < \infty$ and `Γ` has Hankel
matrix entries `example2DiskMoment σ (j + k)`, `Γ f` admits the pointwise Cauchy-type integral
representation `(Γ f)(z) = ∫_𝔻 f(ζ) / (1 - z ζ) dσ(ζ)` almost everywhere on `Circle`. -/
theorem example2_gamma_integral_rep_ae {σ : ComplexMeasure ℂ}
    (hσ_int : IntegrableOn (fun ζ : ℂ ↦ (1 - ‖ζ‖)⁻¹) (Metric.ball (0 : ℂ) 1) σ.variation)
    {Γ : HardySpace Circle →L[ℂ] HardySpace Circle}
    (hΓ : ∀ j k : ℕ,
      ⟪hardyBasis Circle (circlePosChar j), Γ (hardyBasis Circle (circlePosChar k))⟫_ℂ =
        example2DiskMoment σ (j + k))
    (f : HardySpace Circle) :
    (Γ f : Circle → ℂ) =ᵐ[TauCeti.haarProb Circle] fun z : Circle ↦
      ∫ᵛ ζ in Metric.ball (0 : ℂ) 1, circleDiskFunction f ζ / (1 - (z : ℂ) * ζ)
        ∂[ContinuousLinearMap.mul ℝ ℂ; σ] := by
  let μ := TauCeti.haarProb Circle
  have hdense : ∀ n : ℕ, ∃ q ∈ hardyTrigSpan Circle, ‖f - q‖ < (1 / 2 : ℝ) ^ n := fun n ↦ by
    obtain ⟨q, hq, hd⟩ := Metric.mem_closure_iff.mp
      ((dense_hardyTrigSpan Circle).closure_eq ▸ Set.mem_univ f) ((1 / 2 : ℝ) ^ n) (by positivity)
    exact ⟨q, hq, by simpa [dist_eq_norm] using hd⟩
  choose p hp_mem hp_norm using hdense
  let r : ℕ → HardySpace Circle := fun n ↦ f - p n
  let I : HardySpace Circle → Circle → ℝ≥0∞ := fun h z ↦
    ∫⁻ ζ in Metric.ball (0 : ℂ) 1, ‖circleDiskFunction h ζ / (1 - (z : ℂ) * ζ)‖ₑ ∂σ.variation
  let J : ℕ → Circle → ℝ≥0∞ := fun n z ↦ ‖(Γ (r n) : Circle → ℂ) z‖ₑ + I (r n) z
  have hJ_meas : ∀ n : ℕ, AEMeasurable (J n) μ := fun n ↦
    (Lp.aestronglyMeasurable (Γ (r n) : Lp ℂ 2 μ)).eNorm.add
      ((diskFunction_div_aemeasurable_prod (r n) σ).lintegral_prod_right')
  have hlt : ∫⁻ z : Circle, ∑' n : ℕ, J n z ∂μ < ⊤ := by
    have hsum_geo : ∑' n : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ n) < ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
        (summable_geometric_of_lt_one (by norm_num) (by norm_num))]
      exact ENNReal.ofReal_lt_top
    have hle_n : ∀ n : ℕ, ∫⁻ z : Circle, J n z ∂μ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ n) *
        (ENNReal.ofReal ‖Γ‖ +
          ∫⁻ ζ in Metric.ball (0 : ℂ) 1, ENNReal.ofReal (1 - ‖ζ‖)⁻¹ ∂σ.variation) := fun n ↦ by
      rw [lintegral_add_left' (Lp.aestronglyMeasurable (Γ (r n) : Lp ℂ 2 μ)).eNorm, mul_add]
      refine add_le_add ?_ ((lintegral_circle_lintegral_diskFunction_div_le (r n)).trans
        (mul_le_mul' (ENNReal.ofReal_le_ofReal (hp_norm n).le) le_rfl))
      refine (lintegral_enorm_lp_le_enorm _).trans ?_
      rw [← ofReal_norm, Submodule.norm_coe, mul_comm, ← ENNReal.ofReal_mul (norm_nonneg Γ)]
      exact ENNReal.ofReal_le_ofReal ((Γ.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hp_norm n).le (norm_nonneg Γ)))
    rw [lintegral_tsum hJ_meas]
    exact (tsum_le_tsum hle_n).trans_lt <| by
      rw [ENNReal.tsum_mul_right]
      exact ENNReal.mul_lt_top hsum_geo (ENNReal.add_lt_top.mpr
        ⟨ENNReal.ofReal_lt_top, lintegral_ofReal_one_sub_inv_lt_top hσ_int⟩)
  let G : HardySpace Circle → Circle → ℂ := fun h z ↦
    ∫ᵛ ζ in Metric.ball (0 : ℂ) 1, circleDiskFunction h ζ / (1 - (z : ℂ) * ζ)
      ∂[ContinuousLinearMap.mul ℝ ℂ; σ]
  have hsub_ae : ∀ n : ℕ,
      (Γ (r n) : Circle → ℂ) =ᵐ[μ] fun z ↦ (Γ f : Circle → ℂ) z - (Γ (p n) : Circle → ℂ) z :=
    fun n ↦ by
      have h1 := Lp.coeFn_sub (Γ f : Lp ℂ 2 μ) (Γ (p n) : Lp ℂ 2 μ)
      rw [← Submodule.coe_sub, ← map_sub] at h1; exact h1
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hJ_meas) hlt.ne,
    ae_all_iff.mpr fun n ↦ hardyTrigSpan_integral_rep_ae hσ_int hΓ (hp_mem n),
    ae_all_iff.mpr hsub_ae] with z hz_fin hz_rep hz_sub
  have hbound : ∀ n : ℕ, ‖(Γ f : Circle → ℂ) z - G f z‖ₑ ≤ J n z := fun n ↦ by
    have hr_int : σ.IntegrableOn (fun ζ ↦ circleDiskFunction (r n) ζ / (1 - (z : ℂ) * ζ))
        (Metric.ball (0 : ℂ) 1) := by
      rw [VectorMeasure.IntegrableOn, VectorMeasure.Integrable,
        VectorMeasure.variation_restrict measurableSet_ball]
      exact ⟨aesm_diskFunction_div (r n) z σ.variation,
        (le_add_self.trans (le_tsum (fun k ↦ J k z) n)).trans_lt hz_fin⟩
    have hf_eq : G f z = G (p n) z + G (r n) z := by
      refine Eq.trans (VectorMeasure.setIntegral_congr_fun fun ζ hζ ↦ ?_)
        (VectorMeasure.integral_add (B := ContinuousLinearMap.mul ℝ ℂ)
          (integrableOn_diskFunction_div_hardyTrigSpan hσ_int (hp_mem n) z) hr_int)
      conv_lhs => rw [← show p n + r n = f by simp [r]]
      rw [Pi.add_apply, circleDiskFunction_add _ _ (mem_ball0 hζ), add_div]
    rw [show (Γ f : Circle → ℂ) z - G f z = (Γ (r n) : Circle → ℂ) z - G (r n) z by
      rw [hf_eq, hz_sub n, hz_rep n]; ring, ← ofReal_norm]
    refine (ENNReal.ofReal_le_ofReal (norm_sub_le _ _)).trans ?_
    rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _), ofReal_norm, ofReal_norm]
    exact add_le_add le_rfl (enorm_setIntegral_ball_le σ _)
  by_contra hc
  have htop : (⊤ : ℝ≥0∞) ≤ ∑' n : ℕ, J n z := by
    rw [← ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ) (eNorm_ne_zero.mpr (sub_ne_zero.mpr hc))]
    exact tsum_le_tsum hbound
  exact not_lt_of_ge htop hz_fin

/-- `circleDiskFunction` commutes with `translateHardy Circle qCircle` as rotation of the
argument by `qCircle`. -/
theorem circleDiskFunction_translateHardy (qCircle : Circle) (f : HardySpace Circle) (w : ℂ) :
    circleDiskFunction (translateHardy Circle qCircle f) w =
      circleDiskFunction f ((qCircle : ℂ) * w) := by
  rw [circleDiskFunction_eq_tsum, circleDiskFunction_eq_tsum]
  refine tsum_congr fun n ↦ ?_
  have hinner : ⟪hardyBasis Circle (circlePosChar n), translateHardy Circle qCircle f⟫_ℂ =
      (qCircle : ℂ) ^ n * ⟪hardyBasis Circle (circlePosChar n), f⟫_ℂ := by
    calc ⟪hardyBasis Circle (circlePosChar n), translateHardy Circle qCircle f⟫_ℂ
        = ⟪(translateHardy Circle qCircle).symm (hardyBasis Circle (circlePosChar n)), f⟫_ℂ := by
          conv_lhs => rw [← (translateHardy Circle qCircle).apply_symm_apply
            (hardyBasis Circle (circlePosChar n))]
          exact (translateHardy Circle qCircle).inner_map_map _ _
      _ = (qCircle : ℂ) ^ n * ⟪hardyBasis Circle (circlePosChar n), f⟫_ℂ := by
          rw [translateHardy_symm_hardyBasis]
          exact (inner_smul_left (𝕜 := ℂ) (hardyBasis Circle (circlePosChar n)) f
            (star ((qCircle : ℂ) ^ n))).trans (by rw [starRingEnd_apply, star_star])
  rw [hinner, mul_pow, mul_assoc]; ring

/-- Under $\int_{\mathbb{D}} (1 - |\zeta|)^{-1}\,d|\sigma|(\zeta) < \infty$, the Hankel operator
`H := J ∘L Γ` admits the pointwise Cauchy-type integral representation
`(H f)(z) = ∫_𝔻 f(ζ) / (z - ζ) dσ(ζ)` almost everywhere on `Circle`. -/
theorem example2_hankel_integral_rep_ae {σ : ComplexMeasure ℂ}
    (hσ_int : IntegrableOn (fun ζ : ℂ ↦ (1 - ‖ζ‖)⁻¹) (Metric.ball (0 : ℂ) 1) σ.variation)
    {Γ : HardySpace Circle →L[ℂ] HardySpace Circle}
    (hΓ : ∀ j k : ℕ,
      ⟪hardyBasis Circle (circlePosChar j), Γ (hardyBasis Circle (circlePosChar k))⟫_ℂ =
        example2DiskMoment σ (j + k))
    (f : HardySpace Circle) :
    (example2HankelFromGamma Γ f : Circle → ℂ) =ᵐ[TauCeti.haarProb Circle] fun z : Circle ↦
      ∫ᵛ ζ in Metric.ball (0 : ℂ) 1, circleDiskFunction f ζ / ((z : ℂ) - ζ)
        ∂[ContinuousLinearMap.mul ℝ ℂ; σ] := by
  have hcomp :=
    (Measure.measurePreserving_inv (TauCeti.haarProb Circle)).quasiMeasurePreserving.ae_eq_comp
      (example2_gamma_integral_rep_ae hσ_int hΓ f)
  have hflip : (example2HankelFromGamma Γ f : Circle → ℂ) =ᵐ[TauCeti.haarProb Circle]
      fun z : Circle ↦ star (z : ℂ) * (Γ f : Circle → ℂ) z⁻¹ := by
    rw [example2HankelFromGamma_apply, coe_circleFlip_symm]
    exact coeFn_circleFlipL2 (Γ f : Lp ℂ 2 (TauCeti.haarProb Circle))
  filter_upwards [hflip, hcomp] with z hz_flip hz_inv
  dsimp only [Function.comp_apply] at hz_inv
  rw [hz_flip, hz_inv, Complex.star_def, ← Circle.coe_inv_eq_conj, Circle.coe_inv,
    ← VectorMeasure.integral_const_mul]
  exact VectorMeasure.setIntegral_congr_fun fun ζ _ ↦ by
    have hz0 : (z : ℂ) ≠ 0 := Circle.coe_ne_zero z; field_simp [hz0]

/-- Under $\int_{\mathbb{D}} (1 - |\zeta|)^{-1}\,d|\sigma|(\zeta) < \infty$, the $\mu_q$-Hankel
operator `A := H ∘L U_q = J ∘L Γ ∘L U_q` admits the pointwise integral representation
`(A f)(z) = ∫_𝔻 f(q ζ) / (z - ζ) dσ(ζ)` almost everywhere on `Circle`. -/
theorem example2_op_integral_rep_ae (qCircle : Circle) {σ : ComplexMeasure ℂ}
    (hσ_int : IntegrableOn (fun ζ : ℂ ↦ (1 - ‖ζ‖)⁻¹) (Metric.ball (0 : ℂ) 1) σ.variation)
    {Γ : HardySpace Circle →L[ℂ] HardySpace Circle}
    (hΓ : ∀ j k : ℕ,
      ⟪hardyBasis Circle (circlePosChar j), Γ (hardyBasis Circle (circlePosChar k))⟫_ℂ =
        example2DiskMoment σ (j + k))
    (f : HardySpace Circle) :
    (example2OpFromGamma qCircle Γ f : Circle → ℂ) =ᵐ[TauCeti.haarProb Circle] fun z : Circle ↦
      ∫ᵛ ζ in Metric.ball (0 : ℂ) 1, circleDiskFunction f ((qCircle : ℂ) * ζ) / ((z : ℂ) - ζ)
        ∂[ContinuousLinearMap.mul ℝ ℂ; σ] := by
  filter_upwards [example2_hankel_integral_rep_ae hσ_int hΓ
    (translateHardy Circle qCircle f)] with z hz
  change (example2HankelFromGamma Γ (translateHardy Circle qCircle f) : Circle → ℂ) z = _
  rw [hz]
  exact VectorMeasure.setIntegral_congr_fun fun ζ _ ↦ by rw [circleDiskFunction_translateHardy]

end IntegralRepresentation


end Papers.arxiv_2208_06215

end

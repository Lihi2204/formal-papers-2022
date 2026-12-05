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

public import PaperLib.Analysis.OperatorIdeal.NuclearTraceClass
public import PaperLib.Topology.LocallyCompactGroupLie.HilbertSchmidt
public import Mathlib.MeasureTheory.Measure.Complex
public import Papers.arxiv_2208_06215.Boundedness
public import Papers.arxiv_2208_06215.CircleBridge
public import Papers.arxiv_2208_06215.NonUnimodularSubcritical
public import TauCeti.MeasureTheory.VectorMeasure.ScalarIntegral

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.VectorMeasure.SetIntegral
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Basic
import TauCeti.MeasureTheory.VectorMeasure.Variation.Basic

/-!
# Example 1: Integral $\mu$-Hankel Operators on the Circle (`arXiv:2208.06215v1`, Section 3.5)

Formalization of Example 1 (`main.tex:525-635`) on `Circle` under
standard Lean axioms for `q : ℂ` (`‖q‖ < 1`) and a complex Borel measure `σ` with
`∫ (1 - ‖ζ‖)⁻¹ d|σ|(ζ) < ∞` on `Metric.ball (0 : ℂ) 1`: `conjComplexMeasure`, `diskMoment`,
`example1OpA`, `example1Phi` (& Case-1 erratum), `example1JA` & `operatorTrace_example1JA`, and
`example1AdjointB + example1AdjointC = example1OpA.adjoint` (& Hilbert–Schmidt & Case-1 erratum).
-/

public section

noncomputable section

namespace Papers.arxiv_2208_06215

open CompactAbelianHardy MeasureTheory InnerProductSpace Filter Metric Set
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal Papers.arxiv_2208_06215

/-! ### 1. Conjugate Complex Measure and Disk Moments -/

section MomentsAndConjugate

/-- Complex-conjugate measure `conjComplexMeasure σ` pushed forward via `Complex.conjCLE`. -/
def conjComplexMeasure (σ : ComplexMeasure ℂ) : ComplexMeasure ℂ :=
  VectorMeasure.mapRangeL (Complex.conjCLE : ℂ →L[ℝ] ℂ) σ

/-- Definitional unfolding of `conjComplexMeasure`. -/
theorem conjComplexMeasure_def (σ : ComplexMeasure ℂ) :
    conjComplexMeasure σ = VectorMeasure.mapRangeL (Complex.conjCLE : ℂ →L[ℝ] ℂ) σ := by rfl

/-- Evaluation of `conjComplexMeasure σ` on a set `s`. -/
@[simp] theorem conjComplexMeasure_apply (σ : ComplexMeasure ℂ) (s : Set ℂ) :
    conjComplexMeasure σ s = star (σ s) := by rfl

/-- `conjComplexMeasure` is an involution on `ComplexMeasure ℂ`. -/
@[simp] theorem conjComplexMeasure_conjComplexMeasure (σ : ComplexMeasure ℂ) :
    conjComplexMeasure (conjComplexMeasure σ) = σ := by ext s _; simp

/-- `conjComplexMeasure` commutes with `VectorMeasure.restrict`. -/
theorem conjComplexMeasure_restrict (σ : ComplexMeasure ℂ) (s : Set ℂ) :
    (conjComplexMeasure σ).restrict s = conjComplexMeasure (σ.restrict s) := by
  ext t ht; by_cases hs : MeasurableSet s
  · simp [VectorMeasure.restrict_apply _ hs ht]
  · simp [VectorMeasure.restrict_not_measurable _ hs]

/-- The variation of `conjComplexMeasure σ` is bounded by `σ.variation`. -/
theorem variation_conjComplexMeasure_le (σ : ComplexMeasure ℂ) :
    (conjComplexMeasure σ).variation ≤ σ.variation := by
  refine (VectorMeasure.variation_mapRangeL_le _ σ).trans (Measure.le_intro fun s _ _ ↦ ?_)
  rw [Measure.coe_nnreal_smul_apply]
  exact mul_le_of_le_one_left' <| ENNReal.coe_le_coe.mpr <| NNReal.coe_le_coe.mp <|
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ ↦ by simp

/-- The variation of `conjComplexMeasure σ` equals `σ.variation`. -/
@[simp] theorem variation_conjComplexMeasure (σ : ComplexMeasure ℂ) :
    (conjComplexMeasure σ).variation = σ.variation :=
  le_antisymm (variation_conjComplexMeasure_le σ)
    (by simpa only [conjComplexMeasure_conjComplexMeasure] using
      variation_conjComplexMeasure_le (conjComplexMeasure σ))

/-- Complex conjugation commutes with vector-measure set integration up to conjugating `σ`. -/
theorem star_setIntegral_eq_setIntegral_conjComplexMeasure
    (σ : ComplexMeasure ℂ) (f : ℂ → ℂ) (s : Set ℂ) :
    star (∫ᵛ ζ in s, f ζ ∂[ContinuousLinearMap.mul ℝ ℂ; σ]) =
      ∫ᵛ ζ in s, star (f ζ) ∂[ContinuousLinearMap.mul ℝ ℂ; conjComplexMeasure σ] := by
  rw [conjComplexMeasure_restrict]
  by_cases hg : (σ.restrict s).Integrable f
  · have hgs : (σ.restrict s).Integrable (fun ζ ↦ star (f ζ)) := by
      simpa [VectorMeasure.Integrable] using (Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp hg
    simpa [conjComplexMeasure_def, Complex.conjCLE_apply] using
      VectorMeasure.map_integral_comp_eq_integral_mapRangeL (σ.restrict s) hgs
        (Complex.conjCLE : ℂ →L[ℝ] ℂ) (Complex.conjCLE : ℂ →L[ℝ] ℂ)
        (Complex.conjCLE : ℂ →L[ℝ] ℂ) (B := ContinuousLinearMap.mul ℝ ℂ)
        (B' := ContinuousLinearMap.mul ℝ ℂ) fun x y ↦ by
          change star (star x * y) = x * star y; rw [star_mul, star_star, mul_comm]
  · have hgs : ¬(conjComplexMeasure (σ.restrict s)).Integrable (fun ζ ↦ star (f ζ)) := fun h ↦
      hg (by
        rw [VectorMeasure.Integrable, variation_conjComplexMeasure] at h
        simpa [VectorMeasure.Integrable] using (Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp h)
    rw [VectorMeasure.integral_undef hg, VectorMeasure.integral_undef hgs, star_zero]

/-- Integrating against `conjComplexMeasure σ` conjugates the integral of `star ∘ f`. -/
theorem setIntegral_conjComplexMeasure (σ : ComplexMeasure ℂ) (f : ℂ → ℂ) (s : Set ℂ) :
    ∫ᵛ ζ in s, f ζ ∂[ContinuousLinearMap.mul ℝ ℂ; conjComplexMeasure σ] =
      star (∫ᵛ ζ in s, star (f ζ) ∂[ContinuousLinearMap.mul ℝ ℂ; σ]) := by
  simpa only [star_star] using
    (star_setIntegral_eq_setIntegral_conjComplexMeasure σ (fun ζ ↦ star (f ζ)) s).symm

/-- Conjugating a complex Dirac measure conjugates its weight. -/
@[simp] theorem conjComplexMeasure_dirac (a c : ℂ) :
    conjComplexMeasure (VectorMeasure.dirac a c) = VectorMeasure.dirac a (star c) := by
  classical
  ext s hs; rw [conjComplexMeasure_apply]; by_cases ha : a ∈ s <;> simp [hs, ha]

/-- The `n`-th moment `∫ ζ in ball 0 1, ζ ^ n dσ(ζ)` on the unit disk. -/
def diskMoment (σ : ComplexMeasure ℂ) (n : ℕ) : ℂ :=
  ∫ᵛ ζ in Metric.ball (0 : ℂ) 1, ζ ^ n ∂[ContinuousLinearMap.mul ℝ ℂ; σ]

/-- Definitional unfolding of `diskMoment`. -/
theorem diskMoment_def (σ : ComplexMeasure ℂ) (n : ℕ) :
    diskMoment σ n =
      ∫ᵛ ζ in Metric.ball (0 : ℂ) 1, ζ ^ n ∂[ContinuousLinearMap.mul ℝ ℂ; σ] := by rfl

private lemma opNorm_mul_le_one : ‖ContinuousLinearMap.mul ℝ ℂ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ ↦
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun _ ↦ by
      simpa only [one_mul, ContinuousLinearMap.mul_apply'] using norm_mul_le _ _

/-- Absolute summability of `diskMoment σ` under `hσ_int`. -/
theorem summable_norm_diskMoment {σ : ComplexMeasure ℂ}
    (hσ_int : IntegrableOn (fun ζ : ℂ ↦ (1 - ‖ζ‖)⁻¹) (Metric.ball (0 : ℂ) 1) σ.variation) :
    Summable fun n : ℕ ↦ ‖diskMoment σ n‖ := by
  have hint (n : ℕ) : IntegrableOn (fun ζ : ℂ ↦ ‖ζ‖ ^ n) (ball (0 : ℂ) 1) σ.variation :=
    Integrable.of_bound ((continuous_norm.pow n).aestronglyMeasurable) 1 <| by
      filter_upwards [ae_restrict_mem measurableSet_ball] with ζ hζ
      simpa [Real.norm_of_nonneg (pow_nonneg (norm_nonneg ζ) n)] using
        pow_le_one₀ (norm_nonneg ζ) (mem_ball_zero_iff.mp hζ).le
  have hnorm (n : ℕ) : ‖diskMoment σ n‖ ≤ ∫ ζ in ball (0 : ℂ) 1, ‖ζ‖ ^ n ∂σ.variation := by
    have hle := VectorMeasure.norm_integral_le_integral_norm (μ := σ.restrict (ball (0 : ℂ) 1))
      (B := ContinuousLinearMap.mul ℝ ℂ) (f := fun ζ : ℂ ↦ ζ ^ n)
    rw [VectorMeasure.variation_restrict measurableSet_ball] at hle
    exact hle.trans <| (mul_le_mul_of_nonneg_right opNorm_mul_le_one
      (integral_nonneg fun _ ↦ norm_nonneg _)).trans_eq <| by simp only [one_mul, norm_pow]
  refine summable_of_sum_range_le (c := ∫ ζ in ball (0 : ℂ) 1, (1 - ‖ζ‖)⁻¹ ∂σ.variation)
    (fun _ ↦ norm_nonneg _) fun N ↦ ((Finset.sum_le_sum fun n _ ↦ hnorm n).trans_eq
      (integral_finsetSum _ fun n _ ↦ hint n).symm).trans <|
      integral_mono_ae (integrable_finsetSum _ fun n _ ↦ hint n) hσ_int ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with ζ hζ
  have hζ1 : ‖ζ‖ < 1 := mem_ball_zero_iff.mp hζ
  exact ((summable_geometric_of_lt_one (norm_nonneg ζ) hζ1).sum_le_tsum _ fun _ _ ↦
    pow_nonneg (norm_nonneg ζ) _).trans_eq (tsum_geometric_of_lt_one (norm_nonneg ζ) hζ1)

private lemma memℓp_two_iff {ι : Type*} (f : ι → ℂ) :
    Memℓp f 2 ↔ Summable fun i : ι ↦ ‖f i‖ ^ 2 := by
  simp only [memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal), ENNReal.toReal_ofNat,
    Real.rpow_two]

/-- Square-summability (`Memℓp ... 2`) of `diskMoment σ`. -/
theorem memℓp_diskMoment {σ : ComplexMeasure ℂ}
    (hσ_int : IntegrableOn (fun ζ : ℂ ↦ (1 - ‖ζ‖)⁻¹) (Metric.ball (0 : ℂ) 1) σ.variation) :
    Memℓp (diskMoment σ) 2 :=
  have hs := summable_norm_diskMoment hσ_int
  (memℓp_two_iff _).mpr <| Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ by
    rw [sq, mul_comm]; exact mul_le_mul_of_nonneg_right
      (hs.le_tsum n fun _ _ ↦ norm_nonneg _) (norm_nonneg _)) (hs.mul_left _)

/-- Generalized semicharacter `μ(χ_k) = q ^ k` on `positiveCone Circle`. -/
def example1Mu (q : ℂ) (χ : positiveCone Circle) : ℂ := q ^ (circlePosCharEquiv.symm χ)

/-- Definitional unfolding of `example1Mu`. -/
theorem example1Mu_def (q : ℂ) (χ : positiveCone Circle) :
    example1Mu q χ = q ^ (circlePosCharEquiv.symm χ) := by rfl

/-- Evaluation of `example1Mu q` on `circlePosChar k`. -/
@[simp] theorem example1Mu_circlePosChar (q : ℂ) (k : ℕ) :
    example1Mu q (circlePosChar k) = q ^ k := by
  rw [example1Mu_def, ← circlePosCharEquiv_apply k, Equiv.symm_apply_apply]

private lemma circlePosChar_add (m n : ℕ) :
    circlePosChar (m + n) = circlePosChar m * circlePosChar n :=
  Subtype.ext (PontryaginDual.ext fun _ ↦ by simp [PontryaginDual.zpowHom_apply])
private lemma circleStrictChar_add_pos (k j : ℕ) :
    posConeMulStrict (circlePosChar k) (circleStrictChar j) = circleStrictChar (k + j) :=
  Subtype.ext (PontryaginDual.ext fun _ ↦ by
    simp only [coe_posConeMulStrict, PontryaginDual.mul_apply, coe_circlePosChar,
      coe_circleStrictChar, PontryaginDual.zpowHom_apply, ← zpow_add]; congr 1)
private lemma posCharOfLeast_circle_eq :
    posCharOfLeast zpowHom_one_isLeast_strictPosCone = circlePosChar 1 :=
  Subtype.ext (by simp [posCharOfLeast_def, circlePosChar_def])
private lemma posCharOfLeast_circle_pow (n : ℕ) :
    posCharOfLeast zpowHom_one_isLeast_strictPosCone ^ n = circlePosChar n := by
  induction n with
  | zero => exact Subtype.ext (by simp)
  | succ n ih => rw [pow_succ, ih, posCharOfLeast_circle_eq, ← circlePosChar_add]

/-- `example1Mu q` is a generalized semicharacter on `positiveCone Circle`. -/
theorem isSemiCharacter_example1Mu (q : ℂ) : IsSemiCharacter (example1Mu q) := by
  refine (isSemiCharacter_iff _).mpr ⟨?_, fun χ ψ ↦ ?_⟩
  · rw [show (1 : positiveCone Circle) = circlePosChar 0 from Subtype.ext (by simp),
      example1Mu_circlePosChar, pow_zero]
  · obtain ⟨m, rfl⟩ := circlePosChar_surjective χ; obtain ⟨n, rfl⟩ := circlePosChar_surjective ψ
    simp only [← circlePosChar_add, example1Mu_circlePosChar, pow_add]

/-- `example1Mu q` belongs to `ℓ^2(positiveCone Circle)` when `‖q‖ < 1`. -/
theorem memℓp_example1Mu {q : ℂ} (hq1 : ‖q‖ < 1) : Memℓp (example1Mu q) 2 :=
  (memℓp_two_iff _).mpr <| (circlePosCharEquiv.summable_iff).mp <|
    (summable_geometric_of_lt_one (sq_nonneg _) (by nlinarith [norm_nonneg q])).congr fun n ↦ by
      simp only [Function.comp_apply, circlePosCharEquiv_apply, example1Mu_circlePosChar]
      rw [norm_pow, ← pow_mul, ← pow_mul, mul_comm]

private lemma lp_norm_sq_eq_tsum {ι : Type*} (f : ι → ℂ) (hf : Memℓp f 2) :
    ‖(⟨f, hf⟩ : lp (fun _ : ι ↦ ℂ) 2)‖ ^ 2 = ∑' i : ι, ‖f i‖ ^ 2 := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    lp.norm_rpow_eq_tsum (p := 2) (by simp) (⟨f, hf⟩ : lp (fun _ : ι ↦ ℂ) 2)

/-- The `ℓ^2` norm of `example1Mu q` equals `(Real.sqrt (1 - ‖q‖ ^ 2))⁻¹`. -/
theorem norm_lp_example1Mu {q : ℂ} (hq1 : ‖q‖ < 1)
    (hμ2 : Memℓp (example1Mu q) 2 := memℓp_example1Mu hq1) :
    ‖(⟨example1Mu q, hμ2⟩ : lp (fun _ : positiveCone Circle ↦ ℂ) 2)‖ =
      (Real.sqrt (1 - ‖q‖ ^ 2))⁻¹ := by
  have hts : (∑' χ : positiveCone Circle, ‖example1Mu q χ‖ ^ 2) = (1 - ‖q‖ ^ 2)⁻¹ := by
    rw [← circlePosCharEquiv.tsum_eq]; simp_rw [circlePosCharEquiv_apply,
      example1Mu_circlePosChar, norm_pow, ← pow_mul, mul_comm _ 2, pow_mul]
    exact tsum_geometric_of_lt_one (sq_nonneg _) (by nlinarith [norm_nonneg q])
  have h := congrArg Real.sqrt (hts ▸ lp_norm_sq_eq_tsum (example1Mu q) hμ2)
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_inv] at h

/-- Hankel symbol `example1Symbol σ` mapping `circleStrictChar j` to `diskMoment σ j`. -/
def example1Symbol (σ : ComplexMeasure ℂ) (ξ : {ξ : PontryaginDual Circle // 1 < ξ}) : ℂ :=
  diskMoment σ (circleStrictCharEquiv.symm ξ)

/-- Definitional unfolding of `example1Symbol`. -/
theorem example1Symbol_def (σ : ComplexMeasure ℂ) (ξ : {ξ : PontryaginDual Circle // 1 < ξ}) :
    example1Symbol σ ξ = diskMoment σ (circleStrictCharEquiv.symm ξ) := by rfl

/-- Evaluation of `example1Symbol σ` on `circleStrictChar j`. -/
@[simp] theorem example1Symbol_circleStrictChar (σ : ComplexMeasure ℂ) (j : ℕ) :
    example1Symbol σ (circleStrictChar j) = diskMoment σ j := by
  rw [example1Symbol_def, ← circleStrictCharEquiv_apply j, Equiv.symm_apply_apply]

/-- `example1Symbol σ` belongs to `ℓ^2` under `hσ_int`. -/
theorem memℓp_example1Symbol {σ : ComplexMeasure ℂ}
    (hσ_int : IntegrableOn (fun ζ : ℂ ↦ (1 - ‖ζ‖)⁻¹) (Metric.ball (0 : ℂ) 1) σ.variation) :
    Memℓp (example1Symbol σ) 2 :=
  (memℓp_two_iff _).mpr <| (circleStrictCharEquiv.summable_iff).mp <| by
    simpa only [Function.comp_def, circleStrictCharEquiv_apply,
      example1Symbol_circleStrictChar] using (memℓp_two_iff _).mp (memℓp_diskMoment hσ_int)

/-- The `ℓ^2` norm of `example1Symbol σ` equals that of `diskMoment σ`. -/
theorem norm_lp_example1Symbol {σ : ComplexMeasure ℂ}
    (hσ_int : IntegrableOn (fun ζ : ℂ ↦ (1 - ‖ζ‖)⁻¹) (Metric.ball (0 : ℂ) 1) σ.variation)
    (ha : Memℓp (example1Symbol σ) 2 := memℓp_example1Symbol hσ_int) :
    ‖(⟨example1Symbol σ, ha⟩ : lp (fun _ : {ξ : PontryaginDual Circle // 1 < ξ} ↦ ℂ) 2)‖ =
      ‖(⟨diskMoment σ, memℓp_diskMoment hσ_int⟩ : lp (fun _ : ℕ ↦ ℂ) 2)‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| (lp_norm_sq_eq_tsum _ ha).trans ?_
  rw [← circleStrictCharEquiv.tsum_eq]
  simp only [circleStrictCharEquiv_apply, example1Symbol_circleStrictChar]
  exact (lp_norm_sq_eq_tsum _ _).symm

end MomentsAndConjugate

/-! ### 2. Private Geometric-Series, Dominated-Convergence, and Operator Helpers -/

section PrivateHelpers

private lemma circle_mul_star (z : Circle) : (z : ℂ) * star (z : ℂ) = 1 := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe]; norm_num
private lemma inv_circle_sub_eq (z : Circle) (ζ : ℂ) :
    ((z : ℂ) - ζ)⁻¹ = star (z : ℂ) * (1 - star (z : ℂ) * ζ)⁻¹ := by
  rw [show (z : ℂ) - ζ = (z : ℂ) * (1 - star (z : ℂ) * ζ) by
    rw [mul_sub, mul_one, ← mul_assoc, circle_mul_star, one_mul],
    mul_inv, inv_eq_of_mul_eq_one_right (circle_mul_star z), mul_comm]
private lemma circle_sub_ne_zero (z : Circle) {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) 1) :
    (z : ℂ) - ζ ≠ 0 := norm_ne_zero_iff.mp ((sub_pos.mpr (mem_ball_zero_iff.mp hζ)).trans_le <| by
  simpa [Circle.norm_coe] using norm_sub_norm_le (z : ℂ) ζ).ne'
private lemma one_sub_star_mul_ne_zero {w : ℂ} (hw : ‖w‖ ≤ 1) {ζ : ℂ}
    (hζ : ζ ∈ ball (0 : ℂ) 1) : 1 - w * ζ ≠ 0 := fun heq ↦ by
  have h1 := congrArg norm (sub_eq_zero.mp heq); rw [norm_one, norm_mul] at h1
  exact ((mul_le_of_le_one_left (norm_nonneg ζ) hw).trans_lt (mem_ball_zero_iff.mp hζ)).ne' h1
private lemma inv_sqrt_one_sub_sq_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (Real.sqrt (1 - r ^ 2))⁻¹ ≤ (1 - r)⁻¹ :=
  inv_anti₀ (sub_pos.mpr hr1) (Real.le_sqrt_of_sq_le (by nlinarith))
private lemma norm_mul_ball_le {q ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) 1) : ‖q * ζ‖ ≤ ‖q‖ := by
  simpa [norm_mul] using mul_le_of_le_one_right (norm_nonneg q) (mem_ball_zero_iff.mp hζ).le
private lemma norm_circleDiskFunction_div_circle_sub_le {q : ℂ} (hq1 : ‖q‖ < 1)
    (f : HardySpace Circle) (z : Circle) {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) 1) :
    ‖circleDiskFunction f (q * ζ) / ((z : ℂ) - ζ)‖ ≤
      (‖f‖ / Real.sqrt (1 - ‖q‖ ^ 2)) * (1 - ‖ζ‖)⁻¹ := by
  have h1 : ‖circleDiskFunction f (q * ζ)‖ ≤ ‖f‖ / Real.sqrt (1 - ‖q‖ ^ 2) :=
    (norm_circleDiskFunction_le f ((norm_mul_ball_le (q := q) hζ).trans_lt hq1)).trans
      (div_le_div_of_nonneg_left (norm_nonneg f) (Real.sqrt_pos.mpr (by nlinarith [norm_nonneg q]))
        (Real.sqrt_le_sqrt
          (by nlinarith [norm_mul_ball_le (q := q) hζ, norm_nonneg (q * ζ), norm_nonneg q])))
  rw [div_eq_mul_inv, norm_mul, norm_inv]
  exact mul_le_mul h1 (inv_anti₀ (sub_pos.mpr (mem_ball_zero_iff.mp hζ))
    (by simpa [Circle.norm_coe] using norm_sub_norm_le (z : ℂ) ζ)) (by positivity) (by positivity)
private lemma vm_integrable_ball {μ : ComplexMeasure ℂ} {g : ℂ → ℂ}
    (hg : Integrable g (μ.variation.restrict (ball (0 : ℂ) 1))) :
    (μ.restrict (ball (0 : ℂ) 1)).Integrable g := by
  simpa [VectorMeasure.Integrable, VectorMeasure.variation_restrict measurableSet_ball] using hg
private lemma integrable_ball_of_continuousOn_bound {μ : Measure ℂ} {f : ℂ → ℂ} {B : ℂ → ℝ}
    (hB : IntegrableOn B (ball (0 : ℂ) 1) μ) (hf : ContinuousOn f (ball (0 : ℂ) 1))
    (hbd : ∀ ζ ∈ ball (0 : ℂ) 1, ‖f ζ‖ ≤ B ζ) : Integrable f (μ.restrict (ball (0 : ℂ) 1)) :=
  hB.mono' (hf.aestronglyMeasurable measurableSet_ball) <|
    by filter_upwards [ae_restrict_mem measurableSet_ball] with ζ hζ; exact hbd ζ hζ
private def mkBallIntegralCont (μ : ComplexMeasure ℂ) (K : Circle → ℂ → ℂ) (B : ℂ → ℝ)
    (hB : IntegrableOn B (ball (0 : ℂ) 1) μ.variation)
    (hK_meas : ∀ z, AEStronglyMeasurable (K z) (μ.variation.restrict (ball (0 : ℂ) 1)))
    (hK_bd : ∀ z, ∀ ζ ∈ ball (0 : ℂ) 1, ‖K z ζ‖ ≤ B ζ)
    (hK_cont : ∀ ζ ∈ ball (0 : ℂ) 1, Continuous fun z ↦ K z ζ) : C(Circle, ℂ) where
  toFun z := ∫ᵛ ζ in ball (0 : ℂ) 1, K z ζ ∂[ContinuousLinearMap.mul ℝ ℂ; μ]
  continuous_toFun := by
    refine VectorMeasure.continuous_of_dominated (μ := μ.restrict (ball (0 : ℂ) 1))
      (B := ContinuousLinearMap.mul ℝ ℂ) (bound := B)
      (fun z ↦ ?_) (fun z ↦ ?_) ?_ ?_ <;> rw [VectorMeasure.variation_restrict measurableSet_ball]
    exacts [hK_meas z, by filter_upwards [ae_restrict_mem measurableSet_ball]; exact hK_bd z,
      hB, by filter_upwards [ae_restrict_mem measurableSet_ball]; exact hK_cont]
private lemma norm_mkBallIntegral_le (μ : ComplexMeasure ℂ) (K : ℂ → ℂ) (B : ℂ → ℝ) {C : ℝ}
    (hB : IntegrableOn B (ball (0 : ℂ) 1) μ.variation)
    (hK_int : Integrable K (μ.variation.restrict (ball (0 : ℂ) 1)))
    (hK_bd : ∀ ζ ∈ ball (0 : ℂ) 1, ‖K ζ‖ ≤ C * B ζ) :
    ‖∫ᵛ ζ in ball (0 : ℂ) 1, K ζ ∂[ContinuousLinearMap.mul ℝ ℂ; μ]‖ ≤
      C * ∫ ζ in ball (0 : ℂ) 1, B ζ ∂μ.variation := by
  have hle := VectorMeasure.norm_integral_le_integral_norm
    (μ := μ.restrict (ball (0 : ℂ) 1)) (B := ContinuousLinearMap.mul ℝ ℂ) (f := K)
  rw [VectorMeasure.variation_restrict measurableSet_ball] at hle
  exact hle.trans <| (mul_le_mul opNorm_mul_le_one (integral_mono_ae hK_int.norm (hB.const_mul C)
    (by filter_upwards [ae_restrict_mem measurableSet_ball]; exact hK_bd))
    (integral_nonneg fun _ ↦ norm_nonneg _) zero_le_one).trans_eq
    (by rw [one_mul, integral_const_mul])
private lemma hasSum_ball_integral_mul_pow (σ : ComplexMeasure ℂ)
    (hσ_int : IntegrableOn (fun ζ : ℂ ↦ (1 - ‖ζ‖)⁻¹) (ball (0 : ℂ) 1) σ.variation)
    {w : ℂ} (hw : ‖w‖ ≤ 1) (m step : ℕ) (hstep : 1 ≤ step) (c : ℂ) :
    HasSum (fun n : ℕ ↦ c * w ^ n * diskMoment σ (m + step * n))
      (∫ᵛ ζ in ball (0 : ℂ) 1,
        c * ζ ^ m / (1 - w * ζ ^ step) ∂[ContinuousLinearMap.mul ℝ ℂ; σ]) := by
  have hdom : HasSum (fun n : ℕ ↦ ∫ᵛ ζ in ball (0 : ℂ) 1,
        (c * w ^ n) * ζ ^ (m + step * n) ∂[ContinuousLinearMap.mul ℝ ℂ; σ])
      (∫ᵛ ζ in ball (0 : ℂ) 1,
        c * ζ ^ m / (1 - w * ζ ^ step) ∂[ContinuousLinearMap.mul ℝ ℂ; σ]) := by
    refine VectorMeasure.hasSum_integral_of_dominated_convergence (fun n ζ ↦ ‖c‖ * ‖ζ‖ ^ n)
      (fun n ↦ (continuous_const.mul (continuous_id.pow (m + step * n))).aestronglyMeasurable)
      (fun n ↦ ?_) ?_ ?_ ?_ <;> rw [VectorMeasure.variation_restrict measurableSet_ball]
    · filter_upwards [ae_restrict_mem measurableSet_ball] with ζ hζ
      rw [norm_mul, norm_mul, norm_pow, norm_pow]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg w) hw)
        (norm_nonneg c)) (pow_le_pow_of_le_one (norm_nonneg ζ) (mem_ball_zero_iff.mp hζ).le
        (le_add_of_nonneg_of_le (Nat.zero_le m) (Nat.le_mul_of_pos_left n hstep)))
        (by positivity) (by positivity)).trans_eq (by rw [mul_one])
    · filter_upwards [ae_restrict_mem measurableSet_ball] with ζ hζ
      exact (summable_geometric_of_lt_one (norm_nonneg ζ) (mem_ball_zero_iff.mp hζ)).mul_left ‖c‖
    · refine IntegrableOn.congr_fun (hσ_int.const_mul ‖c‖) (fun ζ hζ ↦ ?_) measurableSet_ball
      rw [tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg ζ) (mem_ball_zero_iff.mp hζ)]
    · filter_upwards [ae_restrict_mem measurableSet_ball] with ζ hζ
      have hζ1 : ‖ζ‖ < 1 := mem_ball_zero_iff.mp hζ
      have hlt : ‖w * ζ ^ step‖ < 1 := by
        rw [norm_mul, norm_pow]; exact (mul_le_mul hw (pow_le_pow_of_le_one (norm_nonneg ζ)
          hζ1.le hstep) (by positivity) zero_le_one).trans_lt (by simpa using hζ1)
      have hg := (hasSum_geometric_of_norm_lt_one hlt).mul_left (c * ζ ^ m)
      rw [← div_eq_mul_inv] at hg
      exact hg.congr_fun fun n ↦ by rw [mul_pow, ← pow_mul, pow_add]; ring
  exact hdom.congr_fun fun n ↦ by rw [VectorMeasure.integral_const_mul]; rfl
private lemma toLp_continuousMap_eq_tsum_zpow {c : ℕ → ℂ}
    (hc : Summable fun n : ℕ ↦ ‖c n‖) (k : ℕ → ℤ) (F : C(Circle, ℂ))
    (hF : ∀ z : Circle,
      HasSum (fun n : ℕ ↦ c n * ((PontryaginDual.zpowHom (k n) z : Circle) : ℂ)) (F z)) :
    HasSum (fun n : ℕ ↦ c n • PontryaginDual.toLp (PontryaginDual.zpowHom (k n)))
      (ContinuousMap.toLp 2 (TauCeti.haarProb Circle) ℂ F) := by
  let g : ℕ → C(Circle, ℂ) :=
    fun n ↦ c n • PontryaginDual.toContinuousMap (PontryaginDual.zpowHom (k n))
  have hg : Summable g := Summable.of_norm_bounded hc fun n ↦ (norm_smul _ _).trans_le <|
    mul_le_of_le_one_right (norm_nonneg _)
      ((ContinuousMap.norm_le _ zero_le_one).mpr fun _ ↦ by simp [Circle.norm_coe])
  have hF_eq : F = ∑' n : ℕ, g n := ContinuousMap.ext fun z ↦
    ((hF z).congr_fun fun n ↦ by simp [g, smul_eq_mul]).unique
      (hg.hasSum.mapL (ContinuousMap.evalCLM ℂ z))
  exact hF_eq ▸ ((ContinuousMap.toLp 2 (TauCeti.haarProb Circle) ℂ).hasSum hg.hasSum).congr_fun
    fun n ↦ by rw [map_smul, ← PontryaginDual.toLp_def]
private lemma toLp_continuousMap_eq_tsum_negHardyBasis {c : ℕ → ℂ}
    (hc : Summable fun n : ℕ ↦ ‖c n‖) (F : C(Circle, ℂ))
    (hF : ∀ z : Circle, HasSum (fun n : ℕ ↦ c n * star (z : ℂ) ^ (n + 1)) (F z)) :
    HasSum (fun n : ℕ ↦ c n • (negHardyBasis Circle (circleStrictChar n) :
        Lp ℂ 2 (TauCeti.haarProb Circle)))
      (ContinuousMap.toLp 2 (TauCeti.haarProb Circle) ℂ F) :=
  (toLp_continuousMap_eq_tsum_zpow hc (fun n ↦ -(n : ℤ) - 1) F fun z ↦
    (hF z).congr_fun fun n ↦ by
      rw [PontryaginDual.zpowHom_apply, show -(n : ℤ) - 1 = -((n + 1 : ℕ) : ℤ) by omega,
        zpow_neg, zpow_natCast, Circle.coe_inv_eq_conj, Circle.coe_pow, ← Complex.star_def,
        star_pow]).congr_fun fun n ↦ by
    rw [coe_negHardyBasis, coe_circleStrictChar, ← PontryaginDual.zpowHom_neg,
      show -((n : ℤ) + 1) = -(n : ℤ) - 1 by omega]
private def mkBallLpCLM {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]
    (μ : ComplexMeasure ℂ) (K : H₀ → Circle → ℂ → ℂ) (C₀ : ℝ) (hC₀ : 0 ≤ C₀)
    (hμ_int : IntegrableOn (fun ζ : ℂ ↦ (1 - ‖ζ‖)⁻¹) (ball (0 : ℂ) 1) μ.variation)
    (hadd : ∀ f₁ f₂ z, EqOn (K (f₁ + f₂) z) (fun ζ ↦ K f₁ z ζ + K f₂ z ζ) (ball 0 1))
    (hsmul : ∀ c f z ζ, K (c • f) z ζ = c * K f z ζ)
    (hint : ∀ f z, Integrable (K f z) (μ.variation.restrict (ball (0 : ℂ) 1)))
    (hbd : ∀ f z, ∀ ζ ∈ ball (0 : ℂ) 1, ‖K f z ζ‖ ≤ (C₀ * ‖f‖) * (1 - ‖ζ‖)⁻¹)
    (hcont : ∀ f, ∀ ζ ∈ ball (0 : ℂ) 1, Continuous fun z ↦ K f z ζ) :
    H₀ →L[ℂ] Lp ℂ 2 (TauCeti.haarProb Circle) :=
  (ContinuousMap.toLp 2 (TauCeti.haarProb Circle) ℂ).comp <| LinearMap.mkContinuous
    ({ toFun := fun f ↦ mkBallIntegralCont μ (K f) (fun ζ ↦ (C₀ * ‖f‖) * (1 - ‖ζ‖)⁻¹)
        (hμ_int.const_mul _) (fun z ↦ (hint f z).aestronglyMeasurable) (hbd f) (hcont f)
       map_add' := fun f₁ f₂ ↦ ContinuousMap.ext fun z ↦ by
         simp only [ContinuousMap.add_apply, mkBallIntegralCont, ContinuousMap.coe_mk]
         rw [VectorMeasure.setIntegral_congr_fun (hadd f₁ f₂ z)]
         exact VectorMeasure.integral_add (vm_integrable_ball (hint f₁ z))
           (vm_integrable_ball (hint f₂ z))
       map_smul' := fun c f ↦ ContinuousMap.ext fun z ↦ by
         simp only [RingHom.id_apply, ContinuousMap.smul_apply, smul_eq_mul, mkBallIntegralCont,
           ContinuousMap.coe_mk]
         rw [show K (c • f) z = fun ζ ↦ c * K f z ζ from funext (hsmul c f z),
           VectorMeasure.integral_const_mul] } : H₀ →ₗ[ℂ] C(Circle, ℂ))
    (C₀ * ∫ ζ in ball (0 : ℂ) 1, (1 - ‖ζ‖)⁻¹ ∂μ.variation) fun f ↦ by
      refine (ContinuousMap.norm_le _ (mul_nonneg (mul_nonneg hC₀ (setIntegral_nonneg
        measurableSet_ball fun _ hζ ↦ inv_nonneg.mpr (sub_nonneg.mpr
          (mem_ball_zero_iff.mp hζ).le))) (norm_nonneg f))).mpr fun z ↦ ?_
      simp only [mkBallIntegralCont]
      exact (norm_mkBallIntegral_le μ (K f z) (fun ζ ↦ (1 - ‖ζ‖)⁻¹) hμ_int (hint f z)
        (hbd f z)).trans_eq (by ring)
private lemma mkBallLpCLM_eq_toLp {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]
    {μ K C₀ hC₀ hμ_int hadd hsmul hint hbd hcont} (f : H₀) :
    ∃ F : C(Circle, ℂ),
      (∀ z : Circle, F z = ∫ᵛ ζ in ball (0 : ℂ) 1, K f z ζ ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) ∧
      mkBallLpCLM μ K C₀ hC₀ hμ_int hadd hsmul hint hbd hcont f =
        ContinuousMap.toLp 2 (TauCeti.haarProb Circle) ℂ F :=
  ⟨mkBallIntegralCont μ (K f) (fun ζ ↦ (C₀ * ‖f‖) * (1 - ‖ζ‖)⁻¹) (hμ_int.const_mul _)
    (fun z ↦ (hint f z).aestronglyMeasurable) (hbd f) (hcont f), fun _ ↦ rfl, rfl⟩
private lemma coeFn_mkBallLpCLM {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]
    {μ K C₀ hC₀ hμ_int hadd hsmul hint hbd hcont} (f : H₀) :
    ((mkBallLpCLM μ K C₀ hC₀ hμ_int hadd hsmul hint hbd hcont f :
        Lp ℂ 2 (TauCeti.haarProb Circle)) : Circle → ℂ) =ᵐ[TauCeti.haarProb Circle]
      fun z : Circle ↦ ∫ᵛ ζ in ball (0 : ℂ) 1, K f z ζ ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
  obtain ⟨F, hF, hEq⟩ := mkBallLpCLM_eq_toLp f
  exact hEq ▸ (ContinuousMap.coeFn_toLp (TauCeti.haarProb Circle) F).trans
    (Eventually.of_forall hF)
private def mkBallScalarCLM {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]
    (μ : ComplexMeasure ℂ) (F : H₀ → ℂ → ℂ) (B : ℂ → ℝ) (C₀ : ℝ)
    (hB : IntegrableOn B (ball (0 : ℂ) 1) μ.variation)
    (hadd : ∀ g₁ g₂, EqOn (F (g₁ + g₂)) (fun ζ ↦ F g₁ ζ + F g₂ ζ) (ball 0 1))
    (hsmul : ∀ c g ζ, F (c • g) ζ = c * F g ζ)
    (hint : ∀ g, Integrable (F g) (μ.variation.restrict (ball (0 : ℂ) 1)))
    (hbd : ∀ g, ∀ ζ ∈ ball (0 : ℂ) 1, ‖F g ζ‖ ≤ (C₀ * ‖g‖) * B ζ) : H₀ →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ ∫ᵛ ζ in ball (0 : ℂ) 1, F g ζ ∂[ContinuousLinearMap.mul ℝ ℂ; μ]
      map_add' := fun g₁ g₂ ↦ by
        rw [VectorMeasure.setIntegral_congr_fun (hadd g₁ g₂)]
        exact VectorMeasure.integral_add (vm_integrable_ball (hint g₁))
          (vm_integrable_ball (hint g₂))
      map_smul' := fun c g ↦ by
        rw [show F (c • g) = fun ζ ↦ c * F g ζ from funext (hsmul c g),
          RingHom.id_apply, smul_eq_mul, VectorMeasure.integral_const_mul] }
    (C₀ * ∫ ζ in ball (0 : ℂ) 1, B ζ ∂μ.variation)
    fun g ↦ (norm_mkBallIntegral_le μ (F g) B hB (hint g) (hbd g)).trans_eq (by ring)
private lemma inner_subHilbertBasis_of_hasSum {ι κ H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {K : Submodule ℂ H} (b : HilbertBasis ι ℂ K)
    {e : κ → ι} (he : Function.Injective e) {c : κ → ℂ} {x : H}
    (hx : HasSum (fun n : κ ↦ c n • (b (e n) : H)) x) (j : κ) : ⟪(b (e j) : H), x⟫_ℂ = c j := by
  have hj : (innerSL ℂ (b (e j) : H)) (c j • (b (e j) : H)) = c j := by
    rw [innerSL_apply_apply, inner_smul_right, ← Submodule.coe_inner,
      inner_self_eq_norm_sq_to_K, b.orthonormal.norm_eq_one]; simp
  refine (hx.mapL (innerSL ℂ (b (e j) : H))).unique (hj ▸ hasSum_single j fun n hn ↦ ?_)
  rw [map_smul, innerSL_apply_apply, smul_eq_mul, ← Submodule.coe_inner,
    b.orthonormal.inner_eq_zero (fun h ↦ hn (he h).symm), mul_zero]
private lemma mem_of_hasSum_smul {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {K : Submodule ℂ H} (hK : IsClosed (K : Set H)) {f : ι → K} {c : ι → ℂ} {x : H}
    (hx : HasSum (fun n ↦ c n • (f n : H)) x) : x ∈ K :=
  hK.mem_of_tendsto hx (Eventually.of_forall fun _ ↦ K.sum_mem fun _ _ ↦
    K.smul_mem _ (Subtype.coe_prop _))
private def restrictSubmoduleCLM {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]
    {ι κ : Type*} (b₀ : HilbertBasis ι ℂ H₀) (e : κ → ι) (he : Function.Surjective e)
    {K : Submodule ℂ (Lp ℂ 2 (TauCeti.haarProb Circle))}
    (hK : IsClosed (K : Set (Lp ℂ 2 (TauCeti.haarProb Circle))))
    (T : H₀ →L[ℂ] Lp ℂ 2 (TauCeti.haarProb Circle))
    (hT : ∀ n : κ, T (b₀ (e n)) ∈ K) : H₀ →L[ℂ] K where
  toFun f := ⟨T f, ((show (⊤ : Submodule ℂ H₀) ≤ K.comap T.toLinearMap by
    rw [← b₀.dense_span]
    refine Submodule.topologicalClosure_minimal _ ?_ (hK.preimage T.continuous)
    rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; obtain ⟨n, rfl⟩ := he i; exact hT n) trivial)⟩
  map_add' f₁ f₂ := Subtype.ext (T.map_add f₁ f₂)
  map_smul' c f := Subtype.ext (T.map_smul c f)
  cont := continuous_induced_rng.mpr T.continuous
private lemma setIntegral_ball_dirac_half (f : ℂ → ℂ) :
    (∫ᵛ ζ in ball (0 : ℂ) 1,
      f ζ ∂[ContinuousLinearMap.mul ℝ ℂ; VectorMeasure.dirac (1 / 2 : ℂ) (1 : ℂ)]) =
      f (1 / 2) := by
  classical
  have hmem : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
  rw [VectorMeasure.setIntegral_dirac measurableSet_ball,
    ite_eq_left_iff.mpr fun h ↦ absurd hmem h, ContinuousLinearMap.mul_apply', mul_one]

end PrivateHelpers

section WithExample1Params

variable (q : ℂ) (σ : ComplexMeasure ℂ) (hq1 : ‖q‖ < 1)
  (hσ_int : IntegrableOn (fun ζ : ℂ ↦ (1 - ‖ζ‖)⁻¹) (Metric.ball (0 : ℂ) 1) σ.variation)

/-! ### 3. Integral Operator $\mathbf{A}$, Boundedness, Rank-One Series, and Nuclearity -/

section OperatorA

private def example1OpAL2 : HardySpace Circle →L[ℂ] Lp ℂ 2 (TauCeti.haarProb Circle) :=
  mkBallLpCLM σ (fun f z ζ ↦ circleDiskFunction f (q * ζ) / ((z : ℂ) - ζ))
    (Real.sqrt (1 - ‖q‖ ^ 2))⁻¹ (by positivity) hσ_int
    (fun f₁ f₂ z ζ hζ ↦ by
      dsimp only; rw [circleDiskFunction_add f₁ f₂ ((norm_mul_ball_le hζ).trans_lt hq1), add_div])
    (fun c f z ζ ↦ by rw [circleDiskFunction_smul, mul_div_assoc])
    (fun f z ↦ integrable_ball_of_continuousOn_bound
      (hσ_int.const_mul (‖f‖ / Real.sqrt (1 - ‖q‖ ^ 2)))
      (((analyticOnNhd_circleDiskFunction f).continuousOn.comp
        (continuous_const.mul continuous_id).continuousOn fun _ hζ ↦ by
          rw [mem_ball_zero_iff]; exact (norm_mul_ball_le hζ).trans_lt hq1).div
        (continuous_const.sub continuous_id).continuousOn fun _ hζ ↦ circle_sub_ne_zero z hζ)
      fun _ hζ ↦ norm_circleDiskFunction_div_circle_sub_le hq1 f z hζ)
    (fun f z ζ hζ ↦ (norm_circleDiskFunction_div_circle_sub_le hq1 f z hζ).trans_eq (by ring))
    (fun _ ζ hζ ↦ continuous_const.div (continuous_subtype_val.sub continuous_const)
      fun z ↦ circle_sub_ne_zero z hζ)
private lemma example1OpAL2_hardyBasis_hasSum {q : ℂ} (hq1 : ‖q‖ < 1) {σ : ComplexMeasure ℂ}
    (hσ_int : IntegrableOn (fun ζ : ℂ ↦ (1 - ‖ζ‖)⁻¹) (ball (0 : ℂ) 1) σ.variation) (k : ℕ) :
    HasSum (fun n : ℕ ↦ (q ^ k * diskMoment σ (k + n)) •
        (negHardyBasis Circle (circleStrictChar n) : Lp ℂ 2 (TauCeti.haarProb Circle)))
      (example1OpAL2 q σ hq1 hσ_int (hardyBasis Circle (circlePosChar k))) := by
  have hc : Summable fun n : ℕ ↦ ‖q ^ k * diskMoment σ (k + n)‖ := by
    simpa only [Function.comp_def, norm_mul] using
      ((summable_norm_diskMoment hσ_int).comp_injective (add_right_injective k)).mul_left ‖q ^ k‖
  obtain ⟨F, hF, hEq⟩ := mkBallLpCLM_eq_toLp (hardyBasis Circle (circlePosChar k))
  rw [show example1OpAL2 q σ hq1 hσ_int (hardyBasis Circle (circlePosChar k)) = _ from hEq]
  refine toLp_continuousMap_eq_tsum_negHardyBasis hc F fun z ↦ ?_; rw [hF z]
  have hsum := hasSum_ball_integral_mul_pow σ hσ_int
    (by simp [Circle.norm_coe] : ‖star (z : ℂ)‖ ≤ 1) k 1 le_rfl (q ^ k * star (z : ℂ))
  rw [show (fun ζ : ℂ ↦ (q ^ k * star (z : ℂ)) * ζ ^ k / (1 - star (z : ℂ) * ζ ^ 1)) =
      fun ζ : ℂ ↦ circleDiskFunction (hardyBasis Circle (circlePosChar k)) (q * ζ) /
        ((z : ℂ) - ζ) from funext fun ζ ↦ by
    rw [pow_one, circleDiskFunction_hardyBasis, mul_pow]
    simp_rw [div_eq_mul_inv]; rw [inv_circle_sub_eq]; ring] at hsum
  exact hsum.congr_fun fun n ↦ by rw [one_mul, pow_succ']; ring

/-- Integral operator `A : HardySpace Circle →L[ℂ] NegHardySpace Circle` from Example 1. -/
def example1OpA : HardySpace Circle →L[ℂ] NegHardySpace Circle :=
  restrictSubmoduleCLM (hardyBasis Circle) circlePosChar circlePosChar_surjective
    (isClosed_negHardySubmodule Circle) (example1OpAL2 q σ hq1 hσ_int) fun k ↦
      mem_of_hasSum_smul (isClosed_negHardySubmodule Circle)
        (example1OpAL2_hardyBasis_hasSum hq1 hσ_int k)

/-- Almost-everywhere integral formula for `example1OpA q σ hq1 hσ_int f` on `Circle`. -/
theorem coeFn_example1OpA (f : HardySpace Circle) :
    ((example1OpA q σ hq1 hσ_int f : Lp ℂ 2 (TauCeti.haarProb Circle)) : Circle → ℂ)
        =ᵐ[TauCeti.haarProb Circle]
      fun z : Circle ↦ ∫ᵛ ζ in Metric.ball (0 : ℂ) 1,
        circleDiskFunction f (q * ζ) / ((z : ℂ) - ζ) ∂[ContinuousLinearMap.mul ℝ ℂ; σ] :=
  coeFn_mkBallLpCLM f

/-- Matrix entries of `example1OpA`: `q ^ k * diskMoment σ (k + j)`. -/
theorem inner_negHardyBasis_example1OpA_hardyBasis (j k : ℕ) :
    ⟪negHardyBasis Circle (circleStrictChar j),
        example1OpA q σ hq1 hσ_int (hardyBasis Circle (circlePosChar k))⟫_ℂ =
      q ^ k * diskMoment σ (k + j) := by
  rw [Submodule.coe_inner]
  exact inner_subHilbertBasis_of_hasSum (negHardyBasis Circle) circleStrictChar_injective
    (example1OpAL2_hardyBasis_hasSum hq1 hσ_int k) j

/-- `example1OpA q σ hq1 hσ_int` is `(example1Mu q)`-Hankel with symbol `example1Symbol σ`. -/
theorem example1_isMuHankel :
    IsMuHankel (example1Mu q) (example1Symbol σ) (example1OpA q σ hq1 hσ_int) := by
  rw [isMuHankel_iff]; intro χ ξ
  obtain ⟨k, rfl⟩ := circlePosChar_surjective χ; obtain ⟨j, rfl⟩ := circleStrictChar_surjective ξ
  rw [inner_negHardyBasis_example1OpA_hardyBasis, example1Mu_circlePosChar,
    circleStrictChar_add_pos, example1Symbol_circleStrictChar]

/-- Operator-norm bound `‖example1OpA‖ ≤ ‖diskMoment σ‖_{ℓ²} / √(1 - ‖q‖ ^ 2)`. -/
theorem norm_example1OpA_le :
    ‖example1OpA q σ hq1 hσ_int‖ ≤
      ‖(⟨diskMoment σ, memℓp_diskMoment hσ_int⟩ : lp (fun _ : ℕ ↦ ℂ) 2)‖ /
        Real.sqrt (1 - ‖q‖ ^ 2) := by
  have hle := norm_le_of_isMuHankel (memℓp_example1Mu hq1) (memℓp_example1Symbol hσ_int)
    (example1_isMuHankel q σ hq1 hσ_int)
  rwa [norm_lp_example1Mu hq1, norm_lp_example1Symbol hσ_int, mul_comm, ← div_eq_mul_inv] at hle

/-- Canonical negative-Hardy sequence `φ_n = (S_{χ₁}^* )^n (A χ₀)` from Theorem 3 (`thm3`). -/
def example1Phi (n : ℕ) : NegHardySpace Circle :=
  (ContinuousLinearMap.adjoint (negShift (posCharOfLeast zpowHom_one_isLeast_strictPosCone)) ^ n)
    (example1OpA q σ hq1 hσ_int (hardyBasis Circle 1))

/-- Definitional unfolding of `example1Phi`. -/
theorem example1Phi_def (n : ℕ) :
    example1Phi q σ hq1 hσ_int n =
      (ContinuousLinearMap.adjoint
          (negShift (posCharOfLeast zpowHom_one_isLeast_strictPosCone)) ^ n)
        (example1OpA q σ hq1 hσ_int (hardyBasis Circle 1)) := by rfl

/-- Fourier coefficients of `example1Phi`: `⟪negHardyBasis Circle (circleStrictChar j), φ n⟫ =
γ_{n + j}`. -/
theorem inner_negHardyBasis_example1Phi (n j : ℕ) :
    ⟪negHardyBasis Circle (circleStrictChar j), example1Phi q σ hq1 hσ_int n⟫_ℂ =
      diskMoment σ (n + j) := by
  induction n generalizing j with
  | zero =>
    rw [example1Phi_def, pow_zero, one_apply_eq_self,
      show (1 : positiveCone Circle) = circlePosChar 0 from Subtype.ext (by simp),
      inner_negHardyBasis_example1OpA_hardyBasis, pow_zero, one_mul, zero_add]
  | succ n ih =>
    rw [example1Phi_def, pow_succ', mul_apply_eq_comp, ← example1Phi_def,
      ContinuousLinearMap.adjoint_inner_right, negShift_negHardyBasis,
      show (⟨(posCharOfLeast zpowHom_one_isLeast_strictPosCone).1 * (circleStrictChar j).1, _⟩ :
          {ξ : PontryaginDual Circle // 1 < ξ}) = circleStrictChar (j + 1) from Subtype.ext (by
        change (posCharOfLeast _).1 * (circleStrictChar j).1 = _
        rw [posCharOfLeast_circle_eq, ← coe_posConeMulStrict, circleStrictChar_add_pos,
          add_comm]), ih (j + 1)]
    congr 1; omega

/-- Uniform norm bound `‖example1Phi ... n‖ ≤ ‖example1Phi ... 0‖`. -/
theorem norm_example1Phi_le (n : ℕ) :
    ‖example1Phi q σ hq1 hσ_int n‖ ≤ ‖example1Phi q σ hq1 hσ_int 0‖ := by
  have hT : ‖ContinuousLinearMap.adjoint
      (negShift (posCharOfLeast zpowHom_one_isLeast_strictPosCone))‖ ≤ 1 := by
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ ↦ by
      rw [one_mul, (isometry_negShift _).norm_map_of_map_zero (map_zero _)]
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [example1Phi_def, pow_succ', mul_apply_eq_comp, ← example1Phi_def]
    exact ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) hT)).trans ih

private lemma example1Phi_coeff_eq_symbol {q : ℂ} (hq1 : ‖q‖ < 1) {σ : ComplexMeasure ℂ}
    (hσ_int : IntegrableOn (fun ζ : ℂ ↦ (1 - ‖ζ‖)⁻¹) (ball (0 : ℂ) 1) σ.variation)
    (n : ℕ) (ξ : {ξ : PontryaginDual Circle // 1 < ξ}) :
    ⟪negHardyBasis Circle ξ, example1Phi q σ hq1 hσ_int n⟫_ℂ = example1Symbol σ
      (posConeMulStrict (posCharOfLeast zpowHom_one_isLeast_strictPosCone ^ n) ξ) := by
  obtain ⟨j, rfl⟩ := circleStrictChar_surjective ξ
  rw [inner_negHardyBasis_example1Phi, posCharOfLeast_circle_pow, circleStrictChar_add_pos,
    example1Symbol_circleStrictChar]

/-- Norm-convergent rank-one series expansion of `example1OpA`. -/
theorem hasSum_example1OpA_rankOne :
    HasSum
      (fun n : ℕ ↦ q ^ n • InnerProductSpace.rankOne ℂ (example1Phi q σ hq1 hσ_int n)
        (hardyBasis Circle (circlePosChar n)))
      (example1OpA q σ hq1 hσ_int) := by
  by_cases hq0 : 0 < ‖q‖
  · have hq_eq : example1Mu q (posCharOfLeast zpowHom_one_isLeast_strictPosCone) = q := by
      rw [posCharOfLeast_circle_eq, example1Mu_circlePosChar, pow_one]
    have hthm := thm3_necessity (isSemiCharacter_example1Mu q) zpowHom_one_isLeast_strictPosCone
      (example1_isMuHankel q σ hq1 hσ_int) (by rwa [hq_eq]) (by rwa [hq_eq])
    exact hthm.1.congr_fun fun n ↦ by rw [hq_eq, posCharOfLeast_circle_pow n]; rfl
  · obtain rfl : q = 0 := norm_eq_zero.mp (le_antisymm (not_lt.mp hq0) (norm_nonneg q))
    have hs := thm3_sufficiency zpowHom_one_isLeast_strictPosCone hq1
      (norm_example1Phi_le 0 σ hq1 hσ_int) (example1Phi_coeff_eq_symbol hq1 hσ_int)
    have h1lt : 1 < (posCharOfLeast zpowHom_one_isLeast_strictPosCone).1 := by
      simpa only [coe_posCharOfLeast] using one_lt_of_isLeast zpowHom_one_isLeast_strictPosCone
    have heq_mu : subcriticalSemiChar (posCharOfLeast zpowHom_one_isLeast_strictPosCone) (0 : ℂ) =
        example1Mu 0 := funext fun χ ↦ by
      obtain ⟨k, rfl⟩ := circlePosChar_surjective χ
      rw [← posCharOfLeast_circle_pow k, subcriticalSemiChar_pow h1lt 0 k,
        posCharOfLeast_circle_pow k, example1Mu_circlePosChar]
    have hA_eq := eq_of_isMuNuHankel_eq (heq_mu ▸ (isMuHankel_def _ _ _).mp hs.2.2.1)
      ((isMuHankel_def _ _ _).mp (example1_isMuHankel 0 σ hq1 hσ_int))
    exact (hA_eq ▸ hs.1).congr_fun fun n ↦ by rw [posCharOfLeast_circle_pow n]

private lemma example1OpA_thm3_bounds :
    example1OpA q σ hq1 hσ_int ∈
        TauCeti.nuclearOperators ℂ (HardySpace Circle) (NegHardySpace Circle) ∧
      ‖example1OpA q σ hq1 hσ_int‖ ≤ ‖example1Phi q σ hq1 hσ_int 0‖ / (1 - ‖q‖) :=
  let h := thm3_sufficiency_of_hasSum zpowHom_one_isLeast_strictPosCone hq1
    (norm_example1Phi_le q σ hq1 hσ_int) (example1Phi_coeff_eq_symbol hq1 hσ_int)
    ((hasSum_example1OpA_rankOne q σ hq1 hσ_int).congr_fun fun n ↦ by
      rw [posCharOfLeast_circle_pow n])
  ⟨h.2.2.2.1, h.2.2.2.2⟩

/-- `example1OpA q σ hq1 hσ_int` is nuclear in `TauCeti.nuclearOperators`. -/
theorem example1OpA_mem_nuclearOperators :
    example1OpA q σ hq1 hσ_int ∈
      TauCeti.nuclearOperators ℂ (HardySpace Circle) (NegHardySpace Circle) :=
  (example1OpA_thm3_bounds q σ hq1 hσ_int).1

/-- `thm3` operator-norm bound `‖example1OpA‖ ≤ ‖example1Phi ... 0‖ / (1 - ‖q‖)`. -/
theorem norm_example1OpA_le_thm3 :
    ‖example1OpA q σ hq1 hσ_int‖ ≤ ‖example1Phi q σ hq1 hσ_int 0‖ / (1 - ‖q‖) :=
  (example1OpA_thm3_bounds q σ hq1 hσ_int).2

/-- `example1OpA q σ hq1 hσ_int` is Hilbert–Schmidt. -/
theorem isHilbertSchmidt_example1OpA : (example1OpA q σ hq1 hσ_int).IsHilbertSchmidt := by
  obtain ⟨S₁, S₂, _, hS₂, hfac, -, -, -⟩ :=
    ContinuousLinearMap.exists_isHilbertSchmidt_adjoint_comp_of_mem_traceClass
      (TauCeti.mem_nuclearOperators_iff_mem_traceClass.mp
        (example1OpA_mem_nuclearOperators q σ hq1 hσ_int))
  rw [hfac]; exact hS₂.adjoint.comp_right S₁

end OperatorA

/-! ### 4. $\varphi_n$ Disk / Boundary Representation and Case-1 Erratum -/

section PhiErratum

private lemma hasSum_phi_kernel_disk (σ : ComplexMeasure ℂ)
    (hσ_int : IntegrableOn (fun ζ : ℂ ↦ (1 - ‖ζ‖)⁻¹) (ball (0 : ℂ) 1) σ.variation)
    (n : ℕ) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    HasSum (fun j : ℕ ↦ diskMoment σ (n + j) * star w ^ (j + 1))
      (∫ᵛ ζ in ball (0 : ℂ) 1,
        ζ ^ n * star w / (1 - star w * ζ) ∂[ContinuousLinearMap.mul ℝ ℂ; σ]) := by
  have h2 := hasSum_ball_integral_mul_pow σ hσ_int
    (by simpa [norm_star] using hw : ‖star w‖ ≤ 1) n 1 le_rfl (star w)
  rw [show (fun ζ : ℂ ↦ star w * ζ ^ n / (1 - star w * ζ ^ 1)) = fun ζ : ℂ ↦
      ζ ^ n * star w / (1 - star w * ζ) from funext fun ζ ↦ by rw [pow_one, mul_comm]] at h2
  exact h2.congr_fun fun j ↦ by rw [one_mul, pow_succ']; ring

/-- Repaired disk representation of `example1Phi` for `‖w‖ < 1`. -/
theorem circleAntiDiskFunction_example1Phi (n : ℕ) {w : ℂ} (hw : ‖w‖ < 1) :
    circleAntiDiskFunction (example1Phi q σ hq1 hσ_int n) w =
      ∫ᵛ ζ in Metric.ball (0 : ℂ) 1,
        ζ ^ n * star w / (1 - star w * ζ) ∂[ContinuousLinearMap.mul ℝ ℂ; σ] :=
  ((hasSum_circleAntiDiskFunction (example1Phi q σ hq1 hσ_int n) hw).congr_fun fun j ↦ by
    rw [inner_negHardyBasis_example1Phi]).unique (hasSum_phi_kernel_disk σ hσ_int n hw.le)

/-- Repaired boundary representation of `example1Phi` on `z : Circle`. -/
theorem hasSum_example1Phi_boundary (σ : ComplexMeasure ℂ)
    (hσ_int : IntegrableOn (fun ζ : ℂ ↦ (1 - ‖ζ‖)⁻¹) (Metric.ball (0 : ℂ) 1) σ.variation)
    (n : ℕ) (z : Circle) :
    HasSum (fun j : ℕ ↦ diskMoment σ (n + j) * star (z : ℂ) ^ (j + 1))
      (∫ᵛ ζ in Metric.ball (0 : ℂ) 1,
        ζ ^ n * star (z : ℂ) / (1 - star (z : ℂ) * ζ) ∂[ContinuousLinearMap.mul ℝ ℂ; σ]) :=
  hasSum_phi_kernel_disk σ hσ_int n (by rw [Circle.norm_coe])

/-- Almost-everywhere boundary integral formula for `example1Phi q σ hq1 hσ_int n` on `Circle`. -/
theorem coeFn_example1Phi (n : ℕ) :
    ((example1Phi q σ hq1 hσ_int n : Lp ℂ 2 (TauCeti.haarProb Circle)) : Circle → ℂ)
        =ᵐ[TauCeti.haarProb Circle]
      fun z : Circle ↦ ∫ᵛ ζ in Metric.ball (0 : ℂ) 1,
        ζ ^ n * star (z : ℂ) / (1 - star (z : ℂ) * ζ) ∂[ContinuousLinearMap.mul ℝ ℂ; σ] := by
  let F : C(Circle, ℂ) := mkBallIntegralCont σ
    (fun z ζ ↦ ζ ^ n * star (z : ℂ) / (1 - star (z : ℂ) * ζ)) (fun ζ ↦ (1 - ‖ζ‖)⁻¹) hσ_int
    (fun z ↦ (((continuous_id.pow n).mul continuous_const).continuousOn.div
      (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn
      fun _ hζ ↦ one_sub_star_mul_ne_zero (by simp [Circle.norm_coe]) hζ).aestronglyMeasurable
      measurableSet_ball)
    (fun z ζ hζ ↦ by
      have hζ1 : ‖ζ‖ < 1 := mem_ball_zero_iff.mp hζ
      rw [norm_div, norm_mul, norm_pow, norm_star, Circle.norm_coe, mul_one, div_eq_mul_inv]
      exact (mul_le_of_le_one_left (inv_nonneg.mpr (norm_nonneg _))
        (pow_le_one₀ (norm_nonneg ζ) hζ1.le)).trans <| inv_anti₀ (sub_pos.mpr hζ1) <| by
          simpa [Circle.norm_coe] using norm_sub_norm_le (1 : ℂ) (star (z : ℂ) * ζ))
    (fun ζ hζ ↦ (continuous_const.mul (continuous_star.comp continuous_subtype_val)).div
      (continuous_const.sub ((continuous_star.comp continuous_subtype_val).mul continuous_const))
      fun z : Circle ↦ one_sub_star_mul_ne_zero (by rw [norm_star, Circle.norm_coe]) hζ)
  have hsum_F := toLp_continuousMap_eq_tsum_negHardyBasis (by
    simpa only [Function.comp_def] using
      (summable_norm_diskMoment hσ_int).comp_injective (add_right_injective n))
    F (hasSum_example1Phi_boundary σ hσ_int n)
  have hsub : example1Phi q σ hq1 hσ_int n = ⟨ContinuousMap.toLp 2 _ ℂ F,
      mem_of_hasSum_smul (isClosed_negHardySubmodule Circle) hsum_F⟩ := by
    apply (negHardyBasis Circle).repr.injective; apply lp.ext; funext ξ
    obtain ⟨j, rfl⟩ := circleStrictChar_surjective ξ
    rw [HilbertBasis.repr_apply_apply, inner_negHardyBasis_example1Phi,
      HilbertBasis.repr_apply_apply]
    exact (inner_subHilbertBasis_of_hasSum (negHardyBasis Circle) circleStrictChar_injective
      hsum_F j).symm
  rw [congrArg Subtype.val hsub]; exact ContinuousMap.coeFn_toLp (TauCeti.haarProb Circle) F

end PhiErratum

/-! ### 5. Flipped Operator $J\mathbf{A}$ and Trace Formula -/

section FlippedTrace

/-- The flipped operator `J A : HardySpace Circle →L[ℂ] HardySpace Circle`. -/
def example1JA : HardySpace Circle →L[ℂ] HardySpace Circle :=
  circleFlip.toLinearIsometry.toContinuousLinearMap ∘L example1OpA q σ hq1 hσ_int

/-- Definitional unfolding of `example1JA`. -/
theorem example1JA_def :
    example1JA q σ hq1 hσ_int =
      circleFlip.toLinearIsometry.toContinuousLinearMap ∘L example1OpA q σ hq1 hσ_int := by rfl

/-- Almost-everywhere integral formula for `example1JA`. -/
theorem coeFn_example1JA (f : HardySpace Circle) :
    ((example1JA q σ hq1 hσ_int f : Lp ℂ 2 (TauCeti.haarProb Circle)) : Circle → ℂ)
        =ᵐ[TauCeti.haarProb Circle]
      fun z : Circle ↦ ∫ᵛ ζ in Metric.ball (0 : ℂ) 1,
        circleDiskFunction f (q * ζ) / (1 - (z : ℂ) * ζ) ∂[ContinuousLinearMap.mul ℝ ℂ; σ] := by
  have hcoe : ((example1JA q σ hq1 hσ_int f : HardySpace Circle) :
      Lp ℂ 2 (TauCeti.haarProb Circle)) = circleFlipL2
        ((example1OpA q σ hq1 hσ_int f : NegHardySpace Circle) :
          Lp ℂ 2 (TauCeti.haarProb Circle)) := by
    rw [example1JA_def, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, coe_circleFlip]
  have hinv := (Measure.measurePreserving_inv
    (TauCeti.haarProb Circle)).quasiMeasurePreserving.ae_eq_comp
      (coeFn_example1OpA q σ hq1 hσ_int f)
  filter_upwards [hcoe ▸ coeFn_circleFlipL2 _, hinv] with z hz1 hz2
  simp only [Function.comp_apply] at hz2; rw [hz1, hz2, ← VectorMeasure.integral_const_mul]
  refine VectorMeasure.setIntegral_congr_fun fun ζ hζ ↦ ?_
  have h1 : star (z : ℂ) - ζ ≠ 0 := by
    have h := circle_sub_ne_zero z⁻¹ hζ; rwa [Circle.coe_inv_eq_conj, ← Complex.star_def] at h
  rw [Circle.coe_inv_eq_conj, ← Complex.star_def, mul_div_assoc',
    div_eq_div_iff h1 (one_sub_star_mul_ne_zero (by rw [Circle.norm_coe]) hζ),
    show (star (z : ℂ) * circleDiskFunction f (q * ζ)) * (1 - (z : ℂ) * ζ) =
      circleDiskFunction f (q * ζ) * (star (z : ℂ) - (star (z : ℂ) * (z : ℂ)) * ζ) by ring,
    mul_comm (star (z : ℂ)) (z : ℂ), circle_mul_star, one_mul]

/-- `example1JA` has the same operator norm as `example1OpA`. -/
theorem norm_example1JA_eq : ‖example1JA q σ hq1 hσ_int‖ = ‖example1OpA q σ hq1 hσ_int‖ :=
  le_antisymm
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (example1OpA q σ hq1 hσ_int)) fun f ↦ by
      change ‖circleFlip (example1OpA q σ hq1 hσ_int f)‖ ≤ _
      rw [circleFlip.norm_map]; exact (example1OpA q σ hq1 hσ_int).le_opNorm f)
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (example1JA q σ hq1 hσ_int)) fun f ↦ by
      rw [← circleFlip.norm_map (example1OpA q σ hq1 hσ_int f)]
      exact (example1JA q σ hq1 hσ_int).le_opNorm f)

/-- Operator-norm estimate for `example1JA`. -/
theorem norm_example1JA_le :
    ‖example1JA q σ hq1 hσ_int‖ ≤
      ‖(⟨diskMoment σ, memℓp_diskMoment hσ_int⟩ : lp (fun _ : ℕ ↦ ℂ) 2)‖ /
        Real.sqrt (1 - ‖q‖ ^ 2) :=
  (norm_example1JA_eq q σ hq1 hσ_int).trans_le (norm_example1OpA_le q σ hq1 hσ_int)

/-- `example1JA q σ hq1 hσ_int` is nuclear in `TauCeti.nuclearOperators`. -/
theorem example1JA_mem_nuclearOperators :
    example1JA q σ hq1 hσ_int ∈
      TauCeti.nuclearOperators ℂ (HardySpace Circle) (HardySpace Circle) :=
  TauCeti.comp_left_mem_nuclearOperators _ (example1OpA_mem_nuclearOperators q σ hq1 hσ_int)

/-- Matrix entries of `example1JA` in `hardyBasis Circle`. -/
theorem inner_hardyBasis_example1JA_hardyBasis (j k : ℕ) :
    ⟪hardyBasis Circle (circlePosChar j),
        example1JA q σ hq1 hσ_int (hardyBasis Circle (circlePosChar k))⟫_ℂ =
      q ^ k * diskMoment σ (k + j) := by
  rw [example1JA_def, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, ← circleFlip_negBasis j,
    circleFlip.inner_map_map, inner_negHardyBasis_example1OpA_hardyBasis]

/-- Trace formula: `operatorTrace (J A) = ∫ᵛ ζ in ball 0 1, (1 - q * ζ ^ 2)⁻¹ ∂[mul ℝ ℂ; σ]`. -/
theorem operatorTrace_example1JA :
    (example1JA q σ hq1 hσ_int).operatorTrace =
      ∫ᵛ ζ in Metric.ball (0 : ℂ) 1, (1 - q * ζ ^ 2)⁻¹ ∂[ContinuousLinearMap.mul ℝ ℂ; σ] := by
  rw [← ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass
      (TauCeti.mem_nuclearOperators_iff_mem_traceClass.mp
        (example1JA_mem_nuclearOperators q σ hq1 hσ_int)) (hardyBasis Circle),
    ← circlePosCharEquiv.tsum_eq]
  simp_rw [circlePosCharEquiv_apply, inner_hardyBasis_example1JA_hardyBasis,
    show ∀ k : ℕ, k + k = 2 * k from fun k ↦ by omega]
  simpa only [one_mul, pow_zero, one_div, zero_add] using
    (hasSum_ball_integral_mul_pow σ hσ_int hq1.le 0 2 (by norm_num) 1).tsum_eq

end FlippedTrace

/-! ### 6. Adjoint $\mathbf{A}^* = B + C$, Hilbert–Schmidt Property, and $C$ Case-1 Erratum -/

section AdjointAndErratum

private lemma one_sub_norm_le_star_circle_sub {q : ℂ} (z : Circle) {ζ : ℂ}
    (hζ : ζ ∈ ball (0 : ℂ) 1) : 1 - ‖q‖ ≤ ‖star (z : ℂ) - star (q * ζ)‖ := by
  have h1 : 1 - ‖star (q * ζ)‖ ≤ ‖star (z : ℂ) - star (q * ζ)‖ := by
    simpa [norm_star, Circle.norm_coe] using norm_sub_norm_le (star (z : ℂ)) (star (q * ζ))
  linarith [show ‖star (q * ζ)‖ ≤ ‖q‖ from (norm_star _).trans_le (norm_mul_ball_le hζ)]
private lemma star_circle_sub_star_mul_ne_zero {q : ℂ} (hq1 : ‖q‖ < 1) (z : Circle) {ζ : ℂ}
    (hζ : ζ ∈ ball (0 : ℂ) 1) : star (z : ℂ) - star (q * ζ) ≠ 0 :=
  norm_ne_zero_iff.mp ((sub_pos.mpr hq1).trans_le (one_sub_norm_le_star_circle_sub z hζ)).ne'
private lemma norm_antiDisk_div_star_circle_sub_le {q : ℂ} (hq1 : ‖q‖ < 1)
    (g : NegHardySpace Circle) (z : Circle) {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) 1) :
    ‖star q * (circleAntiDiskFunction g ζ / (star (z : ℂ) - star (q * ζ)))‖ ≤
      (‖q‖ / (1 - ‖q‖) * ‖g‖) * (1 - ‖ζ‖)⁻¹ := by
  have hζ1 : ‖ζ‖ < 1 := mem_ball_zero_iff.mp hζ
  have hg : ‖circleAntiDiskFunction g ζ‖ ≤ ‖g‖ * (1 - ‖ζ‖)⁻¹ :=
    (norm_circleAntiDiskFunction_le g hζ1).trans <| (div_eq_mul_inv _ _).trans_le <|
      mul_le_mul (mul_le_of_le_one_left (norm_nonneg g) hζ1.le)
        (inv_sqrt_one_sub_sq_le (norm_nonneg ζ) hζ1) (by positivity) (norm_nonneg g)
  rw [norm_mul, norm_star, div_eq_mul_inv, norm_mul, norm_inv]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul hg (inv_anti₀ (sub_pos.mpr hq1)
    (one_sub_norm_le_star_circle_sub z hζ)) (by positivity) (by positivity))
    (norm_nonneg q)).trans_eq (by rw [div_eq_mul_inv]; ring)
private lemma continuousOn_flip_diskFunction (g : NegHardySpace Circle) {r : ℂ} (hr : ‖r‖ ≤ 1) :
    ContinuousOn (fun ζ : ℂ ↦ (circleHardyEquiv (circleFlip g)).diskFunction (star (r * ζ)))
      (ball (0 : ℂ) 1) :=
  (circleHardyEquiv (circleFlip g)).analyticOnNhd_diskFunction.continuousOn.comp
    (continuous_star.comp (continuous_const.mul continuous_id)).continuousOn fun _ hζ ↦ by
      rw [mem_ball_zero_iff, norm_star, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hr).trans_lt (mem_ball_zero_iff.mp hζ)
private def example1AdjointBL2 : NegHardySpace Circle →L[ℂ] Lp ℂ 2 (TauCeti.haarProb Circle) :=
  mkBallLpCLM (conjComplexMeasure σ)
    (fun g z ζ ↦ star q * (circleAntiDiskFunction g ζ / (star (z : ℂ) - star (q * ζ))))
    (‖q‖ / (1 - ‖q‖)) (div_nonneg (norm_nonneg q) (sub_pos.mpr hq1).le)
    (by rw [variation_conjComplexMeasure]; exact hσ_int)
    (fun g₁ g₂ z ζ hζ ↦ by
      dsimp only
      rw [circleAntiDiskFunction_add g₁ g₂ (mem_ball_zero_iff.mp hζ), add_div, mul_add])
    (fun c g z ζ ↦ by rw [circleAntiDiskFunction_smul]; ring)
    (fun g z ↦ by
      have hcont : ContinuousOn (circleAntiDiskFunction g) (ball (0 : ℂ) 1) := by
        rw [show circleAntiDiskFunction g =
            fun w ↦ star w * (circleHardyEquiv (circleFlip g)).diskFunction (star w) from
          funext (circleAntiDiskFunction_def g)]
        exact continuous_star.continuousOn.mul
          (by simpa only [one_mul] using continuousOn_flip_diskFunction g norm_one.le)
      rw [variation_conjComplexMeasure]
      exact integrable_ball_of_continuousOn_bound (hσ_int.const_mul (‖q‖ / (1 - ‖q‖) * ‖g‖))
        (continuousOn_const.mul (hcont.div (continuous_const.sub
          (continuous_star.comp (continuous_const.mul continuous_id))).continuousOn
          fun ζ hζ ↦ star_circle_sub_star_mul_ne_zero hq1 z hζ))
        fun _ hζ ↦ norm_antiDisk_div_star_circle_sub_le hq1 g z hζ)
    (fun g z _ hζ ↦ norm_antiDisk_div_star_circle_sub_le hq1 g z hζ)
    (fun _ _ hζ ↦ continuous_const.mul (continuous_const.div
      ((continuous_star.comp continuous_subtype_val).sub continuous_const)
      fun z ↦ star_circle_sub_star_mul_ne_zero hq1 z hζ))
private lemma example1AdjointBL2_negHardyBasis_hasSum {q : ℂ} (hq1 : ‖q‖ < 1)
    {σ : ComplexMeasure ℂ}
    (hσ_int : IntegrableOn (fun ζ : ℂ ↦ (1 - ‖ζ‖)⁻¹) (ball (0 : ℂ) 1) σ.variation) (j : ℕ) :
    HasSum (fun k : ℕ ↦ (if k = 0 then (0 : ℂ) else star (q ^ k * diskMoment σ (k + j))) •
        (hardyBasis Circle (circlePosChar k) : Lp ℂ 2 (TauCeti.haarProb Circle)))
      (example1AdjointBL2 q σ hq1 hσ_int (negHardyBasis Circle (circleStrictChar j))) := by
  let c : ℕ → ℂ := fun k ↦ if k = 0 then 0 else star (q ^ k * diskMoment σ (k + j))
  have hc : Summable fun k : ℕ ↦ ‖c k‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      ((summable_norm_diskMoment hσ_int).comp_injective (add_left_injective j))
    dsimp only [c, Function.comp_def]; split_ifs
    · simp
    · rw [norm_star, norm_mul, norm_pow]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg q) hq1.le)
  obtain ⟨F, hF, hEq⟩ := mkBallLpCLM_eq_toLp (negHardyBasis Circle (circleStrictChar j))
  rw [show example1AdjointBL2 q σ hq1 hσ_int (negHardyBasis Circle (circleStrictChar j)) = _
    from hEq]
  refine (toLp_continuousMap_eq_tsum_zpow hc (fun k ↦ (k : ℤ)) F fun z ↦ ?_).congr_fun
    fun k ↦ by rw [coe_hardyBasis, coe_circlePosChar]
  simp_rw [PontryaginDual.zpowHom_apply, zpow_natCast, Circle.coe_pow]
  have hval : F z = star (∫ᵛ ζ in ball (0 : ℂ) 1,
      (q * star (z : ℂ)) * ζ ^ (j + 1) / (1 - (star (z : ℂ) * q) * ζ ^ 1)
      ∂[ContinuousLinearMap.mul ℝ ℂ; σ]) := by
    rw [hF z, show (fun ζ : ℂ ↦ star q * (circleAntiDiskFunction
          (negHardyBasis Circle (circleStrictChar j)) ζ / (star (z : ℂ) - star (q * ζ)))) =
        fun ζ : ℂ ↦ star (q * (ζ ^ (j + 1) / ((z : ℂ) - q * ζ))) from funext fun ζ ↦ by
      rw [circleAntiDiskFunction_negHardyBasis]
      conv_rhs => rw [star_mul, star_div₀, star_pow, star_sub, star_mul]
      rw [star_mul q ζ]; ring, setIntegral_conjComplexMeasure]
    refine congrArg star (VectorMeasure.setIntegral_congr_fun fun ζ _ ↦ ?_)
    rw [star_star, pow_one, div_eq_mul_inv, inv_circle_sub_eq z (q * ζ), mul_assoc]; ring
  have hstar : HasSum (fun n : ℕ ↦
      star (q ^ (n + 1) * diskMoment σ ((n + 1) + j)) * (z : ℂ) ^ (n + 1)) (F z) := by
    rw [hval]
    refine ((Complex.conjCLE : ℂ →L[ℝ] ℂ).hasSum (hasSum_ball_integral_mul_pow σ hσ_int
      (by rw [norm_mul, norm_star, Circle.norm_coe, one_mul]; exact hq1.le :
        ‖star (z : ℂ) * q‖ ≤ 1) (j + 1) 1 le_rfl (q * star (z : ℂ)))).congr_fun fun n ↦ ?_
    change _ =
      star ((q * star (z : ℂ)) * (star (z : ℂ) * q) ^ n * diskMoment σ (j + 1 + 1 * n))
    rw [show (q * star (z : ℂ)) * (star (z : ℂ) * q) ^ n * diskMoment σ (j + 1 + 1 * n) =
        (q ^ (n + 1) * diskMoment σ ((n + 1) + j)) * star (z : ℂ) ^ (n + 1) by
      rw [mul_pow, one_mul, pow_succ', pow_succ']; ring_nf]
    simp_rw [star_mul, star_pow, star_star]; ring
  simpa only [Finset.sum_range_one, c, ↓reduceIte, zero_mul, add_zero] using
    (hasSum_nat_add_iff (f := fun k : ℕ ↦ c k * (z : ℂ) ^ k) 1).mp
      (hstar.congr_fun fun n ↦ by simp [c])

/-- The integral operator `B : NegHardySpace Circle →L[ℂ] HardySpace Circle` in `A^* = B + C`. -/
def example1AdjointB : NegHardySpace Circle →L[ℂ] HardySpace Circle :=
  restrictSubmoduleCLM (negHardyBasis Circle) circleStrictChar circleStrictChar_surjective
    (isClosed_hardySubmodule Circle) (example1AdjointBL2 q σ hq1 hσ_int) fun j ↦
      mem_of_hasSum_smul (isClosed_hardySubmodule Circle)
        (example1AdjointBL2_negHardyBasis_hasSum hq1 hσ_int j)

/-- Almost-everywhere integral formula for `example1AdjointB`. -/
theorem coeFn_example1AdjointB (g : NegHardySpace Circle) :
    ((example1AdjointB q σ hq1 hσ_int g : Lp ℂ 2 (TauCeti.haarProb Circle)) : Circle → ℂ)
        =ᵐ[TauCeti.haarProb Circle]
      fun z : Circle ↦ star q * ∫ᵛ ζ in Metric.ball (0 : ℂ) 1,
        circleAntiDiskFunction g ζ / (star (z : ℂ) - star (q * ζ))
        ∂[ContinuousLinearMap.mul ℝ ℂ; conjComplexMeasure σ] :=
  (coeFn_mkBallLpCLM g).trans (Eventually.of_forall fun _ ↦ by
    dsimp only
    rw [VectorMeasure.integral_const_mul])

/-- Matrix entries of `example1AdjointB`: `0` for `k = 0`, `star (q ^ k * diskMoment σ (k + j))`
for `k ≥ 1`. -/
theorem inner_hardyBasis_example1AdjointB_negHardyBasis (k j : ℕ) :
    ⟪hardyBasis Circle (circlePosChar k),
        example1AdjointB q σ hq1 hσ_int (negHardyBasis Circle (circleStrictChar j))⟫_ℂ =
      if k = 0 then 0 else star (q ^ k * diskMoment σ (k + j)) := by
  rw [Submodule.coe_inner]
  exact inner_subHilbertBasis_of_hasSum (hardyBasis Circle) circlePosChar_injective
    (example1AdjointBL2_negHardyBasis_hasSum hq1 hσ_int j) k

private lemma norm_circleFlip_diskFunction_le (g : NegHardySpace Circle) {ζ : ℂ}
    (hζ : ζ ∈ ball (0 : ℂ) 1) :
    ‖(circleHardyEquiv (circleFlip g)).diskFunction (star ζ)‖ ≤ ‖g‖ * (1 - ‖ζ‖)⁻¹ := by
  have hζ1 : ‖ζ‖ < 1 := mem_ball_zero_iff.mp hζ
  have h1 := (circleHardyEquiv (circleFlip g)).norm_diskFunction_le
    (by simpa [norm_star] using hζ1 : ‖star ζ‖ < 1)
  rw [circleHardyEquiv.norm_map, circleFlip.norm_map, norm_star, div_eq_mul_inv] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left (inv_sqrt_one_sub_sq_le (norm_nonneg ζ) hζ1)
    (norm_nonneg g))

/-- Repaired rank-one constant term `C : NegHardySpace Circle →L[ℂ] HardySpace Circle` in
`A^* = B + C`. -/
def example1AdjointC (σ : ComplexMeasure ℂ)
    (hσ_int : IntegrableOn (fun ζ : ℂ ↦ (1 - ‖ζ‖)⁻¹) (Metric.ball (0 : ℂ) 1) σ.variation) :
    NegHardySpace Circle →L[ℂ] HardySpace Circle :=
  (mkBallScalarCLM (conjComplexMeasure σ)
    (fun g ζ ↦ (circleHardyEquiv (circleFlip g)).diskFunction (star ζ))
    (fun ζ ↦ (1 - ‖ζ‖)⁻¹) 1 (by rw [variation_conjComplexMeasure]; exact hσ_int)
    (fun g₁ g₂ ζ hζ ↦ by
      dsimp only; rw [map_add, map_add, TauCeti.HardySpace.diskFunction_add _ _
        (by simpa [norm_star] using mem_ball_zero_iff.mp hζ)])
    (fun c g ζ ↦ by rw [map_smul, map_smul, TauCeti.HardySpace.diskFunction_smul])
    (fun g ↦ by
      rw [variation_conjComplexMeasure]
      exact integrable_ball_of_continuousOn_bound (hσ_int.const_mul ‖g‖)
        (by simpa only [one_mul] using continuousOn_flip_diskFunction g norm_one.le)
        fun _ hζ ↦ norm_circleFlip_diskFunction_le g hζ)
    fun g _ hζ ↦ (norm_circleFlip_diskFunction_le g hζ).trans_eq (by ring)).smulRight
    (hardyBasis Circle (circlePosChar 0))

/-- Definitional evaluation of `example1AdjointC`. -/
theorem example1AdjointC_apply (σ : ComplexMeasure ℂ)
    (hσ_int : IntegrableOn (fun ζ : ℂ ↦ (1 - ‖ζ‖)⁻¹) (Metric.ball (0 : ℂ) 1) σ.variation)
    (g : NegHardySpace Circle) :
    example1AdjointC σ hσ_int g =
      (∫ᵛ ζ in Metric.ball (0 : ℂ) 1,
          (circleHardyEquiv (circleFlip g)).diskFunction (star ζ)
          ∂[ContinuousLinearMap.mul ℝ ℂ; conjComplexMeasure σ]) •
        hardyBasis Circle (circlePosChar 0) := by rfl

/-- Matrix entries of `example1AdjointC`: `star (diskMoment σ j)` for `k = 0`, `0` for `k ≥ 1`. -/
theorem inner_hardyBasis_example1AdjointC_negHardyBasis (σ : ComplexMeasure ℂ)
    (hσ_int : IntegrableOn (fun ζ : ℂ ↦ (1 - ‖ζ‖)⁻¹) (Metric.ball (0 : ℂ) 1) σ.variation)
    (k j : ℕ) :
    ⟪hardyBasis Circle (circlePosChar k),
        example1AdjointC σ hσ_int (negHardyBasis Circle (circleStrictChar j))⟫_ℂ =
      if k = 0 then star (diskMoment σ j) else 0 := by
  rw [example1AdjointC_apply, Submodule.coe_inner, Submodule.coe_smul, inner_smul_right,
    ← Submodule.coe_inner, show (fun ζ : ℂ ↦ (circleHardyEquiv
        (circleFlip (negHardyBasis Circle (circleStrictChar j)))).diskFunction (star ζ)) =
      fun ζ : ℂ ↦ star (ζ ^ j) from funext fun ζ ↦ by
        rw [circleFlip_negBasis, circleHardyEquiv_circlePosBasis,
          TauCeti.HardySpace.diskFunction_hardyBasis, star_pow],
    setIntegral_conjComplexMeasure]
  simp only [star_star, diskMoment_def]
  by_cases hk : k = 0
  · subst hk; rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), inner_self_eq_norm_sq_to_K,
      (hardyBasis Circle).orthonormal.norm_eq_one _]; simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk), (hardyBasis Circle).orthonormal.inner_eq_zero
      (fun h ↦ hk (circlePosChar_injective h)), mul_zero]

/-- **Repaired adjoint identity**: `example1AdjointB + example1AdjointC = example1OpA.adjoint`. -/
theorem example1AdjointB_add_example1AdjointC_eq_adjoint :
    example1AdjointB q σ hq1 hσ_int + example1AdjointC σ hσ_int =
      ContinuousLinearMap.adjoint (example1OpA q σ hq1 hσ_int) := by
  refine (negHardyBasis Circle).ext_inner_apply (hardyBasis Circle) fun χ ξ ↦ ?_
  obtain ⟨k, rfl⟩ := circlePosChar_surjective χ; obtain ⟨j, rfl⟩ := circleStrictChar_surjective ξ
  rw [add_apply, inner_add_right, inner_hardyBasis_example1AdjointB_negHardyBasis,
    inner_hardyBasis_example1AdjointC_negHardyBasis, ContinuousLinearMap.adjoint_inner_right,
    ← inner_conj_symm, inner_negHardyBasis_example1OpA_hardyBasis, ← RCLike.star_def]
  by_cases hk : k = 0 <;> simp [hk]

/-- `example1AdjointB q σ hq1 hσ_int + example1AdjointC σ hσ_int` is Hilbert–Schmidt. -/
theorem isHilbertSchmidt_example1Adjoint :
    (example1AdjointB q σ hq1 hσ_int + example1AdjointC σ hσ_int).IsHilbertSchmidt := by
  rw [example1AdjointB_add_example1AdjointC_eq_adjoint]
  exact (isHilbertSchmidt_example1OpA q σ hq1 hσ_int).adjoint

/-- Square-summability of the matrix entries of `example1AdjointB + example1AdjointC`. -/
theorem summable_norm_sq_matrix_example1Adjoint :
    Summable fun p : ℕ × ℕ ↦
      ‖⟪hardyBasis Circle (circlePosChar p.2),
        (example1AdjointB q σ hq1 hσ_int + example1AdjointC σ hσ_int)
          (negHardyBasis Circle (circleStrictChar p.1))⟫_ℂ‖ ^ 2 := by
  have hentry (k j : ℕ) : ‖⟪hardyBasis Circle (circlePosChar k),
      (example1AdjointB q σ hq1 hσ_int + example1AdjointC σ hσ_int)
        (negHardyBasis Circle (circleStrictChar j))⟫_ℂ‖ ^ 2 =
      (‖q‖ ^ 2) ^ k * ‖diskMoment σ (k + j)‖ ^ 2 := by
    rw [example1AdjointB_add_example1AdjointC_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
      ← inner_conj_symm, inner_negHardyBasis_example1OpA_hardyBasis, ← RCLike.star_def, norm_star,
      norm_mul, norm_pow, mul_pow, ← pow_mul, mul_comm k 2, pow_mul]
  have hγ := (memℓp_two_iff _).mp (memℓp_diskMoment hσ_int)
  have hqsq : Summable fun k : ℕ ↦ (‖q‖ ^ 2) ^ k :=
    summable_geometric_of_lt_one (sq_nonneg _) (by rw [sq_lt_one_iff₀ (norm_nonneg q)]; exact hq1)
  have hinj : Function.Injective (fun p : ℕ × ℕ ↦ (p.2, p.2 + p.1)) := by
    rintro ⟨j₁, k₁⟩ ⟨j₂, k₂⟩ h; obtain ⟨rfl, hsum⟩ := Prod.mk.inj h
    exact Prod.ext (add_left_cancel hsum) rfl
  have hprod := (hqsq.mul_of_nonneg hγ (fun _ ↦ pow_nonneg (sq_nonneg _) _)
    (fun _ ↦ sq_nonneg _)).comp_injective hinj
  exact hprod.congr fun p ↦ (hentry p.2 p.1).symm

private lemma norm_antiDisk_mul_div_star_le {q : ℂ} (hq1 : ‖q‖ < 1)
    (g : NegHardySpace Circle) {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) 1) :
    ‖circleAntiDiskFunction g (q * ζ) / star (q * ζ)‖ ≤ (Real.sqrt (1 - ‖q‖ ^ 2))⁻¹ * ‖g‖ := by
  by_cases hqz : q * ζ = 0
  · rw [hqz, star_zero, div_zero, norm_zero]; positivity
  · have hqζ_le := norm_mul_ball_le (q := q) hζ
    have h2 : ‖circleAntiDiskFunction g (q * ζ) / star (q * ζ)‖ ≤
        ‖g‖ / Real.sqrt (1 - ‖q * ζ‖ ^ 2) := by
      rw [norm_div, norm_star, div_le_iff₀ (norm_pos_iff.mpr hqz)]
      exact (norm_circleAntiDiskFunction_le g (hqζ_le.trans_lt hq1)).trans_eq (by ring)
    have hsqrt : 0 < Real.sqrt (1 - ‖q‖ ^ 2) := Real.sqrt_pos.mpr (by nlinarith [norm_nonneg q])
    exact h2.trans <| (div_le_div_of_nonneg_left (norm_nonneg g) hsqrt
      (Real.sqrt_le_sqrt (by nlinarith [norm_nonneg q, norm_nonneg (q * ζ)]))).trans_eq
      (by rw [div_eq_mul_inv, mul_comm])
private lemma example1AdjointCLiteral_integrable {q : ℂ} (hq1 : ‖q‖ < 1)
    (σ : ComplexMeasure ℂ) (g : NegHardySpace Circle) :
    Integrable (fun ζ : ℂ ↦ circleAntiDiskFunction g (q * ζ) / star (q * ζ))
      ((conjComplexMeasure σ).variation.restrict (ball (0 : ℂ) 1)) := by
  rw [variation_conjComplexMeasure]
  by_cases hq : q = 0
  · simp [hq]
  · have hInd : (fun ζ : ℂ ↦ circleAntiDiskFunction g (q * ζ) / star (q * ζ)) =
        Set.indicator {0}ᶜ (fun ζ ↦ (circleHardyEquiv (circleFlip g)).diskFunction
          (star (q * ζ))) := funext fun ζ ↦ if hζ : ζ = 0 then by simp [hζ] else by
      rw [Set.indicator_of_mem (Set.mem_compl_singleton_iff.mpr hζ)]
      exact circleAntiDiskFunction_div_star_eq g (mul_ne_zero hq hζ)
    rw [hInd]
    refine Integrable.of_bound (((continuousOn_flip_diskFunction g hq1.le).aestronglyMeasurable
      measurableSet_ball).indicator (measurableSet_singleton 0).compl)
      ((Real.sqrt (1 - ‖q‖ ^ 2))⁻¹ * ‖g‖) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with ζ hζ
    rw [← hInd]; exact norm_antiDisk_mul_div_star_le hq1 g hζ

/-- The paper's literal operator `C_lit` from `main.tex:593`. -/
def example1AdjointCLiteral (q : ℂ) (σ : ComplexMeasure ℂ) (hq1 : ‖q‖ < 1) :
    NegHardySpace Circle →L[ℂ] HardySpace Circle :=
  (mkBallScalarCLM (conjComplexMeasure σ)
    (fun g ζ ↦ circleAntiDiskFunction g (q * ζ) / star (q * ζ)) (fun _ ↦ 1)
    (Real.sqrt (1 - ‖q‖ ^ 2))⁻¹
    (by rw [variation_conjComplexMeasure]; exact integrableOn_const (hs := measure_ne_top _ _))
    (fun g₁ g₂ ζ hζ ↦ by
      dsimp only
      rw [circleAntiDiskFunction_add g₁ g₂ ((norm_mul_ball_le hζ).trans_lt hq1), add_div])
    (fun c g ζ ↦ by rw [circleAntiDiskFunction_smul, mul_div_assoc])
    (example1AdjointCLiteral_integrable hq1 σ)
    fun g _ hζ ↦ (norm_antiDisk_mul_div_star_le hq1 g hζ).trans_eq (mul_one _).symm).smulRight
    (hardyBasis Circle (circlePosChar 0))

/-- Definitional evaluation of `example1AdjointCLiteral`. -/
theorem example1AdjointCLiteral_apply (q : ℂ) (σ : ComplexMeasure ℂ) (hq1 : ‖q‖ < 1)
    (g : NegHardySpace Circle) :
    example1AdjointCLiteral q σ hq1 g =
      (∫ᵛ ζ in Metric.ball (0 : ℂ) 1, circleAntiDiskFunction g (q * ζ) / star (q * ζ)
          ∂[ContinuousLinearMap.mul ℝ ℂ; conjComplexMeasure σ]) •
        hardyBasis Circle (circlePosChar 0) := by rfl

end AdjointAndErratum

end WithExample1Params

section ErrataCounterexamples

/-- **Case-1 Source Erratum on `φ_n`**: at `q = 1 / 2`, `σ = VectorMeasure.dirac (1 / 2) 1`,
`n = 1`, `z = 1`, the literal integral gives `2` while the series and repaired integral give
`1`. -/
theorem example1_phin_literal_counterexample :
    let q : ℂ := 1 / 2
    let σ : ComplexMeasure ℂ := VectorMeasure.dirac (1 / 2 : ℂ) (1 : ℂ)
    let n : ℕ := 1
    let z : Circle := 1
    have hq1 : ‖q‖ < 1 := by norm_num [q]
    have hσ_int : IntegrableOn (fun ζ : ℂ ↦ (1 - ‖ζ‖)⁻¹) (Metric.ball (0 : ℂ) 1) σ.variation := by
      rw [VectorMeasure.variation_dirac, eNorm_one, one_smul]
      exact (MeasureTheory.integrable_dirac (a := (1 / 2 : ℂ)) eNorm_lt_top).integrableOn
    ⟪negHardyBasis Circle (circleStrictChar 0),
        example1Phi q σ hq1 hσ_int n⟫_ℂ = diskMoment σ (n + 0) ∧
      (∫ᵛ ζ in Metric.ball (0 : ℂ) 1,
        ζ ^ (n - 1) / (1 - star (z : ℂ) * ζ) ∂[ContinuousLinearMap.mul ℝ ℂ; σ]) = 2 ∧
      (∑' j : ℕ, diskMoment σ (n + j) * star (z : ℂ) ^ (j + 1)) = 1 ∧
      (∫ᵛ ζ in Metric.ball (0 : ℂ) 1,
        ζ ^ n * star (z : ℂ) / (1 - star (z : ℂ) * ζ) ∂[ContinuousLinearMap.mul ℝ ℂ; σ]) = 1 ∧
      (1 : ℂ) ≠ 2 := by
  intro q σ n z hq1 hσ_int
  have hrep : (∫ᵛ ζ in ball (0 : ℂ) 1, ζ ^ n * star (z : ℂ) / (1 - star (z : ℂ) * ζ)
      ∂[ContinuousLinearMap.mul ℝ ℂ; σ]) = 1 := by
    dsimp only [σ, n, z]; rw [setIntegral_ball_dirac_half]; simp [Circle.coe_one]; norm_num
  refine ⟨inner_negHardyBasis_example1Phi q σ hq1 hσ_int n 0, ?_,
    (hasSum_example1Phi_boundary σ hσ_int n z).tsum_eq.trans hrep, hrep, by norm_num⟩
  dsimp only [σ, n, z]; rw [setIntegral_ball_dirac_half]; simp [Circle.coe_one]; norm_num

/-- **Case-1 Source Erratum on `C`**: at `q = 1 / 2` and `σ = VectorMeasure.dirac (1 / 2) 1`,
the `(0, 1)` entry of `example1AdjointB + example1AdjointCLiteral` equals `1 / 4`, whereas that of
`example1OpA.adjoint` equals `1 / 2`. -/
theorem example1_adjoint_literal_counterexample :
    let q : ℂ := 1 / 2
    let σ : ComplexMeasure ℂ := VectorMeasure.dirac (1 / 2 : ℂ) (1 : ℂ)
    have hq1 : ‖q‖ < 1 := by norm_num [q]
    have hσ_int : IntegrableOn (fun ζ : ℂ ↦ (1 - ‖ζ‖)⁻¹) (Metric.ball (0 : ℂ) 1) σ.variation := by
      rw [VectorMeasure.variation_dirac, eNorm_one, one_smul]
      exact (MeasureTheory.integrable_dirac (a := (1 / 2 : ℂ)) eNorm_lt_top).integrableOn
    ⟪hardyBasis Circle (circlePosChar 0),
        (example1AdjointB q σ hq1 hσ_int + example1AdjointCLiteral q σ hq1)
          (negHardyBasis Circle (circleStrictChar 1))⟫_ℂ = 1 / 4 ∧
      ⟪hardyBasis Circle (circlePosChar 0),
        (ContinuousLinearMap.adjoint (example1OpA q σ hq1 hσ_int))
          (negHardyBasis Circle (circleStrictChar 1))⟫_ℂ = 1 / 2 ∧
      example1AdjointB q σ hq1 hσ_int + example1AdjointCLiteral q σ hq1 ≠
        ContinuousLinearMap.adjoint (example1OpA q σ hq1 hσ_int) := by
  intro q σ hq1 hσ_int
  have hLHS : ⟪hardyBasis Circle (circlePosChar 0), (example1AdjointB q σ hq1 hσ_int +
      example1AdjointCLiteral q σ hq1) (negHardyBasis Circle (circleStrictChar 1))⟫_ℂ =
      1 / 4 := by
    rw [add_apply, inner_add_right, inner_hardyBasis_example1AdjointB_negHardyBasis,
      example1AdjointCLiteral_apply, Submodule.coe_inner, Submodule.coe_smul, inner_smul_right,
      ← Submodule.coe_inner, inner_self_eq_norm_sq_to_K,
      (hardyBasis Circle).orthonormal.norm_eq_one]
    dsimp only [σ, q]; rw [conjComplexMeasure_dirac, star_one, setIntegral_ball_dirac_half]
    simp only [circleAntiDiskFunction_negHardyBasis, star_mul',
      show star (1 / 2 : ℂ) = 1 / 2 by norm_num]; norm_num
  have hRHS : ⟪hardyBasis Circle (circlePosChar 0),
      (ContinuousLinearMap.adjoint (example1OpA q σ hq1 hσ_int))
        (negHardyBasis Circle (circleStrictChar 1))⟫_ℂ = 1 / 2 := by
    rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm,
      inner_negHardyBasis_example1OpA_hardyBasis, ← RCLike.star_def, pow_zero, one_mul, zero_add,
      diskMoment_def]
    dsimp only [σ]; rw [setIntegral_ball_dirac_half]
    simp only [pow_one, show star (1 / 2 : ℂ) = 1 / 2 by norm_num]
  refine ⟨hLHS, hRHS, fun heq ↦ ?_⟩
  rw [heq, hRHS] at hLHS; norm_num at hLHS

end ErrataCounterexamples

end Papers.arxiv_2208_06215

end

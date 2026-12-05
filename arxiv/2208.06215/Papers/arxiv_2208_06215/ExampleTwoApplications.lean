module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. R. Mirotin, "$\\mu$-Hankel Operators on
   Compact Abelian Groups", arXiv:2208.06215, https://arxiv.org/abs/2208.06215. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.HardySpace.CarlesonEmbedding
public import Mathlib.Data.List.TFAE
public import Mathlib.MeasureTheory.Measure.Complex
public import Papers.arxiv_2208_06215.ExampleTwo

import Papers.arxiv_2208_06215.Boundedness
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.VectorMeasure.Integral
import Mathlib.MeasureTheory.VectorMeasure.SetIntegral
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
import TauCeti.MeasureTheory.VectorMeasure.Integral
import TauCeti.MeasureTheory.VectorMeasure.ScalarIntegral

/-!
# Example 2 Applications: Widom's Theorem and Carleson Sufficiency (`arXiv:2208.06215v1`)

Unconditional Lean 4 formalization of the second half of Example 2 (`main.tex:649-651`) on
`Circle` (`|q| = 1`, `qCircle : Circle`) under standard Lean axioms, building on `ExampleTwo`:

1. **Widom's theorem (`example2_widom_iff`, `example2_widom_tfae`)**:
   For a finite positive measure $\\sigma$ supported in $(-1, 1) \\subset \\mathbb{D}$,
   boundedness of $\\Gamma$ (and `A`, and `example2Form` on `hardyTrigSpan Circle`) is
   equivalent to $\\exists b > 0, \\forall n, \\gamma_n < b / (n + 1)$, proved unconditionally
   via Szegő kernels + layer-cake and `exists_circleGamma_of_fourier_bound`.
2. **Carleson sufficiency (`example2_carleson_sufficiency`)**:
   Bounded `Γ`, `H`, and $\\mu$-Hankel `A` for disk Carleson complex measures via
   `PaperLib.Analysis.Complex.HardySpace.CarlesonEmbedding`.
3. **Concrete non-vacuity witnesses (`example2_nonvacuity_dirac_carleson`,
   `example2_nonvacuity_dirac_widom`)**:
   Joint satisfiability witnesses constructed from Dirac measures at `0 : ℂ`.
-/

public section

noncomputable section

namespace Papers.arxiv_2208_06215

open CompactAbelianHardy MeasureTheory InnerProductSpace Filter Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal Papers.arxiv_2208_06215

private lemma mem_ball0 {ζ : ℂ} (h : ζ ∈ Metric.ball (0 : ℂ) 1) : ‖ζ‖ < 1 := by
  simpa only [Metric.mem_ball, dist_zero_right] using h

/-! ### 3. Widom's Theorem on `(-1, 1)` (Unconditional Proof) -/

section Widom

/-- Real moment $\gamma_n(\sigma) := \int_{\mathbb{D}} (\mathrm{Re}\,\zeta)^n \, d\sigma(\zeta)$
of a positive Borel measure `σ` on `ℂ`. -/
def posMoment (σ : Measure ℂ) (n : ℕ) : ℝ :=
  ∫ ζ in Metric.ball (0 : ℂ) 1, (ζ.re) ^ n ∂σ

/-- Definitional unfolding of `posMoment`. -/
theorem posMoment_def (σ : Measure ℂ) (n : ℕ) :
    posMoment σ n = ∫ ζ in Metric.ball (0 : ℂ) 1, (ζ.re) ^ n ∂σ := by rfl

/-- When `σ` is supported in `(-1, 1) ⊂ 𝔻`, `example2DiskMoment` of
`(VectorMeasure.scalarMeasureOfReal σ.toSignedMeasure : ComplexMeasure ℂ)` equals
`(posMoment σ n : ℂ)`. -/
theorem example2DiskMoment_ofReal_eq_posMoment (σ : Measure ℂ) [IsFiniteMeasure σ]
    (hσ_supp : σ (Complex.ofReal '' Set.Ioo (-1 : ℝ) 1)ᶜ = 0) (n : ℕ) :
    example2DiskMoment (VectorMeasure.scalarMeasureOfReal σ.toSignedMeasure : ComplexMeasure ℂ)
        n = (posMoment σ n : ℂ) := by
  let σ_c : ComplexMeasure ℂ := VectorMeasure.scalarMeasureOfReal σ.toSignedMeasure
  have hae : ∀ᵐ ζ ∂σ_c.variation,
      ζ ∈ Metric.ball (0 : ℂ) 1 → ζ ^ n = (((ζ.re) ^ n : ℝ) : ℂ) := by
    rw [VectorMeasure.variation_scalarMeasureOfReal, Measure.variation_toSignedMeasure]
    filter_upwards [ae_iff.mpr hσ_supp] with ζ hζ _
    rcases hζ with ⟨t, _, rfl⟩; simp [Complex.ofReal_pow]
  have hind :
      (Metric.ball (0 : ℂ) 1).indicator (fun ζ : ℂ ↦ (((ζ.re) ^ n : ℝ) : ℂ)) =
        fun ζ ↦ (((Metric.ball (0 : ℂ) 1).indicator (fun ζ : ℂ ↦ (ζ.re) ^ n) ζ : ℝ) : ℂ) := by
    funext ζ; by_cases hζ : ζ ∈ Metric.ball (0 : ℂ) 1 <;> simp [hζ]
  have hof :
      ∫ᵛ ζ : ℂ,
          (((Metric.ball (0 : ℂ) 1).indicator (fun ζ : ℂ ↦ (ζ.re) ^ n) ζ : ℝ) : ℂ)
          ∂[ContinuousLinearMap.mul ℝ ℂ; VectorMeasure.scalarMeasureOfReal σ.toSignedMeasure] =
        ((∫ᵛ ζ : ℂ, (Metric.ball (0 : ℂ) 1).indicator (fun ζ : ℂ ↦ (ζ.re) ^ n) ζ
          ∂[ContinuousLinearMap.mul ℝ ℝ; σ.toSignedMeasure] : ℝ) : ℂ) :=
    VectorMeasure.integral_ofReal_scalarMeasureOfReal (𝕜 := ℂ)
  rw [example2DiskMoment_def]
  change ∫ᵛ ζ in Metric.ball (0 : ℂ) 1, ζ ^ n ∂[ContinuousLinearMap.mul ℝ ℂ; σ_c] = _
  rw [VectorMeasure.setIntegral_congr_ae hae, ← VectorMeasure.integral_indicator measurableSet_ball]
  dsimp only [σ_c]
  rw [hind, hof, VectorMeasure.integral_mul_toSignedMeasure,
    MeasureTheory.integral_indicator measurableSet_ball]; rfl

private lemma abs_mul_re_lt_one {t : ℝ} (ht : |t| < 1) {ζ : ℂ} (hζ : ζ ∈ Metric.ball (0 : ℂ) 1) :
    |t * ζ.re| < 1 := by
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg t)
    ((Complex.abs_re_le_norm ζ).trans (mem_ball0 hζ).le)).trans_lt ht

private lemma one_sub_abs_le_one_sub_mul_re {t : ℝ} {ζ : ℂ} (hζ : ζ ∈ Metric.ball (0 : ℂ) 1) :
    1 - |t| ≤ 1 - t * ζ.re := by
  have hmul : t * ζ.re ≤ |t| := (le_abs_self _).trans <| by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg t) ((Complex.abs_re_le_norm ζ).trans (mem_ball0 hζ).le)
  linarith

private lemma hasSum_integral_ball_geom {σ : Measure ℂ} [IsFiniteMeasure σ]
    {t : ℝ} (ht : |t| < 1) {g : ℂ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hg_cont : ContinuousOn g (Metric.ball (0 : ℂ) 1))
    (hg_bd : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, |g ζ| ≤ C) :
    HasSum (fun n : ℕ ↦ t ^ n * ∫ ζ in Metric.ball (0 : ℂ) 1, g ζ * (ζ.re) ^ n ∂σ)
      (∫ ζ in Metric.ball (0 : ℂ) 1, g ζ * (1 - t * ζ.re)⁻¹ ∂σ) := by
  have hs : HasSum (fun n : ℕ ↦ ∫ ζ in Metric.ball (0 : ℂ) 1, t ^ n * (g ζ * (ζ.re) ^ n) ∂σ)
      (∫ ζ in Metric.ball (0 : ℂ) 1, g ζ * (1 - t * ζ.re)⁻¹ ∂σ) := by
    refine MeasureTheory.hasSum_integral_of_dominated_convergence
      (fun n _ ↦ C * |t| ^ n) (fun n ↦ ContinuousOn.aestronglyMeasurable
        (continuousOn_const.mul (hg_cont.mul (Continuous.continuousOn
          (by fun_prop : Continuous fun ζ : ℂ ↦ ζ.re ^ n)))) measurableSet_ball)
      (fun n ↦ ?_) (Eventually.of_forall fun _ ↦
        (summable_geometric_of_lt_one (abs_nonneg t) ht).mul_left C)
      (integrableOn_const (μ := σ) (s := Metric.ball (0 : ℂ) 1) (hs := measure_ne_top σ _)) ?_
    · filter_upwards [ae_restrict_mem measurableSet_ball] with ζ hζ
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_pow]
      calc |t| ^ n * (|g ζ| * |ζ.re| ^ n)
          ≤ |t| ^ n * (C * 1) := mul_le_mul_of_nonneg_left (mul_le_mul (hg_bd ζ hζ)
            (pow_le_one₀ (abs_nonneg _) ((Complex.abs_re_le_norm ζ).trans (mem_ball0 hζ).le))
            (by positivity) hC) (by positivity)
        _ = C * |t| ^ n := by ring
    · filter_upwards [ae_restrict_mem measurableSet_ball] with ζ hζ
      have hlt : ‖t * ζ.re‖ < 1 := by rw [Real.norm_eq_abs]; exact abs_mul_re_lt_one ht hζ
      exact ((hasSum_geometric_of_norm_lt_one hlt).mul_left (g ζ)).congr_fun
        fun n ↦ by rw [mul_pow]; ring
  exact hs.congr_fun fun n ↦ (integral_const_mul (t ^ n) _).symm

private lemma inner_szegoVec_gamma_szegoVec {σ : Measure ℂ} [IsFiniteMeasure σ]
    {Γ : HardySpace Circle →L[ℂ] HardySpace Circle}
    (hΓ : ∀ j k : ℕ,
      ⟪hardyBasis Circle (circlePosChar j), Γ (hardyBasis Circle (circlePosChar k))⟫_ℂ =
        (posMoment σ (j + k) : ℂ))
    {t : ℝ} (ht : |t| < 1) :
    ⟪szegoVec (t : ℂ), Γ (szegoVec (t : ℂ))⟫_ℂ =
      ((∫ ζ in Metric.ball (0 : ℂ) 1, ((1 - t * ζ.re) ^ 2)⁻¹ ∂σ : ℝ) : ℂ) := by
  have ht_c : ‖(t : ℂ)‖ < 1 := by simpa [Complex.norm_real, Real.norm_eq_abs] using ht
  have hsum_inner : ∀ m : ℕ,
      ⟪hardyBasis Circle (circlePosChar m), Γ (szegoVec (t : ℂ))⟫_ℂ =
        ((∫ ζ in Metric.ball (0 : ℂ) 1, (ζ.re) ^ m * (1 - t * ζ.re)⁻¹ ∂σ : ℝ) : ℂ) := by
    intro m
    let L₁ := (innerSL ℂ (hardyBasis Circle (circlePosChar m))).comp Γ
    have h1 : HasSum (fun n : ℕ ↦ (t : ℂ) ^ n * (posMoment σ (m + n) : ℂ))
        ⟪hardyBasis Circle (circlePosChar m), Γ (szegoVec (t : ℂ))⟫_ℂ := by
      rw [szegoVec_def]
      refine ((summable_szegoVec ht_c).hasSum.map L₁ L₁.continuous).congr_fun fun n ↦ ?_
      change _ = ⟪hardyBasis Circle (circlePosChar m),
        Γ ((t : ℂ) ^ n • hardyBasis Circle (circlePosChar n))⟫_ℂ
      rw [map_smul, inner_smul_right (𝕜 := ℂ) (hardyBasis Circle (circlePosChar m)), hΓ m n]
    have h2 : HasSum (fun n : ℕ ↦ (t : ℂ) ^ n * (posMoment σ (m + n) : ℂ))
        ((∫ ζ in Metric.ball (0 : ℂ) 1, (ζ.re) ^ m * (1 - t * ζ.re)⁻¹ ∂σ : ℝ) : ℂ) := by
      have hhs := (hasSum_integral_ball_geom (σ := σ) ht zero_le_one
        (Continuous.continuousOn (by fun_prop : Continuous fun ζ : ℂ ↦ ζ.re ^ m))
        fun ζ hζ ↦ by
          rw [abs_pow]
          exact pow_le_one₀ (abs_nonneg _) ((Complex.abs_re_le_norm ζ).trans (mem_ball0 hζ).le)).map
        Complex.ofRealCLM Complex.ofRealCLM.continuous
      refine hhs.congr_fun fun n ↦ ?_
      simp only [Function.comp_apply, Complex.ofRealCLM_apply, Complex.ofReal_mul,
        Complex.ofReal_pow, posMoment_def]
      congr 2; exact setIntegral_congr_fun measurableSet_ball fun ζ _ ↦ pow_add ζ.re m n
    exact h1.unique h2
  let L₂ : HardySpace Circle →L[ℝ] ℂ :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp ((innerSL ℂ (Γ (szegoVec (t : ℂ)))).restrictScalars ℝ)
  have hL₂ : ∀ x : HardySpace Circle, L₂ x = ⟪x, Γ (szegoVec (t : ℂ))⟫_ℂ := fun x ↦ by
    change star ⟪Γ (szegoVec (t : ℂ)), x⟫_ℂ = _; rw [← starRingEnd_apply, inner_conj_symm]
  have h3 : HasSum (fun m : ℕ ↦
      ((t ^ m * ∫ ζ in Metric.ball (0 : ℂ) 1, (1 - t * ζ.re)⁻¹ * (ζ.re) ^ m ∂σ : ℝ) : ℂ))
      ⟪szegoVec (t : ℂ), Γ (szegoVec (t : ℂ))⟫_ℂ := by
    rw [← hL₂ (szegoVec (t : ℂ)), szegoVec_def]
    refine ((summable_szegoVec ht_c).hasSum.map L₂ L₂.continuous).congr_fun fun m ↦ ?_
    have hin := inner_smul_left (𝕜 := ℂ) (hardyBasis Circle (circlePosChar m))
      (Γ (szegoVec (t : ℂ))) ((t : ℂ) ^ m)
    rw [Function.comp_apply, hL₂, hin, map_pow, Complex.conj_ofReal, hsum_inner m,
      ← Complex.ofReal_pow, ← Complex.ofReal_mul]
    congr 2; exact setIntegral_congr_fun measurableSet_ball fun _ _ ↦ mul_comm _ _
  have hpos1 : 0 < 1 - |t| := sub_pos.mpr ht
  have h4 : HasSum (fun m : ℕ ↦
      ((t ^ m * ∫ ζ in Metric.ball (0 : ℂ) 1, (1 - t * ζ.re)⁻¹ * (ζ.re) ^ m ∂σ : ℝ) : ℂ))
      ((∫ ζ in Metric.ball (0 : ℂ) 1, ((1 - t * ζ.re) ^ 2)⁻¹ ∂σ : ℝ) : ℂ) := by
    have hg_cont : ContinuousOn (fun ζ : ℂ ↦ (1 - t * ζ.re)⁻¹) (Metric.ball (0 : ℂ) 1) :=
      ContinuousOn.inv₀ (Continuous.continuousOn (by fun_prop)) fun _ hζ ↦
        (hpos1.trans_le (one_sub_abs_le_one_sub_mul_re hζ)).ne'
    have hg_bd : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, |(1 - t * ζ.re)⁻¹| ≤ (1 - |t|)⁻¹ := fun ζ hζ ↦ by
      have hle1 := one_sub_abs_le_one_sub_mul_re (t := t) hζ
      rw [abs_inv, abs_of_pos (hpos1.trans_le hle1)]; exact inv_anti₀ hpos1 hle1
    have hhs := (hasSum_integral_ball_geom (σ := σ) ht (inv_nonneg.mpr hpos1.le) hg_cont hg_bd).map
      Complex.ofRealCLM Complex.ofRealCLM.continuous
    simpa only [Function.comp_apply, Complex.ofRealCLM_apply] using
      (show ∫ ζ in Metric.ball (0 : ℂ) 1, (1 - t * ζ.re)⁻¹ * (1 - t * ζ.re)⁻¹ ∂σ =
          ∫ ζ in Metric.ball (0 : ℂ) 1, ((1 - t * ζ.re) ^ 2)⁻¹ ∂σ from
        setIntegral_congr_fun measurableSet_ball fun _ _ ↦ by rw [← mul_inv, ← sq]) ▸ hhs
  exact h3.unique h4

private lemma tail_measure_subset_le {σ : Measure ℂ} [IsFiniteMeasure σ]
    {Γ : HardySpace Circle →L[ℂ] HardySpace Circle}
    (hΓ : ∀ j k : ℕ,
      ⟪hardyBasis Circle (circlePosChar j), Γ (hardyBasis Circle (circlePosChar k))⟫_ℂ =
        (posMoment σ (j + k) : ℂ))
    {t : ℝ} (ht : |t| < 1) {s : Set ℂ} (hs_meas : MeasurableSet s)
    (hs_sub : s ⊆ Metric.ball (0 : ℂ) 1) (hs_ge : ∀ ζ ∈ s, t ^ 2 ≤ t * ζ.re) :
    σ.real s ≤ ‖Γ‖ * (1 - t ^ 2) := by
  have ht_c : ‖(t : ℂ)‖ < 1 := by simpa [Complex.norm_real, Real.norm_eq_abs] using ht
  have h1t2_pos : 0 < 1 - t ^ 2 := sub_pos.mpr (by nlinarith [abs_lt.mp ht])
  have hnonneg : 0 ≤ ∫ ζ in Metric.ball (0 : ℂ) 1, ((1 - t * ζ.re) ^ 2)⁻¹ ∂σ :=
    setIntegral_nonneg measurableSet_ball fun _ _ ↦ inv_nonneg.mpr (sq_nonneg _)
  have hle_op : ∫ ζ in Metric.ball (0 : ℂ) 1, ((1 - t * ζ.re) ^ 2)⁻¹ ∂σ ≤
      ‖Γ‖ * (1 - t ^ 2)⁻¹ := by
    calc _ = ‖⟪szegoVec (t : ℂ), Γ (szegoVec (t : ℂ))⟫_ℂ‖ := by
          rw [inner_szegoVec_gamma_szegoVec hΓ ht, Complex.norm_real, Real.norm_of_nonneg hnonneg]
      _ ≤ ‖szegoVec (t : ℂ)‖ * (‖Γ‖ * ‖szegoVec (t : ℂ)‖) :=
          (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (Γ.le_opNorm _) (norm_nonneg _))
      _ = ‖Γ‖ * (1 - t ^ 2)⁻¹ := by
          rw [mul_left_comm, ← sq, norm_sq_szegoVec ht_c, Complex.norm_real,
            Real.norm_eq_abs, sq_abs]
  have hint_ball : IntegrableOn (fun ζ : ℂ ↦ ((1 - t * ζ.re) ^ 2)⁻¹)
      (Metric.ball (0 : ℂ) 1) σ := by
    refine Integrable.of_bound (((continuous_const.sub (continuous_const.mul
      Complex.continuous_re)).pow 2).measurable.inv.aestronglyMeasurable.restrict)
      ((1 - |t|) ^ 2)⁻¹ ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with ζ hζ
    have h1 : 0 < 1 - |t| := sub_pos.mpr ht
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
    exact inv_anti₀ (sq_pos_of_pos h1)
      (pow_le_pow_left₀ h1.le (one_sub_abs_le_one_sub_mul_re (t := t) hζ) 2)
  have hmono_s : ((1 - t ^ 2) ^ 2)⁻¹ * σ.real s ≤
      ∫ ζ in Metric.ball (0 : ℂ) 1, ((1 - t * ζ.re) ^ 2)⁻¹ ∂σ := by
    calc ((1 - t ^ 2) ^ 2)⁻¹ * σ.real s
        = ∫ _ in s, ((1 - t ^ 2) ^ 2)⁻¹ ∂σ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ ζ in s, ((1 - t * ζ.re) ^ 2)⁻¹ ∂σ := setIntegral_mono_on
          (integrableOn_const (hs := measure_ne_top σ _)) (hint_ball.mono_set hs_sub) hs_meas
          fun ζ hζ ↦ by
            have hpos_z : 0 < 1 - t * ζ.re :=
              sub_pos.mpr ((le_abs_self _).trans_lt (abs_mul_re_lt_one ht (hs_sub hζ)))
            exact inv_anti₀ (sq_pos_of_pos hpos_z)
              (pow_le_pow_left₀ hpos_z.le (sub_le_sub_left (hs_ge ζ hζ) 1) 2)
      _ ≤ ∫ ζ in Metric.ball (0 : ℂ) 1, ((1 - t * ζ.re) ^ 2)⁻¹ ∂σ := setIntegral_mono_set
          hint_ball (Eventually.of_forall fun _ ↦ inv_nonneg.mpr (sq_nonneg _))
          (Eventually.of_forall hs_sub)
  calc σ.real s = (1 - t ^ 2) ^ 2 * (((1 - t ^ 2) ^ 2)⁻¹ * σ.real s) := by
        field_simp [h1t2_pos.ne']
    _ ≤ (1 - t ^ 2) ^ 2 * (‖Γ‖ * (1 - t ^ 2)⁻¹) :=
        mul_le_mul_of_nonneg_left (hmono_s.trans hle_op) (sq_nonneg _)
    _ = ‖Γ‖ * (1 - t ^ 2) := by field_simp [h1t2_pos.ne']

private lemma tail_measure_abs_le {σ : Measure ℂ} [IsFiniteMeasure σ]
    {Γ : HardySpace Circle →L[ℂ] HardySpace Circle}
    (hΓ : ∀ j k : ℕ,
      ⟪hardyBasis Circle (circlePosChar j), Γ (hardyBasis Circle (circlePosChar k))⟫_ℂ =
        (posMoment σ (j + k) : ℂ))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    σ.real {ζ ∈ Metric.ball (0 : ℂ) 1 | r ≤ |ζ.re|} ≤ 4 * ‖Γ‖ * (1 - r) := by
  by_cases hlt : r < 1
  · have hrt : |r| < 1 := abs_lt.mpr ⟨by linarith, hlt⟩
    let S_pos : Set ℂ := Metric.ball (0 : ℂ) 1 ∩ {ζ : ℂ | r ≤ ζ.re}
    let S_neg : Set ℂ := Metric.ball (0 : ℂ) 1 ∩ {ζ : ℂ | ζ.re ≤ -r}
    have hpos_le : σ.real S_pos ≤ ‖Γ‖ * (1 - r ^ 2) :=
      tail_measure_subset_le hΓ hrt (measurableSet_ball.inter
        (measurableSet_le measurable_const Complex.continuous_re.measurable))
        Set.inter_subset_left fun ζ hζ ↦ by nlinarith [hr0, show r ≤ ζ.re from hζ.2]
    have hneg_le : σ.real S_neg ≤ ‖Γ‖ * (1 - r ^ 2) := by
      have h := tail_measure_subset_le hΓ (by rwa [abs_neg]) (measurableSet_ball.inter
        (measurableSet_le Complex.continuous_re.measurable measurable_const))
        Set.inter_subset_left fun ζ hζ ↦ by have h1 : ζ.re ≤ -r := hζ.2; nlinarith [hr0]
      rwa [neg_sq] at h
    have hsub : {ζ ∈ Metric.ball (0 : ℂ) 1 | r ≤ |ζ.re|} ⊆ S_pos ∪ S_neg := fun ζ ⟨hb, hre⟩ ↦ by
      rcases le_total 0 ζ.re with h0 | h0
      · exact Or.inl ⟨hb, by rwa [abs_of_nonneg h0] at hre⟩
      · have hre' : r ≤ -ζ.re := by rwa [abs_of_nonpos h0] at hre
        exact Or.inr ⟨hb, show ζ.re ≤ -r by linarith⟩
    have h1r2 : ‖Γ‖ * (1 - r ^ 2) ≤ 2 * ‖Γ‖ * (1 - r) := by
      rw [show 1 - r ^ 2 = (1 + r) * (1 - r) by ring,
        show 2 * ‖Γ‖ * (1 - r) = ‖Γ‖ * (2 * (1 - r)) by ring]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hr1)) (norm_nonneg Γ)
    calc σ.real {ζ ∈ Metric.ball (0 : ℂ) 1 | r ≤ |ζ.re|}
        ≤ σ.real S_pos + σ.real S_neg := (measureReal_mono hsub).trans (measureReal_union_le _ _)
      _ ≤ 2 * ‖Γ‖ * (1 - r) + 2 * ‖Γ‖ * (1 - r) :=
          add_le_add (hpos_le.trans h1r2) (hneg_le.trans h1r2)
      _ = 4 * ‖Γ‖ * (1 - r) := by ring
  · have hr_eq : r = 1 := le_antisymm hr1 (not_lt.mp hlt)
    have hempty : {ζ ∈ Metric.ball (0 : ℂ) 1 | r ≤ |ζ.re|} = ∅ := by
      ext ζ; simp only [Set.mem_sep_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro hζ; linarith [Complex.abs_re_le_norm ζ, mem_ball0 hζ, hr_eq]
    rw [hempty, measureReal_empty, hr_eq, sub_self, mul_zero]

private lemma integrableOn_re_pow_ball (σ : Measure ℂ) [IsFiniteMeasure σ] (m : ℕ) :
    IntegrableOn (fun ζ : ℂ ↦ ζ.re ^ m) (Metric.ball (0 : ℂ) 1) σ :=
  Integrable.of_bound ((Complex.continuous_re.pow m).aestronglyMeasurable.restrict) 1 <| by
    filter_upwards [ae_restrict_mem measurableSet_ball] with ζ hζ
    simpa [Real.norm_eq_abs, abs_pow] using
      pow_le_one₀ (abs_nonneg _) ((Complex.abs_re_le_norm ζ).trans (mem_ball0 hζ).le)

private lemma abs_posMoment_le_of_gamma_bound {σ : Measure ℂ} [IsFiniteMeasure σ]
    {Γ : HardySpace Circle →L[ℂ] HardySpace Circle}
    (hΓ : ∀ j k : ℕ,
      ⟪hardyBasis Circle (circlePosChar j), Γ (hardyBasis Circle (circlePosChar k))⟫_ℂ =
        (posMoment σ (j + k) : ℂ))
    (n : ℕ) :
    posMoment σ n ≤ 4 * ‖Γ‖ / ((n : ℝ) + 1) := by
  by_cases hn : n = 0
  · subst hn
    have hpos0 : 0 ≤ posMoment σ 0 := setIntegral_nonneg measurableSet_ball fun _ _ ↦ by simp
    calc posMoment σ 0
        = ‖⟪hardyBasis Circle (circlePosChar 0), Γ (hardyBasis Circle (circlePosChar 0))⟫_ℂ‖ := by
          rw [hΓ 0 0, Complex.norm_real, Real.norm_of_nonneg hpos0]
      _ ≤ 1 * (‖Γ‖ * 1) := (norm_inner_le_norm _ _).trans <| by
          rw [(hardyBasis Circle).orthonormal.1]
          exact mul_le_mul_of_nonneg_left
            ((Γ.le_opNorm _).trans_eq (by rw [(hardyBasis Circle).orthonormal.1, mul_one]))
            zero_le_one
      _ ≤ 4 * ‖Γ‖ / (((0 : ℕ) : ℝ) + 1) := by simp; linarith [norm_nonneg Γ]
  · have hn_pos : 1 ≤ n := Nat.pos_of_ne_zero hn
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := Nat.cast_pred hn_pos
    have hpm_le : posMoment σ n ≤ ∫ ζ in Metric.ball (0 : ℂ) 1, |ζ.re| ^ n ∂σ := by
      refine (le_abs_self _).trans ?_; rw [posMoment_def, ← Real.norm_eq_abs]
      exact (norm_integral_le_integral_norm _).trans_eq <|
        setIntegral_congr_fun measurableSet_ball fun ζ _ ↦ by rw [norm_pow, Real.norm_eq_abs]
    refine hpm_le.trans ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp ?_)
    have hint_abs : IntegrableOn (fun ζ : ℂ ↦ |ζ.re| ^ n) (Metric.ball (0 : ℂ) 1) σ :=
      IntegrableOn.congr_fun (integrableOn_re_pow_ball σ n).norm
        (fun _ _ ↦ by rw [norm_pow, Real.norm_eq_abs]) measurableSet_ball
    let g : ℝ → ℝ := fun t ↦ 4 * ‖Γ‖ * (1 - t) * t ^ (n - 1)
    have hlayer : ∫⁻ ζ in Metric.ball (0 : ℂ) 1, ENNReal.ofReal (|ζ.re| ^ n) ∂σ =
        ENNReal.ofReal (n : ℝ) * ∫⁻ t in Set.Ioi (0 : ℝ),
          (σ.restrict (Metric.ball (0 : ℂ) 1)) {ζ : ℂ | t ≤ |ζ.re|} *
            ENNReal.ofReal (t ^ ((n : ℝ) - 1)) := by
      simpa only [Real.rpow_natCast] using MeasureTheory.lintegral_rpow_eq_lintegral_meas_le_mul
        (σ.restrict (Metric.ball (0 : ℂ) 1)) (Eventually.of_forall fun _ ↦ abs_nonneg _)
        Complex.continuous_re.abs.aemeasurable (Nat.cast_pos.mpr hn_pos)
    have htail : ∫⁻ t in Set.Ioi (0 : ℝ),
        (σ.restrict (Metric.ball (0 : ℂ) 1)) {ζ : ℂ | t ≤ |ζ.re|} *
          ENNReal.ofReal (t ^ ((n : ℝ) - 1)) ≤
        ∫⁻ t in Set.Ioi (0 : ℝ),
          (Set.Ioc (0 : ℝ) 1).indicator (fun s ↦ ENNReal.ofReal (g s)) t := by
      refine setLIntegral_mono_ae' measurableSet_Ioi (Eventually.of_forall fun t ht ↦ ?_)
      have hm_t : MeasurableSet {ζ : ℂ | t ≤ |ζ.re|} :=
        measurableSet_le measurable_const Complex.continuous_re.abs.measurable
      rw [Measure.restrict_apply hm_t, Set.inter_comm]
      by_cases ht1 : t ≤ 1
      · rw [Set.indicator_of_mem (show t ∈ Set.Ioc (0 : ℝ) 1 from ⟨ht, ht1⟩),
          ← ofReal_measureReal, ← hcast, Real.rpow_natCast, ← ENNReal.ofReal_mul measureReal_nonneg]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
          (tail_measure_abs_le hΓ ht.le ht1) (pow_nonneg ht.le _))
      · have hemp : Metric.ball (0 : ℂ) 1 ∩ {ζ : ℂ | t ≤ |ζ.re|} = ∅ := by
          ext ζ; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
            iff_false, not_and]
          intro hζ; linarith [Complex.abs_re_le_norm ζ, mem_ball0 hζ]
        rw [hemp, measure_empty, zero_mul]; simp
    have hint_g : IntegrableOn g (Set.Ioc (0 : ℝ) 1) :=
      (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hg_eq : ∫ t in (0 : ℝ)..1, g t = 4 * ‖Γ‖ / ((n : ℝ) * ((n : ℝ) + 1)) := by
      have hrew : (fun t : ℝ ↦ g t) = fun t ↦ 4 * ‖Γ‖ * (t ^ (n - 1) - t ^ n) := by
        funext t; have hp : t ^ (n - 1) * t = t ^ n := by
          conv_rhs => rw [← Nat.sub_add_cancel hn_pos, pow_succ]
        dsimp only [g]; rw [← hp]; ring
      rw [hrew, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub ((continuous_pow (n - 1)).intervalIntegrable 0 1)
          ((continuous_pow n).intervalIntegrable 0 1),
        integral_pow, integral_pow, one_pow, one_pow, Nat.sub_add_cancel hn_pos, zero_pow hn,
        zero_pow (Nat.succ_ne_zero n), sub_zero, hcast]
      field_simp [hn_ne]; ring
    rw [ofReal_integral_eq_lintegral_ofReal hint_abs (Eventually.of_forall fun _ ↦ by positivity),
      hlayer]
    refine (mul_le_mul_of_nonneg_left htail bot_le).trans ?_
    rw [setLIntegral_indicator measurableSet_Ioc, Set.inter_eq_left.mpr Set.Ioc_subset_Ioi_self,
      ← ofReal_integral_eq_lintegral_ofReal hint_g ?_,
      ← intervalIntegral.integral_of_le zero_le_one,
      hg_eq, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
    · exact ENNReal.ofReal_le_ofReal (le_of_eq (by field_simp [hn_ne]))
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr ht.2)) (pow_nonneg ht.1.le _)

private lemma exists_gamma_of_posMoment_lt {σ : Measure ℂ} [IsFiniteMeasure σ]
    {b : ℝ} (hb : 0 < b) (hbound : ∀ n : ℕ, posMoment σ n < b / ((n : ℝ) + 1)) :
    ∃ Γ : HardySpace Circle →L[ℂ] HardySpace Circle,
      (∀ j k : ℕ,
        ⟪hardyBasis Circle (circlePosChar j), Γ (hardyBasis Circle (circlePosChar k))⟫_ℂ =
          (posMoment σ (j + k) : ℂ)) ∧ ‖Γ‖ ≤ (2 * b) * Real.pi := by
  refine exists_circleGamma_of_fourier_bound (fun n ↦ (posMoment σ n : ℂ)) (by positivity)
    fun n ↦ ?_
  rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
  refine ⟨?_, (hbound n).le.trans
    (div_le_div_of_nonneg_right (by linarith [hb.le]) (by positivity))⟩
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hev : 0 ≤ posMoment σ (k + k) := setIntegral_nonneg measurableSet_ball fun ζ _ ↦ by
      rw [← two_mul, pow_mul]; positivity
    linarith [neg_nonpos.mpr (div_nonneg (by positivity) (by positivity) :
      0 ≤ (2 * b) / (((k + k : ℕ) : ℝ) + 1))]
  · have hodd_ge : -posMoment σ (2 * k + 1) ≤ posMoment σ (2 * k) := by
      rw [posMoment_def, posMoment_def, ← integral_neg]
      refine setIntegral_mono_on (integrableOn_re_pow_ball σ _).neg
        (integrableOn_re_pow_ball σ _) measurableSet_ball fun ζ hζ ↦ ?_
      have hre1 : |ζ.re| ≤ 1 := (Complex.abs_re_le_norm ζ).trans (mem_ball0 hζ).le
      calc -(ζ.re ^ (2 * k + 1)) ≤ |ζ.re ^ (2 * k + 1)| := neg_le_abs _
        _ = |ζ.re| ^ (2 * k) * |ζ.re| := by rw [abs_pow, pow_succ]
        _ ≤ |ζ.re| ^ (2 * k) * 1 := mul_le_mul_of_nonneg_left hre1 (by positivity)
        _ = ζ.re ^ (2 * k) := by rw [mul_one, pow_mul, sq_abs, ← pow_mul]
    have hk_lt := hbound (2 * k)
    have hstep : b / (((2 * k : ℕ) : ℝ) + 1) ≤ (2 * b) / (((2 * k + 1 : ℕ) : ℝ) + 1) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; push_cast; nlinarith [hb.le]
    linarith

private lemma example2Form_integrableOn_trigSpan (σ : Measure ℂ) [IsFiniteMeasure σ]
    {g f : HardySpace Circle} (hg : g ∈ hardyTrigSpan Circle) (hf : f ∈ hardyTrigSpan Circle) :
    (VectorMeasure.scalarMeasureOfReal σ.toSignedMeasure : ComplexMeasure ℂ).IntegrableOn
      (fun ζ ↦ star (circleDiskFunction g (star ζ)) * circleDiskFunction f ζ)
      (Metric.ball (0 : ℂ) 1) := by
  obtain ⟨Cg, _, hCg⟩ := exists_bound_circleDiskFunction_hardyTrigSpan hg
  obtain ⟨Cf, _, hCf⟩ := exists_bound_circleDiskFunction_hardyTrigSpan hf
  rw [VectorMeasure.IntegrableOn, VectorMeasure.Integrable,
    VectorMeasure.variation_restrict measurableSet_ball,
    VectorMeasure.variation_scalarMeasureOfReal, Measure.variation_toSignedMeasure]
  have hcont : ContinuousOn
      (fun ζ : ℂ ↦ star (circleDiskFunction g (star ζ)) * circleDiskFunction f ζ)
      (Metric.ball (0 : ℂ) 1) := ContinuousOn.mul (continuous_star.comp_continuousOn
        ((analyticOnNhd_circleDiskFunction g).continuousOn.comp continuous_star.continuousOn
          fun ζ hζ ↦ by simpa [Metric.mem_ball, dist_zero_right] using hζ))
      (analyticOnNhd_circleDiskFunction f).continuousOn
  refine Integrable.of_bound (hcont.aestronglyMeasurable measurableSet_ball) (Cg * Cf) ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with ζ hζ
  have hstar : star ζ ∈ Metric.ball (0 : ℂ) 1 := by
    simpa [Metric.mem_ball, dist_zero_right] using hζ
  rw [norm_mul, norm_star]
  exact mul_le_mul (hCg (star ζ) hstar) (hCf ζ hζ) (norm_nonneg _)
    ((norm_nonneg _).trans (hCg (star ζ) hstar))

private lemma example2Form_eq_inner_trigSpan (σ : Measure ℂ) [IsFiniteMeasure σ]
    (hσ_supp : σ (Complex.ofReal '' Set.Ioo (-1 : ℝ) 1)ᶜ = 0)
    {Γ : HardySpace Circle →L[ℂ] HardySpace Circle}
    (hΓ : ∀ j k : ℕ,
      ⟪hardyBasis Circle (circlePosChar j), Γ (hardyBasis Circle (circlePosChar k))⟫_ℂ =
        (posMoment σ (j + k) : ℂ))
    {g f : HardySpace Circle} (hg : g ∈ hardyTrigSpan Circle) (hf : f ∈ hardyTrigSpan Circle) :
    example2Form (VectorMeasure.scalarMeasureOfReal σ.toSignedMeasure) g f = ⟪g, Γ f⟫_ℂ := by
  let σ_c : ComplexMeasure ℂ := VectorMeasure.scalarMeasureOfReal σ.toSignedMeasure
  have hleft : ∀ j : ℕ, ∀ g' ∈ hardyTrigSpan Circle,
      example2Form σ_c g' (hardyBasis Circle (circlePosChar j)) =
        ⟪g', Γ (hardyBasis Circle (circlePosChar j))⟫_ℂ := by
    intro j g' hg'; rw [hardyTrigSpan_def] at hg'
    induction hg' using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨χ, rfl⟩ := hx; obtain ⟨k, rfl⟩ := circlePosChar_surjective χ
      rw [example2Form_hardyBasis, example2DiskMoment_ofReal_eq_posMoment σ hσ_supp, hΓ k j]
    | zero => simp [example2Form_def]
    | add x y hx hy ihx ihy =>
      rw [example2Form_add_left
          (example2Form_integrableOn_trigSpan σ (by rw [hardyTrigSpan_def]; exact hx)
            (hardyBasis_mem_hardyTrigSpan _))
          (example2Form_integrableOn_trigSpan σ (by rw [hardyTrigSpan_def]; exact hy)
            (hardyBasis_mem_hardyTrigSpan _)), ihx, ihy, inner_add_left]
    | smul c x _ ihx => rw [example2Form_smul_left, ihx, inner_smul_left, starRingEnd_apply]
  rw [hardyTrigSpan_def] at hf
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨χ, rfl⟩ := hx; obtain ⟨j, rfl⟩ := circlePosChar_surjective χ; exact hleft j g hg
  | zero => simp [example2Form_def]
  | add x y hx hy ihx ihy =>
    rw [example2Form_add_right
        (example2Form_integrableOn_trigSpan σ hg (by rw [hardyTrigSpan_def]; exact hx))
        (example2Form_integrableOn_trigSpan σ hg (by rw [hardyTrigSpan_def]; exact hy)),
      ihx, ihy, map_add, inner_add_right]
  | smul c x _ ihx =>
    rw [example2Form_smul_right, ihx, map_smul, inner_smul_right (𝕜 := ℂ) g (Γ x) c]

private lemma exists_gamma_of_trigSpan_bound (σ : Measure ℂ) [IsFiniteMeasure σ]
    (hσ_supp : σ (Complex.ofReal '' Set.Ioo (-1 : ℝ) 1)ᶜ = 0) {C : ℝ} (hC : 0 < C)
    (hform : ∀ g ∈ hardyTrigSpan Circle, ∀ f ∈ hardyTrigSpan Circle,
      ‖example2Form (VectorMeasure.scalarMeasureOfReal σ.toSignedMeasure) g f‖ ≤
        C * ‖g‖ * ‖f‖) :
    ∃ Γ : HardySpace Circle →L[ℂ] HardySpace Circle,
      ∀ j k : ℕ,
        ⟪hardyBasis Circle (circlePosChar j), Γ (hardyBasis Circle (circlePosChar k))⟫_ℂ =
          (posMoment σ (j + k) : ℂ) := by
  let σ_c : ComplexMeasure ℂ := VectorMeasure.scalarMeasureOfReal σ.toSignedMeasure
  let S := hardyTrigSpan Circle
  let v₀ : NegHardySpace Circle := negHardyBasis Circle (circleStrictChar 0)
  have hv₀_norm : ‖v₀‖ = 1 := (negHardyBasis Circle).orthonormal.norm_eq_one _
  let L₀ (f : ↥S) : ↥S →ₗ[ℂ] ℂ :=
    { toFun := fun g : ↥S ↦ star (example2Form σ_c g.1 f.1)
      map_add' := fun g₁ g₂ ↦ by
        have heq := example2Form_add_left (example2Form_integrableOn_trigSpan σ g₁.2 f.2)
          (example2Form_integrableOn_trigSpan σ g₂.2 f.2)
        dsimp only [σ_c]; rw [Submodule.coe_add, heq, star_add]
      map_smul' := fun c g ↦ by
        simp only [SetLike.val_smul, example2Form_smul_left, star_mul', star_star,
          RingHom.id_apply, smul_eq_mul] }
  let A₀_L (f : ↥S) : ↥S →ₗ[ℂ] NegHardySpace Circle :=
    (LinearMap.toSpanSingleton ℂ (NegHardySpace Circle) v₀).comp (L₀ f)
  have hA₀_L_bd (f g : ↥S) : ‖A₀_L f g‖ ≤ (C * ‖f‖) * ‖g‖ := by
    change ‖L₀ f g • v₀‖ ≤ C * ‖f‖ * ‖g‖
    rw [norm_smul, hv₀_norm, mul_one]
    change ‖star (example2Form σ_c g.1 f.1)‖ ≤ C * ‖f‖ * ‖g‖
    rw [norm_star, ← Submodule.norm_coe f, ← Submodule.norm_coe g]
    exact (hform g.1 g.2 f.1 f.2).trans_eq (by ring)
  let A_L (f : ↥S) : HardySpace Circle →L[ℂ] NegHardySpace Circle :=
    extendFromHardyTrigSpan (A₀_L f) (C * ‖f‖) (hA₀_L_bd f)
  let Φ : ↥S → StrongDual ℂ (HardySpace Circle) := fun f ↦ (innerSL ℂ v₀).comp (A_L f)
  have hΦ_eq : ∀ f g : ↥S, Φ f g.1 = star (example2Form σ_c g.1 f.1) := fun f g ↦ by
    change ⟪v₀, A_L f ((S.subtype : ↥S → HardySpace Circle) g)⟫_ℂ = _
    have hcomp := LinearMap.congr_fun (extendFromHardyTrigSpan_comp_subtype (A₀_L f) (C * ‖f‖)
      (hA₀_L_bd f)) g
    change A_L f (S.subtype g) = A₀_L f g at hcomp
    rw [hcomp]
    change ⟪v₀, L₀ f g • v₀⟫_ℂ = _
    rw [inner_smul_right (𝕜 := ℂ) v₀ v₀ (L₀ f g), inner_self_eq_norm_sq_to_K, hv₀_norm]
    simp [L₀]
  let T₀_fun : ↥S → HardySpace Circle := fun f ↦ (toDual ℂ (HardySpace Circle)).symm (Φ f)
  have hT₀_ext : ∀ f g : ↥S, ⟪g.1, T₀_fun f⟫_ℂ = example2Form σ_c g.1 f.1 := fun f g ↦ by
    have hin : ⟪T₀_fun f, g.1⟫_ℂ = Φ f g.1 := by rw [← toDual_apply_apply (𝕜 := ℂ)]; simp [T₀_fun]
    rw [← inner_conj_symm, hin, hΦ_eq f g, starRingEnd_apply, star_star]
  have h_eq : ∀ u v : HardySpace Circle,
      (∀ g : ↥S, ⟪g.1, u⟫_ℂ = ⟪g.1, v⟫_ℂ) → u = v := fun u v h ↦ by
    have hd := dense_hardyTrigSpan Circle; rw [hardyTrigSpan_def] at hd
    refine (toDual ℂ (HardySpace Circle)).injective (ContinuousLinearMap.ext_on hd fun g hg ↦ ?_)
    have hg' : g ∈ S := by dsimp only [S]; rw [hardyTrigSpan_def]; exact Submodule.subset_span hg
    simp only [toDual_apply_apply, ← inner_conj_symm _ g, h ⟨g, hg'⟩]
  let T₀ : ↥S →ₗ[ℂ] HardySpace Circle :=
    { toFun := T₀_fun
      map_add' := fun f₁ f₂ ↦ h_eq (T₀_fun (f₁ + f₂)) (T₀_fun f₁ + T₀_fun f₂) fun g ↦ by
        rw [inner_add_right, hT₀_ext, hT₀_ext, hT₀_ext]
        exact example2Form_add_right (example2Form_integrableOn_trigSpan σ g.2 f₁.2)
          (example2Form_integrableOn_trigSpan σ g.2 f₂.2)
      map_smul' := fun c f ↦ h_eq (T₀_fun (c • f)) (c • T₀_fun f) fun g ↦ by
        rw [inner_smul_right (𝕜 := ℂ) g.1 (T₀_fun f) c, hT₀_ext, hT₀_ext, SetLike.val_smul,
          example2Form_smul_right] }
  let A₀_T : ↥S →ₗ[ℂ] NegHardySpace Circle :=
    circleFlip.symm.toLinearEquiv.toLinearMap.comp T₀
  have hT₀_bd (f : ↥S) : ‖A₀_T f‖ ≤ C * ‖f‖ := by
    change ‖circleFlip.symm (T₀_fun f)‖ ≤ C * ‖f‖
    rw [circleFlip.symm.norm_map]
    have hΦ_norm : ‖Φ f‖ ≤ C * ‖f‖ := ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg hC.le (norm_nonneg f)) fun x ↦ by
        change ‖⟪v₀, A_L f x⟫_ℂ‖ ≤ C * ‖f‖ * ‖x‖
        calc ‖⟪v₀, A_L f x⟫_ℂ‖ ≤ ‖v₀‖ * ‖A_L f x‖ := norm_inner_le_norm _ _
          _ = ‖A_L f x‖ := by rw [hv₀_norm, one_mul]
          _ ≤ ‖A_L f‖ * ‖x‖ := (A_L f).le_opNorm x
          _ ≤ (C * ‖f‖) * ‖x‖ := mul_le_mul_of_nonneg_right
              (norm_extendFromHardyTrigSpan_le _ _ (mul_nonneg hC.le (norm_nonneg f)) _)
              (norm_nonneg x)
    simpa [T₀_fun] using hΦ_norm
  let Γ : HardySpace Circle →L[ℂ] HardySpace Circle :=
    circleFlip.toLinearIsometry.toContinuousLinearMap ∘L
      extendFromHardyTrigSpan A₀_T C hT₀_bd
  refine ⟨Γ, fun j k ↦ ?_⟩
  let bk : ↥S := ⟨hardyBasis Circle (circlePosChar k), hardyBasis_mem_hardyTrigSpan _⟩
  have hcomp := LinearMap.congr_fun (extendFromHardyTrigSpan_comp_subtype A₀_T C hT₀_bd) bk
  have hΓ_bk : Γ bk.1 = T₀_fun bk := by
    change circleFlip (extendFromHardyTrigSpan A₀_T C hT₀_bd (S.subtype bk)) = T₀_fun bk
    change extendFromHardyTrigSpan A₀_T C hT₀_bd (S.subtype bk) = A₀_T bk at hcomp
    rw [hcomp]
    exact circleFlip.apply_symm_apply _
  rw [hΓ_bk]
  change ⟪(⟨hardyBasis Circle (circlePosChar j), hardyBasis_mem_hardyTrigSpan _⟩ : ↥S).1,
      T₀_fun bk⟫_ℂ = _
  rw [hT₀_ext, example2Form_hardyBasis, example2DiskMoment_ofReal_eq_posMoment σ hσ_supp]

/-- **Widom's Theorem** (Example 2, `main.tex:649-650`, unconditional): for a finite positive
Borel measure `σ` on `ℂ` supported in `(-1, 1) ⊂ 𝔻`, the Hankel operator `Γ` with matrix entries
`posMoment σ (j + k)` is bounded on `HardySpace Circle` iff there exists `b > 0` such that
`posMoment σ n < b / (n + 1)` for all `n : ℕ`. -/
theorem example2_widom_iff (σ : Measure ℂ) [IsFiniteMeasure σ] :
    (∃ Γ : HardySpace Circle →L[ℂ] HardySpace Circle,
      ∀ j k : ℕ,
        ⟪hardyBasis Circle (circlePosChar j), Γ (hardyBasis Circle (circlePosChar k))⟫_ℂ =
          (posMoment σ (j + k) : ℂ)) ↔
      ∃ b : ℝ, 0 < b ∧ ∀ n : ℕ, posMoment σ n < b / ((n : ℝ) + 1) := by
  constructor
  · rintro ⟨Γ, hΓ⟩
    exact ⟨4 * ‖Γ‖ + 1, by linarith [norm_nonneg Γ], fun n ↦
      (abs_posMoment_le_of_gamma_bound hΓ n).trans_lt
        (div_lt_div_of_pos_right (by linarith) (by positivity))⟩
  · rintro ⟨b, hb, hbound⟩
    obtain ⟨Γ, hΓ, _⟩ := exists_gamma_of_posMoment_lt hb hbound; exact ⟨Γ, hΓ⟩

/-- Four-way **Widom equivalence** for a finite positive measure `σ` supported in
`(-1, 1) ⊂ 𝔻` and any unimodular shift parameter `qCircle : Circle` (`|q| = 1`). -/
theorem example2_widom_tfae (σ : Measure ℂ) [IsFiniteMeasure σ]
    (hσ_supp : σ (Complex.ofReal '' Set.Ioo (-1 : ℝ) 1)ᶜ = 0) (qCircle : Circle) :
    List.TFAE
      [IsBoundedGammaSymbol
        (example2DiskMoment (VectorMeasure.scalarMeasureOfReal σ.toSignedMeasure)),
       ∃ A : HardySpace Circle →L[ℂ] NegHardySpace Circle,
         IsMuHankel (circleEvalSemichar qCircle)
           (fun ξ ↦ example2DiskMoment (VectorMeasure.scalarMeasureOfReal σ.toSignedMeasure)
             (circleStrictCharEquiv.symm ξ)) A,
       ∃ C : ℝ, 0 < C ∧ ∀ g ∈ hardyTrigSpan Circle, ∀ f ∈ hardyTrigSpan Circle,
         ‖example2Form (VectorMeasure.scalarMeasureOfReal σ.toSignedMeasure) g f‖ ≤
           C * ‖g‖ * ‖f‖,
       ∃ b : ℝ, 0 < b ∧ ∀ n : ℕ, posMoment σ n < b / ((n : ℝ) + 1)] := by
  have hmom :
      example2DiskMoment (VectorMeasure.scalarMeasureOfReal σ.toSignedMeasure) =
        fun n ↦ (posMoment σ n : ℂ) :=
    funext (example2DiskMoment_ofReal_eq_posMoment σ hσ_supp)
  tfae_have 1 ↔ 2 := example2_isBoundedGammaSymbol_iff_exists_isMuHankel _ qCircle
  tfae_have 1 → 3 := by
    rw [isBoundedGammaSymbol_iff]
    rintro ⟨Γ, hΓ⟩; rw [hmom] at hΓ
    refine ⟨‖Γ‖ + 1, by linarith [norm_nonneg Γ], fun g hg f hf ↦ ?_⟩
    rw [example2Form_eq_inner_trigSpan σ hσ_supp hΓ hg hf]
    calc ‖⟪g, Γ f⟫_ℂ‖ ≤ ‖g‖ * (‖Γ‖ * ‖f‖) :=
          (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (Γ.le_opNorm _) (norm_nonneg _))
      _ ≤ (‖Γ‖ + 1) * ‖g‖ * ‖f‖ := by nlinarith [norm_nonneg g, norm_nonneg f]
  tfae_have 3 → 1 := by
    rintro ⟨C, hC, hform⟩; rw [isBoundedGammaSymbol_iff, hmom]
    exact exists_gamma_of_trigSpan_bound σ hσ_supp hC hform
  tfae_have 1 ↔ 4 := by rw [isBoundedGammaSymbol_iff, hmom]; exact example2_widom_iff σ
  tfae_finish

end Widom

/-! ### 4. Carleson Sufficiency for Complex Measures (Unconditional Proof) -/

section CarlesonSufficiency

private lemma example2Form_integrableOn_of_carleson {K : ℝ≥0} {σ : ComplexMeasure ℂ}
    (hσ : Complex.IsDiskCarlesonWith K σ.variation) (g f : HardySpace Circle) :
    σ.IntegrableOn (fun ζ : ℂ ↦ star (circleDiskFunction g (star ζ)) * circleDiskFunction f ζ)
      (Metric.ball (0 : ℂ) 1) := by
  simpa only [TauCeti.HardySpace.diskFunction_conj, circleDiskFunction_def] using
    TauCeti.HardySpace.vectorMeasure_integrableOn_mul_diskFunction_of_isDiskCarlesonWith
      hσ (TauCeti.HardySpace.conj (circleHardyEquiv g)) (circleHardyEquiv f)

private lemma norm_example2Form_le_of_carleson {K : ℝ≥0} {σ : ComplexMeasure ℂ}
    (hσ : Complex.IsDiskCarlesonWith K σ.variation) (g f : HardySpace Circle) :
    ‖example2Form σ g f‖ ≤ (Complex.diskCarlesonConst : ℝ) * K * ‖g‖ * ‖f‖ := by
  simpa only [TauCeti.HardySpace.diskFunction_conj, circleDiskFunction_def,
    LinearIsometryEquiv.norm_map, example2Form_def] using
    TauCeti.HardySpace.norm_setIntegral_mul_diskFunction_le_of_isDiskCarlesonWith
      hσ (TauCeti.HardySpace.conj (circleHardyEquiv g)) (circleHardyEquiv f)

/-- Bounded sesquilinear form on `HardySpace Circle` induced by a disk Carleson complex measure
`σ`. -/
def example2CarlesonBilin {K : ℝ≥0} (σ : ComplexMeasure ℂ)
    (hσ : Complex.IsDiskCarlesonWith K σ.variation) :
    HardySpace Circle →L⋆[ℂ] HardySpace Circle →L[ℂ] ℂ :=
  LinearMap.mkContinuous₂
    { toFun := fun g ↦
        { toFun := fun f ↦ example2Form σ g f
          map_add' := fun f₁ f₂ ↦ example2Form_add_right
            (example2Form_integrableOn_of_carleson hσ g f₁)
            (example2Form_integrableOn_of_carleson hσ g f₂)
          map_smul' := fun c f ↦ by rw [RingHom.id_apply, smul_eq_mul, example2Form_smul_right] }
      map_add' := fun g₁ g₂ ↦ LinearMap.ext fun f ↦ example2Form_add_left
        (example2Form_integrableOn_of_carleson hσ g₁ f)
        (example2Form_integrableOn_of_carleson hσ g₂ f)
      map_smul' := fun c g ↦ LinearMap.ext fun f ↦ example2Form_smul_left σ c g f }
    ((Complex.diskCarlesonConst : ℝ) * K) (norm_example2Form_le_of_carleson hσ)

/-- **Carleson Sufficiency Theorem** (Example 2, `main.tex:650-651`, unconditional): for any
complex Borel measure `σ : ComplexMeasure ℂ` whose variation is disk Carleson with constant `K`
and any unimodular shift parameter `qCircle : Circle` ($|q| = 1$), there exist bounded operators
`Γ`, `H := J ∘L Γ`, and `A := H ∘L U_q` representing `example2Form σ` and `example2DiskMoment σ`,
with `IsHankelEq H`, `IsMuHankel`, and `‖A‖ = ‖H‖ = ‖Γ‖ ≤ Complex.diskCarlesonConst * K`. -/
theorem example2_carleson_sufficiency (qCircle : Circle) {K : ℝ≥0} (σ : ComplexMeasure ℂ)
    (hσ : Complex.IsDiskCarlesonWith K σ.variation) :
    ∃ Γ : HardySpace Circle →L[ℂ] HardySpace Circle,
      let H : HardySpace Circle →L[ℂ] NegHardySpace Circle := example2HankelFromGamma Γ
      let A : HardySpace Circle →L[ℂ] NegHardySpace Circle := example2OpFromGamma qCircle Γ
      (∀ g f : HardySpace Circle, ⟪g, Γ f⟫_ℂ = example2Form σ g f) ∧
        (∀ j k : ℕ,
          ⟪hardyBasis Circle (circlePosChar j), Γ (hardyBasis Circle (circlePosChar k))⟫_ℂ =
            example2DiskMoment σ (j + k)) ∧
        IsHankelEq H ∧ IsMuHankel (circleEvalSemichar qCircle)
          (fun ξ ↦ example2DiskMoment σ (circleStrictCharEquiv.symm ξ)) A ∧
        ‖A‖ = ‖Γ‖ ∧ ‖H‖ = ‖Γ‖ ∧ ‖A‖ ≤ (Complex.diskCarlesonConst : ℝ) * K := by
  let Γ := ContinuousLinearMap.adjoint (continuousLinearMapOfBilin (example2CarlesonBilin σ hσ))
  have hinner : ∀ g f : HardySpace Circle, ⟪g, Γ f⟫_ℂ = example2Form σ g f := fun g f ↦ by
    rw [ContinuousLinearMap.adjoint_inner_right, continuousLinearMapOfBilin_apply]; rfl
  have hΓ_entry : ∀ j k : ℕ,
      ⟪hardyBasis Circle (circlePosChar j), Γ (hardyBasis Circle (circlePosChar k))⟫_ℂ =
        example2DiskMoment σ (j + k) := fun j k ↦ by rw [hinner, example2Form_hardyBasis]
  have hΓ_norm : ‖Γ‖ ≤ (Complex.diskCarlesonConst : ℝ) * K :=
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦ by
      have hsq : ‖Γ f‖ ^ 2 ≤ (Complex.diskCarlesonConst : ℝ) * K * ‖Γ f‖ * ‖f‖ := by
        have hin : ‖⟪Γ f, Γ f⟫_ℂ‖ = ‖Γ f‖ ^ 2 := by simp [inner_self_eq_norm_sq_to_K]
        rw [← hin, hinner]; exact norm_example2Form_le_of_carleson hσ (Γ f) f
      by_cases hf : ‖Γ f‖ = 0
      · rw [hf]; positivity
      · exact le_of_mul_le_mul_left (by nlinarith) (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hf))
  obtain ⟨hHeq, -, hMu, hAnorm, hHnorm⟩ := example2_op_factorization qCircle hΓ_entry
  exact ⟨Γ, hinner, hΓ_entry, hHeq, hMu, hAnorm, hHnorm, hAnorm.symm ▸ hΓ_norm⟩

end CarlesonSufficiency

/-! ### 5. Concrete Non-Vacuity Witnesses -/

section NonVacuity

private lemma opNorm_ge_one_of_basis_entry {A : HardySpace Circle →L[ℂ] NegHardySpace Circle}
    (h1 : ‖⟪negHardyBasis Circle (circleStrictChar 0),
      A (hardyBasis Circle (circlePosChar 0))⟫_ℂ‖ = 1) : A ≠ 0 ∧ 1 ≤ ‖A‖ := by
  have hnorm1 : 1 ≤ ‖A‖ := calc
    (1 : ℝ) = ‖⟪negHardyBasis Circle (circleStrictChar 0),
        A (hardyBasis Circle (circlePosChar 0))⟫_ℂ‖ := h1.symm
    _ ≤ 1 * (‖A‖ * 1) := (norm_inner_le_norm _ _).trans <| by
        rw [(negHardyBasis Circle).orthonormal.1]
        exact mul_le_mul_of_nonneg_left
          ((A.le_opNorm _).trans_eq (by rw [(hardyBasis Circle).orthonormal.1, mul_one]))
          zero_le_one
    _ = ‖A‖ := by ring
  exact ⟨fun h0 ↦ by
    have hle := h0 ▸ hnorm1
    rw [ContinuousLinearMap.opNorm_zero] at hle
    linarith, hnorm1⟩

/-- Concrete non-vacuity witness for Carleson sufficiency using
`VectorMeasure.dirac (0 : ℂ) 1`. -/
theorem example2_nonvacuity_dirac_carleson (qCircle : Circle) :
    ∃ A : HardySpace Circle →L[ℂ] NegHardySpace Circle,
      IsMuHankel (circleEvalSemichar qCircle)
        (fun ξ ↦ example2DiskMoment (VectorMeasure.dirac (0 : ℂ) (1 : ℂ))
          (circleStrictCharEquiv.symm ξ)) A ∧ A ≠ 0 ∧ 1 ≤ ‖A‖ := by
  obtain ⟨Γ, -, hΓ_entry, -, hMu, -, -, -⟩ := example2_carleson_sufficiency qCircle
    (VectorMeasure.dirac (0 : ℂ) 1)
    (Complex.isDiskCarlesonWith_variation_vectorMeasure_dirac_zero 1)
  have h1 : ‖⟪negHardyBasis Circle (circleStrictChar 0),
      example2OpFromGamma qCircle Γ (hardyBasis Circle (circlePosChar 0))⟫_ℂ‖ = 1 := by
    rw [example2OpFromGamma_apply, translateHardy_hardyBasis,
      show ((circlePosChar 0).1 qCircle : ℂ) = 1 by simp, one_smul,
      ← example2HankelFromGamma_apply, inner_example2HankelFromGamma, hΓ_entry 0 0,
      example2DiskMoment_dirac_zero]
    simp
  exact ⟨example2OpFromGamma qCircle Γ, hMu, opNorm_ge_one_of_basis_entry h1⟩

/-- Concrete non-vacuity witness for Widom's theorem using `Measure.dirac (0 : ℂ)`. -/
theorem example2_nonvacuity_dirac_widom (qCircle : Circle) :
    (Measure.dirac (0 : ℂ)) (Complex.ofReal '' Set.Ioo (-1 : ℝ) 1)ᶜ = 0 ∧
      ∃ A : HardySpace Circle →L[ℂ] NegHardySpace Circle,
        IsMuHankel (circleEvalSemichar qCircle)
          (fun ξ ↦ example2DiskMoment (VectorMeasure.scalarMeasureOfReal
            (Measure.dirac (0 : ℂ)).toSignedMeasure) (circleStrictCharEquiv.symm ξ)) A ∧
        A ≠ 0 ∧ 1 ≤ ‖A‖ := by
  have hm : MeasurableSet (Complex.ofReal '' Set.Ioo (-1 : ℝ) 1) := by
    rw [show Complex.ofReal '' Set.Ioo (-1 : ℝ) 1 = {ζ : ℂ | ζ.im = 0 ∧ -1 < ζ.re ∧ ζ.re < 1} by
      ext ζ; exact ⟨fun ⟨t, ht, h⟩ ↦ h ▸ ⟨rfl, ht⟩,
        fun ⟨hi, h1, h2⟩ ↦ ⟨ζ.re, ⟨h1, h2⟩, Complex.ext rfl hi.symm⟩⟩]
    exact (isClosed_eq Complex.continuous_im continuous_const).measurableSet.inter
      ((isOpen_lt continuous_const Complex.continuous_re).measurableSet.inter
        (isOpen_lt Complex.continuous_re continuous_const).measurableSet)
  have hsupp : (Measure.dirac (0 : ℂ)) (Complex.ofReal '' Set.Ioo (-1 : ℝ) 1)ᶜ = 0 := by
    rw [Measure.dirac_apply' _ hm.compl]
    simp [show (0 : ℂ) ∈ Complex.ofReal '' Set.Ioo (-1 : ℝ) 1 from
      ⟨0, ⟨by norm_num, by norm_num⟩, Complex.ofReal_zero⟩]
  have hmom : ∀ n : ℕ, posMoment (Measure.dirac (0 : ℂ)) n = if n = 0 then 1 else 0 := by
    intro n
    classical
    rw [posMoment_def, MeasureTheory.setIntegral_dirac]
    rcases n with _ | n <;> simp [Metric.mem_ball_self zero_lt_one]
  have h4 : ∃ b : ℝ, 0 < b ∧ ∀ n : ℕ, posMoment (Measure.dirac (0 : ℂ)) n < b / ((n : ℝ) + 1) :=
    ⟨2, by norm_num, fun n ↦ by
      rw [hmom n]
      rcases n with _ | n
      · norm_num
      · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        positivity⟩
  obtain ⟨A, hMu⟩ := ((example2_widom_tfae (Measure.dirac (0 : ℂ)) hsupp qCircle).out 4 2).mp h4
  have h1 : ‖⟪negHardyBasis Circle (circleStrictChar 0),
      A (hardyBasis Circle (circlePosChar 0))⟫_ℂ‖ = 1 := by
    rw [(isMuHankel_iff _ _ A).mp hMu (circlePosChar 0) (circleStrictChar 0),
      circleEvalSemichar_circlePosChar, pow_zero, one_mul,
      posConeMulStrict_circlePosChar_circleStrictChar, zero_add, ← circleStrictCharEquiv_apply,
      circleStrictCharEquiv.symm_apply_apply,
      example2DiskMoment_ofReal_eq_posMoment _ hsupp 0, hmom 0]
    simp
  exact ⟨hsupp, A, hMu, opNorm_ge_one_of_basis_entry h1⟩

end NonVacuity

end Papers.arxiv_2208_06215

end

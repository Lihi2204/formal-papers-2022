module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Marie Badreau and Frédéric Proïa,
"Consistency and asymptotic normality in a class of nearly unstable processes",
arXiv:2211.03385 (v2), https://arxiv.org/abs/2211.03385. Original paper copyright (c) 2022
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_03385.MartingaleNormality
public import TauCeti.Probability.Distributions.Gaussian.ChiSquared

import TauCeti.Analysis.Matrix.Frobenius

/-!
# Univariate Unit-Root Asymptotic Normality, Marginal `χ²_1` Statistic, and `(H₂₂)` Structure

This module formalizes the remaining main results of Sections 2.2, 3.4, and 4 of Marie Badreau and
Frédéric Proïa, *Consistency and asymptotic normality in a class of nearly unstable processes*
(`arXiv:2211.03385v2`):

1. **Univariate OLS asymptotic normality along the unit-root direction** (Theorem 2.4,
   `\label{Thm_Norm}`, complex-spectrum case): under `(H₁)`, `(H₂₁)`, `(H₃)`, and
   `IsNearlyUnstableNoise` (with general, possibly complex limit eigenvalues of `A`),
   `√(n v_n) ⟨L_n, \widehat{θ}_n - θ_n⟩` converges in distribution to `𝒩(0, 2c / π₁₁²)`, where
   `L_n = (1, (λ₁ ρ_n)⁻¹, …, (λ₁ ρ_n)^{-(p-1)})ᵀ`.
2. **Univariate `p = 1` specialization** (Corollary 2.5, `\label{Cor_Norm}`):
   `√(n v_n) (\widehat{θ}_n - θ_n) → 𝒩(0, 2c)` for both `λ₁ = 1` and `λ₁ = -1`.
3. **Marginal `χ²_1` test statistic** (Corollary 2.6, `\label{Cor_NormMarg}`; Section 4,
   `\label{StatTest}`, eq. `(4.1)`):
   `Z_n² = (π₁₁² n v_n / (2c)) ⟨L_n, \widehat{θ}_n - θ_n⟩² → χ²_1` in distribution.
4. **Two-unit-root `(H₂₂)` rate matrix and `2 × 2` precision subblock** (Remark 3.4,
   `\label{Rem_ProofThm}`):
   `V_n = diag(1 - λ_{n,1}, 1 + λ_{n,2}, 1, …, 1)` and positive definiteness of
   `diag(π₁₁² / 2, π₂₁² / 2)`.

## Main declarations

* `arLagUnitVec`, `tendstoInDistribution_ols_inner_unitRoot`: unit-root eigenvector direction
  `L_n` and univariate asymptotic normality `√(n v_n) ⟨L_n, \widehat{θ}_n - θ_n⟩ → 𝒩(0, 2c / π₁₁²)`
  (Theorem 2.4, `\label{Thm_Norm}`).
* `tendstoInDistribution_ols_fin_one`: univariate `p = 1` corollary (Corollary 2.5,
  `\label{Cor_Norm}`).
* `arMarginalWaldStat`, `tendstoInDistribution_arMarginalWaldStat_chiSquared`: marginal `χ²_1`
  test statistic (Corollary 2.6, `\label{Cor_NormMarg}`; eq. `(4.1)`, `\label{StatTest}`).
* `arRateDiagH22`, `arPrecisionStdH22`, `posDef_arPrecisionStdH22`: two-unit-root `(H₂₂)` rate
  matrix and positive-definite `2 × 2` top-left precision block (Remark 3.4,
  `\label{Rem_ProofThm}`).

## Source correspondence

* Section 2.2 (Theorem 2.4 `\label{Thm_Norm}`, Corollary 2.5 `\label{Cor_Norm}`, Corollary 2.6
  `\label{Cor_NormMarg}`):
  `arLagUnitVec`, `tendstoInDistribution_ols_inner_unitRoot`, `tendstoInDistribution_ols_fin_one`,
  `arMarginalWaldStat`, `tendstoInDistribution_arMarginalWaldStat_chiSquared`.
* Section 3.4 (Remark 3.4, `\label{Rem_ProofThm}`): `arRateDiagH22`, `arPrecisionStdH22`,
  `posDef_arPrecisionStdH22`.
* Section 4 (`\label{StatTest}`, eq. `(4.1)`): `arMarginalWaldStat`,
  `tendstoInDistribution_arMarginalWaldStat_chiSquared`.
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set Topology WithLp
open scoped ENNReal Matrix.Norms.Frobenius NNReal RealInnerProductSpace

namespace Papers.arxiv_2211_03385

/-! ### 1. Univariate Unit-Root Asymptotic Normality and Marginal `χ²_1` Inference
(Theorem 2.4 `\label{Thm_Norm}`, Corollary 2.5 `\label{Cor_Norm}`, Corollary 2.6
`\label{Cor_NormMarg}`, eq. `(4.1)` `\label{StatTest}`) -/

section UnivariateUnitRootNormality

/-- Unit-root right eigenvector direction
`L_n = (1, (λ₁ ρ_n)⁻¹, …, (λ₁ ρ_n)^{-(p-1)})ᵀ` (Theorem 2.4, `\label{Thm_Norm}`). -/
noncomputable def arLagUnitVec {p : ℕ} [NeZero p] (lam : Fin p → ℂ) (ρ : ℝ) (i : Fin p) : ℝ :=
  ((lam 0).re * ρ)⁻¹ ^ i.val

/-- **Univariate OLS asymptotic normality along the unit-root eigenvector direction**
(Theorem 2.4, `\label{Thm_Norm}`): under `(H₁)`, `(H₂₁)`, `(H₃)`, and `IsNearlyUnstableNoise`
(with general, possibly complex limit eigenvalues of `A`),
`√(n v_n) ⟨L_n, \widehat{θ}_n - θ_n⟩` converges in distribution to `𝒩(0, 2c / π₁₁²)`. -/
theorem tendstoInDistribution_ols_inner_unitRoot {p : ℕ} [NeZero p] {Ω Ω' : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {θSeq : ℕ → Fin p → ℝ} {θ : Fin p → ℝ} {lam : Fin p → ℂ} {c : ℝ} {v : ℕ → ℝ}
    {Φ₀ : ℕ → Ω → Fin p → ℝ} {ε : ℕ → Ω → ℝ} {σSq : ℝ}
    (hH1 : IsHypH1 θSeq θ lam) (hH21 : IsHypH21 lam) (hH3 : IsHypH3 θSeq c v)
    (hNoise : IsNearlyUnstableNoise p P Φ₀ ε σSq)
    {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0
      ⟨2 * c / ((arEigenMatrix lam)⁻¹ 0 0).re ^ 2, by positivity [(isHypH3_iff.mp hH3).1]⟩) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ Real.sqrt ((n : ℝ) * v n) *
        ∑ i : Fin p,
          arLagUnitVec lam (realSpectralRadius (arCompanion (θSeq n))) i *
            (arOlsEst θSeq Φ₀ ε n ω i - θSeq n i))
      atTop Z (fun _ ↦ P) P' := by
  have hH1' := isHypH1_iff.mp hH1
  have hH21' := isHypH21_iff.mp hH21
  have hH3' := isHypH3_iff.mp hH3
  let π₁₁ : ℝ := ((arEigenMatrix lam)⁻¹ 0 0).re
  have him0 : (lam 0).im = 0 := by rcases hH21'.1 with h | h <;> simp [h]
  have hπ_pos : 0 < π₁₁ :=
    re_arEigenMatrix_inv_zero_zero_pos hH1'.2.2.1 hH1.lam_ne_zero hH1'.2.2.2.1 hH21'.1 hH21'.2
  have hπ_ne : π₁₁ ≠ 0 := hπ_pos.ne'
  have hπ_c : (arEigenMatrix lam)⁻¹ 0 0 = (π₁₁ : ℂ) := by
    apply Complex.ext
    · rfl
    · exact im_arEigenMatrix_inv_zero_eq_zero hH1'.2.2.1 hH1.lam_ne_zero hH1'.2.2.2.1 him0 0
  let A : ℕ → Matrix (Fin p) (Fin p) ℝ := fun m ↦ arCompanion (θSeq m)
  let ρ : ℕ → ℝ := fun n ↦ realSpectralRadius (A n)
  let μ : ℕ → Fin p → ℂ := fun n ↦ arEigenBranch θSeq lam n
  obtain ⟨n₀, hn₀, C_P, hC_P, _, _, hdiag_all⟩ :=
    exists_arEigenBranch_diag_and_frobenius_bounds hH1 hH3
  obtain ⟨n₁, hn₁, hbranch21⟩ := exists_arEigenBranch_of_isHypH21 hH1 hH21 hH3
  let w_unit : ℕ → Fin p → ℝ := fun m j ↦
    Real.sqrt (1 - ρ m) * ((arEigenMatrix (μ m))⁻¹ 0 j).re
  let τSq : ℝ := σSq * π₁₁ ^ 2 / 2
  have hτ_nonneg : 0 ≤ τSq := by dsimp [τSq]; positivity [hNoise.σSq_pos]
  have hHoriz : ∀ {m : ℕ → ℕ} {r : ℝ}, 0 < r →
      Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 r) →
      ∀ {δ : ℝ}, 0 < δ →
        Tendsto (fun (n : ℕ) ↦ P.real {ω | δ ≤
          |((n : ℝ)⁻¹ * ∑ j ∈ Finset.range (m n),
            (arWeightedStateProj w_unit θSeq Φ₀ ε n j ω) ^ 2) - r * τSq|})
          atTop (𝓝 0) := by
    intro m r hr hm δ hδ
    have hm_ge : ∀ᶠ n : ℕ in atTop, 1 ≤ m n := by
      filter_upwards [eventually_ge_atTop 1, hm.eventually (lt_mem_nhds (half_lt_self hr))] with
        n hn hmn
      have hpos_r : 0 < (m n : ℝ) / (n : ℝ) := (half_pos hr).trans hmn
      have hm_pos : 0 < (m n : ℝ) := (div_pos_iff_of_pos_right (Nat.cast_pos.mpr hn)).mp hpos_r
      exact Nat.succ_le_of_lt (Nat.cast_pos.mp hm_pos)
    have hH00 : (arPrecisionComplex lam σSq 0 0).re = τSq := by
      simp only [arPrecisionComplex_def, Matrix.smul_apply, arPrecisionStdComplex_apply_zero_zero,
        hπ_c, smul_eq_mul, τSq]
      norm_cast; ring
    have hgram00 : ∀ {ε' : ℝ}, 0 < ε' →
        Tendsto (fun n ↦ P.real {ω | ε' ≤
          dist (arRenormGramComplex θSeq lam Φ₀ ε n (m n) ω) (arPrecisionComplex lam σSq)})
          atTop (𝓝 0) := by
      intro ε' hε'
      simpa only [dist_eq_norm] using
        tendsto_measureReal_arRenormGramComplex_horizon hH1 hH21 hH3 hNoise hr hm hε'
    have hev_id : ∀ᶠ n : ℕ in atTop,
        P.real {ω | δ ≤
          |((n : ℝ)⁻¹ * ∑ k ∈ Finset.range (m n),
            (arWeightedStateProj w_unit θSeq Φ₀ ε n k ω) ^ 2) - r * τSq|} =
        P.real {ω | δ ≤
          |((m n : ℝ) / (n : ℝ)) * (arRenormGramComplex θSeq lam Φ₀ ε n (m n) ω 0 0).re -
            r * (arPrecisionComplex lam σSq 0 0).re|} := by
      filter_upwards [eventually_gt_atTop n₁, hm_ge] with n hn hm1
      obtain ⟨_, _, hrow0⟩ := hbranch21 n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (hn₁.trans hn.le)
      have hm_pos : (0 : ℝ) < (m n : ℝ) := Nat.cast_pos.mpr hm1
      congr 1; ext ω
      simp only [Set.mem_ofPred_eq, hH00]
      have h00_eq :
          (arRenormGramComplex θSeq lam Φ₀ ε n (m n) ω 0 0).re =
            (m n : ℝ)⁻¹ * ∑ k ∈ Finset.range (m n),
              (arWeightedStateProj w_unit θSeq Φ₀ ε n k ω) ^ 2 := by
        rw [arRenormGramComplex_def, varEmpCovHorizon_def]
        simp only [Matrix.mul_apply,
          Matrix.transpose_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.sum_apply,
          Matrix.vecMulVec_apply, smul_eq_mul, arRateDiagSqrt_def, Matrix.diagonal_apply,
          w_unit, ρ, A, μ]
        simp_rw [arWeightedStateProj_def]
        have hrow_r : ∀ j : Fin p,
            (∑ x : Fin p, (if 0 = x then
              (Real.sqrt (1 - realSpectralRadius (arCompanion (θSeq n))) : ℂ) else 0) *
              (arEigenMatrix (arEigenBranch θSeq lam n))⁻¹ x j) =
            ((Real.sqrt (1 - realSpectralRadius (arCompanion (θSeq n))) *
              ((arEigenMatrix (arEigenBranch θSeq lam n))⁻¹ 0 j).re : ℝ) : ℂ) := by
          intro j
          rw [Finset.sum_eq_single 0]
          · simp only [↓reduceIte]
            apply Complex.ext
            · simp
            · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
              exact mul_eq_zero_of_right _ (hrow0 j)
          · intro b _ hb0; simp [Ne.symm hb0]
          · intro h0; exact (h0 (Finset.mem_univ 0)).elim
        simp only [Complex.re_sum, ↓reduceIte]
        have hrew_sum :
            ∀ a b : Fin p,
              ((∑ x : Fin p, (if 0 = x then
                  (Real.sqrt (1 - realSpectralRadius (arCompanion (θSeq n))) : ℂ) else 0) *
                  (arEigenMatrix (arEigenBranch θSeq lam n))⁻¹ x b) *
                (((m n : ℝ)⁻¹ * ∑ k ∈ Finset.range (m n),
                  varStateArray (fun m ↦ arCompanion (θSeq m)) Φ₀ ε n k ω b *
                    varStateArray (fun m ↦ arCompanion (θSeq m)) Φ₀ ε n k ω a : ℝ) : ℂ) *
                ∑ x : Fin p, (if 0 = x then
                  (Real.sqrt (1 - realSpectralRadius (arCompanion (θSeq n))) : ℂ) else 0) *
                  (arEigenMatrix (arEigenBranch θSeq lam n))⁻¹ x a).re =
              (Real.sqrt (1 - realSpectralRadius (arCompanion (θSeq n))) *
                ((arEigenMatrix (arEigenBranch θSeq lam n))⁻¹ 0 b).re) *
              ((m n : ℝ)⁻¹ * ∑ k ∈ Finset.range (m n),
                varStateArray (fun m ↦ arCompanion (θSeq m)) Φ₀ ε n k ω b *
                  varStateArray (fun m ↦ arCompanion (θSeq m)) Φ₀ ε n k ω a) *
              (Real.sqrt (1 - realSpectralRadius (arCompanion (θSeq n))) *
                ((arEigenMatrix (arEigenBranch θSeq lam n))⁻¹ 0 a).re) := by
          intro a b
          rw [hrow_r b, hrow_r a]
          norm_cast
        have hlhs_eq :
            (∑ i : Fin p,
              ((∑ x : Fin p,
                (∑ x_1 : Fin p, (if 0 = x_1 then
                  (Real.sqrt (1 - realSpectralRadius (arCompanion (θSeq n))) : ℂ) else 0) *
                  (arEigenMatrix (arEigenBranch θSeq lam n))⁻¹ x_1 x) *
                (((m n : ℝ)⁻¹ * ∑ k ∈ Finset.range (m n),
                  varStateArray (fun m ↦ arCompanion (θSeq m)) Φ₀ ε n k ω x *
                    varStateArray (fun m ↦ arCompanion (θSeq m)) Φ₀ ε n k ω i : ℝ) : ℂ)) *
              ∑ x : Fin p, (if 0 = x then
                (Real.sqrt (1 - realSpectralRadius (arCompanion (θSeq n))) : ℂ) else 0) *
                (arEigenMatrix (arEigenBranch θSeq lam n))⁻¹ x i).re) =
            ∑ a : Fin p, ∑ b : Fin p,
              (Real.sqrt (1 - realSpectralRadius (arCompanion (θSeq n))) *
                ((arEigenMatrix (arEigenBranch θSeq lam n))⁻¹ 0 b).re) *
              ((m n : ℝ)⁻¹ * ∑ k ∈ Finset.range (m n),
                varStateArray (fun m ↦ arCompanion (θSeq m)) Φ₀ ε n k ω b *
                  varStateArray (fun m ↦ arCompanion (θSeq m)) Φ₀ ε n k ω a) *
              (Real.sqrt (1 - realSpectralRadius (arCompanion (θSeq n))) *
                ((arEigenMatrix (arEigenBranch θSeq lam n))⁻¹ 0 a).re) := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.sum_mul, Complex.re_sum]
          exact Finset.sum_congr rfl fun b _ ↦ hrew_sum a b
        simp_rw [apply_ite (Complex.ofReal : ℝ → ℂ), Complex.ofReal_zero]
        rw [hlhs_eq]
        simp only [Finset.mul_sum, Finset.sum_mul, sq]
        simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.range (m n))]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun a _ ↦
          Finset.sum_congr rfl fun b _ ↦ by ring
      rw [h00_eq, show (m n : ℝ) / (n : ℝ) * ((m n : ℝ)⁻¹ * ∑ k ∈ Finset.range (m n),
        (arWeightedStateProj w_unit θSeq Φ₀ ε n k ω) ^ 2) =
        (n : ℝ)⁻¹ * ∑ k ∈ Finset.range (m n), (arWeightedStateProj w_unit θSeq Φ₀ ε n k ω) ^ 2 by
        field_simp [hn_pos.ne', hm_pos.ne']]
    have hcont00 : Continuous (fun M : Matrix (Fin p) (Fin p) ℂ ↦ (M 0 0).re) :=
      Complex.continuous_re.comp ((continuous_apply 0).comp (continuous_apply 0))
    exact (tendsto_measureReal_const_mul_continuous_sub_ge hm hgram00 hcont00 hδ).congr'
      (hev_id.mono fun _ h ↦ h.symm)
  have : IsProbabilityMeasure
      (gaussianReal 0 ⟨σSq * τSq, mul_nonneg hNoise.σSq_pos.le hτ_nonneg⟩) :=
    ProbabilityTheory.instIsProbabilityMeasureGaussianReal _ _
  have hclt_unit := tendstoInDistribution_arWeightedMartSum hNoise hτ_nonneg hHoriz
    (Z := (id : ℝ → ℝ)) (P' := gaussianReal 0
      ⟨σSq * τSq, mul_nonneg hNoise.σSq_pos.le hτ_nonneg⟩)
    ⟨aemeasurable_id, Measure.map_id⟩
  let α : ℝ := 2 * Real.sqrt c / (σSq * π₁₁ ^ 2)
  have hα_pos : 0 < α := by dsimp [α]; positivity [hH3'.1, hNoise.σSq_pos]
  have hscaled_clt :
      TendstoInDistribution (fun n ω ↦ α * arWeightedMartSum w_unit θSeq Φ₀ ε n ω)
        atTop Z (fun _ ↦ P) P' := by
    have hcont_mul := hclt_unit.continuous_comp (g := fun x : ℝ ↦ α * x)
      (continuous_const.mul continuous_id)
    have hmap_g :
        (gaussianReal 0 ⟨σSq * τSq, mul_nonneg hNoise.σSq_pos.le hτ_nonneg⟩).map
          (fun x : ℝ ↦ α * x) =
        gaussianReal 0 ⟨2 * c / π₁₁ ^ 2, by positivity [hH3'.1]⟩ := by
      rw [show (fun x : ℝ ↦ α * x) = fun x : ℝ ↦ x * α from funext fun x ↦ mul_comm α x,
        gaussianReal_map_mul_const (μ := (0 : ℝ))
          (v := ⟨σSq * τSq, mul_nonneg hNoise.σSq_pos.le hτ_nonneg⟩) α]
      congr 1
      · simp
      · apply NNReal.coe_injective
        change α ^ 2 * (σSq * τSq) = 2 * c / π₁₁ ^ 2
        dsimp only [τSq, α]
        have hsq_c : Real.sqrt c ^ 2 = c := Real.sq_sqrt hH3'.1.le
        field_simp [hNoise.σSq_pos.ne', hπ_ne]
        nlinarith [hsq_c]
    have hpm_g :
        (⟨(gaussianReal 0 ⟨σSq * τSq, mul_nonneg hNoise.σSq_pos.le hτ_nonneg⟩).map
          (fun x : ℝ ↦ α * x), inferInstance⟩ : ProbabilityMeasure ℝ) =
        ⟨P'.map Z, inferInstance⟩ :=
      Subtype.ext (hmap_g.trans hZ.map_eq.symm)
    exact ⟨hcont_mul.forall_aemeasurable, hZ.aemeasurable, hpm_g ▸ hcont_mul.tendsto⟩
  let stat : ℕ → Ω → ℝ := fun n ω ↦
    Real.sqrt ((n : ℝ) * v n) *
      ∑ i : Fin p,
        arLagUnitVec lam (ρ n) i * (arOlsEst θSeq Φ₀ ε n ω i - θSeq n i)
  let H_inv : Matrix (Fin p) (Fin p) ℂ := (arPrecisionComplex lam σSq)⁻¹
  have hH_unit : IsUnit (arPrecisionComplex lam σSq) :=
    isUnit_arPrecisionComplex hH1 hH21 hNoise.σSq_pos.ne'
  let V_mart : ℕ → Ω → Fin p → ℂ := fun n ω ↦
    (Real.sqrt (n : ℝ))⁻¹ •
      (((arRateDiagSqrt (1 - ρ n)).map Complex.ofReal * (arEigenMatrix (μ n))⁻¹).mulVec
        (((varMartTerm A Φ₀ ε n ω).map Complex.ofReal).mulVec (Pi.single 0 1)))
  have hrem_zero : ∀ {ε' : ℝ}, 0 < ε' →
      Tendsto (fun n ↦ P.real {ω | ε' ≤
        dist (stat n ω) (α * arWeightedMartSum w_unit θSeq Φ₀ ε n ω)}) atTop (𝓝 0) := by
    intro ε' hε'
    have hinv_ball : ∀ {η : ℝ}, 0 < η →
        Tendsto (fun n ↦ P.real {ω | η ≤
          ‖(arRenormGramComplex θSeq lam Φ₀ ε n n ω)⁻¹ - H_inv‖}) atTop (𝓝 0) := by
      intro η hη
      let d_H : ℝ := ‖(arPrecisionComplex lam σSq).det‖
      have hd_H_pos : 0 < d_H := norm_pos_iff.mpr
        (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hH_unit))
      let ψ_inv : Matrix (Fin p) (Fin p) ℂ → Matrix (Fin p) (Fin p) ℂ := fun M ↦
        (((max (d_H / 2) ‖M.det‖) ^ 2 : ℝ) : ℂ)⁻¹ • (star M.det • M.adjugate)
      have hψ_cont : Continuous ψ_inv := by
        have hdet_c : Continuous (fun M : Matrix (Fin p) (Fin p) ℂ ↦ M.det) :=
          Continuous.matrix_det continuous_id
        have hadj_c : Continuous (fun M : Matrix (Fin p) (Fin p) ℂ ↦ M.adjugate) :=
          Continuous.matrix_adjugate continuous_id
        have hden_c : Continuous (fun M : Matrix (Fin p) (Fin p) ℂ ↦
            (((max (d_H / 2) ‖M.det‖) ^ 2 : ℝ) : ℂ)⁻¹) :=
          (Complex.continuous_ofReal.comp ((continuous_const.max hdet_c.norm).pow 2)).inv₀ fun M ↦
            Complex.ofReal_ne_zero.mpr (pow_ne_zero 2
              (lt_of_lt_of_le (half_pos hd_H_pos) (le_max_left _ _)).ne')
        refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
        simp only [ψ_inv, Matrix.smul_apply, smul_eq_mul]
        have hstar_c : Continuous (fun M : Matrix (Fin p) (Fin p) ℂ ↦ star M.det) :=
          continuous_star.comp hdet_c
        have hadj_ij : Continuous (fun M : Matrix (Fin p) (Fin p) ℂ ↦ M.adjugate i j) :=
          (continuous_apply j).comp ((continuous_apply i).comp hadj_c)
        exact (hden_c.comp continuous_id).mul (hstar_c.mul hadj_ij)
      have hψ_eq : ∀ M : Matrix (Fin p) (Fin p) ℂ, d_H / 2 ≤ ‖M.det‖ → ψ_inv M = M⁻¹ := by
        intro M hM
        have hdet_ne : M.det ≠ 0 := norm_pos_iff.mp ((half_pos hd_H_pos).trans_le hM)
        have hmax_eq : max (d_H / 2) ‖M.det‖ = ‖M.det‖ := max_eq_right hM
        have hnormSq : (((‖M.det‖ ^ 2 : ℝ) : ℂ)) = M.det * star M.det := by
          rw [← Complex.normSq_eq_norm_sq]
          exact (Complex.mul_conj M.det).symm
        have hinv_det : (((‖M.det‖ ^ 2 : ℝ) : ℂ))⁻¹ * star M.det = (M.det)⁻¹ := by
          rw [hnormSq, mul_inv, mul_assoc,
            inv_mul_cancel₀ (star_ne_zero.mpr hdet_ne), mul_one]
        dsimp only [ψ_inv]
        rw [hmax_eq, smul_smul, hinv_det, Matrix.inv_def, Ring.inverse_eq_inv']
      have hdet_cont : Continuous (fun M : Matrix (Fin p) (Fin p) ℂ ↦ M.det) :=
        Continuous.matrix_det continuous_id
      obtain ⟨γ₁, hγ₁_pos, hγ₁⟩ := Metric.continuousAt_iff.mp
        (hdet_cont.continuousAt (x := arPrecisionComplex lam σSq)) (d_H / 2) (half_pos hd_H_pos)
      obtain ⟨γ₂, hγ₂_pos, hγ₂⟩ := Metric.continuousAt_iff.mp
        (hψ_cont.continuousAt (x := arPrecisionComplex lam σSq)) η hη
      let γ := min γ₁ γ₂
      have hγ_pos : 0 < γ := lt_min hγ₁_pos hγ₂_pos
      refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono fun ω hω ↦ ?_)
        (tendsto_measureReal_arRenormGramComplex hH1 hH21 hH3 hNoise hγ_pos)
      simp only [Set.mem_ofPred_eq] at hω ⊢
      by_contra hlt
      push Not at hlt
      have hlt1 :
          dist (arRenormGramComplex θSeq lam Φ₀ ε n n ω) (arPrecisionComplex lam σSq) < γ₁ :=
        (dist_eq_norm _ _).trans_lt (hlt.trans_le (min_le_left _ _))
      have hlt2 :
          dist (arRenormGramComplex θSeq lam Φ₀ ε n n ω) (arPrecisionComplex lam σSq) < γ₂ :=
        (dist_eq_norm _ _).trans_lt (hlt.trans_le (min_le_right _ _))
      have hdet_ge : d_H / 2 ≤ ‖(arRenormGramComplex θSeq lam Φ₀ ε n n ω).det‖ := by
        have hb1 := hγ₁ hlt1
        have hsub_le : d_H - ‖(arRenormGramComplex θSeq lam Φ₀ ε n n ω).det‖ ≤
            ‖(arRenormGramComplex θSeq lam Φ₀ ε n n ω).det - (arPrecisionComplex lam σSq).det‖ := by
          simpa [d_H, norm_sub_rev] using norm_sub_norm_le (arPrecisionComplex lam σSq).det
            (arRenormGramComplex θSeq lam Φ₀ ε n n ω).det
        rw [dist_eq_norm] at hb1
        linarith
      have hb2 := hγ₂ hlt2
      rw [hψ_eq _ hdet_ge, hψ_eq _ (by dsimp [d_H]; linarith), dist_eq_norm] at hb2
      change ‖(arRenormGramComplex θSeq lam Φ₀ ε n n ω)⁻¹ - H_inv‖ < η at hb2
      linarith
    have hV_l2 : ∀ j : Fin p, ∃ N_j : ℕ, ∃ B_j > 0,
        (∀ n > N_j, Integrable (fun ω ↦ ‖V_mart n ω j‖ ^ 2) P) ∧
        (∀ n > N_j, ∫ ω, ‖V_mart n ω j‖ ^ 2 ∂P ≤ B_j) := by
      intro j
      let r_sub : ℝ := (1 + Finset.univ.sup' Finset.univ_nonempty
        (fun k : Fin p ↦ if k = 0 then (0 : ℝ) else ‖lam k‖)) / 2
      have hr_sub_nonneg : 0 ≤ r_sub := by
        dsimp [r_sub]
        have h0le : (0 : ℝ) ≤ Finset.univ.sup' Finset.univ_nonempty
            (fun k : Fin p ↦ if k = 0 then (0 : ℝ) else ‖lam k‖) := by
          have := Finset.le_sup' (f := fun k : Fin p ↦ if k = 0 then (0 : ℝ) else ‖lam k‖)
            (Finset.mem_univ 0)
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)] at this
          exact this
        linarith
      have hr_sub_lt : r_sub < 1 := by
        dsimp [r_sub]
        have hsup_lt : (Finset.univ.sup' Finset.univ_nonempty
            (fun k : Fin p ↦ if k = 0 then (0 : ℝ) else ‖lam k‖)) < 1 := by
          rw [Finset.sup'_lt_iff]
          intro k _
          by_cases hk0 : k = 0
          · simp [hk0]
          · simp [hk0, hH21'.2 k hk0]
        linarith
      have hbranch_sub : ∀ᶠ n in atTop, j ≠ 0 → ‖μ n j‖ ≤ r_sub := by
        by_cases hj0 : j = 0
        · exact Eventually.of_forall fun _ h ↦ absurd hj0 h
        · have hlt : ‖lam j‖ < r_sub := by
            have hle : ‖lam j‖ ≤ Finset.univ.sup' Finset.univ_nonempty
                (fun k : Fin p ↦ if k = 0 then (0 : ℝ) else ‖lam k‖) := by
              have := Finset.le_sup' (f := fun k : Fin p ↦ if k = 0 then (0 : ℝ) else ‖lam k‖)
                (Finset.mem_univ j)
              rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj0)] at this
              exact this
            have hsup_lt : (Finset.univ.sup' Finset.univ_nonempty
                (fun k : Fin p ↦ if k = 0 then (0 : ℝ) else ‖lam k‖)) < 1 := by
              linarith [show r_sub = (1 + Finset.univ.sup' Finset.univ_nonempty
                (fun k : Fin p ↦ if k = 0 then (0 : ℝ) else ‖lam k‖)) / 2 from rfl]
            dsimp [r_sub]; linarith
          filter_upwards [((tendsto_arEigenBranch hH1 j).norm).eventually (gt_mem_nhds hlt)] with
            n hn _ using hn.le
      obtain ⟨N_sub, hN_sub⟩ := eventually_atTop.mp hbranch_sub
      obtain ⟨N_init, hN_init⟩ := eventually_atTop.mp
        (hNoise.init_second_moment_o_n.eventually (gt_mem_nhds zero_lt_one))
      let M_idx : ℕ := max (max n₀ n₁) (max N_sub N_init)
      let den_min : ℝ := min 1 (1 - r_sub ^ 2)
      have hden_pos : 0 < den_min := by
        dsimp [den_min]
        refine lt_min zero_lt_one ?_
        nlinarith
      let B_j : ℝ := 4 * σSq * (p : ℝ) * C_P ^ 2 / den_min * (1 + σSq) + 1
      let w_re : ℕ → Fin p → ℝ := fun m a ↦
        (((arRateDiagSqrt (1 - ρ m)).map Complex.ofReal * (arEigenMatrix (μ m))⁻¹ :
          Matrix (Fin p) (Fin p) ℂ) j a).re
      let w_im : ℕ → Fin p → ℝ := fun m a ↦
        (((arRateDiagSqrt (1 - ρ m)).map Complex.ofReal * (arEigenMatrix (μ m))⁻¹ :
          Matrix (Fin p) (Fin p) ℂ) j a).im
      have hsplit_j : ∀ (n : ℕ) (ω : Ω),
          ‖V_mart n ω j‖ ^ 2 =
            (arWeightedMartSum w_re θSeq Φ₀ ε n ω) ^ 2 +
            (arWeightedMartSum w_im θSeq Φ₀ ε n ω) ^ 2 := by
        intro n ω
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq]
        congr 2
        · rw [arWeightedMartSum_eq_inv_sqrt_mul_dotProduct]
          dsimp only [V_mart, A]
          rw [Pi.smul_apply, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero]
          congr 1
          simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.single_apply,
            Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            Finset.mul_sum, w_re]
          refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
          split_ifs <;> simp
        · rw [arWeightedMartSum_eq_inv_sqrt_mul_dotProduct]
          dsimp only [V_mart, A]
          rw [Pi.smul_apply, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, add_zero]
          congr 1
          simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.single_apply,
            Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            Finset.mul_sum, w_im]
          refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
          split_ifs <;> simp
      refine ⟨M_idx, B_j, by dsimp [B_j]; positivity [hNoise.σSq_pos], fun n hn ↦ ?_, fun n hn ↦ ?_⟩
      · simp_rw [hsplit_j n]
        exact (integral_arWeightedMartSum_sq_eq hNoise w_re θSeq n).1.add
          (integral_arWeightedMartSum_sq_eq hNoise w_im θSeq n).1
      · have hn_gt0 : n₀ < n := ((le_max_left n₀ n₁).trans (le_max_left _ _)).trans_lt hn
        have hn_gt1 : n₁ < n := ((le_max_right n₀ n₁).trans (le_max_left _ _)).trans_lt hn
        have hn_sub : N_sub ≤ n := ((le_max_left N_sub N_init).trans (le_max_right _ _)).trans hn.le
        have hn_init : N_init ≤ n :=
          ((le_max_right N_sub N_init).trans (le_max_right _ _)).trans hn.le
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (hn₀.trans hn_gt0.le)
        obtain ⟨hinj, hbounds, _, hdiag_n, _, _, hPinv_le, _⟩ := hdiag_all n hn_gt0
        have hP_unit : IsUnit (arEigenMatrix (μ n)) :=
          isUnit_arEigenMatrix hinj (fun k ↦ norm_pos_iff.mp (hbounds k).1)
        let r_j : ℝ := if j = 0 then Real.sqrt (1 - ρ n) else 1
        let C_w : ℝ := Real.sqrt p * (r_j * C_P)
        have hdiag_pow : ∀ m : ℕ,
            (arEigenMatrix (μ n))⁻¹ * ((A n).map Complex.ofReal ^ m) =
              Matrix.diagonal (fun k ↦ (μ n k) ^ m) * (arEigenMatrix (μ n))⁻¹ := by
          intro m
          induction m with
          | zero =>
              have hdiag1 : Matrix.diagonal (fun k : Fin p ↦ μ n k ^ 0) = 1 := by
                ext a b; simp [Matrix.diagonal_apply, Matrix.one_apply]
              rw [pow_zero, Matrix.mul_one, hdiag1, Matrix.one_mul]
          | succ m ihm =>
              calc (arEigenMatrix (μ n))⁻¹ * ((A n).map Complex.ofReal ^ (m + 1))
                  = ((arEigenMatrix (μ n))⁻¹ * ((A n).map Complex.ofReal ^ m)) *
                      ((A n).map Complex.ofReal) := by rw [pow_succ, ← Matrix.mul_assoc]
                _ = Matrix.diagonal (fun k ↦ (μ n k) ^ m) *
                      ((arEigenMatrix (μ n))⁻¹ * arEigenMatrix (μ n)) *
                      Matrix.diagonal (μ n) * (arEigenMatrix (μ n))⁻¹ := by
                    rw [ihm, show (A n).map Complex.ofReal =
                      arEigenMatrix (μ n) * Matrix.diagonal (μ n) * (arEigenMatrix (μ n))⁻¹
                      from hdiag_n]
                    simp only [Matrix.mul_assoc]
                _ = Matrix.diagonal (fun k ↦ (μ n k) ^ (m + 1)) * (arEigenMatrix (μ n))⁻¹ := by
                    rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hP_unit),
                      Matrix.mul_one, Matrix.diagonal_mul_diagonal]
                    simp only [pow_succ]
        have hrow_norm : ∀ (m : ℕ) (a : Fin p),
            ‖(((arRateDiagSqrt (1 - ρ n)).map Complex.ofReal * (arEigenMatrix (μ n))⁻¹) *
              (((A n).map Complex.ofReal) ^ m) : Matrix (Fin p) (Fin p) ℂ) j a‖ ≤
              r_j * C_P * ‖μ n j‖ ^ m := by
          intro m a
          rw [Matrix.mul_assoc, hdiag_pow m, Matrix.mul_apply]
          rw [Finset.sum_eq_single j]
          · simp only [Matrix.mul_apply, Matrix.map_apply, arRateDiagSqrt_def,
              Matrix.diagonal_apply]
            rw [Finset.sum_eq_single j]
            · simp only [↓reduceIte, r_j, norm_mul, norm_pow, Complex.norm_real,
                Real.norm_eq_abs]
              rw [abs_of_nonneg (by positivity)]
              have hPinv_ja : ‖(arEigenMatrix (μ n))⁻¹ j a‖ ≤ C_P := by
                have hle_f : ‖(arEigenMatrix (μ n))⁻¹ j a‖ ≤ ‖(arEigenMatrix (μ n))⁻¹‖ := by
                  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
                  simp only [Real.rpow_two]
                  refine Real.le_sqrt_of_sq_le ?_
                  have h1 : ‖(arEigenMatrix (μ n))⁻¹ j a‖ ^ 2 ≤
                      ∑ b : Fin p, ‖(arEigenMatrix (μ n))⁻¹ j b‖ ^ 2 :=
                    Finset.single_le_sum (f := fun b : Fin p ↦ ‖(arEigenMatrix (μ n))⁻¹ j b‖ ^ 2)
                      (fun _ _ ↦ by positivity) (Finset.mem_univ a)
                  exact h1.trans (Finset.single_le_sum
                    (f := fun r : Fin p ↦ ∑ b : Fin p, ‖(arEigenMatrix (μ n))⁻¹ r b‖ ^ 2)
                    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) (Finset.mem_univ j))
                exact hle_f.trans hPinv_le
              calc (if j = 0 then Real.sqrt (1 - ρ n) else 1) *
                    (‖μ n j‖ ^ m * ‖(arEigenMatrix (μ n))⁻¹ j a‖)
                  ≤ (if j = 0 then Real.sqrt (1 - ρ n) else 1) * (‖μ n j‖ ^ m * C_P) :=
                    mul_le_mul_of_nonneg_left
                      (mul_le_mul_of_nonneg_left hPinv_ja (by positivity)) (by positivity)
                _ = (if j = 0 then Real.sqrt (1 - ρ n) else 1) * C_P * ‖μ n j‖ ^ m := by ring
            · intro b _ hbj; simp [Ne.symm hbj]
            · intro hj; exact (hj (Finset.mem_univ j)).elim
          · intro b _ hbj; simp [arRateDiagSqrt_def, Ne.symm hbj]
          · intro hj; exact (hj (Finset.mem_univ j)).elim
        have hw_re_bd : ∀ m : ℕ,
            ‖WithLp.toLp 2 ((A n ^ m)ᵀ.mulVec (w_re n))‖ ≤ C_w * ‖μ n j‖ ^ m := by
          intro m
          rw [EuclideanSpace.norm_eq]
          refine Real.sqrt_le_iff.mpr ⟨by positivity [hC_P], ?_⟩
          have hentry : ∀ a : Fin p, ((A n ^ m)ᵀ.mulVec (w_re n)) a =
              ((((arRateDiagSqrt (1 - ρ n)).map Complex.ofReal * (arEigenMatrix (μ n))⁻¹) *
                (((A n).map Complex.ofReal) ^ m) : Matrix (Fin p) (Fin p) ℂ) j a).re := by
            intro a
            have hpow_map : (A n ^ m).map Complex.ofReal = (A n).map Complex.ofReal ^ m :=
              (Complex.ofRealHom.mapMatrix).map_pow (A n) m
            rw [Matrix.mul_apply, ← hpow_map]
            simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct,
              Matrix.map_apply, Complex.re_sum, Complex.mul_re,
              Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, w_re]
            refine Finset.sum_congr rfl fun b _ ↦ by ring
          calc ∑ a : Fin p, ‖((A n ^ m)ᵀ.mulVec (w_re n)) a‖ ^ 2
              ≤ ∑ _a : Fin p, (r_j * C_P * ‖μ n j‖ ^ m) ^ 2 := by
                  refine Finset.sum_le_sum fun a _ ↦ ?_
                  rw [hentry a, Real.norm_eq_abs, sq_abs]
                  have hre_le := (Complex.abs_re_le_norm _).trans (hrow_norm m a)
                  exact sq_le_sq.mpr (hre_le.trans (le_abs_self _))
            _ = (C_w * ‖μ n j‖ ^ m) ^ 2 := by
                  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                    C_w, mul_pow, Real.sq_sqrt (Nat.cast_nonneg p)]
                  ring
        have hw_im_bd : ∀ m : ℕ,
            ‖WithLp.toLp 2 ((A n ^ m)ᵀ.mulVec (w_im n))‖ ≤ C_w * ‖μ n j‖ ^ m := by
          intro m
          rw [EuclideanSpace.norm_eq]
          refine Real.sqrt_le_iff.mpr ⟨by positivity [hC_P], ?_⟩
          have hentry : ∀ a : Fin p, ((A n ^ m)ᵀ.mulVec (w_im n)) a =
              ((((arRateDiagSqrt (1 - ρ n)).map Complex.ofReal * (arEigenMatrix (μ n))⁻¹) *
                (((A n).map Complex.ofReal) ^ m) : Matrix (Fin p) (Fin p) ℂ) j a).im := by
            intro a
            have hpow_map : (A n ^ m).map Complex.ofReal = (A n).map Complex.ofReal ^ m :=
              (Complex.ofRealHom.mapMatrix).map_pow (A n) m
            rw [Matrix.mul_apply, ← hpow_map]
            simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct,
              Matrix.map_apply, Complex.im_sum, Complex.mul_im,
              Complex.ofReal_re, Complex.ofReal_im, mul_zero, w_im]
            refine Finset.sum_congr rfl fun b _ ↦ by ring
          calc ∑ a : Fin p, ‖((A n ^ m)ᵀ.mulVec (w_im n)) a‖ ^ 2
              ≤ ∑ _a : Fin p, (r_j * C_P * ‖μ n j‖ ^ m) ^ 2 := by
                  refine Finset.sum_le_sum fun a _ ↦ ?_
                  rw [hentry a, Real.norm_eq_abs, sq_abs]
                  have him_le := (Complex.abs_im_le_norm _).trans (hrow_norm m a)
                  exact sq_le_sq.mpr (him_le.trans (le_abs_self _))
            _ = (C_w * ‖μ n j‖ ^ m) ^ 2 := by
                  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                    C_w, mul_pow, Real.sq_sqrt (Nat.cast_nonneg p)]
                  ring
        have hμ_lt1 : ‖μ n j‖ < 1 := (hbounds j).2
        have hgeom_j : (1 - ‖μ n j‖ ^ 2)⁻¹ ≤ 1 / (r_j ^ 2 * den_min) := by
          by_cases hj0 : j = 0
          · subst hj0
            have hμ0 := (hbranch21 n hn_gt1).1
            have hnorm0 : ‖μ n 0‖ = ρ n := by
              dsimp only [μ]
              rw [hμ0, norm_mul, hH1'.2.2.2.2.2, one_mul, Complex.norm_real, Real.norm_eq_abs,
                abs_of_nonneg (realSpectralRadius_nonneg _)]
            have hr0_sq : r_j ^ 2 = 1 - ρ n := by
              dsimp only [r_j]
              rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
                Real.sq_sqrt (sub_nonneg.mpr (hH3'.2.1 n (hn₀.trans hn_gt0.le)).le)]
            rw [hnorm0, hr0_sq]
            have hρ_nonneg : 0 ≤ ρ n := realSpectralRadius_nonneg _
            have h1ρ_pos : 0 < 1 - ρ n := sub_pos.mpr (hH3'.2.1 n (hn₀.trans hn_gt0.le))
            have hden_le1 : den_min ≤ 1 := min_le_left _ _
            have hfac : 1 - ρ n ^ 2 = (1 - ρ n) * (1 + ρ n) := by ring
            rw [hfac, ← one_div]
            exact one_div_le_one_div_of_le (mul_pos h1ρ_pos hden_pos)
              (mul_le_mul_of_nonneg_left (by linarith) h1ρ_pos.le)
          · have hrj1 : r_j = 1 := by simp [r_j, hj0]
            rw [hrj1, one_pow, one_mul, one_div]
            have hsub_le := hN_sub n hn_sub hj0
            have h1_sub : den_min ≤ 1 - ‖μ n j‖ ^ 2 := by
              have h1 : 1 - r_sub ^ 2 ≤ 1 - ‖μ n j‖ ^ 2 := by nlinarith [norm_nonneg (μ n j)]
              exact (min_le_right _ _).trans h1
            exact inv_anti₀ hden_pos h1_sub
        have h_est_w : ∀ w' : ℕ → Fin p → ℝ,
            (∀ m : ℕ, ‖WithLp.toLp 2 ((A n ^ m)ᵀ.mulVec (w' n))‖ ≤ C_w * ‖μ n j‖ ^ m) →
            ∫ ω, (arWeightedMartSum w' θSeq Φ₀ ε n ω) ^ 2 ∂P ≤
              2 * σSq * (p : ℝ) * C_P ^ 2 / den_min * (1 + σSq) := by
          intro w' hw'
          rw [(integral_arWeightedMartSum_sq_eq hNoise w' θSeq n).2]
          have hsum_proj :
              ∑ k ∈ Finset.range n, ∫ ω, (arWeightedStateProj w' θSeq Φ₀ ε n k ω) ^ 2 ∂P ≤
              2 * (C_w ^ 2 * (1 - ‖μ n j‖ ^ 2)⁻¹) *
                (∫ ω, ‖WithLp.toLp 2 (Φ₀ n ω)‖ ^ 2 ∂P + (n : ℝ) * σSq) := by
            have hgeom_sum : ∀ m : ℕ,
                ∑ l ∈ Finset.range m, (C_w * ‖μ n j‖ ^ l) ^ 2 ≤
                  C_w ^ 2 * (1 - ‖μ n j‖ ^ 2)⁻¹ := by
              intro m
              have h1 : ∑ l ∈ Finset.range m, (C_w * ‖μ n j‖ ^ l) ^ 2 =
                  C_w ^ 2 * ∑ l ∈ Finset.range m, (‖μ n j‖ ^ 2) ^ l := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ by ring
              rw [h1]
              refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg C_w)
              have hlt1 : ‖μ n j‖ ^ 2 < 1 := by nlinarith [norm_nonneg (μ n j)]
              have h2 : (1 - ‖μ n j‖ ^ 2) * ∑ l ∈ Finset.range m, (‖μ n j‖ ^ 2) ^ l ≤ 1 := by
                rw [mul_comm, geom_sum_mul_neg]; linarith [pow_nonneg (sq_nonneg ‖μ n j‖) m]
              rw [← one_div, le_div_iff₀ (by linarith), mul_comm]
              exact h2
            calc ∑ k ∈ Finset.range n, ∫ ω, (arWeightedStateProj w' θSeq Φ₀ ε n k ω) ^ 2 ∂P
                ≤ ∑ k ∈ Finset.range n,
                    (2 * (C_w * ‖μ n j‖ ^ k) ^ 2 * ∫ ω, ‖WithLp.toLp 2 (Φ₀ n ω)‖ ^ 2 ∂P +
                      2 * σSq * ∑ l ∈ Finset.range k, (C_w * ‖μ n j‖ ^ (k - 1 - l)) ^ 2) :=
                  Finset.sum_le_sum fun k _ ↦ integral_arWeightedStateProj_sq_le hNoise w' θSeq n k
                    (fun m ↦ by positivity [hC_P]) (fun m _ ↦ hw' m)
              _ ≤ ∑ k ∈ Finset.range n,
                    (2 * (C_w * ‖μ n j‖ ^ k) ^ 2 * ∫ ω, ‖WithLp.toLp 2 (Φ₀ n ω)‖ ^ 2 ∂P +
                      2 * σSq * (C_w ^ 2 * (1 - ‖μ n j‖ ^ 2)⁻¹)) := by
                  refine Finset.sum_le_sum fun k _ ↦ ?_
                  rw [Finset.sum_range_reflect (fun l ↦ (C_w * ‖μ n j‖ ^ l) ^ 2) k]
                  exact add_le_add_right
                    (mul_le_mul_of_nonneg_left (hgeom_sum k)
                      (mul_nonneg zero_le_two hNoise.σSq_pos.le)) _
              _ = 2 * (∑ k ∈ Finset.range n, (C_w * ‖μ n j‖ ^ k) ^ 2) *
                    ∫ ω, ‖WithLp.toLp 2 (Φ₀ n ω)‖ ^ 2 ∂P +
                  2 * (C_w ^ 2 * (1 - ‖μ n j‖ ^ 2)⁻¹) * ((n : ℝ) * σSq) := by
                  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
                    Finset.sum_const, Finset.card_range, nsmul_eq_mul]
                  ring
              _ ≤ 2 * (C_w ^ 2 * (1 - ‖μ n j‖ ^ 2)⁻¹) *
                    (∫ ω, ‖WithLp.toLp 2 (Φ₀ n ω)‖ ^ 2 ∂P + (n : ℝ) * σSq) := by
                  have hint_nn : 0 ≤ ∫ ω, ‖WithLp.toLp 2 (Φ₀ n ω)‖ ^ 2 ∂P :=
                    integral_nonneg fun _ ↦ sq_nonneg _
                  nlinarith [hgeom_sum n]
          have hCw_inv : C_w ^ 2 * (1 - ‖μ n j‖ ^ 2)⁻¹ ≤ (p : ℝ) * C_P ^ 2 / den_min := by
            have hrj_pos : 0 < r_j := by
              by_cases hj0 : j = 0
              · dsimp only [r_j]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hj0 h)]
                exact Real.sqrt_pos.mpr (sub_pos.mpr (hH3'.2.1 n (hn₀.trans hn_gt0.le)))
              · dsimp only [r_j]
                rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj0)]
                exact zero_lt_one
            have hCw_sq : C_w ^ 2 = (p : ℝ) * C_P ^ 2 * r_j ^ 2 := by
              dsimp [C_w]; rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg p)]; ring
            rw [hCw_sq]
            calc (p : ℝ) * C_P ^ 2 * r_j ^ 2 * (1 - ‖μ n j‖ ^ 2)⁻¹
                ≤ (p : ℝ) * C_P ^ 2 * r_j ^ 2 * (1 / (r_j ^ 2 * den_min)) :=
                  mul_le_mul_of_nonneg_left hgeom_j (by positivity)
              _ = (p : ℝ) * C_P ^ 2 / den_min := by field_simp [hrj_pos.ne', hden_pos.ne']
          have hinit_le1 : (∫ ω, ‖WithLp.toLp 2 (Φ₀ n ω)‖ ^ 2 ∂P) / (n : ℝ) ≤ 1 :=
            (hN_init n hn_init).le
          have hinit_le_n : ∫ ω, ‖WithLp.toLp 2 (Φ₀ n ω)‖ ^ 2 ∂P ≤ (n : ℝ) :=
            (div_le_one hn_pos).mp hinit_le1
          calc (n : ℝ)⁻¹ * σSq *
                ∑ k ∈ Finset.range n, ∫ ω, (arWeightedStateProj w' θSeq Φ₀ ε n k ω) ^ 2 ∂P
              ≤ (n : ℝ)⁻¹ * σSq *
                  (2 * ((p : ℝ) * C_P ^ 2 / den_min) * ((n : ℝ) + (n : ℝ) * σSq)) := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity [hNoise.σSq_pos])
                have hnonneg_sum : 0 ≤ ∫ ω, ‖WithLp.toLp 2 (Φ₀ n ω)‖ ^ 2 ∂P + (n : ℝ) * σSq :=
                  add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity [hNoise.σSq_pos])
                have hpos_fac : 0 ≤ (p : ℝ) * C_P ^ 2 / den_min := by positivity
                nlinarith
            _ = 2 * σSq * (p : ℝ) * C_P ^ 2 / den_min * (1 + σSq) := by
                field_simp [hn_pos.ne']
        simp_rw [hsplit_j n]
        rw [integral_add (integral_arWeightedMartSum_sq_eq hNoise w_re θSeq n).1
          (integral_arWeightedMartSum_sq_eq hNoise w_im θSeq n).1]
        have hre_le := h_est_w w_re hw_re_bd
        have him_le := h_est_w w_im hw_im_bd
        have h4 : 2 * (2 * σSq * (p : ℝ) * C_P ^ 2 / den_min * (1 + σSq)) =
            4 * σSq * (p : ℝ) * C_P ^ 2 / den_min * (1 + σSq) := by ring
        dsimp only [B_j]
        linarith
    choose N_j B_j hBj_pos hVj_int hVj_l2 using hV_l2
    let S_bad : ℕ → Set Ω := fun n ↦
      {ω | ¬ IsUnit (arRenormGramComplex θSeq lam Φ₀ ε n n ω)} ∪
      ⋃ j : Fin p, {ω | ε' / (2 * (p : ℝ) * Real.sqrt c) ≤
        |(((arRenormGramComplex θSeq lam Φ₀ ε n n ω)⁻¹ - H_inv) 0 j).re * (V_mart n ω j).re -
          (((arRenormGramComplex θSeq lam Φ₀ ε n n ω)⁻¹ - H_inv) 0 j).im * (V_mart n ω j).im|}
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (NeZero.pos p)
    have hsqrt_c_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hH3'.1
    have hsub_ev : ∀ᶠ n : ℕ in atTop,
        {ω | ε' ≤ dist (stat n ω) (α * arWeightedMartSum w_unit θSeq Φ₀ ε n ω)} ⊆ S_bad n := by
      filter_upwards [eventually_gt_atTop (max n₀ n₁), eventually_ge_atTop 1] with n hn hn1 ω hω
      simp only [Set.mem_ofPred_eq, Real.dist_eq] at hω
      by_cases hSig : IsUnit (arRenormGramComplex θSeq lam Φ₀ ε n n ω)
      · right
        rw [Set.mem_iUnion]
        have hn_gt0 : n₀ < n := (le_max_left n₀ n₁).trans_lt hn
        have hn_gt1 : n₁ < n := (le_max_right n₀ n₁).trans_lt hn
        obtain ⟨hinj, hbounds, _, _, _, _, _, _⟩ := hdiag_all n hn_gt0
        obtain ⟨hμ0_eq, _, _⟩ := hbranch21 n hn_gt1
        have h1ρ_eq : 1 - ρ n = c / v n := by dsimp [ρ, A]; linarith [hH3'.2.2.1 n hn1]
        have hr_pos : 0 < 1 - ρ n := by rw [h1ρ_eq]; exact div_pos hH3'.1 (hH3.le_and_pos hn1).2
        have hP_unit : IsUnit (arEigenMatrix (μ n)) :=
          isUnit_arEigenMatrix hinj (fun k ↦ norm_pos_iff.mp (hbounds k).1)
        have hols_c := arOlsEst_sub_eq_of_isUnit θSeq lam Φ₀ ε hr_pos hP_unit hSig hn1
        have hL_col0 : ∀ i : Fin p,
            ((arLagUnitVec lam (ρ n) i : ℝ) : ℂ) = arEigenMatrix (μ n) i 0 := by
          intro i
          dsimp only [μ, ρ, A]
          simp only [arLagUnitVec, arEigenMatrix_apply, Complex.ofReal_pow,
            Complex.ofReal_inv, Complex.ofReal_mul]
          rw [hμ0_eq]
          congr 2
          have hlam0_c : ((lam 0).re : ℂ) = lam 0 := by
            apply Complex.ext <;> simp [him0]
          rw [hlam0_c]
        have hinner_eq :
            ((∑ i : Fin p, arLagUnitVec lam (ρ n) i *
              (arOlsEst θSeq Φ₀ ε n ω i - θSeq n i) : ℝ) : ℂ) =
            Real.sqrt (1 - ρ n) *
              ((arRenormGramComplex θSeq lam Φ₀ ε n n ω)⁻¹.mulVec
                (((arRateDiagSqrt (1 - ρ n)).map Complex.ofReal * (arEigenMatrix (μ n))⁻¹).mulVec
                  ((((n : ℝ)⁻¹ • varMartTerm A Φ₀ ε n ω).map Complex.ofReal).mulVec
                    (Pi.single 0 1)))) 0 := by
          have hsum_c :
              ((∑ i : Fin p, arLagUnitVec lam (ρ n) i *
                (arOlsEst θSeq Φ₀ ε n ω i - θSeq n i) : ℝ) : ℂ) =
              ∑ i : Fin p, arEigenMatrix (μ n) i 0 *
                ((arOlsEst θSeq Φ₀ ε n ω i - θSeq n i : ℝ) : ℂ) := by
            simp only [Complex.ofReal_sum, Complex.ofReal_mul]
            exact Finset.sum_congr rfl fun i _ ↦ by rw [hL_col0 i]
          rw [hsum_c]
          dsimp only [A, ρ, μ] at hols_c ⊢
          have hrew_ols :
              (∑ i : Fin p, arEigenMatrix (arEigenBranch θSeq lam n) i 0 *
                ((arOlsEst θSeq Φ₀ ε n ω i - θSeq n i : ℝ) : ℂ)) =
              ∑ i : Fin p, arEigenMatrix (arEigenBranch θSeq lam n) i 0 *
                (((arEigenMatrix (arEigenBranch θSeq lam n))ᵀ⁻¹ *
                  (arRateDiagSqrt (1 - realSpectralRadius (arCompanion (θSeq n)))).map
                    Complex.ofReal *
                  (arRenormGramComplex θSeq lam Φ₀ ε n n ω)⁻¹).mulVec
                  (((arRateDiagSqrt (1 - realSpectralRadius (arCompanion (θSeq n)))).map
                    Complex.ofReal *
                    (arEigenMatrix (arEigenBranch θSeq lam n))⁻¹).mulVec
                    ((((n : ℝ)⁻¹ • varMartTerm (fun m ↦ arCompanion (θSeq m)) Φ₀ ε n ω).map
                      Complex.ofReal).mulVec (Pi.single 0 1))) i) :=
            Finset.sum_congr rfl fun i _ ↦ by rw [congrFun hols_c i]
          rw [hrew_ols]
          let w_rhs : Fin p → ℂ :=
            ((arRenormGramComplex θSeq lam Φ₀ ε n n ω)⁻¹).mulVec
              (((arRateDiagSqrt (1 - realSpectralRadius (arCompanion (θSeq n)))).map
                  Complex.ofReal *
                (arEigenMatrix (arEigenBranch θSeq lam n))⁻¹).mulVec
                ((((n : ℝ)⁻¹ • varMartTerm (fun m ↦ arCompanion (θSeq m)) Φ₀ ε n ω).map
                  Complex.ofReal).mulVec (Pi.single 0 1)))
          have hmul_row0 :
              ∑ i : Fin p, arEigenMatrix (arEigenBranch θSeq lam n) i 0 *
                (((arEigenMatrix (arEigenBranch θSeq lam n))ᵀ⁻¹ *
                  (arRateDiagSqrt (1 - realSpectralRadius (arCompanion (θSeq n)))).map
                    Complex.ofReal).mulVec w_rhs i) =
              Real.sqrt (1 - realSpectralRadius (arCompanion (θSeq n))) * w_rhs 0 := by
            let Pn : Matrix (Fin p) (Fin p) ℂ := arEigenMatrix (arEigenBranch θSeq lam n)
            let Vhalf : Matrix (Fin p) (Fin p) ℂ :=
              (arRateDiagSqrt (1 - realSpectralRadius (arCompanion (θSeq n)))).map Complex.ofReal
            have hPt_unit : IsUnit Pnᵀ := by
              rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
              exact (Matrix.isUnit_iff_isUnit_det _).mp hP_unit
            have hrow0_eq :
                (∑ i : Fin p, Pn i 0 * ((Pnᵀ⁻¹ * Vhalf).mulVec w_rhs i)) =
                (Pnᵀ.mulVec ((Pnᵀ⁻¹ * Vhalf).mulVec w_rhs)) 0 := by
              simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
            rw [hrow0_eq, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
              Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hPt_unit),
              Matrix.one_mul]
            simp only [Vhalf, Matrix.mulVec, dotProduct, Matrix.map_apply, arRateDiagSqrt_def,
              Matrix.diagonal_apply]
            rw [Finset.sum_eq_single 0]
            · simp
            · intro b _ hb0; simp [Ne.symm hb0]
            · intro h0; exact (h0 (Finset.mem_univ 0)).elim
          dsimp only [w_rhs] at hmul_row0
          simpa only [Matrix.mulVec_mulVec, Matrix.mul_assoc] using hmul_row0
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
        have hvn_pos : 0 < v n := (hH3.le_and_pos hn1).2
        have hstat_decomp :
            stat n ω - α * arWeightedMartSum w_unit θSeq Φ₀ ε n ω =
              Real.sqrt c *
                (((arRenormGramComplex θSeq lam Φ₀ ε n n ω)⁻¹ - H_inv).mulVec
                  (V_mart n ω) 0).re := by
          have hinner_re := congrArg Complex.re hinner_eq
          simp only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero]
            at hinner_re
          have hV_scale :
              ((arRenormGramComplex θSeq lam Φ₀ ε n n ω)⁻¹.mulVec
                (((arRateDiagSqrt (1 - ρ n)).map Complex.ofReal * (arEigenMatrix (μ n))⁻¹).mulVec
                  ((((n : ℝ)⁻¹ • varMartTerm A Φ₀ ε n ω).map Complex.ofReal).mulVec
                    (Pi.single 0 1)))) 0 =
              ((Real.sqrt (n : ℝ))⁻¹ : ℂ) *
                ((arRenormGramComplex θSeq lam Φ₀ ε n n ω)⁻¹.mulVec (V_mart n ω) 0) := by
            have hvec_eq :
                (((arRateDiagSqrt (1 - ρ n)).map Complex.ofReal * (arEigenMatrix (μ n))⁻¹).mulVec
                  ((((n : ℝ)⁻¹ • varMartTerm A Φ₀ ε n ω).map Complex.ofReal).mulVec
                    (Pi.single 0 1))) =
                ((Real.sqrt (n : ℝ))⁻¹ : ℂ) • V_mart n ω := by
              have hinv_n : ((n : ℝ)⁻¹ : ℂ) =
                  ((Real.sqrt (n : ℝ))⁻¹ : ℂ) * ((Real.sqrt (n : ℝ))⁻¹ : ℂ) := by
                norm_cast
                rw [← mul_inv, Real.mul_self_sqrt hn_pos.le]
              have hmat : (((n : ℝ)⁻¹ • varMartTerm A Φ₀ ε n ω).map Complex.ofReal) =
                  (((Real.sqrt (n : ℝ))⁻¹ : ℂ) * ((Real.sqrt (n : ℝ))⁻¹ : ℂ)) •
                    ((varMartTerm A Φ₀ ε n ω).map Complex.ofReal) := by
                push_cast at hinv_n
                ext a b; simp [Matrix.smul_apply, Matrix.map_apply, hinv_n]
              have hreal_smul : V_mart n ω =
                  ((Real.sqrt (n : ℝ))⁻¹ : ℂ) •
                    (((arRateDiagSqrt (1 - ρ n)).map Complex.ofReal *
                      (arEigenMatrix (μ n))⁻¹).mulVec
                      (((varMartTerm A Φ₀ ε n ω).map Complex.ofReal).mulVec (Pi.single 0 1))) := by
                ext k; simp [V_mart, Complex.real_smul]
              rw [hmat, Matrix.smul_mulVec, Matrix.mulVec_smul, hreal_smul, ← mul_smul]
            rw [hvec_eq, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
          have hHinv_V0 :
              Real.sqrt c * (H_inv.mulVec (V_mart n ω) 0).re =
                α * arWeightedMartSum w_unit θSeq Φ₀ ε n ω := by
            have hHinv0 : H_inv.mulVec (V_mart n ω) 0 = H_inv 0 0 * V_mart n ω 0 := by
              simp only [Matrix.mulVec, dotProduct]
              rw [Finset.sum_eq_single 0]
              · intro j _ hj0
                have h0j : H_inv 0 j = 0 :=
                  arPrecisionComplex_inv_zero_of_ne hH1 hH21 hNoise.σSq_pos.ne' hj0
                simp [h0j]
              · intro h0; exact (h0 (Finset.mem_univ 0)).elim
            have hH00_inv : H_inv 0 0 = ((2 / (σSq * π₁₁ ^ 2) : ℝ) : ℂ) := by
              have hunit0 := (Matrix.isUnit_iff_isUnit_det _).mp hH_unit
              have hmul := Matrix.nonsing_inv_mul (arPrecisionComplex lam σSq) hunit0
              have h00 := congrFun (congrFun hmul 0) 0
              rw [Matrix.mul_apply, Finset.sum_eq_single 0] at h00
              · simp only [H_inv, arPrecisionComplex_def, Matrix.smul_apply,
                  arPrecisionStdComplex_apply_zero_zero, hπ_c, smul_eq_mul, Matrix.one_apply,
                  ↓reduceIte] at h00 ⊢
                have hden_ne : ((σSq * π₁₁ ^ 2 / 2 : ℝ) : ℂ) ≠ 0 := by
                  exact Complex.ofReal_ne_zero.mpr (by positivity [hNoise.σSq_pos])
                have hcast : (σSq : ℂ) * ((π₁₁ : ℂ) ^ 2 / 2) = ((σSq * π₁₁ ^ 2 / 2 : ℝ) : ℂ) := by
                  push_cast; ring
                rw [hcast] at h00
                have hdiv := eq_div_of_mul_eq hden_ne h00
                rw [hdiv]
                push_cast; field_simp [hNoise.σSq_pos.ne', hπ_ne]
              · intro j _ hj0; simp [arPrecisionComplex_def, hj0]
              · intro h0; exact (h0 (Finset.mem_univ 0)).elim
            have hV0_re : (V_mart n ω 0).re = arWeightedMartSum w_unit θSeq Φ₀ ε n ω := by
              have hcol0 :
                  ((varMartTerm A Φ₀ ε n ω).map Complex.ofReal).mulVec (Pi.single 0 1) =
                  fun a : Fin p ↦ ((varMartTerm A Φ₀ ε n ω a 0 : ℝ) : ℂ) := by
                ext a
                simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.single_apply]
                rw [Finset.sum_eq_single 0]
                · simp
                · intro b _ hb0; simp [hb0]
                · intro h0; exact (h0 (Finset.mem_univ 0)).elim
              have hcol0_r :
                  (varMartTerm (fun m ↦ arCompanion (θSeq m)) Φ₀ ε n ω).mulVec (Pi.single 0 1) =
                  fun a : Fin p ↦ varMartTerm (fun m ↦ arCompanion (θSeq m)) Φ₀ ε n ω a 0 := by
                ext a
                simp only [Matrix.mulVec, dotProduct, Pi.single_apply]
                rw [Finset.sum_eq_single 0]
                · simp
                · intro b _ hb0; simp [hb0]
                · intro h0; exact (h0 (Finset.mem_univ 0)).elim
              rw [arWeightedMartSum_eq_inv_sqrt_mul_dotProduct, hcol0_r]
              dsimp only [V_mart]
              rw [hcol0, Pi.smul_apply, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
                Complex.ofReal_im, zero_mul, sub_zero]
              congr 1
              simp only [Matrix.mulVec, dotProduct, Complex.re_sum, Complex.mul_re,
                Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, w_unit, A, ρ, μ]
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              have hR0x :
                  (((arRateDiagSqrt (1 - realSpectralRadius (arCompanion (θSeq n)))).map
                    Complex.ofReal *
                    (arEigenMatrix (arEigenBranch θSeq lam n))⁻¹ :
                    Matrix (Fin p) (Fin p) ℂ) 0 x).re =
                  Real.sqrt (1 - realSpectralRadius (arCompanion (θSeq n))) *
                    ((arEigenMatrix (arEigenBranch θSeq lam n))⁻¹ 0 x).re := by
                simp only [Matrix.mul_apply, Matrix.map_apply, arRateDiagSqrt_def,
                  Matrix.diagonal_apply]
                rw [Finset.sum_eq_single 0]
                · simp
                · intro b _ hb0; simp [Ne.symm hb0]
                · intro h0; exact (h0 (Finset.mem_univ 0)).elim
              rw [hR0x]
            rw [hHinv0, hH00_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
              zero_mul, sub_zero, hV0_re]
            dsimp [α]; ring
          have hsqrt_prod :
              Real.sqrt ((n : ℝ) * v n) * (Real.sqrt (1 - ρ n) * (Real.sqrt (n : ℝ))⁻¹) =
                Real.sqrt c := by
            rw [Real.sqrt_mul hn_pos.le, h1ρ_eq, Real.sqrt_div hH3'.1.le]
            field_simp [(Real.sqrt_pos.mpr hn_pos).ne', (Real.sqrt_pos.mpr hvn_pos).ne']
          have hsub_mat :
              ((arRenormGramComplex θSeq lam Φ₀ ε n n ω)⁻¹ - H_inv).mulVec (V_mart n ω) 0 =
              (arRenormGramComplex θSeq lam Φ₀ ε n n ω)⁻¹.mulVec (V_mart n ω) 0 -
                H_inv.mulVec (V_mart n ω) 0 := by
            simp [Matrix.sub_mulVec]
          dsimp only [stat]
          rw [hinner_re, hV_scale, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero, ← hHinv_V0, hsub_mat, Complex.sub_re, mul_sub]
          congr 1
          calc Real.sqrt ((n : ℝ) * v n) * (Real.sqrt (1 - ρ n) * ((Real.sqrt (n : ℝ))⁻¹ *
                  ((arRenormGramComplex θSeq lam Φ₀ ε n n ω)⁻¹.mulVec (V_mart n ω) 0).re))
              = (Real.sqrt ((n : ℝ) * v n) * (Real.sqrt (1 - ρ n) * (Real.sqrt (n : ℝ))⁻¹)) *
                  ((arRenormGramComplex θSeq lam Φ₀ ε n n ω)⁻¹.mulVec (V_mart n ω) 0).re := by ring
            _ = Real.sqrt c *
                  ((arRenormGramComplex θSeq lam Φ₀ ε n n ω)⁻¹.mulVec (V_mart n ω) 0).re := by
                rw [hsqrt_prod]
        rw [hstat_decomp, abs_mul, abs_of_pos hsqrt_c_pos] at hω
        by_contra hnot_union
        simp only [not_exists] at hnot_union
        have hall : ∀ j ∈ (Finset.univ : Finset (Fin p)),
            |(((arRenormGramComplex θSeq lam Φ₀ ε n n ω)⁻¹ - H_inv) 0 j).re * (V_mart n ω j).re -
              (((arRenormGramComplex θSeq lam Φ₀ ε n n ω)⁻¹ - H_inv) 0 j).im * (V_mart n ω j).im| <
            ε' / (2 * (p : ℝ) * Real.sqrt c) :=
          fun j _ ↦ lt_of_not_ge (hnot_union j)
        have hsum_le :
            |(((arRenormGramComplex θSeq lam Φ₀ ε n n ω)⁻¹ - H_inv).mulVec (V_mart n ω) 0).re| <
              ε' / (2 * Real.sqrt c) := by
          simp only [Matrix.mulVec, dotProduct, Complex.re_sum, Complex.mul_re]
          calc |∑ j : Fin p,
                ((((arRenormGramComplex θSeq lam Φ₀ ε n n ω)⁻¹ - H_inv) 0 j).re *
                    (V_mart n ω j).re -
                  (((arRenormGramComplex θSeq lam Φ₀ ε n n ω)⁻¹ - H_inv) 0 j).im *
                    (V_mart n ω j).im)|
              ≤ ∑ j : Fin p,
                  |(((arRenormGramComplex θSeq lam Φ₀ ε n n ω)⁻¹ - H_inv) 0 j).re *
                      (V_mart n ω j).re -
                    (((arRenormGramComplex θSeq lam Φ₀ ε n n ω)⁻¹ - H_inv) 0 j).im *
                      (V_mart n ω j).im| :=
                Finset.abs_sum_le_sum_abs _ _
            _ < ∑ _j : Fin p, (ε' / (2 * (p : ℝ) * Real.sqrt c)) := by
                refine Finset.sum_lt_sum_of_nonempty
                  (Finset.univ_nonempty : (Finset.univ : Finset (Fin p)).Nonempty) fun j _ ↦ ?_
                exact hall j (Finset.mem_univ j)
            _ = ε' / (2 * Real.sqrt c) := by
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                field_simp [hp_pos.ne', hsqrt_c_pos.ne']
        have hlt_eps :
            Real.sqrt c *
              |(((arRenormGramComplex θSeq lam Φ₀ ε n n ω)⁻¹ - H_inv).mulVec (V_mart n ω) 0).re| <
            ε' / 2 := by
          have := (mul_lt_mul_iff_of_pos_left hsqrt_c_pos).mpr hsum_le
          have heq : Real.sqrt c * (ε' / (2 * Real.sqrt c)) = ε' / 2 := by
            field_simp [hsqrt_c_pos.ne']
          rwa [heq] at this
        linarith
      · left; exact hSig
    have hj_zero : ∀ j : Fin p,
        Tendsto (fun n ↦ P.real {ω | ε' / (2 * (p : ℝ) * Real.sqrt c) ≤
          |(((arRenormGramComplex θSeq lam Φ₀ ε n n ω)⁻¹ - H_inv) 0 j).re * (V_mart n ω j).re -
            (((arRenormGramComplex θSeq lam Φ₀ ε n n ω)⁻¹ - H_inv) 0 j).im * (V_mart n ω j).im|})
          atTop (𝓝 0) := by
      intro j
      let δ₀ : ℝ := ε' / (4 * (p : ℝ) * Real.sqrt c)
      have hδ₀ : 0 < δ₀ := by dsimp [δ₀]; positivity
      have hre_0j : ∀ {η : ℝ}, 0 < η →
          Tendsto (fun n ↦ P.real {ω | η ≤
            |(((arRenormGramComplex θSeq lam Φ₀ ε n n ω)⁻¹ - H_inv) 0 j).re|}) atTop (𝓝 0) := by
        intro η hη
        refine squeeze_zero (fun _ ↦ measureReal_nonneg)
          (fun n ↦ measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top P _)) (hinv_ball hη)
        simp only [Set.mem_ofPred_eq] at hω ⊢
        have hle1 := Complex.abs_re_le_norm
          (((arRenormGramComplex θSeq lam Φ₀ ε n n ω)⁻¹ - H_inv) 0 j)
        have hle2 : ‖((arRenormGramComplex θSeq lam Φ₀ ε n n ω)⁻¹ - H_inv) 0 j‖ ≤
            ‖(arRenormGramComplex θSeq lam Φ₀ ε n n ω)⁻¹ - H_inv‖ := by
          rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
          simp only [Real.rpow_two]
          refine Real.le_sqrt_of_sq_le ?_
          have h1 : ‖((arRenormGramComplex θSeq lam Φ₀ ε n n ω)⁻¹ - H_inv) 0 j‖ ^ 2 ≤
              ∑ b : Fin p, ‖((arRenormGramComplex θSeq lam Φ₀ ε n n ω)⁻¹ - H_inv) 0 b‖ ^ 2 :=
            Finset.single_le_sum
              (f := fun b : Fin p ↦
                ‖((arRenormGramComplex θSeq lam Φ₀ ε n n ω)⁻¹ - H_inv) 0 b‖ ^ 2)
              (fun _ _ ↦ by positivity) (Finset.mem_univ j)
          exact h1.trans (Finset.single_le_sum
            (f := fun a : Fin p ↦
              ∑ b : Fin p, ‖((arRenormGramComplex θSeq lam Φ₀ ε n n ω)⁻¹ - H_inv) a b‖ ^ 2)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) (Finset.mem_univ 0))
        exact hω.trans (hle1.trans hle2)
      have him_0j : ∀ {η : ℝ}, 0 < η →
          Tendsto (fun n ↦ P.real {ω | η ≤
            |(((arRenormGramComplex θSeq lam Φ₀ ε n n ω)⁻¹ - H_inv) 0 j).im|}) atTop (𝓝 0) := by
        intro η hη
        refine squeeze_zero (fun _ ↦ measureReal_nonneg)
          (fun n ↦ measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top P _)) (hinv_ball hη)
        simp only [Set.mem_ofPred_eq] at hω ⊢
        have hle1 := Complex.abs_im_le_norm
          (((arRenormGramComplex θSeq lam Φ₀ ε n n ω)⁻¹ - H_inv) 0 j)
        have hle2 : ‖((arRenormGramComplex θSeq lam Φ₀ ε n n ω)⁻¹ - H_inv) 0 j‖ ≤
            ‖(arRenormGramComplex θSeq lam Φ₀ ε n n ω)⁻¹ - H_inv‖ := by
          rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
          simp only [Real.rpow_two]
          refine Real.le_sqrt_of_sq_le ?_
          have h1 : ‖((arRenormGramComplex θSeq lam Φ₀ ε n n ω)⁻¹ - H_inv) 0 j‖ ^ 2 ≤
              ∑ b : Fin p, ‖((arRenormGramComplex θSeq lam Φ₀ ε n n ω)⁻¹ - H_inv) 0 b‖ ^ 2 :=
            Finset.single_le_sum
              (f := fun b : Fin p ↦
                ‖((arRenormGramComplex θSeq lam Φ₀ ε n n ω)⁻¹ - H_inv) 0 b‖ ^ 2)
              (fun _ _ ↦ by positivity) (Finset.mem_univ j)
          exact h1.trans (Finset.single_le_sum
            (f := fun a : Fin p ↦
              ∑ b : Fin p, ‖((arRenormGramComplex θSeq lam Φ₀ ε n n ω)⁻¹ - H_inv) a b‖ ^ 2)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) (Finset.mem_univ 0))
        exact hω.trans (hle1.trans hle2)
      have hV_parts_meas : ∀ n,
          Measurable (fun ω ↦ (V_mart n ω j).re ^ 2) ∧
          Measurable (fun ω ↦ (V_mart n ω j).im ^ 2) := by
        intro n
        let w_re : ℕ → Fin p → ℝ := fun m a ↦
          (((arRateDiagSqrt (1 - ρ m)).map Complex.ofReal * (arEigenMatrix (μ m))⁻¹ :
            Matrix (Fin p) (Fin p) ℂ) j a).re
        let w_im : ℕ → Fin p → ℝ := fun m a ↦
          (((arRateDiagSqrt (1 - ρ m)).map Complex.ofReal * (arEigenMatrix (μ m))⁻¹ :
            Matrix (Fin p) (Fin p) ℂ) j a).im
        have hre_eq : (fun ω ↦ (V_mart n ω j).re) = arWeightedMartSum w_re θSeq Φ₀ ε n := by
          ext ω
          have hcol0 :
              ((varMartTerm A Φ₀ ε n ω).map Complex.ofReal).mulVec (Pi.single 0 1) =
              fun a : Fin p ↦ ((varMartTerm A Φ₀ ε n ω a 0 : ℝ) : ℂ) := by
            ext a
            simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.single_apply]
            rw [Finset.sum_eq_single 0]
            · simp
            · intro b _ hb0; simp [hb0]
            · intro h0; exact (h0 (Finset.mem_univ 0)).elim
          have hcol0_r :
              (varMartTerm (fun m ↦ arCompanion (θSeq m)) Φ₀ ε n ω).mulVec (Pi.single 0 1) =
              fun a : Fin p ↦ varMartTerm (fun m ↦ arCompanion (θSeq m)) Φ₀ ε n ω a 0 := by
            ext a
            simp only [Matrix.mulVec, dotProduct, Pi.single_apply]
            rw [Finset.sum_eq_single 0]
            · simp
            · intro b _ hb0; simp [hb0]
            · intro h0; exact (h0 (Finset.mem_univ 0)).elim
          rw [arWeightedMartSum_eq_inv_sqrt_mul_dotProduct, hcol0_r]
          dsimp only [V_mart]
          rw [hcol0, Pi.smul_apply, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero]
          congr 1
          simp only [Matrix.mulVec, dotProduct, Complex.re_sum, Complex.mul_re,
            Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, w_re, A, ρ, μ]
        have him_eq : (fun ω ↦ (V_mart n ω j).im) = arWeightedMartSum w_im θSeq Φ₀ ε n := by
          ext ω
          have hcol0 :
              ((varMartTerm A Φ₀ ε n ω).map Complex.ofReal).mulVec (Pi.single 0 1) =
              fun a : Fin p ↦ ((varMartTerm A Φ₀ ε n ω a 0 : ℝ) : ℂ) := by
            ext a
            simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.single_apply]
            rw [Finset.sum_eq_single 0]
            · simp
            · intro b _ hb0; simp [hb0]
            · intro h0; exact (h0 (Finset.mem_univ 0)).elim
          have hcol0_r :
              (varMartTerm (fun m ↦ arCompanion (θSeq m)) Φ₀ ε n ω).mulVec (Pi.single 0 1) =
              fun a : Fin p ↦ varMartTerm (fun m ↦ arCompanion (θSeq m)) Φ₀ ε n ω a 0 := by
            ext a
            simp only [Matrix.mulVec, dotProduct, Pi.single_apply]
            rw [Finset.sum_eq_single 0]
            · simp
            · intro b _ hb0; simp [hb0]
            · intro h0; exact (h0 (Finset.mem_univ 0)).elim
          rw [arWeightedMartSum_eq_inv_sqrt_mul_dotProduct, hcol0_r]
          dsimp only [V_mart]
          rw [hcol0, Pi.smul_apply, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, add_zero]
          congr 1
          simp only [Matrix.mulVec, dotProduct, Complex.im_sum, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add, w_im, A, ρ, μ]
        have hsum_meas : ∀ wi : ℕ → Fin p → ℝ,
            Measurable (fun ω ↦ arWeightedMartSum wi θSeq Φ₀ ε n ω) := by
          intro wi
          have heq_sum : (fun ω ↦ arWeightedMartSum wi θSeq Φ₀ ε n ω) =
              fun ω ↦ ∑ k ∈ Finset.range n, arWeightedMartDiff wi θSeq Φ₀ ε n k ω := by
            ext ω; exact arWeightedMartSum_def wi θSeq Φ₀ ε n ω
          rw [heq_sum]
          refine Finset.measurable_sum _ fun k hk ↦ ?_
          have hsm := (isMartingaleDiffArray_iff.mp
            (isMartingaleDiffArray_arWeightedMartDiff hNoise wi θSeq) n k
            (Finset.mem_range.mp hk)).1
          exact (hsm.mono ((arFiltration Φ₀ ε n).le (k + 1))).measurable
        have hre_sq : (fun ω ↦ (V_mart n ω j).re ^ 2) =
            fun ω ↦ (arWeightedMartSum w_re θSeq Φ₀ ε n ω) ^ 2 := by
          ext ω; exact congrArg (· ^ 2) (congrFun hre_eq ω)
        have him_sq : (fun ω ↦ (V_mart n ω j).im ^ 2) =
            fun ω ↦ (arWeightedMartSum w_im θSeq Φ₀ ε n ω) ^ 2 := by
          ext ω; exact congrArg (· ^ 2) (congrFun him_eq ω)
        exact ⟨hre_sq ▸ (hsum_meas w_re).pow_const 2,
          him_sq ▸ (hsum_meas w_im).pow_const 2⟩
      have hsq_re : ∀ n ω, (V_mart n ω j).re ^ 2 ≤ ‖V_mart n ω j‖ ^ 2 := by
        intro n ω
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
      have hsq_im : ∀ n ω, (V_mart n ω j).im ^ 2 ≤ ‖V_mart n ω j‖ ^ 2 := by
        intro n ω
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) 2
      have hre_int : ∀ n > N_j j, Integrable (fun ω ↦ (V_mart n ω j).re ^ 2) P :=
        fun n hn ↦ (hVj_int j n hn).mono' (f := fun ω ↦ (V_mart n ω j).re ^ 2)
          ((hV_parts_meas n).1.aestronglyMeasurable)
          (Eventually.of_forall fun ω ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            exact hsq_re n ω)
      have him_int : ∀ n > N_j j, Integrable (fun ω ↦ (V_mart n ω j).im ^ 2) P :=
        fun n hn ↦ (hVj_int j n hn).mono' (f := fun ω ↦ (V_mart n ω j).im ^ 2)
          ((hV_parts_meas n).2.aestronglyMeasurable)
          (Eventually.of_forall fun ω ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            exact hsq_im n ω)
      have hterm1 := tendsto_measureReal_mul_abs_zero_of_l2_bdd
        (V := fun n ω ↦ (V_mart n ω j).re) hre_0j (hBj_pos j)
        hre_int
        (fun n hn ↦ (integral_mono (hre_int n hn) (hVj_int j n hn)
          (fun ω ↦ hsq_re n ω)).trans (hVj_l2 j n hn))
        hδ₀
      have hterm2 := tendsto_measureReal_mul_abs_zero_of_l2_bdd
        (V := fun n ω ↦ (V_mart n ω j).im) him_0j (hBj_pos j)
        him_int
        (fun n hn ↦ (integral_mono (him_int n hn) (hVj_int j n hn)
          (fun ω ↦ hsq_im n ω)).trans (hVj_l2 j n hn))
        hδ₀
      have hsum_t : Tendsto (fun n ↦
          P.real {ω | δ₀ ≤ |(((arRenormGramComplex θSeq lam Φ₀ ε n n ω)⁻¹ - H_inv) 0 j).re *
            (V_mart n ω j).re|} +
          P.real {ω | δ₀ ≤ |(((arRenormGramComplex θSeq lam Φ₀ ε n n ω)⁻¹ - H_inv) 0 j).im *
            (V_mart n ω j).im|}) atTop (𝓝 0) := by
        simpa using hterm1.add hterm2
      refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hsum_t
      refine (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top P _)).trans
        (measureReal_union_le _ _)
      simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
      by_contra hnot
      rw [not_or] at hnot
      have h1 := lt_of_not_ge hnot.1
      have h2 := lt_of_not_ge hnot.2
      have habs :
          |(((arRenormGramComplex θSeq lam Φ₀ ε n n ω)⁻¹ - H_inv) 0 j).re * (V_mart n ω j).re -
            (((arRenormGramComplex θSeq lam Φ₀ ε n n ω)⁻¹ - H_inv) 0 j).im *
              (V_mart n ω j).im| ≤
          |(((arRenormGramComplex θSeq lam Φ₀ ε n n ω)⁻¹ - H_inv) 0 j).re * (V_mart n ω j).re| +
          |(((arRenormGramComplex θSeq lam Φ₀ ε n n ω)⁻¹ - H_inv) 0 j).im * (V_mart n ω j).im| :=
        abs_sub _ _
      have h2δ : 2 * δ₀ = ε' / (2 * (p : ℝ) * Real.sqrt c) := by
        dsimp [δ₀]; field_simp [hp_pos.ne', hsqrt_c_pos.ne']; ring
      linarith
    have hbad_zero : Tendsto (fun n ↦ P.real (S_bad n)) atTop (𝓝 0) := by
      let E_j : Fin p → ℕ → Set Ω := fun j n ↦
        {ω | ε' / (2 * (p : ℝ) * Real.sqrt c) ≤
          |(((arRenormGramComplex θSeq lam Φ₀ ε n n ω)⁻¹ - H_inv) 0 j).re * (V_mart n ω j).re -
            (((arRenormGramComplex θSeq lam Φ₀ ε n n ω)⁻¹ - H_inv) 0 j).im * (V_mart n ω j).im|}
      have hsum_j : Tendsto (fun n ↦ ∑ j : Fin p, P.real (E_j j n)) atTop (𝓝 0) := by
        have hfin : ∀ s : Finset (Fin p),
            Tendsto (fun n ↦ ∑ j ∈ s, P.real (E_j j n)) atTop (𝓝 0) := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | @insert a s ha ih =>
              simp_rw [Finset.sum_insert ha]
              simpa only [add_zero] using (hj_zero a).add ih
        exact hfin Finset.univ
      have hbi_le : ∀ n, P.real (⋃ j : Fin p, E_j j n) ≤ ∑ j : Fin p, P.real (E_j j n) := by
        intro n
        have hfin : ∀ s : Finset (Fin p),
            P.real (⋃ j ∈ s, E_j j n) ≤ ∑ j ∈ s, P.real (E_j j n) := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | @insert a s ha ih =>
              simp_rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
              exact (measureReal_union_le _ _).trans (add_le_add_right ih _)
        simpa using hfin Finset.univ
      have htot :=
        (tendsto_measureReal_not_isUnit_arRenormGramComplex hH1 hH21 hH3 hNoise).add hsum_j
      rw [add_zero] at htot
      refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) htot
      exact (measureReal_union_le _ _).trans (add_le_add_right (hbi_le n) _)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hbad_zero
    filter_upwards [hsub_ev] with n hn
    exact measureReal_mono hn (measure_ne_top P (S_bad n))
  have hstat_meas : ∀ n, Measurable (stat n) := by
    intro n
    dsimp only [stat]
    refine Measurable.const_mul (Finset.measurable_sum _ fun i _ ↦ ?_) _
    exact Measurable.const_mul (((measurable_pi_apply i).comp (measurable_arOlsEst hNoise n)).sub
      measurable_const) _
  exact tendstoInDistribution_of_tendsto_measure_dist_ge
    (X := fun n ω ↦ α * arWeightedMartSum w_unit θSeq Φ₀ ε n ω) hscaled_clt
    (fun n ↦ (hstat_meas n).aemeasurable)
    (fun _ hε' ↦ hrem_zero hε')

/-- **Univariate `p = 1` OLS asymptotic normality** (`\label{Cor_Norm}`): for `p = 1`,
`√(n v_n) (\widehat{θ}_{n, 0} - θ_{n, 0})` converges in distribution to `𝒩(0, 2c)` for both
positive (`λ₁ = 1`) and negative (`λ₁ = -1`) unit roots. -/
theorem tendstoInDistribution_ols_fin_one {Ω Ω' : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {θSeq : ℕ → Fin 1 → ℝ} {θ : Fin 1 → ℝ} {lam : Fin 1 → ℂ} {c : ℝ} {v : ℕ → ℝ}
    {Φ₀ : ℕ → Ω → Fin 1 → ℝ} {ε : ℕ → Ω → ℝ} {σSq : ℝ}
    (hH1 : IsHypH1 θSeq θ lam) (hH21 : IsHypH21 lam) (hH3 : IsHypH3 θSeq c v)
    (hNoise : IsNearlyUnstableNoise 1 P Φ₀ ε σSq)
    {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 ⟨2 * c, by positivity [(isHypH3_iff.mp hH3).1]⟩) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ Real.sqrt ((n : ℝ) * v n) * (arOlsEst θSeq Φ₀ ε n ω 0 - θSeq n 0))
      atTop Z (fun _ ↦ P) P' := by
  have hc_pos := (isHypH3_iff.mp hH3).1
  have hP1 : arEigenMatrix lam = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [arEigenMatrix_apply]
  have hπ1 : ((arEigenMatrix lam)⁻¹ 0 0).re = 1 := by
    rw [hP1, inv_one]; simp
  have hvar : (⟨2 * c / ((arEigenMatrix lam)⁻¹ 0 0).re ^ 2, by positivity⟩ : ℝ≥0) =
      ⟨2 * c, by positivity⟩ := by
    apply NNReal.coe_injective
    change 2 * c / ((arEigenMatrix lam)⁻¹ 0 0).re ^ 2 = 2 * c
    rw [hπ1, one_pow, div_one]
  have hmain := tendstoInDistribution_ols_inner_unitRoot hH1 hH21 hH3 hNoise
    (hvar ▸ hZ)
  have heq :
      (fun (n : ℕ) ω ↦ Real.sqrt ((n : ℝ) * v n) *
        ∑ i : Fin 1, arLagUnitVec lam (realSpectralRadius (arCompanion (θSeq n))) i *
          (arOlsEst θSeq Φ₀ ε n ω i - θSeq n i)) =
      fun (n : ℕ) ω ↦ Real.sqrt ((n : ℝ) * v n) * (arOlsEst θSeq Φ₀ ε n ω 0 - θSeq n 0) := by
    ext n ω
    simp [arLagUnitVec]
  rwa [heq] at hmain

/-- Marginal Wald-type quadratic statistic
`Z_n² = (π₁₁² n v_n / (2c)) [∑_{i=0}^{p-1} (λ₁ ρ_n)^{-i} (\widehat{θ}_{n, i} - θ_{n, i})]²`
(`\label{Cor_NormMarg}`, `\label{StatTest}`). -/
noncomputable def arMarginalWaldStat {p : ℕ} [NeZero p] {Ω : Type*}
    (θSeq : ℕ → Fin p → ℝ) (lam : Fin p → ℂ) (c : ℝ) (v : ℕ → ℝ)
    (Φ₀ : ℕ → Ω → Fin p → ℝ) (ε : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  let π₁₁ := ((arEigenMatrix lam)⁻¹ 0 0).re
  (π₁₁ ^ 2 * (n : ℝ) * v n) / (2 * c) *
    (∑ i : Fin p,
      arLagUnitVec lam (realSpectralRadius (arCompanion (θSeq n))) i *
        (arOlsEst θSeq Φ₀ ε n ω i - θSeq n i)) ^ 2

/-- **Marginal `χ²_1` convergence for unit-root inference** (Corollary 2.6, `\label{Cor_NormMarg}`;
`\label{StatTest}`, eq. `(4.1)`): under `(H₁)`, `(H₂₁)`, `(H₃)`, and
`IsNearlyUnstableNoise`, `arMarginalWaldStat θSeq lam c v Φ₀ ε n` converges in distribution to
`chiSquaredMeasure 1`. -/
theorem tendstoInDistribution_arMarginalWaldStat_chiSquared {p : ℕ} [NeZero p] {Ω Ω' : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {θSeq : ℕ → Fin p → ℝ} {θ : Fin p → ℝ} {lam : Fin p → ℂ} {c : ℝ} {v : ℕ → ℝ}
    {Φ₀ : ℕ → Ω → Fin p → ℝ} {ε : ℕ → Ω → ℝ} {σSq : ℝ}
    (hH1 : IsHypH1 θSeq θ lam) (hH21 : IsHypH21 lam) (hH3 : IsHypH3 θSeq c v)
    (hNoise : IsNearlyUnstableNoise p P Φ₀ ε σSq)
    {W : Ω' → ℝ} (hW : HasLaw W (TauCeti.Probability.chiSquaredMeasure 1) P') :
    TendstoInDistribution (arMarginalWaldStat θSeq lam c v Φ₀ ε) atTop W (fun _ ↦ P) P' := by
  have hH1' := isHypH1_iff.mp hH1
  have hH21' := isHypH21_iff.mp hH21
  have hH3' := isHypH3_iff.mp hH3
  let π₁₁ : ℝ := ((arEigenMatrix lam)⁻¹ 0 0).re
  have hπ_pos : 0 < π₁₁ :=
    re_arEigenMatrix_inv_zero_zero_pos hH1'.2.2.1 (IsHypH1.lam_ne_zero hH1)
      hH1'.2.2.2.1 hH21'.1 hH21'.2
  let v₀ : ℝ≥0 := ⟨2 * c / π₁₁ ^ 2, by positivity [hH3'.1]⟩
  have hclt := tendstoInDistribution_ols_inner_unitRoot hH1 hH21 hH3 hNoise
    (Z := (id : ℝ → ℝ)) (P' := gaussianReal 0 v₀) ⟨aemeasurable_id, Measure.map_id⟩
  let scale : ℝ := π₁₁ / Real.sqrt (2 * c)
  have hscale_pos : 0 < scale := by dsimp [scale]; positivity [hH3'.1]
  have hcont_sq : Continuous (fun x : ℝ ↦ (scale * x) ^ 2) :=
    (continuous_const.mul continuous_id).pow 2
  have hcomp := hclt.continuous_comp hcont_sq
  have hmap_chi :
      (gaussianReal 0 v₀).map (fun x : ℝ ↦ (scale * x) ^ 2) =
        TauCeti.Probability.chiSquaredMeasure 1 := by
    have hcomp_fn : (fun x : ℝ ↦ (scale * x) ^ 2) =
        (fun y : ℝ ↦ y ^ 2) ∘ (fun x : ℝ ↦ x * scale) := by
      ext x; simp [mul_comm]
    rw [hcomp_fn, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_mul_const]
    have hv1 : NNReal.mk (scale ^ 2) (sq_nonneg scale) * v₀ = 1 := by
      apply NNReal.coe_injective
      change scale ^ 2 * (2 * c / π₁₁ ^ 2) = 1
      dsimp only [scale]
      rw [div_pow, Real.sq_sqrt (by linarith [hH3'.1])]
      field_simp [hπ_pos.ne', hH3'.1.ne']
    rw [mul_zero, hv1, TauCeti.Probability.gaussianReal_map_sq]
  have heq_stat :
      (fun (n : ℕ) ω ↦ (scale * (Real.sqrt ((n : ℝ) * v n) *
        ∑ i : Fin p, arLagUnitVec lam (realSpectralRadius (arCompanion (θSeq n))) i *
          (arOlsEst θSeq Φ₀ ε n ω i - θSeq n i))) ^ 2) =
      arMarginalWaldStat θSeq lam c v Φ₀ ε := by
    ext n ω
    dsimp only [arMarginalWaldStat, scale, π₁₁]
    have hsq_c : Real.sqrt (2 * c) ^ 2 = 2 * c := Real.sq_sqrt (by linarith [hH3'.1])
    have hsq_nv : Real.sqrt ((n : ℝ) * v n) ^ 2 = (n : ℝ) * v n := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · exact Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg n) (hH3.le_and_pos hn).2.le)
    rw [mul_pow, mul_pow, div_pow, hsq_c, hsq_nv]
    ring
  dsimp only [Function.comp_def] at hcomp
  rw [heq_stat] at hcomp
  have hpm_eq :
      (⟨(gaussianReal 0 v₀).map (fun x : ℝ ↦ (scale * x) ^ 2), inferInstance⟩ :
        ProbabilityMeasure ℝ) =
      ⟨P'.map W, inferInstance⟩ :=
    Subtype.ext (hmap_chi.trans hW.map_eq.symm)
  exact ⟨hcomp.forall_aemeasurable, hW.aemeasurable, hpm_eq ▸ hcomp.tendsto⟩

end UnivariateUnitRootNormality

/-! ### 2. Two-Unit-Root `(H₂₂)` Rate Matrix and `2 × 2` Precision Block
(`\label{Rem_ProofThm}`) -/

section TwoUnitRootsRemark

/-- Anisotropic diagonal rate matrix under `(H₂₂)` (`\label{Rem_ProofThm}`,
`NearlyUnstable_V2.tex:890`): `V_n = diag(1 - λ_{n,1}, 1 + λ_{n,2}, 1, …, 1)`. -/
def arRateDiagH22 {p : ℕ} (r₁ r₂ : ℝ) : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ :=
  Matrix.diagonal fun i : Fin (p + 2) ↦
    if i = 0 then r₁ else if i = ⟨1, by omega⟩ then r₂ else 1

/-- Top-left `2 × 2` standardized precision submatrix `diag(π₁₁² / 2, π₂₁² / 2)` under `(H₂₂)`
(`\label{Rem_ProofThm}`, `NearlyUnstable_V2.tex:894-897`). -/
noncomputable def arPrecisionStdH22 {p : ℕ} (lam : Fin (p + 2) → ℂ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal fun i : Fin 2 ↦
    if i = 0 then ((arEigenMatrix lam)⁻¹ 0 0).re ^ 2 / 2
    else ((arEigenMatrix lam)⁻¹ ⟨1, by omega⟩ 0).re ^ 2 / 2

/-- **Positive definiteness of the `2 × 2` top-left precision block under `(H₂₂)`**
(`\label{Rem_ProofThm}`): when `(H₁)` and `(H₂₂)` hold, `arPrecisionStdH22 lam` is symmetric
positive definite. -/
theorem posDef_arPrecisionStdH22 {p : ℕ} {θSeq : ℕ → Fin (p + 2) → ℝ}
    {θ : Fin (p + 2) → ℝ} {lam : Fin (p + 2) → ℂ}
    (hH1 : IsHypH1 θSeq θ lam) (hH22 : IsHypH22 lam) :
    (arPrecisionStdH22 lam).PosDef := by
  have hH1' := isHypH1_iff.mp hH1
  have hH22' := isHypH22_iff.mp hH22
  have him0 : (lam 0).im = 0 := by rw [hH22'.2.1]; simp
  have hπ0_ne : ((arEigenMatrix lam)⁻¹ 0 0).re ≠ 0 := by
    intro h0
    apply arEigenMatrix_inv_apply_zero_ne_zero hH1'.2.2.1 hH1.lam_ne_zero 0
    apply Complex.ext
    · exact h0
    · exact im_arEigenMatrix_inv_zero_eq_zero hH1'.2.2.1 hH1.lam_ne_zero hH1'.2.2.2.1 him0 0
  have hπ1_ne : ((arEigenMatrix lam)⁻¹ ⟨1, by omega⟩ 0).re ≠ 0 := by
    intro h0
    apply arEigenMatrix_inv_apply_zero_ne_zero hH1'.2.2.1 hH1.lam_ne_zero ⟨1, by omega⟩
    apply Complex.ext
    · exact h0
    · classical
      let i₁ : Fin (p + 2) := ⟨1, by omega⟩
      have him1 : (lam i₁).im = 0 := by rw [show lam i₁ = -1 from hH22'.2.2.1]; simp
      have hstar1 : star (lam i₁) = lam i₁ := Complex.conj_eq_iff_im.mpr him1
      have hchar := charpoly_map_ofReal_arCompanion_eq_prod hH1'.2.2.1 hH1'.2.2.2.1
      have hex : ∀ k : Fin (p + 2), ∃ l : Fin (p + 2), lam l = star (lam k) := by
        intro k
        have hr : ((arCompanion θ).map Complex.ofReal).charpoly.IsRoot (star (lam k)) := by
          let χ := ((arCompanion θ).map Complex.ofReal).charpoly
          have hmap_conj : Polynomial.map (starRingEnd ℂ) χ = χ := by
            have h1 : (arCompanion θ).map Complex.ofReal =
                (arCompanion θ).map Complex.ofRealHom := rfl
            have hcomp : (starRingEnd ℂ).comp Complex.ofRealHom = Complex.ofRealHom := by
              ext r; simp
            dsimp only [χ]; rw [h1, charpoly_map, Polynomial.map_map, hcomp]
          have hd : (χ.map (starRingEnd ℂ)).natDegree < χ.natDegree + 1 :=
            Nat.lt_succ_of_le Polynomial.natDegree_map_le
          change χ.eval (star (lam k)) = 0
          rw [← hmap_conj, Polynomial.eval_eq_sum_range' hd]
          simp_rw [Polynomial.coeff_map]
          change (∑ m ∈ Finset.range (χ.natDegree + 1),
            (starRingEnd ℂ) (χ.coeff m) * ((starRingEnd ℂ) (lam k)) ^ m) = 0
          simp_rw [← map_pow, ← map_mul, ← map_sum, ← Polynomial.eval_eq_sum_range]
          rw [(hH1'.2.2.2.1 k).eq_zero, map_zero]
        rw [Polynomial.IsRoot.def, hchar, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hr
        obtain ⟨l, -, hl⟩ := hr
        exact ⟨l, (sub_eq_zero.mp (by simpa using hl)).symm⟩
      let f : Fin (p + 2) → Fin (p + 2) := fun k ↦ (hex k).choose
      have hf : ∀ k, lam (f k) = star (lam k) := fun k ↦ (hex k).choose_spec
      have hfinv : Function.Involutive f := fun k ↦ hH1'.2.2.1 (by rw [hf (f k), hf k, star_star])
      let σ := hfinv.toPerm
      have hσ : ∀ k, lam (σ k) = star (lam k) := fun k ↦ by
        rw [Function.Involutive.coe_toPerm]; exact hf k
      have hσ1 : σ i₁ = i₁ := hH1'.2.2.1 (by rw [hσ i₁, hstar1])
      rw [arEigenMatrix_inv_apply_zero hH1'.2.2.1 hH1.lam_ne_zero i₁]
      apply Complex.conj_eq_iff_im.mp
      rw [map_div₀, map_pow, map_neg, map_prod]
      simp_rw [map_sub]
      change (-star (lam i₁)) ^ (p + 2 - 1) /
        ∏ l ∈ Finset.univ.erase i₁, (star (lam l) - star (lam i₁)) = _
      rw [hstar1]
      congr 1
      have hterm : ∀ l ∈ Finset.univ.erase i₁,
          star (lam l) - lam i₁ = lam (σ l) - lam i₁ := fun l _ ↦ by rw [hσ l]
      rw [Finset.prod_congr rfl hterm]
      refine Finset.prod_bij (fun l _ ↦ σ l) (fun l hl ↦ ?_) (fun _ _ _ _ h ↦ σ.injective h)
        (fun b hb ↦ ⟨σ.symm b, ?_, σ.apply_symm_apply b⟩) (fun _ _ ↦ rfl)
      · rw [Finset.mem_erase] at hl ⊢
        exact ⟨fun h ↦ hl.1 (σ.injective (h.trans hσ1.symm)), Finset.mem_univ _⟩
      · rw [Finset.mem_erase] at hb ⊢
        exact ⟨fun h ↦ hb.1 (by simpa [hσ1] using congrArg σ h), Finset.mem_univ _⟩
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun {x} hx ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.diagonal_transpose _
  · simp only [arPrecisionStdH22, dotProduct, Matrix.mulVec, Matrix.diagonal_apply,
      Fin.sum_univ_two, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, star_trivial]
    have hx_ne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra hnot; push Not at hnot; apply hx; ext i; fin_cases i <;> simp [hnot]
    rcases hx_ne with hx0 | hx1
    · have hp0 : 0 < x 0 * (((arEigenMatrix lam)⁻¹ 0 0).re ^ 2 / 2 * x 0) := by
        have : x 0 * (((arEigenMatrix lam)⁻¹ 0 0).re ^ 2 / 2 * x 0) =
            (x 0 * ((arEigenMatrix lam)⁻¹ 0 0).re) ^ 2 / 2 := by ring
        rw [this]; positivity
      have hp1 : 0 ≤ x 1 * (((arEigenMatrix lam)⁻¹ ⟨1, by omega⟩ 0).re ^ 2 / 2 * x 1) := by
        have : x 1 * (((arEigenMatrix lam)⁻¹ ⟨1, by omega⟩ 0).re ^ 2 / 2 * x 1) =
            (x 1 * ((arEigenMatrix lam)⁻¹ ⟨1, by omega⟩ 0).re) ^ 2 / 2 := by ring
        rw [this]; positivity
      linarith
    · have hp0 : 0 ≤ x 0 * (((arEigenMatrix lam)⁻¹ 0 0).re ^ 2 / 2 * x 0) := by
        have : x 0 * (((arEigenMatrix lam)⁻¹ 0 0).re ^ 2 / 2 * x 0) =
            (x 0 * ((arEigenMatrix lam)⁻¹ 0 0).re) ^ 2 / 2 := by ring
        rw [this]; positivity
      have hp1 : 0 < x 1 * (((arEigenMatrix lam)⁻¹ ⟨1, by omega⟩ 0).re ^ 2 / 2 * x 1) := by
        have : x 1 * (((arEigenMatrix lam)⁻¹ ⟨1, by omega⟩ 0).re ^ 2 / 2 * x 1) =
            (x 1 * ((arEigenMatrix lam)⁻¹ ⟨1, by omega⟩ 0).re) ^ 2 / 2 := by ring
        rw [this]; positivity
      linarith

end TwoUnitRootsRemark

end Papers.arxiv_2211_03385

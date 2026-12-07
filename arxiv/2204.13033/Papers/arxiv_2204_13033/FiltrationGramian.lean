module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Franz Achleitner, Anton Arnold, Volker
   Mehrmann, "Hypocoercivity and hypocontractivity concepts for linear dynamical systems",
   arXiv:2204.13033 (v3), https://arxiv.org/abs/2204.13033, DOI:
   https://doi.org/10.13001/ela.2023.7531. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_13033.KalmanDefiniteness
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Matrix.Sqrt

import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Filtration Orthogonal Decomposition and Rescaled Dissipation-Defect Gramians

Kernel filtration decomposition, Taylor-rescaled dissipation-defect Gramians, and positive-definite
limit Gramian theory supporting the short-time propagator decay analysis in `arXiv:2204.13033v3`
(`AAM-2022-HCIndex_rev.tex`), proved under standard Lean axioms.

## Main declarations

- Short-time power-law decay predicate and uniqueness:
  `HasShortTimeDecay`, `hasShortTimeDecay_def`, `hasShortTimeDecay_iff`,
  `hasShortTimeDecay_natCast_iff`, `HasShortTimeDecay.unique`.
- Accretive hypocoercivity Gramian equivalence and non-hypocoercive propagator norm:
  `isHypocoercive_iff_exists_posDef_hypocoercivityGram`,
  `norm_exp_neg_smul_eq_one_of_not_isHypocoercive`.
- Dissipation defect, kernel filtration, and rescaled Gramians:
  `dissipationDefect`, `isHermitian_dissipationDefect`, `posSemidef_dissipationDefect`,
  `norm_sq_exp_neg_smul_eq_one_sub_minEigenvalue`, `filtrationKer`, `mem_filtrationKer_iff`,
  `sqrt_selfAdjointPart_mulVec_eq_zero_iff`, `filtrationLayer`,
  `filtrationLayer_hypocoercivityIndex_ne_bot`, `filtrationScaleCLM`,
  `starProjection_filtrationScaleCLM_apply`, `filtrationMapZero`, `rescaledLimitGram`,
  `re_inner_rescaledLimitGram`, `posDef_rescaledLimitGram`, `rescaledPosGram`,
  `isHermitian_rescaledPosGram`, `exists_l2_opNorm_rescaledPosGram_sub_le`,
  `re_inner_dissipationDefect_eq_rescaledPosGram`, `projMat`, `schurBlockA`, `schurInvA`,
  `schurCoupling`, `schurComp`, `re_inner_schur_decomp`.

## Source correspondence

- `arXiv:2204.13033v3`, `\eqref{short-t-decay}`, `\eqref{th:HC-decay:epsilon}`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2204_13033

open Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace ComplexOrder Topology MatrixOrder

/-! ### 1. Short-Time Power-Law Decay Predicate and Uniqueness -/

/-- Short-time power-law decay `f t = 1 - c * t ^ a + O(t ^ (a + 1))` on `[0, ε)` (`ε > 0`). -/
def HasShortTimeDecay (f : ℝ → ℝ) (a c : ℝ) : Prop :=
  ∃ ε > 0, ∃ K : ℝ, ∀ t ∈ Set.Ico (0 : ℝ) ε,
    |f t - (1 - c * Real.rpow t a)| ≤ K * Real.rpow t (a + 1)

theorem hasShortTimeDecay_def (f : ℝ → ℝ) (a c : ℝ) :
    HasShortTimeDecay f a c = (∃ ε > 0, ∃ K : ℝ, ∀ t ∈ Set.Ico (0 : ℝ) ε,
      |f t - (1 - c * Real.rpow t a)| ≤ K * Real.rpow t (a + 1)) := rfl

@[simp, grind =] theorem hasShortTimeDecay_iff {f : ℝ → ℝ} {a c : ℝ} :
    HasShortTimeDecay f a c ↔ ∃ ε > 0, ∃ K : ℝ, ∀ t ∈ Set.Ico (0 : ℝ) ε,
      |f t - (1 - c * Real.rpow t a)| ≤ K * Real.rpow t (a + 1) := Iff.rfl

private lemma rpow_eq_pow_syntax (x y : ℝ) : Real.rpow x y = x ^ y := rfl

/-- Natural-exponent characterization of `HasShortTimeDecay f (m : ℝ) c`. -/
theorem hasShortTimeDecay_natCast_iff {f : ℝ → ℝ} {m : ℕ} {c : ℝ} :
    HasShortTimeDecay f (m : ℝ) c ↔ ∃ ε > 0, ∃ K : ℝ, ∀ t ∈ Set.Ico (0 : ℝ) ε,
      |f t - (1 - c * t ^ m)| ≤ K * t ^ (m + 1) := by
  rw [hasShortTimeDecay_iff]; refine exists_congr fun ε ↦ and_congr_right fun _ ↦
    exists_congr fun K ↦ forall₂_congr fun t _ ↦ ?_
  simp only [rpow_eq_pow_syntax, Real.rpow_natCast,
    show (m : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) by push_cast; rfl]

private lemma tendsto_rpow_atTop_zero {p : ℝ} (hp : 0 < p) :
    Filter.Tendsto (fun k : ℕ ↦ (((k : ℝ) + 1)⁻¹) ^ p) Filter.atTop (nhds 0) := by
  have hinv : Filter.Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) Filter.atTop (nhds (0 : ℝ)) := by
    simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  simpa [Function.comp_def, Real.zero_rpow hp.ne'] using
    (Real.continuousAt_rpow_const 0 p (.inr hp.le)).tendsto.comp hinv

private lemma le_zero_of_forall_Ioo_le_rpow {C K δ p : ℝ} (hδ : 0 < δ) (hp : 0 < p)
    (hle : ∀ t ∈ Set.Ioo (0 : ℝ) δ, C ≤ K * t ^ p) : C ≤ 0 := by
  have hlim : Filter.Tendsto (fun k : ℕ ↦ K * (((k : ℝ) + 1)⁻¹) ^ p) Filter.atTop (nhds 0) := by
    simpa using (tendsto_rpow_atTop_zero hp).const_mul K
  refine ge_of_tendsto hlim ?_; obtain ⟨N, hN⟩ := exists_nat_gt δ⁻¹
  filter_upwards [Filter.eventually_ge_atTop N] with k hk
  have hkpos : 0 < (k : ℝ) + 1 := by positivity
  have htlt : ((k : ℝ) + 1)⁻¹ < δ :=
    (inv_lt_comm₀ hkpos hδ).mpr (hN.trans_le (by exact_mod_cast Nat.le_succ_of_le hk))
  exact hle _ ⟨inv_pos.mpr hkpos, htlt⟩

private lemma not_lt_of_hasShortTimeDecay {f : ℝ → ℝ} {a₁ c₁ a₂ c₂ : ℝ}
    (hc₁ : 0 < c₁) (h₁ : HasShortTimeDecay f a₁ c₁) (h₂ : HasShortTimeDecay f a₂ c₂) :
    ¬ a₁ < a₂ := by
  intro hlt; obtain ⟨ε₁, hε₁, K₁, hK₁⟩ := h₁; obtain ⟨ε₂, hε₂, K₂, hK₂⟩ := h₂
  have hδ : 0 < min 1 (min ε₁ ε₂) := lt_min zero_lt_one (lt_min hε₁ hε₂)
  have hp : 0 < min 1 (a₂ - a₁) := lt_min zero_lt_one (sub_pos.mpr hlt)
  refine hc₁.not_ge (le_zero_of_forall_Ioo_le_rpow (K := max 0 K₁ + |c₂| + max 0 K₂) hδ hp
    fun t ⟨ht0, htδ⟩ ↦ ?_)
  have ht1 : t ≤ 1 := (htδ.trans_le (min_le_left _ _)).le
  have hb₁ : |f t - (1 - c₁ * t ^ a₁)| ≤ K₁ * t ^ (a₁ + 1) := by
    simpa only [rpow_eq_pow_syntax] using
      hK₁ t ⟨ht0.le, htδ.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hb₂ : |f t - (1 - c₂ * t ^ a₂)| ≤ K₂ * t ^ (a₂ + 1) := by
    simpa only [rpow_eq_pow_syntax] using
      hK₂ t ⟨ht0.le, htδ.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
  have htri : |c₁ * t ^ a₁ - c₂ * t ^ a₂| ≤ K₁ * t ^ (a₁ + 1) + K₂ * t ^ (a₂ + 1) := by
    rw [show c₁ * t ^ a₁ - c₂ * t ^ a₂ =
      (f t - (1 - c₁ * t ^ a₁)) - (f t - (1 - c₂ * t ^ a₂)) by ring]
    exact (abs_sub _ _).trans (add_le_add hb₁ hb₂)
  have hlow : c₁ * t ^ a₁ ≤
      |c₂| * t ^ a₂ + max 0 K₁ * t ^ (a₁ + 1) + max 0 K₂ * t ^ (a₂ + 1) := by
    linarith [le_abs_self (c₁ * t ^ a₁ - c₂ * t ^ a₂),
      mul_le_mul_of_nonneg_right (le_abs_self c₂) (Real.rpow_nonneg ht0.le a₂),
      mul_le_mul_of_nonneg_right (le_max_right 0 K₁) (Real.rpow_nonneg ht0.le (a₁ + 1)),
      mul_le_mul_of_nonneg_right (le_max_right 0 K₂) (Real.rpow_nonneg ht0.le (a₂ + 1))]
  have hta₁ : 0 < t ^ a₁ := Real.rpow_pos_of_pos ht0 a₁
  have hc₁_le : c₁ ≤ |c₂| * (t ^ a₂ / t ^ a₁) + max 0 K₁ * (t ^ (a₁ + 1) / t ^ a₁) +
      max 0 K₂ * (t ^ (a₂ + 1) / t ^ a₁) :=
    ((le_div_iff₀ hta₁).mpr hlow).trans_eq (by ring)
  have hd₁ : t ^ a₂ / t ^ a₁ ≤ t ^ min 1 (a₂ - a₁) := by
    rw [← Real.rpow_sub ht0]
    exact Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (min_le_right 1 (a₂ - a₁))
  have hd₂ : t ^ (a₁ + 1) / t ^ a₁ ≤ t ^ min 1 (a₂ - a₁) := by
    rw [← Real.rpow_sub ht0, add_sub_cancel_left]
    exact Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (min_le_left 1 (a₂ - a₁))
  have hd₃ : t ^ (a₂ + 1) / t ^ a₁ ≤ t ^ min 1 (a₂ - a₁) := by
    rw [← Real.rpow_sub ht0]
    exact Real.rpow_le_rpow_of_exponent_ge ht0 ht1 ((min_le_left 1 (a₂ - a₁)).trans (by linarith))
  linarith [mul_le_mul_of_nonneg_left hd₁ (abs_nonneg c₂),
    mul_le_mul_of_nonneg_left hd₂ (le_max_left 0 K₁),
    mul_le_mul_of_nonneg_left hd₃ (le_max_left 0 K₂)]

/-- Uniqueness of the positive exponent `a` and positive leading coefficient `c` in
`HasShortTimeDecay f a c`. -/
theorem HasShortTimeDecay.unique {f : ℝ → ℝ} {a₁ c₁ a₂ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (h₁ : HasShortTimeDecay f a₁ c₁) (h₂ : HasShortTimeDecay f a₂ c₂) :
    a₁ = a₂ ∧ c₁ = c₂ := by
  obtain rfl : a₁ = a₂ := le_antisymm
    (not_lt.mp (not_lt_of_hasShortTimeDecay hc₂ h₂ h₁))
    (not_lt.mp (not_lt_of_hasShortTimeDecay hc₁ h₁ h₂))
  refine ⟨rfl, ?_⟩
  obtain ⟨ε₁, hε₁, K₁, hK₁⟩ := h₁
  obtain ⟨ε₂, hε₂, K₂, hK₂⟩ := h₂
  refine sub_eq_zero.mp (abs_nonpos_iff.mp
    (le_zero_of_forall_Ioo_le_rpow (K := K₁ + K₂) (lt_min hε₁ hε₂) zero_lt_one
      fun t ⟨ht0, htδ⟩ ↦ ?_))
  have hb₁ : |f t - (1 - c₁ * t ^ a₁)| ≤ K₁ * t ^ (a₁ + 1) := by
    simpa only [rpow_eq_pow_syntax] using hK₁ t ⟨ht0.le, htδ.trans_le (min_le_left _ _)⟩
  have hb₂ : |f t - (1 - c₂ * t ^ a₁)| ≤ K₂ * t ^ (a₁ + 1) := by
    simpa only [rpow_eq_pow_syntax] using hK₂ t ⟨ht0.le, htδ.trans_le (min_le_right _ _)⟩
  have htri : |(c₁ - c₂) * t ^ a₁| ≤ (K₁ + K₂) * t ^ (a₁ + 1) := by
    rw [show (c₁ - c₂) * t ^ a₁ =
      (f t - (1 - c₁ * t ^ a₁)) - (f t - (1 - c₂ * t ^ a₁)) by ring]
    exact (abs_sub _ _).trans ((add_le_add hb₁ hb₂).trans_eq (by ring))
  have hta₁ : 0 < t ^ a₁ := Real.rpow_pos_of_pos ht0 a₁
  rw [abs_mul, abs_of_pos hta₁, Real.rpow_add ht0, mul_comm (t ^ a₁), ← mul_assoc] at htri
  exact le_of_mul_le_mul_right htri hta₁

/-! ### 2. Accretive Hypocoercivity Equivalence and Non-Hypocoercive Propagator Norm -/

section NonHypocoercivePropagator
variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma isAccretive_re_nonneg_of_mem_spectrum {B : Matrix n n ℂ} (hB : B.IsAccretive)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ B) : 0 ≤ μ.re := by
  obtain ⟨v, hv, hBv⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
  obtain ⟨x, _, rfl⟩ := mem_numericalRange_iff.mp (mem_numericalRange_of_mulVec_eq_smul hBv hv)
  exact isAccretive_iff.mp hB x

private lemma selfAdjointPart_mulVec_eq_zero_of_mulVec_eq_smul_of_re_eq_zero {B : Matrix n n ℂ}
    (hB : B.IsAccretive) {μ : ℂ} (hre : μ.re = 0) {v : n → ℂ} (hBv : B *ᵥ v = μ • v) :
    (selfAdjointPart ℝ B : Matrix n n ℂ) *ᵥ v = 0 := by
  have hH : (selfAdjointPart ℝ B : Matrix n n ℂ).PosSemidef :=
    isAccretive_iff_posSemidef_selfAdjointPart.mp hB
  refine hH.dotProduct_mulVec_zero_iff.mp ?_
  have hre_zero : Complex.re ⟪WithLp.toLp 2 v,
      (selfAdjointPart ℝ B : Matrix n n ℂ).toEuclideanLin (WithLp.toLp 2 v)⟫_ℂ = 0 := by
    rw [re_inner_selfAdjointPart]
    have hinner : ⟪WithLp.toLp 2 v, B.toEuclideanLin (WithLp.toLp 2 v)⟫_ℂ =
        μ * ⟪WithLp.toLp 2 v, WithLp.toLp 2 v⟫_ℂ := by
      change ⟪WithLp.toLp 2 v, WithLp.toLp 2 (B *ᵥ v)⟫_ℂ = _
      rw [hBv, WithLp.toLp_smul, inner_smul_right]
    rw [hinner, inner_self_eq_norm_sq_to_K]
    change (μ * ((‖WithLp.toLp 2 v‖ : ℂ) ^ 2)).re = 0
    rw [← Complex.ofReal_pow, mul_comm, Complex.re_ofReal_mul, hre, mul_zero]
  have hdot : ⟪WithLp.toLp 2 v,
      (selfAdjointPart ℝ B : Matrix n n ℂ).toEuclideanLin (WithLp.toLp 2 v)⟫_ℂ =
      star v ⬝ᵥ (selfAdjointPart ℝ B : Matrix n n ℂ) *ᵥ v :=
    dotProduct_comm _ _
  have hself : star (star v ⬝ᵥ (selfAdjointPart ℝ B : Matrix n n ℂ) *ᵥ v) =
      star v ⬝ᵥ (selfAdjointPart ℝ B : Matrix n n ℂ) *ᵥ v := by
    rw [← hdot]
    have h1 := ContinuousLinearMap.adjoint_inner_right
      (toEuclideanCLM (𝕜 := ℂ) (selfAdjointPart ℝ B : Matrix n n ℂ))
      (WithLp.toLp 2 v) (WithLp.toLp 2 v)
    rw [adjoint_toEuclideanCLM, conjTranspose_selfAdjointPart, toEuclideanCLM_apply] at h1
    simpa only [inner_conj_symm, Complex.star_def] using h1.symm
  rw [hdot] at hre_zero
  exact Complex.ext hre_zero (by simpa [Complex.conj_eq_iff_im] using hself)

/-- For accretive `B`, hypocoercivity is equivalent to the existence of a positive-definite
hypocoercivity Gramian horizon `∃ m : ℕ, (hypocoercivityGram B m).PosDef`. -/
theorem isHypocoercive_iff_exists_posDef_hypocoercivityGram {B : Matrix n n ℂ}
    (hB : B.IsAccretive) :
    IsHypocoercive B ↔ ∃ m : ℕ, (hypocoercivityGram B m).PosDef := by
  have hH : (selfAdjointPart ℝ B : Matrix n n ℂ).PosSemidef :=
    isAccretive_iff_posSemidef_selfAdjointPart.mp hB
  have htfae0 := (kalman_gramian_pbh_tfae (C := (skewAdjointPart ℝ B : Matrix n n ℂ))
    (D := (selfAdjointPart ℝ B : Matrix n n ℂ)) hH).out 2 3
  have htfae : (∃ m : ℕ, (hypocoercivityGram B m).PosDef) ↔
      ¬ ∃ (lam : ℂ) (v : n → ℂ), v ≠ 0 ∧
        (skewAdjointPart ℝ B : Matrix n n ℂ)ᴴ *ᵥ v = lam • v ∧
        (selfAdjointPart ℝ B : Matrix n n ℂ) *ᵥ v = 0 := by
    simpa only [← hypocoercivityGram_eq_kalmanGramianSum] using htfae0
  rw [isHypocoercive_iff, htfae]
  refine ⟨fun hHC ⟨lam, v, hv_ne, hBSv, hBHv⟩ ↦ ?_, fun hno μ hμ ↦ ?_⟩
  · have hBS : (skewAdjointPart ℝ B : Matrix n n ℂ) *ᵥ v = (-lam) • v := by
      have h1 := hBSv; rw [conjTranspose_skewAdjointPart, neg_mulVec] at h1
      rw [neg_smul]; exact neg_eq_iff_eq_neg.mp h1
    have hBv : B *ᵥ v = (-lam) • v := by
      conv_lhs => rw [← StarModule.selfAdjointPart_add_skewAdjointPart ℝ B]
      rw [add_mulVec, hBHv, hBS, zero_add]
    have hmem : -lam ∈ spectrum ℂ B := mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨v, hv_ne, hBv⟩
    have hre0 : (-lam).re = 0 := by
      obtain ⟨x, _, hx_eq⟩ :=
        mem_numericalRange_iff.mp (mem_numericalRange_of_mulVec_eq_smul hBS hv_ne)
      have hskew : Complex.re ⟪x, (skewAdjointPart ℝ B : Matrix n n ℂ).toEuclideanLin x⟫_ℂ = 0 := by
        let S := (skewAdjointPart ℝ B : Matrix n n ℂ)
        have h1 := ContinuousLinearMap.adjoint_inner_right (toEuclideanCLM (𝕜 := ℂ) S) x x
        rw [adjoint_toEuclideanCLM, conjTranspose_skewAdjointPart, map_neg, neg_apply,
          inner_neg_right, toEuclideanCLM_apply] at h1
        have h2 : -⟪x, S.toEuclideanLin x⟫_ℂ = star ⟪x, S.toEuclideanLin x⟫_ℂ := by
          simpa only [inner_conj_symm, Complex.star_def] using h1
        have hre := congrArg Complex.re h2
        simp only [Complex.neg_re, Complex.star_def, Complex.conj_re] at hre; linarith
      rw [← hx_eq, hskew]
    exact (hHC (-lam) hmem).ne' hre0
  · refine lt_of_le_of_ne (isAccretive_re_nonneg_of_mem_spectrum hB hμ) fun hre0 ↦ ?_
    obtain ⟨v, hv_ne, hBv⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
    have hBHv := selfAdjointPart_mulVec_eq_zero_of_mulVec_eq_smul_of_re_eq_zero hB hre0.symm hBv
    have hBSv : (skewAdjointPart ℝ B : Matrix n n ℂ)ᴴ *ᵥ v = (-μ) • v := by
      have hBS : (skewAdjointPart ℝ B : Matrix n n ℂ) *ᵥ v = μ • v := by
        have h1 : ((selfAdjointPart ℝ B : Matrix n n ℂ) +
            (skewAdjointPart ℝ B : Matrix n n ℂ)) *ᵥ v = μ • v := by
          rwa [StarModule.selfAdjointPart_add_skewAdjointPart ℝ B]
        rwa [add_mulVec, hBHv, zero_add] at h1
      rw [conjTranspose_skewAdjointPart, neg_mulVec, hBS, neg_smul]
    exact hno ⟨-μ, v, hv_ne, hBSv, hBHv⟩

private lemma exp_smul_mulVec_of_mulVec_eq_smul {B : Matrix n n ℂ} {μ : ℂ} {v : n → ℂ}
    (hBv : B *ᵥ v = μ • v) (s : ℝ) :
    NormedSpace.exp (s • B) *ᵥ v = Complex.exp ((s : ℂ) * μ) • v := by
  let : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal
  let : NormedAlgebra ℚ (Matrix n n ℂ) := TauCeti.normedAlgebraRatOfReal
  have hpow (k : ℕ) : ((s • B) ^ k) *ᵥ v = (((s : ℂ) * μ) ^ k) • v := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← mulVec_mulVec, ih, smul_mulVec, mulVec_smul,
        RCLike.real_smul_eq_coe_smul (K := ℂ), hBv, smul_smul, smul_smul, pow_succ']
      exact congrArg (· • v) (mul_right_comm (s : ℂ) (((s : ℂ) * μ) ^ k) μ)
  ext i
  have hsum_mat : HasSum
      (fun k : ℕ ↦ ∑ j : n, ((k.factorial⁻¹ : ℚ) : ℂ) * (((s • B) ^ k) i j * v j))
      ((NormedSpace.exp (s • B) *ᵥ v) i) := by
    simp only [mulVec, dotProduct]
    exact hasSum_sum fun j _ ↦ by
      simpa [Algebra.smul_def, mul_assoc] using
        (Matrix.exp_series_hasSum_exp_apply (s • B) i j).mul_right (v j)
  have hcongr : (fun k : ℕ ↦ ∑ j : n, ((k.factorial⁻¹ : ℚ) : ℂ) * (((s • B) ^ k) i j * v j)) =
      fun k : ℕ ↦ (((k.factorial⁻¹ : ℚ) • (((s : ℂ) * μ) ^ k)) * v i) := by
    ext k; rw [← Finset.mul_sum]
    have hk := congrFun (hpow k) i
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hk
    rw [hk, Rat.smul_def, mul_assoc]
  rw [hcongr] at hsum_mat
  have hexp_c : HasSum (fun k : ℕ ↦ ((k.factorial⁻¹ : ℚ) • (((s : ℂ) * μ) ^ k)) * v i)
      (Complex.exp ((s : ℂ) * μ) * v i) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact (NormedSpace.expSeries_hasSum_exp_of_mem_ball' (𝕂 := ℚ) ((s : ℂ) * μ)
      ((NormedSpace.expSeries_radius_eq_top ℚ ℂ).symm ▸ edist_lt_top _ _)).mul_right (v i)
  exact hsum_mat.unique hexp_c

/-- If an accretive matrix `B` is not hypocoercive, then
`‖NormedSpace.exp ((-t) • B)‖ = 1` for every `t ≥ 0`. -/
theorem norm_exp_neg_smul_eq_one_of_not_isHypocoercive {B : Matrix n n ℂ}
    (hB : B.IsAccretive) (hnot : ¬ IsHypocoercive B) {t : ℝ} (ht : 0 ≤ t) :
    ‖NormedSpace.exp ((-t) • B)‖ = 1 := by
  have hsd : IsSemiDissipative (-B) := by rwa [isSemiDissipative_iff_neg_isAccretive, neg_neg]
  have hle : ‖NormedSpace.exp ((-t) • B)‖ ≤ 1 := by
    simpa [neg_smul, smul_neg] using hsd.norm_exp_smul_le_one ht
  rw [isHypocoercive_iff] at hnot; push Not at hnot
  obtain ⟨μ, hμ, hμ_le⟩ := hnot
  have hμ_re : μ.re = 0 := le_antisymm hμ_le (isAccretive_re_nonneg_of_mem_spectrum hB hμ)
  obtain ⟨v, hv_ne, hBv⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
  let x : EuclideanSpace ℂ n := WithLp.toLp 2 v
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr fun h0 ↦ hv_ne (congrArg WithLp.ofLp h0)
  have hact : toEuclideanCLM (𝕜 := ℂ) (NormedSpace.exp ((-t) • B)) x =
      Complex.exp (((-t : ℝ) : ℂ) * μ) • x := by
    apply WithLp.ofLp_injective 2
    simpa [x, ofLp_toEuclideanCLM] using exp_smul_mulVec_of_mulVec_eq_smul hBv (-t)
  have hnorm_exp : ‖Complex.exp (((-t : ℝ) : ℂ) * μ)‖ = 1 := by
    rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, hμ_re, mul_zero, Real.exp_zero]
  have hge : 1 ≤ ‖NormedSpace.exp ((-t) • B)‖ := by
    have hbound := (toEuclideanCLM (𝕜 := ℂ) (NormedSpace.exp ((-t) • B))).le_opNorm x
    rw [l2_opNorm_toEuclideanCLM, hact, norm_smul, hnorm_exp, one_mul] at hbound
    exact le_of_mul_le_mul_right (by simpa only [one_mul] using hbound) hx_pos
  exact le_antisymm hle hge

end NonHypocoercivePropagator

/-! ### 3. Dissipation Defect Integral and Filtration Orthogonal Decomposition -/

section DissipationDefect
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The Hermitian dissipation defect `1 - (exp (-t • B))ᴴ * exp (-t • B)`. -/
def dissipationDefect (B : Matrix n n ℂ) (t : ℝ) : Matrix n n ℂ :=
  1 - (NormedSpace.exp ((-t) • B))ᴴ * NormedSpace.exp ((-t) • B)

@[simp, grind =] theorem dissipationDefect_zero (B : Matrix n n ℂ) : dissipationDefect B 0 = 0 := by
  simp [dissipationDefect]

/-- `dissipationDefect B t` is Hermitian. -/
theorem isHermitian_dissipationDefect (B : Matrix n n ℂ) (t : ℝ) :
    (dissipationDefect B t).IsHermitian :=
  isHermitian_one.sub (isHermitian_conjTranspose_mul_self (NormedSpace.exp ((-t) • B)))

/-- For accretive `B` and `t ≥ 0`, `dissipationDefect B t` is positive semidefinite. -/
theorem posSemidef_dissipationDefect {B : Matrix n n ℂ} (hB : B.IsAccretive)
    {t : ℝ} (ht : 0 ≤ t) : (dissipationDefect B t).PosSemidef := by
  have hsd : IsSemiDissipative (-B) := by rwa [isSemiDissipative_iff_neg_isAccretive, neg_neg]
  have hsc : IsSemiContractive (NormedSpace.exp ((-t) • B)) := by
    rw [isSemiContractive_iff_l2_opNorm_le_one]
    simpa [neg_smul, smul_neg] using hsd.norm_exp_smul_le_one ht
  exact isSemiContractive_iff_posSemidef_one_sub_conjTranspose_mul_self.mp hsc

/-- Spectral identity `‖exp (-t • B)‖ ^ 2 = 1 - λ_min(dissipationDefect B t)`. -/
theorem norm_sq_exp_neg_smul_eq_one_sub_minEigenvalue [Nonempty n]
    (B : Matrix n n ℂ) (t : ℝ) :
    ‖NormedSpace.exp ((-t) • B)‖ ^ 2 =
      1 - (isHermitian_dissipationDefect B t).minEigenvalue := by
  let M := NormedSpace.exp ((-t) • B)
  have hpsd : (Mᴴ * M).PosSemidef := posSemidef_conjTranspose_mul_self M
  have h1 : ‖M‖ ^ 2 = hpsd.isHermitian.maxEigenvalue := by
    rw [sq, ← l2_opNorm_conjTranspose_mul_self M, hpsd.l2_opNorm_eq_maxEigenvalue]
  let hH := hpsd.isHermitian
  let hD := isHermitian_dissipationDefect B t
  have hmin : hD.minEigenvalue = 1 - hH.maxEigenvalue := by
    refine le_antisymm ?_ ?_
    · obtain ⟨i, hi⟩ := hH.isGreatest_range_eigenvalues_maxEigenvalue.1
      let u := hH.eigenvectorBasis i
      have hu : ‖u‖ = 1 := hH.eigenvectorBasis.norm_eq_one i
      have hquad := hD.minEigenvalue_mul_norm_sq_le_re_inner u
      have huH : (Mᴴ * M).toEuclideanLin u = (hH.maxEigenvalue : ℂ) • u := by
        rw [← hi]; exact hH.toEuclideanLin_eigenvectorBasis i
      have hinner : ⟪u, (dissipationDefect B t).toEuclideanLin u⟫_ℂ =
          (1 : ℂ) - (hH.maxEigenvalue : ℂ) := by
        rw [show dissipationDefect B t = 1 - Mᴴ * M from rfl, map_sub, toEuclideanLin,
          toLpLin_one, LinearMap.sub_apply, LinearMap.id_apply, ← toEuclideanLin, huH,
          inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hu]; simp
      rw [hu, one_pow, mul_one, hinner] at hquad
      simpa using hquad
    · obtain ⟨i, hi⟩ := hD.isLeast_range_eigenvalues_minEigenvalue.1
      let u := hD.eigenvectorBasis i
      have hu : ‖u‖ = 1 := hD.eigenvectorBasis.norm_eq_one i
      have hquad := hH.re_inner_le_maxEigenvalue_mul_norm_sq u
      have huD : (dissipationDefect B t).toEuclideanLin u = (hD.minEigenvalue : ℂ) • u := by
        rw [← hi]; exact hD.toEuclideanLin_eigenvectorBasis i
      have hinner : ⟪u, (Mᴴ * M).toEuclideanLin u⟫_ℂ = (1 : ℂ) - (hD.minEigenvalue : ℂ) := by
        rw [show Mᴴ * M = 1 - dissipationDefect B t by simp [M, dissipationDefect], map_sub,
          toEuclideanLin, toLpLin_one, LinearMap.sub_apply, LinearMap.id_apply, ← toEuclideanLin,
          huD, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hu]; simp
      rw [hu, one_pow, mul_one, hinner] at hquad
      change (1 - (hD.minEigenvalue : ℂ)).re ≤ _ at hquad
      simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re] at hquad
      linarith
  linarith

private lemma re_inner_dissipationDefect_eq_integral (B : Matrix n n ℂ)
    (hB : B.IsAccretive) (x : EuclideanSpace ℂ n) (t : ℝ) :
    Complex.re ⟪x, (dissipationDefect B t).toEuclideanLin x⟫_ℂ =
      2 * ∫ s in (0 : ℝ)..t,
        ‖toEuclideanCLM (𝕜 := ℂ) (CFC.sqrt (selfAdjointPart ℝ B : Matrix n n ℂ))
          (toEuclideanCLM (𝕜 := ℂ) (NormedSpace.exp ((-s) • B)) x)‖ ^ 2 := by
  let R : Matrix n n ℂ := CFC.sqrt (selfAdjointPart ℝ B : Matrix n n ℂ)
  have hBH_psd : (selfAdjointPart ℝ B : Matrix n n ℂ).PosSemidef :=
    isAccretive_iff_posSemidef_selfAdjointPart.mp hB
  have hR_sq : R * (1 : Matrix n n ℂ) * R = (selfAdjointPart ℝ B : Matrix n n ℂ) := by
    rw [mul_one]; exact CFC.sqrt_mul_sqrt_self _ hBH_psd.nonneg
  let y : ℝ → EuclideanSpace ℂ n := fun s ↦
    toEuclideanCLM (𝕜 := ℂ) (NormedSpace.exp (s • (-B))) x
  have hy_eq (s : ℝ) : y s = toEuclideanCLM (𝕜 := ℂ) (NormedSpace.exp ((-s) • B)) x := by
    change toEuclideanCLM (𝕜 := ℂ) (NormedSpace.exp (s • (-B))) x = _; rw [neg_smul, smul_neg]
  have hderiv (s : ℝ) : HasDerivAt (fun u ↦ ‖y u‖ ^ 2)
      (-2 * ‖toEuclideanCLM (𝕜 := ℂ) R (y s)‖ ^ 2) s := by
    have hd_y : HasDerivAt y (toEuclideanCLM (𝕜 := ℂ) (-B) (y s)) s :=
      hasDerivAt_exp_smul_toEuclideanCLM (-B) x s
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (hd_y.inner ℂ hd_y)
    have hfun : (Complex.reCLM ∘ fun u ↦ ⟪y u, y u⟫_ℂ) = fun u ↦ ‖y u‖ ^ 2 := by
      ext u; simpa using inner_self_eq_norm_sq (𝕜 := ℂ) (y u)
    rw [hfun] at hre; refine hre.congr_deriv ?_
    have hadj : ⟪y s, toEuclideanCLM (𝕜 := ℂ) (-B) (y s)⟫_ℂ +
        ⟪toEuclideanCLM (𝕜 := ℂ) (-B) (y s), y s⟫_ℂ =
        -⟪y s, ((B + Bᴴ)).toEuclideanLin (y s)⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_right (toEuclideanCLM (𝕜 := ℂ) (-B)),
        adjoint_toEuclideanCLM, conjTranspose_neg, map_neg, map_neg, neg_apply, neg_apply,
        inner_neg_right, inner_neg_right, toEuclideanCLM_apply, toEuclideanCLM_apply, map_add,
        LinearMap.add_apply, inner_add_right]; ring
    have hB_add : B + Bᴴ = (2 : ℂ) • (selfAdjointPart ℝ B : Matrix n n ℂ) := by
      have h2 : (selfAdjointPart ℝ B : Matrix n n ℂ) = (2⁻¹ : ℂ) • (B + Bᴴ) := by
        rw [selfAdjointPart_eq_half_smul_add_conjTranspose,
          RCLike.real_smul_eq_coe_smul (K := ℂ)]; norm_num
      rw [h2, smul_smul]; norm_num
    have hR_norm : (⟪y s, (selfAdjointPart ℝ B : Matrix n n ℂ).toEuclideanLin (y s)⟫_ℂ).re =
        ‖toEuclideanCLM (𝕜 := ℂ) R (y s)‖ ^ 2 := by
      have h1 := (inner_toEuclideanCLM_sqrt_toEuclideanLin
        (selfAdjointPart ℝ B : Matrix n n ℂ) (1 : Matrix n n ℂ) (y s)).symm
      rw [hR_sq, toEuclideanLin, toLpLin_one, LinearMap.id_apply, ← toEuclideanLin] at h1
      rw [h1, inner_self_eq_norm_sq_to_K]
      change (((‖toEuclideanCLM (𝕜 := ℂ) R (y s)‖ : ℂ) ^ 2)).re = _
      simp [← Complex.ofReal_pow]
    rw [Complex.reCLM_apply, hadj, hB_add, map_smul, LinearMap.smul_apply, inner_smul_right,
      show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.neg_re, Complex.re_ofReal_mul, hR_norm]
    ring
  have hint : IntervalIntegrable (fun s ↦ -2 * ‖toEuclideanCLM (𝕜 := ℂ) R (y s)‖ ^ 2)
      MeasureTheory.volume 0 t := by
    have hy_cont : Continuous y := continuous_iff_continuousAt.mpr fun s ↦
      (hasDerivAt_exp_smul_toEuclideanCLM (-B) x s).continuousAt
    exact (continuous_const.mul (((toEuclideanCLM (𝕜 := ℂ) R).continuous.comp
      hy_cont).norm.pow 2)).intervalIntegrable 0 t
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s) hint
  have hy0 : ‖y 0‖ ^ 2 = ‖x‖ ^ 2 := by simp [y]
  have hquad : Complex.re ⟪x, (dissipationDefect B t).toEuclideanLin x⟫_ℂ =
      ‖x‖ ^ 2 - ‖y t‖ ^ 2 := by
    let M := NormedSpace.exp ((-t) • B)
    have hMM : ⟪x, (Mᴴ * M).toEuclideanLin x⟫_ℂ = ⟪M.toEuclideanLin x, M.toEuclideanLin x⟫_ℂ := by
      simpa using (M.inner_toEuclideanLin_toEuclideanLin (1 : Matrix n n ℂ) x).symm
    rw [show dissipationDefect B t = 1 - Mᴴ * M from rfl, map_sub, toEuclideanLin, toLpLin_one,
      LinearMap.sub_apply, LinearMap.id_apply, inner_sub_right, ← toEuclideanLin, hMM,
      show ‖y t‖ = ‖M.toEuclideanLin x‖ by rw [hy_eq t, toEuclideanCLM_apply],
      inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
    change (((‖x‖ : ℂ) ^ 2 - (‖M.toEuclideanLin x‖ : ℂ) ^ 2)).re = _
    simp [← Complex.ofReal_pow]
  have hpull : ∫ s in (0 : ℝ)..t, (-2 * ‖toEuclideanCLM (𝕜 := ℂ) R (y s)‖ ^ 2) =
      -2 * ∫ s in (0 : ℝ)..t, ‖toEuclideanCLM (𝕜 := ℂ) R
        (toEuclideanCLM (𝕜 := ℂ) (NormedSpace.exp ((-s) • B)) x)‖ ^ 2 := by
    simp_rw [hy_eq]; exact intervalIntegral.integral_const_mul (-2) _
  rw [hpull, hy0] at hftc; linarith

private lemma norm_exp_sub_partialSum_le (A : Matrix n n ℂ) (k : ℕ) :
    ‖NormedSpace.exp A - ∑ j ∈ Finset.range k, ((j.factorial : ℂ)⁻¹) • A ^ j‖ ≤
      ‖A‖ ^ k * Real.exp ‖A‖ := by
  let f : ℕ → Matrix n n ℂ := fun j ↦ ((j.factorial : ℂ)⁻¹) • A ^ j
  have hrem_sum : HasSum (fun j : ℕ ↦ f (j + k))
      (NormedSpace.exp A - ∑ j ∈ Finset.range k, f j) :=
    (hasSum_nat_add_iff' k).mpr (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) A)
  have hg_sum : HasSum (fun j : ℕ ↦ ‖A‖ ^ k * ((j.factorial⁻¹ : ℝ) * ‖A‖ ^ j))
      (‖A‖ ^ k * Real.exp ‖A‖) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ‖A‖).mul_left (‖A‖ ^ k)
  have hterm_le (j : ℕ) : ‖f (j + k)‖ ≤ ‖A‖ ^ k * ((j.factorial⁻¹ : ℝ) * ‖A‖ ^ j) := by
    dsimp only [f]
    have hpow : ‖A ^ (j + k)‖ ≤ ‖A‖ ^ j * ‖A‖ ^ k := by
      rcases eq_or_ne (j + k) 0 with h0 | hne
      · obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.mp h0
        simpa using l2_opNorm_one_le (n := n) (𝕜 := ℂ)
      · exact (norm_pow_le' A (Nat.pos_of_ne_zero hne)).trans_eq (pow_add ‖A‖ j k)
    have hfac : ((j + k).factorial : ℝ)⁻¹ ≤ (j.factorial : ℝ)⁻¹ := inv_anti₀
      (Nat.cast_pos.mpr (Nat.factorial_pos j))
      (by exact_mod_cast Nat.factorial_le (Nat.le_add_right j k))
    rw [norm_smul, norm_inv, Complex.norm_natCast]
    exact (mul_le_mul hfac hpow (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hbound := tsum_of_norm_bounded hg_sum hterm_le
  rwa [hrem_sum.tsum_eq] at hbound

/-! ### 4. Filtration Subspaces, Rescaled Gramian Limit, and Schur Complement -/

/-- Descending kernel filtration $K_j(B) = \bigcap_{k \le j} \ker(\sqrt{B_H} B^k)$ on
`EuclideanSpace ℂ n`. -/
def filtrationKer (B : Matrix n n ℂ) (j : ℕ) : Submodule ℂ (EuclideanSpace ℂ n) :=
  ⨅ k ∈ Finset.range (j + 1),
    LinearMap.ker ((toEuclideanLin (CFC.sqrt (selfAdjointPart ℝ B : Matrix n n ℂ))).comp
      (toEuclideanLin (B ^ k)))

/-- Membership characterization for `filtrationKer B j`. -/
theorem mem_filtrationKer_iff {B : Matrix n n ℂ} {j : ℕ} {x : EuclideanSpace ℂ n} :
    x ∈ filtrationKer B j ↔ ∀ k ≤ j,
      toEuclideanCLM (𝕜 := ℂ) (CFC.sqrt (selfAdjointPart ℝ B : Matrix n n ℂ))
        (toEuclideanCLM (𝕜 := ℂ) (B ^ k) x) = 0 := by
  simp only [filtrationKer, Submodule.mem_iInf, Finset.mem_range, Nat.lt_succ_iff,
    LinearMap.mem_ker, LinearMap.comp_apply, toEuclideanCLM_apply]

private lemma filtrationKer_antitone (B : Matrix n n ℂ) : Antitone (filtrationKer B) :=
  fun _ _ hij _ hx ↦ mem_filtrationKer_iff.mpr fun k hk ↦
    mem_filtrationKer_iff.mp hx k (hk.trans hij)

/-- For accretive `B`, `CFC.sqrt B_H *ᵥ v = 0 ↔ B_H *ᵥ v = 0`. -/
theorem sqrt_selfAdjointPart_mulVec_eq_zero_iff {B : Matrix n n ℂ} (hB : B.IsAccretive)
    (v : n → ℂ) :
    CFC.sqrt (selfAdjointPart ℝ B : Matrix n n ℂ) *ᵥ v = 0 ↔
      (selfAdjointPart ℝ B : Matrix n n ℂ) *ᵥ v = 0 := by
  let R : Matrix n n ℂ := CFC.sqrt (selfAdjointPart ℝ B : Matrix n n ℂ)
  have hBH_psd : (selfAdjointPart ℝ B : Matrix n n ℂ).PosSemidef :=
    isAccretive_iff_posSemidef_selfAdjointPart.mp hB
  have hR_psd : R.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hR_sq : R * R = (selfAdjointPart ℝ B : Matrix n n ℂ) :=
    CFC.sqrt_mul_sqrt_self _ hBH_psd.nonneg
  refine ⟨fun hv ↦ by rw [← hR_sq, ← mulVec_mulVec, hv, mulVec_zero], fun hv ↦ ?_⟩
  have h0 : star v ⬝ᵥ (R *ᵥ (R *ᵥ v)) = 0 := by rw [mulVec_mulVec, hR_sq, hv, dotProduct_zero]
  have hstar : star v ᵥ* R = star (R *ᵥ v) := by
    conv_lhs => rw [← hR_psd.isHermitian.eq]
    exact (star_mulVec R v).symm
  rw [dotProduct_mulVec, hstar, dotProduct_comm] at h0
  exact congrArg WithLp.ofLp (inner_self_eq_zero.mp (h0 : ⟪WithLp.toLp 2 (R *ᵥ v), _⟫_ℂ = 0))

private lemma filtrationKer_eq_bot_iff_posDef_hypocoercivityGram {B : Matrix n n ℂ}
    (hB : B.IsAccretive) (j : ℕ) :
    filtrationKer B j = ⊥ ↔ (hypocoercivityGram B j).PosDef := by
  rw [Submodule.eq_bot_iff, posDef_hypocoercivityGram_iff_forall_pow hB j]
  simp_rw [mem_filtrationKer_iff]
  refine ⟨fun h v hv ↦ ?_, fun h x hx ↦ ?_⟩
  · exact congrArg WithLp.ofLp (h (WithLp.toLp 2 v) fun k hk ↦ WithLp.ofLp_injective 2
      ((sqrt_selfAdjointPart_mulVec_eq_zero_iff hB ((B ^ k) *ᵥ v)).mpr (hv k hk)))
  · exact WithLp.ofLp_injective 2 (h x.ofLp fun k hk ↦
      (sqrt_selfAdjointPart_mulVec_eq_zero_iff hB _).mp (congrArg WithLp.ofLp (hx k hk)))

/-- Orthogonal filtration layer $W_j(B)$: `(filtrationKer B 0)ᗮ` for `j = 0`, and
`filtrationKer B (j - 1) ⊓ (filtrationKer B j)ᗮ` for `j ≥ 1`. -/
def filtrationLayer (B : Matrix n n ℂ) : ℕ → Submodule ℂ (EuclideanSpace ℂ n)
  | 0 => (filtrationKer B 0)ᗮ
  | j + 1 => filtrationKer B j ⊓ (filtrationKer B (j + 1))ᗮ

@[simp, grind =] theorem filtrationLayer_zero (B : Matrix n n ℂ) :
    filtrationLayer B 0 = (filtrationKer B 0)ᗮ := rfl

@[simp, grind =] theorem filtrationLayer_succ (B : Matrix n n ℂ) (j : ℕ) :
    filtrationLayer B (j + 1) = filtrationKer B j ⊓ (filtrationKer B (j + 1))ᗮ := rfl

/-- Distinct filtration layers `filtrationLayer B i` and `filtrationLayer B j` are orthogonal. -/
theorem filtrationLayer_pairwise_ortho (B : Matrix n n ℂ) {i j : ℕ} (hij : i ≠ j) :
    filtrationLayer B i ⟂ filtrationLayer B j := by
  wlog hlt : i < j generalizing i j
  · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
  cases j with
  | zero => exact absurd hlt (Nat.not_lt_zero i)
  | succ k =>
    rw [Submodule.isOrtho_iff_inner_eq]; intro u hu v hv
    have hvK : v ∈ filtrationKer B i := filtrationKer_antitone B (Nat.le_of_lt_succ hlt) hv.1
    have huO : u ∈ (filtrationKer B i)ᗮ := by cases i with | zero => exact hu | succ _ => exact hu.2
    exact Submodule.inner_left_of_mem_orthogonal hvK huO

private lemma sum_starProjection_filtrationLayer (B : Matrix n n ℂ) (m : ℕ)
    (x : EuclideanSpace ℂ n) :
    (∑ j ∈ Finset.range (m + 1), (filtrationLayer B j).starProjection x) +
      (filtrationKer B m).starProjection x = x := by
  induction m with
  | zero =>
    rw [Finset.sum_range_one, filtrationLayer, add_comm]
    exact (filtrationKer B 0).starProjection_add_starProjection_orthogonal x
  | succ m ih =>
    rw [Finset.sum_range_succ, add_assoc]
    suffices hstep : (filtrationLayer B (m + 1)).starProjection x +
        (filtrationKer B (m + 1)).starProjection x = (filtrationKer B m).starProjection x by
      rw [hstep, ih]
    have hle : filtrationKer B (m + 1) ≤ filtrationKer B m :=
      filtrationKer_antitone B (Nat.le_succ m)
    have hsup : filtrationKer B (m + 1) ⊔ filtrationLayer B (m + 1) = filtrationKer B m := by
      simpa only [filtrationLayer, inf_comm] using
        Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection hle
    have horth : filtrationKer B (m + 1) ⟂ filtrationLayer B (m + 1) :=
      Submodule.isOrtho_iff_inner_eq.mpr fun u hu v hv ↦ hv.2 u hu
    let P₁ := (filtrationKer B (m + 1)).starProjection
    let P₂ := (filtrationLayer B (m + 1)).starProjection
    have hsym : (P₁.toLinearMap + P₂.toLinearMap).IsSymmetricProjection := by
      refine ⟨?_, (filtrationKer B (m + 1)).starProjection_isSymmetric.add
        (filtrationLayer B (m + 1)).starProjection_isSymmetric⟩
      rw [IsIdempotentElem]; apply LinearMap.ext; intro z
      have h12 : P₁ (P₂ z) = 0 :=
        ContinuousLinearMap.ext_iff.mp horth.starProjection_comp_starProjection z
      have h21 : P₂ (P₁ z) = 0 :=
        ContinuousLinearMap.ext_iff.mp horth.symm.starProjection_comp_starProjection z
      have h11 : P₁ (P₁ z) = P₁ z :=
        ContinuousLinearMap.ext_iff.mp (filtrationKer B (m + 1)).isIdempotentElem_starProjection z
      have h22 : P₂ (P₂ z) = P₂ z :=
        ContinuousLinearMap.ext_iff.mp (filtrationLayer B (m + 1)).isIdempotentElem_starProjection z
      rw [mul_apply_eq_comp]; simp [h12, h21, h11, h22]
    have hran : LinearMap.range (P₁.toLinearMap + P₂.toLinearMap) = filtrationKer B m := by
      refine le_antisymm ?_ ?_
      · rintro _ ⟨z, rfl⟩
        exact (filtrationKer B m).add_mem
          (hle (Submodule.starProjection_apply_mem (filtrationKer B (m + 1)) z))
          (Submodule.starProjection_apply_mem (filtrationLayer B (m + 1)) z).1
      · rw [← hsup, sup_le_iff]
        refine ⟨fun z hz ↦ ⟨z, ?_⟩, fun z hz ↦ ⟨z, ?_⟩⟩
        · have hz1 : P₁ z = z := Submodule.starProjection_eq_self_iff.mpr hz
          have hz2 : P₂ z = 0 := by
            change z ∈ P₂.ker; rw [Submodule.ker_starProjection]; exact horth hz
          simp [hz1, hz2]
        · have hz2 : P₂ z = z := Submodule.starProjection_eq_self_iff.mpr hz
          have hz1 : P₁ z = 0 := by
            change z ∈ P₁.ker; rw [Submodule.ker_starProjection]; exact hz.2
          simp [hz1, hz2]
    have heq : P₁.toLinearMap + P₂.toLinearMap = (filtrationKer B m).starProjection.toLinearMap :=
      hsym.ext (filtrationKer B m).isSymmetricProjection_starProjection
        (hran.trans (Submodule.range_starProjection (filtrationKer B m)).symm)
    simpa [P₁, P₂, add_comm] using LinearMap.congr_fun heq x

/-- Orthogonal resolution of the identity across `filtrationLayer B j` (`j ≤ m`). -/
theorem eq_sum_starProjection_filtrationLayer_of_posDef {B : Matrix n n ℂ}
    (hB : B.IsAccretive) {m : ℕ} (hm : (hypocoercivityGram B m).PosDef)
    (x : EuclideanSpace ℂ n) :
    ∑ j : Fin (m + 1), (filtrationLayer B j).starProjection x = x := by
  have hsum := sum_starProjection_filtrationLayer B m x
  rw [(filtrationKer_eq_bot_iff_posDef_hypocoercivityGram hB m).mpr hm,
    Submodule.starProjection_bot, zero_apply, add_zero, ← Fin.sum_univ_eq_sum_range] at hsum
  exact hsum

omit [DecidableEq n] in
private lemma norm_sq_sum_eq_sum_norm_sq {ι : Type*} (s : Finset ι)
    (v : ι → EuclideanSpace ℂ n)
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪v i, v j⟫_ℂ = 0) :
    ‖∑ i ∈ s, v i‖ ^ 2 = ∑ i ∈ s, ‖v i‖ ^ 2 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    have h0 : ⟪v a, ∑ i ∈ s, v i⟫_ℂ = 0 := by
      rw [inner_sum]
      exact Finset.sum_eq_zero fun i hi ↦ horth a (Finset.mem_cons_self a s)
        i (Finset.mem_cons_of_mem hi) (fun h ↦ ha (h ▸ hi))
    have hadd := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (v a) (∑ i ∈ s, v i) h0
    simp only [← sq] at hadd
    rw [hadd, ih (fun i hi j hj hij ↦ horth i (Finset.mem_cons_of_mem hi)
      j (Finset.mem_cons_of_mem hj) hij)]

/-- Pythagorean identity across `filtrationLayer B j` (`j ≤ m`). -/
theorem norm_sq_eq_sum_starProjection_filtrationLayer_of_posDef {B : Matrix n n ℂ}
    (hB : B.IsAccretive) {m : ℕ} (hm : (hypocoercivityGram B m).PosDef)
    (x : EuclideanSpace ℂ n) :
    ‖x‖ ^ 2 = ∑ j : Fin (m + 1), ‖(filtrationLayer B j).starProjection x‖ ^ 2 := by
  conv_lhs => rw [← eq_sum_starProjection_filtrationLayer_of_posDef hB hm x]
  refine norm_sq_sum_eq_sum_norm_sq Finset.univ _ fun i _ j _ hij ↦ ?_
  exact (filtrationLayer_pairwise_ortho B (Fin.val_ne_of_ne hij)).inner_eq
    (Submodule.starProjection_apply_mem _ x) (Submodule.starProjection_apply_mem _ x)

private lemma star_dotProduct_mulVec_eq_inner (M : Matrix n n ℂ) (y : EuclideanSpace ℂ n) :
    star y.ofLp ⬝ᵥ (M *ᵥ y.ofLp) = ⟪y, M.toEuclideanLin y⟫_ℂ := dotProduct_comm _ _

private lemma inner_toEuclideanLin_eq_ofReal_re {M : Matrix n n ℂ} (hM : M.IsHermitian)
    (y : EuclideanSpace ℂ n) :
    ⟪y, M.toEuclideanLin y⟫_ℂ = (Complex.re ⟪y, M.toEuclideanLin y⟫_ℂ : ℂ) := by
  have h1 := ContinuousLinearMap.adjoint_inner_right (toEuclideanCLM (𝕜 := ℂ) M) y y
  rw [adjoint_toEuclideanCLM, hM.eq, toEuclideanCLM_apply] at h1
  exact Complex.ext rfl (Complex.conj_eq_iff_im.mp (by rw [inner_conj_symm]; exact h1.symm))

/-- A Hermitian matrix with strictly positive real Euclidean Rayleigh quotient is `PosDef`. -/
theorem posDef_of_re_inner_pos {M : Matrix n n ℂ} (hM : M.IsHermitian)
    (h : ∀ y : EuclideanSpace ℂ n, y ≠ 0 → 0 < Complex.re ⟪y, M.toEuclideanLin y⟫_ℂ) :
    M.PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos hM fun v hv ↦ ?_
  let y : EuclideanSpace ℂ n := WithLp.toLp 2 v
  rw [star_dotProduct_mulVec_eq_inner M y, inner_toEuclideanLin_eq_ofReal_re hM y]
  exact RCLike.ofReal_pos.mpr (h y fun h0 ↦ hv (congrArg WithLp.ofLp h0))

private lemma l2_opNorm_le_of_isHermitian_abs_re_inner_le {M : Matrix n n ℂ} (hM : M.IsHermitian)
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ y : EuclideanSpace ℂ n, ‖y‖ = 1 → |Complex.re ⟪y, M.toEuclideanLin y⟫_ℂ| ≤ C) :
    ‖M‖ ≤ C := by
  rcases isEmpty_or_nonempty n with hn | hn
  · rw [Subsingleton.elim M 0, norm_zero]; exact hC
  · rw [hM.l2_opNorm_eq_max_abs_minEigenvalue_maxEigenvalue]
    refine max_le ?_ ?_
    · obtain ⟨i, hi⟩ := hM.isLeast_range_eigenvalues_minEigenvalue.1
      let u := hM.eigenvectorBasis i
      have hu : ‖u‖ = 1 := hM.eigenvectorBasis.norm_eq_one i
      have hre : Complex.re ⟪u, M.toEuclideanLin u⟫_ℂ = hM.minEigenvalue := by
        rw [hM.toEuclideanLin_eigenvectorBasis i, hi, inner_smul_right,
          inner_self_eq_norm_sq_to_K, hu]; simp
      exact hre ▸ h u hu
    · obtain ⟨i, hi⟩ := hM.isGreatest_range_eigenvalues_maxEigenvalue.1
      let u := hM.eigenvectorBasis i
      have hu : ‖u‖ = 1 := hM.eigenvectorBasis.norm_eq_one i
      have hre : Complex.re ⟪u, M.toEuclideanLin u⟫_ℂ = hM.maxEigenvalue := by
        rw [hM.toEuclideanLin_eigenvectorBasis i, hi, inner_smul_right,
          inner_self_eq_norm_sq_to_K, hu]; simp
      exact hre ▸ h u hu

private def quadIntegralMatrix
    (F : ℝ → EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) : Matrix n n ℂ :=
  Matrix.of fun i j ↦ (2 : ℂ) * ∫ u in (0 : ℝ)..1,
    ⟪F u (EuclideanSpace.single i 1), F u (EuclideanSpace.single j 1)⟫_ℂ

private lemma isHermitian_quadIntegralMatrix
    (F : ℝ → EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) :
    (quadIntegralMatrix F).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, quadIntegralMatrix, of_apply, star_mul',
    Complex.star_def, show (starRingEnd ℂ) 2 = 2 from map_ofNat _ 2]
  congr 1
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    ← Complex.conjCLE_apply, ← Complex.conjCLE.integral_comp_comm]
  exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ by
    simpa only [Complex.conjCLE_apply] using
      inner_conj_symm (F u (EuclideanSpace.single i 1)) (F u (EuclideanSpace.single j 1))

omit [Fintype n] [DecidableEq n] in
private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℂ)
    (hg : ∀ i ∈ s, IntervalIntegrable (g i) MeasureTheory.volume 0 1) :
    (∫ u in (0 : ℝ)..1, ∑ i ∈ s, g i u) = ∑ i ∈ s, ∫ u in (0 : ℝ)..1, g i u := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    have hs_int : ∀ i ∈ s, IntervalIntegrable (g i) MeasureTheory.volume 0 1 :=
      fun i hi ↦ hg i (Finset.mem_cons_of_mem hi)
    simp_rw [Finset.sum_cons]
    rw [intervalIntegral.integral_add (hg a (Finset.mem_cons_self a s))
      ((IntervalIntegrable.sum s hs_int).congr fun u _ ↦ Finset.sum_apply u s g), ih hs_int]

private lemma re_inner_quadIntegralMatrix
    {F : ℝ → EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n}
    (hF : ContinuousOn F (Set.Icc 0 1)) (y : EuclideanSpace ℂ n) :
    Complex.re ⟪y, (quadIntegralMatrix F).toEuclideanLin y⟫_ℂ =
      2 * ∫ u in (0 : ℝ)..1, ‖F u y‖ ^ 2 := by
  have hy : ∑ i : n, y i • EuclideanSpace.single i (1 : ℂ) = y := by
    ext j; simp [EuclideanSpace.single, Pi.single_apply]
  have hcont_eval (z : EuclideanSpace ℂ n) : ContinuousOn (fun u ↦ F u z) (Set.Icc 0 1) :=
    (ContinuousLinearMap.apply ℂ (EuclideanSpace ℂ n) z).continuous.comp_continuousOn hF
  have hint_ij (i j : n) : IntervalIntegrable
      (fun u ↦ star (y i) * y j *
        ⟪F u (EuclideanSpace.single i 1), F u (EuclideanSpace.single j 1)⟫_ℂ)
      MeasureTheory.volume 0 1 :=
    (((hcont_eval _).inner (hcont_eval _)).intervalIntegrable_of_Icc zero_le_one).const_mul _
  have hexpand : ⟪y, (quadIntegralMatrix F).toEuclideanLin y⟫_ℂ =
      (2 : ℂ) * ∑ i : n, ∑ j : n, ∫ u in (0 : ℝ)..1, star (y i) * y j *
        ⟪F u (EuclideanSpace.single i 1), F u (EuclideanSpace.single j 1)⟫_ℂ := by
    change (quadIntegralMatrix F *ᵥ y.ofLp) ⬝ᵥ star y.ofLp = _
    simp only [dotProduct, mulVec, quadIntegralMatrix, of_apply, Pi.star_apply,
      Finset.sum_mul, Finset.mul_sum, intervalIntegral.integral_const_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hpt (u : ℝ) : (∑ i : n, ∑ j : n, star (y i) * y j *
        ⟪F u (EuclideanSpace.single i 1), F u (EuclideanSpace.single j 1)⟫_ℂ) =
      ((‖F u y‖ ^ 2 : ℝ) : ℂ) := by
    have hnorm_sq : ((‖F u y‖ ^ 2 : ℝ) : ℂ) = ⟪F u y, F u y⟫_ℂ := by
      rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; push_cast; rfl
    rw [Finset.sum_comm, hnorm_sq]; conv_rhs => rw [← hy]
    rw [map_sum, inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, map_smul, inner_smul_left, inner_smul_right, Complex.star_def]; ring
  rw [hexpand, Finset.sum_congr rfl fun i _ ↦
    (intervalIntegral_finset_sum Finset.univ _ fun j _ ↦ hint_ij i j).symm,
    (intervalIntegral_finset_sum Finset.univ _ fun i _ ↦
      (IntervalIntegrable.sum Finset.univ fun j _ ↦ hint_ij i j).congr fun u _ ↦
        Finset.sum_apply u Finset.univ _).symm]
  simp_rw [hpt]
  rw [intervalIntegral.integral_ofReal, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
    ← Complex.ofReal_mul, Complex.ofReal_re]

private lemma l2_opNorm_quadIntegralMatrix_sub_le
    {F₁ F₂ : ℝ → EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n}
    (hF₁ : ContinuousOn F₁ (Set.Icc 0 1)) (hF₂ : ContinuousOn F₂ (Set.Icc 0 1))
    {K δ : ℝ} (hK : 0 ≤ K) (hδ : 0 ≤ δ)
    (hsum : ∀ u ∈ Set.Icc (0 : ℝ) 1, ‖F₁ u‖ + ‖F₂ u‖ ≤ K)
    (hdiff : ∀ u ∈ Set.Icc (0 : ℝ) 1, ‖F₁ u - F₂ u‖ ≤ δ) :
    ‖quadIntegralMatrix F₁ - quadIntegralMatrix F₂‖ ≤ 2 * K * δ := by
  refine l2_opNorm_le_of_isHermitian_abs_re_inner_le
    ((isHermitian_quadIntegralMatrix F₁).sub (isHermitian_quadIntegralMatrix F₂))
    (by positivity) fun y hy ↦ ?_
  have hcont₁ : ContinuousOn (fun u ↦ ‖F₁ u y‖ ^ 2) (Set.Icc 0 1) :=
    (((ContinuousLinearMap.apply ℂ _ y).continuous.comp_continuousOn hF₁).norm).pow 2
  have hcont₂ : ContinuousOn (fun u ↦ ‖F₂ u y‖ ^ 2) (Set.Icc 0 1) :=
    (((ContinuousLinearMap.apply ℂ _ y).continuous.comp_continuousOn hF₂).norm).pow 2
  have hint_sub : IntervalIntegrable (fun u ↦ ‖F₁ u y‖ ^ 2 - ‖F₂ u y‖ ^ 2)
      MeasureTheory.volume 0 1 :=
    (hcont₁.intervalIntegrable_of_Icc zero_le_one).sub
      (hcont₂.intervalIntegrable_of_Icc zero_le_one)
  rw [map_sub, LinearMap.sub_apply, inner_sub_right, Complex.sub_re,
    re_inner_quadIntegralMatrix hF₁ y, re_inner_quadIntegralMatrix hF₂ y, ← mul_sub,
    ← intervalIntegral.integral_sub (hcont₁.intervalIntegrable_of_Icc zero_le_one)
      (hcont₂.intervalIntegrable_of_Icc zero_le_one),
    abs_mul, abs_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2), mul_assoc]
  refine mul_le_mul_of_nonneg_left (abs_le.mpr ⟨?_, ?_⟩) zero_le_two <;>
  · have hpt_abs : ∀ u ∈ Set.Icc (0 : ℝ) 1, |‖F₁ u y‖ ^ 2 - ‖F₂ u y‖ ^ 2| ≤ K * δ := by
      intro u huIcc
      rw [show ‖F₁ u y‖ ^ 2 - ‖F₂ u y‖ ^ 2 =
        (‖F₁ u y‖ - ‖F₂ u y‖) * (‖F₁ u y‖ + ‖F₂ u y‖) by ring, abs_mul,
        abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      have h1 : |‖F₁ u y‖ - ‖F₂ u y‖| ≤ δ :=
        (abs_norm_sub_norm_le _ _).trans (((F₁ u - F₂ u).le_opNorm y).trans
          (by rw [hy, mul_one]; exact hdiff u huIcc))
      have h2 : ‖F₁ u y‖ + ‖F₂ u y‖ ≤ K :=
        (add_le_add ((F₁ u).le_opNorm y) ((F₂ u).le_opNorm y)).trans
          (by rw [hy]; linarith [hsum u huIcc])
      exact (mul_le_mul h1 h2 (add_nonneg (norm_nonneg _) (norm_nonneg _)) hδ).trans_eq
        (mul_comm δ K)
    first
    | simpa using intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const hint_sub
        fun u hu ↦ (abs_le.mp (hpt_abs u hu)).1
    | simpa using intervalIntegral.integral_mono_on zero_le_one hint_sub intervalIntegrable_const
        fun u hu ↦ (abs_le.mp (hpt_abs u hu)).2

/-- Diagonal scaling operator along the orthogonal filtration layers `filtrationLayer B j`. -/
def filtrationScaleCLM (B : Matrix n n ℂ) (m : ℕ) (c : ℕ → ℂ) :
    EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n :=
  ∑ j : Fin (m + 1), c j • (filtrationLayer B j).starProjection

@[simp, grind =] theorem filtrationScaleCLM_apply (B : Matrix n n ℂ) (m : ℕ) (c : ℕ → ℂ)
    (x : EuclideanSpace ℂ n) : filtrationScaleCLM B m c x =
      ∑ j : Fin (m + 1), c j • (filtrationLayer B j).starProjection x := by
  dsimp only [filtrationScaleCLM]; rw [sum_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [smul_apply]

/-- Action of `(filtrationLayer B k).starProjection` on `filtrationScaleCLM B m c x`. -/
theorem starProjection_filtrationScaleCLM_apply (B : Matrix n n ℂ) (m : ℕ)
    (c : ℕ → ℂ) (k : Fin (m + 1)) (x : EuclideanSpace ℂ n) :
    (filtrationLayer B k).starProjection (filtrationScaleCLM B m c x) =
      c k • (filtrationLayer B k).starProjection x := by
  rw [filtrationScaleCLM_apply, map_sum, Finset.sum_eq_single k]
  · rw [map_smul]
    exact congrArg (c k • ·) (ContinuousLinearMap.ext_iff.mp
      (filtrationLayer B k).isIdempotentElem_starProjection x)
  · intro j _ hjk; rw [map_smul]
    have horth := filtrationLayer_pairwise_ortho B (Fin.val_ne_of_ne hjk.symm)
    have h0 := ContinuousLinearMap.ext_iff.mp horth.starProjection_comp_starProjection x
    change (filtrationLayer B k).starProjection ((filtrationLayer B j).starProjection x) = 0 at h0
    rw [h0, smul_zero]
  · intro hk; exact absurd (Finset.mem_univ k) hk

/-- Composition of `filtrationScaleCLM B m` multiplies layer weights pointwise. -/
theorem filtrationScaleCLM_apply_filtrationScaleCLM (B : Matrix n n ℂ) (m : ℕ)
    (c₁ c₂ : ℕ → ℂ) (x : EuclideanSpace ℂ n) :
    filtrationScaleCLM B m c₁ (filtrationScaleCLM B m c₂ x) =
      filtrationScaleCLM B m (fun j ↦ c₁ j * c₂ j) x := by
  nth_rw 1 [filtrationScaleCLM_apply]; rw [filtrationScaleCLM_apply B m (fun j ↦ c₁ j * c₂ j) x]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [starProjection_filtrationScaleCLM_apply, smul_smul]

/-- Squared Euclidean norm of `filtrationScaleCLM B m c x`. -/
theorem norm_sq_filtrationScaleCLM (B : Matrix n n ℂ) (m : ℕ) (c : ℕ → ℂ)
    (x : EuclideanSpace ℂ n) :
    ‖filtrationScaleCLM B m c x‖ ^ 2 =
      ∑ j : Fin (m + 1), ‖c j‖ ^ 2 * ‖(filtrationLayer B j).starProjection x‖ ^ 2 := by
  rw [filtrationScaleCLM_apply, norm_sq_sum_eq_sum_norm_sq Finset.univ _ fun i _ j _ hij ↦ by
    simp only [inner_smul_left, inner_smul_right]
    rw [(filtrationLayer_pairwise_ortho B (Fin.val_ne_of_ne hij)).inner_eq
      (Submodule.starProjection_apply_mem _ x) (Submodule.starProjection_apply_mem _ x)]
    simp]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [norm_smul, mul_pow]

/-- Taylor leading-order map `u ↦ ∑ j ≤ m, ((-u)^j / j!) • √B_H B^j P_j` on `EuclideanSpace ℂ n`. -/
def filtrationMapZero (B : Matrix n n ℂ) (m : ℕ) (u : ℝ) :
    EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n :=
  let R := toEuclideanCLM (𝕜 := ℂ) (CFC.sqrt (selfAdjointPart ℝ B : Matrix n n ℂ))
  ∑ j : Fin (m + 1), (((-u : ℝ) : ℂ) ^ (j : ℕ) * ((j : ℕ).factorial : ℂ)⁻¹) •
    (R.comp ((toEuclideanCLM (𝕜 := ℂ) (B ^ (j : ℕ))).comp (filtrationLayer B j).starProjection))

theorem filtrationMapZero_apply (B : Matrix n n ℂ) (m : ℕ) (u : ℝ) (y : EuclideanSpace ℂ n) :
    filtrationMapZero B m u y =
      ∑ j : Fin (m + 1), (((-u : ℝ) : ℂ) ^ (j : ℕ) * ((j : ℕ).factorial : ℂ)⁻¹) •
        toEuclideanCLM (𝕜 := ℂ) (CFC.sqrt (selfAdjointPart ℝ B : Matrix n n ℂ))
          (toEuclideanCLM (𝕜 := ℂ) (B ^ (j : ℕ)) ((filtrationLayer B j).starProjection y)) := by
  simp only [filtrationMapZero, sum_apply, smul_apply, ContinuousLinearMap.comp_apply]

/-- Rescaled positive-time map `u ↦ ∑ j ≤ m, t^(-j) • √B_H exp(-u t B) P_j` on
`EuclideanSpace ℂ n`. -/
def filtrationMapPos (B : Matrix n n ℂ) (m : ℕ) (t u : ℝ) :
    EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n :=
  let R := toEuclideanCLM (𝕜 := ℂ) (CFC.sqrt (selfAdjointPart ℝ B : Matrix n n ℂ))
  ∑ j : Fin (m + 1), (((t ^ (j : ℕ))⁻¹ : ℝ) : ℂ) •
    (R.comp ((toEuclideanCLM (𝕜 := ℂ) (NormedSpace.exp ((-(u * t)) • B))).comp
      (filtrationLayer B j).starProjection))

omit [Fintype n] [DecidableEq n] in
private lemma continuous_sum_fun {ι M : Type*} [TopologicalSpace M] [AddCommMonoid M]
    [ContinuousAdd M] (s : Finset ι) (g : ι → ℝ → M) (hg : ∀ i ∈ s, Continuous (g i)) :
    Continuous (fun u ↦ ∑ i ∈ s, g i u) := by
  induction s using Finset.cons_induction with
  | empty => simpa using continuous_const
  | cons a s ha ih =>
    simp_rw [Finset.sum_cons]
    exact (hg a (Finset.mem_cons_self a s)).add
      (ih fun i hi ↦ hg i (Finset.mem_cons_of_mem hi))

private lemma continuous_filtrationMapZero (B : Matrix n n ℂ) (m : ℕ) :
    Continuous (filtrationMapZero B m) := by
  unfold filtrationMapZero
  exact continuous_sum_fun Finset.univ _ fun j _ ↦
    ((((Complex.continuous_ofReal.comp continuous_neg).pow (j : ℕ)).mul
      continuous_const).smul continuous_const)

private lemma continuous_filtrationMapPos (B : Matrix n n ℂ) (m : ℕ) (t : ℝ) :
    Continuous (filtrationMapPos B m t) := by
  let E := EuclideanSpace ℂ n
  let R := toEuclideanCLM (𝕜 := ℂ) (CFC.sqrt (selfAdjointPart ℝ B : Matrix n n ℂ))
  unfold filtrationMapPos
  refine continuous_sum_fun Finset.univ _ fun j _ ↦
    (continuous_const : Continuous fun _ : ℝ ↦ (((t ^ (j : ℕ))⁻¹ : ℝ) : ℂ)).smul ?_
  let : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal
  let : NormedAlgebra ℚ (Matrix n n ℂ) := TauCeti.normedAlgebraRatOfReal
  have hg := Metric.continuous_iff.mp (differentiable_exp_smul_const ℝ B).continuous
  have hexp1 : Continuous fun s : ℝ ↦ toEuclideanCLM (𝕜 := ℂ) (NormedSpace.exp (s • B)) :=
    Metric.continuous_iff.mpr fun s ε hε ↦ (hg s ε hε).imp fun δ ⟨hδ, hb⟩ ↦ ⟨hδ, fun s' hs' ↦ by
      rw [dist_eq_norm, ← map_sub, l2_opNorm_toEuclideanCLM, ← dist_eq_norm]
      exact hb s' hs'⟩
  exact (ContinuousLinearMap.compL ℂ E E E R).continuous.comp
    (((ContinuousLinearMap.compL ℂ E E E).flip (filtrationLayer B j).starProjection).continuous.comp
      (hexp1.comp ((continuous_id.mul continuous_const).neg)))

/-- Rescaled limit Gramian `Q₀(B, m)` associated with `filtrationMapZero B m`. -/
def rescaledLimitGram (B : Matrix n n ℂ) (m : ℕ) : Matrix n n ℂ :=
  Matrix.of fun i j ↦ (2 : ℂ) * ∫ u in (0 : ℝ)..1,
    ⟪filtrationMapZero B m u (EuclideanSpace.single i 1),
      filtrationMapZero B m u (EuclideanSpace.single j 1)⟫_ℂ

private lemma rescaledLimitGram_eq_quadIntegralMatrix (B : Matrix n n ℂ) (m : ℕ) :
    rescaledLimitGram B m = quadIntegralMatrix (filtrationMapZero B m) := rfl

/-- Quadratic form identity for `rescaledLimitGram B m`. -/
theorem re_inner_rescaledLimitGram (B : Matrix n n ℂ) (m : ℕ) (y : EuclideanSpace ℂ n) :
    Complex.re ⟪y, (rescaledLimitGram B m).toEuclideanLin y⟫_ℂ =
      2 * ∫ u in (0 : ℝ)..1, ‖filtrationMapZero B m u y‖ ^ 2 := by
  rw [rescaledLimitGram_eq_quadIntegralMatrix]
  exact re_inner_quadIntegralMatrix (continuous_filtrationMapZero B m).continuousOn y

/-- Rescaled positive-time dissipation-defect Gramian `Q_t(B, m)`. -/
def rescaledPosGram (B : Matrix n n ℂ) (m : ℕ) (t : ℝ) : Matrix n n ℂ :=
  Matrix.of fun i j ↦ (2 : ℂ) * ∫ u in (0 : ℝ)..1,
    ⟪filtrationMapPos B m t u (EuclideanSpace.single i 1),
      filtrationMapPos B m t u (EuclideanSpace.single j 1)⟫_ℂ

private lemma rescaledPosGram_eq_quadIntegralMatrix (B : Matrix n n ℂ) (m : ℕ) (t : ℝ) :
    rescaledPosGram B m t = quadIntegralMatrix (filtrationMapPos B m t) := rfl

/-- `rescaledPosGram B m t` is Hermitian. -/
theorem isHermitian_rescaledPosGram (B : Matrix n n ℂ) (m : ℕ) (t : ℝ) :
    (rescaledPosGram B m t).IsHermitian := by
  rw [rescaledPosGram_eq_quadIntegralMatrix]; exact isHermitian_quadIntegralMatrix _

/-- For accretive `B` with `(hypocoercivityGram B m).PosDef`, `rescaledLimitGram B m` is
positive definite. -/
theorem posDef_rescaledLimitGram {B : Matrix n n ℂ} (hB : B.IsAccretive) {m : ℕ}
    (hm : (hypocoercivityGram B m).PosDef) : (rescaledLimitGram B m).PosDef := by
  have hHerm : (rescaledLimitGram B m).IsHermitian := by
    rw [rescaledLimitGram_eq_quadIntegralMatrix]; exact isHermitian_quadIntegralMatrix _
  refine posDef_of_re_inner_pos hHerm fun y hy_ne ↦ ?_
  rw [re_inner_rescaledLimitGram]
  have hcont_norm : Continuous fun u : ℝ ↦ ‖filtrationMapZero B m u y‖ ^ 2 :=
    (((ContinuousLinearMap.apply ℂ _ y).continuous.comp
      (continuous_filtrationMapZero B m)).norm).pow 2
  by_contra hnot_pos
  have hzero_on : ∀ u ∈ Set.Icc (0 : ℝ) 1, filtrationMapZero B m u y = 0 := fun u hu ↦ by
    by_contra hne
    linarith [intervalIntegral.integral_pos zero_lt_one hcont_norm.continuousOn
      (fun s _ ↦ sq_nonneg _) ⟨u, hu, sq_pos_of_pos (norm_pos_iff.mpr hne)⟩]
  let R := toEuclideanCLM (𝕜 := ℂ) (CFC.sqrt (selfAdjointPart ℝ B : Matrix n n ℂ))
  let f : Fin (m + 1) → ℂ := fun r ↦ ((((r : ℕ) : ℝ) / ((m : ℝ) + 1) : ℝ) : ℂ)
  have hf_inj : Function.Injective f := fun r₁ r₂ heq ↦ by
    have hre := congrArg Complex.re heq
    simp only [f, Complex.ofReal_re] at hre
    exact Fin.ext (Nat.cast_injective ((div_left_inj₀ (by positivity)).mp hre))
  have hterm_zero : ∀ j : Fin (m + 1),
      R (toEuclideanCLM (𝕜 := ℂ) (B ^ (j : ℕ)) ((filtrationLayer B j).starProjection y)) = 0 := by
    intro j; apply WithLp.ofLp_injective 2; ext p
    let vp : Fin (m + 1) → ℂ := fun i ↦ ((-1 : ℂ) ^ (i : ℕ) * ((i : ℕ).factorial : ℂ)⁻¹) *
      (R (toEuclideanCLM (𝕜 := ℂ) (B ^ (i : ℕ)) ((filtrationLayer B i).starProjection y))) p
    have hvp : vp = 0 := Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero hf_inj fun r ↦ by
      have hr_mem : ((r : ℕ) : ℝ) / ((m : ℝ) + 1) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one (by positivity)).mpr
          (by exact_mod_cast (Nat.le_of_lt_succ r.2).trans (Nat.le_succ m))⟩
      have heval := congrFun (congrArg WithLp.ofLp
        (hzero_on (((r : ℕ) : ℝ) / ((m : ℝ) + 1)) hr_mem)) p
      simp only [filtrationMapZero, sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
        WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        WithLp.ofLp_zero, Pi.zero_apply] at heval
      rw [← heval]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [vp, f]
      have hpow : (((-(((r : ℕ) : ℝ) / ((m : ℝ) + 1)) : ℝ) : ℂ) ^ (i : ℕ)) =
          (-1 : ℂ) ^ (i : ℕ) * (((((r : ℕ) : ℝ) / ((m : ℝ) + 1) : ℝ) : ℂ) ^ (i : ℕ)) := by
        rw [← mul_pow]; push_cast; ring_nf
      rw [hpow]; ring
    exact (mul_eq_zero.mp (congrFun hvp j)).resolve_left
      (mul_ne_zero (pow_ne_zero _ (by norm_num))
        (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))))
  have hproj_zero : ∀ j : Fin (m + 1), (filtrationLayer B j).starProjection y = 0 := by
    intro ⟨j, hj⟩
    let w := (filtrationLayer B j).starProjection y
    have hw_mem : w ∈ filtrationLayer B j := Submodule.starProjection_apply_mem _ y
    have hw_R : R (toEuclideanCLM (𝕜 := ℂ) (B ^ j) w) = 0 := hterm_zero ⟨j, hj⟩
    cases j with
    | zero =>
      have hwK : w ∈ filtrationKer B 0 := mem_filtrationKer_iff.mpr fun k hk ↦ by
        obtain rfl : k = 0 := Nat.le_zero.mp hk; exact hw_R
      have hbot : w ∈ filtrationKer B 0 ⊓ (filtrationKer B 0)ᗮ := ⟨hwK, hw_mem⟩
      rwa [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at hbot
    | succ k =>
      have hwK : w ∈ filtrationKer B (k + 1) := mem_filtrationKer_iff.mpr fun i hi ↦ by
        rcases Nat.of_le_succ hi with hik | rfl
        · exact mem_filtrationKer_iff.mp hw_mem.1 i hik
        · exact hw_R
      have hbot : w ∈ filtrationKer B (k + 1) ⊓ (filtrationKer B (k + 1))ᗮ := ⟨hwK, hw_mem.2⟩
      rwa [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at hbot
  have hy_eq := (eq_sum_starProjection_filtrationLayer_of_posDef hB hm y).symm
  simp only [hproj_zero, Finset.sum_const_zero] at hy_eq
  exact hy_ne hy_eq

omit [Fintype n] [DecidableEq n] in
private lemma real_smul_mat_eq_ofReal_smul (r : ℝ) (M : Matrix n n ℂ) :
    r • M = (r : ℂ) • M := by ext i j; simp [Complex.real_smul]

/-- Uniform `O(t)` convergence of `rescaledPosGram B m t` to `rescaledLimitGram B m` on `(0, 1]`. -/
theorem exists_l2_opNorm_rescaledPosGram_sub_le (B : Matrix n n ℂ) (m : ℕ) :
    ∃ C_Q ≥ 0, ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      ‖rescaledPosGram B m t - rescaledLimitGram B m‖ ≤ C_Q * t := by
  let R := toEuclideanCLM (𝕜 := ℂ) (CFC.sqrt (selfAdjointPart ℝ B : Matrix n n ℂ))
  let C_F : ℝ := ∑ j : Fin (m + 1), ‖R‖ * ‖B‖ ^ ((j : ℕ) + 1) * Real.exp ‖B‖
  let K_0 : ℝ := ∑ j : Fin (m + 1), ‖R‖ * ‖B ^ (j : ℕ)‖
  have hCF_nonneg : 0 ≤ C_F := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hK0_nonneg : 0 ≤ K_0 := Finset.sum_nonneg fun _ _ ↦ by positivity
  refine ⟨2 * (2 * K_0 + C_F) * C_F, by positivity, fun t ⟨ht0, ht1⟩ ↦ ?_⟩
  have hF0_le : ∀ u ∈ Set.Icc (0 : ℝ) 1, ‖filtrationMapZero B m u‖ ≤ K_0 := fun u ⟨hu0, hu1⟩ ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ hK0_nonneg fun y ↦ ?_
    dsimp only [filtrationMapZero, K_0]; rw [sum_apply, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    have hcoef : ‖(((-u : ℝ) : ℂ) ^ (j : ℕ) * ((j : ℕ).factorial : ℂ)⁻¹)‖ ≤ 1 := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg hu0,
        norm_inv, Complex.norm_natCast]
      have h1 : u ^ (j : ℕ) ≤ 1 := pow_le_one₀ hu0 hu1
      have hfac1 : (1 : ℝ) ≤ ((j : ℕ).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (j : ℕ)
      nlinarith [pow_nonneg hu0 (j : ℕ), inv_le_one_of_one_le₀ hfac1]
    rw [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, norm_smul]
    have hRw : ‖R (toEuclideanCLM (𝕜 := ℂ) (B ^ (j : ℕ))
          ((filtrationLayer B j).starProjection y))‖ ≤ ‖R‖ * ‖B ^ (j : ℕ)‖ * ‖y‖ := by
      refine ((R.le_opNorm _).trans (mul_le_mul_of_nonneg_left
        (((toEuclideanCLM (𝕜 := ℂ) (B ^ (j : ℕ))).le_opNorm _).trans_eq
          (by rw [l2_opNorm_toEuclideanCLM])) (norm_nonneg _))).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left (Submodule.norm_starProjection_apply_le _ y) (by positivity)
    exact (mul_le_mul hcoef hRw (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hdiff : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ‖filtrationMapPos B m t u - filtrationMapZero B m u‖ ≤ C_F * t := fun u ⟨hu0, hu1⟩ ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
    rw [sub_apply]
    have hsub_sum : filtrationMapPos B m t u y - filtrationMapZero B m u y =
        ∑ j : Fin (m + 1), (((t ^ (j : ℕ))⁻¹ : ℝ) : ℂ) •
          R (toEuclideanCLM (𝕜 := ℂ) (NormedSpace.exp ((-(u * t)) • B) -
            ∑ k ∈ Finset.range ((j : ℕ) + 1),
              ((k.factorial : ℂ)⁻¹) • ((-(u * t)) • B) ^ k)
            ((filtrationLayer B j).starProjection y)) := by
      simp only [filtrationMapPos, filtrationMapZero, sum_apply,
        ← Finset.sum_sub_distrib, smul_apply, ContinuousLinearMap.comp_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      let w := (filtrationLayer B j).starProjection y
      have hw_mem : w ∈ filtrationLayer B j := Submodule.starProjection_apply_mem _ y
      have hvanish : ∑ k ∈ Finset.range (j : ℕ),
          R (toEuclideanCLM (𝕜 := ℂ) (((k.factorial : ℂ)⁻¹) • ((-(u * t)) • B) ^ k) w) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          have hkj : k < (j : ℕ) := Finset.mem_range.mp hk
          rcases j with ⟨j_val, hj_lt⟩
          cases j_val with
          | zero => exact absurd hkj (Nat.not_lt_zero k)
          | succ j' =>
            have hRBk : R (toEuclideanCLM (𝕜 := ℂ) (B ^ k) w) = 0 :=
              mem_filtrationKer_iff.mp hw_mem.1 k (Nat.le_of_lt_succ hkj)
            rw [real_smul_mat_eq_ofReal_smul, smul_pow, smul_smul, map_smul, smul_apply,
              map_smul, hRBk, smul_zero]
      change (((t ^ (j : ℕ))⁻¹ : ℝ) : ℂ) •
            R (toEuclideanCLM (𝕜 := ℂ) (NormedSpace.exp ((-(u * t)) • B)) w) -
          (((-u : ℝ) : ℂ) ^ (j : ℕ) * ((j : ℕ).factorial : ℂ)⁻¹) •
            R (toEuclideanCLM (𝕜 := ℂ) (B ^ (j : ℕ)) w) =
        (((t ^ (j : ℕ))⁻¹ : ℝ) : ℂ) •
          R (toEuclideanCLM (𝕜 := ℂ) (NormedSpace.exp ((-(u * t)) • B) -
            ∑ k ∈ Finset.range ((j : ℕ) + 1),
              ((k.factorial : ℂ)⁻¹) • ((-(u * t)) • B) ^ k) w)
      rw [Finset.sum_range_succ, map_sub, sub_apply, map_sub,
        map_add, add_apply, map_add, map_sum, sum_apply, map_sum, hvanish, zero_add, smul_sub]
      congr 1
      have hsmul_j : ((-(u * t)) • B) ^ (j : ℕ) =
          (((t ^ (j : ℕ) : ℝ) : ℂ) * ((-u : ℝ) : ℂ) ^ (j : ℕ)) • B ^ (j : ℕ) := by
        rw [real_smul_mat_eq_ofReal_smul, smul_pow]
        exact congrArg (· • B ^ (j : ℕ)) (by push_cast; ring)
      have hcancel : (((t ^ (j : ℕ))⁻¹ : ℝ) : ℂ) * ((t ^ (j : ℕ) : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, inv_mul_cancel₀ (pow_ne_zero _ ht0.ne'), Complex.ofReal_one]
      rw [hsmul_j, smul_smul, map_smul, smul_apply, map_smul, smul_smul]
      exact congrArg (· • R (toEuclideanCLM (𝕜 := ℂ) (B ^ (j : ℕ)) w))
        (by linear_combination -(((-u : ℝ) : ℂ) ^ (j : ℕ) * ((j : ℕ).factorial : ℂ)⁻¹) * hcancel)
    rw [hsub_sum]; dsimp only [C_F]; rw [Finset.sum_mul, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    let Rem := NormedSpace.exp ((-(u * t)) • B) -
      ∑ k ∈ Finset.range ((j : ℕ) + 1), ((k.factorial : ℂ)⁻¹) • ((-(u * t)) • B) ^ k
    have hut_norm : ‖(-(u * t)) • B‖ ≤ t * ‖B‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (mul_nonneg hu0 ht0.le)]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left ht0.le hu1) (norm_nonneg B)
    have hRem_le : ‖Rem‖ ≤ (t ^ (j : ℕ) * t) * (‖B‖ ^ ((j : ℕ) + 1) * Real.exp ‖B‖) := by
      refine (norm_exp_sub_partialSum_le _ _).trans ?_
      refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hut_norm _)
        (Real.exp_le_exp.mpr (hut_norm.trans (mul_le_of_le_one_left (norm_nonneg B) ht1)))
        (Real.exp_nonneg _) (by positivity)).trans_eq ?_
      rw [mul_pow, pow_succ (t : ℝ) (j : ℕ)]; ring
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (pow_pos ht0 _))]
    have hRw : ‖R (toEuclideanCLM (𝕜 := ℂ) Rem ((filtrationLayer B j).starProjection y))‖ ≤
        ‖R‖ * ‖Rem‖ * ‖y‖ := by
      refine ((R.le_opNorm _).trans (mul_le_mul_of_nonneg_left
        (((toEuclideanCLM (𝕜 := ℂ) Rem).le_opNorm _).trans_eq (by rw [l2_opNorm_toEuclideanCLM]))
        (norm_nonneg _))).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left (Submodule.norm_starProjection_apply_le _ y) (by positivity)
    calc (t ^ (j : ℕ))⁻¹ *
          ‖R (toEuclideanCLM (𝕜 := ℂ) Rem ((filtrationLayer B j).starProjection y))‖
        ≤ (t ^ (j : ℕ))⁻¹ *
          (‖R‖ * ((t ^ (j : ℕ) * t) * (‖B‖ ^ ((j : ℕ) + 1) * Real.exp ‖B‖)) * ‖y‖) :=
          mul_le_mul_of_nonneg_left (hRw.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hRem_le (norm_nonneg R)) (norm_nonneg y))) (by positivity)
      _ = ‖R‖ * ‖B‖ ^ ((j : ℕ) + 1) * Real.exp ‖B‖ * t * ‖y‖ := by
          have htpow : t ^ (j : ℕ) ≠ 0 := pow_ne_zero _ ht0.ne'
          field_simp [htpow]
  have hsum_le : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ‖filtrationMapPos B m t u‖ + ‖filtrationMapZero B m u‖ ≤ 2 * K_0 + C_F := fun u hu ↦ by
    have htri := norm_add_le (filtrationMapZero B m u)
      (filtrationMapPos B m t u - filtrationMapZero B m u)
    rw [add_sub_cancel] at htri
    linarith [htri.trans (add_le_add le_rfl (hdiff u hu)),
      mul_le_of_le_one_right hCF_nonneg ht1, hF0_le u hu]
  simpa only [rescaledPosGram_eq_quadIntegralMatrix, rescaledLimitGram_eq_quadIntegralMatrix,
    mul_assoc] using
    l2_opNorm_quadIntegralMatrix_sub_le
      (continuous_filtrationMapPos B m t).continuousOn
      (continuous_filtrationMapZero B m).continuousOn
      (by positivity : 0 ≤ 2 * K_0 + C_F) (by positivity : 0 ≤ C_F * t) hsum_le hdiff

/-- Exact rescaling identity relating `dissipationDefect B t` and `rescaledPosGram B m t`. -/
theorem re_inner_dissipationDefect_eq_rescaledPosGram {B : Matrix n n ℂ}
    (hB : B.IsAccretive) {m : ℕ} (hm : (hypocoercivityGram B m).PosDef)
    {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℂ n) :
    Complex.re ⟪x, (dissipationDefect B t).toEuclideanLin x⟫_ℂ =
      t * Complex.re ⟪filtrationScaleCLM B m (fun j ↦ ((t ^ j : ℝ) : ℂ)) x,
        (rescaledPosGram B m t).toEuclideanLin
          (filtrationScaleCLM B m (fun j ↦ ((t ^ j : ℝ) : ℂ)) x)⟫_ℂ := by
  let R := toEuclideanCLM (𝕜 := ℂ) (CFC.sqrt (selfAdjointPart ℝ B : Matrix n n ℂ))
  let D_t := filtrationScaleCLM B m (fun j ↦ ((t ^ j : ℝ) : ℂ))
  have hF_eval (u : ℝ) : filtrationMapPos B m t u (D_t x) =
      R (toEuclideanCLM (𝕜 := ℂ) (NormedSpace.exp ((-(u * t)) • B)) x) := by
    dsimp only [filtrationMapPos]; rw [sum_apply]
    simp only [smul_apply, ContinuousLinearMap.comp_apply]
    have hsum : (∑ j : Fin (m + 1), (((t ^ (j : ℕ))⁻¹ : ℝ) : ℂ) •
        R (toEuclideanCLM (𝕜 := ℂ) (NormedSpace.exp ((-(u * t)) • B))
          ((filtrationLayer B j).starProjection (D_t x)))) =
        ∑ j : Fin (m + 1), R (toEuclideanCLM (𝕜 := ℂ) (NormedSpace.exp ((-(u * t)) • B))
          ((filtrationLayer B j).starProjection x)) := Finset.sum_congr rfl fun j _ ↦ by
      rw [starProjection_filtrationScaleCLM_apply B m _ j x, map_smul, map_smul, smul_smul,
        ← Complex.ofReal_mul, inv_mul_cancel₀ (pow_ne_zero _ ht.ne'), Complex.ofReal_one, one_smul]
    rw [hsum, ← map_sum, ← map_sum, eq_sum_starProjection_filtrationLayer_of_posDef hB hm x]
  change Complex.re ⟪x, (dissipationDefect B t).toEuclideanLin x⟫_ℂ =
    t * Complex.re ⟪D_t x, (rescaledPosGram B m t).toEuclideanLin (D_t x)⟫_ℂ
  rw [rescaledPosGram_eq_quadIntegralMatrix,
    re_inner_quadIntegralMatrix (continuous_filtrationMapPos B m t).continuousOn]
  simp_rw [hF_eval]; rw [re_inner_dissipationDefect_eq_integral B hB x t]
  have hchg := intervalIntegral.smul_integral_comp_mul_right
    (fun s ↦ ‖R (toEuclideanCLM (𝕜 := ℂ) (NormedSpace.exp ((-s) • B)) x)‖ ^ 2)
    (a := (0 : ℝ)) (b := 1) t
  rw [zero_mul, one_mul, smul_eq_mul] at hchg; linarith

omit [DecidableEq n] in
/-- `U.starProjection x = 0` if and only if `x ∈ Uᗮ`. -/
theorem starProjection_eq_zero_iff_mem_orthogonal (U : Submodule ℂ (EuclideanSpace ℂ n))
    {x : EuclideanSpace ℂ n} : U.starProjection x = 0 ↔ x ∈ Uᗮ := by
  change x ∈ U.starProjection.ker ↔ x ∈ Uᗮ
  rw [Submodule.ker_starProjection]

/-- For accretive hypocoercive `B`, the top layer `filtrationLayer B (hypocoercivityIndex B)` is
non-trivial. -/
theorem filtrationLayer_hypocoercivityIndex_ne_bot [Nonempty n] {B : Matrix n n ℂ}
    (hB : B.IsAccretive) (hHC : IsHypocoercive B) :
    filtrationLayer B (hypocoercivityIndex B) ≠ ⊥ := by
  have hex : ∃ k : ℕ, (hypocoercivityGram B k).PosDef :=
    (isHypocoercive_iff_exists_posDef_hypocoercivityGram hB).mp hHC
  have hm : (hypocoercivityGram B (hypocoercivityIndex B)).PosDef :=
    hypocoercivityGram_hypocoercivityIndex_posDef hex
  have hbot_orth : (⊥ : Submodule ℂ (EuclideanSpace ℂ n))ᗮ = ⊤ :=
    Submodule.eq_top_iff'.mpr fun _ _ hy ↦ by
      rw [(Submodule.mem_bot ℂ).mp hy, inner_zero_left]
  cases hmeq : hypocoercivityIndex B with
  | zero =>
    have hK0 : filtrationKer B 0 = ⊥ :=
      (filtrationKer_eq_bot_iff_posDef_hypocoercivityGram hB 0).mpr (hmeq ▸ hm)
    rw [filtrationLayer, hK0, hbot_orth]; intro htop
    let i₀ : n := Classical.arbitrary n
    have hmem : EuclideanSpace.single i₀ (1 : ℂ) ∈ (⊥ : Submodule ℂ (EuclideanSpace ℂ n)) :=
      htop ▸ Submodule.mem_top
    have hzero : EuclideanSpace.single i₀ (1 : ℂ) = 0 := (Submodule.mem_bot ℂ).mp hmem
    have h0 := congrFun (congrArg WithLp.ofLp hzero) i₀
    simp [EuclideanSpace.single] at h0
  | succ k =>
    have hKk_ne : filtrationKer B k ≠ ⊥ :=
      mt (filtrationKer_eq_bot_iff_posDef_hypocoercivityGram hB k).mp
        (((hypocoercivityIndex_eq_iff hex).mp hmeq).2 k (Nat.lt_succ_self k))
    have hKsucc : filtrationKer B (k + 1) = ⊥ :=
      (filtrationKer_eq_bot_iff_posDef_hypocoercivityGram hB (k + 1)).mpr (hmeq ▸ hm)
    simpa [filtrationLayer, hKsucc, hbot_orth] using hKk_ne

end DissipationDefect

/-! ### 4. Coordinate-Free Orthogonal Projection Matrices and Schur Decomposition -/

section SchurDecomposition
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Matrix representation of `U.starProjection` on `EuclideanSpace ℂ n`. -/
def projMat (U : Submodule ℂ (EuclideanSpace ℂ n)) : Matrix n n ℂ :=
  (toEuclideanCLM (n := n) (𝕜 := ℂ)).symm U.starProjection

/-- `(projMat U).toEuclideanLin` agrees with `U.starProjection`. -/
@[simp, grind =] theorem projMat_toEuclideanLin (U : Submodule ℂ (EuclideanSpace ℂ n))
    (x : EuclideanSpace ℂ n) : (projMat U).toEuclideanLin x = U.starProjection x := by
  rw [← toEuclideanCLM_apply, projMat, StarAlgEquiv.apply_symm_apply]

/-- `projMat U` is Hermitian. -/
theorem isHermitian_projMat (U : Submodule ℂ (EuclideanSpace ℂ n)) :
    (projMat U).IsHermitian := by
  have heq : toEuclideanCLM (n := n) (𝕜 := ℂ) (projMat U)ᴴ =
      toEuclideanCLM (n := n) (𝕜 := ℂ) (projMat U) := by
    rw [← adjoint_toEuclideanCLM, projMat, StarAlgEquiv.apply_symm_apply]
    exact isSelfAdjoint_iff.mp (isSelfAdjoint_starProjection U)
  have hsymm := congrArg (toEuclideanCLM (n := n) (𝕜 := ℂ)).symm heq
  rwa [StarAlgEquiv.symm_apply_apply, StarAlgEquiv.symm_apply_apply] at hsymm

/-- `projMat U` is idempotent. -/
@[simp, grind =] theorem projMat_mul_self (U : Submodule ℂ (EuclideanSpace ℂ n)) :
    projMat U * projMat U = projMat U := by
  rw [projMat, ← map_mul]; exact congrArg _ U.isIdempotentElem_starProjection

/-- The Euclidean operator norm of `projMat U` is at most `1`. -/
theorem l2_opNorm_projMat_le_one (U : Submodule ℂ (EuclideanSpace ℂ n)) :
    ‖projMat U‖ ≤ 1 := by
  rw [← l2_opNorm_toEuclideanCLM, projMat, StarAlgEquiv.apply_symm_apply]
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    simpa using U.norm_starProjection_apply_le x

private lemma projMat_orthogonal_add (U : Submodule ℂ (EuclideanSpace ℂ n)) :
    projMat Uᗮ + projMat U = 1 := by
  rw [projMat, projMat, ← map_add, ← map_one (toEuclideanCLM (n := n) (𝕜 := ℂ)).symm]
  refine congrArg _ (ContinuousLinearMap.ext fun x ↦ ?_)
  rw [add_apply, one_apply_eq_self, add_comm]
  exact U.starProjection_add_starProjection_orthogonal x

/-- `projMat Uᗮ * projMat U = 0`. -/
@[simp, grind =] theorem projMat_orthogonal_mul (U : Submodule ℂ (EuclideanSpace ℂ n)) :
    projMat Uᗮ * projMat U = 0 := by
  have horth : U ⟂ Uᗮ := Submodule.isOrtho_iff_inner_eq.mpr fun u hu v hv ↦ hv u hu
  rw [projMat, projMat, ← map_mul, ← map_zero (toEuclideanCLM (n := n) (𝕜 := ℂ)).symm]
  exact congrArg _ horth.symm.starProjection_comp_starProjection

private lemma projMat_mul_orthogonal (U : Submodule ℂ (EuclideanSpace ℂ n)) :
    projMat U * projMat Uᗮ = 0 := by
  have horth : U ⟂ Uᗮ := Submodule.isOrtho_iff_inner_eq.mpr fun u hu v hv ↦ hv u hu
  rw [projMat, projMat, ← map_mul, ← map_zero (toEuclideanCLM (n := n) (𝕜 := ℂ)).symm]
  exact congrArg _ horth.starProjection_comp_starProjection

/-- Inner product identity for `projMat U * Q * projMat U`. -/
theorem inner_projMat_mul_left_right (U : Submodule ℂ (EuclideanSpace ℂ n))
    (Q : Matrix n n ℂ) (y : EuclideanSpace ℂ n) :
    ⟪y, (projMat U * Q * projMat U).toEuclideanLin y⟫_ℂ =
      ⟪U.starProjection y, Q.toEuclideanLin (U.starProjection y)⟫_ℂ := by
  have h := (projMat U).inner_toEuclideanLin_toEuclideanLin Q y
  rw [(isHermitian_projMat U).eq, projMat_toEuclideanLin] at h
  exact h.symm

/-- Real Euclidean quadratic form of `projMat U`. -/
theorem inner_projMat_self (U : Submodule ℂ (EuclideanSpace ℂ n))
    (y : EuclideanSpace ℂ n) :
    Complex.re ⟪y, (projMat U).toEuclideanLin y⟫_ℂ = ‖U.starProjection y‖ ^ 2 := by
  have h := inner_projMat_mul_left_right U (1 : Matrix n n ℂ) y
  rw [Matrix.mul_one, projMat_mul_self, toEuclideanLin, toLpLin_one, LinearMap.id_apply] at h
  rw [h, inner_self_eq_norm_sq_to_K]
  change (((‖U.starProjection y‖ : ℂ) ^ 2)).re = _
  simp [← Complex.ofReal_pow]

/-- Extended positive-definite `Uᗮ`-block `projMat Uᗮ * Q * projMat Uᗮ + projMat U`. -/
def schurBlockA (U : Submodule ℂ (EuclideanSpace ℂ n)) (Q : Matrix n n ℂ) : Matrix n n ℂ :=
  projMat Uᗮ * Q * projMat Uᗮ + projMat U

theorem schurBlockA_def (U : Submodule ℂ (EuclideanSpace ℂ n)) (Q : Matrix n n ℂ) :
    schurBlockA U Q = projMat Uᗮ * Q * projMat Uᗮ + projMat U := rfl

/-- Compressed `Uᗮ`-inverse `projMat Uᗮ * (schurBlockA U Q)⁻¹ * projMat Uᗮ`. -/
def schurInvA (U : Submodule ℂ (EuclideanSpace ℂ n)) (Q : Matrix n n ℂ) : Matrix n n ℂ :=
  projMat Uᗮ * (schurBlockA U Q)⁻¹ * projMat Uᗮ

theorem schurInvA_def (U : Submodule ℂ (EuclideanSpace ℂ n)) (Q : Matrix n n ℂ) :
    schurInvA U Q = projMat Uᗮ * (schurBlockA U Q)⁻¹ * projMat Uᗮ := rfl

/-- Schur coupling matrix `schurInvA U Q * Q * projMat U` mapping `U` into `Uᗮ`. -/
def schurCoupling (U : Submodule ℂ (EuclideanSpace ℂ n)) (Q : Matrix n n ℂ) : Matrix n n ℂ :=
  schurInvA U Q * Q * projMat U

theorem schurCoupling_def (U : Submodule ℂ (EuclideanSpace ℂ n)) (Q : Matrix n n ℂ) :
    schurCoupling U Q = schurInvA U Q * Q * projMat U := rfl

/-- Coordinate-free Schur complement of `Q` onto `U` along `Uᗮ`. -/
def schurComp (U : Submodule ℂ (EuclideanSpace ℂ n)) (Q : Matrix n n ℂ) : Matrix n n ℂ :=
  projMat U * Q * projMat U - projMat U * Q * schurInvA U Q * Q * projMat U

theorem schurComp_def (U : Submodule ℂ (EuclideanSpace ℂ n)) (Q : Matrix n n ℂ) :
    schurComp U Q = projMat U * Q * projMat U - projMat U * Q * schurInvA U Q * Q * projMat U := rfl

/-- If `Q` is Hermitian, then `schurBlockA U Q` is Hermitian. -/
theorem isHermitian_schurBlockA (U : Submodule ℂ (EuclideanSpace ℂ n))
    {Q : Matrix n n ℂ} (hQ : Q.IsHermitian) : (schurBlockA U Q).IsHermitian := by
  refine IsHermitian.add ?_ (isHermitian_projMat U)
  rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, (isHermitian_projMat Uᗮ).eq,
    hQ.eq, Matrix.mul_assoc]

/-- If `Q` is Hermitian and `schurBlockA U Q` is positive definite, then `schurComp U Q` is
Hermitian. -/
theorem isHermitian_schurComp (U : Submodule ℂ (EuclideanSpace ℂ n))
    {Q : Matrix n n ℂ} (hQ : Q.IsHermitian) (hA : (schurBlockA U Q).PosDef) :
    (schurComp U Q).IsHermitian := by
  have hR : (schurInvA U Q).IsHermitian := by
    rw [IsHermitian, schurInvA, conjTranspose_mul, conjTranspose_mul,
      (isHermitian_projMat Uᗮ).eq, hA.inv.isHermitian.eq, Matrix.mul_assoc]
  refine IsHermitian.sub ?_ ?_
  · rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, (isHermitian_projMat U).eq,
      hQ.eq, Matrix.mul_assoc]
  · rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_mul, conjTranspose_mul,
      (isHermitian_projMat U).eq, hQ.eq, hR.eq]
    simp only [Matrix.mul_assoc]

private lemma schur_decomp_eq (U : Submodule ℂ (EuclideanSpace ℂ n)) {Q : Matrix n n ℂ}
    (hQ : Q.IsHermitian) (hA : (schurBlockA U Q).PosDef) :
    (projMat Uᗮ + schurCoupling U Q)ᴴ * Q * (projMat Uᗮ + schurCoupling U Q) +
      schurComp U Q = Q := by
  have hdet : IsUnit (schurBlockA U Q).det := (Matrix.isUnit_iff_isUnit_det _).mp hA.isUnit
  have hAM : schurBlockA U Q * projMat Uᗮ = projMat Uᗮ * Q * projMat Uᗮ := by
    rw [schurBlockA, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc,
      projMat_mul_self, projMat_mul_orthogonal, add_zero, ← Matrix.mul_assoc]
  have hMA : projMat Uᗮ * schurBlockA U Q = projMat Uᗮ * Q * projMat Uᗮ := by
    rw [schurBlockA, Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      projMat_mul_self, projMat_orthogonal_mul, add_zero]
  have hcomm : (schurBlockA U Q)⁻¹ * projMat Uᗮ = projMat Uᗮ * (schurBlockA U Q)⁻¹ := by
    calc (schurBlockA U Q)⁻¹ * projMat Uᗮ
        = (schurBlockA U Q)⁻¹ * projMat Uᗮ * (schurBlockA U Q * (schurBlockA U Q)⁻¹) := by
          rw [mul_nonsing_inv _ hdet, Matrix.mul_one]
      _ = (schurBlockA U Q)⁻¹ * (projMat Uᗮ * schurBlockA U Q) * (schurBlockA U Q)⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = ((schurBlockA U Q)⁻¹ * schurBlockA U Q) * projMat Uᗮ * (schurBlockA U Q)⁻¹ := by
          rw [hMA, ← hAM]; simp only [Matrix.mul_assoc]
      _ = projMat Uᗮ * (schurBlockA U Q)⁻¹ := by rw [nonsing_inv_mul _ hdet, Matrix.one_mul]
  have hMR : projMat Uᗮ * schurInvA U Q = schurInvA U Q := by
    rw [schurInvA, ← Matrix.mul_assoc, ← Matrix.mul_assoc, projMat_mul_self]
  have hRM : schurInvA U Q * projMat Uᗮ = schurInvA U Q := by
    rw [schurInvA, Matrix.mul_assoc, projMat_mul_self]
  have hQR : (projMat Uᗮ * Q * projMat Uᗮ) * schurInvA U Q = projMat Uᗮ := by
    calc (projMat Uᗮ * Q * projMat Uᗮ) * schurInvA U Q
        = schurBlockA U Q * projMat Uᗮ * (projMat Uᗮ * (schurBlockA U Q)⁻¹ * projMat Uᗮ) := by
          rw [← hAM, schurInvA]
      _ = schurBlockA U Q * ((projMat Uᗮ * projMat Uᗮ) * (schurBlockA U Q)⁻¹) * projMat Uᗮ := by
          simp only [Matrix.mul_assoc]
      _ = schurBlockA U Q * (projMat Uᗮ * (schurBlockA U Q)⁻¹) * projMat Uᗮ := by
          rw [projMat_mul_self]
      _ = (schurBlockA U Q * (schurBlockA U Q)⁻¹) * (projMat Uᗮ * projMat Uᗮ) := by
          rw [← hcomm]; simp only [Matrix.mul_assoc]
      _ = projMat Uᗮ := by rw [projMat_mul_self, mul_nonsing_inv _ hdet, Matrix.one_mul]
  have hRQ : schurInvA U Q * (projMat Uᗮ * Q * projMat Uᗮ) = projMat Uᗮ := by
    calc schurInvA U Q * (projMat Uᗮ * Q * projMat Uᗮ)
        = (projMat Uᗮ * (schurBlockA U Q)⁻¹ * projMat Uᗮ) * (projMat Uᗮ * schurBlockA U Q) := by
          rw [← hMA, schurInvA]
      _ = projMat Uᗮ * (schurBlockA U Q)⁻¹ * (projMat Uᗮ * projMat Uᗮ) * schurBlockA U Q := by
          simp only [Matrix.mul_assoc]
      _ = projMat Uᗮ * ((schurBlockA U Q)⁻¹ * projMat Uᗮ) * schurBlockA U Q := by
          rw [projMat_mul_self]; simp only [Matrix.mul_assoc]
      _ = (projMat Uᗮ * projMat Uᗮ) * ((schurBlockA U Q)⁻¹ * schurBlockA U Q) := by
          rw [hcomm]; simp only [Matrix.mul_assoc]
      _ = projMat Uᗮ := by rw [projMat_mul_self, nonsing_inv_mul _ hdet, Matrix.mul_one]
  have hML : projMat Uᗮ * (projMat Uᗮ + schurCoupling U Q) = projMat Uᗮ + schurCoupling U Q := by
    rw [Matrix.mul_add, projMat_mul_self, schurCoupling, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      hMR]
  have hR_herm : (schurInvA U Q)ᴴ = schurInvA U Q := by
    rw [schurInvA, conjTranspose_mul, conjTranspose_mul, (isHermitian_projMat Uᗮ).eq,
      hA.inv.isHermitian.eq, Matrix.mul_assoc]
  have hL_adj : (projMat Uᗮ + schurCoupling U Q)ᴴ =
      projMat Uᗮ + projMat U * Q * schurInvA U Q := by
    rw [conjTranspose_add, (isHermitian_projMat Uᗮ).eq, schurCoupling,
      conjTranspose_mul, conjTranspose_mul, (isHermitian_projMat U).eq, hQ.eq, hR_herm,
      Matrix.mul_assoc]
  have hstep1 : (projMat Uᗮ * Q * projMat Uᗮ) * (projMat Uᗮ + schurCoupling U Q) =
      projMat Uᗮ * Q := by
    calc (projMat Uᗮ * Q * projMat Uᗮ) * (projMat Uᗮ + schurCoupling U Q)
        = projMat Uᗮ * Q * (projMat Uᗮ * projMat Uᗮ) +
            ((projMat Uᗮ * Q * projMat Uᗮ) * schurInvA U Q) * Q * projMat U := by
          rw [schurCoupling, Matrix.mul_add]; simp only [Matrix.mul_assoc]
      _ = projMat Uᗮ * Q * (projMat Uᗮ + projMat U) := by
          rw [projMat_mul_self, hQR, Matrix.mul_add, Matrix.mul_assoc]
      _ = projMat Uᗮ * Q := by rw [projMat_orthogonal_add, Matrix.mul_one]
  have hRQM : schurInvA U Q * Q * projMat Uᗮ = projMat Uᗮ := by
    calc schurInvA U Q * Q * projMat Uᗮ
        = (schurInvA U Q * projMat Uᗮ) * Q * projMat Uᗮ := by rw [hRM]
      _ = schurInvA U Q * (projMat Uᗮ * Q * projMat Uᗮ) := by simp only [Matrix.mul_assoc]
      _ = projMat Uᗮ := hRQ
  have hmid : projMat U * Q * schurInvA U Q * Q =
      projMat U * Q * projMat Uᗮ + projMat U * Q * schurInvA U Q * Q * projMat U := by
    calc projMat U * Q * schurInvA U Q * Q
        = projMat U * Q * schurInvA U Q * Q * (projMat Uᗮ + projMat U) := by
          rw [projMat_orthogonal_add, Matrix.mul_one]
      _ = projMat U * Q * (schurInvA U Q * Q * projMat Uᗮ) +
            projMat U * Q * schurInvA U Q * Q * projMat U := by
          rw [Matrix.mul_add]; simp only [Matrix.mul_assoc]
      _ = projMat U * Q * projMat Uᗮ + projMat U * Q * schurInvA U Q * Q * projMat U := by rw [hRQM]
  have hstep2 : (projMat Uᗮ + projMat U * Q * schurInvA U Q) * (projMat Uᗮ * Q) +
      schurComp U Q = Q := by
    have hterm2 : (projMat U * Q * schurInvA U Q) * (projMat Uᗮ * Q) =
        projMat U * Q * projMat Uᗮ + projMat U * Q * schurInvA U Q * Q * projMat U := by
      calc (projMat U * Q * schurInvA U Q) * (projMat Uᗮ * Q)
          = projMat U * Q * (schurInvA U Q * projMat Uᗮ) * Q := by simp only [Matrix.mul_assoc]
        _ = projMat U * Q * schurInvA U Q * Q := by rw [hRM]
        _ = projMat U * Q * projMat Uᗮ + projMat U * Q * schurInvA U Q * Q * projMat U := hmid
    rw [Matrix.add_mul, ← Matrix.mul_assoc (projMat Uᗮ), projMat_mul_self, hterm2, schurComp]
    calc projMat Uᗮ * Q + (projMat U * Q * projMat Uᗮ +
            projMat U * Q * schurInvA U Q * Q * projMat U) +
          (projMat U * Q * projMat U - projMat U * Q * schurInvA U Q * Q * projMat U)
        = projMat Uᗮ * Q + projMat U * Q * (projMat Uᗮ + projMat U) := by rw [Matrix.mul_add]; abel
      _ = projMat Uᗮ * Q + projMat U * Q := by rw [projMat_orthogonal_add, Matrix.mul_one]
      _ = (projMat Uᗮ + projMat U) * Q := (Matrix.add_mul _ _ _).symm
      _ = Q := by rw [projMat_orthogonal_add, Matrix.one_mul]
  calc (projMat Uᗮ + schurCoupling U Q)ᴴ * Q * (projMat Uᗮ + schurCoupling U Q) + schurComp U Q
      = (projMat Uᗮ * (projMat Uᗮ + schurCoupling U Q))ᴴ * Q *
          (projMat Uᗮ * (projMat Uᗮ + schurCoupling U Q)) + schurComp U Q := by rw [hML]
    _ = (projMat Uᗮ + schurCoupling U Q)ᴴ *
          ((projMat Uᗮ * Q * projMat Uᗮ) * (projMat Uᗮ + schurCoupling U Q)) + schurComp U Q := by
          rw [conjTranspose_mul, (isHermitian_projMat Uᗮ).eq]; simp only [Matrix.mul_assoc]
    _ = Q := by rw [hstep1, hL_adj, hstep2]

/-- Quadratic-form Schur decomposition along `Uᗮ ⊕ U`. -/
theorem re_inner_schur_decomp (U : Submodule ℂ (EuclideanSpace ℂ n)) {Q : Matrix n n ℂ}
    (hQ : Q.IsHermitian) (hA : (schurBlockA U Q).PosDef) (y : EuclideanSpace ℂ n) :
    Complex.re ⟪y, Q.toEuclideanLin y⟫_ℂ =
      Complex.re ⟪(projMat Uᗮ + schurCoupling U Q).toEuclideanLin y,
        Q.toEuclideanLin ((projMat Uᗮ + schurCoupling U Q).toEuclideanLin y)⟫_ℂ +
      Complex.re ⟪U.starProjection y, (schurComp U Q).toEuclideanLin (U.starProjection y)⟫_ℂ := by
  let L := projMat Uᗮ + schurCoupling U Q
  have h1 : ⟪y, Q.toEuclideanLin y⟫_ℂ =
      ⟪L.toEuclideanLin y, Q.toEuclideanLin (L.toEuclideanLin y)⟫_ℂ +
        ⟪y, (schurComp U Q).toEuclideanLin y⟫_ℂ := by
    conv_lhs => rw [← schur_decomp_eq U hQ hA]
    rw [map_add, LinearMap.add_apply, inner_add_right, ← L.inner_toEuclideanLin_toEuclideanLin Q y]
  have hSM : projMat U * schurComp U Q * projMat U = schurComp U Q := by
    simp only [schurComp, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (projMat U) (projMat U), projMat_mul_self]
  have h2 : ⟪y, (schurComp U Q).toEuclideanLin y⟫_ℂ =
      ⟪U.starProjection y, (schurComp U Q).toEuclideanLin (U.starProjection y)⟫_ℂ := by
    conv_lhs => rw [← hSM]; exact inner_projMat_mul_left_right U (schurComp U Q) y
  exact (congrArg Complex.re h1).trans (by rw [Complex.add_re, h2])

end SchurDecomposition

end Papers.arxiv_2204_13033

end

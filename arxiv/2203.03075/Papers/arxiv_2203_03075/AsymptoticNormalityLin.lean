/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiru Li, Yong Xia, Zi Xu, "Simultaneous
   perturbation stochastic approximation: towards one-measurement per iteration",
   arXiv:2203.03075v1, https://arxiv.org/abs/2203.03075. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_03075.ConditionalCovariance

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Linearization Algebra, Step-Scaling, and Contraction Helpers for Proposition 2

Auxiliary deterministic, calculus, matrix-diagonalization, and Fabian contraction helpers used
to deduce Proposition 2 from `fabian_linearized_tendstoInDistribution` for Shiru
Li, Yong Xia, and Zi Xu, *Simultaneous perturbation stochastic approximation: towards
one-measurement per iteration* (`arXiv:2203.03075v1`, Section 2.2 and Appendix D).

## Main declarations

* `Papers.arxiv_2203_03075.alpha_le_one_of_isSpsa1AGainSchedule`: step-size exponent bound
  `α ≤ 1` from divergence of `∑ a_k`.
* `Papers.arxiv_2203_03075.ratio_rpow_tendsto_one`,
  `Papers.arxiv_2203_03075.rpow_alpha_mul_ratio_sub_one_tendsto`: scaling factor
  `(k + 1)^{β/2} / k^{β/2} → 1` and Fabian drift shift
  `k^α ((k + 1)^{β/2} / k^{β/2} - 1) → β_+ / 2`.
* `Papers.arxiv_2203_03075.gradient_eq_zero_of_isAsymptoticallyStableEquilibrium`,
  `Papers.arxiv_2203_03075.contDiffAt_three_of_hasUniformThirdDeriv`,
  `Papers.arxiv_2203_03075.sigmaSq_nonneg_of_condExp_sq_tendsto`: equilibrium stationarity,
  local `C³` neighborhood extraction, and nonnegativity of `σ²`.
* `Papers.arxiv_2203_03075.spsaProp2Mean_eq_diag_inv`,
  `Papers.arxiv_2203_03075.spsaProp2Cov_eq_cauchyWeighted`: orthogonal matrix conjugation of the
  limiting Gaussian mean and repaired covariance.
* `Papers.arxiv_2203_03075.fabian_error_contraction_tendsto_zero`: deterministic contraction to
  `0` for tail-linearized trajectory discrepancies.

## Source correspondence

*  (`SPSA1-A-arxiv.tex`, L345–363) and Appendix D (L646–724).
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal InnerProductSpace MatrixOrder NNReal ProbabilityTheory

namespace Papers.arxiv_2203_03075

/-- Under `IsSpsa1AGainSchedule a c` and `a k = a₀ / k ^ α` (`k ≥ 1`), `¬ Summable a`
forces `α ≤ 1`. -/
theorem alpha_le_one_of_isSpsa1AGainSchedule {a c : ℕ → ℝ} {a₀ α : ℝ}
    (ha_eq : ∀ k ≥ 1, a k = a₀ / (k : ℝ) ^ α) (h_gain : IsSpsa1AGainSchedule a c) :
    α ≤ 1 := by
  by_contra! hgt
  have hsum_inv : Summable (fun k : ℕ ↦ ((k : ℝ) ^ α)⁻¹) :=
    Real.summable_nat_rpow_inv.mpr hgt
  have hsum_tail : Summable (fun k : ℕ ↦ a (k + 1)) := by
    refine (hsum_inv.comp_injective Nat.succ_injective |>.mul_left a₀).congr fun k ↦ ?_
    simpa only [Function.comp_apply, div_eq_mul_inv] using (ha_eq (k + 1) (by omega)).symm
  exact h_gain.2.2.2.1 ((summable_nat_add_iff 1).mp hsum_tail)

/-- Convergence `((k + 1 : ℕ) : ℝ) ^ q / (k : ℝ) ^ q → 1` as `k → ∞`. -/
theorem ratio_rpow_tendsto_one (q : ℝ) :
    Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ q / (k : ℝ) ^ q) atTop (𝓝 1) := by
  have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) + (k : ℝ)⁻¹) atTop (𝓝 1) := by
    have hinv : Tendsto (fun k : ℕ ↦ (k : ℝ)⁻¹) atTop (𝓝 0) :=
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).congr fun _ ↦ rfl
    simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add hinv
  have hpow : Tendsto (fun k : ℕ ↦ ((1 : ℝ) + (k : ℝ)⁻¹) ^ q) atTop (𝓝 ((1 : ℝ) ^ q)) :=
    h1.rpow_const (Or.inl one_ne_zero)
  rw [Real.one_rpow] at hpow
  refine hpow.congr' ((eventually_ge_atTop 1).mono fun k hk ↦ ?_)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  dsimp only
  symm
  rw [← Real.div_rpow (by positivity) hk_pos.le]
  congr 1
  push_cast
  field_simp [hk_pos.ne']

/-- Fabian drift shift `(k : ℝ) ^ α * (((k + 1 : ℕ) : ℝ) ^ (β / 2) / (k : ℝ) ^ (β / 2) - 1)`
converges to `spsaBetaPlus α γ / 2` when `α ≤ 1` and `β = α - 2 * γ`. -/
theorem rpow_alpha_mul_ratio_sub_one_tendsto {α γ : ℝ} (hα_le : α ≤ 1) :
    Tendsto (fun k : ℕ ↦
        (k : ℝ) ^ α * (((k + 1 : ℕ) : ℝ) ^ ((α - 2 * γ) / 2) / (k : ℝ) ^ ((α - 2 * γ) / 2) - 1))
      atTop (𝓝 (spsaBetaPlus α γ / 2)) := by
  let q : ℝ := (α - 2 * γ) / 2
  have hderiv : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ q) q 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (1 : ℝ) + t) 1 0 := by
      simpa only [zero_add] using (hasDerivAt_id' (0 : ℝ)).const_add (1 : ℝ)
    have hr := h1.rpow_const (p := q) (Or.inl (by norm_num : (1 : ℝ) + 0 ≠ 0))
    simpa only [add_zero, Real.one_rpow, mul_one, one_mul] using hr
  have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ * ((1 + t) ^ q - 1)) (𝓝[≠] (0 : ℝ)) (𝓝 q) :=
    hderiv.tendsto_slope_zero.congr fun _ ↦ by simp [smul_eq_mul]
  have hinv_nhds : Tendsto (fun k : ℕ ↦ (k : ℝ)⁻¹) atTop (𝓝[≠] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop,
      (eventually_ge_atTop 1).mono fun k hk ↦ inv_ne_zero (Nat.cast_pos.mpr hk).ne'⟩
  have hk_slope : Tendsto (fun k : ℕ ↦ (k : ℝ) * (((1 : ℝ) + (k : ℝ)⁻¹) ^ q - 1)) atTop (𝓝 q) :=
    (hslope.comp hinv_nhds).congr fun k ↦ by dsimp only [Function.comp_apply]; rw [inv_inv]
  have hk_ratio : Tendsto (fun k : ℕ ↦
      (k : ℝ) * (((k + 1 : ℕ) : ℝ) ^ q / (k : ℝ) ^ q - 1)) atTop (𝓝 q) := by
    refine hk_slope.congr' ((eventually_ge_atTop 1).mono fun k hk ↦ ?_)
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    dsimp only
    congr 2
    symm
    rw [← Real.div_rpow (by positivity) hk_pos.le]
    congr 1
    push_cast
    field_simp [hk_pos.ne']
  rcases eq_or_lt_of_le hα_le with rfl | hα_lt
  · simpa only [spsaBetaPlus_one, Real.rpow_one] using hk_ratio
  · rw [spsaBetaPlus_of_lt_one hα_lt, zero_div]
    have hpow_neg : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (-(1 - α))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (sub_pos.mpr hα_lt)).comp tendsto_natCast_atTop_atTop
    have hmul : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (-(1 - α)) *
        ((k : ℝ) * (((k + 1 : ℕ) : ℝ) ^ q / (k : ℝ) ^ q - 1))) atTop (𝓝 0) := by
      simpa only [zero_mul] using hpow_neg.mul hk_ratio
    refine hmul.congr' ((eventually_ge_atTop 1).mono fun k hk ↦ ?_)
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    rw [← mul_assoc]
    congr 1
    calc (k : ℝ) ^ (-(1 - α)) * (k : ℝ)
        = (k : ℝ) ^ (α - 1) * (k : ℝ) ^ (1 : ℝ) := by
          rw [Real.rpow_one, show -(1 - α) = α - 1 by ring]
      _ = (k : ℝ) ^ ((α - 1) + 1) := (Real.rpow_add hk_pos _ _).symm
      _ = (k : ℝ) ^ α := by ring_nf

/-- Under `IsAsymptoticallyStableEquilibrium f φ xStar`, the gradient `gradient f xStar`
vanishes. -/
theorem gradient_eq_zero_of_isAsymptoticallyStableEquilibrium {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {φ : Flow ℝ (EuclideanSpace ℝ (Fin n))}
    {xStar : EuclideanSpace ℝ (Fin n)} (h_stab : IsAsymptoticallyStableEquilibrium f φ xStar) :
    gradient f xStar = 0 := by
  obtain ⟨hφ_deriv, h_lyap, _⟩ := h_stab
  have hfix : ∀ t ≥ 0, φ t xStar = xStar := fun t ht ↦ by
    refine dist_le_zero.mp (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    obtain ⟨δ, hδ, hδ_lyap⟩ := h_lyap ε hε
    rw [zero_add]
    exact (hδ_lyap xStar (by simpa only [dist_self] using hδ) t ht).le
  have hd1 : HasDerivWithinAt (fun τ ↦ φ τ xStar) (-gradient f (φ 0 xStar)) (Set.Ici 0) 0 :=
    (hφ_deriv xStar 0).hasDerivWithinAt
  have hd2 : HasDerivWithinAt (fun τ ↦ φ τ xStar) 0 (Set.Ici 0) 0 :=
    (hasDerivWithinAt_const (0 : ℝ) (Set.Ici (0 : ℝ)) xStar).congr
      (fun τ hτ ↦ hfix τ hτ) (hfix 0 le_rfl)
  have heq : -gradient f (φ 0 xStar) = 0 :=
    (hd1.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
      (hd2.derivWithin (uniqueDiffWithinAt_Ici 0))
  rw [φ.map_zero'] at heq
  exact neg_eq_zero.mp heq

/-- Extracting deterministic `C³` regularity of `f` at `xStar` and on an open ball
`Metric.ball xStar r₀` (`0 < r₀`) from `HasUniformThirdDerivAlongIterates` and almost-sure
convergence `xHat k → xStar`. -/
theorem contDiffAt_three_of_hasUniformThirdDeriv {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    {xHat : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (h_c3 : HasUniformThirdDerivAlongIterates P f xHat)
    (hx_conv : ∀ᵐ ω ∂P, Tendsto (fun k ↦ xHat k ω) atTop (𝓝 xStar)) :
    ContDiffAt ℝ 3 f xStar ∧ ∃ r₀ > 0, ContDiffOn ℝ 3 f (Metric.ball xStar r₀) := by
  obtain ⟨r, hr_pos, hc3_ae⟩ := h_c3
  obtain ⟨ω₀, hx_ω₀, ⟨K, hf_cd, _⟩⟩ := (hx_conv.and hc3_ae).exists
  obtain ⟨m, hmK, hxm⟩ :=
    ((eventually_ge_atTop K).and (hx_ω₀.eventually (Metric.ball_mem_nhds xStar hr_pos))).exists
  have hmem : xStar ∈ Metric.ball (xHat m ω₀) r := by rwa [Metric.mem_ball, dist_comm]
  have hsub : Metric.ball (xHat m ω₀) r ⊆ ⋃ k ≥ K, Metric.ball (xHat k ω₀) r :=
    fun z hz ↦ Set.mem_iUnion₂.mpr ⟨m, hmK, hz⟩
  have hf_at : ContDiffAt ℝ 3 f xStar :=
    (hf_cd.mono hsub).contDiffAt (Metric.isOpen_ball.mem_nhds hmem)
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball xStar hmem
  exact ⟨hf_at, r₀, hr₀_pos, hf_cd.mono (hr₀_sub.trans hsub)⟩

/-- Almost-sure convergence `P[(εPlus k - εMinus k)^2 | ℱ k] → σSq` implies `0 ≤ σSq`. -/
theorem sigmaSq_nonneg_of_condExp_sq_tendsto {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {εPlus εMinus : ℕ → Ω → ℝ} {σSq : ℝ}
    (hσ_lim : ∀ᵐ ω ∂P, Tendsto (fun k ↦
      P[fun ω' ↦ (εPlus k ω' - εMinus k ω') ^ 2 | ℱ k] ω) atTop (𝓝 σSq)) :
    0 ≤ σSq := by
  have hnn : ∀ᵐ ω ∂P, ∀ k, 0 ≤ P[fun ω' ↦ (εPlus k ω' - εMinus k ω') ^ 2 | ℱ k] ω :=
    ae_all_iff.mpr fun k ↦ condExp_nonneg (ae_of_all P fun _ ↦ sq_nonneg _)
  obtain ⟨ω, hlim, hω_nn⟩ := (hσ_lim.and hnn).exists
  exact ge_of_tendsto hlim (Eventually.of_forall hω_nn)

/-- Matrix identification for the limiting mean vector of Proposition 2:
`P_orthᵀ.toEuclideanLin (WithLp.toLp 2 fun i ↦ (μ i)⁻¹ * T₀ i) = spsaProp2Mean f xStar a₀ c₀ α γ`.
-/
theorem spsaProp2Mean_eq_diag_inv {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    {P_orth : Matrix (Fin n) (Fin n) ℝ} {lam : Fin n → ℝ} {a₀ c₀ α γ : ℝ} (ha₀ : a₀ ≠ 0)
    (hP_orth : P_orth * P_orthᵀ = 1)
    (hH_diag : P_orth * Optimization.hessianMatrix f xStar * P_orthᵀ = a₀⁻¹ • Matrix.diagonal lam)
    (hlam : ∀ i, spsaBetaPlus α γ < 2 * lam i) :
    let μ : Fin n → ℝ := fun i ↦ lam i - spsaBetaPlus α γ / 2
    let T₀ : EuclideanSpace ℝ (Fin n) :=
      if 3 * γ - α / 2 > 0 then 0 else (-(a₀ * c₀ ^ 2)) • P_orth.toEuclideanLin
        (spsaCubicBiasLimit f xStar)
    P_orthᵀ.toEuclideanLin (WithLp.toLp 2 fun i ↦ (μ i)⁻¹ * T₀ i) =
      spsaProp2Mean f xStar a₀ c₀ α γ := by
  intro μ T₀
  rw [spsaProp2Mean_def]
  split_ifs with hgt
  · have hzero : (WithLp.toLp 2 fun i ↦ (μ i)⁻¹ * T₀ i) = 0 := by
      ext i; simp [T₀, hgt]
    rw [hzero, map_zero]
  · have hPtP : P_orthᵀ * P_orth = 1 :=
      (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin n))).mp hP_orth
    let H := Optimization.hessianMatrix f xStar
    let A := a₀ • H - (spsaBetaPlus α γ / 2) • (1 : Matrix (Fin n) (Fin n) ℝ)
    let B := Matrix.diagonal μ
    let Binv := Matrix.diagonal fun i ↦ (μ i)⁻¹
    have hμ_ne : ∀ i, μ i ≠ 0 := fun i ↦ by dsimp only [μ]; linarith [hlam i]
    have hBBinv : B * Binv = 1 := by
      ext i j
      rw [Matrix.diagonal_mul_diagonal]
      by_cases hij : i = j
      · subst hij; simp [mul_inv_cancel₀ (hμ_ne i)]
      · simp [hij]
    have haH : a₀ • H = P_orthᵀ * Matrix.diagonal lam * P_orth := by
      calc a₀ • H
          = (P_orthᵀ * P_orth) * (a₀ • H) * (P_orthᵀ * P_orth) := by
            rw [hPtP, Matrix.one_mul, Matrix.mul_one]
        _ = P_orthᵀ * (a₀ • (P_orth * H * P_orthᵀ)) * P_orth := by
            simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
        _ = P_orthᵀ * Matrix.diagonal lam * P_orth := by
            rw [hH_diag, smul_smul, mul_inv_cancel₀ ha₀, one_smul]
    have hA_eq : A = P_orthᵀ * B * P_orth := by
      dsimp only [A, B, μ]
      have hdiag : Matrix.diagonal (fun i ↦ lam i - spsaBetaPlus α γ / 2) =
          Matrix.diagonal lam - (spsaBetaPlus α γ / 2) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
        ext i j
        by_cases hij : i = j <;> simp [hij]
      rw [hdiag, haH, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, hPtP]
    have hAinv_eq : A⁻¹ = P_orthᵀ * Binv * P_orth := by
      refine Matrix.inv_eq_right_inv ?_
      rw [hA_eq]
      calc (P_orthᵀ * B * P_orth) * (P_orthᵀ * Binv * P_orth)
          = P_orthᵀ * B * (P_orth * P_orthᵀ) * Binv * P_orth := by
            simp only [Matrix.mul_assoc]
        _ = P_orthᵀ * (B * Binv) * P_orth := by
            rw [hP_orth, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hBBinv, Matrix.mul_one, hPtP]
    rw [hAinv_eq]
    have hvec : (WithLp.toLp 2 fun i ↦ (μ i)⁻¹ * T₀ i) =
        Binv.toEuclideanLin (P_orth.toEuclideanLin ((-(a₀ * c₀ ^ 2)) •
          spsaCubicBiasLimit f xStar)) := by
      ext i
      simp only [T₀, hgt, ↓reduceIte, map_smul, PiLp.smul_apply, smul_eq_mul,
        Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal, Binv]
      ring
    rw [hvec]
    ext i
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- Matrix identification for the limiting covariance of Proposition 2:
`P_orthᵀ * cauchyWeightedMatrix (Phi₀ * SigmaV * Phi₀ᵀ) μ * P_orth =`
`spsaProp2Cov P_orth lam a₀ c₀ σSq α γ`. -/
theorem spsaProp2Cov_eq_cauchyWeighted {n : ℕ}
    (P_orth : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ) (a₀ c₀ σSq α γ : ℝ)
    (hP_orth : P_orth * P_orthᵀ = 1) :
    let μ : Fin n → ℝ := fun i ↦ lam i - spsaBetaPlus α γ / 2
    let Φ₀ : Matrix (Fin n) (Fin n) ℝ := (-a₀) • P_orth
    let SigmaV : Matrix (Fin n) (Fin n) ℝ :=
      ((1 / 4 : ℝ) * c₀ ^ (-2 : ℤ) * σSq) • (1 : Matrix (Fin n) (Fin n) ℝ)
    P_orthᵀ * ProbabilityTheory.cauchyWeightedMatrix (Φ₀ * SigmaV * Φ₀ᵀ) μ * P_orth =
      spsaProp2Cov P_orth lam a₀ c₀ σSq α γ := by
  intro μ Φ₀ SigmaV
  let s : ℝ := (1 / 4 : ℝ) * c₀ ^ (-2 : ℤ) * σSq
  have hQ : Φ₀ * SigmaV * Φ₀ᵀ = (a₀ ^ 2 * s) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    dsimp only [Φ₀, SigmaV, s]
    simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one,
      smul_smul, hP_orth]
    congr 1; ring
  have hcw : ProbabilityTheory.cauchyWeightedMatrix (Φ₀ * SigmaV * Φ₀ᵀ) μ =
      ((1 / 4 : ℝ) * a₀ ^ 2 * c₀ ^ (-2 : ℤ) * σSq) •
        Matrix.diagonal (fun i ↦ (2 * lam i - spsaBetaPlus α γ)⁻¹) := by
    rw [hQ]
    ext i j
    rw [ProbabilityTheory.cauchyWeightedMatrix_apply, Matrix.smul_apply, Matrix.smul_apply]
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.one_apply_eq, Matrix.diagonal_apply_eq, smul_eq_mul, s, μ]
      rw [show (lam i - spsaBetaPlus α γ / 2) + (lam i - spsaBetaPlus α γ / 2) =
        2 * lam i - spsaBetaPlus α γ by ring, div_eq_mul_inv]
      ring
    · simp [Matrix.one_apply_ne hij, Matrix.diagonal_apply_ne _ hij]
  rw [hcw, spsaProp2Cov_def]

private lemma norm_toLp_mulVec_le_of_entry_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) {δ : ℝ} (hδ : 0 ≤ δ) (hA : ∀ r c, |A r c| ≤ δ) :
    ‖WithLp.toLp 2 (A *ᵥ v.ofLp)‖ ≤ (n : ℝ) * δ * ‖v‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs, Matrix.mulVec, dotProduct]
  have hcoord : ∀ r : Fin n, (∑ c : Fin n, A r c * v.ofLp c) ^ 2 ≤ (n : ℝ) * δ ^ 2 * ‖v‖ ^ 2 :=
    fun r ↦ by
      have habs : |∑ c : Fin n, A r c * v.ofLp c| ≤ δ * ∑ c : Fin n, ‖v.ofLp c‖ :=
        (Finset.abs_sum_le_sum_abs _ _).trans (by
          simp_rw [abs_mul, Real.norm_eq_abs]
          exact (Finset.sum_le_sum fun c _ ↦
            mul_le_mul_of_nonneg_right (hA r c) (norm_nonneg (v.ofLp c))).trans_eq
            (Finset.mul_sum _ _ _).symm)
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n ↦ (1 : ℝ))
        (fun c ↦ ‖v.ofLp c‖)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one] at hcs
      rw [EuclideanSpace.norm_sq_eq, ← sq_abs (∑ c : Fin n, A r c * v.ofLp c)]
      calc |∑ c : Fin n, A r c * v.ofLp c| ^ 2
          ≤ (δ * ∑ c : Fin n, ‖v.ofLp c‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
        _ ≤ δ ^ 2 * ((n : ℝ) * ∑ c : Fin n, ‖v.ofLp c‖ ^ 2) := by
            rw [mul_pow]; exact mul_le_mul_of_nonneg_left hcs (sq_nonneg δ)
        _ = (n : ℝ) * δ ^ 2 * ∑ c : Fin n, ‖v.ofLp c‖ ^ 2 := by ring
  exact (Finset.sum_le_sum fun r _ ↦ hcoord r).trans_eq (by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)

/-- Deterministic contraction lemma for tail-linearized discrepancy sequences: if for `k ≥ K₀`,
`Δ (k + 1) i = (1 - k^{-α} μ i) * Δ k i + k^{-α} * (Γ k *ᵥ (Δ k).ofLp) i` with `0 < α ≤ 1`,
`∀ i, 0 < μ i`, and `Γ k → 0`, then `Δ k → 0`. -/
theorem fabian_error_contraction_tendsto_zero {n : ℕ} [NeZero n] {α : ℝ}
    (hα_pos : 0 < α) (hα_le : α ≤ 1) {μ : Fin n → ℝ} (hμ : ∀ i, 0 < μ i)
    {Δ : ℕ → EuclideanSpace ℝ (Fin n)} {Γ : ℕ → Matrix (Fin n) (Fin n) ℝ} {K₀ : ℕ}
    (hrec : ∀ k ≥ K₀, ∀ i : Fin n,
      Δ (k + 1) i = (1 - (k : ℝ) ^ (-α) * μ i) * Δ k i +
        (k : ℝ) ^ (-α) * (Γ k *ᵥ (Δ k).ofLp) i)
    (hΓ : Tendsto Γ atTop (𝓝 0)) :
    Tendsto Δ atTop (𝓝 0) := by
  let μ_min : ℝ := Finset.univ.inf' Finset.univ_nonempty μ
  let μ_max : ℝ := Finset.univ.sup' Finset.univ_nonempty μ
  have hμ_min_pos : 0 < μ_min :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hμ i
  have hμ_min_le : ∀ i, μ_min ≤ μ i := fun i ↦ Finset.inf'_le μ (Finset.mem_univ i)
  have hμ_le_max : ∀ i, μ i ≤ μ_max := fun i ↦ Finset.le_sup' μ (Finset.mem_univ i)
  have hμ_min_le_max : μ_min ≤ μ_max :=
    (hμ_min_le ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩).trans (hμ_le_max _)
  have hμ_max_pos : 0 < μ_max := hμ_min_pos.trans_le hμ_min_le_max
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hrpow_zero : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (-α)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hα_pos).comp tendsto_natCast_atTop_atTop
  have hstep1 : ∀ᶠ k : ℕ in atTop, (k : ℝ) ^ (-α) * μ_max ≤ 1 := by
    filter_upwards [(hrpow_zero.mul_const μ_max).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) * μ_max < 1))] with k hk
    exact hk.le
  let δ : ℝ := (μ_min / 2) / (n : ℝ)
  have hδ_pos : 0 < δ := by positivity
  have hΓ_ev : ∀ᶠ k : ℕ in atTop, ∀ r c : Fin n, |Γ k r c| ≤ δ := by
    rw [eventually_all]
    intro r
    rw [eventually_all]
    intro c
    have hrc : Tendsto (fun k ↦ Γ k r c) atTop (𝓝 0) :=
      ((Continuous.matrix_elem continuous_id r c).continuousAt.tendsto.comp hΓ).congr
        fun _ ↦ rfl
    filter_upwards [(Metric.tendsto_nhds.mp hrc) δ hδ_pos] with k hk
    simpa [Real.dist_eq] using hk.le
  obtain ⟨K₁_raw, hK₁⟩ := eventually_atTop.mp (hstep1.and hΓ_ev)
  let K₁ : ℕ := max K₁_raw (max K₀ 1)
  have h1K₁ : 1 ≤ K₁ := (le_max_right K₀ 1).trans (le_max_right _ _)
  have hK₀K₁ : K₀ ≤ K₁ := (le_max_left K₀ 1).trans (le_max_right _ _)
  have hK₁_raw : K₁_raw ≤ K₁ := le_max_left _ _
  have hstep_le : ∀ k ≥ K₁, ‖Δ (k + 1)‖ ≤ (1 - (k : ℝ) ^ (-α) * (μ_min / 2)) * ‖Δ k‖ := by
    intro k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (h1K₁.trans hk)
    have hkp_nn : 0 ≤ (k : ℝ) ^ (-α) := Real.rpow_nonneg hk_pos.le _
    obtain ⟨hmax_le, hΓ_le⟩ := hK₁ k (hK₁_raw.trans hk)
    let u : EuclideanSpace ℝ (Fin n) :=
      WithLp.toLp 2 fun i ↦ (1 - (k : ℝ) ^ (-α) * μ i) * Δ k i
    let v : EuclideanSpace ℝ (Fin n) :=
      (k : ℝ) ^ (-α) • WithLp.toLp 2 (Γ k *ᵥ (Δ k).ofLp)
    have hΔ_eq : Δ (k + 1) = u + v := by
      ext i
      rw [hrec k (hK₀K₁.trans hk) i, PiLp.add_apply]
      simp [u, v]
    have h1_min_nn : 0 ≤ 1 - (k : ℝ) ^ (-α) * μ_min := by
      nlinarith [mul_le_mul_of_nonneg_left hμ_min_le_max hkp_nn]
    have hu_le : ‖u‖ ≤ (1 - (k : ℝ) ^ (-α) * μ_min) * ‖Δ k‖ := by
      rw [← sq_le_sq₀ (norm_nonneg u) (mul_nonneg h1_min_nn (norm_nonneg _)),
        EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have h_nn : 0 ≤ 1 - (k : ℝ) ^ (-α) * μ i := by
        nlinarith [mul_le_mul_of_nonneg_left (hμ_le_max i) hkp_nn]
      have h_le : 1 - (k : ℝ) ^ (-α) * μ i ≤ 1 - (k : ℝ) ^ (-α) * μ_min := by
        nlinarith [mul_le_mul_of_nonneg_left (hμ_min_le i) hkp_nn]
      simp only [u, Real.norm_eq_abs, sq_abs, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h_nn h_le 2) (sq_nonneg _)
    have hv_le : ‖v‖ ≤ (k : ℝ) ^ (-α) * (μ_min / 2) * ‖Δ k‖ := by
      dsimp only [v]
      rw [norm_smul, Real.norm_of_nonneg hkp_nn]
      have hmat := norm_toLp_mulVec_le_of_entry_le (Γ k) (Δ k) hδ_pos.le hΓ_le
      have hnd : (n : ℝ) * δ = μ_min / 2 := by dsimp only [δ]; field_simp [hn_pos.ne']
      rw [hnd] at hmat
      exact (mul_le_mul_of_nonneg_left hmat hkp_nn).trans_eq (by ring)
    rw [hΔ_eq]
    calc ‖u + v‖ ≤ ‖u‖ + ‖v‖ := norm_add_le u v
      _ ≤ (1 - (k : ℝ) ^ (-α) * μ_min) * ‖Δ k‖ + (k : ℝ) ^ (-α) * (μ_min / 2) * ‖Δ k‖ :=
          add_le_add hu_le hv_le
      _ = (1 - (k : ℝ) ^ (-α) * (μ_min / 2)) * ‖Δ k‖ := by ring
  have hind : ∀ k ≥ K₁,
      ‖Δ k‖ ≤ ProbabilityTheory.fabianStepWeight α (μ_min / 2) (K₁ - 1) (k - 1) * ‖Δ K₁‖ := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => rw [ProbabilityTheory.fabianStepWeight_self, one_mul]
    | succ k hk ih =>
      have hk1 : 1 ≤ k := h1K₁.trans hk
      have hkp_nn : 0 ≤ (k : ℝ) ^ (-α) := Real.rpow_nonneg (Nat.cast_nonneg k) _
      have hfac_nn : 0 ≤ 1 - (k : ℝ) ^ (-α) * (μ_min / 2) := by
        have hmax := (hK₁ k (hK₁_raw.trans hk)).1
        have hhalf : μ_min / 2 ≤ μ_max := by linarith
        nlinarith [mul_le_mul_of_nonneg_left hhalf hkp_nn]
      have hsplit : ProbabilityTheory.fabianStepWeight α (μ_min / 2) (K₁ - 1) ((k + 1) - 1) =
          (1 - (k : ℝ) ^ (-α) * (μ_min / 2)) *
            ProbabilityTheory.fabianStepWeight α (μ_min / 2) (K₁ - 1) (k - 1) := by
        rw [Nat.add_sub_cancel, show k = (k - 1) + 1 by omega]
        have hstep := ProbabilityTheory.fabianStepWeight_succ_right
          (α := α) (μ := μ_min / 2) (j := K₁ - 1) (k := k - 1) (Nat.sub_le_sub_right hk 1)
        simpa only [show k - 1 + 1 = k by omega] using hstep
      rw [hsplit, mul_assoc]
      exact (hstep_le k hk).trans (mul_le_mul_of_nonneg_left ih hfac_nn)
  have hsub_top : Tendsto (fun k : ℕ ↦ k - 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun N ↦ ⟨N + 1, fun k hk ↦ by omega⟩
  have hwt_lim : Tendsto (fun k : ℕ ↦
      ProbabilityTheory.fabianStepWeight α (μ_min / 2) (K₁ - 1) (k - 1) * ‖Δ K₁‖)
      atTop (𝓝 0) := by
    have h0 : Tendsto (fun k : ℕ ↦
        ProbabilityTheory.fabianStepWeight α (μ_min / 2) (K₁ - 1) (k - 1)) atTop (𝓝 0) :=
      ((ProbabilityTheory.tendsto_fabianStepWeight_zero hα_pos hα_le
        (half_pos hμ_min_pos) (K₁ - 1)).comp hsub_top).congr fun _ ↦ rfl
    simpa only [zero_mul] using h0.mul_const ‖Δ K₁‖
  exact squeeze_zero_norm' ((eventually_ge_atTop K₁).mono hind) hwt_lim

end Papers.arxiv_2203_03075

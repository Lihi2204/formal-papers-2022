module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lu Cheng, Benjamin Jarman, Deanna Needell,
   Elizaveta Rebrova, "On block accelerations of quantile randomized Kaczmarz for corrupted
   systems of linear equations", arXiv:2206.12554, https://arxiv.org/abs/2206.12554, DOI:
   https://doi.org/10.1088/1361-6420/aca78a. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_12554.SpectralModel

import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Deterministic Convergence of QuantileABK and Separation from QuantilePBK

Deterministic linear convergence of `QuantileABK`, step-size stability, errata counterexamples,
and separation from `QuantilePBK` under standard Lean axioms (`arXiv:2206.12554`).

## Main declarations
* One-step bounds: `norm_quantileABKStepOfBlock_sub_sq_le_of_spectral_bounds`,
  `norm_quantileABKStepOfBlock_sub_sq_le_of_stepRatio`,
  `norm_quantileABKStepOfBlock_sub_sq_le_proof`, `norm_quantileABKStepOfBlock_sub_sq_le_stmt`,
  `norm_quantileABKStepOfBlock_sub_sq_le_of_epsilon_step`.
* Convergence & rates: `quantileABKC1_pos`, `quantileABKC2Proof_pos`, `quantileABKC2Stmt_pos`,
  `epsilon_step_guard_of_two_mul_le`, `optAlphaProof_step_guard_of_two_mul_le`,
  `quantileABKOptAlphaProof_eq_of_epsilon`, `quantileABK_suboptimal_step_rate`,
  `quantileABK_suboptimal_step_convergence`, `quantileABK_main_convergence_proof`,
  `quantileABK_main_convergence_stmt`, `quantileABKIter_main_convergence_of_two_mul_le`,
  `quantileABK_epsilon_convergence`, `quantileABK_epsilon_convergence_of_spectral_bounds`,
  `quantileABK_epsilon_convergence_of_ceil_step`, `quantileABK_clamped_convergence`,
  `one_le_card_div_opNorm_sq_of_hasUnitNormRows`.
* Errata & separation: `not_quantileABKStrictIter_convergence`,
  `not_quantileABK_unclamped_optAlpha_convergence`, `inner_projectiveBlockStep_eq_of_consistent`,
  `quantilePBK_fails_while_quantileABK_converges`.

## Source correspondence
`arxiv_new.tex`: `\label{thm:mainthm}`, `\label{rate}`, `\label{approx_rate}`,
`\label{cor:mainthmcor}`, `\label{alpha}`, `790–792`, `\label{s:proj_vs_adv}`, `\label{alg:QPBK}`.

## Formalization notes
Strict `< Q_q(x)` stalls on `∅` (`not_quantileABKStrictIter_convergence`); unclamped
`\label{alpha}` overshoots when `2 * σ_{q - β, min} ^ 2 > ‖A‖ ^ 2`
(`not_quantileABK_unclamped_optAlpha_convergence`). -/

public section

namespace Papers.arxiv_2206_12554

open Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace Matrix.Norms.L2Operator

/-! ### 1. One-Step Contraction of QuantileABK -/

private lemma trajectory_pow_bound {n : Type*} [Fintype n] {x : ℕ → EuclideanSpace ℝ n}
    {x_star x₀ : EuclideanSpace ℝ n} {ρ : ℝ} (h0 : x 0 = x₀) (hρ : 0 ≤ ρ)
    (hstep : ∀ k : ℕ, ‖x (k + 1) - x_star‖ ^ 2 ≤ ρ * ‖x k - x_star‖ ^ 2) :
    ∀ k : ℕ, ‖x k - x_star‖ ^ 2 ≤ ρ ^ k * ‖x₀ - x_star‖ ^ 2
  | 0 => by simp [h0]
  | k + 1 => (hstep k).trans
      ((mul_le_mul_of_nonneg_left (trajectory_pow_bound h0 hρ hstep k) hρ).trans_eq (by ring))

section OneStepContraction
variable {m n : Type*} [Fintype m] [Nonempty m] [Fintype n] [DecidableEq n]

/-- **Spectral-envelope one-step contraction of `QuantileABK`** (`\label{sec:proof_main}`). -/
theorem norm_quantileABKStepOfBlock_sub_sq_le_of_spectral_bounds (A : Matrix m n ℝ) (b : m → ℝ)
    (x_star x : EuclideanSpace ℝ n) {β q α s_lo M_hi : ℝ} {τ : Finset m}
    (hβ : corruptionRate A b x_star ≤ β) (hq0 : β < q) (hqβ : q < 1 - β)
    (hτ : IsQuantileBlock A b q x τ) (hs0 : 0 ≤ s_lo)
    (hs : s_lo ≤ restrictedMinSingularValueSq A (q - β)) (hM : ‖A‖ ^ 2 ≤ M_hi) (hα0 : 0 ≤ α)
    (hguard : (α / (τ.card : ℝ)) * (M_hi + s_lo) ≤ 2) :
    let γ := α / (τ.card : ℝ)
    ‖quantileABKStepOfBlock A b α τ x - x_star‖ ^ 2 ≤ (1 - (2 * s_lo - 2 * Real.sqrt β * M_hi /
      Real.sqrt (1 - q - β)) * γ + (M_hi * s_lo - 2 * Real.sqrt β * M_hi * s_lo /
      Real.sqrt (1 - q - β) + β * M_hi ^ 2 / (1 - q - β)) * γ ^ 2) * ‖x - x_star‖ ^ 2 := by
  classical
  intro γ; set mR := (Fintype.card m : ℝ); set rq := Real.sqrt (1 - q - β)
  have hβ0 := (corruptionRate_nonneg A b x_star).trans hβ; have hq_pos := hβ0.trans_lt hq0
  have h1qβ : 0 < 1 - q - β := by linarith
  have hm_pos : 0 < mR := Nat.cast_pos.mpr Fintype.card_pos
  have hsM := (hs.trans (restrictedMinSingularValueSq_le_opNorm_sq A _)).trans hM
  have hM0 := hs0.trans hsM; have hγ0 : 0 ≤ γ := div_nonneg hα0 (Nat.cast_nonneg _)
  have hγ_sum : γ * M_hi + γ * s_lo ≤ 2 := by
    linarith [show γ * M_hi + γ * s_lo = (α / (τ.card : ℝ)) * (M_hi + s_lo) by dsimp [γ]; ring]
  have hA_le := (Real.le_sqrt (norm_nonneg A) hM0).mpr hM
  let U := uncorruptedRows A b x_star; let τ₁ := τ.filter (· ∈ U); let τ₂ := τ.filter (· ∉ U)
  have hpart : (τ.card : ℝ) = (τ₁.card : ℝ) + (τ₂.card : ℝ) := by
    exact_mod_cast (τ.card_filter_add_card_filter_not (· ∈ U)).symm
  have hτ₂_card : (τ₂.card : ℝ) ≤ β * mR := ((Nat.cast_le.mpr (Finset.card_le_card (s := τ₂)
    (t := corruptedRows A b x_star) fun i hi ↦ mem_corruptedRows_iff.mpr fun heq ↦
      (Finset.mem_filter.mp hi).2 (mem_uncorruptedRows_iff.mpr heq))).trans_eq
    (card_corruptedRows_eq_mul A b x_star)).trans (mul_le_mul_of_nonneg_right hβ hm_pos.le)
  have hs_τ₁ := hs.trans (restrictedMinSingularValueSq_le_of_card_ge A (τ := τ₁)
    (by linarith [hτ.card_ge]))
  have hM_τ₁ := (pow_le_pow_left₀ (norm_nonneg _) (A.opNorm_finsetRowSubmatrix_le τ₁) 2).trans hM
  set e := x - x_star; set X := e - γ • A.rowBlockGramLin τ₁ e
  set Y := γ • ∑ i ∈ τ₂, (⟪A.rowLp i, x⟫_ℝ - b i) • A.rowLp i
  have hstep_eq : quantileABKStepOfBlock A b α τ x - x_star = X - Y := by
    have hτ₁_eq : (∑ i ∈ τ₁, (⟪A.rowLp i, x⟫_ℝ - b i) • A.rowLp i) = A.rowBlockGramLin τ₁ e := by
      rw [Matrix.rowBlockGramLin_apply]; exact Finset.sum_congr rfl fun i hi ↦ by
        rw [mem_uncorruptedRows_iff.mp (Finset.mem_filter.mp hi).2, ← inner_sub_right]
    rw [quantileABKStepOfBlock_def, ← Finset.sum_filter_add_sum_filter_not τ (· ∈ U), hτ₁_eq,
      smul_add]; dsimp only [X, Y, e, γ]; abel
  have hTerm1 := A.norm_sub_smul_rowBlockGramLin_sq_le τ₁ hγ0
    (by linarith [mul_nonneg hγ0 hs0]) hM_τ₁ hs_τ₁ e
  set Q := residualQuantile A b q x; have hQ_nn : 0 ≤ Q := residualQuantile_nonneg A b q x
  have hQr : Q * Real.sqrt (τ₂.card : ℝ) ≤ (Real.sqrt β * Real.sqrt M_hi / rq) * ‖e‖ :=
    (mul_le_mul ((residualQuantile_le A b x_star x hβ hq_pos hqβ).trans <|
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hA_le (by positivity))
        (norm_nonneg e)) ((Real.sqrt_le_sqrt hτ₂_card).trans_eq (Real.sqrt_mul hβ0 _))
      (Real.sqrt_nonneg _) (by positivity)).trans_eq
      (by dsimp only [mR, rq, e]; field_simp [(Real.sqrt_pos.mpr hm_pos).ne'])
  have hτ_res (i : m) (hi : i ∈ τ₂) : |⟪A.rowLp i, x⟫_ℝ - b i| ≤ Q := by
    simpa [absResidual_apply] using (isQuantileBlock_iff.mp hτ).2.1 i (Finset.mem_filter.mp hi).1
  have hTerm2 :
      -2 * ⟪X, Y⟫_ℝ ≤ (2 * γ * (Real.sqrt β * M_hi / rq) * (1 - γ * s_lo)) * ‖e‖ ^ 2 := by
    have hinner : |⟪X, Y⟫_ℝ| ≤ γ * (Q * ∑ i ∈ τ₂, |⟪X, A.rowLp i⟫_ℝ|) := by
      dsimp only [Y]; rw [real_inner_smul_right, abs_mul, abs_of_nonneg hγ0, inner_sum]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) hγ0
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i hi ↦ by
        rw [real_inner_smul_right, abs_mul]
        exact mul_le_mul_of_nonneg_right (hτ_res i hi) (abs_nonneg _)
    have hcoh := (sum_abs_inner_rowLp_le_sigma_max A τ₂ X).trans <| mul_le_mul
      (mul_le_mul_of_nonneg_right hA_le (Real.sqrt_nonneg _))
      (A.norm_sub_smul_rowBlockGramLin_le τ₁ hγ0 hM_τ₁ hs_τ₁ hguard e) (norm_nonneg X)
      (by positivity)
    have h1γs : 0 ≤ 1 - γ * s_lo := by linarith [mul_le_mul_of_nonneg_left hsM hγ0]
    refine (by linarith [neg_abs_le ⟪X, Y⟫_ℝ] : -2 * ⟪X, Y⟫_ℝ ≤ 2 * |⟪X, Y⟫_ℝ|).trans
      (((mul_le_mul_of_nonneg_left (hinner.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hcoh hQ_nn) hγ0)) zero_le_two).trans_eq
        (show _ = 2 * γ * Real.sqrt M_hi * (1 - γ * s_lo) * ‖e‖ *
            (Q * Real.sqrt (τ₂.card : ℝ)) by ring)).trans
        ((mul_le_mul_of_nonneg_left hQr (by positivity)).trans_eq (by
          have hsq := Real.mul_self_sqrt hM0; linear_combination
            (2 * γ * (1 - γ * s_lo) * Real.sqrt β / rq * ‖e‖ ^ 2) * hsq)))
  have hTerm3 : ‖Y‖ ^ 2 ≤ (γ ^ 2 * (β * M_hi ^ 2 / (1 - q - β))) * ‖e‖ ^ 2 := by
    have hsum_res : ∑ i ∈ τ₂, (⟪A.rowLp i, x⟫_ℝ - b i) ^ 2 ≤ (τ₂.card : ℝ) * Q ^ 2 :=
      (Finset.sum_le_sum (g := fun _ ↦ Q ^ 2) fun i hi ↦ by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hτ_res i hi) 2).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul])
    have hsq := pow_le_pow_left₀ (mul_nonneg hQ_nn (Real.sqrt_nonneg _)) hQr 2; dsimp [rq] at hsq
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), mul_comm (Q ^ 2), mul_pow, div_pow, mul_pow,
      Real.sq_sqrt hβ0, Real.sq_sqrt hM0, Real.sq_sqrt h1qβ.le] at hsq
    dsimp only [Y]; rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    exact (mul_le_mul_of_nonneg_left (((A.norm_sum_smul_rowLp_sq_le_opNorm τ₂ _).trans
      (mul_le_mul hM hsum_res (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hM0)).trans
      (mul_le_mul_of_nonneg_left hsq hM0)) (sq_nonneg γ)).trans_eq (by ring)
  rw [hstep_eq, norm_sub_sq_real]; linarith [show (1 - (2 * γ - γ ^ 2 * M_hi) * s_lo) * ‖e‖ ^ 2 +
    (2 * γ * (Real.sqrt β * M_hi / rq) * (1 - γ * s_lo)) * ‖e‖ ^ 2 + (γ ^ 2 *
      (β * M_hi ^ 2 / (1 - q - β))) * ‖e‖ ^ 2 = (1 - (2 * s_lo - 2 * Real.sqrt β * M_hi / rq) *
      γ + (M_hi * s_lo - 2 * Real.sqrt β * M_hi * s_lo / rq + β * M_hi ^ 2 / (1 - q - β)) *
      γ ^ 2) * ‖e‖ ^ 2 by ring]

/-- **Normalized step-ratio one-step contraction of `QuantileABK`** (`\label{rate}`). -/
theorem norm_quantileABKStepOfBlock_sub_sq_le_of_stepRatio (A : Matrix m n ℝ) (b : m → ℝ)
    (x_star x : EuclideanSpace ℝ n) {β q α : ℝ} {τ : Finset m}
    (hβ : corruptionRate A b x_star ≤ β) (hq0 : β < q) (hqβ : q < 1 - β)
    (hτ : IsQuantileBlock A b q x τ) (hα0 : 0 ≤ α)
    (hguard : (α / (τ.card : ℝ)) * (‖A‖ ^ 2 + restrictedMinSingularValueSq A (q - β)) ≤ 2) :
    let γ := α / (τ.card : ℝ)
    let s := restrictedMinSingularValueSq A (q - β)
    ‖quantileABKStepOfBlock A b α τ x - x_star‖ ^ 2 ≤ (1 - (2 * s - 2 * Real.sqrt β * ‖A‖ ^ 2 /
      Real.sqrt (1 - q - β)) * γ + (‖A‖ ^ 2 * s - 2 * Real.sqrt β * ‖A‖ ^ 2 * s /
      Real.sqrt (1 - q - β) + β * ‖A‖ ^ 4 / (1 - q - β)) * γ ^ 2) * ‖x - x_star‖ ^ 2 := by
  intro γ s; exact (norm_quantileABKStepOfBlock_sub_sq_le_of_spectral_bounds A b x_star x hβ hq0
    hqβ hτ (restrictedMinSingularValueSq_nonneg A (q - β)) le_rfl le_rfl hα0 hguard).trans_eq
    (by dsimp only [γ, s]; ring)

private lemma stepRatio_poly_eq_c1_c2Proof (A : Matrix m n ℝ) {β q : ℝ} (hq : q ≠ 0) (γ : ℝ) :
    let s := restrictedMinSingularValueSq A (q - β)
    let α_eff := q * (Fintype.card m : ℝ) * γ
    1 - (2 * s - 2 * Real.sqrt β * ‖A‖ ^ 2 / Real.sqrt (1 - q - β)) * γ + (‖A‖ ^ 2 * s -
      2 * Real.sqrt β * ‖A‖ ^ 2 * s / Real.sqrt (1 - q - β) + β * ‖A‖ ^ 4 / (1 - q - β)) * γ ^ 2
      = 1 - quantileABKC1 A β q * α_eff + quantileABKC2Proof A β q * α_eff ^ 2 := by
  dsimp only; rw [quantileABKC1_def, quantileABKC2Proof_def]
  field_simp [hq, Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := m))]

/-- **One-step contraction with `quantileABKC2Proof`** (`\label{rate}`). -/
theorem norm_quantileABKStepOfBlock_sub_sq_le_proof (A : Matrix m n ℝ) (b : m → ℝ)
    (x_star x : EuclideanSpace ℝ n) {β q α : ℝ} {τ : Finset m}
    (hβ : corruptionRate A b x_star ≤ β) (hq0 : β < q) (hqβ : q < 1 - β)
    (hqm : (Nat.ceil (q * (Fintype.card m : ℝ)) : ℝ) = q * (Fintype.card m : ℝ))
    (hτ : IsQuantileBlock A b q x τ) (hα0 : 0 ≤ α)
    (hguard : (α / (q * (Fintype.card m : ℝ))) *
      (‖A‖ ^ 2 + restrictedMinSingularValueSq A (q - β)) ≤ 2) :
    ‖quantileABKStepOfBlock A b α τ x - x_star‖ ^ 2 ≤
      (1 - quantileABKC1 A β q * α + quantileABKC2Proof A β q * α ^ 2) * ‖x - x_star‖ ^ 2 := by
  have hq_pos := ((corruptionRate_nonneg A b x_star).trans hβ).trans_lt hq0
  have hm_pos : (0 : ℝ) < Fintype.card m := Nat.cast_pos.mpr Fintype.card_pos
  have hτ_card : (τ.card : ℝ) = q * (Fintype.card m : ℝ) := by
    rw [(isQuantileBlock_iff.mp hτ).1, hqm]
  have h1 := norm_quantileABKStepOfBlock_sub_sq_le_of_stepRatio A b x_star x hβ hq0 hqβ hτ hα0
    (by rwa [hτ_card])
  dsimp only at h1; rwa [hτ_card, stepRatio_poly_eq_c1_c2Proof A hq_pos.ne'
    (α / (q * (Fintype.card m : ℝ))), mul_div_cancel₀ α (mul_pos hq_pos hm_pos).ne'] at h1

/-- **One-step contraction with `quantileABKC2Stmt`** (`\label{thm:mainthm}`). -/
theorem norm_quantileABKStepOfBlock_sub_sq_le_stmt (A : Matrix m n ℝ) (b : m → ℝ)
    (x_star x : EuclideanSpace ℝ n) {β q α : ℝ} {τ : Finset m}
    (hβ : corruptionRate A b x_star ≤ β) (hq0 : β < q) (hqβ : q < 1 - β)
    (hqm : (Nat.ceil (q * (Fintype.card m : ℝ)) : ℝ) = q * (Fintype.card m : ℝ))
    (hτ : IsQuantileBlock A b q x τ) (hα0 : 0 ≤ α)
    (hguard : (α / (q * (Fintype.card m : ℝ))) *
      (‖A‖ ^ 2 + restrictedMinSingularValueSq A (q - β)) ≤ 2) :
    ‖quantileABKStepOfBlock A b α τ x - x_star‖ ^ 2 ≤
      (1 - quantileABKC1 A β q * α + quantileABKC2Stmt A β q * α ^ 2) * ‖x - x_star‖ ^ 2 := by
  have hc2 := quantileABKC2Proof_le_quantileABKC2Stmt A (q := q)
    ((corruptionRate_nonneg A b x_star).trans hβ) (by linarith)
  exact (norm_quantileABKStepOfBlock_sub_sq_le_proof A b x_star x hβ hq0 hqβ hqm hτ hα0
    hguard).trans <| mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg α]) (sq_nonneg _)
end OneStepContraction

/-! ### 2. Rate-Constant Positivity, Step-Ratio Envelopes, Theorem 1.8, and Corollary 1.9 -/

section MainAndEpsilon
variable {m n : Type*} [Fintype m] [Nonempty m] [Fintype n] [DecidableEq n]

private noncomputable abbrev sMin (A : Matrix m n ℝ) (β q : ℝ) : ℝ :=
  restrictedMinSingularValueSq A (q - β)
private noncomputable abbrev corrRatio (β q : ℝ) : ℝ := Real.sqrt β / Real.sqrt (1 - q - β)

omit [Nonempty m] in
private lemma pos_and_exists_eps (A : Matrix m n ℝ) {β q : ℝ}
    (hcond : corrRatio β q < sMin A β q / ‖A‖ ^ 2) :
    0 < sMin A β q ∧ 0 < ‖A‖ ^ 2 ∧
      ∃ ε ∈ Set.Ico 0 1, corrRatio β q = ε * (sMin A β q / ‖A‖ ^ 2) := by
  have hdiv := (div_nonneg (Real.sqrt_nonneg β) (Real.sqrt_nonneg _)).trans_lt hcond
  have hA : 0 < ‖A‖ ^ 2 := lt_of_le_of_ne' (sq_nonneg ‖A‖) fun h0 ↦ by simp [h0] at hdiv
  have hs := (div_pos_iff_of_pos_right hA).mp hdiv
  exact ⟨hs, hA, corrRatio β q * (‖A‖ ^ 2 / sMin A β q), ⟨by positivity,
    (mul_lt_mul_of_pos_right hcond (div_pos hA hs)).trans_eq
      (by rw [div_mul_div_cancel₀ hA.ne', div_self hs.ne'])⟩,
    by rw [mul_assoc, div_mul_div_cancel₀ hs.ne', div_self hA.ne', mul_one]⟩

private lemma denom_epsilon_pos {s M ε : ℝ} (hs : 0 < s) (hsM : s ≤ M) (hε : ε ∈ Set.Ico 0 1) :
    0 < M - ε * (2 - ε) * s := by
  linarith [show M - ε * (2 - ε) * s = (M - s) + (1 - ε) ^ 2 * s by ring,
    mul_pos (sq_pos_of_pos (sub_pos.mpr hε.2)) hs]

omit [Nonempty m] in
private lemma sqrt_mul_opNorm_div_eq (A : Matrix m n ℝ) {β q ε : ℝ} (hs : 0 < sMin A β q)
    (hε_eq : corrRatio β q = ε * (sMin A β q / ‖A‖ ^ 2)) :
    Real.sqrt β * ‖A‖ ^ 2 / Real.sqrt (1 - q - β) = ε * sMin A β q := by
  have hA_ne := (hs.trans_le (restrictedMinSingularValueSq_le_opNorm_sq A _)).ne'
  dsimp only [corrRatio] at hε_eq
  rw [div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv, hε_eq, mul_assoc, div_mul_cancel₀ _ hA_ne]

omit [Nonempty m] in
private lemma c1_eq_of_epsilon (A : Matrix m n ℝ) {β q ε : ℝ} (hs : 0 < sMin A β q)
    (hε_eq : corrRatio β q = ε * (sMin A β q / ‖A‖ ^ 2)) :
    quantileABKC1 A β q = 2 * (1 - ε) * sMin A β q / (q * (Fintype.card m : ℝ)) := by
  rw [quantileABKC1_def, show 2 * Real.sqrt β * ‖A‖ ^ 2 / (q * (Fintype.card m : ℝ) *
    Real.sqrt (1 - q - β)) = 2 * (Real.sqrt β * ‖A‖ ^ 2 / Real.sqrt (1 - q - β)) /
    (q * (Fintype.card m : ℝ)) by rw [div_mul_eq_div_div_swap]; ring,
    sqrt_mul_opNorm_div_eq A hs hε_eq]; dsimp only [sMin]; ring

omit [Nonempty m] in
private lemma c2_eq_of_epsilon (A : Matrix m n ℝ) {β q ε : ℝ} (hβ0 : 0 ≤ β) (hqβ : q < 1 - β)
    (hs : 0 < sMin A β q) (hε_eq : corrRatio β q = ε * (sMin A β q / ‖A‖ ^ 2)) :
    quantileABKC2Proof A β q = sMin A β q * (‖A‖ ^ 2 - ε * (2 - ε) * sMin A β q) /
      (q ^ 2 * (Fintype.card m : ℝ) ^ 2) := by
  set mR := (Fintype.card m : ℝ); have hprod := sqrt_mul_opNorm_div_eq A hs hε_eq
  have hsq : β * ‖A‖ ^ 4 / (1 - q - β) = ε ^ 2 * sMin A β q ^ 2 := by
    rw [← show (Real.sqrt β * ‖A‖ ^ 2 / Real.sqrt (1 - q - β)) ^ 2 = β * ‖A‖ ^ 4 / (1 - q - β) by
      rw [div_pow, mul_pow, Real.sq_sqrt hβ0, Real.sq_sqrt (by linarith)]; ring, hprod]; ring
  rw [quantileABKC2Proof_def, div_mul_eq_div_div_swap (β * ‖A‖ ^ 4), hsq,
    show 2 * Real.sqrt β * ‖A‖ ^ 2 * restrictedMinSingularValueSq A (q - β) /
      (q ^ 2 * mR ^ 2 * Real.sqrt (1 - q - β)) = 2 * (Real.sqrt β * ‖A‖ ^ 2 /
      Real.sqrt (1 - q - β)) * sMin A β q / (q ^ 2 * mR ^ 2) by
        dsimp only [sMin]; rw [div_mul_eq_div_div_swap]; ring, hprod]; dsimp only [sMin]; ring

/-- Positivity of `quantileABKC1 A β q` under the spectral condition of Theorem 1.8. -/
theorem quantileABKC1_pos (A : Matrix m n ℝ) {β q : ℝ} (hq0 : 0 < q) (hcond :
    Real.sqrt β / Real.sqrt (1 - q - β) < restrictedMinSingularValueSq A (q - β) / ‖A‖ ^ 2) :
    0 < quantileABKC1 A β q := by
  obtain ⟨hs, _, ε, hε, hε_eq⟩ := pos_and_exists_eps A hcond; rw [c1_eq_of_epsilon A hs hε_eq]
  exact div_pos (mul_pos (mul_pos zero_lt_two (sub_pos.mpr hε.2)) hs)
    (mul_pos hq0 (Nat.cast_pos.mpr Fintype.card_pos))

/-- Positivity of `quantileABKC2Proof A β q` under the spectral condition of Theorem 1.8. -/
theorem quantileABKC2Proof_pos (A : Matrix m n ℝ) {β q : ℝ} (hβ0 : 0 ≤ β) (hq0 : 0 < q)
    (hqβ : q < 1 - β) (hcond : Real.sqrt β / Real.sqrt (1 - q - β) <
      restrictedMinSingularValueSq A (q - β) / ‖A‖ ^ 2) : 0 < quantileABKC2Proof A β q := by
  obtain ⟨hs, _, ε, hε, hε_eq⟩ := pos_and_exists_eps A hcond
  have hm : (0 : ℝ) < Fintype.card m := Nat.cast_pos.mpr Fintype.card_pos
  rw [c2_eq_of_epsilon A hβ0 hqβ hs hε_eq]; exact div_pos
    (mul_pos hs (denom_epsilon_pos hs (restrictedMinSingularValueSq_le_opNorm_sq A _) hε))
    (by positivity)

/-- Positivity of `quantileABKC2Stmt A β q` under the spectral condition of Theorem 1.8. -/
theorem quantileABKC2Stmt_pos (A : Matrix m n ℝ) {β q : ℝ} (hβ0 : 0 ≤ β) (hq0 : 0 < q)
    (hqβ : q < 1 - β) (hcond : Real.sqrt β / Real.sqrt (1 - q - β) <
      restrictedMinSingularValueSq A (q - β) / ‖A‖ ^ 2) : 0 < quantileABKC2Stmt A β q := by
  exact (quantileABKC2Proof_pos A hβ0 hq0 hqβ hcond).trans_le
    (quantileABKC2Proof_le_quantileABKC2Stmt A (q := q) hβ0 (by linarith))

/-- Exact `ε`-parameterized optimal step-size formula (`\label{alpha}`). -/
theorem quantileABKOptAlphaProof_eq_of_epsilon (A : Matrix m n ℝ) {β q ε : ℝ} (hβ0 : 0 ≤ β)
    (hq0 : 0 < q) (hqβ : q < 1 - β) (hs : 0 < restrictedMinSingularValueSq A (q - β))
    (hε : ε ∈ Set.Ico 0 1) (hε_eq : Real.sqrt β / Real.sqrt (1 - q - β) =
      ε * (restrictedMinSingularValueSq A (q - β) / ‖A‖ ^ 2)) :
    let s := restrictedMinSingularValueSq A (q - β)
    quantileABKOptAlphaProof A β q =
      q * (Fintype.card m : ℝ) * (1 - ε) / (‖A‖ ^ 2 - ε * (2 - ε) * s) := by
  intro s; have hm_ne : (Fintype.card m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hden_ne := (denom_epsilon_pos hs (restrictedMinSingularValueSq_le_opNorm_sq A _) hε).ne'
  rw [quantileABKOptAlphaProof_def, c1_eq_of_epsilon A hs hε_eq, c2_eq_of_epsilon A hβ0 hqβ hs
    hε_eq]; dsimp only [s, sMin] at hden_ne ⊢; field_simp [hq0.ne', hm_ne, hs.ne', hden_ne]

private lemma optAlphaProof_div_eq_of_epsilon (A : Matrix m n ℝ) {β q ε : ℝ} (hβ0 : 0 ≤ β)
    (hq0 : 0 < q) (hqβ : q < 1 - β) (hs : 0 < sMin A β q) (hε : ε ∈ Set.Ico 0 1)
    (hε_eq : corrRatio β q = ε * (sMin A β q / ‖A‖ ^ 2)) :
    quantileABKOptAlphaProof A β q / (q * (Fintype.card m : ℝ)) =
      (1 - ε) / (‖A‖ ^ 2 - ε * (2 - ε) * sMin A β q) := by
  have hm : (0 : ℝ) < Fintype.card m := Nat.cast_pos.mpr Fintype.card_pos
  have hD := denom_epsilon_pos hs (restrictedMinSingularValueSq_le_opNorm_sq A _) hε
  rw [quantileABKOptAlphaProof_eq_of_epsilon A hβ0 hq0 hqβ hs hε hε_eq]
  dsimp only [sMin] at hD ⊢; field_simp [(mul_pos hq0 hm).ne', hD.ne']

private lemma rateProof_eq_of_epsilon (A : Matrix m n ℝ) {β q ε : ℝ} (hβ0 : 0 ≤ β) (hq0 : 0 < q)
    (hqβ : q < 1 - β) (hs : 0 < sMin A β q) (hε : ε ∈ Set.Ico 0 1)
    (hε_eq : corrRatio β q = ε * (sMin A β q / ‖A‖ ^ 2)) :
    1 - quantileABKC1 A β q ^ 2 / (4 * quantileABKC2Proof A β q) =
      1 - (1 - ε) ^ 2 * sMin A β q / (‖A‖ ^ 2 - ε * (2 - ε) * sMin A β q) := by
  have hm_ne : (Fintype.card m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hden_ne := (denom_epsilon_pos hs (restrictedMinSingularValueSq_le_opNorm_sq A _) hε).ne'
  rw [c1_eq_of_epsilon A hs hε_eq, c2_eq_of_epsilon A hβ0 hqβ hs hε_eq]
  field_simp [hq0.ne', hm_ne, hs.ne', hden_ne]; ring

private lemma rates_and_alphas (A : Matrix m n ℝ) {β q : ℝ} (hβ0 : 0 ≤ β) (hq0 : 0 < q)
    (hqβ : q < 1 - β) (hcond : corrRatio β q < sMin A β q / ‖A‖ ^ 2) :
    0 < quantileABKOptAlphaStmt A β q ∧
      quantileABKOptAlphaStmt A β q ≤ quantileABKOptAlphaProof A β q ∧
      1 - quantileABKC1 A β q ^ 2 / (4 * quantileABKC2Proof A β q) ∈ Set.Ico 0 1 ∧
      1 - quantileABKC1 A β q ^ 2 / (4 * quantileABKC2Stmt A β q) ∈ Set.Ico 0 1 := by
  have hc1 := quantileABKC1_pos A hq0 hcond; have hc2p := quantileABKC2Proof_pos A hβ0 hq0 hqβ hcond
  have hc2s := quantileABKC2Stmt_pos A hβ0 hq0 hqβ hcond
  obtain ⟨hs, _, ε, hε, hε_eq⟩ := pos_and_exists_eps A hcond
  have hsM := restrictedMinSingularValueSq_le_opNorm_sq A (q - β)
  have hden := denom_epsilon_pos hs hsM hε
  have hp_ico : 1 - quantileABKC1 A β q ^ 2 / (4 * quantileABKC2Proof A β q) ∈ Set.Ico 0 1 := by
    rw [rateProof_eq_of_epsilon A hβ0 hq0 hqβ hs hε hε_eq]
    exact ⟨by
        linarith [(div_le_one hden).mpr
          (by nlinarith : (1 - ε) ^ 2 * sMin A β q ≤ ‖A‖ ^ 2 - ε * (2 - ε) * sMin A β q)],
      by linarith [div_pos (mul_pos (sq_pos_of_pos (sub_pos.mpr hε.2)) hs) hden]⟩
  have hc2_le := quantileABKC2Proof_le_quantileABKC2Stmt A (q := q) hβ0 (by linarith)
  have hdiv_le := div_le_div_of_nonneg_left (sq_nonneg (quantileABKC1 A β q)) (by positivity)
    (mul_le_mul_of_nonneg_left hc2_le (by norm_num : (0 : ℝ) ≤ 4))
  rw [quantileABKOptAlphaStmt_def, quantileABKOptAlphaProof_def]
  exact ⟨div_pos hc1 (mul_pos zero_lt_two hc2s), div_le_div_of_nonneg_left hc1.le
    (mul_pos zero_lt_two hc2p) (mul_le_mul_of_nonneg_left hc2_le zero_le_two), hp_ico,
    ⟨by linarith [hp_ico.1],
      by linarith [div_pos (sq_pos_of_pos hc1) (mul_pos (by norm_num : (0 : ℝ) < 4) hc2s)]⟩⟩

/-- Spectral step-guard sufficiency for `ε`-parameterized step ratios whenever `2 * s ≤ M`. -/
theorem epsilon_step_guard_of_two_mul_le {s M ε : ℝ} (hs : 0 < s) (h2s : 2 * s ≤ M)
    (hε : ε ∈ Set.Ico 0 1) : ((1 - ε) / (M - ε * (2 - ε) * s)) * (M + s) ≤ 2 := by
  rw [div_mul_eq_mul_div, div_le_iff₀ (denom_epsilon_pos hs (by linarith) hε)]
  nlinarith [hε.1, hε.2, hs, h2s, sq_nonneg ε]

/-- Whenever `2 * s ≤ ‖A‖ ^ 2`, `quantileABKOptAlphaProof` satisfies the spectral step guard. -/
theorem optAlphaProof_step_guard_of_two_mul_le (A : Matrix m n ℝ) {β q : ℝ} (hβ0 : 0 ≤ β)
    (hq0 : 0 < q) (hqβ : q < 1 - β) (hcond : Real.sqrt β / Real.sqrt (1 - q - β) <
      restrictedMinSingularValueSq A (q - β) / ‖A‖ ^ 2)
    (h2s : 2 * restrictedMinSingularValueSq A (q - β) ≤ ‖A‖ ^ 2) :
    (quantileABKOptAlphaProof A β q / (q * (Fintype.card m : ℝ))) *
      (‖A‖ ^ 2 + restrictedMinSingularValueSq A (q - β)) ≤ 2 := by
  obtain ⟨hs, _, ε, hε, hε_eq⟩ := pos_and_exists_eps A hcond
  rw [optAlphaProof_div_eq_of_epsilon A hβ0 hq0 hqβ hs hε hε_eq]
  exact epsilon_step_guard_of_two_mul_le hs h2s hε

/-- **One-step `ε`-parameterized contraction** for arbitrary real `q ∈ (β, 1 - β)`. -/
theorem norm_quantileABKStepOfBlock_sub_sq_le_of_epsilon_step (A : Matrix m n ℝ) (b : m → ℝ)
    (x_star x : EuclideanSpace ℝ n) {β q s_lo M_hi ε ξ α : ℝ} {τ : Finset m}
    (hβ : corruptionRate A b x_star ≤ β) (hq0 : β < q) (hqβ : q < 1 - β)
    (hτ : IsQuantileBlock A b q x τ) (hs0 : 0 < s_lo)
    (hs : s_lo ≤ restrictedMinSingularValueSq A (q - β)) (hM : ‖A‖ ^ 2 ≤ M_hi)
    (hε : ε ∈ Set.Ico 0 1) (hε_le : Real.sqrt β / Real.sqrt (1 - q - β) ≤ ε * (s_lo / M_hi))
    (hξ : ξ ∈ Set.Ioo 0 2) (hα : α = ξ * (τ.card : ℝ) * ((1 - ε) / (M_hi - ε * (2 - ε) * s_lo)))
    (hguard : (ξ * ((1 - ε) / (M_hi - ε * (2 - ε) * s_lo))) * (M_hi + s_lo) ≤ 2) :
    ‖quantileABKStepOfBlock A b α τ x - x_star‖ ^ 2 ≤
      (1 - ξ * (2 - ξ) * ((1 - ε) ^ 2 * s_lo / (M_hi - ε * (2 - ε) * s_lo))) *
        ‖x - x_star‖ ^ 2 := by
  have hβ0 := (corruptionRate_nonneg A b x_star).trans hβ; have hq_pos := hβ0.trans_lt hq0
  have h1qβ : 0 < 1 - q - β := by linarith
  have hsM := (hs.trans (restrictedMinSingularValueSq_le_opNorm_sq A _)).trans hM
  have hM_pos := hs0.trans_le hsM; set rq := Real.sqrt (1 - q - β)
  set D := M_hi - ε * (2 - ε) * s_lo; have hD_pos : 0 < D := denom_epsilon_pos hs0 hsM hε
  set γ := ξ * ((1 - ε) / D)
  have hγ_pos : 0 < γ := mul_pos hξ.1 (div_pos (sub_pos.mpr hε.2) hD_pos)
  have hτ_pos := (mul_pos hq_pos (Nat.cast_pos.mpr Fintype.card_pos)).trans_le hτ.card_ge
  have hα_nn : 0 ≤ α := by
    rw [hα]; exact mul_nonneg (mul_nonneg hξ.1.le hτ_pos.le)
      (div_nonneg (sub_nonneg.mpr hε.2.le) hD_pos.le)
  have hγ_eq : α / (τ.card : ℝ) = γ := by
    rw [hα, mul_comm ξ _, mul_assoc, mul_div_cancel_left₀ _ hτ_pos.ne']
  refine (norm_quantileABKStepOfBlock_sub_sq_le_of_spectral_bounds A b x_star x hβ hq0 hqβ hτ
    hs0.le hs hM hα_nn (by rwa [hγ_eq])).trans ?_
  rw [show α / (τ.card : ℝ) = γ from hγ_eq]; refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  set u := Real.sqrt β * M_hi / rq; have hu_nn : 0 ≤ u := by positivity
  have hu_sq : β * M_hi ^ 2 / (1 - q - β) = u ^ 2 := by
    dsimp only [u, rq]; rw [div_pow, mul_pow, Real.sq_sqrt hβ0, Real.sq_sqrt h1qβ.le]
  have hu_le : u ≤ ε * s_lo := by
    have h1 := mul_le_mul_of_nonneg_right hε_le hM_pos.le
    rwa [div_mul_eq_mul_div, mul_assoc, div_mul_cancel₀ _ hM_pos.ne'] at h1
  let P (w : ℝ) := 1 - (2 * s_lo - 2 * w) * γ + (M_hi * s_lo - 2 * w * s_lo + w ^ 2) * γ ^ 2
  have hP_u : 1 - (2 * s_lo - 2 * Real.sqrt β * M_hi / rq) * γ + (M_hi * s_lo -
      2 * Real.sqrt β * M_hi * s_lo / rq + β * M_hi ^ 2 / (1 - q - β)) * γ ^ 2 = P u := by
    dsimp only [P, u]; rw [hu_sq]; ring
  have hP_sub : P (ε * s_lo) - P u = (ε * s_lo - u) *
      (2 * γ * (1 - γ * s_lo) + γ ^ 2 * (ε * s_lo + u)) := by dsimp only [P]; ring
  have hP_opt : P (ε * s_lo) = 1 - ξ * (2 - ξ) * ((1 - ε) ^ 2 * s_lo / D) := by
    dsimp only [P, γ]; field_simp [hD_pos.ne']; dsimp only [D]; ring
  linarith [show 0 ≤ P (ε * s_lo) - P u from hP_sub ▸ mul_nonneg (sub_nonneg.mpr hu_le)
    (add_nonneg (mul_nonneg (by positivity) (by nlinarith))
      (mul_nonneg (sq_nonneg γ) (by linarith [mul_nonneg hε.1 hs0.le, hu_nn])))]

/-- **Spectral-envelope `ε`-parameterized convergence for arbitrary real `q ∈ (β, 1 - β)`**. -/
theorem quantileABK_epsilon_convergence_of_spectral_bounds (A : Matrix m n ℝ) (b : m → ℝ)
    (x_star x₀ : EuclideanSpace ℝ n) {β q s_lo M_hi ε ξ α : ℝ} {x : ℕ → EuclideanSpace ℝ n}
    (hβ : corruptionRate A b x_star ≤ β) (hq0 : β < q) (hqβ : q < 1 - β) (hs0 : 0 < s_lo)
    (hs : s_lo ≤ restrictedMinSingularValueSq A (q - β)) (hM : ‖A‖ ^ 2 ≤ M_hi)
    (hε : ε ∈ Set.Ico 0 1) (hε_le : Real.sqrt β / Real.sqrt (1 - q - β) ≤ ε * (s_lo / M_hi))
    (hξ : ξ ∈ Set.Ioo 0 2) (hα : α = ξ * (Nat.ceil (q * (Fintype.card m : ℝ)) : ℝ) *
      ((1 - ε) / (M_hi - ε * (2 - ε) * s_lo)))
    (hguard : (ξ * ((1 - ε) / (M_hi - ε * (2 - ε) * s_lo))) * (M_hi + s_lo) ≤ 2)
    (hseq : IsQuantileABKSeq A b q α x₀ x) (k : ℕ) :
    ‖x k - x_star‖ ^ 2 ≤ (1 - ξ * (2 - ξ) * ((1 - ε) ^ 2 * s_lo /
      (M_hi - ε * (2 - ε) * s_lo))) ^ k * ‖x₀ - x_star‖ ^ 2 := by
  obtain ⟨hx0, hseq_step⟩ := isQuantileABKSeq_iff.mp hseq
  have hsM := (hs.trans (restrictedMinSingularValueSq_le_opNorm_sq A _)).trans hM
  set D := M_hi - ε * (2 - ε) * s_lo; have hD_pos : 0 < D := denom_epsilon_pos hs0 hsM hε
  set R := (1 - ε) ^ 2 * s_lo / D; have hR_le : R ≤ 1 := (div_le_one hD_pos).mpr (by nlinarith)
  have hR_nn : 0 ≤ R := div_nonneg (by positivity) hD_pos.le
  refine trajectory_pow_bound hx0 (by nlinarith [hξ.1, hξ.2, sq_nonneg (ξ - 1)]) (fun j ↦ ?_) k
  obtain ⟨τ, hτ, hstep⟩ := hseq_step j; rw [hstep]
  exact norm_quantileABKStepOfBlock_sub_sq_le_of_epsilon_step A b x_star (x j) hβ hq0 hqβ hτ hs0
    hs hM hε hε_le hξ (by rwa [(isQuantileBlock_iff.mp hτ).1]) hguard

/-- **Remark 3.4 polynomial rate identity and lower bound (`\label{approx_rate}`)**. -/
theorem quantileABK_suboptimal_step_rate (A : Matrix m n ℝ) {β q ξ : ℝ} (hβ0 : 0 ≤ β)
    (hq0 : 0 < q) (hqβ : q < 1 - β) (hcond : Real.sqrt β / Real.sqrt (1 - q - β) <
      restrictedMinSingularValueSq A (q - β) / ‖A‖ ^ 2) (hξ : ξ ∈ Set.Ioo 0 2) :
    let α := ξ * quantileABKOptAlphaProof A β q
    let R := quantileABKC1 A β q ^ 2 / (4 * quantileABKC2Proof A β q)
    1 - quantileABKC1 A β q * α + quantileABKC2Proof A β q * α ^ 2 = 1 - ξ * (2 - ξ) * R ∧
      1 - ξ * (2 - ξ) * R ≤ 1 - (ξ - ξ ^ 2 / 2) * R := by
  intro α R; have hc2 := quantileABKC2Proof_pos A hβ0 hq0 hqβ hcond
  have hR : 0 ≤ R := div_nonneg (sq_nonneg _) (by positivity)
  have hξ_le : ξ - ξ ^ 2 / 2 ≤ ξ * (2 - ξ) := by nlinarith [hξ.1, hξ.2]
  exact ⟨by dsimp only [α, R]; rw [quantileABKOptAlphaProof_def]; field_simp [hc2.ne']; ring,
    by linarith [mul_le_mul_of_nonneg_right hξ_le hR]⟩

/-- **Remark 3.4 (`\label{approx_rate}`)**: suboptimal step-size stability for `ξ ∈ Set.Ioo 0 2`. -/
theorem quantileABK_suboptimal_step_convergence (A : Matrix m n ℝ) (b : m → ℝ)
    (x_star x₀ : EuclideanSpace ℝ n) {β q ξ : ℝ} {x : ℕ → EuclideanSpace ℝ n}
    (hβ : corruptionRate A b x_star ≤ β) (hq0 : β < q) (hqβ : q < 1 - β)
    (hqm : (Nat.ceil (q * (Fintype.card m : ℝ)) : ℝ) = q * (Fintype.card m : ℝ))
    (hcond : Real.sqrt β / Real.sqrt (1 - q - β) <
      restrictedMinSingularValueSq A (q - β) / ‖A‖ ^ 2) (hξ : ξ ∈ Set.Ioo 0 2)
    (hguard : ((ξ * quantileABKOptAlphaProof A β q) / (q * (Fintype.card m : ℝ))) *
      (‖A‖ ^ 2 + restrictedMinSingularValueSq A (q - β)) ≤ 2)
    (hseq : IsQuantileABKSeq A b q (ξ * quantileABKOptAlphaProof A β q) x₀ x) (k : ℕ) :
    let R := quantileABKC1 A β q ^ 2 / (4 * quantileABKC2Proof A β q)
    ‖x k - x_star‖ ^ 2 ≤ (1 - ξ * (2 - ξ) * R) ^ k * ‖x₀ - x_star‖ ^ 2 ∧
      ‖x k - x_star‖ ^ 2 ≤ (1 - (ξ - ξ ^ 2 / 2) * R) ^ k * ‖x₀ - x_star‖ ^ 2 := by
  intro R; obtain ⟨hx0, hseq_step⟩ := isQuantileABKSeq_iff.mp hseq
  have hβ0 := (corruptionRate_nonneg A b x_star).trans hβ; have hq_pos := hβ0.trans_lt hq0
  obtain ⟨hαs, hα_le, hp_ico, _⟩ := rates_and_alphas A hβ0 hq_pos hqβ hcond
  obtain ⟨hpoly, hhalf⟩ := quantileABK_suboptimal_step_rate A hβ0 hq_pos hqβ hcond hξ
  have hR1 : R ≤ 1 := by dsimp only [R]; linarith [hp_ico.1]
  have hR0 : 0 ≤ R := div_nonneg (sq_nonneg _)
    (mul_nonneg (by norm_num) (quantileABKC2Proof_pos A hβ0 hq_pos hqβ hcond).le)
  have hρ0 : 0 ≤ 1 - ξ * (2 - ξ) * R := by nlinarith [hR0, hR1, hξ.1, hξ.2, sq_nonneg (ξ - 1)]
  have hexact : ‖x k - x_star‖ ^ 2 ≤ (1 - ξ * (2 - ξ) * R) ^ k * ‖x₀ - x_star‖ ^ 2 :=
    trajectory_pow_bound hx0 hρ0 (fun j ↦ by
      obtain ⟨τ, hτ, hstep⟩ := hseq_step j; rw [hstep]
      exact (norm_quantileABKStepOfBlock_sub_sq_le_proof A b x_star (x j) hβ hq0 hqβ hqm hτ
        (mul_nonneg hξ.1.le (hαs.le.trans hα_le)) hguard).trans_eq (by rw [hpoly])) k
  exact ⟨hexact, hexact.trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hρ0 hhalf k) (sq_nonneg _))⟩

/-- **Theorem 1.8 (`\label{thm:mainthm}`, derivation rate `quantileABKC2Proof`)**. -/
theorem quantileABK_main_convergence_proof (A : Matrix m n ℝ) (b : m → ℝ)
    (x_star x₀ : EuclideanSpace ℝ n) {β q : ℝ} {x : ℕ → EuclideanSpace ℝ n}
    (hβ : corruptionRate A b x_star ≤ β) (hq0 : β < q) (hqβ : q < 1 - β)
    (hqm : (Nat.ceil (q * (Fintype.card m : ℝ)) : ℝ) = q * (Fintype.card m : ℝ))
    (hcond : Real.sqrt β / Real.sqrt (1 - q - β) <
      restrictedMinSingularValueSq A (q - β) / ‖A‖ ^ 2)
    (hguard : (quantileABKOptAlphaProof A β q / (q * (Fintype.card m : ℝ))) *
      (‖A‖ ^ 2 + restrictedMinSingularValueSq A (q - β)) ≤ 2)
    (hseq : IsQuantileABKSeq A b q (quantileABKOptAlphaProof A β q) x₀ x) (k : ℕ) :
    ‖x k - x_star‖ ^ 2 ≤
      (1 - quantileABKC1 A β q ^ 2 / (4 * quantileABKC2Proof A β q)) ^ k * ‖x₀ - x_star‖ ^ 2 := by
  exact (quantileABK_suboptimal_step_convergence A b x_star x₀ hβ hq0 hqβ hqm hcond (ξ := 1)
    (by norm_num) (by simpa using hguard) (by simpa using hseq) k).1.trans_eq (by ring)

/-- **Theorem 1.8 (`\label{thm:mainthm}`, summary-statement rate `quantileABKC2Stmt`)**. -/
theorem quantileABK_main_convergence_stmt (A : Matrix m n ℝ) (b : m → ℝ)
    (x_star x₀ : EuclideanSpace ℝ n) {β q : ℝ} {x : ℕ → EuclideanSpace ℝ n}
    (hβ : corruptionRate A b x_star ≤ β) (hq0 : β < q) (hqβ : q < 1 - β)
    (hqm : (Nat.ceil (q * (Fintype.card m : ℝ)) : ℝ) = q * (Fintype.card m : ℝ))
    (hcond : Real.sqrt β / Real.sqrt (1 - q - β) <
      restrictedMinSingularValueSq A (q - β) / ‖A‖ ^ 2)
    (hguard : (quantileABKOptAlphaStmt A β q / (q * (Fintype.card m : ℝ))) *
      (‖A‖ ^ 2 + restrictedMinSingularValueSq A (q - β)) ≤ 2)
    (hseq : IsQuantileABKSeq A b q (quantileABKOptAlphaStmt A β q) x₀ x) (k : ℕ) :
    ‖x k - x_star‖ ^ 2 ≤
      (1 - quantileABKC1 A β q ^ 2 / (4 * quantileABKC2Stmt A β q)) ^ k * ‖x₀ - x_star‖ ^ 2 := by
  obtain ⟨hx0, hseq_step⟩ := isQuantileABKSeq_iff.mp hseq
  have hβ0 := (corruptionRate_nonneg A b x_star).trans hβ; have hq_pos := hβ0.trans_lt hq0
  obtain ⟨hαs_pos, _, _, hs_ico⟩ := rates_and_alphas A hβ0 hq_pos hqβ hcond
  refine trajectory_pow_bound hx0 hs_ico.1 (fun j ↦ ?_) k; obtain ⟨τ, hτ, hstep⟩ := hseq_step j
  rw [hstep]; refine (norm_quantileABKStepOfBlock_sub_sq_le_stmt A b x_star (x j) hβ hq0 hqβ hqm hτ
    hαs_pos.le hguard).trans_eq ?_
  congr 1; rw [quantileABKOptAlphaStmt_def]
  field_simp [(quantileABKC2Stmt_pos A hβ0 hq_pos hqβ hcond).ne']; ring

/-- Unconditional linear convergence of `quantileABKIter` under `2 * s ≤ ‖A‖ ^ 2`. -/
theorem quantileABKIter_main_convergence_of_two_mul_le [LinearOrder m] (A : Matrix m n ℝ)
    (b : m → ℝ) (x_star x₀ : EuclideanSpace ℝ n) {β q : ℝ} (hβ : corruptionRate A b x_star ≤ β)
    (hq0 : β < q) (hqβ : q < 1 - β)
    (hqm : (Nat.ceil (q * (Fintype.card m : ℝ)) : ℝ) = q * (Fintype.card m : ℝ))
    (hcond : Real.sqrt β / Real.sqrt (1 - q - β) <
      restrictedMinSingularValueSq A (q - β) / ‖A‖ ^ 2)
    (h2s : 2 * restrictedMinSingularValueSq A (q - β) ≤ ‖A‖ ^ 2) (k : ℕ) :
    let c₁ := quantileABKC1 A β q
    let e₀ := ‖x₀ - x_star‖ ^ 2
    ‖quantileABKIter A b q (quantileABKOptAlphaProof A β q) x₀ k - x_star‖ ^ 2 ≤
      (1 - c₁ ^ 2 / (4 * quantileABKC2Proof A β q)) ^ k * e₀ ∧
    ‖quantileABKIter A b q (quantileABKOptAlphaStmt A β q) x₀ k - x_star‖ ^ 2 ≤
      (1 - c₁ ^ 2 / (4 * quantileABKC2Stmt A β q)) ^ k * e₀ := by
  intro c₁ e₀; have hβ0 := (corruptionRate_nonneg A b x_star).trans hβ
  have hq_pos := hβ0.trans_lt hq0; have hq_mem : q ∈ Set.Ioc 0 1 := ⟨hq_pos, by linarith⟩
  have hm_pos : (0 : ℝ) < Fintype.card m := Nat.cast_pos.mpr Fintype.card_pos
  have hguard_p := optAlphaProof_step_guard_of_two_mul_le A hβ0 hq_pos hqβ hcond h2s
  exact ⟨quantileABK_main_convergence_proof A b x_star x₀ hβ hq0 hqβ hqm hcond hguard_p
      (isQuantileABKSeq_quantileABKIter A b hq_mem _ x₀) k,
    quantileABK_main_convergence_stmt A b x_star x₀ hβ hq0 hqβ hqm hcond
      ((mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (rates_and_alphas A hβ0 hq_pos hqβ hcond).2.1 (mul_nonneg hq_pos.le hm_pos.le))
        (add_nonneg (sq_nonneg _) (restrictedMinSingularValueSq_nonneg A _))).trans hguard_p)
      (isQuantileABKSeq_quantileABKIter A b hq_mem _ x₀) k⟩

/-- **Corollary 1.9 (`\label{cor:mainthmcor}`, `\label{alpha}`)**. -/
theorem quantileABK_epsilon_convergence (A : Matrix m n ℝ) (b : m → ℝ)
    (x_star x₀ : EuclideanSpace ℝ n) {β q ε : ℝ} {x : ℕ → EuclideanSpace ℝ n}
    (hβ : corruptionRate A b x_star ≤ β) (hq0 : β < q) (hqβ : q < 1 - β)
    (hqm : (Nat.ceil (q * (Fintype.card m : ℝ)) : ℝ) = q * (Fintype.card m : ℝ))
    (hs : 0 < restrictedMinSingularValueSq A (q - β)) (hε : ε ∈ Set.Ico 0 1)
    (hε_eq : Real.sqrt β / Real.sqrt (1 - q - β) =
      ε * (restrictedMinSingularValueSq A (q - β) / ‖A‖ ^ 2))
    (hguard : (quantileABKOptAlphaProof A β q / (q * (Fintype.card m : ℝ))) *
      (‖A‖ ^ 2 + restrictedMinSingularValueSq A (q - β)) ≤ 2)
    (hseq : IsQuantileABKSeq A b q (quantileABKOptAlphaProof A β q) x₀ x) (k : ℕ) :
    let s := restrictedMinSingularValueSq A (q - β)
    quantileABKOptAlphaProof A β q =
      q * (Fintype.card m : ℝ) * (1 - ε) / (‖A‖ ^ 2 - ε * (2 - ε) * s) ∧
        ‖x k - x_star‖ ^ 2 ≤ (1 - (1 - ε) ^ 2 * s / (‖A‖ ^ 2 - ε * (2 - ε) * s)) ^ k *
          ‖x₀ - x_star‖ ^ 2 := by
  intro s; have hβ0 := (corruptionRate_nonneg A b x_star).trans hβ; have hq_pos := hβ0.trans_lt hq0
  have hcond : Real.sqrt β / Real.sqrt (1 - q - β) < s / ‖A‖ ^ 2 := by
    rw [hε_eq]; exact mul_lt_of_lt_one_left
      (div_pos hs (hs.trans_le (restrictedMinSingularValueSq_le_opNorm_sq A _))) hε.2
  refine ⟨quantileABKOptAlphaProof_eq_of_epsilon A hβ0 hq_pos hqβ hs hε hε_eq, ?_⟩
  rw [← rateProof_eq_of_epsilon A hβ0 hq_pos hqβ hs hε hε_eq]
  exact quantileABK_main_convergence_proof A b x_star x₀ hβ hq0 hqβ hqm hcond hguard hseq k

/-- **Corollary 1.9 for arbitrary real `q ∈ (β, 1 - β)`** with `⌈q * |m|⌉₊`-scaled step size. -/
theorem quantileABK_epsilon_convergence_of_ceil_step (A : Matrix m n ℝ) (b : m → ℝ)
    (x_star x₀ : EuclideanSpace ℝ n) {β q ε α : ℝ} {x : ℕ → EuclideanSpace ℝ n}
    (hβ : corruptionRate A b x_star ≤ β) (hq0 : β < q) (hqβ : q < 1 - β)
    (hs : 0 < restrictedMinSingularValueSq A (q - β)) (hε : ε ∈ Set.Ico 0 1)
    (hε_le : Real.sqrt β / Real.sqrt (1 - q - β) ≤
      ε * (restrictedMinSingularValueSq A (q - β) / ‖A‖ ^ 2))
    (hα : α = (Nat.ceil (q * (Fintype.card m : ℝ)) : ℝ) *
      ((1 - ε) / (‖A‖ ^ 2 - ε * (2 - ε) * restrictedMinSingularValueSq A (q - β))))
    (hguard : ((1 - ε) / (‖A‖ ^ 2 - ε * (2 - ε) * restrictedMinSingularValueSq A (q - β))) *
      (‖A‖ ^ 2 + restrictedMinSingularValueSq A (q - β)) ≤ 2)
    (hseq : IsQuantileABKSeq A b q α x₀ x) (k : ℕ) :
    let s := restrictedMinSingularValueSq A (q - β)
    ‖x k - x_star‖ ^ 2 ≤
      (1 - (1 - ε) ^ 2 * s / (‖A‖ ^ 2 - ε * (2 - ε) * s)) ^ k * ‖x₀ - x_star‖ ^ 2 := by
  intro s; exact (quantileABK_epsilon_convergence_of_spectral_bounds A b x_star x₀ hβ hq0 hqβ hs
    le_rfl le_rfl hε hε_le (ξ := 1) (by norm_num) (by simpa using hα) (by simpa using hguard)
    hseq k).trans_eq (by dsimp only [s]; ring)

/-- **Clamped step-size linear convergence** without `q * |m| ∈ ℕ` or `2 * s ≤ ‖A‖ ^ 2`. -/
theorem quantileABK_clamped_convergence (A : Matrix m n ℝ) (b : m → ℝ)
    (x_star x₀ : EuclideanSpace ℝ n) {β q α : ℝ} {x : ℕ → EuclideanSpace ℝ n}
    (hβ : corruptionRate A b x_star ≤ β) (hq0 : β < q) (hqβ : q < 1 - β)
    (hcond : Real.sqrt β / Real.sqrt (1 - q - β) <
      restrictedMinSingularValueSq A (q - β) / ‖A‖ ^ 2)
    (hα : α = (Nat.ceil (q * (Fintype.card m : ℝ)) : ℝ) *
      min (quantileABKOptAlphaProof A β q / (q * (Fintype.card m : ℝ)))
        (2 / (‖A‖ ^ 2 + restrictedMinSingularValueSq A (q - β))))
    (hseq : IsQuantileABKSeq A b q α x₀ x) :
    ∃ ρ ∈ Set.Ico (0 : ℝ) 1, ∀ k : ℕ, ‖x k - x_star‖ ^ 2 ≤ ρ ^ k * ‖x₀ - x_star‖ ^ 2 := by
  have hβ0 := (corruptionRate_nonneg A b x_star).trans hβ; have hq_pos := hβ0.trans_lt hq0
  obtain ⟨hs, hA, ε, hε, hε_eq⟩ := pos_and_exists_eps A hcond
  set D := ‖A‖ ^ 2 - ε * (2 - ε) * sMin A β q
  have hD : 0 < D := denom_epsilon_pos hs (restrictedMinSingularValueSq_le_opNorm_sq A _) hε
  set γ_opt := (1 - ε) / D; have hγ_opt : 0 < γ_opt := div_pos (sub_pos.mpr hε.2) hD
  set ξ := min γ_opt (2 / (‖A‖ ^ 2 + sMin A β q)) / γ_opt
  have hξ : ξ ∈ Set.Ioo 0 2 := ⟨div_pos (lt_min hγ_opt (div_pos zero_lt_two (add_pos hA hs)))
    hγ_opt, ((div_le_one hγ_opt).mpr (min_le_left _ _)).trans_lt one_lt_two⟩
  have hguard : (ξ * γ_opt) * (‖A‖ ^ 2 + sMin A β q) ≤ 2 := by
    rw [div_mul_cancel₀ _ hγ_opt.ne']
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans_eq
      (div_mul_cancel₀ 2 (add_pos hA hs).ne')
  have hα' : α = ξ * (Nat.ceil (q * (Fintype.card m : ℝ)) : ℝ) * γ_opt := by
    rw [hα, optAlphaProof_div_eq_of_epsilon A hβ0 hq_pos hqβ hs hε hε_eq]
    change _ = (min γ_opt (2 / (‖A‖ ^ 2 + sMin A β q)) / γ_opt) * _ * γ_opt
    field_simp [hγ_opt.ne']; rfl
  set R := (1 - ε) ^ 2 * sMin A β q / D
  have hR_pos : 0 < R := div_pos (mul_pos (sq_pos_of_pos (sub_pos.mpr hε.2)) hs) hD
  have hR_le : R ≤ 1 := (div_le_one hD).mpr
    (by nlinarith [restrictedMinSingularValueSq_le_opNorm_sq A (q - β)])
  exact ⟨1 - ξ * (2 - ξ) * R, ⟨by nlinarith [hξ.1, hξ.2, sq_nonneg (ξ - 1)],
    by linarith [mul_pos (mul_pos hξ.1 (sub_pos.mpr hξ.2)) hR_pos]⟩,
    quantileABK_epsilon_convergence_of_spectral_bounds A b x_star x₀ hβ hq0 hqβ hs le_rfl le_rfl
      hε hε_eq.le hξ hα' hguard hseq⟩

/-- **Speedup factor remark (`arxiv_new.tex:790–792`)** for unit-row matrices. -/
theorem one_le_card_div_opNorm_sq_of_hasUnitNormRows {A : Matrix m n ℝ} (hA : A.HasUnitNormRows) :
    1 ≤ ‖A‖ ^ 2 ∧ ‖A‖ ^ 2 ≤ (Fintype.card m : ℝ) ∧ 1 ≤ (Fintype.card m : ℝ) / ‖A‖ ^ 2 := by
  let i₀ : m := Classical.arbitrary m; let v := A.rowLp i₀
  have hv : ‖v‖ = 1 := (hasUnitNormRows_iff.mp hA) i₀
  have h1_le : 1 ≤ ‖A‖ := (show ‖(A.toEuclideanLin v) i₀‖ = 1 by
    rw [A.toEuclideanLin_apply_eq_inner_rowLp, show A.rowLp i₀ = v from rfl,
      real_inner_self_eq_norm_sq, hv, one_pow, norm_one]).symm.trans_le
    ((PiLp.norm_apply_le (A.toEuclideanLin v) i₀).trans
      ((A.l2_opNorm_mulVec v).trans_eq (by rw [hv, mul_one])))
  have hsq_le := (pow_le_pow_left₀ (norm_nonneg A) A.opNorm_le_frobLp 2).trans_eq hA.frobLp_sq
  exact ⟨by nlinarith, hsq_le, (one_le_div (by nlinarith)).mpr hsq_le⟩
end MainAndEpsilon

/-! ### 3. Errata Counterexamples and Section 4.3 Separation -/

section AxisBlockHelpers
private lemma isQuantileBlock_eq_of_strict_sep {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {q : ℝ} {x : EuclideanSpace ℝ n} {τ S : Finset m}
    (hτ : IsQuantileBlock A b q x τ) (hcard : S.card = τ.card)
    (hsep : ∀ i ∈ S, ∀ j ∉ S, absResidual A b x i < absResidual A b x j) : τ = S := by
  classical
  refine (Finset.eq_of_subset_of_card_le ?_ hcard.ge).symm; intro i hi; by_contra hni
  obtain ⟨j, hjτ, hjS⟩ := Finset.not_subset.mp
    (fun hsub ↦ hni ((Finset.eq_of_subset_of_card_le hsub hcard.le) ▸ hi))
  exact (hsep i hi j hjS).not_ge (((isQuantileBlock_iff.mp hτ).2.1 j hjτ).trans
    (not_lt.mp fun hlt ↦ hni ((isQuantileBlock_iff.mp hτ).2.2 i hlt)))

private def finLt (N p : ℕ) : Finset (Fin N) := Finset.univ.filter fun i ↦ i.1 < p
private lemma card_finLt {N p : ℕ} (hp : p ≤ N) : (finLt N p).card = p := by
  have heq : finLt N p = Finset.univ.map ⟨fun j : Fin p ↦ ⟨j.1, j.2.trans_le hp⟩,
      fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩ := by
    ext i; simp only [finLt, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.2⟩
  rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
private lemma card_filter_not_lt (p : ℕ) :
    (Finset.univ.filter fun i : Fin (2 * p) ↦ ¬ i.1 < p).card = p := by
  have h := (Finset.univ : Finset (Fin (2 * p))).card_filter_add_card_filter_not (fun i ↦ i.1 < p)
  rw [Finset.card_univ, Fintype.card_fin, show (Finset.univ.filter fun i : Fin (2 * p) ↦ i.1 < p) =
    finLt (2 * p) p from rfl, card_finLt (by omega)] at h; omega

private def axisBlockMatrix (p : ℕ) : Matrix (Fin (2 * p)) (Fin 2) ℝ :=
  fun i j ↦ if i.1 < p then (if j = 0 then 1 else 0) else (if j = 1 then 1 else 0)
private lemma axisBlockMatrix_rowLp {p : ℕ} (i : Fin (2 * p)) : (axisBlockMatrix p).rowLp i =
    if i.1 < p then EuclideanSpace.single 0 1 else EuclideanSpace.single 1 1 := by
  apply WithLp.ofLp_injective 2; ext j
  by_cases hi : i.1 < p <;> fin_cases j <;> simp [axisBlockMatrix, hi]
private lemma inner_axisBlockMatrix_rowLp {p : ℕ} (i : Fin (2 * p)) (v : EuclideanSpace ℝ (Fin 2)) :
    ⟪(axisBlockMatrix p).rowLp i, v⟫_ℝ = if i.1 < p then v 0 else v 1 := by
  rw [axisBlockMatrix_rowLp]; split_ifs <;> simp [EuclideanSpace.inner_single_left]
private lemma absResidual_axisBlock {p : ℕ} (b : Fin (2 * p) → ℝ) (y : EuclideanSpace ℝ (Fin 2))
    (i : Fin (2 * p)) :
    absResidual (axisBlockMatrix p) b y i = |(if i.1 < p then y 0 else y 1) - b i| := by
  rw [absResidual_apply, inner_axisBlockMatrix_rowLp]
private lemma hasUnitNormRows_axisBlockMatrix (p : ℕ) : (axisBlockMatrix p).HasUnitNormRows := by
  rw [hasUnitNormRows_iff]; intro i; rw [axisBlockMatrix_rowLp]
  have horth := EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)
  split_ifs <;> [exact horth.1 0; exact horth.1 1]
private lemma corruptionRate_axisBlock {p r : ℕ} {β : ℝ} (hr : r ≤ 2 * p) {c : ℝ} (hc : c ≠ 0)
    (hβ : (r : ℝ) / ((2 * p : ℕ) : ℝ) = β) :
    corruptionRate (axisBlockMatrix p) (fun i : Fin (2 * p) ↦ if i.1 < r then c else 0) 0 = β := by
  have hset : corruptedRows (axisBlockMatrix p) (fun i ↦ if i.1 < r then c else 0) 0 =
      finLt (2 * p) r := by
    ext i; simp only [mem_corruptedRows_iff, inner_zero_right, finLt, Finset.mem_filter,
      Finset.mem_univ, true_and]; by_cases hi : i.1 < r <;> simp [hi, hc]
  rw [corruptionRate_def, hset, card_finLt hr, Fintype.card_fin, hβ]
private lemma sqrt_ratio_eq {β r : ℝ} (hβ : 0 < β) (hr : 0 ≤ r) :
    Real.sqrt β / Real.sqrt (r * β) = 1 / Real.sqrt r := by
  rw [Real.sqrt_mul hr, div_mul_eq_div_div_swap, div_self (Real.sqrt_pos.mpr hβ).ne']
private lemma norm_finsetRowSubmatrix_axisBlockMatrix_sq {p : ℕ} (τ : Finset (Fin (2 * p)))
    (v : EuclideanSpace ℝ (Fin 2)) :
    ‖((axisBlockMatrix p).finsetRowSubmatrix τ).toEuclideanLin v‖ ^ 2 =
      ((τ.filter fun i ↦ i.1 < p).card : ℝ) * (v 0) ^ 2 +
        ((τ.filter fun i ↦ ¬ i.1 < p).card : ℝ) * (v 1) ^ 2 := by
  rw [(axisBlockMatrix p).norm_finsetRowSubmatrix_toEuclideanLin_sq τ v,
    ← Finset.sum_filter_add_sum_filter_not τ (fun i ↦ i.1 < p)]
  congr 1 <;> refine (Finset.sum_congr rfl fun i hi ↦ ?_).trans
      (by rw [Finset.sum_const, nsmul_eq_mul]) <;>
    { have hi' := (Finset.mem_filter.mp hi).2; rw [inner_axisBlockMatrix_rowLp]; simp [hi'] }
private lemma norm_axisBlockMatrix_toEuclideanLin_sq (p : ℕ) (v : EuclideanSpace ℝ (Fin 2)) :
    ‖(axisBlockMatrix p).toEuclideanLin v‖ ^ 2 = (p : ℝ) * ‖v‖ ^ 2 := by
  rw [show ‖(axisBlockMatrix p).toEuclideanLin v‖ ^ 2 =
      ‖((axisBlockMatrix p).finsetRowSubmatrix Finset.univ).toEuclideanLin v‖ ^ 2 by
    rw [EuclideanSpace.norm_sq_eq, norm_finsetRowSubmatrix_toEuclideanLin_sq]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [toEuclideanLin_apply_eq_inner_rowLp, Real.norm_eq_abs, sq_abs],
    norm_finsetRowSubmatrix_axisBlockMatrix_sq,
    show (Finset.univ.filter fun i : Fin (2 * p) ↦ i.1 < p) = finLt (2 * p) p from rfl,
    card_finLt (by omega), card_filter_not_lt p, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]; ring
private lemma mulVec_injective_axisBlockMatrix {p : ℕ} (hp : 0 < p) :
    Function.Injective (axisBlockMatrix p).mulVec := by
  intro u w huw; let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (u - w)
  have hsq := norm_axisBlockMatrix_toEuclideanLin_sq p v
  rw [show (axisBlockMatrix p).toEuclideanLin v = 0 from WithLp.ofLp_injective 2 (by
    change (axisBlockMatrix p) *ᵥ (u - w) = 0; rw [Matrix.mulVec_sub, huw, sub_self]),
    norm_zero, zero_pow two_ne_zero] at hsq
  exact sub_eq_zero.mp (congrArg WithLp.ofLp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((mul_eq_zero.mp hsq.symm).resolve_left (Nat.cast_pos.mpr hp).ne'))))
private lemma opNorm_sq_axisBlockMatrix (p : ℕ) : ‖axisBlockMatrix p‖ ^ 2 = (p : ℝ) := by
  have hv := norm_axisBlockMatrix_toEuclideanLin_sq p
    ((axisBlockMatrix p).toEuclideanLin.rightSingularBasis ⟨0, by simp⟩)
  rw [LinearMap.norm_apply_rightSingularBasis, OrthonormalBasis.norm_eq_one, one_pow, mul_one] at hv
  rwa [Matrix.l2_opNorm_eq_singularValues_zero]
private lemma restrictedMinSingularValueSq_axisBlockMatrix {p k : ℕ} {δ : ℝ} (hp : 0 < p)
    (hkp : k ≤ p) (hδ : δ = ((p + k : ℕ) : ℝ) / ((2 * p : ℕ) : ℝ)) :
    restrictedMinSingularValueSq (axisBlockMatrix p) δ = (k : ℝ) := by
  subst hδ; set δ : ℝ := ((p + k : ℕ) : ℝ) / ((2 * p : ℕ) : ℝ)
  have h2p_pos : (0 : ℝ) < (2 * p : ℕ) := Nat.cast_pos.mpr (by omega)
  have hδ1 : δ ≤ 1 := (div_le_one h2p_pos).mpr (by exact_mod_cast (by omega : p + k ≤ 2 * p))
  refine le_antisymm ?_ ?_
  · let τw := finLt (2 * p) (p + k)
    have hτw_ge : δ * (Fintype.card (Fin (2 * p)) : ℝ) ≤ (τw.card : ℝ) := by
      rw [Fintype.card_fin, card_finLt (by omega)]; dsimp [δ]; rw [div_mul_cancel₀ _ h2p_pos.ne']
    have hpart := τw.card_filter_add_card_filter_not (fun i ↦ i.1 < p)
    rw [show τw.filter (fun i ↦ i.1 < p) = finLt (2 * p) p by ext i; simp [τw, finLt]; omega,
      card_finLt (by omega), card_finLt (by omega)] at hpart
    have hle := ((axisBlockMatrix p).finsetRowSubmatrix τw).sq_minSingularValue_mul_norm_sq_le
      (EuclideanSpace.single 1 1)
    rw [(EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 1, one_pow, mul_one,
      norm_finsetRowSubmatrix_axisBlockMatrix_sq,
      show (τw.filter fun i ↦ ¬ i.1 < p).card = k by omega] at hle
    exact (restrictedMinSingularValueSq_le_of_card_ge _ hτw_ge).trans (by simpa using hle)
  · rw [le_restrictedMinSingularValueSq_iff (axisBlockMatrix p) hδ1]; intro τ hτ
    have hcard_ge : p + k ≤ τ.card := by
      rw [Fintype.card_fin] at hτ
      exact_mod_cast (by dsimp only [δ] at hτ; rwa [div_mul_cancel₀ _ h2p_pos.ne'] at hτ :
        ((p + k : ℕ) : ℝ) ≤ (τ.card : ℝ))
    have hpart := τ.card_filter_add_card_filter_not (fun i ↦ i.1 < p)
    have hsub (P : Fin (2 * p) → Prop) [DecidablePred P] :
        (τ.filter P).card ≤ (Finset.univ.filter P).card :=
      Finset.card_le_card (Finset.filter_subset_filter P (Finset.subset_univ τ))
    have h0_le := (hsub fun i ↦ i.1 < p).trans_eq (card_finLt (by omega))
    have h1_le := (hsub fun i ↦ ¬ i.1 < p).trans_eq (card_filter_not_lt p)
    have hk0 : (k : ℝ) ≤ ((τ.filter fun i ↦ i.1 < p).card : ℝ) := by exact_mod_cast (by omega)
    have hk1 : (k : ℝ) ≤ ((τ.filter fun i ↦ ¬ i.1 < p).card : ℝ) := by exact_mod_cast (by omega)
    let v := ((axisBlockMatrix p).finsetRowSubmatrix τ).toEuclideanLin.rightSingularBasis
      ⟨Fintype.card (Fin 2) - 1, by rw [finrank_euclideanSpace]; decide⟩
    have hv : (k : ℝ) * ‖v‖ ^ 2 ≤
        ‖((axisBlockMatrix p).finsetRowSubmatrix τ).toEuclideanLin v‖ ^ 2 := by
      rw [norm_finsetRowSubmatrix_axisBlockMatrix_sq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]; nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    rw [LinearMap.norm_apply_rightSingularBasis, OrthonormalBasis.norm_eq_one,
      one_pow, mul_one] at hv
    rwa [Matrix.minSingularValue_def]
end AxisBlockHelpers

/-- **Erratum counterexample 1 (`\label{alg:QBRK}` strict `< Q_q(x)` stalling)**. -/
theorem not_quantileABKStrictIter_convergence :
    ∃ (A : Matrix (Fin 4) (Fin 2) ℝ) (b : Fin 4 → ℝ) (x_star x₀ : EuclideanSpace ℝ (Fin 2))
      (β q : ℝ), A.HasUnitNormRows ∧ Function.Injective A.mulVec ∧
      corruptionRate A b x_star ≤ β ∧ β < q ∧ q < 1 - β ∧
      (Nat.ceil (q * (Fintype.card (Fin 4) : ℝ)) : ℝ) = q * (Fintype.card (Fin 4) : ℝ) ∧
      Real.sqrt β / Real.sqrt (1 - q - β) < restrictedMinSingularValueSq A (q - β) / ‖A‖ ^ 2 ∧
      2 * restrictedMinSingularValueSq A (q - β) ≤ ‖A‖ ^ 2 ∧ strictQuantileBlock A b q x₀ = ∅ ∧
      ∀ (α : ℝ) (k : ℕ), 1 ≤ k →
        (1 - quantileABKC1 A β q ^ 2 / (4 * quantileABKC2Stmt A β q)) ^ k * ‖x₀ - x_star‖ ^ 2 <
          ‖quantileABKStrictIter A b q α x₀ k - x_star‖ ^ 2 := by
  set A : Matrix (Fin 4) (Fin 2) ℝ := axisBlockMatrix 2
  set x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  have hnormA : ‖A‖ ^ 2 = 2 := opNorm_sq_axisBlockMatrix 2
  have hs := restrictedMinSingularValueSq_axisBlockMatrix (p := 2) (k := 1) (δ := 3 / 4)
    (by omega) (by omega) (by norm_num)
  have hcorr : corruptionRate A 0 0 = 0 := by
    simp [corruptionRate_def, show corruptedRows A 0 0 = ∅ by ext; simp]
  have hcond : Real.sqrt 0 / Real.sqrt (1 - 3 / 4 - 0) <
      restrictedMinSingularValueSq A (3 / 4 - 0) / ‖A‖ ^ 2 := by
    rw [sub_zero, sub_zero, hs, hnormA]; norm_num
  have hres (i : Fin 4) : absResidual A 0 x₀ i = 1 := by
    dsimp only [A]; rw [absResidual_axisBlock]; split_ifs <;> simp [x₀]
  have hstrict : strictQuantileBlock A 0 (3 / 4) x₀ = ∅ := by
    have hQ : residualQuantile A 0 (3 / 4) x₀ = 1 := by
      rw [residualQuantile_def, subresidualQuantile_eq_iff (absResidual A 0 x₀) Finset.univ_nonempty
        (by norm_num) (by norm_num)]; simp_rw [hres]; norm_num
    ext i; rw [mem_strictQuantileBlock_iff, hres i, hQ]; simp
  refine ⟨A, 0, 0, x₀, 0, 3 / 4, hasUnitNormRows_axisBlockMatrix 2,
    mulVec_injective_axisBlockMatrix (by omega), hcorr.le, by norm_num, by norm_num, by norm_num,
    hcond, by rw [sub_zero, hs, hnormA]; norm_num, hstrict, fun α k hk ↦ ?_⟩
  have hiter : ∀ j : ℕ, quantileABKStrictIter A 0 (3 / 4) α x₀ j = x₀ :=
    Nat.rec (quantileABKStrictIter_zero A 0 (3 / 4) α x₀) fun j ih ↦ by
      rw [quantileABKStrictIter_succ, ih, quantileABKStrictStep_def, hstrict,
        quantileABKStepOfBlock_empty]
  have hx₀_sq : ‖x₀ - 0‖ ^ 2 = 2 := by
    simp only [sub_zero, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, x₀]; norm_num
  obtain ⟨_, _, _, hs_ico⟩ := rates_and_alphas A (β := 0) (q := 3 / 4) le_rfl (by norm_num)
    (by norm_num) hcond
  rw [hiter k, hx₀_sq]; linarith [pow_lt_one₀ hs_ico.1 hs_ico.2 (by omega : k ≠ 0)]

/-- **Erratum counterexample 2 (`\label{alpha}` overshoot when `2 * s > ‖A‖ ^ 2`)**. -/
theorem not_quantileABK_unclamped_optAlpha_convergence :
    ∃ (A : Matrix (Fin 140) (Fin 2) ℝ) (b : Fin 140 → ℝ) (x_star x₀ : EuclideanSpace ℝ (Fin 2))
      (β q ε : ℝ), A.HasUnitNormRows ∧ Function.Injective A.mulVec ∧
      corruptionRate A b x_star = β ∧ β < q ∧ q < 1 - β ∧
      (Nat.ceil (q * (Fintype.card (Fin 140) : ℝ)) : ℝ) = q * (Fintype.card (Fin 140) : ℝ) ∧
      0 < restrictedMinSingularValueSq A (q - β) ∧ ε ∈ Set.Ico 0 1 ∧
      Real.sqrt β / Real.sqrt (1 - q - β) =
        ε * (restrictedMinSingularValueSq A (q - β) / ‖A‖ ^ 2) ∧
      ∀ x : ℕ → EuclideanSpace ℝ (Fin 2),
        IsQuantileABKSeq A b q (quantileABKOptAlphaProof A β q) x₀ x →
          ‖x₀ - x_star‖ ^ 2 < ‖x 1 - x_star‖ ^ 2 := by
  set A : Matrix (Fin 140) (Fin 2) ℝ := axisBlockMatrix 70
  set b : Fin 140 → ℝ := fun i ↦ if i.1 < 1 then 100 else 0
  set x₀ := EuclideanSpace.single (𝕜 := ℝ) (1 : Fin 2) 1
  let β : ℝ := 1 / 140; let q : ℝ := 137 / 140; let ε : ℝ := 35 * Real.sqrt 2 / 66
  have hnormA : ‖A‖ ^ 2 = 70 := opNorm_sq_axisBlockMatrix 70
  have hs : restrictedMinSingularValueSq A (q - β) = 66 := by
    simpa using restrictedMinSingularValueSq_axisBlockMatrix (p := 70) (k := 66) (δ := q - β)
      (by omega) (by omega) (by norm_num [q, β])
  have hcorr := corruptionRate_axisBlock (p := 70) (r := 1) (β := β) (c := 100)
    (by omega) (by norm_num) (by norm_num [β])
  have hε_mem : ε ∈ Set.Ico 0 1 := ⟨by positivity, (div_lt_one (by norm_num)).mpr
    ((sq_lt_sq₀ (by positivity) (by norm_num)).mp
      (by rw [mul_pow, Real.sq_sqrt zero_le_two]; norm_num))⟩
  have hε_eq : Real.sqrt β / Real.sqrt (1 - q - β) =
      ε * (restrictedMinSingularValueSq A (q - β) / ‖A‖ ^ 2) := by
    rw [show 1 - q - β = 2 * β by norm_num [q, β], sqrt_ratio_eq (by norm_num [β]) zero_le_two,
      hs, hnormA]; dsimp only [ε]; field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne']
    nlinarith [Real.mul_self_sqrt zero_le_two]
  set α_opt := quantileABKOptAlphaProof A β q
  refine ⟨A, b, 0, x₀, β, q, ε, hasUnitNormRows_axisBlockMatrix 70,
    mulVec_injective_axisBlockMatrix (by omega), hcorr, by norm_num [β, q], by norm_num [β, q],
    by norm_num [q], by rw [hs]; norm_num, hε_mem, hε_eq, fun x hseq ↦ ?_⟩
  obtain ⟨hx0, hseq_step⟩ := isQuantileABKSeq_iff.mp hseq
  obtain ⟨τ, hτ, hstep1⟩ := hseq_step 0; rw [hx0] at hτ hstep1
  obtain ⟨hτ_card, hτ_le, hτ_lt⟩ := isQuantileBlock_iff.mp hτ
  have hτ_card_eq : τ.card = 137 := by norm_num [q] at hτ_card; exact hτ_card
  have hn1 (i : Fin 140) (hi : i ∈ τ) : ¬ i.1 < 1 := fun h1 ↦ by
    have ⟨j, hj⟩ : ∃ j : Fin 140, j ∉ τ := by
      by_contra! hall
      have hc : τ.card = 140 := by
        rw [Finset.eq_univ_iff_forall.mpr hall, Finset.card_univ, Fintype.card_fin]
      omega
    have hj1 : ¬ j.1 < 1 := fun hj0 ↦ hj ((Fin.ext (by omega) : j = i) ▸ hi)
    have hlt : absResidual A b x₀ j < absResidual A b x₀ i := by
      dsimp only [A, b]; rw [absResidual_axisBlock, absResidual_axisBlock]
      by_cases hj70 : j.1 < 70 <;> simp [h1, show i.1 < 70 by omega, hj1, hj70, x₀]
    exact hj (hτ_lt j (hlt.trans_le (hτ_le i hi)))
  have hlo_le : (τ.filter fun i ↦ i.1 < 70).card ≤ 69 :=
    (Finset.card_le_card (t := Finset.univ.filter fun i : Fin 140 ↦ i.1 < 70 ∧ ¬ i.1 < 1) fun i
      hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2,
        hn1 i (Finset.mem_filter.mp hi).1⟩).trans_eq (by decide)
  let k := (τ.filter fun i ↦ ¬ i.1 < 70).card
  have hk_ge : (68 : ℝ) ≤ (k : ℝ) := by
    have hp := τ.card_filter_add_card_filter_not (fun i ↦ i.1 < 70)
    exact_mod_cast (by omega : 68 ≤ k)
  set γ := α_opt / 137
  have hstep_vec : quantileABKStepOfBlock A b α_opt τ x₀ = (1 - (k : ℝ) * γ) • x₀ := by
    have hterm (i : Fin 140) (hi : i ∈ τ) :
        (⟪A.rowLp i, x₀⟫_ℝ - b i) • A.rowLp i = if ¬ i.1 < 70 then x₀ else 0 := by
      dsimp only [A, b]; rw [axisBlockMatrix_rowLp]
      by_cases h70 : i.1 < 70 <;> simp [h70, hn1 i hi, x₀, EuclideanSpace.inner_single_left]
    rw [quantileABKStepOfBlock_def, hτ_card_eq, Nat.cast_ofNat, Finset.sum_congr rfl hterm,
      Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul, sub_smul, one_smul]; dsimp only [γ, k]; ring_nf
  have hγ_eq : γ = (1 - ε) / (70 - ε * (2 - ε) * 66) := by
    have h := optAlphaProof_div_eq_of_epsilon A (by norm_num [β]) (by norm_num [q])
      (by norm_num [β, q]) (by dsimp [sMin]; rw [hs]; norm_num) hε_mem hε_eq
    rw [Fintype.card_fin, Nat.cast_ofNat, show q * (140 : ℝ) = 137 by norm_num [q],
      show sMin A β q = 66 from hs, hnormA] at h; exact h
  have hden_pos := denom_epsilon_pos (s := 66) (M := 70) (by norm_num) (by norm_num) hε_mem
  have hγ_pos : 0 < γ := by rw [hγ_eq]; exact div_pos (sub_pos.mpr hε_mem.2) hden_pos
  have h68γ : 2 < 68 * γ := by
    rw [hγ_eq, mul_div_assoc', lt_div_iff₀ hden_pos]
    have hε_sq : ε ^ 2 = 1225 / 2178 := by
      dsimp only [ε]; rw [div_pow, mul_pow, Real.sq_sqrt zero_le_two]; norm_num
    have hsqrt2_gt : (2413 : ℝ) < 1715 * Real.sqrt 2 := (sq_lt_sq₀ (by norm_num) (by positivity)).mp
      (by rw [mul_pow, Real.sq_sqrt zero_le_two]; norm_num)
    nlinarith [show ε = 35 * Real.sqrt 2 / 66 from rfl, hε_sq, hsqrt2_gt]
  have hx₀_norm : ‖x₀‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 1
  rw [hstep1, hstep_vec]
  simp only [sub_zero, norm_smul, Real.norm_eq_abs, hx₀_norm, mul_one, one_pow, sq_abs]
  nlinarith [mul_le_mul_of_nonneg_right hk_ge hγ_pos.le]

/-- **Consistent-block hyperplane preservation (`\label{s:proj_vs_adv}`, `arxiv_new.tex:1046`)**. -/
theorem inner_projectiveBlockStep_eq_of_consistent {m n : Type*} [DecidableEq m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) (b : m → ℝ) (τ : Finset m) (x : EuclideanSpace ℝ n)
    (hcons : ∃ z : EuclideanSpace ℝ n, ∀ i ∈ τ, ⟪A.rowLp i, z⟫_ℝ = b i) :
    ∀ i ∈ τ, ⟪A.rowLp i, projectiveBlockStep A b τ x⟫_ℝ = b i := by
  obtain ⟨z, hz⟩ := hcons; set B := A.finsetRowSubmatrix τ
  set bτ : EuclideanSpace ℝ ↥τ := WithLp.toLp 2 (fun i : ↥τ ↦ b i.1)
  have hbτ : bτ = B.toEuclideanLin z := WithLp.ofLp_injective 2 (funext fun i ↦ by
    change b i.1 = (B.toEuclideanLin z) i
    rw [B.toEuclideanLin_apply_eq_inner_rowLp, A.rowLp_finsetRowSubmatrix, hz i.1 i.2])
  have hBeq : B.toEuclideanLin (projectiveBlockStep A b τ x) = bτ := by
    rw [projectiveBlockStep_def, map_add]
    change B.toEuclideanLin x + B.toEuclideanLin (B.pinv.toEuclideanLin (bτ - B.toEuclideanLin x)) =
      bτ
    rw [hbτ, ← map_sub, show B.toEuclideanLin (B.pinv.toEuclideanLin (B.toEuclideanLin (z - x))) =
      B.toEuclideanLin (z - x) by simp only [toEuclideanLin, ← LinearMap.comp_apply,
        ← toLpLin_mul_same, ← Matrix.mul_assoc, Matrix.mul_pinv_mul_self], map_sub, add_sub_cancel]
  intro i hi
  simpa only [B, bτ, Matrix.toEuclideanLin_apply_eq_inner_rowLp, Matrix.rowLp_finsetRowSubmatrix]
    using congrArg (fun w : EuclideanSpace ℝ ↥τ ↦ w ⟨i, hi⟩) hBeq

/-- **Section 4.3 (`\label{s:proj_vs_adv}`, `\label{alg:QPBK}`)**: on a single `100 × 2` full-rank
unit-row sparsely corrupted linear system (`β = 1 / 50`), every `QuantilePBK` trajectory from `x₀`
stays trapped on `{y | ⟪A.rowLp 0, y⟫_ℝ = 10}` with `10 ≤ ‖x k - x_star‖`, whereas every
`QuantileABK` trajectory converges geometrically to `x_star` from every initial vector `y₀`. -/
theorem quantilePBK_fails_while_quantileABK_converges :
    ∃ (A : Matrix (Fin 100) (Fin 2) ℝ) (b : Fin 100 → ℝ) (x_star x₀ : EuclideanSpace ℝ (Fin 2)),
      A.HasUnitNormRows ∧ Function.Injective A.mulVec ∧ corruptionRate A b x_star = 1 / 50 ∧
      (∀ x : ℕ → EuclideanSpace ℝ (Fin 2), IsQuantilePBKSeq A b (52 / 100) x₀ x →
        ∀ k : ℕ, ⟪A.rowLp 0, x k⟫_ℝ = b 0 ∧ 10 ≤ ‖x k - x_star‖) ∧
      (∃ ρ ∈ Set.Ico (0 : ℝ) 1, ∀ (y₀ : EuclideanSpace ℝ (Fin 2))
        (x : ℕ → EuclideanSpace ℝ (Fin 2)),
        IsQuantileABKSeq A b (72 / 100) (quantileABKOptAlphaProof A (1 / 50) (72 / 100)) y₀ x →
          ∀ k : ℕ, ‖x k - x_star‖ ^ 2 ≤ ρ ^ k * ‖y₀ - x_star‖ ^ 2) := by
  set A : Matrix (Fin 100) (Fin 2) ℝ := axisBlockMatrix 50
  set b : Fin 100 → ℝ := fun i ↦ if i.1 < 2 then 10 else 0
  set x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![10, 0]
  have hnormA : ‖A‖ ^ 2 = 50 := opNorm_sq_axisBlockMatrix 50
  have hs : restrictedMinSingularValueSq A (72 / 100 - 1 / 50) = 20 := by
    simpa using restrictedMinSingularValueSq_axisBlockMatrix (p := 50) (k := 20)
      (δ := 72 / 100 - 1 / 50) (by omega) (by omega) (by norm_num)
  have hcorr := corruptionRate_axisBlock (p := 50) (r := 2) (β := 1 / 50) (c := 10)
    (by omega) (by norm_num) (by norm_num)
  let τ_trap : Finset (Fin 100) := finLt 100 2 ∪ Finset.univ.filter fun i ↦ ¬ i.1 < 50
  have hzero : ∀ i ∈ τ_trap, absResidual A b x₀ i = 0 := fun i hi ↦ by
    dsimp only [A, b]; rw [absResidual_axisBlock]
    rcases Finset.mem_union.mp hi with hi2 | hi50
    · have h2 := (Finset.mem_filter.mp hi2).2; simp [h2, show i.1 < 50 by omega, x₀]
    · have hn50 := (Finset.mem_filter.mp hi50).2; simp [hn50, show ¬ i.1 < 2 by omega, x₀]
  have hblock_unique {τ : Finset (Fin 100)} (hτ : IsQuantileBlock A b (52 / 100) x₀ τ) :
      τ = τ_trap := by
    refine isQuantileBlock_eq_of_strict_sep hτ (by
      have hc := (isQuantileBlock_iff.mp hτ).1; norm_num at hc
      exact (by decide : τ_trap.card = 52).trans hc.symm) fun i hi j hj ↦ ?_
    have hmid : ¬ j.1 < 2 ∧ j.1 < 50 := by
      simpa only [τ_trap, Finset.mem_union, finLt, Finset.mem_filter, Finset.mem_univ, true_and,
        not_or, not_not] using hj
    rw [hzero i hi]; dsimp only [A, b]; rw [absResidual_axisBlock]; simp [hmid.1, hmid.2, x₀]
  have hstep_fix : projectiveBlockStep A b τ_trap x₀ = x₀ := by
    rw [projectiveBlockStep_def, show WithLp.toLp 2 (fun i : ↥τ_trap ↦ b i.1) -
      (A.finsetRowSubmatrix τ_trap).toEuclideanLin x₀ = 0 from WithLp.ofLp_injective 2
        (funext fun i ↦ by
          have hi : |⟪A.rowLp i.1, x₀⟫_ℝ - b i.1| = 0 := by
            simpa [absResidual_apply] using hzero i.1 i.2
          change b i.1 - ((A.finsetRowSubmatrix τ_trap).toEuclideanLin x₀) i = 0
          rw [(A.finsetRowSubmatrix τ_trap).toEuclideanLin_apply_eq_inner_rowLp,
            A.rowLp_finsetRowSubmatrix, sub_eq_zero.mp (abs_eq_zero.mp hi), sub_self]),
      map_zero, add_zero]
  have hpbk_eq (x : ℕ → EuclideanSpace ℝ (Fin 2)) (hseq : IsQuantilePBKSeq A b (52 / 100) x₀ x) :
      ∀ k : ℕ, x k = x₀ := by
    obtain ⟨hx0, hstep⟩ := isQuantilePBKSeq_iff.mp hseq; exact Nat.rec hx0 fun k ih ↦ by
      obtain ⟨τ, hτ, hk1⟩ := hstep k; rw [ih] at hτ hk1; rw [hk1, hblock_unique hτ, hstep_fix]
  have hcond : Real.sqrt (1 / 50) / Real.sqrt (1 - 72 / 100 - 1 / 50) <
      restrictedMinSingularValueSq A (72 / 100 - 1 / 50) / ‖A‖ ^ 2 := by
    rw [hs, hnormA, show (1 : ℝ) - 72 / 100 - 1 / 50 = 13 * (1 / 50) by norm_num,
      sqrt_ratio_eq (by norm_num) (by norm_num)]
    exact (sq_lt_sq₀ (by positivity) (by norm_num)).mp
      (by rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]; norm_num)
  have hguard := optAlphaProof_step_guard_of_two_mul_le A (β := 1 / 50) (q := 72 / 100)
    (by norm_num) (by norm_num) (by norm_num) hcond (by rw [hs, hnormA]; norm_num)
  obtain ⟨_, _, hp_ico, _⟩ := rates_and_alphas A (β := 1 / 50) (q := 72 / 100)
    (by norm_num) (by norm_num) (by norm_num) hcond
  refine ⟨A, b, 0, x₀, hasUnitNormRows_axisBlockMatrix 50,
    mulVec_injective_axisBlockMatrix (by omega), hcorr, fun x hseq k ↦ ?_,
    ⟨1 - quantileABKC1 A (1 / 50) (72 / 100) ^ 2 / (4 * quantileABKC2Proof A (1 / 50) (72 / 100)),
      hp_ico, fun y₀ x hseq k ↦ quantileABK_main_convergence_proof A b 0 y₀ hcorr.le
        (by norm_num) (by norm_num) (by norm_num) hcond hguard hseq k⟩⟩
  rw [hpbk_eq x hseq k]
  have hnorm0 := PiLp.norm_apply_le x₀ 0
  simp only [x₀, Matrix.cons_val_zero, Real.norm_eq_abs, show |(10 : ℝ)| = 10 by norm_num] at hnorm0
  exact ⟨by dsimp only [A]; rw [inner_axisBlockMatrix_rowLp]; simp [b, x₀],
    by simpa only [sub_zero] using hnorm0⟩

end Papers.arxiv_2206_12554

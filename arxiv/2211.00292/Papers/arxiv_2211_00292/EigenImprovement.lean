module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huy Tran, Sansen Wei, Claire Donnat, "The
   Generalized Elastic Net for least squares regression with network-aligned signal and
   correlated design", arXiv:2211.00292 (v2), https://arxiv.org/abs/2211.00292, DOI:
   https://doi.org/10.1109/TSIPN.2025.3617171. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_00292.OracleCorollaries

/-!
# Minimum-Eigenvalue Improvement Bounds for the Generalized Elastic Net

Formalizes the Section 2.2 bounds showing how
lower bounds `γ_min ((1 / 64) Σ + λ₂ L) ≥ c λ₂` or `≥ c √λ₂` transform the prediction and
estimation error rates under correlated or degenerate feature covariance `Σ`.

## Source correspondence

- `arXiv:2211.00292v2`, Section 2.2 (`theory.tex:91-105`).

## Formalization Notes

None.
-/

public section
noncomputable section
namespace Papers.arxiv_2211_00292

open scoped BigOperators ENNReal InnerProductSpace Matrix MatrixOrder NNReal
open Finset Matrix MeasureTheory ProbabilityTheory

private lemma two_le_of_two_le_sq_ei {m p : ℕ} (hm : 2 ≤ m) (hmp : m ≤ p ^ 2) : 2 ≤ p := by
  by_contra hp_lt; push Not at hp_lt
  have : p ^ 2 ≤ 1 := by interval_cases p <;> norm_num
  omega

private lemma lambda2_rhs_factor_eq {σ gmax ρ linf n p d s c_den : ℝ}
    (hc_ne : c_den ≠ 0) (hρ_ne : ρ ≠ 0) (hn_pos : 0 < n) (hlog_pos : 0 < Real.log p)
    (nc : ℕ) (δ : ℝ) :
    8192 * ((σ * Real.sqrt gmax * linf * Real.sqrt n) / (4 * c_den * ρ * Real.sqrt (Real.log p))) *
        (((nc : ℝ) + δ ^ 2) / n + 1024 * ρ ^ 2 * (d : ℝ) * (s * Real.log p / n)) =
      (2048 / c_den) * σ * Real.sqrt gmax * linf *
        (((nc : ℝ) + δ ^ 2) / (ρ * Real.sqrt (n * Real.log p)) +
          1024 * ρ * (d : ℝ) * s * Real.sqrt (Real.log p / n)) := by
  have hnl : Real.sqrt (n * Real.log p) = Real.sqrt n * Real.sqrt (Real.log p) :=
    Real.sqrt_mul hn_pos.le _
  have hln : Real.sqrt (Real.log p / n) = Real.sqrt (Real.log p) / Real.sqrt n :=
    Real.sqrt_div hlog_pos.le _
  rw [hnl, hln]
  field_simp [hc_ne, hρ_ne, (Real.sqrt_pos.mpr hn_pos).ne', (Real.sqrt_pos.mpr hlog_pos).ne']
  rw [show Real.sqrt (Real.log p) ^ 2 = Real.log p by exact Real.sq_sqrt hlog_pos.le,
    show Real.sqrt n ^ 2 = n by exact Real.sq_sqrt hn_pos.le]
  ring

private lemma inv_mu_le_of_lam2_pow {gmax σ ρ linf n p lam1 lam2 μ c_den : ℝ}
    (hσ : 0 < σ) (hCov : 0 < gmax) (hρ : 0 < ρ) (hinf : 0 < linf) (hn : 0 < n)
    (hlog : 0 < Real.log p) (hc_pos : 0 < c_den)
    (hlam1 : lam1 = 32 * σ * ρ * Real.sqrt (gmax * Real.log p / n))
    (hlam2 : lam2 = lam1 / (8 * linf)) (hmu : c_den * lam2 ≤ μ) :
    σ ^ 2 * gmax / μ ≤
      (σ * Real.sqrt gmax * linf * Real.sqrt n) / (4 * c_den * ρ * Real.sqrt (Real.log p)) := by
  have hlam1_pos : 0 < lam1 := by rw [hlam1]; positivity
  have hlam2_pos : 0 < lam2 := by rw [hlam2]; positivity
  refine (div_le_div_of_nonneg_left (by positivity) (mul_pos hc_pos hlam2_pos) hmu).trans_eq ?_
  have hrad : Real.sqrt (gmax * Real.log p / n) =
      Real.sqrt gmax * Real.sqrt (Real.log p) / Real.sqrt n := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul hCov.le]
  rw [hlam2, hlam1, hrad]
  field_simp [hc_pos.ne', hσ.ne', hρ.ne', hinf.ne',
    (Real.sqrt_pos.mpr hlog).ne', (Real.sqrt_pos.mpr hCov).ne', (Real.sqrt_pos.mpr hn).ne']
  rw [Real.sq_sqrt hCov.le]; ring

/-- **Section 2.2 `γ_min ≥ c λ₂` prediction bound (`\label{eq:lambda2}`, `theory.tex:93-96`).** -/
theorem IsGaussianDesignModel.probReal_gen_pred_of_gammaMin_ge_mul_lam2
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n m p d s : ℕ}
    {X : Ω → Matrix (Fin n) (Fin p) ℝ} {ε Y : Ω → EuclideanSpace ℝ (Fin n)}
    {βStar : EuclideanSpace ℝ (Fin p)} {covMat : Matrix (Fin p) (Fin p) ℝ}
    {G : SimpleGraph (Fin p)} [DecidableRel G.Adj] (e : Fin m ≃ G.edgeFinset) {σ : ℝ}
    (hModel : IsGaussianDesignModel P X ε Y βStar covMat σ)
    {δ lam1 lam2 c : ℝ} (hσ : 0 < σ) (hδ : 0 < δ) (hm : 2 ≤ m) (hmp : m ≤ p ^ 2)
    (hn : 10 ≤ n) (hc : 0 < c) (hCov_pos : 0 < gammaMax covMat)
    (hρ_pos : 0 < invScalingFactor (graphIncMatrix G e))
    (hΓβ_ne : (graphIncMatrix G e).toEuclideanLin βStar ≠ 0)
    (hlam1 : lam1 = 32 * σ * invScalingFactor (graphIncMatrix G e) *
      Real.sqrt (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ)))
    (hlam2 : lam2 = lam1 / (8 * linftyNorm ((graphIncMatrix G e).toEuclideanLin βStar)))
    (hc_mu : c * lam2 ≤ gammaMin ((1 / 64 : ℝ) • covMat +
      lam2 • ((graphIncMatrix G e)ᵀ * graphIncMatrix G e)))
    (hd : G.maxDegree ≤ d) (hs : IsJumpSparse (graphIncMatrix G e) βStar s)
    (hReg : (2048 / c) * σ * Real.sqrt (gammaMax covMat) *
        linftyNorm ((graphIncMatrix G e).toEuclideanLin βStar) *
        (((kerDim (graphIncMatrix G e) : ℝ) + δ ^ 2) /
            (invScalingFactor (graphIncMatrix G e) * Real.sqrt ((n : ℝ) * Real.log (p : ℝ))) +
          1024 * invScalingFactor (graphIncMatrix G e) * (Nat.min d s : ℝ) * (s : ℝ) *
            Real.sqrt (Real.log (p : ℝ) / (n : ℝ))) ≤ σ ^ 2) :
    let Γ := graphIncMatrix G e
    1 - thm1Const1 * Real.exp (-(n : ℝ) * thm1Const2) - 2 / (m : ℝ) - Real.exp (-δ ^ 2 / 2) ≤
      P.real {ω | ∀ βHat : EuclideanSpace ℝ (Fin p),
        IsGENMinimizer (Y ω) (X ω) Γ lam1 lam2 βHat →
          ‖(CFC.sqrt covMat).toEuclideanLin (βHat - βStar)‖ ^ 2 ≤
            (2048 / c) * σ * Real.sqrt (gammaMax covMat) * linftyNorm (Γ.toEuclideanLin βStar) *
              (((kerDim Γ : ℝ) + δ ^ 2) /
                  (invScalingFactor Γ * Real.sqrt ((n : ℝ) * Real.log (p : ℝ))) +
                1024 * invScalingFactor Γ * (Nat.min d s : ℝ) * (s : ℝ) *
                  Real.sqrt (Real.log (p : ℝ) / (n : ℝ)))} := by
  intro Γ
  let μ := gammaMin ((1 / 64 : ℝ) • covMat + lam2 • (Γᵀ * Γ))
  let ρ := invScalingFactor Γ
  let gmax := gammaMax covMat
  have hp2 := two_le_of_two_le_sq_ei hm hmp
  have hlog_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hinf_pos : 0 < linftyNorm (Γ.toEuclideanLin βStar) :=
    lt_of_le_of_ne (linftyNorm_nonneg _) (Ne.symm (mt linftyNorm_eq_zero_iff.mp hΓβ_ne))
  have hlam1_pos : 0 < lam1 := by rw [hlam1]; positivity
  have hlam2_pos : 0 < lam2 := by rw [hlam2]; positivity
  have hlam2_ub : 8 * lam2 * linftyNorm (Γ.toEuclideanLin βStar) ≤ lam1 := by
    rw [hlam2]; apply le_of_eq; dsimp only [Γ] at hinf_pos ⊢; field_simp [hinf_pos.ne']
  have hmu_pos : 0 < μ := lt_of_lt_of_le (mul_pos hc hlam2_pos) hc_mu
  have hinv_mu := inv_mu_le_of_lam2_pow hσ hCov_pos hρ_pos hinf_pos hn_pos hlog_pos hc
    hlam1 hlam2 hc_mu
  have hstep : 8192 * (σ ^ 2 * gmax / μ) *
        (((kerDim Γ : ℝ) + δ ^ 2) / (n : ℝ) +
          1024 * ρ ^ 2 * (Nat.min d s : ℝ) * ((s : ℝ) * Real.log (p : ℝ) / (n : ℝ))) ≤
      (2048 / c) * σ * Real.sqrt gmax * linftyNorm (Γ.toEuclideanLin βStar) *
        (((kerDim Γ : ℝ) + δ ^ 2) / (ρ * Real.sqrt ((n : ℝ) * Real.log (p : ℝ))) +
          1024 * ρ * (Nat.min d s : ℝ) * (s : ℝ) * Real.sqrt (Real.log (p : ℝ) / (n : ℝ))) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv_mu (by norm_num))
      (by positivity)).trans_eq (lambda2_rhs_factor_eq hc.ne' hρ_pos.ne' hn_pos hlog_pos _ δ)
  have hprob := hModel.probReal_gen_error_jumpSparse e hσ hδ hm hmp hn hlam1 hlam2_pos.le
    hlam2_ub hd hs hmu_pos (hstep.trans hReg)
  dsimp only at hprob; rw [genErrorEvent_def] at hprob
  have : IsProbabilityMeasure P := hModel.isProbability
  exact hprob.trans (measureReal_mono (fun ω hω βHat hmin ↦ (hω βHat hmin).1.trans hstep)
    (measure_ne_top P _))

/-- **Section 2.2 `γ_min ≥ c √λ₂` estimation bound (`\label{eq:lambda2-est}`,
`theory.tex:97-100`).** -/
theorem IsGaussianDesignModel.probReal_gen_est_of_gammaMin_ge_mul_sqrt_lam2
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n m p d s : ℕ}
    {X : Ω → Matrix (Fin n) (Fin p) ℝ} {ε Y : Ω → EuclideanSpace ℝ (Fin n)}
    {βStar : EuclideanSpace ℝ (Fin p)} {covMat : Matrix (Fin p) (Fin p) ℝ}
    {G : SimpleGraph (Fin p)} [DecidableRel G.Adj] (e : Fin m ≃ G.edgeFinset) {σ : ℝ}
    (hModel : IsGaussianDesignModel P X ε Y βStar covMat σ)
    {δ lam1 lam2 c : ℝ} (hσ : 0 < σ) (hδ : 0 < δ) (hm : 2 ≤ m) (hmp : m ≤ p ^ 2)
    (hn : 10 ≤ n) (hc : 0 < c) (hCov_pos : 0 < gammaMax covMat)
    (hρ_pos : 0 < invScalingFactor (graphIncMatrix G e))
    (hΓβ_ne : (graphIncMatrix G e).toEuclideanLin βStar ≠ 0)
    (hlam1 : lam1 = 32 * σ * invScalingFactor (graphIncMatrix G e) *
      Real.sqrt (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ)))
    (hlam2 : lam2 = lam1 / (8 * linftyNorm ((graphIncMatrix G e).toEuclideanLin βStar)))
    (hc_mu : c * Real.sqrt lam2 ≤ gammaMin ((1 / 64 : ℝ) • covMat +
      lam2 • ((graphIncMatrix G e)ᵀ * graphIncMatrix G e)))
    (hd : G.maxDegree ≤ d) (hs : IsJumpSparse (graphIncMatrix G e) βStar s)
    (hReg : 8192 * (σ ^ 2 * gammaMax covMat / gammaMin ((1 / 64 : ℝ) • covMat +
        lam2 • ((graphIncMatrix G e)ᵀ * graphIncMatrix G e))) *
        (((kerDim (graphIncMatrix G e) : ℝ) + δ ^ 2) / (n : ℝ) +
          1024 * invScalingFactor (graphIncMatrix G e) ^ 2 * (Nat.min d s : ℝ) *
            ((s : ℝ) * Real.log (p : ℝ) / (n : ℝ))) ≤ σ ^ 2) :
    let Γ := graphIncMatrix G e
    1 - thm1Const1 * Real.exp (-(n : ℝ) * thm1Const2) - 2 / (m : ℝ) - Real.exp (-δ ^ 2 / 2) ≤
      P.real {ω | ∀ βHat : EuclideanSpace ℝ (Fin p),
        IsGENMinimizer (Y ω) (X ω) Γ lam1 lam2 βHat →
          ‖βHat - βStar‖ ^ 2 ≤
            (32 / c ^ 2) * σ * Real.sqrt (gammaMax covMat) * linftyNorm (Γ.toEuclideanLin βStar) *
              (((kerDim Γ : ℝ) + δ ^ 2) /
                  (invScalingFactor Γ * Real.sqrt ((n : ℝ) * Real.log (p : ℝ))) +
                1024 * invScalingFactor Γ * (Nat.min d s : ℝ) * (s : ℝ) *
                  Real.sqrt (Real.log (p : ℝ) / (n : ℝ)))} := by
  intro Γ
  let μ := gammaMin ((1 / 64 : ℝ) • covMat + lam2 • (Γᵀ * Γ))
  let ρ := invScalingFactor Γ
  let gmax := gammaMax covMat
  have hp2 := two_le_of_two_le_sq_ei hm hmp
  have hlog_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hinf_pos : 0 < linftyNorm (Γ.toEuclideanLin βStar) :=
    lt_of_le_of_ne (linftyNorm_nonneg _) (Ne.symm (mt linftyNorm_eq_zero_iff.mp hΓβ_ne))
  have hlam1_pos : 0 < lam1 := by rw [hlam1]; positivity
  have hlam2_pos : 0 < lam2 := by rw [hlam2]; positivity
  have hlam2_ub : 8 * lam2 * linftyNorm (Γ.toEuclideanLin βStar) ≤ lam1 := by
    rw [hlam2]; apply le_of_eq; dsimp only [Γ] at hinf_pos ⊢; field_simp [hinf_pos.ne']
  have hmu_pos : 0 < μ := lt_of_lt_of_le (mul_pos hc (Real.sqrt_pos.mpr hlam2_pos)) hc_mu
  have hmu_sq : c ^ 2 * lam2 ≤ μ ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hc_mu 2
    rwa [mul_pow, Real.sq_sqrt hlam2_pos.le] at this
  have hprob := hModel.probReal_gen_error_jumpSparse e hσ hδ hm hmp hn hlam1 hlam2_pos.le
    hlam2_ub hd hs hmu_pos hReg
  dsimp only at hprob; rw [genErrorEvent_def] at hprob
  have : IsProbabilityMeasure P := hModel.isProbability
  refine hprob.trans (measureReal_mono (fun ω hω βHat hmin ↦ ?_) (measure_ne_top P _))
  have hinv_mu2 := inv_mu_le_of_lam2_pow hσ hCov_pos hρ_pos hinf_pos hn_pos hlog_pos
    (sq_pos_of_pos hc) hlam1 hlam2 hmu_sq
  have hrhs_eq :
      8192 * (σ ^ 2 * gmax / μ) *
          (((kerDim Γ : ℝ) + δ ^ 2) / (n : ℝ) +
            1024 * ρ ^ 2 * (Nat.min d s : ℝ) * ((s : ℝ) * Real.log (p : ℝ) / (n : ℝ))) /
        (64 * μ) =
      (1 / 64 : ℝ) * (8192 * (σ ^ 2 * gmax / μ ^ 2) *
        (((kerDim Γ : ℝ) + δ ^ 2) / (n : ℝ) +
          1024 * ρ ^ 2 * (Nat.min d s : ℝ) * ((s : ℝ) * Real.log (p : ℝ) / (n : ℝ)))) := by
    dsimp only [μ] at hmu_pos ⊢; field_simp [hmu_pos.ne']
  refine (hω βHat hmin).2.trans (hrhs_eq ▸ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv_mu2 (by norm_num))
      (by positivity)) (by norm_num)).trans_eq ?_)
  have hfac := lambda2_rhs_factor_eq (σ := σ) (gmax := gammaMax covMat)
    (ρ := invScalingFactor Γ) (linf := linftyNorm (Γ.toEuclideanLin βStar)) (n := (n : ℝ))
    (p := (p : ℝ)) (d := (Nat.min d s : ℝ)) (s := (s : ℝ)) (c_den := c ^ 2)
    (sq_pos_of_pos hc).ne' hρ_pos.ne' hn_pos hlog_pos (kerDim Γ) δ
  dsimp only [ρ, Γ] at hfac ⊢
  calc (1 / 64 : ℝ) * (8192 * (σ * Real.sqrt (gammaMax covMat) *
          linftyNorm ((graphIncMatrix G e).toEuclideanLin βStar) * Real.sqrt (n : ℝ) /
          (4 * c ^ 2 * invScalingFactor (graphIncMatrix G e) * Real.sqrt (Real.log (p : ℝ)))) *
        (((kerDim (graphIncMatrix G e) : ℝ) + δ ^ 2) / (n : ℝ) +
          1024 * invScalingFactor (graphIncMatrix G e) ^ 2 * (Nat.min d s : ℝ) *
            ((s : ℝ) * Real.log (p : ℝ) / (n : ℝ))))
      = (1 / 64 : ℝ) * (8192 * (σ * Real.sqrt (gammaMax covMat) *
            linftyNorm ((graphIncMatrix G e).toEuclideanLin βStar) * Real.sqrt (n : ℝ) /
            (4 * c ^ 2 * invScalingFactor (graphIncMatrix G e) * Real.sqrt (Real.log (p : ℝ)))) *
          (((kerDim (graphIncMatrix G e) : ℝ) + δ ^ 2) / (n : ℝ) +
            1024 * invScalingFactor (graphIncMatrix G e) ^ 2 * (Nat.min d s : ℝ) *
              ((s : ℝ) * Real.log (p : ℝ) / (n : ℝ)))) := rfl
    _ = (1 / 64 : ℝ) * ((2048 / c ^ 2) * σ * Real.sqrt (gammaMax covMat) *
          linftyNorm ((graphIncMatrix G e).toEuclideanLin βStar) *
          (((kerDim (graphIncMatrix G e) : ℝ) + δ ^ 2) /
              (invScalingFactor (graphIncMatrix G e) * Real.sqrt ((n : ℝ) * Real.log (p : ℝ))) +
            1024 * invScalingFactor (graphIncMatrix G e) * (Nat.min d s : ℝ) * (s : ℝ) *
              Real.sqrt (Real.log (p : ℝ) / (n : ℝ)))) := by rw [hfac]
    _ = (32 / c ^ 2) * σ * Real.sqrt (gammaMax covMat) *
          linftyNorm ((graphIncMatrix G e).toEuclideanLin βStar) *
          (((kerDim (graphIncMatrix G e) : ℝ) + δ ^ 2) /
              (invScalingFactor (graphIncMatrix G e) * Real.sqrt ((n : ℝ) * Real.log (p : ℝ))) +
            1024 * invScalingFactor (graphIncMatrix G e) * (Nat.min d s : ℝ) * (s : ℝ) *
              Real.sqrt (Real.log (p : ℝ) / (n : ℝ))) := by ring

end Papers.arxiv_2211_00292
end

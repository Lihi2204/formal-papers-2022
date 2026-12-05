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

public import Papers.arxiv_2211_00292.GraphBounds

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Chain-Graph Theorem 2 for the Generalized Elastic Net

Formalizes Theorem 2 (`\label{theorem:chain}`, `appendix_proofs.tex:149-201`) for the `p`-vertex
chain graph via
the truncated spectral projector `Q_k = chainTruncProj p k` and optimal truncation cutoff `k`.

## Source correspondence

- `arXiv:2211.00292v2`, Section 2.3 Theorem 2 (`theory.tex:230-238`,
  `appendix_proofs.tex:149-201`).
-/

public section
noncomputable section
namespace Papers.arxiv_2211_00292

open scoped BigOperators ENNReal InnerProductSpace Matrix MatrixOrder NNReal
open Finset Matrix MeasureTheory ProbabilityTheory

/-! ### 1. Chain-Graph Fixed-`k` and Optimal-`k` Theorem 2 -/

/-- **Chain-graph Theorem 2 (`\label{theorem:chain}`, fixed truncation `k` version):**
using the truncated spectral projector `Q = chainTruncProj p k` (`1 ≤ k`),
`‖Σ^{1/2} (β̂ - β*)‖²` and `‖β̂ - β*‖²` satisfy the `k / n` + `√(p / k) √(log p / n) ‖Γ β*‖₁`
oracle bounds with probability at least
`1 - thm1Const1 exp(-n thm1Const2) - 2 / (p - 1) - exp(-δ² / 2)`. -/
theorem IsGaussianDesignModel.probReal_chainGraph_proj_of_k
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n m p k : ℕ}
    {X : Ω → Matrix (Fin n) (Fin p) ℝ} {ε Y : Ω → EuclideanSpace ℝ (Fin n)}
    {βStar : EuclideanSpace ℝ (Fin p)} {covMat : Matrix (Fin p) (Fin p) ℝ}
    (e : Fin m ≃ (SimpleGraph.pathGraph p).edgeFinset) {σ : ℝ}
    (hModel : IsGaussianDesignModel P X ε Y βStar covMat σ)
    {δ lam1 lam2 : ℝ} (hσ : 0 < σ) (hδ : 0 < δ) (hp : 3 ≤ p) (hn : 10 ≤ n) (hk : 1 ≤ k)
    (hlam1 : lam1 = (64 / Real.pi) * σ * Real.sqrt ((p : ℝ) / (k : ℝ)) *
      Real.sqrt (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ)))
    (hlam2 : 0 ≤ lam2)
    (hlam2_ub : 8 * lam2 *
      linftyNorm ((graphIncMatrix (SimpleGraph.pathGraph p) e).toEuclideanLin βStar) ≤ lam1)
    (hmu_pos : 0 < gammaMin ((1 / 64 : ℝ) • covMat +
      lam2 • ((graphIncMatrix (SimpleGraph.pathGraph p) e)ᵀ *
        graphIncMatrix (SimpleGraph.pathGraph p) e)))
    (hReg : 8192 * (σ ^ 2 * gammaMax covMat / gammaMin ((1 / 64 : ℝ) • covMat +
        lam2 • ((graphIncMatrix (SimpleGraph.pathGraph p) e)ᵀ *
          graphIncMatrix (SimpleGraph.pathGraph p) e))) *
        ((1 + (k : ℝ) + δ ^ 2) / (n : ℝ)) +
      (65536 / Real.pi) * σ * Real.sqrt ((p : ℝ) / (k : ℝ)) *
        Real.sqrt (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ)) *
        EuclideanSpace.l1Norm ((graphIncMatrix (SimpleGraph.pathGraph p) e).toEuclideanLin βStar) ≤
      σ ^ 2) :
    let Γ := graphIncMatrix (SimpleGraph.pathGraph p) e
    let μ := gammaMin ((1 / 64 : ℝ) • covMat + lam2 • (Γᵀ * Γ))
    let rhs := 8192 * (σ ^ 2 * gammaMax covMat / μ) * ((1 + (k : ℝ) + δ ^ 2) / (n : ℝ)) +
      (65536 / Real.pi) * σ * Real.sqrt ((p : ℝ) / (k : ℝ)) *
        Real.sqrt (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ)) *
        EuclideanSpace.l1Norm (Γ.toEuclideanLin βStar)
    1 - thm1Const1 * Real.exp (-(n : ℝ) * thm1Const2) - 2 / ((p - 1 : ℕ) : ℝ) -
        Real.exp (-δ ^ 2 / 2) ≤
      P.real {ω | ∀ βHat : EuclideanSpace ℝ (Fin p),
        IsGENMinimizer (Y ω) (X ω) Γ lam1 lam2 βHat →
          ‖(CFC.sqrt covMat).toEuclideanLin (βHat - βStar)‖ ^ 2 ≤ rhs ∧
          ‖βHat - βStar‖ ^ 2 ≤ rhs / (64 * μ)} := by
  intro Γ μ rhs
  obtain ⟨_, _, hm_eq⟩ := kerDim_maxDegree_edgeCount_pathGraph (by omega) e
  have hm2 : 2 ≤ m := by omega
  have hmp : m ≤ p ^ 2 := edgeCount_le_sq (SimpleGraph.pathGraph p) e
  let Q := chainTruncProj p k
  have hQs : Q.IsSymm := isSymm_chainTruncProj p k
  have hQi : Q * Q = Q := chainTruncProj_mul_self p k
  have hQker : (1 - Q) * kerProj Γ = 0 := one_sub_chainTruncProj_mul_kerProj e k
  have hQrk_le : (Q.rank : ℝ) ≤ 1 + (k : ℝ) := by
    exact_mod_cast (rank_chainTruncProj_le p k).trans_eq (by omega)
  have hgm_nn : 0 ≤ gammaMax covMat := gammaMax_nonneg_of_posSemidef hModel.posSemidef_cov
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
  have hρ_ub : projInvScalingFactor Γ Q ≤ 2 / Real.pi * Real.sqrt ((p : ℝ) / (k : ℝ)) := by
    have hsq := projInvScalingFactor_chainTruncProj_sq_le (by omega) e hk
    have h1 := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (projInvScalingFactor_nonneg Γ Q)] at h1
    refine h1.trans_eq ?_
    rw [show 4 * (p : ℝ) / (Real.pi ^ 2 * (k : ℝ)) =
      (2 / Real.pi) ^ 2 * ((p : ℝ) / (k : ℝ)) by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by positivity)]
  have hLam1_lb : 32 * σ * projInvScalingFactor Γ Q *
      Real.sqrt (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ)) ≤ lam1 := by
    rw [hlam1]
    calc 32 * σ * projInvScalingFactor Γ Q *
          Real.sqrt (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ))
        ≤ 32 * σ * (2 / Real.pi * Real.sqrt ((p : ℝ) / (k : ℝ))) *
            Real.sqrt (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ)) := by gcongr
      _ = (64 / Real.pi) * σ * Real.sqrt ((p : ℝ) / (k : ℝ)) *
            Real.sqrt (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ)) := by ring
  have hlam1_nn : 0 ≤ lam1 := by rw [hlam1]; positivity
  have hterm1_nn : 0 ≤ 8192 * (σ ^ 2 * gammaMax covMat / μ) * ((1 + (k : ℝ) + δ ^ 2) / (n : ℝ)) :=
    by positivity
  have hterm2_nn : 0 ≤ (65536 / Real.pi) * σ * Real.sqrt ((p : ℝ) / (k : ℝ)) *
      Real.sqrt (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ)) *
      EuclideanSpace.l1Norm (Γ.toEuclideanLin βStar) :=
    mul_nonneg (by positivity) (EuclideanSpace.l1Norm_nonneg _)
  have hterm1_le : 8192 * (σ ^ 2 * gammaMax covMat / μ) * ((1 + (k : ℝ) + δ ^ 2) / (n : ℝ)) ≤
      σ ^ 2 := by change _ + _ ≤ _ at hReg; linarith only [hReg, hterm2_nn]
  have hterm2_le : 1024 * (lam1 *
      EuclideanSpace.l1Norm (vecRestrictCompl ∅ (Γ.toEuclideanLin βStar))) ≤ σ ^ 2 := by
    rw [vecRestrictCompl_empty, hlam1]
    have heq : 1024 * ((64 / Real.pi) * σ * Real.sqrt ((p : ℝ) / (k : ℝ)) *
          Real.sqrt (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ)) *
          EuclideanSpace.l1Norm (Γ.toEuclideanLin βStar)) =
        (65536 / Real.pi) * σ * Real.sqrt ((p : ℝ) / (k : ℝ)) *
          Real.sqrt (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ)) *
          EuclideanSpace.l1Norm (Γ.toEuclideanLin βStar) := by ring
    change _ + _ ≤ _ at hReg; linarith only [hReg, hterm1_nn, heq]
  have hReg1 : 144 * gammaMax covMat * (Real.sqrt (Q.rank : ℝ) + δ) ^ 2 / (n : ℝ) +
      36 * lam1 ^ 2 * ((∅ : Finset (Fin m)).card : ℝ) *
        (compatibilityFactor Γ ∅)⁻¹ ^ 2 / σ ^ 2 ≤ (1 / 2 : ℝ) * μ := by
    simp only [Finset.card_empty, Nat.cast_zero, mul_zero, zero_mul, zero_div, add_zero]
    have h8192 : 8192 * gammaMax covMat * ((1 + (k : ℝ) + δ ^ 2) / (n : ℝ)) ≤ μ := by
      have hmul := mul_le_mul_of_nonneg_right hterm1_le hmu_pos.le
      rw [show 8192 * (σ ^ 2 * gammaMax covMat / μ) * ((1 + (k : ℝ) + δ ^ 2) / (n : ℝ)) * μ =
        (8192 * gammaMax covMat * ((1 + (k : ℝ) + δ ^ 2) / (n : ℝ))) * σ ^ 2 by
          dsimp only [μ, Γ] at hmu_pos ⊢; field_simp [hmu_pos.ne'], mul_comm (σ ^ 2) μ] at hmul
      exact le_of_mul_le_mul_right hmul (sq_pos_of_pos hσ)
    have hsq2 : (Real.sqrt (Q.rank : ℝ) + δ) ^ 2 ≤ 2 * (1 + (k : ℝ) + δ ^ 2) := by
      have hrk : (Real.sqrt (Q.rank : ℝ)) ^ 2 = (Q.rank : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
      have h2 := (by nlinarith only [sq_nonneg (Real.sqrt (Q.rank : ℝ) - δ), hrk] :
        (Real.sqrt (Q.rank : ℝ) + δ) ^ 2 ≤ 2 * ((Q.rank : ℝ) + δ ^ 2))
      linarith only [h2, hQrk_le]
    have hq1 : 144 * gammaMax covMat * (Real.sqrt (Q.rank : ℝ) + δ) ^ 2 / (n : ℝ) ≤
        288 * gammaMax covMat * ((1 + (k : ℝ) + δ ^ 2) / (n : ℝ)) :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq2 (by positivity))
        hn_pos.le).trans_eq (by ring)
    have hnn : 0 ≤ gammaMax covMat * ((1 + (k : ℝ) + δ ^ 2) / (n : ℝ)) := by positivity
    linarith only [hq1, h8192, hnn]
  have hReg2 : lam1 * EuclideanSpace.l1Norm (vecRestrictCompl ∅ (Γ.toEuclideanLin βStar)) ≤
      σ ^ 2 / 18 := by
    linarith only [hterm2_le, mul_nonneg hlam1_nn
      (EuclideanSpace.l1Norm_nonneg (vecRestrictCompl ∅ (Γ.toEuclideanLin βStar)))]
  have hB : 8192 * (σ ^ 2 * gammaMax covMat / μ) * (((Q.rank : ℝ) + δ ^ 2) / (n : ℝ)) +
      2048 * (lam1 ^ 2 * ((∅ : Finset (Fin m)).card : ℝ) *
        (compatibilityFactor Γ ∅)⁻¹ ^ 2 / μ) +
      1024 * (lam1 *
        EuclideanSpace.l1Norm (vecRestrictCompl ∅ (Γ.toEuclideanLin βStar))) ≤ rhs := by
    simp only [Finset.card_empty, Nat.cast_zero, mul_zero, zero_mul, zero_div, add_zero,
      vecRestrictCompl_empty]
    have h1 : 8192 * (σ ^ 2 * gammaMax covMat / μ) * (((Q.rank : ℝ) + δ ^ 2) / (n : ℝ)) ≤
        8192 * (σ ^ 2 * gammaMax covMat / μ) * ((1 + (k : ℝ) + δ ^ 2) / (n : ℝ)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith only [hQrk_le]) hn_pos.le)
        (by positivity)
    have h2 : 1024 * (lam1 * EuclideanSpace.l1Norm (Γ.toEuclideanLin βStar)) =
        (65536 / Real.pi) * σ * Real.sqrt ((p : ℝ) / (k : ℝ)) *
          Real.sqrt (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ)) *
          EuclideanSpace.l1Norm (Γ.toEuclideanLin βStar) := by rw [hlam1]; ring
    dsimp only [rhs]; linarith only [h1, h2]
  have hprob := hModel.probReal_gen_error_proj Γ hσ hδ hm2 hmp hn hQs hQi hQker hLam1_lb hlam2
    hlam2_ub ∅ hReg1 hReg2 hmu_pos
  have hm_cast : (m : ℝ) = ((p - 1 : ℕ) : ℝ) := by exact_mod_cast hm_eq
  rw [hm_cast] at hprob
  have : IsProbabilityMeasure P := hModel.isProbability
  refine hprob.trans (measureReal_mono (fun ω hω βHat hmin ↦ ?_) (measure_ne_top P _))
  obtain ⟨hp_le, he_le⟩ := hω βHat hmin
  refine ⟨hp_le.trans hB, he_le.trans ?_⟩
  have hdiv := div_le_div_of_nonneg_right hB (show (0 : ℝ) ≤ 64 * μ by positivity)
  refine le_trans (le_of_eq ?_) hdiv
  dsimp only [μ, Γ] at hmu_pos ⊢
  field_simp [hmu_pos.ne']; ring

private lemma rpow_one_third_inv_le_of_mul_le {A k : ℝ} (hA : 0 ≤ A) (hk : A ^ (1 / 3 : ℝ) ≤ k) :
    A ^ (1 / 2 : ℝ) * k ^ (-(1 / 2 : ℝ)) ≤ A ^ (1 / 3 : ℝ) := by
  rcases eq_or_lt_of_le hA with rfl | hA_pos
  · simp
  · have hA13 : 0 < A ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hA_pos _
    have hk_le : k ^ (-(1 / 2 : ℝ)) ≤ (A ^ (1 / 3 : ℝ)) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hA13 hk (by norm_num)
    have hmul : A ^ (1 / 2 : ℝ) * k ^ (-(1 / 2 : ℝ)) ≤
        A ^ (1 / 2 : ℝ) * (A ^ (1 / 3 : ℝ)) ^ (-(1 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_left hk_le (Real.rpow_nonneg hA _)
    refine hmul.trans_eq ?_
    rw [← Real.rpow_mul hA, ← Real.rpow_add hA_pos]
    congr 1; norm_num

private lemma chain_hT2_eq {σ gmax L μ p logp n k : ℝ} (hσ : 0 < σ) (hgmax : 0 < gmax)
    (hL : 0 ≤ L) (hμ : 0 < μ) (hp : 0 < p) (hlogp : 0 < logp) (hn : 0 < n) (hk : 0 < k) :
    σ * Real.sqrt (p / k) * Real.sqrt (gmax * logp / n) * L =
      (σ ^ 2 * gmax * L) ^ (2 / 3 : ℝ) / μ ^ (1 / 3 : ℝ) *
        ((p * logp) ^ (1 / 3 : ℝ) / n ^ (2 / 3 : ℝ)) *
        (((p * logp * L ^ 2 * μ ^ 2 * n / (σ ^ 2 * gmax)) ^ (1 / 2 : ℝ) *
            k ^ (-(1 / 2 : ℝ))) /
          (p * logp * L ^ 2 * μ ^ 2 * n / (σ ^ 2 * gmax)) ^ (1 / 3 : ℝ)) := by
  rcases eq_or_lt_of_le hL with rfl | hL_pos
  · simp [Real.zero_rpow (by norm_num : (2 / 3 : ℝ) ≠ 0)]
  · let A : ℝ := p * logp * L ^ 2 * μ ^ 2 * n / (σ ^ 2 * gmax)
    have hA_pos : 0 < A := by dsimp only [A]; positivity
    have hLHS : σ * Real.sqrt (p / k) * Real.sqrt (gmax * logp / n) * L =
        (σ * Real.sqrt gmax * L * Real.sqrt (p * logp) / Real.sqrt n) * k ^ (-(1 / 2 : ℝ)) := by
      have hp_log_eq : Real.sqrt p * (Real.sqrt gmax * Real.sqrt logp) =
          Real.sqrt gmax * Real.sqrt (p * logp) := by rw [Real.sqrt_mul hp.le]; ring
      rw [Real.sqrt_div hp.le, Real.sqrt_div (by positivity), Real.sqrt_mul hgmax.le,
        show Real.sqrt k = k ^ (1 / 2 : ℝ) by rw [Real.sqrt_eq_rpow], Real.rpow_neg hk.le]
      calc σ * (Real.sqrt p / k ^ (1 / 2 : ℝ)) * (Real.sqrt gmax * Real.sqrt logp / Real.sqrt n) * L
          = σ * L * (Real.sqrt p * (Real.sqrt gmax * Real.sqrt logp)) /
              Real.sqrt n * (k ^ (1 / 2 : ℝ))⁻¹ := by ring
        _ = (σ * Real.sqrt gmax * L * Real.sqrt (p * logp) / Real.sqrt n) *
              (k ^ (1 / 2 : ℝ))⁻¹ := by rw [hp_log_eq]; ring
    change _ = _ / _ * _ * ((A ^ (1 / 2 : ℝ) * k ^ (-(1 / 2 : ℝ))) / A ^ (1 / 3 : ℝ))
    rw [hLHS]
    have hsqrt_pow : ∀ x : ℝ, 0 ≤ x → Real.sqrt x = x ^ (1 / 2 : ℝ) :=
      fun x _ ↦ Real.sqrt_eq_rpow x
    rw [hsqrt_pow _ (mul_pos hp hlogp).le, hsqrt_pow _ hgmax.le, hsqrt_pow _ hn.le]
    have hsplitA : A ^ (1 / 2 : ℝ) / A ^ (1 / 3 : ℝ) = A ^ (1 / 6 : ℝ) := by
      rw [← Real.rpow_sub hA_pos]; congr 1; norm_num
    rw [show (A ^ (1 / 2 : ℝ) * k ^ (-(1 / 2 : ℝ))) / A ^ (1 / 3 : ℝ) =
      (A ^ (1 / 2 : ℝ) / A ^ (1 / 3 : ℝ)) * k ^ (-(1 / 2 : ℝ)) by ring, hsplitA, ← mul_assoc]
    congr 1
    have hexpA : A ^ (1 / 6 : ℝ) =
        p ^ (1 / 6 : ℝ) * logp ^ (1 / 6 : ℝ) * L ^ (1 / 3 : ℝ) * μ ^ (1 / 3 : ℝ) *
          n ^ (1 / 6 : ℝ) / (σ ^ (1 / 3 : ℝ) * gmax ^ (1 / 6 : ℝ)) := by
      dsimp only [A]
      rw [Real.div_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) hn.le,
        Real.mul_rpow (by positivity) (sq_nonneg μ), Real.mul_rpow (by positivity) (sq_nonneg L),
        Real.mul_rpow hp.le hlogp.le, Real.mul_rpow (sq_nonneg σ) hgmax.le,
        ← Real.rpow_natCast L 2, ← Real.rpow_mul hL_pos.le,
        ← Real.rpow_natCast μ 2, ← Real.rpow_mul hμ.le,
        ← Real.rpow_natCast σ 2, ← Real.rpow_mul hσ.le]
      norm_num
    rw [hexpA, Real.mul_rpow (by positivity) hL_pos.le,
      Real.mul_rpow (sq_nonneg σ) hgmax.le, Real.mul_rpow hp.le hlogp.le,
      Real.mul_rpow hp.le hlogp.le, ← Real.rpow_natCast σ 2, ← Real.rpow_mul hσ.le]
    have hcomb_σ : σ ^ ((2 : ℕ) * (2 / 3 : ℝ)) / σ ^ (1 / 3 : ℝ) = σ := by
      rw [Nat.cast_ofNat, ← Real.rpow_sub hσ,
        show (2 : ℝ) * (2 / 3 : ℝ) - 1 / 3 = (1 : ℝ) by norm_num, Real.rpow_one]
    have hcomb_g : gmax ^ (2 / 3 : ℝ) / gmax ^ (1 / 6 : ℝ) = gmax ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_sub hgmax]; congr 1; norm_num
    have hcomb_L : L ^ (2 / 3 : ℝ) * L ^ (1 / 3 : ℝ) = L := by
      rw [← Real.rpow_add hL_pos]; norm_num
    have hcomb_μ : μ ^ (1 / 3 : ℝ) / μ ^ (1 / 3 : ℝ) = 1 :=
      div_self (Real.rpow_pos_of_pos hμ _).ne'
    have hcomb_p : p ^ (1 / 3 : ℝ) * p ^ (1 / 6 : ℝ) = p ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hp]; norm_num
    have hcomb_lp : logp ^ (1 / 3 : ℝ) * logp ^ (1 / 6 : ℝ) = logp ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hlogp]; norm_num
    have hcomb_n : n ^ (1 / 6 : ℝ) / n ^ (2 / 3 : ℝ) = (n ^ (1 / 2 : ℝ))⁻¹ := by
      rw [← Real.rpow_sub hn, ← Real.rpow_neg hn.le]; congr 1; norm_num
    calc σ * gmax ^ (1 / 2 : ℝ) * L * (p ^ (1 / 2 : ℝ) * logp ^ (1 / 2 : ℝ)) / n ^ (1 / 2 : ℝ)
        = (σ ^ ((2 : ℕ) * (2 / 3 : ℝ)) / σ ^ (1 / 3 : ℝ)) *
            (gmax ^ (2 / 3 : ℝ) / gmax ^ (1 / 6 : ℝ)) * (L ^ (2 / 3 : ℝ) * L ^ (1 / 3 : ℝ)) *
            (μ ^ (1 / 3 : ℝ) / μ ^ (1 / 3 : ℝ)) * (p ^ (1 / 3 : ℝ) * p ^ (1 / 6 : ℝ)) *
            (logp ^ (1 / 3 : ℝ) * logp ^ (1 / 6 : ℝ)) * (n ^ (1 / 6 : ℝ) / n ^ (2 / 3 : ℝ)) := by
          rw [hcomb_σ, hcomb_g, hcomb_L, hcomb_μ, hcomb_p, hcomb_lp, hcomb_n]; ring
      _ = (σ ^ ((2 : ℕ) * (2 / 3 : ℝ)) * gmax ^ (2 / 3 : ℝ) * L ^ (2 / 3 : ℝ)) /
            μ ^ (1 / 3 : ℝ) * ((p ^ (1 / 3 : ℝ) * logp ^ (1 / 3 : ℝ)) / n ^ (2 / 3 : ℝ)) *
            (p ^ (1 / 6 : ℝ) * logp ^ (1 / 6 : ℝ) * L ^ (1 / 3 : ℝ) * μ ^ (1 / 3 : ℝ) *
              n ^ (1 / 6 : ℝ) / (σ ^ (1 / 3 : ℝ) * gmax ^ (1 / 6 : ℝ))) := by ring

private lemma chain_hT1_kappa_eq {σ gmax L μ p logp n : ℝ} (hσ : 0 < σ) (hgmax : 0 < gmax)
    (hL : 0 ≤ L) (hμ : 0 < μ) (hp : 0 < p) (hlogp : 0 < logp) (hn : 0 < n) :
    8192 * (σ ^ 2 * gmax / μ) *
        ((p * logp * L ^ 2 * μ ^ 2 * n / (σ ^ 2 * gmax)) ^ (1 / 3 : ℝ) / n) =
      8192 * (σ ^ 2 * gmax * L) ^ (2 / 3 : ℝ) / μ ^ (1 / 3 : ℝ) *
        ((p * logp) ^ (1 / 3 : ℝ) / n ^ (2 / 3 : ℝ)) := by
  have hpl : 0 ≤ p * logp := mul_nonneg hp.le hlogp.le
  rw [Real.div_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) hn.le,
    Real.mul_rpow (by positivity) (sq_nonneg μ), Real.mul_rpow hpl (sq_nonneg L),
    Real.mul_rpow (sq_nonneg σ) hgmax.le,
    Real.mul_rpow (by positivity) hL, Real.mul_rpow (sq_nonneg σ) hgmax.le]
  have hL2 : (L ^ 2) ^ (1 / 3 : ℝ) = L ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_natCast L 2, ← Real.rpow_mul hL]; norm_num
  have hμ2 : (μ ^ 2) ^ (1 / 3 : ℝ) = μ ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_natCast μ 2, ← Real.rpow_mul hμ.le]; norm_num
  have hσ2 : (σ ^ 2) ^ (2 / 3 : ℝ) = σ ^ 2 / (σ ^ 2) ^ (1 / 3 : ℝ) := by
    rw [eq_div_iff (Real.rpow_pos_of_pos (sq_pos_of_pos hσ) _).ne',
      ← Real.rpow_add (sq_pos_of_pos hσ)]; norm_num
  have hg : gmax ^ (2 / 3 : ℝ) = gmax / gmax ^ (1 / 3 : ℝ) := by
    rw [eq_div_iff (Real.rpow_pos_of_pos hgmax _).ne', ← Real.rpow_add hgmax]; norm_num
  have hn1 : n ^ (1 / 3 : ℝ) / n = 1 / n ^ (2 / 3 : ℝ) := by
    rw [div_eq_div_iff hn.ne' (Real.rpow_pos_of_pos hn _).ne', one_mul,
      ← Real.rpow_add hn]; norm_num
  have hμ1 : μ ^ (2 / 3 : ℝ) / μ = 1 / μ ^ (1 / 3 : ℝ) := by
    rw [div_eq_div_iff hμ.ne' (Real.rpow_pos_of_pos hμ _).ne', one_mul,
      ← Real.rpow_add hμ]; norm_num
  rw [hL2, hμ2, hσ2, hg]
  calc 8192 * (σ ^ 2 * gmax / μ) *
        ((p * logp) ^ (1 / 3 : ℝ) * L ^ (2 / 3 : ℝ) * μ ^ (2 / 3 : ℝ) * n ^ (1 / 3 : ℝ) /
          ((σ ^ 2) ^ (1 / 3 : ℝ) * gmax ^ (1 / 3 : ℝ)) / n)
      = 8192 * ((σ ^ 2 / (σ ^ 2) ^ (1 / 3 : ℝ)) * (gmax / gmax ^ (1 / 3 : ℝ)) * L ^ (2 / 3 : ℝ)) *
          (μ ^ (2 / 3 : ℝ) / μ) * ((p * logp) ^ (1 / 3 : ℝ) * (n ^ (1 / 3 : ℝ) / n)) := by ring
    _ = 8192 * ((σ ^ 2 / (σ ^ 2) ^ (1 / 3 : ℝ)) * (gmax / gmax ^ (1 / 3 : ℝ)) * L ^ (2 / 3 : ℝ)) /
          μ ^ (1 / 3 : ℝ) * ((p * logp) ^ (1 / 3 : ℝ) / n ^ (2 / 3 : ℝ)) := by
        rw [hn1, hμ1]; ring

private lemma chain_pred_div_eq {σ gmax L μ p logp n δ : ℝ} (hμ : 0 < μ) :
    (8192 * (σ ^ 2 * gmax / μ) * ((2 + δ ^ 2) / n) +
        (8192 + 65536 / Real.pi) * (σ ^ 2 * gmax * L) ^ (2 / 3 : ℝ) / μ ^ (1 / 3 : ℝ) *
          ((p * logp) ^ (1 / 3 : ℝ) / n ^ (2 / 3 : ℝ))) / (64 * μ) =
      128 * (σ ^ 2 * gmax / μ ^ 2) * ((2 + δ ^ 2) / n) +
        ((8192 + 65536 / Real.pi) / 64) * (σ ^ 2 * gmax * L) ^ (2 / 3 : ℝ) / μ ^ (4 / 3 : ℝ) *
          ((p * logp) ^ (1 / 3 : ℝ) / n ^ (2 / 3 : ℝ)) := by
  have hμ_rpow : μ ^ (1 / 3 : ℝ) * μ = μ ^ (4 / 3 : ℝ) := by
    conv_lhs => arg 2; rw [← Real.rpow_one μ]
    rw [← Real.rpow_add hμ]; norm_num
  have hμ13 : μ ^ (1 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hμ _).ne'
  calc (8192 * (σ ^ 2 * gmax / μ) * ((2 + δ ^ 2) / n) +
          (8192 + 65536 / Real.pi) * (σ ^ 2 * gmax * L) ^ (2 / 3 : ℝ) / μ ^ (1 / 3 : ℝ) *
            ((p * logp) ^ (1 / 3 : ℝ) / n ^ (2 / 3 : ℝ))) / (64 * μ)
      = 128 * (σ ^ 2 * gmax / μ ^ 2) * ((2 + δ ^ 2) / n) +
          ((8192 + 65536 / Real.pi) / 64) * (σ ^ 2 * gmax * L) ^ (2 / 3 : ℝ) /
            (μ ^ (1 / 3 : ℝ) * μ) * ((p * logp) ^ (1 / 3 : ℝ) / n ^ (2 / 3 : ℝ)) := by
        field_simp [hμ.ne', hμ13]; ring
    _ = 128 * (σ ^ 2 * gmax / μ ^ 2) * ((2 + δ ^ 2) / n) +
          ((8192 + 65536 / Real.pi) / 64) * (σ ^ 2 * gmax * L) ^ (2 / 3 : ℝ) / μ ^ (4 / 3 : ℝ) *
            ((p * logp) ^ (1 / 3 : ℝ) / n ^ (2 / 3 : ℝ)) := by
        rw [hμ_rpow]

/-- **Chain-graph Theorem 2 (`\label{theorem:chain}`, `theory.tex:232-238`,
`appendix_proofs.tex:149-201`):**
with optimal cutoff `k := max 1 ⌈((p log p ‖Γ β*‖₁² μ² n) / (σ² γ_max))^(1 / 3)⌉`, both prediction
error and estimation error attain the `(σ² γ_max ‖Γ β*‖₁)^(2/3) (p log p)^(1/3) / (μ^(1/3) n^(2/3))`
and `/ (μ^(4/3) n^(2/3))` rates. -/
theorem IsGaussianDesignModel.probReal_chainGraph
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n m p : ℕ}
    {X : Ω → Matrix (Fin n) (Fin p) ℝ} {ε Y : Ω → EuclideanSpace ℝ (Fin n)}
    {βStar : EuclideanSpace ℝ (Fin p)} {covMat : Matrix (Fin p) (Fin p) ℝ}
    (e : Fin m ≃ (SimpleGraph.pathGraph p).edgeFinset) {σ : ℝ}
    (hModel : IsGaussianDesignModel P X ε Y βStar covMat σ)
    {δ lam2 : ℝ} (hσ : 0 < σ) (hδ : 0 < δ) (hp : 3 ≤ p) (hn : 10 ≤ n)
    (hCov_pos : 0 < gammaMax covMat) (hlam2 : 0 ≤ lam2)
    (hmu_pos : 0 < gammaMin ((1 / 64 : ℝ) • covMat +
      lam2 • ((graphIncMatrix (SimpleGraph.pathGraph p) e)ᵀ *
        graphIncMatrix (SimpleGraph.pathGraph p) e)))
    (hlam2_ub : 8 * lam2 *
      linftyNorm ((graphIncMatrix (SimpleGraph.pathGraph p) e).toEuclideanLin βStar) ≤
        (64 / Real.pi) * σ * Real.sqrt ((p : ℝ) / ((Nat.max 1 (Nat.ceil
          (((p : ℝ) * Real.log (p : ℝ) *
            EuclideanSpace.l1Norm
              ((graphIncMatrix (SimpleGraph.pathGraph p) e).toEuclideanLin βStar) ^ 2 *
            gammaMin ((1 / 64 : ℝ) • covMat +
              lam2 • ((graphIncMatrix (SimpleGraph.pathGraph p) e)ᵀ *
                graphIncMatrix (SimpleGraph.pathGraph p) e)) ^ 2 * (n : ℝ) /
            (σ ^ 2 * gammaMax covMat)) ^ (1 / 3 : ℝ))) : ℕ) : ℝ)) *
          Real.sqrt (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ)))
    (hReg : 8192 * (σ ^ 2 * gammaMax covMat / gammaMin ((1 / 64 : ℝ) • covMat +
        lam2 • ((graphIncMatrix (SimpleGraph.pathGraph p) e)ᵀ *
          graphIncMatrix (SimpleGraph.pathGraph p) e))) * ((2 + δ ^ 2) / (n : ℝ)) +
      (8192 + 65536 / Real.pi) *
        (σ ^ 2 * gammaMax covMat *
          EuclideanSpace.l1Norm ((graphIncMatrix (SimpleGraph.pathGraph p) e).toEuclideanLin
            βStar)) ^ (2 / 3 : ℝ) /
        gammaMin ((1 / 64 : ℝ) • covMat +
          lam2 • ((graphIncMatrix (SimpleGraph.pathGraph p) e)ᵀ *
            graphIncMatrix (SimpleGraph.pathGraph p) e)) ^ (1 / 3 : ℝ) *
        (((p : ℝ) * Real.log (p : ℝ)) ^ (1 / 3 : ℝ) / (n : ℝ) ^ (2 / 3 : ℝ)) ≤ σ ^ 2) :
    let Γ := graphIncMatrix (SimpleGraph.pathGraph p) e
    let μ := gammaMin ((1 / 64 : ℝ) • covMat + lam2 • (Γᵀ * Γ))
    let k : ℕ := Nat.max 1 (Nat.ceil (
      ((p : ℝ) * Real.log (p : ℝ) *
        EuclideanSpace.l1Norm (Γ.toEuclideanLin βStar) ^ 2 * μ ^ 2 * (n : ℝ) /
        (σ ^ 2 * gammaMax covMat)) ^ (1 / 3 : ℝ)))
    let lam1 : ℝ := (64 / Real.pi) * σ * Real.sqrt ((p : ℝ) / (k : ℝ)) *
      Real.sqrt (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ))
    let predBound : ℝ :=
      8192 * (σ ^ 2 * gammaMax covMat / μ) * ((2 + δ ^ 2) / (n : ℝ)) +
        (8192 + 65536 / Real.pi) *
          (σ ^ 2 * gammaMax covMat *
            EuclideanSpace.l1Norm (Γ.toEuclideanLin βStar)) ^ (2 / 3 : ℝ) /
          μ ^ (1 / 3 : ℝ) * (((p : ℝ) * Real.log (p : ℝ)) ^ (1 / 3 : ℝ) / (n : ℝ) ^ (2 / 3 : ℝ))
    let estBound : ℝ :=
      128 * (σ ^ 2 * gammaMax covMat / μ ^ 2) * ((2 + δ ^ 2) / (n : ℝ)) +
        ((8192 + 65536 / Real.pi) / 64) *
          (σ ^ 2 * gammaMax covMat *
            EuclideanSpace.l1Norm (Γ.toEuclideanLin βStar)) ^ (2 / 3 : ℝ) /
          μ ^ (4 / 3 : ℝ) * (((p : ℝ) * Real.log (p : ℝ)) ^ (1 / 3 : ℝ) / (n : ℝ) ^ (2 / 3 : ℝ))
    1 - thm1Const1 * Real.exp (-(n : ℝ) * thm1Const2) - 2 / ((p - 1 : ℕ) : ℝ) -
        Real.exp (-δ ^ 2 / 2) ≤
      P.real {ω | ∀ βHat : EuclideanSpace ℝ (Fin p),
        IsGENMinimizer (Y ω) (X ω) Γ lam1 lam2 βHat →
          ‖(CFC.sqrt covMat).toEuclideanLin (βHat - βStar)‖ ^ 2 ≤ predBound ∧
          ‖βHat - βStar‖ ^ 2 ≤ estBound} := by
  intro Γ μ k lam1 predBound estBound
  have hk1 : 1 ≤ k := Nat.le_max_left _ _
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
  let L := EuclideanSpace.l1Norm (Γ.toEuclideanLin βStar)
  let gmax := gammaMax covMat
  have hL_nn : 0 ≤ L := EuclideanSpace.l1Norm_nonneg _
  let A : ℝ := (p : ℝ) * Real.log (p : ℝ) * L ^ 2 * μ ^ 2 * (n : ℝ) / (σ ^ 2 * gmax)
  have hA_nn : 0 ≤ A := by dsimp only [A]; positivity
  let κ : ℝ := A ^ (1 / 3 : ℝ)
  have hκ_nn : 0 ≤ κ := Real.rpow_nonneg hA_nn _
  have hκ_le_k : κ ≤ (k : ℝ) :=
    (Nat.le_ceil κ).trans (by exact_mod_cast Nat.le_max_right 1 (Nat.ceil κ))
  have hk_le_add : (k : ℝ) ≤ 1 + κ := by
    rcases le_total 1 (Nat.ceil κ : ℕ) with h1c | hc1
    · rw [show k = Nat.ceil κ from Nat.max_eq_right h1c]
      linarith only [Nat.ceil_lt_add_one hκ_nn]
    · rw [show k = 1 from Nat.max_eq_left hc1]
      rw [Nat.cast_one]; linarith only [hκ_nn]
  have hT2_eq : σ * Real.sqrt ((p : ℝ) / (k : ℝ)) *
        Real.sqrt (gmax * Real.log (p : ℝ) / (n : ℝ)) * L =
      (σ ^ 2 * gmax * L) ^ (2 / 3 : ℝ) / μ ^ (1 / 3 : ℝ) *
        (((p : ℝ) * Real.log (p : ℝ)) ^ (1 / 3 : ℝ) / (n : ℝ) ^ (2 / 3 : ℝ)) *
        ((A ^ (1 / 2 : ℝ) * (k : ℝ) ^ (-(1 / 2 : ℝ))) / A ^ (1 / 3 : ℝ)) :=
    chain_hT2_eq hσ hCov_pos hL_nn hmu_pos hp_pos hlog_pos hn_pos hk_pos
  have hT1_κ : 8192 * (σ ^ 2 * gmax / μ) * (κ / (n : ℝ)) =
      8192 * (σ ^ 2 * gmax * L) ^ (2 / 3 : ℝ) / μ ^ (1 / 3 : ℝ) *
        (((p : ℝ) * Real.log (p : ℝ)) ^ (1 / 3 : ℝ) / (n : ℝ) ^ (2 / 3 : ℝ)) :=
    chain_hT1_kappa_eq hσ hCov_pos hL_nn hmu_pos hp_pos hlog_pos hn_pos
  have hT2_le : (65536 / Real.pi) * σ * Real.sqrt ((p : ℝ) / (k : ℝ)) *
        Real.sqrt (gmax * Real.log (p : ℝ) / (n : ℝ)) * L ≤
      (65536 / Real.pi) * (σ ^ 2 * gmax * L) ^ (2 / 3 : ℝ) / μ ^ (1 / 3 : ℝ) *
        (((p : ℝ) * Real.log (p : ℝ)) ^ (1 / 3 : ℝ) / (n : ℝ) ^ (2 / 3 : ℝ)) := by
    rcases eq_or_lt_of_le hL_nn with hL0 | hL_pos
    · have h0 : L = 0 := hL0.symm
      simp [h0, Real.zero_rpow (by norm_num : (2 / 3 : ℝ) ≠ 0)]
    · have hA_pos : 0 < A := by dsimp only [A]; positivity
      have hratio : (A ^ (1 / 2 : ℝ) * (k : ℝ) ^ (-(1 / 2 : ℝ))) / A ^ (1 / 3 : ℝ) ≤ 1 :=
        (div_le_one (Real.rpow_pos_of_pos hA_pos _)).mpr
          (rpow_one_third_inv_le_of_mul_le hA_nn hκ_le_k)
      have hfac := hT2_eq
      calc (65536 / Real.pi) * σ * Real.sqrt ((p : ℝ) / (k : ℝ)) *
            Real.sqrt (gmax * Real.log (p : ℝ) / (n : ℝ)) * L
          = (65536 / Real.pi) * (σ * Real.sqrt ((p : ℝ) / (k : ℝ)) *
              Real.sqrt (gmax * Real.log (p : ℝ) / (n : ℝ)) * L) := by ring
        _ = (65536 / Real.pi) * ((σ ^ 2 * gmax * L) ^ (2 / 3 : ℝ) / μ ^ (1 / 3 : ℝ) *
              (((p : ℝ) * Real.log (p : ℝ)) ^ (1 / 3 : ℝ) / (n : ℝ) ^ (2 / 3 : ℝ)) *
              ((A ^ (1 / 2 : ℝ) * (k : ℝ) ^ (-(1 / 2 : ℝ))) / A ^ (1 / 3 : ℝ))) := by rw [hfac]
        _ ≤ (65536 / Real.pi) * ((σ ^ 2 * gmax * L) ^ (2 / 3 : ℝ) / μ ^ (1 / 3 : ℝ) *
              (((p : ℝ) * Real.log (p : ℝ)) ^ (1 / 3 : ℝ) / (n : ℝ) ^ (2 / 3 : ℝ)) * 1) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hratio (by positivity))
              (by positivity)
        _ = (65536 / Real.pi) * (σ ^ 2 * gmax * L) ^ (2 / 3 : ℝ) / μ ^ (1 / 3 : ℝ) *
              (((p : ℝ) * Real.log (p : ℝ)) ^ (1 / 3 : ℝ) / (n : ℝ) ^ (2 / 3 : ℝ)) := by ring
  have hstep : 8192 * (σ ^ 2 * gammaMax covMat / μ) * ((1 + (k : ℝ) + δ ^ 2) / (n : ℝ)) +
        (65536 / Real.pi) * σ * Real.sqrt ((p : ℝ) / (k : ℝ)) *
          Real.sqrt (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ)) *
          EuclideanSpace.l1Norm (Γ.toEuclideanLin βStar) ≤ predBound := by
    have hT1_le : 8192 * (σ ^ 2 * gmax / μ) * ((1 + (k : ℝ) + δ ^ 2) / (n : ℝ)) ≤
        8192 * (σ ^ 2 * gmax / μ) * ((2 + δ ^ 2) / (n : ℝ)) +
          8192 * (σ ^ 2 * gmax * L) ^ (2 / 3 : ℝ) / μ ^ (1 / 3 : ℝ) *
            (((p : ℝ) * Real.log (p : ℝ)) ^ (1 / 3 : ℝ) / (n : ℝ) ^ (2 / 3 : ℝ)) := by
      calc 8192 * (σ ^ 2 * gmax / μ) * ((1 + (k : ℝ) + δ ^ 2) / (n : ℝ))
          ≤ 8192 * (σ ^ 2 * gmax / μ) * ((2 + δ ^ 2 + κ) / (n : ℝ)) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith only [hk_le_add])
              hn_pos.le) (by positivity)
        _ = 8192 * (σ ^ 2 * gmax / μ) * ((2 + δ ^ 2) / (n : ℝ)) +
              8192 * (σ ^ 2 * gmax / μ) * (κ / (n : ℝ)) := by ring
        _ = 8192 * (σ ^ 2 * gmax / μ) * ((2 + δ ^ 2) / (n : ℝ)) +
              8192 * (σ ^ 2 * gmax * L) ^ (2 / 3 : ℝ) / μ ^ (1 / 3 : ℝ) *
                (((p : ℝ) * Real.log (p : ℝ)) ^ (1 / 3 : ℝ) / (n : ℝ) ^ (2 / 3 : ℝ)) := by
          rw [hT1_κ]
    calc 8192 * (σ ^ 2 * gmax / μ) * ((1 + (k : ℝ) + δ ^ 2) / (n : ℝ)) +
          (65536 / Real.pi) * σ * Real.sqrt ((p : ℝ) / (k : ℝ)) *
            Real.sqrt (gmax * Real.log (p : ℝ) / (n : ℝ)) * L
        ≤ (8192 * (σ ^ 2 * gmax / μ) * ((2 + δ ^ 2) / (n : ℝ)) +
            8192 * (σ ^ 2 * gmax * L) ^ (2 / 3 : ℝ) / μ ^ (1 / 3 : ℝ) *
              (((p : ℝ) * Real.log (p : ℝ)) ^ (1 / 3 : ℝ) / (n : ℝ) ^ (2 / 3 : ℝ))) +
          (65536 / Real.pi) * (σ ^ 2 * gmax * L) ^ (2 / 3 : ℝ) / μ ^ (1 / 3 : ℝ) *
            (((p : ℝ) * Real.log (p : ℝ)) ^ (1 / 3 : ℝ) / (n : ℝ) ^ (2 / 3 : ℝ)) :=
          add_le_add hT1_le hT2_le
      _ = predBound := by dsimp only [predBound, gmax, L, μ]; ring
  have hest_eq : predBound / (64 * μ) = estBound := chain_pred_div_eq hmu_pos
  have hprob := hModel.probReal_chainGraph_proj_of_k e hσ hδ hp hn hk1 rfl hlam2 hlam2_ub hmu_pos
    (hstep.trans hReg)
  dsimp only at hprob
  have : IsProbabilityMeasure P := hModel.isProbability
  exact hprob.trans (measureReal_mono (fun ω hω βHat hmin ↦
    ⟨(hω βHat hmin).1.trans hstep,
     (hω βHat hmin).2.trans (hest_eq ▸ div_le_div_of_nonneg_right hstep (by positivity))⟩)
    (measure_ne_top P _))

end Papers.arxiv_2211_00292
end

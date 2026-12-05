module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulia Ferrandi, Igor V. Kravchenko,
   Michiel E. Hochstenbach, M. Rosário Oliveira, "On the trace ratio method and Fisher's
   discriminant analysis for robust multigroup classification", arXiv:2211.08120v1,
   https://arxiv.org/abs/2211.08120. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.GeneralizedSpectrum
public import PaperLib.Analysis.Matrix.TraceRatio
public import Papers.arxiv_2211_08120.BayesDiscriminant
public import Papers.arxiv_2211_08120.FisherDiscriminant
public import Papers.arxiv_2211_08120.ScatterMatrices

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Robust Scatter Estimators, Simulation Scenarios, and Range-Projected Classification

Robust multigroup scatter matrices and projected robust LDA classification, exact theoretical
scatter matrices and FDA/trace-ratio coefficient matrices for Simulation Scenarios I–IV, nullspace
removal via range projection, and full-dimension `k = p` distance and affine-equivariance contrast
in `namespace Papers.«arxiv-2211.08120»` under standard Lean axioms.

## Source correspondence (`arXiv:2211.08120v1`, `RobTRatios_v2.tex`)
- Section 4 (`\label{sec:rob}`, `\label{eq:sbsw-rob}`, Steps (i)–(iv)): `robustGlobalMean`,
  `robustBetweenScatter`, `robustWithinScatter`, `posDef_robustWithinScatter`,
  `rank_robustBetweenScatter_le`, `isPencilEigenpair_iff_mul_inv_mul`, `projectedRobustLDAScore`,
  `projectedRobustLDAScore_eq_ldaScore`, `projectedRobustLDAScore_mul_orth`.
- Section 5.1 (`\label{sec:scenarios}`, Table 1, `\label{eq:V_scenario O}`–`IV`):
  `scenarioIFDA_v2_eigenpair`, `isTraceRatioMax_scenarioI`, `isTraceRatioMax_scenarioII`,
  `errata_scenarioIII_v2_not_genEigenvector`, `scenarioIIIFDA_v2_eigenpair`,
  `scenarioIII_constRow3_genEigenvector`, `isTraceRatioMax_scenarioIII`,
  `errata_scenarioIII_tr_not_printed`, `isTraceRatioMax_scenarioIII_constRow3`,
  `isTraceRatioMax_scenarioIV`.
- Section 6 (`\label{sec:realdata}`): `compressedWithin_eq_diagonal`, `posDef_compressedWithin`,
  `isSymm_compressedBetween`, `posSemidef_compressedBetween`, `classicalBetweenScatter_proj`,
  `classicalWithinScatter_proj`, `norm_projected_sub_of_mem_stiefelMatrixSet`,
  `ldaScore_projected_affine_equivariant`,
  `exists_fda_fullDim_not_distance_preserving_and_non_equivariant_differs`.

## Formalization notes
In `arXiv:2211.08120v1`, Section 5.1, Table 1 (`\label{tab:scheme}`) gives row 3 of `M^(III)` as
`[1, 0, 1, 0]` (`B^(III) = diag(50, 9/2, 1/4)`), so `[0, 1, 0.125]ᵀ` in `\label{eq:V_scenario II}`
is not a generalized eigenvector (`errata_scenarioIII_v2_not_genEigenvector`); the exact second
generalized eigenvector is `[0, 1, -64 + √4114]ᵀ` (`scenarioIIIFDA_v2_eigenpair`), while
`[0, 1, 1/8]ᵀ` holds when row 3 of `M^(III)` is constant (`scenarioIII_constRow3_genEigenvector`).
For the `k = 2` trace-ratio maximizer of `(B^(III), W^(III))`, the optimal subspace is unique and
every maximizer satisfies `|U 1 1| < 0.146` (`isTraceRatioMax_scenarioIII`,
`errata_scenarioIII_tr_not_printed`, exact `(1, 1)` entry in `(0.145, 0.146)` and `(2, 1)` entry
in `(0.989, 0.990)`), whereas the constant-third-row matrix `diag(50, 9/2, 0)` yields a unique
optimal subspace with entries in `(0.147, 0.148)` and `(0.989, 0.990)` matching
`\label{eq:V_scenario II}` (`isTraceRatioMax_scenarioIII_constRow3`).
-/

public section
noncomputable section
namespace Papers.arxiv_2211_08120

open Matrix ProbabilityTheory
open scoped Matrix RealInnerProductSpace

private lemma vecMulVec_mulVec_eq {m : Type*} [Fintype m] (u v x : m → ℝ) :
    vecMulVec u v *ᵥ x = (v ⬝ᵥ x) • u := by
  ext i; simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma vecMulVec_neg_self {m : Type*} (u v : m → ℝ) :
    vecMulVec (u - v) (u - v) = vecMulVec (v - u) (v - u) := by
  ext i k; simp only [vecMulVec_apply, Pi.sub_apply]; ring

/-! ### 1. Robust Scatter Estimators and Projected Robust LDA Classification -/
section RobustScatter
variable {g p : ℕ}

/-- Global robust location estimator `μ̃ = ∑ j, (n_j / N) • μ̃_j` (`N = ∑ l, n_l`). -/
def robustGlobalMean (n : Fin g → ℕ) (μtilde : Fin g → Fin p → ℝ) : Fin p → ℝ :=
  ∑ j : Fin g, ((n j : ℝ) / ∑ l : Fin g, (n l : ℝ)) • μtilde j
theorem robustGlobalMean_def (n : Fin g → ℕ) (μtilde : Fin g → Fin p → ℝ) :
    robustGlobalMean n μtilde = ∑ j : Fin g, ((n j : ℝ) / ∑ l : Fin g, (n l : ℝ)) • μtilde j := by
  rfl
@[simp, grind =] theorem robustGlobalMean_apply (n : Fin g → ℕ) (μtilde : Fin g → Fin p → ℝ)
    (i : Fin p) : robustGlobalMean n μtilde i =
      ∑ j : Fin g, ((n j : ℝ) / ∑ l : Fin g, (n l : ℝ)) * μtilde j i := by
  simp [robustGlobalMean_def]
/-- Robust between-group scatter matrix `B̃ = ∑ j, (n_j / N) • (μ̃ - μ̃_j)(μ̃ - μ̃_j)ᵀ`. -/
def robustBetweenScatter (n : Fin g → ℕ) (μtilde : Fin g → Fin p → ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  ∑ j : Fin g, ((n j : ℝ) / ∑ l : Fin g, (n l : ℝ)) •
    vecMulVec (robustGlobalMean n μtilde - μtilde j) (robustGlobalMean n μtilde - μtilde j)
theorem robustBetweenScatter_def (n : Fin g → ℕ) (μtilde : Fin g → Fin p → ℝ) :
    robustBetweenScatter n μtilde = ∑ j : Fin g, ((n j : ℝ) / ∑ l : Fin g, (n l : ℝ)) •
      vecMulVec (robustGlobalMean n μtilde - μtilde j)
        (robustGlobalMean n μtilde - μtilde j) := by rfl
@[simp, grind =] theorem robustBetweenScatter_apply (n : Fin g → ℕ) (μtilde : Fin g → Fin p → ℝ)
    (i k : Fin p) : robustBetweenScatter n μtilde i k =
      ∑ j : Fin g, ((n j : ℝ) / ∑ l : Fin g, (n l : ℝ)) *
        ((robustGlobalMean n μtilde i - μtilde j i) *
          (robustGlobalMean n μtilde k - μtilde j k)) := by
  simp [robustBetweenScatter_def, Matrix.sum_apply, vecMulVec_apply]
/-- Robust within-group scatter matrix `W̃ = ∑ j, ((n_j - 1) / (N - g)) • S̃_j`. -/
def robustWithinScatter (n : Fin g → ℕ) (Stilde : Fin g → Matrix (Fin p) (Fin p) ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  ∑ j : Fin g, (((n j : ℝ) - 1) / ((∑ l : Fin g, (n l : ℝ)) - (g : ℝ))) • Stilde j
theorem robustWithinScatter_def (n : Fin g → ℕ) (Stilde : Fin g → Matrix (Fin p) (Fin p) ℝ) :
    robustWithinScatter n Stilde =
      ∑ j : Fin g, (((n j : ℝ) - 1) / ((∑ l : Fin g, (n l : ℝ)) - (g : ℝ))) • Stilde j := by rfl
@[simp, grind =] theorem robustWithinScatter_apply (n : Fin g → ℕ)
    (Stilde : Fin g → Matrix (Fin p) (Fin p) ℝ) (i k : Fin p) : robustWithinScatter n Stilde i k =
      ∑ j : Fin g, (((n j : ℝ) - 1) / ((∑ l : Fin g, (n l : ℝ)) - (g : ℝ))) * Stilde j i k := by
  simp [robustWithinScatter_def, Matrix.sum_apply]
theorem robustBetweenScatter_eq_mixtureBetweenCov (n : Fin g → ℕ) (μtilde : Fin g → Fin p → ℝ) :
    robustBetweenScatter n μtilde =
      mixtureBetweenCov (fun j ↦ (n j : ℝ) / ∑ l : Fin g, (n l : ℝ)) μtilde := by
  rw [robustBetweenScatter_def, mixtureBetweenCov_def]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [robustGlobalMean_def, ← mixtureMean_def, vecMulVec_neg_self]
theorem robustWithinScatter_eq_mixtureWithinCov (n : Fin g → ℕ)
    (Stilde : Fin g → Matrix (Fin p) (Fin p) ℝ) : robustWithinScatter n Stilde = mixtureWithinCov
      (fun j ↦ ((n j : ℝ) - 1) / ((∑ l : Fin g, (n l : ℝ)) - (g : ℝ))) Stilde := by
  rw [robustWithinScatter_def, mixtureWithinCov_def]
theorem robustBetweenScatter_sampleGroupMean {n : Fin g → ℕ}
    (x : (j : Fin g) → Fin (n j) → (Fin p → ℝ)) :
    robustBetweenScatter n (sampleGroupMean x) = classicalBetweenScatter x := by
  rw [robustBetweenScatter_def, classicalBetweenScatter_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [robustGlobalMean_def, ← sampleOverallMean_def, vecMulVec_neg_self, smul_smul, inv_mul_eq_div]
theorem robustWithinScatter_sampleGroupCov {n : Fin g → ℕ}
    (x : (j : Fin g) → Fin (n j) → (Fin p → ℝ)) :
    robustWithinScatter n (sampleGroupCov x) = samplePooledCov x := by
  rw [robustWithinScatter_def, samplePooledCov_def]
theorem isSymm_robustBetweenScatter (n : Fin g → ℕ) (μtilde : Fin g → Fin p → ℝ) :
    (robustBetweenScatter n μtilde).IsSymm := by
  rw [robustBetweenScatter_eq_mixtureBetweenCov]; exact isSymm_mixtureBetweenCov _ _
theorem posSemidef_robustBetweenScatter (n : Fin g → ℕ) (μtilde : Fin g → Fin p → ℝ) :
    (robustBetweenScatter n μtilde).PosSemidef := by
  rw [robustBetweenScatter_eq_mixtureBetweenCov]; exact posSemidef_mixtureBetweenCov
    (fun _ ↦ div_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)) _
theorem isSymm_robustWithinScatter (n : Fin g → ℕ) {Stilde : Fin g → Matrix (Fin p) (Fin p) ℝ}
    (hS : ∀ j, (Stilde j).IsSymm) : (robustWithinScatter n Stilde).IsSymm := by
  rw [robustWithinScatter_eq_mixtureWithinCov]; exact isSymm_mixtureWithinCov _ hS
theorem posSemidef_robustWithinScatter {n : Fin g → ℕ} (hn : ∀ j, 1 ≤ n j)
    {Stilde : Fin g → Matrix (Fin p) (Fin p) ℝ} (hS : ∀ j, (Stilde j).PosSemidef) :
    (robustWithinScatter n Stilde).PosSemidef := by
  have hsum : (g : ℝ) ≤ ∑ l : Fin g, (n l : ℝ) := by
    calc (g : ℝ) = ∑ _l : Fin g, (1 : ℝ) := by simp
      _ ≤ ∑ l : Fin g, (n l : ℝ) := Finset.sum_le_sum fun l _ ↦ by exact_mod_cast hn l
  rw [robustWithinScatter_eq_mixtureWithinCov]; exact posSemidef_mixtureWithinCov
    (fun j ↦ div_nonneg (by linarith [show (1 : ℝ) ≤ n j from by exact_mod_cast hn j])
      (by linarith)) hS
/-- `W̃` is symmetric positive definite when `g > 0`, `n_j ≥ 2`, and each `S̃_j` is SPD. -/
theorem posDef_robustWithinScatter (hg : 0 < g) {n : Fin g → ℕ} (hn : ∀ j, 2 ≤ n j)
    {Stilde : Fin g → Matrix (Fin p) (Fin p) ℝ} (hS : ∀ j, (Stilde j).PosDef) :
    (robustWithinScatter n Stilde).PosDef := by
  have h2g : (2 * g : ℝ) ≤ ∑ l : Fin g, (n l : ℝ) := by
    calc (2 * g : ℝ) = ∑ _l : Fin g, (2 : ℝ) := by simp [mul_comm]
      _ ≤ ∑ l : Fin g, (n l : ℝ) := Finset.sum_le_sum fun l _ ↦ by exact_mod_cast hn l
  have hden : 0 < (∑ l : Fin g, (n l : ℝ)) - (g : ℝ) := by
    linarith [show (0 : ℝ) < g from by exact_mod_cast hg]
  have hw (j : Fin g) : 0 ≤ ((n j : ℝ) - 1) / ((∑ l : Fin g, (n l : ℝ)) - (g : ℝ)) :=
    div_nonneg (by linarith [show (2 : ℝ) ≤ n j from by exact_mod_cast hn j]) hden.le
  rw [robustWithinScatter_eq_mixtureWithinCov]
  exact posDef_mixtureWithinCov hw (Finset.sum_pos' (fun j _ ↦ hw j) ⟨⟨0, hg⟩, Finset.mem_univ _,
    div_pos (by linarith [show (2 : ℝ) ≤ n ⟨0, hg⟩ from by exact_mod_cast hn ⟨0, hg⟩]) hden⟩) hS
/-- Rank bound `rank B̃ ≤ min (g - 1) p` whenever `0 < ∑ j, n_j`. -/
theorem rank_robustBetweenScatter_le {n : Fin g → ℕ} (μtilde : Fin g → Fin p → ℝ)
    (hN : 0 < ∑ j : Fin g, n j) : (robustBetweenScatter n μtilde).rank ≤ min (g - 1) p := by
  classical
  refine le_min ?_
    (by simpa [Fintype.card_fin] using (robustBetweenScatter n μtilde).rank_le_height)
  obtain ⟨j₀, -, hj₀⟩ : ∃ j₀ ∈ Finset.univ, 0 < n j₀ := by
    by_contra! h; have := Finset.sum_eq_zero fun j hj ↦ Nat.eq_zero_of_le_zero (h j hj); omega
  let N : ℝ := ∑ l : Fin g, (n l : ℝ)
  have hN_ne : N ≠ 0 := by dsimp [N]; rw [← Nat.cast_sum]; exact_mod_cast hN.ne'
  let c : Fin g → ℝ := fun j ↦ (n j : ℝ) / N
  let v : Fin g → Fin p → ℝ := fun j ↦ robustGlobalMean n μtilde - μtilde j
  have hsum_zero : ∑ j : Fin g, c j • v j = 0 := by
    ext i; simp only [c, v, N, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_sub,
      Finset.sum_sub_distrib, ← Finset.sum_mul, robustGlobalMean_apply, Pi.zero_apply,
      ← Finset.sum_div]; rw [div_self hN_ne, one_mul, sub_self]
  have hc₀ : c j₀ ≠ 0 := div_ne_zero (by exact_mod_cast hj₀.ne') hN_ne
  have hv₀ : v j₀ ∈ Submodule.span ℝ ((Finset.univ.erase j₀).image v : Set (Fin p → ℝ)) := by
    have hsplit := Finset.add_sum_erase Finset.univ (fun j ↦ c j • v j) (Finset.mem_univ j₀)
    rw [hsum_zero] at hsplit; rw [← one_smul ℝ (v j₀), ← inv_mul_cancel₀ hc₀, mul_smul,
      eq_neg_of_add_eq_zero_left hsplit, smul_neg]
    exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j hj ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_image_of_mem v hj))))
  have hspan_le : LinearMap.range (robustBetweenScatter n μtilde).mulVecLin ≤
      Submodule.span ℝ ((Finset.univ.erase j₀).image v : Set (Fin p → ℝ)) := by
    rintro y ⟨u, rfl⟩; rw [mulVecLin_apply, robustBetweenScatter_def, sum_mulVec]
    refine Submodule.sum_mem _ fun j _ ↦ ?_; rw [smul_mulVec, vecMulVec_mulVec_eq]
    refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ?_)
    by_cases hj : j = j₀
    · exact hj ▸ hv₀
    · exact Submodule.subset_span
        (Finset.mem_image_of_mem v (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩))
  change Module.finrank ℝ (LinearMap.range (robustBetweenScatter n μtilde).mulVecLin) ≤ g - 1
  exact (Submodule.finrank_mono hspan_le).trans <| (finrank_span_finset_le_card _).trans <|
    Finset.card_image_le.trans_eq (by simp [Finset.card_erase_of_mem])
/-- Equivalence between generalized eigenpairs of `(B, W)` and ordinary eigenpairs of `W⁻¹ B`. -/
theorem isPencilEigenpair_iff_mul_inv_mul {B W : Matrix (Fin p) (Fin p) ℝ} (hW : W.PosDef)
    (d : ℝ) (v : Fin p → ℝ) : IsPencilEigenpair B W d v ↔ v ≠ 0 ∧ (W⁻¹ * B) *ᵥ v = d • v := by
  have hW_det : IsUnit W.det := (isUnit_iff_isUnit_det W).mp hW.isUnit
  rw [isPencilEigenpair_iff]; refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← mulVec_mulVec, h, mulVec_smul, mulVec_mulVec, nonsing_inv_mul W hW_det, one_mulVec]
  · calc B *ᵥ v = (W * (W⁻¹ * B)) *ᵥ v := by
          rw [← Matrix.mul_assoc, mul_nonsing_inv W hW_det, Matrix.one_mul]
      _ = d • (W *ᵥ v) := by rw [← mulVec_mulVec, h, mulVec_smul]
/-- Projected robust LDA classification score `‖Vᵀ x₀ - μ̃_{Uj}‖_{W̃_U⁻¹}² - 2 log (n_j / N)`. -/
def projectedRobustLDAScore {k : ℕ} (n : Fin g → ℕ) (V : Matrix (Fin p) (Fin k) ℝ)
    (μU : Fin g → Fin k → ℝ) (WU : Matrix (Fin k) (Fin k) ℝ) (x₀ : Fin p → ℝ) (j : Fin g) : ℝ :=
  mahalanobisSq (WithLp.toLp 2 (μU j)) WU (WithLp.toLp 2 (Vᵀ *ᵥ x₀)) -
    2 * Real.log ((n j : ℝ) / ∑ l : Fin g, (n l : ℝ))
theorem projectedRobustLDAScore_def {k : ℕ} (n : Fin g → ℕ) (V : Matrix (Fin p) (Fin k) ℝ)
    (μU : Fin g → Fin k → ℝ) (WU : Matrix (Fin k) (Fin k) ℝ) (x₀ : Fin p → ℝ) :
    projectedRobustLDAScore n V μU WU x₀ = fun j ↦
      mahalanobisSq (WithLp.toLp 2 (μU j)) WU (WithLp.toLp 2 (Vᵀ *ᵥ x₀)) -
        2 * Real.log ((n j : ℝ) / ∑ l : Fin g, (n l : ℝ)) := by rfl
@[simp, grind =] theorem projectedRobustLDAScore_apply {k : ℕ} (n : Fin g → ℕ)
    (V : Matrix (Fin p) (Fin k) ℝ) (μU : Fin g → Fin k → ℝ) (WU : Matrix (Fin k) (Fin k) ℝ)
    (x₀ : Fin p → ℝ) (j : Fin g) : projectedRobustLDAScore n V μU WU x₀ j =
      mahalanobisSq (WithLp.toLp 2 (μU j)) WU (WithLp.toLp 2 (Vᵀ *ᵥ x₀)) -
        2 * Real.log ((n j : ℝ) / ∑ l : Fin g, (n l : ℝ)) := by rfl
theorem projectedRobustLDAScore_eq_ldaScore {k : ℕ} (n : Fin g → ℕ) (V : Matrix (Fin p) (Fin k) ℝ)
    (μU : Fin g → Fin k → ℝ) (WU : Matrix (Fin k) (Fin k) ℝ) (x₀ : Fin p → ℝ) (j : Fin g) :
    projectedRobustLDAScore n V μU WU x₀ j =
      ldaScore (fun l : Fin g ↦ (n l : ℝ) / ∑ m : Fin g, (n m : ℝ))
        (fun l ↦ WithLp.toLp 2 (μU l)) WU (WithLp.toLp 2 (Vᵀ *ᵥ x₀)) j := by
  rw [projectedRobustLDAScore_apply, ldaScore_def]
/-- Orthogonal basis invariance of `projectedRobustLDAScore` under `V ↦ V * Q` (`Q ∈ S_{k, k}`). -/
theorem projectedRobustLDAScore_mul_orth {k : ℕ} (n : Fin g → ℕ) (V : Matrix (Fin p) (Fin k) ℝ)
    (μU : Fin g → Fin k → ℝ) (WU : Matrix (Fin k) (Fin k) ℝ) {Q : Matrix (Fin k) (Fin k) ℝ}
    (hQ : Q ∈ stiefelMatrixSet (Fin k) (Fin k)) (x₀ : Fin p → ℝ) (j : Fin g) :
    projectedRobustLDAScore n (V * Q) (fun l ↦ Qᵀ *ᵥ μU l) (Qᵀ * WU * Q) x₀ j =
      projectedRobustLDAScore n V μU WU x₀ j := by
  have hQt_det : IsUnit (Qᵀ).det := by
    have hdet := congrArg Matrix.det (isOrthonormalCols_iff.mp hQ)
    rw [det_mul, det_transpose, det_one] at hdet; rw [det_transpose]
    exact IsUnit.of_mul_eq_one Q.det hdet
  have hlin (z : Fin k → ℝ) :
      (Qᵀ).toEuclideanLin (WithLp.toLp 2 z) + 0 = WithLp.toLp 2 (Qᵀ *ᵥ z) := by rw [add_zero]; rfl
  have hcov : Qᵀ * WU * (Qᵀ)ᵀ = Qᵀ * WU * Q := by rw [transpose_transpose]
  have hproj : (V * Q)ᵀ *ᵥ x₀ = Qᵀ *ᵥ (Vᵀ *ᵥ x₀) := by rw [transpose_mul, mulVec_mulVec]
  simp only [projectedRobustLDAScore_apply, hproj, sub_left_inj]
  rw [← hlin (μU j), ← hlin (Vᵀ *ᵥ x₀), ← hcov]
  exact mahalanobisSq_affine hQt_det (WithLp.toLp 2 (μU j)) 0 (WithLp.toLp 2 (Vᵀ *ᵥ x₀))
end RobustScatter

/-! ### 2. Simulation Scenarios I–IV and Theoretical Coefficient Matrices -/
section Scenarios
private lemma isTraceRatioMax_of_orth_diag {n : Type*} [Fintype n] [DecidableEq n]
    {B W Q : Matrix n n ℝ} {d : n → ℝ} {k : ℕ} {V : Matrix n (Fin k) ℝ} {ρ : ℝ}
    (hW : W.PosDef) (hk1 : 1 ≤ k) (hQ : Qᵀ * Q = 1) (hH : Qᵀ * (B - ρ • W) * Q = diagonal d)
    (S : Finset n) (hS_card : S.card = k) (μ : ℝ) (hS_ge : ∀ r ∈ S, μ ≤ d r)
    (hS_lt : ∀ r, r ∉ S → d r < μ) (hd_sum : ∑ r ∈ S, d r = 0)
    (hV : V ∈ stiefelMatrixSet n (Fin k)) (htrV : (Vᵀ * (B - ρ • W) * V).trace = 0) :
    IsTraceRatioMax B W V ∧ traceRatio B W V = ρ ∧ traceRatioOpt B W k = ρ ∧
      HasUniqueTraceRatioSubspace B W k := by
  have hQQt : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQ
  have hproj_id (U : Matrix n (Fin k) ℝ) (hU : U ∈ stiefelMatrixSet n (Fin k)) :
      let P : Matrix n n ℝ := (Qᵀ * U) * (Qᵀ * U)ᵀ
      (∀ r, ∑ s : n, (P r s) ^ 2 = P r r) ∧ (∀ r, 0 ≤ P r r) ∧ (∀ r, P r r ≤ 1) ∧
        (∑ r ∈ S, (1 - P r r) = ∑ r ∈ Sᶜ, P r r) ∧
        ∑ r ∈ S, d r - (Uᵀ * (B - ρ • W) * U).trace =
          ∑ r ∈ S, (d r - μ) * (1 - P r r) + ∑ r ∈ Sᶜ, (μ - d r) * P r r := by
    let W_U : Matrix n (Fin k) ℝ := Qᵀ * U
    have hWU : W_Uᵀ * W_U = 1 := by
      calc W_Uᵀ * W_U = Uᵀ * (Q * Qᵀ) * U := by
            simp only [W_U, transpose_mul, transpose_transpose, Matrix.mul_assoc]
        _ = 1 := by rw [hQQt, Matrix.mul_one, isOrthonormalCols_iff.mp hU]
    let P : Matrix n n ℝ := W_U * W_Uᵀ
    have hP_symm : Pᵀ = P := by dsimp [P]; rw [transpose_mul, transpose_transpose]
    have hP_idem : P * P = P := by
      dsimp [P]; rw [Matrix.mul_assoc, ← Matrix.mul_assoc W_Uᵀ W_U, hWU, Matrix.one_mul]
    have hP_row (r : n) : ∑ s : n, (P r s) ^ 2 = P r r := by
      calc ∑ s : n, (P r s) ^ 2 = (P * P) r r := by
            rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun s _ ↦ by
              rw [show P s r = P r s from congr_fun₂ hP_symm r s, sq]
        _ = P r r := by rw [hP_idem]
    have hP_nonneg (r : n) : 0 ≤ P r r := by
      dsimp [P]; rw [Matrix.mul_apply]
      exact Finset.sum_nonneg fun _ _ ↦ by rw [transpose_apply]; exact mul_self_nonneg _
    have hP_le_one (r : n) : P r r ≤ 1 := by
      nlinarith [(Finset.single_le_sum (fun s _ ↦ sq_nonneg (P r s)) (Finset.mem_univ r)).trans_eq
        (hP_row r)]
    have hP_sum : ∑ r : n, P r r = (k : ℝ) := by
      change P.trace = (k : ℝ); dsimp [P]; rw [trace_mul_comm, hWU, trace_one, Fintype.card_fin]
    have htrU : (Uᵀ * (B - ρ • W) * U).trace = ∑ r : n, d r * P r r := by
      have hU_eq : U = Q * W_U := by dsimp [W_U]; rw [← Matrix.mul_assoc, hQQt, Matrix.one_mul]
      conv_lhs => rw [hU_eq]
      have h1 : ((Q * W_U)ᵀ * (B - ρ • W) * (Q * W_U)).trace =
          (W_Uᵀ * diagonal d * W_U).trace := by rw [transpose_mul, ← hH]; simp [Matrix.mul_assoc]
      rw [h1, Matrix.mul_assoc, trace_mul_comm W_Uᵀ, Matrix.mul_assoc]
      change (diagonal d * P).trace = _; simp [Matrix.trace, diagonal_mul]
    have hsplit_P := (Finset.sum_add_sum_compl S (fun r ↦ P r r)).trans hP_sum
    have hsplit_d := Finset.sum_add_sum_compl S (fun r ↦ d r * P r r)
    have hbal : ∑ r ∈ S, (1 - P r r) = ∑ r ∈ Sᶜ, P r r := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, hS_card, nsmul_eq_mul, mul_one]; linarith
    have h1 : ∑ r ∈ S, (d r - μ) * (1 - P r r) =
        ∑ r ∈ S, d r - ∑ r ∈ S, d r * P r r - μ * ∑ r ∈ Sᶜ, P r r := by
      rw [← hbal]; calc ∑ r ∈ S, (d r - μ) * (1 - P r r)
          = ∑ r ∈ S, (d r - d r * P r r - μ * (1 - P r r)) :=
              Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = ∑ r ∈ S, d r - ∑ r ∈ S, d r * P r r - μ * ∑ r ∈ S, (1 - P r r) := by
              simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
    have h2 : ∑ r ∈ Sᶜ, (μ - d r) * P r r = μ * ∑ r ∈ Sᶜ, P r r - ∑ r ∈ Sᶜ, d r * P r r := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    exact ⟨hP_row, hP_nonneg, hP_le_one, hbal, by linarith⟩
  have htr_sub (U : Matrix n (Fin k) ℝ) :
      (Uᵀ * (B - ρ • W) * U).trace = (Uᵀ * B * U).trace - ρ * (Uᵀ * W * U).trace := by
    rw [Matrix.mul_sub, Matrix.sub_mul, trace_sub, Matrix.mul_smul, Matrix.smul_mul, trace_smul,
      smul_eq_mul]
  have hρ : traceRatio B W V = ρ := by
    rw [traceRatio_def, div_eq_iff (trace_transpose_mul_pos_of_posDef hW hk1 hV).ne']
    linarith [htr_sub V]
  have hRay : IsRayleighStiefelMax (B - traceRatio B W V • W) V := by
    rw [hρ, isRayleighStiefelMax_iff]; refine ⟨hV, fun U hU ↦ ?_⟩
    change (Uᵀ * (B - ρ • W) * U).trace ≤ (Vᵀ * (B - ρ • W) * V).trace; rw [htrV, ← hd_sum]
    obtain ⟨_, hP_nn, hP_le, _, hident⟩ := hproj_id U hU
    have hgap := add_nonneg
      (Finset.sum_nonneg fun r hr ↦ mul_nonneg (sub_nonneg.mpr (hS_ge r hr))
        (sub_nonneg.mpr (hP_le r)))
      (Finset.sum_nonneg fun r hr ↦ mul_nonneg (sub_nonneg.mpr (hS_lt r
        (Finset.mem_compl.mp hr)).le) (hP_nn r))
    linarith
  have hMax : IsTraceRatioMax B W V := (isTraceRatioMax_iff_isRayleighStiefelMax fun _ hU ↦
    trace_transpose_mul_pos_of_posDef hW hk1 hU).mpr hRay
  have hOpt : traceRatioOpt B W k = ρ := hMax.traceRatio_eq_traceRatioOpt.symm.trans hρ
  have hproj (U : Matrix n (Fin k) ℝ) (hMaxU : IsTraceRatioMax B W U) :
      orthonormalProjMat U = Q * diagonal (fun r ↦ if r ∈ S then (1 : ℝ) else 0) * Qᵀ := by
    have hU := hMaxU.mem_stiefelMatrixSet
    have hρU : traceRatio B W U = ρ := hMaxU.traceRatio_eq_traceRatioOpt.trans hOpt
    rw [traceRatio_def] at hρU
    have htrU : (Uᵀ * (B - ρ • W) * U).trace = 0 := by
      linarith [htr_sub U, (div_eq_iff (trace_transpose_mul_pos_of_posDef hW hk1 hU).ne').mp hρU]
    obtain ⟨hP_row, hP_nn, hP_le, hbal, hident⟩ := hproj_id U hU
    set P : Matrix n n ℝ := (Qᵀ * U) * (Qᵀ * U)ᵀ
    have hSc_zero : ∑ r ∈ Sᶜ, (μ - d r) * P r r = 0 := by
      linarith [Finset.sum_nonneg fun r hr ↦
          mul_nonneg (sub_nonneg.mpr (hS_ge r hr)) (sub_nonneg.mpr (hP_le r)),
        Finset.sum_nonneg fun r hr ↦
          mul_nonneg (sub_nonneg.mpr (hS_lt r (Finset.mem_compl.mp hr)).le) (hP_nn r)]
    have hP_zero (r : n) (hr : r ∉ S) : P r r = 0 := by
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun t ht ↦
        mul_nonneg (sub_nonneg.mpr (hS_lt t (Finset.mem_compl.mp ht)).le) (hP_nn t)).mp
        hSc_zero r (Finset.mem_compl.mpr hr)
      exact (mul_eq_zero.mp hterm).resolve_left (sub_pos.mpr (hS_lt r hr)).ne'
    have hP_one (r : n) (hr : r ∈ S) : P r r = 1 := by
      have hsum0 : ∑ t ∈ S, (1 - P t t) = 0 := by
        rw [hbal]; exact Finset.sum_eq_zero fun t ht ↦ hP_zero t (Finset.mem_compl.mp ht)
      linarith [(Finset.sum_eq_zero_iff_of_nonneg fun t _ ↦ sub_nonneg.mpr (hP_le t)).mp hsum0 r hr]
    have hP_diag : P = diagonal (fun r ↦ if r ∈ S then (1 : ℝ) else 0) := by
      ext r s; by_cases hrs : r = s
      · subst hrs; by_cases hr : r ∈ S <;> simp [hr, hP_one, hP_zero]
      · simp only [diagonal_apply_ne _ hrs]
        have hdiag_sq : (P r r) ^ 2 = P r r := by
          by_cases hr : r ∈ S <;> simp [hr, hP_one, hP_zero]
        have herase : ∑ t ∈ Finset.univ.erase r, (P r t) ^ 2 = 0 := by
          linarith [hP_row r, Finset.add_sum_erase Finset.univ (fun t ↦ (P r t) ^ 2)
            (Finset.mem_univ r)]
        exact sq_eq_zero_iff.mp <| (Finset.sum_eq_zero_iff_of_nonneg fun t _ ↦ sq_nonneg (P r t)).mp
          herase s (Finset.mem_erase.mpr ⟨Ne.symm hrs, Finset.mem_univ s⟩)
    rw [orthonormalProjMat_def, ← hP_diag]
    calc U * Uᵀ = (Q * (Qᵀ * U)) * (Q * (Qᵀ * U))ᵀ := by
          rw [← Matrix.mul_assoc, hQQt, Matrix.one_mul]
      _ = Q * P * Qᵀ := by simp only [P, transpose_mul, transpose_transpose, Matrix.mul_assoc]
  exact ⟨hMax, hρ, hOpt,
    (hasUniqueTraceRatioSubspace_iff _ _ _).mpr fun V₁ V₂ h₁ h₂ ↦ by rw [hproj V₁ h₁, hproj V₂ h₂]⟩
private lemma posDef_three_blockDiag {a b c : ℝ} (ha : 0 < a) (hdet : b ^ 2 < a * c) :
    (!![1, 0, 0; 0, a, b; 0, b, c] : Matrix (Fin 3) (Fin 3) ℝ).PosDef := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, a, b; 0, b, c]
  have hsymm : M.IsHermitian := by
    rw [isHermitian_iff_isSymm]; ext i j; fin_cases i <;> fin_cases j <;> simp [M]
  refine PosDef.of_dotProduct_mulVec_pos hsymm fun v hv ↦ ?_
  have hquad : star v ⬝ᵥ M *ᵥ v =
      (v 0) ^ 2 + ((a * (v 1) + b * (v 2)) ^ 2 + (a * c - b ^ 2) * (v 2) ^ 2) / a := by
    simp [M, Fin.sum_univ_three, mulVec, dotProduct]; field_simp [ha.ne']; ring
  rw [hquad]; by_cases h2 : v 2 = 0
  · by_cases h1 : v 1 = 0
    · have h0 : v 0 ≠ 0 := fun h0 ↦ hv (by ext i; fin_cases i <;> simp [h0, h1, h2])
      have hsq : 0 < (v 0) ^ 2 := sq_pos_of_ne_zero h0; rw [h1, h2]; norm_num; linarith
    · have hsq : 0 < (a * v 1 + b * 0) ^ 2 + (a * c - b ^ 2) * 0 ^ 2 := by
        nlinarith [sq_pos_of_ne_zero (mul_ne_zero ha.ne' h1)]
      rw [h2]; linarith [div_pos hsq ha, sq_nonneg (v 0)]
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (div_pos (add_pos_of_nonneg_of_pos (sq_nonneg _)
      (mul_pos (sub_pos.mpr hdet) (sq_pos_of_ne_zero h2))) ha)
private lemma unit_vec_bounds {ρ r r_lo r_hi a₂ b₂ a₃ b₃ : ℝ} (hρ : 0 < ρ) (hr : 0 < r)
    (hlo : (r_lo * ρ) ^ 2 < r ^ 2) (hhi : r ^ 2 < (r_hi * ρ) ^ 2)
    (ha₂ : 0 ≤ a₂) (hb₂ : 0 ≤ b₂) (ha₃ : 0 ≤ a₃) (hb₃ : 0 ≤ b₃) (hb₃1 : b₃ ≤ 1)
    (h1 : a₂ ^ 2 * (1 + r_hi ^ 2) < 1) (h2 : 1 < b₂ ^ 2 * (1 + r_lo ^ 2))
    (h3 : a₃ ^ 2 * (1 + r_lo ^ 2) < r_lo ^ 2) (h4 : r_hi ^ 2 < b₃ ^ 2 * (1 + r_hi ^ 2)) :
    a₂ < ρ / Real.sqrt (ρ ^ 2 + r ^ 2) ∧ ρ / Real.sqrt (ρ ^ 2 + r ^ 2) < b₂ ∧
      a₃ < r / Real.sqrt (ρ ^ 2 + r ^ 2) ∧ r / Real.sqrt (ρ ^ 2 + r ^ 2) < b₃ := by
  have hN : 0 < ρ ^ 2 + r ^ 2 := by positivity
  have hsN := Real.sqrt_pos.mpr hN; have hρ2 := sq_pos_of_pos hρ
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ hsN, ← sq_lt_sq₀ (by positivity) hρ.le, mul_pow, Real.sq_sqrt hN.le]
    nlinarith [sq_nonneg a₂, mul_lt_mul_of_pos_right h1 hρ2]
  · rw [div_lt_iff₀ hsN, ← sq_lt_sq₀ hρ.le (by positivity), mul_pow, Real.sq_sqrt hN.le]
    nlinarith [sq_nonneg b₂, mul_lt_mul_of_pos_right h2 hρ2]
  · rw [lt_div_iff₀ hsN, ← sq_lt_sq₀ (by positivity) hr.le, mul_pow, Real.sq_sqrt hN.le]
    have ha3 : 0 ≤ 1 - a₃ ^ 2 := by nlinarith [sq_nonneg r_lo, sq_nonneg a₃]
    nlinarith [mul_lt_mul_of_pos_right h3 hρ2, mul_le_mul_of_nonneg_left hlo.le ha3]
  · rw [div_lt_iff₀ hsN, ← sq_lt_sq₀ hr.le (by positivity), mul_pow, Real.sq_sqrt hN.le]
    have hb3 : 0 ≤ 1 - b₃ ^ 2 := by nlinarith
    nlinarith [mul_lt_mul_of_pos_right h4 hρ2, mul_le_mul_of_nonneg_left hhi.le hb3]
/-- Equal class prior weights `p_j = 1 / 4` across the four groups. -/
def scenarioWeights : Fin 4 → ℝ := fun _ ↦ 1 / 4
theorem scenarioWeights_def : scenarioWeights = fun _ : Fin 4 ↦ (1 / 4 : ℝ) := by rfl
@[simp, grind =] theorem scenarioWeights_apply (j : Fin 4) : scenarioWeights j = 1 / 4 := by rfl

/-! #### Scenario I (`\label{eq:V_scenario O}`) -/
/-- Regular group mean vectors `M^(I) = [μ_1^(I), …, μ_4^(I)]` for Scenario I. -/
def scenarioIMean : Fin 4 → Fin 3 → ℝ := ![![15, 3, 0], ![15, -3, 0], ![0, 0, 2], ![0, 0, -2]]
/-- Common group covariance matrices `Σ_j^(I)` across all four groups in Scenario I. -/
def scenarioICov : Fin 4 → Matrix (Fin 3) (Fin 3) ℝ :=
  fun _ ↦ !![1, 0, 0; 0, 1, -1 / 4; 0, -1 / 4, 1]
/-- Theoretical between-group scatter matrix `B^(I)` for Scenario I. -/
def scenarioIBetween : Matrix (Fin 3) (Fin 3) ℝ := mixtureBetweenCov scenarioWeights scenarioIMean
/-- Theoretical within-group scatter matrix `W^(I)` for Scenario I. -/
def scenarioIWithin : Matrix (Fin 3) (Fin 3) ℝ := mixtureWithinCov scenarioWeights scenarioICov
theorem scenarioIBetween_eq : scenarioIBetween = diagonal ![225 / 4, 9 / 2, 2] := by
  ext i k; fin_cases i <;> fin_cases k <;>
    simp [scenarioIBetween, scenarioIMean, Fin.sum_univ_four] <;> norm_num
theorem scenarioIWithin_eq : scenarioIWithin = !![1, 0, 0; 0, 1, -1 / 4; 0, -1 / 4, 1] := by
  ext i k; fin_cases i <;> fin_cases k <;> simp [scenarioIWithin, scenarioICov]
theorem posDef_scenarioIWithin : scenarioIWithin.PosDef := by
  rw [scenarioIWithin_eq]; exact posDef_three_blockDiag (by norm_num) (by norm_num)
theorem qdaScore_scenarioI_le_iff (x : EuclideanSpace ℝ (Fin 3)) (i j : Fin 4) :
    qdaScore scenarioWeights (fun l ↦ WithLp.toLp 2 (scenarioIMean l)) scenarioICov x i ≤
      qdaScore scenarioWeights (fun l ↦ WithLp.toLp 2 (scenarioIMean l)) scenarioICov x j ↔
    ldaScore scenarioWeights (fun l ↦ WithLp.toLp 2 (scenarioIMean l)) scenarioIWithin x i ≤
      ldaScore scenarioWeights (fun l ↦ WithLp.toLp 2 (scenarioIMean l)) scenarioIWithin x j := by
  have hcov : scenarioICov = fun _ ↦ scenarioIWithin := by funext l; rw [scenarioIWithin_eq]; rfl
  rw [hcov]; exact qdaScore_const_cov_le_iff _ _ _ x i j
theorem scenarioIFDA_e1_eigenpair :
    IsPencilEigenpair scenarioIBetween scenarioIWithin (225 / 4) ![1, 0, 0] := by
  rw [isPencilEigenpair_iff, scenarioIBetween_eq, scenarioIWithin_eq]
  refine ⟨by intro h; have h0 := congrFun h 0; norm_num at h0, ?_⟩
  ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_three]
/-- Second and third generalized eigenpairs of `(B^(I), W^(I))`, with second generalized
eigenvector `![0, 1, (-5 + √34) / 2]` having third coordinate in `(0.415, 0.416)`. -/
theorem scenarioIFDA_v2_eigenpair :
    IsPencilEigenpair scenarioIBetween scenarioIWithin ((52 + 4 * Real.sqrt 34) / 15)
        ![0, 1, (-5 + Real.sqrt 34) / 2] ∧
      IsPencilEigenpair scenarioIBetween scenarioIWithin ((52 - 4 * Real.sqrt 34) / 15)
        ![0, 1, (-5 - Real.sqrt 34) / 2] ∧
      (52 - 4 * Real.sqrt 34) / 15 < (52 + 4 * Real.sqrt 34) / 15 ∧
      (52 + 4 * Real.sqrt 34) / 15 < 225 / 4 ∧
      (415 / 1000 : ℝ) < (-5 + Real.sqrt 34) / 2 ∧ (-5 + Real.sqrt 34) / 2 < (416 / 1000 : ℝ) := by
  have hs34_sq : Real.sqrt 34 ^ 2 = 34 := Real.sq_sqrt (by norm_num)
  have hs34_lo : (5830 / 1000 : ℝ) < Real.sqrt 34 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hs34_hi : Real.sqrt 34 < (5832 / 1000 : ℝ) := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  refine ⟨?_, ?_, by linarith, by linarith, by linarith, by linarith⟩ <;>
    (rw [isPencilEigenpair_iff, scenarioIBetween_eq, scenarioIWithin_eq]
     refine ⟨by intro h; have h1 := congrFun h 1; norm_num at h1, ?_⟩
     ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_three] <;> nlinarith [hs34_sq])
/-- Exact optimal trace ratio value `ρ* = 272 / 9 + √58219 / 63` for Scenario I (`k = 2`). -/
def scenarioITRVal : ℝ := 272 / 9 + Real.sqrt 58219 / 63
theorem scenarioITRVal_def : scenarioITRVal = 272 / 9 + Real.sqrt 58219 / 63 := by rfl
/-- Exact `(1, 1)` entry `u_2` of the Scenario I trace-ratio maximizer `V_TR^(I)`. -/
def scenarioITR_u2 : ℝ :=
  scenarioITRVal / Real.sqrt (scenarioITRVal ^ 2 + (8 * scenarioITRVal - 243) ^ 2)
/-- Exact `(2, 1)` entry `u_3` of the Scenario I trace-ratio maximizer `V_TR^(I)`. -/
def scenarioITR_u3 : ℝ :=
  (8 * scenarioITRVal - 243) / Real.sqrt (scenarioITRVal ^ 2 + (8 * scenarioITRVal - 243) ^ 2)
/-- Theoretical trace-ratio coefficient matrix `V_TR^(I)` for Scenario I. -/
def scenarioITRMat : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 0, scenarioITR_u2; 0, scenarioITR_u3]
theorem scenarioITRMat_def :
    scenarioITRMat = !![1, 0; 0, scenarioITR_u2; 0, scenarioITR_u3] := by rfl

/-- Global trace-ratio optimality for Scenario I (`ρ* = 272 / 9 + √58219 / 63`, with
`u_2 ∈ (0.756, 0.757)` and `u_3 ∈ (0.653, 0.654)`). -/
theorem isTraceRatioMax_scenarioI :
    IsTraceRatioMax scenarioIBetween scenarioIWithin scenarioITRMat ∧
      traceRatio scenarioIBetween scenarioIWithin scenarioITRMat = scenarioITRVal ∧
      traceRatioOpt scenarioIBetween scenarioIWithin 2 = scenarioITRVal ∧
      (756 / 1000 : ℝ) < scenarioITR_u2 ∧ scenarioITR_u2 < (757 / 1000 : ℝ) ∧
      (653 / 1000 : ℝ) < scenarioITR_u3 ∧ scenarioITR_u3 < (654 / 1000 : ℝ) := by
  set ρ := scenarioITRVal; set u₂ := scenarioITR_u2; set u₃ := scenarioITR_u3
  have hs_sq : Real.sqrt 58219 ^ 2 = 58219 := Real.sq_sqrt (by norm_num)
  have hs_lo : (1206 / 5 : ℝ) < Real.sqrt 58219 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hs_hi : Real.sqrt 58219 < (2413 / 10 : ℝ) := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hρ_lo : (272 / 9 + (1206 / 5) / 63 : ℝ) < ρ := by dsimp [ρ, scenarioITRVal]; linarith
  have hρ_hi : ρ < (272 / 9 + (2413 / 10) / 63 : ℝ) := by dsimp [ρ, scenarioITRVal]; linarith
  have hρ_quad : 63 * ρ ^ 2 - 3808 * ρ + 56619 = 0 := by
    dsimp [ρ, scenarioITRVal]; ring_nf; linarith [hs_sq]
  set N : ℝ := ρ ^ 2 + (8 * ρ - 243) ^ 2
  have hN_pos : 0 < N := by dsimp [N]; nlinarith
  have hu_unit : u₂ ^ 2 + u₃ ^ 2 = 1 := by
    dsimp [u₂, u₃, scenarioITR_u2, scenarioITR_u3, N, ρ]
    rw [div_pow, div_pow, ← add_div, Real.sq_sqrt hN_pos.le, div_self hN_pos.ne']
  have hu_rel : ρ * u₃ = (8 * ρ - 243) * u₂ := by
    dsimp [u₂, u₃, scenarioITR_u2, scenarioITR_u3, N, ρ]; ring
  have hu_eig2 : ρ * u₂ + (233 - 8 * ρ) * u₃ = 0 := by
    have hnum : ρ * ρ + (233 - 8 * ρ) * (8 * ρ - 243) = 0 := by linear_combination -hρ_quad
    calc ρ * u₂ + (233 - 8 * ρ) * u₃
        = (ρ * ρ + (233 - 8 * ρ) * (8 * ρ - 243)) / Real.sqrt N := by
            dsimp [u₂, u₃, scenarioITR_u2, scenarioITR_u3, N, ρ]; ring
      _ = 0 := by rw [hnum, zero_div]
  let Q : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, u₂, -u₃; 0, u₃, u₂]
  let d : Fin 3 → ℝ := ![225 / 4 - ρ, ρ - 225 / 4, 251 / 4 - 3 * ρ]
  have hQtQ : Qᵀ * Q = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Q, Matrix.mul_apply, Fin.sum_univ_three] <;> nlinarith [hu_unit]
  have hHQ : (scenarioIBetween - ρ • scenarioIWithin) * Q = Q * diagonal d := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Q, d, scenarioIBetween_eq, scenarioIWithin_eq, Matrix.mul_apply, Fin.sum_univ_three]
    · linear_combination (1 / 4) * hu_rel
    · linear_combination (1 / 4) * hu_eig2
    · linear_combination (1 / 4) * hu_eig2
    · linear_combination -(1 / 4) * hu_rel
  have hQHQ : Qᵀ * (scenarioIBetween - ρ • scenarioIWithin) * Q = diagonal d := by
    rw [Matrix.mul_assoc, hHQ, ← Matrix.mul_assoc, hQtQ, Matrix.one_mul]
  have hV_st : scenarioITRMat ∈ stiefelMatrixSet (Fin 3) (Fin 2) := by
    rw [mem_stiefelMatrixSet_iff, isOrthonormalCols_iff]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [scenarioITRMat_def, Matrix.mul_apply, Fin.sum_univ_three]; nlinarith [hu_unit]
  have htrV : (scenarioITRMatᵀ * (scenarioIBetween - ρ • scenarioIWithin) *
      scenarioITRMat).trace = 0 := by
    simp [scenarioITRMat_def, scenarioIBetween_eq, scenarioIWithin_eq, Matrix.trace,
      Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_three]
    linear_combination (ρ - 225 / 4) * hu_unit + (1 / 4) * u₂ * hu_rel + (1 / 4) * u₃ * hu_eig2
  let S : Finset (Fin 3) := {0, 1}
  obtain ⟨hMax, hRatio, hOpt, -⟩ := isTraceRatioMax_of_orth_diag posDef_scenarioIWithin
    (by decide : 1 ≤ 2) hQtQ hQHQ S (by decide) (ρ - 225 / 4)
    (by intro r hr; fin_cases r <;> simp [S, d] at hr ⊢; linarith)
    (by intro r hr; fin_cases r <;> simp [S, d] at hr ⊢; linarith) (by simp [S, d]) hV_st htrV
  have hbd := unit_vec_bounds (ρ := ρ) (r := 8 * ρ - 243) (r_lo := 8635 / 10000)
    (r_hi := 8640 / 10000) (a₂ := 756 / 1000) (b₂ := 757 / 1000) (a₃ := 653 / 1000)
    (b₃ := 654 / 1000) (by linarith) (by linarith) (by nlinarith) (by nlinarith) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  exact ⟨hMax, hRatio, hOpt, hbd.1, hbd.2.1, hbd.2.2.1, hbd.2.2.2⟩
/-! #### Scenario II (`\label{eq:V_scenario I}`) -/
/-- Regular group mean vectors `M^(II) = [μ_1^(II), …, μ_4^(II)]` for Scenario II. -/
def scenarioIIMean : Fin 4 → Fin 3 → ℝ := ![![0, -3, 0], ![0, 3, 0], ![3, 0, 1], ![-3, 0, 1]]
/-- Group covariance matrices `Σ_j^(II)` for Scenario II. -/
def scenarioIICov : Fin 4 → Matrix (Fin 3) (Fin 3) ℝ :=
  ![diagonal ![1, 3, 1], diagonal ![1, 3, 1], diagonal ![3, 1, 3], diagonal ![3, 1, 3]]
/-- Theoretical between-group scatter matrix `B^(II)` for Scenario II. -/
def scenarioIIBetween : Matrix (Fin 3) (Fin 3) ℝ := mixtureBetweenCov scenarioWeights scenarioIIMean
/-- Theoretical within-group scatter matrix `W^(II)` for Scenario II. -/
def scenarioIIWithin : Matrix (Fin 3) (Fin 3) ℝ := mixtureWithinCov scenarioWeights scenarioIICov
/-- Common theoretical projection matrix `V_FDA^(II) = V_TR^(II)` onto the first two coordinates. -/
def scenarioIIProj : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 0, 1; 0, 0]
theorem scenarioIIProj_def : scenarioIIProj = !![1, 0; 0, 1; 0, 0] := by rfl
theorem scenarioIIBetween_eq : scenarioIIBetween = diagonal ![9 / 2, 9 / 2, 1 / 4] := by
  ext i k; fin_cases i <;> fin_cases k <;>
    simp [scenarioIIBetween, scenarioIIMean, Fin.sum_univ_four] <;> norm_num
theorem scenarioIIWithin_eq : scenarioIIWithin = (2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext i k; fin_cases i <;> fin_cases k <;>
    simp [scenarioIIWithin, scenarioIICov, Fin.sum_univ_four] <;> norm_num
theorem posDef_scenarioIIWithin : scenarioIIWithin.PosDef := by
  rw [scenarioIIWithin_eq]; exact PosDef.one.smul (by norm_num : (0 : ℝ) < 2)
theorem isPencilEigenbasis_scenarioII : IsPencilEigenbasis scenarioIIBetween scenarioIIWithin
    ((1 / Real.sqrt 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) ![9 / 4, 9 / 4, 1 / 8] := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [isPencilEigenbasis_iff, scenarioIIBetween_eq, scenarioIIWithin_eq]
  refine ⟨?_, ?_⟩ <;> (ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three] <;> field_simp <;> linarith [hs2])
/-- Theoretical FDA and trace-ratio coincidence (`ρ* = 9 / 4`) for Scenario II. -/
theorem isTraceRatioMax_scenarioII :
    IsPencilEigenpair scenarioIIBetween scenarioIIWithin (9 / 4) (scenarioIIProj.col 0) ∧
      IsPencilEigenpair scenarioIIBetween scenarioIIWithin (9 / 4) (scenarioIIProj.col 1) ∧
      (scenarioIIProj.col 0) ⬝ᵥ scenarioIIWithin *ᵥ (scenarioIIProj.col 1) = 0 ∧
      IsTraceRatioMax scenarioIIBetween scenarioIIWithin scenarioIIProj ∧
      traceRatioOpt scenarioIIBetween scenarioIIWithin 2 = 9 / 4 := by
  have heig (j : Fin 2) :
      IsPencilEigenpair scenarioIIBetween scenarioIIWithin (9 / 4) (scenarioIIProj.col j) := by
    rw [isPencilEigenpair_iff, scenarioIIBetween_eq, scenarioIIWithin_eq]; refine ⟨fun h ↦ ?_, ?_⟩
    · have hj := congrFun h ⟨j.1, by omega⟩; fin_cases j <;> simp [scenarioIIProj_def] at hj
    · ext i; fin_cases i <;> fin_cases j <;>
        simp [scenarioIIProj_def, mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num
  have horth : (scenarioIIProj.col 0) ⬝ᵥ scenarioIIWithin *ᵥ (scenarioIIProj.col 1) = 0 := by
    rw [scenarioIIWithin_eq]; simp [scenarioIIProj_def, mulVec, dotProduct, Fin.sum_univ_three]
  have hH : (1 : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * (scenarioIIBetween - (9 / 4 : ℝ) • scenarioIIWithin) *
      (1 : Matrix (Fin 3) (Fin 3) ℝ) = diagonal ![0, 0, -17 / 4] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [scenarioIIBetween_eq, scenarioIIWithin_eq] <;> norm_num
  have hV_st : scenarioIIProj ∈ stiefelMatrixSet (Fin 3) (Fin 2) := by
    rw [mem_stiefelMatrixSet_iff, isOrthonormalCols_iff]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [scenarioIIProj_def, Matrix.mul_apply, Fin.sum_univ_three]
  have hzero : scenarioIIProjᵀ * (scenarioIIBetween - (9 / 4 : ℝ) • scenarioIIWithin) *
      scenarioIIProj = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [scenarioIIProj_def, scenarioIIBetween_eq,
      scenarioIIWithin_eq, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  let S : Finset (Fin 3) := {0, 1}
  obtain ⟨hMax, -, hOpt, -⟩ := isTraceRatioMax_of_orth_diag posDef_scenarioIIWithin
    (by decide : 1 ≤ 2) (by simp : (1 : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * 1 = 1) hH S (by decide) 0
    (by intro r hr; fin_cases r <;> simp [S] at hr ⊢)
    (by intro r hr; fin_cases r <;> simp [S] at hr ⊢; norm_num)
    (by simp [S]) hV_st (by rw [hzero, trace_zero])
  exact ⟨heig 0, heig 1, horth, hMax, hOpt⟩

/-! #### Scenario III (`\label{eq:V_scenario II}` and Second Generalized Eigenvector Analysis) -/
/-- Regular group mean vectors `M^(III)` for Scenario III (third row `[1, 0, 1, 0]`). -/
def scenarioIIIMean : Fin 4 → Fin 3 → ℝ := ![![0, -3, 1], ![10, 0, 0], ![0, 3, 1], ![-10, 0, 0]]
/-- Group covariance matrices `Σ_j^(III)` for Scenario III. -/
def scenarioIIICov : Fin 4 → Matrix (Fin 3) (Fin 3) ℝ :=
  ![diagonal ![1, 3, 1], 1, !![1, 0, 0; 0, 3, -1 / 2; 0, -1 / 2, 1], 1]
/-- Theoretical between-group scatter matrix `B^(III)` for Scenario III. -/
def scenarioIIIBetween : Matrix (Fin 3) (Fin 3) ℝ :=
  mixtureBetweenCov scenarioWeights scenarioIIIMean
/-- Theoretical within-group scatter matrix `W^(III)` for Scenario III. -/
def scenarioIIIWithin : Matrix (Fin 3) (Fin 3) ℝ := mixtureWithinCov scenarioWeights scenarioIIICov
theorem scenarioIIIBetween_eq : scenarioIIIBetween = diagonal ![50, 9 / 2, 1 / 4] := by
  ext i k; fin_cases i <;> fin_cases k <;>
    simp [scenarioIIIBetween, scenarioIIIMean, Fin.sum_univ_four] <;> norm_num
theorem scenarioIIIWithin_eq : scenarioIIIWithin = !![1, 0, 0; 0, 2, -1 / 8; 0, -1 / 8, 1] := by
  ext i k; fin_cases i <;> fin_cases k <;>
    simp [scenarioIIIWithin, scenarioIIICov, Fin.sum_univ_four] <;> norm_num
theorem posDef_scenarioIIIWithin : scenarioIIIWithin.PosDef := by
  rw [scenarioIIIWithin_eq]; exact posDef_three_blockDiag (by norm_num) (by norm_num)
/-- `![0, 1, 1 / 8]` is not a generalized eigenvector of `(B^(III), W^(III))` for any `λ : ℝ`. -/
theorem errata_scenarioIII_v2_not_genEigenvector (lam : ℝ) :
    scenarioIIIBetween *ᵥ ![0, 1, 1 / 8] ≠ lam • (scenarioIIIWithin *ᵥ ![0, 1, 1 / 8]) := by
  intro h; have h2 := congrFun h 2; rw [scenarioIIIBetween_eq, scenarioIIIWithin_eq] at h2
  simp [mulVec, dotProduct, Fin.sum_univ_three] at h2; norm_num at h2
/-- Exact generalized eigenpairs of `(B^(III), W^(III))` (`-64 + √4114 ∈ (0.140, 0.141)`). -/
theorem scenarioIIIFDA_v2_eigenpair :
    IsPencilEigenpair scenarioIIIBetween scenarioIIIWithin 50 ![1, 0, 0] ∧
      IsPencilEigenpair scenarioIIIBetween scenarioIIIWithin
        ((160 + 2 * Real.sqrt 4114) / 127) ![0, 1, -64 + Real.sqrt 4114] ∧
      IsPencilEigenpair scenarioIIIBetween scenarioIIIWithin
        ((160 - 2 * Real.sqrt 4114) / 127) ![0, 1, -64 - Real.sqrt 4114] ∧
      (160 - 2 * Real.sqrt 4114) / 127 < (160 + 2 * Real.sqrt 4114) / 127 ∧
      (160 + 2 * Real.sqrt 4114) / 127 < 50 ∧
      (140 / 1000 : ℝ) < -64 + Real.sqrt 4114 ∧ -64 + Real.sqrt 4114 < (141 / 1000 : ℝ) := by
  have hs_sq : Real.sqrt 4114 ^ 2 = 4114 := Real.sq_sqrt (by norm_num)
  have hs_lo : (64140 / 1000 : ℝ) < Real.sqrt 4114 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hs_hi : Real.sqrt 4114 < (64141 / 1000 : ℝ) :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  refine ⟨?_, ?_, ?_, by linarith, by linarith, by linarith, by linarith⟩
  · rw [isPencilEigenpair_iff, scenarioIIIBetween_eq, scenarioIIIWithin_eq]
    refine ⟨by intro h; have h0 := congrFun h 0; norm_num at h0, ?_⟩
    ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_three]
  · rw [isPencilEigenpair_iff, scenarioIIIBetween_eq, scenarioIIIWithin_eq]
    refine ⟨by intro h; have h1 := congrFun h 1; norm_num at h1, ?_⟩
    ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_three] <;> nlinarith [hs_sq]
  · rw [isPencilEigenpair_iff, scenarioIIIBetween_eq, scenarioIIIWithin_eq]
    refine ⟨by intro h; have h1 := congrFun h 1; norm_num at h1, ?_⟩
    ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_three] <;> nlinarith [hs_sq]
/-- Companion constant-third-row Scenario III identity (`![0, 1, 1 / 8]` with `λ = 288 / 127`). -/
theorem scenarioIII_constRow3_genEigenvector (c : ℝ) :
    let M_alt : Fin 4 → Fin 3 → ℝ := ![![0, -3, c], ![10, 0, c], ![0, 3, c], ![-10, 0, c]]
    mixtureBetweenCov scenarioWeights M_alt = diagonal ![50, 9 / 2, 0] ∧
      IsPencilEigenpair (diagonal ![50, 9 / 2, 0]) scenarioIIIWithin
        (288 / 127) ![0, 1, 1 / 8] := by
  intro M_alt; refine ⟨?_, ?_⟩
  · ext i k; fin_cases i <;> fin_cases k <;> simp [M_alt, Fin.sum_univ_four] <;> ring
  · rw [isPencilEigenpair_iff, scenarioIIIWithin_eq]
    refine ⟨by intro h; have h1 := congrFun h 1; norm_num at h1, ?_⟩
    ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num
private lemma scenarioIII_tr_family {b₃ ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_hi : ρ < 50)
    (hgap : 109 / 2 + b₃ - 4 * ρ < ρ - 50)
    (hquad : ρ ^ 2 + (400 + 8 * b₃ - 16 * ρ) * (24 * ρ - 436) = 0) :
    let N : ℝ := ρ ^ 2 + (24 * ρ - 436) ^ 2
    let V : Matrix (Fin 3) (Fin 2) ℝ :=
      !![1, 0; 0, ρ / Real.sqrt N; 0, (24 * ρ - 436) / Real.sqrt N]
    IsTraceRatioMax (diagonal ![50, 9 / 2, b₃]) scenarioIIIWithin V ∧
      traceRatio (diagonal ![50, 9 / 2, b₃]) scenarioIIIWithin V = ρ ∧
      traceRatioOpt (diagonal ![50, 9 / 2, b₃]) scenarioIIIWithin 2 = ρ ∧
      HasUniqueTraceRatioSubspace (diagonal ![50, 9 / 2, b₃]) scenarioIIIWithin 2 := by
  intro N V; set u₂ : ℝ := ρ / Real.sqrt N; set u₃ : ℝ := (24 * ρ - 436) / Real.sqrt N
  have hN_pos : 0 < N := by positivity
  have hu_unit : u₂ ^ 2 + u₃ ^ 2 = 1 := by
    dsimp [u₂, u₃, N]; rw [div_pow, div_pow, ← add_div, Real.sq_sqrt hN_pos.le, div_self hN_pos.ne']
  have hu_rel : ρ * u₃ = (24 * ρ - 436) * u₂ := by dsimp [u₂, u₃, N]; ring
  have hu_eig2 : ρ * u₂ + (400 + 8 * b₃ - 16 * ρ) * u₃ = 0 := by
    calc ρ * u₂ + (400 + 8 * b₃ - 16 * ρ) * u₃
        = (ρ ^ 2 + (400 + 8 * b₃ - 16 * ρ) * (24 * ρ - 436)) / Real.sqrt N := by
            dsimp [u₂, u₃, N]; ring
      _ = 0 := by rw [hquad, zero_div]
  let Q : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, u₂, -u₃; 0, u₃, u₂]
  let d : Fin 3 → ℝ := ![50 - ρ, ρ - 50, 109 / 2 + b₃ - 4 * ρ]
  have hQtQ : Qᵀ * Q = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Q, Matrix.mul_apply, Fin.sum_univ_three] <;> nlinarith [hu_unit]
  have hHQ : (diagonal ![50, 9 / 2, b₃] - ρ • scenarioIIIWithin) * Q = Q * diagonal d := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Q, d, scenarioIIIWithin_eq, Matrix.mul_apply, Fin.sum_univ_three]
    · linear_combination (1 / 8) * hu_rel
    · linear_combination (1 / 8) * hu_eig2
    · linear_combination (1 / 8) * hu_eig2
    · linear_combination -(1 / 8) * hu_rel
  have hQHQ : Qᵀ * (diagonal ![50, 9 / 2, b₃] - ρ • scenarioIIIWithin) * Q = diagonal d := by
    rw [Matrix.mul_assoc, hHQ, ← Matrix.mul_assoc, hQtQ, Matrix.one_mul]
  have hV_st : V ∈ stiefelMatrixSet (Fin 3) (Fin 2) := by
    rw [mem_stiefelMatrixSet_iff, isOrthonormalCols_iff]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [V, Matrix.mul_apply, Fin.sum_univ_three]; nlinarith [hu_unit]
  have htrV : (Vᵀ * (diagonal ![50, 9 / 2, b₃] - ρ • scenarioIIIWithin) * V).trace = 0 := by
    simp [V, scenarioIIIWithin_eq, Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply,
      Fin.sum_univ_three]
    linear_combination (ρ - 50) * hu_unit + (1 / 8) * u₂ * hu_rel + (1 / 8) * u₃ * hu_eig2
  let S : Finset (Fin 3) := {0, 1}
  exact isTraceRatioMax_of_orth_diag posDef_scenarioIIIWithin (by decide : 1 ≤ 2) hQtQ hQHQ S
    (by decide) (ρ - 50) (by intro r hr; fin_cases r <;> simp [S, d] at hr ⊢; linarith)
    (by intro r hr; fin_cases r <;> simp [S, d] at hr ⊢; linarith) (by simp [S, d]) hV_st htrV
/-- Exact optimal trace ratio value `ρ* = (8312 + 2 √490042) / 383` for Scenario III (`k = 2`). -/
def scenarioIIITRVal : ℝ := (8312 + 2 * Real.sqrt 490042) / 383
theorem scenarioIIITRVal_def : scenarioIIITRVal = (8312 + 2 * Real.sqrt 490042) / 383 := by rfl
/-- Exact `(1, 1)` entry `u_2` of the Scenario III trace-ratio maximizer `V_TR^(III)`. -/
def scenarioIIITR_u2 : ℝ :=
  scenarioIIITRVal / Real.sqrt (scenarioIIITRVal ^ 2 + (24 * scenarioIIITRVal - 436) ^ 2)
/-- Exact `(2, 1)` entry `u_3` of the Scenario III trace-ratio maximizer `V_TR^(III)`. -/
def scenarioIIITR_u3 : ℝ := (24 * scenarioIIITRVal - 436) /
  Real.sqrt (scenarioIIITRVal ^ 2 + (24 * scenarioIIITRVal - 436) ^ 2)
/-- Theoretical trace-ratio coefficient matrix `V_TR^(III)` for Scenario III. -/
def scenarioIIITRMat : Matrix (Fin 3) (Fin 2) ℝ :=
  !![1, 0; 0, scenarioIIITR_u2; 0, scenarioIIITR_u3]
theorem scenarioIIITRMat_def :
    scenarioIIITRMat = !![1, 0; 0, scenarioIIITR_u2; 0, scenarioIIITR_u3] := by rfl
/-- Global trace-ratio optimality and subspace uniqueness for Scenario III
(`ρ* = (8312 + 2 √490042) / 383`, `(1, 1)` entry in `(0.145, 0.146)`, `(2, 1)` entry in
`(0.989, 0.990)`). -/
theorem isTraceRatioMax_scenarioIII :
    IsTraceRatioMax scenarioIIIBetween scenarioIIIWithin scenarioIIITRMat ∧
      traceRatio scenarioIIIBetween scenarioIIIWithin scenarioIIITRMat = scenarioIIITRVal ∧
      traceRatioOpt scenarioIIIBetween scenarioIIIWithin 2 = scenarioIIITRVal ∧
      HasUniqueTraceRatioSubspace scenarioIIIBetween scenarioIIIWithin 2 ∧
      (145 / 1000 : ℝ) < scenarioIIITRMat 1 1 ∧ scenarioIIITRMat 1 1 < (146 / 1000 : ℝ) ∧
      (989 / 1000 : ℝ) < scenarioIIITRMat 2 1 ∧ scenarioIIITRMat 2 1 < (990 / 1000 : ℝ) := by
  set ρ := scenarioIIITRVal
  have hs_lo : (700 : ℝ) < Real.sqrt 490042 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hs_hi : √490042 < (7001 / 10 : ℝ) := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have ⟨hρ_lo, hρ_hi⟩ : (9712 / 383 : ℝ) < ρ ∧ ρ < 48561 / 1915 := by
    dsimp [ρ, scenarioIIITRVal]; constructor <;> linarith
  have hquad : ρ ^ 2 + (400 + 8 * (1 / 4 : ℝ) - 16 * ρ) * (24 * ρ - 436) = 0 := by
    dsimp [ρ, scenarioIIITRVal]; ring_nf; linarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 490042)]
  have hfam := scenarioIII_tr_family (b₃ := 1 / 4) (ρ := ρ) (by linarith) (by linarith)
    (by linarith) hquad
  rw [← scenarioIIIBetween_eq] at hfam; obtain ⟨hMax, hRatio, hOpt, hUniq⟩ := hfam
  have hbd := unit_vec_bounds (ρ := ρ) (r := 24 * ρ - 436) (r_lo := 680 / 100) (r_hi := 681 / 100)
    (a₂ := 145 / 1000) (b₂ := 146 / 1000) (a₃ := 989 / 1000) (b₃ := 990 / 1000) (by linarith)
    (by linarith) (by nlinarith) (by nlinarith) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hMax, hRatio, hOpt, hUniq, hbd.1, hbd.2.1, hbd.2.2.1, hbd.2.2.2⟩
/-- Every `k = 2` trace-ratio maximizer `U` of `(B^(III), W^(III))` satisfies `|U 1 1| < 146 / 1000`
and hence `U 1 1 ≠ 147 / 1000`. -/
theorem errata_scenarioIII_tr_not_printed (U : Matrix (Fin 3) (Fin 2) ℝ)
    (hU : IsTraceRatioMax scenarioIIIBetween scenarioIIIWithin U) :
    |U 1 1| < (146 / 1000 : ℝ) ∧ U 1 1 ≠ (147 / 1000 : ℝ) := by
  obtain ⟨hMax, -, -, hUniq, hu2_lo, hu2_hi, -, -⟩ := isTraceRatioMax_scenarioIII
  have h11 := congr_fun₂ ((hasUniqueTraceRatioSubspace_iff _ _ _).mp hUniq U scenarioIIITRMat
    hU hMax) 1 1
  simp only [orthonormalProjMat_def, Matrix.mul_apply, transpose_apply, Fin.sum_univ_two,
    scenarioIIITRMat_def, of_apply, cons_val', cons_val_one, cons_val_zero] at h11
  change (145 / 1000 : ℝ) < scenarioIIITR_u2 at hu2_lo
  change scenarioIIITR_u2 < (146 / 1000 : ℝ) at hu2_hi
  have habs : |U 1 1| < (146 / 1000 : ℝ) := abs_lt.mpr
    ⟨by nlinarith [sq_nonneg (U 1 0)], by nlinarith [sq_nonneg (U 1 0)]⟩
  exact ⟨habs, fun heq ↦ by rw [heq] at habs; norm_num at habs⟩
/-- Exact optimal trace ratio value `ρ* = (8288 + 8 √29621) / 383` for the constant-third-row
Scenario III scatter pair (`B_alt = diag(50, 9/2, 0)`, `k = 2`). -/
def scenarioIIIConstRow3TRVal : ℝ := (8288 + 8 * Real.sqrt 29621) / 383
theorem scenarioIIIConstRow3TRVal_def :
    scenarioIIIConstRow3TRVal = (8288 + 8 * Real.sqrt 29621) / 383 := by rfl
/-- Exact `(1, 1)` entry `u_2` of the constant-third-row Scenario III trace-ratio maximizer. -/
def scenarioIIIConstRow3TR_u2 : ℝ := scenarioIIIConstRow3TRVal /
  Real.sqrt (scenarioIIIConstRow3TRVal ^ 2 + (24 * scenarioIIIConstRow3TRVal - 436) ^ 2)
/-- Exact `(2, 1)` entry `u_3` of the constant-third-row Scenario III trace-ratio maximizer. -/
def scenarioIIIConstRow3TR_u3 : ℝ := (24 * scenarioIIIConstRow3TRVal - 436) /
  Real.sqrt (scenarioIIIConstRow3TRVal ^ 2 + (24 * scenarioIIIConstRow3TRVal - 436) ^ 2)
/-- Theoretical trace-ratio coefficient matrix for the constant-third-row Scenario III pair. -/
def scenarioIIIConstRow3TRMat : Matrix (Fin 3) (Fin 2) ℝ :=
  !![1, 0; 0, scenarioIIIConstRow3TR_u2; 0, scenarioIIIConstRow3TR_u3]
theorem scenarioIIIConstRow3TRMat_def : scenarioIIIConstRow3TRMat =
    !![1, 0; 0, scenarioIIIConstRow3TR_u2; 0, scenarioIIIConstRow3TR_u3] := by rfl
/-- Global trace-ratio optimality and subspace uniqueness for the constant-third-row Scenario III
scatter pair `B_alt = diag(50, 9 / 2, 0)` (`ρ* = (8288 + 8 √29621) / 383`, `(1, 1)` entry in
`(0.147, 0.148)`, `(2, 1)` entry in `(0.989, 0.990)`). -/
theorem isTraceRatioMax_scenarioIII_constRow3 :
    IsTraceRatioMax (diagonal ![50, 9 / 2, 0]) scenarioIIIWithin scenarioIIIConstRow3TRMat ∧
      traceRatio (diagonal ![50, 9 / 2, 0]) scenarioIIIWithin scenarioIIIConstRow3TRMat =
        scenarioIIIConstRow3TRVal ∧
      traceRatioOpt (diagonal ![50, 9 / 2, 0]) scenarioIIIWithin 2 = scenarioIIIConstRow3TRVal ∧
      HasUniqueTraceRatioSubspace (diagonal ![50, 9 / 2, 0]) scenarioIIIWithin 2 ∧
      (147 / 1000 : ℝ) < scenarioIIIConstRow3TRMat 1 1 ∧
      scenarioIIIConstRow3TRMat 1 1 < (148 / 1000 : ℝ) ∧
      (989 / 1000 : ℝ) < scenarioIIIConstRow3TRMat 2 1 ∧
      scenarioIIIConstRow3TRMat 2 1 < (990 / 1000 : ℝ) := by
  set ρ := scenarioIIIConstRow3TRVal
  have hs_lo : (1721 / 10 : ℝ) < √29621 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hs_hi : √29621 < (17211 / 100 : ℝ) := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have ⟨hρ_lo, hρ_hi⟩ : (48324 / 1915 : ℝ) < ρ ∧ ρ < 241622 / 9575 := by
    dsimp [ρ, scenarioIIIConstRow3TRVal]; constructor <;> linarith
  have hquad : ρ ^ 2 + (400 + 8 * (0 : ℝ) - 16 * ρ) * (24 * ρ - 436) = 0 := by
    dsimp [ρ, scenarioIIIConstRow3TRVal]; ring_nf
    linarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 29621)]
  obtain ⟨hMax, hRatio, hOpt, hUniq⟩ := scenarioIII_tr_family (b₃ := 0) (ρ := ρ)
    (by linarith) (by linarith) (by linarith) hquad
  have hbd := unit_vec_bounds (ρ := ρ) (r := 24 * ρ - 436) (r_lo := 672 / 100) (r_hi := 6725 / 1000)
    (a₂ := 147 / 1000) (b₂ := 148 / 1000) (a₃ := 989 / 1000) (b₃ := 990 / 1000) (by linarith)
    (by linarith) (by nlinarith) (by nlinarith) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hMax, hRatio, hOpt, hUniq, hbd.1, hbd.2.1, hbd.2.2.1, hbd.2.2.2⟩

/-! #### Scenario IV (`\label{eq:V_scenario IV}`, Arbitrary `q : ℕ` Irrelevant Variables) -/
/-- Regular group mean vectors `M^(IV)` on `Fin 3 ⊕ Fin q` extending Scenario II by `q` zeros. -/
def scenarioIVMean (q : ℕ) (j : Fin 4) : Fin 3 ⊕ Fin q → ℝ := Sum.elim (scenarioIIMean j) 0
/-- Group covariance matrices `Σ_j^(IV) = fromBlocks (Σ_j^(II)) 0 0 I_q` for Scenario IV. -/
def scenarioIVCov (q : ℕ) (j : Fin 4) : Matrix (Fin 3 ⊕ Fin q) (Fin 3 ⊕ Fin q) ℝ :=
  fromBlocks (scenarioIICov j) 0 0 1
/-- Overall mixture mean `∑ j, (1 / 4) • μ_j^(IV)` for Scenario IV. -/
def scenarioIVGlobalMean (q : ℕ) : Fin 3 ⊕ Fin q → ℝ :=
  ∑ j : Fin 4, scenarioWeights j • scenarioIVMean q j
/-- Theoretical between-group scatter matrix `B^(IV)` for Scenario IV (`q` irrelevant coords). -/
def scenarioIVBetween (q : ℕ) : Matrix (Fin 3 ⊕ Fin q) (Fin 3 ⊕ Fin q) ℝ :=
  ∑ j : Fin 4, scenarioWeights j • vecMulVec (scenarioIVMean q j - scenarioIVGlobalMean q)
    (scenarioIVMean q j - scenarioIVGlobalMean q)
/-- Theoretical within-group scatter matrix `W^(IV)` for Scenario IV (`q` irrelevant coords). -/
def scenarioIVWithin (q : ℕ) : Matrix (Fin 3 ⊕ Fin q) (Fin 3 ⊕ Fin q) ℝ :=
  ∑ j : Fin 4, scenarioWeights j • scenarioIVCov q j
/-- Theoretical `k = 2` coefficient matrix `V_FDA^(IV) = V_TR^(IV)` for Scenario IV. -/
def scenarioIVProj (q : ℕ) : Matrix (Fin 3 ⊕ Fin q) (Fin 2) ℝ :=
  of fun idx j ↦ Sum.elim (fun i ↦ scenarioIIProj i j) 0 idx
theorem scenarioIVProj_def (q : ℕ) :
    scenarioIVProj q = of fun idx j ↦ Sum.elim (fun i ↦ scenarioIIProj i j) 0 idx := by rfl
theorem scenarioIVBetween_eq_fromBlocks (q : ℕ) :
    scenarioIVBetween q = fromBlocks scenarioIIBetween 0 0 0 := by
  have hmean (i : Fin 3) : scenarioIVGlobalMean q (Sum.inl i) =
      mixtureMean scenarioWeights scenarioIIMean i := by simp [scenarioIVGlobalMean, scenarioIVMean]
  have hmean_r (r : Fin q) : scenarioIVGlobalMean q (Sum.inr r) = 0 := by
    simp [scenarioIVGlobalMean, scenarioIVMean]
  ext idx₁ idx₂; cases idx₁ <;> cases idx₂ <;> simp [scenarioIVBetween, scenarioIIBetween,
    scenarioIVMean, hmean, hmean_r, Matrix.sum_apply, vecMulVec_apply]
theorem scenarioIVWithin_eq_fromBlocks (q : ℕ) :
    scenarioIVWithin q = fromBlocks scenarioIIWithin 0 0 1 := by
  ext idx₁ idx₂; cases idx₁ <;> cases idx₂ <;>
    simp [scenarioIVWithin, scenarioIIWithin, scenarioIVCov, Matrix.sum_apply, Fin.sum_univ_four]
private lemma scenarioIVWithin_eq_diagonal (q : ℕ) :
    scenarioIVWithin q = diagonal (Sum.elim (fun _ : Fin 3 ↦ (2 : ℝ)) fun _ : Fin q ↦ 1) := by
  rw [scenarioIVWithin_eq_fromBlocks, scenarioIIWithin_eq]; ext (i₁ | r₁) (i₂ | r₂)
  · by_cases h : i₁ = i₂ <;> simp [h]
  · simp
  · simp
  · by_cases h : r₁ = r₂ <;> simp [h]
theorem posDef_scenarioIVWithin (q : ℕ) : (scenarioIVWithin q).PosDef := by
  rw [scenarioIVWithin_eq_diagonal, posDef_diagonal_iff]; rintro (_ | _) <;> norm_num
theorem isPencilEigenbasis_scenarioIV (q : ℕ) :
    IsPencilEigenbasis (scenarioIVBetween q) (scenarioIVWithin q)
      (fromBlocks ((1 / Real.sqrt 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) 0 0 1)
      (Sum.elim ![9 / 4, 9 / 4, 1 / 8] 0) := by
  obtain ⟨hW2, hB2⟩ := isPencilEigenbasis_iff.mp isPencilEigenbasis_scenarioII
  rw [isPencilEigenbasis_iff, scenarioIVBetween_eq_fromBlocks, scenarioIVWithin_eq_fromBlocks]
  let A : Matrix (Fin 3) (Fin 3) ℝ := (1 / Real.sqrt 2) • 1
  have htr : (fromBlocks A 0 0 (1 : Matrix (Fin q) (Fin q) ℝ))ᵀ = fromBlocks Aᵀ 0 0 1 := by
    simp [fromBlocks_transpose]
  refine ⟨?_, ?_⟩
  · change (fromBlocks A 0 0 1)ᵀ * fromBlocks scenarioIIWithin 0 0 1 * fromBlocks A 0 0 1 = 1
    rw [htr, fromBlocks_multiply, fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one]
    rw [hW2, fromBlocks_one]
  · change (fromBlocks A 0 0 1)ᵀ * fromBlocks scenarioIIBetween 0 0 0 * fromBlocks A 0 0 1 = _
    rw [htr, fromBlocks_multiply, fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero]; rw [hB2]
    ext (_ | _) (_ | _) <;> simp [diagonal_apply]
/-- Theoretical FDA and trace-ratio coincidence (`ρ* = 9 / 4`) for Scenario IV for all `q : ℕ`. -/
theorem isTraceRatioMax_scenarioIV (q : ℕ) :
    IsPencilEigenpair (scenarioIVBetween q) (scenarioIVWithin q) (9 / 4)
        ((scenarioIVProj q).col 0) ∧
      IsPencilEigenpair (scenarioIVBetween q) (scenarioIVWithin q) (9 / 4)
        ((scenarioIVProj q).col 1) ∧
      ((scenarioIVProj q).col 0) ⬝ᵥ scenarioIVWithin q *ᵥ ((scenarioIVProj q).col 1) = 0 ∧
      IsTraceRatioMax (scenarioIVBetween q) (scenarioIVWithin q) (scenarioIVProj q) ∧
      traceRatioOpt (scenarioIVBetween q) (scenarioIVWithin q) 2 = 9 / 4 := by
  have hB_diag : scenarioIVBetween q = diagonal (Sum.elim ![9 / 2, 9 / 2, 1 / 4] 0) := by
    rw [scenarioIVBetween_eq_fromBlocks, scenarioIIBetween_eq]
    ext (_ | _) (_ | _) <;> simp [diagonal_apply]
  have hW_diag := scenarioIVWithin_eq_diagonal q
  have heig (j : Fin 2) : IsPencilEigenpair (scenarioIVBetween q) (scenarioIVWithin q) (9 / 4)
      ((scenarioIVProj q).col j) := by
    rw [isPencilEigenpair_iff, hB_diag, hW_diag]; refine ⟨fun h ↦ ?_, ?_⟩
    · have hj := congrFun h (Sum.inl ⟨j.1, by omega⟩)
      fin_cases j <;> simp [scenarioIVProj_def, scenarioIIProj_def] at hj
    · ext (i | r)
      · fin_cases i <;> fin_cases j <;>
          simp [Function.swap, scenarioIVProj_def, scenarioIIProj_def, mulVec_diagonal] <;>
          norm_num
      · simp [Function.swap, scenarioIVProj_def, mulVec_diagonal]
  have horth :
      ((scenarioIVProj q).col 0) ⬝ᵥ scenarioIVWithin q *ᵥ ((scenarioIVProj q).col 1) = 0 := by
    rw [hW_diag]; simp [Function.swap, scenarioIVProj_def, scenarioIIProj_def, dotProduct,
      mulVec_diagonal, Fintype.sum_sum_type, Fin.sum_univ_three]
  let d : Fin 3 ⊕ Fin q → ℝ := Sum.elim ![0, 0, -17 / 4] (fun _ ↦ -9 / 4)
  have hH : (1 : Matrix (Fin 3 ⊕ Fin q) (Fin 3 ⊕ Fin q) ℝ)ᵀ *
      (scenarioIVBetween q - (9 / 4 : ℝ) • scenarioIVWithin q) * 1 = diagonal d := by
    rw [transpose_one, Matrix.one_mul, Matrix.mul_one, hB_diag, hW_diag]; ext (i₁ | r₁) (i₂ | r₂)
    · fin_cases i₁ <;> fin_cases i₂ <;> simp [d] <;> norm_num
    · simp [d]
    · simp [d]
    · by_cases h : r₁ = r₂ <;> simp [h, d]; norm_num
  have hV_st : scenarioIVProj q ∈ stiefelMatrixSet (Fin 3 ⊕ Fin q) (Fin 2) := by
    rw [mem_stiefelMatrixSet_iff, isOrthonormalCols_iff]; ext i j
    simp only [Matrix.mul_apply, transpose_apply, scenarioIVProj_def, Matrix.of_apply,
      Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero,
      Finset.sum_const_zero, add_zero, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> simp [scenarioIIProj_def, Fin.sum_univ_three]
  have hzero : (scenarioIVProj q)ᵀ * (scenarioIVBetween q - (9 / 4 : ℝ) • scenarioIVWithin q) *
      scenarioIVProj q = 0 := by
    rw [hB_diag, hW_diag]; ext i j
    simp only [Matrix.mul_apply, transpose_apply, scenarioIVProj_def, Matrix.of_apply,
      Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero, zero_mul,
      Finset.sum_const_zero, add_zero, Matrix.zero_apply, Matrix.sub_apply, Matrix.smul_apply,
      diagonal_apply, smul_eq_mul]
    fin_cases i <;> fin_cases j <;> simp [scenarioIIProj_def, Fin.sum_univ_three] <;> norm_num
  let S : Finset (Fin 3 ⊕ Fin q) := {Sum.inl 0, Sum.inl 1}
  obtain ⟨hMax, -, hOpt, -⟩ := isTraceRatioMax_of_orth_diag (posDef_scenarioIVWithin q)
    (by decide : 1 ≤ 2) (by simp : (1 : Matrix (Fin 3 ⊕ Fin q) (Fin 3 ⊕ Fin q) ℝ)ᵀ * 1 = 1)
    hH S (by simp [S]) 0
    (by intro r hr; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hr;
        rcases hr with rfl | rfl <;> simp [d])
    (by rintro (i | r) hr;
        · fin_cases i <;> simp [S, d] at hr ⊢; norm_num
        · simp [d]; norm_num)
    (by simp [S, d]) hV_st (by rw [hzero, trace_zero])
  exact ⟨heig 0, heig 1, horth, hMax, hOpt⟩

end Scenarios

/-! ### 3. Range Projection / Nullspace Removal and Full-Dimension `k = p` Contrast -/
section RangeProjectionAndFullDim
variable {g p m : ℕ}

theorem compressedWithin_eq_diagonal {W : Matrix (Fin p) (Fin p) ℝ}
    {Γ : Matrix (Fin p) (Fin m) ℝ} {d : Fin m → ℝ}
    (hΓ : Γ ∈ stiefelMatrixSet (Fin p) (Fin m)) (heig : W * Γ = Γ * diagonal d) :
    Γᵀ * W * Γ = diagonal d := by
  rw [Matrix.mul_assoc, heig, ← Matrix.mul_assoc, isOrthonormalCols_iff.mp hΓ, Matrix.one_mul]
/-- Positive-eigenspace compression: `Γᵀ * W * Γ` is SPD when `W * Γ = Γ * diagonal d` (`d > 0`). -/
theorem posDef_compressedWithin {W : Matrix (Fin p) (Fin p) ℝ} {Γ : Matrix (Fin p) (Fin m) ℝ}
    {d : Fin m → ℝ} (hΓ : Γ ∈ stiefelMatrixSet (Fin p) (Fin m)) (heig : W * Γ = Γ * diagonal d)
    (hd : ∀ i : Fin m, 0 < d i) : (Γᵀ * W * Γ).PosDef := by
  rw [compressedWithin_eq_diagonal hΓ heig, posDef_diagonal_iff]; exact hd
theorem isSymm_compressedBetween {B : Matrix (Fin p) (Fin p) ℝ} (hB : B.IsSymm)
    (Γ : Matrix (Fin p) (Fin m) ℝ) : (Γᵀ * B * Γ).IsSymm := by
  rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hB.eq, Matrix.mul_assoc]
theorem posSemidef_compressedBetween {B : Matrix (Fin p) (Fin p) ℝ} (hB : B.PosSemidef)
    (Γ : Matrix (Fin p) (Fin m) ℝ) : (Γᵀ * B * Γ).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using hB.conjTranspose_mul_mul_same Γ
private lemma vecMulVec_mulVec_self (A : Matrix (Fin m) (Fin p) ℝ) (u : Fin p → ℝ) :
    vecMulVec (A *ᵥ u) (A *ᵥ u) = A * vecMulVec u u * Aᵀ := by
  ext a b; simp only [vecMulVec_apply, Matrix.mul_apply, transpose_apply, mulVec, dotProduct]
  simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
theorem sampleGroupMean_proj {n : Fin g → ℕ} (x : (j : Fin g) → Fin (n j) → (Fin p → ℝ))
    (Γ : Matrix (Fin p) (Fin m) ℝ) (j : Fin g) :
    sampleGroupMean (fun l h ↦ Γᵀ *ᵥ x l h) j = Γᵀ *ᵥ sampleGroupMean x j := by
  rw [sampleGroupMean_def, sampleGroupMean_def, mulVec_smul, mulVec_sum]
theorem sampleOverallMean_proj {n : Fin g → ℕ} (x : (j : Fin g) → Fin (n j) → (Fin p → ℝ))
    (Γ : Matrix (Fin p) (Fin m) ℝ) :
    sampleOverallMean (fun l h ↦ Γᵀ *ᵥ x l h) = Γᵀ *ᵥ sampleOverallMean x := by
  rw [sampleOverallMean_def, sampleOverallMean_def, mulVec_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [sampleGroupMean_proj, mulVec_smul]
/-- Equivalence of between-group scatter compression and sample pre-projection `x ↦ Γᵀ x`. -/
theorem classicalBetweenScatter_proj {n : Fin g → ℕ} (x : (j : Fin g) → Fin (n j) → (Fin p → ℝ))
    (Γ : Matrix (Fin p) (Fin m) ℝ) :
    classicalBetweenScatter (fun l h ↦ Γᵀ *ᵥ x l h) = Γᵀ * classicalBetweenScatter x * Γ := by
  rw [classicalBetweenScatter_def, classicalBetweenScatter_def, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_sum, Matrix.sum_mul]; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [sampleGroupMean_proj, sampleOverallMean_proj, ← mulVec_sub, vecMulVec_mulVec_self,
    transpose_transpose, Matrix.mul_smul, Matrix.smul_mul]
/-- Equivalence of within-group scatter compression and sample pre-projection `x ↦ Γᵀ x`. -/
theorem classicalWithinScatter_proj {n : Fin g → ℕ} (x : (j : Fin g) → Fin (n j) → (Fin p → ℝ))
    (Γ : Matrix (Fin p) (Fin m) ℝ) :
    classicalWithinScatter (fun l h ↦ Γᵀ *ᵥ x l h) = Γᵀ * classicalWithinScatter x * Γ := by
  rw [classicalWithinScatter_def, classicalWithinScatter_def, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_sum, Matrix.sum_mul]; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.mul_sum, Matrix.sum_mul]; refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [sampleGroupMean_proj, ← mulVec_sub, vecMulVec_mulVec_self, transpose_transpose]
/-- At full reduced dimension `k = p`, orthogonal `V ∈ S_{p, p}` preserves Euclidean distances. -/
theorem norm_projected_sub_of_mem_stiefelMatrixSet {V : Matrix (Fin p) (Fin p) ℝ}
    (hV : V ∈ stiefelMatrixSet (Fin p) (Fin p)) (x y : Fin p → ℝ) :
    ‖WithLp.toLp 2 (Vᵀ *ᵥ x - Vᵀ *ᵥ y)‖ = ‖WithLp.toLp 2 (x - y)‖ := by
  have hVVt : V * Vᵀ = 1 := mul_eq_one_comm.mp (isOrthonormalCols_iff.mp hV)
  have hsq : ‖WithLp.toLp 2 (Vᵀ *ᵥ x - Vᵀ *ᵥ y)‖ ^ 2 = ‖WithLp.toLp 2 (x - y)‖ ^ 2 := by
    rw [← mulVec_sub, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    have hdot (u : Fin p → ℝ) : ∑ i : Fin p, (u i) ^ 2 = u ⬝ᵥ u := by
      rw [dotProduct]; exact Finset.sum_congr rfl fun _ _ ↦ sq _
    rw [hdot, hdot, dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, hVVt, one_mulVec]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
/-- Affine invariance of `ldaScore` at `k = p` under `μ_U j = Vᵀ μ_j` and `W_U = Vᵀ W V`. -/
theorem ldaScore_projected_affine_equivariant {V : Matrix (Fin p) (Fin p) ℝ} (hV : IsUnit V.det)
    (prior : Fin g → ℝ) (μ : Fin g → Fin p → ℝ) (W : Matrix (Fin p) (Fin p) ℝ)
    (x : Fin p → ℝ) (i : Fin g) :
    ldaScore prior (fun j ↦ WithLp.toLp 2 (Vᵀ *ᵥ μ j)) (Vᵀ * W * V)
        (WithLp.toLp 2 (Vᵀ *ᵥ x)) i =
      ldaScore prior (fun j ↦ WithLp.toLp 2 (μ j)) W (WithLp.toLp 2 x) i := by
  have hVt_det : IsUnit (Vᵀ).det := by rwa [det_transpose]
  have hlin (z : Fin p → ℝ) :
      (Vᵀ).toEuclideanLin (WithLp.toLp 2 z) + 0 = WithLp.toLp 2 (Vᵀ *ᵥ z) := by rw [add_zero]; rfl
  have hcov : Vᵀ * W * (Vᵀ)ᵀ = Vᵀ * W * V := by rw [transpose_transpose]
  simp only [ldaScore_def, sub_left_inj]; rw [← hlin (μ i), ← hlin x, ← hcov]
  exact mahalanobisSq_affine hVt_det (WithLp.toLp 2 (μ i)) 0 (WithLp.toLp 2 x)
/-- Concrete `k = p = 2` witness: an SPD generalized eigenbasis `V_FDA` fails to preserve
Euclidean distances, and non-equivariant `W_U ≠ V_FDAᵀ W V_FDA` alters `ldaBayesClassifier`. -/
theorem exists_fda_fullDim_not_distance_preserving_and_non_equivariant_differs :
    ∃ (μ : Fin 4 → Fin 2 → ℝ) (W WU V_FDA : Matrix (Fin 2) (Fin 2) ℝ) (d : Fin 2 → ℝ)
      (x y x₀ : Fin 2 → ℝ),
      let B := mixtureBetweenCov scenarioWeights μ
      W.PosDef ∧ WU.PosDef ∧ Antitone d ∧ IsPencilEigenbasis B W V_FDA d ∧
      V_FDA ∉ stiefelMatrixSet (Fin 2) (Fin 2) ∧
      ‖WithLp.toLp 2 (V_FDAᵀ *ᵥ x - V_FDAᵀ *ᵥ y)‖ ≠ ‖WithLp.toLp 2 (x - y)‖ ∧
      WU ≠ V_FDAᵀ * W * V_FDA ∧
      ldaBayesClassifier (by decide : 0 < 4) scenarioWeights
          (fun j ↦ WithLp.toLp 2 (V_FDAᵀ *ᵥ μ j)) WU (WithLp.toLp 2 (V_FDAᵀ *ᵥ x₀)) ≠
        ldaBayesClassifier (by decide : 0 < 4) scenarioWeights
          (fun j ↦ WithLp.toLp 2 (μ j)) W (WithLp.toLp 2 x₀) := by
  let μ : Fin 4 → Fin 2 → ℝ := ![![6, 0], ![-6, 0], ![0, 2], ![0, -2]]
  let W : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![4, 1]
  let WU : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1 / 16, 1]
  let V_FDA : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1 / 2, 1]
  let d : Fin 2 → ℝ := ![9 / 2, 2]
  refine ⟨μ, W, WU, V_FDA, d, ![2, 0], ![0, 0], ![4, 2], ?_⟩; dsimp only
  have hB : mixtureBetweenCov scenarioWeights μ = diagonal ![18, 2] := by
    ext i k; fin_cases i <;> fin_cases k <;> simp [μ, Fin.sum_univ_four] <;> norm_num
  have hW : W.PosDef := by rw [posDef_diagonal_iff]; intro i; fin_cases i <;> norm_num
  have hWU : WU.PosDef := by rw [posDef_diagonal_iff]; intro i; fin_cases i <;> norm_num
  have hd : Antitone d := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [d] at hij ⊢; norm_num
  have hbasis : IsPencilEigenbasis (mixtureBetweenCov scenarioWeights μ) W V_FDA d := by
    rw [isPencilEigenbasis_iff, hB]; refine ⟨?_, ?_⟩ <;> (ext i j; fin_cases i <;> fin_cases j <;>
      simp [W, V_FDA, d, Matrix.mul_apply, Fin.sum_univ_two]; norm_num)
  have hnot_st : V_FDA ∉ stiefelMatrixSet (Fin 2) (Fin 2) := by
    rw [mem_stiefelMatrixSet_iff, isOrthonormalCols_iff]; intro h; have h00 := congr_fun₂ h 0 0
    simp [V_FDA, Matrix.mul_apply, Fin.sum_univ_two] at h00; norm_num at h00
  have hdist : ‖WithLp.toLp 2 (V_FDAᵀ *ᵥ ![2, 0] - V_FDAᵀ *ᵥ ![0, 0])‖ ≠
      ‖WithLp.toLp 2 ((![2, 0] : Fin 2 → ℝ) - ![0, 0])‖ := by
    intro h; have hsq := congrArg (· ^ 2) h
    simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at hsq
    simp [V_FDA, mulVec_diagonal] at hsq; norm_num at hsq
  have hWU_ne : WU ≠ V_FDAᵀ * W * V_FDA := by
    rw [(isPencilEigenbasis_iff.mp hbasis).1]; intro h
    have h00 := congr_fun₂ h 0 0; simp [WU] at h00
  have hW_inv : W⁻¹ = diagonal ![1 / 4, 1] := inv_eq_left_inv (by
    ext i j; fin_cases i <;> fin_cases j <;> simp [W])
  have hWU_inv : WU⁻¹ = diagonal ![16, 1] := inv_eq_left_inv (by
    ext i j; fin_cases i <;> fin_cases j <;> simp [WU])
  have hproj_eq : ldaBayesClassifier (by decide : 0 < 4) scenarioWeights
      (fun j ↦ WithLp.toLp 2 (V_FDAᵀ *ᵥ μ j)) WU (WithLp.toLp 2 (V_FDAᵀ *ᵥ ![4, 2])) = 0 := by
    rw [ldaBayesClassifier_eq_iff]
    refine ⟨fun j ↦ ?_, fun j hj ↦ absurd hj (Nat.not_lt_zero j.1)⟩
    fin_cases j <;> simp [ldaScore_def, mahalanobisSq_toLp, hWU_inv, V_FDA, μ, mulVec_diagonal,
      dotProduct, Fin.sum_univ_two] <;> norm_num
  have hfull_eq : ldaBayesClassifier (by decide : 0 < 4) scenarioWeights
      (fun j ↦ WithLp.toLp 2 (μ j)) W (WithLp.toLp 2 ![4, 2]) = 2 := by
    rw [ldaBayesClassifier_eq_iff]; refine ⟨fun j ↦ ?_, fun j hj ↦ ?_⟩
    · fin_cases j <;> simp [ldaScore_def, mahalanobisSq_toLp, hW_inv, μ, mulVec_diagonal,
        dotProduct, Fin.sum_univ_two] <;> norm_num
    · fin_cases j <;> simp at hj <;> simp [ldaScore_def, mahalanobisSq_toLp, hW_inv, μ,
        mulVec_diagonal, dotProduct, Fin.sum_univ_two] <;> norm_num
  exact ⟨hW, hWU, hd, hbasis, hnot_st, hdist, hWU_ne, by rw [hproj_eq, hfull_eq]; decide⟩

end RangeProjectionAndFullDim
end Papers.arxiv_2211_08120

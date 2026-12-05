module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huy Tran, Sansen Wei, Claire Donnat, "The
   Generalized Elastic Net for least squares regression with network-aligned signal and
   correlated design", arXiv:2211.00292 (v1), https://arxiv.org/abs/2211.00292, DOI:
   https://doi.org/10.1109/TSIPN.2025.3617171. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_00292.EigenImprovement

/-!
# Specialized Generalized Elastic Net Prediction Error Bounds for 2D and `r`-D Grids

Formalizes the Section 2.3 corollaries for the 2D grid and the
`r`-dimensional grid (`r ≥ 3`), together with the
prediction-only oracle event `GenPredErrorEvent`.

## Source correspondence

- `arXiv:2211.00292v1`, Section 2.3 (`theory.tex:106-163`).

## Formalization Notes

None.
-/

public section
noncomputable section
namespace Papers.arxiv_2211_00292

open scoped BigOperators ENNReal InnerProductSpace Matrix MatrixOrder NNReal
open Finset Matrix MeasureTheory ProbabilityTheory

/-! ### 1. Prediction-Only Oracle Event & Shared Helpers -/

/-- High-probability GEN prediction-error oracle event `‖Σ^{1/2}(β̂ - β*)‖₂² ≤ B` holding uniformly
over all GEN minimizers `β̂`. -/
def GenPredErrorEvent {Ω : Type*} {n m p : ℕ} (X : Ω → Matrix (Fin n) (Fin p) ℝ)
    (Y : Ω → EuclideanSpace ℝ (Fin n)) (Γ : Matrix (Fin m) (Fin p) ℝ)
    (βStar : EuclideanSpace ℝ (Fin p)) (covMat : Matrix (Fin p) (Fin p) ℝ)
    (lam1 lam2 B : ℝ) : Set Ω :=
  {ω | ∀ βHat : EuclideanSpace ℝ (Fin p),
    IsGENMinimizer (Y ω) (X ω) Γ lam1 lam2 βHat →
      ‖(CFC.sqrt covMat).toEuclideanLin (βHat - βStar)‖ ^ 2 ≤ B}

/-- Definitional unfolding lemma for `GenPredErrorEvent`. -/
theorem genPredErrorEvent_def {Ω : Type*} {n m p : ℕ} (X : Ω → Matrix (Fin n) (Fin p) ℝ)
    (Y : Ω → EuclideanSpace ℝ (Fin n)) (Γ : Matrix (Fin m) (Fin p) ℝ)
    (βStar : EuclideanSpace ℝ (Fin p)) (covMat : Matrix (Fin p) (Fin p) ℝ)
    (lam1 lam2 B : ℝ) :
    GenPredErrorEvent X Y Γ βStar covMat lam1 lam2 B =
      {ω | ∀ βHat : EuclideanSpace ℝ (Fin p),
        IsGENMinimizer (Y ω) (X ω) Γ lam1 lam2 βHat →
          ‖(CFC.sqrt covMat).toEuclideanLin (βHat - βStar)‖ ^ 2 ≤ B} := by
  unfold GenPredErrorEvent; rfl

/-- Monotonicity from `GenErrorEvent` (prediction + estimation) to `GenPredErrorEvent`. -/
theorem measureReal_genPred_le_of_genError {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n m p : ℕ} {X : Ω → Matrix (Fin n) (Fin p) ℝ}
    {Y : Ω → EuclideanSpace ℝ (Fin n)} {Γ : Matrix (Fin m) (Fin p) ℝ}
    {βStar : EuclideanSpace ℝ (Fin p)} {covMat : Matrix (Fin p) (Fin p) ℝ}
    {lam1 lam2 B1 B2 lb : ℝ}
    (hprob : lb ≤ P.real (GenErrorEvent X Y Γ βStar covMat lam1 lam2 B1))
    (hstep : B1 ≤ B2) :
    lb ≤ P.real (GenPredErrorEvent X Y Γ βStar covMat lam1 lam2 B2) := by
  rw [genErrorEvent_def] at hprob
  rw [genPredErrorEvent_def]
  exact hprob.trans (measureReal_mono (fun _ hω βHat hmin ↦ (hω βHat hmin).1.trans hstep)
    (measure_ne_top P _))

/-- Monotonicity of `GenPredErrorEvent` in the prediction error upper bound. -/
theorem measureReal_genPred_mono {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n m p : ℕ} {X : Ω → Matrix (Fin n) (Fin p) ℝ}
    {Y : Ω → EuclideanSpace ℝ (Fin n)} {Γ : Matrix (Fin m) (Fin p) ℝ}
    {βStar : EuclideanSpace ℝ (Fin p)} {covMat : Matrix (Fin p) (Fin p) ℝ}
    {lam1 lam2 B1 B2 lb : ℝ}
    (hprob : lb ≤ P.real {ω | ∀ βHat : EuclideanSpace ℝ (Fin p),
      IsGENMinimizer (Y ω) (X ω) Γ lam1 lam2 βHat →
        ‖(CFC.sqrt covMat).toEuclideanLin (βHat - βStar)‖ ^ 2 ≤ B1})
    (hstep : B1 ≤ B2) :
    lb ≤ P.real (GenPredErrorEvent X Y Γ βStar covMat lam1 lam2 B2) := by
  rw [genPredErrorEvent_def]
  exact hprob.trans (measureReal_mono (fun _ hω βHat hmin ↦ (hω βHat hmin).trans hstep)
    (measure_ne_top P _))

private lemma log_two_ge_half : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have hexp : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  have h := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 2) hexp
  rw [one_div, Real.log_inv, Real.log_exp] at h; linarith

private lemma log_ge_one_of_four_le {p : ℕ} (hp : 4 ≤ p) : 1 ≤ Real.log (p : ℝ) := by
  have h4 : Real.log (4 : ℝ) ≤ Real.log (p : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hp)
  rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow] at h4
  push_cast at h4; linarith [log_two_ge_half]

private lemma twoDimGrid_counts {N p m : ℕ} (hN : 2 ≤ N)
    (hp_eq : p = N * N) (hm_eq : m = 2 * N * (N - 1)) : 4 ≤ p ∧ 4 ≤ m := by
  have hp4 : 4 ≤ p := hp_eq ▸ by nlinarith
  have hm4 : 4 ≤ m := by
    have : 2 * 2 * 1 ≤ 2 * N * (N - 1) := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hN) (by omega)
    omega
  exact ⟨hp4, hm4⟩

private lemma rDimGrid_counts {r N p m : ℕ} (hr : 3 ≤ r) (hN : 2 ≤ N)
    (hp_eq : p = N ^ r) (hm_eq : m = r * N ^ (r - 1) * (N - 1)) : 8 ≤ p ∧ 12 ≤ m := by
  have hp8 : 8 ≤ p := hp_eq ▸ (by norm_num : 2 ^ 3 ≤ 2 ^ 3).trans
    ((Nat.pow_le_pow_left hN 3).trans (Nat.pow_le_pow_right (by omega) hr))
  have hm12 : 12 ≤ m := by
    have hpow : 4 ≤ N ^ (r - 1) :=
      (Nat.pow_le_pow_right (by norm_num) (by omega) : 2 ^ 2 ≤ 2 ^ (r - 1)).trans
        (Nat.pow_le_pow_left hN (r - 1))
    have : 3 * 4 * 1 ≤ r * N ^ (r - 1) * (N - 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul hr hpow) (by omega)
    omega
  exact ⟨hp8, hm12⟩

private lemma twoDimGrid_prep {n m p N : ℕ} (hN : 2 ≤ N) (hn : 10 ≤ n)
    {G : SimpleGraph (Fin p)} [DecidableRel G.Adj]
    (φ : G ≃g Combinatorics.Grid.rectGridGraph N N) (e : Fin m ≃ G.edgeFinset)
    {covMat : Matrix (Fin p) (Fin p) ℝ} (hCov : covMat.PosSemidef) :
    4 ≤ p ∧ 4 ≤ m ∧ m ≤ p ^ 2 ∧ kerDim (graphIncMatrix G e) = 1 ∧ G.maxDegree ≤ 4 ∧
      0 ≤ gammaMax covMat ∧ 0 < (n : ℝ) ∧ 0 < Real.log (p : ℝ) ∧
      1 / (2 * Real.sqrt 2) ≤ invScalingFactor (graphIncMatrix G e) ∧
      invScalingFactor (graphIncMatrix G e) ≤ Real.sqrt 6 * Real.sqrt (Real.log (p : ℝ)) := by
  obtain ⟨hp_eq, hker, hd, hm_eq⟩ := rectGrid_params (by omega) φ e
  obtain ⟨hp4, hm4⟩ := twoDimGrid_counts hN hp_eq hm_eq
  obtain ⟨hρ_lb, hρ_ub⟩ := invScalingFactor_twoDimGrid_bounds hN φ e
  exact ⟨hp4, hm4, edgeCount_le_sq G e, hker, hd, gammaMax_nonneg_of_posSemidef hCov,
    Nat.cast_pos.mpr (by omega), by linarith [log_ge_one_of_four_le hp4], hρ_lb, hρ_ub⟩

private lemma rDimGrid_prep {n m p r N : ℕ} (hr : 3 ≤ r) (hN : 2 ≤ N) (hn : 10 ≤ n)
    {G : SimpleGraph (Fin p)} [DecidableRel G.Adj]
    (φ : G ≃g SimpleGraph.boxPower r (SimpleGraph.pathGraph N)) (e : Fin m ≃ G.edgeFinset)
    {covMat : Matrix (Fin p) (Fin p) ℝ} (hCov : covMat.PosSemidef) :
    8 ≤ p ∧ 12 ≤ m ∧ m ≤ p ^ 2 ∧ kerDim (graphIncMatrix G e) = 1 ∧ G.maxDegree ≤ 2 * r ∧
      0 ≤ gammaMax covMat ∧ 0 < (n : ℝ) ∧ 0 < Real.log (p : ℝ) ∧
      1 / (Real.sqrt 2 * (r : ℝ)) ≤ invScalingFactor (graphIncMatrix G e) ∧
      invScalingFactor (graphIncMatrix G e) ≤ Real.sqrt ((r : ℝ) * 4 ^ (r - 1) / 2) := by
  obtain ⟨hp_eq, hker, hd, hm_eq⟩ := boxPower_grid_params (by omega) φ e
  obtain ⟨hp8, hm12⟩ := rDimGrid_counts hr hN hp_eq hm_eq
  obtain ⟨hρ_lb, hρ_ub⟩ := invScalingFactor_rDimGrid_bounds hr hN φ e
  have hlog_pos : 0 < Real.log (p : ℝ) := by
    linarith [log_ge_one_of_four_le (Nat.le_trans (by norm_num) hp8)]
  exact ⟨hp8, hm12, edgeCount_le_sq G e, hker, hd, gammaMax_nonneg_of_posSemidef hCov,
    Nat.cast_pos.mpr (by omega), hlog_pos, hρ_lb, hρ_ub⟩

/-! ### 2. Two-Dimensional Grid Graph Bounds (`theory.tex:115-133`) -/

/-- **2D grid `ℓ₀`-sparsity prediction bound (`\label{eq:grid-pred}`, `theory.tex:117-119`).** -/
theorem IsGaussianDesignModel.probReal_twoDimGrid_jumpSparse
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n m p N s : ℕ}
    {X : Ω → Matrix (Fin n) (Fin p) ℝ} {ε Y : Ω → EuclideanSpace ℝ (Fin n)}
    {βStar : EuclideanSpace ℝ (Fin p)} {covMat : Matrix (Fin p) (Fin p) ℝ}
    {G : SimpleGraph (Fin p)} [DecidableRel G.Adj] (hN : 2 ≤ N)
    (φ : G ≃g Combinatorics.Grid.rectGridGraph N N) (e : Fin m ≃ G.edgeFinset) {σ : ℝ}
    (hModel : IsGaussianDesignModel P X ε Y βStar covMat σ)
    {δ lam1 lam2 : ℝ} (hσ : 0 < σ) (hδ : 0 < δ) (hn : 10 ≤ n)
    (hlam1 : lam1 = 32 * σ * invScalingFactor (graphIncMatrix G e) *
      Real.sqrt (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ)))
    (hlam2 : 0 ≤ lam2)
    (hlam2_ub : 8 * lam2 * linftyNorm ((graphIncMatrix G e).toEuclideanLin βStar) ≤ lam1)
    (hs : IsJumpSparse (graphIncMatrix G e) βStar s)
    (hmu_pos : 0 < gammaMin ((1 / 64 : ℝ) • covMat +
      lam2 • ((graphIncMatrix G e)ᵀ * graphIncMatrix G e)))
    (hReg : 8192 * (σ ^ 2 * gammaMax covMat / gammaMin ((1 / 64 : ℝ) • covMat +
        lam2 • ((graphIncMatrix G e)ᵀ * graphIncMatrix G e))) *
        ((1 + δ ^ 2) / (n : ℝ) +
          24576 * ((s : ℝ) * (Real.log (p : ℝ)) ^ 2 / (n : ℝ))) ≤ σ ^ 2) :
    let Γ := graphIncMatrix G e
    let μ := gammaMin ((1 / 64 : ℝ) • covMat + lam2 • (Γᵀ * Γ))
    let rhs := 8192 * (σ ^ 2 * gammaMax covMat / μ) *
      ((1 + δ ^ 2) / (n : ℝ) + 24576 * ((s : ℝ) * (Real.log (p : ℝ)) ^ 2 / (n : ℝ)))
    1 - thm1Const1 * Real.exp (-(n : ℝ) * thm1Const2) - 2 / (m : ℝ) - Real.exp (-δ ^ 2 / 2) ≤
      P.real (GenPredErrorEvent X Y Γ βStar covMat lam1 lam2 rhs) := by
  intro Γ μ rhs
  obtain ⟨_, hm4, hmp, hker, hd, hgm_nn, hn_pos, hlog_pos, _, hρ_ub⟩ :=
    twoDimGrid_prep hN hn φ e hModel.posSemidef_cov
  have hρ_sq : invScalingFactor Γ ^ 2 ≤ 6 * Real.log (p : ℝ) := by
    have h := pow_le_pow_left₀ (invScalingFactor_nonneg Γ) hρ_ub 2
    rwa [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hlog_pos.le] at h
  have hmin_le : (Nat.min 4 s : ℝ) ≤ 4 := Nat.cast_le.mpr (Nat.min_le_left _ _)
  have hterm_le : 1024 * invScalingFactor Γ ^ 2 * (Nat.min 4 s : ℝ) *
        ((s : ℝ) * Real.log (p : ℝ) / (n : ℝ)) ≤
      24576 * ((s : ℝ) * (Real.log (p : ℝ)) ^ 2 / (n : ℝ)) := by
    have hmul : 1024 * invScalingFactor Γ ^ 2 * (Nat.min 4 s : ℝ) ≤
        1024 * (6 * Real.log (p : ℝ)) * 4 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hρ_sq (by norm_num)) hmin_le (Nat.cast_nonneg _)
        (by positivity)
    calc 1024 * invScalingFactor Γ ^ 2 * (Nat.min 4 s : ℝ) *
          ((s : ℝ) * Real.log (p : ℝ) / (n : ℝ))
        ≤ 1024 * (6 * Real.log (p : ℝ)) * 4 * ((s : ℝ) * Real.log (p : ℝ) / (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hmul (by positivity)
      _ = 24576 * ((s : ℝ) * (Real.log (p : ℝ)) ^ 2 / (n : ℝ)) := by ring
  have hstep : 8192 * (σ ^ 2 * gammaMax covMat / μ) *
        (((kerDim Γ : ℝ) + δ ^ 2) / (n : ℝ) +
          1024 * invScalingFactor Γ ^ 2 * (Nat.min 4 s : ℝ) *
            ((s : ℝ) * Real.log (p : ℝ) / (n : ℝ))) ≤ rhs := by
    rw [hker, Nat.cast_one]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hterm_le) (by positivity)
  have hprob := hModel.probReal_gen_error_jumpSparse e hσ hδ (by omega) hmp hn hlam1 hlam2
    hlam2_ub hd hs hmu_pos (hstep.trans hReg)
  dsimp only at hprob
  have : IsProbabilityMeasure P := hModel.isProbability
  exact measureReal_genPred_le_of_genError hprob hstep

/-- **2D grid `ℓ₁` smoothness prediction bound (`\label{eq:grid-predl1}`,
`theory.tex:120-122`).** -/
theorem IsGaussianDesignModel.probReal_twoDimGrid_l1Sparse
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n m p N : ℕ}
    {X : Ω → Matrix (Fin n) (Fin p) ℝ} {ε Y : Ω → EuclideanSpace ℝ (Fin n)}
    {βStar : EuclideanSpace ℝ (Fin p)} {covMat : Matrix (Fin p) (Fin p) ℝ}
    {G : SimpleGraph (Fin p)} [DecidableRel G.Adj] (hN : 2 ≤ N)
    (φ : G ≃g Combinatorics.Grid.rectGridGraph N N) (e : Fin m ≃ G.edgeFinset) {σ : ℝ}
    (hModel : IsGaussianDesignModel P X ε Y βStar covMat σ)
    {δ lam1 lam2 : ℝ} (hσ : 0 < σ) (hδ : 0 < δ) (hn : 10 ≤ n)
    (hlam1 : lam1 = 32 * σ * invScalingFactor (graphIncMatrix G e) *
      Real.sqrt (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ)))
    (hlam2 : 0 ≤ lam2)
    (hlam2_ub : 8 * lam2 * linftyNorm ((graphIncMatrix G e).toEuclideanLin βStar) ≤ lam1)
    (hmu_pos : 0 < gammaMin ((1 / 64 : ℝ) • covMat +
      lam2 • ((graphIncMatrix G e)ᵀ * graphIncMatrix G e)))
    (hReg : 8192 * (σ ^ 2 * gammaMax covMat / gammaMin ((1 / 64 : ℝ) • covMat +
        lam2 • ((graphIncMatrix G e)ᵀ * graphIncMatrix G e))) * ((1 + δ ^ 2) / (n : ℝ)) +
      32768 * Real.sqrt 6 * σ *
        Real.sqrt (gammaMax covMat * (Real.log (p : ℝ)) ^ 2 / (n : ℝ)) *
        EuclideanSpace.l1Norm ((graphIncMatrix G e).toEuclideanLin βStar) ≤ σ ^ 2) :
    let Γ := graphIncMatrix G e
    let μ := gammaMin ((1 / 64 : ℝ) • covMat + lam2 • (Γᵀ * Γ))
    let rhs := 8192 * (σ ^ 2 * gammaMax covMat / μ) * ((1 + δ ^ 2) / (n : ℝ)) +
      32768 * Real.sqrt 6 * σ * Real.sqrt (gammaMax covMat * (Real.log (p : ℝ)) ^ 2 / (n : ℝ)) *
        EuclideanSpace.l1Norm (Γ.toEuclideanLin βStar)
    1 - thm1Const1 * Real.exp (-(n : ℝ) * thm1Const2) - 2 / (m : ℝ) - Real.exp (-δ ^ 2 / 2) ≤
      P.real (GenPredErrorEvent X Y Γ βStar covMat lam1 lam2 rhs) := by
  intro Γ μ rhs
  obtain ⟨_, hm4, hmp, hker, _, hgm_nn, hn_pos, hlog_pos, _, hρ_ub⟩ :=
    twoDimGrid_prep hN hn φ e hModel.posSemidef_cov
  have hmul : invScalingFactor Γ * Real.sqrt (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ)) ≤
      Real.sqrt 6 * Real.sqrt (gammaMax covMat * (Real.log (p : ℝ)) ^ 2 / (n : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_right hρ_ub
      (Real.sqrt_nonneg (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ)))
    refine h1.trans_eq ?_
    rw [mul_assoc, ← Real.sqrt_mul hlog_pos.le]
    congr 1; ring_nf
  have hstep : 8192 * (σ ^ 2 * gammaMax covMat / μ) * (((kerDim Γ : ℝ) + δ ^ 2) / (n : ℝ)) +
        32768 * σ * invScalingFactor Γ *
          Real.sqrt (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ)) *
          EuclideanSpace.l1Norm (Γ.toEuclideanLin βStar) ≤ rhs := by
    rw [hker, Nat.cast_one]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (EuclideanSpace.l1Norm_nonneg _))
    calc 32768 * σ * invScalingFactor Γ *
          Real.sqrt (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ))
        = (32768 * σ) * (invScalingFactor Γ *
            Real.sqrt (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ))) := by ring
      _ ≤ (32768 * σ) * (Real.sqrt 6 *
            Real.sqrt (gammaMax covMat * (Real.log (p : ℝ)) ^ 2 / (n : ℝ))) :=
          mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = 32768 * Real.sqrt 6 * σ *
            Real.sqrt (gammaMax covMat * (Real.log (p : ℝ)) ^ 2 / (n : ℝ)) := by ring
  have hprob := hModel.probReal_gen_error_l1Sparse Γ hσ hδ (by omega) hmp hn hlam1 hlam2 hlam2_ub
    hmu_pos (hstep.trans hReg)
  dsimp only at hprob
  have : IsProbabilityMeasure P := hModel.isProbability
  exact measureReal_genPred_le_of_genError hprob hstep

/-- **2D grid `ℓ_q` smoothness prediction bound (`\label{eq:grid-pred3}`, `theory.tex:123-125`).**
-/
theorem IsGaussianDesignModel.probReal_twoDimGrid_lqAligned
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n m p N : ℕ}
    {X : Ω → Matrix (Fin n) (Fin p) ℝ} {ε Y : Ω → EuclideanSpace ℝ (Fin n)}
    {βStar : EuclideanSpace ℝ (Fin p)} {covMat : Matrix (Fin p) (Fin p) ℝ}
    {G : SimpleGraph (Fin p)} [DecidableRel G.Adj] (hN : 2 ≤ N)
    (φ : G ≃g Combinatorics.Grid.rectGridGraph N N) (e : Fin m ≃ G.edgeFinset) {σ : ℝ}
    (hModel : IsGaussianDesignModel P X ε Y βStar covMat σ)
    {δ lam1 lam2 q Rq : ℝ} (hσ : 0 < σ) (hδ : 0 < δ) (hn : 10 ≤ n)
    (hlam1 : lam1 = 32 * σ * invScalingFactor (graphIncMatrix G e) *
      Real.sqrt (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ)))
    (hlam2 : 0 ≤ lam2)
    (hlam2_ub : 8 * lam2 * linftyNorm ((graphIncMatrix G e).toEuclideanLin βStar) ≤ lam1)
    (hq0 : 0 < q) (hq1 : q < 1) (hRq : IsLqAligned (graphIncMatrix G e) βStar q Rq)
    (hmu_pos : 0 < gammaMin ((1 / 64 : ℝ) • covMat +
      lam2 • ((graphIncMatrix G e)ᵀ * graphIncMatrix G e)))
    (hReg : 8192 * (σ ^ 2 * gammaMax covMat / gammaMin ((1 / 64 : ℝ) • covMat +
        lam2 • ((graphIncMatrix G e)ᵀ * graphIncMatrix G e))) * ((1 + δ ^ 2) / (n : ℝ)) +
      9437184 * ((Real.sqrt 6 * σ) ^ (2 - q) *
          (gammaMax covMat * (Real.log (p : ℝ)) ^ 2 / (n : ℝ)) ^ (1 - q / 2) * Rq *
          (4 : ℝ) ^ (1 - q) /
          (gammaMin ((1 / 64 : ℝ) • covMat +
            lam2 • ((graphIncMatrix G e)ᵀ * graphIncMatrix G e))) ^ (1 - q)) ≤ σ ^ 2) :
    let Γ := graphIncMatrix G e
    let μ := gammaMin ((1 / 64 : ℝ) • covMat + lam2 • (Γᵀ * Γ))
    let rhs := 8192 * (σ ^ 2 * gammaMax covMat / μ) * ((1 + δ ^ 2) / (n : ℝ)) +
      9437184 * ((Real.sqrt 6 * σ) ^ (2 - q) *
        (gammaMax covMat * (Real.log (p : ℝ)) ^ 2 / (n : ℝ)) ^ (1 - q / 2) * Rq *
        (4 : ℝ) ^ (1 - q) / μ ^ (1 - q))
    1 - thm1Const1 * Real.exp (-(n : ℝ) * thm1Const2) - 2 / (m : ℝ) - Real.exp (-δ ^ 2 / 2) ≤
      P.real (GenPredErrorEvent X Y Γ βStar covMat lam1 lam2 rhs) := by
  intro Γ μ rhs
  obtain ⟨_, hm4, hmp, hker, hd, hgm_nn, hn_pos, hlog_pos, _, hρ_ub⟩ :=
    twoDimGrid_prep hN hn φ e hModel.posSemidef_cov
  have hRq_nn : 0 ≤ Rq := (lqSum_nonneg q (Γ.toEuclideanLin βStar)).trans (isLqAligned_iff.mp hRq)
  have h2q_nn : 0 ≤ 2 - q := by linarith
  have hpow_ρ : (σ * invScalingFactor Γ) ^ (2 - q) ≤
      (Real.sqrt 6 * σ) ^ (2 - q) * (Real.sqrt (Real.log (p : ℝ))) ^ (2 - q) := by
    rw [← Real.mul_rpow (by positivity) (Real.sqrt_nonneg _)]
    exact Real.rpow_le_rpow (mul_nonneg hσ.le (invScalingFactor_nonneg Γ))
      (by linarith [mul_le_mul_of_nonneg_left hρ_ub hσ.le]) h2q_nn
  have hlog_pow : (Real.sqrt (Real.log (p : ℝ))) ^ (2 - q) *
        (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ)) ^ (1 - q / 2) =
      (gammaMax covMat * (Real.log (p : ℝ)) ^ 2 / (n : ℝ)) ^ (1 - q / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hlog_pos.le,
      show (1 / 2 : ℝ) * (2 - q) = 1 - q / 2 by ring,
      ← Real.mul_rpow hlog_pos.le (by positivity)]
    congr 1; ring
  have hterm1 : (σ * invScalingFactor Γ) ^ (2 - q) *
        (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ)) ^ (1 - q / 2) * Rq * (4 : ℝ) ^ (1 - q) /
        μ ^ (1 - q) ≤
      (Real.sqrt 6 * σ) ^ (2 - q) *
        (gammaMax covMat * (Real.log (p : ℝ)) ^ 2 / (n : ℝ)) ^ (1 - q / 2) * Rq *
        (4 : ℝ) ^ (1 - q) / μ ^ (1 - q) := by
    refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg hmu_pos.le _)
    have hmul := mul_le_mul_of_nonneg_right hpow_ρ
      (Real.rpow_nonneg (div_nonneg (mul_nonneg hgm_nn hlog_pos.le) hn_pos.le) (1 - q / 2))
    rw [mul_assoc ((Real.sqrt 6 * σ) ^ (2 - q)), hlog_pow] at hmul
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmul hRq_nn)
      (Real.rpow_nonneg (by norm_num) _)
  have hmin_le : min ((σ * invScalingFactor Γ) ^ (2 - q) *
          (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ)) ^ (1 - q / 2) * Rq *
          ((4 : ℕ) : ℝ) ^ (1 - q) / μ ^ (1 - q))
        ((σ * invScalingFactor Γ) ^ (2 / (1 + q)) *
          (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ)) ^ (1 / (1 + q)) *
          Rq ^ (2 / (1 + q)) / μ ^ ((1 - q) / (1 + q))) ≤
      (Real.sqrt 6 * σ) ^ (2 - q) *
        (gammaMax covMat * (Real.log (p : ℝ)) ^ 2 / (n : ℝ)) ^ (1 - q / 2) * Rq *
        (4 : ℝ) ^ (1 - q) / μ ^ (1 - q) :=
    (min_le_left _ _).trans (by simpa using hterm1)
  have hstep : 8192 * (σ ^ 2 * gammaMax covMat / μ) * (((kerDim Γ : ℝ) + δ ^ 2) / (n : ℝ)) +
        9437184 * min ((σ * invScalingFactor Γ) ^ (2 - q) *
            (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ)) ^ (1 - q / 2) * Rq *
            ((4 : ℕ) : ℝ) ^ (1 - q) / μ ^ (1 - q))
          ((σ * invScalingFactor Γ) ^ (2 / (1 + q)) *
            (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ)) ^ (1 / (1 + q)) *
            Rq ^ (2 / (1 + q)) / μ ^ ((1 - q) / (1 + q))) ≤ rhs := by
    rw [hker, Nat.cast_one]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hmin_le (by norm_num))
  have hprob := hModel.probReal_gen_error_lqAligned e hσ hδ (by omega) hmp hn hlam1 hlam2
    hlam2_ub hd hq0 hq1 hRq hmu_pos (hstep.trans hReg)
  dsimp only at hprob
  have : IsProbabilityMeasure P := hModel.isProbability
  exact measureReal_genPred_le_of_genError hprob hstep

/-- **2D grid `γ_min ≥ c λ₂` prediction bound (`\label{eq:grid-pred2}`, `theory.tex:127-129`).**
-/
theorem IsGaussianDesignModel.probReal_twoDimGrid_gammaMin_ge_mul_lam2
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n m p N s : ℕ}
    {X : Ω → Matrix (Fin n) (Fin p) ℝ} {ε Y : Ω → EuclideanSpace ℝ (Fin n)}
    {βStar : EuclideanSpace ℝ (Fin p)} {covMat : Matrix (Fin p) (Fin p) ℝ}
    {G : SimpleGraph (Fin p)} [DecidableRel G.Adj] (hN : 2 ≤ N)
    (φ : G ≃g Combinatorics.Grid.rectGridGraph N N) (e : Fin m ≃ G.edgeFinset) {σ : ℝ}
    (hModel : IsGaussianDesignModel P X ε Y βStar covMat σ)
    {δ lam1 lam2 c : ℝ} (hσ : 0 < σ) (hδ : 0 < δ) (hn : 10 ≤ n) (hc : 0 < c)
    (hCov_pos : 0 < gammaMax covMat) (hΓβ_ne : (graphIncMatrix G e).toEuclideanLin βStar ≠ 0)
    (hlam1 : lam1 = 32 * σ * invScalingFactor (graphIncMatrix G e) *
      Real.sqrt (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ)))
    (hlam2 : lam2 = lam1 / (8 * linftyNorm ((graphIncMatrix G e).toEuclideanLin βStar)))
    (hc_mu : c * lam2 ≤ gammaMin ((1 / 64 : ℝ) • covMat +
      lam2 • ((graphIncMatrix G e)ᵀ * graphIncMatrix G e)))
    (hs : IsJumpSparse (graphIncMatrix G e) βStar s)
    (hReg : (2048 / c) * σ * Real.sqrt (gammaMax covMat) *
        linftyNorm ((graphIncMatrix G e).toEuclideanLin βStar) *
        (2 * Real.sqrt 2 * ((1 + δ ^ 2) / Real.sqrt ((n : ℝ) * Real.log (p : ℝ))) +
          4096 * Real.sqrt 6 * (s : ℝ) * (Real.log (p : ℝ) / Real.sqrt (n : ℝ))) ≤ σ ^ 2) :
    let Γ := graphIncMatrix G e
    let rhs := (2048 / c) * σ * Real.sqrt (gammaMax covMat) * linftyNorm (Γ.toEuclideanLin βStar) *
      (2 * Real.sqrt 2 * ((1 + δ ^ 2) / Real.sqrt ((n : ℝ) * Real.log (p : ℝ))) +
        4096 * Real.sqrt 6 * (s : ℝ) * (Real.log (p : ℝ) / Real.sqrt (n : ℝ)))
    1 - thm1Const1 * Real.exp (-(n : ℝ) * thm1Const2) - 2 / (m : ℝ) - Real.exp (-δ ^ 2 / 2) ≤
      P.real (GenPredErrorEvent X Y Γ βStar covMat lam1 lam2 rhs) := by
  intro Γ rhs
  obtain ⟨_, hm4, hmp, hker, hd, _, hn_pos, hlog_pos, hρ_lb, hρ_ub⟩ :=
    twoDimGrid_prep hN hn φ e hModel.posSemidef_cov
  have hρ_pos : 0 < invScalingFactor Γ := lt_of_lt_of_le (by positivity) hρ_lb
  let ρ := invScalingFactor Γ
  have hterm1 : ((kerDim Γ : ℝ) + δ ^ 2) / (ρ * Real.sqrt ((n : ℝ) * Real.log (p : ℝ))) ≤
      2 * Real.sqrt 2 * ((1 + δ ^ 2) / Real.sqrt ((n : ℝ) * Real.log (p : ℝ))) := by
    rw [hker, Nat.cast_one]
    have hinv : 1 / ρ ≤ 2 * Real.sqrt 2 :=
      (one_div_le_one_div_of_le (by positivity) hρ_lb).trans_eq (one_div_one_div _)
    calc (1 + δ ^ 2) / (ρ * Real.sqrt ((n : ℝ) * Real.log (p : ℝ)))
        = (1 / ρ) * ((1 + δ ^ 2) / Real.sqrt ((n : ℝ) * Real.log (p : ℝ))) := by ring
      _ ≤ (2 * Real.sqrt 2) * ((1 + δ ^ 2) / Real.sqrt ((n : ℝ) * Real.log (p : ℝ))) :=
          mul_le_mul_of_nonneg_right hinv (by positivity)
  have hterm2 : 1024 * ρ * (Nat.min 4 s : ℝ) * (s : ℝ) *
        Real.sqrt (Real.log (p : ℝ) / (n : ℝ)) ≤
      4096 * Real.sqrt 6 * (s : ℝ) * (Real.log (p : ℝ) / Real.sqrt (n : ℝ)) := by
    have hmin_le : (Nat.min 4 s : ℝ) ≤ 4 := Nat.cast_le.mpr (Nat.min_le_left _ _)
    have hmul : 1024 * ρ * (Nat.min 4 s : ℝ) ≤
        1024 * (Real.sqrt 6 * Real.sqrt (Real.log (p : ℝ))) * 4 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hρ_ub (by norm_num)) hmin_le (Nat.cast_nonneg _)
        (by positivity)
    have hrad : Real.sqrt (Real.log (p : ℝ)) * Real.sqrt (Real.log (p : ℝ) / (n : ℝ)) =
        Real.log (p : ℝ) / Real.sqrt (n : ℝ) := by
      rw [Real.sqrt_div hlog_pos.le, ← mul_div_assoc, Real.mul_self_sqrt hlog_pos.le]
    calc 1024 * ρ * (Nat.min 4 s : ℝ) * (s : ℝ) * Real.sqrt (Real.log (p : ℝ) / (n : ℝ))
        ≤ 1024 * (Real.sqrt 6 * Real.sqrt (Real.log (p : ℝ))) * 4 * (s : ℝ) *
            Real.sqrt (Real.log (p : ℝ) / (n : ℝ)) := by gcongr
      _ = 4096 * Real.sqrt 6 * (s : ℝ) *
            (Real.sqrt (Real.log (p : ℝ)) * Real.sqrt (Real.log (p : ℝ) / (n : ℝ))) := by ring
      _ = 4096 * Real.sqrt 6 * (s : ℝ) * (Real.log (p : ℝ) / Real.sqrt (n : ℝ)) := by rw [hrad]
  have hinf_pos : 0 < linftyNorm (Γ.toEuclideanLin βStar) :=
    lt_of_le_of_ne (linftyNorm_nonneg _) (Ne.symm (mt linftyNorm_eq_zero_iff.mp hΓβ_ne))
  have hstep : (2048 / c) * σ * Real.sqrt (gammaMax covMat) * linftyNorm (Γ.toEuclideanLin βStar) *
        (((kerDim Γ : ℝ) + δ ^ 2) / (ρ * Real.sqrt ((n : ℝ) * Real.log (p : ℝ))) +
          1024 * ρ * (Nat.min 4 s : ℝ) * (s : ℝ) * Real.sqrt (Real.log (p : ℝ) / (n : ℝ))) ≤
      rhs := mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) (by positivity)
  have hprob := hModel.probReal_gen_pred_of_gammaMin_ge_mul_lam2 e hσ hδ (by omega) hmp hn hc
    hCov_pos hρ_pos hΓβ_ne hlam1 hlam2 hc_mu hd hs (hstep.trans hReg)
  have : IsProbabilityMeasure P := hModel.isProbability
  exact measureReal_genPred_mono hprob hstep

/-! ### 3. Multi-Dimensional `r`-D Grid Graph Bounds (`r ≥ 3`, `theory.tex:146-162`) -/

/-- **`r`-dimensional grid `ℓ₀`-sparsity prediction bound (`\label{eq:rgrid-pred}`,
`theory.tex:148-150`).** -/
theorem IsGaussianDesignModel.probReal_rDimGrid_jumpSparse
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n m p r N s : ℕ}
    {X : Ω → Matrix (Fin n) (Fin p) ℝ} {ε Y : Ω → EuclideanSpace ℝ (Fin n)}
    {βStar : EuclideanSpace ℝ (Fin p)} {covMat : Matrix (Fin p) (Fin p) ℝ}
    {G : SimpleGraph (Fin p)} [DecidableRel G.Adj] (hr : 3 ≤ r) (hN : 2 ≤ N)
    (φ : G ≃g SimpleGraph.boxPower r (SimpleGraph.pathGraph N)) (e : Fin m ≃ G.edgeFinset)
    {σ : ℝ} (hModel : IsGaussianDesignModel P X ε Y βStar covMat σ)
    {δ lam1 lam2 : ℝ} (hσ : 0 < σ) (hδ : 0 < δ) (hn : 10 ≤ n)
    (hlam1 : lam1 = 32 * σ * invScalingFactor (graphIncMatrix G e) *
      Real.sqrt (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ)))
    (hlam2 : 0 ≤ lam2)
    (hlam2_ub : 8 * lam2 * linftyNorm ((graphIncMatrix G e).toEuclideanLin βStar) ≤ lam1)
    (hs : IsJumpSparse (graphIncMatrix G e) βStar s)
    (hmu_pos : 0 < gammaMin ((1 / 64 : ℝ) • covMat +
      lam2 • ((graphIncMatrix G e)ᵀ * graphIncMatrix G e)))
    (hReg : 8192 * (σ ^ 2 * gammaMax covMat / gammaMin ((1 / 64 : ℝ) • covMat +
        lam2 • ((graphIncMatrix G e)ᵀ * graphIncMatrix G e))) *
        ((1 + δ ^ 2) / (n : ℝ) +
          1024 * ((r : ℝ) ^ 2 * 4 ^ (r - 1)) * ((s : ℝ) * Real.log (p : ℝ) / (n : ℝ))) ≤
        σ ^ 2) :
    let Γ := graphIncMatrix G e
    let μ := gammaMin ((1 / 64 : ℝ) • covMat + lam2 • (Γᵀ * Γ))
    let rhs := 8192 * (σ ^ 2 * gammaMax covMat / μ) *
      ((1 + δ ^ 2) / (n : ℝ) +
        1024 * ((r : ℝ) ^ 2 * 4 ^ (r - 1)) * ((s : ℝ) * Real.log (p : ℝ) / (n : ℝ)))
    1 - thm1Const1 * Real.exp (-(n : ℝ) * thm1Const2) - 2 / (m : ℝ) - Real.exp (-δ ^ 2 / 2) ≤
      P.real (GenPredErrorEvent X Y Γ βStar covMat lam1 lam2 rhs) := by
  intro Γ μ rhs
  obtain ⟨_, hm12, hmp, hker, hd, hgm_nn, hn_pos, hlog_pos, _, hρ_ub⟩ :=
    rDimGrid_prep hr hN hn φ e hModel.posSemidef_cov
  have hρ_sq : invScalingFactor Γ ^ 2 ≤ (r : ℝ) * 4 ^ (r - 1) / 2 := by
    have h := pow_le_pow_left₀ (invScalingFactor_nonneg Γ) hρ_ub 2
    rwa [Real.sq_sqrt (by positivity)] at h
  have hmin_le : (Nat.min (2 * r) s : ℝ) ≤ 2 * (r : ℝ) := by
    exact_mod_cast Nat.min_le_left (2 * r) s
  have hterm_le : 1024 * invScalingFactor Γ ^ 2 * (Nat.min (2 * r) s : ℝ) *
        ((s : ℝ) * Real.log (p : ℝ) / (n : ℝ)) ≤
      1024 * ((r : ℝ) ^ 2 * 4 ^ (r - 1)) * ((s : ℝ) * Real.log (p : ℝ) / (n : ℝ)) := by
    have hmul : invScalingFactor Γ ^ 2 * (Nat.min (2 * r) s : ℝ) ≤ (r : ℝ) ^ 2 * 4 ^ (r - 1) :=
      (mul_le_mul hρ_sq hmin_le (Nat.cast_nonneg _) (by positivity)).trans_eq (by ring)
    calc 1024 * invScalingFactor Γ ^ 2 * (Nat.min (2 * r) s : ℝ) *
          ((s : ℝ) * Real.log (p : ℝ) / (n : ℝ))
        = 1024 * (invScalingFactor Γ ^ 2 * (Nat.min (2 * r) s : ℝ)) *
            ((s : ℝ) * Real.log (p : ℝ) / (n : ℝ)) := by ring
      _ ≤ 1024 * ((r : ℝ) ^ 2 * 4 ^ (r - 1)) * ((s : ℝ) * Real.log (p : ℝ) / (n : ℝ)) := by
          gcongr
  have hstep : 8192 * (σ ^ 2 * gammaMax covMat / μ) *
        (((kerDim Γ : ℝ) + δ ^ 2) / (n : ℝ) +
          1024 * invScalingFactor Γ ^ 2 * (Nat.min (2 * r) s : ℝ) *
            ((s : ℝ) * Real.log (p : ℝ) / (n : ℝ))) ≤ rhs := by
    rw [hker, Nat.cast_one]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hterm_le) (by positivity)
  have hprob := hModel.probReal_gen_error_jumpSparse e hσ hδ (by omega) hmp hn hlam1 hlam2
    hlam2_ub hd hs hmu_pos (hstep.trans hReg)
  dsimp only at hprob
  have : IsProbabilityMeasure P := hModel.isProbability
  exact measureReal_genPred_le_of_genError hprob hstep

/-- **`r`-dimensional grid `ℓ₁` smoothness prediction bound (`theory.tex:152`).** -/
theorem IsGaussianDesignModel.probReal_rDimGrid_l1Sparse
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n m p r N : ℕ}
    {X : Ω → Matrix (Fin n) (Fin p) ℝ} {ε Y : Ω → EuclideanSpace ℝ (Fin n)}
    {βStar : EuclideanSpace ℝ (Fin p)} {covMat : Matrix (Fin p) (Fin p) ℝ}
    {G : SimpleGraph (Fin p)} [DecidableRel G.Adj] (hr : 3 ≤ r) (hN : 2 ≤ N)
    (φ : G ≃g SimpleGraph.boxPower r (SimpleGraph.pathGraph N)) (e : Fin m ≃ G.edgeFinset)
    {σ : ℝ} (hModel : IsGaussianDesignModel P X ε Y βStar covMat σ)
    {δ lam1 lam2 : ℝ} (hσ : 0 < σ) (hδ : 0 < δ) (hn : 10 ≤ n)
    (hlam1 : lam1 = 32 * σ * invScalingFactor (graphIncMatrix G e) *
      Real.sqrt (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ)))
    (hlam2 : 0 ≤ lam2)
    (hlam2_ub : 8 * lam2 * linftyNorm ((graphIncMatrix G e).toEuclideanLin βStar) ≤ lam1)
    (hmu_pos : 0 < gammaMin ((1 / 64 : ℝ) • covMat +
      lam2 • ((graphIncMatrix G e)ᵀ * graphIncMatrix G e)))
    (hReg : 8192 * (σ ^ 2 * gammaMax covMat / gammaMin ((1 / 64 : ℝ) • covMat +
        lam2 • ((graphIncMatrix G e)ᵀ * graphIncMatrix G e))) * ((1 + δ ^ 2) / (n : ℝ)) +
      32768 * Real.sqrt ((r : ℝ) * 4 ^ (r - 1) / 2) * σ *
        Real.sqrt (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ)) *
        EuclideanSpace.l1Norm ((graphIncMatrix G e).toEuclideanLin βStar) ≤ σ ^ 2) :
    let Γ := graphIncMatrix G e
    let μ := gammaMin ((1 / 64 : ℝ) • covMat + lam2 • (Γᵀ * Γ))
    let rhs := 8192 * (σ ^ 2 * gammaMax covMat / μ) * ((1 + δ ^ 2) / (n : ℝ)) +
      32768 * Real.sqrt ((r : ℝ) * 4 ^ (r - 1) / 2) * σ *
        Real.sqrt (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ)) *
        EuclideanSpace.l1Norm (Γ.toEuclideanLin βStar)
    1 - thm1Const1 * Real.exp (-(n : ℝ) * thm1Const2) - 2 / (m : ℝ) - Real.exp (-δ ^ 2 / 2) ≤
      P.real (GenPredErrorEvent X Y Γ βStar covMat lam1 lam2 rhs) := by
  intro Γ μ rhs
  obtain ⟨_, hm12, hmp, hker, _, _, _, _, _, hρ_ub⟩ :=
    rDimGrid_prep hr hN hn φ e hModel.posSemidef_cov
  have hstep : 8192 * (σ ^ 2 * gammaMax covMat / μ) * (((kerDim Γ : ℝ) + δ ^ 2) / (n : ℝ)) +
        32768 * σ * invScalingFactor Γ *
          Real.sqrt (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ)) *
          EuclideanSpace.l1Norm (Γ.toEuclideanLin βStar) ≤ rhs := by
    rw [hker, Nat.cast_one]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (EuclideanSpace.l1Norm_nonneg _))
    calc 32768 * σ * invScalingFactor Γ *
          Real.sqrt (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ))
        ≤ 32768 * σ * Real.sqrt ((r : ℝ) * 4 ^ (r - 1) / 2) *
            Real.sqrt (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ)) := by gcongr
      _ = 32768 * Real.sqrt ((r : ℝ) * 4 ^ (r - 1) / 2) * σ *
            Real.sqrt (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ)) := by ring
  have hprob := hModel.probReal_gen_error_l1Sparse Γ hσ hδ (by omega) hmp hn hlam1 hlam2 hlam2_ub
    hmu_pos (hstep.trans hReg)
  dsimp only at hprob
  have : IsProbabilityMeasure P := hModel.isProbability
  exact measureReal_genPred_le_of_genError hprob hstep

/-- **`r`-dimensional grid `ℓ_q` smoothness prediction bound (`\label{eq:3D-Rq}`,
`theory.tex:155`).** -/
theorem IsGaussianDesignModel.probReal_rDimGrid_lqAligned
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n m p r N : ℕ}
    {X : Ω → Matrix (Fin n) (Fin p) ℝ} {ε Y : Ω → EuclideanSpace ℝ (Fin n)}
    {βStar : EuclideanSpace ℝ (Fin p)} {covMat : Matrix (Fin p) (Fin p) ℝ}
    {G : SimpleGraph (Fin p)} [DecidableRel G.Adj] (hr : 3 ≤ r) (hN : 2 ≤ N)
    (φ : G ≃g SimpleGraph.boxPower r (SimpleGraph.pathGraph N)) (e : Fin m ≃ G.edgeFinset)
    {σ : ℝ} (hModel : IsGaussianDesignModel P X ε Y βStar covMat σ)
    {δ lam1 lam2 q Rq : ℝ} (hσ : 0 < σ) (hδ : 0 < δ) (hn : 10 ≤ n)
    (hlam1 : lam1 = 32 * σ * invScalingFactor (graphIncMatrix G e) *
      Real.sqrt (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ)))
    (hlam2 : 0 ≤ lam2)
    (hlam2_ub : 8 * lam2 * linftyNorm ((graphIncMatrix G e).toEuclideanLin βStar) ≤ lam1)
    (hq0 : 0 < q) (hq1 : q < 1) (hRq : IsLqAligned (graphIncMatrix G e) βStar q Rq)
    (hmu_pos : 0 < gammaMin ((1 / 64 : ℝ) • covMat +
      lam2 • ((graphIncMatrix G e)ᵀ * graphIncMatrix G e)))
    (hReg : 8192 * (σ ^ 2 * gammaMax covMat / gammaMin ((1 / 64 : ℝ) • covMat +
        lam2 • ((graphIncMatrix G e)ᵀ * graphIncMatrix G e))) * ((1 + δ ^ 2) / (n : ℝ)) +
      9437184 * ((σ * Real.sqrt ((r : ℝ) * 4 ^ (r - 1) / 2)) ^ (2 - q) *
          (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ)) ^ (1 - q / 2) * Rq *
          (2 * (r : ℝ)) ^ (1 - q) /
          (gammaMin ((1 / 64 : ℝ) • covMat +
            lam2 • ((graphIncMatrix G e)ᵀ * graphIncMatrix G e))) ^ (1 - q)) ≤ σ ^ 2) :
    let Γ := graphIncMatrix G e
    let μ := gammaMin ((1 / 64 : ℝ) • covMat + lam2 • (Γᵀ * Γ))
    let rhs := 8192 * (σ ^ 2 * gammaMax covMat / μ) * ((1 + δ ^ 2) / (n : ℝ)) +
      9437184 * ((σ * Real.sqrt ((r : ℝ) * 4 ^ (r - 1) / 2)) ^ (2 - q) *
        (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ)) ^ (1 - q / 2) * Rq *
        (2 * (r : ℝ)) ^ (1 - q) / μ ^ (1 - q))
    1 - thm1Const1 * Real.exp (-(n : ℝ) * thm1Const2) - 2 / (m : ℝ) - Real.exp (-δ ^ 2 / 2) ≤
      P.real (GenPredErrorEvent X Y Γ βStar covMat lam1 lam2 rhs) := by
  intro Γ μ rhs
  obtain ⟨_, hm12, hmp, hker, hd, hgm_nn, hn_pos, hlog_pos, _, hρ_ub⟩ :=
    rDimGrid_prep hr hN hn φ e hModel.posSemidef_cov
  have hRq_nn : 0 ≤ Rq := (lqSum_nonneg q (Γ.toEuclideanLin βStar)).trans (isLqAligned_iff.mp hRq)
  have hterm1 : (σ * invScalingFactor Γ) ^ (2 - q) *
        (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ)) ^ (1 - q / 2) * Rq *
        ((2 * r : ℕ) : ℝ) ^ (1 - q) / μ ^ (1 - q) ≤
      (σ * Real.sqrt ((r : ℝ) * 4 ^ (r - 1) / 2)) ^ (2 - q) *
        (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ)) ^ (1 - q / 2) * Rq *
        (2 * (r : ℝ)) ^ (1 - q) / μ ^ (1 - q) := by
    push_cast
    refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg hmu_pos.le _)
    have hpow := Real.rpow_le_rpow (mul_nonneg hσ.le (invScalingFactor_nonneg Γ))
      (mul_le_mul_of_nonneg_left hρ_ub hσ.le) (by linarith : 0 ≤ 2 - q)
    gcongr
  have hstep : 8192 * (σ ^ 2 * gammaMax covMat / μ) * (((kerDim Γ : ℝ) + δ ^ 2) / (n : ℝ)) +
        9437184 * min ((σ * invScalingFactor Γ) ^ (2 - q) *
            (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ)) ^ (1 - q / 2) * Rq *
            ((2 * r : ℕ) : ℝ) ^ (1 - q) / μ ^ (1 - q))
          ((σ * invScalingFactor Γ) ^ (2 / (1 + q)) *
            (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ)) ^ (1 / (1 + q)) *
            Rq ^ (2 / (1 + q)) / μ ^ ((1 - q) / (1 + q))) ≤ rhs := by
    rw [hker, Nat.cast_one]
    exact add_le_add le_rfl
      (mul_le_mul_of_nonneg_left ((min_le_left _ _).trans hterm1) (by norm_num))
  have hprob := hModel.probReal_gen_error_lqAligned e hσ hδ (by omega) hmp hn hlam1 hlam2
    hlam2_ub hd hq0 hq1 hRq hmu_pos (hstep.trans hReg)
  dsimp only at hprob
  have : IsProbabilityMeasure P := hModel.isProbability
  exact measureReal_genPred_le_of_genError hprob hstep

/-- **`r`-dimensional grid `γ_min ≥ c λ₂` prediction bound (`theory.tex:160`).** -/
theorem IsGaussianDesignModel.probReal_rDimGrid_gammaMin_ge_mul_lam2
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n m p r N s : ℕ}
    {X : Ω → Matrix (Fin n) (Fin p) ℝ} {ε Y : Ω → EuclideanSpace ℝ (Fin n)}
    {βStar : EuclideanSpace ℝ (Fin p)} {covMat : Matrix (Fin p) (Fin p) ℝ}
    {G : SimpleGraph (Fin p)} [DecidableRel G.Adj] (hr : 3 ≤ r) (hN : 2 ≤ N)
    (φ : G ≃g SimpleGraph.boxPower r (SimpleGraph.pathGraph N)) (e : Fin m ≃ G.edgeFinset)
    {σ : ℝ} (hModel : IsGaussianDesignModel P X ε Y βStar covMat σ)
    {δ lam1 lam2 c : ℝ} (hσ : 0 < σ) (hδ : 0 < δ) (hn : 10 ≤ n) (hc : 0 < c)
    (hCov_pos : 0 < gammaMax covMat) (hΓβ_ne : (graphIncMatrix G e).toEuclideanLin βStar ≠ 0)
    (hlam1 : lam1 = 32 * σ * invScalingFactor (graphIncMatrix G e) *
      Real.sqrt (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ)))
    (hlam2 : lam2 = lam1 / (8 * linftyNorm ((graphIncMatrix G e).toEuclideanLin βStar)))
    (hc_mu : c * lam2 ≤ gammaMin ((1 / 64 : ℝ) • covMat +
      lam2 • ((graphIncMatrix G e)ᵀ * graphIncMatrix G e)))
    (hs : IsJumpSparse (graphIncMatrix G e) βStar s)
    (hReg : (2048 / c) * σ * Real.sqrt (gammaMax covMat) *
        linftyNorm ((graphIncMatrix G e).toEuclideanLin βStar) *
        (Real.sqrt 2 * (r : ℝ) * ((1 + δ ^ 2) / Real.sqrt ((n : ℝ) * Real.log (p : ℝ))) +
          2048 * (r : ℝ) * Real.sqrt ((r : ℝ) * 4 ^ (r - 1) / 2) * (s : ℝ) *
            Real.sqrt (Real.log (p : ℝ) / (n : ℝ))) ≤ σ ^ 2) :
    let Γ := graphIncMatrix G e
    let rhs := (2048 / c) * σ * Real.sqrt (gammaMax covMat) * linftyNorm (Γ.toEuclideanLin βStar) *
      (Real.sqrt 2 * (r : ℝ) * ((1 + δ ^ 2) / Real.sqrt ((n : ℝ) * Real.log (p : ℝ))) +
        2048 * (r : ℝ) * Real.sqrt ((r : ℝ) * 4 ^ (r - 1) / 2) * (s : ℝ) *
          Real.sqrt (Real.log (p : ℝ) / (n : ℝ)))
    1 - thm1Const1 * Real.exp (-(n : ℝ) * thm1Const2) - 2 / (m : ℝ) - Real.exp (-δ ^ 2 / 2) ≤
      P.real (GenPredErrorEvent X Y Γ βStar covMat lam1 lam2 rhs) := by
  intro Γ rhs
  obtain ⟨_, hm12, hmp, hker, hd, _, _, _, hρ_lb, hρ_ub⟩ :=
    rDimGrid_prep hr hN hn φ e hModel.posSemidef_cov
  have hρ_pos : 0 < invScalingFactor Γ := lt_of_lt_of_le (by positivity) hρ_lb
  let ρ := invScalingFactor Γ
  have hterm1 : ((kerDim Γ : ℝ) + δ ^ 2) / (ρ * Real.sqrt ((n : ℝ) * Real.log (p : ℝ))) ≤
      Real.sqrt 2 * (r : ℝ) * ((1 + δ ^ 2) / Real.sqrt ((n : ℝ) * Real.log (p : ℝ))) := by
    rw [hker, Nat.cast_one]
    have hinv : 1 / ρ ≤ Real.sqrt 2 * (r : ℝ) :=
      (one_div_le_one_div_of_le (by positivity) hρ_lb).trans_eq (one_div_one_div _)
    calc (1 + δ ^ 2) / (ρ * Real.sqrt ((n : ℝ) * Real.log (p : ℝ)))
        = (1 / ρ) * ((1 + δ ^ 2) / Real.sqrt ((n : ℝ) * Real.log (p : ℝ))) := by ring
      _ ≤ (Real.sqrt 2 * (r : ℝ)) * ((1 + δ ^ 2) / Real.sqrt ((n : ℝ) * Real.log (p : ℝ))) :=
          mul_le_mul_of_nonneg_right hinv (by positivity)
  have hterm2 : 1024 * ρ * (Nat.min (2 * r) s : ℝ) * (s : ℝ) *
        Real.sqrt (Real.log (p : ℝ) / (n : ℝ)) ≤
      2048 * (r : ℝ) * Real.sqrt ((r : ℝ) * 4 ^ (r - 1) / 2) * (s : ℝ) *
        Real.sqrt (Real.log (p : ℝ) / (n : ℝ)) := by
    have hmin_le : (Nat.min (2 * r) s : ℝ) ≤ 2 * (r : ℝ) := by
      exact_mod_cast Nat.min_le_left (2 * r) s
    calc 1024 * ρ * (Nat.min (2 * r) s : ℝ) * (s : ℝ) * Real.sqrt (Real.log (p : ℝ) / (n : ℝ))
        ≤ 1024 * Real.sqrt ((r : ℝ) * 4 ^ (r - 1) / 2) * (2 * (r : ℝ)) * (s : ℝ) *
            Real.sqrt (Real.log (p : ℝ) / (n : ℝ)) := by gcongr
      _ = 2048 * (r : ℝ) * Real.sqrt ((r : ℝ) * 4 ^ (r - 1) / 2) * (s : ℝ) *
            Real.sqrt (Real.log (p : ℝ) / (n : ℝ)) := by ring
  have hinf_pos : 0 < linftyNorm (Γ.toEuclideanLin βStar) :=
    lt_of_le_of_ne (linftyNorm_nonneg _) (Ne.symm (mt linftyNorm_eq_zero_iff.mp hΓβ_ne))
  have hstep : (2048 / c) * σ * Real.sqrt (gammaMax covMat) * linftyNorm (Γ.toEuclideanLin βStar) *
        (((kerDim Γ : ℝ) + δ ^ 2) / (ρ * Real.sqrt ((n : ℝ) * Real.log (p : ℝ))) +
          1024 * ρ * (Nat.min (2 * r) s : ℝ) * (s : ℝ) * Real.sqrt (Real.log (p : ℝ) / (n : ℝ))) ≤
      rhs := mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) (by positivity)
  have hprob := hModel.probReal_gen_pred_of_gammaMin_ge_mul_lam2 e hσ hδ (by omega) hmp hn hc
    hCov_pos hρ_pos hΓβ_ne hlam1 hlam2 hc_mu hd hs (hstep.trans hReg)
  have : IsProbabilityMeasure P := hModel.isProbability
  exact measureReal_genPred_mono hprob hstep

end Papers.arxiv_2211_00292
end

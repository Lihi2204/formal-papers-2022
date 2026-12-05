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

public import Papers.arxiv_2211_00292.GridBounds

/-!
# Specialized Generalized Elastic Net Prediction Error Bounds for Complete and Star Graphs

Formalizes the Section 2.3 corollaries for the complete graph and the star graph.

## Source correspondence

- `arXiv:2211.00292v1`, Section 2.3 (`theory.tex:166-229`).

## Formalization Notes

None.
-/

public section
noncomputable section
namespace Papers.arxiv_2211_00292

open scoped BigOperators ENNReal InnerProductSpace Matrix MatrixOrder NNReal
open Finset Matrix MeasureTheory ProbabilityTheory

/-! ### 1. Shared Graph Setup Helpers -/

private lemma log_two_ge_half_gb : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have hexp : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  have h := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 2) hexp
  rw [one_div, Real.log_inv, Real.log_exp] at h; linarith

private lemma log_ge_half_of_two_le {p : ℕ} (hp : 2 ≤ p) : (1 / 2 : ℝ) ≤ Real.log (p : ℝ) :=
  log_two_ge_half_gb.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hp))

private lemma completeGraph_prep {p m n : ℕ} (hp : 3 ≤ p) (hn : 10 ≤ n)
    (e : Fin m ≃ (⊤ : SimpleGraph (Fin p)).edgeFinset)
    {covMat : Matrix (Fin p) (Fin p) ℝ} (hCov : covMat.PosSemidef) :
    3 ≤ m ∧ m ≤ p ^ 2 ∧ kerDim (graphIncMatrix (⊤ : SimpleGraph (Fin p)) e) = 1 ∧
      (⊤ : SimpleGraph (Fin p)).maxDegree = p - 1 ∧ 0 ≤ gammaMax covMat ∧ 0 < (p : ℝ) ∧
      0 < (n : ℝ) ∧ 0 < Real.log (p : ℝ) ∧
      1 / (p : ℝ) ≤ invScalingFactor (graphIncMatrix (⊤ : SimpleGraph (Fin p)) e) ∧
      invScalingFactor (graphIncMatrix (⊤ : SimpleGraph (Fin p)) e) ≤ 2 / (p : ℝ) := by
  obtain ⟨hker, hdeg, hm_eq⟩ := kerDim_and_maxDegree_top (by omega) e
  have hm3 : 3 ≤ m := by
    have : 3 * 2 ≤ p * (p - 1) := Nat.mul_le_mul hp (by omega)
    rw [hm_eq]; omega
  obtain ⟨hρ_lb, hρ_ub⟩ := invScalingFactor_graphIncMatrix_top_bounds (by omega) e
  have hlog : 0 < Real.log (p : ℝ) := by
    linarith [log_ge_half_of_two_le (Nat.le_trans (by norm_num) hp)]
  exact ⟨hm3, edgeCount_le_sq (⊤ : SimpleGraph (Fin p)) e, hker, hdeg,
    gammaMax_nonneg_of_posSemidef hCov, Nat.cast_pos.mpr (by omega),
    Nat.cast_pos.mpr (by omega), hlog, hρ_lb, hρ_ub⟩

private lemma starGraph_prep {p m n : ℕ} (hp : 3 ≤ p) (hn : 10 ≤ n) (cCenter : Fin p)
    (e : Fin m ≃ (SimpleGraph.starGraph cCenter).edgeFinset)
    {covMat : Matrix (Fin p) (Fin p) ℝ} (hCov : covMat.PosSemidef) :
    2 ≤ m ∧ m ≤ p ^ 2 ∧ kerDim (graphIncMatrix (SimpleGraph.starGraph cCenter) e) = 1 ∧
      (SimpleGraph.starGraph cCenter).maxDegree ≤ p ∧ 0 ≤ gammaMax covMat ∧
      0 < (n : ℝ) ∧ 0 < Real.log (p : ℝ) ∧
      1 / Real.sqrt 2 ≤ invScalingFactor (graphIncMatrix (SimpleGraph.starGraph cCenter) e) ∧
      invScalingFactor (graphIncMatrix (SimpleGraph.starGraph cCenter) e) ≤ 1 := by
  obtain ⟨hker, hm_eq⟩ := kerDim_and_edgeCount_starGraph cCenter e
  have hdeg : (SimpleGraph.starGraph cCenter).maxDegree ≤ p :=
    SimpleGraph.maxDegree_le_of_forall_degree_le _ p fun v ↦ by
      simpa [Fintype.card_fin] using ((SimpleGraph.starGraph cCenter).degree_lt_card_verts v).le
  obtain ⟨hρ_lb, hρ_ub⟩ := invScalingFactor_graphIncMatrix_starGraph_bounds (by omega) cCenter e
  have hlog : 0 < Real.log (p : ℝ) := by
    linarith [log_ge_half_of_two_le (Nat.le_trans (by norm_num) hp)]
  exact ⟨by omega, edgeCount_le_sq (SimpleGraph.starGraph cCenter) e, hker, hdeg,
    gammaMax_nonneg_of_posSemidef hCov, Nat.cast_pos.mpr (by omega), hlog, hρ_lb, hρ_ub⟩

/-! ### 2. Complete Graph Bounds (`theory.tex:176-194`) -/

/-- **Complete graph `ℓ₀`-sparsity prediction bound (`\label{eq:21}`, `theory.tex:178-180`).** -/
theorem IsGaussianDesignModel.probReal_completeGraph_jumpSparse
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n m p s : ℕ}
    {X : Ω → Matrix (Fin n) (Fin p) ℝ} {ε Y : Ω → EuclideanSpace ℝ (Fin n)}
    {βStar : EuclideanSpace ℝ (Fin p)} {covMat : Matrix (Fin p) (Fin p) ℝ}
    (e : Fin m ≃ (⊤ : SimpleGraph (Fin p)).edgeFinset) {σ : ℝ}
    (hModel : IsGaussianDesignModel P X ε Y βStar covMat σ)
    {δ lam1 lam2 : ℝ} (hσ : 0 < σ) (hδ : 0 < δ) (hp : 3 ≤ p) (hn : 10 ≤ n)
    (hlam1 : lam1 = 32 * σ * invScalingFactor (graphIncMatrix (⊤ : SimpleGraph (Fin p)) e) *
      Real.sqrt (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ)))
    (hlam2 : 0 ≤ lam2)
    (hlam2_ub : 8 * lam2 *
      linftyNorm ((graphIncMatrix (⊤ : SimpleGraph (Fin p)) e).toEuclideanLin βStar) ≤ lam1)
    (hs : IsJumpSparse (graphIncMatrix (⊤ : SimpleGraph (Fin p)) e) βStar s)
    (hmu_pos : 0 < gammaMin ((1 / 64 : ℝ) • covMat +
      lam2 • ((graphIncMatrix (⊤ : SimpleGraph (Fin p)) e)ᵀ *
        graphIncMatrix (⊤ : SimpleGraph (Fin p)) e)))
    (hReg : 8192 * (σ ^ 2 * gammaMax covMat / gammaMin ((1 / 64 : ℝ) • covMat +
        lam2 • ((graphIncMatrix (⊤ : SimpleGraph (Fin p)) e)ᵀ *
          graphIncMatrix (⊤ : SimpleGraph (Fin p)) e))) *
        ((1 + δ ^ 2) / (n : ℝ) +
          2048 * ((s : ℝ) * Real.log (p : ℝ) / ((p : ℝ) * (n : ℝ)))) ≤ σ ^ 2) :
    let Γ := graphIncMatrix (⊤ : SimpleGraph (Fin p)) e
    let μ := gammaMin ((1 / 64 : ℝ) • covMat + lam2 • (Γᵀ * Γ))
    let rhs := 8192 * (σ ^ 2 * gammaMax covMat / μ) *
      ((1 + δ ^ 2) / (n : ℝ) + 2048 * ((s : ℝ) * Real.log (p : ℝ) / ((p : ℝ) * (n : ℝ))))
    1 - thm1Const1 * Real.exp (-(n : ℝ) * thm1Const2) - 2 / (m : ℝ) - Real.exp (-δ ^ 2 / 2) ≤
      P.real (GenPredErrorEvent X Y Γ βStar covMat lam1 lam2 rhs) := by
  intro Γ μ rhs
  obtain ⟨hm3, hmp, hker, hdeg, hgm_nn, hp_pos, hn_pos, hlog_pos, _, _⟩ :=
    completeGraph_prep hp hn e hModel.posSemidef_cov
  have hρ_eq := invScalingFactor_graphIncMatrix_top (by omega) e
  have hmin_le : (Nat.min (p - 1) s : ℝ) ≤ (p : ℝ) := by
    have : Nat.min (p - 1) s ≤ p := (Nat.min_le_left _ _).trans (Nat.sub_le p 1)
    exact_mod_cast this
  have hterm_le : 1024 * invScalingFactor Γ ^ 2 * (Nat.min (p - 1) s : ℝ) *
        ((s : ℝ) * Real.log (p : ℝ) / (n : ℝ)) ≤
      2048 * ((s : ℝ) * Real.log (p : ℝ) / ((p : ℝ) * (n : ℝ))) := by
    have hρ_sq : invScalingFactor Γ ^ 2 = 2 / (p : ℝ) ^ 2 := by
      change invScalingFactor (graphIncMatrix (⊤ : SimpleGraph (Fin p)) e) ^ 2 = _
      rw [hρ_eq, div_pow, Real.sq_sqrt (by norm_num)]
    rw [hρ_sq]
    calc 1024 * (2 / (p : ℝ) ^ 2) * (Nat.min (p - 1) s : ℝ) *
          ((s : ℝ) * Real.log (p : ℝ) / (n : ℝ))
        ≤ 1024 * (2 / (p : ℝ) ^ 2) * (p : ℝ) * ((s : ℝ) * Real.log (p : ℝ) / (n : ℝ)) := by
          gcongr
      _ = 2048 * ((s : ℝ) * Real.log (p : ℝ) / ((p : ℝ) * (n : ℝ))) := by
          field_simp [hp_pos.ne', hn_pos.ne']; ring
  have hstep : 8192 * (σ ^ 2 * gammaMax covMat / μ) *
        (((kerDim Γ : ℝ) + δ ^ 2) / (n : ℝ) +
          1024 * invScalingFactor Γ ^ 2 * (Nat.min (p - 1) s : ℝ) *
            ((s : ℝ) * Real.log (p : ℝ) / (n : ℝ))) ≤ rhs := by
    rw [hker, Nat.cast_one]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hterm_le) (by positivity)
  have hprob := hModel.probReal_gen_error_jumpSparse e hσ hδ (by omega) hmp hn hlam1 hlam2
    hlam2_ub hdeg.le hs hmu_pos (hstep.trans hReg)
  dsimp only at hprob
  have : IsProbabilityMeasure P := hModel.isProbability
  exact measureReal_genPred_le_of_genError hprob hstep

/-- **Complete graph `ℓ₁` smoothness prediction bound (`theory.tex:182`).** -/
theorem IsGaussianDesignModel.probReal_completeGraph_l1Sparse
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n m p : ℕ}
    {X : Ω → Matrix (Fin n) (Fin p) ℝ} {ε Y : Ω → EuclideanSpace ℝ (Fin n)}
    {βStar : EuclideanSpace ℝ (Fin p)} {covMat : Matrix (Fin p) (Fin p) ℝ}
    (e : Fin m ≃ (⊤ : SimpleGraph (Fin p)).edgeFinset) {σ : ℝ}
    (hModel : IsGaussianDesignModel P X ε Y βStar covMat σ)
    {δ lam1 lam2 : ℝ} (hσ : 0 < σ) (hδ : 0 < δ) (hp : 3 ≤ p) (hn : 10 ≤ n)
    (hlam1 : lam1 = 32 * σ * invScalingFactor (graphIncMatrix (⊤ : SimpleGraph (Fin p)) e) *
      Real.sqrt (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ)))
    (hlam2 : 0 ≤ lam2)
    (hlam2_ub : 8 * lam2 *
      linftyNorm ((graphIncMatrix (⊤ : SimpleGraph (Fin p)) e).toEuclideanLin βStar) ≤ lam1)
    (hmu_pos : 0 < gammaMin ((1 / 64 : ℝ) • covMat +
      lam2 • ((graphIncMatrix (⊤ : SimpleGraph (Fin p)) e)ᵀ *
        graphIncMatrix (⊤ : SimpleGraph (Fin p)) e)))
    (hReg : 8192 * (σ ^ 2 * gammaMax covMat / gammaMin ((1 / 64 : ℝ) • covMat +
        lam2 • ((graphIncMatrix (⊤ : SimpleGraph (Fin p)) e)ᵀ *
          graphIncMatrix (⊤ : SimpleGraph (Fin p)) e))) * ((1 + δ ^ 2) / (n : ℝ)) +
      (65536 * σ / (p : ℝ)) * Real.sqrt (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ)) *
        EuclideanSpace.l1Norm ((graphIncMatrix (⊤ : SimpleGraph (Fin p)) e).toEuclideanLin βStar) ≤
      σ ^ 2) :
    let Γ := graphIncMatrix (⊤ : SimpleGraph (Fin p)) e
    let μ := gammaMin ((1 / 64 : ℝ) • covMat + lam2 • (Γᵀ * Γ))
    let rhs := 8192 * (σ ^ 2 * gammaMax covMat / μ) * ((1 + δ ^ 2) / (n : ℝ)) +
      (65536 * σ / (p : ℝ)) * Real.sqrt (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ)) *
        EuclideanSpace.l1Norm (Γ.toEuclideanLin βStar)
    1 - thm1Const1 * Real.exp (-(n : ℝ) * thm1Const2) - 2 / (m : ℝ) - Real.exp (-δ ^ 2 / 2) ≤
      P.real (GenPredErrorEvent X Y Γ βStar covMat lam1 lam2 rhs) := by
  intro Γ μ rhs
  obtain ⟨hm3, hmp, hker, _, _, _, _, _, _, hρ_ub⟩ :=
    completeGraph_prep hp hn e hModel.posSemidef_cov
  have hstep : 8192 * (σ ^ 2 * gammaMax covMat / μ) * (((kerDim Γ : ℝ) + δ ^ 2) / (n : ℝ)) +
        32768 * σ * invScalingFactor Γ *
          Real.sqrt (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ)) *
          EuclideanSpace.l1Norm (Γ.toEuclideanLin βStar) ≤ rhs := by
    rw [hker, Nat.cast_one]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (EuclideanSpace.l1Norm_nonneg _))
    calc 32768 * σ * invScalingFactor Γ *
          Real.sqrt (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ))
        ≤ 32768 * σ * (2 / (p : ℝ)) *
            Real.sqrt (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ)) := by gcongr
      _ = (65536 * σ / (p : ℝ)) *
            Real.sqrt (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ)) := by ring
  have hprob := hModel.probReal_gen_error_l1Sparse Γ hσ hδ (by omega) hmp hn hlam1 hlam2 hlam2_ub
    hmu_pos (hstep.trans hReg)
  dsimp only at hprob
  have : IsProbabilityMeasure P := hModel.isProbability
  exact measureReal_genPred_le_of_genError hprob hstep

/-- **Complete graph `ℓ_q` smoothness prediction bound (`\label{eq:Rq-complete}`,
`theory.tex:185`).** -/
theorem IsGaussianDesignModel.probReal_completeGraph_lqAligned
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n m p : ℕ}
    {X : Ω → Matrix (Fin n) (Fin p) ℝ} {ε Y : Ω → EuclideanSpace ℝ (Fin n)}
    {βStar : EuclideanSpace ℝ (Fin p)} {covMat : Matrix (Fin p) (Fin p) ℝ}
    (e : Fin m ≃ (⊤ : SimpleGraph (Fin p)).edgeFinset) {σ : ℝ}
    (hModel : IsGaussianDesignModel P X ε Y βStar covMat σ)
    {δ lam1 lam2 q Rq : ℝ} (hσ : 0 < σ) (hδ : 0 < δ) (hp : 3 ≤ p) (hn : 10 ≤ n)
    (hlam1 : lam1 = 32 * σ * invScalingFactor (graphIncMatrix (⊤ : SimpleGraph (Fin p)) e) *
      Real.sqrt (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ)))
    (hlam2 : 0 ≤ lam2)
    (hlam2_ub : 8 * lam2 *
      linftyNorm ((graphIncMatrix (⊤ : SimpleGraph (Fin p)) e).toEuclideanLin βStar) ≤ lam1)
    (hq0 : 0 < q) (hq1 : q < 1)
    (hRq : IsLqAligned (graphIncMatrix (⊤ : SimpleGraph (Fin p)) e) βStar q Rq)
    (hmu_pos : 0 < gammaMin ((1 / 64 : ℝ) • covMat +
      lam2 • ((graphIncMatrix (⊤ : SimpleGraph (Fin p)) e)ᵀ *
        graphIncMatrix (⊤ : SimpleGraph (Fin p)) e)))
    (hReg : 8192 * (σ ^ 2 * gammaMax covMat / gammaMin ((1 / 64 : ℝ) • covMat +
        lam2 • ((graphIncMatrix (⊤ : SimpleGraph (Fin p)) e)ᵀ *
          graphIncMatrix (⊤ : SimpleGraph (Fin p)) e))) * ((1 + δ ^ 2) / (n : ℝ)) +
      9437184 * ((2 * σ) ^ (2 - q) * (Rq / (p : ℝ)) *
          (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ)) ^ (1 - q / 2) /
          (gammaMin ((1 / 64 : ℝ) • covMat +
            lam2 • ((graphIncMatrix (⊤ : SimpleGraph (Fin p)) e)ᵀ *
              graphIncMatrix (⊤ : SimpleGraph (Fin p)) e))) ^ (1 - q)) ≤ σ ^ 2) :
    let Γ := graphIncMatrix (⊤ : SimpleGraph (Fin p)) e
    let μ := gammaMin ((1 / 64 : ℝ) • covMat + lam2 • (Γᵀ * Γ))
    let rhs := 8192 * (σ ^ 2 * gammaMax covMat / μ) * ((1 + δ ^ 2) / (n : ℝ)) +
      9437184 * ((2 * σ) ^ (2 - q) * (Rq / (p : ℝ)) *
        (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ)) ^ (1 - q / 2) / μ ^ (1 - q))
    1 - thm1Const1 * Real.exp (-(n : ℝ) * thm1Const2) - 2 / (m : ℝ) - Real.exp (-δ ^ 2 / 2) ≤
      P.real (GenPredErrorEvent X Y Γ βStar covMat lam1 lam2 rhs) := by
  intro Γ μ rhs
  obtain ⟨hm3, hmp, hker, hdeg, hgm_nn, hp_pos, hn_pos, hlog_pos, _, hρ_ub⟩ :=
    completeGraph_prep hp hn e hModel.posSemidef_cov
  have hRq_nn : 0 ≤ Rq := (lqSum_nonneg q (Γ.toEuclideanLin βStar)).trans (isLqAligned_iff.mp hRq)
  have hpow_ρ : (σ * invScalingFactor Γ) ^ (2 - q) ≤ (2 * σ) ^ (2 - q) / (p : ℝ) ^ (2 - q) := by
    rw [← Real.div_rpow (by positivity) hp_pos.le]
    exact Real.rpow_le_rpow (mul_nonneg hσ.le (invScalingFactor_nonneg Γ))
      (by linarith [mul_le_mul_of_nonneg_left hρ_ub hσ.le,
        show σ * (2 / (p : ℝ)) = 2 * σ / (p : ℝ) by ring]) (by linarith)
  have hpow_d : ((p - 1 : ℕ) : ℝ) ^ (1 - q) ≤ (p : ℝ) ^ (1 - q) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast Nat.sub_le p 1) (by linarith)
  have hp_rpow : (p : ℝ) ^ (1 - q) / (p : ℝ) ^ (2 - q) = (p : ℝ)⁻¹ := by
    rw [← Real.rpow_sub hp_pos, show (1 - q) - (2 - q) = (-1 : ℝ) by ring, Real.rpow_neg_one]
  have hterm1 : (σ * invScalingFactor Γ) ^ (2 - q) *
        (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ)) ^ (1 - q / 2) * Rq *
        ((p - 1 : ℕ) : ℝ) ^ (1 - q) / μ ^ (1 - q) ≤
      (2 * σ) ^ (2 - q) * (Rq / (p : ℝ)) *
        (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ)) ^ (1 - q / 2) / μ ^ (1 - q) := by
    refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg hmu_pos.le _)
    have hmul := mul_le_mul hpow_ρ hpow_d (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)
    calc (σ * invScalingFactor Γ) ^ (2 - q) *
          (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ)) ^ (1 - q / 2) * Rq *
          ((p - 1 : ℕ) : ℝ) ^ (1 - q)
        = ((σ * invScalingFactor Γ) ^ (2 - q) * ((p - 1 : ℕ) : ℝ) ^ (1 - q)) *
            ((gammaMax covMat * Real.log (p : ℝ) / (n : ℝ)) ^ (1 - q / 2) * Rq) := by ring
      _ ≤ ((2 * σ) ^ (2 - q) / (p : ℝ) ^ (2 - q) * (p : ℝ) ^ (1 - q)) *
            ((gammaMax covMat * Real.log (p : ℝ) / (n : ℝ)) ^ (1 - q / 2) * Rq) :=
          mul_le_mul_of_nonneg_right hmul (mul_nonneg (Real.rpow_nonneg (by positivity) _) hRq_nn)
      _ = (2 * σ) ^ (2 - q) * ((p : ℝ) ^ (1 - q) / (p : ℝ) ^ (2 - q)) *
            (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ)) ^ (1 - q / 2) * Rq := by ring
      _ = (2 * σ) ^ (2 - q) * (Rq / (p : ℝ)) *
            (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ)) ^ (1 - q / 2) := by
          rw [hp_rpow, div_eq_mul_inv]; ring
  have hstep : 8192 * (σ ^ 2 * gammaMax covMat / μ) * (((kerDim Γ : ℝ) + δ ^ 2) / (n : ℝ)) +
        9437184 * min ((σ * invScalingFactor Γ) ^ (2 - q) *
            (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ)) ^ (1 - q / 2) * Rq *
            ((p - 1 : ℕ) : ℝ) ^ (1 - q) / μ ^ (1 - q))
          ((σ * invScalingFactor Γ) ^ (2 / (1 + q)) *
            (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ)) ^ (1 / (1 + q)) *
            Rq ^ (2 / (1 + q)) / μ ^ ((1 - q) / (1 + q))) ≤ rhs := by
    rw [hker, Nat.cast_one]
    exact add_le_add le_rfl
      (mul_le_mul_of_nonneg_left ((min_le_left _ _).trans hterm1) (by norm_num))
  have hprob := hModel.probReal_gen_error_lqAligned e hσ hδ (by omega) hmp hn hlam1 hlam2
    hlam2_ub hdeg.le hq0 hq1 hRq hmu_pos (hstep.trans hReg)
  dsimp only at hprob
  have : IsProbabilityMeasure P := hModel.isProbability
  exact measureReal_genPred_le_of_genError hprob hstep

/-- **Complete graph `γ_min ≥ c λ₂` prediction bound (`\label{eq:23}`, `theory.tex:189`).** -/
theorem IsGaussianDesignModel.probReal_completeGraph_gammaMin_ge_mul_lam2
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n m p s : ℕ}
    {X : Ω → Matrix (Fin n) (Fin p) ℝ} {ε Y : Ω → EuclideanSpace ℝ (Fin n)}
    {βStar : EuclideanSpace ℝ (Fin p)} {covMat : Matrix (Fin p) (Fin p) ℝ}
    (e : Fin m ≃ (⊤ : SimpleGraph (Fin p)).edgeFinset) {σ : ℝ}
    (hModel : IsGaussianDesignModel P X ε Y βStar covMat σ)
    {δ lam1 lam2 c : ℝ} (hσ : 0 < σ) (hδ : 0 < δ) (hp : 3 ≤ p) (hn : 10 ≤ n) (hc : 0 < c)
    (hCov_pos : 0 < gammaMax covMat)
    (hΓβ_ne : (graphIncMatrix (⊤ : SimpleGraph (Fin p)) e).toEuclideanLin βStar ≠ 0)
    (hlam1 : lam1 = 32 * σ * invScalingFactor (graphIncMatrix (⊤ : SimpleGraph (Fin p)) e) *
      Real.sqrt (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ)))
    (hlam2 : lam2 = lam1 /
      (8 * linftyNorm ((graphIncMatrix (⊤ : SimpleGraph (Fin p)) e).toEuclideanLin βStar)))
    (hc_mu : c * lam2 ≤ gammaMin ((1 / 64 : ℝ) • covMat +
      lam2 • ((graphIncMatrix (⊤ : SimpleGraph (Fin p)) e)ᵀ *
        graphIncMatrix (⊤ : SimpleGraph (Fin p)) e)))
    (hs : IsJumpSparse (graphIncMatrix (⊤ : SimpleGraph (Fin p)) e) βStar s)
    (hReg : (2048 / c) * σ * Real.sqrt (gammaMax covMat) *
        linftyNorm ((graphIncMatrix (⊤ : SimpleGraph (Fin p)) e).toEuclideanLin βStar) *
        ((p : ℝ) * (1 + δ ^ 2) / Real.sqrt ((n : ℝ) * Real.log (p : ℝ)) +
          2048 * (s : ℝ) * Real.sqrt (Real.log (p : ℝ) / (n : ℝ))) ≤ σ ^ 2) :
    let Γ := graphIncMatrix (⊤ : SimpleGraph (Fin p)) e
    let rhs := (2048 / c) * σ * Real.sqrt (gammaMax covMat) * linftyNorm (Γ.toEuclideanLin βStar) *
      ((p : ℝ) * (1 + δ ^ 2) / Real.sqrt ((n : ℝ) * Real.log (p : ℝ)) +
        2048 * (s : ℝ) * Real.sqrt (Real.log (p : ℝ) / (n : ℝ)))
    1 - thm1Const1 * Real.exp (-(n : ℝ) * thm1Const2) - 2 / (m : ℝ) - Real.exp (-δ ^ 2 / 2) ≤
      P.real (GenPredErrorEvent X Y Γ βStar covMat lam1 lam2 rhs) := by
  intro Γ rhs
  obtain ⟨hm3, hmp, hker, hdeg, _, hp_pos, _, _, hρ_lb, hρ_ub⟩ :=
    completeGraph_prep hp hn e hModel.posSemidef_cov
  have hρ_pos : 0 < invScalingFactor Γ := lt_of_lt_of_le (by positivity) hρ_lb
  let ρ := invScalingFactor Γ
  have hterm1 : ((kerDim Γ : ℝ) + δ ^ 2) / (ρ * Real.sqrt ((n : ℝ) * Real.log (p : ℝ))) ≤
      (p : ℝ) * (1 + δ ^ 2) / Real.sqrt ((n : ℝ) * Real.log (p : ℝ)) := by
    rw [hker, Nat.cast_one]
    have hinv : 1 / ρ ≤ (p : ℝ) :=
      (one_div_le_one_div_of_le (by positivity) hρ_lb).trans_eq (one_div_one_div _)
    calc (1 + δ ^ 2) / (ρ * Real.sqrt ((n : ℝ) * Real.log (p : ℝ)))
        = (1 / ρ) * ((1 + δ ^ 2) / Real.sqrt ((n : ℝ) * Real.log (p : ℝ))) := by ring
      _ ≤ (p : ℝ) * ((1 + δ ^ 2) / Real.sqrt ((n : ℝ) * Real.log (p : ℝ))) :=
          mul_le_mul_of_nonneg_right hinv (by positivity)
      _ = (p : ℝ) * (1 + δ ^ 2) / Real.sqrt ((n : ℝ) * Real.log (p : ℝ)) := by ring
  have hterm2 : 1024 * ρ * (Nat.min (p - 1) s : ℝ) * (s : ℝ) *
        Real.sqrt (Real.log (p : ℝ) / (n : ℝ)) ≤
      2048 * (s : ℝ) * Real.sqrt (Real.log (p : ℝ) / (n : ℝ)) := by
    have hmin_le : (Nat.min (p - 1) s : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast (Nat.min_le_left _ _).trans (Nat.sub_le p 1)
    have hmul : 1024 * ρ * (Nat.min (p - 1) s : ℝ) ≤ 1024 * (2 / (p : ℝ)) * (p : ℝ) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hρ_ub (by norm_num)) hmin_le (Nat.cast_nonneg _)
        (by positivity)
    have h2048 : 1024 * (2 / (p : ℝ)) * (p : ℝ) = 2048 := by field_simp [hp_pos.ne']; ring
    rw [h2048] at hmul
    gcongr
  have hinf_pos : 0 < linftyNorm (Γ.toEuclideanLin βStar) :=
    lt_of_le_of_ne (linftyNorm_nonneg _) (Ne.symm (mt linftyNorm_eq_zero_iff.mp hΓβ_ne))
  have hstep : (2048 / c) * σ * Real.sqrt (gammaMax covMat) * linftyNorm (Γ.toEuclideanLin βStar) *
        (((kerDim Γ : ℝ) + δ ^ 2) / (ρ * Real.sqrt ((n : ℝ) * Real.log (p : ℝ))) +
          1024 * ρ * (Nat.min (p - 1) s : ℝ) * (s : ℝ) * Real.sqrt (Real.log (p : ℝ) / (n : ℝ))) ≤
      rhs := mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) (by positivity)
  have hprob := hModel.probReal_gen_pred_of_gammaMin_ge_mul_lam2 e hσ hδ (by omega) hmp hn hc
    hCov_pos hρ_pos hΓβ_ne hlam1 hlam2 hc_mu hdeg.le hs (hstep.trans hReg)
  have : IsProbabilityMeasure P := hModel.isProbability
  exact measureReal_genPred_mono hprob hstep

/-! ### 3. Star Graph Bounds (`theory.tex:208-226`) -/

/-- **Star graph `ℓ₀`-sparsity prediction bound (`\label{eq:24}`, `theory.tex:210-212`).** -/
theorem IsGaussianDesignModel.probReal_starGraph_jumpSparse
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n m p s : ℕ}
    {X : Ω → Matrix (Fin n) (Fin p) ℝ} {ε Y : Ω → EuclideanSpace ℝ (Fin n)}
    {βStar : EuclideanSpace ℝ (Fin p)} {covMat : Matrix (Fin p) (Fin p) ℝ}
    (cCenter : Fin p) (e : Fin m ≃ (SimpleGraph.starGraph cCenter).edgeFinset) {σ : ℝ}
    (hModel : IsGaussianDesignModel P X ε Y βStar covMat σ)
    {δ lam1 lam2 : ℝ} (hσ : 0 < σ) (hδ : 0 < δ) (hp : 3 ≤ p) (hn : 10 ≤ n)
    (hlam1 : lam1 = 32 * σ * invScalingFactor (graphIncMatrix (SimpleGraph.starGraph cCenter) e) *
      Real.sqrt (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ)))
    (hlam2 : 0 ≤ lam2)
    (hlam2_ub : 8 * lam2 *
      linftyNorm ((graphIncMatrix (SimpleGraph.starGraph cCenter) e).toEuclideanLin βStar) ≤ lam1)
    (hs : IsJumpSparse (graphIncMatrix (SimpleGraph.starGraph cCenter) e) βStar s)
    (hmu_pos : 0 < gammaMin ((1 / 64 : ℝ) • covMat +
      lam2 • ((graphIncMatrix (SimpleGraph.starGraph cCenter) e)ᵀ *
        graphIncMatrix (SimpleGraph.starGraph cCenter) e)))
    (hReg : 8192 * (σ ^ 2 * gammaMax covMat / gammaMin ((1 / 64 : ℝ) • covMat +
        lam2 • ((graphIncMatrix (SimpleGraph.starGraph cCenter) e)ᵀ *
          graphIncMatrix (SimpleGraph.starGraph cCenter) e))) *
        ((1 + δ ^ 2) / (n : ℝ) +
          1024 * ((s : ℝ) ^ 2 * Real.log (p : ℝ) / (n : ℝ))) ≤ σ ^ 2) :
    let Γ := graphIncMatrix (SimpleGraph.starGraph cCenter) e
    let μ := gammaMin ((1 / 64 : ℝ) • covMat + lam2 • (Γᵀ * Γ))
    let rhs := 8192 * (σ ^ 2 * gammaMax covMat / μ) *
      ((1 + δ ^ 2) / (n : ℝ) + 1024 * ((s : ℝ) ^ 2 * Real.log (p : ℝ) / (n : ℝ)))
    1 - thm1Const1 * Real.exp (-(n : ℝ) * thm1Const2) - 2 / (m : ℝ) - Real.exp (-δ ^ 2 / 2) ≤
      P.real (GenPredErrorEvent X Y Γ βStar covMat lam1 lam2 rhs) := by
  intro Γ μ rhs
  obtain ⟨hm2, hmp, hker, hdeg, hgm_nn, hn_pos, hlog_pos, _, hρ_ub⟩ :=
    starGraph_prep hp hn cCenter e hModel.posSemidef_cov
  have hρ_sq : invScalingFactor Γ ^ 2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (invScalingFactor_nonneg Γ) hρ_ub 2
  have hmin_le : (Nat.min p s : ℝ) ≤ (s : ℝ) := Nat.cast_le.mpr (Nat.min_le_right _ _)
  have hterm_le : 1024 * invScalingFactor Γ ^ 2 * (Nat.min p s : ℝ) *
        ((s : ℝ) * Real.log (p : ℝ) / (n : ℝ)) ≤
      1024 * ((s : ℝ) ^ 2 * Real.log (p : ℝ) / (n : ℝ)) := by
    calc 1024 * invScalingFactor Γ ^ 2 * (Nat.min p s : ℝ) *
          ((s : ℝ) * Real.log (p : ℝ) / (n : ℝ))
        ≤ 1024 * 1 * (s : ℝ) * ((s : ℝ) * Real.log (p : ℝ) / (n : ℝ)) := by gcongr
      _ = 1024 * ((s : ℝ) ^ 2 * Real.log (p : ℝ) / (n : ℝ)) := by ring
  have hstep : 8192 * (σ ^ 2 * gammaMax covMat / μ) *
        (((kerDim Γ : ℝ) + δ ^ 2) / (n : ℝ) +
          1024 * invScalingFactor Γ ^ 2 * (Nat.min p s : ℝ) *
            ((s : ℝ) * Real.log (p : ℝ) / (n : ℝ))) ≤ rhs := by
    rw [hker, Nat.cast_one]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hterm_le) (by positivity)
  have hprob := hModel.probReal_gen_error_jumpSparse e hσ hδ hm2 hmp hn hlam1 hlam2 hlam2_ub
    hdeg hs hmu_pos (hstep.trans hReg)
  dsimp only at hprob
  have : IsProbabilityMeasure P := hModel.isProbability
  exact measureReal_genPred_le_of_genError hprob hstep

/-- **Star graph `ℓ₁` smoothness prediction bound (`\label{eq:25}`, `theory.tex:214`).** -/
theorem IsGaussianDesignModel.probReal_starGraph_l1Sparse
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n m p : ℕ}
    {X : Ω → Matrix (Fin n) (Fin p) ℝ} {ε Y : Ω → EuclideanSpace ℝ (Fin n)}
    {βStar : EuclideanSpace ℝ (Fin p)} {covMat : Matrix (Fin p) (Fin p) ℝ}
    (cCenter : Fin p) (e : Fin m ≃ (SimpleGraph.starGraph cCenter).edgeFinset) {σ : ℝ}
    (hModel : IsGaussianDesignModel P X ε Y βStar covMat σ)
    {δ lam1 lam2 : ℝ} (hσ : 0 < σ) (hδ : 0 < δ) (hp : 3 ≤ p) (hn : 10 ≤ n)
    (hlam1 : lam1 = 32 * σ * invScalingFactor (graphIncMatrix (SimpleGraph.starGraph cCenter) e) *
      Real.sqrt (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ)))
    (hlam2 : 0 ≤ lam2)
    (hlam2_ub : 8 * lam2 *
      linftyNorm ((graphIncMatrix (SimpleGraph.starGraph cCenter) e).toEuclideanLin βStar) ≤ lam1)
    (hmu_pos : 0 < gammaMin ((1 / 64 : ℝ) • covMat +
      lam2 • ((graphIncMatrix (SimpleGraph.starGraph cCenter) e)ᵀ *
        graphIncMatrix (SimpleGraph.starGraph cCenter) e)))
    (hReg : 8192 * (σ ^ 2 * gammaMax covMat / gammaMin ((1 / 64 : ℝ) • covMat +
        lam2 • ((graphIncMatrix (SimpleGraph.starGraph cCenter) e)ᵀ *
          graphIncMatrix (SimpleGraph.starGraph cCenter) e))) * ((1 + δ ^ 2) / (n : ℝ)) +
      32768 * σ * Real.sqrt (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ)) *
        EuclideanSpace.l1Norm ((graphIncMatrix (SimpleGraph.starGraph cCenter) e).toEuclideanLin
          βStar) ≤ σ ^ 2) :
    let Γ := graphIncMatrix (SimpleGraph.starGraph cCenter) e
    let μ := gammaMin ((1 / 64 : ℝ) • covMat + lam2 • (Γᵀ * Γ))
    let rhs := 8192 * (σ ^ 2 * gammaMax covMat / μ) * ((1 + δ ^ 2) / (n : ℝ)) +
      32768 * σ * Real.sqrt (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ)) *
        EuclideanSpace.l1Norm (Γ.toEuclideanLin βStar)
    1 - thm1Const1 * Real.exp (-(n : ℝ) * thm1Const2) - 2 / (m : ℝ) - Real.exp (-δ ^ 2 / 2) ≤
      P.real (GenPredErrorEvent X Y Γ βStar covMat lam1 lam2 rhs) := by
  intro Γ μ rhs
  obtain ⟨hm2, hmp, hker, _, _, _, _, _, hρ_ub⟩ :=
    starGraph_prep hp hn cCenter e hModel.posSemidef_cov
  have hstep : 8192 * (σ ^ 2 * gammaMax covMat / μ) * (((kerDim Γ : ℝ) + δ ^ 2) / (n : ℝ)) +
        32768 * σ * invScalingFactor Γ *
          Real.sqrt (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ)) *
          EuclideanSpace.l1Norm (Γ.toEuclideanLin βStar) ≤ rhs := by
    rw [hker, Nat.cast_one]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (EuclideanSpace.l1Norm_nonneg _))
    calc 32768 * σ * invScalingFactor Γ *
          Real.sqrt (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ))
        ≤ 32768 * σ * 1 * Real.sqrt (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ)) := by gcongr
      _ = 32768 * σ * Real.sqrt (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ)) := by ring
  have hprob := hModel.probReal_gen_error_l1Sparse Γ hσ hδ hm2 hmp hn hlam1 hlam2 hlam2_ub
    hmu_pos (hstep.trans hReg)
  dsimp only at hprob
  have : IsProbabilityMeasure P := hModel.isProbability
  exact measureReal_genPred_le_of_genError hprob hstep

/-- **Star graph `ℓ_q` smoothness prediction bound (`\label{eq:Rq-star}`, `theory.tex:217`).** -/
theorem IsGaussianDesignModel.probReal_starGraph_lqAligned
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n m p : ℕ}
    {X : Ω → Matrix (Fin n) (Fin p) ℝ} {ε Y : Ω → EuclideanSpace ℝ (Fin n)}
    {βStar : EuclideanSpace ℝ (Fin p)} {covMat : Matrix (Fin p) (Fin p) ℝ}
    (cCenter : Fin p) (e : Fin m ≃ (SimpleGraph.starGraph cCenter).edgeFinset) {σ : ℝ}
    (hModel : IsGaussianDesignModel P X ε Y βStar covMat σ)
    {δ lam1 lam2 q Rq : ℝ} (hσ : 0 < σ) (hδ : 0 < δ) (hp : 3 ≤ p) (hn : 10 ≤ n)
    (hlam1 : lam1 = 32 * σ * invScalingFactor (graphIncMatrix (SimpleGraph.starGraph cCenter) e) *
      Real.sqrt (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ)))
    (hlam2 : 0 ≤ lam2)
    (hlam2_ub : 8 * lam2 *
      linftyNorm ((graphIncMatrix (SimpleGraph.starGraph cCenter) e).toEuclideanLin βStar) ≤ lam1)
    (hq0 : 0 < q) (hq1 : q < 1)
    (hRq : IsLqAligned (graphIncMatrix (SimpleGraph.starGraph cCenter) e) βStar q Rq)
    (hmu_pos : 0 < gammaMin ((1 / 64 : ℝ) • covMat +
      lam2 • ((graphIncMatrix (SimpleGraph.starGraph cCenter) e)ᵀ *
        graphIncMatrix (SimpleGraph.starGraph cCenter) e)))
    (hReg : 8192 * (σ ^ 2 * gammaMax covMat / gammaMin ((1 / 64 : ℝ) • covMat +
        lam2 • ((graphIncMatrix (SimpleGraph.starGraph cCenter) e)ᵀ *
          graphIncMatrix (SimpleGraph.starGraph cCenter) e))) * ((1 + δ ^ 2) / (n : ℝ)) +
      9437184 * (σ ^ (2 / (1 + q)) *
          (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ)) ^ (1 / (1 + q)) * Rq ^ (2 / (1 + q)) /
          (gammaMin ((1 / 64 : ℝ) • covMat +
            lam2 • ((graphIncMatrix (SimpleGraph.starGraph cCenter) e)ᵀ *
              graphIncMatrix (SimpleGraph.starGraph cCenter) e))) ^ ((1 - q) / (1 + q))) ≤
        σ ^ 2) :
    let Γ := graphIncMatrix (SimpleGraph.starGraph cCenter) e
    let μ := gammaMin ((1 / 64 : ℝ) • covMat + lam2 • (Γᵀ * Γ))
    let rhs := 8192 * (σ ^ 2 * gammaMax covMat / μ) * ((1 + δ ^ 2) / (n : ℝ)) +
      9437184 * (σ ^ (2 / (1 + q)) *
        (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ)) ^ (1 / (1 + q)) *
        Rq ^ (2 / (1 + q)) / μ ^ ((1 - q) / (1 + q)))
    1 - thm1Const1 * Real.exp (-(n : ℝ) * thm1Const2) - 2 / (m : ℝ) - Real.exp (-δ ^ 2 / 2) ≤
      P.real (GenPredErrorEvent X Y Γ βStar covMat lam1 lam2 rhs) := by
  intro Γ μ rhs
  obtain ⟨hm2, hmp, hker, hdeg, hgm_nn, _, hlog_pos, _, hρ_ub⟩ :=
    starGraph_prep hp hn cCenter e hModel.posSemidef_cov
  have hRq_nn : 0 ≤ Rq := (lqSum_nonneg q (Γ.toEuclideanLin βStar)).trans (isLqAligned_iff.mp hRq)
  have hterm2 : (σ * invScalingFactor Γ) ^ (2 / (1 + q)) *
        (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ)) ^ (1 / (1 + q)) * Rq ^ (2 / (1 + q)) /
        μ ^ ((1 - q) / (1 + q)) ≤
      σ ^ (2 / (1 + q)) * (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ)) ^ (1 / (1 + q)) *
        Rq ^ (2 / (1 + q)) / μ ^ ((1 - q) / (1 + q)) := by
    refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg hmu_pos.le _)
    have hpow := Real.rpow_le_rpow (mul_nonneg hσ.le (invScalingFactor_nonneg Γ))
      (mul_le_of_le_one_right hσ.le hρ_ub) (by positivity : 0 ≤ 2 / (1 + q))
    gcongr
  have hstep : 8192 * (σ ^ 2 * gammaMax covMat / μ) * (((kerDim Γ : ℝ) + δ ^ 2) / (n : ℝ)) +
        9437184 * min ((σ * invScalingFactor Γ) ^ (2 - q) *
            (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ)) ^ (1 - q / 2) * Rq *
            (p : ℝ) ^ (1 - q) / μ ^ (1 - q))
          ((σ * invScalingFactor Γ) ^ (2 / (1 + q)) *
            (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ)) ^ (1 / (1 + q)) *
            Rq ^ (2 / (1 + q)) / μ ^ ((1 - q) / (1 + q))) ≤ rhs := by
    rw [hker, Nat.cast_one]
    exact add_le_add le_rfl
      (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans hterm2) (by norm_num))
  have hprob := hModel.probReal_gen_error_lqAligned e hσ hδ hm2 hmp hn hlam1 hlam2 hlam2_ub
    hdeg hq0 hq1 hRq hmu_pos (hstep.trans hReg)
  dsimp only at hprob
  have : IsProbabilityMeasure P := hModel.isProbability
  exact measureReal_genPred_le_of_genError hprob hstep

/-- **Star graph `γ_min ≥ c λ₂` prediction bound (`\label{eq:26}`, `theory.tex:221`).** -/
theorem IsGaussianDesignModel.probReal_starGraph_gammaMin_ge_mul_lam2
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n m p s : ℕ}
    {X : Ω → Matrix (Fin n) (Fin p) ℝ} {ε Y : Ω → EuclideanSpace ℝ (Fin n)}
    {βStar : EuclideanSpace ℝ (Fin p)} {covMat : Matrix (Fin p) (Fin p) ℝ}
    (cCenter : Fin p) (e : Fin m ≃ (SimpleGraph.starGraph cCenter).edgeFinset) {σ : ℝ}
    (hModel : IsGaussianDesignModel P X ε Y βStar covMat σ)
    {δ lam1 lam2 c : ℝ} (hσ : 0 < σ) (hδ : 0 < δ) (hp : 3 ≤ p) (hn : 10 ≤ n) (hc : 0 < c)
    (hCov_pos : 0 < gammaMax covMat)
    (hΓβ_ne : (graphIncMatrix (SimpleGraph.starGraph cCenter) e).toEuclideanLin βStar ≠ 0)
    (hlam1 : lam1 = 32 * σ * invScalingFactor (graphIncMatrix (SimpleGraph.starGraph cCenter) e) *
      Real.sqrt (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ)))
    (hlam2 : lam2 = lam1 / (8 * linftyNorm
      ((graphIncMatrix (SimpleGraph.starGraph cCenter) e).toEuclideanLin βStar)))
    (hc_mu : c * lam2 ≤ gammaMin ((1 / 64 : ℝ) • covMat +
      lam2 • ((graphIncMatrix (SimpleGraph.starGraph cCenter) e)ᵀ *
        graphIncMatrix (SimpleGraph.starGraph cCenter) e)))
    (hs : IsJumpSparse (graphIncMatrix (SimpleGraph.starGraph cCenter) e) βStar s)
    (hReg : (2048 / c) * σ * Real.sqrt (gammaMax covMat) *
        linftyNorm ((graphIncMatrix (SimpleGraph.starGraph cCenter) e).toEuclideanLin βStar) *
        (Real.sqrt 2 * ((1 + δ ^ 2) / Real.sqrt ((n : ℝ) * Real.log (p : ℝ))) +
          1024 * (s : ℝ) ^ 2 * Real.sqrt (Real.log (p : ℝ) / (n : ℝ))) ≤ σ ^ 2) :
    let Γ := graphIncMatrix (SimpleGraph.starGraph cCenter) e
    let rhs := (2048 / c) * σ * Real.sqrt (gammaMax covMat) * linftyNorm (Γ.toEuclideanLin βStar) *
      (Real.sqrt 2 * ((1 + δ ^ 2) / Real.sqrt ((n : ℝ) * Real.log (p : ℝ))) +
        1024 * (s : ℝ) ^ 2 * Real.sqrt (Real.log (p : ℝ) / (n : ℝ)))
    1 - thm1Const1 * Real.exp (-(n : ℝ) * thm1Const2) - 2 / (m : ℝ) - Real.exp (-δ ^ 2 / 2) ≤
      P.real (GenPredErrorEvent X Y Γ βStar covMat lam1 lam2 rhs) := by
  intro Γ rhs
  obtain ⟨hm2, hmp, hker, hdeg, _, _, _, hρ_lb, hρ_ub⟩ :=
    starGraph_prep hp hn cCenter e hModel.posSemidef_cov
  have hρ_pos : 0 < invScalingFactor Γ := lt_of_lt_of_le (by positivity) hρ_lb
  let ρ := invScalingFactor Γ
  have hterm1 : ((kerDim Γ : ℝ) + δ ^ 2) / (ρ * Real.sqrt ((n : ℝ) * Real.log (p : ℝ))) ≤
      Real.sqrt 2 * ((1 + δ ^ 2) / Real.sqrt ((n : ℝ) * Real.log (p : ℝ))) := by
    rw [hker, Nat.cast_one]
    have hinv : 1 / ρ ≤ Real.sqrt 2 :=
      (one_div_le_one_div_of_le (by positivity) hρ_lb).trans_eq (one_div_one_div _)
    calc (1 + δ ^ 2) / (ρ * Real.sqrt ((n : ℝ) * Real.log (p : ℝ)))
        = (1 / ρ) * ((1 + δ ^ 2) / Real.sqrt ((n : ℝ) * Real.log (p : ℝ))) := by ring
      _ ≤ Real.sqrt 2 * ((1 + δ ^ 2) / Real.sqrt ((n : ℝ) * Real.log (p : ℝ))) :=
          mul_le_mul_of_nonneg_right hinv (by positivity)
  have hterm2 : 1024 * ρ * (Nat.min p s : ℝ) * (s : ℝ) *
        Real.sqrt (Real.log (p : ℝ) / (n : ℝ)) ≤
      1024 * (s : ℝ) ^ 2 * Real.sqrt (Real.log (p : ℝ) / (n : ℝ)) := by
    have hmin_le : (Nat.min p s : ℝ) ≤ (s : ℝ) := Nat.cast_le.mpr (Nat.min_le_right _ _)
    calc 1024 * ρ * (Nat.min p s : ℝ) * (s : ℝ) * Real.sqrt (Real.log (p : ℝ) / (n : ℝ))
        ≤ 1024 * 1 * (s : ℝ) * (s : ℝ) * Real.sqrt (Real.log (p : ℝ) / (n : ℝ)) := by gcongr
      _ = 1024 * (s : ℝ) ^ 2 * Real.sqrt (Real.log (p : ℝ) / (n : ℝ)) := by ring
  have hinf_pos : 0 < linftyNorm (Γ.toEuclideanLin βStar) :=
    lt_of_le_of_ne (linftyNorm_nonneg _) (Ne.symm (mt linftyNorm_eq_zero_iff.mp hΓβ_ne))
  have hstep : (2048 / c) * σ * Real.sqrt (gammaMax covMat) *
        linftyNorm (Γ.toEuclideanLin βStar) *
        (((kerDim Γ : ℝ) + δ ^ 2) / (ρ * Real.sqrt ((n : ℝ) * Real.log (p : ℝ))) +
          1024 * ρ * (Nat.min p s : ℝ) * (s : ℝ) * Real.sqrt (Real.log (p : ℝ) / (n : ℝ))) ≤
      rhs := mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) (by positivity)
  have hprob := hModel.probReal_gen_pred_of_gammaMin_ge_mul_lam2 e hσ hδ hm2 hmp hn hc
    hCov_pos hρ_pos hΓβ_ne hlam1 hlam2 hc_mu hdeg hs (hstep.trans hReg)
  have : IsProbabilityMeasure P := hModel.isProbability
  exact measureReal_genPred_mono hprob hstep

end Papers.arxiv_2211_00292
end

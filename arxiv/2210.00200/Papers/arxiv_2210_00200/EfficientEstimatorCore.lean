module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenjie Hu, Ruoyu Wang, Wei Li, Wang Miao,
   "Semiparametric Efficient Fusion of Individual Data and Summary Statistics", arXiv:2210.00200
   (v7), https://arxiv.org/abs/2210.00200. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_00200.ClassicSemiparametric
public import Papers.arxiv_2210_00200.DataFusedRAL
public import Papers.arxiv_2210_00200.GaussianFusionCLT

import PaperLib.Probability.CentralLimitTheorem.MatrixSlutsky
import TauCeti.MeasureTheory.Function.TendstoInDistribution

/-!
# Section 3.3 Core: Matrix Convergence & Algebraic Identities (`arXiv:2210.00200v7`)

Algebraic decomposition, fusion-gain consistency in probability, and covariance identities
supporting Theorem 5 in `EfficientEstimator.lean`.
-/

public section
open Filter Matrix MeasureTheory ProbabilityTheory Set Topology WithLp
open scoped ENNReal InnerProductSpace MatrixOrder NNReal
namespace Papers.arxiv_2210_00200
section Theorem3EfficientEstimator
variable {𝒵 𝒲 I J : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒲]
  {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {ℙn : (n : ℕ) → Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (ℙn n)] {P₀ : Measure 𝒵} {P₁ : Measure 𝒲}
  {τ : Measure 𝒵 → EuclideanSpace ℝ I} {β₀ : Measure 𝒵 → EuclideanSpace ℝ J}
  {β₁ : Measure 𝒲 → EuclideanSpace ℝ J} {φ φ_eff : I → Lp ℝ 2 P₀} {η_eff : J → Lp ℝ 2 P₀}
  {Z : (n : ℕ) → Ω n → Fin n → 𝒵} {m : ℕ → ℕ} {ρ : ℝ}
  {τ_int : (n : ℕ) → Ω n → EuclideanSpace ℝ I}
  {β_int β_tilde : (n : ℕ) → Ω n → EuclideanSpace ℝ J} {S_τβ : Matrix I J ℝ}
  {S_τβ_hat : (n : ℕ) → Ω n → Matrix I J ℝ} {S_ββ_hat S₁_hat : (n : ℕ) → Ω n → Matrix J J ℝ}
  {S_ββ S₁ Ω_work : Matrix J J ℝ}
/-- Positive definiteness of $\rho^{-1} S_1 + S_{\beta\beta}$ for $0 < \rho$, $S_1 \succeq 0$,
and $S_{\beta\beta} \succ 0$. -/
theorem posDef_inv_smul_add_of_posSemidef_of_posDef [Finite J] (hρ : 0 < ρ) (hS₁ : S₁.PosSemidef)
    (hS_ββ : S_ββ.PosDef) : (ρ⁻¹ • S₁ + S_ββ).PosDef := by
  cases nonempty_fintype J; have h1 : (ρ⁻¹ • S₁).PosSemidef := hS₁.smul (inv_nonneg.mpr hρ.le)
  rw [Matrix.posDef_iff_dotProduct_mulVec] at hS_ββ ⊢
  refine ⟨h1.isHermitian.add hS_ββ.1, fun x hx ↦ ?_⟩; rw [Matrix.add_mulVec, dotProduct_add]
  exact add_pos_of_nonneg_of_pos (h1.dotProduct_mulVec_nonneg x) (hS_ββ.2 hx)
/-- Fundamental error decomposition of `dataFusedEfficientEstimator`
(Equation (5), `EFusion.tex:544–549`). -/
theorem dataFusedEfficientEstimator_sub_eq [Fintype J] [DecidableEq J] (τ_int τ : EuclideanSpace ℝ
    I) (β_int β_tilde β : EuclideanSpace ℝ J) (S_τβ_hat S_τβ : Matrix I J ℝ) (S_ββ_hat S₁_hat S_ββ
    S₁ : Matrix J J ℝ) (ρ : ℝ) : dataFusedEfficientEstimator τ_int β_int β_tilde S_τβ_hat S_ββ_hat
    S₁_hat ρ - τ = ((τ_int - τ) - (fusionGainMatrix S_τβ S_ββ S₁ ρ).toEuclideanLin (β_int - β)) +
    (fusionGainMatrix S_τβ S_ββ S₁ ρ).toEuclideanLin (β_tilde - β) - (fusionGainMatrix S_τβ_hat
    S_ββ_hat S₁_hat ρ - fusionGainMatrix S_τβ S_ββ S₁ ρ).toEuclideanLin ((β_int - β) - (β_tilde -
    β)) := by
  have hpt (i : I) (j : J) : fusionGainMatrix S_τβ_hat S_ββ_hat S₁_hat ρ i j *
      (β_int.ofLp j - β_tilde.ofLp j) = fusionGainMatrix S_τβ S_ββ S₁ ρ i j *
      (β_int.ofLp j - β.ofLp j) - fusionGainMatrix S_τβ S_ββ S₁ ρ i j *
      (β_tilde.ofLp j - β.ofLp j) + (fusionGainMatrix S_τβ_hat S_ββ_hat S₁_hat ρ i j -
      fusionGainMatrix S_τβ S_ββ S₁ ρ i j) *
      (β_int.ofLp j - β.ofLp j - (β_tilde.ofLp j - β.ofLp j)) := by ring
  ext i; simp only [dataFusedEfficientEstimator_apply, PiLp.sub_apply, PiLp.add_apply,
    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.sub_apply, hpt,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]; ring
/-- $\sqrt{n}$-scaled error decomposition of `dataFusedEfficientEstimator`
(Equation (5), `EFusion.tex:544–549`). -/
theorem sqrt_smul_dataFusedEfficientEstimator_sub_eq [Fintype J] [DecidableEq J] (n : ℕ) (τ_int τ
    : EuclideanSpace ℝ I) (β_int β_tilde β : EuclideanSpace ℝ J) (S_τβ_hat S_τβ : Matrix I J ℝ)
    (S_ββ_hat S₁_hat S_ββ S₁ : Matrix J J ℝ) (ρ : ℝ) : √(n : ℝ) • (dataFusedEfficientEstimator
    τ_int β_int β_tilde S_τβ_hat S_ββ_hat S₁_hat ρ - τ) = √(n : ℝ) • ((τ_int - τ) -
    (fusionGainMatrix S_τβ S_ββ S₁ ρ).toEuclideanLin (β_int - β)) + (fusionGainMatrix S_τβ S_ββ S₁
    ρ).toEuclideanLin (√(n : ℝ) • (β_tilde - β)) - (fusionGainMatrix S_τβ_hat S_ββ_hat S₁_hat ρ -
    fusionGainMatrix S_τβ S_ββ S₁ ρ).toEuclideanLin (√(n : ℝ) • (β_int - β) - √(n : ℝ) • (β_tilde
    - β)) := by
  rw [dataFusedEfficientEstimator_sub_eq _ _ _ _ β _ S_τβ _ _ S_ββ S₁]; nth_rw 1 [smul_sub]
  rw [smul_add, ← LinearMap.map_smul, ← LinearMap.map_smul, smul_sub (√(n : ℝ)) (β_int - β)
    (β_tilde - β)]
/-- Entrywise consistency in probability of the estimated fusion gain matrix $\hat{M}_n$. -/
theorem tendsto_measureReal_fusionGainMatrix_sub_ge [Fintype J] [DecidableEq J] (hPD : (ρ⁻¹ • S₁ +
    S_ββ).PosDef) (h_τβ : ∀ i j, ∀ ε > 0, Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤ |S_τβ_hat n ω i j
    - S_τβ i j|}) atTop (𝓝 0)) (h_ββ : ∀ j₁ j₂, ∀ ε > 0, Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤
    |S_ββ_hat n ω j₁ j₂ - S_ββ j₁ j₂|}) atTop (𝓝 0)) (h_S₁ : ∀ j₁ j₂, ∀ ε > 0, Tendsto (fun n ↦
    (ℙn n).real {ω | ε ≤ |S₁_hat n ω j₁ j₂ - S₁ j₁ j₂|}) atTop (𝓝 0)) (i : I) (j : J) {ε : ℝ} (hε
    : 0 < ε) : Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤ |fusionGainMatrix (S_τβ_hat n ω) (S_ββ_hat n
    ω) (S₁_hat n ω) ρ i j - fusionGainMatrix S_τβ S_ββ S₁ ρ i j|}) atTop (𝓝 0) := by
  let PType := (J → ℝ) × (J → J → ℝ) × (J → J → ℝ); let p₀ : PType := (S_τβ i, S_ββ, S₁)
  let F : PType → ℝ := fun p ↦ ∑ k : J, p.1 k * (ρ⁻¹ • Matrix.of p.2.2 + Matrix.of p.2.1)⁻¹ k j
  have hF_cont : ContinuousAt F p₀ := by
    have h_sum : Tendsto (fun p : PType ↦ ρ⁻¹ • Matrix.of p.2.2 + Matrix.of p.2.1) (𝓝 p₀)
        (𝓝 (ρ⁻¹ • S₁ + S_ββ)) := tendsto_pi_nhds.mpr fun j₁ ↦ tendsto_pi_nhds.mpr fun j₂ ↦
      Continuous.continuousAt
        (by change Continuous fun p : PType ↦ ρ⁻¹ * p.2.2 j₁ j₂ + p.2.1 j₁ j₂; fun_prop)
    exact tendsto_finsetSum Finset.univ fun k _ ↦ (((continuous_apply k).comp
      continuous_fst).continuousAt.mul (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp
      (hPD.tendsto_inv h_sum) k) j))
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hF_cont ε hε
  let p_seq : (n : ℕ) → Ω n → PType := fun n ω ↦ (S_τβ_hat n ω i, S_ββ_hat n ω, S₁_hat n ω)
  have hlim1 := tendsto_finsetSum (Finset.univ : Finset J) fun k _ ↦ h_τβ i k δ hδ_pos
  have hlim2 := tendsto_finsetSum (Finset.univ : Finset (J × J)) fun q _ ↦ h_ββ q.1 q.2 δ hδ_pos
  have hlim3 := tendsto_finsetSum (Finset.univ : Finset (J × J)) fun q _ ↦ h_S₁ q.1 q.2 δ hδ_pos
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
    (by simpa only [Finset.sum_const_zero, add_zero] using (hlim1.add hlim2).add hlim3)
  refine (measureReal_mono fun ω hω ↦ ?_).trans ((measureReal_union_le _ _).trans (add_le_add
    ((measureReal_union_le _ _).trans (add_le_add (measureReal_iUnion_fintype_le _)
    (measureReal_iUnion_fintype_le _))) (measureReal_iUnion_fintype_le _)))
  simp only [mem_ofPred_eq, mem_union, mem_iUnion] at hω ⊢; by_contra! hlt
  have hdist : dist (p_seq n ω) p₀ < δ := max_lt ((dist_pi_lt_iff hδ_pos).mpr fun k ↦
    by simpa only [Real.dist_eq] using hlt.1.1 k) (max_lt ((dist_pi_lt_iff hδ_pos).mpr fun j₁ ↦
      (dist_pi_lt_iff hδ_pos).mpr fun j₂ ↦ by simpa only [Real.dist_eq] using hlt.1.2 (j₁, j₂))
    ((dist_pi_lt_iff hδ_pos).mpr fun j₁ ↦ (dist_pi_lt_iff hδ_pos).mpr fun j₂ ↦
      by simpa only [Real.dist_eq] using hlt.2 (j₁, j₂)))
  have hF_lt := hδ hdist; simp only [F, p_seq, p₀, Real.dist_eq, ← fusionGainMatrix_apply] at hF_lt
  exact not_le_of_gt hF_lt hω
private lemma fusionGainMatrix_mul_right [Fintype J] [DecidableEq J] (S_τβ : Matrix I J ℝ) (hPD :
    (ρ⁻¹ • Ω_work + S_ββ).PosDef) : fusionGainMatrix S_τβ S_ββ Ω_work ρ * (ρ⁻¹ • Ω_work + S_ββ) =
    S_τβ ∧ (ρ⁻¹ • Ω_work + S_ββ) * (fusionGainMatrix S_τβ S_ββ Ω_work ρ)ᵀ = S_τβᵀ := by
  have hsymm := Matrix.isHermitian_iff_isSymm.mp hPD.posSemidef.inv.isHermitian
  have hdet := isUnit_iff_ne_zero.mpr hPD.det_pos.ne'
  refine ⟨by rw [fusionGainMatrix_def, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet,
    Matrix.mul_one], ?_⟩
  rw [fusionGainMatrix_def, Matrix.transpose_mul, hsymm, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]
/-- Completing-the-square covariance identity for `dataFusedRALCov` over $B$. -/
theorem dataFusedRALCov_sub_dataFusedEfficiencyBound_eq [Fintype J] [DecidableEq J] (P₀ : Measure
    𝒵) (φ_eff : I → Lp ℝ 2 P₀) (η_eff : J → Lp ℝ 2 P₀) (ξ : Matrix I J ℝ) (hPD : (ρ⁻¹ • S₁ +
    l2CovMatrix P₀ η_eff).PosDef) : dataFusedRALCov P₀ φ_eff η_eff S₁ ρ ξ -
    dataFusedEfficiencyBound (l2CovMatrix P₀ φ_eff) (l2InnerMatrix P₀ φ_eff η_eff) (l2CovMatrix P₀
    η_eff) S₁ ρ = (ξ - fusionGainMatrix (l2InnerMatrix P₀ φ_eff η_eff) (l2CovMatrix P₀ η_eff) S₁
    ρ) * (ρ⁻¹ • S₁ + l2CovMatrix P₀ η_eff) * (ξ - fusionGainMatrix (l2InnerMatrix P₀ φ_eff η_eff)
    (l2CovMatrix P₀ η_eff) S₁ ρ)ᵀ := by
  set S_ττ := l2CovMatrix P₀ φ_eff; set S_τβ := l2InnerMatrix P₀ φ_eff η_eff
  set S_ββ := l2CovMatrix P₀ η_eff; set D := ρ⁻¹ • S₁ + S_ββ
  set M := fusionGainMatrix S_τβ S_ββ S₁ ρ
  obtain ⟨hMD, hDMt⟩ := fusionGainMatrix_mul_right S_τβ hPD
  have hD_symm : (D⁻¹)ᵀ = D⁻¹ := Matrix.isHermitian_iff_isSymm.mp hPD.posSemidef.inv.isHermitian
  have hMDMt : M * D * Mᵀ = S_τβ * D⁻¹ * S_τβᵀ := by
    rw [hMD]; dsimp only [M, D]
    rw [fusionGainMatrix_def, Matrix.transpose_mul, hD_symm, ← Matrix.mul_assoc]
  have hξDξt : ξ * D * ξᵀ = ξ * S_ββ * ξᵀ + ρ⁻¹ • (ξ * S₁ * ξᵀ) := by
    dsimp only [D]; rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, add_comm]
  trans ξ * D * ξᵀ - ξ * S_τβᵀ - S_τβ * ξᵀ + S_τβ * D⁻¹ * S_τβᵀ
  · rw [dataFusedRALCov_def, dataFusedEfficiencyBound_def,
      (l2InnerMatrix_transpose P₀ φ_eff η_eff).symm, hξDξt]; abel
  · symm; rw [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul,
      Matrix.mul_assoc ξ D Mᵀ, hDMt, hMD, ← hMDMt, hMD]; abel
/-- At the optimal fusion gain matrix $M$, `dataFusedRALCov` equals `dataFusedEfficiencyBound`. -/
theorem dataFusedRALCov_fusionGainMatrix_eq_dataFusedEfficiencyBound [Fintype J] [DecidableEq J]
    (P₀ : Measure 𝒵) (φ_eff : I → Lp ℝ 2 P₀) (η_eff : J → Lp ℝ 2 P₀) (hPD : (ρ⁻¹ • S₁ +
    l2CovMatrix P₀ η_eff).PosDef) : dataFusedRALCov P₀ φ_eff η_eff S₁ ρ (fusionGainMatrix
    (l2InnerMatrix P₀ φ_eff η_eff) (l2CovMatrix P₀ η_eff) S₁ ρ) = dataFusedEfficiencyBound
    (l2CovMatrix P₀ φ_eff) (l2InnerMatrix P₀ φ_eff η_eff) (l2CovMatrix P₀ η_eff) S₁ ρ := by
  rw [← sub_eq_zero, dataFusedRALCov_sub_dataFusedEfficiencyBound_eq P₀ φ_eff η_eff _ hPD,
    sub_self, Matrix.zero_mul, Matrix.zero_mul]
private lemma tendsto_measureReal_norm_ge_zero_of_tendstoInDistribution_zero {E : Type*}
    [NormedAddCommGroup E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {Y : (n : ℕ) → Ω n → E}
    (hY0 : TendstoInDistribution Y atTop (id : E → E) ℙn (Measure.dirac (0 : E)))
    {ε : ℝ} (hε : 0 < ε) : Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤ ‖Y n ω‖}) atTop (𝓝 0) := by
  let c : ℝ≥0 := ⟨ε⁻¹, inv_nonneg.mpr hε.le⟩; let F : E → ℝ := fun x ↦ min 1 (ε⁻¹ * ‖x‖)
  have hF_lip : LipschitzWith (max 0 c) F := (LipschitzWith.const 1).min <|
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hε), dist_eq_norm]
      exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le x y) (inv_nonneg.mpr hε.le)
  have hF01 (z : E) : 0 ≤ F z ∧ F z ≤ 1 := ⟨le_min zero_le_one (by positivity), min_le_left _ _⟩
  have hF_bdd : ∀ x y : E, dist (F x) (F y) ≤ 1 := fun x y ↦ by
    rw [Real.dist_eq, abs_le]; exact ⟨by linarith [(hF01 x).1, (hF01 y).2],
      by linarith [(hF01 x).2, (hF01 y).1]⟩
  have h_int_lim : Tendsto (fun n ↦ ∫ x, F x ∂((ℙn n).map (Y n))) atTop (𝓝 0) := by
    have hdir : ∫ x, F x ∂((Measure.dirac (0 : E)).map id) = 0 := by
      rw [Measure.map_id, integral_dirac]; simp [F]
    simpa only [ProbabilityMeasure.coe_mk, hdir] using
      (tendsto_iff_forall_lipschitz_integral_tendsto.mp hY0.tendsto) F ⟨1, hF_bdd⟩ ⟨max 0 c, hF_lip⟩
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) h_int_lim
  have hY_meas := hY0.forall_aemeasurable n
  rw [integral_map hY_meas hF_lip.continuous.aestronglyMeasurable]
  have hF_int : Integrable (fun ω ↦ F (Y n ω)) (ℙn n) := Integrable.of_bound
    (hF_lip.continuous.measurable.comp_aemeasurable hY_meas).aestronglyMeasurable 1
    (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hF01 _).1]; exact (hF01 _).2)
  have hS_meas : NullMeasurableSet {ω : Ω n | ε ≤ ‖Y n ω‖} (ℙn n) := nullMeasurableSet_le
    aemeasurable_const (continuous_norm.measurable.comp_aemeasurable hY_meas)
  rw [← mul_one ((ℙn n).real _), ← smul_eq_mul, ← setIntegral_const, ← integral_indicator₀ hS_meas]
  refine integral_mono ((integrable_const (1 : ℝ)).indicator₀ hS_meas) hF_int fun ω ↦ ?_
  by_cases hω : ω ∈ {ω' : Ω n | ε ≤ ‖Y n ω'‖}
  · rw [Set.indicator_of_mem hω]
    exact le_min le_rfl (by rw [← div_eq_inv_mul, one_le_div hε]; exact hω)
  · rw [Set.indicator_of_notMem hω]; exact (hF01 _).1
/-- Matrix Slutsky multiplication to zero: if `W n →_d μ_lim` and `A n →_P A₀` entrywise,
then `(A n - A₀) W n →_P 0`. -/
theorem tendsto_measureReal_sub_toEuclideanLin_of_tendsto_entrywise [Fintype I] [Fintype J]
    [DecidableEq J] {W : (n : ℕ) → Ω n → EuclideanSpace ℝ J}
    {μ_lim : Measure (EuclideanSpace ℝ J)} [IsProbabilityMeasure μ_lim]
    {A : (n : ℕ) → Ω n → Matrix I J ℝ} {A₀ : Matrix I J ℝ}
    (hW : TendstoInDistribution W atTop (id : EuclideanSpace ℝ J → EuclideanSpace ℝ J) ℙn μ_lim)
    (hA : ∀ n, AEMeasurable (A n) (ℙn n))
    (hA_prob : ∀ i j, ∀ ε > 0, Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤ |A n ω i j - A₀ i j|})
      atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤ ‖(A n ω - A₀).toEuclideanLin (W n ω)‖})
      atTop (𝓝 0) := by
  have h_dist := hW.matrix_toEuclideanLin_of_tendsto_measure_entrywise (A := fun n ω ↦ A n ω - A₀)
    (A₀ := 0) (fun n ↦ (hA n).sub_const A₀) fun i j δ hδ ↦
      by simpa only [Matrix.sub_apply, Matrix.zero_apply, sub_zero] using hA_prob i j δ hδ
  have h_zero : (fun x : EuclideanSpace ℝ J ↦ (0 : Matrix I J ℝ).toEuclideanLin x) =
      fun _ : EuclideanSpace ℝ J ↦ (0 : EuclideanSpace ℝ I) := by ext x i; simp
  have hmap : μ_lim.map (fun x : EuclideanSpace ℝ J ↦ (0 : Matrix I J ℝ).toEuclideanLin x) =
      (Measure.dirac (0 : EuclideanSpace ℝ I)).map id := by
    rw [h_zero, Measure.map_const, measure_univ, one_smul, Measure.map_id]
  have hpm : (⟨μ_lim.map (fun x : EuclideanSpace ℝ J ↦ (0 : Matrix I J ℝ).toEuclideanLin x),
      inferInstance⟩ : ProbabilityMeasure (EuclideanSpace ℝ I)) =
      ⟨(Measure.dirac (0 : EuclideanSpace ℝ I)).map id, inferInstance⟩ :=
    ProbabilityMeasure.toMeasure_injective hmap
  exact tendsto_measureReal_norm_ge_zero_of_tendstoInDistribution_zero
    ⟨h_dist.forall_aemeasurable, aemeasurable_id, hpm ▸ h_dist.tendsto⟩ hε

/-- Measurability of the empirical influence average `z ↦ dataFusedEmpiricalInfluence P₀ z ψ`. -/
theorem measurable_dataFusedEmpiricalInfluence_raw [Finite I] {P₀ : Measure 𝒵} (n : ℕ)
    (ψ : I → Lp ℝ 2 P₀) :
    Measurable (fun z : Fin n → 𝒵 ↦ dataFusedEmpiricalInfluence P₀ z ψ) := by
  have h_eq : (fun z : Fin n → 𝒵 ↦ dataFusedEmpiricalInfluence P₀ z ψ) =
      fun z ↦ toLp 2 (fun i : I ↦ (n : ℝ)⁻¹ * ∑ k : Fin n, ψ i (z k)) := by
    ext z i; simp [dataFusedEmpiricalInfluence_apply]
  rw [h_eq]
  refine (PiLp.continuous_toLp 2 (fun _ : I ↦ ℝ)).measurable.comp (measurable_pi_iff.mpr fun i ↦ ?_)
  refine (measurable_const_mul (n : ℝ)⁻¹).comp ?_
  exact Finset.measurable_sum Finset.univ fun k _ ↦
    (Lp.stronglyMeasurable (ψ i)).measurable.comp (measurable_pi_apply k)

/-- Measurability of the root-`n`-scaled empirical influence average. -/
theorem measurable_dataFusedEmpiricalInfluence [Finite I] {P₀ : Measure 𝒵} (n : ℕ)
    (ψ : I → Lp ℝ 2 P₀) :
    Measurable (fun z : Fin n → 𝒵 ↦ √(n : ℝ) • dataFusedEmpiricalInfluence P₀ z ψ) := by
  cases nonempty_fintype I
  exact (continuous_const_smul √(n : ℝ)).measurable.comp
    (measurable_dataFusedEmpiricalInfluence_raw n ψ)

private lemma dataFusedLinearInfluence_ae_eq [Fintype J] {P₀ : Measure 𝒵} (φ : I → Lp ℝ 2 P₀)
    (ξ : Matrix I J ℝ) (η_eff : J → Lp ℝ 2 P₀) (i : I) :
    ∀ᵐ z ∂P₀, dataFusedLinearInfluence P₀ φ ξ η_eff i z =
      φ i z - ∑ j : J, ξ i j * η_eff j z := by
  have h1 : ⇑(dataFusedLinearInfluence P₀ φ ξ η_eff i) =ᵐ[P₀]
      ⇑(φ i) - ⇑(∑ j : J, ξ i j • η_eff j) :=
    Lp.coeFn_sub (φ i) (∑ j : J, ξ i j • η_eff j)
  have h2 : ⇑(∑ j : J, ξ i j • η_eff j) =ᵐ[P₀] ∑ j : J, ξ i j • ⇑(η_eff j) :=
    (Lp.coeFn_finsetSum Finset.univ fun j ↦ ξ i j • η_eff j).trans
      (eventuallyEq_sum fun j _ ↦ Lp.coeFn_smul (ξ i j) (η_eff j))
  filter_upwards [h1, h2] with z hz1 hz2
  simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hz1 hz2
  rw [hz1, hz2]

omit [∀ n, IsProbabilityMeasure (ℙn n)] in
/-- Almost-everywhere linearity of `dataFusedEmpiricalInfluence` on `dataFusedLinearInfluence`. -/
theorem dataFusedEmpiricalInfluence_dataFusedLinearInfluence_ae [Finite I] [Fintype J]
    [DecidableEq J] {P₀ : Measure 𝒵} {Z : (n : ℕ) → Ω n → Fin n → 𝒵}
    (hZ_meas : ∀ n (k : Fin n), AEMeasurable (fun ω ↦ Z n ω k) (ℙn n))
    (hZ_ident : ∀ n (k : Fin n), (ℙn n).map (fun ω ↦ Z n ω k) = P₀)
    (φ : I → Lp ℝ 2 P₀) (ξ : Matrix I J ℝ) (η_eff : J → Lp ℝ 2 P₀) (n : ℕ) :
    ∀ᵐ ω ∂(ℙn n), dataFusedEmpiricalInfluence P₀ (Z n ω) (dataFusedLinearInfluence P₀ φ ξ η_eff) =
      dataFusedEmpiricalInfluence P₀ (Z n ω) φ -
        ξ.toEuclideanLin (dataFusedEmpiricalInfluence P₀ (Z n ω) η_eff) := by
  have hpt (i : I) (k : Fin n) : ∀ᵐ ω ∂(ℙn n),
      dataFusedLinearInfluence P₀ φ ξ η_eff i (Z n ω k) =
        φ i (Z n ω k) - ∑ j : J, ξ i j * η_eff j (Z n ω k) := by
    have hae : ∀ᵐ z ∂((ℙn n).map (fun ω ↦ Z n ω k)),
        dataFusedLinearInfluence P₀ φ ξ η_eff i z =
          φ i z - ∑ j : J, ξ i j * η_eff j z := by
      rw [hZ_ident n k]
      exact dataFusedLinearInfluence_ae_eq φ ξ η_eff i
    exact ae_of_ae_map (hZ_meas n k) hae
  have hall : ∀ᵐ ω ∂(ℙn n), ∀ i : I, ∀ k : Fin n,
      dataFusedLinearInfluence P₀ φ ξ η_eff i (Z n ω k) =
        φ i (Z n ω k) - ∑ j : J, ξ i j * η_eff j (Z n ω k) :=
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun k ↦ hpt i k
  filter_upwards [hall] with ω hω
  ext i
  simp only [dataFusedEmpiricalInfluence_apply, PiLp.sub_apply, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, hω i, Finset.sum_sub_distrib, mul_sub]
  congr 1
  calc
    (n : ℝ)⁻¹ * ∑ k : Fin n, ∑ j : J, ξ i j * η_eff j (Z n ω k)
      = ∑ k : Fin n, ∑ j : J, (n : ℝ)⁻¹ * (ξ i j * η_eff j (Z n ω k)) := by
          rw [Finset.mul_sum]
          simp_rw [Finset.mul_sum]
    _ = ∑ j : J, ∑ k : Fin n, (n : ℝ)⁻¹ * (ξ i j * η_eff j (Z n ω k)) := Finset.sum_comm
    _ = ∑ j : J, ξ i j * ((n : ℝ)⁻¹ * ∑ k : Fin n, η_eff j (Z n ω k)) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp_rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by ring

end Theorem3EfficientEstimator
end Papers.arxiv_2210_00200

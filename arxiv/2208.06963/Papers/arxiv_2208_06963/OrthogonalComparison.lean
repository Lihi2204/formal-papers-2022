module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengyuan Lee, Guanding Yu, Huaiyu Dai,
   "Privacy-Preserving Decentralized Inference with Graph Neural Networks in Wireless Networks",
   arXiv:2208.06963 (v1), https://arxiv.org/abs/2208.06963. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_06963.OptimalSignaling
public import Papers.arxiv_2208_06963.SignalingLDP

import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Orthogonal (Non-AirComp) Signaling, Theorem 2, and AirComp Advantage

This module formalizes Section 6 and Appendix C of Lee, Yu, and Dai, *Privacy-Preserving
Decentralized Inference with Graph Neural Networks in Wireless Networks* (`arXiv:2208.06963v1`),
proved entirely under standard Lean axioms:

1. **Orthogonal Communication Model (`Section 6.1–6.2`, `(23)-(26)`)**: link received first-layer
   mean `orthoReceivedFirstMean`, per-link noise variance `orthoLinkNoiseVariance`, per-link SNR
   `orthoLinkSNR`, aggregate post-processed SNR `orthoAggSNR`, link privacy budget
   `orthoPrivacyBudget`, and feasibility predicate `OrthoFeasible`.
2. **Theorem 2 & Post-Processing (`Section 6.2`, `Appendix C`, `(24)`, `(32)`)**: Gaussian law of
   each received neighbor vector, sharp $\ell_2$-sensitivity bound (`orthoFirstSensitivity_le`),
   client-level $(\epsilon_{uv}, \delta)$-LDP (`theorem2_ortho_clientLDP`), and unbiased
   post-processing sum mean and covariance `(orthoAggSNR net α β v)⁻¹ • 1`
   (`orthoPostProcessSum_noise`).
3. **Optimal Orthogonal Power Allocation & Trade-off (`(27)-(29)`)**: closed-form optimal
   allocations `orthoOptimalAlpha`, `orthoOptimalBeta`, maximum link and aggregate SNRs
   `orthoOptimalLinkSNR`, `orthoOptimalAggSNR`, trade-off function `orthoTradeoffFn`, continuity
   and monotonicity, and global optimality over `OrthoFeasible` (`orthoAggSNR_le_optimal`).
4. **AirComp Advantage Comparison (`Section 6.2`)**: exact characterization
   `optimalAircompSNR_eq_min`, non-strict inequality `orthoOptimalAggSNR_le_optimalAircompSNR` for
   all nonempty neighborhoods, strict AirComp advantage `orthoOptimalAggSNR_lt_optimalAircompSNR`
   whenever $|N(v)| \ge 2$, degree-1 equality
   `orthoOptimalAggSNR_eq_optimalAircompSNR_of_card_eq_one` with a concrete 2-node witness, and an
   intended-domain 3-node advantage witness.
5. **Non-AirComp Training Algorithm Forward Pass (`Section 6.3`, `(29)`)**: forward aggregation
   `orthoTrainingAgg` for first and subsequent layers, exact recovery from received signals
   (`orthoTrainingAgg_first_eq_receivedDiv`), and exact Gaussian laws.

## Main declarations

- `Papers.arxiv_2208_06963.orthoReceivedFirstMean`,
  `Papers.arxiv_2208_06963.orthoLinkNoiseVariance`,
  `Papers.arxiv_2208_06963.orthoLinkSNR`, `Papers.arxiv_2208_06963.orthoAggSNR`,
  `Papers.arxiv_2208_06963.orthoPrivacyBudget`, `Papers.arxiv_2208_06963.OrthoFeasible`:
  orthogonal non-AirComp wireless communication model and feasibility constraints.
- `Papers.arxiv_2208_06963.orthoFirstSensitivity_le`,
  `Papers.arxiv_2208_06963.theorem2_ortho_clientLDP`,
  `Papers.arxiv_2208_06963.orthoPostProcessSum_noise`: Theorem 2 client-level LDP and
  post-processed aggregate estimation noise covariance.
- `Papers.arxiv_2208_06963.orthoThresholdZero`,
  `Papers.arxiv_2208_06963.orthoOptimalAlpha`, `Papers.arxiv_2208_06963.orthoOptimalBeta`,
  `Papers.arxiv_2208_06963.orthoOptimalLinkSNR`,
  `Papers.arxiv_2208_06963.orthoOptimalAggSNR`, `Papers.arxiv_2208_06963.orthoTradeoffFn`,
  `Papers.arxiv_2208_06963.orthoFeasible_optimal`,
  `Papers.arxiv_2208_06963.orthoAggSNR_optimal_eq`,
  `Papers.arxiv_2208_06963.orthoAggSNR_le_optimal`: closed-form optimal orthogonal allocation
  and global optimality theorem.
- `Papers.arxiv_2208_06963.orthoOptimalAggSNR_le_optimalAircompSNR`,
  `Papers.arxiv_2208_06963.orthoOptimalAggSNR_lt_optimalAircompSNR`,
  `Papers.arxiv_2208_06963.orthoOptimalAggSNR_eq_optimalAircompSNR_of_card_eq_one`,
  `Papers.arxiv_2208_06963.exists_card_eq_one_orthoOptimalAggSNR_eq_optimalAircompSNR`:
  comparison of optimal orthogonal and AirComp SNRs across neighborhood sizes.
- `Papers.arxiv_2208_06963.orthoTrainingAgg`,
  `Papers.arxiv_2208_06963.orthoTrainingAgg_first_eq_receivedDiv`: modified forward pass `(29)`
  for non-AirComp privacy-guaranteed GNN training.

## Source correspondence

From `main.tex` (`arXiv:2208.06963v1`):

-  (`(23)`), `Theorem 2`,  (`Appendix C`, `(32)`):
  `orthoReceivedFirstMean`, `orthoLinkNoiseVariance`, `orthoPrivacyBudget`,
  `orthoFirstSensitivity_le`, `theorem2_ortho_clientLDP`.
-  (`(24)`),  (`(25)`),  (`(26)`):
  `orthoLinkSNR`, `orthoAggSNR`, `OrthoFeasible`, `orthoPostProcessSum_noise`.
- , , ,
   (`(27)-(29)`):
  `orthoThresholdZero`, `orthoOptimalAlpha`, `orthoOptimalBeta`, `orthoOptimalLinkSNR`,
  `orthoOptimalAggSNR`, `orthoTradeoffFn`, `orthoFeasible_optimal`, `orthoAggSNR_optimal_eq`,
  `orthoAggSNR_le_optimal`.
- `Section 6.2` (`main.tex:648-656`): `orthoOptimalAggSNR_le_optimalAircompSNR`,
  `orthoOptimalAggSNR_lt_optimalAircompSNR`,
  `orthoOptimalAggSNR_eq_optimalAircompSNR_of_card_eq_one`.
-  (`(29)`, `Section 6.3`): `orthoTrainingAgg`,
  `orthoTrainingAgg_first_eq_receivedDiv`.

## Source notes

At `main.tex:648`, the text states that $\rho_v^{\max} > \hat{\rho}_v^{\max}$ always holds; when
$|N(v)| = 1$ (e.g., in a 2-node connected graph $K_2$), exact equality $\rho_v^{\max} =
\hat{\rho}_v^{\max}$ holds instead (`orthoOptimalAggSNR_eq_optimalAircompSNR_of_card_eq_one`,
`exists_card_eq_one_orthoOptimalAggSNR_eq_optimalAircompSNR`), whereas strict inequality
$\rho_v^{\max} > \hat{\rho}_v^{\max}$ holds whenever $|N(v)| \ge 2$
(`orthoOptimalAggSNR_lt_optimalAircompSNR`). See `Papers/arxiv_2208_06963/README.md`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2208_06963

/-! ### Private Algebraic Helpers -/

private lemma eight_log_pos_ortho {V : Type*} {G : SimpleGraph V} (net : WirelessNetwork G) :
    0 < 8 * Real.log (1.25 / net.δ) := by
  have h1 : 1 < 1.25 / net.δ := (one_lt_div net.hδ_pos).mpr (by linarith [net.hδ_lt])
  exact mul_pos (by norm_num) (Real.log_pos h1)

private lemma four_privacyLogFactor_sq_ortho {V : Type*} {G : SimpleGraph V}
    (net : WirelessNetwork G) :
    4 * privacyLogFactor net.δ ^ 2 = 8 * Real.log (1.25 / net.δ) := by
  rw [privacyLogFactor_sq net.hδ_pos net.hδ_lt]
  ring

private lemma hasLaw_smul_multivariateGaussian_ortho {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)}
    {m : EuclideanSpace ℝ (Fin d)} {S : Matrix (Fin d) (Fin d) ℝ}
    (hX : HasLaw X (multivariateGaussian m S) P) (hS : S.PosSemidef) (c : ℝ) :
    HasLaw (fun ω ↦ c • X ω) (multivariateGaussian (c • m) (c ^ 2 • S)) P := by
  have hmap := TauCeti.Probability.map_add_smul_multivariateGaussian m hS 0 c
  simp only [zero_add] at hmap
  have hf : HasLaw (fun z : EuclideanSpace ℝ (Fin d) ↦ c • z)
      (multivariateGaussian (c • m) (c ^ 2 • S)) (multivariateGaussian m S) :=
    ⟨(by fun_prop : Measurable _).aemeasurable, by simpa only [zero_add] using hmap⟩
  exact hf.fun_comp hX

/-! ### 1. Orthogonal (Non-AirComp) Communication Model (`Section 6.1–6.2`) -/

section OrthoLinkModel

variable {V : Type*} {G : SimpleGraph V} {K dNode dEdge dHidden : ℕ}

/-- Deterministic signal component of the first-iteration orthogonal received vector
$\tilde{\bm{R}}_{uv}^{(1)}$ in `(23)`:
$|g_{uv}|\sqrt{\alpha_{uv} P_u}\,\check{f}_M^{(1)}(x_u, e_{vu})$. -/
def orthoReceivedFirstMean (gnn : WirelessGNN G K dNode dEdge dHidden)
    (net : WirelessNetwork G) (α : V → ℝ) (u v : V)
    (x : V → EuclideanSpace ℝ (Fin dNode)) : EuclideanSpace ℝ (Fin dHidden) :=
  (‖net.g u v‖ * Real.sqrt (α u * net.P u)) • gnn.fM1Norm (x u) (gnn.edgeFeat v u)

lemma orthoReceivedFirstMean_def (gnn : WirelessGNN G K dNode dEdge dHidden)
    (net : WirelessNetwork G) (α : V → ℝ) (u v : V)
    (x : V → EuclideanSpace ℝ (Fin dNode)) :
    orthoReceivedFirstMean gnn net α u v x =
      (‖net.g u v‖ * Real.sqrt (α u * net.P u)) • gnn.fM1Norm (x u) (gnn.edgeFeat v u) := by
  rfl

/-- Total noise variance $\sigma_{vum}^2 = |g_{uv}|^2 \beta_{uv} P_u + \sigma_v^2$ of the
first-iteration orthogonal link signal $\tilde{\bm{R}}_{uv}^{(1)}$ (`Appendix C`). -/
def orthoLinkNoiseVariance (net : WirelessNetwork G) (β : V → ℝ) (u v : V) : ℝ :=
  receivedPower net u v * β u + net.σSq v

lemma orthoLinkNoiseVariance_def (net : WirelessNetwork G) (β : V → ℝ) (u v : V) :
    orthoLinkNoiseVariance net β u v = receivedPower net u v * β u + net.σSq v := by rfl

lemma orthoLinkNoiseVariance_pos (net : WirelessNetwork G) {β : V → ℝ} {u v : V}
    (hβ : 0 ≤ β u) : 0 < orthoLinkNoiseVariance net β u v := by
  rw [orthoLinkNoiseVariance_def]
  linarith [mul_nonneg (receivedPower_nonneg net u v) hβ, net.hσ v]

/-- Per-link signal-to-noise ratio
$\hat{\rho}_{uv} = \frac{|g_{uv}|^2 \alpha_{uv} P_u}{|g_{uv}|^2 \beta_{uv} P_u + \sigma_v^2}$
of $\tilde{\bm{R}}_{uv}^{(1)}$ (`(25)`). -/
def orthoLinkSNR (net : WirelessNetwork G) (α β : V → ℝ) (u v : V) : ℝ :=
  receivedPower net u v * α u / orthoLinkNoiseVariance net β u v

lemma orthoLinkSNR_def (net : WirelessNetwork G) (α β : V → ℝ) (u v : V) :
    orthoLinkSNR net α β u v =
      receivedPower net u v * α u / orthoLinkNoiseVariance net β u v := by rfl

lemma orthoLinkSNR_pos (net : WirelessNetwork G) {α β : V → ℝ} {u v : V}
    (huv : G.Adj u v) (hα : 0 < α u) (hβ : 0 ≤ β u) :
    0 < orthoLinkSNR net α β u v :=
  div_pos (mul_pos (receivedPower_pos net huv) hα) (orthoLinkNoiseVariance_pos net hβ)

/-- Achieved link privacy parameter
$\epsilon_{uv} = \frac{2 |g_{uv}| \sqrt{\alpha_{uv} P_u}}{\sqrt{|g_{uv}|^2 \beta_{uv} P_u +
\sigma_v^2}} \sqrt{2 \ln(1.25 / \delta)}$ for neighbor $u \in N(v)$ (`Theorem 2`). -/
def orthoPrivacyBudget (net : WirelessNetwork G) (α β : V → ℝ) (u v : V) : ℝ :=
  2 * ‖net.g u v‖ * Real.sqrt (α u * net.P u) /
    Real.sqrt (orthoLinkNoiseVariance net β u v) * privacyLogFactor net.δ

lemma orthoPrivacyBudget_def (net : WirelessNetwork G) (α β : V → ℝ) (u v : V) :
    orthoPrivacyBudget net α β u v =
      2 * ‖net.g u v‖ * Real.sqrt (α u * net.P u) /
        Real.sqrt (orthoLinkNoiseVariance net β u v) * privacyLogFactor net.δ := by rfl

lemma orthoPrivacyBudget_nonneg (net : WirelessNetwork G) {α : V → ℝ} (β : V → ℝ)
    {u : V} (v : V) (_hα : 0 ≤ α u) :
    0 ≤ orthoPrivacyBudget net α β u v :=
  mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg zero_le_two (norm_nonneg _))
    (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
    (privacyLogFactor_pos net.hδ_pos net.hδ_lt).le

lemma orthoPrivacyBudget_pos (net : WirelessNetwork G) {α β : V → ℝ} {u v : V}
    (huv : G.Adj u v) (hα : 0 < α u) (hβ : 0 ≤ β u) :
    0 < orthoPrivacyBudget net α β u v :=
  mul_pos (div_pos (mul_pos (mul_pos zero_lt_two (norm_pos_iff.mpr (net.hg u v huv)))
    (Real.sqrt_pos.mpr (mul_pos hα (net.hP u))))
    (Real.sqrt_pos.mpr (orthoLinkNoiseVariance_pos net hβ)))
    (privacyLogFactor_pos net.hδ_pos net.hδ_lt)

lemma orthoPrivacyBudget_sq (net : WirelessNetwork G) {α β : V → ℝ} {u v : V}
    (hα : 0 ≤ α u) (hβ : 0 ≤ β u) :
    orthoPrivacyBudget net α β u v ^ 2 =
      8 * Real.log (1.25 / net.δ) * orthoLinkSNR net α β u v := by
  have hvar : 0 ≤ orthoLinkNoiseVariance net β u v := (orthoLinkNoiseVariance_pos net hβ).le
  have hαP : 0 ≤ α u * net.P u := mul_nonneg hα (net.hP u).le
  rw [orthoPrivacyBudget_def, orthoLinkSNR_def, mul_pow, div_pow, mul_pow, mul_pow,
    Real.sq_sqrt hαP, Real.sq_sqrt hvar, receivedPower_def]
  calc
    2 ^ 2 * ‖net.g u v‖ ^ 2 * (α u * net.P u) / (‖net.g u v‖ ^ 2 * net.P u * β u + net.σSq v) *
        privacyLogFactor net.δ ^ 2
      = (4 * privacyLogFactor net.δ ^ 2) *
          (‖net.g u v‖ ^ 2 * net.P u * α u /
            (‖net.g u v‖ ^ 2 * net.P u * β u + net.σSq v)) := by ring
    _ = 8 * Real.log (1.25 / net.δ) *
          (‖net.g u v‖ ^ 2 * net.P u * α u / orthoLinkNoiseVariance net β u v) := by
        rw [four_privacyLogFactor_sq_ortho, orthoLinkNoiseVariance_def, receivedPower_def]

end OrthoLinkModel

section OrthoAggModel

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Aggregate SNR $\hat{\rho}_v = \bigl(\sum_{u \in N(v)} \hat{\rho}_{uv}^{-1}\bigr)^{-1}$ of
the post-processed orthogonal first-iteration sum estimate `(24)` (`(25)`). -/
def orthoAggSNR (net : WirelessNetwork G) (α β : V → ℝ) (v : V) : ℝ :=
  (∑ u ∈ G.neighborFinset v, (orthoLinkSNR net α β u v)⁻¹)⁻¹

lemma orthoAggSNR_def (net : WirelessNetwork G) (α β : V → ℝ) (v : V) :
    orthoAggSNR net α β v =
      (∑ u ∈ G.neighborFinset v, (orthoLinkSNR net α β u v)⁻¹)⁻¹ := by rfl

lemma orthoAggSNR_pos (net : WirelessNetwork G) {α β : V → ℝ} {v : V}
    (hv : (G.neighborFinset v).Nonempty)
    (hpos : ∀ u ∈ G.neighborFinset v, 0 < α u ∧ 0 ≤ β u) :
    0 < orthoAggSNR net α β v := by
  rw [orthoAggSNR_def, inv_pos]
  refine Finset.sum_pos (fun u hu ↦ ?_) hv
  exact inv_pos.mpr (orthoLinkSNR_pos net ((SimpleGraph.mem_neighborFinset G v u).mp hu).symm
    (hpos u hu).1 (hpos u hu).2)

/-- Feasibility predicate for the orthogonal (non-AirComp) signal-design problem `(26)`:
power bounds $0 < \alpha_{uv} \le 1$, $0 \le \beta_{uv} \le 1 - \alpha_{uv}$, and per-link
privacy constraints $\epsilon_{uv} \le \varepsilon_v^*$ for all $u \in N(v)$. -/
def OrthoFeasible (net : WirelessNetwork G) (v : V) (α β : V → ℝ) : Prop :=
  ∀ u ∈ G.neighborFinset v,
    0 < α u ∧ α u ≤ 1 ∧ 0 ≤ β u ∧ β u ≤ 1 - α u ∧
      orthoPrivacyBudget net α β u v ≤ net.εStar v

lemma orthoFeasible_iff (net : WirelessNetwork G) (v : V) (α β : V → ℝ) :
    OrthoFeasible net v α β ↔
      ∀ u ∈ G.neighborFinset v,
        0 < α u ∧ α u ≤ 1 ∧ 0 ≤ β u ∧ β u ≤ 1 - α u ∧
          orthoPrivacyBudget net α β u v ≤ net.εStar v := by rfl

end OrthoAggModel

/-! ### 2. Gaussian Law, Sensitivity, Theorem 2, and Post-Processing Sum (`Section 6.2`) -/

section TheoremTwoLink

variable {V : Type*} {G : SimpleGraph V} {K dNode dEdge dHidden : ℕ}

/-- Exact multivariate Gaussian law of the first-iteration orthogonal received vector
$\tilde{\bm{R}}_{uv}^{(1)}$ in `(23)`:
$\mathcal{N}(\mu_{uv}(x), \sigma_{vum}^2 I_d)$. -/
theorem hasLaw_orthoReceivedFirst {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (gnn : WirelessGNN G K dNode dEdge dHidden) (net : WirelessNetwork G)
    (α β : V → ℝ) (u v : V) (x : V → EuclideanSpace ℝ (Fin dNode))
    {m n : Ω → EuclideanSpace ℝ (Fin dHidden)}
    (hm_law : HasLaw m (multivariateGaussian 0 1) P)
    (hn_law : HasLaw n
      (multivariateGaussian 0 (net.σSq v • (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ))) P)
    (hmn_indep : IndepFun m n P) (hβ : 0 ≤ β u) :
    HasLaw
      (fun ω ↦ orthoReceivedFirstMean gnn net α u v x +
        (‖net.g u v‖ * Real.sqrt (β u * net.P u)) • m ω + n ω)
      (multivariateGaussian (orthoReceivedFirstMean gnn net α u v x)
        (orthoLinkNoiseVariance net β u v •
          (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ))) P := by
  let c : ℝ := ‖net.g u v‖ * Real.sqrt (β u * net.P u)
  have hm_scaled : HasLaw (fun ω ↦ c • m ω)
      (multivariateGaussian 0 (c ^ 2 • (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ))) P := by
    simpa only [smul_zero] using
      hasLaw_smul_multivariateGaussian_ortho hm_law Matrix.PosSemidef.one c
  have hc_sq : c ^ 2 = receivedPower net u v * β u := by
    dsimp [c]
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hβ (net.hP u).le), receivedPower_def]
    ring
  rw [hc_sq] at hm_scaled
  have hpsd_art :
      ((receivedPower net u v * β u) • (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (mul_nonneg (receivedPower_nonneg net u v) hβ)
  have hpsd_ch : (net.σSq v • (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (net.hσ v).le
  have hind : IndepFun (fun ω ↦ c • m ω) n P := hmn_indep.comp (by fun_prop) measurable_id
  have hnoise_law := hind.hasLaw_add_multivariateGaussian_zero hm_scaled hn_law hpsd_art hpsd_ch
  have hcov_tot :
      (receivedPower net u v * β u) • (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ) +
        net.σSq v • (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ) =
      orthoLinkNoiseVariance net β u v • (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ) := by
    rw [← add_smul, orthoLinkNoiseVariance_def]
  rw [hcov_tot] at hnoise_law
  let μ := orthoReceivedFirstMean gnn net α u v x
  have hpsd_tot :
      (orthoLinkNoiseVariance net β u v •
        (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (orthoLinkNoiseVariance_pos net hβ).le
  have hmap := TauCeti.Probability.map_add_smul_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin dHidden)) hpsd_tot μ 1
  simp only [one_smul, add_zero, one_pow] at hmap
  have hf_shift : HasLaw (fun z : EuclideanSpace ℝ (Fin dHidden) ↦ μ + z)
      (multivariateGaussian μ
        (orthoLinkNoiseVariance net β u v • (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ)))
      (multivariateGaussian 0
        (orthoLinkNoiseVariance net β u v • (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ))) :=
    ⟨(by fun_prop : Measurable _).aemeasurable, hmap⟩
  have hshift := hf_shift.fun_comp hnoise_law
  have hfn : (fun ω ↦ μ + (((fun ω ↦ c • m ω) + n) ω)) = fun ω ↦ μ + c • m ω + n ω := by
    funext ω; simp [add_assoc]
  rwa [hfn] at hshift

/-- Client-level $\ell_2$-sensitivity bound (`(32)`) for the orthogonal first-iteration link
mean: for `0 ≤ α u` and `ClientAdjacent x x'`,
$\|\mu_{uv}(x) - \mu_{uv}(x')\|_2 \le 2 |g_{uv}| \sqrt{\alpha_{uv} P_u}$. -/
theorem orthoFirstSensitivity_le (gnn : WirelessGNN G K dNode dEdge dHidden)
    (net : WirelessNetwork G) {α : V → ℝ} {u v : V} (_hα : 0 ≤ α u)
    {x x' : V → EuclideanSpace ℝ (Fin dNode)} (hadj : ClientAdjacent x x') :
    ‖orthoReceivedFirstMean gnn net α u v x - orthoReceivedFirstMean gnn net α u v x'‖ ≤
      2 * ‖net.g u v‖ * Real.sqrt (α u * net.P u) := by
  rcases hadj with ⟨u₀, hu₀⟩
  have hcoeff : 0 ≤ ‖net.g u v‖ * Real.sqrt (α u * net.P u) :=
    mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
  by_cases heq : u = u₀
  · rw [orthoReceivedFirstMean_def, orthoReceivedFirstMean_def, ← smul_sub, norm_smul,
      Real.norm_of_nonneg hcoeff]
    have htri :
        ‖gnn.fM1Norm (x u) (gnn.edgeFeat v u) - gnn.fM1Norm (x' u) (gnn.edgeFeat v u)‖ ≤ 2 := by
      calc
        ‖gnn.fM1Norm (x u) (gnn.edgeFeat v u) - gnn.fM1Norm (x' u) (gnn.edgeFeat v u)‖
            ≤ ‖gnn.fM1Norm (x u) (gnn.edgeFeat v u)‖ +
                ‖gnn.fM1Norm (x' u) (gnn.edgeFeat v u)‖ := norm_sub_le _ _
        _ = 1 + 1 := by rw [gnn.hNorm, gnn.hNorm]
        _ = 2 := by norm_num
    nlinarith
  · rw [orthoReceivedFirstMean_def, orthoReceivedFirstMean_def, hu₀ u heq, sub_self, norm_zero]
    linarith

/-- Sharpness of the per-link $\ell_2$-sensitivity bound when $x$ and $x'$ produce antipodal
normalized first-layer messages at neighbor $u$. -/
theorem orthoFirstSensitivity_sharp (gnn : WirelessGNN G K dNode dEdge dHidden)
    (net : WirelessNetwork G) {α : V → ℝ} {u v : V} (_hα : 0 ≤ α u)
    {x x' : V → EuclideanSpace ℝ (Fin dNode)}
    (hantipodal : gnn.fM1Norm (x' u) (gnn.edgeFeat v u) =
      -gnn.fM1Norm (x u) (gnn.edgeFeat v u)) :
    ‖orthoReceivedFirstMean gnn net α u v x - orthoReceivedFirstMean gnn net α u v x'‖ =
      2 * ‖net.g u v‖ * Real.sqrt (α u * net.P u) := by
  have hcoeff : 0 ≤ ‖net.g u v‖ * Real.sqrt (α u * net.P u) :=
    mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
  rw [orthoReceivedFirstMean_def, orthoReceivedFirstMean_def, hantipodal, smul_neg,
    sub_neg_eq_add, ← two_smul ℝ, smul_smul, norm_smul,
    Real.norm_of_nonneg (mul_nonneg zero_le_two hcoeff), gnn.hNorm, mul_one, mul_assoc]

end TheoremTwoLink

section TheoremTwoAndPostProcess

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {K dNode dEdge dHidden : ℕ}

/-- **Theorem 2** (Client-level $(\epsilon_{uv}, \delta)$-LDP of orthogonal first-iteration
signaling): for each neighbor $u \in N(v)$ with $0 < \alpha_{uv}$, $0 \le \beta_{uv}$, and
$\epsilon_{uv} \le 1$, the multivariate Gaussian law $\mathcal{N}(\mu_{uv}(x), \sigma_{vum}^2
I_d)$ of $\tilde{\bm{R}}_{uv}^{(1)}$ is $(\epsilon_{uv}, \delta)$-indistinguishable across any
`ClientAdjacent` node-feature assignments $x, x'$. -/
theorem theorem2_ortho_clientLDP (gnn : WirelessGNN G K dNode dEdge dHidden)
    (net : WirelessNetwork G) {α β : V → ℝ} {u v : V}
    (hu : u ∈ G.neighborFinset v) (hα : 0 < α u) (hβ : 0 ≤ β u)
    (hε1 : orthoPrivacyBudget net α β u v ≤ 1)
    {x x' : V → EuclideanSpace ℝ (Fin dNode)} (hadj : ClientAdjacent x x') :
    IsApproxIndistinguishable (orthoPrivacyBudget net α β u v) net.δ
      (multivariateGaussian (orthoReceivedFirstMean gnn net α u v x)
        (orthoLinkNoiseVariance net β u v • (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ)))
      (multivariateGaussian (orthoReceivedFirstMean gnn net α u v x')
        (orthoLinkNoiseVariance net β u v • (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ))) := by
  have huv : G.Adj u v := (SimpleGraph.mem_neighborFinset G v u).mp hu |>.symm
  let σ : ℝ := Real.sqrt (orthoLinkNoiseVariance net β u v)
  have hvar_pos : 0 < orthoLinkNoiseVariance net β u v := orthoLinkNoiseVariance_pos net hβ
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hvar_pos
  have hσ_sq : σ ^ 2 = orthoLinkNoiseVariance net β u v := Real.sq_sqrt hvar_pos.le
  have hlog_pos : 0 < privacyLogFactor net.δ := privacyLogFactor_pos net.hδ_pos net.hδ_lt
  have hg_pos : 0 < ‖net.g u v‖ := norm_pos_iff.mpr (net.hg u v huv)
  have hsqrt_pos : 0 < Real.sqrt (α u * net.P u) := Real.sqrt_pos.mpr (mul_pos hα (net.hP u))
  have hΔ : 0 < 2 * ‖net.g u v‖ * Real.sqrt (α u * net.P u) :=
    mul_pos (mul_pos zero_lt_two hg_pos) hsqrt_pos
  have hε_pos : 0 < orthoPrivacyBudget net α β u v := orthoPrivacyBudget_pos net huv hα hβ
  have hsens := orthoFirstSensitivity_le gnn net (v := v) hα.le hadj
  have hcal : (2 * ‖net.g u v‖ * Real.sqrt (α u * net.P u)) *
      Real.sqrt (2 * Real.log (1.25 / net.δ)) / orthoPrivacyBudget net α β u v ≤ σ := by
    rw [orthoPrivacyBudget_def, privacyLogFactor_def]
    have hne_log : Real.sqrt (2 * Real.log (1.25 / net.δ)) ≠ 0 := by
      rw [← privacyLogFactor_def]; exact hlog_pos.ne'
    apply le_of_eq
    change (2 * ‖net.g u v‖ * Real.sqrt (α u * net.P u)) *
        Real.sqrt (2 * Real.log (1.25 / net.δ)) /
      (2 * ‖net.g u v‖ * Real.sqrt (α u * net.P u) / σ *
        Real.sqrt (2 * Real.log (1.25 / net.δ))) = σ
    field_simp [hne_log, hg_pos.ne', hsqrt_pos.ne', hσ_pos.ne']
  rw [← hσ_sq]
  exact isApproxIndistinguishable_multivariateGaussian_isotropic_sqrtLog
    hsens hΔ hε_pos hε1 net.hδ_pos net.hδ_lt hcal

/-- Target-budget corollary of `theorem2_ortho_clientLDP`: if
$\epsilon_{uv} \le \varepsilon_v^* \le 1$, then $\tilde{\bm{R}}_{uv}^{(1)}$ satisfies
$(\varepsilon_v^*, \delta)$-indistinguishability across any `ClientAdjacent` pair $x, x'$. -/
theorem theorem2_ortho_targetBudget (gnn : WirelessGNN G K dNode dEdge dHidden)
    (net : WirelessNetwork G) {α β : V → ℝ} {u v : V}
    (hu : u ∈ G.neighborFinset v) (hα : 0 < α u) (hβ : 0 ≤ β u)
    (hε_le : orthoPrivacyBudget net α β u v ≤ net.εStar v) (hεStar1 : net.εStar v ≤ 1)
    {x x' : V → EuclideanSpace ℝ (Fin dNode)} (hadj : ClientAdjacent x x') :
    IsApproxIndistinguishable (net.εStar v) net.δ
      (multivariateGaussian (orthoReceivedFirstMean gnn net α u v x)
        (orthoLinkNoiseVariance net β u v • (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ)))
      (multivariateGaussian (orthoReceivedFirstMean gnn net α u v x')
        (orthoLinkNoiseVariance net β u v • (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ))) :=
  (theorem2_ortho_clientLDP gnn net hu hα hβ (hε_le.trans hεStar1) hadj).mono hε_le le_rfl

/-- Algebraic link post-processing identity matching `(24)`: dividing $\tilde{\bm{R}}_{uv}^{(1)}$
by $|g_{uv}| \sqrt{\alpha_{uv} P_u}$ yields
$\check{f}_M^{(1)}(x_u, e_{vu}) + \sqrt{\beta_{uv} / \alpha_{uv}}\,\bm{m}_{uv} +
(|g_{uv}| \sqrt{\alpha_{uv} P_u})^{-1} \bm{n}_{uv}^{(1)}$. -/
theorem orthoPostProcess_link_eq (gnn : WirelessGNN G K dNode dEdge dHidden)
    (net : WirelessNetwork G) {α β : V → ℝ} {u v : V}
    (hu : u ∈ G.neighborFinset v) (hα : 0 < α u) (hβ : 0 ≤ β u)
    (x : V → EuclideanSpace ℝ (Fin dNode)) (mVec nVec : EuclideanSpace ℝ (Fin dHidden)) :
    (‖net.g u v‖ * Real.sqrt (α u * net.P u))⁻¹ •
        (orthoReceivedFirstMean gnn net α u v x +
          (‖net.g u v‖ * Real.sqrt (β u * net.P u)) • mVec + nVec) =
      gnn.fM1Norm (x u) (gnn.edgeFeat v u) +
        Real.sqrt (β u / α u) • mVec +
        (‖net.g u v‖ * Real.sqrt (α u * net.P u))⁻¹ • nVec := by
  have huv : G.Adj u v := (SimpleGraph.mem_neighborFinset G v u).mp hu |>.symm
  have hg_pos : 0 < ‖net.g u v‖ := norm_pos_iff.mpr (net.hg u v huv)
  have hP_pos : 0 < net.P u := net.hP u
  have hc_pos : 0 < ‖net.g u v‖ * Real.sqrt (α u * net.P u) :=
    mul_pos hg_pos (Real.sqrt_pos.mpr (mul_pos hα hP_pos))
  have hratio :
      (‖net.g u v‖ * Real.sqrt (α u * net.P u))⁻¹ *
          (‖net.g u v‖ * Real.sqrt (β u * net.P u)) = Real.sqrt (β u / α u) := by
    rw [Real.sqrt_mul hβ, Real.sqrt_mul hα.le, Real.sqrt_div hβ]
    field_simp [hg_pos.ne', (Real.sqrt_pos.mpr hα).ne', (Real.sqrt_pos.mpr hP_pos).ne']
  rw [orthoReceivedFirstMean_def, smul_add, smul_add, smul_smul, smul_smul,
    inv_mul_cancel₀ hc_pos.ne', one_smul, hratio]

/-- Exact multivariate Gaussian law of the post-processed orthogonal sum estimator `(24)`:
mean $\sum_{u \in N(v)} \check{f}_M^{(1)}(x_u, e_{vu})$ and covariance
$\hat{\rho}_v^{-1} I_d = \bigl(\sum_{u \in N(v)} \hat{\rho}_{uv}^{-1}\bigr) I_d$. -/
theorem hasLaw_orthoPostProcessSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (gnn : WirelessGNN G K dNode dEdge dHidden) (net : WirelessNetwork G)
    {α β : V → ℝ} {v : V} (x : V → EuclideanSpace ℝ (Fin dNode))
    {m n : V → Ω → EuclideanSpace ℝ (Fin dHidden)}
    (hα : ∀ u ∈ G.neighborFinset v, 0 < α u)
    (hβ : ∀ u ∈ G.neighborFinset v, 0 ≤ β u)
    (hm_law : ∀ u ∈ G.neighborFinset v, HasLaw (m u) (multivariateGaussian 0 1) P)
    (hn_law : ∀ u ∈ G.neighborFinset v,
      HasLaw (n u)
        (multivariateGaussian 0 (net.σSq v • (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ))) P)
    (hmn_indep : ∀ u ∈ G.neighborFinset v, IndepFun (m u) (n u) P)
    (hR_indep : iIndepFun (fun u ω ↦
      (‖net.g u v‖ * Real.sqrt (β u * net.P u)) • m u ω + n u ω) P) :
    HasLaw
      (fun ω ↦ ∑ u ∈ G.neighborFinset v,
        (‖net.g u v‖ * Real.sqrt (α u * net.P u))⁻¹ •
          (orthoReceivedFirstMean gnn net α u v x +
            (‖net.g u v‖ * Real.sqrt (β u * net.P u)) • m u ω + n u ω))
      (multivariateGaussian
        (∑ u ∈ G.neighborFinset v, gnn.fM1Norm (x u) (gnn.edgeFeat v u))
        ((orthoAggSNR net α β v)⁻¹ • (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ))) P := by
  let μ : V → EuclideanSpace ℝ (Fin dHidden) := fun u ↦ gnn.fM1Norm (x u) (gnn.edgeFeat v u)
  let s : V → ℝ := fun u ↦ (‖net.g u v‖ * Real.sqrt (α u * net.P u))⁻¹
  let Z : V → Ω → EuclideanSpace ℝ (Fin dHidden) := fun u ω ↦
    s u • (orthoReceivedFirstMean gnn net α u v x +
      (‖net.g u v‖ * Real.sqrt (β u * net.P u)) • m u ω + n u ω)
  let Φ : V → EuclideanSpace ℝ (Fin dHidden) → EuclideanSpace ℝ (Fin dHidden) :=
    fun u z ↦ s u • (orthoReceivedFirstMean gnn net α u v x + z)
  have hZ_comp : ∀ u, Z u = Φ u ∘ fun ω ↦
      (‖net.g u v‖ * Real.sqrt (β u * net.P u)) • m u ω + n u ω := by
    intro u; funext ω; simp [Z, Φ, add_assoc]
  have hZ_indep : iIndepFun Z P := by
    have hcomp := hR_indep.comp Φ (fun u ↦ by dsimp [Φ]; fun_prop)
    simpa only [← hZ_comp] using hcomp
  have hZ_law : ∀ u ∈ G.neighborFinset v,
      HasLaw (Z u)
        (multivariateGaussian (μ u)
          ((orthoLinkSNR net α β u v)⁻¹ •
            (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ))) P := by
    intro u hu
    have huv : G.Adj u v := (SimpleGraph.mem_neighborFinset G v u).mp hu |>.symm
    have hg_pos : 0 < ‖net.g u v‖ := norm_pos_iff.mpr (net.hg u v huv)
    have hP_pos : 0 < net.P u := net.hP u
    have hc_pos : 0 < ‖net.g u v‖ * Real.sqrt (α u * net.P u) :=
      mul_pos hg_pos (Real.sqrt_pos.mpr (mul_pos (hα u hu) hP_pos))
    have hR := hasLaw_orthoReceivedFirst gnn net α β u v x
      (hm_law u hu) (hn_law u hu) (hmn_indep u hu) (hβ u hu)
    have hpsd : (orthoLinkNoiseVariance net β u v •
        (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ)).PosSemidef :=
      Matrix.PosSemidef.one.smul (orthoLinkNoiseVariance_pos net (hβ u hu)).le
    have hscaled := hasLaw_smul_multivariateGaussian_ortho hR hpsd (s u)
    have hmean : s u • orthoReceivedFirstMean gnn net α u v x = μ u := by
      dsimp [s, μ]
      rw [orthoReceivedFirstMean_def, smul_smul, inv_mul_cancel₀ hc_pos.ne', one_smul]
    have hcov : s u ^ 2 •
        (orthoLinkNoiseVariance net β u v • (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ)) =
        (orthoLinkSNR net α β u v)⁻¹ • (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ) := by
      rw [smul_smul]; congr 1; dsimp [s]
      rw [orthoLinkSNR_def, inv_div, inv_pow, mul_pow,
        Real.sq_sqrt (mul_nonneg (hα u hu).le hP_pos.le), receivedPower_def]
      ring
    rwa [hmean, hcov] at hscaled
  have hZ_psd : ∀ u ∈ G.neighborFinset v,
      ((orthoLinkSNR net α β u v)⁻¹ •
        (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ)).PosSemidef := fun u hu ↦
    Matrix.PosSemidef.one.smul (inv_nonneg.mpr (orthoLinkSNR_pos net
      ((SimpleGraph.mem_neighborFinset G v u).mp hu).symm (hα u hu) (hβ u hu)).le)
  have hsum_law := hZ_indep.hasLaw_finset_sum_multivariateGaussian
    (G.neighborFinset v) hZ_law hZ_psd
  have hsum_fn : (∑ u ∈ G.neighborFinset v, Z u) = fun ω ↦
      ∑ u ∈ G.neighborFinset v, s u •
        (orthoReceivedFirstMean gnn net α u v x +
          (‖net.g u v‖ * Real.sqrt (β u * net.P u)) • m u ω + n u ω) := by
    funext ω; simp [Z]
  have hcov_sum :
      (∑ u ∈ G.neighborFinset v,
        (orthoLinkSNR net α β u v)⁻¹ • (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ)) =
      (orthoAggSNR net α β v)⁻¹ • (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ) := by
    rw [← Finset.sum_smul, orthoAggSNR_def, inv_inv]
  rwa [hsum_fn, hcov_sum] at hsum_law

/-- Mean and covariance verification for the post-processed orthogonal sum estimator `(24)`:
its Bochner mean equals $\sum_{u \in N(v)} \check{f}_M^{(1)}(x_u, e_{vu})$ and its covariance
matrix equals $\bigl(\sum_{u \in N(v)} \hat{\rho}_{uv}^{-1}\bigr) I_d = \hat{\rho}_v^{-1} I_d$.
-/
theorem orthoPostProcessSum_noise {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (gnn : WirelessGNN G K dNode dEdge dHidden) (net : WirelessNetwork G)
    {α β : V → ℝ} {v : V} (x : V → EuclideanSpace ℝ (Fin dNode))
    {m n : V → Ω → EuclideanSpace ℝ (Fin dHidden)}
    (hα : ∀ u ∈ G.neighborFinset v, 0 < α u)
    (hβ : ∀ u ∈ G.neighborFinset v, 0 ≤ β u)
    (hm_law : ∀ u ∈ G.neighborFinset v, HasLaw (m u) (multivariateGaussian 0 1) P)
    (hn_law : ∀ u ∈ G.neighborFinset v,
      HasLaw (n u)
        (multivariateGaussian 0 (net.σSq v • (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ))) P)
    (hmn_indep : ∀ u ∈ G.neighborFinset v, IndepFun (m u) (n u) P)
    (hR_indep : iIndepFun (fun u ω ↦
      (‖net.g u v‖ * Real.sqrt (β u * net.P u)) • m u ω + n u ω) P) :
    let Rsum : Ω → EuclideanSpace ℝ (Fin dHidden) := fun ω ↦
      ∑ u ∈ G.neighborFinset v,
        (‖net.g u v‖ * Real.sqrt (α u * net.P u))⁻¹ •
          (orthoReceivedFirstMean gnn net α u v x +
            (‖net.g u v‖ * Real.sqrt (β u * net.P u)) • m u ω + n u ω)
    (∫ ω, Rsum ω ∂P) = ∑ u ∈ G.neighborFinset v, gnn.fM1Norm (x u) (gnn.edgeFeat v u) ∧
    TauCeti.covMatrix (P.map Rsum) =
      (∑ u ∈ G.neighborFinset v, (orthoLinkSNR net α β u v)⁻¹) •
        (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ) ∧
    TauCeti.covMatrix (P.map Rsum) =
      (orthoAggSNR net α β v)⁻¹ • (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ) := by
  intro Rsum
  have hlaw := hasLaw_orthoPostProcessSum gnn net x hα hβ hm_law hn_law hmn_indep hR_indep
  have hnonneg : 0 ≤ (orthoAggSNR net α β v)⁻¹ := by
    rw [orthoAggSNR_def, inv_inv]
    exact Finset.sum_nonneg fun u hu ↦ inv_nonneg.mpr (orthoLinkSNR_pos net
      ((SimpleGraph.mem_neighborFinset G v u).mp hu).symm (hα u hu) (hβ u hu)).le
  have hpsd : ((orthoAggSNR net α β v)⁻¹ •
      (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul hnonneg
  have hcov : TauCeti.covMatrix (P.map Rsum) =
      (orthoAggSNR net α β v)⁻¹ • (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ) := by
    rw [hlaw.map_eq, TauCeti.Probability.covMatrix_multivariateGaussian _ hpsd]
  refine ⟨TauCeti.Probability.integral_of_hasLaw_multivariateGaussian hlaw, ?_, hcov⟩
  rwa [orthoAggSNR_def, inv_inv] at hcov

end TheoremTwoAndPostProcess

/-! ### 3. Optimal Orthogonal Solution and SNR-Privacy Trade-off (`(27)-(29)`) -/

section OptimalOrthogonal

variable {V : Type*} {G : SimpleGraph V}

/-- Per-link critical privacy threshold
$\epsilon_{uv}^{(0)} = \sqrt{8 \ln(1.25 / \delta) |g_{uv}|^2 P_u / \sigma_v^2}$
(`main.tex:611`). -/
def orthoThresholdZero (net : WirelessNetwork G) (u v : V) : ℝ :=
  Real.sqrt (8 * Real.log (1.25 / net.δ) * receivedPower net u v / net.σSq v)

lemma orthoThresholdZero_def (net : WirelessNetwork G) (u v : V) :
    orthoThresholdZero net u v =
      Real.sqrt (8 * Real.log (1.25 / net.δ) * receivedPower net u v / net.σSq v) := by rfl

lemma orthoThresholdZero_pos (net : WirelessNetwork G) {u v : V} (huv : G.Adj u v) :
    0 < orthoThresholdZero net u v := by
  rw [orthoThresholdZero_def, Real.sqrt_pos]
  exact div_pos (mul_pos (eight_log_pos_ortho net) (receivedPower_pos net huv)) (net.hσ v)

lemma orthoThresholdZero_sq (net : WirelessNetwork G) (u v : V) :
    orthoThresholdZero net u v ^ 2 =
      8 * Real.log (1.25 / net.δ) * receivedPower net u v / net.σSq v := by
  rw [orthoThresholdZero_def, Real.sq_sqrt]
  exact div_nonneg (mul_nonneg (eight_log_pos_ortho net).le (receivedPower_nonneg net u v))
    (net.hσ v).le

/-- Optimal orthogonal signal power fraction $\alpha_{uv}$ (`(27)`, ). -/
def orthoOptimalAlpha (net : WirelessNetwork G) (v u : V) : ℝ :=
  if net.εStar v ≤ orthoThresholdZero net u v then
    net.εStar v ^ 2 * (net.σSq v + receivedPower net u v) /
      (receivedPower net u v * (8 * Real.log (1.25 / net.δ) + net.εStar v ^ 2))
  else
    1

lemma orthoOptimalAlpha_def (net : WirelessNetwork G) (v u : V) :
    orthoOptimalAlpha net v u =
      if net.εStar v ≤ orthoThresholdZero net u v then
        net.εStar v ^ 2 * (net.σSq v + receivedPower net u v) /
          (receivedPower net u v * (8 * Real.log (1.25 / net.δ) + net.εStar v ^ 2))
      else
        1 := by rfl

/-- Optimal orthogonal artificial-noise power fraction $\beta_{uv} = 1 - \alpha_{uv}$
(`(28)`, ). -/
def orthoOptimalBeta (net : WirelessNetwork G) (v u : V) : ℝ :=
  1 - orthoOptimalAlpha net v u

lemma orthoOptimalBeta_def (net : WirelessNetwork G) (v u : V) :
    orthoOptimalBeta net v u = 1 - orthoOptimalAlpha net v u := by rfl

/-- Maximum achievable per-link orthogonal SNR $\hat{\rho}_{uv}^{\max}$ (`main.tex:616-621`). -/
def orthoOptimalLinkSNR (net : WirelessNetwork G) (v u : V) : ℝ :=
  if net.εStar v ≤ orthoThresholdZero net u v then
    net.εStar v ^ 2 / (8 * Real.log (1.25 / net.δ))
  else
    receivedPower net u v / net.σSq v

lemma orthoOptimalLinkSNR_def (net : WirelessNetwork G) (v u : V) :
    orthoOptimalLinkSNR net v u =
      if net.εStar v ≤ orthoThresholdZero net u v then
        net.εStar v ^ 2 / (8 * Real.log (1.25 / net.δ))
      else
        receivedPower net u v / net.σSq v := by rfl

/-- Per-link orthogonal SNR-privacy trade-off function $\hat{\rho}_{uv}^{\max}(\epsilon_v)$
(`main.tex:637-644`). -/
def orthoOptimalLinkSNRFn (net : WirelessNetwork G) (v u : V) (ε : ℝ) : ℝ :=
  if ε ≤ orthoThresholdZero net u v then
    ε ^ 2 / (8 * Real.log (1.25 / net.δ))
  else
    receivedPower net u v / net.σSq v

lemma orthoOptimalLinkSNRFn_def (net : WirelessNetwork G) (v u : V) (ε : ℝ) :
    orthoOptimalLinkSNRFn net v u ε =
      if ε ≤ orthoThresholdZero net u v then
        ε ^ 2 / (8 * Real.log (1.25 / net.δ))
      else
        receivedPower net u v / net.σSq v := by rfl

lemma orthoOptimalLinkSNRFn_eq_min (net : WirelessNetwork G) (v u : V) {ε : ℝ} (hε : 0 ≤ ε) :
    orthoOptimalLinkSNRFn net v u ε =
      min (receivedPower net u v / net.σSq v) (ε ^ 2 / (8 * Real.log (1.25 / net.δ))) := by
  have hL : 0 < 8 * Real.log (1.25 / net.δ) := eight_log_pos_ortho net
  have hσ : 0 < net.σSq v := net.hσ v
  rw [orthoOptimalLinkSNRFn_def]
  split_ifs with hle
  · have hsq : ε ^ 2 ≤ orthoThresholdZero net u v ^ 2 := pow_le_pow_left₀ hε hle 2
    rw [orthoThresholdZero_sq, le_div_iff₀ hσ] at hsq
    have hcmp : ε ^ 2 / (8 * Real.log (1.25 / net.δ)) ≤ receivedPower net u v / net.σSq v := by
      rw [div_le_div_iff₀ hL hσ]; linarith
    exact (min_eq_right hcmp).symm
  · have hgt : orthoThresholdZero net u v < ε := lt_of_not_ge hle
    have hsq : orthoThresholdZero net u v ^ 2 < ε ^ 2 :=
      pow_lt_pow_left₀ hgt (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
    rw [orthoThresholdZero_sq, div_lt_iff₀ hσ] at hsq
    have hcmp : receivedPower net u v / net.σSq v ≤ ε ^ 2 / (8 * Real.log (1.25 / net.δ)) := by
      rw [div_le_div_iff₀ hσ hL]; linarith
    exact (min_eq_left hcmp).symm

lemma orthoOptimalLinkSNR_eq_min (net : WirelessNetwork G) (v u : V) :
    orthoOptimalLinkSNR net v u =
      min (receivedPower net u v / net.σSq v)
        (net.εStar v ^ 2 / (8 * Real.log (1.25 / net.δ))) := by
  rw [orthoOptimalLinkSNR_def, ← orthoOptimalLinkSNRFn_def]
  exact orthoOptimalLinkSNRFn_eq_min net v u (net.hε v).le

lemma orthoOptimalLinkSNR_pos (net : WirelessNetwork G) {v u : V} (huv : G.Adj u v) :
    0 < orthoOptimalLinkSNR net v u := by
  rw [orthoOptimalLinkSNR_eq_min]
  exact lt_min (div_pos (receivedPower_pos net huv) (net.hσ v))
    (div_pos (sq_pos_of_pos (net.hε v)) (eight_log_pos_ortho net))

end OptimalOrthogonal

section OptimalOrthogonalAgg

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Maximum achievable aggregate orthogonal SNR $\hat{\rho}_v^{\max}$ (`main.tex:624`). -/
def orthoOptimalAggSNR (net : WirelessNetwork G) (v : V) : ℝ :=
  (∑ u ∈ G.neighborFinset v, (orthoOptimalLinkSNR net v u)⁻¹)⁻¹

lemma orthoOptimalAggSNR_def (net : WirelessNetwork G) (v : V) :
    orthoOptimalAggSNR net v =
      (∑ u ∈ G.neighborFinset v, (orthoOptimalLinkSNR net v u)⁻¹)⁻¹ := by rfl

/-- Aggregate orthogonal SNR-privacy trade-off function $\hat{\rho}_v^{\max}(\epsilon_v)$
(`(29)`, `main.tex:631`). -/
def orthoTradeoffFn (net : WirelessNetwork G) (v : V) (ε : ℝ) : ℝ :=
  (∑ u ∈ G.neighborFinset v, (orthoOptimalLinkSNRFn net v u ε)⁻¹)⁻¹

lemma orthoTradeoffFn_def (net : WirelessNetwork G) (v : V) (ε : ℝ) :
    orthoTradeoffFn net v ε =
      (∑ u ∈ G.neighborFinset v, (orthoOptimalLinkSNRFn net v u ε)⁻¹)⁻¹ := by rfl

lemma orthoTradeoffFn_at_εStar (net : WirelessNetwork G) (v : V) :
    orthoTradeoffFn net v (net.εStar v) = orthoOptimalAggSNR net v := by
  simp [orthoTradeoffFn_def, orthoOptimalAggSNR_def, orthoOptimalLinkSNR_def,
    orthoOptimalLinkSNRFn_def]

/-- Continuity of the orthogonal SNR-privacy trade-off function on $(0, \infty)$. -/
theorem continuousOn_orthoTradeoffFn (net : WirelessNetwork G) (v : V) :
    ContinuousOn (orthoTradeoffFn net v) (Set.Ioi 0) := by
  classical
  by_cases hv : (G.neighborFinset v).Nonempty
  · have hL : 0 < 8 * Real.log (1.25 / net.δ) := eight_log_pos_ortho net
    have hlink_cont : ∀ u ∈ G.neighborFinset v,
        ContinuousOn (fun ε ↦ (orthoOptimalLinkSNRFn net v u ε)⁻¹) (Set.Ioi 0) := by
      intro u hu
      have huv : G.Adj u v := (SimpleGraph.mem_neighborFinset G v u).mp hu |>.symm
      have hmin_cont : ContinuousOn
          (fun ε ↦ min (receivedPower net u v / net.σSq v)
            (ε ^ 2 / (8 * Real.log (1.25 / net.δ)))) (Set.Ioi 0) :=
        (continuous_const.min ((continuous_pow 2).div_const _)).continuousOn
      have heq : Set.EqOn (orthoOptimalLinkSNRFn net v u)
          (fun ε ↦ min (receivedPower net u v / net.σSq v)
            (ε ^ 2 / (8 * Real.log (1.25 / net.δ)))) (Set.Ioi 0) :=
        fun _ hε ↦ orthoOptimalLinkSNRFn_eq_min net v u hε.le
      refine (hmin_cont.congr heq).inv₀ fun ε hε ↦ ?_
      rw [orthoOptimalLinkSNRFn_eq_min net v u hε.le]
      exact (lt_min (div_pos (receivedPower_pos net huv) (net.hσ v))
        (div_pos (sq_pos_of_pos hε) hL)).ne'
    have sum_cont : ∀ s : Finset V,
        (∀ u ∈ s, ContinuousOn (fun ε ↦ (orthoOptimalLinkSNRFn net v u ε)⁻¹) (Set.Ioi 0)) →
        ContinuousOn (fun ε ↦ ∑ u ∈ s, (orthoOptimalLinkSNRFn net v u ε)⁻¹) (Set.Ioi 0) := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => simpa using continuousOn_const
      | @insert a t ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (hs a (Finset.mem_insert_self a t)).add
          (ih fun u hu ↦ hs u (Finset.mem_insert_of_mem hu))
    have hsum_cont := sum_cont (G.neighborFinset v) hlink_cont
    have hinv_cont := hsum_cont.inv₀ fun ε hε ↦ ne_of_gt (Finset.sum_pos (fun u hu ↦ ?_) hv)
    · exact hinv_cont.congr fun ε _ ↦ orthoTradeoffFn_def net v ε
    · have huv : G.Adj u v := (SimpleGraph.mem_neighborFinset G v u).mp hu |>.symm
      rw [inv_pos, orthoOptimalLinkSNRFn_eq_min net v u hε.le]
      exact lt_min (div_pos (receivedPower_pos net huv) (net.hσ v))
        (div_pos (sq_pos_of_pos hε) hL)
  · rw [Finset.not_nonempty_iff_eq_empty] at hv
    exact (continuousOn_const (c := (0 : ℝ))).congr fun ε _ ↦ by simp [orthoTradeoffFn_def, hv]

/-- Monotonicity of the orthogonal SNR-privacy trade-off function on $[0, \infty)$. -/
theorem monotoneOn_orthoTradeoffFn (net : WirelessNetwork G) (v : V) :
    MonotoneOn (orthoTradeoffFn net v) (Set.Ici 0) := by
  by_cases hv : (G.neighborFinset v).Nonempty
  · have hL : 0 < 8 * Real.log (1.25 / net.δ) := eight_log_pos_ortho net
    intro ε₁ hε₁ ε₂ hε₂ hle
    rcases eq_or_lt_of_le hε₁ with rfl | hε₁_pos
    · have h0 : orthoTradeoffFn net v 0 = 0 := by
        rw [orthoTradeoffFn_def]
        have hsum0 : ∑ u ∈ G.neighborFinset v, (orthoOptimalLinkSNRFn net v u 0)⁻¹ = 0 := by
          refine Finset.sum_eq_zero fun u _ ↦ ?_
          rw [orthoOptimalLinkSNRFn_eq_min net v u le_rfl]
          have hnonneg : 0 ≤ receivedPower net u v / net.σSq v :=
            div_nonneg (receivedPower_nonneg net u v) (net.hσ v).le
          norm_num [min_eq_right hnonneg]
        rw [hsum0, inv_zero]
      rw [h0, orthoTradeoffFn_def, inv_nonneg]
      refine Finset.sum_nonneg fun u _ ↦ inv_nonneg.mpr ?_
      rw [orthoOptimalLinkSNRFn_eq_min net v u hε₂]
      exact le_min (div_nonneg (receivedPower_nonneg net u v) (net.hσ v).le)
        (div_nonneg (sq_nonneg _) hL.le)
    · have hε₂_pos : 0 < ε₂ := lt_of_lt_of_le hε₁_pos hle
      have hterm : ∀ u ∈ G.neighborFinset v,
          (orthoOptimalLinkSNRFn net v u ε₂)⁻¹ ≤ (orthoOptimalLinkSNRFn net v u ε₁)⁻¹ := by
        intro u hu
        have huv : G.Adj u v := (SimpleGraph.mem_neighborFinset G v u).mp hu |>.symm
        rw [orthoOptimalLinkSNRFn_eq_min net v u hε₁_pos.le,
          orthoOptimalLinkSNRFn_eq_min net v u hε₂_pos.le]
        have hpos1 : 0 < min (receivedPower net u v / net.σSq v)
            (ε₁ ^ 2 / (8 * Real.log (1.25 / net.δ))) :=
          lt_min (div_pos (receivedPower_pos net huv) (net.hσ v))
            (div_pos (sq_pos_of_pos hε₁_pos) hL)
        have hle_min : min (receivedPower net u v / net.σSq v)
              (ε₁ ^ 2 / (8 * Real.log (1.25 / net.δ))) ≤
            min (receivedPower net u v / net.σSq v)
              (ε₂ ^ 2 / (8 * Real.log (1.25 / net.δ))) :=
          min_le_min le_rfl (div_le_div_of_nonneg_right (pow_le_pow_left₀ hε₁_pos.le hle 2) hL.le)
        exact inv_anti₀ hpos1 hle_min
      have hsum_pos : 0 < ∑ u ∈ G.neighborFinset v, (orthoOptimalLinkSNRFn net v u ε₂)⁻¹ := by
        refine Finset.sum_pos (fun u hu ↦ ?_) hv
        have huv : G.Adj u v := (SimpleGraph.mem_neighborFinset G v u).mp hu |>.symm
        rw [inv_pos, orthoOptimalLinkSNRFn_eq_min net v u hε₂_pos.le]
        exact lt_min (div_pos (receivedPower_pos net huv) (net.hσ v))
          (div_pos (sq_pos_of_pos hε₂_pos) hL)
      rw [orthoTradeoffFn_def, orthoTradeoffFn_def]
      exact inv_anti₀ hsum_pos (Finset.sum_le_sum hterm)
  · rw [Finset.not_nonempty_iff_eq_empty] at hv
    intro ε₁ _ ε₂ _ _
    simp [orthoTradeoffFn_def, hv]

/-- Per-link SNR achieved by `(orthoOptimalAlpha, orthoOptimalBeta)` equals
`orthoOptimalLinkSNR`. -/
theorem orthoLinkSNR_optimal_eq (net : WirelessNetwork G) {v u : V}
    (hu : u ∈ G.neighborFinset v) :
    orthoLinkSNR net (orthoOptimalAlpha net v) (orthoOptimalBeta net v) u v =
      orthoOptimalLinkSNR net v u := by
  have huv : G.Adj u v := (SimpleGraph.mem_neighborFinset G v u).mp hu |>.symm
  have hP : 0 < receivedPower net u v := receivedPower_pos net huv
  have hσ : 0 < net.σSq v := net.hσ v
  have hε : 0 < net.εStar v := net.hε v
  let L : ℝ := 8 * Real.log (1.25 / net.δ)
  have hL : 0 < L := eight_log_pos_ortho net
  rw [orthoOptimalLinkSNR_def]
  by_cases hle : net.εStar v ≤ orthoThresholdZero net u v
  · simp only [hle, ↓reduceIte]
    have hα_eq : orthoOptimalAlpha net v u =
        net.εStar v ^ 2 * (net.σSq v + receivedPower net u v) /
          (receivedPower net u v * (L + net.εStar v ^ 2)) := by
      rw [orthoOptimalAlpha_def]; simp only [hle, ↓reduceIte, L]
    have hβ_eq : orthoOptimalBeta net v u = 1 - orthoOptimalAlpha net v u :=
      orthoOptimalBeta_def net v u
    have hden2 : L + net.εStar v ^ 2 ≠ 0 := (add_pos hL (sq_pos_of_pos hε)).ne'
    have hnum : net.σSq v + receivedPower net u v ≠ 0 := (add_pos hσ hP).ne'
    have hvar : orthoLinkNoiseVariance net (orthoOptimalBeta net v) u v =
        (net.σSq v + receivedPower net u v) * L / (L + net.εStar v ^ 2) := by
      rw [orthoLinkNoiseVariance_def, hβ_eq, hα_eq]
      field_simp [hP.ne', hden2]
      ring
    rw [orthoLinkSNR_def, hα_eq, hvar]
    change receivedPower net u v * (net.εStar v ^ 2 * (net.σSq v + receivedPower net u v) /
        (receivedPower net u v * (L + net.εStar v ^ 2))) /
      ((net.σSq v + receivedPower net u v) * L / (L + net.εStar v ^ 2)) = net.εStar v ^ 2 / L
    field_simp [hP.ne', hden2, hnum, hL.ne']
  · simp only [hle, ↓reduceIte]
    have hα_eq : orthoOptimalAlpha net v u = 1 := by
      rw [orthoOptimalAlpha_def]; simp only [hle, ↓reduceIte]
    have hβ_eq : orthoOptimalBeta net v u = 0 := by rw [orthoOptimalBeta_def, hα_eq, sub_self]
    rw [orthoLinkSNR_def, orthoLinkNoiseVariance_def, hα_eq, hβ_eq, mul_one, mul_zero, zero_add]

/-- Aggregate SNR achieved by `(orthoOptimalAlpha, orthoOptimalBeta)` equals
`orthoOptimalAggSNR`. -/
theorem orthoAggSNR_optimal_eq (net : WirelessNetwork G) (v : V) :
    orthoAggSNR net (orthoOptimalAlpha net v) (orthoOptimalBeta net v) v =
      orthoOptimalAggSNR net v := by
  rw [orthoAggSNR_def, orthoOptimalAggSNR_def]
  congr 1
  exact Finset.sum_congr rfl fun u hu ↦ by rw [orthoLinkSNR_optimal_eq net hu]

/-- Feasibility of the closed-form optimal orthogonal power allocation `(27)-(28)`. -/
theorem orthoFeasible_optimal (net : WirelessNetwork G) (v : V) :
    OrthoFeasible net v (orthoOptimalAlpha net v) (orthoOptimalBeta net v) := by
  intro u hu
  have huv : G.Adj u v := (SimpleGraph.mem_neighborFinset G v u).mp hu |>.symm
  have hP : 0 < receivedPower net u v := receivedPower_pos net huv
  have hσ : 0 < net.σSq v := net.hσ v
  have hε : 0 < net.εStar v := net.hε v
  have hL : 0 < 8 * Real.log (1.25 / net.δ) := eight_log_pos_ortho net
  by_cases hle : net.εStar v ≤ orthoThresholdZero net u v
  · have hα_eq : orthoOptimalAlpha net v u =
        net.εStar v ^ 2 * (net.σSq v + receivedPower net u v) /
          (receivedPower net u v * (8 * Real.log (1.25 / net.δ) + net.εStar v ^ 2)) := by
      rw [orthoOptimalAlpha_def]; simp only [hle, ↓reduceIte]
    have hβ_eq : orthoOptimalBeta net v u = 1 - orthoOptimalAlpha net v u :=
      orthoOptimalBeta_def net v u
    have hdenom : 0 < receivedPower net u v * (8 * Real.log (1.25 / net.δ) + net.εStar v ^ 2) :=
      mul_pos hP (add_pos hL (sq_pos_of_pos hε))
    have hα_pos : 0 < orthoOptimalAlpha net v u := by
      rw [hα_eq]; exact div_pos (mul_pos (sq_pos_of_pos hε) (add_pos hσ hP)) hdenom
    have hsq : net.εStar v ^ 2 ≤ orthoThresholdZero net u v ^ 2 := pow_le_pow_left₀ hε.le hle 2
    rw [orthoThresholdZero_sq, le_div_iff₀ hσ] at hsq
    have hα_le : orthoOptimalAlpha net v u ≤ 1 := by rw [hα_eq, div_le_one hdenom]; nlinarith
    have hβ_nonneg : 0 ≤ orthoOptimalBeta net v u := by rw [hβ_eq]; linarith
    have hsnr : orthoLinkSNR net (orthoOptimalAlpha net v) (orthoOptimalBeta net v) u v =
        net.εStar v ^ 2 / (8 * Real.log (1.25 / net.δ)) := by
      rw [orthoLinkSNR_optimal_eq net hu, orthoOptimalLinkSNR_def]; simp only [hle, ↓reduceIte]
    have hpb_sq : orthoPrivacyBudget net (orthoOptimalAlpha net v)
        (orthoOptimalBeta net v) u v ^ 2 = net.εStar v ^ 2 := by
      rw [orthoPrivacyBudget_sq net hα_pos.le hβ_nonneg, hsnr, mul_div_cancel₀ _ hL.ne']
    have hpb0 := orthoPrivacyBudget_nonneg net (orthoOptimalBeta net v) v hα_pos.le
    exact ⟨hα_pos, hα_le, hβ_nonneg, by rw [hβ_eq], by nlinarith⟩
  · have hα_eq : orthoOptimalAlpha net v u = 1 := by
      rw [orthoOptimalAlpha_def]; simp only [hle, ↓reduceIte]
    have hβ_eq : orthoOptimalBeta net v u = 0 := by rw [orthoOptimalBeta_def, hα_eq, sub_self]
    have hgt : orthoThresholdZero net u v < net.εStar v := lt_of_not_ge hle
    have hsq : orthoThresholdZero net u v ^ 2 < net.εStar v ^ 2 :=
      pow_lt_pow_left₀ hgt (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
    rw [orthoThresholdZero_sq, div_lt_iff₀ hσ] at hsq
    have hsnr : orthoLinkSNR net (orthoOptimalAlpha net v) (orthoOptimalBeta net v) u v =
        receivedPower net u v / net.σSq v := by
      rw [orthoLinkSNR_optimal_eq net hu, orthoOptimalLinkSNR_def]; simp only [hle, ↓reduceIte]
    have hα0 : 0 ≤ orthoOptimalAlpha net v u := by rw [hα_eq]; exact zero_le_one
    have hβ0 : 0 ≤ orthoOptimalBeta net v u := by rw [hβ_eq]
    have hpb_sq : orthoPrivacyBudget net (orthoOptimalAlpha net v)
        (orthoOptimalBeta net v) u v ^ 2 ≤ net.εStar v ^ 2 := by
      rw [orthoPrivacyBudget_sq net hα0 hβ0, hsnr, mul_div_assoc', div_le_iff₀ hσ]
      linarith
    have hpb0 := orthoPrivacyBudget_nonneg net (orthoOptimalBeta net v) v hα0
    refine ⟨?_, ?_, ?_, ?_, by nlinarith⟩ <;> simp [hα_eq, hβ_eq]

/-- Per-link SNR upper bound for any feasible $(\alpha_{uv}, \beta_{uv})$. -/
theorem orthoLinkSNR_le_optimal (net : WirelessNetwork G) {α β : V → ℝ} {v u : V}
    (hu : u ∈ G.neighborFinset v) (hα0 : 0 < α u) (hα1 : α u ≤ 1) (hβ0 : 0 ≤ β u)
    (hpriv : orthoPrivacyBudget net α β u v ≤ net.εStar v) :
    orthoLinkSNR net α β u v ≤ orthoOptimalLinkSNR net v u := by
  have huv : G.Adj u v := (SimpleGraph.mem_neighborFinset G v u).mp hu |>.symm
  have hP : 0 < receivedPower net u v := receivedPower_pos net huv
  have hσ : 0 < net.σSq v := net.hσ v
  have hL : 0 < 8 * Real.log (1.25 / net.δ) := eight_log_pos_ortho net
  have hpow : orthoLinkSNR net α β u v ≤ receivedPower net u v / net.σSq v := by
    rw [orthoLinkSNR_def]
    have hden : net.σSq v ≤ orthoLinkNoiseVariance net β u v := by
      rw [orthoLinkNoiseVariance_def]; linarith [mul_nonneg hP.le hβ0]
    exact div_le_div₀ hP.le (mul_le_of_le_one_right hP.le hα1) hσ hden
  have hpriv_bnd : orthoLinkSNR net α β u v ≤
      net.εStar v ^ 2 / (8 * Real.log (1.25 / net.δ)) := by
    have hpb0 := orthoPrivacyBudget_nonneg net β v hα0.le
    have hsq := pow_le_pow_left₀ hpb0 hpriv 2
    rw [orthoPrivacyBudget_sq net hα0.le hβ0] at hsq
    exact (le_div_iff₀ hL).mpr (by linarith)
  rw [orthoOptimalLinkSNR_eq_min]
  exact le_min hpow hpriv_bnd

/-- Global optimality of `(27)-(28)` for Problem `(26)`: every `OrthoFeasible` allocation
`(α, β)` has aggregate SNR bounded above by `orthoOptimalAggSNR net v`. -/
theorem orthoAggSNR_le_optimal (net : WirelessNetwork G) (v : V)
    (hv : (G.neighborFinset v).Nonempty) (α β : V → ℝ)
    (hfeas : OrthoFeasible net v α β) :
    orthoAggSNR net α β v ≤ orthoOptimalAggSNR net v := by
  have hterm : ∀ u ∈ G.neighborFinset v,
      (orthoOptimalLinkSNR net v u)⁻¹ ≤ (orthoLinkSNR net α β u v)⁻¹ := by
    intro u hu
    have huv : G.Adj u v := (SimpleGraph.mem_neighborFinset G v u).mp hu |>.symm
    obtain ⟨hα0, hα1, hβ0, _, hpriv⟩ := hfeas u hu
    exact inv_anti₀ (orthoLinkSNR_pos net huv hα0 hβ0)
      (orthoLinkSNR_le_optimal net hu hα0 hα1 hβ0 hpriv)
  have hsum_pos : 0 < ∑ u ∈ G.neighborFinset v, (orthoOptimalLinkSNR net v u)⁻¹ := by
    refine Finset.sum_pos (fun u hu ↦ ?_) hv
    exact inv_pos.mpr (orthoOptimalLinkSNR_pos net
      ((SimpleGraph.mem_neighborFinset G v u).mp hu).symm)
  rw [orthoAggSNR_def, orthoOptimalAggSNR_def]
  exact inv_anti₀ hsum_pos (Finset.sum_le_sum hterm)

end OptimalOrthogonalAgg

/-! ### 4. AirComp Advantage Theorem and Degree-1 Characterization (`Section 6.2`) -/

section AircompComparison

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Exact characterization of `optimalAircompSNR` as
$\min\bigl(\min_{u \in N(v)} |g_{uv}|^2 P_u / \sigma_v^2,\; {\varepsilon_v^*}^2 /
(8 \ln(1.25/\delta))\bigr)$. -/
theorem optimalAircompSNR_eq_min (net : WirelessNetwork G) (v : V)
    (hv : (G.neighborFinset v).Nonempty) :
    optimalAircompSNR net v hv =
      min (minNeighborPower net v hv / net.σSq v)
        (net.εStar v ^ 2 / (8 * Real.log (1.25 / net.δ))) := by
  have hL : 0 < 8 * Real.log (1.25 / net.δ) := eight_log_pos_ortho net
  have hM : 0 < minNeighborPower net v hv := minNeighborPower_pos net v hv
  have hσ : 0 < net.σSq v := net.hσ v
  have hε : 0 < net.εStar v := net.hε v
  have hopt_feas := (aircompFeasible_iff_reformulated net v hv
    (optimalAlignedAmp net v hv) (optimalBeta net v hv)).mp
    ⟨optimalAlpha net v hv, aircompFeasible_optimal net v hv⟩
  have hle : optimalAircompSNR net v hv ≤
      min (minNeighborPower net v hv / net.σSq v)
        (net.εStar v ^ 2 / (8 * Real.log (1.25 / net.δ))) := by
    rw [← aircompSNR_optimal_eq net v hv]
    exact le_min (aircompSNR_le_powerBound net v hv _ _ hopt_feas)
      (aircompSNR_le_privacyBound net v hv _ _ hopt_feas)
  have hge : min (minNeighborPower net v hv / net.σSq v)
      (net.εStar v ^ 2 / (8 * Real.log (1.25 / net.δ))) ≤ optimalAircompSNR net v hv := by
    let β : V → ℝ := fun _ ↦ 0
    have hvar : aircompNoiseVariance net β v = net.σSq v := by
      simp [aircompNoiseVariance_def, β]
    by_cases hcmp : minNeighborPower net v hv / net.σSq v ≤
        net.εStar v ^ 2 / (8 * Real.log (1.25 / net.δ))
    · rw [min_eq_left hcmp]
      let C := Real.sqrt (minNeighborPower net v hv)
      have hC_pos : 0 < C := Real.sqrt_pos.mpr hM
      have hC_sq : C ^ 2 = minNeighborPower net v hv := Real.sq_sqrt hM.le
      have hpb_sq : aircompPrivacyBudget net C β v ^ 2 ≤ net.εStar v ^ 2 := by
        rw [aircompPrivacyBudget_def, mul_pow, div_pow, mul_pow,
          Real.sq_sqrt (aircompNoiseVariance_pos net (fun _ _ ↦ le_rfl)).le, hvar, hC_sq,
          show 2 ^ 2 * minNeighborPower net v hv / net.σSq v * privacyLogFactor net.δ ^ 2 =
            (4 * privacyLogFactor net.δ ^ 2) * (minNeighborPower net v hv / net.σSq v) by ring,
          four_privacyLogFactor_sq_ortho]
        have hmul := mul_le_mul_of_nonneg_left hcmp hL.le
        rwa [mul_div_cancel₀ _ hL.ne'] at hmul
      have hpb_nonneg : 0 ≤ aircompPrivacyBudget net C β v := by
        rw [aircompPrivacyBudget_def]
        exact mul_nonneg (div_nonneg (mul_nonneg zero_le_two hC_pos.le) (Real.sqrt_nonneg _))
          (privacyLogFactor_pos net.hδ_pos net.hδ_lt).le
      have href : AircompReformulatedFeasible net v hv C β := by
        refine ⟨hC_pos, le_rfl, fun u hu ↦ ⟨le_rfl, ?_⟩, by nlinarith⟩
        have hu_pos := receivedPower_pos net ((SimpleGraph.mem_neighborFinset G v u).mp hu).symm
        rw [sub_nonneg, hC_sq, div_le_one hu_pos]
        exact minNeighborPower_le net hv hu
      obtain ⟨α, hfeas⟩ := (aircompFeasible_iff_reformulated net v hv C β).mpr href
      have hsnr := aircompSNR_le_optimal net v hv C α β hfeas
      rwa [aircompSNR_def, hvar, hC_sq] at hsnr
    · have hlt := lt_of_not_ge hcmp
      rw [min_eq_right hlt.le]
      let C := net.εStar v * Real.sqrt (net.σSq v / (8 * Real.log (1.25 / net.δ)))
      have hC_pos : 0 < C := mul_pos hε (Real.sqrt_pos.mpr (div_pos hσ hL))
      have hC_sq : C ^ 2 = net.εStar v ^ 2 * net.σSq v / (8 * Real.log (1.25 / net.δ)) := by
        dsimp [C]; rw [mul_pow, Real.sq_sqrt (div_nonneg hσ.le hL.le)]; ring
      have hCsq_lt_M : C ^ 2 < minNeighborPower net v hv := by
        rw [hC_sq, div_lt_iff₀ hL]; have := (div_lt_div_iff₀ hL hσ).mp hlt; linarith
      have hC_le : C ≤ Real.sqrt (minNeighborPower net v hv) := by
        rw [← Real.sqrt_sq hC_pos.le]; exact Real.sqrt_le_sqrt hCsq_lt_M.le
      have hpb_sq : aircompPrivacyBudget net C β v ^ 2 = net.εStar v ^ 2 := by
        rw [aircompPrivacyBudget_def, mul_pow, div_pow, mul_pow,
          Real.sq_sqrt (aircompNoiseVariance_pos net (fun _ _ ↦ le_rfl)).le, hvar, hC_sq,
          show 2 ^ 2 * (net.εStar v ^ 2 * net.σSq v / (8 * Real.log (1.25 / net.δ))) /
            net.σSq v * privacyLogFactor net.δ ^ 2 =
            (4 * privacyLogFactor net.δ ^ 2) / (8 * Real.log (1.25 / net.δ)) *
              (net.εStar v ^ 2 * net.σSq v / net.σSq v) by ring,
          four_privacyLogFactor_sq_ortho, div_self hL.ne', one_mul,
          mul_div_cancel_right₀ _ hσ.ne']
      have hpb_nonneg : 0 ≤ aircompPrivacyBudget net C β v := by
        rw [aircompPrivacyBudget_def]
        exact mul_nonneg (div_nonneg (mul_nonneg zero_le_two hC_pos.le) (Real.sqrt_nonneg _))
          (privacyLogFactor_pos net.hδ_pos net.hδ_lt).le
      have href : AircompReformulatedFeasible net v hv C β := by
        refine ⟨hC_pos, hC_le, fun u hu ↦ ⟨le_rfl, ?_⟩, by nlinarith⟩
        have hu_pos := receivedPower_pos net ((SimpleGraph.mem_neighborFinset G v u).mp hu).symm
        rw [sub_nonneg, div_le_one hu_pos]
        exact hCsq_lt_M.le.trans (minNeighborPower_le net hv hu)
      obtain ⟨α, hfeas⟩ := (aircompFeasible_iff_reformulated net v hv C β).mpr href
      have hsnr := aircompSNR_le_optimal net v hv C α β hfeas
      rw [aircompSNR_def, hvar, hC_sq] at hsnr
      have hsimp : net.εStar v ^ 2 * net.σSq v / (8 * Real.log (1.25 / net.δ)) / net.σSq v =
          net.εStar v ^ 2 / (8 * Real.log (1.25 / net.δ)) := by field_simp [hσ.ne', hL.ne']
      rwa [hsimp] at hsnr
  exact le_antisymm hle hge

private lemma exists_neighbor_orthoLinkSNRFn_eq_min (net : WirelessNetwork G) (v : V)
    (hv : (G.neighborFinset v).Nonempty) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ u₀ ∈ G.neighborFinset v,
      orthoOptimalLinkSNRFn net v u₀ ε =
        min (minNeighborPower net v hv / net.σSq v) (ε ^ 2 / (8 * Real.log (1.25 / net.δ))) := by
  obtain ⟨u₀, hu₀, hmin⟩ :=
    (G.neighborFinset v).exists_mem_eq_inf' hv (fun u ↦ receivedPower net u v)
  refine ⟨u₀, hu₀, ?_⟩
  rw [orthoOptimalLinkSNRFn_eq_min net v u₀ hε, minNeighborPower_def, ← hmin]

/-- Trade-off function comparison for general $\epsilon > 0$ when $|N(v)| \ge 1$. -/
theorem orthoTradeoffFn_le_min (net : WirelessNetwork G) (v : V)
    (hv : (G.neighborFinset v).Nonempty) {ε : ℝ} (hε : 0 < ε) :
    orthoTradeoffFn net v ε ≤
      min (minNeighborPower net v hv / net.σSq v) (ε ^ 2 / (8 * Real.log (1.25 / net.δ))) := by
  have hL : 0 < 8 * Real.log (1.25 / net.δ) := eight_log_pos_ortho net
  obtain ⟨u₀, hu₀, hu₀_eq⟩ := exists_neighbor_orthoLinkSNRFn_eq_min net v hv hε.le
  have hpos_rhs : 0 < min (minNeighborPower net v hv / net.σSq v)
      (ε ^ 2 / (8 * Real.log (1.25 / net.δ))) :=
    lt_min (div_pos (minNeighborPower_pos net v hv) (net.hσ v)) (div_pos (sq_pos_of_pos hε) hL)
  have hle_sum : (min (minNeighborPower net v hv / net.σSq v)
      (ε ^ 2 / (8 * Real.log (1.25 / net.δ))))⁻¹ ≤
      ∑ u ∈ G.neighborFinset v, (orthoOptimalLinkSNRFn net v u ε)⁻¹ := by
    rw [← hu₀_eq]
    refine Finset.single_le_sum (f := fun u ↦ (orthoOptimalLinkSNRFn net v u ε)⁻¹)
      (fun u _ ↦ ?_) hu₀
    rw [inv_nonneg, orthoOptimalLinkSNRFn_eq_min net v u hε.le]
    exact le_min (div_nonneg (receivedPower_nonneg net u v) (net.hσ v).le)
      (div_nonneg (sq_nonneg _) hL.le)
  rw [orthoTradeoffFn_def]
  exact (inv_anti₀ (inv_pos.mpr hpos_rhs) hle_sum).trans_eq (inv_inv _)

/-- Strict trade-off comparison for all $\epsilon > 0$ when $|N(v)| \ge 2$:
$\hat{\rho}_v^{\max}(\epsilon) < \rho_v^{\max}(\epsilon)$. -/
theorem orthoTradeoffFn_lt_min (net : WirelessNetwork G) (v : V)
    (hv : (G.neighborFinset v).Nonempty) (hcard : 2 ≤ (G.neighborFinset v).card)
    {ε : ℝ} (hε : 0 < ε) :
    orthoTradeoffFn net v ε <
      min (minNeighborPower net v hv / net.σSq v) (ε ^ 2 / (8 * Real.log (1.25 / net.δ))) := by
  classical
  have hL : 0 < 8 * Real.log (1.25 / net.δ) := eight_log_pos_ortho net
  obtain ⟨u₀, hu₀, hu₀_eq⟩ := exists_neighbor_orthoLinkSNRFn_eq_min net v hv hε.le
  have hpos_rhs : 0 < min (minNeighborPower net v hv / net.σSq v)
      (ε ^ 2 / (8 * Real.log (1.25 / net.δ))) :=
    lt_min (div_pos (minNeighborPower_pos net v hv) (net.hσ v)) (div_pos (sq_pos_of_pos hε) hL)
  have herase_ne : ((G.neighborFinset v).erase u₀).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hu₀]; omega
  obtain ⟨u₁, hu₁_er⟩ := herase_ne
  obtain ⟨_, hu₁⟩ := Finset.mem_erase.mp hu₁_er
  have hu₁_pos : 0 < (orthoOptimalLinkSNRFn net v u₁ ε)⁻¹ := by
    have huv : G.Adj u₁ v := (SimpleGraph.mem_neighborFinset G v u₁).mp hu₁ |>.symm
    rw [inv_pos, orthoOptimalLinkSNRFn_eq_min net v u₁ hε.le]
    exact lt_min (div_pos (receivedPower_pos net huv) (net.hσ v)) (div_pos (sq_pos_of_pos hε) hL)
  have hsum_gt : (min (minNeighborPower net v hv / net.σSq v)
      (ε ^ 2 / (8 * Real.log (1.25 / net.δ))))⁻¹ <
      ∑ u ∈ G.neighborFinset v, (orthoOptimalLinkSNRFn net v u ε)⁻¹ := by
    rw [← Finset.add_sum_erase _ _ hu₀, ← hu₀_eq]
    have hrest : (orthoOptimalLinkSNRFn net v u₁ ε)⁻¹ ≤
        ∑ u ∈ (G.neighborFinset v).erase u₀, (orthoOptimalLinkSNRFn net v u ε)⁻¹ :=
      Finset.single_le_sum (f := fun u ↦ (orthoOptimalLinkSNRFn net v u ε)⁻¹) (fun u _ ↦ by
        rw [inv_nonneg, orthoOptimalLinkSNRFn_eq_min net v u hε.le]
        exact le_min (div_nonneg (receivedPower_nonneg net u v) (net.hσ v).le)
          (div_nonneg (sq_nonneg _) hL.le)) hu₁_er
    linarith
  rw [orthoTradeoffFn_def]
  exact (inv_strictAnti₀ (inv_pos.mpr hpos_rhs) hsum_gt).trans_eq (inv_inv _)

/-- Piecewise form of `orthoTradeoffFn_lt_min` matching `(21)` for $\epsilon > 0$ when
$|N(v)| \ge 2$. -/
theorem orthoTradeoffFn_lt_piecewise (net : WirelessNetwork G) (v : V)
    (hv : (G.neighborFinset v).Nonempty) (hcard : 2 ≤ (G.neighborFinset v).card)
    {ε : ℝ} (hε : 0 < ε) :
    orthoTradeoffFn net v ε <
      if ε ≤ Real.sqrt (8 * Real.log (1.25 / net.δ) * minNeighborPower net v hv / net.σSq v)
      then ε ^ 2 / (8 * Real.log (1.25 / net.δ))
      else minNeighborPower net v hv / net.σSq v := by
  have hL : 0 < 8 * Real.log (1.25 / net.δ) := eight_log_pos_ortho net
  have hM : 0 < minNeighborPower net v hv := minNeighborPower_pos net v hv
  have hσ : 0 < net.σSq v := net.hσ v
  have hmin := orthoTradeoffFn_lt_min net v hv hcard hε
  split_ifs with hle
  · have hsq : ε ^ 2 ≤ 8 * Real.log (1.25 / net.δ) * minNeighborPower net v hv / net.σSq v := by
      have h1 := pow_le_pow_left₀ hε.le hle 2
      rwa [Real.sq_sqrt (div_nonneg (mul_nonneg hL.le hM.le) hσ.le)] at h1
    have hcmp :
        ε ^ 2 / (8 * Real.log (1.25 / net.δ)) ≤ minNeighborPower net v hv / net.σSq v := by
      rw [div_le_div_iff₀ hL hσ]; rw [le_div_iff₀ hσ] at hsq; linarith
    rwa [min_eq_right hcmp] at hmin
  · have hgt := lt_of_not_ge hle
    have hsq : 8 * Real.log (1.25 / net.δ) * minNeighborPower net v hv / net.σSq v < ε ^ 2 := by
      have h1 := pow_lt_pow_left₀ hgt (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
      rwa [Real.sq_sqrt (div_nonneg (mul_nonneg hL.le hM.le) hσ.le)] at h1
    have hcmp :
        minNeighborPower net v hv / net.σSq v ≤ ε ^ 2 / (8 * Real.log (1.25 / net.δ)) := by
      rw [div_le_div_iff₀ hσ hL]; rw [div_lt_iff₀ hσ] at hsq; linarith
    rwa [min_eq_left hcmp] at hmin

/-- Degree-1 trade-off equality for every $\epsilon > 0$. -/
theorem orthoTradeoffFn_eq_min_of_card_eq_one (net : WirelessNetwork G) (v : V)
    (hv : (G.neighborFinset v).Nonempty) (hcard : (G.neighborFinset v).card = 1)
    {ε : ℝ} (hε : 0 < ε) :
    orthoTradeoffFn net v ε =
      min (minNeighborPower net v hv / net.σSq v) (ε ^ 2 / (8 * Real.log (1.25 / net.δ))) := by
  obtain ⟨u₀, hu₀⟩ := Finset.card_eq_one.mp hcard
  have hmin : minNeighborPower net v hv = receivedPower net u₀ v := by
    simp [minNeighborPower_def, hu₀]
  rw [orthoTradeoffFn_def, hu₀, Finset.sum_singleton, inv_inv,
    orthoOptimalLinkSNRFn_eq_min net v u₀ hε.le, hmin]

/-- Non-strict comparison: for every vertex $v$ with nonempty neighborhood $N(v)$,
$\hat{\rho}_v^{\max} \le \rho_v^{\max}$. -/
theorem orthoOptimalAggSNR_le_optimalAircompSNR (net : WirelessNetwork G) (v : V)
    (hv : (G.neighborFinset v).Nonempty) :
    orthoOptimalAggSNR net v ≤ optimalAircompSNR net v hv := by
  rw [← orthoTradeoffFn_at_εStar, optimalAircompSNR_eq_min]
  exact orthoTradeoffFn_le_min net v hv (net.hε v)

/-- Strict AirComp advantage (`Section 6.2`, `main.tex:648`): whenever node $v$ has at least two
neighbors ($|N(v)| \ge 2$), $\hat{\rho}_v^{\max} < \rho_v^{\max}$. -/
theorem orthoOptimalAggSNR_lt_optimalAircompSNR (net : WirelessNetwork G) (v : V)
    (hv : (G.neighborFinset v).Nonempty) (hcard : 2 ≤ (G.neighborFinset v).card) :
    orthoOptimalAggSNR net v < optimalAircompSNR net v hv := by
  rw [← orthoTradeoffFn_at_εStar, optimalAircompSNR_eq_min]
  exact orthoTradeoffFn_lt_min net v hv hcard (net.hε v)

/-- Degree-1 equality: when $|N(v)| = 1$, orthogonal signaling achieves the exact same optimal
SNR as AirComp ($\hat{\rho}_v^{\max} = \rho_v^{\max}$). -/
theorem orthoOptimalAggSNR_eq_optimalAircompSNR_of_card_eq_one (net : WirelessNetwork G) (v : V)
    (hv : (G.neighborFinset v).Nonempty) (hcard : (G.neighborFinset v).card = 1) :
    orthoOptimalAggSNR net v = optimalAircompSNR net v hv := by
  rw [← orthoTradeoffFn_at_εStar, optimalAircompSNR_eq_min]
  exact orthoTradeoffFn_eq_min_of_card_eq_one net v hv hcard (net.hε v)

/-- Counterexample witness on the 2-node connected graph $K_2$ refuting the unqualified strict
inequality $\rho_v^{\max} > \hat{\rho}_v^{\max}$ stated at `main.tex:648` when $|N(v)| = 1$. -/
theorem exists_card_eq_one_orthoOptimalAggSNR_eq_optimalAircompSNR :
    ∃ (G : SimpleGraph (Fin 2)) (_ : DecidableRel G.Adj) (net : WirelessNetwork G)
      (v : Fin 2) (hv : (G.neighborFinset v).Nonempty),
      (G.neighborFinset v).card = 1 ∧
      orthoOptimalAggSNR net v = optimalAircompSNR net v hv := by
  let G : SimpleGraph (Fin 2) := ⊤
  let _ : DecidableRel G.Adj := inferInstance
  let net : WirelessNetwork G :=
    { g := fun _ _ ↦ 1, P := fun _ ↦ 1, σSq := fun _ ↦ 1, εStar := fun _ ↦ 1, δ := 1 / 4
      hP := fun _ ↦ zero_lt_one, hg := fun _ _ _ ↦ one_ne_zero
      hσ := fun _ ↦ zero_lt_one, hε := fun _ ↦ zero_lt_one
      hδ_pos := by norm_num, hδ_lt := by norm_num }
  have hv : (G.neighborFinset 0).Nonempty := ⟨1, by rw [SimpleGraph.mem_neighborFinset]; decide⟩
  have hcard : (G.neighborFinset 0).card = 1 := by decide
  exact ⟨G, inferInstance, net, 0, hv, hcard,
    orthoOptimalAggSNR_eq_optimalAircompSNR_of_card_eq_one net 0 hv hcard⟩

/-- Intended-domain non-vacuity witness on the 3-node complete graph $K_3$: an explicit
non-degenerate wireless GNN network satisfying `OrthoFeasible`, `theorem2_ortho_clientLDP`
($\epsilon_{uv} \le 1$), and strict AirComp SNR advantage
`orthoOptimalAggSNR net 0 < optimalAircompSNR net 0 hv`. -/
theorem exists_intended_ortho_aircomp_advantage :
    ∃ (G : SimpleGraph (Fin 3)) (_ : DecidableRel G.Adj)
      (gnn : WirelessGNN G 2 2 2 2) (net : WirelessNetwork G)
      (hv : (G.neighborFinset (0 : Fin 3)).Nonempty),
      2 ≤ (G.neighborFinset (0 : Fin 3)).card ∧
      OrthoFeasible net 0 (orthoOptimalAlpha net 0) (orthoOptimalBeta net 0) ∧
      (∀ u ∈ G.neighborFinset (0 : Fin 3), ∀ x x' : Fin 3 → EuclideanSpace ℝ (Fin 2),
        ClientAdjacent x x' →
        IsApproxIndistinguishable
          (orthoPrivacyBudget net (orthoOptimalAlpha net 0) (orthoOptimalBeta net 0) u 0)
          net.δ
          (multivariateGaussian
            (orthoReceivedFirstMean gnn net (orthoOptimalAlpha net 0) u 0 x)
            (orthoLinkNoiseVariance net (orthoOptimalBeta net 0) u 0 •
              (1 : Matrix (Fin 2) (Fin 2) ℝ)))
          (multivariateGaussian
            (orthoReceivedFirstMean gnn net (orthoOptimalAlpha net 0) u 0 x')
            (orthoLinkNoiseVariance net (orthoOptimalBeta net 0) u 0 •
              (1 : Matrix (Fin 2) (Fin 2) ℝ)))) ∧
      orthoOptimalAggSNR net 0 < optimalAircompSNR net 0 hv := by
  let G : SimpleGraph (Fin 3) := ⊤
  let _ : DecidableRel G.Adj := inferInstance
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) 1
  have he0 : ‖e0‖ = 1 := by simp [e0]
  let gnn : WirelessGNN G 2 2 2 2 :=
    { layers := fun _ ↦ { fM := fun h _ ↦ h, fU := fun h a ↦ h + a }
      edgeFeat := fun _ _ ↦ 0, fM1Norm := fun _ _ ↦ e0, hNorm := fun _ _ ↦ he0 }
  let net : WirelessNetwork G :=
    { g := fun _ _ ↦ 1, P := fun _ ↦ 1, σSq := fun _ ↦ 1, εStar := fun _ ↦ 1 / 2, δ := 1 / 4
      hP := fun _ ↦ zero_lt_one, hg := fun _ _ _ ↦ one_ne_zero
      hσ := fun _ ↦ zero_lt_one, hε := fun _ ↦ by norm_num
      hδ_pos := by norm_num, hδ_lt := by norm_num }
  have hv : (G.neighborFinset 0).Nonempty := ⟨1, by rw [SimpleGraph.mem_neighborFinset]; decide⟩
  have hcard : 2 ≤ (G.neighborFinset (0 : Fin 3)).card := by decide
  have hfeas := orthoFeasible_optimal net 0
  refine ⟨G, inferInstance, gnn, net, hv, hcard, hfeas, ?_,
    orthoOptimalAggSNR_lt_optimalAircompSNR net 0 hv hcard⟩
  intro u hu x x' hadj
  obtain ⟨hα0, _, hβ0, _, hpriv⟩ := hfeas u hu
  exact theorem2_ortho_clientLDP gnn net hu hα0 hβ0 (hpriv.trans (by norm_num [net])) hadj

end AircompComparison

/-! ### 5. Non-AirComp Training Algorithm Forward Pass (`Section 6.3`, `(29)`) -/

section OrthoTraining

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {K dNode dEdge dHidden : ℕ}

/-- Modified neighborhood aggregation forward pass `(29)` (, `Section 6.3`) for
privacy-guaranteed GNN training without AirComp. Index `k : Fin K` with `k.1 = 0` represents the
privacy-protected first layer ($k = 1$ in `(29)`), and `k.1 ≠ 0` represents subsequent layers
($k \ge 2$). -/
def orthoTrainingAgg (gnn : WirelessGNN G K dNode dEdge dHidden)
    (embed : EuclideanSpace ℝ (Fin dNode) → EuclideanSpace ℝ (Fin dHidden))
    (net : WirelessNetwork G) (α β : V → ℝ) (v : V)
    (x : V → EuclideanSpace ℝ (Fin dNode))
    (mNoise nNoise : V → EuclideanSpace ℝ (Fin dHidden))
    (k : Fin K) : EuclideanSpace ℝ (Fin dHidden) :=
  if k.1 = 0 then
    ∑ u ∈ G.neighborFinset v,
      (gnn.fM1Norm (x u) (gnn.edgeFeat v u) +
        Real.sqrt (β u / α u) • mNoise u +
        (‖net.g u v‖ * Real.sqrt (α u * net.P u))⁻¹ • nNoise u)
  else
    ∑ u ∈ G.neighborFinset v,
      ((gnn.layers k).fM (hiddenState gnn embed x k.1 u) (gnn.edgeFeat v u) +
        (Real.sqrt (receivedPower net u v))⁻¹ • nNoise u)

lemma orthoTrainingAgg_first_def (gnn : WirelessGNN G K dNode dEdge dHidden)
    (embed : EuclideanSpace ℝ (Fin dNode) → EuclideanSpace ℝ (Fin dHidden))
    (net : WirelessNetwork G) (α β : V → ℝ) (v : V)
    (x : V → EuclideanSpace ℝ (Fin dNode))
    (mNoise nNoise : V → EuclideanSpace ℝ (Fin dHidden))
    {k : Fin K} (hk : k.1 = 0) :
    orthoTrainingAgg gnn embed net α β v x mNoise nNoise k =
      ∑ u ∈ G.neighborFinset v,
        (gnn.fM1Norm (x u) (gnn.edgeFeat v u) +
          Real.sqrt (β u / α u) • mNoise u +
          (‖net.g u v‖ * Real.sqrt (α u * net.P u))⁻¹ • nNoise u) := by
  rw [orthoTrainingAgg]; simp only [hk, ↓reduceIte]

lemma orthoTrainingAgg_succ_def (gnn : WirelessGNN G K dNode dEdge dHidden)
    (embed : EuclideanSpace ℝ (Fin dNode) → EuclideanSpace ℝ (Fin dHidden))
    (net : WirelessNetwork G) (α β : V → ℝ) (v : V)
    (x : V → EuclideanSpace ℝ (Fin dNode))
    (mNoise nNoise : V → EuclideanSpace ℝ (Fin dHidden))
    {k : Fin K} (hk : k.1 ≠ 0) :
    orthoTrainingAgg gnn embed net α β v x mNoise nNoise k =
      ∑ u ∈ G.neighborFinset v,
        ((gnn.layers k).fM (hiddenState gnn embed x k.1 u) (gnn.edgeFeat v u) +
          (Real.sqrt (receivedPower net u v))⁻¹ • nNoise u) := by
  rw [orthoTrainingAgg]; simp only [hk, ↓reduceIte]

/-- Exact equality between the first-layer non-AirComp training forward pass `(29)` and the
post-processed received-signal sum `(24)`. -/
theorem orthoTrainingAgg_first_eq_receivedDiv (gnn : WirelessGNN G K dNode dEdge dHidden)
    (embed : EuclideanSpace ℝ (Fin dNode) → EuclideanSpace ℝ (Fin dHidden))
    (net : WirelessNetwork G) {α β : V → ℝ} {v : V}
    (hα : ∀ u ∈ G.neighborFinset v, 0 < α u)
    (hβ : ∀ u ∈ G.neighborFinset v, 0 ≤ β u)
    (x : V → EuclideanSpace ℝ (Fin dNode))
    (mNoise nNoise : V → EuclideanSpace ℝ (Fin dHidden))
    {k : Fin K} (hk : k.1 = 0) :
    orthoTrainingAgg gnn embed net α β v x mNoise nNoise k =
      ∑ u ∈ G.neighborFinset v,
        (‖net.g u v‖ * Real.sqrt (α u * net.P u))⁻¹ •
          (orthoReceivedFirstMean gnn net α u v x +
            (‖net.g u v‖ * Real.sqrt (β u * net.P u)) • mNoise u + nNoise u) := by
  rw [orthoTrainingAgg_first_def gnn embed net α β v x mNoise nNoise hk]
  exact Finset.sum_congr rfl fun u hu ↦
    (orthoPostProcess_link_eq gnn net hu (hα u hu) (hβ u hu) x (mNoise u) (nNoise u)).symm

/-- Exact Gaussian law, mean, and covariance `(orthoAggSNR net α β v)⁻¹ • 1` of the first-layer
non-AirComp training forward pass `(29)`. -/
theorem hasLaw_orthoTrainingAgg_first {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (gnn : WirelessGNN G K dNode dEdge dHidden)
    (embed : EuclideanSpace ℝ (Fin dNode) → EuclideanSpace ℝ (Fin dHidden))
    (net : WirelessNetwork G) {α β : V → ℝ} {v : V}
    (x : V → EuclideanSpace ℝ (Fin dNode))
    {m n : V → Ω → EuclideanSpace ℝ (Fin dHidden)}
    {k : Fin K} (hk : k.1 = 0)
    (hα : ∀ u ∈ G.neighborFinset v, 0 < α u)
    (hβ : ∀ u ∈ G.neighborFinset v, 0 ≤ β u)
    (hm_law : ∀ u ∈ G.neighborFinset v, HasLaw (m u) (multivariateGaussian 0 1) P)
    (hn_law : ∀ u ∈ G.neighborFinset v,
      HasLaw (n u)
        (multivariateGaussian 0 (net.σSq v • (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ))) P)
    (hmn_indep : ∀ u ∈ G.neighborFinset v, IndepFun (m u) (n u) P)
    (hR_indep : iIndepFun (fun u ω ↦
      (‖net.g u v‖ * Real.sqrt (β u * net.P u)) • m u ω + n u ω) P) :
    let agg : Ω → EuclideanSpace ℝ (Fin dHidden) := fun ω ↦
      orthoTrainingAgg gnn embed net α β v x (fun u ↦ m u ω) (fun u ↦ n u ω) k
    HasLaw agg
      (multivariateGaussian
        (∑ u ∈ G.neighborFinset v, gnn.fM1Norm (x u) (gnn.edgeFeat v u))
        ((orthoAggSNR net α β v)⁻¹ • (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ))) P ∧
    TauCeti.covMatrix (P.map agg) =
      (orthoAggSNR net α β v)⁻¹ • (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ) := by
  intro agg
  have heq : agg = fun ω ↦ ∑ u ∈ G.neighborFinset v,
      (‖net.g u v‖ * Real.sqrt (α u * net.P u))⁻¹ •
        (orthoReceivedFirstMean gnn net α u v x +
          (‖net.g u v‖ * Real.sqrt (β u * net.P u)) • m u ω + n u ω) := by
    funext ω
    exact orthoTrainingAgg_first_eq_receivedDiv gnn embed net hα hβ x
      (fun u ↦ m u ω) (fun u ↦ n u ω) hk
  have hlaw := hasLaw_orthoPostProcessSum gnn net x hα hβ hm_law hn_law hmn_indep hR_indep
  rw [← heq] at hlaw
  have hnonneg : 0 ≤ (orthoAggSNR net α β v)⁻¹ := by
    rw [orthoAggSNR_def, inv_inv]
    exact Finset.sum_nonneg fun u hu ↦ inv_nonneg.mpr (orthoLinkSNR_pos net
      ((SimpleGraph.mem_neighborFinset G v u).mp hu).symm (hα u hu) (hβ u hu)).le
  have hpsd : ((orthoAggSNR net α β v)⁻¹ •
      (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul hnonneg
  refine ⟨hlaw, ?_⟩
  rw [hlaw.map_eq, TauCeti.Probability.covMatrix_multivariateGaussian _ hpsd]

/-- Subsequent-layer (`k.1 ≠ 0`) recovery identity for `(29)`: dividing the phase-cancelled
orthogonal link reception by $\sqrt{|g_{uv}|^2 P_u}$ equals the `orthoTrainingAgg` forward pass,
with mean `aggMessage gnn embed x k v`. -/
theorem orthoTrainingAgg_succ_eq_receivedDiv (gnn : WirelessGNN G K dNode dEdge dHidden)
    (embed : EuclideanSpace ℝ (Fin dNode) → EuclideanSpace ℝ (Fin dHidden))
    (net : WirelessNetwork G) (α β : V → ℝ) (v : V)
    (x : V → EuclideanSpace ℝ (Fin dNode))
    (mNoise nNoise : V → EuclideanSpace ℝ (Fin dHidden))
    {k : Fin K} (hk : k.1 ≠ 0) :
    orthoTrainingAgg gnn embed net α β v x mNoise nNoise k =
      ∑ u ∈ G.neighborFinset v,
        (Real.sqrt (receivedPower net u v))⁻¹ •
          ((‖net.g u v‖ * Real.sqrt (net.P u)) •
            (gnn.layers k).fM (hiddenState gnn embed x k.1 u) (gnn.edgeFeat v u) +
            nNoise u) := by
  rw [orthoTrainingAgg_succ_def gnn embed net α β v x mNoise nNoise hk]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have huv : G.Adj u v := (SimpleGraph.mem_neighborFinset G v u).mp hu |>.symm
  have hg_pos : 0 < ‖net.g u v‖ := norm_pos_iff.mpr (net.hg u v huv)
  have hprod_pos : 0 < ‖net.g u v‖ * Real.sqrt (net.P u) :=
    mul_pos hg_pos (Real.sqrt_pos.mpr (net.hP u))
  have hsqrt : Real.sqrt (receivedPower net u v) = ‖net.g u v‖ * Real.sqrt (net.P u) := by
    rw [receivedPower_def, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  rw [smul_add, smul_smul, hsqrt, inv_mul_cancel₀ hprod_pos.ne', one_smul]

/-- Exact Gaussian law of the subsequent-layer (`k.1 ≠ 0`) non-AirComp training forward pass
`(29)` under mutually independent link channel noises $\bm{n}_{uv}^{(k)} \sim \mathcal{N}(0,
\sigma_v^2 I_d)$. -/
theorem hasLaw_orthoTrainingAgg_succ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (gnn : WirelessGNN G K dNode dEdge dHidden)
    (embed : EuclideanSpace ℝ (Fin dNode) → EuclideanSpace ℝ (Fin dHidden))
    (net : WirelessNetwork G) (α β : V → ℝ) (v : V)
    (x : V → EuclideanSpace ℝ (Fin dNode))
    (mNoise : V → EuclideanSpace ℝ (Fin dHidden))
    {n : V → Ω → EuclideanSpace ℝ (Fin dHidden)}
    {k : Fin K} (hk : k.1 ≠ 0)
    (hn_indep : iIndepFun n P)
    (hn_law : ∀ u ∈ G.neighborFinset v,
      HasLaw (n u)
        (multivariateGaussian 0 (net.σSq v • (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ))) P) :
    HasLaw
      (fun ω ↦ orthoTrainingAgg gnn embed net α β v x mNoise (fun u ↦ n u ω) k)
      (multivariateGaussian (aggMessage gnn embed x k v)
        ((∑ u ∈ G.neighborFinset v, net.σSq v / receivedPower net u v) •
          (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ))) P := by
  let μ : V → EuclideanSpace ℝ (Fin dHidden) := fun u ↦
    (gnn.layers k).fM (hiddenState gnn embed x k.1 u) (gnn.edgeFeat v u)
  let s : V → ℝ := fun u ↦ (Real.sqrt (receivedPower net u v))⁻¹
  let Z : V → Ω → EuclideanSpace ℝ (Fin dHidden) := fun u ω ↦ μ u + s u • n u ω
  have hZ_indep : iIndepFun Z P :=
    hn_indep.comp (fun u z ↦ μ u + s u • z) (fun u ↦ by fun_prop)
  have hZ_law : ∀ u ∈ G.neighborFinset v,
      HasLaw (Z u)
        (multivariateGaussian (μ u)
          ((net.σSq v / receivedPower net u v) •
            (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ))) P := by
    intro u hu
    have huv : G.Adj u v := (SimpleGraph.mem_neighborFinset G v u).mp hu |>.symm
    have hrp : 0 < receivedPower net u v := receivedPower_pos net huv
    have hpsd : (net.σSq v • (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ)).PosSemidef :=
      Matrix.PosSemidef.one.smul (net.hσ v).le
    have hmap := TauCeti.Probability.map_add_smul_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin dHidden)) hpsd (μ u) (s u)
    simp only [smul_zero, add_zero] at hmap
    have hf : HasLaw (fun z : EuclideanSpace ℝ (Fin dHidden) ↦ μ u + s u • z)
        (multivariateGaussian (μ u)
          (s u ^ 2 • (net.σSq v • (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ))))
        (multivariateGaussian 0
          (net.σSq v • (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ))) :=
      ⟨(by fun_prop : Measurable _).aemeasurable, hmap⟩
    have hcomp := hf.fun_comp (hn_law u hu)
    have hcov : s u ^ 2 • (net.σSq v • (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ)) =
        (net.σSq v / receivedPower net u v) • (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ) := by
      rw [smul_smul]; congr 1; dsimp [s]; rw [inv_pow, Real.sq_sqrt hrp.le, div_eq_inv_mul]
    rwa [hcov] at hcomp
  have hZ_psd : ∀ u ∈ G.neighborFinset v,
      ((net.σSq v / receivedPower net u v) •
        (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ)).PosSemidef := fun u _ ↦
    Matrix.PosSemidef.one.smul (div_nonneg (net.hσ v).le (receivedPower_nonneg net u v))
  have hsum_law := hZ_indep.hasLaw_finset_sum_multivariateGaussian
    (G.neighborFinset v) hZ_law hZ_psd
  have hsum_fn : (∑ u ∈ G.neighborFinset v, Z u) =
      fun ω ↦ orthoTrainingAgg gnn embed net α β v x mNoise (fun u ↦ n u ω) k := by
    funext ω
    rw [orthoTrainingAgg_succ_def gnn embed net α β v x mNoise (fun u ↦ n u ω) hk]
    simp [Z, μ, s]
  have hcov_sum :
      (∑ u ∈ G.neighborFinset v,
        (net.σSq v / receivedPower net u v) • (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ)) =
      (∑ u ∈ G.neighborFinset v, net.σSq v / receivedPower net u v) •
        (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ) := by
    rw [← Finset.sum_smul]
  have hmean_sum : (∑ u ∈ G.neighborFinset v, μ u) = aggMessage gnn embed x k v := by
    rw [aggMessage_def]
  rwa [hsum_fn, hcov_sum, hmean_sum] at hsum_law

end OrthoTraining

end Papers.arxiv_2208_06963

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
public import Papers.arxiv_2208_06963.TradeoffAndTraining

import Mathlib.Analysis.Complex.ExponentialBounds
import PaperLib.InformationTheory.DifferentialPrivacy.MultivariateGaussianMechanism
import PaperLib.Probability.Distributions.GaussianSum
import Papers.arxiv_2208_06963.GaussianLDP
import Papers.arxiv_2208_06963.SignalingLDP
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Orthogonal (Non-AirComp) Signaling, Theorem 2, and AirComp Advantage

This module formalizes Section 6 and Appendix C of Lee, Yu, and Dai, *Privacy-Preserving
Decentralized Inference with Graph Neural Networks in Wireless Networks* (`arXiv:2208.06963v1`),
proved entirely under standard Lean axioms:

1. **Orthogonal Communication Model (`Section 6.1–6.2`, `(23)-(26)`)**: `orthoReceivedFirstMean`,
   `orthoLinkNoiseVariance`, `orthoLinkSNR`, `orthoAggSNR`, `orthoPrivacyBudget`, `OrthoFeasible`.
2. **Theorem 2 & Post-Processing (`Section 6.2`, `Appendix C`, `(24)`, `(32)`)**: link Gaussian
   law, sharp sensitivity (`orthoFirstSensitivity_le`), client-level LDP
   (`theorem2_ortho_clientLDP`), sharpness witness above $\epsilon_{uv} = 1$
   (`not_theorem2_ortho_clientLDP_of_gt_one`), and sum covariance (`orthoPostProcessSum_noise`).
3. **Optimal Orthogonal Power Allocation & Trade-off (`(27)-(29)`)**: `orthoOptimalAlpha`,
   `orthoOptimalBeta`, `orthoOptimalLinkSNR`, `orthoOptimalAggSNR`, `orthoTradeoffFn`, continuity,
   monotonicity, and global optimality (`orthoAggSNR_le_optimal`).
4. **AirComp Advantage Comparison (`Section 6.2`)**: `optimalAircompSNR_eq_min`, non-strict
   comparisons (`orthoOptimalAggSNR_le_optimalAircompSNR`, `orthoTradeoffFn_le_aircompTradeoffFn`),
   strict advantage for $|N(v)| \ge 2$ (`orthoOptimalAggSNR_lt_optimalAircompSNR`,
   `orthoTradeoffFn_lt_aircompTradeoffFn`), degree-1 equalities and 2-node witnesses, plus
   intended-domain undirected and asymmetric directed-graph advantage witnesses.
5. **Non-AirComp Training Forward Pass (`Section 6.3`, `(29)`)**: `orthoTrainingAgg`,
   `orthoTrainingAgg_first_eq_receivedDiv`, and exact Gaussian laws.

## Main declarations

- `Papers.arxiv_2208_06963.orthoReceivedFirstMean`, `orthoLinkNoiseVariance`, `orthoLinkSNR`,
  `orthoAggSNR`, `orthoPrivacyBudget`, `OrthoFeasible`.
- `Papers.arxiv_2208_06963.orthoFirstSensitivity_le`, `theorem2_ortho_clientLDP`,
  `not_theorem2_ortho_clientLDP_of_gt_one`, `orthoPostProcessSum_noise`.
- `Papers.arxiv_2208_06963.orthoThresholdZero`, `orthoOptimalAlpha`, `orthoOptimalBeta`,
  `orthoOptimalLinkSNR`, `orthoOptimalAggSNR`, `orthoTradeoffFn`, `orthoFeasible_optimal`,
  `orthoAggSNR_optimal_eq`, `orthoAggSNR_le_optimal`.
- `Papers.arxiv_2208_06963.orthoOptimalAggSNR_le_optimalAircompSNR`,
  `orthoOptimalAggSNR_lt_optimalAircompSNR`,
  `orthoOptimalAggSNR_eq_optimalAircompSNR_of_card_eq_one`,
  `exists_card_eq_one_orthoOptimalAggSNR_eq_optimalAircompSNR`,
  `orthoTradeoffFn_le_aircompTradeoffFn`, `orthoTradeoffFn_lt_aircompTradeoffFn`,
  `orthoTradeoffFn_eq_aircompTradeoffFn_of_card_eq_one`,
  `exists_card_eq_one_orthoTradeoffFn_eq_aircompTradeoffFn`,
  `exists_intended_directed_aircomp_advantage`.
- `Papers.arxiv_2208_06963.orthoTrainingAgg`, `orthoTrainingAgg_first_eq_receivedDiv`.

## Source correspondence (`main.tex`, `arXiv:2208.06963v1`)

- `Section 6.2` (`(23)`), `Theorem 2`, `Appendix C` (`(32)`): `orthoReceivedFirstMean`,
  `orthoLinkNoiseVariance`, `orthoPrivacyBudget`, `orthoFirstSensitivity_le`,
  `theorem2_ortho_clientLDP`.
- `Section 6.2` (`(24)`–`(26)`): `orthoLinkSNR`, `orthoAggSNR`, `OrthoFeasible`,
  `orthoPostProcessSum_noise`.
- `Section 6.2` (`(27)`–`(29)`): `orthoThresholdZero`, `orthoOptimalAlpha`, `orthoOptimalBeta`,
  `orthoOptimalLinkSNR`, `orthoOptimalAggSNR`, `orthoTradeoffFn`, `orthoFeasible_optimal`,
  `orthoAggSNR_optimal_eq`, `orthoAggSNR_le_optimal`.
- `Section 6.2` (`main.tex:648-656`): `orthoOptimalAggSNR_le_optimalAircompSNR`,
  `orthoOptimalAggSNR_lt_optimalAircompSNR`,
  `orthoOptimalAggSNR_eq_optimalAircompSNR_of_card_eq_one`,
  `orthoTradeoffFn_le_aircompTradeoffFn`, `orthoTradeoffFn_lt_aircompTradeoffFn`,
  `orthoTradeoffFn_eq_aircompTradeoffFn_of_card_eq_one`.
- `Section 6.3` (`(29)`): `orthoTrainingAgg`, `orthoTrainingAgg_first_eq_receivedDiv`.

## Source notes

At `main.tex:648`, the text states $\rho_v^{\max} > \hat{\rho}_v^{\max}$ unconditionally; when
$|N(v)| = 1$ (e.g., on $K_2$), exact equality $\rho_v^{\max} = \hat{\rho}_v^{\max}$ (and
$\rho_v^{\max}(\epsilon) = \hat{\rho}_v^{\max}(\epsilon)$ for all $\epsilon > 0$) holds instead,
whereas strict inequality holds whenever $|N(v)| \ge 2$. See `Papers/arxiv_2208_06963/README.md`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2208_06963

/-! ### Private Algebraic Helpers -/

private lemma eight_log_pos_ortho {V : Type*} {G : Digraph V} (net : WirelessNetwork G) :
    0 < 8 * Real.log (1.25 / net.δ) := by
  have h1 : 1 < 1.25 / net.δ := (one_lt_div net.hδ_pos).mpr (by linarith [net.hδ_le])
  exact mul_pos (by norm_num) (Real.log_pos h1)

private lemma four_privacyLogFactor_sq_ortho {V : Type*} {G : Digraph V}
    (net : WirelessNetwork G) :
    4 * privacyLogFactor net.δ ^ 2 = 8 * Real.log (1.25 / net.δ) := by
  rw [privacyLogFactor_sq net.hδ_pos net.hδ_le]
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

variable {V : Type*} {G : Digraph V} {K dNode dEdge dHidden : ℕ}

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
      (‖net.g u v‖ * Real.sqrt (α u * net.P u)) • gnn.fM1Norm (x u) (gnn.edgeFeat v u) := by rfl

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
    (huv : G.Adj u v) (hα : 0 < α u) (hβ : 0 ≤ β u) : 0 < orthoLinkSNR net α β u v :=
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
    {u : V} (v : V) (_hα : 0 ≤ α u) : 0 ≤ orthoPrivacyBudget net α β u v :=
  mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg zero_le_two (norm_nonneg _))
    (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)) (privacyLogFactor_pos net.hδ_pos net.hδ_le).le

lemma orthoPrivacyBudget_pos (net : WirelessNetwork G) {α β : V → ℝ} {u v : V}
    (huv : G.Adj u v) (hα : 0 < α u) (hβ : 0 ≤ β u) :
    0 < orthoPrivacyBudget net α β u v :=
  mul_pos (div_pos (mul_pos (mul_pos zero_lt_two (norm_pos_iff.mpr (net.hg u v huv)))
    (Real.sqrt_pos.mpr (mul_pos hα (net.hP u))))
    (Real.sqrt_pos.mpr (orthoLinkNoiseVariance_pos net hβ)))
    (privacyLogFactor_pos net.hδ_pos net.hδ_le)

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

variable {V : Type*} [Fintype V] {G : Digraph V} [DecidableRel G.Adj]

/-- Aggregate SNR $\hat{\rho}_v = \bigl(\sum_{u \in N(v)} \hat{\rho}_{uv}^{-1}\bigr)^{-1}$ of
the post-processed orthogonal first-iteration sum estimate `(24)` (`(25)`). -/
def orthoAggSNR (net : WirelessNetwork G) (α β : V → ℝ) (v : V) : ℝ :=
  (∑ u ∈ inNeighborFinset G v, (orthoLinkSNR net α β u v)⁻¹)⁻¹

lemma orthoAggSNR_def (net : WirelessNetwork G) (α β : V → ℝ) (v : V) :
    orthoAggSNR net α β v =
      (∑ u ∈ inNeighborFinset G v, (orthoLinkSNR net α β u v)⁻¹)⁻¹ := by rfl

lemma orthoAggSNR_pos (net : WirelessNetwork G) {α β : V → ℝ} {v : V}
    (hv : (inNeighborFinset G v).Nonempty)
    (hpos : ∀ u ∈ inNeighborFinset G v, 0 < α u ∧ 0 ≤ β u) :
    0 < orthoAggSNR net α β v := by
  rw [orthoAggSNR_def, inv_pos]
  refine Finset.sum_pos (fun u hu ↦ ?_) hv
  exact inv_pos.mpr (orthoLinkSNR_pos net ((mem_inNeighborFinset G v u).mp hu)
    (hpos u hu).1 (hpos u hu).2)

/-- Feasibility predicate for the orthogonal (non-AirComp) signal-design problem `(26)`:
power bounds $0 < \alpha_{uv} \le 1$, $0 \le \beta_{uv} \le 1 - \alpha_{uv}$, and per-link
privacy constraints $\epsilon_{uv} \le \varepsilon_v^*$ for all $u \in N(v)$. -/
def OrthoFeasible (net : WirelessNetwork G) (v : V) (α β : V → ℝ) : Prop :=
  ∀ u ∈ inNeighborFinset G v,
    0 < α u ∧ α u ≤ 1 ∧ 0 ≤ β u ∧ β u ≤ 1 - α u ∧
      orthoPrivacyBudget net α β u v ≤ net.εStar v

lemma orthoFeasible_iff (net : WirelessNetwork G) (v : V) (α β : V → ℝ) :
    OrthoFeasible net v α β ↔
      ∀ u ∈ inNeighborFinset G v, 0 < α u ∧ α u ≤ 1 ∧ 0 ≤ β u ∧ β u ≤ 1 - α u ∧
        orthoPrivacyBudget net α β u v ≤ net.εStar v := by rfl

end OrthoAggModel

/-! ### 2. Gaussian Law, Sensitivity, Theorem 2, and Post-Processing Sum (`Section 6.2`) -/

section TheoremTwoLink

variable {V : Type*} {G : Digraph V} {K dNode dEdge dHidden : ℕ}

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

variable {V : Type*} [Fintype V] {G : Digraph V} [DecidableRel G.Adj]
  {K dNode dEdge dHidden : ℕ}

/-- **Theorem 2** (Client-level $(\epsilon_{uv}, \delta)$-LDP of orthogonal first-iteration
signaling): for each neighbor $u \in N(v)$ with $0 < \alpha_{uv}$, $0 \le \beta_{uv}$, and
$\epsilon_{uv} \le 1$, the multivariate Gaussian law $\mathcal{N}(\mu_{uv}(x), \sigma_{vum}^2
I_d)$ of $\tilde{\bm{R}}_{uv}^{(1)}$ is $(\epsilon_{uv}, \delta)$-indistinguishable across any
`ClientAdjacent` node-feature assignments $x, x'$. -/
theorem theorem2_ortho_clientLDP (gnn : WirelessGNN G K dNode dEdge dHidden)
    (net : WirelessNetwork G) {α β : V → ℝ} {u v : V}
    (hu : u ∈ inNeighborFinset G v) (hα : 0 < α u) (hβ : 0 ≤ β u)
    (hε1 : orthoPrivacyBudget net α β u v ≤ 1)
    {x x' : V → EuclideanSpace ℝ (Fin dNode)} (hadj : ClientAdjacent x x') :
    IsApproxIndistinguishable (orthoPrivacyBudget net α β u v) net.δ
      (multivariateGaussian (orthoReceivedFirstMean gnn net α u v x)
        (orthoLinkNoiseVariance net β u v • (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ)))
      (multivariateGaussian (orthoReceivedFirstMean gnn net α u v x')
        (orthoLinkNoiseVariance net β u v • (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ))) := by
  have huv : G.Adj u v := (mem_inNeighborFinset G v u).mp hu
  let σ : ℝ := Real.sqrt (orthoLinkNoiseVariance net β u v)
  have hvar_pos : 0 < orthoLinkNoiseVariance net β u v := orthoLinkNoiseVariance_pos net hβ
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hvar_pos
  have hσ_sq : σ ^ 2 = orthoLinkNoiseVariance net β u v := Real.sq_sqrt hvar_pos.le
  have hlog_pos : 0 < privacyLogFactor net.δ := privacyLogFactor_pos net.hδ_pos net.hδ_le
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
    hsens hΔ hε_pos hε1 net.hδ_pos net.hδ_le hcal

/-- Target-budget corollary of `theorem2_ortho_clientLDP`: if
$\epsilon_{uv} \le \varepsilon_v^* \le 1$, then $\tilde{\bm{R}}_{uv}^{(1)}$ satisfies
$(\varepsilon_v^*, \delta)$-indistinguishability across any `ClientAdjacent` pair $x, x'$. -/
theorem theorem2_ortho_targetBudget (gnn : WirelessGNN G K dNode dEdge dHidden)
    (net : WirelessNetwork G) {α β : V → ℝ} {u v : V}
    (hu : u ∈ inNeighborFinset G v) (hα : 0 < α u) (hβ : 0 ≤ β u)
    (hε_le : orthoPrivacyBudget net α β u v ≤ net.εStar v) (hεStar1 : net.εStar v ≤ 1)
    {x x' : V → EuclideanSpace ℝ (Fin dNode)} (hadj : ClientAdjacent x x') :
    IsApproxIndistinguishable (net.εStar v) net.δ
      (multivariateGaussian (orthoReceivedFirstMean gnn net α u v x)
        (orthoLinkNoiseVariance net β u v • (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ)))
      (multivariateGaussian (orthoReceivedFirstMean gnn net α u v x')
        (orthoLinkNoiseVariance net β u v • (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ))) :=
  (theorem2_ortho_clientLDP gnn net hu hα hβ (hε_le.trans hεStar1) hadj).mono hε_le le_rfl

/-- Necessity of the small-budget hypothesis $\epsilon_{uv} \le 1$ (`Definition 2`,
`main.tex:198`) in `Theorem 2`: there exists a valid 2-node orthogonal wireless GNN network with
$u \in N(v)$, $\alpha_u > 0$, $\beta_u = 0$, and $\epsilon_{uv} > 1$ for which the received link
signal fails $(\epsilon_{uv}, \delta)$-LDP across `ClientAdjacent` feature assignments. -/
theorem not_theorem2_ortho_clientLDP_of_gt_one :
    ∃ (G : Digraph (Fin 2)) (_ : DecidableRel G.Adj)
      (gnn : WirelessGNN G 1 1 1 2) (net : WirelessNetwork G)
      (α β : Fin 2 → ℝ) (u v : Fin 2),
      u ∈ inNeighborFinset G v ∧ 0 < α u ∧ 0 ≤ β u ∧
      1 < orthoPrivacyBudget net α β u v ∧
      ¬ (∀ {x x' : Fin 2 → EuclideanSpace ℝ (Fin 1)}, ClientAdjacent x x' →
        IsApproxIndistinguishable (orthoPrivacyBudget net α β u v) net.δ
          (multivariateGaussian (orthoReceivedFirstMean gnn net α u v x)
            (orthoLinkNoiseVariance net β u v • (1 : Matrix (Fin 2) (Fin 2) ℝ)))
          (multivariateGaussian (orthoReceivedFirstMean gnn net α u v x')
            (orthoLinkNoiseVariance net β u v • (1 : Matrix (Fin 2) (Fin 2) ℝ)))) := by
  let G : Digraph (Fin 2) := ⟨fun u v ↦ u ≠ v⟩
  let _ : DecidableRel G.Adj := inferInstanceAs (DecidableRel (fun u v : Fin 2 ↦ u ≠ v))
  let gnn : WirelessGNN G 1 1 1 2 :=
    { layers := fun _ ↦ ⟨fun h _ ↦ h, fun h _ ↦ h⟩, edgeFeat := fun _ _ ↦ 0
      fM1Norm := fun x _ ↦ EuclideanSpace.single (0 : Fin 2) (if 0 < x 0 then (1 : ℝ) else -1)
      hNorm := fun x _ ↦ by rw [PiLp.norm_single]; split_ifs <;> norm_num }
  let net : WirelessNetwork G :=
    { g := fun _ _ ↦ 1, P := fun _ ↦ 1, σSq := fun _ ↦ (1 / 8 : ℝ) ^ 2
      εStar := fun _ ↦ 16, δ := 1 / 4, hP := fun _ ↦ one_pos, hg := fun _ _ _ ↦ one_ne_zero
      hσ := fun _ ↦ by norm_num, hε := fun _ ↦ by norm_num
      hδ_pos := by norm_num, hδ_le := by norm_num }
  let α : Fin 2 → ℝ := fun _ ↦ 1 / 4
  let β : Fin 2 → ℝ := fun _ ↦ 0
  have hu_mem : (1 : Fin 2) ∈ inNeighborFinset G 0 := by rw [mem_inNeighborFinset]; decide
  have hvar : orthoLinkNoiseVariance net β 1 0 = (1 / 8 : ℝ) ^ 2 := by
    simp [orthoLinkNoiseVariance_def, net, β]
  have hsqrt : Real.sqrt (α 1 * net.P 1) = 1 / 2 := by
    dsimp [α, net]
    rw [mul_one, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hε_eq : orthoPrivacyBudget net α β 1 0 = 8 * privacyLogFactor (1 / 4 : ℝ) := by
    rw [orthoPrivacyBudget_def, hvar, Real.sqrt_sq (by norm_num), hsqrt]; dsimp [net]; norm_num
  have hlog_gt : 1 < privacyLogFactor (1 / 4 : ℝ) := by
    rw [privacyLogFactor_def, Real.lt_sqrt (by norm_num)]
    have hexp : Real.exp 1 < 1.25 / (1 / 4 : ℝ) := by have h := Real.exp_one_lt_d9; linarith
    have hlog1 := (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp
    linarith
  have hlog_lt2 : privacyLogFactor (1 / 4 : ℝ) < 2 := by
    rw [privacyLogFactor_def, Real.sqrt_lt' (by norm_num)]
    exact not_isDifferentiallyPrivate_finTwo_gaussianEuclidean_gt_one.2.2.2.1
  have hε_gt1 : 1 < orthoPrivacyBudget net α β 1 0 := by rw [hε_eq]; linarith
  have hε_le16 : orthoPrivacyBudget net α β 1 0 ≤ 16 := by rw [hε_eq]; linarith
  refine ⟨G, inferInstance, gnn, net, α, β, 1, 0, hu_mem, by norm_num [α], le_rfl, hε_gt1, ?_⟩
  intro hLDP
  apply not_isDifferentiallyPrivate_finTwo_gaussianEuclidean_gt_one.2.2.2.2
  rw [isDifferentiallyPrivate_iff]
  intro b b' _
  let xOf : (Fin 2 → Bool) → Fin 2 → EuclideanSpace ℝ (Fin 1) :=
    fun s i ↦ if i = 1 then EuclideanSpace.single 0 (if s 0 then (1 : ℝ) else -1) else 0
  have hxAdj : ClientAdjacent (xOf b) (xOf b') := ⟨1, fun i hi ↦ by simp [xOf, hi]⟩
  have hmean : ∀ s : Fin 2 → Bool, orthoReceivedFirstMean gnn net α 1 0 (xOf s) =
      EuclideanSpace.single (0 : Fin 2) (if s 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) := by
    intro s
    rw [orthoReceivedFirstMean_def]; dsimp [net]; rw [norm_one, one_mul, hsqrt]
    change (1 / 2 : ℝ) •
        EuclideanSpace.single (0 : Fin 2) (if 0 < (xOf s 1) 0 then (1 : ℝ) else -1) =
      EuclideanSpace.single (0 : Fin 2) (if s 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ))
    by_cases hs : s 0 = true
    · ext j; fin_cases j <;> simp [xOf, hs]
    · ext j; fin_cases j <;> simp [xOf, hs]
  have h16 := (hLDP hxAdj).mono hε_le16 le_rfl
  rw [hmean b, hmean b', hvar] at h16
  let μ₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 / 2 : ℝ)
  have hmap_law : ∀ s : Fin 2 → Bool,
      (multivariateGaussian
          (EuclideanSpace.single (0 : Fin 2) (if s 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)))
          (((1 / 8 : ℝ) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ))).map
          (fun z ↦ μ₀ + (1 : ℝ) • z) =
        multivariateGaussian (EuclideanSpace.single (0 : Fin 2) (if s 0 then (1 : ℝ) else 0))
          (((1 / 8 : ℝ) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
    intro s
    have hpsd : (((1 / 8 : ℝ) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef :=
      Matrix.PosSemidef.one.smul (by norm_num)
    rw [TauCeti.Probability.map_add_smul_multivariateGaussian _ hpsd μ₀ 1]
    simp only [one_smul, one_pow]
    congr 1; ext j; fin_cases j
    · by_cases hs : s 0 = true
      · simp [μ₀, hs]; norm_num
      · simp [μ₀, hs]
    · simp [μ₀]
  have hmapped := h16.map
    (by fun_prop : Measurable (fun z : EuclideanSpace ℝ (Fin 2) ↦ μ₀ + (1 : ℝ) • z))
  rwa [hmap_law b, hmap_law b'] at hmapped

/-- Algebraic link post-processing identity matching `(24)`: dividing $\tilde{\bm{R}}_{uv}^{(1)}$
by $|g_{uv}| \sqrt{\alpha_{uv} P_u}$ yields
$\check{f}_M^{(1)}(x_u, e_{vu}) + \sqrt{\beta_{uv} / \alpha_{uv}}\,\bm{m}_{uv} +
(|g_{uv}| \sqrt{\alpha_{uv} P_u})^{-1} \bm{n}_{uv}^{(1)}$. -/
theorem orthoPostProcess_link_eq (gnn : WirelessGNN G K dNode dEdge dHidden)
    (net : WirelessNetwork G) {α β : V → ℝ} {u v : V}
    (hu : u ∈ inNeighborFinset G v) (hα : 0 < α u) (hβ : 0 ≤ β u)
    (x : V → EuclideanSpace ℝ (Fin dNode)) (mVec nVec : EuclideanSpace ℝ (Fin dHidden)) :
    (‖net.g u v‖ * Real.sqrt (α u * net.P u))⁻¹ •
        (orthoReceivedFirstMean gnn net α u v x +
          (‖net.g u v‖ * Real.sqrt (β u * net.P u)) • mVec + nVec) =
      gnn.fM1Norm (x u) (gnn.edgeFeat v u) +
        Real.sqrt (β u / α u) • mVec +
        (‖net.g u v‖ * Real.sqrt (α u * net.P u))⁻¹ • nVec := by
  have huv : G.Adj u v := (mem_inNeighborFinset G v u).mp hu
  have hg_pos : 0 < ‖net.g u v‖ := norm_pos_iff.mpr (net.hg u v huv)
  have hP_pos : 0 < net.P u := net.hP u
  have hc_pos : 0 < ‖net.g u v‖ * Real.sqrt (α u * net.P u) :=
    mul_pos hg_pos (Real.sqrt_pos.mpr (mul_pos hα hP_pos))
  have hratio :
      (‖net.g u v‖ * Real.sqrt (α u * net.P u))⁻¹ *
          (‖net.g u v‖ * Real.sqrt (β u * net.P u)) = Real.sqrt (β u / α u) := by
    rw [Real.sqrt_mul hβ, Real.sqrt_mul hα.le, Real.sqrt_div hβ]
    field_simp [hg_pos.ne', (Real.sqrt_pos.mpr hα).ne', (Real.sqrt_pos.mpr hP_pos).ne']
  rw [orthoReceivedFirstMean_def gnn, smul_add, smul_add, smul_smul, smul_smul,
    inv_mul_cancel₀ hc_pos.ne', one_smul, hratio]

/-- Exact multivariate Gaussian law of the post-processed orthogonal sum estimator `(24)`:
mean $\sum_{u \in N(v)} \check{f}_M^{(1)}(x_u, e_{vu})$ and covariance
$\hat{\rho}_v^{-1} I_d = \bigl(\sum_{u \in N(v)} \hat{\rho}_{uv}^{-1}\bigr) I_d$. -/
theorem hasLaw_orthoPostProcessSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (gnn : WirelessGNN G K dNode dEdge dHidden) (net : WirelessNetwork G)
    {α β : V → ℝ} {v : V} (x : V → EuclideanSpace ℝ (Fin dNode))
    {m n : V → Ω → EuclideanSpace ℝ (Fin dHidden)}
    (hα : ∀ u ∈ inNeighborFinset G v, 0 < α u)
    (hβ : ∀ u ∈ inNeighborFinset G v, 0 ≤ β u)
    (hm_law : ∀ u ∈ inNeighborFinset G v, HasLaw (m u) (multivariateGaussian 0 1) P)
    (hn_law : ∀ u ∈ inNeighborFinset G v,
      HasLaw (n u)
        (multivariateGaussian 0 (net.σSq v • (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ))) P)
    (hmn_indep : ∀ u ∈ inNeighborFinset G v, IndepFun (m u) (n u) P)
    (hR_indep : iIndepFun (fun u ω ↦
      (‖net.g u v‖ * Real.sqrt (β u * net.P u)) • m u ω + n u ω) P) :
    HasLaw
      (fun ω ↦ ∑ u ∈ inNeighborFinset G v,
        (‖net.g u v‖ * Real.sqrt (α u * net.P u))⁻¹ •
          (orthoReceivedFirstMean gnn net α u v x +
            (‖net.g u v‖ * Real.sqrt (β u * net.P u)) • m u ω + n u ω))
      (multivariateGaussian
        (∑ u ∈ inNeighborFinset G v, gnn.fM1Norm (x u) (gnn.edgeFeat v u))
        ((orthoAggSNR net α β v)⁻¹ • (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ))) P := by
  let μ : V → EuclideanSpace ℝ (Fin dHidden) := fun u ↦ gnn.fM1Norm (x u) (gnn.edgeFeat v u)
  let s : V → ℝ := fun u ↦ (‖net.g u v‖ * Real.sqrt (α u * net.P u))⁻¹
  let Z : V → Ω → EuclideanSpace ℝ (Fin dHidden) := fun u ω ↦
    s u • (orthoReceivedFirstMean gnn net α u v x +
      (‖net.g u v‖ * Real.sqrt (β u * net.P u)) • m u ω + n u ω)
  let Φ : V → EuclideanSpace ℝ (Fin dHidden) → EuclideanSpace ℝ (Fin dHidden) :=
    fun u z ↦ s u • (orthoReceivedFirstMean gnn net α u v x + z)
  have hZ_comp : ∀ u, Z u = Φ u ∘ fun ω ↦
      (‖net.g u v‖ * Real.sqrt (β u * net.P u)) • m u ω + n u ω := fun u ↦ by
    funext ω; simp [Z, Φ, add_assoc]
  have hZ_indep : iIndepFun Z P := by
    have hcomp := hR_indep.comp Φ (fun u ↦ by dsimp [Φ]; fun_prop)
    simpa only [← hZ_comp] using hcomp
  have hZ_law : ∀ u ∈ inNeighborFinset G v, HasLaw (Z u) (multivariateGaussian (μ u)
      ((orthoLinkSNR net α β u v)⁻¹ • (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ))) P := by
    intro u hu
    have huv : G.Adj u v := (mem_inNeighborFinset G v u).mp hu
    have hc_pos : 0 < ‖net.g u v‖ * Real.sqrt (α u * net.P u) := mul_pos
      (norm_pos_iff.mpr (net.hg u v huv)) (Real.sqrt_pos.mpr (mul_pos (hα u hu) (net.hP u)))
    have hscaled := hasLaw_smul_multivariateGaussian_ortho
      (hasLaw_orthoReceivedFirst gnn net α β u v x (hm_law u hu) (hn_law u hu) (hmn_indep u hu)
        (hβ u hu))
      (Matrix.PosSemidef.one.smul (orthoLinkNoiseVariance_pos net (hβ u hu)).le) (s u)
    have hmean : s u • orthoReceivedFirstMean gnn net α u v x = μ u := by
      dsimp [s, μ]; rw [orthoReceivedFirstMean_def, smul_smul, inv_mul_cancel₀ hc_pos.ne', one_smul]
    have hcov : s u ^ 2 • (orthoLinkNoiseVariance net β u v •
        (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ)) =
        (orthoLinkSNR net α β u v)⁻¹ • (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ) := by
      rw [smul_smul]; congr 1; dsimp [s]
      rw [orthoLinkSNR_def, inv_div, inv_pow, mul_pow,
        Real.sq_sqrt (mul_nonneg (hα u hu).le (net.hP u).le), receivedPower_def]; ring
    rwa [hmean, hcov] at hscaled
  have hZ_psd : ∀ u ∈ inNeighborFinset G v, ((orthoLinkSNR net α β u v)⁻¹ •
      (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ)).PosSemidef := fun u hu ↦
    Matrix.PosSemidef.one.smul (inv_nonneg.mpr
      (orthoLinkSNR_pos net ((mem_inNeighborFinset G v u).mp hu) (hα u hu) (hβ u hu)).le)
  have hsum_law := hZ_indep.hasLaw_finset_sum_multivariateGaussian
    (inNeighborFinset G v) hZ_law hZ_psd
  have hsum_fn : (∑ u ∈ inNeighborFinset G v, Z u) = fun ω ↦ ∑ u ∈ inNeighborFinset G v,
      s u • (orthoReceivedFirstMean gnn net α u v x +
        (‖net.g u v‖ * Real.sqrt (β u * net.P u)) • m u ω + n u ω) := by funext ω; simp [Z]
  rw [hsum_fn, ← Finset.sum_smul, ← inv_inv (∑ u ∈ inNeighborFinset G v,
    (orthoLinkSNR net α β u v)⁻¹), ← orthoAggSNR_def] at hsum_law
  exact hsum_law

/-- Mean and covariance verification for the post-processed orthogonal sum estimator `(24)`:
its Bochner mean equals $\sum_{u \in N(v)} \check{f}_M^{(1)}(x_u, e_{vu})$ and its covariance
matrix equals $\bigl(\sum_{u \in N(v)} \hat{\rho}_{uv}^{-1}\bigr) I_d = \hat{\rho}_v^{-1} I_d$.
-/
theorem orthoPostProcessSum_noise {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (gnn : WirelessGNN G K dNode dEdge dHidden) (net : WirelessNetwork G)
    {α β : V → ℝ} {v : V} (x : V → EuclideanSpace ℝ (Fin dNode))
    {m n : V → Ω → EuclideanSpace ℝ (Fin dHidden)}
    (hα : ∀ u ∈ inNeighborFinset G v, 0 < α u) (hβ : ∀ u ∈ inNeighborFinset G v, 0 ≤ β u)
    (hm_law : ∀ u ∈ inNeighborFinset G v, HasLaw (m u) (multivariateGaussian 0 1) P)
    (hn_law : ∀ u ∈ inNeighborFinset G v, HasLaw (n u)
      (multivariateGaussian 0 (net.σSq v • (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ))) P)
    (hmn_indep : ∀ u ∈ inNeighborFinset G v, IndepFun (m u) (n u) P)
    (hR_indep : iIndepFun (fun u ω ↦
      (‖net.g u v‖ * Real.sqrt (β u * net.P u)) • m u ω + n u ω) P) :
    let Rsum : Ω → EuclideanSpace ℝ (Fin dHidden) := fun ω ↦
      ∑ u ∈ inNeighborFinset G v, (‖net.g u v‖ * Real.sqrt (α u * net.P u))⁻¹ •
        (orthoReceivedFirstMean gnn net α u v x +
          (‖net.g u v‖ * Real.sqrt (β u * net.P u)) • m u ω + n u ω)
    (∫ ω, Rsum ω ∂P) = ∑ u ∈ inNeighborFinset G v, gnn.fM1Norm (x u) (gnn.edgeFeat v u) ∧
    TauCeti.covMatrix (P.map Rsum) =
      (∑ u ∈ inNeighborFinset G v, (orthoLinkSNR net α β u v)⁻¹) •
        (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ) ∧
    TauCeti.covMatrix (P.map Rsum) =
      (orthoAggSNR net α β v)⁻¹ • (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ) := by
  intro Rsum
  have hlaw := hasLaw_orthoPostProcessSum gnn net x hα hβ hm_law hn_law hmn_indep hR_indep
  have hnonneg : 0 ≤ (orthoAggSNR net α β v)⁻¹ := by
    rw [orthoAggSNR_def, inv_inv]
    exact Finset.sum_nonneg fun u hu ↦ inv_nonneg.mpr
      (orthoLinkSNR_pos net ((mem_inNeighborFinset G v u).mp hu) (hα u hu) (hβ u hu)).le
  have hpsd : ((orthoAggSNR net α β v)⁻¹ •
      (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ)).PosSemidef := Matrix.PosSemidef.one.smul hnonneg
  have hcov : TauCeti.covMatrix (P.map Rsum) =
      (orthoAggSNR net α β v)⁻¹ • (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ) := by
    rw [hlaw.map_eq, TauCeti.Probability.covMatrix_multivariateGaussian _ hpsd]
  refine ⟨TauCeti.Probability.integral_of_hasLaw_multivariateGaussian hlaw, ?_, hcov⟩
  rwa [orthoAggSNR_def, inv_inv] at hcov

end TheoremTwoAndPostProcess

/-! ### 3. Optimal Orthogonal Solution and SNR-Privacy Trade-off (`(27)-(29)`) -/

section OptimalOrthogonal

variable {V : Type*} {G : Digraph V}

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

/-- Optimal orthogonal signal power fraction $\alpha_{uv}$ (`Section 6.2`, `(27)`). -/
def orthoOptimalAlpha (net : WirelessNetwork G) (v u : V) : ℝ :=
  if net.εStar v ≤ orthoThresholdZero net u v then
    net.εStar v ^ 2 * (net.σSq v + receivedPower net u v) /
      (receivedPower net u v * (8 * Real.log (1.25 / net.δ) + net.εStar v ^ 2))
  else
    1

lemma orthoOptimalAlpha_def (net : WirelessNetwork G) (v u : V) :
    orthoOptimalAlpha net v u = if net.εStar v ≤ orthoThresholdZero net u v then
      net.εStar v ^ 2 * (net.σSq v + receivedPower net u v) /
        (receivedPower net u v * (8 * Real.log (1.25 / net.δ) + net.εStar v ^ 2)) else 1 := by rfl

/-- Optimal orthogonal artificial-noise power fraction $\beta_{uv} = 1 - \alpha_{uv}$
(`Section 6.2`, `(28)`). -/
def orthoOptimalBeta (net : WirelessNetwork G) (v u : V) : ℝ := 1 - orthoOptimalAlpha net v u

lemma orthoOptimalBeta_def (net : WirelessNetwork G) (v u : V) :
    orthoOptimalBeta net v u = 1 - orthoOptimalAlpha net v u := by rfl

/-- Maximum achievable per-link orthogonal SNR $\hat{\rho}_{uv}^{\max}$ (`main.tex:616-621`). -/
def orthoOptimalLinkSNR (net : WirelessNetwork G) (v u : V) : ℝ :=
  if net.εStar v ≤ orthoThresholdZero net u v then net.εStar v ^ 2 / (8 * Real.log (1.25 / net.δ))
  else receivedPower net u v / net.σSq v

lemma orthoOptimalLinkSNR_def (net : WirelessNetwork G) (v u : V) :
    orthoOptimalLinkSNR net v u = if net.εStar v ≤ orthoThresholdZero net u v
      then net.εStar v ^ 2 / (8 * Real.log (1.25 / net.δ))
      else receivedPower net u v / net.σSq v := by rfl

/-- Per-link orthogonal SNR-privacy trade-off function $\hat{\rho}_{uv}^{\max}(\epsilon_v)$
(`main.tex:637-644`). -/
def orthoOptimalLinkSNRFn (net : WirelessNetwork G) (v u : V) (ε : ℝ) : ℝ :=
  if ε ≤ orthoThresholdZero net u v then ε ^ 2 / (8 * Real.log (1.25 / net.δ))
  else receivedPower net u v / net.σSq v

lemma orthoOptimalLinkSNRFn_def (net : WirelessNetwork G) (v u : V) (ε : ℝ) :
    orthoOptimalLinkSNRFn net v u ε = if ε ≤ orthoThresholdZero net u v then
      ε ^ 2 / (8 * Real.log (1.25 / net.δ)) else receivedPower net u v / net.σSq v := by rfl

lemma orthoOptimalLinkSNRFn_eq_min (net : WirelessNetwork G) (v u : V) {ε : ℝ} (hε : 0 ≤ ε) :
    orthoOptimalLinkSNRFn net v u ε =
      min (receivedPower net u v / net.σSq v) (ε ^ 2 / (8 * Real.log (1.25 / net.δ))) := by
  have hL : 0 < 8 * Real.log (1.25 / net.δ) := eight_log_pos_ortho net
  have hσ : 0 < net.σSq v := net.hσ v
  rw [orthoOptimalLinkSNRFn_def]
  split_ifs with hle
  · have hsq := pow_le_pow_left₀ hε hle 2
    rw [orthoThresholdZero_sq, le_div_iff₀ hσ] at hsq
    have hcmp : ε ^ 2 / (8 * Real.log (1.25 / net.δ)) ≤ receivedPower net u v / net.σSq v := by
      rw [div_le_div_iff₀ hL hσ]; linarith
    exact (min_eq_right hcmp).symm
  · have hsq := pow_lt_pow_left₀ (lt_of_not_ge hle) (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
    rw [orthoThresholdZero_sq, div_lt_iff₀ hσ] at hsq
    have hcmp : receivedPower net u v / net.σSq v ≤ ε ^ 2 / (8 * Real.log (1.25 / net.δ)) := by
      rw [div_le_div_iff₀ hσ hL]; linarith
    exact (min_eq_left hcmp).symm

lemma orthoOptimalLinkSNR_eq_min (net : WirelessNetwork G) (v u : V) :
    orthoOptimalLinkSNR net v u = min (receivedPower net u v / net.σSq v)
      (net.εStar v ^ 2 / (8 * Real.log (1.25 / net.δ))) := by
  rw [orthoOptimalLinkSNR_def, ← orthoOptimalLinkSNRFn_def]
  exact orthoOptimalLinkSNRFn_eq_min net v u (net.hε v).le

lemma orthoOptimalLinkSNR_pos (net : WirelessNetwork G) {v u : V} (huv : G.Adj u v) :
    0 < orthoOptimalLinkSNR net v u := by
  rw [orthoOptimalLinkSNR_eq_min]
  exact lt_min (div_pos (receivedPower_pos net huv) (net.hσ v))
    (div_pos (sq_pos_of_pos (net.hε v)) (eight_log_pos_ortho net))

private lemma orthoOptimalLinkSNRFn_inv_nonneg (net : WirelessNetwork G) (v u : V)
    {ε : ℝ} (hε : 0 ≤ ε) : 0 ≤ (orthoOptimalLinkSNRFn net v u ε)⁻¹ := by
  rw [inv_nonneg, orthoOptimalLinkSNRFn_eq_min net v u hε]
  exact le_min (div_nonneg (receivedPower_nonneg net u v) (net.hσ v).le)
    (div_nonneg (sq_nonneg _) (eight_log_pos_ortho net).le)

end OptimalOrthogonal

section OptimalOrthogonalAgg

variable {V : Type*} [Fintype V] {G : Digraph V} [DecidableRel G.Adj]

/-- Maximum achievable aggregate orthogonal SNR $\hat{\rho}_v^{\max}$ (`main.tex:624`). -/
def orthoOptimalAggSNR (net : WirelessNetwork G) (v : V) : ℝ :=
  (∑ u ∈ inNeighborFinset G v, (orthoOptimalLinkSNR net v u)⁻¹)⁻¹

lemma orthoOptimalAggSNR_def (net : WirelessNetwork G) (v : V) :
    orthoOptimalAggSNR net v =
      (∑ u ∈ inNeighborFinset G v, (orthoOptimalLinkSNR net v u)⁻¹)⁻¹ := by rfl

/-- Aggregate orthogonal SNR-privacy trade-off function $\hat{\rho}_v^{\max}(\epsilon_v)$
(`(29)`, `main.tex:631`). -/
def orthoTradeoffFn (net : WirelessNetwork G) (v : V) (ε : ℝ) : ℝ :=
  (∑ u ∈ inNeighborFinset G v, (orthoOptimalLinkSNRFn net v u ε)⁻¹)⁻¹

lemma orthoTradeoffFn_def (net : WirelessNetwork G) (v : V) (ε : ℝ) :
    orthoTradeoffFn net v ε =
      (∑ u ∈ inNeighborFinset G v, (orthoOptimalLinkSNRFn net v u ε)⁻¹)⁻¹ := by rfl

lemma orthoTradeoffFn_at_εStar (net : WirelessNetwork G) (v : V) :
    orthoTradeoffFn net v (net.εStar v) = orthoOptimalAggSNR net v := by
  simp [orthoTradeoffFn_def, orthoOptimalAggSNR_def, orthoOptimalLinkSNR_def,
    orthoOptimalLinkSNRFn_def]

/-- Continuity of the orthogonal SNR-privacy trade-off function on $(0, \infty)$. -/
theorem continuousOn_orthoTradeoffFn (net : WirelessNetwork G) (v : V) :
    ContinuousOn (orthoTradeoffFn net v) (Set.Ioi 0) := by
  classical
  by_cases hv : (inNeighborFinset G v).Nonempty
  · have hL : 0 < 8 * Real.log (1.25 / net.δ) := eight_log_pos_ortho net
    have hlink_cont : ∀ u ∈ inNeighborFinset G v,
        ContinuousOn (fun ε ↦ (orthoOptimalLinkSNRFn net v u ε)⁻¹) (Set.Ioi 0) := fun u hu ↦ by
      have hmin_cont : ContinuousOn (fun ε ↦ min (receivedPower net u v / net.σSq v)
          (ε ^ 2 / (8 * Real.log (1.25 / net.δ)))) (Set.Ioi 0) :=
        (continuous_const.min ((continuous_pow 2).div_const _)).continuousOn
      have heq : Set.EqOn (orthoOptimalLinkSNRFn net v u) (fun ε ↦
          min (receivedPower net u v / net.σSq v) (ε ^ 2 / (8 * Real.log (1.25 / net.δ))))
          (Set.Ioi 0) := fun _ hε ↦ orthoOptimalLinkSNRFn_eq_min net v u hε.le
      refine (hmin_cont.congr heq).inv₀ fun ε hε ↦ ?_
      rw [orthoOptimalLinkSNRFn_eq_min net v u hε.le]
      exact (lt_min (div_pos (receivedPower_pos net ((mem_inNeighborFinset G v u).mp hu))
        (net.hσ v)) (div_pos (sq_pos_of_pos hε) hL)).ne'
    have hsum_cont : ContinuousOn
        (fun ε ↦ ∑ u ∈ inNeighborFinset G v, (orthoOptimalLinkSNRFn net v u ε)⁻¹) (Set.Ioi 0) := by
      have : ∀ s : Finset V, (∀ u ∈ s, ContinuousOn
          (fun ε ↦ (orthoOptimalLinkSNRFn net v u ε)⁻¹) (Set.Ioi 0)) →
          ContinuousOn (fun ε ↦ ∑ u ∈ s, (orthoOptimalLinkSNRFn net v u ε)⁻¹) (Set.Ioi 0) := by
        intro s hs; induction s using Finset.induction_on with
        | empty => exact continuousOn_const.congr fun _ _ ↦ Finset.sum_empty
        | @insert a s ha ih =>
          exact ((hs a (Finset.mem_insert_self _ _)).add
            (ih fun u hu ↦ hs u (Finset.mem_insert_of_mem hu))).congr
            fun _ _ ↦ Finset.sum_insert ha
      exact this _ hlink_cont
    have hinv_cont := hsum_cont.inv₀ fun ε hε ↦ ne_of_gt (Finset.sum_pos (fun u hu ↦ by
      rw [inv_pos, orthoOptimalLinkSNRFn_eq_min net v u hε.le]
      exact lt_min (div_pos (receivedPower_pos net ((mem_inNeighborFinset G v u).mp hu)) (net.hσ v))
        (div_pos (sq_pos_of_pos hε) hL)) hv)
    exact hinv_cont.congr fun ε _ ↦ orthoTradeoffFn_def net v ε
  · rw [Finset.not_nonempty_iff_eq_empty] at hv
    exact (continuousOn_const (c := (0 : ℝ))).congr fun ε _ ↦ by simp [orthoTradeoffFn_def, hv]

/-- Monotonicity of the orthogonal SNR-privacy trade-off function on $[0, \infty)$. -/
theorem monotoneOn_orthoTradeoffFn (net : WirelessNetwork G) (v : V) :
    MonotoneOn (orthoTradeoffFn net v) (Set.Ici 0) := by
  by_cases hv : (inNeighborFinset G v).Nonempty
  · have hL : 0 < 8 * Real.log (1.25 / net.δ) := eight_log_pos_ortho net
    intro ε₁ hε₁ ε₂ hε₂ hle
    rcases eq_or_lt_of_le hε₁ with rfl | hε₁_pos
    · have h0 : orthoTradeoffFn net v 0 = 0 := by
        rw [orthoTradeoffFn_def, Finset.sum_eq_zero (fun u _ ↦ ?_), inv_zero]
        rw [orthoOptimalLinkSNRFn_eq_min net v u le_rfl]
        norm_num [min_eq_right (div_nonneg (receivedPower_nonneg net u v) (net.hσ v).le)]
      rw [h0, orthoTradeoffFn_def, inv_nonneg]
      exact Finset.sum_nonneg fun u _ ↦ orthoOptimalLinkSNRFn_inv_nonneg net v u hε₂
    · have hε₂_pos : 0 < ε₂ := lt_of_lt_of_le hε₁_pos hle
      have hterm : ∀ u ∈ inNeighborFinset G v, (orthoOptimalLinkSNRFn net v u ε₂)⁻¹ ≤
          (orthoOptimalLinkSNRFn net v u ε₁)⁻¹ := fun u hu ↦ by
        rw [orthoOptimalLinkSNRFn_eq_min net v u hε₁_pos.le,
          orthoOptimalLinkSNRFn_eq_min net v u hε₂_pos.le]
        exact inv_anti₀ (lt_min (div_pos (receivedPower_pos net ((mem_inNeighborFinset G v u).mp
          hu)) (net.hσ v)) (div_pos (sq_pos_of_pos hε₁_pos) hL)) (min_le_min le_rfl
            (div_le_div_of_nonneg_right (pow_le_pow_left₀ hε₁_pos.le hle 2) hL.le))
      have hsum_pos : 0 < ∑ u ∈ inNeighborFinset G v, (orthoOptimalLinkSNRFn net v u ε₂)⁻¹ :=
        Finset.sum_pos (fun u hu ↦ by
          rw [inv_pos, orthoOptimalLinkSNRFn_eq_min net v u hε₂_pos.le]
          exact lt_min (div_pos (receivedPower_pos net ((mem_inNeighborFinset G v u).mp hu))
            (net.hσ v)) (div_pos (sq_pos_of_pos hε₂_pos) hL)) hv
      rw [orthoTradeoffFn_def, orthoTradeoffFn_def]
      exact inv_anti₀ hsum_pos (Finset.sum_le_sum hterm)
  · rw [Finset.not_nonempty_iff_eq_empty] at hv
    intro ε₁ _ ε₂ _ _; simp [orthoTradeoffFn_def, hv]

/-- Per-link SNR achieved by `(orthoOptimalAlpha, orthoOptimalBeta)` equals
`orthoOptimalLinkSNR`. -/
theorem orthoLinkSNR_optimal_eq (net : WirelessNetwork G) {v u : V}
    (hu : u ∈ inNeighborFinset G v) :
    orthoLinkSNR net (orthoOptimalAlpha net v) (orthoOptimalBeta net v) u v =
      orthoOptimalLinkSNR net v u := by
  have hP := receivedPower_pos net ((mem_inNeighborFinset G v u).mp hu)
  have hσ := net.hσ v
  have hε := net.hε v
  let L : ℝ := 8 * Real.log (1.25 / net.δ)
  have hL : 0 < L := eight_log_pos_ortho net
  rw [orthoOptimalLinkSNR_def]
  by_cases hle : net.εStar v ≤ orthoThresholdZero net u v
  · simp only [hle, ↓reduceIte]
    have hα_eq : orthoOptimalAlpha net v u = net.εStar v ^ 2 * (net.σSq v + receivedPower net u v) /
        (receivedPower net u v * (L + net.εStar v ^ 2)) := by
      rw [orthoOptimalAlpha_def]; simp only [hle, ↓reduceIte, L]
    have hβ_eq : orthoOptimalBeta net v u = 1 - orthoOptimalAlpha net v u :=
      orthoOptimalBeta_def net v u
    have hden2 : L + net.εStar v ^ 2 ≠ 0 := (add_pos hL (sq_pos_of_pos hε)).ne'
    have hnum : net.σSq v + receivedPower net u v ≠ 0 := (add_pos hσ hP).ne'
    have hvar : orthoLinkNoiseVariance net (orthoOptimalBeta net v) u v =
        (net.σSq v + receivedPower net u v) * L / (L + net.εStar v ^ 2) := by
      rw [orthoLinkNoiseVariance_def, hβ_eq, hα_eq]; field_simp [hP.ne', hden2]; ring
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
  exact congrArg (·⁻¹) (Finset.sum_congr rfl fun u hu ↦ by rw [orthoLinkSNR_optimal_eq net hu])

/-- Feasibility of the closed-form optimal orthogonal power allocation `(27)-(28)`. -/
theorem orthoFeasible_optimal (net : WirelessNetwork G) (v : V) :
    OrthoFeasible net v (orthoOptimalAlpha net v) (orthoOptimalBeta net v) := by
  intro u hu
  have hP := receivedPower_pos net ((mem_inNeighborFinset G v u).mp hu)
  have hσ := net.hσ v
  have hε := net.hε v
  have hL : 0 < 8 * Real.log (1.25 / net.δ) := eight_log_pos_ortho net
  by_cases hle : net.εStar v ≤ orthoThresholdZero net u v
  · have hα_eq : orthoOptimalAlpha net v u =
        net.εStar v ^ 2 * (net.σSq v + receivedPower net u v) /
          (receivedPower net u v * (8 * Real.log (1.25 / net.δ) + net.εStar v ^ 2)) := by
      rw [orthoOptimalAlpha_def]; simp only [hle, ↓reduceIte]
    have hβ_eq := orthoOptimalBeta_def net v u
    have hdenom : 0 < receivedPower net u v * (8 * Real.log (1.25 / net.δ) + net.εStar v ^ 2) :=
      mul_pos hP (add_pos hL (sq_pos_of_pos hε))
    have hα_pos : 0 < orthoOptimalAlpha net v u := by
      rw [hα_eq]; exact div_pos (mul_pos (sq_pos_of_pos hε) (add_pos hσ hP)) hdenom
    have hsq := pow_le_pow_left₀ hε.le hle 2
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
    have hβ_eq : orthoOptimalBeta net v u = 0 := by
      rw [orthoOptimalBeta_def, hα_eq, sub_self]
    have hsq := pow_lt_pow_left₀ (lt_of_not_ge hle) (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
    rw [orthoThresholdZero_sq, div_lt_iff₀ hσ] at hsq
    have hsnr : orthoLinkSNR net (orthoOptimalAlpha net v) (orthoOptimalBeta net v) u v =
        receivedPower net u v / net.σSq v := by
      rw [orthoLinkSNR_optimal_eq net hu, orthoOptimalLinkSNR_def]; simp only [hle, ↓reduceIte]
    have hα0 : 0 ≤ orthoOptimalAlpha net v u := by rw [hα_eq]; exact zero_le_one
    have hβ0 : 0 ≤ orthoOptimalBeta net v u := by rw [hβ_eq]
    have hpb_sq : orthoPrivacyBudget net (orthoOptimalAlpha net v)
        (orthoOptimalBeta net v) u v ^ 2 ≤ net.εStar v ^ 2 := by
      rw [orthoPrivacyBudget_sq net hα0 hβ0, hsnr, mul_div_assoc', div_le_iff₀ hσ]; linarith
    have hpb0 := orthoPrivacyBudget_nonneg net (orthoOptimalBeta net v) v hα0
    refine ⟨?_, ?_, ?_, ?_, by nlinarith⟩ <;> simp [hα_eq, hβ_eq]

/-- Per-link SNR upper bound for any feasible $(\alpha_{uv}, \beta_{uv})$. -/
theorem orthoLinkSNR_le_optimal (net : WirelessNetwork G) {α β : V → ℝ} {v u : V}
    (hu : u ∈ inNeighborFinset G v) (hα0 : 0 < α u) (hα1 : α u ≤ 1) (hβ0 : 0 ≤ β u)
    (hpriv : orthoPrivacyBudget net α β u v ≤ net.εStar v) :
    orthoLinkSNR net α β u v ≤ orthoOptimalLinkSNR net v u := by
  have huv : G.Adj u v := (mem_inNeighborFinset G v u).mp hu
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
    (hv : (inNeighborFinset G v).Nonempty) (α β : V → ℝ) (hfeas : OrthoFeasible net v α β) :
    orthoAggSNR net α β v ≤ orthoOptimalAggSNR net v := by
  have hterm : ∀ u ∈ inNeighborFinset G v,
      (orthoOptimalLinkSNR net v u)⁻¹ ≤ (orthoLinkSNR net α β u v)⁻¹ := fun u hu ↦ by
    obtain ⟨hα0, hα1, hβ0, _, hpriv⟩ := hfeas u hu
    exact inv_anti₀ (orthoLinkSNR_pos net ((mem_inNeighborFinset G v u).mp hu) hα0 hβ0)
      (orthoLinkSNR_le_optimal net hu hα0 hα1 hβ0 hpriv)
  have hsum_pos : 0 < ∑ u ∈ inNeighborFinset G v, (orthoOptimalLinkSNR net v u)⁻¹ :=
    Finset.sum_pos (fun u hu ↦ inv_pos.mpr
      (orthoOptimalLinkSNR_pos net ((mem_inNeighborFinset G v u).mp hu))) hv
  rw [orthoAggSNR_def, orthoOptimalAggSNR_def]
  exact inv_anti₀ hsum_pos (Finset.sum_le_sum hterm)

end OptimalOrthogonalAgg

/-! ### 4. AirComp Advantage Theorem and Degree-1 Characterization (`Section 6.2`) -/

section AircompComparison

variable {V : Type*} [Fintype V] {G : Digraph V} [DecidableRel G.Adj]

/-- Exact characterization of `optimalAircompSNR` as
$\min\bigl(\min_{u \in N(v)} |g_{uv}|^2 P_u / \sigma_v^2,\; {\varepsilon_v^*}^2 /
(8 \ln(1.25/\delta))\bigr)$. -/
theorem optimalAircompSNR_eq_min (net : WirelessNetwork G) (v : V)
    (hv : (inNeighborFinset G v).Nonempty) :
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
  have hle : optimalAircompSNR net v hv ≤ min (minNeighborPower net v hv / net.σSq v)
      (net.εStar v ^ 2 / (8 * Real.log (1.25 / net.δ))) := by
    rw [← aircompSNR_optimal_eq net v hv]
    exact le_min (aircompSNR_le_powerBound net v hv _ _ hopt_feas)
      (aircompSNR_le_privacyBound net v hv _ _ hopt_feas)
  have hge : min (minNeighborPower net v hv / net.σSq v)
      (net.εStar v ^ 2 / (8 * Real.log (1.25 / net.δ))) ≤ optimalAircompSNR net v hv := by
    let β : V → ℝ := fun _ ↦ 0
    have hvar : aircompNoiseVariance net β v = net.σSq v := by simp [aircompNoiseVariance_def, β]
    have hpb0 : ∀ C, 0 ≤ C → 0 ≤ aircompPrivacyBudget net C β v := fun C hC ↦ by
      rw [aircompPrivacyBudget_def]
      exact mul_nonneg (div_nonneg (mul_nonneg zero_le_two hC) (Real.sqrt_nonneg _))
        (privacyLogFactor_pos net.hδ_pos net.hδ_le).le
    by_cases hcmp :
        minNeighborPower net v hv / net.σSq v ≤ net.εStar v ^ 2 / (8 * Real.log (1.25 / net.δ))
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
        exact (mul_le_mul_of_nonneg_left hcmp hL.le).trans_eq (mul_div_cancel₀ _ hL.ne')
      have href : AircompReformulatedFeasible net v hv C β := by
        refine ⟨hC_pos, le_rfl, fun u hu ↦ ⟨le_rfl, ?_⟩,
          by nlinarith [hpb0 C hC_pos.le, hε]⟩
        have hu_pos := receivedPower_pos net ((mem_inNeighborFinset G v u).mp hu)
        rw [sub_nonneg, hC_sq, div_le_one hu_pos]; exact minNeighborPower_le net hv hu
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
      have hpb_sq : aircompPrivacyBudget net C β v ^ 2 = net.εStar v ^ 2 := by
        rw [aircompPrivacyBudget_def, mul_pow, div_pow, mul_pow,
          Real.sq_sqrt (aircompNoiseVariance_pos net (fun _ _ ↦ le_rfl)).le, hvar, hC_sq,
          show 2 ^ 2 * (net.εStar v ^ 2 * net.σSq v / (8 * Real.log (1.25 / net.δ))) /
            net.σSq v * privacyLogFactor net.δ ^ 2 =
            (4 * privacyLogFactor net.δ ^ 2) / (8 * Real.log (1.25 / net.δ)) *
              (net.εStar v ^ 2 * net.σSq v / net.σSq v) by ring,
          four_privacyLogFactor_sq_ortho, div_self hL.ne', one_mul,
          mul_div_cancel_right₀ _ hσ.ne']
      have href : AircompReformulatedFeasible net v hv C β := by
        refine ⟨hC_pos, by rw [← Real.sqrt_sq hC_pos.le]; exact Real.sqrt_le_sqrt hCsq_lt_M.le,
          fun u hu ↦ ⟨le_rfl, ?_⟩, by nlinarith [hpb0 C hC_pos.le, hε]⟩
        rw [sub_nonneg, div_le_one (receivedPower_pos net ((mem_inNeighborFinset G v u).mp hu))]
        exact hCsq_lt_M.le.trans (minNeighborPower_le net hv hu)
      obtain ⟨α, hfeas⟩ := (aircompFeasible_iff_reformulated net v hv C β).mpr href
      have hsnr := aircompSNR_le_optimal net v hv C α β hfeas
      rw [aircompSNR_def, hvar, hC_sq] at hsnr
      have hsimp : net.εStar v ^ 2 * net.σSq v / (8 * Real.log (1.25 / net.δ)) / net.σSq v =
          net.εStar v ^ 2 / (8 * Real.log (1.25 / net.δ)) := by field_simp [hσ.ne', hL.ne']
      rwa [hsimp] at hsnr
  exact le_antisymm hle hge

private lemma exists_neighbor_orthoLinkSNRFn_eq_min (net : WirelessNetwork G) (v : V)
    (hv : (inNeighborFinset G v).Nonempty) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ u₀ ∈ inNeighborFinset G v, orthoOptimalLinkSNRFn net v u₀ ε =
      min (minNeighborPower net v hv / net.σSq v) (ε ^ 2 / (8 * Real.log (1.25 / net.δ))) := by
  obtain ⟨u₀, hu₀, hmin⟩ :=
    (inNeighborFinset G v).exists_mem_eq_inf' hv (fun u ↦ receivedPower net u v)
  refine ⟨u₀, hu₀, ?_⟩
  rw [orthoOptimalLinkSNRFn_eq_min net v u₀ hε, minNeighborPower_def, ← hmin]

/-- Trade-off function comparison for general $\epsilon > 0$ when $|N(v)| \ge 1$. -/
theorem orthoTradeoffFn_le_min (net : WirelessNetwork G) (v : V)
    (hv : (inNeighborFinset G v).Nonempty) {ε : ℝ} (hε : 0 < ε) :
    orthoTradeoffFn net v ε ≤
      min (minNeighborPower net v hv / net.σSq v) (ε ^ 2 / (8 * Real.log (1.25 / net.δ))) := by
  obtain ⟨u₀, hu₀, hu₀_eq⟩ := exists_neighbor_orthoLinkSNRFn_eq_min net v hv hε.le
  have hpos_rhs : 0 < min (minNeighborPower net v hv / net.σSq v)
      (ε ^ 2 / (8 * Real.log (1.25 / net.δ))) :=
    lt_min (div_pos (minNeighborPower_pos net v hv) (net.hσ v))
      (div_pos (sq_pos_of_pos hε) (eight_log_pos_ortho net))
  have hle_sum : (min (minNeighborPower net v hv / net.σSq v)
      (ε ^ 2 / (8 * Real.log (1.25 / net.δ))))⁻¹ ≤
      ∑ u ∈ inNeighborFinset G v, (orthoOptimalLinkSNRFn net v u ε)⁻¹ := by
    rw [← hu₀_eq]
    exact Finset.single_le_sum (f := fun u ↦ (orthoOptimalLinkSNRFn net v u ε)⁻¹)
      (fun u _ ↦ orthoOptimalLinkSNRFn_inv_nonneg net v u hε.le) hu₀
  rw [orthoTradeoffFn_def]
  exact (inv_anti₀ (inv_pos.mpr hpos_rhs) hle_sum).trans_eq (inv_inv _)

/-- Strict trade-off comparison for all $\epsilon > 0$ when $|N(v)| \ge 2$:
$\hat{\rho}_v^{\max}(\epsilon) < \rho_v^{\max}(\epsilon)$. -/
theorem orthoTradeoffFn_lt_min (net : WirelessNetwork G) (v : V)
    (hv : (inNeighborFinset G v).Nonempty) (hcard : 2 ≤ (inNeighborFinset G v).card)
    {ε : ℝ} (hε : 0 < ε) :
    orthoTradeoffFn net v ε <
      min (minNeighborPower net v hv / net.σSq v) (ε ^ 2 / (8 * Real.log (1.25 / net.δ))) := by
  classical
  have hL : 0 < 8 * Real.log (1.25 / net.δ) := eight_log_pos_ortho net
  obtain ⟨u₀, hu₀, hu₀_eq⟩ := exists_neighbor_orthoLinkSNRFn_eq_min net v hv hε.le
  have hpos_rhs : 0 < min (minNeighborPower net v hv / net.σSq v)
      (ε ^ 2 / (8 * Real.log (1.25 / net.δ))) :=
    lt_min (div_pos (minNeighborPower_pos net v hv) (net.hσ v)) (div_pos (sq_pos_of_pos hε) hL)
  obtain ⟨u₁, hu₁_er⟩ : ((inNeighborFinset G v).erase u₀).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hu₀]; omega
  have hu₁ : u₁ ∈ inNeighborFinset G v := (Finset.mem_erase.mp hu₁_er).2
  have hu₁_pos : 0 < (orthoOptimalLinkSNRFn net v u₁ ε)⁻¹ := by
    rw [inv_pos, orthoOptimalLinkSNRFn_eq_min net v u₁ hε.le]
    exact lt_min (div_pos (receivedPower_pos net ((mem_inNeighborFinset G v u₁).mp hu₁))
      (net.hσ v)) (div_pos (sq_pos_of_pos hε) hL)
  have hsum_gt : (min (minNeighborPower net v hv / net.σSq v)
      (ε ^ 2 / (8 * Real.log (1.25 / net.δ))))⁻¹ <
      ∑ u ∈ inNeighborFinset G v, (orthoOptimalLinkSNRFn net v u ε)⁻¹ := by
    rw [← Finset.add_sum_erase _ _ hu₀, ← hu₀_eq]
    have hrest : (orthoOptimalLinkSNRFn net v u₁ ε)⁻¹ ≤
        ∑ u ∈ (inNeighborFinset G v).erase u₀, (orthoOptimalLinkSNRFn net v u ε)⁻¹ :=
      Finset.single_le_sum (f := fun u ↦ (orthoOptimalLinkSNRFn net v u ε)⁻¹)
        (fun u _ ↦ orthoOptimalLinkSNRFn_inv_nonneg net v u hε.le) hu₁_er
    linarith
  rw [orthoTradeoffFn_def]
  exact (inv_strictAnti₀ (inv_pos.mpr hpos_rhs) hsum_gt).trans_eq (inv_inv _)

/-- Piecewise form of `orthoTradeoffFn_lt_min` matching `(21)` for $\epsilon > 0$ when
$|N(v)| \ge 2$. -/
theorem orthoTradeoffFn_lt_piecewise (net : WirelessNetwork G) (v : V)
    (hv : (inNeighborFinset G v).Nonempty) (hcard : 2 ≤ (inNeighborFinset G v).card)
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
  · have hsq := pow_le_pow_left₀ hε.le hle 2
    rw [Real.sq_sqrt (div_nonneg (mul_nonneg hL.le hM.le) hσ.le), le_div_iff₀ hσ] at hsq
    rwa [min_eq_right (by rw [div_le_div_iff₀ hL hσ]; linarith)] at hmin
  · have hsq := pow_lt_pow_left₀ (lt_of_not_ge hle) (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
    rw [Real.sq_sqrt (div_nonneg (mul_nonneg hL.le hM.le) hσ.le), div_lt_iff₀ hσ] at hsq
    rwa [min_eq_left (by rw [div_le_div_iff₀ hσ hL]; linarith)] at hmin

/-- Degree-1 trade-off equality for every $\epsilon > 0$. -/
theorem orthoTradeoffFn_eq_min_of_card_eq_one (net : WirelessNetwork G) (v : V)
    (hv : (inNeighborFinset G v).Nonempty) (hcard : (inNeighborFinset G v).card = 1)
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
    (hv : (inNeighborFinset G v).Nonempty) :
    orthoOptimalAggSNR net v ≤ optimalAircompSNR net v hv := by
  rw [← orthoTradeoffFn_at_εStar, optimalAircompSNR_eq_min]
  exact orthoTradeoffFn_le_min net v hv (net.hε v)

/-- Strict AirComp advantage (`Section 6.2`, `main.tex:648`): whenever node $v$ has at least two
neighbors ($|N(v)| \ge 2$), $\hat{\rho}_v^{\max} < \rho_v^{\max}$. -/
theorem orthoOptimalAggSNR_lt_optimalAircompSNR (net : WirelessNetwork G) (v : V)
    (hv : (inNeighborFinset G v).Nonempty) (hcard : 2 ≤ (inNeighborFinset G v).card) :
    orthoOptimalAggSNR net v < optimalAircompSNR net v hv := by
  rw [← orthoTradeoffFn_at_εStar, optimalAircompSNR_eq_min]
  exact orthoTradeoffFn_lt_min net v hv hcard (net.hε v)

/-- Degree-1 equality: when $|N(v)| = 1$, orthogonal signaling achieves the exact same optimal
SNR as AirComp ($\hat{\rho}_v^{\max} = \rho_v^{\max}$). -/
theorem orthoOptimalAggSNR_eq_optimalAircompSNR_of_card_eq_one (net : WirelessNetwork G) (v : V)
    (hv : (inNeighborFinset G v).Nonempty) (hcard : (inNeighborFinset G v).card = 1) :
    orthoOptimalAggSNR net v = optimalAircompSNR net v hv := by
  rw [← orthoTradeoffFn_at_εStar, optimalAircompSNR_eq_min]
  exact orthoTradeoffFn_eq_min_of_card_eq_one net v hv hcard (net.hε v)

/-- Non-strict trade-off function comparison: for every vertex $v$ with nonempty neighborhood
$N(v)$ and any $\epsilon > 0$, $\hat{\rho}_v^{\max}(\epsilon) \le \rho_v^{\max}(\epsilon)$. -/
theorem orthoTradeoffFn_le_aircompTradeoffFn (net : WirelessNetwork G) (v : V)
    (hv : (inNeighborFinset G v).Nonempty) {ε : ℝ} (hε : 0 < ε) :
    orthoTradeoffFn net v ε ≤ aircompTradeoffFn net v hv ε := by
  rw [aircompTradeoffFn_eq_min net v hv hε.le]
  exact orthoTradeoffFn_le_min net v hv hε

/-- Strict AirComp trade-off advantage (`Section 6.2`, `main.tex:648`): whenever $|N(v)| \ge 2$
and $\epsilon > 0$, $\hat{\rho}_v^{\max}(\epsilon) < \rho_v^{\max}(\epsilon)$. -/
theorem orthoTradeoffFn_lt_aircompTradeoffFn (net : WirelessNetwork G) (v : V)
    (hv : (inNeighborFinset G v).Nonempty) (hcard : 2 ≤ (inNeighborFinset G v).card)
    {ε : ℝ} (hε : 0 < ε) :
    orthoTradeoffFn net v ε < aircompTradeoffFn net v hv ε := by
  rw [aircompTradeoffFn_eq_min net v hv hε.le]
  exact orthoTradeoffFn_lt_min net v hv hcard hε

/-- Degree-1 trade-off equality: when $|N(v)| = 1$ and $\epsilon > 0$,
$\hat{\rho}_v^{\max}(\epsilon) = \rho_v^{\max}(\epsilon)$. -/
theorem orthoTradeoffFn_eq_aircompTradeoffFn_of_card_eq_one (net : WirelessNetwork G) (v : V)
    (hv : (inNeighborFinset G v).Nonempty) (hcard : (inNeighborFinset G v).card = 1)
    {ε : ℝ} (hε : 0 < ε) :
    orthoTradeoffFn net v ε = aircompTradeoffFn net v hv ε := by
  rw [aircompTradeoffFn_eq_min net v hv hε.le]
  exact orthoTradeoffFn_eq_min_of_card_eq_one net v hv hcard hε

/-- Counterexample witness on the 2-node connected graph $K_2$ refuting the unqualified strict
trade-off inequality $\rho_v^{\max}(\epsilon) > \hat{\rho}_v^{\max}(\epsilon)$ at
`main.tex:648` for all $\epsilon > 0$ when $|N(v)| = 1$. -/
theorem exists_card_eq_one_orthoTradeoffFn_eq_aircompTradeoffFn :
    ∃ (G : Digraph (Fin 2)) (_ : DecidableRel G.Adj) (net : WirelessNetwork G)
      (v : Fin 2) (hv : (inNeighborFinset G v).Nonempty),
      (inNeighborFinset G v).card = 1 ∧
      ∀ {ε : ℝ}, 0 < ε → orthoTradeoffFn net v ε = aircompTradeoffFn net v hv ε := by
  let G : Digraph (Fin 2) := simpleGraphToDigraph (⊤ : SimpleGraph (Fin 2))
  let net : WirelessNetwork G :=
    { g := fun _ _ ↦ 1, P := fun _ ↦ 1, σSq := fun _ ↦ 1, εStar := fun _ ↦ 1, δ := 1 / 4
      hP := fun _ ↦ zero_lt_one, hg := fun _ _ _ ↦ one_ne_zero
      hσ := fun _ ↦ zero_lt_one, hε := fun _ ↦ zero_lt_one
      hδ_pos := by norm_num, hδ_le := by norm_num }
  have hv : (inNeighborFinset G 0).Nonempty := ⟨1, by rw [mem_inNeighborFinset]; decide⟩
  have hcard : (inNeighborFinset G 0).card = 1 := by decide
  exact ⟨G, inferInstance, net, 0, hv, hcard, fun hε ↦
    orthoTradeoffFn_eq_aircompTradeoffFn_of_card_eq_one net 0 hv hcard hε⟩

/-- Counterexample witness on the 2-node connected graph $K_2$ refuting the unqualified strict
inequality $\rho_v^{\max} > \hat{\rho}_v^{\max}$ stated at `main.tex:648` when $|N(v)| = 1$. -/
theorem exists_card_eq_one_orthoOptimalAggSNR_eq_optimalAircompSNR :
    ∃ (G : Digraph (Fin 2)) (_ : DecidableRel G.Adj) (net : WirelessNetwork G)
      (v : Fin 2) (hv : (inNeighborFinset G v).Nonempty),
      (inNeighborFinset G v).card = 1 ∧
      orthoOptimalAggSNR net v = optimalAircompSNR net v hv := by
  obtain ⟨G, _, net, v, hv, hcard, hfn⟩ := exists_card_eq_one_orthoTradeoffFn_eq_aircompTradeoffFn
  refine ⟨G, inferInstance, net, v, hv, hcard, ?_⟩
  rw [← orthoTradeoffFn_at_εStar, hfn (net.hε v), aircompTradeoffFn_eq_min net v hv (net.hε v).le,
    optimalAircompSNR_eq_min]

/-- Intended-domain non-vacuity witness on the 3-node complete graph $K_3$: an explicit
non-degenerate wireless GNN network satisfying `OrthoFeasible`, `theorem2_ortho_clientLDP`
($\epsilon_{uv} \le 1$), and strict AirComp SNR advantage
`orthoOptimalAggSNR net 0 < optimalAircompSNR net 0 hv`. -/
theorem exists_intended_ortho_aircomp_advantage :
    ∃ (G : Digraph (Fin 3)) (_ : DecidableRel G.Adj)
      (gnn : WirelessGNN G 2 2 2 2) (net : WirelessNetwork G)
      (hv : (inNeighborFinset G (0 : Fin 3)).Nonempty),
      2 ≤ (inNeighborFinset G (0 : Fin 3)).card ∧
      OrthoFeasible net 0 (orthoOptimalAlpha net 0) (orthoOptimalBeta net 0) ∧
      (∀ u ∈ inNeighborFinset G (0 : Fin 3), ∀ x x' : Fin 3 → EuclideanSpace ℝ (Fin 2),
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
  let G : Digraph (Fin 3) := simpleGraphToDigraph (⊤ : SimpleGraph (Fin 3))
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) 1
  let gnn : WirelessGNN G 2 2 2 2 :=
    { layers := fun _ ↦ { fM := fun h _ ↦ h, fU := fun h a ↦ h + a }
      edgeFeat := fun _ _ ↦ 0, fM1Norm := fun _ _ ↦ e0, hNorm := fun _ _ ↦ by simp [e0] }
  let net : WirelessNetwork G :=
    { g := fun _ _ ↦ 1, P := fun _ ↦ 1, σSq := fun _ ↦ 1, εStar := fun _ ↦ 1 / 2, δ := 1 / 4
      hP := fun _ ↦ zero_lt_one, hg := fun _ _ _ ↦ one_ne_zero
      hσ := fun _ ↦ zero_lt_one, hε := fun _ ↦ by norm_num
      hδ_pos := by norm_num, hδ_le := by norm_num }
  have hv : (inNeighborFinset G 0).Nonempty := ⟨1, by rw [mem_inNeighborFinset]; decide⟩
  have hcard : 2 ≤ (inNeighborFinset G (0 : Fin 3)).card := by decide
  have hfeas := orthoFeasible_optimal net 0
  refine ⟨G, inferInstance, gnn, net, hv, hcard, hfeas, fun u hu x x' hadj ↦ ?_,
    orthoOptimalAggSNR_lt_optimalAircompSNR net 0 hv hcard⟩
  obtain ⟨hα0, _, hβ0, _, hpriv⟩ := hfeas u hu
  exact theorem2_ortho_clientLDP gnn net hu hα0 hβ0 (hpriv.trans (by norm_num [net])) hadj

/-- Intended-domain witness on a genuinely asymmetric directed graph (`1 → 0`, `2 → 0`, no reverse
edges) with heterogeneous link gains, satisfying `OrthoFeasible`, `AircompFeasible`,
`theorem2_ortho_clientLDP`, and strict AirComp advantage `orthoOptimalAggSNR < optimalAircompSNR`.
-/
theorem exists_intended_directed_aircomp_advantage :
    ∃ (G : Digraph (Fin 3)) (_ : DecidableRel G.Adj)
      (gnn : WirelessGNN G 2 2 2 2) (net : WirelessNetwork G)
      (hv : (inNeighborFinset G (0 : Fin 3)).Nonempty),
      G.Adj 1 0 ∧ ¬ G.Adj 0 1 ∧ 2 ≤ (inNeighborFinset G (0 : Fin 3)).card ∧
      OrthoFeasible net 0 (orthoOptimalAlpha net 0) (orthoOptimalBeta net 0) ∧
      AircompFeasible net 0 (optimalAlignedAmp net 0 hv)
        (optimalAlpha net 0 hv) (optimalBeta net 0 hv) ∧
      (∀ u ∈ inNeighborFinset G (0 : Fin 3), ∀ x x' : Fin 3 → EuclideanSpace ℝ (Fin 2),
        ClientAdjacent x x' →
        IsApproxIndistinguishable
          (orthoPrivacyBudget net (orthoOptimalAlpha net 0) (orthoOptimalBeta net 0) u 0) net.δ
          (multivariateGaussian (orthoReceivedFirstMean gnn net (orthoOptimalAlpha net 0) u 0 x)
            (orthoLinkNoiseVariance net (orthoOptimalBeta net 0) u 0 •
              (1 : Matrix (Fin 2) (Fin 2) ℝ)))
          (multivariateGaussian (orthoReceivedFirstMean gnn net (orthoOptimalAlpha net 0) u 0 x')
            (orthoLinkNoiseVariance net (orthoOptimalBeta net 0) u 0 •
              (1 : Matrix (Fin 2) (Fin 2) ℝ)))) ∧
      orthoOptimalAggSNR net 0 < optimalAircompSNR net 0 hv := by
  let G : Digraph (Fin 3) := ⟨fun u v ↦ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 0)⟩
  let _ : DecidableRel G.Adj := fun u v ↦ inferInstanceAs
    (Decidable ((u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 0)))
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) 1
  let gnn : WirelessGNN G 2 2 2 2 :=
    { layers := fun _ ↦ { fM := fun h _ ↦ h, fU := fun h a ↦ h + a }
      edgeFeat := fun _ _ ↦ 0, fM1Norm := fun _ _ ↦ e0, hNorm := fun _ _ ↦ by simp [e0] }
  let net : WirelessNetwork G :=
    { g := fun u _ ↦ ((u.1 + 1 : ℝ) : ℂ), P := fun u ↦ (u.1 + 1 : ℝ)
      σSq := fun _ ↦ 1, εStar := fun _ ↦ 1 / 2, δ := 1 / 4
      hP := fun u ↦ by linarith [Nat.cast_nonneg (α := ℝ) u.1]
      hg := fun u _ _ ↦ Complex.ofReal_ne_zero.mpr (by linarith [Nat.cast_nonneg (α := ℝ) u.1])
      hσ := fun _ ↦ one_pos, hε := fun _ ↦ by norm_num
      hδ_pos := by norm_num, hδ_le := by norm_num }
  have hv : (inNeighborFinset G 0).Nonempty := ⟨1, by rw [mem_inNeighborFinset]; decide⟩
  have hcard : 2 ≤ (inNeighborFinset G (0 : Fin 3)).card := by decide
  have hfeas := orthoFeasible_optimal net 0
  refine ⟨G, inferInstance, gnn, net, hv, Or.inl ⟨rfl, rfl⟩, by decide, hcard, hfeas,
    aircompFeasible_optimal net 0 hv, ?_, orthoOptimalAggSNR_lt_optimalAircompSNR net 0 hv hcard⟩
  intro u hu x x' hadj
  obtain ⟨hα0, _, hβ0, _, hpriv⟩ := hfeas u hu
  exact theorem2_ortho_clientLDP gnn net hu hα0 hβ0 (hpriv.trans (by norm_num [net])) hadj

end AircompComparison

/-! ### 5. Non-AirComp Training Algorithm Forward Pass (`Section 6.3`, `(29)`) -/

section OrthoTraining

variable {V : Type*} [Fintype V] {G : Digraph V} [DecidableRel G.Adj]
  {K dNode dEdge dHidden : ℕ}

/-- Modified neighborhood aggregation forward pass `(29)` (`Section 6.3`) for
privacy-guaranteed GNN training without AirComp. Index `k : Fin K` with `k.1 = 0` represents the
privacy-protected first layer ($k = 1$ in `(29)`), and `k.1 ≠ 0` represents subsequent layers
($k \ge 2$). -/
def orthoTrainingAgg (gnn : WirelessGNN G K dNode dEdge dHidden)
    (embed : EuclideanSpace ℝ (Fin dNode) → EuclideanSpace ℝ (Fin dHidden))
    (net : WirelessNetwork G) (α β : V → ℝ) (v : V) (x : V → EuclideanSpace ℝ (Fin dNode))
    (mNoise nNoise : V → EuclideanSpace ℝ (Fin dHidden)) (k : Fin K) :
    EuclideanSpace ℝ (Fin dHidden) :=
  if k.1 = 0 then
    ∑ u ∈ inNeighborFinset G v, (gnn.fM1Norm (x u) (gnn.edgeFeat v u) +
      Real.sqrt (β u / α u) • mNoise u + (‖net.g u v‖ * Real.sqrt (α u * net.P u))⁻¹ • nNoise u)
  else
    ∑ u ∈ inNeighborFinset G v, ((gnn.layers k).fM (hiddenState gnn embed x k.1 u)
      (gnn.edgeFeat v u) + (Real.sqrt (receivedPower net u v))⁻¹ • nNoise u)

lemma orthoTrainingAgg_first_def (gnn : WirelessGNN G K dNode dEdge dHidden)
    (embed : EuclideanSpace ℝ (Fin dNode) → EuclideanSpace ℝ (Fin dHidden))
    (net : WirelessNetwork G) (α β : V → ℝ) (v : V) (x : V → EuclideanSpace ℝ (Fin dNode))
    (mNoise nNoise : V → EuclideanSpace ℝ (Fin dHidden)) {k : Fin K} (hk : k.1 = 0) :
    orthoTrainingAgg gnn embed net α β v x mNoise nNoise k =
      ∑ u ∈ inNeighborFinset G v, (gnn.fM1Norm (x u) (gnn.edgeFeat v u) +
        Real.sqrt (β u / α u) • mNoise u +
        (‖net.g u v‖ * Real.sqrt (α u * net.P u))⁻¹ • nNoise u) := by
  rw [orthoTrainingAgg.eq_1 gnn]; simp only [hk, ↓reduceIte]

lemma orthoTrainingAgg_succ_def (gnn : WirelessGNN G K dNode dEdge dHidden)
    (embed : EuclideanSpace ℝ (Fin dNode) → EuclideanSpace ℝ (Fin dHidden))
    (net : WirelessNetwork G) (α β : V → ℝ) (v : V) (x : V → EuclideanSpace ℝ (Fin dNode))
    (mNoise nNoise : V → EuclideanSpace ℝ (Fin dHidden)) {k : Fin K} (hk : k.1 ≠ 0) :
    orthoTrainingAgg gnn embed net α β v x mNoise nNoise k =
      ∑ u ∈ inNeighborFinset G v, ((gnn.layers k).fM (hiddenState gnn embed x k.1 u)
        (gnn.edgeFeat v u) + (Real.sqrt (receivedPower net u v))⁻¹ • nNoise u) := by
  rw [orthoTrainingAgg.eq_1 gnn]; simp only [hk, ↓reduceIte]

/-- Exact equality between the first-layer non-AirComp training forward pass `(29)` and the
post-processed received-signal sum `(24)`. -/
theorem orthoTrainingAgg_first_eq_receivedDiv (gnn : WirelessGNN G K dNode dEdge dHidden)
    (embed : EuclideanSpace ℝ (Fin dNode) → EuclideanSpace ℝ (Fin dHidden))
    (net : WirelessNetwork G) {α β : V → ℝ} {v : V}
    (hα : ∀ u ∈ inNeighborFinset G v, 0 < α u) (hβ : ∀ u ∈ inNeighborFinset G v, 0 ≤ β u)
    (x : V → EuclideanSpace ℝ (Fin dNode)) (mNoise nNoise : V → EuclideanSpace ℝ (Fin dHidden))
    {k : Fin K} (hk : k.1 = 0) :
    orthoTrainingAgg gnn embed net α β v x mNoise nNoise k =
      ∑ u ∈ inNeighborFinset G v, (‖net.g u v‖ * Real.sqrt (α u * net.P u))⁻¹ •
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
    (net : WirelessNetwork G) {α β : V → ℝ} {v : V} (x : V → EuclideanSpace ℝ (Fin dNode))
    {m n : V → Ω → EuclideanSpace ℝ (Fin dHidden)} {k : Fin K} (hk : k.1 = 0)
    (hα : ∀ u ∈ inNeighborFinset G v, 0 < α u) (hβ : ∀ u ∈ inNeighborFinset G v, 0 ≤ β u)
    (hm_law : ∀ u ∈ inNeighborFinset G v, HasLaw (m u) (multivariateGaussian 0 1) P)
    (hn_law : ∀ u ∈ inNeighborFinset G v, HasLaw (n u)
      (multivariateGaussian 0 (net.σSq v • (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ))) P)
    (hmn_indep : ∀ u ∈ inNeighborFinset G v, IndepFun (m u) (n u) P)
    (hR_indep : iIndepFun (fun u ω ↦
      (‖net.g u v‖ * Real.sqrt (β u * net.P u)) • m u ω + n u ω) P) :
    let agg : Ω → EuclideanSpace ℝ (Fin dHidden) := fun ω ↦
      orthoTrainingAgg gnn embed net α β v x (fun u ↦ m u ω) (fun u ↦ n u ω) k
    HasLaw agg (multivariateGaussian
      (∑ u ∈ inNeighborFinset G v, gnn.fM1Norm (x u) (gnn.edgeFeat v u))
      ((orthoAggSNR net α β v)⁻¹ • (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ))) P ∧
    TauCeti.covMatrix (P.map agg) =
      (orthoAggSNR net α β v)⁻¹ • (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ) := by
  intro agg
  have heq : agg = fun ω ↦ ∑ u ∈ inNeighborFinset G v,
      (‖net.g u v‖ * Real.sqrt (α u * net.P u))⁻¹ • (orthoReceivedFirstMean gnn net α u v x +
        (‖net.g u v‖ * Real.sqrt (β u * net.P u)) • m u ω + n u ω) := funext fun ω ↦
    orthoTrainingAgg_first_eq_receivedDiv gnn embed net hα hβ x (fun u ↦ m u ω)
      (fun u ↦ n u ω) hk
  have hlaw := hasLaw_orthoPostProcessSum gnn net x hα hβ hm_law hn_law hmn_indep hR_indep
  rw [← heq] at hlaw
  have hpsd : ((orthoAggSNR net α β v)⁻¹ •
      (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ)).PosSemidef := Matrix.PosSemidef.one.smul (by
    rw [orthoAggSNR_def, inv_inv]
    exact Finset.sum_nonneg fun u hu ↦ inv_nonneg.mpr
      (orthoLinkSNR_pos net ((mem_inNeighborFinset G v u).mp hu) (hα u hu) (hβ u hu)).le)
  exact ⟨hlaw, by rw [hlaw.map_eq, TauCeti.Probability.covMatrix_multivariateGaussian _ hpsd]⟩

/-- Subsequent-layer (`k.1 ≠ 0`) recovery identity for `(29)`: dividing the phase-cancelled
orthogonal link reception by $\sqrt{|g_{uv}|^2 P_u}$ equals the `orthoTrainingAgg` forward pass,
with mean `aggMessage gnn embed x k v`. -/
theorem orthoTrainingAgg_succ_eq_receivedDiv (gnn : WirelessGNN G K dNode dEdge dHidden)
    (embed : EuclideanSpace ℝ (Fin dNode) → EuclideanSpace ℝ (Fin dHidden))
    (net : WirelessNetwork G) (α β : V → ℝ) (v : V) (x : V → EuclideanSpace ℝ (Fin dNode))
    (mNoise nNoise : V → EuclideanSpace ℝ (Fin dHidden)) {k : Fin K} (hk : k.1 ≠ 0) :
    orthoTrainingAgg gnn embed net α β v x mNoise nNoise k =
      ∑ u ∈ inNeighborFinset G v, (Real.sqrt (receivedPower net u v))⁻¹ •
        ((‖net.g u v‖ * Real.sqrt (net.P u)) •
          (gnn.layers k).fM (hiddenState gnn embed x k.1 u) (gnn.edgeFeat v u) + nNoise u) := by
  rw [orthoTrainingAgg_succ_def gnn embed net α β v x mNoise nNoise hk]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hprod_pos : 0 < ‖net.g u v‖ * Real.sqrt (net.P u) := mul_pos
    (norm_pos_iff.mpr (net.hg u v ((mem_inNeighborFinset G v u).mp hu)))
    (Real.sqrt_pos.mpr (net.hP u))
  have hsqrt : Real.sqrt (receivedPower net u v) = ‖net.g u v‖ * Real.sqrt (net.P u) := by
    rw [receivedPower_def, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  rw [smul_add, smul_smul, hsqrt, inv_mul_cancel₀ hprod_pos.ne', one_smul]

/-- Exact Gaussian law of the subsequent-layer (`k.1 ≠ 0`) non-AirComp training forward pass
`(29)` under mutually independent link channel noises $\bm{n}_{uv}^{(k)} \sim \mathcal{N}(0,
\sigma_v^2 I_d)$. -/
theorem hasLaw_orthoTrainingAgg_succ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (gnn : WirelessGNN G K dNode dEdge dHidden)
    (embed : EuclideanSpace ℝ (Fin dNode) → EuclideanSpace ℝ (Fin dHidden))
    (net : WirelessNetwork G) (α β : V → ℝ) (v : V) (x : V → EuclideanSpace ℝ (Fin dNode))
    (mNoise : V → EuclideanSpace ℝ (Fin dHidden)) {n : V → Ω → EuclideanSpace ℝ (Fin dHidden)}
    {k : Fin K} (hk : k.1 ≠ 0) (hn_indep : iIndepFun n P)
    (hn_law : ∀ u ∈ inNeighborFinset G v, HasLaw (n u)
      (multivariateGaussian 0 (net.σSq v • (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ))) P) :
    HasLaw (fun ω ↦ orthoTrainingAgg gnn embed net α β v x mNoise (fun u ↦ n u ω) k)
      (multivariateGaussian (aggMessage gnn embed x k v)
        ((∑ u ∈ inNeighborFinset G v, net.σSq v / receivedPower net u v) •
          (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ))) P := by
  let μ : V → EuclideanSpace ℝ (Fin dHidden) := fun u ↦
    (gnn.layers k).fM (hiddenState gnn embed x k.1 u) (gnn.edgeFeat v u)
  let s : V → ℝ := fun u ↦ (Real.sqrt (receivedPower net u v))⁻¹
  let Z : V → Ω → EuclideanSpace ℝ (Fin dHidden) := fun u ω ↦ μ u + s u • n u ω
  have hZ_indep : iIndepFun Z P := hn_indep.comp (fun u z ↦ μ u + s u • z) (fun u ↦ by fun_prop)
  have hZ_law : ∀ u ∈ inNeighborFinset G v, HasLaw (Z u)
      (multivariateGaussian (μ u)
        ((net.σSq v / receivedPower net u v) • (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ))) P := by
    intro u hu
    have hrp : 0 < receivedPower net u v :=
      receivedPower_pos net ((mem_inNeighborFinset G v u).mp hu)
    have hmap := TauCeti.Probability.map_add_smul_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin dHidden)) (Matrix.PosSemidef.one.smul (net.hσ v).le) (μ u) (s u)
    simp only [smul_zero, add_zero] at hmap
    have hcomp := (⟨(by fun_prop : Measurable _).aemeasurable, hmap⟩ :
      HasLaw (fun z : EuclideanSpace ℝ (Fin dHidden) ↦ μ u + s u • z)
        (multivariateGaussian (μ u)
          (s u ^ 2 • (net.σSq v • (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ))))
        (multivariateGaussian 0
          (net.σSq v • (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ)))).fun_comp (hn_law u hu)
    have hcov : s u ^ 2 • (net.σSq v • (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ)) =
        (net.σSq v / receivedPower net u v) • (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ) := by
      rw [smul_smul]; congr 1; dsimp [s]; rw [inv_pow, Real.sq_sqrt hrp.le, div_eq_inv_mul]
    rwa [hcov] at hcomp
  have hZ_psd : ∀ u ∈ inNeighborFinset G v, ((net.σSq v / receivedPower net u v) •
      (1 : Matrix (Fin dHidden) (Fin dHidden) ℝ)).PosSemidef := fun u _ ↦
    Matrix.PosSemidef.one.smul (div_nonneg (net.hσ v).le (receivedPower_nonneg net u v))
  have hsum_law := hZ_indep.hasLaw_finset_sum_multivariateGaussian
    (inNeighborFinset G v) hZ_law hZ_psd
  have hsum_fn : (∑ u ∈ inNeighborFinset G v, Z u) =
      fun ω ↦ orthoTrainingAgg gnn embed net α β v x mNoise (fun u ↦ n u ω) k := funext fun ω ↦ by
    rw [orthoTrainingAgg_succ_def gnn embed net α β v x mNoise (fun u ↦ n u ω) hk]; simp [Z, μ, s]
  rw [hsum_fn, ← Finset.sum_smul, show (∑ u ∈ inNeighborFinset G v, μ u) =
    aggMessage gnn embed x k v from aggMessage_def _ _ _ _ _] at hsum_law
  exact hsum_law

end OrthoTraining

end Papers.arxiv_2208_06963

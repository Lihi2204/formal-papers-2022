module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengyuan Lee, Guanding Yu, Huaiyu Dai,
   "Privacy-Preserving Decentralized Inference with Graph Neural Networks in Wireless Networks",
   arXiv:2208.06963 (v2), https://arxiv.org/abs/2208.06963. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_06963.Defs

/-!
# Optimal AirComp Signaling and Water-Filling Power Allocation

This module formalizes Section 4.2, Appendix B, and Algorithm 1 of Lee, Yu, and Dai,
*Privacy-Preserving Decentralized Inference with Graph Neural Networks in Wireless Networks*
(`arXiv:2208.06963v2`), proved entirely under standard Lean axioms:

1. **Problem Reformulation (`Section 4.2`, `(11)-(13)`)**: Equivalence between the original
   AirComp power-allocation problem (`AircompFeasible`) and its reduced `(C, β)` formulation
   (`AircompReformulatedFeasible`) via $\alpha_{uv} = C_v^2 / (|g_{uv}|^2 P_u)$.
2. **SNR Upper Bounds and Privacy Thresholds (`Section 4.2`, `(15)`)**: Power-limited and
   privacy-limited SNR upper bounds, critical privacy thresholds $\epsilon_v^{(0)}$
   (`epsThresholdZero`) and $\epsilon_v^{(1)}$ (`epsThresholdOne`), positivity, and
   $\epsilon_v^{(1)} \le \epsilon_v^{(0)}$.
3. **Appendix B Characterization (`(14a)-(14c)`)**: Equivalence of
   `phiSet` with SNR-maximizing feasible `(C, β)` pairs when $\epsilon_v^* \le \epsilon_v^{(0)}$,
   and continuity and optimality of the piecewise aligned amplitude `optimalAlignedAmp`.
4. **Water-Filling Alike Algorithm (`Algorithm 1`, `main.tex:406-429`)**: Well-founded recursive
   implementation `waterFillingBeta` and proof of box constraints `(16a)` and sum-noise equality
   `(16b)` on $\epsilon_v^{(1)} \le \epsilon_v^* \le \epsilon_v^{(0)}$.
5. **Closed-Form Optimal Signaling (`(17)-(19)`)**: Closed-form optimal power allocations
   `optimalAlpha`, `optimalBeta`, and maximum achievable SNR `optimalAircompSNR`.

## Main declarations

- `Papers.arxiv_2208_06963.aircompFeasible_iff_reformulated`: equivalence of original and
  reformulated AirComp feasibility.
- `Papers.arxiv_2208_06963.aircompSNR_le_powerBound`,
  `Papers.arxiv_2208_06963.aircompSNR_le_privacyBound`: SNR upper bounds.
- `Papers.arxiv_2208_06963.epsThresholdZero`, `Papers.arxiv_2208_06963.epsThresholdOne`,
  `Papers.arxiv_2208_06963.epsThresholdZero_pos`,
  `Papers.arxiv_2208_06963.epsThresholdOne_pos`,
  `Papers.arxiv_2208_06963.epsThresholdOne_le_epsThresholdZero`: critical privacy thresholds.
- `Papers.arxiv_2208_06963.phiSet`,
  `Papers.arxiv_2208_06963.mem_phiSet_iff_of_le_epsThresholdZero`,
  `Papers.arxiv_2208_06963.optimalAlignedAmp`,
  `Papers.arxiv_2208_06963.optimalAlignedAmpFn`,
  `Papers.arxiv_2208_06963.continuous_optimalAlignedAmpFn`,
  `Papers.arxiv_2208_06963.isGreatest_optimalAlignedAmp`: Appendix B set characterization and
  continuity/optimality of the aligned amplitude $C_v$.
- `Papers.arxiv_2208_06963.betaUpperBound`, `Papers.arxiv_2208_06963.waterFillingBeta`,
  `Papers.arxiv_2208_06963.waterFillingBeta_spec`: Water-Filling Alike Algorithm 1.
- `Papers.arxiv_2208_06963.optimalAlpha`, `Papers.arxiv_2208_06963.optimalBeta`,
  `Papers.arxiv_2208_06963.optimalAircompSNR`,
  `Papers.arxiv_2208_06963.aircompFeasible_optimal`,
  `Papers.arxiv_2208_06963.aircompSNR_optimal_eq`,
  `Papers.arxiv_2208_06963.aircompSNR_le_optimal`: closed-form optimal solution and global
  optimality theorem.

## Source correspondence

From `main.tex` (`arXiv:2208.06963v2`):

- `Section 4.1.2` (`(11)`), `Section 4.2` (`(12)`, `(13)`): `aircompFeasible_iff_reformulated`.
- `Section 4.2` (`main.tex:346-356`, `391`): `aircompSNR_le_powerBound`,
  `aircompSNR_le_privacyBound`, `epsThresholdZero`, `epsThresholdOne`.
- `Section 4.2`, `Appendix B` (`(14a)-(14c)`, `(15)`):
  `phiSet`, `mem_phiSet_iff_of_le_epsThresholdZero`, `optimalAlignedAmp`.
- `Section 4.2` (`(16a)-(16b)`, `Algorithm 1`):
  `betaUpperBound`, `waterFillingBeta`, `waterFillingBeta_spec`.
- `Section 4.2` (`(17)`, `(18)`), `Section 4.3` (`(19)`): `optimalAlpha`, `optimalBeta`,
  `optimalAircompSNR`, `aircompFeasible_optimal`, `aircompSNR_optimal_eq`,
  `aircompSNR_le_optimal`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators

namespace Papers.arxiv_2208_06963

section OptimalSignaling

variable {V : Type*} [Fintype V] {G : Digraph V} [DecidableRel G.Adj]

/-! ### Private Helpers for Power and Privacy Algebra -/

private lemma neighbor_receivedPower_pos (net : WirelessNetwork G) {v u : V}
    (hu : u ∈ inNeighborFinset G v) : 0 < receivedPower net u v := by
  rw [mem_inNeighborFinset] at hu
  exact receivedPower_pos net hu

omit [Fintype V] [DecidableRel G.Adj] in
private lemma eight_log_pos (net : WirelessNetwork G) :
    0 < 8 * Real.log (1.25 / net.δ) := by
  have h1 : 1 < 1.25 / net.δ := (one_lt_div net.hδ_pos).mpr (by linarith [net.hδ_le])
  exact mul_pos (by norm_num) (Real.log_pos h1)

omit [Fintype V] [DecidableRel G.Adj] in
private lemma four_privacyLogFactor_sq (net : WirelessNetwork G) :
    4 * privacyLogFactor net.δ ^ 2 = 8 * Real.log (1.25 / net.δ) := by
  rw [privacyLogFactor_sq net.hδ_pos net.hδ_le]
  ring

private lemma aircompPrivacyBudget_nonneg (net : WirelessNetwork G) {C : ℝ} (hC : 0 ≤ C)
    (β : V → ℝ) (v : V) : 0 ≤ aircompPrivacyBudget net C β v := by
  rw [aircompPrivacyBudget_def]
  exact mul_nonneg (div_nonneg (mul_nonneg zero_le_two hC) (Real.sqrt_nonneg _))
    (privacyLogFactor_pos net.hδ_pos net.hδ_le).le

private lemma aircompPrivacyBudget_sq (net : WirelessNetwork G) (C : ℝ) {β : V → ℝ} {v : V}
    (hβ : ∀ u ∈ inNeighborFinset G v, 0 ≤ β u) :
    aircompPrivacyBudget net C β v ^ 2 =
      8 * Real.log (1.25 / net.δ) * aircompSNR net C β v := by
  have hvar : 0 ≤ aircompNoiseVariance net β v := (aircompNoiseVariance_pos net hβ).le
  rw [aircompPrivacyBudget_def, aircompSNR_def, mul_pow, div_pow, mul_pow, Real.sq_sqrt hvar]
  calc
    2 ^ 2 * C ^ 2 / aircompNoiseVariance net β v * privacyLogFactor net.δ ^ 2
        = (4 * privacyLogFactor net.δ ^ 2) * (C ^ 2 / aircompNoiseVariance net β v) := by ring
    _ = 8 * Real.log (1.25 / net.δ) * (C ^ 2 / aircompNoiseVariance net β v) := by
        rw [four_privacyLogFactor_sq]

private lemma aircompPrivacyBudget_eq_iff_snr_eq (net : WirelessNetwork G) {C : ℝ} (hC : 0 ≤ C)
    {β : V → ℝ} {v : V} (hβ : ∀ u ∈ inNeighborFinset G v, 0 ≤ β u) :
    aircompPrivacyBudget net C β v = net.εStar v ↔
      aircompSNR net C β v = net.εStar v ^ 2 / (8 * Real.log (1.25 / net.δ)) := by
  have hL : 0 < 8 * Real.log (1.25 / net.δ) := eight_log_pos net
  have hpb0 : 0 ≤ aircompPrivacyBudget net C β v := aircompPrivacyBudget_nonneg net hC β v
  have hε0 : 0 ≤ net.εStar v := (net.hε v).le
  constructor
  · intro h
    have hsq : aircompPrivacyBudget net C β v ^ 2 = net.εStar v ^ 2 := by rw [h]
    rw [aircompPrivacyBudget_sq net C hβ] at hsq
    exact (eq_div_iff hL.ne').mpr (by linarith)
  · intro h
    have hsq : aircompPrivacyBudget net C β v ^ 2 = net.εStar v ^ 2 := by
      rw [aircompPrivacyBudget_sq net C hβ, h, mul_div_cancel₀ _ hL.ne']
    nlinarith

/-! ### 1. Problem Reformulation (`Section 4.2`, `(11)-(13)`) -/

/-- Explicit feasibility witness for `(11)` from a feasible `(C, β)` pair of `(13)` via
$\alpha_{uv} = C_v^2 / (|g_{uv}|^2 P_u)$. -/
theorem aircompFeasible_of_reformulated (net : WirelessNetwork G) (v : V)
    (hv : (inNeighborFinset G v).Nonempty) {C : ℝ} {β : V → ℝ}
    (hfeas : AircompReformulatedFeasible net v hv C β) :
    AircompFeasible net v C (fun u ↦ C ^ 2 / receivedPower net u v) β := by
  rcases hfeas with ⟨hC, hCmax, hβ, hpriv⟩
  have hCsq_min : C ^ 2 ≤ minNeighborPower net v hv := by
    have h1 := pow_le_pow_left₀ hC.le hCmax 2
    rwa [Real.sq_sqrt (minNeighborPower_pos net v hv).le] at h1
  refine ⟨hC, ?_, ?_, hpriv⟩
  · intro u hu
    have hP := neighbor_receivedPower_pos net hu
    have hadj : G.Adj u v := (mem_inNeighborFinset G v u).mp hu
    have hg_ne : ‖net.g u v‖ ≠ 0 := norm_ne_zero_iff.mpr (net.hg u v hadj)
    have hPu_ne : net.P u ≠ 0 := (net.hP u).ne'
    have hterm : C ^ 2 / receivedPower net u v * net.P u = (C / ‖net.g u v‖) ^ 2 := by
      rw [receivedPower_def]
      field_simp [hg_ne, hPu_ne]
    rw [hterm, Real.sqrt_sq (div_nonneg hC.le (norm_nonneg _)), mul_div_cancel₀ _ hg_ne]
  · intro u hu
    have hP := neighbor_receivedPower_pos net hu
    have hα_pos : 0 < C ^ 2 / receivedPower net u v := div_pos (sq_pos_of_pos hC) hP
    have hCsq_le : C ^ 2 ≤ receivedPower net u v :=
      hCsq_min.trans (minNeighborPower_le net hv hu)
    have hα_le : C ^ 2 / receivedPower net u v ≤ 1 := (div_le_one hP).mpr hCsq_le
    exact ⟨hα_pos, hα_le, (hβ u hu).1, (hβ u hu).2⟩

/-- Equivalence between the original AirComp signal-design constraints (`(11)`) and the
reformulated `(C, β)` constraints (`(12)-(13)`). -/
theorem aircompFeasible_iff_reformulated (net : WirelessNetwork G) (v : V)
    (hv : (inNeighborFinset G v).Nonempty) (C : ℝ) (β : V → ℝ) :
    (∃ α, AircompFeasible net v C α β) ↔ AircompReformulatedFeasible net v hv C β := by
  constructor
  · rintro ⟨α, hC, halign, hbounds, hpriv⟩
    have hα_eq : ∀ u ∈ inNeighborFinset G v, α u = C ^ 2 / receivedPower net u v := by
      intro u hu
      have hP := neighbor_receivedPower_pos net hu
      have hα0 : 0 ≤ α u := (hbounds u hu).1.le
      have halign_u := halign u hu
      have hsq : C ^ 2 = α u * receivedPower net u v := by
        calc
          C ^ 2 = (‖net.g u v‖ * Real.sqrt (α u * net.P u)) ^ 2 := by rw [halign_u]
          _ = ‖net.g u v‖ ^ 2 * Real.sqrt (α u * net.P u) ^ 2 := by ring
          _ = ‖net.g u v‖ ^ 2 * (α u * net.P u) := by
              rw [Real.sq_sqrt (mul_nonneg hα0 (net.hP u).le)]
          _ = α u * receivedPower net u v := by rw [receivedPower_def]; ring
      exact eq_div_of_mul_eq hP.ne' hsq.symm
    have hCsq_min : C ^ 2 ≤ minNeighborPower net v hv := by
      rw [minNeighborPower_def, Finset.le_inf'_iff]
      intro u hu
      have hP := neighbor_receivedPower_pos net hu
      have hα1 : α u ≤ 1 := (hbounds u hu).2.1
      rw [hα_eq u hu, div_le_one hP] at hα1
      exact hα1
    have hCmax : C ≤ Real.sqrt (minNeighborPower net v hv) := by
      rw [← Real.sqrt_sq hC.le]
      exact Real.sqrt_le_sqrt hCsq_min
    refine ⟨hC, hCmax, ?_, hpriv⟩
    intro u hu
    have hb := hbounds u hu
    refine ⟨hb.2.2.1, ?_⟩
    rw [← hα_eq u hu]
    exact hb.2.2.2
  · intro hfeas
    exact ⟨fun u ↦ C ^ 2 / receivedPower net u v,
      aircompFeasible_of_reformulated net v hv hfeas⟩

/-! ### 2. SNR Upper Bounds and Critical Privacy Thresholds -/

/-- Power-limited SNR upper bound $\rho_v \le \min_{u \in N(v)} |g_{uv}|^2 P_u / \sigma_v^2$. -/
theorem aircompSNR_le_powerBound (net : WirelessNetwork G) (v : V)
    (hv : (inNeighborFinset G v).Nonempty) (C : ℝ) (β : V → ℝ)
    (hfeas : AircompReformulatedFeasible net v hv C β) :
    aircompSNR net C β v ≤ minNeighborPower net v hv / net.σSq v := by
  rcases hfeas with ⟨hC, hCmax, hβ, _⟩
  have hCsq : C ^ 2 ≤ minNeighborPower net v hv := by
    have h1 := pow_le_pow_left₀ hC.le hCmax 2
    rwa [Real.sq_sqrt (minNeighborPower_pos net v hv).le] at h1
  have hvar : net.σSq v ≤ aircompNoiseVariance net β v := by
    rw [aircompNoiseVariance_def]
    have hsum : 0 ≤ ∑ u ∈ inNeighborFinset G v, receivedPower net u v * β u :=
      Finset.sum_nonneg fun u hu ↦ mul_nonneg (receivedPower_nonneg net u v) (hβ u hu).1
    linarith
  rw [aircompSNR_def]
  exact div_le_div₀ (minNeighborPower_pos net v hv).le hCsq (net.hσ v) hvar

/-- Privacy-limited SNR upper bound $\rho_v \le {\varepsilon_v^*}^2 / (8 \ln(1.25 / \delta))$. -/
theorem aircompSNR_le_privacyBound (net : WirelessNetwork G) (v : V)
    (hv : (inNeighborFinset G v).Nonempty) (C : ℝ) (β : V → ℝ)
    (hfeas : AircompReformulatedFeasible net v hv C β) :
    aircompSNR net C β v ≤ net.εStar v ^ 2 / (8 * Real.log (1.25 / net.δ)) := by
  rcases hfeas with ⟨hC, _, hβ, hpriv⟩
  have hL : 0 < 8 * Real.log (1.25 / net.δ) := eight_log_pos net
  have hpb0 : 0 ≤ aircompPrivacyBudget net C β v := aircompPrivacyBudget_nonneg net hC.le β v
  have hsq : aircompPrivacyBudget net C β v ^ 2 ≤ net.εStar v ^ 2 :=
    pow_le_pow_left₀ hpb0 hpriv 2
  rw [aircompPrivacyBudget_sq net C (fun u hu ↦ (hβ u hu).1)] at hsq
  exact (le_div_iff₀ hL).mpr (by linarith)

/-- Critical privacy threshold $\epsilon_v^{(0)} = \sqrt{8 \ln(1.25/\delta)
\min_{u \in N(v)} |g_{uv}|^2 P_u / \sigma_v^2}$ (`main.tex:356`). -/
def epsThresholdZero (net : WirelessNetwork G) (v : V)
    (hv : (inNeighborFinset G v).Nonempty) : ℝ :=
  Real.sqrt (8 * Real.log (1.25 / net.δ) * minNeighborPower net v hv / net.σSq v)

lemma epsThresholdZero_def (net : WirelessNetwork G) (v : V)
    (hv : (inNeighborFinset G v).Nonempty) :
    epsThresholdZero net v hv =
      Real.sqrt (8 * Real.log (1.25 / net.δ) * minNeighborPower net v hv / net.σSq v) := by rfl

/-- Critical privacy threshold $\epsilon_v^{(1)} = \sqrt{\frac{8 \ln(1.25/\delta)
\min_{u \in N(v)} |g_{uv}|^2 P_u}{\sum_{u \in N(v)} |g_{uv}|^2 P_u + \sigma_v^2 -
|N(v)| \min_{u \in N(v)} |g_{uv}|^2 P_u}}$ (`main.tex:391`). -/
def epsThresholdOne (net : WirelessNetwork G) (v : V)
    (hv : (inNeighborFinset G v).Nonempty) : ℝ :=
  Real.sqrt (8 * Real.log (1.25 / net.δ) * minNeighborPower net v hv /
    (sumNeighborPower net v + net.σSq v -
      (inNeighborFinset G v).card * minNeighborPower net v hv))

lemma epsThresholdOne_def (net : WirelessNetwork G) (v : V)
    (hv : (inNeighborFinset G v).Nonempty) :
    epsThresholdOne net v hv =
      Real.sqrt (8 * Real.log (1.25 / net.δ) * minNeighborPower net v hv /
        (sumNeighborPower net v + net.σSq v -
          (inNeighborFinset G v).card * minNeighborPower net v hv)) := by rfl

private lemma card_mul_minNeighborPower_le_sum (net : WirelessNetwork G) (v : V)
    (hv : (inNeighborFinset G v).Nonempty) :
    ((inNeighborFinset G v).card : ℝ) * minNeighborPower net v hv ≤ sumNeighborPower net v := by
  rw [sumNeighborPower_def]
  calc
    ((inNeighborFinset G v).card : ℝ) * minNeighborPower net v hv
        = ∑ _u ∈ inNeighborFinset G v, minNeighborPower net v hv := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ u ∈ inNeighborFinset G v, receivedPower net u v :=
        Finset.sum_le_sum fun u hu ↦ minNeighborPower_le net hv hu

private lemma thresholdOne_denom_ge_sigmaSq (net : WirelessNetwork G) (v : V)
    (hv : (inNeighborFinset G v).Nonempty) :
    net.σSq v ≤ sumNeighborPower net v + net.σSq v -
      (inNeighborFinset G v).card * minNeighborPower net v hv := by
  linarith [card_mul_minNeighborPower_le_sum net v hv]

private lemma thresholdOne_denom_pos (net : WirelessNetwork G) (v : V)
    (hv : (inNeighborFinset G v).Nonempty) :
    0 < sumNeighborPower net v + net.σSq v -
      (inNeighborFinset G v).card * minNeighborPower net v hv :=
  lt_of_lt_of_le (net.hσ v) (thresholdOne_denom_ge_sigmaSq net v hv)

/-- Positivity of $\epsilon_v^{(0)}$. -/
theorem epsThresholdZero_pos (net : WirelessNetwork G) (v : V)
    (hv : (inNeighborFinset G v).Nonempty) :
    0 < epsThresholdZero net v hv := by
  rw [epsThresholdZero, Real.sqrt_pos]
  exact div_pos (mul_pos (eight_log_pos net) (minNeighborPower_pos net v hv)) (net.hσ v)

/-- Positivity of $\epsilon_v^{(1)}$. -/
theorem epsThresholdOne_pos (net : WirelessNetwork G) (v : V)
    (hv : (inNeighborFinset G v).Nonempty) :
    0 < epsThresholdOne net v hv := by
  rw [epsThresholdOne, Real.sqrt_pos]
  exact div_pos (mul_pos (eight_log_pos net) (minNeighborPower_pos net v hv))
    (thresholdOne_denom_pos net v hv)

/-- Ordering $\epsilon_v^{(1)} \le \epsilon_v^{(0)}$ between the two privacy thresholds. -/
theorem epsThresholdOne_le_epsThresholdZero (net : WirelessNetwork G) (v : V)
    (hv : (inNeighborFinset G v).Nonempty) :
    epsThresholdOne net v hv ≤ epsThresholdZero net v hv := by
  rw [epsThresholdOne, epsThresholdZero]
  apply Real.sqrt_le_sqrt
  have hnum : 0 ≤ 8 * Real.log (1.25 / net.δ) * minNeighborPower net v hv :=
    mul_nonneg (eight_log_pos net).le (minNeighborPower_pos net v hv).le
  exact div_le_div_of_nonneg_left hnum (net.hσ v) (thresholdOne_denom_ge_sigmaSq net v hv)

private lemma epsThresholdZero_sq (net : WirelessNetwork G) (v : V)
    (hv : (inNeighborFinset G v).Nonempty) :
    epsThresholdZero net v hv ^ 2 =
      8 * Real.log (1.25 / net.δ) * minNeighborPower net v hv / net.σSq v := by
  rw [epsThresholdZero, Real.sq_sqrt]
  exact div_nonneg (mul_nonneg (eight_log_pos net).le (minNeighborPower_pos net v hv).le)
    (net.hσ v).le

private lemma epsThresholdOne_sq (net : WirelessNetwork G) (v : V)
    (hv : (inNeighborFinset G v).Nonempty) :
    epsThresholdOne net v hv ^ 2 =
      8 * Real.log (1.25 / net.δ) * minNeighborPower net v hv /
        (sumNeighborPower net v + net.σSq v -
          (inNeighborFinset G v).card * minNeighborPower net v hv) := by
  rw [epsThresholdOne, Real.sq_sqrt]
  exact div_nonneg (mul_nonneg (eight_log_pos net).le (minNeighborPower_pos net v hv).le)
    (thresholdOne_denom_pos net v hv).le

/-! ### 3. Appendix B Characterization and Aligned Amplitude `(15)` -/

/-- Auxiliary candidate aligned amplitude function of $\varepsilon > 0$ appearing in `(14a)` and
`(15)`. -/
private def candidateAlignedAmp (net : WirelessNetwork G) (v : V) (ε : ℝ) : ℝ :=
  ε * Real.sqrt ((net.σSq v + sumNeighborPower net v) /
    (8 * Real.log (1.25 / net.δ) + (inNeighborFinset G v).card * ε ^ 2))

private lemma candidate_denom_pos (net : WirelessNetwork G) (v : V) (ε : ℝ) :
    0 < 8 * Real.log (1.25 / net.δ) + (inNeighborFinset G v).card * ε ^ 2 := by
  have h1 := eight_log_pos net
  have h2 : 0 ≤ ((inNeighborFinset G v).card : ℝ) * ε ^ 2 :=
    mul_nonneg (Nat.cast_nonneg _) (sq_nonneg ε)
  linarith

private lemma candidate_num_pos (net : WirelessNetwork G) (v : V) :
    0 < net.σSq v + sumNeighborPower net v := by
  have hsum : 0 ≤ sumNeighborPower net v :=
    Finset.sum_nonneg fun u _ ↦ receivedPower_nonneg net u v
  linarith [net.hσ v]

private lemma candidateAlignedAmp_pos (net : WirelessNetwork G) (v : V) {ε : ℝ} (hε : 0 < ε) :
    0 < candidateAlignedAmp net v ε := by
  rw [candidateAlignedAmp]
  exact mul_pos hε (Real.sqrt_pos.mpr
    (div_pos (candidate_num_pos net v) (candidate_denom_pos net v ε)))

private lemma candidateAlignedAmp_sq (net : WirelessNetwork G) (v : V) (ε : ℝ) :
    candidateAlignedAmp net v ε ^ 2 =
      ε ^ 2 * (net.σSq v + sumNeighborPower net v) /
        (8 * Real.log (1.25 / net.δ) + (inNeighborFinset G v).card * ε ^ 2) := by
  rw [candidateAlignedAmp, mul_pow, Real.sq_sqrt]
  · ring
  · exact div_nonneg (candidate_num_pos net v).le (candidate_denom_pos net v ε).le

private lemma candidateAlignedAmp_le_sqrt_min_iff (net : WirelessNetwork G) (v : V)
    (hv : (inNeighborFinset G v).Nonempty) {ε : ℝ} (hε : 0 < ε) :
    candidateAlignedAmp net v ε ≤ Real.sqrt (minNeighborPower net v hv) ↔
      ε ≤ epsThresholdOne net v hv := by
  have hcand_pos := candidateAlignedAmp_pos net v hε
  have hmin_pos := minNeighborPower_pos net v hv
  have hdenom_cand := candidate_denom_pos net v ε
  have hdenom_one := thresholdOne_denom_pos net v hv
  have hL := eight_log_pos net
  have hsq_iff : candidateAlignedAmp net v ε ^ 2 ≤ minNeighborPower net v hv ↔
      ε ^ 2 ≤ epsThresholdOne net v hv ^ 2 := by
    rw [candidateAlignedAmp_sq, epsThresholdOne_sq, div_le_iff₀ hdenom_cand, le_div_iff₀ hdenom_one]
    constructor <;> intro h <;> nlinarith
  constructor
  · intro h
    have h1 := pow_le_pow_left₀ hcand_pos.le h 2
    rw [Real.sq_sqrt hmin_pos.le] at h1
    have h2 := hsq_iff.mp h1
    nlinarith [epsThresholdOne_pos net v hv]
  · intro h
    have h1 : ε ^ 2 ≤ epsThresholdOne net v hv ^ 2 := pow_le_pow_left₀ hε.le h 2
    have h2 := hsq_iff.mpr h1
    rw [← Real.sqrt_sq hcand_pos.le]
    exact Real.sqrt_le_sqrt h2

private lemma candidateAlignedAmp_eq_sqrt_min_at_thresholdOne (net : WirelessNetwork G) (v : V)
    (hv : (inNeighborFinset G v).Nonempty) :
    candidateAlignedAmp net v (epsThresholdOne net v hv) =
      Real.sqrt (minNeighborPower net v hv) := by
  have h1 := epsThresholdOne_pos net v hv
  have hcand_pos := candidateAlignedAmp_pos net v h1
  have hdenom_cand := candidate_denom_pos net v (epsThresholdOne net v hv)
  have hdenom_one := thresholdOne_denom_pos net v hv
  have heps1 : epsThresholdOne net v hv ^ 2 *
      (sumNeighborPower net v + net.σSq v -
        (inNeighborFinset G v).card * minNeighborPower net v hv) =
      8 * Real.log (1.25 / net.δ) * minNeighborPower net v hv :=
    (eq_div_iff hdenom_one.ne').mp (epsThresholdOne_sq net v hv)
  have hcross : epsThresholdOne net v hv ^ 2 * (net.σSq v + sumNeighborPower net v) =
      minNeighborPower net v hv *
        (8 * Real.log (1.25 / net.δ) +
          (inNeighborFinset G v).card * epsThresholdOne net v hv ^ 2) := by
    linarith
  have hsq : candidateAlignedAmp net v (epsThresholdOne net v hv) ^ 2 =
      minNeighborPower net v hv := by
    rw [candidateAlignedAmp_sq, hcross, mul_div_cancel_right₀ _ hdenom_cand.ne']
  rw [← Real.sqrt_sq hcand_pos.le, hsq]

/-- The SNR-maximizing feasible solution set $\Phi_v$ in `(14a)-(14c)` when
$\epsilon_v^* \le \epsilon_v^{(0)}$ (`main.tex:368-372`). -/
def phiSet (net : WirelessNetwork G) (v : V)
    (hv : (inNeighborFinset G v).Nonempty) : Set (ℝ × (V → ℝ)) :=
  {p | 0 < p.1 ∧
    p.1 ≤ min (Real.sqrt (minNeighborPower net v hv))
      (net.εStar v * Real.sqrt ((net.σSq v + sumNeighborPower net v) /
        (8 * Real.log (1.25 / net.δ) + (inNeighborFinset G v).card * net.εStar v ^ 2))) ∧
    (∀ u ∈ inNeighborFinset G v, 0 ≤ p.2 u ∧ p.2 u ≤ 1 - p.1 ^ 2 / receivedPower net u v) ∧
    aircompPrivacyBudget net p.1 p.2 v = net.εStar v}

/-- Appendix B: when $\epsilon_v^* \le \epsilon_v^{(0)}$, a pair
`(C, β)` is reformulated-feasible with optimal SNR ${\epsilon_v^*}^2 / (8 \ln(1.25 / \delta))$
if and only if `(C, β) ∈ phiSet net v hv`. -/
theorem mem_phiSet_iff_of_le_epsThresholdZero (net : WirelessNetwork G) (v : V)
    (hv : (inNeighborFinset G v).Nonempty)
    (_hε : net.εStar v ≤ epsThresholdZero net v hv) (C : ℝ) (β : V → ℝ) :
    (AircompReformulatedFeasible net v hv C β ∧
      aircompSNR net C β v = net.εStar v ^ 2 / (8 * Real.log (1.25 / net.δ))) ↔
      (C, β) ∈ phiSet net v hv := by
  have hL := eight_log_pos net
  have hdenom := candidate_denom_pos net v (net.εStar v)
  constructor
  · rintro ⟨⟨hC, hCmax, hβ, _⟩, hsnr⟩
    have hpriv : aircompPrivacyBudget net C β v = net.εStar v :=
      (aircompPrivacyBudget_eq_iff_snr_eq net hC.le (fun u hu ↦ (hβ u hu).1)).mpr hsnr
    have hvar_pos := aircompNoiseVariance_pos net (fun u hu ↦ (hβ u hu).1)
    have hvar_ub : aircompNoiseVariance net β v ≤
        net.σSq v + sumNeighborPower net v - ((inNeighborFinset G v).card : ℝ) * C ^ 2 := by
      rw [aircompNoiseVariance_def, sumNeighborPower_def]
      have hsum : ∑ u ∈ inNeighborFinset G v, receivedPower net u v * β u ≤
          ∑ u ∈ inNeighborFinset G v, (receivedPower net u v - C ^ 2) := by
        apply Finset.sum_le_sum
        intro u hu
        have hP := neighbor_receivedPower_pos net hu
        have hbu := (hβ u hu).2
        have hmul := mul_le_mul_of_nonneg_left hbu hP.le
        rwa [mul_sub, mul_one, mul_div_cancel₀ _ hP.ne'] at hmul
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hsum
      linarith
    have hCsq_eq : (8 * Real.log (1.25 / net.δ)) * C ^ 2 =
        net.εStar v ^ 2 * aircompNoiseVariance net β v := by
      rw [aircompSNR_def] at hsnr
      have h1 : C ^ 2 * (8 * Real.log (1.25 / net.δ)) =
          net.εStar v ^ 2 * aircompNoiseVariance net β v :=
        (div_eq_div_iff hvar_pos.ne' hL.ne').mp hsnr
      linarith
    have hCsq_le : C ^ 2 ≤ candidateAlignedAmp net v (net.εStar v) ^ 2 := by
      rw [candidateAlignedAmp_sq, le_div_iff₀ hdenom]
      nlinarith [sq_nonneg (net.εStar v)]
    have hC_cand : C ≤ candidateAlignedAmp net v (net.εStar v) := by
      rw [← Real.sqrt_sq hC.le,
        ← Real.sqrt_sq (candidateAlignedAmp_pos net v (net.hε v)).le]
      exact Real.sqrt_le_sqrt hCsq_le
    exact ⟨hC, le_min hCmax hC_cand, hβ, hpriv⟩
  · rintro ⟨hC, hCmin, hβ, hpriv⟩
    have hsnr : aircompSNR net C β v = net.εStar v ^ 2 / (8 * Real.log (1.25 / net.δ)) :=
      (aircompPrivacyBudget_eq_iff_snr_eq net hC.le (fun u hu ↦ (hβ u hu).1)).mp hpriv
    exact ⟨⟨hC, hCmin.trans (min_le_left _ _), hβ, hpriv.le⟩, hsnr⟩

/-- Optimal aligned amplitude $C_v$ from `(15)`, extended by
$\min_{u \in N(v)} \sqrt{|g_{uv}|^2 P_u}$ for $\epsilon_v^* > \epsilon_v^{(0)}$. -/
def optimalAlignedAmp (net : WirelessNetwork G) (v : V)
    (hv : (inNeighborFinset G v).Nonempty) : ℝ :=
  if net.εStar v ≤ epsThresholdOne net v hv then
    net.εStar v * Real.sqrt ((net.σSq v + sumNeighborPower net v) /
      (8 * Real.log (1.25 / net.δ) + (inNeighborFinset G v).card * net.εStar v ^ 2))
  else if net.εStar v ≤ epsThresholdZero net v hv then
    Real.sqrt (minNeighborPower net v hv)
  else
    Real.sqrt (minNeighborPower net v hv)

/-- Aligned amplitude $C_v(\varepsilon)$ viewed as a function of the target privacy budget
$\varepsilon \in \mathbb{R}$. -/
def optimalAlignedAmpFn (net : WirelessNetwork G) (v : V)
    (hv : (inNeighborFinset G v).Nonempty) (ε : ℝ) : ℝ :=
  if ε ≤ epsThresholdOne net v hv then
    ε * Real.sqrt ((net.σSq v + sumNeighborPower net v) /
      (8 * Real.log (1.25 / net.δ) + (inNeighborFinset G v).card * ε ^ 2))
  else if ε ≤ epsThresholdZero net v hv then
    Real.sqrt (minNeighborPower net v hv)
  else
    Real.sqrt (minNeighborPower net v hv)

/-- `optimalAlignedAmp` evaluates `optimalAlignedAmpFn` at `net.εStar v`. -/
theorem optimalAlignedAmp_eq_fn (net : WirelessNetwork G) (v : V)
    (hv : (inNeighborFinset G v).Nonempty) :
    optimalAlignedAmp net v hv = optimalAlignedAmpFn net v hv (net.εStar v) := by
  rw [optimalAlignedAmp, optimalAlignedAmpFn]

/-- Boundary agreement of the piecewise aligned amplitude at $\varepsilon = \epsilon_v^{(1)}$. -/
theorem optimalAlignedAmpFn_eq_at_epsThresholdOne (net : WirelessNetwork G) (v : V)
    (hv : (inNeighborFinset G v).Nonempty) :
    optimalAlignedAmpFn net v hv (epsThresholdOne net v hv) =
      Real.sqrt (minNeighborPower net v hv) := by
  rw [optimalAlignedAmpFn]
  simp only [le_refl, ↓reduceIte]
  exact candidateAlignedAmp_eq_sqrt_min_at_thresholdOne net v hv

/-- Boundary agreement of the piecewise aligned amplitude at $\varepsilon = \epsilon_v^{(0)}$. -/
theorem optimalAlignedAmpFn_eq_at_epsThresholdZero (net : WirelessNetwork G) (v : V)
    (hv : (inNeighborFinset G v).Nonempty) :
    optimalAlignedAmpFn net v hv (epsThresholdZero net v hv) =
      Real.sqrt (minNeighborPower net v hv) := by
  rw [optimalAlignedAmpFn]
  split_ifs with h1 _
  · have heq : epsThresholdZero net v hv = epsThresholdOne net v hv :=
      le_antisymm h1 (epsThresholdOne_le_epsThresholdZero net v hv)
    rw [heq]
    exact candidateAlignedAmp_eq_sqrt_min_at_thresholdOne net v hv
  · rfl
  · rfl

/-- Continuity of `optimalAlignedAmpFn` across all $\varepsilon \in \mathbb{R}$, in particular at
$\epsilon_v^{(1)}$ and $\epsilon_v^{(0)}$. -/
theorem continuous_optimalAlignedAmpFn (net : WirelessNetwork G) (v : V)
    (hv : (inNeighborFinset G v).Nonempty) :
    Continuous (optimalAlignedAmpFn net v hv) := by
  have heq : optimalAlignedAmpFn net v hv =
      fun ε ↦ if ε ≤ epsThresholdOne net v hv then candidateAlignedAmp net v ε
        else Real.sqrt (minNeighborPower net v hv) := by
    ext ε
    rw [optimalAlignedAmpFn, candidateAlignedAmp]
    split_ifs <;> rfl
  rw [heq]
  refine Continuous.if ?_ ?_ continuous_const
  · intro ε hε
    change ε ∈ frontier (Set.Iic _) at hε
    rw [frontier_Iic, Set.mem_singleton_iff] at hε
    subst hε
    exact candidateAlignedAmp_eq_sqrt_min_at_thresholdOne net v hv
  · refine continuous_id.mul (Continuous.sqrt ?_)
    exact continuous_const.div
      (continuous_const.add (continuous_const.mul (continuous_pow 2)))
      (fun ε ↦ (candidate_denom_pos net v ε).ne')

/-- Continuity of `optimalAlignedAmpFn` at $\epsilon_v^{(1)}$. -/
theorem continuousAt_optimalAlignedAmpFn_thresholdOne (net : WirelessNetwork G) (v : V)
    (hv : (inNeighborFinset G v).Nonempty) :
    ContinuousAt (optimalAlignedAmpFn net v hv) (epsThresholdOne net v hv) :=
  (continuous_optimalAlignedAmpFn net v hv).continuousAt

/-- Continuity of `optimalAlignedAmpFn` at $\epsilon_v^{(0)}$. -/
theorem continuousAt_optimalAlignedAmpFn_thresholdZero (net : WirelessNetwork G) (v : V)
    (hv : (inNeighborFinset G v).Nonempty) :
    ContinuousAt (optimalAlignedAmpFn net v hv) (epsThresholdZero net v hv) :=
  (continuous_optimalAlignedAmpFn net v hv).continuousAt

private lemma optimalAlignedAmp_eq_min_of_le_epsThresholdZero (net : WirelessNetwork G) (v : V)
    (hv : (inNeighborFinset G v).Nonempty) :
    optimalAlignedAmp net v hv =
      min (Real.sqrt (minNeighborPower net v hv))
        (candidateAlignedAmp net v (net.εStar v)) := by
  rw [optimalAlignedAmp]
  by_cases h1 : net.εStar v ≤ epsThresholdOne net v hv
  · simp only [h1, ↓reduceIte]
    symm
    exact min_eq_right ((candidateAlignedAmp_le_sqrt_min_iff net v hv (net.hε v)).mpr h1)
  · have hnot : ¬ candidateAlignedAmp net v (net.εStar v) ≤
        Real.sqrt (minNeighborPower net v hv) := by
      rwa [candidateAlignedAmp_le_sqrt_min_iff net v hv (net.hε v)]
    simp only [h1, ↓reduceIte]
    rw [eq_comm, min_eq_left (le_of_not_ge hnot)]
    split_ifs <;> rfl

/-- Any `(C, β) ∈ phiSet net v hv` satisfies $C \le C_v$. -/
theorem le_optimalAlignedAmp_of_mem_phiSet (net : WirelessNetwork G) (v : V)
    (hv : (inNeighborFinset G v).Nonempty) {C : ℝ} {β : V → ℝ}
    (hmem : (C, β) ∈ phiSet net v hv) :
    C ≤ optimalAlignedAmp net v hv := by
  rw [optimalAlignedAmp_eq_min_of_le_epsThresholdZero]
  exact hmem.2.1

private lemma optimalAlignedAmp_pos (net : WirelessNetwork G) (v : V)
    (hv : (inNeighborFinset G v).Nonempty) :
    0 < optimalAlignedAmp net v hv := by
  rw [optimalAlignedAmp]
  split_ifs
  · exact candidateAlignedAmp_pos net v (net.hε v)
  · exact Real.sqrt_pos.mpr (minNeighborPower_pos net v hv)
  · exact Real.sqrt_pos.mpr (minNeighborPower_pos net v hv)

private lemma optimalAlignedAmp_le_sqrt_min (net : WirelessNetwork G) (v : V)
    (hv : (inNeighborFinset G v).Nonempty) :
    optimalAlignedAmp net v hv ≤ Real.sqrt (minNeighborPower net v hv) := by
  rw [optimalAlignedAmp_eq_min_of_le_epsThresholdZero]
  exact min_le_left _ _

private lemma optimalAlignedAmp_sq_of_le_thresholdOne (net : WirelessNetwork G) (v : V)
    (hv : (inNeighborFinset G v).Nonempty) (h1 : net.εStar v ≤ epsThresholdOne net v hv) :
    optimalAlignedAmp net v hv ^ 2 =
      net.εStar v ^ 2 * (net.σSq v + sumNeighborPower net v) /
        (8 * Real.log (1.25 / net.δ) + (inNeighborFinset G v).card * net.εStar v ^ 2) := by
  rw [optimalAlignedAmp]
  simp only [h1, ↓reduceIte]
  exact candidateAlignedAmp_sq net v (net.εStar v)

private lemma optimalAlignedAmp_sq_of_not_le_thresholdOne (net : WirelessNetwork G) (v : V)
    (hv : (inNeighborFinset G v).Nonempty) (h1 : ¬ net.εStar v ≤ epsThresholdOne net v hv) :
    optimalAlignedAmp net v hv ^ 2 = minNeighborPower net v hv := by
  rw [optimalAlignedAmp]
  simp only [h1, ↓reduceIte]
  split_ifs <;> exact Real.sq_sqrt (minNeighborPower_pos net v hv).le

/-! ### 4. Water-Filling Alike Algorithm (`Algorithm 1`, ) -/

/-- Artificial noise power upper bound $\beta_{uv}^U = 1 - \frac{\min_{w \in N(v)} |g_{wv}|^2 P_w}
{|g_{uv}|^2 P_u}$ (`(16a)`). -/
def betaUpperBound (net : WirelessNetwork G) (v : V)
    (hv : (inNeighborFinset G v).Nonempty) (u : V) : ℝ :=
  1 - minNeighborPower net v hv / receivedPower net u v

private lemma betaUpperBound_nonneg (net : WirelessNetwork G) (v : V)
    (hv : (inNeighborFinset G v).Nonempty) {u : V} (hu : u ∈ inNeighborFinset G v) :
    0 ≤ betaUpperBound net v hv u := by
  rw [betaUpperBound, sub_nonneg, div_le_one (neighbor_receivedPower_pos net hu)]
  exact minNeighborPower_le net hv hu

private lemma sum_receivedPower_mul_betaUpperBound (net : WirelessNetwork G) (v : V)
    (hv : (inNeighborFinset G v).Nonempty) :
    ∑ u ∈ inNeighborFinset G v, receivedPower net u v * betaUpperBound net v hv u =
      sumNeighborPower net v - ((inNeighborFinset G v).card : ℝ) * minNeighborPower net v hv := by
  rw [sumNeighborPower_def]
  have hterm : ∀ u ∈ inNeighborFinset G v,
      receivedPower net u v * betaUpperBound net v hv u =
        receivedPower net u v - minNeighborPower net v hv := by
    intro u hu
    have hP := neighbor_receivedPower_pos net hu
    rw [betaUpperBound, mul_sub, mul_one, mul_div_cancel₀ _ hP.ne']
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]

/-- Recursive kernel of Algorithm 1, allocating total artificial noise power
`D` across active neighbors `I` by well-founded recursion on `I.card`. -/
def waterFillingAux (net : WirelessNetwork G) (v : V)
    (hv : (inNeighborFinset G v).Nonempty) (I : Finset V) (D : ℝ) : V → ℝ :=
  let _ : DecidableEq V := Classical.decEq V
  let _ : Decidable (D ≤ 0) := Classical.propDecidable _
  if _hD : D ≤ 0 then
    fun _ ↦ 0
  else
    let _ : Decidable (I = ∅) := Classical.propDecidable _
    if _hI : I = ∅ then
      fun _ ↦ 0
    else
      let Dbar := D / (I.card : ℝ)
      let _ : Decidable (∀ u ∈ I, receivedPower net u v * betaUpperBound net v hv u ≥ Dbar) :=
        Classical.propDecidable _
      if hall : ∀ u ∈ I, receivedPower net u v * betaUpperBound net v hv u ≥ Dbar then
        fun u ↦
          let _ : Decidable (u ∈ I) := Classical.propDecidable _
          if u ∈ I then Dbar / receivedPower net u v else 0
      else
        let _ : ∀ u, Decidable (receivedPower net u v * betaUpperBound net v hv u ≤ Dbar) :=
          fun _ ↦ Classical.propDecidable _
        let S := I.filter (fun u ↦ receivedPower net u v * betaUpperBound net v hv u ≤ Dbar)
        let D' := D - ∑ u ∈ S, receivedPower net u v * betaUpperBound net v hv u
        have _hcard : (I \ S).card < I.card := by
          push Not at hall
          rcases hall with ⟨u₀, hu₀I, hu₀lt⟩
          have hu₀S : u₀ ∈ S := Finset.mem_filter.mpr ⟨hu₀I, hu₀lt.le⟩
          have hSsub : S ⊆ I := Finset.filter_subset _ _
          rw [Finset.card_sdiff_of_subset hSsub]
          exact Nat.sub_lt (Finset.card_pos.mpr ⟨u₀, hu₀I⟩) (Finset.card_pos.mpr ⟨u₀, hu₀S⟩)
        let recBeta := waterFillingAux net v hv (I \ S) D'
        fun u ↦
          let _ : Decidable (u ∈ S) := Classical.propDecidable _
          if u ∈ S then betaUpperBound net v hv u else recBeta u
termination_by I.card

private lemma waterFillingAux_spec (net : WirelessNetwork G) (v : V)
    (hv : (inNeighborFinset G v).Nonempty) :
    ∀ (n : ℕ) (I : Finset V) (D : ℝ), I.card = n → I ⊆ inNeighborFinset G v →
      0 ≤ D → D ≤ ∑ u ∈ I, receivedPower net u v * betaUpperBound net v hv u →
      (∀ u ∉ I, waterFillingAux net v hv I D u = 0) ∧
      (∀ u ∈ I, 0 ≤ waterFillingAux net v hv I D u ∧
        waterFillingAux net v hv I D u ≤ betaUpperBound net v hv u) ∧
      ∑ u ∈ I, receivedPower net u v * waterFillingAux net v hv I D u = D := by
  intro n
  classical
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro I D hcard hIsub hD0 hDsum
    rw [waterFillingAux]
    by_cases hD : D ≤ 0
    · simp only [hD, ↓reduceDIte]
      have hDeq : D = 0 := le_antisymm hD hD0
      refine ⟨fun _ _ ↦ trivial, ?_, ?_⟩
      · intro u hu
        exact ⟨le_rfl, betaUpperBound_nonneg net v hv (hIsub hu)⟩
      · simp [hDeq]
    · simp only [hD, ↓reduceDIte]
      have hDpos : 0 < D := lt_of_not_ge hD
      by_cases hI : I = ∅
      · simp only [hI, ↓reduceDIte]
        subst hI
        simp at hDsum
        linarith
      · simp only [hI, ↓reduceDIte]
        have hIpos : 0 < (I.card : ℝ) :=
          Nat.cast_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hI).card_pos
        set Dbar := D / (I.card : ℝ)
        have hDbar_pos : 0 < Dbar := div_pos hDpos hIpos
        split_ifs with hall
        · refine ⟨?_, ?_, ?_⟩
          · intro u hu
            simp only [hu, ↓reduceIte]
          · intro u hu
            simp only [hu, ↓reduceIte]
            have hP := neighbor_receivedPower_pos net (hIsub hu)
            refine ⟨div_nonneg hDbar_pos.le hP.le, ?_⟩
            exact (div_le_iff₀ hP).mpr (by linarith [hall u hu])
          · have hterm : ∀ u ∈ I,
                receivedPower net u v *
                  (let _ : Decidable (u ∈ I) := Classical.propDecidable _;
                    if u ∈ I then Dbar / receivedPower net u v else 0) = Dbar := by
              intro u hu
              simp only [hu, ↓reduceIte]
              exact mul_div_cancel₀ _ (neighbor_receivedPower_pos net (hIsub hu)).ne'
            rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
            exact mul_div_cancel₀ _ hIpos.ne'
        · set S := I.filter (fun u ↦ receivedPower net u v * betaUpperBound net v hv u ≤ Dbar)
          set D' := D - ∑ u ∈ S, receivedPower net u v * betaUpperBound net v hv u
          have hSsub : S ⊆ I := Finset.filter_subset _ _
          have hScard_lt : (I \ S).card < n := by
            have hall' := hall
            push Not at hall'
            rcases hall' with ⟨u₀, hu₀I, hu₀lt⟩
            have hu₀S : u₀ ∈ S := Finset.mem_filter.mpr ⟨hu₀I, hu₀lt.le⟩
            rw [← hcard, Finset.card_sdiff_of_subset hSsub]
            exact Nat.sub_lt (Finset.card_pos.mpr ⟨u₀, hu₀I⟩) (Finset.card_pos.mpr ⟨u₀, hu₀S⟩)
          have hD'0 : 0 ≤ D' := by
            have hSsum_le : ∑ u ∈ S, receivedPower net u v * betaUpperBound net v hv u ≤
                (S.card : ℝ) * Dbar := by
              calc
                ∑ u ∈ S, receivedPower net u v * betaUpperBound net v hv u
                    ≤ ∑ _u ∈ S, Dbar :=
                      Finset.sum_le_sum fun u hu ↦ (Finset.mem_filter.mp hu).2
                _ = (S.card : ℝ) * Dbar := by rw [Finset.sum_const, nsmul_eq_mul]
            have hScard_le : (S.card : ℝ) ≤ (I.card : ℝ) :=
              Nat.cast_le.mpr (Finset.card_le_card hSsub)
            have hprod : (S.card : ℝ) * Dbar ≤ D := by
              calc
                (S.card : ℝ) * Dbar ≤ (I.card : ℝ) * Dbar :=
                  mul_le_mul_of_nonneg_right hScard_le hDbar_pos.le
                _ = D := mul_div_cancel₀ _ hIpos.ne'
            linarith
          have hD'sum : D' ≤ ∑ u ∈ I \ S, receivedPower net u v * betaUpperBound net v hv u := by
            have hsplit := Finset.sum_sdiff (f := fun u ↦ receivedPower net u v *
              betaUpperBound net v hv u) hSsub
            linarith
          rcases ih (I \ S).card hScard_lt (I \ S) D' rfl
            (Finset.sdiff_subset.trans hIsub) hD'0 hD'sum with ⟨hout, hin, hsum_rec⟩
          refine ⟨?_, ?_, ?_⟩
          · intro u hu
            have huS : u ∉ S := fun h ↦ hu (hSsub h)
            have huIS : u ∉ I \ S := fun h ↦ hu (Finset.mem_sdiff.mp h).1
            simp only [huS, ↓reduceIte]
            exact hout u huIS
          · intro u hu
            by_cases huS : u ∈ S
            · simp only [huS, ↓reduceIte]
              exact ⟨betaUpperBound_nonneg net v hv (hIsub hu), le_rfl⟩
            · simp only [huS, ↓reduceIte]
              exact hin u (Finset.mem_sdiff.mpr ⟨hu, huS⟩)
          · have hsplit := Finset.sum_sdiff
              (f := fun u ↦ receivedPower net u v *
                (let _ : Decidable (u ∈ S) := Classical.propDecidable _;
                  if u ∈ S then betaUpperBound net v hv u
                    else waterFillingAux net v hv (I \ S) D' u))
              hSsub
            have hsumS : ∑ u ∈ S, receivedPower net u v *
                (let _ : Decidable (u ∈ S) := Classical.propDecidable _;
                  if u ∈ S then betaUpperBound net v hv u
                    else waterFillingAux net v hv (I \ S) D' u) =
                ∑ u ∈ S, receivedPower net u v * betaUpperBound net v hv u :=
              Finset.sum_congr rfl fun u hu ↦ by simp only [hu, ↓reduceIte]
            have hsumIS : ∑ u ∈ I \ S, receivedPower net u v *
                (let _ : Decidable (u ∈ S) := Classical.propDecidable _;
                  if u ∈ S then betaUpperBound net v hv u
                    else waterFillingAux net v hv (I \ S) D' u) =
                ∑ u ∈ I \ S, receivedPower net u v * waterFillingAux net v hv (I \ S) D' u :=
              Finset.sum_congr rfl fun u hu ↦ by
                have huS : u ∉ S := (Finset.mem_sdiff.mp hu).2
                simp only [huS, ↓reduceIte]
            linarith

/-- Water-Filling Alike Algorithm (`Algorithm 1`, ) computing the artificial
noise power allocation $\{\beta_{uv}\}_{u \in N(v)}$ when
$\epsilon_v^{(1)} \le \epsilon_v^* \le \epsilon_v^{(0)}$. -/
def waterFillingBeta (net : WirelessNetwork G) (v : V)
    (hv : (inNeighborFinset G v).Nonempty) : V → ℝ :=
  waterFillingAux net v hv (inNeighborFinset G v)
    (8 * Real.log (1.25 / net.δ) * minNeighborPower net v hv / net.εStar v ^ 2 - net.σSq v)

/-- Correctness of Algorithm 1 (`(16a)-(16b)`): on
$\epsilon_v^{(1)} \le \epsilon_v^* \le \epsilon_v^{(0)}$, `waterFillingBeta` satisfies the box
constraints $0 \le \beta_{uv} \le \beta_{uv}^U$ and achieves total artificial noise variance
$\sum_{u \in N(v)} |g_{uv}|^2 \beta_{uv} P_u = \frac{8 \ln(1.25/\delta)
\min_{u \in N(v)} |g_{uv}|^2 P_u}{{\varepsilon_v^*}^2} - \sigma_v^2$. -/
theorem waterFillingBeta_spec (net : WirelessNetwork G) (v : V)
    (hv : (inNeighborFinset G v).Nonempty)
    (hε : epsThresholdOne net v hv ≤ net.εStar v ∧ net.εStar v ≤ epsThresholdZero net v hv) :
    (∀ u ∈ inNeighborFinset G v,
      0 ≤ waterFillingBeta net v hv u ∧ waterFillingBeta net v hv u ≤ betaUpperBound net v hv u) ∧
    ∑ u ∈ inNeighborFinset G v, receivedPower net u v * waterFillingBeta net v hv u =
      8 * Real.log (1.25 / net.δ) * minNeighborPower net v hv / net.εStar v ^ 2 - net.σSq v := by
  have hε_pos := net.hε v
  have hεsq_pos : 0 < net.εStar v ^ 2 := sq_pos_of_pos hε_pos
  have hσ := net.hσ v
  have hdenom1 := thresholdOne_denom_pos net v hv
  have hD0 : 0 ≤ 8 * Real.log (1.25 / net.δ) * minNeighborPower net v hv / net.εStar v ^ 2 -
      net.σSq v := by
    have hsq : net.εStar v ^ 2 ≤ epsThresholdZero net v hv ^ 2 :=
      pow_le_pow_left₀ hε_pos.le hε.2 2
    rw [epsThresholdZero_sq, le_div_iff₀ hσ] at hsq
    rw [sub_nonneg, le_div_iff₀ hεsq_pos]
    linarith
  have hDsum : 8 * Real.log (1.25 / net.δ) * minNeighborPower net v hv / net.εStar v ^ 2 -
      net.σSq v ≤
      ∑ u ∈ inNeighborFinset G v, receivedPower net u v * betaUpperBound net v hv u := by
    rw [sum_receivedPower_mul_betaUpperBound]
    have hsq : epsThresholdOne net v hv ^ 2 ≤ net.εStar v ^ 2 :=
      pow_le_pow_left₀ (epsThresholdOne_pos net v hv).le hε.1 2
    rw [epsThresholdOne_sq, div_le_iff₀ hdenom1] at hsq
    have hdiv : 8 * Real.log (1.25 / net.δ) * minNeighborPower net v hv / net.εStar v ^ 2 ≤
        sumNeighborPower net v + net.σSq v -
          ((inNeighborFinset G v).card : ℝ) * minNeighborPower net v hv :=
      (div_le_iff₀ hεsq_pos).mpr (by linarith)
    linarith
  rcases waterFillingAux_spec net v hv (inNeighborFinset G v).card (inNeighborFinset G v)
    (8 * Real.log (1.25 / net.δ) * minNeighborPower net v hv / net.εStar v ^ 2 - net.σSq v)
    rfl (Finset.Subset.refl _) hD0 hDsum with ⟨_, hbox, hsum⟩
  exact ⟨hbox, hsum⟩

/-! ### 5. Closed-Form Optimal Solution `(17)-(19)` and Global Optimality -/

/-- Closed-form optimal signal-power allocation $\alpha_{uv}$ from `(17)`. -/
def optimalAlpha (net : WirelessNetwork G) (v : V)
    (hv : (inNeighborFinset G v).Nonempty) (u : V) : ℝ :=
  if net.εStar v ≤ epsThresholdOne net v hv then
    net.εStar v ^ 2 * (net.σSq v + sumNeighborPower net v) /
      (receivedPower net u v *
        (8 * Real.log (1.25 / net.δ) + (inNeighborFinset G v).card * net.εStar v ^ 2))
  else
    minNeighborPower net v hv / receivedPower net u v

/-- Closed-form optimal artificial-noise power allocation $\beta_{uv}$ from `(18)`. -/
def optimalBeta (net : WirelessNetwork G) (v : V)
    (hv : (inNeighborFinset G v).Nonempty) : V → ℝ :=
  if net.εStar v ≤ epsThresholdOne net v hv then
    fun u ↦ 1 - optimalAlpha net v hv u
  else if net.εStar v ≤ epsThresholdZero net v hv then
    waterFillingBeta net v hv
  else
    fun _ ↦ 0

/-- Maximum achievable AirComp SNR $\rho_v^{\max}$ from `(19)`. -/
def optimalAircompSNR (net : WirelessNetwork G) (v : V)
    (hv : (inNeighborFinset G v).Nonempty) : ℝ :=
  min (minNeighborPower net v hv / net.σSq v)
    (net.εStar v ^ 2 / (8 * Real.log (1.25 / net.δ)))

lemma optimalAircompSNR_def (net : WirelessNetwork G) (v : V)
    (hv : (inNeighborFinset G v).Nonempty) :
    optimalAircompSNR net v hv =
      min (minNeighborPower net v hv / net.σSq v)
        (net.εStar v ^ 2 / (8 * Real.log (1.25 / net.δ))) := by rfl

private lemma optimalAlpha_eq_alignedAmp_sq_div (net : WirelessNetwork G) (v : V)
    (hv : (inNeighborFinset G v).Nonempty) (u : V) :
    optimalAlpha net v hv u = optimalAlignedAmp net v hv ^ 2 / receivedPower net u v := by
  rw [optimalAlpha]
  by_cases h1 : net.εStar v ≤ epsThresholdOne net v hv
  · simp only [h1, ↓reduceIte]
    rw [optimalAlignedAmp_sq_of_le_thresholdOne net v hv h1, div_div,
      mul_comm (receivedPower net u v)]
  · simp only [h1, ↓reduceIte]
    rw [optimalAlignedAmp_sq_of_not_le_thresholdOne net v hv h1]

private lemma optimal_mem_phiSet_of_le_epsThresholdZero (net : WirelessNetwork G) (v : V)
    (hv : (inNeighborFinset G v).Nonempty) (h0 : net.εStar v ≤ epsThresholdZero net v hv) :
    (optimalAlignedAmp net v hv, optimalBeta net v hv) ∈ phiSet net v hv := by
  have hCpos := optimalAlignedAmp_pos net v hv
  have hCmin : optimalAlignedAmp net v hv ≤
      min (Real.sqrt (minNeighborPower net v hv))
        (candidateAlignedAmp net v (net.εStar v)) := by
    rw [optimalAlignedAmp_eq_min_of_le_epsThresholdZero]
  by_cases h1 : net.εStar v ≤ epsThresholdOne net v hv
  · have hβ_eq : optimalBeta net v hv =
        fun u ↦ 1 - optimalAlignedAmp net v hv ^ 2 / receivedPower net u v := by
      ext u
      rw [optimalBeta]
      simp only [h1, ↓reduceIte]
      rw [optimalAlpha_eq_alignedAmp_sq_div]
    have hβ_box : ∀ u ∈ inNeighborFinset G v,
        0 ≤ optimalBeta net v hv u ∧
        optimalBeta net v hv u ≤ 1 - optimalAlignedAmp net v hv ^ 2 / receivedPower net u v := by
      intro u hu
      rw [hβ_eq]
      have hP := neighbor_receivedPower_pos net hu
      have hCsq : optimalAlignedAmp net v hv ^ 2 ≤ receivedPower net u v := by
        have hsq := pow_le_pow_left₀ hCpos.le (optimalAlignedAmp_le_sqrt_min net v hv) 2
        rw [Real.sq_sqrt (minNeighborPower_pos net v hv).le] at hsq
        exact hsq.trans (minNeighborPower_le net hv hu)
      refine ⟨sub_nonneg.mpr ((div_le_one hP).mpr hCsq), le_rfl⟩
    have hvar : aircompNoiseVariance net (optimalBeta net v hv) v =
        (net.σSq v + sumNeighborPower net v) * (8 * Real.log (1.25 / net.δ)) /
          (8 * Real.log (1.25 / net.δ) + (inNeighborFinset G v).card * net.εStar v ^ 2) := by
      rw [aircompNoiseVariance_def, hβ_eq]
      have hterm : ∀ u ∈ inNeighborFinset G v,
          receivedPower net u v * (1 - optimalAlignedAmp net v hv ^ 2 / receivedPower net u v) =
            receivedPower net u v - optimalAlignedAmp net v hv ^ 2 := by
        intro u hu
        rw [mul_sub, mul_one, mul_div_cancel₀ _ (neighbor_receivedPower_pos net hu).ne']
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        ← sumNeighborPower_def, optimalAlignedAmp_sq_of_le_thresholdOne net v hv h1]
      have hdenom := candidate_denom_pos net v (net.εStar v)
      field_simp [hdenom.ne']
      ring
    have hsnr : aircompSNR net (optimalAlignedAmp net v hv) (optimalBeta net v hv) v =
        net.εStar v ^ 2 / (8 * Real.log (1.25 / net.δ)) := by
      rw [aircompSNR_def, optimalAlignedAmp_sq_of_le_thresholdOne net v hv h1, hvar]
      have hdenom := candidate_denom_pos net v (net.εStar v)
      have hnum := candidate_num_pos net v
      have hL := eight_log_pos net
      field_simp [hdenom.ne', hnum.ne', hL.ne']
    have hpriv := (aircompPrivacyBudget_eq_iff_snr_eq net hCpos.le
      (fun u hu ↦ (hβ_box u hu).1)).mpr hsnr
    exact ⟨hCpos, hCmin, hβ_box, hpriv⟩
  · have hwf := waterFillingBeta_spec net v hv ⟨le_of_not_ge h1, h0⟩
    have hβ_eq : optimalBeta net v hv = waterFillingBeta net v hv := by
      rw [optimalBeta]
      simp only [h1, h0, ↓reduceIte]
    have hCsq : optimalAlignedAmp net v hv ^ 2 = minNeighborPower net v hv :=
      optimalAlignedAmp_sq_of_not_le_thresholdOne net v hv h1
    have hβ_box : ∀ u ∈ inNeighborFinset G v,
        0 ≤ optimalBeta net v hv u ∧
        optimalBeta net v hv u ≤ 1 - optimalAlignedAmp net v hv ^ 2 / receivedPower net u v := by
      intro u hu
      rw [hβ_eq, hCsq]
      exact hwf.1 u hu
    have hvar : aircompNoiseVariance net (optimalBeta net v hv) v =
        8 * Real.log (1.25 / net.δ) * minNeighborPower net v hv / net.εStar v ^ 2 := by
      rw [aircompNoiseVariance_def, hβ_eq, hwf.2]
      ring
    have hsnr : aircompSNR net (optimalAlignedAmp net v hv) (optimalBeta net v hv) v =
        net.εStar v ^ 2 / (8 * Real.log (1.25 / net.δ)) := by
      rw [aircompSNR_def, hCsq, hvar]
      have hmin := minNeighborPower_pos net v hv
      have hL := eight_log_pos net
      have hεsq := sq_pos_of_pos (net.hε v)
      field_simp [hmin.ne', hL.ne', hεsq.ne']
    have hpriv := (aircompPrivacyBudget_eq_iff_snr_eq net hCpos.le
      (fun u hu ↦ (hβ_box u hu).1)).mpr hsnr
    exact ⟨hCpos, hCmin, hβ_box, hpriv⟩

/-- When $\epsilon_v^* \le \epsilon_v^{(0)}$, `optimalAlignedAmp` attains the maximum aligned
amplitude over `phiSet net v hv` (`main.tex:375-389`). -/
theorem isGreatest_optimalAlignedAmp (net : WirelessNetwork G) (v : V)
    (hv : (inNeighborFinset G v).Nonempty) (h0 : net.εStar v ≤ epsThresholdZero net v hv) :
    IsGreatest {C | ∃ β, (C, β) ∈ phiSet net v hv} (optimalAlignedAmp net v hv) :=
  ⟨⟨optimalBeta net v hv, optimal_mem_phiSet_of_le_epsThresholdZero net v hv h0⟩,
    fun _ ⟨_, hmem⟩ ↦ le_optimalAlignedAmp_of_mem_phiSet net v hv hmem⟩

private lemma aircompReformulatedFeasible_optimal (net : WirelessNetwork G) (v : V)
    (hv : (inNeighborFinset G v).Nonempty) :
    AircompReformulatedFeasible net v hv (optimalAlignedAmp net v hv) (optimalBeta net v hv) := by
  by_cases h0 : net.εStar v ≤ epsThresholdZero net v hv
  · exact ((mem_phiSet_iff_of_le_epsThresholdZero net v hv h0 _ _).mpr
      (optimal_mem_phiSet_of_le_epsThresholdZero net v hv h0)).1
  · have h1 : ¬ net.εStar v ≤ epsThresholdOne net v hv :=
      fun h ↦ h0 (h.trans (epsThresholdOne_le_epsThresholdZero net v hv))
    have hCpos := optimalAlignedAmp_pos net v hv
    have hCmax := optimalAlignedAmp_le_sqrt_min net v hv
    have hCsq : optimalAlignedAmp net v hv ^ 2 = minNeighborPower net v hv :=
      optimalAlignedAmp_sq_of_not_le_thresholdOne net v hv h1
    have hβ_eq : optimalBeta net v hv = fun _ ↦ 0 := by
      rw [optimalBeta]
      simp only [h1, h0, ↓reduceIte]
    have hβ_box : ∀ u ∈ inNeighborFinset G v,
        0 ≤ optimalBeta net v hv u ∧
        optimalBeta net v hv u ≤ 1 - optimalAlignedAmp net v hv ^ 2 / receivedPower net u v := by
      intro u hu
      rw [hβ_eq, hCsq]
      exact ⟨le_rfl, betaUpperBound_nonneg net v hv hu⟩
    have hvar : aircompNoiseVariance net (optimalBeta net v hv) v = net.σSq v := by
      rw [aircompNoiseVariance_def, hβ_eq]
      simp
    have hsnr : aircompSNR net (optimalAlignedAmp net v hv) (optimalBeta net v hv) v =
        minNeighborPower net v hv / net.σSq v := by
      rw [aircompSNR_def, hCsq, hvar]
    have hsnr_lt : aircompSNR net (optimalAlignedAmp net v hv) (optimalBeta net v hv) v <
        net.εStar v ^ 2 / (8 * Real.log (1.25 / net.δ)) := by
      rw [hsnr]
      have hgt : epsThresholdZero net v hv < net.εStar v := lt_of_not_ge h0
      have hsq : epsThresholdZero net v hv ^ 2 < net.εStar v ^ 2 :=
        pow_lt_pow_left₀ hgt (epsThresholdZero_pos net v hv).le (by norm_num)
      rw [epsThresholdZero_sq, div_lt_iff₀ (net.hσ v)] at hsq
      rw [div_lt_div_iff₀ (net.hσ v) (eight_log_pos net)]
      linarith
    have hpriv : aircompPrivacyBudget net (optimalAlignedAmp net v hv)
        (optimalBeta net v hv) v ≤ net.εStar v := by
      have hpb0 := aircompPrivacyBudget_nonneg net hCpos.le (optimalBeta net v hv) v
      have hsq : aircompPrivacyBudget net (optimalAlignedAmp net v hv)
          (optimalBeta net v hv) v ^ 2 ≤ net.εStar v ^ 2 := by
        rw [aircompPrivacyBudget_sq net _ (fun u hu ↦ (hβ_box u hu).1)]
        have h1 := mul_le_mul_of_nonneg_left hsnr_lt.le (eight_log_pos net).le
        rwa [mul_div_cancel₀ _ (eight_log_pos net).ne'] at h1
      nlinarith [net.hε v]
    exact ⟨hCpos, hCmax, hβ_box, hpriv⟩

/-- Feasibility of the closed-form optimal AirComp signaling parameters `(17)-(18)` for
Problem `(11)`. -/
theorem aircompFeasible_optimal (net : WirelessNetwork G) (v : V)
    (hv : (inNeighborFinset G v).Nonempty) :
    AircompFeasible net v (optimalAlignedAmp net v hv) (optimalAlpha net v hv)
      (optimalBeta net v hv) := by
  have hα : optimalAlpha net v hv =
      fun u ↦ optimalAlignedAmp net v hv ^ 2 / receivedPower net u v :=
    funext (optimalAlpha_eq_alignedAmp_sq_div net v hv)
  rw [hα]
  exact aircompFeasible_of_reformulated net v hv
    (aircompReformulatedFeasible_optimal net v hv)

/-- Achieved AirComp SNR of the closed-form optimal solution equals `optimalAircompSNR`
(`(19)`). -/
theorem aircompSNR_optimal_eq (net : WirelessNetwork G) (v : V)
    (hv : (inNeighborFinset G v).Nonempty) :
    aircompSNR net (optimalAlignedAmp net v hv) (optimalBeta net v hv) v =
      optimalAircompSNR net v hv := by
  rw [optimalAircompSNR]
  by_cases h0 : net.εStar v ≤ epsThresholdZero net v hv
  · have hsnr := ((mem_phiSet_iff_of_le_epsThresholdZero net v hv h0 _ _).mpr
      (optimal_mem_phiSet_of_le_epsThresholdZero net v hv h0)).2
    rw [hsnr]
    symm
    apply min_eq_right
    have hsq : net.εStar v ^ 2 ≤ epsThresholdZero net v hv ^ 2 :=
      pow_le_pow_left₀ (net.hε v).le h0 2
    rw [epsThresholdZero_sq, le_div_iff₀ (net.hσ v)] at hsq
    rw [div_le_div_iff₀ (eight_log_pos net) (net.hσ v)]
    linarith
  · have h1 : ¬ net.εStar v ≤ epsThresholdOne net v hv :=
      fun h ↦ h0 (h.trans (epsThresholdOne_le_epsThresholdZero net v hv))
    have hβ_eq : optimalBeta net v hv = fun _ ↦ 0 := by
      rw [optimalBeta]
      simp only [h1, h0, ↓reduceIte]
    have hCsq : optimalAlignedAmp net v hv ^ 2 = minNeighborPower net v hv :=
      optimalAlignedAmp_sq_of_not_le_thresholdOne net v hv h1
    rw [aircompSNR_def, aircompNoiseVariance_def, hβ_eq, hCsq]
    simp only [mul_zero, Finset.sum_const_zero, zero_add]
    symm
    apply min_eq_left
    have hgt : epsThresholdZero net v hv < net.εStar v := lt_of_not_ge h0
    have hsq : epsThresholdZero net v hv ^ 2 ≤ net.εStar v ^ 2 :=
      pow_le_pow_left₀ (epsThresholdZero_pos net v hv).le hgt.le 2
    rw [epsThresholdZero_sq, div_le_iff₀ (net.hσ v)] at hsq
    rw [div_le_div_iff₀ (net.hσ v) (eight_log_pos net)]
    linarith

/-- Global optimality of `(17)-(19)`: every feasible AirComp signaling scheme `(C, α, β)` has
SNR bounded above by `optimalAircompSNR net v hv`. -/
theorem aircompSNR_le_optimal (net : WirelessNetwork G) (v : V)
    (hv : (inNeighborFinset G v).Nonempty) (C : ℝ) (α β : V → ℝ)
    (hfeas : AircompFeasible net v C α β) :
    aircompSNR net C β v ≤ optimalAircompSNR net v hv := by
  have href := (aircompFeasible_iff_reformulated net v hv C β).mp ⟨α, hfeas⟩
  rw [optimalAircompSNR]
  exact le_min (aircompSNR_le_powerBound net v hv C β href)
    (aircompSNR_le_privacyBound net v hv C β href)

end OptimalSignaling

end Papers.arxiv_2208_06963

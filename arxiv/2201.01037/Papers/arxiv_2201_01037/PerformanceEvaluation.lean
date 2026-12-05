module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chenwu Zhang, Hancheng Lu, Zhuojia Gu,
   "Analysis and Optimization of Cache-Enabled mmWave HetNets with Integrated Access and
   Backhaul", arXiv:2201.01037 (v1), https://arxiv.org/abs/2201.01037. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_01037.AptBaselines
public import Papers.arxiv_2201_01037.BackhaulErrata
public import Papers.arxiv_2201_01037.CouplingErrata
public import Papers.arxiv_2201_01037.NoiseLimited
public import Papers.arxiv_2201_01037.SinrCoveragePointProcess
public import Papers.arxiv_2201_01037.SinrMonotonicity
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.Independence.Basic

/-!
# End-to-End Performance Evaluation, Comparative Statics, and Table-II Non-Vacuity

Wires the interference-aware SINR coverage probabilities (`sbsAccessCoverage`, `mbsAccessCoverage`,
`backhaulCoverage`) and noise-limited closed-form coverage (`noiseLimitedCoverageProb`) of
Section III-C into the Section III-D/IV Area Packet Throughput optimization framework (`hetNetApt`,
Proposition 3, Remark 4, JCSPA convergence, exact `O(C_max)` global maximization, and Section V-D
baselines), proves Section V comparative statics in Zipf skewness `γ_p` and caching power
coefficient `ω_ca`, and certifies joint non-vacuity on an explicit marked-PPP model under Table-II
parameters of Chenwu Zhang, Hancheng Lu, and Zhuojia Gu, *Analysis and Optimization of
Cache-Enabled mmWave HetNets with Integrated Access and Backhaul* (`arXiv:2201.01037v1`), under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2201.01037».tableII_W`, `Papers.«arxiv-2201.01037».tableII_P_s_max`,
  `Papers.«arxiv-2201.01037».tableII_P_m_tr`: Table-II simulation constants and transmit-power
  budget bounds (`tableII_P_s_max_bounds`, `tableII_P_m_tr_bounds`,
  `tableII_backhaulCoverage_lt_printedNegExp`).
* `Papers.«arxiv-2201.01037».sinrModelSbsCoverage`,
  `Papers.«arxiv-2201.01037».sinrModel_proposition3_strict_fullBudget_of_isMaxOn`,
  `Papers.«arxiv-2201.01037».sinrModel_optimization_suite`,
  `Papers.«arxiv-2201.01037».sinrModel_remark4_accessLimited_lt`: end-to-end optimization and
  coupling results on the interference-aware marked-PPP coverage probabilities under the fixed
  reference-power repair `0 ≤ P_s_ref` (cf. `CouplingErrata`).
* `Papers.«arxiv-2201.01037».noiseLimitedModelSbsCoverage`,
  `Papers.«arxiv-2201.01037».noiseLimitedModel_proposition3_strict_fullBudget_of_isMaxOn`,
  `Papers.«arxiv-2201.01037».noiseLimitedModel_optimization_suite`: end-to-end optimization on the
  noise-limited Proposition 2 closed-form coverage.
* `Papers.«arxiv-2201.01037».cacheHitRatio_mono_skew`,
  `Papers.«arxiv-2201.01037».optimalSpectrumApt_mono_skew`,
  `Papers.«arxiv-2201.01037».optimalJointApt_mono_skew`,
  `Papers.«arxiv-2201.01037».optimalJointApt_antiOn_omegaCa`,
  `Papers.«arxiv-2201.01037».optimalJointApt_gt_noCacheDsa_of_backhaulBottleneck`: Section V
  comparative statics and strict caching gain under backhaul bottlenecks.
* `Papers.«arxiv-2201.01037».tableII_markedPpp_joint_nonvacuity`: simultaneous intended-domain
  joint satisfaction across marked-PPP coverage realizations, Table-II power feasibility, global
  optimization, baseline dominance, JCSPA convergence, Remark 4 access-limited decrease,
  `mbsAccessCoverage` `P_s_tr`-coupling, Table-II noise-limited optimization, and the eq. (19)
  counterexample.

## Source correspondence

* Section V (`Alter_APT1211revise.tex:1085-1218`, Table II `\label{parameters}`): parameter
  settings, JCSPA convergence, cache/spectrum coupling, baseline comparisons, and comparative
  statics wrt `γ_p` and `ω_ca`.
* In Corollary 1 and Problem `P` (`Alter_APT1211revise.tex:795, 869, 901`), `P_m^{cov}(P_m^{tr})`
  is treated as independent of `(C, η, P_s^{tr})`, which holds verbatim for the Proposition 2
  noise-limited coverage (`noiseLimitedModel_*`), fails under exact coupled eqs. (6) and (17)
  (`CouplingErrata`), and is formalized for the interference-aware SINR instantiations
  (`sinrModel_*`) via the explicit fixed-reference-power repair `0 ≤ P_s_ref`.
-/

public section

namespace Papers.arxiv_2201_01037

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology

/-! ### Section 1: Table-II Simulation Parameters and Power Budget Bounds -/

/-- Table-II total mmWave bandwidth `W = 400 MHz` (`4e8 Hz`). -/
def tableII_W : ℝ := 4e8

/-- Table-II SBS spatial density `λ_s = 10^{-4} BSs/m²`. -/
def tableII_lam_s : ℝ := 1e-4

/-- Table-II MBS spatial density `λ_m = 4 × 10^{-5} BSs/m²`. -/
def tableII_lam_m : ℝ := 4e-5

/-- Table-II LOS path-loss intercept `A_L = 10^{-10}`. -/
def tableII_A_L : ℝ := 1e-10

/-- Table-II LOS path-loss exponent `α_L = 2`. -/
def tableII_alpha_L : ℝ := 2

/-- Table-II NLOS path-loss intercept `A_NL = 10^{-14}`. -/
def tableII_A_NL : ℝ := 1e-14

/-- Table-II NLOS path-loss exponent `α_NL = 4`. -/
def tableII_alpha_NL : ℝ := 4

/-- Table-II thermal noise power `N_0 = -90 dBm = 10^{-12} W`. -/
noncomputable def tableII_N_0 : ℝ := (10 : ℝ) ^ ((-90 : ℝ) / 10) * 1e-3

/-- Table-II SBS maximum power budget `P_s^{max} = 38.2 dBm`. -/
noncomputable def tableII_P_s_max : ℝ := (10 : ℝ) ^ ((38.2 : ℝ) / 10) * 1e-3

/-- Table-II MBS maximum power budget `P_m^{max} = 60 dBm = 1000 W`. -/
noncomputable def tableII_P_m_max : ℝ := (10 : ℝ) ^ ((60 : ℝ) / 10) * 1e-3

/-- Table-II SINR demodulation threshold `γ_0 = 10 dB = 10`. -/
noncomputable def tableII_gamma_0 : ℝ := (10 : ℝ) ^ ((10 : ℝ) / 10)

/-- Table-II SBS fixed circuit power `P_s^{fc} = 20 dBm = 0.1 W`. -/
noncomputable def tableII_P_s_fc : ℝ := (10 : ℝ) ^ ((20 : ℝ) / 10) * 1e-3

/-- Table-II MBS fixed circuit power `P_m^{fc} = 46 dBm`. -/
noncomputable def tableII_P_m_fc : ℝ := (10 : ℝ) ^ ((46 : ℝ) / 10) * 1e-3

/-- Table-II SBS power-amplifier/cooling factor `ρ_s = 1`. -/
def tableII_rho_s : ℝ := 1

/-- Table-II MBS power-amplifier/cooling factor `ρ_m = 1.5`. -/
def tableII_rho_m : ℝ := 1.5

/-- Table-II SBS association bias `B_s = 10`. -/
def tableII_B_s : ℝ := 10

/-- Table-II MBS association bias `B_m = 5`. -/
def tableII_B_m : ℝ := 5

/-- Table-II blockage density `β = 2 × 10^{-3}`. -/
def tableII_beta : ℝ := 2e-3

/-- Table-II antenna mainlobe beamwidth `θ = 30° = π / 6`. -/
noncomputable def tableII_theta : ℝ := π / 6

/-- Table-II antenna mainlobe gain `M = 10 dB = 10`. -/
noncomputable def tableII_M : ℝ := (10 : ℝ) ^ ((10 : ℝ) / 10)

/-- Table-II antenna sidelobe gain `m = -10 dB = 1 / 10`. -/
noncomputable def tableII_m : ℝ := (10 : ℝ) ^ ((-10 : ℝ) / 10)

/-- Table-II caching power coefficient `ω_ca = 6.25 × 10^{-12} W/bit`. -/
def tableII_omega_ca : ℝ := 6.25e-12

/-- Table-II equal file unit size `s = 100 MB = 8 × 10^{8} bits`. -/
def tableII_file_size : ℝ := 8e8

/-- Table-II file library size `F = 1000`. -/
def tableII_F : ℕ := 1000

/-- Table-II maximum SBS cache capacity `C_max = 800`. -/
def tableII_C_max : ℕ := 800

/-- Table-II default Zipf skewness `γ_p = 1.0`. -/
def tableII_gamma_p : ℝ := 1

/-- Table-II serving antenna beam gain `G_s = M * M = 100`. -/
noncomputable def tableII_G_s : ℝ := beamGainValue tableII_M tableII_m .mainMain

/-- Table-II serving MBS antenna beam gain `G_m = M * M = 100`. -/
noncomputable def tableII_G_m : ℝ := beamGainValue tableII_M tableII_m .mainMain

/-- Table-II full-budget MBS transmit power `(P_m^{max} - P_m^{fc} - ω_ca * s * F) / ρ_m`. -/
noncomputable def tableII_P_m_tr : ℝ :=
  fullBudgetTransmitPower tableII_P_m_max tableII_P_m_fc tableII_omega_ca tableII_file_size
    tableII_rho_m tableII_F

@[simp]
theorem tableII_N_0_eq : tableII_N_0 = 1e-12 := by
  simp only [tableII_N_0]
  rw [show (-90 : ℝ) / 10 = -((9 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
    Real.rpow_natCast]
  norm_num

@[simp]
theorem tableII_P_m_max_eq : tableII_P_m_max = 1000 := by
  simp only [tableII_P_m_max]
  rw [show (60 : ℝ) / 10 = (6 : ℕ) by norm_num, Real.rpow_natCast]
  norm_num

@[simp]
theorem tableII_gamma_0_eq : tableII_gamma_0 = 10 := by
  simp only [tableII_gamma_0, show (10 : ℝ) / 10 = 1 by norm_num, Real.rpow_one]

@[simp]
theorem tableII_P_s_fc_eq : tableII_P_s_fc = 0.1 := by
  simp only [tableII_P_s_fc]
  rw [show (20 : ℝ) / 10 = (2 : ℕ) by norm_num, Real.rpow_natCast]
  norm_num

@[simp]
theorem tableII_M_eq : tableII_M = 10 := by
  simp only [tableII_M, show (10 : ℝ) / 10 = 1 by norm_num, Real.rpow_one]

@[simp]
theorem tableII_m_eq : tableII_m = 1 / 10 := by
  simp only [tableII_m]
  rw [show (-10 : ℝ) / 10 = -1 by norm_num, Real.rpow_neg_one]
  norm_num

@[simp]
theorem tableII_G_s_eq : tableII_G_s = 100 := by
  simp [tableII_G_s, tableII_M_eq, tableII_m_eq]
  norm_num

@[simp]
theorem tableII_G_m_eq : tableII_G_m = 100 := by
  simp [tableII_G_m, tableII_M_eq, tableII_m_eq]
  norm_num

/-- Tight bounds `6 < tableII_P_s_max < 10` on the `38.2 dBm` Table-II SBS power budget. -/
theorem tableII_P_s_max_bounds : 6 < tableII_P_s_max ∧ tableII_P_s_max < 10 := by
  rw [tableII_P_s_max]
  refine ⟨?_, ?_⟩
  · have hpow : (6000 : ℝ) ^ (5 : ℕ) < ((10 : ℝ) ^ ((38.2 : ℝ) / 10)) ^ (5 : ℕ) := by
      rw [← Real.rpow_natCast ((10 : ℝ) ^ _), ← Real.rpow_mul (by norm_num),
        show (38.2 : ℝ) / 10 * (5 : ℕ) = (19 : ℝ) + 1 / 10 by norm_num,
        Real.rpow_add (by norm_num), show (19 : ℝ) = (19 : ℕ) by norm_num, Real.rpow_natCast]
      have h10 : (1 : ℝ) < (10 : ℝ) ^ (1 / 10 : ℝ) := Real.one_lt_rpow (by norm_num) (by norm_num)
      have h6 : (6000 : ℝ) ^ (5 : ℕ) < (10 : ℝ) ^ (19 : ℕ) := by norm_num
      linarith [mul_lt_mul_of_pos_left h10 (by positivity : (0 : ℝ) < (10 : ℝ) ^ (19 : ℕ))]
    have hlt := lt_of_pow_lt_pow_left₀ 5 (Real.rpow_nonneg (by norm_num) _) hpow
    linarith
  · have hlt : (10 : ℝ) ^ ((38.2 : ℝ) / 10) < (10 : ℝ) ^ (4 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
    rw [show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast] at hlt
    linarith

/-- Tight bounds `39 < tableII_P_m_fc < 40` on the `46 dBm` Table-II MBS circuit power. -/
theorem tableII_P_m_fc_bounds : 39 < tableII_P_m_fc ∧ tableII_P_m_fc < 40 := by
  rw [tableII_P_m_fc]
  have h10_5 : (39000 : ℝ) ^ (5 : ℕ) < ((10 : ℝ) ^ ((46 : ℝ) / 10)) ^ (5 : ℕ) ∧
      ((10 : ℝ) ^ ((46 : ℝ) / 10)) ^ (5 : ℕ) < (40000 : ℝ) ^ (5 : ℕ) := by
    rw [← Real.rpow_natCast ((10 : ℝ) ^ _), ← Real.rpow_mul (by norm_num),
      show (46 : ℝ) / 10 * (5 : ℕ) = (23 : ℕ) by norm_num, Real.rpow_natCast]
    constructor <;> norm_num
  have hlo := lt_of_pow_lt_pow_left₀ 5 (Real.rpow_nonneg (by norm_num) _) h10_5.1
  have hhi := lt_of_pow_lt_pow_left₀ 5 (by norm_num : (0 : ℝ) ≤ 40000) h10_5.2
  exact ⟨by linarith, by linarith⟩

/-- Table-II full-budget MBS transmit power satisfies `600 ≤ tableII_P_m_tr < 700`. -/
theorem tableII_P_m_tr_bounds : 600 ≤ tableII_P_m_tr ∧ tableII_P_m_tr < 700 := by
  obtain ⟨hlo, hhi⟩ := tableII_P_m_fc_bounds
  simp only [tableII_P_m_tr, fullBudgetTransmitPower_def, tableII_P_m_max_eq, tableII_omega_ca,
    tableII_file_size, tableII_F, tableII_rho_m]
  constructor <;> norm_num at * <;> linarith

/-- Every Table-II cache capacity `C ≤ C_max = 800` leaves positive SBS transmit power (`> 1.9 W`),
and `P_s^{fc} + ω_ca * s * C_max = 4.1 < tableII_P_s_max`. -/
theorem tableII_sbs_budget_bounds :
    tableII_P_s_fc + tableII_omega_ca * tableII_file_size * (tableII_C_max : ℝ) = 4.1 ∧
      tableII_P_s_fc + tableII_omega_ca * tableII_file_size * (tableII_C_max : ℝ) <
        tableII_P_s_max ∧
      tableII_P_s_fc + tableII_omega_ca * tableII_file_size < tableII_P_s_max := by
  obtain ⟨hlo, _⟩ := tableII_P_s_max_bounds
  have heq : tableII_P_s_fc + tableII_omega_ca * tableII_file_size * (tableII_C_max : ℝ) = 4.1 := by
    simp only [tableII_P_s_fc_eq, tableII_omega_ca, tableII_file_size, tableII_C_max]
    norm_num
  have heq1 : tableII_P_s_fc + tableII_omega_ca * tableII_file_size = 0.105 := by
    simp only [tableII_P_s_fc_eq, tableII_omega_ca, tableII_file_size]
    norm_num
  exact ⟨heq, by linarith, by linarith⟩

/-- Table-II specialization of the eq. (19) backhaul exponent counterexample (`BackhaulErrata`). -/
theorem tableII_backhaulCoverage_lt_printedNegExp :
    backhaulCoverage tableII_lam_m tableII_beta tableII_theta tableII_M tableII_m
        tableII_A_L tableII_alpha_L tableII_A_NL tableII_alpha_NL tableII_P_m_tr tableII_B_m
        tableII_G_m tableII_N_0 tableII_gamma_0 <
      printedNegExpBackhaulCoverage tableII_lam_m tableII_beta tableII_theta tableII_M tableII_m
        tableII_A_L tableII_alpha_L tableII_A_NL tableII_alpha_NL tableII_P_m_tr tableII_B_m
        tableII_G_m tableII_N_0 tableII_gamma_0 := by
  simp only [tableII_lam_m, tableII_beta, tableII_theta, tableII_M_eq, tableII_m_eq, tableII_A_L,
    tableII_alpha_L, tableII_A_NL, tableII_alpha_NL, tableII_B_m, tableII_G_m_eq, tableII_N_0_eq,
    tableII_gamma_0_eq]
  exact backhaulCoverage_lt_printedNegExp_of_ge tableII_P_m_tr_bounds.1

/-! ### Section 2: End-to-End Wiring of Interference-Aware SINR Coverage -/

/-- SBS downlink access SINR coverage curve `P_s_tr ↦ sbsAccessCoverage ... P_s_tr ...` for use
in Section IV/V APT optimization. -/
noncomputable def sinrModelSbsCoverage
    (lam_s lam_m β θ M m A_L α_L A_NL α_NL P_m_tr B_s B_m G_s N₀ γ : ℝ) : ℝ → ℝ :=
  fun P_s_tr ↦
    sbsAccessCoverage lam_s lam_m β θ M m A_L α_L A_NL α_NL P_s_tr P_m_tr B_s B_m G_s N₀ γ

@[simp]
theorem sinrModelSbsCoverage_apply
    (lam_s lam_m β θ M m A_L α_L A_NL α_NL P_m_tr B_s B_m G_s N₀ γ P_s_tr : ℝ) :
    sinrModelSbsCoverage lam_s lam_m β θ M m A_L α_L A_NL α_NL P_m_tr B_s B_m G_s N₀ γ P_s_tr =
      sbsAccessCoverage lam_s lam_m β θ M m A_L α_L A_NL α_NL P_s_tr P_m_tr B_s B_m G_s N₀ γ := by
  rfl

theorem sinrModelSbsCoverage_zero
    (lam_s lam_m β θ M m A_L α_L A_NL α_NL P_m_tr B_s B_m G_s N₀ γ : ℝ) :
    sinrModelSbsCoverage lam_s lam_m β θ M m A_L α_L A_NL α_NL P_m_tr B_s B_m G_s N₀ γ 0 = 0 :=
  sbsAccessCoverage_zero_power _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ le_rfl

/-- Strict full-budget necessity of Proposition 3 instantiated on the exact interference-aware
SINR coverage probabilities under the fixed-reference-power repair `0 ≤ P_s_ref` (cf.
`CouplingErrata`). -/
theorem sinrModel_proposition3_strict_fullBudget_of_isMaxOn
    {F C_max : ℕ} {γ_p lam_s lam_m W γ_0 β θ M m A_L α_L A_NL α_NL P_m_tr P_s_ref
      B_s B_m G_s G_m N₀ ρ_s P_s_fc ω_ca s P_s_max : ℝ} {x : ℕ × ℝ × ℝ}
    (hlams : 0 < lam_s) (hlamm : 0 < lam_m) (hβ : 0 ≤ β) (hθ0 : 0 ≤ θ) (hθ2π : θ ≤ 2 * π)
    (hM : 0 ≤ M) (hm : 0 ≤ m) (hAL : 0 < A_L) (hαL : 0 < α_L) (hANL : 0 < A_NL) (hαNL : 0 < α_NL)
    (hαL_exp : 0 < β ∨ 2 < α_L) (hαNL_exp : 2 < α_NL)
    (hPsref : 0 ≤ P_s_ref) (hPm : 0 < P_m_tr) (hBs : 0 < B_s) (hBm : 0 < B_m)
    (hGs : 0 < G_s) (hGm : 0 < G_m) (hN0 : 0 < N₀) (hW : 0 < W) (hγ0 : 0 < γ_0)
    (hρ : 0 < ρ_s) (hCmax1 : 1 ≤ C_max) (hCF : C_max ≤ F)
    (hbud1 : P_s_fc + ω_ca * s < P_s_max)
    (hx : FeasibleJointDecision ρ_s P_s_fc ω_ca s P_s_max C_max x)
    (hmax : IsMaxOn (fun z : ℕ × ℝ × ℝ ↦
        hetNetApt F γ_p lam_s lam_m W γ_0
          (backhaulCoverage lam_m β θ M m A_L α_L A_NL α_NL P_m_tr B_m G_m N₀ γ_0)
          (mbsAccessCoverage lam_s lam_m β θ M m A_L α_L A_NL α_NL P_s_ref P_m_tr B_s B_m G_m N₀
            γ_0)
          (sinrModelSbsCoverage lam_s lam_m β θ M m A_L α_L A_NL α_NL P_m_tr B_s B_m G_s N₀ γ_0)
          z.2.1 z.1 z.2.2)
      {z | FeasibleJointDecision ρ_s P_s_fc ω_ca s P_s_max C_max z} x) :
    bsTotalPower ρ_s x.2.2 P_s_fc ω_ca s x.1 = P_s_max ∧
      x.2.2 = fullBudgetTransmitPower P_s_max P_s_fc ω_ca s ρ_s x.1 := by
  have hbh := backhaulCoverage_pos hlamm hβ hθ0 hθ2π hM hm hAL hαL hANL hαNL hPm hBm hGm hN0.le
    hγ0.le (γ := γ_0)
  have hm_pos := mbsAccessCoverage_pos hlams.le hlamm hβ hθ0 hθ2π hM hm hAL hαL hANL hαNL
    hPsref hPm hBs.le hBm hGm hN0.le hγ0.le (γ := γ_0)
  have hPs0 : 0 ≤ sinrModelSbsCoverage lam_s lam_m β θ M m A_L α_L A_NL α_NL
      P_m_tr B_s B_m G_s N₀ γ_0 0 := by
    rw [sinrModelSbsCoverage_zero]
  have hPs_sm : StrictMonoOn
      (sinrModelSbsCoverage lam_s lam_m β θ M m A_L α_L A_NL α_NL P_m_tr B_s B_m G_s N₀ γ_0)
      (Ici 0) :=
    sbsAccessCoverage_strictMonoOn_power hlams hlamm.le hβ hθ0 hθ2π hM hm hAL hαL hANL hαNL
      hαL_exp hαNL_exp hPm.le hBs hBm.le hGs hN0 hγ0
  exact proposition3_strict_fullBudget_of_isMaxOn hρ hW hγ0 hlams hlamm hCmax1 hCF hbud1 hbh
    hm_pos.le hPs0 hPs_sm hx hmax

/-- Exact global optimality, JCSPA convergence, and four-baseline dominance for the
interference-aware marked-PPP SINR coverage model under the fixed-reference-power repair
`0 ≤ P_s_ref` (cf. `CouplingErrata`). -/
theorem sinrModel_optimization_suite
    {F C_max C_0 iterMax : ℕ} {γ_p lam_s lam_m W γ_0 β θ M m A_L α_L A_NL α_NL P_m_tr P_s_ref
      B_s B_m G_s G_m N₀ ρ_s P_s_fc ω_ca s P_s_max ε : ℝ}
    (hlams : 0 < lam_s) (hlamm : 0 < lam_m) (hβ : 0 ≤ β) (hθ0 : 0 ≤ θ) (hθ2π : θ ≤ 2 * π)
    (hM : 0 ≤ M) (hm : 0 ≤ m) (hAL : 0 < A_L) (hαL : 0 < α_L) (hANL : 0 < A_NL) (hαNL : 0 < α_NL)
    (hαL_exp : 0 < β ∨ 2 < α_L) (hαNL_exp : 2 < α_NL)
    (hPsref : 0 ≤ P_s_ref) (hPm : 0 < P_m_tr) (hBs : 0 < B_s) (hBm : 0 < B_m)
    (hGs : 0 < G_s) (hGm : 0 < G_m) (hN0 : 0 < N₀) (hW : 0 < W) (hγ0 : 0 < γ_0)
    (hρ : 0 < ρ_s) (hF : 0 < F) (hCF : C_max ≤ F) (hγ_p : 0 ≤ γ_p)
    (hbud : P_s_fc + ω_ca * s * (C_max : ℝ) ≤ P_s_max)
    (hfc : P_s_fc ≤ P_s_max)
    (hC0 : C_0 ∈ feasibleCacheFinset P_s_max P_s_fc ω_ca s ρ_s C_max) (hε : 0 ≤ ε) :
    let P_cov_bh := backhaulCoverage lam_m β θ M m A_L α_L A_NL α_NL P_m_tr B_m G_m N₀ γ_0
    let P_cov_m := mbsAccessCoverage lam_s lam_m β θ M m A_L α_L A_NL α_NL P_s_ref P_m_tr
      B_s B_m G_m N₀ γ_0
    let P_cov_s := sinrModelSbsCoverage lam_s lam_m β θ M m A_L α_L A_NL α_NL
      P_m_tr B_s B_m G_s N₀ γ_0
    let xStar := optimalJointDecision F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
      P_s_max P_s_fc ω_ca s ρ_s C_max
    let opt := optimalJointApt F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
      P_s_max P_s_fc ω_ca s ρ_s C_max
    let solver := exactGcdpaSolver F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
      P_s_max P_s_fc ω_ca s ρ_s C_max
    let out := jcspaRun F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
      P_s_max P_s_fc ω_ca s ρ_s solver iterMax ε C_0
    FeasibleJointDecision ρ_s P_s_fc ω_ca s P_s_max C_max xStar ∧
      hetNetApt F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s xStar.2.1 xStar.1 xStar.2.2 =
        opt ∧
      IsMaxOn (fun z : ℕ × ℝ × ℝ ↦
          hetNetApt F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s z.2.1 z.1 z.2.2)
        {z | FeasibleJointDecision ρ_s P_s_fc ω_ca s P_s_max C_max z} xStar ∧
      out.t ≤ C_max + 1 ∧
      (C_max + 1 ≤ iterMax → |out.apt2 - out.apt1| ≤ ε) ∧
      noCacheDsaApt F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
        P_s_max P_s_fc ω_ca s ρ_s ≤ opt ∧
      optimalCacheFsaApt F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
        P_s_max P_s_fc ω_ca s ρ_s C_max ≤ opt ∧
      fullCacheDsaApt F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
        P_s_max P_s_fc ω_ca s ρ_s C_max ≤ opt ∧
      uniformCacheDsaApt F lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
        P_s_max P_s_fc ω_ca s ρ_s C_max ≤ opt := by
  intro P_cov_bh P_cov_m P_cov_s xStar opt solver out
  have hbh := backhaulCoverage_pos hlamm hβ hθ0 hθ2π hM hm hAL hαL hANL hαNL hPm hBm hGm hN0.le
    hγ0.le (γ := γ_0)
  have hm_pos : 0 < P_cov_m :=
    mbsAccessCoverage_pos hlams.le hlamm hβ hθ0 hθ2π hM hm hAL hαL hANL hαNL
      hPsref hPm hBs.le hBm hGm hN0.le hγ0.le
  have hPs0 : 0 ≤ P_cov_s 0 := by dsimp only [P_cov_s]; rw [sinrModelSbsCoverage_zero]
  have hPs_mono : MonotoneOn P_cov_s (Ici 0) :=
    sbsAccessCoverage_monoOn_power hlams.le hlamm.le hβ hθ0 hθ2π hM hm hAL hαL hANL hαNL
      hαL_exp hαNL_exp hPm.le hBs hBm.le hGs hN0.le hγ0.le
  have hPs_all : ∀ P_tr ≥ 0, 0 ≤ P_cov_s P_tr := fun P_tr _ ↦
    sbsAccessCoverage_nonneg hlams.le hβ
  have hPsS : ∀ c ∈ feasibleCacheFinset P_s_max P_s_fc ω_ca s ρ_s C_max,
      0 ≤ P_cov_s (fullBudgetTransmitPower P_s_max P_s_fc ω_ca s ρ_s c) := fun c _ ↦
    sbsAccessCoverage_nonneg hlams.le hβ
  obtain ⟨hFeas, hVal, hMax⟩ := exactProfileOpt_isGlobalMax (γ_p := γ_p) (ω_ca := ω_ca) (s := s)
    (C_max := C_max) hF hρ hfc hlams.le hlamm hW hγ0 hbh hm_pos.le hPs0 hPs_mono
  have hTerm := jcspaRun_terminates_le_cmax solver hF hlams.le hlamm hW hγ0 hbh hm_pos.le hPsS
    feasibleCacheFinset_subset_Iic hC0 hε (iterMax := iterMax) (ε := ε)
  refine ⟨hFeas, hVal, hMax, hTerm.2.1, hTerm.2.2.2,
    noCacheDsaApt_le_optimalJointApt hρ hfc,
    optimalCacheFsaApt_le_optimalJointApt hF hρ hfc hlams.le hlamm hW hγ0 hbh hm_pos.le hPs_all,
    fullCacheDsaApt_le_optimalJointApt hρ hbud,
    uniformCacheDsaApt_le_optimalJointApt hρ hfc hγ_p hCF hlams.le hW.le hγ0.le hPs_all⟩

/-- Section V-B / Remark 4 instantiation on the SINR model under the fixed-reference-power repair
`0 ≤ P_s_ref`: for small access spectrum partition
`0 < η ≤ (lam_m * P_cov_bh) / (lam_m * P_cov_bh + lam_s)`, increasing feasible cache capacity
strictly decreases `reducedHetNetApt` while keeping `0 < reducedHetNetApt ... η C₂`. -/
theorem sinrModel_remark4_accessLimited_lt
    {F C₁ C₂ : ℕ} {γ_p lam_s lam_m W γ_0 β θ M m A_L α_L A_NL α_NL P_m_tr P_s_ref
      B_s B_m G_s G_m N₀ ρ_s P_s_fc ω_ca s P_s_max η : ℝ}
    (hlams : 0 < lam_s) (hlamm : 0 < lam_m) (hβ : 0 ≤ β) (hθ0 : 0 ≤ θ) (hθ2π : θ ≤ 2 * π)
    (hM : 0 ≤ M) (hm : 0 ≤ m) (hAL : 0 < A_L) (hαL : 0 < α_L) (hANL : 0 < A_NL) (hαNL : 0 < α_NL)
    (hαL_exp : 0 < β ∨ 2 < α_L) (hαNL_exp : 2 < α_NL)
    (hPsref : 0 ≤ P_s_ref) (hPm : 0 < P_m_tr) (hBs : 0 < B_s) (hBm : 0 < B_m)
    (hGs : 0 < G_s) (hGm : 0 < G_m) (hN0 : 0 < N₀) (hW : 0 < W) (hγ0 : 0 < γ_0)
    (hρ : 0 < ρ_s) (hω : 0 < ω_ca) (hs : 0 < s)
    (hC12 : C₁ < C₂) (hC1_lt : C₁ < F)
    (hfeas2 : 0 ≤ fullBudgetTransmitPower P_s_max P_s_fc ω_ca s ρ_s C₂)
    (hη_pos : 0 < η)
    (hη_ub : η ≤ (lam_m * backhaulCoverage lam_m β θ M m A_L α_L A_NL α_NL
        P_m_tr B_m G_m N₀ γ_0) /
      (lam_m * backhaulCoverage lam_m β θ M m A_L α_L A_NL α_NL P_m_tr B_m G_m N₀ γ_0 + lam_s)) :
    let P_cov_bh := backhaulCoverage lam_m β θ M m A_L α_L A_NL α_NL P_m_tr B_m G_m N₀ γ_0
    let P_cov_m := mbsAccessCoverage lam_s lam_m β θ M m A_L α_L A_NL α_NL P_s_ref P_m_tr
      B_s B_m G_m N₀ γ_0
    let P_cov_s := sinrModelSbsCoverage lam_s lam_m β θ M m A_L α_L A_NL α_NL
      P_m_tr B_s B_m G_s N₀ γ_0
    0 < reducedHetNetApt F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
        P_s_max P_s_fc ω_ca s ρ_s η C₂ ∧
      reducedHetNetApt F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
          P_s_max P_s_fc ω_ca s ρ_s η C₂ <
        reducedHetNetApt F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
          P_s_max P_s_fc ω_ca s ρ_s η C₁ := by
  intro P_cov_bh P_cov_m P_cov_s
  have hPs_sm : StrictMonoOn P_cov_s (Ici 0) :=
    sbsAccessCoverage_strictMonoOn_power hlams hlamm.le hβ hθ0 hθ2π hM hm hAL hαL hANL hαNL
      hαL_exp hαNL_exp hPm.le hBs hBm.le hGs hN0 hγ0
  have hbh_pos : 0 < P_cov_bh :=
    backhaulCoverage_pos hlamm hβ hθ0 hθ2π hM hm hAL hαL hANL hαNL hPm hBm hGm hN0.le hγ0.le
  have hm_pos : 0 < P_cov_m :=
    mbsAccessCoverage_pos hlams.le hlamm hβ hθ0 hθ2π hM hm hAL hαL hANL hαNL
      hPsref hPm hBs.le hBm hGm hN0.le hγ0.le
  have hden_pos : 0 < lam_m * P_cov_bh + lam_s := by positivity
  have hη_lt1 : η < 1 :=
    hη_ub.trans_lt ((div_lt_one hden_pos).mpr (lt_add_of_pos_right _ hlams))
  have hη_mul : lam_s * η ≤ lam_m * (1 - η) * P_cov_bh := by
    have h1 := (le_div_iff₀ hden_pos).mp hη_ub
    linarith
  have hPs1_le1 : P_cov_s (fullBudgetTransmitPower P_s_max P_s_fc ω_ca s ρ_s C₁) ≤ 1 :=
    (sbsAccessCoverage_lt_one hlams.le hlamm.le hβ hθ0 hθ2π hM hm hAL hαL hANL hαNL
      hPm.le hBs hBm.le hGs hN0 hγ0).le
  have hF0 : 0 < F := lt_of_le_of_lt (Nat.zero_le C₁) hC1_lt
  have hph_le : cacheHitRatio F γ_p C₁ ≤ 1 := cacheHitRatio_le_one hF0 γ_p C₁
  have h1ph_nn : 0 ≤ 1 - cacheHitRatio F γ_p C₁ := sub_nonneg.mpr hph_le
  have hlog_pos : 0 < Real.logb 2 (1 + γ_0) := Real.logb_pos one_lt_two (by linarith)
  have hpos2 : 0 < reducedHetNetApt F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
      P_s_max P_s_fc ω_ca s ρ_s η C₂ := by
    have h1η_nn : 0 ≤ 1 - η := sub_nonneg.mpr hη_lt1.le
    have hph2_nn : 0 ≤ cacheHitRatio F γ_p C₂ := cacheHitRatio_nonneg F γ_p C₂
    have h1ph2_nn : 0 ≤ 1 - cacheHitRatio F γ_p C₂ :=
      sub_nonneg.mpr (cacheHitRatio_le_one hF0 γ_p C₂)
    have hPs2_nn : 0 ≤ P_cov_s (fullBudgetTransmitPower P_s_max P_s_fc ω_ca s ρ_s C₂) :=
      sbsAccessCoverage_nonneg hlams.le hβ
    have hA1_nn : 0 ≤ aptCoeffA1 lam_m W γ_0 * (1 - cacheHitRatio F γ_p C₂) *
        (1 - η) * P_cov_bh := by
      rw [aptCoeffA1_apply]; positivity
    have hA2_nn : 0 ≤ aptCoeffA2 lam_s W γ_0 * cacheHitRatio F γ_p C₂ * η *
        P_cov_s (fullBudgetTransmitPower P_s_max P_s_fc ω_ca s ρ_s C₂) := by
      rw [aptCoeffA2_apply]; positivity
    have hA2'_nn : 0 ≤ aptCoeffA2 lam_s W γ_0 * η *
        P_cov_s (fullBudgetTransmitPower P_s_max P_s_fc ω_ca s ρ_s C₂) := by
      rw [aptCoeffA2_apply]; positivity
    have hA3_pos : 0 < aptCoeffA3 lam_m W γ_0 * η * P_cov_m := by
      rw [aptCoeffA3_apply]; positivity
    rw [reducedHetNetApt_eq_min_branches, reducedBackhaulBranch_def, reducedAccessBranch_def,
      aptBackhaulBranch_def, aptBackhaulBranchWithHitRatio_def, aptAccessBranch_def]
    exact lt_min (by linarith) (by linarith)
  have hbranch_le :
      reducedAccessBranch lam_s lam_m W γ_0 P_cov_m P_cov_s P_s_max P_s_fc ω_ca s ρ_s η C₁ ≤
        reducedBackhaulBranch F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
          P_s_max P_s_fc ω_ca s ρ_s η C₁ := by
    simp only [reducedAccessBranch_def, reducedBackhaulBranch_def, aptAccessBranch_def,
      aptBackhaulBranch_def, aptBackhaulBranchWithHitRatio_def, aptCoeffA1_apply, aptCoeffA2_apply,
      aptCoeffA3_apply]
    have hrate : lam_s * η * P_cov_s (fullBudgetTransmitPower P_s_max P_s_fc ω_ca s ρ_s C₁) ≤
        lam_m * (1 - η) * P_cov_bh :=
      (mul_le_of_le_one_right (mul_nonneg hlams.le hη_pos.le) hPs1_le1).trans hη_mul
    have hscaled : (1 - cacheHitRatio F γ_p C₁) *
          (lam_s * η * P_cov_s (fullBudgetTransmitPower P_s_max P_s_fc ω_ca s ρ_s C₁)) ≤
        (1 - cacheHitRatio F γ_p C₁) * (lam_m * (1 - η) * P_cov_bh) :=
      mul_le_mul_of_nonneg_left hrate h1ph_nn
    have hmulW := mul_le_mul_of_nonneg_left hscaled (mul_nonneg hW.le hlog_pos.le)
    linarith
  exact ⟨hpos2, remark4_reducedHetNetApt_lt_of_accessLimited hρ hω hs hlams hW hγ0 hη_pos hPs_sm
    hC12 hfeas2 hbranch_le⟩

/-! ### Section 3: End-to-End Wiring of Noise-Limited Coverage (Proposition 2) -/

/-- Noise-limited Proposition 2 SBS access coverage curve `P_s_tr ↦ noiseLimitedCoverageProb ...`.
-/
noncomputable def noiseLimitedModelSbsCoverage
    (lam_s β A_L α_L A_NL α_NL B_s G_s σ_sq γ : ℝ) : ℝ → ℝ :=
  fun P_s_tr ↦ noiseLimitedCoverageProb lam_s β A_L α_L A_NL α_NL P_s_tr B_s G_s σ_sq γ

@[simp]
theorem noiseLimitedModelSbsCoverage_apply
    (lam_s β A_L α_L A_NL α_NL B_s G_s σ_sq γ P_s_tr : ℝ) :
    noiseLimitedModelSbsCoverage lam_s β A_L α_L A_NL α_NL B_s G_s σ_sq γ P_s_tr =
      noiseLimitedCoverageProb lam_s β A_L α_L A_NL α_NL P_s_tr B_s G_s σ_sq γ := by rfl

/-- Strict full-budget necessity of Proposition 3 instantiated on the repaired Proposition 2
noise-limited closed-form coverage probabilities. -/
theorem noiseLimitedModel_proposition3_strict_fullBudget_of_isMaxOn
    {F C_max : ℕ} {γ_p lam_s lam_m W γ_0 β A_L α_L A_NL α_NL P_m_tr B_s B_m G_s G_m σ_sq
      ρ_s P_s_fc ω_ca s P_s_max : ℝ} {x : ℕ × ℝ × ℝ}
    (hlams : 0 < lam_s) (hlamm : 0 < lam_m) (hβ : 0 ≤ β)
    (hAL : 0 < A_L) (hαL : 0 < α_L) (hANL : 0 < A_NL) (hαNL : 0 < α_NL)
    (hPm : 0 < P_m_tr) (hBs : 0 < B_s) (hBm : 0 < B_m) (hGs : 0 < G_s) (hGm : 0 < G_m)
    (hσ : 0 < σ_sq) (hW : 0 < W) (hγ0 : 0 < γ_0)
    (hρ : 0 < ρ_s) (hCmax1 : 1 ≤ C_max) (hCF : C_max ≤ F)
    (hbud1 : P_s_fc + ω_ca * s < P_s_max)
    (hx : FeasibleJointDecision ρ_s P_s_fc ω_ca s P_s_max C_max x)
    (hmax : IsMaxOn (fun z : ℕ × ℝ × ℝ ↦
        hetNetApt F γ_p lam_s lam_m W γ_0
          (noiseLimitedCoverageProb lam_m β A_L α_L A_NL α_NL P_m_tr B_m G_m σ_sq γ_0)
          (noiseLimitedCoverageProb lam_m β A_L α_L A_NL α_NL P_m_tr B_m G_m σ_sq γ_0)
          (noiseLimitedModelSbsCoverage lam_s β A_L α_L A_NL α_NL B_s G_s σ_sq γ_0)
          z.2.1 z.1 z.2.2)
      {z | FeasibleJointDecision ρ_s P_s_fc ω_ca s P_s_max C_max z} x) :
    bsTotalPower ρ_s x.2.2 P_s_fc ω_ca s x.1 = P_s_max ∧
      x.2.2 = fullBudgetTransmitPower P_s_max P_s_fc ω_ca s ρ_s x.1 := by
  have hm_pos := noiseLimitedCoverageProb_pos hlamm hβ hAL hαL hANL hαNL hPm hBm hGm hσ hγ0
  have hPs0 : 0 ≤ noiseLimitedModelSbsCoverage lam_s β A_L α_L A_NL α_NL B_s G_s σ_sq γ_0 0 :=
    by simp [noiseLimitedModelSbsCoverage, noiseLimitedCoverageProb_def]
  have hPs_sm : StrictMonoOn
      (noiseLimitedModelSbsCoverage lam_s β A_L α_L A_NL α_NL B_s G_s σ_sq γ_0) (Ici 0) :=
    noiseLimitedCoverageProb_strictMonoOn_power hlams hβ hAL hαL hANL hαNL hBs hGs hσ hγ0
  exact proposition3_strict_fullBudget_of_isMaxOn hρ hW hγ0 hlams hlamm hCmax1 hCF hbud1 hm_pos
    hm_pos.le hPs0 hPs_sm hx hmax

/-- Global optimality, JCSPA convergence, and four-baseline dominance for the repaired
Proposition 2 noise-limited closed-form coverage model. -/
theorem noiseLimitedModel_optimization_suite
    {F C_max C_0 iterMax : ℕ} {γ_p lam_s lam_m W γ_0 β A_L α_L A_NL α_NL P_m_tr
      B_s B_m G_s G_m σ_sq ρ_s P_s_fc ω_ca s P_s_max ε : ℝ}
    (hlams : 0 < lam_s) (hlamm : 0 < lam_m) (hβ : 0 ≤ β)
    (hAL : 0 < A_L) (hαL : 0 < α_L) (hANL : 0 < A_NL) (hαNL : 0 < α_NL)
    (hPm : 0 < P_m_tr) (hBs : 0 < B_s) (hBm : 0 < B_m) (hGs : 0 < G_s) (hGm : 0 < G_m)
    (hσ : 0 < σ_sq) (hW : 0 < W) (hγ0 : 0 < γ_0)
    (hρ : 0 < ρ_s) (hF : 0 < F) (hCF : C_max ≤ F) (hγ_p : 0 ≤ γ_p)
    (hbud : P_s_fc + ω_ca * s * (C_max : ℝ) ≤ P_s_max)
    (hfc : P_s_fc ≤ P_s_max)
    (hC0 : C_0 ∈ feasibleCacheFinset P_s_max P_s_fc ω_ca s ρ_s C_max) (hε : 0 ≤ ε) :
    let P_cov_m := noiseLimitedCoverageProb lam_m β A_L α_L A_NL α_NL P_m_tr B_m G_m σ_sq γ_0
    let P_cov_s := noiseLimitedModelSbsCoverage lam_s β A_L α_L A_NL α_NL B_s G_s σ_sq γ_0
    let xStar := optimalJointDecision F γ_p lam_s lam_m W γ_0 P_cov_m P_cov_m P_cov_s
      P_s_max P_s_fc ω_ca s ρ_s C_max
    let opt := optimalJointApt F γ_p lam_s lam_m W γ_0 P_cov_m P_cov_m P_cov_s
      P_s_max P_s_fc ω_ca s ρ_s C_max
    let solver := exactGcdpaSolver F γ_p lam_s lam_m W γ_0 P_cov_m P_cov_m P_cov_s
      P_s_max P_s_fc ω_ca s ρ_s C_max
    let out := jcspaRun F γ_p lam_s lam_m W γ_0 P_cov_m P_cov_m P_cov_s
      P_s_max P_s_fc ω_ca s ρ_s solver iterMax ε C_0
    FeasibleJointDecision ρ_s P_s_fc ω_ca s P_s_max C_max xStar ∧
      hetNetApt F γ_p lam_s lam_m W γ_0 P_cov_m P_cov_m P_cov_s xStar.2.1 xStar.1 xStar.2.2 =
        opt ∧
      IsMaxOn (fun z : ℕ × ℝ × ℝ ↦
          hetNetApt F γ_p lam_s lam_m W γ_0 P_cov_m P_cov_m P_cov_s z.2.1 z.1 z.2.2)
        {z | FeasibleJointDecision ρ_s P_s_fc ω_ca s P_s_max C_max z} xStar ∧
      out.t ≤ C_max + 1 ∧
      (C_max + 1 ≤ iterMax → |out.apt2 - out.apt1| ≤ ε) ∧
      noCacheDsaApt F γ_p lam_s lam_m W γ_0 P_cov_m P_cov_m P_cov_s
        P_s_max P_s_fc ω_ca s ρ_s ≤ opt ∧
      optimalCacheFsaApt F γ_p lam_s lam_m W γ_0 P_cov_m P_cov_m P_cov_s
        P_s_max P_s_fc ω_ca s ρ_s C_max ≤ opt ∧
      fullCacheDsaApt F γ_p lam_s lam_m W γ_0 P_cov_m P_cov_m P_cov_s
        P_s_max P_s_fc ω_ca s ρ_s C_max ≤ opt ∧
      uniformCacheDsaApt F lam_s lam_m W γ_0 P_cov_m P_cov_m P_cov_s
        P_s_max P_s_fc ω_ca s ρ_s C_max ≤ opt := by
  intro P_cov_m P_cov_s xStar opt solver out
  have hm_pos := noiseLimitedCoverageProb_pos hlamm hβ hAL hαL hANL hαNL hPm hBm hGm hσ hγ0
  have hPs0 : 0 ≤ P_cov_s 0 := by
    dsimp only [P_cov_s]
    rw [noiseLimitedModelSbsCoverage_apply,
      noiseLimitedCoverageProb_zero_power _ _ _ _ _ _ _ _ _ _ le_rfl]
  have hPs_sm : StrictMonoOn P_cov_s (Ici 0) :=
    noiseLimitedCoverageProb_strictMonoOn_power hlams hβ hAL hαL hANL hαNL hBs hGs hσ hγ0
  have hPs_all : ∀ P_tr ≥ 0, 0 ≤ P_cov_s P_tr := fun P_tr _ ↦
    noiseLimitedCoverageProb_nonneg P_tr hlams.le hβ hAL hαL hANL hαNL hBs hGs hσ hγ0
  have hPsS : ∀ c ∈ feasibleCacheFinset P_s_max P_s_fc ω_ca s ρ_s C_max,
      0 ≤ P_cov_s (fullBudgetTransmitPower P_s_max P_s_fc ω_ca s ρ_s c) := fun c hc ↦
    hPs_all _ (mem_feasibleCacheFinset.mp hc).2
  obtain ⟨hFeas, hVal, hMax⟩ := exactProfileOpt_isGlobalMax (γ_p := γ_p) (ω_ca := ω_ca) (s := s)
    (C_max := C_max) hF hρ hfc hlams.le hlamm hW hγ0 hm_pos hm_pos.le hPs0 hPs_sm.monotoneOn
  have hTerm := jcspaRun_terminates_le_cmax solver hF hlams.le hlamm hW hγ0 hm_pos hm_pos.le
    hPsS feasibleCacheFinset_subset_Iic hC0 hε (iterMax := iterMax) (ε := ε)
  refine ⟨hFeas, hVal, hMax, hTerm.2.1, hTerm.2.2.2,
    noCacheDsaApt_le_optimalJointApt hρ hfc,
    optimalCacheFsaApt_le_optimalJointApt hF hρ hfc hlams.le hlamm hW hγ0 hm_pos hm_pos.le hPs_all,
    fullCacheDsaApt_le_optimalJointApt hρ hbud,
    uniformCacheDsaApt_le_optimalJointApt hρ hfc hγ_p hCF hlams.le hW.le hγ0.le hPs_all⟩

/-! ### Section 4: Section V Comparative Statics (Zipf Skewness `γ_p`, `ω_ca`, and Gain) -/

/-- For any library size `F`, cache capacity `C`, and Zipf skewnesses `γ₁ ≤ γ₂`, popularity-first
caching achieves a monotone cache hit ratio `cacheHitRatio F γ₁ C ≤ cacheHitRatio F γ₂ C`
(Chebyshev weighted-ratio inequality). -/
theorem cacheHitRatio_mono_skew (F C : ℕ) {γ₁ γ₂ : ℝ} (hγ : γ₁ ≤ γ₂) :
    cacheHitRatio F γ₁ C ≤ cacheHitRatio F γ₂ C := by
  rcases eq_or_lt_of_le (Nat.zero_le F) with rfl | hF
  · simp [cacheHitRatio_def]
  rcases le_or_gt F C with hFC | hCF
  · have h1 (γ : ℝ) : cacheHitRatio F γ C = 1 :=
      le_antisymm (cacheHitRatio_le_one hF γ C)
        ((cacheHitRatio_self hF γ).symm.trans_le (cacheHitRatio_mono F γ hFC))
    rw [h1 γ₁, h1 γ₂]
  · rcases eq_or_lt_of_le (Nat.zero_le C) with rfl | hC
    · simp
    rw [cacheHitRatio_eq_sum_div γ₁ hCF.le, cacheHitRatio_eq_sum_div γ₂ hCF.le]
    have hden1 : 0 < ∑ g ∈ Finset.Icc 1 F, (g : ℝ) ^ (-γ₁) := by
      rw [← TauCeti.Probability.finiteZipfNormalizer_def]
      exact TauCeti.Probability.finiteZipfNormalizer_pos hF γ₁
    have hden2 : 0 < ∑ g ∈ Finset.Icc 1 F, (g : ℝ) ^ (-γ₂) := by
      rw [← TauCeti.Probability.finiteZipfNormalizer_def]
      exact TauCeti.Probability.finiteZipfNormalizer_pos hF γ₂
    rw [div_le_div_iff₀ hden1 hden2]
    have hsplit : Finset.Icc 1 F = Finset.Icc 1 C ∪ Finset.Icc (C + 1) F := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 C) (Finset.Icc (C + 1) F) := by
      rw [Finset.disjoint_left]; intro x hx₁ hx₂
      simp only [Finset.mem_Icc] at hx₁ hx₂; omega
    simp only [hsplit, Finset.sum_union hdisj]
    set S11 := ∑ f ∈ Finset.Icc 1 C, (f : ℝ) ^ (-γ₁)
    set S12 := ∑ g ∈ Finset.Icc (C + 1) F, (g : ℝ) ^ (-γ₁)
    set S21 := ∑ f ∈ Finset.Icc 1 C, (f : ℝ) ^ (-γ₂)
    set S22 := ∑ g ∈ Finset.Icc (C + 1) F, (g : ℝ) ^ (-γ₂)
    set K := (C : ℝ) ^ (γ₁ - γ₂)
    have hCpos : (0 : ℝ) < C := Nat.cast_pos.mpr hC
    have hlow : ∀ f ∈ Finset.Icc 1 C, K * (f : ℝ) ^ (-γ₁) ≤ (f : ℝ) ^ (-γ₂) := by
      intro f hf; simp only [Finset.mem_Icc] at hf
      have hfpos : (0 : ℝ) < f := Nat.cast_pos.mpr hf.1
      have hpow_le : K ≤ (f : ℝ) ^ (γ₁ - γ₂) :=
        Real.rpow_le_rpow_of_nonpos hfpos (Nat.cast_le.mpr hf.2) (by linarith)
      have hmul := mul_le_mul_of_nonneg_right hpow_le (Real.rpow_nonneg hfpos.le (-γ₁))
      rw [← Real.rpow_add hfpos, show γ₁ - γ₂ + -γ₁ = -γ₂ by ring] at hmul
      exact hmul
    have hhigh : ∀ g ∈ Finset.Icc (C + 1) F, (g : ℝ) ^ (-γ₂) ≤ K * (g : ℝ) ^ (-γ₁) := by
      intro g hg; simp only [Finset.mem_Icc] at hg
      have hgpos : (0 : ℝ) < g := Nat.cast_pos.mpr (by omega)
      have hpow_le : (g : ℝ) ^ (γ₁ - γ₂) ≤ K :=
        Real.rpow_le_rpow_of_nonpos hCpos (Nat.cast_le.mpr (by omega)) (by linarith)
      have hmul := mul_le_mul_of_nonneg_right hpow_le (Real.rpow_nonneg hgpos.le (-γ₁))
      rw [← Real.rpow_add hgpos, show γ₁ - γ₂ + -γ₁ = -γ₂ by ring] at hmul
      exact hmul
    have hS1_bound : K * S11 ≤ S21 := by
      calc K * S11 = ∑ f ∈ Finset.Icc 1 C, K * (f : ℝ) ^ (-γ₁) := Finset.mul_sum _ _ _
        _ ≤ S21 := Finset.sum_le_sum hlow
    have hS2_bound : S22 ≤ K * S12 := by
      calc S22 ≤ ∑ g ∈ Finset.Icc (C + 1) F, K * (g : ℝ) ^ (-γ₁) := Finset.sum_le_sum hhigh
        _ = K * S12 := (Finset.mul_sum _ _ _).symm
    have hS11_nn : 0 ≤ S11 := Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hS12_nn : 0 ≤ S12 := Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hmid : S11 * S22 ≤ S21 * S12 := calc
      S11 * S22 ≤ S11 * (K * S12) := mul_le_mul_of_nonneg_left hS2_bound hS11_nn
      _ = (K * S11) * S12 := by ring
      _ ≤ S21 * S12 := mul_le_mul_of_nonneg_right hS1_bound hS12_nn
    nlinarith

/-- Monotonicity of `optimalSpectrumApt` wrt Zipf skewness `γ_p` (Section V-B/E). -/
theorem optimalSpectrumApt_mono_skew
    {F C : ℕ} {γ₁ γ₂ lam_s lam_m W γ_0 P_cov_bh P_cov_m P_s_max P_s_fc ω_ca s ρ_s : ℝ}
    {P_cov_s : ℝ → ℝ}
    (hγ : γ₁ ≤ γ₂) (hlam_s : 0 ≤ lam_s) (hW : 0 ≤ W) (hγ0 : 0 ≤ γ_0)
    (hPs : 0 ≤ P_cov_s (fullBudgetTransmitPower P_s_max P_s_fc ω_ca s ρ_s C)) :
    optimalSpectrumApt F γ₁ lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
        P_s_max P_s_fc ω_ca s ρ_s C ≤
      optimalSpectrumApt F γ₂ lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
        P_s_max P_s_fc ω_ca s ρ_s C := by
  have hlog : 0 ≤ Real.logb 2 (1 + γ_0) := Real.logb_nonneg one_lt_two (by linarith)
  have hu : 0 ≤ aptCoeffA2 lam_s W γ_0 *
      P_cov_s (fullBudgetTransmitPower P_s_max P_s_fc ω_ca s ρ_s C) := by
    rw [aptCoeffA2_apply]; positivity
  rw [optimalSpectrumApt_def, optimalSpectrumAptWithHitRatio_def, optimalSpectrumApt_def,
    optimalSpectrumAptWithHitRatio_def]
  exact optimalSpectrumValue_mono_hitRatio hu (cacheHitRatio_mono_skew F C hγ)

/-- Monotonicity of optimal joint network APT `optimalJointApt` wrt Zipf skewness `γ_p`
(Section V-B/E, Figs. 3, 5a, 5c, 6a). -/
theorem optimalJointApt_mono_skew
    {F C_max : ℕ} {γ₁ γ₂ lam_s lam_m W γ_0 P_cov_bh P_cov_m P_s_max P_s_fc ω_ca s ρ_s : ℝ}
    {P_cov_s : ℝ → ℝ}
    (hγ : γ₁ ≤ γ₂) (hρ : 0 < ρ_s) (hfc : P_s_fc ≤ P_s_max)
    (hlam_s : 0 ≤ lam_s) (hW : 0 ≤ W) (hγ0 : 0 ≤ γ_0)
    (hPs : ∀ P_tr ≥ 0, 0 ≤ P_cov_s P_tr) :
    optimalJointApt F γ₁ lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
        P_s_max P_s_fc ω_ca s ρ_s C_max ≤
      optimalJointApt F γ₂ lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
        P_s_max P_s_fc ω_ca s ρ_s C_max := by
  have h0 := zero_mem_feasibleCacheFinset C_max (ω_ca := ω_ca) (s := s) hρ hfc
  let c₁ := optimalProfileCache F γ₁ lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
    P_s_max P_s_fc ω_ca s ρ_s C_max
  have hc1_mem : c₁ ∈ feasibleCacheFinset P_s_max P_s_fc ω_ca s ρ_s C_max := by
    dsimp only [c₁]; rw [optimalProfileCache_def, optimalProfileCacheWithHitRatio_def]
    exact (exactFinsetMaxStep_spec ⟨0, h0⟩ _ 0).1
  have hPs1 : 0 ≤ P_cov_s (fullBudgetTransmitPower P_s_max P_s_fc ω_ca s ρ_s c₁) :=
    hPs _ (mem_feasibleCacheFinset.mp hc1_mem).2
  have hle1 : optimalJointApt F γ₁ lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
      P_s_max P_s_fc ω_ca s ρ_s C_max ≤
    optimalSpectrumApt F γ₂ lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
      P_s_max P_s_fc ω_ca s ρ_s c₁ := by
    rw [optimalJointApt_def]
    exact optimalSpectrumApt_mono_skew hγ hlam_s hW hγ0 hPs1
  exact hle1.trans (optimalSpectrumApt_le_optimalJointApt hc1_mem)

/-- Antitonicity of `reducedHetNetApt` wrt caching power coefficient `ω_ca` on `[0, ∞)` for a fixed
feasible `(η, C)` (Section V-E, Fig. 6b). -/
theorem reducedHetNetApt_antiOn_omegaCa
    {F C : ℕ} {γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_s_max P_s_fc s ρ_s η ω₁ ω₂ : ℝ}
    {P_cov_s : ℝ → ℝ}
    (hρ : 0 < ρ_s) (hs : 0 ≤ s) (hlam_s : 0 ≤ lam_s) (hW : 0 ≤ W) (hγ0 : 0 ≤ γ_0)
    (hη : 0 ≤ η) (hPs : MonotoneOn P_cov_s (Ici 0))
    (hfeas2 : 0 ≤ fullBudgetTransmitPower P_s_max P_s_fc ω₂ s ρ_s C) (hω : ω₁ ≤ ω₂) :
    reducedHetNetApt F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
        P_s_max P_s_fc ω₂ s ρ_s η C ≤
      reducedHetNetApt F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
        P_s_max P_s_fc ω₁ s ρ_s η C := by
  have hPtr_le : fullBudgetTransmitPower P_s_max P_s_fc ω₂ s ρ_s C ≤
      fullBudgetTransmitPower P_s_max P_s_fc ω₁ s ρ_s C := by
    simp only [fullBudgetTransmitPower_def]
    refine div_le_div_of_nonneg_right ?_ hρ.le
    nlinarith [mul_nonneg hs (Nat.cast_nonneg C)]
  have hfeas1 : 0 ≤ fullBudgetTransmitPower P_s_max P_s_fc ω₁ s ρ_s C := hfeas2.trans hPtr_le
  have hcov : P_cov_s (fullBudgetTransmitPower P_s_max P_s_fc ω₂ s ρ_s C) ≤
      P_cov_s (fullBudgetTransmitPower P_s_max P_s_fc ω₁ s ρ_s C) :=
    hPs hfeas2 hfeas1 hPtr_le
  have hlog : 0 ≤ Real.logb 2 (1 + γ_0) := Real.logb_nonneg one_lt_two (by linarith)
  have hA2 : 0 ≤ aptCoeffA2 lam_s W γ_0 := by rw [aptCoeffA2_apply]; positivity
  have hph : 0 ≤ cacheHitRatio F γ_p C := cacheHitRatio_nonneg F γ_p C
  rw [reducedHetNetApt_eq_min_branches, reducedHetNetApt_eq_min_branches]
  refine min_le_min ?_ ?_
  · simp only [reducedBackhaulBranch_def, aptBackhaulBranch_def, aptBackhaulBranchWithHitRatio_def]
    have hmul : 0 ≤ aptCoeffA2 lam_s W γ_0 * cacheHitRatio F γ_p C * η := by positivity
    nlinarith
  · simp only [reducedAccessBranch_def, aptAccessBranch_def]
    have hmul : 0 ≤ aptCoeffA2 lam_s W γ_0 * η := by positivity
    nlinarith

/-- Antitonicity of `optimalJointApt` wrt caching power coefficient `ω_ca` on `[0, ∞)` when
`0 ≤ s` and `P_cov_s` is monotone on `[0, ∞)` (Section V-E, Fig. 6b). -/
theorem optimalJointApt_antiOn_omegaCa
    {F C_max : ℕ} {γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_s_max P_s_fc s ρ_s ω₁ ω₂ : ℝ}
    {P_cov_s : ℝ → ℝ}
    (hF : 0 < F) (hρ : 0 < ρ_s) (hfc : P_s_fc ≤ P_s_max) (hs : 0 ≤ s)
    (hlam_s : 0 ≤ lam_s) (hlam_m : 0 < lam_m) (hW : 0 < W) (hγ0 : 0 < γ_0)
    (hbh : 0 < P_cov_bh) (hm : 0 ≤ P_cov_m) (hPs0 : 0 ≤ P_cov_s 0)
    (hPs : MonotoneOn P_cov_s (Ici 0)) (hω : ω₁ ≤ ω₂) :
    optimalJointApt F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
        P_s_max P_s_fc ω₂ s ρ_s C_max ≤
      optimalJointApt F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
        P_s_max P_s_fc ω₁ s ρ_s C_max := by
  have h0₂ := zero_mem_feasibleCacheFinset C_max (ω_ca := ω₂) (s := s) hρ hfc
  let c₂ := optimalProfileCache F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
    P_s_max P_s_fc ω₂ s ρ_s C_max
  have hc2_mem₂ : c₂ ∈ feasibleCacheFinset P_s_max P_s_fc ω₂ s ρ_s C_max := by
    dsimp only [c₂]; rw [optimalProfileCache_def, optimalProfileCacheWithHitRatio_def]
    exact (exactFinsetMaxStep_spec ⟨0, h0₂⟩ _ 0).1
  rcases mem_feasibleCacheFinset.mp hc2_mem₂ with ⟨hc2_le, hPtr2_nn⟩
  have hPtr_le : fullBudgetTransmitPower P_s_max P_s_fc ω₂ s ρ_s c₂ ≤
      fullBudgetTransmitPower P_s_max P_s_fc ω₁ s ρ_s c₂ := by
    simp only [fullBudgetTransmitPower_def]
    refine div_le_div_of_nonneg_right ?_ hρ.le
    nlinarith [mul_nonneg hs (Nat.cast_nonneg c₂)]
  have hPtr1_nn : 0 ≤ fullBudgetTransmitPower P_s_max P_s_fc ω₁ s ρ_s c₂ :=
    hPtr2_nn.trans hPtr_le
  have hc2_mem₁ : c₂ ∈ feasibleCacheFinset P_s_max P_s_fc ω₁ s ρ_s C_max :=
    mem_feasibleCacheFinset.mpr ⟨hc2_le, hPtr1_nn⟩
  have hph : cacheHitRatio F γ_p c₂ ∈ Icc (0 : ℝ) 1 :=
    ⟨cacheHitRatio_nonneg F γ_p c₂, cacheHitRatio_le_one hF γ_p c₂⟩
  have hPs_nn : ∀ p ≥ 0, 0 ≤ P_cov_s p := fun p hp ↦
    hPs0.trans (hPs (le_rfl : (0 : ℝ) ∈ Ici 0) hp hp)
  have hspec2 :=
    solveSpectrumEtaWithHitRatio_spec hph hlam_s hlam_m hW hγ0 hbh hm (hPs_nn _ hPtr2_nn)
  have hspec1 :=
    solveSpectrumEtaWithHitRatio_spec hph hlam_s hlam_m hW hγ0 hbh hm (hPs_nn _ hPtr1_nn)
  let η₂ := solveSpectrumEta F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
    P_s_max P_s_fc ω₂ s ρ_s c₂
  have hη₂_mem : η₂ ∈ Icc (0 : ℝ) 1 := by
    dsimp only [η₂]; rw [solveSpectrumEta_def]; exact hspec2.1
  have hopt2_eq : optimalJointApt F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
      P_s_max P_s_fc ω₂ s ρ_s C_max =
    reducedHetNetApt F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
      P_s_max P_s_fc ω₂ s ρ_s η₂ c₂ := by
    dsimp only [η₂]
    rw [optimalJointApt_def, optimalSpectrumApt_def, ← hspec2.2.1, solveSpectrumEta_def,
      reducedHetNetApt_def, hetNetApt_def, sbsTierApt_def, ← hetNetAptWithHitRatio_def,
      ← reducedHetNetAptWithHitRatio_def]
  have hred_le := reducedHetNetApt_antiOn_omegaCa (F := F) (γ_p := γ_p) (lam_m := lam_m)
    (P_cov_bh := P_cov_bh) (P_cov_m := P_cov_m) hρ hs hlam_s hW.le hγ0.le hη₂_mem.1 hPs
    hPtr2_nn hω (η := η₂)
  have hspec1_le : reducedHetNetApt F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
      P_s_max P_s_fc ω₁ s ρ_s η₂ c₂ ≤
    optimalSpectrumApt F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
      P_s_max P_s_fc ω₁ s ρ_s c₂ := by
    rw [reducedHetNetApt_def, hetNetApt_def, sbsTierApt_def, ← hetNetAptWithHitRatio_def,
      ← reducedHetNetAptWithHitRatio_def, optimalSpectrumApt_def]
    exact hspec1.2.2 η₂ hη₂_mem
  exact hopt2_eq.trans_le
    (hred_le.trans (hspec1_le.trans (optimalSpectrumApt_le_optimalJointApt hc2_mem₁)))

/-- Strict caching gain over No-Cache DSA when a feasible cache capacity `C ≤ C_max` offloads enough
traffic to overcome the backhaul bottleneck (`A₁ * P_cov_bh ≤ p_h(C) * A₂ * P_cov_s(P_tr(C))`). -/
theorem optimalJointApt_gt_noCacheDsa_of_backhaulBottleneck
    {F C_max C : ℕ} {γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_s_max P_s_fc ω_ca s ρ_s : ℝ}
    {P_cov_s : ℝ → ℝ}
    (hlam_s : 0 < lam_s) (hlam_m : 0 < lam_m) (hW : 0 < W) (hγ0 : 0 < γ_0)
    (hbh : 0 < P_cov_bh) (hm : 0 ≤ P_cov_m)
    (hPs0_pos : 0 < P_cov_s (fullBudgetTransmitPower P_s_max P_s_fc ω_ca s ρ_s 0))
    (hC : C ∈ feasibleCacheFinset P_s_max P_s_fc ω_ca s ρ_s C_max)
    (hbot : aptCoeffA1 lam_m W γ_0 * P_cov_bh ≤
      cacheHitRatio F γ_p C *
        (aptCoeffA2 lam_s W γ_0 * P_cov_s (fullBudgetTransmitPower P_s_max P_s_fc ω_ca s ρ_s C))) :
    noCacheDsaApt F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s P_s_max P_s_fc ω_ca s ρ_s <
      optimalJointApt F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
        P_s_max P_s_fc ω_ca s ρ_s C_max := by
  have hlog : 0 < Real.logb 2 (1 + γ_0) := Real.logb_pos one_lt_two (by linarith)
  set a := aptCoeffA1 lam_m W γ_0 * P_cov_bh
  set u₀ := aptCoeffA2 lam_s W γ_0 * P_cov_s (fullBudgetTransmitPower P_s_max P_s_fc ω_ca s ρ_s 0)
  set c := aptCoeffA3 lam_m W γ_0 * P_cov_m
  have ha : 0 < a := by
    rw [show a = aptCoeffA1 lam_m W γ_0 * P_cov_bh by rfl, aptCoeffA1_apply]; positivity
  have hu₀ : 0 < u₀ := by
    rw [show u₀ = aptCoeffA2 lam_s W γ_0 *
      P_cov_s (fullBudgetTransmitPower P_s_max P_s_fc ω_ca s ρ_s 0) by rfl, aptCoeffA2_apply]
    positivity
  have hc : 0 ≤ c := by
    rw [show c = aptCoeffA3 lam_m W γ_0 * P_cov_m by rfl, aptCoeffA3_apply]; positivity
  have hnc_lt : noCacheDsaApt F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
      P_s_max P_s_fc ω_ca s ρ_s < a + c := by
    simp only [noCacheDsaApt_def, optimalSpectrumApt_def, optimalSpectrumAptWithHitRatio_def,
      cacheHitRatio_zero, optimalSpectrumValue_def, zero_mul, zero_add]
    refine max_lt ?_ (by linarith)
    rw [div_lt_iff₀ (by linarith)]
    nlinarith
  have hle_opt : a + c ≤ optimalSpectrumApt F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
      P_s_max P_s_fc ω_ca s ρ_s C := by
    simp only [optimalSpectrumApt_def, optimalSpectrumAptWithHitRatio_def, optimalSpectrumValue_def]
    refine le_max_of_le_right ?_
    change a + c ≤ cacheHitRatio F γ_p C *
      (aptCoeffA2 lam_s W γ_0 * P_cov_s (fullBudgetTransmitPower P_s_max P_s_fc ω_ca s ρ_s C)) + c
    linarith
  exact hnc_lt.trans_le (hle_opt.trans (optimalSpectrumApt_le_optimalJointApt hC))

/-! ### Section 5: Joint Table-II Intended-Domain Marked-PPP Non-Vacuity -/

/-- Canonical Table-II independent marked SBS/MBS Poisson point-process product space
`(tierMarkedIntensity tableII_lam_s ...).poissonLaw.prod
(tierMarkedIntensity tableII_lam_m ...).poissonLaw`. -/
noncomputable def tableIIMarkedPppProductMeasure :
    Measure (Measure MarkedBsPoint × Measure MarkedBsPoint) :=
  (tierMarkedIntensity tableII_lam_s tableII_beta tableII_theta).poissonLaw.prod
    (tierMarkedIntensity tableII_lam_m tableII_beta tableII_theta).poissonLaw

private instance instIsProbabilityMeasureTableIIProd :
    IsProbabilityMeasure tableIIMarkedPppProductMeasure := by
  have : IsProbabilityMeasure
      (tierMarkedIntensity tableII_lam_s tableII_beta tableII_theta).poissonLaw :=
    (isPoissonRandomMeasure_tierMarkedLaw tableII_lam_s tableII_beta tableII_theta)
      |>.isProbabilityMeasure
  have : IsProbabilityMeasure
      (tierMarkedIntensity tableII_lam_m tableII_beta tableII_theta).poissonLaw :=
    (isPoissonRandomMeasure_tierMarkedLaw tableII_lam_m tableII_beta tableII_theta)
      |>.isProbabilityMeasure
  unfold tableIIMarkedPppProductMeasure
  infer_instance

/-- Joint intended-domain non-vacuity theorem on `tableIIMarkedPppProductMeasure` under the exact
Table-II physical parameters (`Alter_APT1211revise.tex:1110-1128`), verifying simultaneously:
1. Canonical `IsPoissonRandomMeasure` and `IndepFun` for `Prod.fst` and `Prod.snd`;
2. Normalization `= 1` for the repaired association densities `tierAssocSubDensity` and
   `backhaulAssocSubDensity`;
3. Exact marked-PPP Campbell–Slivnyak–Mecke coverage realizations (`sbsAccessCoverage`,
   `mbsAccessCoverage`, `backhaulCoverage`, `noiseLimitedCoverageProb`) in `(0, 1)`;
4. Strict Proposition 3 full-budget necessity, exact `O(C_max)` global optimality (`0 < opt`),
   four-baseline dominance, JCSPA finite-step convergence, Remark 4 access-limited decrease,
   `0 < xStar.2.2` and `mbsAccessCoverage` `P_s_tr`-coupling at `P_s_tr0` and `xStar.2.2`,
   Table-II `noiseLimitedModel` global optimization/baselines, and the eq. (19) counterexample. -/
theorem tableII_markedPpp_joint_nonvacuity :
    let P := tableIIMarkedPppProductMeasure
    let M_s : Measure MarkedBsPoint × Measure MarkedBsPoint → Measure MarkedBsPoint := Prod.fst
    let M_m : Measure MarkedBsPoint × Measure MarkedBsPoint → Measure MarkedBsPoint := Prod.snd
    let P'_s := effectiveMaxTransmitPower tableII_P_s_max tableII_P_s_fc tableII_rho_s
    let ω'_ca_s := effectiveCachePowerSlope tableII_omega_ca tableII_file_size tableII_rho_s
    let P_s_tr0 := P'_s - ω'_ca_s * (0 : ℕ)
    let P_cov_bh := backhaulCoverage tableII_lam_m tableII_beta tableII_theta tableII_M tableII_m
      tableII_A_L tableII_alpha_L tableII_A_NL tableII_alpha_NL tableII_P_m_tr tableII_B_m
      tableII_G_m tableII_N_0 tableII_gamma_0
    let P_cov_m := mbsAccessCoverage tableII_lam_s tableII_lam_m tableII_beta tableII_theta
      tableII_M tableII_m tableII_A_L tableII_alpha_L tableII_A_NL tableII_alpha_NL
      P_s_tr0 tableII_P_m_tr tableII_B_s tableII_B_m tableII_G_m tableII_N_0 tableII_gamma_0
    let P_cov_s := sinrModelSbsCoverage tableII_lam_s tableII_lam_m tableII_beta tableII_theta
      tableII_M tableII_m tableII_A_L tableII_alpha_L tableII_A_NL tableII_alpha_NL
      tableII_P_m_tr tableII_B_s tableII_B_m tableII_G_s tableII_N_0 tableII_gamma_0
    let xStar := optimalJointDecision tableII_F tableII_gamma_p tableII_lam_s tableII_lam_m
      tableII_W tableII_gamma_0 P_cov_bh P_cov_m P_cov_s
      tableII_P_s_max tableII_P_s_fc tableII_omega_ca tableII_file_size tableII_rho_s
      tableII_C_max
    let opt := optimalJointApt tableII_F tableII_gamma_p tableII_lam_s tableII_lam_m
      tableII_W tableII_gamma_0 P_cov_bh P_cov_m P_cov_s
      tableII_P_s_max tableII_P_s_fc tableII_omega_ca tableII_file_size tableII_rho_s
      tableII_C_max
    let solver := exactGcdpaSolver tableII_F tableII_gamma_p tableII_lam_s tableII_lam_m
      tableII_W tableII_gamma_0 P_cov_bh P_cov_m P_cov_s
      tableII_P_s_max tableII_P_s_fc tableII_omega_ca tableII_file_size tableII_rho_s
      tableII_C_max
    let out := jcspaRun tableII_F tableII_gamma_p tableII_lam_s tableII_lam_m
      tableII_W tableII_gamma_0 P_cov_bh P_cov_m P_cov_s
      tableII_P_s_max tableII_P_s_fc tableII_omega_ca tableII_file_size tableII_rho_s
      solver (tableII_C_max + 1) 0 0
    let η_lim := (tableII_lam_m * P_cov_bh) / (2 * (tableII_lam_m * P_cov_bh + tableII_lam_s))
    let nlP_cov_m := noiseLimitedCoverageProb tableII_lam_m tableII_beta
      tableII_A_L tableII_alpha_L tableII_A_NL tableII_alpha_NL tableII_P_m_tr
      tableII_B_m tableII_G_m tableII_N_0 tableII_gamma_0
    let nlP_cov_s := noiseLimitedModelSbsCoverage tableII_lam_s tableII_beta
      tableII_A_L tableII_alpha_L tableII_A_NL tableII_alpha_NL tableII_B_s
      tableII_G_s tableII_N_0 tableII_gamma_0
    let nlStar := optimalJointDecision tableII_F tableII_gamma_p tableII_lam_s tableII_lam_m
      tableII_W tableII_gamma_0 nlP_cov_m nlP_cov_m nlP_cov_s
      tableII_P_s_max tableII_P_s_fc tableII_omega_ca tableII_file_size tableII_rho_s
      tableII_C_max
    let nlOpt := optimalJointApt tableII_F tableII_gamma_p tableII_lam_s tableII_lam_m
      tableII_W tableII_gamma_0 nlP_cov_m nlP_cov_m nlP_cov_s
      tableII_P_s_max tableII_P_s_fc tableII_omega_ca tableII_file_size tableII_rho_s
      tableII_C_max
    let nlSolver := exactGcdpaSolver tableII_F tableII_gamma_p tableII_lam_s tableII_lam_m
      tableII_W tableII_gamma_0 nlP_cov_m nlP_cov_m nlP_cov_s
      tableII_P_s_max tableII_P_s_fc tableII_omega_ca tableII_file_size tableII_rho_s
      tableII_C_max
    let nlOut := jcspaRun tableII_F tableII_gamma_p tableII_lam_s tableII_lam_m
      tableII_W tableII_gamma_0 nlP_cov_m nlP_cov_m nlP_cov_s
      tableII_P_s_max tableII_P_s_fc tableII_omega_ca tableII_file_size tableII_rho_s
      nlSolver (tableII_C_max + 1) 0 0
    TauCeti.Probability.IsPoissonRandomMeasure P M_s
        (tierMarkedIntensity tableII_lam_s tableII_beta tableII_theta) ∧
      TauCeti.Probability.IsPoissonRandomMeasure P M_m
        (tierMarkedIntensity tableII_lam_m tableII_beta tableII_theta) ∧
      IndepFun M_s M_m P ∧
      (∑ t : NetworkTier, ∑ k : LinkState, ∫ r in Ioi (0 : ℝ),
        tierAssocSubDensity tableII_lam_s tableII_lam_m tableII_beta
          (P_s_tr0 * tableII_B_s) (tableII_P_m_tr * tableII_B_m)
          tableII_A_L tableII_alpha_L tableII_A_NL tableII_alpha_NL t k r) = 1 ∧
      (∫ r in Ioi (0 : ℝ),
        (backhaulAssocSubDensity tableII_lam_m tableII_beta
          tableII_A_L tableII_alpha_L tableII_A_NL tableII_alpha_NL .los r +
         backhaulAssocSubDensity tableII_lam_m tableII_beta
          tableII_A_L tableII_alpha_L tableII_A_NL tableII_alpha_NL .nlos r)) = 1 ∧
      0 < P_cov_bh ∧ P_cov_bh < 1 ∧
      0 < P_cov_m ∧ P_cov_m < 1 ∧
      0 < P_cov_s P_s_tr0 ∧ P_cov_s P_s_tr0 < 1 ∧
      1 - (P.voidProb M_s {p : MarkedBsPoint |
        noiseLimitedAtomSnr P_s_tr0 tableII_B_s tableII_G_s
          tableII_A_L tableII_alpha_L tableII_A_NL tableII_alpha_NL tableII_N_0 p >
          tableII_gamma_0}).toReal =
        noiseLimitedCoverageProb tableII_lam_s tableII_beta tableII_A_L tableII_alpha_L
          tableII_A_NL tableII_alpha_NL P_s_tr0 tableII_B_s tableII_G_s tableII_N_0
          tableII_gamma_0 ∧
      FeasibleJointDecision tableII_rho_s tableII_P_s_fc tableII_omega_ca tableII_file_size
        tableII_P_s_max tableII_C_max xStar ∧
      bsTotalPower tableII_rho_s xStar.2.2 tableII_P_s_fc tableII_omega_ca tableII_file_size
        xStar.1 = tableII_P_s_max ∧
      0 < opt ∧
      IsMaxOn (fun z : ℕ × ℝ × ℝ ↦
          hetNetApt tableII_F tableII_gamma_p tableII_lam_s tableII_lam_m tableII_W
            tableII_gamma_0 P_cov_bh P_cov_m P_cov_s z.2.1 z.1 z.2.2)
        {z | FeasibleJointDecision tableII_rho_s tableII_P_s_fc tableII_omega_ca tableII_file_size
          tableII_P_s_max tableII_C_max z} xStar ∧
      out.t ≤ tableII_C_max + 1 ∧ |out.apt2 - out.apt1| ≤ 0 ∧
      noCacheDsaApt tableII_F tableII_gamma_p tableII_lam_s tableII_lam_m tableII_W
        tableII_gamma_0 P_cov_bh P_cov_m P_cov_s
        tableII_P_s_max tableII_P_s_fc tableII_omega_ca tableII_file_size tableII_rho_s ≤ opt ∧
      optimalCacheFsaApt tableII_F tableII_gamma_p tableII_lam_s tableII_lam_m tableII_W
        tableII_gamma_0 P_cov_bh P_cov_m P_cov_s
        tableII_P_s_max tableII_P_s_fc tableII_omega_ca tableII_file_size tableII_rho_s
        tableII_C_max ≤ opt ∧
      fullCacheDsaApt tableII_F tableII_gamma_p tableII_lam_s tableII_lam_m tableII_W
        tableII_gamma_0 P_cov_bh P_cov_m P_cov_s
        tableII_P_s_max tableII_P_s_fc tableII_omega_ca tableII_file_size tableII_rho_s
        tableII_C_max ≤ opt ∧
      uniformCacheDsaApt tableII_F tableII_lam_s tableII_lam_m tableII_W tableII_gamma_0
        P_cov_bh P_cov_m P_cov_s tableII_P_s_max tableII_P_s_fc tableII_omega_ca
        tableII_file_size tableII_rho_s tableII_C_max ≤ opt ∧
      reducedHetNetApt tableII_F tableII_gamma_p tableII_lam_s tableII_lam_m tableII_W
          tableII_gamma_0 P_cov_bh P_cov_m P_cov_s tableII_P_s_max tableII_P_s_fc
          tableII_omega_ca tableII_file_size tableII_rho_s η_lim 1 <
        reducedHetNetApt tableII_F tableII_gamma_p tableII_lam_s tableII_lam_m tableII_W
          tableII_gamma_0 P_cov_bh P_cov_m P_cov_s tableII_P_s_max tableII_P_s_fc
          tableII_omega_ca tableII_file_size tableII_rho_s η_lim 0 ∧
      0 < xStar.2.2 ∧
      P_cov_m < mbsAccessCoverage tableII_lam_s tableII_lam_m tableII_beta tableII_theta
        tableII_M tableII_m tableII_A_L tableII_alpha_L tableII_A_NL tableII_alpha_NL
        0 tableII_P_m_tr tableII_B_s tableII_B_m tableII_G_m tableII_N_0 tableII_gamma_0 ∧
      0 < mbsAccessCoverage tableII_lam_s tableII_lam_m tableII_beta tableII_theta
        tableII_M tableII_m tableII_A_L tableII_alpha_L tableII_A_NL tableII_alpha_NL
        xStar.2.2 tableII_P_m_tr tableII_B_s tableII_B_m tableII_G_m tableII_N_0
        tableII_gamma_0 ∧
      mbsAccessCoverage tableII_lam_s tableII_lam_m tableII_beta tableII_theta
        tableII_M tableII_m tableII_A_L tableII_alpha_L tableII_A_NL tableII_alpha_NL
        xStar.2.2 tableII_P_m_tr tableII_B_s tableII_B_m tableII_G_m tableII_N_0
        tableII_gamma_0 <
        mbsAccessCoverage tableII_lam_s tableII_lam_m tableII_beta tableII_theta
          tableII_M tableII_m tableII_A_L tableII_alpha_L tableII_A_NL tableII_alpha_NL
          0 tableII_P_m_tr tableII_B_s tableII_B_m tableII_G_m tableII_N_0 tableII_gamma_0 ∧
      0 < nlP_cov_m ∧ nlP_cov_m < 1 ∧
      FeasibleJointDecision tableII_rho_s tableII_P_s_fc tableII_omega_ca tableII_file_size
        tableII_P_s_max tableII_C_max nlStar ∧
      bsTotalPower tableII_rho_s nlStar.2.2 tableII_P_s_fc tableII_omega_ca tableII_file_size
        nlStar.1 = tableII_P_s_max ∧
      0 < nlOpt ∧
      IsMaxOn (fun z : ℕ × ℝ × ℝ ↦
          hetNetApt tableII_F tableII_gamma_p tableII_lam_s tableII_lam_m tableII_W
            tableII_gamma_0 nlP_cov_m nlP_cov_m nlP_cov_s z.2.1 z.1 z.2.2)
        {z | FeasibleJointDecision tableII_rho_s tableII_P_s_fc tableII_omega_ca tableII_file_size
          tableII_P_s_max tableII_C_max z} nlStar ∧
      nlOut.t ≤ tableII_C_max + 1 ∧ |nlOut.apt2 - nlOut.apt1| ≤ 0 ∧
      noCacheDsaApt tableII_F tableII_gamma_p tableII_lam_s tableII_lam_m tableII_W
        tableII_gamma_0 nlP_cov_m nlP_cov_m nlP_cov_s
        tableII_P_s_max tableII_P_s_fc tableII_omega_ca tableII_file_size tableII_rho_s ≤
          nlOpt ∧
      optimalCacheFsaApt tableII_F tableII_gamma_p tableII_lam_s tableII_lam_m tableII_W
        tableII_gamma_0 nlP_cov_m nlP_cov_m nlP_cov_s
        tableII_P_s_max tableII_P_s_fc tableII_omega_ca tableII_file_size tableII_rho_s
        tableII_C_max ≤ nlOpt ∧
      fullCacheDsaApt tableII_F tableII_gamma_p tableII_lam_s tableII_lam_m tableII_W
        tableII_gamma_0 nlP_cov_m nlP_cov_m nlP_cov_s
        tableII_P_s_max tableII_P_s_fc tableII_omega_ca tableII_file_size tableII_rho_s
        tableII_C_max ≤ nlOpt ∧
      uniformCacheDsaApt tableII_F tableII_lam_s tableII_lam_m tableII_W tableII_gamma_0
        nlP_cov_m nlP_cov_m nlP_cov_s tableII_P_s_max tableII_P_s_fc tableII_omega_ca
        tableII_file_size tableII_rho_s tableII_C_max ≤ nlOpt ∧
      P_cov_bh < printedNegExpBackhaulCoverage tableII_lam_m tableII_beta tableII_theta
        tableII_M tableII_m tableII_A_L tableII_alpha_L tableII_A_NL tableII_alpha_NL
        tableII_P_m_tr tableII_B_m tableII_G_m tableII_N_0 tableII_gamma_0 := by
  intro P M_s M_m P'_s ω'_ca_s P_s_tr0 P_cov_bh P_cov_m P_cov_s xStar opt solver out η_lim
    nlP_cov_m nlP_cov_s nlStar nlOpt nlSolver nlOut
  set P_s_law := (tierMarkedIntensity tableII_lam_s tableII_beta tableII_theta).poissonLaw
  set P_m_law := (tierMarkedIntensity tableII_lam_m tableII_beta tableII_theta).poissonLaw
  have hMs0 := isPoissonRandomMeasure_tierMarkedLaw tableII_lam_s tableII_beta tableII_theta
  have hMm0 := isPoissonRandomMeasure_tierMarkedLaw tableII_lam_m tableII_beta tableII_theta
  have : IsProbabilityMeasure P_s_law := hMs0.isProbabilityMeasure
  have : IsProbabilityMeasure P_m_law := hMm0.isProbabilityMeasure
  have hMs : TauCeti.Probability.IsPoissonRandomMeasure P M_s
      (tierMarkedIntensity tableII_lam_s tableII_beta tableII_theta) :=
    hMs0.of_identDistrib measurable_fst ⟨aemeasurable_id, measurable_fst.aemeasurable, by
      rw [Measure.map_id]; exact (measurePreserving_fst (μ := P_s_law) (ν := P_m_law)).map_eq.symm⟩
  have hMm : TauCeti.Probability.IsPoissonRandomMeasure P M_m
      (tierMarkedIntensity tableII_lam_m tableII_beta tableII_theta) :=
    hMm0.of_identDistrib measurable_snd ⟨aemeasurable_id, measurable_snd.aemeasurable, by
      rw [Measure.map_id]; exact (measurePreserving_snd (μ := P_s_law) (ν := P_m_law)).map_eq.symm⟩
  have hIndep : IndepFun M_s M_m P := indepFun_prod measurable_id measurable_id
  have hlams : 0 < tableII_lam_s := by norm_num [tableII_lam_s]
  have hlamm : 0 < tableII_lam_m := by norm_num [tableII_lam_m]
  have hβ : 0 ≤ tableII_beta := by norm_num [tableII_beta]
  have hθ0 : 0 ≤ tableII_theta := by simp only [tableII_theta]; positivity
  have hθ2π : tableII_theta ≤ 2 * π := by simp only [tableII_theta]; linarith [Real.pi_pos]
  have hM : 0 < tableII_M := by norm_num [tableII_M_eq]
  have hm : 0 ≤ tableII_m := by norm_num [tableII_m_eq]
  have hAL : 0 < tableII_A_L := by norm_num [tableII_A_L]
  have hαL : 0 < tableII_alpha_L := by norm_num [tableII_alpha_L]
  have hANL : 0 < tableII_A_NL := by norm_num [tableII_A_NL]
  have hαNL : 0 < tableII_alpha_NL := by norm_num [tableII_alpha_NL]
  have hαL_exp : 0 < tableII_beta ∨ 2 < tableII_alpha_L := Or.inl (by norm_num [tableII_beta])
  have hαNL_exp : 2 < tableII_alpha_NL := by norm_num [tableII_alpha_NL]
  have hPm : 0 < tableII_P_m_tr := by linarith [tableII_P_m_tr_bounds.1]
  have hBs : 0 < tableII_B_s := by norm_num [tableII_B_s]
  have hBm : 0 < tableII_B_m := by norm_num [tableII_B_m]
  have hGs : 0 < tableII_G_s := by norm_num [tableII_G_s_eq]
  have hGm : 0 < tableII_G_m := by norm_num [tableII_G_m_eq]
  have hN0 : 0 < tableII_N_0 := by norm_num [tableII_N_0_eq]
  have hW : 0 < tableII_W := by norm_num [tableII_W]
  have hγ0 : 0 < tableII_gamma_0 := by norm_num [tableII_gamma_0_eq]
  have hρ : 0 < tableII_rho_s := by norm_num [tableII_rho_s]
  have hω : 0 < tableII_omega_ca := by norm_num [tableII_omega_ca]
  have hs : 0 < tableII_file_size := by norm_num [tableII_file_size]
  have hF : 0 < tableII_F := by norm_num [tableII_F]
  have hCF : tableII_C_max ≤ tableII_F := by norm_num [tableII_C_max, tableII_F]
  have hγ_p : 0 ≤ tableII_gamma_p := by norm_num [tableII_gamma_p]
  obtain ⟨_, hbud_lt, hbud1⟩ := tableII_sbs_budget_bounds
  have hfc : tableII_P_s_fc ≤ tableII_P_s_max := by linarith [tableII_P_s_max_bounds.1,
    tableII_P_s_fc_eq]
  have hPs_tr0_pos : 0 < P_s_tr0 := by
    simp only [P_s_tr0, P'_s, effectiveMaxTransmitPower_apply, tableII_rho_s, Nat.cast_zero,
      mul_zero, sub_zero, div_one, tableII_P_s_fc_eq]
    linarith [tableII_P_s_max_bounds.1]
  have hC0 : (0 : ℕ) ∈ feasibleCacheFinset tableII_P_s_max tableII_P_s_fc tableII_omega_ca
      tableII_file_size tableII_rho_s tableII_C_max :=
    zero_mem_feasibleCacheFinset tableII_C_max hρ hfc
  have hSuite := sinrModel_optimization_suite (P_s_ref := P_s_tr0) (C_0 := 0)
    (iterMax := tableII_C_max + 1) (ε := 0) hlams hlamm hβ hθ0 hθ2π hM.le hm hAL hαL hANL hαNL
    hαL_exp hαNL_exp hPs_tr0_pos.le hPm hBs hBm hGs hGm hN0 hW hγ0 hρ hF hCF hγ_p hbud_lt.le hfc
    hC0 le_rfl
  obtain ⟨hFeas, _, hMax, hTerm_le, hTerm_tol, hb1, hb2, hb3, hb4⟩ := hSuite
  have hSat := sinrModel_proposition3_strict_fullBudget_of_isMaxOn (P_s_ref := P_s_tr0) hlams hlamm
    hβ hθ0 hθ2π hM.le hm hAL hαL hANL hαNL hαL_exp hαNL_exp hPs_tr0_pos.le hPm hBs hBm hGs hGm hN0
    hW hγ0 hρ (by norm_num [tableII_C_max]) hCF hbud1 hFeas hMax
  have hbh_pos := backhaulCoverage_pos hlamm hβ hθ0 hθ2π hM.le hm hAL hαL hANL hαNL hPm hBm hGm
    hN0.le hγ0.le (γ := tableII_gamma_0)
  have hbh_lt := backhaulCoverage_lt_one hlamm.le hβ hθ0 hθ2π hM.le hm hAL hαL hANL hαNL hBm hGm
    hN0 hγ0 (P_m_tr := tableII_P_m_tr)
  have hm_pos := mbsAccessCoverage_pos hlams.le hlamm hβ hθ0 hθ2π hM.le hm hAL hαL hANL hαNL
    hPs_tr0_pos.le hPm hBs.le hBm hGm hN0.le hγ0.le (γ := tableII_gamma_0)
  have hm_lt := mbsAccessCoverage_lt_one hlams.le hlamm.le hβ hθ0 hθ2π hM.le hm hAL hαL hANL hαNL
    hPs_tr0_pos.le hBs.le hBm hGm hN0 hγ0 (P_m_tr := tableII_P_m_tr)
  have hs_pos := sbsAccessCoverage_pos hlams hlamm.le hβ hθ0 hθ2π hM.le hm hAL hαL hANL hαNL
    hPs_tr0_pos hPm.le hBs hBm.le hGs hN0.le hγ0.le (γ := tableII_gamma_0)
  have hs_lt := sbsAccessCoverage_lt_one hlams.le hlamm.le hβ hθ0 hθ2π hM.le hm hAL hαL hANL hαNL
    hPm.le hBs hBm.le hGs hN0 hγ0 (P_s_tr := P_s_tr0)
  have hopt_pos : 0 < opt := by
    have hlog : 0 < Real.logb 2 (1 + tableII_gamma_0) :=
      Real.logb_pos one_lt_two (by linarith)
    have hnc_pos : 0 < noCacheDsaApt tableII_F tableII_gamma_p tableII_lam_s tableII_lam_m
        tableII_W tableII_gamma_0 P_cov_bh P_cov_m P_cov_s
        tableII_P_s_max tableII_P_s_fc tableII_omega_ca tableII_file_size tableII_rho_s := by
      simp only [noCacheDsaApt_def, optimalSpectrumApt_def, optimalSpectrumAptWithHitRatio_def,
        cacheHitRatio_zero, optimalSpectrumValue_def, zero_mul, zero_add]
      refine lt_max_of_lt_left ?_
      have hA1 : 0 < aptCoeffA1 tableII_lam_m tableII_W tableII_gamma_0 * P_cov_bh := by
        rw [aptCoeffA1_apply]; positivity
      have hA2 : 0 < aptCoeffA2 tableII_lam_s tableII_W tableII_gamma_0 *
          P_cov_s (fullBudgetTransmitPower tableII_P_s_max tableII_P_s_fc tableII_omega_ca
            tableII_file_size tableII_rho_s 0) := by
        have hfeq : fullBudgetTransmitPower tableII_P_s_max tableII_P_s_fc tableII_omega_ca
            tableII_file_size tableII_rho_s 0 = P_s_tr0 := by
          simp only [P_s_tr0, P'_s, ω'_ca_s, fullBudgetTransmitPower_eq_sub, Nat.cast_zero,
            mul_zero, sub_zero]
        dsimp only [P_cov_s]
        rw [aptCoeffA2_apply, hfeq, sinrModelSbsCoverage_apply]
        exact mul_pos (by positivity) hs_pos
      have hA3 : 0 ≤ aptCoeffA3 tableII_lam_m tableII_W tableII_gamma_0 * P_cov_m := by
        rw [aptCoeffA3_apply]; positivity
      exact div_pos (mul_pos hA1 (by linarith)) (by linarith)
    exact lt_of_lt_of_le hnc_pos hb1
  have hfeas1 : 0 ≤ fullBudgetTransmitPower tableII_P_s_max tableII_P_s_fc tableII_omega_ca
      tableII_file_size tableII_rho_s 1 := by
    simp only [fullBudgetTransmitPower_def, tableII_rho_s, Nat.cast_one, mul_one]
    linarith
  have hden_pos : 0 < tableII_lam_m * P_cov_bh + tableII_lam_s := by positivity
  have hη_pos : 0 < η_lim := by dsimp only [η_lim]; positivity
  have hη_ub : η_lim ≤ (tableII_lam_m * P_cov_bh) /
      (tableII_lam_m * P_cov_bh + tableII_lam_s) := by
    dsimp only [η_lim]
    rw [div_le_div_iff₀ (by positivity) hden_pos]
    nlinarith [mul_nonneg hlamm.le hbh_pos.le]
  have hrem4 := (sinrModel_remark4_accessLimited_lt (P_s_ref := P_s_tr0) (γ_p := tableII_gamma_p)
    hlams hlamm hβ hθ0 hθ2π hM.le hm hAL hαL hANL hαNL hαL_exp hαNL_exp hPs_tr0_pos.le hPm hBs hBm
    hGs hGm hN0 hW hγ0 hρ hω hs (by decide : (0 : ℕ) < 1) hF hfeas1 hη_pos hη_ub).2
  have hx_c : xStar.1 ≤ tableII_C_max :=
    ((feasibleJointDecision_iff _ _ _ _ _ _ xStar.1 xStar.2.1 xStar.2.2).mp hFeas).2.2.1
  have hx_pow_pos : 0 < xStar.2.2 := by
    rw [hSat.2, fullBudgetTransmitPower_def]
    have hx_le_cmax : (xStar.1 : ℝ) ≤ (tableII_C_max : ℝ) := by exact_mod_cast hx_c
    have hmul_le : tableII_omega_ca * tableII_file_size * (xStar.1 : ℝ) ≤
        tableII_omega_ca * tableII_file_size * (tableII_C_max : ℝ) :=
      mul_le_mul_of_nonneg_left hx_le_cmax (mul_nonneg hω.le hs.le)
    exact div_pos (by linarith) hρ
  have hcoup0 := mbsAccessCoverage_lt_at_zero_sbsPower hlams hlamm hβ hθ0 hθ2π hM.le hm hAL hαL
    hANL hαNL hPs_tr0_pos hPm hBs hBm hGm hN0.le hγ0.le (γ := tableII_gamma_0)
  have hmx_pos := mbsAccessCoverage_pos hlams.le hlamm hβ hθ0 hθ2π hM.le hm hAL hαL hANL hαNL
    hx_pow_pos.le hPm hBs.le hBm hGm hN0.le hγ0.le (γ := tableII_gamma_0)
  have hcoupx := mbsAccessCoverage_lt_at_zero_sbsPower hlams hlamm hβ hθ0 hθ2π hM.le hm hAL hαL
    hANL hαNL hx_pow_pos hPm hBs hBm hGm hN0.le hγ0.le (γ := tableII_gamma_0)
  have hnlP_pos := noiseLimitedCoverageProb_pos hlamm hβ hAL hαL hANL hαNL hPm hBm hGm hN0 hγ0
  have hnlP_lt := noiseLimitedCoverageProb_lt_one tableII_P_m_tr hlamm.le hβ hAL hαL hANL hαNL
    hBm hGm hN0 hγ0
  have hnlSuite := noiseLimitedModel_optimization_suite (C_0 := 0)
    (iterMax := tableII_C_max + 1) (ε := 0) hlams hlamm hβ hAL hαL hANL hαNL hPm hBs hBm hGs hGm
    hN0 hW hγ0 hρ hF hCF hγ_p hbud_lt.le hfc hC0 le_rfl
  obtain ⟨hnlFeas, _, hnlMax, hnlTerm_le, hnlTerm_tol, hnlb1, hnlb2, hnlb3, hnlb4⟩ := hnlSuite
  have hnlSat := noiseLimitedModel_proposition3_strict_fullBudget_of_isMaxOn hlams hlamm hβ hAL
    hαL hANL hαNL hPm hBs hBm hGs hGm hN0 hW hγ0 hρ (by norm_num [tableII_C_max]) hCF hbud1
    hnlFeas hnlMax
  have hnlOpt_pos : 0 < nlOpt := by
    have hlog : 0 < Real.logb 2 (1 + tableII_gamma_0) :=
      Real.logb_pos one_lt_two (by linarith)
    have hnl_s0_pos := noiseLimitedCoverageProb_pos hlams hβ hAL hαL hANL hαNL hPs_tr0_pos hBs hGs
      hN0 hγ0
    have hnc_pos : 0 < noCacheDsaApt tableII_F tableII_gamma_p tableII_lam_s tableII_lam_m
        tableII_W tableII_gamma_0 nlP_cov_m nlP_cov_m nlP_cov_s
        tableII_P_s_max tableII_P_s_fc tableII_omega_ca tableII_file_size tableII_rho_s := by
      simp only [noCacheDsaApt_def, optimalSpectrumApt_def, optimalSpectrumAptWithHitRatio_def,
        cacheHitRatio_zero, optimalSpectrumValue_def, zero_mul, zero_add]
      refine lt_max_of_lt_left ?_
      have hA1 : 0 < aptCoeffA1 tableII_lam_m tableII_W tableII_gamma_0 * nlP_cov_m := by
        rw [aptCoeffA1_apply]; positivity
      have hA2 : 0 < aptCoeffA2 tableII_lam_s tableII_W tableII_gamma_0 *
          nlP_cov_s (fullBudgetTransmitPower tableII_P_s_max tableII_P_s_fc tableII_omega_ca
            tableII_file_size tableII_rho_s 0) := by
        have hfeq : fullBudgetTransmitPower tableII_P_s_max tableII_P_s_fc tableII_omega_ca
            tableII_file_size tableII_rho_s 0 = P_s_tr0 := by
          simp only [P_s_tr0, P'_s, ω'_ca_s, fullBudgetTransmitPower_eq_sub, Nat.cast_zero,
            mul_zero, sub_zero]
        dsimp only [nlP_cov_s]
        rw [aptCoeffA2_apply, hfeq, noiseLimitedModelSbsCoverage_apply]
        exact mul_pos (by positivity) hnl_s0_pos
      have hA3 : 0 ≤ aptCoeffA3 tableII_lam_m tableII_W tableII_gamma_0 * nlP_cov_m := by
        rw [aptCoeffA3_apply]; positivity
      exact div_pos (mul_pos hA1 (by linarith)) (by linarith)
    exact lt_of_lt_of_le hnc_pos hnlb1
  refine ⟨hMs, hMm, hIndep,
    integral_tierAssocSubDensity_sum_eq_one hlams.le hlamm.le (add_pos hlams hlamm) hβ
      (mul_pos hPs_tr0_pos hBs) (mul_pos hPm hBm) hAL hαL hANL hαNL,
    integral_backhaulAssocSubDensity_sum_eq_one hlamm hβ hAL hαL hANL hαNL,
    hbh_pos, hbh_lt, hm_pos, hm_lt, hs_pos, hs_lt,
    markedPpp_noiseLimitedCoverage_eq P_s_tr0 hMs hlams.le hβ hθ0 hθ2π hAL hαL hANL hαNL hBs
      hGs hN0 hγ0,
    hFeas, hSat.1, hopt_pos, hMax, hTerm_le, hTerm_tol le_rfl, hb1, hb2, hb3, hb4,
    hrem4, hx_pow_pos, hcoup0, hmx_pos, hcoupx,
    hnlP_pos, hnlP_lt, hnlFeas, hnlSat.1, hnlOpt_pos, hnlMax, hnlTerm_le, hnlTerm_tol le_rfl,
    hnlb1, hnlb2, hnlb3, hnlb4, tableII_backhaulCoverage_lt_printedNegExp⟩

end Papers.arxiv_2201_01037

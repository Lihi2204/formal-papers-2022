module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Guo, Dinh-Thuy Phan-Huy, Tommy
   Svensson, "Electromagnetic Field Exposure Avoidance thanks to Non-Intended User Equipment and
   RIS", arXiv:2209.10367 (v2), https://arxiv.org/abs/2209.10367. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2209_10367.SystemModel

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Power Allocation Schemes and Optimality Lemmas under EMFE Constraints

Formalizes the five transmit power allocation methods between the direct BS–IU link and the
cascaded BS–RIS–IU link, along with Lemma 1 (analytical optimal power allocation for the
multi-stream upper-bound rate) and Lemma 2 (optimality of direct-link priority filling when the
direct link has strictly higher SNR), from Section III-B (`sec_power`, lines 248–292) and
Appendices A–B (lines 397–418) of Hao Guo, Dinh-Thuy Phan-Huy, and Tommy Svensson,
*Electromagnetic Field Exposure Avoidance thanks to Non-Intended User Equipment and RIS*
(`arXiv:2209.10367v2`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2209_10367.alphaMax`: maximum admissible direct-link power allocation fraction
  $\alpha_{\max} = \min(1, P_{\mathrm{N, Tx}} / P)$.
- `Papers.arxiv_2209_10367.method1Power`, `Papers.arxiv_2209_10367.method2Power`,
  `Papers.arxiv_2209_10367.method3Power`, and `Papers.arxiv_2209_10367.method4SupRate`:
  power allocation Methods 1–4, JBPO feasibility (`method1_jbpo_feasible`,
  `method2_jbpo_feasible`, `method3_jbpo_feasible`), and dominance bounds (`method1_le_method4`,
  `method2_le_method4`, `method3_le_method4`, `method4_le_method5`).
- `Papers.arxiv_2209_10367.avgChannelSnr`, `Papers.arxiv_2209_10367.snrUpperRate`,
  `Papers.arxiv_2209_10367.lemma1UnconstrainedAlpha`,
  `Papers.arxiv_2209_10367.lemma1PaperAlpha`, and
  `Papers.arxiv_2209_10367.lemma1ExactAlpha`: stochastic average link SNR (`lemma1`), Method 5
  multi-stream rate (`eq_R_inr`), Lemma 1 closed-form formula (`eq_lemma1`), clamped exact
  optimizer (`lemma1_exact_optimal`, `lemma1_exact_strict_optimal`), Jensen upper bounds
  (`integral_iuUpperRate_le_snrUpperRate`, `lemma1_channel_stochastic_upper_bound`), sufficient
  validity regime (`lemma1_paper_formula_optimal`), boundary counterexamples
  (`lemma1_paper_formula_negative_counterexample`, `lemma1_paper_formula_gt_one_counterexample`),
  and Appendix A derivative witness (`appendixA_eq_deri_ne_deriv`).
- `Papers.arxiv_2209_10367.snrLinkRate`, `Papers.arxiv_2209_10367.lemma2_hasDerivAt`,
  `Papers.arxiv_2209_10367.lemma2_strictMonoOn`,
  `Papers.arxiv_2209_10367.lemma2_optimal_direct_power`,
  `Papers.arxiv_2209_10367.integral_iuRate_le_snrLinkRate`,
  `Papers.arxiv_2209_10367.lemma2_channel_avgSnr_optimal`,
  `Papers.arxiv_2209_10367.method3_eq_method4_of_gt`, and
  `Papers.arxiv_2209_10367.appendixB_deriv_paper_ne_actual`: Lemma 2 derivative, strict
  monotonicity, Jensen bridge, direct-link priority optimality, and Appendix B derivative witness.

## Source correspondence

- `main.tex`, Section III-B (`sec_power`, lines 248–292),
  Equations (9)–(10) (`eq_R_inr`, `eq_lemma1`), `lemma1`, `lemma2`, Appendix A (`sec_appendixA`,
  `eq_deri`, lines 397–407), and Appendix B (`sec_appendixB`, lines 408–418).

## Formalization Notes

See `README.md#formalization-notes` Sections 2–3 for missing boundary clamping in
(`eq_lemma1`), formalized via `lemma1_paper_formula_negative_counterexample` and
`lemma1_paper_formula_gt_one_counterexample`, and the derivative typos in Appendices A–B,
formalized via `appendixA_eq_deri_ne_deriv` and `appendixB_deriv_paper_ne_actual`.
-/

public section

namespace Papers.arxiv_2209_10367

open Real

section PowerAllocationMethods

/-- Maximum feasible direct-link power allocation fraction
$\alpha_{\max} = \min(1, P_{\mathrm{N, Tx}} / P)$ respecting both the total power budget
$\alpha \le 1$ and the NIU EMFE power cap $\alpha P \le P_{\mathrm{N, Tx}}$. -/
noncomputable def alphaMax (P P_N_Tx : ℝ) : ℝ :=
  min 1 (P_N_Tx / P)

lemma alphaMax_def (P P_N_Tx : ℝ) : alphaMax P P_N_Tx = min 1 (P_N_Tx / P) := by rw [alphaMax]

lemma alphaMax_nonneg {P P_N_Tx : ℝ} (hP : 0 ≤ P) (hPN : 0 ≤ P_N_Tx) :
    0 ≤ alphaMax P P_N_Tx := by rw [alphaMax_def]; exact le_min zero_le_one (div_nonneg hPN hP)

lemma alphaMax_le_one (P P_N_Tx : ℝ) : alphaMax P P_N_Tx ≤ 1 := by
  rw [alphaMax_def]; exact min_le_left 1 (P_N_Tx / P)

lemma alphaMax_mul_eq_min {P P_N_Tx : ℝ} (hP : 0 ≤ P) (hPN : 0 ≤ P_N_Tx) :
    alphaMax P P_N_Tx * P = min P P_N_Tx := by
  rw [alphaMax_def]
  rcases hP.eq_or_lt with rfl | hPpos
  · simp [hPN]
  · by_cases hle : 1 ≤ P_N_Tx / P
    · rw [min_eq_left hle, one_mul, min_eq_left ((one_le_div hPpos).mp hle)]
    · push Not at hle
      rw [min_eq_right hle.le, div_mul_cancel₀ P_N_Tx hPpos.ne',
        min_eq_right ((div_le_one hPpos).mp hle.le)]

/-- Method 1 power allocation $(P_{\mathrm{D}}, P_{\mathrm{R}}) = (0, P)$ ($\alpha = 0$): all
transmit power is allocated to the BS–RIS–IU link (`main.tex:251`). -/
def method1Power (P : ℝ) : ℝ × ℝ := (0, P)

lemma method1Power_def (P : ℝ) : method1Power P = (0, P) := by rw [method1Power]

@[simp] lemma method1Power_fst (P : ℝ) : (method1Power P).1 = 0 := by simp [method1Power]

@[simp] lemma method1Power_snd (P : ℝ) : (method1Power P).2 = P := by simp [method1Power]

/-- Method 2 power allocation $(P_{\mathrm{D}}, P_{\mathrm{R}}) = (P, 0)$ ($\alpha = 1$): all
transmit power is allocated to the direct BS–IU link (`main.tex:252`). -/
def method2Power (P : ℝ) : ℝ × ℝ := (P, 0)

lemma method2Power_def (P : ℝ) : method2Power P = (P, 0) := by rw [method2Power]

@[simp] lemma method2Power_fst (P : ℝ) : (method2Power P).1 = P := by simp [method2Power]

@[simp] lemma method2Power_snd (P : ℝ) : (method2Power P).2 = 0 := by simp [method2Power]

/-- Method 3 power allocation $(P_{\mathrm{D}}, P_{\mathrm{R}}) = (\min(P, P_{\mathrm{N, Tx}}),
P - \min(P, P_{\mathrm{N, Tx}}))$ ($\alpha = \min(1, P_{\mathrm{N, Tx}} / P)$): direct-link
priority filling up to the NIU EMFE power cap $P_{\mathrm{N, Tx}}$ (`main.tex:253`). -/
noncomputable def method3Power (P P_N_Tx : ℝ) : ℝ × ℝ := (min P P_N_Tx, P - min P P_N_Tx)

lemma method3Power_def (P P_N_Tx : ℝ) :
    method3Power P P_N_Tx = (min P P_N_Tx, P - min P P_N_Tx) := by rw [method3Power]

@[simp]
lemma method3Power_fst (P P_N_Tx : ℝ) : (method3Power P P_N_Tx).1 = min P P_N_Tx := by
  simp [method3Power]

@[simp]
lemma method3Power_snd (P P_N_Tx : ℝ) : (method3Power P P_N_Tx).2 = P - min P P_N_Tx := by
  simp [method3Power]

/-- Feasibility of Method 1 (`main.tex:251`) for the JBPO problem (`eq_R`): allocating all
power to the RIS link ($P_{\mathrm{D}} = 0$, $P_{\mathrm{R}} = P$) satisfies the NIU EMFE
constraint for any $\bar{P} \ge 0$ and $P \ge 0$. -/
theorem method1_jbpo_feasible {N N_T : ℕ}
    {P P_bar wavelength g_N : ℝ} (hP : 0 ≤ P) (hPbar : 0 ≤ P_bar)
    {w_D w_R : EuclideanSpace ℂ (Fin N_T)} (hwD : ‖w_D‖ = 1) (hwR : ‖w_R‖ = 1)
    {φ : Fin N → ℝ} (hφ : ∀ n : Fin N, φ n ∈ Set.Icc 0 (2 * Real.pi)) :
    IsJBPOFeasible P P_bar wavelength g_N
      (method1Power P).1 (method1Power P).2 w_D w_R φ :=
  { emfe_le := by rw [method1Power_fst, niuReceivedPower_def]; simpa using hPbar
    pD_nonneg := by simp
    pD_le_P := by simp [hP]
    pR_nonneg := by simp [hP]
    pR_le_P := by simp
    power_sum := by simp
    norm_wD := hwD
    norm_wR := hwR
    phase_mem_Icc := hφ }

/-- Feasibility of Method 2 (`main.tex:252`) for the JBPO problem (`eq_R`): allocating all
power to the direct link ($P_{\mathrm{D}} = P$, $P_{\mathrm{R}} = 0$) satisfies all JBPO
constraints whenever $P$ itself meets the NIU EMFE threshold. -/
theorem method2_jbpo_feasible {N N_T : ℕ}
    {P P_bar wavelength g_N : ℝ} (hP : 0 ≤ P)
    (hEMFE : niuReceivedPower wavelength P g_N ≤ P_bar)
    {w_D w_R : EuclideanSpace ℂ (Fin N_T)} (hwD : ‖w_D‖ = 1) (hwR : ‖w_R‖ = 1)
    {φ : Fin N → ℝ} (hφ : ∀ n : Fin N, φ n ∈ Set.Icc 0 (2 * Real.pi)) :
    IsJBPOFeasible P P_bar wavelength g_N
      (method2Power P).1 (method2Power P).2 w_D w_R φ :=
  { emfe_le := by simpa [method2Power_fst] using hEMFE
    pD_nonneg := by simp [hP]
    pD_le_P := by simp
    pR_nonneg := by simp
    pR_le_P := by simp [hP]
    power_sum := by simp
    norm_wD := hwD
    norm_wR := hwR
    phase_mem_Icc := hφ }

/-- Feasibility of Method 3 (`main.tex:253`) for the JBPO problem (`eq_R`): filling the direct
link up to $\min(P, P_{\mathrm{N, Tx}})$ and assigning the remainder to the RIS link satisfies
all power and NIU EMFE constraints whenever $P_{\mathrm{N, Tx}}$ is admissible. -/
theorem method3_jbpo_feasible {N N_T : ℕ}
    {P P_bar P_N_Tx wavelength g_N : ℝ}
    (hP : 0 ≤ P) (hPN : 0 ≤ P_N_Tx)
    (hEMFE : niuReceivedPower wavelength P_N_Tx g_N ≤ P_bar)
    (hlam : 0 < wavelength) (hgN : 0 ≤ g_N)
    {w_D w_R : EuclideanSpace ℂ (Fin N_T)} (hwD : ‖w_D‖ = 1) (hwR : ‖w_R‖ = 1)
    {φ : Fin N → ℝ} (hφ : ∀ n : Fin N, φ n ∈ Set.Icc 0 (2 * Real.pi)) :
    IsJBPOFeasible P P_bar wavelength g_N
      (method3Power P P_N_Tx).1 (method3Power P P_N_Tx).2 w_D w_R φ := by
  have hmin_nonneg : 0 ≤ min P P_N_Tx := le_min hP hPN
  have hmin_le_P : min P P_N_Tx ≤ P := min_le_left P P_N_Tx
  refine
    { emfe_le := ?_
      pD_nonneg := by simp [hmin_nonneg]
      pD_le_P := by simp [hmin_le_P]
      pR_nonneg := by rw [method3Power_snd]; linarith
      pR_le_P := by rw [method3Power_snd]; linarith
      power_sum := by simp [add_sub_cancel]
      norm_wD := hwD
      norm_wR := hwR
      phase_mem_Icc := hφ }
  rw [method3Power_fst]
  refine le_trans ?_ hEMFE
  rw [niuReceivedPower_def, niuReceivedPower_def]
  have hcoeff : 0 ≤ 4 * Real.pi / wavelength := by positivity
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (min_le_right P P_N_Tx) hcoeff) hgN

/-- Method 4 optimal achievable IU rate (`main.tex:254-258`), defined as the supremum of
`iuRate` over all feasible power allocation fractions $\alpha \in [0, \alpha_{\max}]$. -/
noncomputable def method4SupRate (B N₀ P P_N_Tx g_D g_R : ℝ) : ℝ :=
  sSup { r : ℝ | ∃ α ∈ Set.Icc 0 (alphaMax P P_N_Tx),
    r = iuRate B N₀ (α * P) ((1 - α) * P) g_D g_R }

lemma method4SupRate_def (B N₀ P P_N_Tx g_D g_R : ℝ) :
    method4SupRate B N₀ P P_N_Tx g_D g_R =
      sSup { r : ℝ | ∃ α ∈ Set.Icc 0 (alphaMax P P_N_Tx),
        r = iuRate B N₀ (α * P) ((1 - α) * P) g_D g_R } := by
  rw [method4SupRate]

private lemma iuRate_alpha_bddAbove {B N₀ P P_N_Tx g_D g_R : ℝ}
    (hB : 0 ≤ B) (hN₀ : 0 ≤ N₀) (hP : 0 ≤ P) (hgD : 0 ≤ g_D) (hgR : 0 ≤ g_R) :
    BddAbove { r : ℝ | ∃ α ∈ Set.Icc 0 (alphaMax P P_N_Tx),
      r = iuRate B N₀ (α * P) ((1 - α) * P) g_D g_R } := by
  refine ⟨iuRate B N₀ P P g_D g_R, ?_⟩
  rintro r ⟨α, hα, rfl⟩
  rw [iuRate_def, iuRate_def]
  rcases hB.eq_or_lt with rfl | hBpos; · simp
  rcases hN₀.eq_or_lt with rfl | hN₀pos; · simp
  have hα0 : 0 ≤ α := hα.1
  have hα1 : α ≤ 1 := le_trans hα.2 (alphaMax_le_one P P_N_Tx)
  have hden : 0 < B * N₀ := mul_pos hBpos hN₀pos
  have hnum_le : (α * P) * g_D + ((1 - α) * P) * g_R ≤ P * g_D + P * g_R :=
    add_le_add (mul_le_mul_of_nonneg_right (by nlinarith) hgD)
      (mul_le_mul_of_nonneg_right (by nlinarith) hgR)
  have hnum_nonneg : 0 ≤ (α * P) * g_D + ((1 - α) * P) * g_R := by
    have h1 : 0 ≤ α * P := mul_nonneg hα0 hP
    have h2 : 0 ≤ (1 - α) * P := mul_nonneg (sub_nonneg.mpr hα1) hP
    positivity
  refine mul_le_mul_of_nonneg_left (Real.logb_le_logb_of_le (by norm_num) ?_ ?_) hBpos.le
  · linarith [div_nonneg hnum_nonneg hden.le]
  · linarith [div_le_div_of_nonneg_right hnum_le hden.le]

/-- Method 1 is dominated by Method 4: the all-RIS allocation $\alpha = 0$ is feasible for the
exhaustive power-allocation search whenever $P \ge 0$ and $P_{\mathrm{N, Tx}} \ge 0$. -/
theorem method1_le_method4 {B N₀ P P_N_Tx g_D g_R : ℝ}
    (hB : 0 ≤ B) (hN₀ : 0 ≤ N₀) (hP : 0 ≤ P) (hPN : 0 ≤ P_N_Tx)
    (hgD : 0 ≤ g_D) (hgR : 0 ≤ g_R) :
    iuRate B N₀ (method1Power P).1 (method1Power P).2 g_D g_R ≤
      method4SupRate B N₀ P P_N_Tx g_D g_R := by
  rw [method4SupRate_def]
  exact le_csSup (iuRate_alpha_bddAbove hB hN₀ hP hgD hgR)
    ⟨0, ⟨le_rfl, alphaMax_nonneg hP hPN⟩, by simp⟩

/-- Method 2 is dominated by Method 4 whenever the all-direct allocation $\alpha = 1$ is
EMFE-feasible ($P \le P_{\mathrm{N, Tx}}$). -/
theorem method2_le_method4 {B N₀ P P_N_Tx g_D g_R : ℝ}
    (hB : 0 ≤ B) (hN₀ : 0 ≤ N₀) (hP : 0 < P) (hPN : P ≤ P_N_Tx)
    (hgD : 0 ≤ g_D) (hgR : 0 ≤ g_R) :
    iuRate B N₀ (method2Power P).1 (method2Power P).2 g_D g_R ≤
      method4SupRate B N₀ P P_N_Tx g_D g_R := by
  rw [method4SupRate_def]
  refine le_csSup (iuRate_alpha_bddAbove hB hN₀ hP.le hgD hgR) ?_
  have hmax1 : alphaMax P P_N_Tx = 1 := by
    rw [alphaMax_def, min_eq_left ((one_le_div hP).mpr hPN)]
  exact ⟨1, ⟨zero_le_one, hmax1.ge⟩, by simp⟩

/-- Method 3 is dominated by Method 4: the direct-link priority allocation
$\alpha = \alpha_{\max}$ is feasible for the exhaustive power-allocation search whenever
$P \ge 0$ and $P_{\mathrm{N, Tx}} \ge 0$. -/
theorem method3_le_method4 {B N₀ P P_N_Tx g_D g_R : ℝ}
    (hB : 0 ≤ B) (hN₀ : 0 ≤ N₀) (hP : 0 ≤ P) (hPN : 0 ≤ P_N_Tx)
    (hgD : 0 ≤ g_D) (hgR : 0 ≤ g_R) :
    iuRate B N₀ (method3Power P P_N_Tx).1 (method3Power P P_N_Tx).2 g_D g_R ≤
      method4SupRate B N₀ P P_N_Tx g_D g_R := by
  rw [method4SupRate_def]
  refine le_csSup (iuRate_alpha_bddAbove hB hN₀ hP hgD hgR)
    ⟨alphaMax P P_N_Tx, ⟨alphaMax_nonneg hP hPN, le_rfl⟩, ?_⟩
  have hmul : alphaMax P P_N_Tx * P = min P P_N_Tx := alphaMax_mul_eq_min hP hPN
  have hsub : (1 - alphaMax P P_N_Tx) * P = P - min P P_N_Tx := by
    calc (1 - alphaMax P P_N_Tx) * P = P - alphaMax P P_N_Tx * P := by ring
      _ = P - min P P_N_Tx := by rw [hmul]
  simp [hmul, hsub]

end PowerAllocationMethods

section Lemma1

/-- Average received SNR $c = \mathbb{E}[g] / (B N_0)$ for a random directional channel power gain
$g : \Omega \to \mathbb{R}$ over a probability measure $\mu$ (`lemma1`, `main.tex:268-274`). -/
noncomputable def avgChannelSnr {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (B N₀ : ℝ) (gain : Ω → ℝ) : ℝ :=
  (∫ ω, gain ω ∂μ) / (B * N₀)

lemma avgChannelSnr_def {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (B N₀ : ℝ) (gain : Ω → ℝ) :
    avgChannelSnr μ B N₀ gain = (∫ ω, gain ω ∂μ) / (B * N₀) := by
  rw [avgChannelSnr]

/-- Non-negativity of the average received SNR for non-negative channel power gains. -/
lemma avgChannelSnr_nonneg {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) {B N₀ : ℝ} (hB : 0 ≤ B) (hN₀ : 0 ≤ N₀)
    {gain : Ω → ℝ} (hgain : ∀ ω, 0 ≤ gain ω) :
    0 ≤ avgChannelSnr μ B N₀ gain := by
  rw [avgChannelSnr_def]
  exact div_nonneg (MeasureTheory.integral_nonneg hgain) (mul_nonneg hB hN₀)

/-- Deterministic specialization: for a constant channel gain $g$ under a probability measure
$\mu$, `avgChannelSnr` reduces to $g / (B N_0)$. -/
lemma avgChannelSnr_const {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (B N₀ g : ℝ) :
    avgChannelSnr μ B N₀ (fun _ ↦ g) = g / (B * N₀) := by
  rw [avgChannelSnr_def, MeasureTheory.integral_const,
    MeasureTheory.probReal_univ, one_smul]

/-- Multi-stream upper-bound IU rate (`eq_R_inr`, `main.tex:261, 400`) parameterized by the
power allocation fraction $\alpha$ and effective link SNRs $c_1, c_2$:
$R_{\mathrm{upper}}(\alpha) = B(\log_2(1 + (1 - \alpha) P c_1) + \log_2(1 + \alpha P c_2))$. -/
noncomputable def snrUpperRate (B P c₁ c₂ α : ℝ) : ℝ :=
  B * (Real.logb 2 (1 + (1 - α) * P * c₁) + Real.logb 2 (1 + α * P * c₂))

lemma snrUpperRate_def (B P c₁ c₂ α : ℝ) :
    snrUpperRate B P c₁ c₂ α =
      B * (Real.logb 2 (1 + (1 - α) * P * c₁) + Real.logb 2 (1 + α * P * c₂)) := by
  rw [snrUpperRate]

/-- Identification of `iuUpperRate` at power split $(\alpha P, (1 - \alpha) P)$ with
`snrUpperRate` for normalized link SNRs $c_1 = g_{\mathrm{R}} / (B N_0)$ and
$c_2 = g_{\mathrm{D}} / (B N_0)$. -/
theorem iuUpperRate_eq_snrUpperRate (B N₀ P g_D g_R α : ℝ) :
    iuUpperRate B N₀ (α * P) ((1 - α) * P) g_D g_R =
      snrUpperRate B P (g_R / (B * N₀)) (g_D / (B * N₀)) α := by
  rw [iuUpperRate_def, snrUpperRate_def, add_comm (Real.logb 2 _)]
  congr 1
  congr 1
  · congr 1; ring
  · congr 1; ring

/-- Unconstrained stationary point $\alpha^* = \frac{P c_2 - P c_1 + P^2 c_1 c_2}{2(P^2 c_1 c_2)}$
of the multi-stream upper-bound rate (`eq_lemma1`, `main.tex:277`). -/
noncomputable def lemma1UnconstrainedAlpha (P c₁ c₂ : ℝ) : ℝ :=
  (P * c₂ - P * c₁ + P ^ 2 * c₁ * c₂) / (2 * (P ^ 2 * c₁ * c₂))

lemma lemma1UnconstrainedAlpha_def (P c₁ c₂ : ℝ) :
    lemma1UnconstrainedAlpha P c₁ c₂ =
      (P * c₂ - P * c₁ + P ^ 2 * c₁ * c₂) / (2 * (P ^ 2 * c₁ * c₂)) := by
  rw [lemma1UnconstrainedAlpha]

/-- Paper's closed-form power allocation formula (`eq_lemma1`, `main.tex:277`):
$\min\{P_{\mathrm{N, Tx}} / P, \alpha^*\}$. -/
noncomputable def lemma1PaperAlpha (P P_N_Tx c₁ c₂ : ℝ) : ℝ :=
  min (P_N_Tx / P) (lemma1UnconstrainedAlpha P c₁ c₂)

lemma lemma1PaperAlpha_def (P P_N_Tx c₁ c₂ : ℝ) :
    lemma1PaperAlpha P P_N_Tx c₁ c₂ =
      min (P_N_Tx / P) (lemma1UnconstrainedAlpha P c₁ c₂) := by
  rw [lemma1PaperAlpha]

/-- Clamped optimal power allocation factor
$\alpha_{\mathrm{opt}} = \max(0, \min(\alpha_{\max}, \alpha^*))$ maximizing `snrUpperRate`
over the feasible interval $[0, \alpha_{\max}]$. -/
noncomputable def lemma1ExactAlpha (P P_N_Tx c₁ c₂ : ℝ) : ℝ :=
  max 0 (min (alphaMax P P_N_Tx) (lemma1UnconstrainedAlpha P c₁ c₂))

lemma lemma1ExactAlpha_def (P P_N_Tx c₁ c₂ : ℝ) :
    lemma1ExactAlpha P P_N_Tx c₁ c₂ =
      max 0 (min (alphaMax P P_N_Tx) (lemma1UnconstrainedAlpha P c₁ c₂)) := by
  rw [lemma1ExactAlpha]

/-- Exact completion-of-squares identity (`eq_deri`, `main.tex:404`) expressing the SNR product
$(1 + (1 - \alpha) P c_1)(1 + \alpha P c_2)$ as a downward-opening parabola centered at the
unconstrained stationary point `lemma1UnconstrainedAlpha P c₁ c₂`. -/
theorem lemma1_quad_identity {P c₁ c₂ : ℝ} (hP : P ≠ 0) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (α : ℝ) :
    (1 + (1 - α) * P * c₁) * (1 + α * P * c₂) =
      (c₁ + c₂ + P * c₁ * c₂) ^ 2 / (4 * c₁ * c₂) -
        P ^ 2 * c₁ * c₂ * (α - lemma1UnconstrainedAlpha P c₁ c₂) ^ 2 := by
  rw [lemma1UnconstrainedAlpha_def]
  field_simp [hP, hc₁, hc₂]
  ring

private lemma hasDerivAt_logb2 {y : ℝ} (hy : y ≠ 0) :
    HasDerivAt (Real.logb 2) ((y * Real.log 2)⁻¹) y := by
  have h : HasDerivAt (fun x ↦ Real.log x / Real.log 2) ((y * Real.log 2)⁻¹) y := by
    convert (Real.hasDerivAt_log hy).div_const (Real.log 2) using 1
    rw [div_eq_mul_inv, mul_inv_rev, mul_comm]
  exact h

/-- Exact derivative of the multi-stream upper-bound rate `snrUpperRate` with respect to
$\alpha$ on the open positivity domain (`sec_appendixA`, `main.tex:402-406`). -/
theorem lemma1_hasDerivAt_upperRate {B P c₁ c₂ α : ℝ}
    (h1 : 0 < 1 + (1 - α) * P * c₁) (h2 : 0 < 1 + α * P * c₂) :
    HasDerivAt (snrUpperRate B P c₁ c₂)
      (B * P * (c₂ - c₁ + P * c₁ * c₂ - 2 * α * P * c₁ * c₂) /
        (Real.log 2 * ((1 + (1 - α) * P * c₁) * (1 + α * P * c₂)))) α := by
  have hd1 : HasDerivAt (fun t ↦ 1 + (1 - t) * P * c₁) (-P * c₁) α := by
    simpa [sub_eq_add_neg] using
      (((hasDerivAt_id α).const_sub 1 |>.mul_const P).mul_const c₁).const_add 1
  have hd2 : HasDerivAt (fun t ↦ 1 + t * P * c₂) (P * c₂) α := by
    simpa using (((hasDerivAt_id α).mul_const P).mul_const c₂).const_add 1
  have hlog1 : HasDerivAt (fun t ↦ Real.logb 2 (1 + (1 - t) * P * c₁))
      ((-P * c₁) / ((1 + (1 - α) * P * c₁) * Real.log 2)) α := by
    refine ((hasDerivAt_logb2 h1.ne').comp α hd1).congr_deriv ?_; ring
  have hlog2 : HasDerivAt (fun t ↦ Real.logb 2 (1 + t * P * c₂))
      ((P * c₂) / ((1 + α * P * c₂) * Real.log 2)) α := by
    refine ((hasDerivAt_logb2 h2.ne').comp α hd2).congr_deriv ?_; ring
  have hsum : HasDerivAt (snrUpperRate B P c₁ c₂)
      (B * ((-P * c₁) / ((1 + (1 - α) * P * c₁) * Real.log 2) +
        (P * c₂) / ((1 + α * P * c₂) * Real.log 2))) α := by
    have hfn : snrUpperRate B P c₁ c₂ =
        fun t ↦ B * (Real.logb 2 (1 + (1 - t) * P * c₁) + Real.logb 2 (1 + t * P * c₂)) := by
      ext t; exact snrUpperRate_def B P c₁ c₂ t
    rw [hfn]; exact (hlog1.add hlog2).const_mul B
  have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  refine hsum.congr_deriv ?_
  rw [div_add_div _ _ (mul_ne_zero h1.ne' hlog2_ne) (mul_ne_zero h2.ne' hlog2_ne),
    ← mul_div_assoc]
  have hnum : B * ((-P * c₁) * ((1 + α * P * c₂) * Real.log 2) +
      ((1 + (1 - α) * P * c₁) * Real.log 2) * (P * c₂)) =
      (B * P * (c₂ - c₁ + P * c₁ * c₂ - 2 * α * P * c₁ * c₂)) * Real.log 2 := by ring
  have hden : ((1 + (1 - α) * P * c₁) * Real.log 2) * ((1 + α * P * c₂) * Real.log 2) =
      (Real.log 2 * ((1 + (1 - α) * P * c₁) * (1 + α * P * c₂))) * Real.log 2 := by ring
  rw [hnum, hden, mul_div_mul_right _ _ hlog2_ne]

private lemma proj_Icc_sq_lt {u c α : ℝ} (hu : 0 ≤ u) (hα : α ∈ Set.Icc 0 u)
    (hne : α ≠ max 0 (min u c)) : (max 0 (min u c) - c) ^ 2 < (α - c) ^ 2 := by
  by_cases hc0 : c < 0
  · rw [max_eq_left (le_trans (min_le_right u c) hc0.le)] at hne ⊢
    have hα_pos : 0 < α := lt_of_le_of_ne hα.1 hne.symm
    nlinarith
  · push Not at hc0
    by_cases hcu : c ≤ u
    · rw [min_eq_right hcu, max_eq_right hc0] at hne ⊢
      simpa using sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    · push Not at hcu
      rw [min_eq_left hcu.le, max_eq_right hu] at hne ⊢
      have hα_lt : α < u := lt_of_le_of_ne hα.2 hne
      nlinarith

/-- Strict uniqueness of `lemma1ExactAlpha` for Lemma 1 (`lemma1`, `main.tex:266-282`):
for $B, P, c_1, c_2 > 0$ and $P_{\mathrm{N, Tx}} \ge 0$, every $\alpha \in [0, \alpha_{\max}]$
distinct from `lemma1ExactAlpha` gives strictly lower `snrUpperRate`. -/
theorem lemma1_exact_strict_optimal {B P P_N_Tx c₁ c₂ : ℝ}
    (hB : 0 < B) (hP : 0 < P) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hPN : 0 ≤ P_N_Tx)
    {α : ℝ} (hα : α ∈ Set.Icc 0 (alphaMax P P_N_Tx))
    (hne : α ≠ lemma1ExactAlpha P P_N_Tx c₁ c₂) :
    snrUpperRate B P c₁ c₂ α <
      snrUpperRate B P c₁ c₂ (lemma1ExactAlpha P P_N_Tx c₁ c₂) := by
  set u := alphaMax P P_N_Tx
  have hu0 : 0 ≤ u := alphaMax_nonneg hP.le hPN
  have hu1 : u ≤ 1 := alphaMax_le_one P P_N_Tx
  set αopt := lemma1ExactAlpha P P_N_Tx c₁ c₂
  have hαopt_mem : αopt ∈ Set.Icc 0 u := by
    dsimp only [αopt]; rw [lemma1ExactAlpha_def]
    exact ⟨le_max_left 0 _, max_le hu0 (min_le_left u _)⟩
  have hpos_of_mem :
      ∀ t ∈ Set.Icc 0 u, 0 < 1 + (1 - t) * P * c₁ ∧ 0 < 1 + t * P * c₂ := fun t ht ↦
    ⟨by have : 0 ≤ 1 - t := sub_nonneg.mpr (le_trans ht.2 hu1); nlinarith [mul_pos hP hc₁],
     by nlinarith [ht.1, mul_pos hP hc₂]⟩
  obtain ⟨hα_1, hα_2⟩ := hpos_of_mem α hα
  obtain ⟨hopt_1, hopt_2⟩ := hpos_of_mem αopt hαopt_mem
  rw [snrUpperRate_def, snrUpperRate_def,
    ← Real.logb_mul hα_1.ne' hα_2.ne', ← Real.logb_mul hopt_1.ne' hopt_2.ne']
  refine mul_lt_mul_of_pos_left
    (Real.logb_lt_logb (by norm_num) (mul_pos hα_1 hα_2) ?_) hB
  rw [lemma1_quad_identity hP.ne' hc₁.ne' hc₂.ne' α,
    lemma1_quad_identity hP.ne' hc₁.ne' hc₂.ne' αopt]
  have hsq : (αopt - lemma1UnconstrainedAlpha P c₁ c₂) ^ 2 <
      (α - lemma1UnconstrainedAlpha P c₁ c₂) ^ 2 := by
    dsimp only [αopt]; rw [lemma1ExactAlpha_def]
    exact proj_Icc_sq_lt hu0 hα (by simpa [αopt, lemma1ExactAlpha_def] using hne)
  have hcoeff : 0 < P ^ 2 * c₁ * c₂ := by positivity
  nlinarith

/-- Global constrained optimality of `lemma1ExactAlpha` for Lemma 1 (`lemma1`, `main.tex:266-282`):
for $B, P, c_1, c_2 > 0$ and $P_{\mathrm{N, Tx}} \ge 0$, `lemma1ExactAlpha` maximizes `snrUpperRate`
over $[0, \alpha_{\max}]$. -/
theorem lemma1_exact_optimal {B P P_N_Tx c₁ c₂ : ℝ}
    (hB : 0 < B) (hP : 0 < P) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hPN : 0 ≤ P_N_Tx)
    {α : ℝ} (hα : α ∈ Set.Icc 0 (alphaMax P P_N_Tx)) :
    snrUpperRate B P c₁ c₂ α ≤
      snrUpperRate B P c₁ c₂ (lemma1ExactAlpha P P_N_Tx c₁ c₂) := by
  by_cases hne : α = lemma1ExactAlpha P P_N_Tx c₁ c₂
  · rw [hne]
  · exact (lemma1_exact_strict_optimal hB hP hc₁ hc₂ hPN hα hne).le

/-- Method 5 upper-bounds Method 4 (`main.tex:259-264`): the exhaustive single-stream Method 4
supremum rate is bounded above by the optimal multi-stream Method 5 rate at `lemma1ExactAlpha`. -/
theorem method4_le_method5 {B N₀ P P_N_Tx g_D g_R : ℝ}
    (hB : 0 < B) (hN₀ : 0 < N₀) (hP : 0 < P) (hPN : 0 ≤ P_N_Tx)
    (hgD : 0 < g_D) (hgR : 0 < g_R) :
    method4SupRate B N₀ P P_N_Tx g_D g_R ≤
      snrUpperRate B P (g_R / (B * N₀)) (g_D / (B * N₀))
        (lemma1ExactAlpha P P_N_Tx (g_R / (B * N₀)) (g_D / (B * N₀))) := by
  rw [method4SupRate_def]
  refine csSup_le ⟨iuRate B N₀ (0 * P) ((1 - 0) * P) g_D g_R, 0,
    ⟨le_rfl, alphaMax_nonneg hP.le hPN⟩, rfl⟩ ?_
  rintro r ⟨α, hα, rfl⟩
  have h1 := iuRate_le_iuUpperRate hB hN₀ (mul_nonneg hα.1 hP.le)
    (mul_nonneg (sub_nonneg.mpr (le_trans hα.2 (alphaMax_le_one P P_N_Tx))) hP.le) hgD.le hgR.le
  rw [iuUpperRate_eq_snrUpperRate] at h1
  have hden : 0 < B * N₀ := mul_pos hB hN₀
  exact le_trans h1 (lemma1_exact_optimal hB hP (div_pos hgR hden) (div_pos hgD hden) hPN hα)

/-- Under $P_{\mathrm{N, Tx}} \le P$ and $P c_2 - P c_1 + P^2 c_1 c_2 \ge 0$, `lemma1PaperAlpha`
agrees with `lemma1ExactAlpha` and maximizes `snrUpperRate` over $[0, P_{\mathrm{N, Tx}} / P]$. -/
theorem lemma1_paper_formula_optimal {B P P_N_Tx c₁ c₂ : ℝ}
    (hB : 0 < B) (hP : 0 < P) (hPN : 0 ≤ P_N_Tx) (hPN_le : P_N_Tx ≤ P)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hnum : 0 ≤ P * c₂ - P * c₁ + P ^ 2 * c₁ * c₂) :
    lemma1PaperAlpha P P_N_Tx c₁ c₂ = lemma1ExactAlpha P P_N_Tx c₁ c₂ ∧
      ∀ α ∈ Set.Icc 0 (P_N_Tx / P),
        snrUpperRate B P c₁ c₂ α ≤ snrUpperRate B P c₁ c₂ (lemma1PaperAlpha P P_N_Tx c₁ c₂) := by
  have halphaMax : alphaMax P P_N_Tx = P_N_Tx / P := by
    rw [alphaMax_def, min_eq_right ((div_le_one hP).mpr hPN_le)]
  have hunc_nonneg : 0 ≤ lemma1UnconstrainedAlpha P c₁ c₂ := by
    rw [lemma1UnconstrainedAlpha_def]; exact div_nonneg hnum (by positivity)
  have hmin_nonneg : 0 ≤ min (P_N_Tx / P) (lemma1UnconstrainedAlpha P c₁ c₂) :=
    le_min (div_nonneg hPN hP.le) hunc_nonneg
  have heq : lemma1PaperAlpha P P_N_Tx c₁ c₂ = lemma1ExactAlpha P P_N_Tx c₁ c₂ := by
    rw [lemma1PaperAlpha_def, lemma1ExactAlpha_def, halphaMax, max_eq_right hmin_nonneg]
  refine ⟨heq, fun α hα ↦ ?_⟩
  rw [heq]; exact lemma1_exact_optimal hB hP hc₁ hc₂ hPN (by rwa [halphaMax])

/-- Lower-boundary counterexample (`eq_lemma1`): when $P c_2 - P c_1 + P^2 c_1 c_2 < 0$,
`lemma1PaperAlpha` can be strictly negative whereas `lemma1ExactAlpha` clamps to $0$. -/
theorem lemma1_paper_formula_negative_counterexample :
    lemma1PaperAlpha 1 (1 / 2) 3 (1 / 2) = -1 / 3 ∧
      lemma1PaperAlpha 1 (1 / 2) 3 (1 / 2) < 0 ∧
      lemma1ExactAlpha 1 (1 / 2) 3 (1 / 2) = 0 := by
  rw [lemma1PaperAlpha_def, lemma1ExactAlpha_def, alphaMax_def, lemma1UnconstrainedAlpha_def]
  norm_num

/-- Upper-boundary counterexample (`eq_lemma1`): when $P_{\mathrm{N, Tx}} > P$ and
$\alpha^* > 1$, `lemma1PaperAlpha` exceeds $1$ whereas `lemma1ExactAlpha` clamps to $1$. -/
theorem lemma1_paper_formula_gt_one_counterexample :
    lemma1PaperAlpha 1 2 (1 / 3) 1 = 3 / 2 ∧
      1 < lemma1PaperAlpha 1 2 (1 / 3) 1 ∧
      lemma1ExactAlpha 1 2 (1 / 3) 1 = 1 := by
  rw [lemma1PaperAlpha_def, lemma1ExactAlpha_def, alphaMax_def, lemma1UnconstrainedAlpha_def]
  norm_num

/-- Appendix A counterexample (`eq_deri`, `main.tex:404`): at $B = P = c_1 = c_2 = 1$,
$\alpha = 1/2$, the true derivative of `snrUpperRate` is $0$, while the printed value is nonzero. -/
theorem appendixA_eq_deri_ne_deriv :
    HasDerivAt (snrUpperRate 1 1 1 1) 0 (1 / 2) ∧
      1 * Real.logb 2 ((1 + 1 * 1 - (1 / 2) * 1 * 1) * (1 + (1 / 2) * 1 * 1)) ≠ 0 := by
  refine ⟨?_, ?_⟩
  · simpa using lemma1_hasDerivAt_upperRate (B := 1) (P := 1) (c₁ := 1) (c₂ := 1)
      (α := 1 / 2) (by norm_num) (by norm_num)
  · have harg : (1 + 1 * 1 - (1 / 2 : ℝ) * 1 * 1) * (1 + (1 / 2) * 1 * 1) = 9 / 4 := by norm_num
    rw [one_mul, harg]; exact (Real.logb_pos (by norm_num) (by norm_num)).ne'

private lemma integrable_logb2_one_add {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} {u : Ω → ℝ}
    (hu_nonneg : ∀ ω, 0 ≤ u ω) (hu_int : MeasureTheory.Integrable u μ) :
    MeasureTheory.Integrable (fun ω ↦ Real.logb 2 (1 + u ω)) μ := by
  have hcont : Continuous (fun x : ℝ ↦ Real.log (1 + max 0 x) / Real.log 2) :=
    (Continuous.log (continuous_const.add (continuous_const.max continuous_id))
      fun x ↦ by dsimp; linarith [le_max_left (0 : ℝ) x]).div_const _
  have haesm : MeasureTheory.AEStronglyMeasurable (fun ω ↦ Real.logb 2 (1 + u ω)) μ :=
    (hcont.comp_aestronglyMeasurable hu_int.aestronglyMeasurable).congr
      (Filter.Eventually.of_forall fun ω ↦ by simp only [Real.logb, max_eq_right (hu_nonneg ω)])
  refine (hu_int.div_const (Real.log 2)).mono' haesm (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hnn : 0 ≤ Real.logb 2 (1 + u ω) := Real.logb_nonneg (by norm_num) (by linarith [hu_nonneg ω])
  rw [Real.norm_of_nonneg hnn, Real.logb]
  exact div_le_div_of_nonneg_right
    (by linarith [Real.log_le_sub_one_of_pos (by linarith [hu_nonneg ω] : 0 < 1 + u ω)])
    (Real.log_pos (by norm_num)).le

private lemma integral_logb2_one_add_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ] {u : Ω → ℝ}
    (hu_nonneg : ∀ ω, 0 ≤ u ω) (hu_int : MeasureTheory.Integrable u μ)
    (hlog_int : MeasureTheory.Integrable (fun ω ↦ Real.logb 2 (1 + u ω)) μ) :
    (∫ ω, Real.logb 2 (1 + u ω) ∂μ) ≤ Real.logb 2 (1 + ∫ ω, u ω ∂μ) := by
  set m := ∫ ω, u ω ∂μ
  have hm0 : 0 ≤ m := MeasureTheory.integral_nonneg hu_nonneg
  have hm_pos : 0 < 1 + m := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let c := Real.logb 2 (1 + m)
  let d := (1 + m) * Real.log 2
  have hle : ∀ ω, Real.logb 2 (1 + u ω) ≤ c + (u ω - m) / d := fun ω ↦ by
    have hu1 : 0 < 1 + u ω := by linarith [hu_nonneg ω]
    have hlog := Real.log_le_sub_one_of_pos (div_pos hu1 hm_pos)
    rw [Real.log_div hu1.ne' hm_pos.ne'] at hlog
    have hdiv := div_le_div_of_nonneg_right hlog hlog2.le
    have hsub : (Real.log (1 + u ω) - Real.log (1 + m)) / Real.log 2 =
        Real.logb 2 (1 + u ω) - c := by simp [c, Real.logb, sub_div]
    have hrhs : ((1 + u ω) / (1 + m) - 1) / Real.log 2 = (u ω - m) / d := by
      dsimp [d]; field_simp [hm_pos.ne', hlog2.ne']; ring
    linarith
  have hd_int : MeasureTheory.Integrable (fun ω ↦ (u ω - m) / d) μ :=
    (hu_int.sub (MeasureTheory.integrable_const m)).div_const d
  have hint_rhs : ∫ ω, (c + (u ω - m) / d) ∂μ = c := by
    rw [MeasureTheory.integral_add (MeasureTheory.integrable_const c) hd_int,
      MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul,
      MeasureTheory.integral_div,
      MeasureTheory.integral_sub hu_int (MeasureTheory.integrable_const m),
      MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul]
    simp [m]
  exact (MeasureTheory.integral_mono hlog_int
    ((MeasureTheory.integrable_const c).add hd_int) hle).trans_eq hint_rhs

/-- Jensen upper bound on the expected multi-stream rate (`lemma1`, `main.tex:268-277`). -/
theorem integral_iuUpperRate_le_snrUpperRate {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    {B N₀ P α : ℝ} (hB : 0 < B) (hN₀ : 0 < N₀) (hP : 0 ≤ P) (hα : α ∈ Set.Icc 0 1)
    {g_D g_R : Ω → ℝ} (hgD_nonneg : ∀ ω, 0 ≤ g_D ω) (hgR_nonneg : ∀ ω, 0 ≤ g_R ω)
    (hgD_int : MeasureTheory.Integrable g_D μ) (hgR_int : MeasureTheory.Integrable g_R μ) :
    (∫ ω, iuUpperRate B N₀ (α * P) ((1 - α) * P) (g_D ω) (g_R ω) ∂μ) ≤
      snrUpperRate B P (avgChannelSnr μ B N₀ g_R) (avgChannelSnr μ B N₀ g_D) α := by
  have hden : 0 < B * N₀ := mul_pos hB hN₀
  let uD := fun ω ↦ (α * P) * g_D ω / (B * N₀)
  let uR := fun ω ↦ ((1 - α) * P) * g_R ω / (B * N₀)
  have huD_nn : ∀ ω, 0 ≤ uD ω := fun ω ↦
    div_nonneg (mul_nonneg (mul_nonneg hα.1 hP) (hgD_nonneg ω)) hden.le
  have huR_nn : ∀ ω, 0 ≤ uR ω := fun ω ↦
    div_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hα.2) hP) (hgR_nonneg ω)) hden.le
  have huD_int := (hgD_int.const_mul (α * P)).div_const (B * N₀)
  have huR_int := (hgR_int.const_mul ((1 - α) * P)).div_const (B * N₀)
  have hlogD_int := integrable_logb2_one_add huD_nn huD_int
  have hlogR_int := integrable_logb2_one_add huR_nn huR_int
  have hmD : ∫ ω, uD ω ∂μ = α * P * avgChannelSnr μ B N₀ g_D := by
    simp only [uD, avgChannelSnr_def, MeasureTheory.integral_div, MeasureTheory.integral_const_mul]
    ring
  have hmR : ∫ ω, uR ω ∂μ = (1 - α) * P * avgChannelSnr μ B N₀ g_R := by
    simp only [uR, avgChannelSnr_def, MeasureTheory.integral_div, MeasureTheory.integral_const_mul]
    ring
  simp_rw [iuUpperRate_def]
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_add hlogD_int hlogR_int,
    snrUpperRate_def, add_comm (Real.logb 2 (1 + (1 - α) * P * _))]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (by simpa [uD, hmD] using integral_logb2_one_add_le huD_nn huD_int hlogD_int)
    (by simpa [uR, hmR] using integral_logb2_one_add_le huR_nn huR_int hlogR_int)) hB.le

/-- Stochastic channel-level Lemma 1 (`lemma1`, `main.tex:266-282`): expected `iuChannelRate`
is bounded above by `snrUpperRate` at the average link SNRs and `lemma1ExactAlpha`. -/
theorem lemma1_channel_stochastic_upper_bound {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    {N N_T : ℕ} {B N₀ P P_N_Tx α : ℝ}
    (hB : 0 < B) (hN₀ : 0 < N₀) (hP : 0 < P) (hPN : 0 ≤ P_N_Tx)
    (hα : α ∈ Set.Icc 0 (alphaMax P P_N_Tx))
    {h_D : Ω → EuclideanSpace ℂ (Fin N_T)} {h_RI : Ω → EuclideanSpace ℂ (Fin N)}
    {φ : Ω → (Fin N → ℝ)} {h_BR : Ω → Matrix (Fin N) (Fin N_T) ℂ}
    {w_D w_R : Ω → EuclideanSpace ℂ (Fin N_T)}
    (hgD_int : MeasureTheory.Integrable (fun ω ↦ linkGain (h_D ω) (w_D ω)) μ)
    (hgR_int : MeasureTheory.Integrable (fun ω ↦ linkGain
      (risEffectiveChannel (h_RI ω) (fun n ↦ risReflectionMatrix (φ ω) n n) (h_BR ω))
      (w_R ω)) μ) :
    let c₁ := avgChannelSnr μ B N₀ (fun ω ↦ linkGain
      (risEffectiveChannel (h_RI ω) (fun n ↦ risReflectionMatrix (φ ω) n n) (h_BR ω)) (w_R ω))
    let c₂ := avgChannelSnr μ B N₀ (fun ω ↦ linkGain (h_D ω) (w_D ω))
    0 < c₁ → 0 < c₂ →
    (∫ ω, iuChannelRate B N₀ (α * P) ((1 - α) * P)
        (h_D ω) (h_RI ω) (φ ω) (h_BR ω) (w_D ω) (w_R ω) ∂μ) ≤
      snrUpperRate B P c₁ c₂ (lemma1ExactAlpha P P_N_Tx c₁ c₂) := by
  intro c₁ c₂ hc₁ hc₂
  have hα01 : α ∈ Set.Icc 0 1 := ⟨hα.1, le_trans hα.2 (alphaMax_le_one P P_N_Tx)⟩
  have hden : 0 < B * N₀ := mul_pos hB hN₀
  let gD := fun ω ↦ linkGain (h_D ω) (w_D ω)
  let gR := fun ω ↦ linkGain
    (risEffectiveChannel (h_RI ω) (fun n ↦ risReflectionMatrix (φ ω) n n) (h_BR ω)) (w_R ω)
  have hu_nn : ∀ ω, 0 ≤ ((α * P) * gD ω + ((1 - α) * P) * gR ω) / (B * N₀) := fun ω ↦
    div_nonneg (add_nonneg (mul_nonneg (mul_nonneg hα01.1 hP.le) (linkGain_nonneg _ _))
      (mul_nonneg (mul_nonneg (sub_nonneg.mpr hα01.2) hP.le) (linkGain_nonneg _ _))) hden.le
  have hrate_int : MeasureTheory.Integrable (fun ω ↦ iuChannelRate B N₀ (α * P) ((1 - α) * P)
      (h_D ω) (h_RI ω) (φ ω) (h_BR ω) (w_D ω) (w_R ω)) μ :=
    ((integrable_logb2_one_add hu_nn (((hgD_int.const_mul (α * P)).add
      (hgR_int.const_mul ((1 - α) * P))).div_const _)).const_mul B).congr
      (Filter.Eventually.of_forall fun ω ↦ by simp [iuChannelRate_def, iuRate_def, gD, gR])
  have hupp_int : MeasureTheory.Integrable (fun ω ↦ iuChannelUpperRate B N₀ (α * P) ((1 - α) * P)
      (h_D ω) (h_RI ω) (φ ω) (h_BR ω) (w_D ω) (w_R ω)) μ :=
    (((integrable_logb2_one_add (fun ω ↦ div_nonneg (mul_nonneg (mul_nonneg hα01.1 hP.le)
        (linkGain_nonneg _ _)) hden.le) ((hgD_int.const_mul _).div_const _)).add
      (integrable_logb2_one_add (fun ω ↦ div_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hα01.2)
        hP.le) (linkGain_nonneg _ _)) hden.le) ((hgR_int.const_mul _).div_const _))).const_mul B)
      |>.congr (Filter.Eventually.of_forall fun ω ↦ by
        simp [iuChannelUpperRate_def, iuUpperRate_def])
  have h1 : (∫ ω, iuChannelRate B N₀ (α * P) ((1 - α) * P)
        (h_D ω) (h_RI ω) (φ ω) (h_BR ω) (w_D ω) (w_R ω) ∂μ) ≤
      ∫ ω, iuChannelUpperRate B N₀ (α * P) ((1 - α) * P)
        (h_D ω) (h_RI ω) (φ ω) (h_BR ω) (w_D ω) (w_R ω) ∂μ :=
    MeasureTheory.integral_mono hrate_int hupp_int fun ω ↦ iuChannelRate_le_iuChannelUpperRate
      hB hN₀ (mul_nonneg hα01.1 hP.le) (mul_nonneg (sub_nonneg.mpr hα01.2) hP.le)
  have h2 : (∫ ω, iuChannelUpperRate B N₀ (α * P) ((1 - α) * P)
        (h_D ω) (h_RI ω) (φ ω) (h_BR ω) (w_D ω) (w_R ω) ∂μ) ≤
      snrUpperRate B P c₁ c₂ α := by
    simpa only [iuChannelUpperRate_def] using integral_iuUpperRate_le_snrUpperRate hB hN₀ hP.le
      hα01 (fun ω ↦ linkGain_nonneg (h_D ω) (w_D ω)) (fun ω ↦ linkGain_nonneg _ (w_R ω))
      hgD_int hgR_int
  exact (h1.trans h2).trans (lemma1_exact_optimal hB hP hc₁ hc₂ hPN hα)

end Lemma1

section Lemma2

/-- Single-stream achievable IU rate (`eq_R_defi`, `main.tex:411`) parameterized by the power
allocation fraction $\alpha$ and effective link SNRs $c_1, c_2$:
$R(\alpha) = B\log_2(1 + (1 - \alpha) P c_1 + \alpha P c_2)$. -/
noncomputable def snrLinkRate (B P c₁ c₂ α : ℝ) : ℝ :=
  B * Real.logb 2 (1 + (1 - α) * P * c₁ + α * P * c₂)

lemma snrLinkRate_def (B P c₁ c₂ α : ℝ) :
    snrLinkRate B P c₁ c₂ α =
      B * Real.logb 2 (1 + (1 - α) * P * c₁ + α * P * c₂) := by
  rw [snrLinkRate]

/-- Identification of `iuRate` at power split $(\alpha P, (1 - \alpha) P)$ with `snrLinkRate`
for normalized link SNRs $c_1 = g_{\mathrm{R}} / (B N_0)$ and $c_2 = g_{\mathrm{D}} / (B N_0)$. -/
theorem iuRate_eq_snrLinkRate {B N₀ P g_D g_R : ℝ} (hB : B ≠ 0) (hN₀ : N₀ ≠ 0) (α : ℝ) :
    iuRate B N₀ (α * P) ((1 - α) * P) g_D g_R =
      snrLinkRate B P (g_R / (B * N₀)) (g_D / (B * N₀)) α := by
  rw [iuRate_def, snrLinkRate_def]
  congr 2; field_simp [hB, hN₀]; ring

/-- Exact derivative of the single-stream IU rate with respect to the power allocation
fraction $\alpha$ (`main.tex:415`):
$\frac{\mathrm{d}R}{\mathrm{d}\alpha} =
\frac{B P (c_2 - c_1)}{\ln 2 \cdot (1 + (1 - \alpha) P c_1 + \alpha P c_2)}$. -/
theorem lemma2_hasDerivAt {B P c₁ c₂ α : ℝ}
    (hpos : 0 < 1 + (1 - α) * P * c₁ + α * P * c₂) :
    HasDerivAt (snrLinkRate B P c₁ c₂)
      (B * P * (c₂ - c₁) / (Real.log 2 * (1 + (1 - α) * P * c₁ + α * P * c₂))) α := by
  have hlin : HasDerivAt (fun t ↦ 1 + (1 - t) * P * c₁ + t * P * c₂) (P * (c₂ - c₁)) α := by
    have hd1 : HasDerivAt (fun t ↦ (1 - t) * P * c₁) ((-1) * P * c₁) α :=
      ((hasDerivAt_id α).const_sub 1 |>.mul_const P).mul_const c₁
    have hd2 : HasDerivAt (fun t ↦ t * P * c₂) (1 * P * c₂) α :=
      ((hasDerivAt_id α).mul_const P).mul_const c₂
    convert (hd1.const_add 1).add hd2 using 1; ring
  have hcomp : HasDerivAt (snrLinkRate B P c₁ c₂)
      (B * (((1 + (1 - α) * P * c₁ + α * P * c₂) * Real.log 2)⁻¹ * (P * (c₂ - c₁)))) α := by
    have hfn : snrLinkRate B P c₁ c₂ =
        fun t ↦ B * Real.logb 2 (1 + (1 - t) * P * c₁ + t * P * c₂) := by
      ext t; exact snrLinkRate_def B P c₁ c₂ t
    rw [hfn]
    exact ((hasDerivAt_logb2 hpos.ne').comp α hlin).const_mul B
  have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  convert hcomp using 1
  field_simp [hpos.ne', hlog2_ne]

/-- Whenever $B > 0$, $P > 0$, $0 \le c_1 < c_2$, the single-stream IU rate `snrLinkRate` is
strictly increasing in the power allocation fraction $\alpha$ on $[0, 1]$ (`lemma2`,
`main.tex:286-291`). -/
theorem lemma2_strictMonoOn {B P c₁ c₂ : ℝ}
    (hB : 0 < B) (hP : 0 < P) (hc₁ : 0 ≤ c₁) (hc : c₁ < c₂) :
    StrictMonoOn (snrLinkRate B P c₁ c₂) (Set.Icc 0 1) := by
  intro α₁ hα₁ α₂ hα₂ hlt
  rw [snrLinkRate_def, snrLinkRate_def]
  have hc₂ : 0 ≤ c₂ := le_trans hc₁ hc.le
  have hpos1 : 0 < 1 + (1 - α₁) * P * c₁ + α₁ * P * c₂ := by
    have ha : 0 ≤ (1 - α₁) * P * c₁ :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hα₁.2) hP.le) hc₁
    have hb : 0 ≤ α₁ * P * c₂ := mul_nonneg (mul_nonneg hα₁.1 hP.le) hc₂
    linarith
  have hdiff : (1 + (1 - α₂) * P * c₁ + α₂ * P * c₂) -
      (1 + (1 - α₁) * P * c₁ + α₁ * P * c₂) = (α₂ - α₁) * P * (c₂ - c₁) := by ring
  have harg_lt : 1 + (1 - α₁) * P * c₁ + α₁ * P * c₂ < 1 + (1 - α₂) * P * c₁ + α₂ * P * c₂ := by
    have hprod : 0 < (α₂ - α₁) * P * (c₂ - c₁) :=
      mul_pos (mul_pos (sub_pos.mpr hlt) hP) (sub_pos.mpr hc)
    linarith
  exact mul_lt_mul_of_pos_left (Real.logb_lt_logb (by norm_num) hpos1 harg_lt) hB

/-- Under $B > 0$, $P > 0$, $0 \le c_1 < c_2$, and $P_{\mathrm{N, Tx}} \ge 0$, allocating the
maximum admissible direct-link power fraction $\alpha_{\max} = \min(1, P_{\mathrm{N, Tx}} / P)$
maximizes `snrLinkRate` over $[0, \alpha_{\max}]$, with strict dominance for every
$\alpha < \alpha_{\max}$ (`lemma2`, `main.tex:286-291`). -/
theorem lemma2_optimal_direct_power {B P P_N_Tx c₁ c₂ : ℝ}
    (hB : 0 < B) (hP : 0 < P) (hc₁ : 0 ≤ c₁) (hc : c₁ < c₂) (hPN : 0 ≤ P_N_Tx) :
    (∀ α ∈ Set.Icc 0 (alphaMax P P_N_Tx),
      snrLinkRate B P c₁ c₂ α ≤ snrLinkRate B P c₁ c₂ (alphaMax P P_N_Tx)) ∧
    (∀ α ∈ Set.Icc 0 (alphaMax P P_N_Tx), α < alphaMax P P_N_Tx →
      snrLinkRate B P c₁ c₂ α < snrLinkRate B P c₁ c₂ (alphaMax P P_N_Tx)) := by
  have hsmono := lemma2_strictMonoOn hB hP hc₁ hc
  have hsub : Set.Icc 0 (alphaMax P P_N_Tx) ⊆ Set.Icc 0 1 :=
    Set.Icc_subset_Icc_right (alphaMax_le_one P P_N_Tx)
  have hmax_mem : alphaMax P P_N_Tx ∈ Set.Icc 0 1 :=
    ⟨alphaMax_nonneg hP.le hPN, alphaMax_le_one P P_N_Tx⟩
  refine ⟨fun α hα ↦ hsmono.monotoneOn (hsub hα) hmax_mem hα.2,
    fun α hα hlt ↦ hsmono (hsub hα) hmax_mem hlt⟩

/-- Optimality of Method 3 (`lemma2`, `main.tex:286-291`): whenever the direct BS–IU link has
strictly higher directional gain than the cascaded BS–RIS–IU link ($g_{\mathrm{D}} > g_{\mathrm{R}}
\ge 0$), Method 3 achieves the exact Method 4 supremum rate. -/
theorem method3_eq_method4_of_gt {B N₀ P P_N_Tx g_D g_R : ℝ}
    (hB : 0 < B) (hN₀ : 0 < N₀) (hP : 0 < P) (hPN : 0 ≤ P_N_Tx)
    (hgR : 0 ≤ g_R) (hg : g_R < g_D) :
    method4SupRate B N₀ P P_N_Tx g_D g_R =
      iuRate B N₀ (method3Power P P_N_Tx).1 (method3Power P P_N_Tx).2 g_D g_R := by
  refine le_antisymm ?_ (method3_le_method4 hB.le hN₀.le hP.le hPN (le_trans hgR hg.le) hgR)
  rw [method4SupRate_def]
  refine csSup_le ⟨iuRate B N₀ (alphaMax P P_N_Tx * P) ((1 - alphaMax P P_N_Tx) * P) g_D g_R,
    alphaMax P P_N_Tx, ⟨alphaMax_nonneg hP.le hPN, le_rfl⟩, rfl⟩ ?_
  rintro r ⟨α, hα, rfl⟩
  have hden : 0 < B * N₀ := mul_pos hB hN₀
  have hopt := (lemma2_optimal_direct_power hB hP (div_nonneg hgR hden.le)
    (div_lt_div_of_pos_right hg hden) hPN).1 α hα
  rw [iuRate_eq_snrLinkRate hB.ne' hN₀.ne' α]
  refine le_trans hopt ?_
  rw [← iuRate_eq_snrLinkRate hB.ne' hN₀.ne' (alphaMax P P_N_Tx)]
  have hmul : alphaMax P P_N_Tx * P = min P P_N_Tx := alphaMax_mul_eq_min hP.le hPN
  have hsub : (1 - alphaMax P P_N_Tx) * P = P - min P P_N_Tx := by
    calc (1 - alphaMax P P_N_Tx) * P = P - alphaMax P P_N_Tx * P := by ring
      _ = P - min P P_N_Tx := by rw [hmul]
  simp [hmul, hsub]

/-- Jensen upper bound on the expected single-stream rate (`lemma2`, `main.tex:286-291`). -/
theorem integral_iuRate_le_snrLinkRate {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    {B N₀ P α : ℝ} (hB : 0 < B) (hN₀ : 0 < N₀) (hP : 0 ≤ P) (hα : α ∈ Set.Icc 0 1)
    {g_D g_R : Ω → ℝ} (hgD_nonneg : ∀ ω, 0 ≤ g_D ω) (hgR_nonneg : ∀ ω, 0 ≤ g_R ω)
    (hgD_int : MeasureTheory.Integrable g_D μ) (hgR_int : MeasureTheory.Integrable g_R μ) :
    (∫ ω, iuRate B N₀ (α * P) ((1 - α) * P) (g_D ω) (g_R ω) ∂μ) ≤
      snrLinkRate B P (avgChannelSnr μ B N₀ g_R) (avgChannelSnr μ B N₀ g_D) α := by
  have hden : 0 < B * N₀ := mul_pos hB hN₀
  let u := fun ω ↦ ((α * P) * g_D ω + ((1 - α) * P) * g_R ω) / (B * N₀)
  have hu_nn : ∀ ω, 0 ≤ u ω := fun ω ↦ div_nonneg (add_nonneg
    (mul_nonneg (mul_nonneg hα.1 hP) (hgD_nonneg ω))
    (mul_nonneg (mul_nonneg (sub_nonneg.mpr hα.2) hP) (hgR_nonneg ω))) hden.le
  have hu_int : MeasureTheory.Integrable u μ :=
    ((hgD_int.const_mul (α * P)).add (hgR_int.const_mul ((1 - α) * P))).div_const _
  have hlog_int : MeasureTheory.Integrable (fun ω ↦ Real.logb 2 (1 + u ω)) μ :=
    integrable_logb2_one_add hu_nn hu_int
  have hj := integral_logb2_one_add_le hu_nn hu_int hlog_int
  have hm : ∫ ω, u ω ∂μ =
      (1 - α) * P * avgChannelSnr μ B N₀ g_R + α * P * avgChannelSnr μ B N₀ g_D := by
    have hadd := MeasureTheory.integral_add
      (hgD_int.const_mul (α * P)) (hgR_int.const_mul ((1 - α) * P))
    simp only [u, avgChannelSnr_def, MeasureTheory.integral_div, hadd,
      MeasureTheory.integral_const_mul]
    ring
  simp_rw [iuRate_def]
  rw [MeasureTheory.integral_const_mul, snrLinkRate_def]
  exact mul_le_mul_of_nonneg_left (by simpa [u, hm, add_assoc] using hj) hB.le

/-- Stochastic channel-level Lemma 2 (`lemma2`, `main.tex:286-291`): if $c_1 < c_2$ for average
channel SNRs, `alphaMax` maximizes `snrLinkRate` over $[0, \alpha_{\max}]$ with strict dominance
for $\alpha < \alpha_{\max}$. -/
theorem lemma2_channel_avgSnr_optimal {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} {N N_T : ℕ} {B N₀ P P_N_Tx : ℝ}
    (hB : 0 < B) (hN₀ : 0 < N₀) (hP : 0 < P) (hPN : 0 ≤ P_N_Tx)
    (h_D : Ω → EuclideanSpace ℂ (Fin N_T)) (h_RI : Ω → EuclideanSpace ℂ (Fin N))
    (φ : Ω → (Fin N → ℝ)) (h_BR : Ω → Matrix (Fin N) (Fin N_T) ℂ)
    (w_D w_R : Ω → EuclideanSpace ℂ (Fin N_T)) :
    let c₁ := avgChannelSnr μ B N₀ (fun ω ↦ linkGain
      (risEffectiveChannel (h_RI ω) (fun n ↦ risReflectionMatrix (φ ω) n n) (h_BR ω)) (w_R ω))
    let c₂ := avgChannelSnr μ B N₀ (fun ω ↦ linkGain (h_D ω) (w_D ω))
    c₁ < c₂ →
    (∀ α ∈ Set.Icc 0 (alphaMax P P_N_Tx),
      snrLinkRate B P c₁ c₂ α ≤ snrLinkRate B P c₁ c₂ (alphaMax P P_N_Tx)) ∧
    (∀ α ∈ Set.Icc 0 (alphaMax P P_N_Tx), α < alphaMax P P_N_Tx →
      snrLinkRate B P c₁ c₂ α < snrLinkRate B P c₁ c₂ (alphaMax P P_N_Tx)) :=
  fun hc ↦ lemma2_optimal_direct_power hB hP
    (avgChannelSnr_nonneg μ hB.le hN₀.le (fun _ ↦ linkGain_nonneg _ _)) hc hPN

/-- Explicit Appendix B counterexample (`main.tex:415`): at $B = 1$, $P = 1$, $c_1 = 0$, $c_2 = 1$,
$\alpha = 0$, the exact derivative of `snrLinkRate` is $1 / \ln 2 \ne 1$. -/
theorem appendixB_deriv_paper_ne_actual :
    HasDerivAt (snrLinkRate 1 1 0 1) (1 / Real.log 2) 0 ∧
      (1 * 1 * (1 - 0)) / ((1 * 1 - 1 * 0) * 0 + 1 * 0 + 1) ≠ 1 / Real.log 2 := by
  refine ⟨?_, ?_⟩
  · simpa using lemma2_hasDerivAt (B := 1) (P := 1) (c₁ := 0) (c₂ := 1) (α := 0) (by norm_num)
  · have hval : ((1 : ℝ) * 1 * (1 - 0)) / ((1 * 1 - 1 * 0) * 0 + 1 * 0 + 1) = 1 := by norm_num
    rw [hval]
    intro heq
    have hlog_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    have hlog1 : Real.log 2 = 1 := by
      have h := congrArg (· * Real.log 2) heq
      rwa [one_mul, one_div, inv_mul_cancel₀ hlog_ne] at h
    have hexp : (2 : ℝ) = Real.exp 1 := by rw [← hlog1, Real.exp_log (by norm_num)]
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]

end Lemma2

end Papers.arxiv_2209_10367

end

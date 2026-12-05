module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shima Salar Hosseini, Paeiz Azmi, Nader
   Mokari, "Average Age of Information Minimization in Reliable Covert Communication on
   Time-Varying Channels", arXiv:2205.01533 (v1), https://arxiv.org/abs/2205.01533. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2205_01533.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Reliable Covert PD-NOMA Rate Calculus, Subproblems, and Alternating Optimization

This module formalizes the power-domain non-orthogonal multiple access (PD-NOMA) achievable rate
properties, the exact linear programming (LP) solution for the age of information (AoI)
subproblem, the first-order Taylor successive convex approximation (SCA) concave lower bound for
the power allocation subproblem, the feasibility and monotone objective descent of the
alternating optimization trajectory, and an intended-domain non-vacuity witness for
`arXiv:2205.01533v1`.

## Main declarations

- **PD-NOMA rate calculus & upstream bridge**: `nomaAchievableRateNat_eq_log_mul_bits`,
  `nomaAchievableRateBits_eq_nomaInterfRate`, `nomaAchievableRateBits_nonneg`,
  `nomaAchievableRateBits_pos`, `nomaAchievableRateBits_le_singleUserBound`,
  `sic_rate_and_aoi_ordering_of_power_le`, `nomaAchievableRateBits_addUser_strictAnti`.
- **Subproblem 1 (AoI LP exact solution)**: `optimalAoIDelay`, `optimalAoIDelay_def`,
  `aoiSubproblem_feasible_iff`, `aoiSubproblem_optimal_delay`.
- **Subproblem 2 (SCA concave lower bound)**: `nomaAchievableRateBits_eq_sub_logb`,
  `scaRateLowerBound_self`, `scaRateLowerBound_le_nomaAchievableRateBits`,
  `isPowerSubproblemFeasible_of_isScaSubproblemFeasible`, `isScaSubproblemFeasible_self`.
- **Alternating optimization & non-vacuity**: `alternating_step_feasible_and_monotone`,
  `jointProblem_averageAoI_lowerBound`, `jointProblem_nonempty_intended_domain`.

## Source correspondence

Corresponds to `2022-05-03.tex` (`arXiv:2205.01533v1`):
- Section II.A: PD-NOMA achievable rate in nats and bits/s/Hz.
- Section II.D–E (`\label{ageformula}`, Fig. 2):
  average AoI, AoC coherence bound, and repaired SIC rate/AoI ordering.
- Section III.A–B: joint optimization problem, LP AoI subproblem, SCA power subproblem,
  and alternating trajectory monotonicity.
- Section IV: strict rate degradation when adding users.
-/

public section

namespace Papers.arxiv_2205_01533

open PaperLib

/-! ### Private Auxiliary Lemmas -/

private theorem log_two_pos : 0 < Real.log 2 :=
  Real.log_pos (by norm_num)

private theorem one_lt_two : (1 : ℝ) < 2 := by
  norm_num

private theorem nomaInterferencePower_nonneg {K : ℕ} {p : Fin K → ℝ} (hp : ∀ j, 0 ≤ p j)
    (k : Fin K) : 0 ≤ nomaInterferencePower p k := by
  rw [nomaInterferencePower_def]
  exact Finset.sum_nonneg fun j _ ↦ hp j

private theorem nomaInterferencePower_add_le_of_lt {K : ℕ} {p : Fin K → ℝ} (hp : ∀ j, 0 ≤ p j)
    {i j : Fin K} (hij : i < j) :
    nomaInterferencePower p j + p j ≤ nomaInterferencePower p i := by
  rw [nomaInterferencePower_def, nomaInterferencePower_def]
  have hsub :
      insert j (Finset.univ.filter fun l : Fin K ↦ j < l) ⊆
        Finset.univ.filter fun l : Fin K ↦ i < l := by
    intro l hl
    rcases Finset.mem_insert.mp hl with rfl | hl'
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
    · exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, lt_trans hij (Finset.mem_filter.mp hl').2⟩
  have hnotmem : j ∉ Finset.univ.filter fun l : Fin K ↦ j < l := by
    simp
  calc
    (∑ l : Fin K with j < l, p l) + p j
      = ∑ l ∈ insert j (Finset.univ.filter fun l : Fin K ↦ j < l), p l := by
          rw [Finset.sum_insert hnotmem, add_comm]
    _ ≤ ∑ l : Fin K with i < l, p l := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hsub ?_
          intro l _ _
          exact hp l

private theorem nomaInterferencePower_castSucc {K : ℕ} (p : Fin K → ℝ)
    (p' : Fin (K + 1) → ℝ) (hp' : ∀ j : Fin K, p' (Fin.castSucc j) = p j) (k : Fin K) :
    nomaInterferencePower p' (Fin.castSucc k) =
      nomaInterferencePower p k + p' (Fin.last K) := by
  rw [nomaInterferencePower_def, nomaInterferencePower_def, Finset.sum_filter,
    Finset.sum_filter, Fin.sum_univ_castSucc]
  simp [Fin.castSucc_lt_castSucc_iff, Fin.castSucc_lt_last, hp']

/-! ### 1. PD-NOMA Rate Calculus and Upstream Bridge -/

/-- Conversion between the natural-logarithm rate `nomaAchievableRateNat` (in nats per channel
use) and the base-2 logarithm rate `nomaAchievableRateBits` (in bits/s/Hz) in `\label{nomarate}`:
`R_k^{nat} = ln(2) R_k`. -/
theorem nomaAchievableRateNat_eq_log_mul_bits {K : ℕ} (h p : Fin K → ℝ) (σSq : ℝ) (k : Fin K) :
    nomaAchievableRateNat h p σSq k = Real.log 2 * nomaAchievableRateBits h p σSq k := by
  rw [nomaAchievableRateNat_def, nomaAchievableRateBits_def, Real.logb,
    mul_div_cancel₀ _ log_two_pos.ne']

/-- Bridge between the `K`-user PD-NOMA rate `nomaAchievableRateBits` and the general single-link
NOMA interference rate `InformationTheory.NomaChannel.nomaInterfRate` from
`PaperLib.InformationTheory.NomaChannel.Basic` with signal power fraction `p_k / p_a`,
interference power fraction `(∑_{j > k} p_j) / p_a`, and total transmit power `p_a`. -/
theorem nomaAchievableRateBits_eq_nomaInterfRate {K : ℕ} (h p : Fin K → ℝ) (σSq : ℝ) (g : ℂ)
    (k : Fin K) (hP : 0 < totalTransmitPower p) (hg : Complex.normSq g = h k) :
    nomaAchievableRateBits h p σSq k =
      InformationTheory.NomaChannel.nomaInterfRate
        (p k / totalTransmitPower p)
        (nomaInterferencePower p k / totalTransmitPower p)
        (totalTransmitPower p) g σSq := by
  rw [nomaAchievableRateBits_def, InformationTheory.NomaChannel.nomaInterfRate_def,
    div_mul_cancel₀ _ hP.ne', div_mul_cancel₀ _ hP.ne', hg, mul_comm (p k) (h k),
    mul_comm (nomaInterferencePower p k) (h k)]

/-- Nonnegativity of `nomaAchievableRateBits` for nonnegative channel gains, nonnegative power
allocations, and positive noise variance. -/
theorem nomaAchievableRateBits_nonneg {K : ℕ} {h p : Fin K → ℝ} {σSq : ℝ} (k : Fin K)
    (hh : 0 ≤ h k) (hp : ∀ j, 0 ≤ p j) (hσ : 0 < σSq) :
    0 ≤ nomaAchievableRateBits h p σSq k := by
  rw [nomaAchievableRateBits_def]
  have hI : 0 ≤ nomaInterferencePower p k := nomaInterferencePower_nonneg hp k
  have hden : 0 < h k * nomaInterferencePower p k + σSq :=
    add_pos_of_nonneg_of_pos (mul_nonneg hh hI) hσ
  have hsinr : 0 ≤ h k * p k / (h k * nomaInterferencePower p k + σSq) :=
    div_nonneg (mul_nonneg hh (hp k)) hden.le
  exact Real.logb_nonneg one_lt_two (by linarith)

/-- Strict positivity of `nomaAchievableRateBits` when user `k` has positive channel gain and
positive allocated power under nonnegative interference and positive noise variance. -/
theorem nomaAchievableRateBits_pos {K : ℕ} {h p : Fin K → ℝ} {σSq : ℝ} (k : Fin K)
    (hh : 0 < h k) (hpk : 0 < p k) (hp : ∀ j, 0 ≤ p j) (hσ : 0 < σSq) :
    0 < nomaAchievableRateBits h p σSq k := by
  rw [nomaAchievableRateBits_def]
  have hI : 0 ≤ nomaInterferencePower p k := nomaInterferencePower_nonneg hp k
  have hden : 0 < h k * nomaInterferencePower p k + σSq :=
    add_pos_of_nonneg_of_pos (mul_nonneg hh.le hI) hσ
  have hsinr : 0 < h k * p k / (h k * nomaInterferencePower p k + σSq) :=
    div_pos (mul_pos hh hpk) hden
  exact Real.logb_pos one_lt_two (by linarith)

/-- Single-user interference-free capacity upper bound
`R_k ≤ log₂(1 + h_{ak} P_{max} / σ²)` when `∑_j p_j ≤ P_{max}`. -/
theorem nomaAchievableRateBits_le_singleUserBound {K : ℕ} {h p : Fin K → ℝ} {σSq Pmax : ℝ}
    (k : Fin K) (hh : 0 ≤ h k) (hp : ∀ j, 0 ≤ p j) (hPmax : totalTransmitPower p ≤ Pmax)
    (hσ : 0 < σSq) :
    nomaAchievableRateBits h p σSq k ≤ Real.logb 2 (1 + h k * Pmax / σSq) := by
  rw [nomaAchievableRateBits_def]
  have hI : 0 ≤ nomaInterferencePower p k := nomaInterferencePower_nonneg hp k
  have hden : 0 < h k * nomaInterferencePower p k + σSq :=
    add_pos_of_nonneg_of_pos (mul_nonneg hh hI) hσ
  have hpk_le_tot : p k ≤ totalTransmitPower p := by
    rw [totalTransmitPower_def]
    exact Finset.single_le_sum (fun j _ ↦ hp j) (Finset.mem_univ k)
  have hsinr_nonneg : 0 ≤ h k * p k / (h k * nomaInterferencePower p k + σSq) :=
    div_nonneg (mul_nonneg hh (hp k)) hden.le
  have hstep1 :
      h k * p k / (h k * nomaInterferencePower p k + σSq) ≤ h k * p k / σSq :=
    div_le_div_of_nonneg_left (mul_nonneg hh (hp k)) hσ
      (by nlinarith [mul_nonneg hh hI])
  have hstep2 : h k * p k / σSq ≤ h k * Pmax / σSq :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (le_trans hpk_le_tot hPmax) hh) hσ.le
  have harg1 : 0 < 1 + h k * p k / (h k * nomaInterferencePower p k + σSq) := by linarith
  have harg2 :
      1 + h k * p k / (h k * nomaInterferencePower p k + σSq) ≤ 1 + h k * Pmax / σSq := by
    linarith [hstep1, hstep2]
  exact Real.logb_le_logb_of_le one_lt_two harg1 harg2

/-- **Repaired SIC rate and AoI ordering (Section II.E, `2022-05-03.tex:224`)**: When users are
ordered with `i < j`, `0 < h_{ai} ≤ h_{aj}`, and non-decreasing allocated powers `0 < p_i ≤ p_j`
(with `p_l ≥ 0` for all `l` and `σ² > 0`), user `j` achieves a strictly higher PD-NOMA rate
`R_i < R_j` and a strictly smaller minimum required AoI `S / (B R_j) < S / (B R_i)`. -/
theorem sic_rate_and_aoi_ordering_of_power_le {K : ℕ} {h p : Fin K → ℝ} {σSq S B : ℝ}
    {i j : Fin K} (hij : i < j) (hhi : 0 < h i) (hh : h i ≤ h j) (hpi : 0 < p i)
    (hpij : p i ≤ p j) (hp : ∀ l, 0 ≤ p l) (hσ : 0 < σSq) (hS : 0 < S) (hB : 0 < B) :
    nomaAchievableRateBits h p σSq i < nomaAchievableRateBits h p σSq j ∧
    S / (B * nomaAchievableRateBits h p σSq j) <
      S / (B * nomaAchievableRateBits h p σSq i) := by
  have hIi : 0 ≤ nomaInterferencePower p i := nomaInterferencePower_nonneg hp i
  have hIj : 0 ≤ nomaInterferencePower p j := nomaInterferencePower_nonneg hp j
  have hI_gap : nomaInterferencePower p j + p j ≤ nomaInterferencePower p i :=
    nomaInterferencePower_add_le_of_lt hp hij
  have hpj : 0 < p j := lt_of_lt_of_le hpi hpij
  have hI_lt : nomaInterferencePower p j < nomaInterferencePower p i := by linarith
  have hhhj : 0 < h j := lt_of_lt_of_le hhi hh
  have hDi : 0 < h i * nomaInterferencePower p i + σSq :=
    add_pos_of_nonneg_of_pos (mul_nonneg hhi.le hIi) hσ
  have hDj : 0 < h j * nomaInterferencePower p j + σSq :=
    add_pos_of_nonneg_of_pos (mul_nonneg hhhj.le hIj) hσ
  have hcross1 :
      p i * nomaInterferencePower p j < p j * nomaInterferencePower p i :=
    lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right hpij hIj)
      (mul_lt_mul_of_pos_left hI_lt hpj)
  have hcross2 : h i * p i * σSq ≤ h j * p j * σSq :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul hh hpij hpi.le hhhj.le) hσ.le
  have hnum :
      h i * p i * (h j * nomaInterferencePower p j + σSq) <
        h j * p j * (h i * nomaInterferencePower p i + σSq) := by
    have h1 :
        h i * h j * (p i * nomaInterferencePower p j) <
          h i * h j * (p j * nomaInterferencePower p i) :=
      mul_lt_mul_of_pos_left hcross1 (mul_pos hhi hhhj)
    linarith [show h i * p i * (h j * nomaInterferencePower p j + σSq) =
        h i * h j * (p i * nomaInterferencePower p j) + h i * p i * σSq by ring,
      show h j * p j * (h i * nomaInterferencePower p i + σSq) =
        h i * h j * (p j * nomaInterferencePower p i) + h j * p j * σSq by ring]
  have hsinr_lt :
      h i * p i / (h i * nomaInterferencePower p i + σSq) <
        h j * p j / (h j * nomaInterferencePower p j + σSq) :=
    (div_lt_div_iff₀ hDi hDj).mpr hnum
  have hRi_pos : 0 < nomaAchievableRateBits h p σSq i :=
    nomaAchievableRateBits_pos i hhi hpi hp hσ
  have harg_pos : 0 < 1 + h i * p i / (h i * nomaInterferencePower p i + σSq) := by
    have : 0 < h i * p i / (h i * nomaInterferencePower p i + σSq) :=
      div_pos (mul_pos hhi hpi) hDi
    linarith
  have hrate_lt :
      nomaAchievableRateBits h p σSq i < nomaAchievableRateBits h p σSq j := by
    rw [nomaAchievableRateBits_def, nomaAchievableRateBits_def]
    exact Real.logb_lt_logb one_lt_two harg_pos (by linarith)
  refine ⟨hrate_lt, ?_⟩
  exact div_lt_div_of_pos_left hS (mul_pos hB hRi_pos)
    (mul_lt_mul_of_pos_left hrate_lt hB)

/-- **Strict rate degradation when adding an additional user (Section IV, `2022-05-03.tex:303`)**:
Appending a `(K + 1)`-st user with strictly positive power `p'_{K+1} > 0` while keeping existing
users' powers `p'_j = p_j` and channel gains `h'_j = h_j` (`j < K`) strictly decreases the
achievable rate of every existing user `k`. -/
theorem nomaAchievableRateBits_addUser_strictAnti {K : ℕ} {h p : Fin K → ℝ}
    {h' p' : Fin (K + 1) → ℝ} {σSq : ℝ} (k : Fin K)
    (hh' : ∀ j : Fin K, h' (Fin.castSucc j) = h j)
    (hp' : ∀ j : Fin K, p' (Fin.castSucc j) = p j)
    (hp_last : 0 < p' (Fin.last K)) (hhk : 0 < h k) (hpk : 0 < p k)
    (hp : ∀ j, 0 ≤ p j) (hσ : 0 < σSq) :
    nomaAchievableRateBits h' p' σSq (Fin.castSucc k) <
      nomaAchievableRateBits h p σSq k := by
  rw [nomaAchievableRateBits_def, nomaAchievableRateBits_def,
    nomaInterferencePower_castSucc p p' hp' k, hh' k, hp' k]
  have hI : 0 ≤ nomaInterferencePower p k := nomaInterferencePower_nonneg hp k
  have hD : 0 < h k * nomaInterferencePower p k + σSq :=
    add_pos_of_nonneg_of_pos (mul_nonneg hhk.le hI) hσ
  have hD' : 0 < h k * (nomaInterferencePower p k + p' (Fin.last K)) + σSq := by
    nlinarith
  have hsinr_lt :
      h k * p k / (h k * (nomaInterferencePower p k + p' (Fin.last K)) + σSq) <
        h k * p k / (h k * nomaInterferencePower p k + σSq) :=
    div_lt_div_of_pos_left (mul_pos hhk hpk) hD (by nlinarith)
  have harg_pos :
      0 < 1 + h k * p k / (h k * (nomaInterferencePower p k + p' (Fin.last K)) + σSq) := by
    have : 0 < h k * p k / (h k * (nomaInterferencePower p k + p' (Fin.last K)) + σSq) :=
      div_pos (mul_pos hhk hpk) hD'
    linarith
  exact Real.logb_lt_logb one_lt_two harg_pos (by linarith)

/-! ### 2. Subproblem 1: Exact Closed-Form Solution of the AoI LP -/

/-- Closed-form optimal AoI vector `d_k^* = S / (B R_k)` solving the linear programming AoI
subproblem `\label{subobj1}` for a fixed power allocation `p`. -/
@[expose] noncomputable def optimalAoIDelay {K : ℕ} (h p : Fin K → ℝ) (σSq S B : ℝ) (k : Fin K) :
    ℝ :=
  S / (B * nomaAchievableRateBits h p σSq k)

/-- Unfolding lemma for `optimalAoIDelay`. -/
theorem optimalAoIDelay_def {K : ℕ} (h p : Fin K → ℝ) (σSq S B : ℝ) (k : Fin K) :
    optimalAoIDelay h p σSq S B k = S / (B * nomaAchievableRateBits h p σSq k) :=
  rfl

private theorem optimalAoIDelay_pos {K : ℕ} {h p : Fin K → ℝ} {σSq S B : ℝ} (k : Fin K)
    (hS : 0 < S) (hB : 0 < B) (hσ : 0 < σSq) (hh : 0 < h k) (hp : ∀ j, 0 < p j) :
    0 < optimalAoIDelay h p σSq S B k := by
  rw [optimalAoIDelay_def]
  have hR : 0 < nomaAchievableRateBits h p σSq k :=
    nomaAchievableRateBits_pos k hh (hp k) (fun j ↦ (hp j).le) hσ
  exact div_pos hS (mul_pos hB hR)

private theorem optimalAoIDelay_le_iff_rate_ge {K : ℕ} {h p : Fin K → ℝ} {σSq S B : ℝ}
    (k : Fin K) (hB : 0 < B) (hσ : 0 < σSq) (hh : 0 < h k) (hp : ∀ j, 0 < p j) (dk : ℝ) :
    optimalAoIDelay h p σSq S B k ≤ dk ↔ S / B ≤ dk * nomaAchievableRateBits h p σSq k := by
  rw [optimalAoIDelay_def]
  have hR : 0 < nomaAchievableRateBits h p σSq k :=
    nomaAchievableRateBits_pos k hh (hp k) (fun j ↦ (hp j).le) hσ
  rw [div_le_iff₀ (mul_pos hB hR), div_le_iff₀ hB]
  constructor <;> intro hle <;> linarith [show dk * (B * nomaAchievableRateBits h p σSq k) =
    dk * nomaAchievableRateBits h p σSq k * B by ring]

/-- **Feasibility characterization of AoI LP subproblem `\label{subobj1}`**: For fixed strictly
positive power allocation `p`, positive channel gains `h`, noise variance `σ² > 0`, packet size
`S > 0`, and bandwidth `B > 0`, there exists a feasible AoI vector `d` satisfying `(12b)–(12c)`
if and only if `S / (B R_k) ≤ τ - δ` for every user `k`. -/
theorem aoiSubproblem_feasible_iff {K : ℕ} {h p : Fin K → ℝ} {σSq τ δ S B : ℝ}
    (hS : 0 < S) (hB : 0 < B) (hσ : 0 < σSq) (hh : ∀ k, 0 < h k) (hp : ∀ k, 0 < p k) :
    (∃ d : Fin K → ℝ, IsAoISubproblemFeasible h σSq τ δ S B p d) ↔
      ∀ k : Fin K, optimalAoIDelay h p σSq S B k ≤ τ - δ := by
  constructor
  · rintro ⟨d, hd⟩ k
    rw [isAoISubproblemFeasible_iff] at hd
    have hlow : optimalAoIDelay h p σSq S B k ≤ d k :=
      (optimalAoIDelay_le_iff_rate_ge k hB hσ (hh k) hp (d k)).mpr (hd.2.2 k)
    exact le_trans hlow (hd.2.1 k)
  · intro hbound
    refine ⟨optimalAoIDelay h p σSq S B, ?_⟩
    rw [isAoISubproblemFeasible_iff]
    refine ⟨fun k ↦ optimalAoIDelay_pos k hS hB hσ (hh k) hp, hbound, fun k ↦ ?_⟩
    exact (optimalAoIDelay_le_iff_rate_ge k hB hσ (hh k) hp _).mp le_rfl

/-- **Exact global optimality of `optimalAoIDelay` for AoI LP subproblem `\label{subobj1}`**:
Whenever `S / (B R_k) ≤ τ - δ` for all `k`, `d^* = optimalAoIDelay h p σSq S B` is feasible for
subproblem `(12)`, componentwise minimal (`d^*_k ≤ d_k`) among all feasible `d`, and achieves
the minimum average AoI `Ā_a(d^*) ≤ Ā_a(d)`. -/
theorem aoiSubproblem_optimal_delay {K : ℕ} {h p : Fin K → ℝ} {σSq τ δ S B : ℝ}
    (hS : 0 < S) (hB : 0 < B) (hσ : 0 < σSq) (hh : ∀ k, 0 < h k) (hp : ∀ k, 0 < p k)
    (hbound : ∀ k : Fin K, optimalAoIDelay h p σSq S B k ≤ τ - δ) :
    IsAoISubproblemFeasible h σSq τ δ S B p (optimalAoIDelay h p σSq S B) ∧
      ∀ d : Fin K → ℝ, IsAoISubproblemFeasible h σSq τ δ S B p d →
        (∀ k : Fin K, optimalAoIDelay h p σSq S B k ≤ d k) ∧
        averageAoI (optimalAoIDelay h p σSq S B) ≤ averageAoI d := by
  refine ⟨?_, ?_⟩
  · rw [isAoISubproblemFeasible_iff]
    refine ⟨fun k ↦ optimalAoIDelay_pos k hS hB hσ (hh k) hp, hbound, fun k ↦ ?_⟩
    exact (optimalAoIDelay_le_iff_rate_ge k hB hσ (hh k) hp _).mp le_rfl
  · intro d hd
    rw [isAoISubproblemFeasible_iff] at hd
    have hcomp : ∀ k : Fin K, optimalAoIDelay h p σSq S B k ≤ d k := fun k ↦
      (optimalAoIDelay_le_iff_rate_ge k hB hσ (hh k) hp (d k)).mpr (hd.2.2 k)
    refine ⟨hcomp, ?_⟩
    rw [averageAoI_def, averageAoI_def]
    exact div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun k _ ↦ hcomp k) (Nat.cast_nonneg K)

/-! ### 3. Subproblem 2: SCA Concave Lower Bound and Inner Approximation -/

/-- Difference-of-concave decomposition of the PD-NOMA achievable rate `\label{SCAaproximation}`:
`R_k = log₂(h_{ak} ∑_{j ≥ k} p_j + σ²) - log₂(h_{ak} ∑_{j > k} p_j + σ²)`. -/
theorem nomaAchievableRateBits_eq_sub_logb {K : ℕ} {h p : Fin K → ℝ} {σSq : ℝ} (k : Fin K)
    (hh : 0 ≤ h k) (hp : ∀ j, 0 ≤ p j) (hσ : 0 < σSq) :
    nomaAchievableRateBits h p σSq k =
      Real.logb 2 (h k * (p k + nomaInterferencePower p k) + σSq) -
        Real.logb 2 (h k * nomaInterferencePower p k + σSq) := by
  rw [nomaAchievableRateBits_def]
  have hI : 0 ≤ nomaInterferencePower p k := nomaInterferencePower_nonneg hp k
  have hD : 0 < h k * nomaInterferencePower p k + σSq :=
    add_pos_of_nonneg_of_pos (mul_nonneg hh hI) hσ
  have hN : 0 < h k * (p k + nomaInterferencePower p k) + σSq := by
    nlinarith [hp k]
  have hfrac :
      1 + h k * p k / (h k * nomaInterferencePower p k + σSq) =
        (h k * (p k + nomaInterferencePower p k) + σSq) /
          (h k * nomaInterferencePower p k + σSq) := by
    field_simp [hD.ne']
    ring
  rw [hfrac, Real.logb_div hN.ne' hD.ne']

/-- Exactness of the first-order Taylor SCA surrogate `scaRateLowerBound` at the expansion
point `p = p₀`. -/
theorem scaRateLowerBound_self {K : ℕ} {h p₀ : Fin K → ℝ} {σSq : ℝ} (k : Fin K)
    (hh : 0 ≤ h k) (hp₀ : ∀ j, 0 ≤ p₀ j) (hσ : 0 < σSq) :
    scaRateLowerBound h p₀ p₀ σSq k = nomaAchievableRateBits h p₀ σSq k := by
  rw [scaRateLowerBound_def, nomaAchievableRateBits_eq_sub_logb k hh hp₀ hσ]
  simp

/-- **Global concave lower-bound property of SCA approximation `\label{SCAaproximation}`**:
Linearizing the concave subtrahend `log₂(h_{ak} ∑_{j > k} p_j + σ²)` around `p₀` yields a
global lower bound `scaRateLowerBound h p₀ p σSq k ≤ nomaAchievableRateBits h p σSq k` for all
nonnegative power vectors `p₀, p`. -/
theorem scaRateLowerBound_le_nomaAchievableRateBits {K : ℕ} {h p₀ p : Fin K → ℝ} {σSq : ℝ}
    (k : Fin K) (hh : 0 ≤ h k) (hp₀ : ∀ j, 0 ≤ p₀ j) (hp : ∀ j, 0 ≤ p j) (hσ : 0 < σSq) :
    scaRateLowerBound h p₀ p σSq k ≤ nomaAchievableRateBits h p σSq k := by
  rw [scaRateLowerBound_def, nomaAchievableRateBits_eq_sub_logb k hh hp hσ]
  set D₀ : ℝ := h k * nomaInterferencePower p₀ k + σSq
  set D : ℝ := h k * nomaInterferencePower p k + σSq
  have hD₀ : 0 < D₀ :=
    add_pos_of_nonneg_of_pos (mul_nonneg hh (nomaInterferencePower_nonneg hp₀ k)) hσ
  have hD : 0 < D :=
    add_pos_of_nonneg_of_pos (mul_nonneg hh (nomaInterferencePower_nonneg hp k)) hσ
  have hlog_ratio : Real.log D - Real.log D₀ ≤ (D - D₀) / D₀ := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hD hD₀)
    rw [Real.log_div hD.ne' hD₀.ne'] at h1
    have hdiv : D / D₀ - 1 = (D - D₀) / D₀ := by
      field_simp [hD₀.ne']
    linarith [h1, hdiv]
  have hsum_eq :
      (∑ j : Fin K with k < j,
          (h k * Real.logb 2 (Real.exp 1) / D₀) * (p j - p₀ j)) =
        ((D - D₀) / D₀) / Real.log 2 := by
    have hlog2e : Real.logb 2 (Real.exp 1) = 1 / Real.log 2 := by
      rw [Real.logb, Real.log_exp]
    simp_rw [hlog2e, ← Finset.mul_sum]
    have hdiff :
        (∑ j : Fin K with k < j, (p j - p₀ j)) =
          nomaInterferencePower p k - nomaInterferencePower p₀ k := by
      rw [nomaInterferencePower_def, nomaInterferencePower_def, Finset.sum_sub_distrib]
    rw [hdiff]
    have hDD :
        h k * (nomaInterferencePower p k - nomaInterferencePower p₀ k) = D - D₀ := by
      dsimp [D, D₀]
      ring
    calc
      h k * (1 / Real.log 2) / D₀ *
          (nomaInterferencePower p k - nomaInterferencePower p₀ k)
        = (h k * (nomaInterferencePower p k - nomaInterferencePower p₀ k) / D₀) /
            Real.log 2 := by ring
      _ = ((D - D₀) / D₀) / Real.log 2 := by rw [hDD]
  have hlogb_bound :
      Real.logb 2 D - Real.logb 2 D₀ ≤
        ∑ j : Fin K with k < j,
          (h k * Real.logb 2 (Real.exp 1) / D₀) * (p j - p₀ j) := by
    rw [hsum_eq, Real.logb, Real.logb, ← sub_div]
    exact div_le_div_of_nonneg_right hlog_ratio log_two_pos.le
  linarith

/-- **Inner-approximation soundness for SCA subproblem `\label{subobj21}`**: Any power
allocation `p` feasible for the convexified SCA subproblem `(16)` around `p₀` is automatically
feasible for the exact non-convex power allocation subproblem `(13)`. -/
theorem isPowerSubproblemFeasible_of_isScaSubproblemFeasible {K : ℕ} {h : Fin K → ℝ}
    {hₐw σSq σSq₀ μ Pmax εw S B : ℝ} {p₀ p d : Fin K → ℝ}
    (hd : ∀ k, 0 ≤ d k) (hh : ∀ k, 0 ≤ h k) (hp₀ : ∀ j, 0 ≤ p₀ j) (hσ : 0 < σSq)
    (hSca : IsScaSubproblemFeasible h hₐw σSq σSq₀ μ Pmax εw S B p₀ p d) :
    IsPowerSubproblemFeasible h hₐw σSq σSq₀ μ Pmax εw S B p d := by
  rw [isScaSubproblemFeasible_iff] at hSca
  rw [isPowerSubproblemFeasible_iff]
  refine ⟨hSca.1, hSca.2.1, hSca.2.2.1, fun k ↦ ?_⟩
  exact le_trans (hSca.2.2.2 k)
    (mul_le_mul_of_nonneg_left
      (scaRateLowerBound_le_nomaAchievableRateBits k (hh k) hp₀ hSca.1 hσ) (hd k))

/-- **Self-feasibility of the SCA expansion point**: If `p₀` is feasible for the exact power
allocation subproblem `(13)` at AoI vector `d`, then `p₀` is also feasible for the SCA
surrogate subproblem `(16)` linearized around `p₀`. -/
theorem isScaSubproblemFeasible_self {K : ℕ} {h : Fin K → ℝ}
    {hₐw σSq σSq₀ μ Pmax εw S B : ℝ} {p₀ d : Fin K → ℝ}
    (hh : ∀ k, 0 ≤ h k) (hσ : 0 < σSq)
    (hPow : IsPowerSubproblemFeasible h hₐw σSq σSq₀ μ Pmax εw S B p₀ d) :
    IsScaSubproblemFeasible h hₐw σSq σSq₀ μ Pmax εw S B p₀ p₀ d := by
  rw [isPowerSubproblemFeasible_iff] at hPow
  rw [isScaSubproblemFeasible_iff]
  refine ⟨hPow.1, hPow.2.1, hPow.2.2.1, fun k ↦ ?_⟩
  rw [scaRateLowerBound_self k (hh k) hPow.1 hσ]
  exact hPow.2.2.2 k

/-! ### 4. Alternating Optimization Trajectory and Intended-Domain Non-Vacuity -/

/-- **Feasibility preservation and monotone objective descent of one alternating SCA + LP step
(Section III.B)**: Starting from a jointly feasible iterate `(p₀, d₀)` for problem `\label{obj}`,
if `p₁` (`p₁ > 0`) solves the SCA power subproblem `\label{subobj21}` around `p₀` for fixed `d₀`,
and `d₁ := optimalAoIDelay h p₁ σSq S B` solves the AoI LP subproblem `\label{subobj1}` for
fixed `p₁`, then `(p₁, d₁)` remains jointly feasible for `\label{obj}` and the average AoI is
monotonically non-increasing (`Ā_a(d₁) ≤ Ā_a(d₀)`). -/
theorem alternating_step_feasible_and_monotone {K : ℕ} {h : Fin K → ℝ}
    {hₐw σSq σSq₀ μ τ δ Pmax εw S B : ℝ} {p₀ d₀ p₁ : Fin K → ℝ}
    (hh : ∀ k, 0 < h k) (hσ : 0 < σSq) (hS : 0 < S) (hB : 0 < B)
    (hp₁_pos : ∀ k, 0 < p₁ k)
    (hJoint₀ : IsJointFeasible h hₐw σSq σSq₀ μ τ δ Pmax εw S B p₀ d₀)
    (hSca₁ : IsScaSubproblemFeasible h hₐw σSq σSq₀ μ Pmax εw S B p₀ p₁ d₀) :
    let d₁ := optimalAoIDelay h p₁ σSq S B
    IsJointFeasible h hₐw σSq σSq₀ μ τ δ Pmax εw S B p₁ d₁ ∧
      averageAoI d₁ ≤ averageAoI d₀ := by
  rw [isJointFeasible_iff] at hJoint₀
  have hPow₁ : IsPowerSubproblemFeasible h hₐw σSq σSq₀ μ Pmax εw S B p₁ d₀ :=
    isPowerSubproblemFeasible_of_isScaSubproblemFeasible
      (fun k ↦ (hJoint₀.2.1 k).le) (fun k ↦ (hh k).le) hJoint₀.1 hσ hSca₁
  rw [isPowerSubproblemFeasible_iff] at hPow₁
  have hAoI₀ : IsAoISubproblemFeasible h σSq τ δ S B p₁ d₀ := by
    rw [isAoISubproblemFeasible_iff]
    exact ⟨hJoint₀.2.1, hJoint₀.2.2.1, hPow₁.2.2.2⟩
  have hbound : ∀ k : Fin K, optimalAoIDelay h p₁ σSq S B k ≤ τ - δ :=
    (aoiSubproblem_feasible_iff hS hB hσ hh hp₁_pos).mp ⟨d₀, hAoI₀⟩
  obtain ⟨hAoI₁, hopt⟩ :=
    aoiSubproblem_optimal_delay hS hB hσ hh hp₁_pos hbound
  rw [isAoISubproblemFeasible_iff] at hAoI₁
  refine ⟨?_, (hopt d₀ hAoI₀).2⟩
  rw [isJointFeasible_iff]
  exact ⟨hPow₁.1, hAoI₁.1, hAoI₁.2.1, hPow₁.2.1, hPow₁.2.2.1, hAoI₁.2.2⟩

/-- **Information-theoretic lower bound on feasible AoI for problem `\label{obj}`**: For any
nonempty network (`K > 0`) and any jointly feasible pair `(p, d)` under positive channel gains,
positive noise variance, and positive packet size and bandwidth, the average AoI is strictly
positive and every user's AoI satisfies the single-user Shannon delay lower bound
`S / (B log₂(1 + h_{ak} P_{max} / σ²)) ≤ d_k`. -/
theorem jointProblem_averageAoI_lowerBound {K : ℕ} {h : Fin K → ℝ}
    {hₐw σSq σSq₀ μ τ δ Pmax εw S B : ℝ} {p d : Fin K → ℝ}
    (hK : 0 < K) (hh : ∀ k, 0 < h k) (hσ : 0 < σSq) (hS : 0 < S) (hB : 0 < B)
    (hJoint : IsJointFeasible h hₐw σSq σSq₀ μ τ δ Pmax εw S B p d) :
    0 < averageAoI d ∧
      ∀ k : Fin K, S / (B * Real.logb 2 (1 + h k * Pmax / σSq)) ≤ d k := by
  rw [isJointFeasible_iff] at hJoint
  have : Nonempty (Fin K) := Fin.pos_iff_nonempty.mp hK
  have hAvg_pos : 0 < averageAoI d := by
    rw [averageAoI_def]
    exact div_pos
      (Finset.sum_pos (fun k _ ↦ hJoint.2.1 k) Finset.univ_nonempty)
      (Nat.cast_pos.mpr hK)
  refine ⟨hAvg_pos, fun k ↦ ?_⟩
  have hR_le :
      nomaAchievableRateBits h p σSq k ≤ Real.logb 2 (1 + h k * Pmax / σSq) :=
    nomaAchievableRateBits_le_singleUserBound k (hh k).le hJoint.1 hJoint.2.2.2.1 hσ
  have hR_pos : 0 < nomaAchievableRateBits h p σSq k := by
    by_contra hR_nonpos
    push Not at hR_nonpos
    have hprod_nonpos : d k * nomaAchievableRateBits h p σSq k ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (hJoint.2.1 k).le hR_nonpos
    have hSB_pos : 0 < S / B := div_pos hS hB
    linarith [hJoint.2.2.2.2.2 k]
  have hopt_le : S / (B * nomaAchievableRateBits h p σSq k) ≤ d k := by
    rw [div_le_iff₀ (mul_pos hB hR_pos)]
    have h1 := (div_le_iff₀ hB).mp (hJoint.2.2.2.2.2 k)
    linarith [show d k * (B * nomaAchievableRateBits h p σSq k) =
      d k * nomaAchievableRateBits h p σSq k * B by ring]
  exact le_trans
    (div_le_div_of_nonneg_left hS.le (mul_pos hB hR_pos)
      (mul_le_mul_of_nonneg_left hR_le hB.le))
    hopt_le

/-- **Intended-domain non-vacuity witness for joint problem `\label{obj}`**: For `K = 2` users
with strictly ordered positive channel gains `h = ![6, 12]`, warden gain `h_{aw} = 1`, receiver
noise `σ² = 1`, nominal warden noise `σ̌² = 1`, noise uncertainty `μ = 2 > 1`, coherence interval
`τ = 2` with sensing overhead `δ = 1/2 ∈ (0, τ)`, power budget `P_{max} = 1`, covertness
tolerance `ε_w = 1/2 ∈ (0, 1)`, packet size `S = 1`, and bandwidth `B = 1`, the power vector
`p = ![1/3, 1/6]` and AoI vector `d = ![1, 1]` jointly satisfy all constraints of
`IsJointFeasible`. -/
theorem jointProblem_nonempty_intended_domain :
    let h : Fin 2 → ℝ := ![6, 12]
    let hₐw : ℝ := 1
    let σSq : ℝ := 1
    let σSq₀ : ℝ := 1
    let μ : ℝ := 2
    let τ : ℝ := 2
    let δ : ℝ := 1 / 2
    let Pmax : ℝ := 1
    let εw : ℝ := 1 / 2
    let S : ℝ := 1
    let B : ℝ := 1
    (∀ k : Fin 2, 0 < h k) ∧ h 0 < h 1 ∧ 0 < hₐw ∧ 0 < σSq ∧ 0 < σSq₀ ∧
    1 < μ ∧ 0 < δ ∧ δ < τ ∧ 0 < Pmax ∧ 0 < εw ∧ εw < 1 ∧ 0 < S ∧ 0 < B ∧
    ∃ p d : Fin 2 → ℝ, IsJointFeasible h hₐw σSq σSq₀ μ τ δ Pmax εw S B p d := by
  dsimp only
  refine ⟨?_, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, ?_⟩
  · intro k
    fin_cases k <;> norm_num
  · refine ⟨![1 / 3, 1 / 6], ![1, 1], ?_⟩
    rw [isJointFeasible_iff]
    have hPtot : totalTransmitPower (![1 / 3, 1 / 6] : Fin 2 → ℝ) = 1 / 2 := by
      rw [totalTransmitPower_def, Fin.sum_univ_two]
      norm_num
    have hI0 : nomaInterferencePower (![1 / 3, 1 / 6] : Fin 2 → ℝ) 0 = 1 / 6 := by
      rw [nomaInterferencePower_def, Finset.sum_filter, Fin.sum_univ_two]
      simp
    have hI1 : nomaInterferencePower (![1 / 3, 1 / 6] : Fin 2 → ℝ) 1 = 0 := by
      rw [nomaInterferencePower_def, Finset.sum_filter, Fin.sum_univ_two]
      simp
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k
      fin_cases k <;> norm_num
    · intro k
      fin_cases k <;> norm_num
    · intro k
      fin_cases k <;> norm_num
    · rw [hPtot]
      norm_num
    · rw [hPtot, minTotalErrorRatePaperFormula_def]
      have harg : (2 * 1 : ℝ) / (1 / 2 * 1 + 1 / 2) = 2 := by norm_num
      rw [harg]
      have hval : 1 / (2 * Real.log 2) * Real.log 2 = 1 / 2 := by
        field_simp [log_two_pos.ne']
      linarith [hval]
    · intro k
      fin_cases k
      · dsimp
        rw [nomaAchievableRateBits_def, hI0]
        have harg0 :
            (1 : ℝ) + (![6, 12] : Fin 2 → ℝ) 0 * (![1 / 3, 1 / 6] : Fin 2 → ℝ) 0 /
              ((![6, 12] : Fin 2 → ℝ) 0 * (1 / 6) + 1) = 2 := by
          norm_num
        rw [harg0, Real.logb_self_eq_one one_lt_two]
        norm_num
      · dsimp
        rw [nomaAchievableRateBits_def, hI1]
        have harg1 :
            (1 : ℝ) + (![6, 12] : Fin 2 → ℝ) 1 * (![1 / 3, 1 / 6] : Fin 2 → ℝ) 1 /
              ((![6, 12] : Fin 2 → ℝ) 1 * 0 + 1) = 3 := by
          norm_num
        have hrate1_ge : (1 : ℝ) ≤ Real.logb 2 3 := by
          rw [← Real.logb_self_eq_one one_lt_two]
          exact Real.logb_le_logb_of_le one_lt_two (by norm_num) (by norm_num)
        rw [harg1]
        simp only [div_one, one_mul]
        exact hrate1_ge

end Papers.arxiv_2205_01533

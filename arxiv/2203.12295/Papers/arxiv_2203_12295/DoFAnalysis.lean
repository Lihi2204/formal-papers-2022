module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Milad Abolpour, MohammadJavad Salehi, and Antti Tölli, "Coded Caching and Spatial Multiplexing
Gain Trade-off in Dynamic MISO Networks", arXiv:2203.12295 (v1),
https://arxiv.org/abs/2203.12295. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2203_12295.SystemModel
public import Papers.arxiv_2203_12295.VirtualSchedule
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Degrees-of-Freedom Analysis and coded-caching/multiplexing Trade-off

This module formalizes Section III (`DoFAnalysis.tex`) and Section IV (`SimResults.tex`) of
Milad Abolpour, MohammadJavad Salehi, and Antti Tölli, *"Coded Caching and Spatial Multiplexing
Gain Trade-off in Dynamic MISO Networks"* (`arXiv:2203.12295v1`):

1. **Subpacket & Transmission Counts and Achievable DoF (`DoFAnalysis.tex` Eqs. (5), (7)–(11))**:
   the coded caching (CC) subpacket count $J_M$ (`ccSubpackets`, Eq. (8)), its derivation from
   the elevation formula Eq. (7) and Lemma 1 (`ccSubpackets_eq_elevation_form`,
   `ccSubpackets_eq_sum_virtualUserFin`), the CC transmission count $T_M$ (`ccTransmissions`,
   Eq. (9)), the unicast (UC) subpacket count $J_U$ (`ucSubpackets`, Eq. (10)), the UC
   transmission count $T_U$ (`ucTransmissions`, Eq. (11)), and the combined achievable DoF
   $\mathrm{DoF} = (J_M + J_U) / (T_M + T_U)$ (`achievableDoF`, Eq. (5)).
2. **Theorem 1 (Equation (6))**:
   closed-form expressions for the achievable DoF in the three regimes $K_U = 0$
   (`achievableDoF_of_ucUsers_eq_zero`), $0 < K_U < \alpha$ (`achievableDoF_of_ucUsers_lt_alpha`),
   and $K_U \ge \alpha$ (`achievableDoF_of_alpha_le_ucUsers`), unified in
   `achievableDoF_eq_piecewise`.
3. **Full-Multicast Regime and Phantom-User Multiplexing Loss (Remark 1, Equation (12))**:
   average profile length $\eta_{\mathrm{avg}} = K / P$ (`avgProfileLength`), optimal
   uniform-profile MAN DoF $K \gamma + \alpha$ (`optimalUniformDoF`), full-multicast spatial
   multiplexing DoF loss $\alpha (1 - \eta_{\mathrm{avg}} / \hat{\eta})$ (`fullMulticastDoFLoss`),
   Equation (12) (`achievableDoF_fullMulticast`), and exact comparison inequalities with the two
   benchmark extremes (`optimalUniformDoF_sub_achievableDoF_fullMulticast`,
   `achievableDoF_fullMulticast_le_optimalUniformDoF`,
   `achievableDoF_fullMulticast_eq_optimalUniformDoF_iff`,
   `muxGain_le_achievableDoF_fullMulticast_iff`).
4. **Master Example 1 & Section IV Numerical Trade-off Analysis (`SimResults.tex`)**:
   verification of the DoF of Example 1 for $\hat{\eta} = 2$
   ($\mathrm{DoF} = 4$) and $\hat{\eta} = 3$ ($\mathrm{DoF} = 56/9 > 4$), profile variance and
   standard deviation $\sigma$ (`profileVariance`, `profileStdDev`), and the four
   $P = 4, \bar{t} = 1, \alpha = 50, K = 100$ benchmark regimes from Section IV (`simUniformEta`,
   `simModerateEta`, `simInteriorTradeoffEta`, `simExtremeSkewEta`) demonstrating uniform
   optimality, extreme-skew UC dominance, non-monotonicity in $\hat{\eta}$, and interior optimal
   trade-off.

## Main declarations

* `Papers.arxiv_2203_12295.ccSubpackets`, `Papers.arxiv_2203_12295.ccTransmissions`,
  `Papers.arxiv_2203_12295.ucSubpackets`, `Papers.arxiv_2203_12295.ucTransmissions`,
  `Papers.arxiv_2203_12295.achievableDoF`: subpacket counts $J_M, J_U$, transmission counts
  $T_M, T_U$, and achievable DoF $(J_M + J_U) / (T_M + T_U)$.
* `Papers.arxiv_2203_12295.ccSubpackets_eq_elevation_form`,
  `Papers.arxiv_2203_12295.ccSubpackets_eq_sum_virtualUserFin`: derivation of $J_M$ from
  Lemma 1 and the virtual-to-real elevation schedule.
* `Papers.arxiv_2203_12295.achievableDoF_of_ucUsers_eq_zero`,
  `Papers.arxiv_2203_12295.achievableDoF_of_ucUsers_lt_alpha`,
  `Papers.arxiv_2203_12295.achievableDoF_of_alpha_le_ucUsers`,
  `Papers.arxiv_2203_12295.achievableDoF_eq_piecewise`: Theorem 1 (Eq. (6)).
* `Papers.arxiv_2203_12295.avgProfileLength`,
  `Papers.arxiv_2203_12295.optimalUniformDoF`,
  `Papers.arxiv_2203_12295.fullMulticastDoFLoss`,
  `Papers.arxiv_2203_12295.achievableDoF_fullMulticast`: Remark 1 and Equation (12).
* `Papers.arxiv_2203_12295.profileVariance`, `Papers.arxiv_2203_12295.profileStdDev`,
  `Papers.arxiv_2203_12295.simUniformEta`, `Papers.arxiv_2203_12295.simModerateEta`,
  `Papers.arxiv_2203_12295.simInteriorTradeoffEta`,
  `Papers.arxiv_2203_12295.simExtremeSkewEta`: Section IV profile standard deviation $\sigma$
  and benchmark distributions.

## Source correspondence

* Section III preamble & Eq. (5) (`DoFAnalysis.tex` lines 1–6):
  `achievableDoF`, `achievableDoF_def`.
* Theorem 1 & Eqs. (6)–(11) (`DoFAnalysis.tex` lines 30–162): `ccSubpackets`, `ccTransmissions`,
  `ucSubpackets`, `ucTransmissions`, `ccSubpackets_eq_elevation_form`,
  `ccSubpackets_eq_sum_virtualUserFin`, `ucSubpackets_eq_mul_missing`, `ucSubpackets_cast_eq`,
  `ucTransmissions_eq_zero_of_ucUsers_eq_zero`, `ucTransmissions_eq_natCeil`,
  `ucTransmissions_of_ucUsers_lt_alpha`, `ucTransmissions_of_alpha_le_ucUsers`,
  `achievableDoF_of_ucUsers_eq_zero`, `achievableDoF_of_ucUsers_lt_alpha`,
  `achievableDoF_of_alpha_le_ucUsers`, `achievableDoF_eq_piecewise`.
* Remark 1 & Eq. (12) (`DoFAnalysis.tex` lines 196–202): `avgProfileLength`,
  `mul_avgProfileLength`, `optimalUniformDoF`, `fullMulticastDoFLoss`,
  `achievableDoF_fullMulticast`, `optimalUniformDoF_sub_achievableDoF_fullMulticast`,
  `avgProfileLength_le_of_forall_le`, `achievableDoF_fullMulticast_le_optimalUniformDoF`,
  `achievableDoF_fullMulticast_eq_optimalUniformDoF_iff`,
  `muxGain_le_achievableDoF_fullMulticast_iff`.
* Example 1 DoF (`SysModel.tex` lines 241–266):
  `ucTransmissions_example1_two`, `achievableDoF_example1_two`, `achievableDoF_example1_three`,
  `achievableDoF_example1_two_lt_three`.
* Section IV (`SimResults.tex` lines 1–49): `profileVariance`,
  `profileStdDev`, `profileVariance_nonneg`, `profileStdDev_nonneg`, `profileStdDev_eq_zero_iff`,
  `simUniformEta`, `simModerateEta`, `simInteriorTradeoffEta`, `simExtremeSkewEta`,
  `simUniformEta_properties`, `simExtremeSkewEta_uc_beats_fullMulticast`,
  `simModerateEta_nonmonotonic`, `simInteriorTradeoffEta_interior_max`.
-/

@[expose] public section

namespace Papers.arxiv_2203_12295

/-! ### Subpacket and Transmission Counts $J_M, T_M, J_U, T_U$ and Achievable DoF -/

/-- Total number of subpackets $J_M = K_M (P - \bar{t}) (\hat{\eta} \bar{t} + \alpha)$ transmitted
during the coded caching (CC) multicast delivery step (`DoFAnalysis.tex` eq. (8)). -/
def ccSubpackets {P : ℕ} (tBar α : ℕ) (η : Fin P → ℕ) (ηHat : ℕ) : ℕ :=
  ccUsers η ηHat * (P - tBar) * (ηHat * tBar + α)

theorem ccSubpackets_def {P : ℕ} (tBar α : ℕ) (η : Fin P → ℕ) (ηHat : ℕ) :
    ccSubpackets tBar α η ηHat = ccUsers η ηHat * (P - tBar) * (ηHat * tBar + α) := rfl

/-- Total number of transmission vectors $T_M = P (P - \bar{t}) \hat{\eta}$ sent during the coded
caching (CC) multicast delivery step (`DoFAnalysis.tex` eq. (9)). -/
def ccTransmissions (P tBar ηHat : ℕ) : ℕ :=
  P * (P - tBar) * ηHat

theorem ccTransmissions_def (P tBar ηHat : ℕ) :
    ccTransmissions P tBar ηHat = P * (P - tBar) * ηHat := rfl

/-- Total number of subpackets $J_U = K_U (P - P \gamma) \rho =
K_U (P - \bar{t}) (\hat{\eta} \bar{t} + \alpha)$ transmitted during the unicast (UC) delivery step
(`DoFAnalysis.tex` eq. (10)). -/
def ucSubpackets {P : ℕ} (tBar α : ℕ) (η : Fin P → ℕ) (ηHat : ℕ) : ℕ :=
  ucUsers η ηHat * (P - tBar) * (ηHat * tBar + α)

theorem ucSubpackets_def {P : ℕ} (tBar α : ℕ) (η : Fin P → ℕ) (ηHat : ℕ) :
    ucSubpackets tBar α η ηHat = ucUsers η ηHat * (P - tBar) * (ηHat * tBar + α) := rfl

/-- Total number of transmissions $T_U = \lceil J_U / \min(K_U, \alpha) \rceil$ required during the
unicast (UC) delivery step (`DoFAnalysis.tex` eq. (11)), evaluating to `0` when
$K_U = 0$ or $\alpha = 0$. -/
def ucTransmissions {P : ℕ} (tBar α : ℕ) (η : Fin P → ℕ) (ηHat : ℕ) : ℕ :=
  (ucSubpackets tBar α η ηHat + min (ucUsers η ηHat) α - 1) / min (ucUsers η ηHat) α

theorem ucTransmissions_def {P : ℕ} (tBar α : ℕ) (η : Fin P → ℕ) (ηHat : ℕ) :
    ucTransmissions tBar α η ηHat =
      (ucSubpackets tBar α η ηHat + min (ucUsers η ηHat) α - 1) / min (ucUsers η ηHat) α := rfl

/-- Achievable degrees of freedom $\mathrm{DoF} = (J_M + J_U) / (T_M + T_U)$, defined as the
average number of subpackets delivered per transmission over the combined CC and UC delivery phase
(`DoFAnalysis.tex` eq. (5)). -/
noncomputable def achievableDoF {P : ℕ} (tBar α : ℕ) (η : Fin P → ℕ) (ηHat : ℕ) : ℝ :=
  ((ccSubpackets tBar α η ηHat : ℝ) + (ucSubpackets tBar α η ηHat : ℝ)) /
    ((ccTransmissions P tBar ηHat : ℝ) + (ucTransmissions tBar α η ηHat : ℝ))

theorem achievableDoF_def {P : ℕ} (tBar α : ℕ) (η : Fin P → ℕ) (ηHat : ℕ) :
    achievableDoF tBar α η ηHat =
      ((ccSubpackets tBar α η ηHat : ℝ) + (ucSubpackets tBar α η ηHat : ℝ)) /
        ((ccTransmissions P tBar ηHat : ℝ) + (ucTransmissions tBar α η ηHat : ℝ)) := rfl

/-- Reduction of the elevated CC subpacket count (`DoFAnalysis.tex` eq. (7)) to the closed form
$J_M = K_M (P - \bar{t})(\hat{\eta}\bar{t} + \alpha)$ (`DoFAnalysis.tex` eq. (8)) using the
unified last-stream count $b_{\mathrm{eff}}$ (`lastElevationCount`). -/
theorem ccSubpackets_eq_elevation_form {P : ℕ} (tBar : ℕ) {α ηHat : ℕ}
    (η : Fin P → ℕ) (hα : 0 < α) (hη : 0 < ηHat) :
    ccSubpackets tBar α η ηHat =
      ccUsers η ηHat * (P - tBar) *
        (ηHat * (tBar + virtualMuxGain α ηHat - 1) + lastElevationCount α ηHat) := by
  rw [ccSubpackets_def,
    etaHat_mul_add_lastElevationCount_eq_subpacketsPerPacket tBar hα hη,
    subpacketsPerPacket_def]

/-- Derivation of $J_M$ from Lemma 1 (`card_virtualUserFin_eq_sub`):
summing the elevated subpackets delivered to the $\min(\hat{\eta}, \eta_p)$ real CC users in each
profile $p \in [P]$ across the first $\bar{t} + \bar{\alpha} - 1$ full-elevation slots (each
delivering $\hat{\eta}$ subpackets per appearance) and the final slot $\bar{t} + \bar{\alpha} - 1$
(delivering $b_{\mathrm{eff}}$ subpackets per appearance) yields `ccSubpackets`
(`DoFAnalysis.tex` lines 90–113). -/
theorem ccSubpackets_eq_sum_virtualUserFin {P : ℕ} [NeZero P] (tBar : ℕ) {α ηHat : ℕ}
    (η : Fin P → ℕ) (hα : 0 < α) (hη : 0 < ηHat) :
    ccSubpackets tBar α η ηHat =
      ∑ p : Fin P, ccProfileUsers η ηHat p *
        ((∑ m ∈ Finset.range (tBar + virtualMuxGain α ηHat - 1),
            ((Finset.univ : Finset (Fin P × Fin (P - tBar))).filter
              (fun rj ↦ virtualUserFin tBar rj.1 rj.2 m = p)).card * ηHat) +
          ((Finset.univ : Finset (Fin P × Fin (P - tBar))).filter
            (fun rj ↦
              virtualUserFin tBar rj.1 rj.2 (tBar + virtualMuxGain α ηHat - 1) = p)).card *
            lastElevationCount α ηHat) := by
  have hinner :
      ∀ p : Fin P,
        (∑ m ∈ Finset.range (tBar + virtualMuxGain α ηHat - 1),
            ((Finset.univ : Finset (Fin P × Fin (P - tBar))).filter
              (fun rj ↦ virtualUserFin tBar rj.1 rj.2 m = p)).card * ηHat) +
          ((Finset.univ : Finset (Fin P × Fin (P - tBar))).filter
            (fun rj ↦
              virtualUserFin tBar rj.1 rj.2 (tBar + virtualMuxGain α ηHat - 1) = p)).card *
            lastElevationCount α ηHat =
        (P - tBar) *
          (ηHat * (tBar + virtualMuxGain α ηHat - 1) + lastElevationCount α ηHat) := by
    intro p
    simp only [card_virtualUserFin_eq_sub, Finset.sum_const, Finset.card_range, smul_eq_mul]
    ring
  simp only [hinner]
  rw [← Finset.sum_mul, ccSubpackets_eq_elevation_form tBar η hα hη, mul_assoc, ccUsers_def]
  simp only [ccProfileUsers_apply]

/-- Literal expression of Equation (7) (`DoFAnalysis.tex` line 99) using
the division remainder $b = \alpha - \hat{\eta}\lfloor \alpha / \hat{\eta} \rfloor$ (`muxRemainder`)
in place of `lastElevationCount`. -/
def literalEq3Subpackets {P : ℕ} (tBar α : ℕ) (η : Fin P → ℕ) (ηHat : ℕ) : ℕ :=
  ccUsers η ηHat * (P - tBar) *
    (ηHat * (tBar + virtualMuxGain α ηHat - 1) + muxRemainder α ηHat)

theorem literalEq3Subpackets_def {P : ℕ} (tBar α : ℕ) (η : Fin P → ℕ) (ηHat : ℕ) :
    literalEq3Subpackets tBar α η ηHat =
      ccUsers η ηHat * (P - tBar) *
        (ηHat * (tBar + virtualMuxGain α ηHat - 1) + muxRemainder α ηHat) := rfl

/-- When $\hat{\eta} \nmid \alpha$ ($b \neq 0$), literal Equation (7) with $b =$ `muxRemainder`
coincides with Equation (8) (`ccSubpackets`, `DoFAnalysis.tex` lines 98–113). -/
theorem literalEq3Subpackets_eq_ccSubpackets_of_not_dvd {P : ℕ} (tBar : ℕ) {α ηHat : ℕ}
    (η : Fin P → ℕ) (hα : 0 < α) (hη : 0 < ηHat) (hdvd : ¬ ηHat ∣ α) :
    literalEq3Subpackets tBar α η ηHat = ccSubpackets tBar α η ηHat := by
  rw [literalEq3Subpackets_def, ccSubpackets_eq_elevation_form tBar η hα hη,
    lastElevationCount_eq_muxRemainder_of_not_dvd hdvd]

/-- When $\hat{\eta} \mid \alpha$ ($b = 0$), as in Example 1 with $P = 3, \bar{t} = 1, \alpha = 4,
\hat{\eta} = 2$, literal Equation (7) with $b = 0$ evaluates to $48$, whereas Equation (8)
(`ccSubpackets`) evaluates to $72$ (`DoFAnalysis.tex` eqs. (7)–(8)). -/
theorem literalEq3Subpackets_example1_ne :
    literalEq3Subpackets 1 4 example1Eta 2 = 48 ∧
      ccSubpackets 1 4 example1Eta 2 = 72 ∧
      literalEq3Subpackets 1 4 example1Eta 2 ≠ ccSubpackets 1 4 example1Eta 2 := by
  decide

/-- The total number of UC subpackets $J_U$ equals $K_U$ times the number of missing subpackets per
user $(P - \bar{t})\rho$ (`DoFAnalysis.tex` eq. (10)). -/
theorem ucSubpackets_eq_mul_missing {P : ℕ} (tBar α : ℕ) (η : Fin P → ℕ) (ηHat : ℕ) :
    ucSubpackets tBar α η ηHat =
      ucUsers η ηHat * missingSubpacketsPerUser P tBar α ηHat := by
  rw [ucSubpackets_def, missingSubpacketsPerUser_def, subpacketsPerPacket_def, mul_assoc]

/-- Real-cast identity $J_U = K_U (P - P \gamma) \rho$ matching Equation (10)
(`DoFAnalysis.tex` line 126). -/
theorem ucSubpackets_cast_eq {P tBar α : ℕ} (η : Fin P → ℕ) (ηHat : ℕ)
    (hP : 0 < P) (ht : tBar ≤ P) :
    (ucSubpackets tBar α η ηHat : ℝ) =
      (ucUsers η ηHat : ℝ) * ((P : ℝ) - (P : ℝ) * cacheRatio P tBar) *
        (subpacketsPerPacket tBar α ηHat : ℝ) := by
  rw [ucSubpackets_def, sub_mul_cacheRatio hP ht, subpacketsPerPacket_def]
  push_cast
  rfl

/-- When no users are excluded from CC delivery ($K_U = 0$), the UC step requires $T_U = 0$
transmissions (`DoFAnalysis.tex` eq. (6)). -/
theorem ucTransmissions_eq_zero_of_ucUsers_eq_zero {P : ℕ} (tBar α : ℕ)
    {η : Fin P → ℕ} {ηHat : ℕ} (h : ucUsers η ηHat = 0) :
    ucTransmissions tBar α η ηHat = 0 := by
  rw [ucTransmissions_def, ucSubpackets_def, h]
  simp

private lemma add_sub_one_div_eq_natCeil (a b : ℕ) :
    (a + b - 1) / b = ⌈(a : ℝ) / (b : ℝ)⌉₊ := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  · rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp [Nat.div_eq_of_lt (Nat.sub_lt hb Nat.one_pos)]
    · set q := (a + b - 1) / b
      have hq_pos : 0 < q := Nat.div_pos (by omega) hb
      have hmul_le : q * b ≤ a + b - 1 := Nat.div_mul_le_self (a + b - 1) b
      have hlt_mul : a + b - 1 < b * (q + 1) := Nat.lt_mul_div_succ (a + b - 1) hb
      have hlow_nat : (q - 1) * b < a := by
        have hsub : (q - 1) * b = q * b - b := by
          rw [Nat.sub_mul, one_mul]
        omega
      have hhigh_nat : a ≤ q * b := by
        have hadd : b * (q + 1) = q * b + b := by
          rw [Nat.mul_add, mul_one, Nat.mul_comm]
        omega
      have hb_real : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
      symm
      rw [Nat.ceil_eq_iff hq_pos.ne']
      constructor
      · rw [lt_div_iff₀ hb_real]
        exact_mod_cast hlow_nat
      · rw [div_le_iff₀ hb_real]
        exact_mod_cast hhigh_nat

/-- Real-ceiling formulation $T_U = \lceil K_U (P - P \gamma) \rho / \min(K_U, \alpha) \rceil$
matching Equation (11) (`DoFAnalysis.tex` line 136). -/
theorem ucTransmissions_eq_natCeil {P tBar α : ℕ} (η : Fin P → ℕ) (ηHat : ℕ)
    (hP : 0 < P) (ht : tBar ≤ P) :
    ucTransmissions tBar α η ηHat =
      ⌈((ucUsers η ηHat : ℝ) * ((P : ℝ) - (P : ℝ) * cacheRatio P tBar) *
        (subpacketsPerPacket tBar α ηHat : ℝ)) /
        (min (ucUsers η ηHat : ℝ) (α : ℝ))⌉₊ := by
  rw [ucTransmissions_def, add_sub_one_div_eq_natCeil, ucSubpackets_cast_eq η ηHat hP ht,
    Nat.cast_min]

/-- When $0 < K_U < \alpha$, all $K_U$ excluded users are served simultaneously in each UC
transmission ($\min(K_U, \alpha) = K_U$), so $T_U = (P - \bar{t})(\hat{\eta}\bar{t} + \alpha)$
(`DoFAnalysis.tex` eq. (6), second branch). -/
theorem ucTransmissions_of_ucUsers_lt_alpha {P : ℕ} (tBar α : ℕ)
    {η : Fin P → ℕ} {ηHat : ℕ} (hpos : 0 < ucUsers η ηHat) (hlt : ucUsers η ηHat < α) :
    ucTransmissions tBar α η ηHat = (P - tBar) * (ηHat * tBar + α) := by
  rw [ucTransmissions_def, ucSubpackets_def, Nat.min_eq_left (Nat.le_of_lt hlt), mul_assoc]
  set k := ucUsers η ηHat
  set m := (P - tBar) * (ηHat * tBar + α)
  have hrew : k * m + k - 1 = (k - 1) + k * m := by omega
  rw [hrew, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt (Nat.sub_lt hpos Nat.one_pos),
    zero_add]

/-- When $K_U \ge \alpha$, up to $\alpha$ excluded users are served per UC transmission
($\min(K_U, \alpha) = \alpha$), so
$T_U = \lceil K_U (P - P \gamma)(\hat{\eta}\bar{t} + \alpha) / \alpha \rceil$
(`DoFAnalysis.tex` eq. (6), third branch). -/
theorem ucTransmissions_of_alpha_le_ucUsers {P tBar α : ℕ} (η : Fin P → ℕ) (ηHat : ℕ)
    (hP : 0 < P) (ht : tBar ≤ P) (hle : α ≤ ucUsers η ηHat) :
    ucTransmissions tBar α η ηHat =
      ⌈((ucUsers η ηHat : ℝ) * ((P : ℝ) - (P : ℝ) * cacheRatio P tBar) *
        ((ηHat : ℝ) * (tBar : ℝ) + (α : ℝ))) / (α : ℝ)⌉₊ := by
  rw [ucTransmissions_eq_natCeil η ηHat hP ht, min_eq_right (Nat.cast_le.mpr hle),
    subpacketsPerPacket_def]
  push_cast
  rfl

/-! ### Theorem 1: Closed-Form Achievable DoF (`DoFAnalysis.tex` Equation (6)) -/

/-- **Theorem 1, Branch 1** (`DoFAnalysis.tex` eq. (6)): when $K_U = 0$, the achievable DoF
simplifies to $K_M \gamma + K_M \alpha / (P \hat{\eta})$. -/
theorem achievableDoF_of_ucUsers_eq_zero {P tBar α : ℕ} (η : Fin P → ℕ) (ηHat : ℕ)
    (hP : 0 < P) (ht : tBar < P) (hη : 0 < ηHat) (hKU : ucUsers η ηHat = 0) :
    achievableDoF tBar α η ηHat =
      (ccUsers η ηHat : ℝ) * cacheRatio P tBar +
        ((ccUsers η ηHat : ℝ) * (α : ℝ)) / ((P : ℝ) * (ηHat : ℝ)) := by
  rw [achievableDoF_def, ucTransmissions_eq_zero_of_ucUsers_eq_zero tBar α hKU,
    ucSubpackets_def, hKU, ccSubpackets_def, ccTransmissions_def, cacheRatio_def]
  have hP_ne : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hP.ne'
  have hη_ne : (ηHat : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hη.ne'
  have hsub_ne : ((P - tBar : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.sub_pos_of_lt ht).ne'
  push_cast
  field_simp
  ring

/-- **Theorem 1, Branch 2** (`DoFAnalysis.tex` eq. (6)): when $0 < K_U < \alpha$, the achievable DoF
is given by the second branch of Equation (6). -/
theorem achievableDoF_of_ucUsers_lt_alpha {P tBar α : ℕ} (η : Fin P → ℕ) (ηHat : ℕ)
    (hP : 0 < P) (ht : tBar ≤ P) (hpos : 0 < ucUsers η ηHat) (hlt : ucUsers η ηHat < α) :
    achievableDoF tBar α η ηHat =
      ((ccUsers η ηHat : ℝ) * ((P - tBar : ℕ) : ℝ) * ((ηHat : ℝ) * (tBar : ℝ) + (α : ℝ)) +
        (ucUsers η ηHat : ℝ) * ((P : ℝ) - (P : ℝ) * cacheRatio P tBar) *
          ((ηHat : ℝ) * (tBar : ℝ) + (α : ℝ))) /
      ((P : ℝ) * ((P - tBar : ℕ) : ℝ) * (ηHat : ℝ) +
        ((P : ℝ) - (P : ℝ) * cacheRatio P tBar) * ((ηHat : ℝ) * (tBar : ℝ) + (α : ℝ))) := by
  rw [achievableDoF_def, ccSubpackets_def, ucSubpackets_cast_eq η ηHat hP ht,
    subpacketsPerPacket_def, ccTransmissions_def,
    ucTransmissions_of_ucUsers_lt_alpha tBar α hpos hlt]
  have hsub := sub_mul_cacheRatio hP ht
  push_cast
  rw [hsub]

/-- **Theorem 1, Branch 3** (`DoFAnalysis.tex` eq. (6)): when $K_U \ge \alpha$, the achievable DoF
is given by the third branch of Equation (6). -/
theorem achievableDoF_of_alpha_le_ucUsers {P tBar α : ℕ} (η : Fin P → ℕ) (ηHat : ℕ)
    (hP : 0 < P) (ht : tBar ≤ P) (hle : α ≤ ucUsers η ηHat) :
    achievableDoF tBar α η ηHat =
      ((ccUsers η ηHat : ℝ) * ((P - tBar : ℕ) : ℝ) * ((ηHat : ℝ) * (tBar : ℝ) + (α : ℝ)) +
        (ucUsers η ηHat : ℝ) * ((P : ℝ) - (P : ℝ) * cacheRatio P tBar) *
          ((ηHat : ℝ) * (tBar : ℝ) + (α : ℝ))) /
      ((P : ℝ) * ((P - tBar : ℕ) : ℝ) * (ηHat : ℝ) +
        (⌈((ucUsers η ηHat : ℝ) * ((P : ℝ) - (P : ℝ) * cacheRatio P tBar) *
          ((ηHat : ℝ) * (tBar : ℝ) + (α : ℝ))) / (α : ℝ)⌉₊ : ℝ)) := by
  rw [achievableDoF_def, ccSubpackets_def, ucSubpackets_cast_eq η ηHat hP ht,
    subpacketsPerPacket_def, ccTransmissions_def,
    ucTransmissions_of_alpha_le_ucUsers η ηHat hP ht hle]
  push_cast
  rfl

/-- **Theorem 1** (`DoFAnalysis.tex` eq. (6)):
complete piecewise characterization of the achievable DoF of the dynamic MISO coded caching scheme
across all three regimes $K_U = 0$, $0 < K_U < \alpha$, and $K_U \ge \alpha$. -/
theorem achievableDoF_eq_piecewise {P tBar α : ℕ} (η : Fin P → ℕ) (ηHat : ℕ)
    (hP : 0 < P) (ht : tBar < P) (hη : 0 < ηHat) :
    achievableDoF tBar α η ηHat =
      if ucUsers η ηHat = 0 then
        (ccUsers η ηHat : ℝ) * cacheRatio P tBar +
          ((ccUsers η ηHat : ℝ) * (α : ℝ)) / ((P : ℝ) * (ηHat : ℝ))
      else if ucUsers η ηHat < α then
        ((ccUsers η ηHat : ℝ) * ((P - tBar : ℕ) : ℝ) * ((ηHat : ℝ) * (tBar : ℝ) + (α : ℝ)) +
          (ucUsers η ηHat : ℝ) * ((P : ℝ) - (P : ℝ) * cacheRatio P tBar) *
            ((ηHat : ℝ) * (tBar : ℝ) + (α : ℝ))) /
        ((P : ℝ) * ((P - tBar : ℕ) : ℝ) * (ηHat : ℝ) +
          ((P : ℝ) - (P : ℝ) * cacheRatio P tBar) * ((ηHat : ℝ) * (tBar : ℝ) + (α : ℝ)))
      else
        ((ccUsers η ηHat : ℝ) * ((P - tBar : ℕ) : ℝ) * ((ηHat : ℝ) * (tBar : ℝ) + (α : ℝ)) +
          (ucUsers η ηHat : ℝ) * ((P : ℝ) - (P : ℝ) * cacheRatio P tBar) *
            ((ηHat : ℝ) * (tBar : ℝ) + (α : ℝ))) /
        ((P : ℝ) * ((P - tBar : ℕ) : ℝ) * (ηHat : ℝ) +
          (⌈((ucUsers η ηHat : ℝ) * ((P : ℝ) - (P : ℝ) * cacheRatio P tBar) *
            ((ηHat : ℝ) * (tBar : ℝ) + (α : ℝ))) / (α : ℝ)⌉₊ : ℝ)) := by
  split_ifs with hKU hlt
  · exact achievableDoF_of_ucUsers_eq_zero η ηHat hP ht hη hKU
  · exact achievableDoF_of_ucUsers_lt_alpha η ηHat hP (Nat.le_of_lt ht)
      (Nat.pos_of_ne_zero hKU) hlt
  · exact achievableDoF_of_alpha_le_ucUsers η ηHat hP (Nat.le_of_lt ht) (Nat.le_of_not_lt hlt)

/-! ### Remark 1: Full-Multicast DoF and Spatial Multiplexing Loss (`DoFAnalysis.tex` Eq. (12)) -/

/-- Average number of users per caching profile
$\eta_{\mathrm{avg}} = (\sum_{p \in [P]} \eta_p) / P$ (`DoFAnalysis.tex` Remark 1, line 197;
`SimResults.tex` line 19). -/
noncomputable def avgProfileLength {P : ℕ} (η : Fin P → ℕ) : ℝ :=
  (∑ p : Fin P, (η p : ℝ)) / (P : ℝ)

theorem avgProfileLength_def {P : ℕ} (η : Fin P → ℕ) :
    avgProfileLength η = (∑ p : Fin P, (η p : ℝ)) / (P : ℝ) := rfl

/-- Optimal achievable DoF $\mathrm{DoF}_{\mathrm{opt}} = K \gamma + \alpha$ under a uniform profile
distribution with coded caching and spatial multiplexing (`DoFAnalysis.tex` Remark 1, line 201;
`SimResults.tex` line 41). -/
noncomputable def optimalUniformDoF {P : ℕ} (tBar α : ℕ) (η : Fin P → ℕ) : ℝ :=
  (∑ p : Fin P, (η p : ℝ)) * cacheRatio P tBar + (α : ℝ)

theorem optimalUniformDoF_def {P : ℕ} (tBar α : ℕ) (η : Fin P → ℕ) :
    optimalUniformDoF tBar α η = (∑ p : Fin P, (η p : ℝ)) * cacheRatio P tBar + (α : ℝ) := rfl

/-- Spatial multiplexing DoF loss $\alpha (1 - \eta_{\mathrm{avg}} / \hat{\eta})$ incurred by adding
phantom users in the full-multicast regime (`DoFAnalysis.tex` Remark 1, lines 201–202). -/
noncomputable def fullMulticastDoFLoss {P : ℕ} (α : ℕ) (η : Fin P → ℕ) (ηHat : ℕ) : ℝ :=
  (α : ℝ) * (1 - avgProfileLength η / (ηHat : ℝ))

theorem fullMulticastDoFLoss_def {P : ℕ} (α : ℕ) (η : Fin P → ℕ) (ηHat : ℕ) :
    fullMulticastDoFLoss α η ηHat = (α : ℝ) * (1 - avgProfileLength η / (ηHat : ℝ)) := rfl

/-- Multiplying the number of profiles $P > 0$ by the average profile length $\eta_{\mathrm{avg}}$
recovers the total user count $K = P \eta_{\mathrm{avg}} = \sum_{p \in [P]} \eta_p$
(`DoFAnalysis.tex` Remark 1, line 197). -/
theorem mul_avgProfileLength {P : ℕ} (η : Fin P → ℕ) (hP : 0 < P) :
    (P : ℝ) * avgProfileLength η = ∑ p : Fin P, (η p : ℝ) := by
  rw [avgProfileLength_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hP.ne')]

/-- **Remark 1, Equation (12)** (`DoFAnalysis.tex` lines 196–200): under full multicasting
($\eta_p \le \hat{\eta}$ for all $p$, so $K_U = 0$ and $K_M = K = P \eta_{\mathrm{avg}}$), the
achievable DoF equals $K \gamma + K \alpha / (P \hat{\eta}) =
K \gamma + \alpha (\eta_{\mathrm{avg}} / \hat{\eta})$. -/
theorem achievableDoF_fullMulticast {P tBar α : ℕ} (η : Fin P → ℕ) (ηHat : ℕ)
    (hP : 0 < P) (ht : tBar < P) (hη : 0 < ηHat) (hmax : ∀ p : Fin P, η p ≤ ηHat) :
    achievableDoF tBar α η ηHat =
      (∑ p : Fin P, (η p : ℝ)) * cacheRatio P tBar +
        ((∑ p : Fin P, (η p : ℝ)) * (α : ℝ)) / ((P : ℝ) * (ηHat : ℝ)) ∧
    achievableDoF tBar α η ηHat =
      (∑ p : Fin P, (η p : ℝ)) * cacheRatio P tBar +
        (α : ℝ) * (avgProfileLength η / (ηHat : ℝ)) := by
  have hKU : ucUsers η ηHat = 0 := (ucUsers_eq_zero_iff η ηHat).mpr hmax
  have hKM : (ccUsers η ηHat : ℝ) = ∑ p : Fin P, (η p : ℝ) := by
    rw [ccUsers_eq_sum_of_ucUsers_eq_zero hKU, Nat.cast_sum]
  have h1 :
      achievableDoF tBar α η ηHat =
        (∑ p : Fin P, (η p : ℝ)) * cacheRatio P tBar +
          ((∑ p : Fin P, (η p : ℝ)) * (α : ℝ)) / ((P : ℝ) * (ηHat : ℝ)) := by
    rw [achievableDoF_of_ucUsers_eq_zero η ηHat hP ht hη hKU, hKM]
  refine ⟨h1, ?_⟩
  rw [h1, avgProfileLength_def]
  ring

/-- In the full-multicast regime ($\eta_p \le \hat{\eta}$ for all $p$), the gap between the optimal
uniform-profile DoF $K \gamma + \alpha$ and the achievable DoF equals the spatial multiplexing loss
$\alpha (1 - \eta_{\mathrm{avg}} / \hat{\eta})$ (`DoFAnalysis.tex` Remark 1, lines 201–202). -/
theorem optimalUniformDoF_sub_achievableDoF_fullMulticast {P tBar α : ℕ}
    (η : Fin P → ℕ) (ηHat : ℕ)
    (hP : 0 < P) (ht : tBar < P) (hη : 0 < ηHat) (hmax : ∀ p : Fin P, η p ≤ ηHat) :
    optimalUniformDoF tBar α η - achievableDoF tBar α η ηHat =
      fullMulticastDoFLoss α η ηHat := by
  rw [(achievableDoF_fullMulticast η ηHat hP ht hη hmax).2, optimalUniformDoF_def,
    fullMulticastDoFLoss_def]
  ring

/-- When every profile length is bounded by $\hat{\eta}$, the average profile length satisfies
$\eta_{\mathrm{avg}} \le \hat{\eta}$ (`DoFAnalysis.tex` Remark 1). -/
theorem avgProfileLength_le_of_forall_le {P : ℕ} (η : Fin P → ℕ) (ηHat : ℕ)
    (hP : 0 < P) (hmax : ∀ p : Fin P, η p ≤ ηHat) :
    avgProfileLength η ≤ (ηHat : ℝ) := by
  rw [avgProfileLength_def, div_le_iff₀ (Nat.cast_pos.mpr hP)]
  have hsum : ∑ p : Fin P, (η p : ℝ) ≤ ∑ _p : Fin P, (ηHat : ℝ) :=
    Finset.sum_le_sum (fun p _ ↦ Nat.cast_le.mpr (hmax p))
  simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, mul_comm] using hsum

/-- In the full-multicast regime ($\eta_p \le \hat{\eta}$ for all $p$), the achievable DoF never
exceeds the optimal uniform-profile DoF $K \gamma + \alpha$ (`DoFAnalysis.tex` Remark 1). -/
theorem achievableDoF_fullMulticast_le_optimalUniformDoF {P tBar α : ℕ}
    (η : Fin P → ℕ) (ηHat : ℕ)
    (hP : 0 < P) (ht : tBar < P) (hη : 0 < ηHat) (hmax : ∀ p : Fin P, η p ≤ ηHat) :
    achievableDoF tBar α η ηHat ≤ optimalUniformDoF tBar α η := by
  have hsub :=
    optimalUniformDoF_sub_achievableDoF_fullMulticast (tBar := tBar) (α := α) η ηHat hP ht hη hmax
  have havg := avgProfileLength_le_of_forall_le η ηHat hP hmax
  have hdiv : avgProfileLength η / (ηHat : ℝ) ≤ 1 :=
    (div_le_one (Nat.cast_pos.mpr hη)).mpr havg
  have hloss : 0 ≤ fullMulticastDoFLoss α η ηHat := by
    rw [fullMulticastDoFLoss_def]
    exact mul_nonneg (Nat.cast_nonneg α) (sub_nonneg.mpr hdiv)
  linarith

/-- In the full-multicast regime with $\alpha > 0$, the achievable DoF attains the optimal
uniform-profile DoF $K \gamma + \alpha$ if and only if the profile distribution is uniform at
$\hat{\eta}$ ($\eta_p = \hat{\eta}$ for all $p$, i.e., zero phantom users are added)
(`DoFAnalysis.tex` Remark 1, lines 201–202). -/
theorem achievableDoF_fullMulticast_eq_optimalUniformDoF_iff {P tBar α : ℕ}
    (η : Fin P → ℕ) (ηHat : ℕ)
    (hP : 0 < P) (ht : tBar < P) (hα : 0 < α) (hη : 0 < ηHat)
    (hmax : ∀ p : Fin P, η p ≤ ηHat) :
    achievableDoF tBar α η ηHat = optimalUniformDoF tBar α η ↔
      ∀ p : Fin P, η p = ηHat := by
  have hsub :=
    optimalUniformDoF_sub_achievableDoF_fullMulticast (tBar := tBar) (α := α) η ηHat hP ht hη hmax
  have hKU : ucUsers η ηHat = 0 := (ucUsers_eq_zero_iff η ηHat).mpr hmax
  have hKM : ccUsers η ηHat = ∑ p : Fin P, η p := ccUsers_eq_sum_of_ucUsers_eq_zero hKU
  have hphantom := ccUsers_add_phantomUsers η ηHat
  rw [hKM] at hphantom
  have hα_ne : (α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hα.ne'
  have hη_ne : (ηHat : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hη.ne'
  have hP_ne : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hP.ne'
  constructor
  · intro hEq
    have hloss : fullMulticastDoFLoss α η ηHat = 0 := by linarith
    rw [fullMulticastDoFLoss_def, mul_eq_zero] at hloss
    rcases hloss with hα0 | hdiv
    · exact False.elim (hα_ne hα0)
    · have havg : avgProfileLength η = (ηHat : ℝ) := by
        have h1 : avgProfileLength η / (ηHat : ℝ) = 1 := by linarith
        exact (div_eq_one_iff_eq hη_ne).mp h1
      have hsum_real : (∑ p : Fin P, (η p : ℝ)) = (P : ℝ) * (ηHat : ℝ) := by
        rw [← mul_avgProfileLength η hP, havg]
      have hsum_nat : ∑ p : Fin P, η p = P * ηHat := by
        exact_mod_cast hsum_real
      have hph0 : phantomUsers η ηHat = 0 := by omega
      have hge := (phantomUsers_eq_zero_iff η ηHat).mp hph0
      exact fun p ↦ Nat.le_antisymm (hmax p) (hge p)
  · intro hAll
    have hph0 : phantomUsers η ηHat = 0 :=
      (phantomUsers_eq_zero_iff η ηHat).mpr (fun p ↦ (hAll p).ge)
    have hsum_nat : ∑ p : Fin P, η p = P * ηHat := by omega
    have hsum_real : (∑ p : Fin P, (η p : ℝ)) = (P : ℝ) * (ηHat : ℝ) := by
      exact_mod_cast hsum_nat
    have havg : avgProfileLength η = (ηHat : ℝ) := by
      rw [avgProfileLength_def, hsum_real, mul_div_cancel_left₀ _ hP_ne]
    have hloss : fullMulticastDoFLoss α η ηHat = 0 := by
      rw [fullMulticastDoFLoss_def, havg, div_self hη_ne, sub_self, mul_zero]
    linarith

/-- In the full-multicast regime ($\eta_p \le \hat{\eta}$ for all $p$), the achievable DoF is at
least the pure spatial multiplexing DoF $\alpha$ if and only if the phantom-user multiplexing loss
$\alpha (1 - \eta_{\mathrm{avg}} / \hat{\eta})$ does not exceed the added coded caching gain
$K \gamma$ (`DoFAnalysis.tex` Remark 1, lines 201–202). -/
theorem muxGain_le_achievableDoF_fullMulticast_iff {P tBar α : ℕ}
    (η : Fin P → ℕ) (ηHat : ℕ)
    (hP : 0 < P) (ht : tBar < P) (hη : 0 < ηHat) (hmax : ∀ p : Fin P, η p ≤ ηHat) :
    (α : ℝ) ≤ achievableDoF tBar α η ηHat ↔
      fullMulticastDoFLoss α η ηHat ≤ (∑ p : Fin P, (η p : ℝ)) * cacheRatio P tBar := by
  have hsub :=
    optimalUniformDoF_sub_achievableDoF_fullMulticast (tBar := tBar) (α := α) η ηHat hP ht hη hmax
  rw [optimalUniformDoF_def] at hsub
  constructor <;> intro h <;> linarith

/-! ### Example 1 DoF and Section IV Simulation Benchmark Analysis (`SimResults.tex`) -/

/-- In Example 1 ($P = 3, \bar{t} = 1, \alpha = 4,
\eta = (2, 3, 3)$) with unifying profile length $\hat{\eta} = 2$, the $K_U = 2$ excluded users are
served in $T_U = 12$ UC transmissions (`SysModel.tex` line 241). -/
theorem ucTransmissions_example1_two :
    ucTransmissions 1 4 example1Eta 2 = 12 := by
  decide

/-- In Example 1 with $\hat{\eta} = 2$, the achievable DoF is
$(72 + 24) / (12 + 12) = 4$ (`SysModel.tex` §II.C.2, `DoFAnalysis.tex` eq. (5)). -/
theorem achievableDoF_example1_two :
    achievableDoF 1 4 example1Eta 2 = 4 := by
  have hJM : ccSubpackets 1 4 example1Eta 2 = 72 := by decide
  have hJU : ucSubpackets 1 4 example1Eta 2 = 24 := by decide
  have hTM : ccTransmissions 3 1 2 = 12 := by decide
  have hTU : ucTransmissions 1 4 example1Eta 2 = 12 := ucTransmissions_example1_two
  rw [achievableDoF_def, hJM, hJU, hTM, hTU]
  norm_num

/-- In Example 1 with $\hat{\eta} = 3$, all $8$ users are served
in CC delivery ($K_U = 0$) and the achievable DoF is $112 / 18 = 56 / 9$
(`SysModel.tex` §II.C.2, `DoFAnalysis.tex` eq. (5)). -/
theorem achievableDoF_example1_three :
    achievableDoF 1 4 example1Eta 3 = 56 / 9 := by
  have hJM : ccSubpackets 1 4 example1Eta 3 = 112 := by decide
  have hJU : ucSubpackets 1 4 example1Eta 3 = 0 := by decide
  have hTM : ccTransmissions 3 1 3 = 18 := by decide
  have hTU : ucTransmissions 1 4 example1Eta 3 = 0 := by decide
  rw [achievableDoF_def, hJM, hJU, hTM, hTU]
  norm_num

/-- In Example 1, full multicasting with $\hat{\eta} = 3$ and one
phantom user achieves strictly higher DoF ($56 / 9$) than hybrid delivery with $\hat{\eta} = 2$
($4$). -/
theorem achievableDoF_example1_two_lt_three :
    achievableDoF 1 4 example1Eta 2 < achievableDoF 1 4 example1Eta 3 := by
  rw [achievableDoF_example1_two, achievableDoF_example1_three]
  norm_num

/-- Variance $\sigma^2 = \frac{1}{P} \sum_{p \in [P]} (\eta_p - \eta_{\mathrm{avg}})^2$ of the
profile length distribution (`SimResults.tex` line 17). -/
noncomputable def profileVariance {P : ℕ} (η : Fin P → ℕ) : ℝ :=
  (∑ p : Fin P, ((η p : ℝ) - avgProfileLength η) ^ 2) / (P : ℝ)

theorem profileVariance_def {P : ℕ} (η : Fin P → ℕ) :
    profileVariance η = (∑ p : Fin P, ((η p : ℝ) - avgProfileLength η) ^ 2) / (P : ℝ) := rfl

/-- Standard deviation $\sigma = \sqrt{\sigma^2}$ of the profile length distribution
(`SimResults.tex` lines 13–20). -/
noncomputable def profileStdDev {P : ℕ} (η : Fin P → ℕ) : ℝ :=
  Real.sqrt (profileVariance η)

theorem profileStdDev_def {P : ℕ} (η : Fin P → ℕ) :
    profileStdDev η = Real.sqrt (profileVariance η) := rfl

/-- The profile variance $\sigma^2$ is always nonnegative (`SimResults.tex` line 17). -/
theorem profileVariance_nonneg {P : ℕ} (η : Fin P → ℕ) :
    0 ≤ profileVariance η := by
  rw [profileVariance_def]
  exact div_nonneg (Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)) (Nat.cast_nonneg P)

/-- The profile standard deviation $\sigma$ is always nonnegative (`SimResults.tex` lines 13–20). -/
theorem profileStdDev_nonneg {P : ℕ} (η : Fin P → ℕ) :
    0 ≤ profileStdDev η := by
  rw [profileStdDev_def]
  exact Real.sqrt_nonneg _

/-- For $P > 0$, the profile standard deviation $\sigma$ vanishes if and only if every profile has
length equal to the average $\eta_{\mathrm{avg}}$ (`SimResults.tex` lines 17–25). -/
theorem profileStdDev_eq_zero_iff {P : ℕ} (η : Fin P → ℕ) (hP : 0 < P) :
    profileStdDev η = 0 ↔ ∀ p : Fin P, (η p : ℝ) = avgProfileLength η := by
  rw [profileStdDev_def, Real.sqrt_eq_zero (profileVariance_nonneg η), profileVariance_def,
    div_eq_zero_iff]
  have hP_ne : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hP.ne'
  rw [or_iff_left hP_ne,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp [sub_eq_zero]

/-- Uniform 100-user benchmark distribution $\eta = (25, 25, 25, 25)$ across $P = 4$ profiles
($\sigma = 0, \eta_{\mathrm{avg}} = 25$) from Section IV (`SimResults.tex` lines 2, 19–25). -/
def simUniformEta : Fin 4 → ℕ :=
  ![25, 25, 25, 25]

theorem simUniformEta_def :
    simUniformEta = ![25, 25, 25, 25] := rfl

/-- Moderate-skew 100-user benchmark distribution $\eta = (40, 40, 10, 10)$ across $P = 4$ profiles
($\sigma = 15, \eta_{\mathrm{avg}} = 25$) from Section IV (`SimResults.tex` lines 2, 30). -/
def simModerateEta : Fin 4 → ℕ :=
  ![40, 40, 10, 10]

theorem simModerateEta_def :
    simModerateEta = ![40, 40, 10, 10] := rfl

/-- Interior-trade-off 100-user benchmark distribution $\eta = (70, 10, 10, 10)$ across $P = 4$
profiles ($\eta_{\mathrm{avg}} = 25$) from Section IV (`SimResults.tex` lines 2, 30, 41–48). -/
def simInteriorTradeoffEta : Fin 4 → ℕ :=
  ![70, 10, 10, 10]

theorem simInteriorTradeoffEta_def :
    simInteriorTradeoffEta = ![70, 10, 10, 10] := rfl

/-- Extreme-skew 100-user benchmark distribution $\eta = (100, 0, 0, 0)$ across $P = 4$ profiles
($\sigma^2 = 1875, \eta_{\mathrm{avg}} = 25$) from Section IV (`SimResults.tex` lines 2, 27–28). -/
def simExtremeSkewEta : Fin 4 → ℕ :=
  ![100, 0, 0, 0]

theorem simExtremeSkewEta_def :
    simExtremeSkewEta = ![100, 0, 0, 0] := rfl

/-- For the uniform Section IV benchmark $\eta = (25, 25, 25, 25)$ ($P = 4, \bar{t} = 1,
\alpha = 50$), $K = 100$, $\eta_{\mathrm{avg}} = 25$, $\sigma = 0$, and setting
$\hat{\eta} = \max_p \eta_p = 25$ achieves the optimal DoF $K \gamma + \alpha = 75$
(`SimResults.tex` lines 19–25, 41). -/
theorem simUniformEta_properties :
    (∑ p : Fin 4, simUniformEta p = 100) ∧
      avgProfileLength simUniformEta = 25 ∧
      profileStdDev simUniformEta = 0 ∧
      achievableDoF 1 50 simUniformEta 25 = 75 ∧
      optimalUniformDoF 1 50 simUniformEta = 75 := by
  have hsum : ∑ p : Fin 4, simUniformEta p = 100 := by decide
  have havg : avgProfileLength simUniformEta = 25 := by
    rw [avgProfileLength_def, Fin.sum_univ_four]
    dsimp [simUniformEta]
    norm_num
  have hvar : profileVariance simUniformEta = 0 := by
    rw [profileVariance_def, havg, Fin.sum_univ_four]
    dsimp [simUniformEta]
    norm_num
  have hstd : profileStdDev simUniformEta = 0 := by
    rw [profileStdDev_def, hvar, Real.sqrt_zero]
  have hJM : ccSubpackets 1 50 simUniformEta 25 = 22500 := by decide
  have hJU : ucSubpackets 1 50 simUniformEta 25 = 0 := by decide
  have hTM : ccTransmissions 4 1 25 = 300 := by decide
  have hTU : ucTransmissions 1 50 simUniformEta 25 = 0 := by decide
  have hdof : achievableDoF 1 50 simUniformEta 25 = 75 := by
    rw [achievableDoF_def, hJM, hJU, hTM, hTU]
    norm_num
  have hopt : optimalUniformDoF 1 50 simUniformEta = 75 := by
    rw [optimalUniformDoF_def, cacheRatio_def, Fin.sum_univ_four]
    dsimp [simUniformEta]
    norm_num
  exact ⟨hsum, havg, hstd, hdof, hopt⟩

/-- For the extreme-skew Section IV benchmark $\eta = (100, 0, 0, 0)$ ($\sigma^2 = 1875 > 30^2$),
serving nearly all users in the UC step ($\hat{\eta} = 1$, $\mathrm{DoF} = 340 / 7 \approx 48.57$)
strictly outperforms full multicasting at $\hat{\eta} = \max_p \eta_p = 100$
($\mathrm{DoF} = 75 / 2 = 37.5$), because full multicasting requires adding $300$ phantom users
(`SimResults.tex` lines 27–28). -/
theorem simExtremeSkewEta_uc_beats_fullMulticast :
    (∑ p : Fin 4, simExtremeSkewEta p = 100) ∧
      profileVariance simExtremeSkewEta = 1875 ∧
      achievableDoF 1 50 simExtremeSkewEta 100 = 75 / 2 ∧
      achievableDoF 1 50 simExtremeSkewEta 1 = 340 / 7 ∧
      achievableDoF 1 50 simExtremeSkewEta 100 < achievableDoF 1 50 simExtremeSkewEta 1 := by
  have hsum : ∑ p : Fin 4, simExtremeSkewEta p = 100 := by decide
  have havg : avgProfileLength simExtremeSkewEta = 25 := by
    rw [avgProfileLength_def, Fin.sum_univ_four]
    dsimp [simExtremeSkewEta]
    norm_num
  have hvar : profileVariance simExtremeSkewEta = 1875 := by
    rw [profileVariance_def, havg, Fin.sum_univ_four]
    dsimp [simExtremeSkewEta]
    norm_num
  have hJM100 : ccSubpackets 1 50 simExtremeSkewEta 100 = 45000 := by decide
  have hJU100 : ucSubpackets 1 50 simExtremeSkewEta 100 = 0 := by decide
  have hTM100 : ccTransmissions 4 1 100 = 1200 := by decide
  have hTU100 : ucTransmissions 1 50 simExtremeSkewEta 100 = 0 := by decide
  have hdof100 : achievableDoF 1 50 simExtremeSkewEta 100 = 75 / 2 := by
    rw [achievableDoF_def, hJM100, hJU100, hTM100, hTU100]
    norm_num
  have hJM1 : ccSubpackets 1 50 simExtremeSkewEta 1 = 153 := by decide
  have hJU1 : ucSubpackets 1 50 simExtremeSkewEta 1 = 15147 := by decide
  have hTM1 : ccTransmissions 4 1 1 = 12 := by decide
  have hTU1 : ucTransmissions 1 50 simExtremeSkewEta 1 = 303 := by decide
  have hdof1 : achievableDoF 1 50 simExtremeSkewEta 1 = 340 / 7 := by
    rw [achievableDoF_def, hJM1, hJU1, hTM1, hTU1]
    norm_num
  refine ⟨hsum, hvar, hdof100, hdof1, ?_⟩
  rw [hdof100, hdof1]
  norm_num

/-- For the moderate-skew Section IV benchmark $\eta = (40, 40, 10, 10)$ ($\sigma = 15$), the
achievable DoF is a non-monotonic function of $\hat{\eta}$: it decreases from
$\mathrm{DoF}(\hat{\eta} = 10) = 375 / 7 \approx 53.57$ to $\mathrm{DoF}(\hat{\eta} = 30) = 40$
and then increases to $\mathrm{DoF}(\hat{\eta} = 40) = 225 / 4 = 56.25$ (`SimResults.tex` line 30).
-/
theorem simModerateEta_nonmonotonic :
    (∑ p : Fin 4, simModerateEta p = 100) ∧
      profileStdDev simModerateEta = 15 ∧
      achievableDoF 1 50 simModerateEta 10 = 375 / 7 ∧
      achievableDoF 1 50 simModerateEta 30 = 40 ∧
      achievableDoF 1 50 simModerateEta 40 = 225 / 4 ∧
      achievableDoF 1 50 simModerateEta 30 < achievableDoF 1 50 simModerateEta 10 ∧
      achievableDoF 1 50 simModerateEta 30 < achievableDoF 1 50 simModerateEta 40 := by
  have hsum : ∑ p : Fin 4, simModerateEta p = 100 := by decide
  have havg : avgProfileLength simModerateEta = 25 := by
    rw [avgProfileLength_def, Fin.sum_univ_four]
    dsimp [simModerateEta]
    norm_num
  have hvar : profileVariance simModerateEta = 225 := by
    rw [profileVariance_def, havg, Fin.sum_univ_four]
    dsimp [simModerateEta]
    norm_num
  have hstd : profileStdDev simModerateEta = 15 := by
    rw [profileStdDev_def, hvar]
    have h15 : (225 : ℝ) = 15 ^ 2 := by norm_num
    rw [h15, Real.sqrt_sq (by norm_num)]
  have hJM10 : ccSubpackets 1 50 simModerateEta 10 = 7200 := by decide
  have hJU10 : ucSubpackets 1 50 simModerateEta 10 = 10800 := by decide
  have hTM10 : ccTransmissions 4 1 10 = 120 := by decide
  have hTU10 : ucTransmissions 1 50 simModerateEta 10 = 216 := by decide
  have hdof10 : achievableDoF 1 50 simModerateEta 10 = 375 / 7 := by
    rw [achievableDoF_def, hJM10, hJU10, hTM10, hTU10]
    norm_num
  have hJM30 : ccSubpackets 1 50 simModerateEta 30 = 19200 := by decide
  have hJU30 : ucSubpackets 1 50 simModerateEta 30 = 4800 := by decide
  have hTM30 : ccTransmissions 4 1 30 = 360 := by decide
  have hTU30 : ucTransmissions 1 50 simModerateEta 30 = 240 := by decide
  have hdof30 : achievableDoF 1 50 simModerateEta 30 = 40 := by
    rw [achievableDoF_def, hJM30, hJU30, hTM30, hTU30]
    norm_num
  have hJM40 : ccSubpackets 1 50 simModerateEta 40 = 27000 := by decide
  have hJU40 : ucSubpackets 1 50 simModerateEta 40 = 0 := by decide
  have hTM40 : ccTransmissions 4 1 40 = 480 := by decide
  have hTU40 : ucTransmissions 1 50 simModerateEta 40 = 0 := by decide
  have hdof40 : achievableDoF 1 50 simModerateEta 40 = 225 / 4 := by
    rw [achievableDoF_def, hJM40, hJU40, hTM40, hTU40]
    norm_num
  refine ⟨hsum, hstd, hdof10, hdof30, hdof40, ?_, ?_⟩
  · rw [hdof30, hdof10]
    norm_num
  · rw [hdof30, hdof40]
    norm_num

/-- For the Section IV distribution $\eta = (70, 10, 10, 10)$, choosing the interior unifying
profile length $\hat{\eta} = 10$ ($\mathrm{DoF} = 375 / 7 \approx 53.57$), which serves $K_M = 40$
users via CC without phantom users and $K_U = 60$ users via UC, strictly outperforms both near-pure
UC delivery at $\hat{\eta} = 1$ ($\mathrm{DoF} = 50$) and full multicasting at
$\hat{\eta} = \max_p \eta_p = 70$ ($\mathrm{DoF} = 300 / 7 \approx 42.86$) (`SimResults.tex`
lines 30, 41–48). -/
theorem simInteriorTradeoffEta_interior_max :
    (∑ p : Fin 4, simInteriorTradeoffEta p = 100) ∧
      achievableDoF 1 50 simInteriorTradeoffEta 1 = 50 ∧
      achievableDoF 1 50 simInteriorTradeoffEta 10 = 375 / 7 ∧
      achievableDoF 1 50 simInteriorTradeoffEta 70 = 300 / 7 ∧
      achievableDoF 1 50 simInteriorTradeoffEta 1 <
        achievableDoF 1 50 simInteriorTradeoffEta 10 ∧
      achievableDoF 1 50 simInteriorTradeoffEta 70 <
        achievableDoF 1 50 simInteriorTradeoffEta 10 := by
  have hsum : ∑ p : Fin 4, simInteriorTradeoffEta p = 100 := by decide
  have hJM1 : ccSubpackets 1 50 simInteriorTradeoffEta 1 = 612 := by decide
  have hJU1 : ucSubpackets 1 50 simInteriorTradeoffEta 1 = 14688 := by decide
  have hTM1 : ccTransmissions 4 1 1 = 12 := by decide
  have hTU1 : ucTransmissions 1 50 simInteriorTradeoffEta 1 = 294 := by decide
  have hdof1 : achievableDoF 1 50 simInteriorTradeoffEta 1 = 50 := by
    rw [achievableDoF_def, hJM1, hJU1, hTM1, hTU1]
    norm_num
  have hJM10 : ccSubpackets 1 50 simInteriorTradeoffEta 10 = 7200 := by decide
  have hJU10 : ucSubpackets 1 50 simInteriorTradeoffEta 10 = 10800 := by decide
  have hTM10 : ccTransmissions 4 1 10 = 120 := by decide
  have hTU10 : ucTransmissions 1 50 simInteriorTradeoffEta 10 = 216 := by decide
  have hdof10 : achievableDoF 1 50 simInteriorTradeoffEta 10 = 375 / 7 := by
    rw [achievableDoF_def, hJM10, hJU10, hTM10, hTU10]
    norm_num
  have hJM70 : ccSubpackets 1 50 simInteriorTradeoffEta 70 = 36000 := by decide
  have hJU70 : ucSubpackets 1 50 simInteriorTradeoffEta 70 = 0 := by decide
  have hTM70 : ccTransmissions 4 1 70 = 840 := by decide
  have hTU70 : ucTransmissions 1 50 simInteriorTradeoffEta 70 = 0 := by decide
  have hdof70 : achievableDoF 1 50 simInteriorTradeoffEta 70 = 300 / 7 := by
    rw [achievableDoF_def, hJM70, hJU70, hTM70, hTU70]
    norm_num
  refine ⟨hsum, hdof1, hdof10, hdof70, ?_, ?_⟩
  · rw [hdof1, hdof10]
    norm_num
  · rw [hdof70, hdof10]
    norm_num

end Papers.arxiv_2203_12295

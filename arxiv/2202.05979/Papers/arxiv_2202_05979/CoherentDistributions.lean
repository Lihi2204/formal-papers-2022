module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Long Kong, Steven Kisseleff, Symeon
   Chatzinotas, Björn Ottersten, Melike Erol-Kantarci, "On the Impacts of Phase Shifting Design
   and Eavesdropping Uncertainty on Secrecy Metrics of RIS-aided Systems", arXiv:2202.05979
   (v1), https://arxiv.org/abs/2202.05979. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.MeijerG.ErdelyiKober
public import Papers.arxiv_2202_05979.SystemModel
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Imperfect Coherent Phase-Shifting SNR Distributions

This module formalizes Bob's and Eve's SNR probability density functions (PDFs), cumulative
distribution functions (CDFs), and complementary CDF (CCDF) under imperfect coherent phase
shifting from Long Kong, Steven Kisseleff, Symeon Chatzinotas, Björn Ottersten, and Melike
Erol-Kantarci, *"On the Impacts of Phase Shifting Design and Eavesdropping Uncertainty on Secrecy
Metrics of RIS-aided Systems"*, `arXiv:2202.05979v1`. All results in this module are proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2202_05979.ccdfBobCoherent`, `Papers.arxiv_2202_05979.cdfBobCoherent`,
  `Papers.arxiv_2202_05979.pdfBobCoherent`: Bob's imperfect-coherent-phase SNR CCDF
  $\bar{F}_B^C(\gamma)$, CDF $F_B^C(\gamma)$, and PDF $f_B^C(\gamma)$ in terms of `Real.besselK`,
  together with Meijer $G$-function identities `ccdfBobCoherent_eq_meijerG`,
  `cdfBobCoherent_eq_meijerG`, and `pdfBobCoherent_eq_meijerG`, derivative, monotonicity, boundary
  limits, integrability, normalization `integral_Ioi_pdfBobCoherent`, and tail integral
  `integral_Ioi_pdfBobCoherent_from`.
* `Papers.arxiv_2202_05979.pdfBobCoherentPaperG`,
  `Papers.arxiv_2202_05979.pdfBobCoherentPaperG_eq_four_mul`,
  `Papers.arxiv_2202_05979.pdfBobCoherent_ne_pdfBobCoherentPaperG`,
  `Papers.arxiv_2202_05979.sectionIV_pdfBobCoherent_ne_paperG`: Disproof of the unscaled
  Meijer $G$-function formula printed on the second line of Bob's coherent SNR PDF and concrete
  witness on `sectionIVChannel`.
* `Papers.arxiv_2202_05979.pdfEveCoherent`, `Papers.arxiv_2202_05979.cdfEveCoherent`: Eve's
  imperfect-coherent-phase SNR PDF $f_E^C(\gamma)$ and CDF $F_E^C(\gamma)$ in terms of
  `Real.meijerG`, together with marginal integral derivation `prop_pdfEveCoherent_eq_integral`,
  CDF-as-integral proof `prop_cdfEveCoherent_eq_integral`, positivity, continuity, derivative
  relation `hasDerivAt_cdfEveCoherent`, integrability `integrableOn_pdfEveCoherent`, normalization
  `integral_Ioi_pdfEveCoherent`, and range bounds `cdfEveCoherent_nonneg` and
  `cdfEveCoherent_le_one`.

## Source correspondence

* Section II.B, Eq. (2): `ccdfBobCoherent`, `cdfBobCoherent`,
  `ccdfBobCoherent_eq_meijerG`, `cdfBobCoherent_eq_meijerG`.
* Section II.B, Eq. (3): `pdfBobCoherent`, `pdfBobCoherent_eq_meijerG`
  (repaired second line), `pdfBobCoherentPaperG`, `pdfBobCoherentPaperG_eq_four_mul`,
  `pdfBobCoherent_ne_pdfBobCoherentPaperG`, `sectionIV_pdfBobCoherent_ne_paperG`.
* Section II.B, Proposition 1, Eqs. (4)–(5):
  `pdfEveCoherent`, `cdfEveCoherent`, `prop_pdfEveCoherent_eq_integral`,
  `prop_cdfEveCoherent_eq_integral`, `pdfEveCoherent_pos`, `integrableOn_pdfEveCoherent`,
  `integral_Ioi_pdfEveCoherent`, `hasDerivAt_cdfEveCoherent`, `cdfEveCoherent_nonneg`,
  `cdfEveCoherent_le_one`.

## Formalization notes

* Section II.B, Eq. (3) (, second line): the paper omits the scaling factor
  $\frac{1}{4\bar{\gamma}_B}$ when converting the Bessel-$K$ formula for $f_B^C(\gamma)$ into a
  Meijer $G$-function, writing $\frac{1}{\Gamma(L)}
  G_{0,2}^{2,0}\!\left(\frac{\gamma}{4\bar{\gamma}_B}
  \middle| L - 1, 0\right)$ (`pdfBobCoherentPaperG`) in place of
  $\frac{1}{4\bar{\gamma}_B \Gamma(L)} G_{0,2}^{2,0}\!\left(\frac{\gamma}{4\bar{\gamma}_B}
  \middle| L - 1, 0\right)$ (`pdfBobCoherent_eq_meijerG`).
-/

public section

noncomputable section

open Filter MeasureTheory Set

open scoped Interval Real Topology

namespace Papers.arxiv_2202_05979

/-! ### Bob's imperfect coherent phase-shifting SNR distributions -/

/-- Bob's SNR complementary cumulative distribution function (CCDF) under imperfect coherent phase
shifting:
$$\bar{F}_B^C(\gamma) = \frac{2^{1 - L}}{\Gamma(L)}
  \left(\sqrt{\frac{\gamma}{\bar{\gamma}_B}}\right)^L
  K_L\!\left(\sqrt{\frac{\gamma}{\bar{\gamma}_B}}\right).$$ -/
def ccdfBobCoherent (L γBarB γ : ℝ) : ℝ :=
  ((2 : ℝ) ^ (1 - L) / Real.Gamma L) * (Real.sqrt (γ / γBarB)) ^ L *
    Real.besselK L (Real.sqrt (γ / γBarB))

theorem ccdfBobCoherent_def (L γBarB γ : ℝ) :
    ccdfBobCoherent L γBarB γ =
      ((2 : ℝ) ^ (1 - L) / Real.Gamma L) * (Real.sqrt (γ / γBarB)) ^ L *
        Real.besselK L (Real.sqrt (γ / γBarB)) := by
  rfl

/-- Bob's SNR cumulative distribution function (CDF) $F_B^C(\gamma) = 1 - \bar{F}_B^C(\gamma)$
under imperfect coherent phase shifting. -/
def cdfBobCoherent (L γBarB γ : ℝ) : ℝ :=
  1 - ccdfBobCoherent L γBarB γ

theorem cdfBobCoherent_def (L γBarB γ : ℝ) :
    cdfBobCoherent L γBarB γ = 1 - ccdfBobCoherent L γBarB γ := by
  rfl

/-- Bob's SNR probability density function (PDF) under imperfect coherent phase shifting:
$$f_B^C(\gamma) = \frac{1}{2^L \bar{\gamma}_B \Gamma(L)}
  \left(\sqrt{\frac{\gamma}{\bar{\gamma}_B}}\right)^{L - 1}
  K_{L - 1}\!\left(\sqrt{\frac{\gamma}{\bar{\gamma}_B}}\right).$$ -/
def pdfBobCoherent (L γBarB γ : ℝ) : ℝ :=
  (1 / ((2 : ℝ) ^ L * γBarB * Real.Gamma L)) * (Real.sqrt (γ / γBarB)) ^ (L - 1) *
    Real.besselK (L - 1) (Real.sqrt (γ / γBarB))

theorem pdfBobCoherent_def (L γBarB γ : ℝ) :
    pdfBobCoherent L γBarB γ =
      (1 / ((2 : ℝ) ^ L * γBarB * Real.Gamma L)) * (Real.sqrt (γ / γBarB)) ^ (L - 1) *
        Real.besselK (L - 1) (Real.sqrt (γ / γBarB)) := by
  rfl

/-- Helper identity converting $2 \sqrt{\gamma / (4 \bar{\gamma}_B)}$ to
$\sqrt{\gamma / \bar{\gamma}_B}$ for $\bar{\gamma}_B > 0$ and $\gamma > 0$. -/
private lemma two_mul_sqrt_div_four {γBarB γ : ℝ} (hB : 0 < γBarB) (hγ : 0 < γ) :
    2 * Real.sqrt (γ / (4 * γBarB)) = Real.sqrt (γ / γBarB) := by
  have h1 : γ / (4 * γBarB) = (γ / γBarB) / 4 := by ring
  rw [h1, Real.sqrt_div (div_pos hγ hB).le, show (4 : ℝ) = 2 ^ 2 by norm_num,
    Real.sqrt_sq two_pos.le]
  ring

/-- Helper identity converting $(\gamma / (4 \bar{\gamma}_B))^{\nu / 2}$ to
$2^{-\nu} (\sqrt{\gamma / \bar{\gamma}_B})^\nu$ for $\bar{\gamma}_B > 0$ and $\gamma > 0$. -/
private lemma div_four_rpow_half {ν γBarB γ : ℝ} (hB : 0 < γBarB) (hγ : 0 < γ) :
    (γ / (4 * γBarB)) ^ (ν / 2) = (2 : ℝ) ^ (-ν) * (Real.sqrt (γ / γBarB)) ^ ν := by
  have hq : 0 < γ / γBarB := div_pos hγ hB
  have h1 : γ / (4 * γBarB) = (4 : ℝ)⁻¹ * (γ / γBarB) := by ring
  rw [h1, Real.mul_rpow (by positivity) hq.le, Real.inv_rpow (by positivity),
    show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul two_pos.le,
    mul_div_cancel₀ _ two_ne_zero, ← Real.rpow_neg two_pos.le,
    Real.sqrt_eq_rpow, ← Real.rpow_mul hq.le, mul_comm (1 / 2 : ℝ), mul_one_div]

/-- Meijer $G$-function representation of Bob's coherent-phase SNR CCDF:
$$\bar{F}_B^C(\gamma) = \frac{1}{\Gamma(L)}
  G_{0,2}^{2,0}\!\left(\frac{\gamma}{4\bar{\gamma}_B} \;\middle|\; L, 0\right)$$
for $\bar{\gamma}_B > 0$ and $\gamma > 0$. -/
theorem ccdfBobCoherent_eq_meijerG {L γBarB γ : ℝ} (hB : 0 < γBarB) (hγ : 0 < γ) :
    ccdfBobCoherent L γBarB γ =
      (1 / Real.Gamma L) * Real.meijerG 2 0 ![] ![L, 0] (γ / (4 * γBarB)) := by
  have hz : 0 < γ / (4 * γBarB) := by positivity
  rw [Real.meijerG_zero_two_eq_besselK L 0 hz, add_zero, sub_zero,
    two_mul_sqrt_div_four hB hγ, div_four_rpow_half hB hγ, ccdfBobCoherent_def]
  have h2 : (2 : ℝ) * (2 : ℝ) ^ (-L) = (2 : ℝ) ^ (1 - L) := by
    rw [sub_eq_add_neg, Real.rpow_add two_pos, Real.rpow_one]
  calc
    ((2 : ℝ) ^ (1 - L) / Real.Gamma L) * (Real.sqrt (γ / γBarB)) ^ L *
        Real.besselK L (Real.sqrt (γ / γBarB))
      = (1 / Real.Gamma L) * ((2 : ℝ) ^ (1 - L) * (Real.sqrt (γ / γBarB)) ^ L *
          Real.besselK L (Real.sqrt (γ / γBarB))) := by ring
    _ = (1 / Real.Gamma L) * (2 * ((2 : ℝ) ^ (-L) * (Real.sqrt (γ / γBarB)) ^ L) *
          Real.besselK L (Real.sqrt (γ / γBarB))) := by
        rw [← h2]
        ring

/-- Meijer $G$-function representation of Bob's coherent-phase SNR CDF:
$$F_B^C(\gamma) = 1 - \frac{1}{\Gamma(L)}
  G_{0,2}^{2,0}\!\left(\frac{\gamma}{4\bar{\gamma}_B} \;\middle|\; L, 0\right)$$
for $\bar{\gamma}_B > 0$ and $\gamma > 0$. -/
theorem cdfBobCoherent_eq_meijerG {L γBarB γ : ℝ} (hB : 0 < γBarB) (hγ : 0 < γ) :
    cdfBobCoherent L γBarB γ =
      1 - (1 / Real.Gamma L) * Real.meijerG 2 0 ![] ![L, 0] (γ / (4 * γBarB)) := by
  rw [cdfBobCoherent_def, ccdfBobCoherent_eq_meijerG hB hγ]

/-- Repaired Meijer $G$-function representation of Bob's coherent-phase SNR PDF:
$$f_B^C(\gamma) = \frac{1}{4\bar{\gamma}_B \Gamma(L)}
  G_{0,2}^{2,0}\!\left(\frac{\gamma}{4\bar{\gamma}_B} \;\middle|\; L - 1, 0\right)$$
for $\bar{\gamma}_B > 0$ and $\gamma > 0$. -/
theorem pdfBobCoherent_eq_meijerG {L γBarB γ : ℝ} (hB : 0 < γBarB) (hγ : 0 < γ) :
    pdfBobCoherent L γBarB γ =
      (1 / (4 * γBarB * Real.Gamma L)) * Real.meijerG 2 0 ![] ![L - 1, 0] (γ / (4 * γBarB)) := by
  have hz : 0 < γ / (4 * γBarB) := by positivity
  rw [Real.meijerG_zero_two_eq_besselK (L - 1) 0 hz, add_zero, sub_zero,
    two_mul_sqrt_div_four hB hγ, div_four_rpow_half hB hγ, pdfBobCoherent_def]
  have h2 : (2 : ℝ) * (2 : ℝ) ^ (-(L - 1)) / 4 = ((2 : ℝ) ^ L)⁻¹ := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [div_eq_mul_inv, h4, ← Real.rpow_neg two_pos.le]
    nth_rw 1 [← Real.rpow_one (2 : ℝ)]
    rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos,
      show (1 : ℝ) + -(L - 1) + -(2 : ℝ) = -L by ring, Real.rpow_neg two_pos.le]
  calc
    (1 / ((2 : ℝ) ^ L * γBarB * Real.Gamma L)) * (Real.sqrt (γ / γBarB)) ^ (L - 1) *
        Real.besselK (L - 1) (Real.sqrt (γ / γBarB))
      = (((2 : ℝ) ^ L)⁻¹ * (1 / (γBarB * Real.Gamma L))) *
          (Real.sqrt (γ / γBarB)) ^ (L - 1) *
          Real.besselK (L - 1) (Real.sqrt (γ / γBarB)) := by
        rw [inv_eq_one_div, one_div_mul_one_div]
        ring
    _ = (((2 : ℝ) * (2 : ℝ) ^ (-(L - 1)) / 4) * (1 / (γBarB * Real.Gamma L))) *
          (Real.sqrt (γ / γBarB)) ^ (L - 1) *
          Real.besselK (L - 1) (Real.sqrt (γ / γBarB)) := by
        rw [h2]
    _ = (1 / (4 * γBarB * Real.Gamma L)) *
          (2 * ((2 : ℝ) ^ (-(L - 1)) * (Real.sqrt (γ / γBarB)) ^ (L - 1)) *
            Real.besselK (L - 1) (Real.sqrt (γ / γBarB))) := by
        ring

/-! ### Disproof of the unscaled Meijer $G$-function formula for Bob's coherent PDF -/

/-- The unscaled Meijer $G$-function expression printed on the second line of Bob's coherent SNR
PDF, missing the factor $\frac{1}{4\bar{\gamma}_B}$. -/
def pdfBobCoherentPaperG (L γBarB γ : ℝ) : ℝ :=
  (1 / Real.Gamma L) * Real.meijerG 2 0 ![] ![L - 1, 0] (γ / (4 * γBarB))

theorem pdfBobCoherentPaperG_def (L γBarB γ : ℝ) :
    pdfBobCoherentPaperG L γBarB γ =
      (1 / Real.Gamma L) * Real.meijerG 2 0 ![] ![L - 1, 0] (γ / (4 * γBarB)) := by
  rfl

/-- For $\bar{\gamma}_B > 0$ and $\gamma > 0$, the unscaled Meijer $G$-function formula differs
from the true PDF `pdfBobCoherent` by the constant multiplicative factor $4\bar{\gamma}_B$. -/
theorem pdfBobCoherentPaperG_eq_four_mul {L γBarB γ : ℝ} (hB : 0 < γBarB) (hγ : 0 < γ) :
    pdfBobCoherentPaperG L γBarB γ = (4 * γBarB) * pdfBobCoherent L γBarB γ := by
  rw [pdfBobCoherent_eq_meijerG hB hγ, pdfBobCoherentPaperG_def]
  have h4B : 4 * γBarB ≠ 0 := by positivity
  calc
    (1 / Real.Gamma L) * Real.meijerG 2 0 ![] ![L - 1, 0] (γ / (4 * γBarB))
      = ((4 * γBarB) * (1 / (4 * γBarB))) *
          ((1 / Real.Gamma L) * Real.meijerG 2 0 ![] ![L - 1, 0] (γ / (4 * γBarB))) := by
        rw [mul_one_div_cancel h4B, one_mul]
    _ = (4 * γBarB) *
          ((1 / (4 * γBarB * Real.Gamma L)) *
            Real.meijerG 2 0 ![] ![L - 1, 0] (γ / (4 * γBarB))) := by
        simp only [div_eq_mul_inv, mul_inv]
        ring

/-! ### Analytical distribution properties of Bob's coherent SNR -/

/-- Bob's coherent-phase SNR CCDF $\bar{F}_B^C(\gamma)$ is strictly positive for $L > 0$,
$\bar{\gamma}_B > 0$, and $\gamma > 0$. -/
theorem ccdfBobCoherent_pos {L γBarB γ : ℝ} (hL : 0 < L) (hB : 0 < γBarB) (hγ : 0 < γ) :
    0 < ccdfBobCoherent L γBarB γ := by
  rw [ccdfBobCoherent_eq_meijerG hB hγ]
  exact mul_pos (div_pos one_pos (Real.Gamma_pos_of_pos hL))
    (Real.meijerG_zero_two_pos L 0 (by positivity))

/-- Bob's coherent-phase SNR PDF $f_B^C(\gamma)$ is strictly positive for $L > 0$,
$\bar{\gamma}_B > 0$, and $\gamma > 0$. -/
theorem pdfBobCoherent_pos {L γBarB γ : ℝ} (hL : 0 < L) (hB : 0 < γBarB) (hγ : 0 < γ) :
    0 < pdfBobCoherent L γBarB γ := by
  rw [pdfBobCoherent_eq_meijerG hB hγ]
  have hΓ : 0 < Real.Gamma L := Real.Gamma_pos_of_pos hL
  exact mul_pos (by positivity) (Real.meijerG_zero_two_pos (L - 1) 0 (by positivity))

/-- Bob's coherent-phase SNR PDF $f_B^C(\gamma)$ is nonnegative for $L > 0$,
$\bar{\gamma}_B > 0$, and $\gamma > 0$. -/
theorem pdfBobCoherent_nonneg {L γBarB γ : ℝ} (hL : 0 < L) (hB : 0 < γBarB) (hγ : 0 < γ) :
    0 ≤ pdfBobCoherent L γBarB γ :=
  (pdfBobCoherent_pos hL hB hγ).le

/-- Whenever $L > 0$, $\bar{\gamma}_B > 0$, $4\bar{\gamma}_B \ne 1$, and $\gamma > 0$, the
unscaled Meijer $G$-function formula disagrees with Bob's coherent-phase SNR PDF. -/
theorem pdfBobCoherent_ne_pdfBobCoherentPaperG {L γBarB γ : ℝ} (hL : 0 < L) (hB : 0 < γBarB)
    (hB4 : 4 * γBarB ≠ 1) (hγ : 0 < γ) :
    pdfBobCoherent L γBarB γ ≠ pdfBobCoherentPaperG L γBarB γ := by
  intro heq
  rw [pdfBobCoherentPaperG_eq_four_mul hB hγ] at heq
  have hpos : 0 < pdfBobCoherent L γBarB γ := pdfBobCoherent_pos hL hB hγ
  have h1 : 1 * pdfBobCoherent L γBarB γ = (4 * γBarB) * pdfBobCoherent L γBarB γ := by
    rwa [one_mul]
  exact hB4 (mul_right_cancel₀ hpos.ne' h1).symm

/-- Concrete counterexample witnessing the discrepancy between `pdfBobCoherent` and
`pdfBobCoherentPaperG` on the benchmark channel `sectionIVChannel` with $\bar{\gamma}_B = 1$
and $\gamma = 4$. -/
theorem sectionIV_pdfBobCoherent_ne_paperG :
    pdfBobCoherent (sectionIVChannel.numElements : ℝ) 1 4 ≠
      pdfBobCoherentPaperG (sectionIVChannel.numElements : ℝ) 1 4 := by
  have hpos := sectionIVChannel_positive
  rw [RISWiretapChannel.positive_iff] at hpos
  have hL : (0 : ℝ) < (sectionIVChannel.numElements : ℝ) := by
    exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hpos.2.2.2.2.2.2.2)
  exact pdfBobCoherent_ne_pdfBobCoherentPaperG hL one_pos (by norm_num) (by norm_num)

/-- Bob's coherent-phase SNR PDF $f_B^C$ is continuous on $(0, \infty)$ for $\bar{\gamma}_B > 0$. -/
theorem continuousOn_pdfBobCoherent {L γBarB : ℝ} (hB : 0 < γBarB) :
    ContinuousOn (pdfBobCoherent L γBarB) (Ioi (0 : ℝ)) := by
  have hcont : ContinuousOn
      (fun γ : ℝ ↦ (1 / (4 * γBarB * Real.Gamma L)) *
        Real.meijerG 2 0 ![] ![L - 1, 0] (γ / (4 * γBarB))) (Ioi (0 : ℝ)) := by
    refine continuousOn_const.mul ((Real.continuousOn_meijerG_zero_two (L - 1) 0).comp
      (continuous_id.div_const (4 * γBarB)).continuousOn fun γ hγ ↦ ?_)
    exact div_pos hγ (by positivity)
  exact hcont.congr fun γ hγ ↦ pdfBobCoherent_eq_meijerG hB hγ

/-- The derivative of Bob's coherent-phase SNR CCDF $\bar{F}_B^C(\gamma)$ at any $\gamma > 0$
equals $-f_B^C(\gamma)$. -/
theorem hasDerivAt_ccdfBobCoherent {L γBarB γ : ℝ} (hB : 0 < γBarB) (hγ : 0 < γ) :
    HasDerivAt (ccdfBobCoherent L γBarB) (-pdfBobCoherent L γBarB γ) γ := by
  have hz : 0 < γ / (4 * γBarB) := by positivity
  have hlin : HasDerivAt (fun x : ℝ ↦ x / (4 * γBarB)) (1 / (4 * γBarB)) γ :=
    (hasDerivAt_id γ).div_const (4 * γBarB)
  have hG : HasDerivAt (fun x : ℝ ↦ Real.meijerG 2 0 ![] ![L, 0] (x / (4 * γBarB)))
      (-Real.meijerG 2 0 ![] ![L - 1, 0] (γ / (4 * γBarB)) * (1 / (4 * γBarB))) γ :=
    (Real.hasDerivAt_meijerG_zero_two_zero L hz).comp γ hlin
  have hmain : HasDerivAt
      (fun x : ℝ ↦ (1 / Real.Gamma L) * Real.meijerG 2 0 ![] ![L, 0] (x / (4 * γBarB)))
      (-pdfBobCoherent L γBarB γ) γ := by
    convert hG.const_mul (1 / Real.Gamma L) using 1
    rw [pdfBobCoherent_eq_meijerG hB hγ]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  refine hmain.congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds hγ] with x hx
  exact ccdfBobCoherent_eq_meijerG hB hx

/-- The derivative of Bob's coherent-phase SNR CDF $F_B^C(\gamma)$ at any $\gamma > 0$ equals
Bob's PDF $f_B^C(\gamma)$. -/
theorem hasDerivAt_cdfBobCoherent {L γBarB γ : ℝ} (hB : 0 < γBarB) (hγ : 0 < γ) :
    HasDerivAt (cdfBobCoherent L γBarB) (pdfBobCoherent L γBarB γ) γ := by
  have hfn : cdfBobCoherent L γBarB = fun x ↦ 1 - ccdfBobCoherent L γBarB x :=
    funext (cdfBobCoherent_def L γBarB)
  rw [hfn]
  have h := (hasDerivAt_ccdfBobCoherent (L := L) hB hγ).const_sub (1 : ℝ)
  rwa [neg_neg] at h

/-- As $\gamma \to 0^+$, Bob's coherent-phase SNR CCDF $\bar{F}_B^C(\gamma)$ converges to $1$. -/
theorem tendsto_ccdfBobCoherent_nhdsGT_zero {L γBarB : ℝ} (hL : 0 < L) (hB : 0 < γBarB) :
    Tendsto (ccdfBobCoherent L γBarB) (𝓝[>] 0) (𝓝 1) := by
  have hEq : (fun γ : ℝ ↦ (1 / Real.Gamma L) *
        Real.meijerG 2 0 ![] ![L, 0] (γ / (4 * γBarB))) =ᶠ[𝓝[>] 0] ccdfBobCoherent L γBarB := by
    filter_upwards [self_mem_nhdsWithin] with γ hγ
    exact (ccdfBobCoherent_eq_meijerG hB hγ).symm
  refine Tendsto.congr' hEq ?_
  have hdiv : Tendsto (fun γ : ℝ ↦ γ / (4 * γBarB)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Continuous (fun γ : ℝ ↦ γ / (4 * γBarB)) := continuous_id.div_const _
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with γ hγ
      exact div_pos hγ (by positivity)
  have hlim := ((Real.tendsto_meijerG_zero_two_zero_nhdsGT_zero hL).comp hdiv).const_mul
    (1 / Real.Gamma L)
  have hΓ : Real.Gamma L ≠ 0 := (Real.Gamma_pos_of_pos hL).ne'
  simpa [one_div, inv_mul_cancel₀ hΓ] using hlim

/-- As $\gamma \to +\infty$, Bob's coherent-phase SNR CCDF $\bar{F}_B^C(\gamma)$ converges to
$0$. -/
theorem tendsto_ccdfBobCoherent_atTop {L γBarB : ℝ} (hB : 0 < γBarB) :
    Tendsto (ccdfBobCoherent L γBarB) atTop (𝓝 0) := by
  have hEq : (fun γ : ℝ ↦ (1 / Real.Gamma L) *
        Real.meijerG 2 0 ![] ![L, 0] (γ / (4 * γBarB))) =ᶠ[atTop] ccdfBobCoherent L γBarB := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with γ hγ
    exact (ccdfBobCoherent_eq_meijerG hB hγ).symm
  refine Tendsto.congr' hEq ?_
  have hdiv : Tendsto (fun γ : ℝ ↦ γ / (4 * γBarB)) atTop atTop :=
    tendsto_id.atTop_div_const (by positivity)
  simpa using ((Real.tendsto_meijerG_zero_two_atTop L 0).comp hdiv).const_mul (1 / Real.Gamma L)

/-- As $\gamma \to 0^+$, Bob's coherent-phase SNR CDF $F_B^C(\gamma)$ converges to $0$. -/
theorem tendsto_cdfBobCoherent_nhdsGT_zero {L γBarB : ℝ} (hL : 0 < L) (hB : 0 < γBarB) :
    Tendsto (cdfBobCoherent L γBarB) (𝓝[>] 0) (𝓝 0) := by
  have hfn : cdfBobCoherent L γBarB = fun x ↦ 1 - ccdfBobCoherent L γBarB x :=
    funext (cdfBobCoherent_def L γBarB)
  rw [hfn]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_ccdfBobCoherent_nhdsGT_zero hL hB)

/-- As $\gamma \to +\infty$, Bob's coherent-phase SNR CDF $F_B^C(\gamma)$ converges to $1$. -/
theorem tendsto_cdfBobCoherent_atTop {L γBarB : ℝ} (hB : 0 < γBarB) :
    Tendsto (cdfBobCoherent L γBarB) atTop (𝓝 1) := by
  have hfn : cdfBobCoherent L γBarB = fun x ↦ 1 - ccdfBobCoherent L γBarB x :=
    funext (cdfBobCoherent_def L γBarB)
  rw [hfn]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_ccdfBobCoherent_atTop (L := L) hB)

/-- Bob's coherent-phase SNR CDF $F_B^C$ is strictly increasing on $(0, \infty)$ for $L > 0$ and
$\bar{\gamma}_B > 0$. -/
theorem strictMonoOn_cdfBobCoherent {L γBarB : ℝ} (hL : 0 < L) (hB : 0 < γBarB) :
    StrictMonoOn (cdfBobCoherent L γBarB) (Ioi (0 : ℝ)) := by
  intro x hx y hy hxy
  rw [cdfBobCoherent_eq_meijerG hB hx, cdfBobCoherent_eq_meijerG hB hy]
  have hanti : Real.meijerG 2 0 ![] ![L, 0] (y / (4 * γBarB)) <
      Real.meijerG 2 0 ![] ![L, 0] (x / (4 * γBarB)) :=
    Real.strictAntiOn_meijerG_zero_two_zero L (div_pos hx (by positivity))
      (div_pos hy (by positivity)) (div_lt_div_of_pos_right hxy (by positivity))
  have hΓ : 0 < 1 / Real.Gamma L := div_pos one_pos (Real.Gamma_pos_of_pos hL)
  linarith [mul_lt_mul_of_pos_left hanti hΓ]

/-- Bob's coherent-phase SNR CDF $F_B^C$ is monotone nondecreasing on $(0, \infty)$ for $L > 0$
and $\bar{\gamma}_B > 0$. -/
theorem monotoneOn_cdfBobCoherent {L γBarB : ℝ} (hL : 0 < L) (hB : 0 < γBarB) :
    MonotoneOn (cdfBobCoherent L γBarB) (Ioi (0 : ℝ)) :=
  (strictMonoOn_cdfBobCoherent hL hB).monotoneOn

/-- Bob's coherent-phase SNR CDF $F_B^C(\gamma)$ is nonnegative for $L > 0$,
$\bar{\gamma}_B > 0$, and $\gamma > 0$. -/
theorem cdfBobCoherent_nonneg {L γBarB γ : ℝ} (hL : 0 < L) (hB : 0 < γBarB) (hγ : 0 < γ) :
    0 ≤ cdfBobCoherent L γBarB γ := by
  refine le_of_tendsto (tendsto_cdfBobCoherent_nhdsGT_zero hL hB) ?_
  filter_upwards [Ioo_mem_nhdsGT hγ] with t ht
  exact monotoneOn_cdfBobCoherent hL hB ht.1 hγ ht.2.le

/-- Bob's coherent-phase SNR CCDF $\bar{F}_B^C(\gamma)$ is at most $1$ for $L > 0$,
$\bar{\gamma}_B > 0$, and $\gamma > 0$. -/
theorem ccdfBobCoherent_le_one {L γBarB γ : ℝ} (hL : 0 < L) (hB : 0 < γBarB) (hγ : 0 < γ) :
    ccdfBobCoherent L γBarB γ ≤ 1 := by
  have h := cdfBobCoherent_nonneg hL hB hγ
  rw [cdfBobCoherent_def] at h
  linarith

/-- Bob's coherent-phase SNR CDF $F_B^C(\gamma)$ is at most $1$ for $L > 0$,
$\bar{\gamma}_B > 0$, and $\gamma > 0$. -/
theorem cdfBobCoherent_le_one {L γBarB γ : ℝ} (hL : 0 < L) (hB : 0 < γBarB) (hγ : 0 < γ) :
    cdfBobCoherent L γBarB γ ≤ 1 := by
  rw [cdfBobCoherent_def]
  linarith [ccdfBobCoherent_pos hL hB hγ]

/-- Helper scaling invariance of `IntegrableOn` on `(0, ∞)` under positive multiplication. -/
private lemma integrableOn_Ioi_comp_mul_left {f : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hf : IntegrableOn f (Ioi (0 : ℝ))) :
    IntegrableOn (fun x : ℝ ↦ f (c * x)) (Ioi (0 : ℝ)) := by
  have himg : (fun x : ℝ ↦ c * x) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext u
    simp only [mem_image, mem_Ioi]
    refine ⟨fun ⟨x, hx, hu⟩ ↦ hu ▸ mul_pos hc hx,
      fun hu ↦ ⟨u / c, div_pos hu hc, mul_div_cancel₀ u hc.ne'⟩⟩
  rw [← himg] at hf
  have h1 := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun x _ ↦ ((hasDerivAt_id' x).const_mul c).congr_deriv (mul_one _) |>.hasDerivWithinAt)
    (fun _ _ _ _ h ↦ mul_left_cancel₀ hc.ne' h) f).mp hf
  have h2 : IntegrableOn (fun x : ℝ ↦ c⁻¹ * (|c| • f (c * x))) (Ioi (0 : ℝ)) :=
    h1.const_mul c⁻¹
  refine h2.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [smul_eq_mul, abs_of_pos hc, inv_mul_cancel_left₀ hc.ne']

/-- Bob's coherent-phase SNR PDF $f_B^C(\gamma)$ is integrable on $(0, \infty)$ for $L > 0$ and
$\bar{\gamma}_B > 0$. -/
theorem integrableOn_pdfBobCoherent {L γBarB : ℝ} (hL : 0 < L) (hB : 0 < γBarB) :
    IntegrableOn (pdfBobCoherent L γBarB) (Ioi (0 : ℝ)) := by
  have hsep : max (-(L - 1)) (-(0 : ℝ)) < 1 := by
    rw [max_lt_iff]
    constructor <;> linarith
  have hint0 : IntegrableOn (fun x : ℝ ↦ Real.meijerG 2 0 ![] ![L - 1, 0] x) (Ioi (0 : ℝ)) := by
    have h := Real.integrableOn_rpow_mul_meijerG_zero_two (b₀ := L - 1) (b₁ := 0) (s := 1) hsep
    refine h.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
    simp
  have hc : 0 < (4 * γBarB)⁻¹ := by positivity
  have hint_scale : IntegrableOn
      (fun γ : ℝ ↦ Real.meijerG 2 0 ![] ![L - 1, 0] (γ / (4 * γBarB))) (Ioi (0 : ℝ)) := by
    refine (integrableOn_Ioi_comp_mul_left hc hint0).congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
    simp [div_eq_mul_inv, mul_comm]
  have hmul : IntegrableOn
      (fun γ : ℝ ↦ (1 / (4 * γBarB * Real.Gamma L)) *
        Real.meijerG 2 0 ![] ![L - 1, 0] (γ / (4 * γBarB))) (Ioi (0 : ℝ)) :=
    hint_scale.const_mul (1 / (4 * γBarB * Real.Gamma L))
  refine hmul.congr_fun (fun γ hγ ↦ ?_) measurableSet_Ioi
  exact (pdfBobCoherent_eq_meijerG hB hγ).symm

/-- Bob's coherent-phase SNR PDF $f_B^C(\gamma)$ integrates to $1$ over $(0, \infty)$ for $L > 0$
and $\bar{\gamma}_B > 0$. -/
theorem integral_Ioi_pdfBobCoherent {L γBarB : ℝ} (hL : 0 < L) (hB : 0 < γBarB) :
    (∫ γ in Ioi (0 : ℝ), pdfBobCoherent L γBarB γ) = 1 := by
  have hsep : max (-(L - 1)) (-(0 : ℝ)) < 1 := by
    rw [max_lt_iff]
    constructor <;> linarith
  have hGint : (∫ x in Ioi (0 : ℝ), Real.meijerG 2 0 ![] ![L - 1, 0] x) = Real.Gamma L := by
    have h := Real.integral_rpow_mul_meijerG_zero_two (b₀ := L - 1) (b₁ := 0) (s := 1) hsep
    have hcongr : (∫ x in Ioi (0 : ℝ), x ^ ((1 : ℝ) - 1) * Real.meijerG 2 0 ![] ![L - 1, 0] x) =
        ∫ x in Ioi (0 : ℝ), Real.meijerG 2 0 ![] ![L - 1, 0] x := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      simp
    rw [hcongr] at h
    simpa [Real.Gamma_one] using h
  have hc : 0 < 4 * γBarB := by positivity
  have himg : (fun x : ℝ ↦ (4 * γBarB) * x) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext γ
    simp only [mem_image, mem_Ioi]
    refine ⟨fun ⟨x, hx, hEq⟩ ↦ hEq ▸ mul_pos hc hx, fun hγ ↦
      ⟨γ / (4 * γBarB), div_pos hγ hc, mul_div_cancel₀ γ hc.ne'⟩⟩
  have hEq : (∫ γ in Ioi (0 : ℝ), pdfBobCoherent L γBarB γ) =
      (1 / (4 * γBarB * Real.Gamma L)) *
        ∫ γ in Ioi (0 : ℝ), Real.meijerG 2 0 ![] ![L - 1, 0] (γ / (4 * γBarB)) := by
    rw [← MeasureTheory.integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun γ hγ ↦ pdfBobCoherent_eq_meijerG hB hγ
  rw [hEq, ← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun x _ ↦ ((hasDerivAt_id' x).const_mul (4 * γBarB)).congr_deriv (mul_one _)
      |>.hasDerivWithinAt)
    (fun _ _ _ _ h ↦ mul_left_cancel₀ hc.ne' h)]
  have hsimp : (∫ x in Ioi (0 : ℝ),
        |4 * γBarB| • Real.meijerG 2 0 ![] ![L - 1, 0] (4 * γBarB * x / (4 * γBarB))) =
      (4 * γBarB) * ∫ x in Ioi (0 : ℝ), Real.meijerG 2 0 ![] ![L - 1, 0] x := by
    rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    rw [smul_eq_mul, abs_of_pos hc, mul_div_cancel_left₀ x hc.ne']
  rw [hsimp, hGint]
  have hΓ : Real.Gamma L ≠ 0 := (Real.Gamma_pos_of_pos hL).ne'
  have hc' : 4 * γBarB ≠ 0 := hc.ne'
  field_simp

/-- Tail integral of Bob's coherent-phase SNR PDF: for $L > 0$, $\bar{\gamma}_B > 0$, and $t > 0$,
$$\int_t^\infty f_B^C(\gamma) \, d\gamma = \bar{F}_B^C(t).$$ -/
theorem integral_Ioi_pdfBobCoherent_from {L γBarB t : ℝ} (hL : 0 < L) (hB : 0 < γBarB)
    (ht : 0 < t) :
    (∫ γ in Ioi t, pdfBobCoherent L γBarB γ) = ccdfBobCoherent L γBarB t := by
  have hcont : ContinuousWithinAt (cdfBobCoherent L γBarB) (Ici t) t :=
    (hasDerivAt_cdfBobCoherent hB ht).continuousAt.continuousWithinAt
  have hderiv : ∀ x ∈ Ioi t, HasDerivAt (cdfBobCoherent L γBarB) (pdfBobCoherent L γBarB x) x :=
    fun x hx ↦ hasDerivAt_cdfBobCoherent hB (ht.trans hx)
  have hnonneg : ∀ x ∈ Ioi t, 0 ≤ pdfBobCoherent L γBarB x :=
    fun x hx ↦ pdfBobCoherent_nonneg hL hB (ht.trans hx)
  have h := integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv hnonneg
    (tendsto_cdfBobCoherent_atTop (L := L) hB)
  rw [h, cdfBobCoherent_def]
  ring

/-! ### Eve's imperfect coherent phase-shifting SNR distributions -/

/-- Eve's SNR probability density function $f_E^C(\gamma)$ under imperfect coherent phase shifting:
$$f_E^C(\gamma) = \frac{1}{2\delta\bar{\gamma}_E \Gamma(L) (R_2^2 - R_1^2)}
  \left[R_2^{2+\delta} G_{1,3}^{2,1}\!\left(\frac{R_2^\delta \gamma}{4\bar{\gamma}_E}
    \;\middle|\; \begin{smallmatrix} -2/\delta \\ L - 1, 0, -1 - 2/\delta \end{smallmatrix}\right)
  - R_1^{2+\delta} G_{1,3}^{2,1}\!\left(\frac{R_1^\delta \gamma}{4\bar{\gamma}_E}
    \;\middle|\; \begin{smallmatrix} -2/\delta \\ L - 1, 0, -1 - 2/\delta \end{smallmatrix}\right)
  \right].$$ -/
def pdfEveCoherent (δ L γBarE R₁ R₂ γ : ℝ) : ℝ :=
  (1 / (2 * δ * γBarE * Real.Gamma L * (R₂ ^ 2 - R₁ ^ 2))) *
    (R₂ ^ (2 + δ) *
        Real.meijerG 2 1 ![-2 / δ] ![L - 1, 0, -1 - 2 / δ] (R₂ ^ δ * γ / (4 * γBarE)) -
      R₁ ^ (2 + δ) *
        Real.meijerG 2 1 ![-2 / δ] ![L - 1, 0, -1 - 2 / δ] (R₁ ^ δ * γ / (4 * γBarE)))

theorem pdfEveCoherent_def (δ L γBarE R₁ R₂ γ : ℝ) :
    pdfEveCoherent δ L γBarE R₁ R₂ γ =
      (1 / (2 * δ * γBarE * Real.Gamma L * (R₂ ^ 2 - R₁ ^ 2))) *
        (R₂ ^ (2 + δ) *
            Real.meijerG 2 1 ![-2 / δ] ![L - 1, 0, -1 - 2 / δ] (R₂ ^ δ * γ / (4 * γBarE)) -
          R₁ ^ (2 + δ) *
            Real.meijerG 2 1 ![-2 / δ] ![L - 1, 0, -1 - 2 / δ] (R₁ ^ δ * γ / (4 * γBarE))) := by
  rfl

/-- Eve's SNR cumulative distribution function $F_E^C(\gamma)$ under imperfect coherent phase
shifting:
$$F_E^C(\gamma) = \frac{2}{\delta \Gamma(L) (R_2^2 - R_1^2)}
  \left[R_2^2 G_{2,4}^{2,2}\!\left(\frac{R_2^\delta \gamma}{4\bar{\gamma}_E}
    \;\middle|\; \begin{smallmatrix} 1, 1 - 2/\delta \\ L, 1, -2/\delta, 0 \end{smallmatrix}\right)
  - R_1^2 G_{2,4}^{2,2}\!\left(\frac{R_1^\delta \gamma}{4\bar{\gamma}_E}
    \;\middle|\; \begin{smallmatrix} 1, 1 - 2/\delta \\ L, 1, -2/\delta, 0 \end{smallmatrix}\right)
  \right].$$ -/
def cdfEveCoherent (δ L γBarE R₁ R₂ γ : ℝ) : ℝ :=
  (2 / (δ * Real.Gamma L * (R₂ ^ 2 - R₁ ^ 2))) *
    (R₂ ^ 2 *
        Real.meijerG 2 2 ![1, 1 - 2 / δ] ![L, 1, -2 / δ, 0] (R₂ ^ δ * γ / (4 * γBarE)) -
      R₁ ^ 2 *
        Real.meijerG 2 2 ![1, 1 - 2 / δ] ![L, 1, -2 / δ, 0] (R₁ ^ δ * γ / (4 * γBarE)))

theorem cdfEveCoherent_def (δ L γBarE R₁ R₂ γ : ℝ) :
    cdfEveCoherent δ L γBarE R₁ R₂ γ =
      (2 / (δ * Real.Gamma L * (R₂ ^ 2 - R₁ ^ 2))) *
        (R₂ ^ 2 *
            Real.meijerG 2 2 ![1, 1 - 2 / δ] ![L, 1, -2 / δ, 0] (R₂ ^ δ * γ / (4 * γBarE)) -
          R₁ ^ 2 *
            Real.meijerG 2 2 ![1, 1 - 2 / δ] ![L, 1, -2 / δ, 0] (R₁ ^ δ * γ / (4 * γBarE))) := by
  rfl

/-- Helper scaling identity for the Erdélyi–Kober integral on $(0, R^\delta)$:
for $\delta > 0$, $L > 0$, $c > 0$, and $R > 0$,
$$\int_0^{R^\delta} y^{2/\delta} G_{0,2}^{2,0}(c y \mid L - 1, 0) \, dy =
  R^{2 + \delta} G_{1,3}^{2,1}\!\left(c R^\delta \;\middle|\;
    \begin{smallmatrix} -2/\delta \\ L - 1, 0, -1 - 2/\delta \end{smallmatrix}\right).$$ -/
private lemma integral_Ioo_rpow_meijerG_scaled {δ L c R : ℝ} (hδ : 0 < δ) (hL : 0 < L)
    (hc : 0 < c) (hR : 0 < R) :
    (∫ y in Ioo (0 : ℝ) (R ^ δ), y ^ (2 / δ) * Real.meijerG 2 0 ![] ![L - 1, 0] (c * y)) =
      R ^ (2 + δ) * Real.meijerG 2 1 ![-2 / δ] ![L - 1, 0, -1 - 2 / δ] (c * R ^ δ) := by
  have hRδ : 0 < R ^ δ := Real.rpow_pos_of_pos hR δ
  have hT : 0 < c * R ^ δ := mul_pos hc hRδ
  have hsep : max (-(L - 1)) (-(0 : ℝ)) < 1 + 2 / δ := by
    rw [max_lt_iff]
    have h2δ : 0 < 2 / δ := div_pos two_pos hδ
    constructor <;> linarith
  have himg : (fun y : ℝ ↦ c * y) '' Ioo (0 : ℝ) (R ^ δ) = Ioo (0 : ℝ) (c * R ^ δ) := by
    ext t
    simp only [mem_image, mem_Ioo]
    refine ⟨fun ⟨y, ⟨hy0, hyR⟩, ht⟩ ↦ ht ▸ ⟨mul_pos hc hy0, mul_lt_mul_of_pos_left hyR hc⟩,
      fun ⟨ht0, htT⟩ ↦ ⟨t / c, ⟨div_pos ht0 hc, (div_lt_iff₀' hc).mpr htT⟩,
        mul_div_cancel₀ t hc.ne'⟩⟩
  have hEK := Real.integral_Ioo_rpow_mul_meijerG_zero_two (α := 2 / δ) (b₀ := L - 1) (b₁ := 0)
    (T := c * R ^ δ) hsep hT
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun y _ ↦ ((hasDerivAt_id' y).const_mul c).congr_deriv (mul_one c) |>.hasDerivWithinAt)
    (fun _ _ _ _ h ↦ mul_left_cancel₀ hc.ne' h)] at hEK
  have hpull : (∫ y in Ioo (0 : ℝ) (R ^ δ),
        |c| • ((c * y) ^ (2 / δ) * Real.meijerG 2 0 ![] ![L - 1, 0] (c * y))) =
      c ^ (1 + 2 / δ) * ∫ y in Ioo (0 : ℝ) (R ^ δ),
        y ^ (2 / δ) * Real.meijerG 2 0 ![] ![L - 1, 0] (c * y) := by
    rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
    rw [smul_eq_mul, abs_of_pos hc, Real.mul_rpow hc.le hy.1.le, Real.rpow_add hc, Real.rpow_one]
    ring
  rw [hpull] at hEK
  have hcpow : c ^ (1 + 2 / δ) ≠ 0 := (Real.rpow_pos_of_pos hc _).ne'
  have hRpow : (c * R ^ δ) ^ (1 + 2 / δ) = c ^ (1 + 2 / δ) * R ^ (2 + δ) := by
    rw [Real.mul_rpow hc.le hRδ.le, ← Real.rpow_mul hR.le]
    congr 2
    have hδ' : δ ≠ 0 := hδ.ne'
    field_simp
    ring
  rw [hRpow, mul_assoc] at hEK
  have hcancel := mul_left_cancel₀ hcpow hEK
  have hneg : -(2 / δ) = -2 / δ := (neg_div δ 2).symm
  rwa [hneg] at hcancel

/-- Derivation of Eve's coherent-phase SNR PDF $f_E^C(\gamma)$ via the distance-power marginal
integral
$$f_E^C(\gamma) = \frac{1}{\bar{\gamma}_E} \int_{R_1^\delta}^{R_2^\delta}
  y f_B^C\!\left(L, 1, \frac{\gamma y}{\bar{\gamma}_E}\right) f_Y(y) \, dy.$$ -/
theorem prop_pdfEveCoherent_eq_integral {δ L γBarE R₁ R₂ γ : ℝ} (hδ : 0 < δ) (hL : 0 < L)
    (hE : 0 < γBarE) (hR₁ : 0 < R₁) (hR : R₁ < R₂) (hγ : 0 < γ) :
    pdfEveCoherent δ L γBarE R₁ R₂ γ =
      (1 / γBarE) *
        ∫ y in Icc (R₁ ^ δ) (R₂ ^ δ),
          y * pdfBobCoherent L 1 (γ * y / γBarE) * distPowerDensity δ R₁ R₂ y := by
  have hR₂ : 0 < R₂ := hR₁.trans hR
  have hR₁δ : 0 < R₁ ^ δ := Real.rpow_pos_of_pos hR₁ δ
  have hpow_le : R₁ ^ δ ≤ R₂ ^ δ := Real.rpow_le_rpow hR₁.le hR.le hδ.le
  have hc : 0 < γ / (4 * γBarE) := by positivity
  have hsep : max (-(L - 1)) (-(0 : ℝ)) < 1 + 2 / δ := by
    rw [max_lt_iff]
    have h2δ : 0 < 2 / δ := div_pos two_pos hδ
    constructor <;> linarith
  have hcongr :
      (∫ y in Icc (R₁ ^ δ) (R₂ ^ δ),
          y * pdfBobCoherent L 1 (γ * y / γBarE) * distPowerDensity δ R₁ R₂ y) =
        (1 / (2 * δ * Real.Gamma L * (R₂ ^ 2 - R₁ ^ 2))) *
          ∫ y in Icc (R₁ ^ δ) (R₂ ^ δ),
            y ^ (2 / δ) * Real.meijerG 2 0 ![] ![L - 1, 0] ((γ / (4 * γBarE)) * y) := by
    rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Icc fun y hy ↦ ?_
    have hy_pos : 0 < y := lt_of_lt_of_le hR₁δ hy.1
    rw [pdfBobCoherent_eq_meijerG one_pos (by positivity), distPowerDensity_def]
    have hy_pow : y * y ^ (2 / δ - 1) = y ^ (2 / δ) := by
      calc
        y * y ^ (2 / δ - 1) = y ^ (1 : ℝ) * y ^ (2 / δ - 1) := by rw [Real.rpow_one]
        _ = y ^ (1 + (2 / δ - 1)) := (Real.rpow_add hy_pos 1 (2 / δ - 1)).symm
        _ = y ^ (2 / δ) := by ring_nf
    have harg : γ * y / γBarE / (4 * 1) = γ / (4 * γBarE) * y := by ring
    rw [harg]
    calc
      y * (1 / (4 * 1 * Real.Gamma L) *
          Real.meijerG 2 0 ![] ![L - 1, 0] (γ / (4 * γBarE) * y)) *
          (2 * y ^ (2 / δ - 1) / (δ * (R₂ ^ 2 - R₁ ^ 2)))
        = (1 / (2 * δ * Real.Gamma L * (R₂ ^ 2 - R₁ ^ 2))) *
            ((y * y ^ (2 / δ - 1)) *
              Real.meijerG 2 0 ![] ![L - 1, 0] (γ / (4 * γBarE) * y)) := by
          simp only [div_eq_mul_inv, mul_inv]
          ring
      _ = (1 / (2 * δ * Real.Gamma L * (R₂ ^ 2 - R₁ ^ 2))) *
            (y ^ (2 / δ) * Real.meijerG 2 0 ![] ![L - 1, 0] (γ / (4 * γBarE) * y)) := by
          rw [hy_pow]
  have hint_Ioi : IntegrableOn
      (fun y : ℝ ↦ y ^ (2 / δ) * Real.meijerG 2 0 ![] ![L - 1, 0] ((γ / (4 * γBarE)) * y))
      (Ioi (0 : ℝ)) := by
    have h0 := Real.integrableOn_rpow_mul_meijerG_zero_two (b₀ := L - 1) (b₁ := 0)
      (s := 1 + 2 / δ) hsep
    have hcomp := integrableOn_Ioi_comp_mul_left hc h0
    have hsc : IntegrableOn
        (fun y : ℝ ↦ (γ / (4 * γBarE)) ^ (-(2 / δ)) *
          ((γ / (4 * γBarE) * y) ^ (1 + 2 / δ - 1) *
            Real.meijerG 2 0 ![] ![L - 1, 0] (γ / (4 * γBarE) * y))) (Ioi (0 : ℝ)) :=
      hcomp.const_mul ((γ / (4 * γBarE)) ^ (-(2 / δ)))
    refine hsc.congr_fun (fun y hy ↦ ?_) measurableSet_Ioi
    dsimp only
    have hsub : 1 + 2 / δ - 1 = 2 / δ := by ring
    rw [hsub, Real.mul_rpow hc.le hy.le, ← mul_assoc, ← mul_assoc, ← Real.rpow_add hc,
      neg_add_cancel, Real.rpow_zero, one_mul]
  have hint₁ : IntervalIntegrable
      (fun y : ℝ ↦ y ^ (2 / δ) * Real.meijerG 2 0 ![] ![L - 1, 0] ((γ / (4 * γBarE)) * y))
      volume 0 (R₁ ^ δ) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hR₁δ.le).mpr
      (hint_Ioi.mono_set Ioo_subset_Ioi_self)
  have hint₂ : IntervalIntegrable
      (fun y : ℝ ↦ y ^ (2 / δ) * Real.meijerG 2 0 ![] ![L - 1, 0] ((γ / (4 * γBarE)) * y))
      volume (R₁ ^ δ) (R₂ ^ δ) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hpow_le).mpr
      (hint_Ioi.mono_set (fun _ hy ↦ hR₁δ.trans hy.1))
  have hadj := intervalIntegral.integral_add_adjacent_intervals hint₁ hint₂
  have hdiff :
      (∫ y in Icc (R₁ ^ δ) (R₂ ^ δ),
          y ^ (2 / δ) * Real.meijerG 2 0 ![] ![L - 1, 0] ((γ / (4 * γBarE)) * y)) =
        (∫ y in Ioo (0 : ℝ) (R₂ ^ δ),
            y ^ (2 / δ) * Real.meijerG 2 0 ![] ![L - 1, 0] ((γ / (4 * γBarE)) * y)) -
          (∫ y in Ioo (0 : ℝ) (R₁ ^ δ),
            y ^ (2 / δ) * Real.meijerG 2 0 ![] ![L - 1, 0] ((γ / (4 * γBarE)) * y)) := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hpow_le,
      eq_sub_of_add_eq' hadj,
      intervalIntegral.integral_of_le (hR₁δ.le.trans hpow_le),
      intervalIntegral.integral_of_le hR₁δ.le,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  rw [hcongr, hdiff, integral_Ioo_rpow_meijerG_scaled hδ hL hc hR₂,
    integral_Ioo_rpow_meijerG_scaled hδ hL hc hR₁, pdfEveCoherent_def]
  have harg₁ : γ / (4 * γBarE) * R₁ ^ δ = R₁ ^ δ * γ / (4 * γBarE) := by ring
  have harg₂ : γ / (4 * γBarE) * R₂ ^ δ = R₂ ^ δ * γ / (4 * γBarE) := by ring
  rw [harg₁, harg₂]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- Helper scaling identity for integrating $G_{1,3}^{2,1}$ over $(0, \gamma)$:
for $\delta > 0$, $L > 0$, $\bar{\gamma}_E > 0$, $R > 0$, and $\gamma > 0$,
$$\int_0^\gamma G_{1,3}^{2,1}\!\left(\frac{R^\delta t}{4\bar{\gamma}_E} \;\middle|\;
    \begin{smallmatrix} -2/\delta \\ L - 1, 0, -1 - 2/\delta \end{smallmatrix}\right) dt =
  \frac{4\bar{\gamma}_E}{R^\delta}
  G_{2,4}^{2,2}\!\left(\frac{R^\delta \gamma}{4\bar{\gamma}_E} \;\middle|\;
    \begin{smallmatrix} 1, 1 - 2/\delta \\ L, 1, -2/\delta, 0 \end{smallmatrix}\right).$$ -/
private lemma integral_Ioo_meijerG_one_three_scaled {δ L γBarE R γ : ℝ} (hδ : 0 < δ) (hL : 0 < L)
    (hE : 0 < γBarE) (hR : 0 < R) (hγ : 0 < γ) :
    (∫ t in Ioo (0 : ℝ) γ,
        Real.meijerG 2 1 ![-2 / δ] ![L - 1, 0, -1 - 2 / δ] (R ^ δ * t / (4 * γBarE))) =
      (4 * γBarE / R ^ δ) *
        Real.meijerG 2 2 ![1, 1 - 2 / δ] ![L, 1, -2 / δ, 0] (R ^ δ * γ / (4 * γBarE)) := by
  have hc : 0 < R ^ δ / (4 * γBarE) := by positivity
  have harg : ∀ t : ℝ, R ^ δ * t / (4 * γBarE) = (R ^ δ / (4 * γBarE)) * t := fun t ↦ by ring
  simp_rw [harg]
  have himg : (fun t : ℝ ↦ (R ^ δ / (4 * γBarE)) * t) '' Ioo (0 : ℝ) γ =
      Ioo (0 : ℝ) ((R ^ δ / (4 * γBarE)) * γ) := by
    ext u
    simp only [mem_image, mem_Ioo]
    refine ⟨fun ⟨t, ⟨ht0, htγ⟩, hu⟩ ↦ hu ▸ ⟨mul_pos hc ht0, mul_lt_mul_of_pos_left htγ hc⟩,
      fun ⟨hu0, huT⟩ ↦ ⟨u / (R ^ δ / (4 * γBarE)),
        ⟨div_pos hu0 hc, (div_lt_iff₀' hc).mpr huT⟩, mul_div_cancel₀ u hc.ne'⟩⟩
  have h2δ : 0 < 2 / δ := div_pos two_pos hδ
  have hEK := Real.integral_Ioo_meijerG_one_three (α := 2 / δ) (b₀ := L - 1) (b₁ := 0)
    (z := (R ^ δ / (4 * γBarE)) * γ) h2δ (by linarith) (by norm_num) (mul_pos hc hγ)
  have hneg : -(2 / δ) = -2 / δ := (neg_div δ 2).symm
  have hb0 : L - 1 + 1 = L := sub_add_cancel L 1
  have hb1 : (0 : ℝ) + 1 = 1 := zero_add 1
  rw [hneg, hb0, hb1] at hEK
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun t _ ↦ ((hasDerivAt_id' t).const_mul (R ^ δ / (4 * γBarE))).congr_deriv (mul_one _)
      |>.hasDerivWithinAt)
    (fun _ _ _ _ h ↦ mul_left_cancel₀ hc.ne' h)] at hEK
  have hpull : (∫ t in Ioo (0 : ℝ) γ,
        |R ^ δ / (4 * γBarE)| •
          Real.meijerG 2 1 ![-2 / δ] ![L - 1, 0, -1 - 2 / δ] ((R ^ δ / (4 * γBarE)) * t)) =
      (R ^ δ / (4 * γBarE)) * ∫ t in Ioo (0 : ℝ) γ,
        Real.meijerG 2 1 ![-2 / δ] ![L - 1, 0, -1 - 2 / δ] ((R ^ δ / (4 * γBarE)) * t) := by
    rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
    rw [smul_eq_mul, abs_of_pos hc]
  rw [hpull] at hEK
  have hinv : (R ^ δ / (4 * γBarE))⁻¹ = 4 * γBarE / R ^ δ := inv_div _ _
  calc
    (∫ t in Ioo (0 : ℝ) γ,
        Real.meijerG 2 1 ![-2 / δ] ![L - 1, 0, -1 - 2 / δ] ((R ^ δ / (4 * γBarE)) * t))
      = (R ^ δ / (4 * γBarE))⁻¹ * ((R ^ δ / (4 * γBarE)) *
          ∫ t in Ioo (0 : ℝ) γ,
            Real.meijerG 2 1 ![-2 / δ] ![L - 1, 0, -1 - 2 / δ] ((R ^ δ / (4 * γBarE)) * t)) := by
        rw [inv_mul_cancel_left₀ hc.ne']
    _ = (4 * γBarE / R ^ δ) *
          Real.meijerG 2 2 ![1, 1 - 2 / δ] ![L, 1, -2 / δ, 0] ((R ^ δ / (4 * γBarE)) * γ) := by
        rw [hEK, hinv]

/-- Integrating Eve's coherent-phase SNR PDF $f_E^C(t)$ over $(0, \gamma)$ yields Eve's closed-form
CDF $F_E^C(\gamma)$ for every $\gamma > 0$. -/
theorem prop_cdfEveCoherent_eq_integral {δ L γBarE R₁ R₂ γ : ℝ} (hδ : 0 < δ) (hL : 0 < L)
    (hE : 0 < γBarE) (hR₁ : 0 < R₁) (hR : R₁ < R₂) (hγ : 0 < γ) :
    cdfEveCoherent δ L γBarE R₁ R₂ γ = ∫ t in Ioo (0 : ℝ) γ, pdfEveCoherent δ L γBarE R₁ R₂ t := by
  have hR₂ : 0 < R₂ := hR₁.trans hR
  have hint_term : ∀ R : ℝ, 0 < R → IntegrableOn
      (fun t : ℝ ↦ Real.meijerG 2 1 ![-2 / δ] ![L - 1, 0, -1 - 2 / δ] (R ^ δ * t / (4 * γBarE)))
      (Ioo (0 : ℝ) γ) := by
    intro R hR_pos
    have h1 : max (-(L - 1)) (-(0 : ℝ)) < 1 := by
      rw [max_lt_iff]
      constructor <;> linarith
    have h2 : (1 : ℝ) < 1 + 2 / δ := by
      have : 0 < 2 / δ := div_pos two_pos hδ
      linarith
    have hbase := Real.integrableOn_rpow_mul_meijerG_one_three (α := 2 / δ) (b₀ := L - 1)
      (b₁ := 0) (s := 1) h1 h2
    have hneg : -(2 / δ) = -2 / δ := (neg_div δ 2).symm
    have hG : IntegrableOn
        (fun z : ℝ ↦ Real.meijerG 2 1 ![-2 / δ] ![L - 1, 0, -1 - 2 / δ] z) (Ioi (0 : ℝ)) := by
      rw [hneg] at hbase
      refine hbase.congr_fun (fun z _ ↦ ?_) measurableSet_Ioi
      simp
    have hc : 0 < R ^ δ / (4 * γBarE) := by positivity
    have hcomp := integrableOn_Ioi_comp_mul_left hc hG
    refine (hcomp.mono_set Ioo_subset_Ioi_self).congr_fun (fun t _ ↦ ?_) measurableSet_Ioo
    dsimp only
    congr 1
    ring
  have hInt₂ : IntegrableOn
      (fun t : ℝ ↦ R₂ ^ (2 + δ) *
        Real.meijerG 2 1 ![-2 / δ] ![L - 1, 0, -1 - 2 / δ] (R₂ ^ δ * t / (4 * γBarE)))
      (Ioo (0 : ℝ) γ) := (hint_term R₂ hR₂).const_mul _
  have hInt₁ : IntegrableOn
      (fun t : ℝ ↦ R₁ ^ (2 + δ) *
        Real.meijerG 2 1 ![-2 / δ] ![L - 1, 0, -1 - 2 / δ] (R₁ ^ δ * t / (4 * γBarE)))
      (Ioo (0 : ℝ) γ) := (hint_term R₁ hR₁).const_mul _
  have hsplit : (∫ t in Ioo (0 : ℝ) γ, pdfEveCoherent δ L γBarE R₁ R₂ t) =
      (1 / (2 * δ * γBarE * Real.Gamma L * (R₂ ^ 2 - R₁ ^ 2))) *
        (R₂ ^ (2 + δ) *
            (∫ t in Ioo (0 : ℝ) γ,
              Real.meijerG 2 1 ![-2 / δ] ![L - 1, 0, -1 - 2 / δ] (R₂ ^ δ * t / (4 * γBarE))) -
          R₁ ^ (2 + δ) *
            (∫ t in Ioo (0 : ℝ) γ,
              Real.meijerG 2 1 ![-2 / δ] ![L - 1, 0, -1 - 2 / δ] (R₁ ^ δ * t / (4 * γBarE)))) := by
    simp only [pdfEveCoherent_def]
    rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_sub hInt₂ hInt₁,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
  rw [hsplit, integral_Ioo_meijerG_one_three_scaled hδ hL hE hR₂ hγ,
    integral_Ioo_meijerG_one_three_scaled hδ hL hE hR₁ hγ, cdfEveCoherent_def]
  have hRpow : ∀ R : ℝ, 0 < R → R ^ (2 + δ) * (4 * γBarE / R ^ δ) = 4 * γBarE * R ^ 2 := by
    intro R hR_pos
    have hRδ : R ^ δ ≠ 0 := (Real.rpow_pos_of_pos hR_pos δ).ne'
    rw [Real.rpow_add hR_pos, Real.rpow_two]
    field_simp
  rw [← mul_assoc (R₂ ^ (2 + δ)), hRpow R₂ hR₂, ← mul_assoc (R₁ ^ (2 + δ)), hRpow R₁ hR₁]
  have hpre_eq :
      (1 / (2 * δ * γBarE * Real.Gamma L * (R₂ ^ 2 - R₁ ^ 2))) * (4 * γBarE) =
        2 / (δ * Real.Gamma L * (R₂ ^ 2 - R₁ ^ 2)) := by
    have hE' : γBarE ≠ 0 := hE.ne'
    have h4 : (1 / (2 * δ * γBarE * Real.Gamma L * (R₂ ^ 2 - R₁ ^ 2))) * (4 * γBarE) =
        (2 / (δ * Real.Gamma L * (R₂ ^ 2 - R₁ ^ 2))) * (γBarE⁻¹ * γBarE) := by
      simp only [div_eq_mul_inv, mul_inv]
      ring
    rw [h4, inv_mul_cancel₀ hE', mul_one]
  calc
    (2 / (δ * Real.Gamma L * (R₂ ^ 2 - R₁ ^ 2))) *
        (R₂ ^ 2 *
            Real.meijerG 2 2 ![1, 1 - 2 / δ] ![L, 1, -2 / δ, 0] (R₂ ^ δ * γ / (4 * γBarE)) -
          R₁ ^ 2 *
            Real.meijerG 2 2 ![1, 1 - 2 / δ] ![L, 1, -2 / δ, 0] (R₁ ^ δ * γ / (4 * γBarE)))
      = ((1 / (2 * δ * γBarE * Real.Gamma L * (R₂ ^ 2 - R₁ ^ 2))) * (4 * γBarE)) *
          (R₂ ^ 2 *
              Real.meijerG 2 2 ![1, 1 - 2 / δ] ![L, 1, -2 / δ, 0] (R₂ ^ δ * γ / (4 * γBarE)) -
            R₁ ^ 2 *
              Real.meijerG 2 2 ![1, 1 - 2 / δ] ![L, 1, -2 / δ, 0] (R₁ ^ δ * γ / (4 * γBarE))) := by
        rw [hpre_eq]
    _ = (1 / (2 * δ * γBarE * Real.Gamma L * (R₂ ^ 2 - R₁ ^ 2))) *
          (4 * γBarE * R₂ ^ 2 *
              Real.meijerG 2 2 ![1, 1 - 2 / δ] ![L, 1, -2 / δ, 0] (R₂ ^ δ * γ / (4 * γBarE)) -
            4 * γBarE * R₁ ^ 2 *
              Real.meijerG 2 2 ![1, 1 - 2 / δ] ![L, 1, -2 / δ, 0] (R₁ ^ δ * γ / (4 * γBarE))) := by
        ring

/-! ### Positivity, continuity, integrability, normalization, and CDF properties for Eve -/

/-- Eve's coherent-phase SNR PDF $f_E^C(\gamma)$ is strictly positive for $\delta > 0$, $L > 0$,
$\bar{\gamma}_E > 0$, $0 < R_1 < R_2$, and $\gamma > 0$. -/
theorem pdfEveCoherent_pos {δ L γBarE R₁ R₂ γ : ℝ} (hδ : 0 < δ) (hL : 0 < L)
    (hE : 0 < γBarE) (hR₁ : 0 < R₁) (hR : R₁ < R₂) (hγ : 0 < γ) :
    0 < pdfEveCoherent δ L γBarE R₁ R₂ γ := by
  rw [prop_pdfEveCoherent_eq_integral hδ hL hE hR₁ hR hγ]
  have hR₁δ : 0 < R₁ ^ δ := Real.rpow_pos_of_pos hR₁ δ
  have hpow_lt : R₁ ^ δ < R₂ ^ δ := Real.rpow_lt_rpow hR₁.le hR hδ
  refine mul_pos (div_pos one_pos hE) ?_
  have hcont : ContinuousOn
      (fun y : ℝ ↦ y * pdfBobCoherent L 1 (γ * y / γBarE) * distPowerDensity δ R₁ R₂ y)
      (Icc (R₁ ^ δ) (R₂ ^ δ)) := by
    have hbob : ContinuousOn (fun y : ℝ ↦ pdfBobCoherent L 1 (γ * y / γBarE))
        (Icc (R₁ ^ δ) (R₂ ^ δ)) := by
      refine (continuousOn_pdfBobCoherent (L := L) one_pos).comp
        ((continuous_const.mul continuous_id).div_const γBarE).continuousOn fun y hy ↦ ?_
      have hy_pos : 0 < y := lt_of_lt_of_le hR₁δ hy.1
      exact div_pos (mul_pos hγ hy_pos) hE
    exact (continuousOn_id.mul hbob).mul (continuousOn_distPowerDensity hR₁)
  have hpos_on : ∀ y ∈ Icc (R₁ ^ δ) (R₂ ^ δ),
      0 < y * pdfBobCoherent L 1 (γ * y / γBarE) * distPowerDensity δ R₁ R₂ y := by
    intro y hy
    have hy_pos : 0 < y := lt_of_lt_of_le hR₁δ hy.1
    have hsq : R₁ ^ 2 < R₂ ^ 2 :=
      sq_lt_sq.mpr (by rwa [abs_of_pos hR₁, abs_of_pos (hR₁.trans hR)])
    have hfY : 0 < distPowerDensity δ R₁ R₂ y := by
      rw [distPowerDensity_def]
      have hsub : 0 < R₂ ^ 2 - R₁ ^ 2 := sub_pos.mpr hsq
      positivity
    exact mul_pos (mul_pos hy_pos (pdfBobCoherent_pos hL one_pos (by positivity))) hfY
  have hnonneg : (0 : ℝ → ℝ) ≤ᵐ[volume.restrict (Icc (R₁ ^ δ) (R₂ ^ δ))]
      fun y : ℝ ↦ y * pdfBobCoherent L 1 (γ * y / γBarE) * distPowerDensity δ R₁ R₂ y := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    exact (hpos_on y hy).le
  rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae hnonneg hcont.integrableOn_Icc]
  have hsub : Icc (R₁ ^ δ) (R₂ ^ δ) ⊆
      Function.support
          (fun y : ℝ ↦ y * pdfBobCoherent L 1 (γ * y / γBarE) * distPowerDensity δ R₁ R₂ y) ∩
        Icc (R₁ ^ δ) (R₂ ^ δ) :=
    fun y hy ↦ ⟨(hpos_on y hy).ne', hy⟩
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [Real.volume_Icc]
  exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hpow_lt)

/-- Eve's coherent-phase SNR PDF $f_E^C(\gamma)$ is nonnegative for $\delta > 0$, $L > 0$,
$\bar{\gamma}_E > 0$, $0 < R_1 < R_2$, and $\gamma > 0$. -/
theorem pdfEveCoherent_nonneg {δ L γBarE R₁ R₂ γ : ℝ} (hδ : 0 < δ) (hL : 0 < L)
    (hE : 0 < γBarE) (hR₁ : 0 < R₁) (hR : R₁ < R₂) (hγ : 0 < γ) :
    0 ≤ pdfEveCoherent δ L γBarE R₁ R₂ γ :=
  (pdfEveCoherent_pos hδ hL hE hR₁ hR hγ).le

/-- Eve's coherent-phase SNR PDF $f_E^C$ is continuous on $(0, \infty)$ for $\delta > 0$, $L > 0$,
$\bar{\gamma}_E > 0$, and $0 < R_1 < R_2$. -/
theorem continuousOn_pdfEveCoherent {δ L γBarE R₁ R₂ : ℝ} (hδ : 0 < δ) (hL : 0 < L)
    (hE : 0 < γBarE) (hR₁ : 0 < R₁) (hR : R₁ < R₂) :
    ContinuousOn (pdfEveCoherent δ L γBarE R₁ R₂) (Ioi (0 : ℝ)) := by
  have hR₂ : 0 < R₂ := hR₁.trans hR
  have hsep : max (-(L - 1)) (-(0 : ℝ)) < 1 + 2 / δ := by
    rw [max_lt_iff]
    have h2δ : 0 < 2 / δ := div_pos two_pos hδ
    constructor <;> linarith
  have hneg : -(2 / δ) = -2 / δ := (neg_div δ 2).symm
  have hG : ContinuousOn (fun z : ℝ ↦
      Real.meijerG 2 1 ![-2 / δ] ![L - 1, 0, -1 - 2 / δ] z) (Ioi (0 : ℝ)) := by
    have h := Real.continuousOn_meijerG_one_three (α := 2 / δ) (b₀ := L - 1) (b₁ := 0) hsep
    rwa [hneg] at h
  have hterm : ∀ R : ℝ, 0 < R → ContinuousOn
      (fun γ : ℝ ↦ R ^ (2 + δ) *
        Real.meijerG 2 1 ![-2 / δ] ![L - 1, 0, -1 - 2 / δ] (R ^ δ * γ / (4 * γBarE)))
      (Ioi (0 : ℝ)) := by
    intro R hR_pos
    refine continuousOn_const.mul (hG.comp
      ((continuous_const.mul continuous_id).div_const (4 * γBarE)).continuousOn fun γ hγ ↦ ?_)
    have hγ_pos : 0 < γ := hγ
    rw [mem_Ioi]
    positivity
  unfold pdfEveCoherent
  exact continuousOn_const.mul ((hterm R₂ hR₂).sub (hterm R₁ hR₁))

/-- Eve's coherent-phase SNR CDF $F_E^C$ is continuous on $(0, \infty)$ for $\delta > 0$, $L > 0$,
$\bar{\gamma}_E > 0$, and $0 < R_1 < R_2$. -/
theorem continuousOn_cdfEveCoherent {δ L γBarE R₁ R₂ : ℝ} (hδ : 0 < δ) (hL : 0 < L)
    (hE : 0 < γBarE) (hR₁ : 0 < R₁) (hR : R₁ < R₂) :
    ContinuousOn (cdfEveCoherent δ L γBarE R₁ R₂) (Ioi (0 : ℝ)) := by
  have hR₂ : 0 < R₂ := hR₁.trans hR
  have h2δ : 0 < 2 / δ := div_pos two_pos hδ
  have hneg : -(2 / δ) = -2 / δ := (neg_div δ 2).symm
  have hb0 : L - 1 + 1 = L := sub_add_cancel L 1
  have hb1 : (0 : ℝ) + 1 = 1 := zero_add 1
  have hG : ContinuousOn (fun z : ℝ ↦
      Real.meijerG 2 2 ![1, 1 - 2 / δ] ![L, 1, -2 / δ, 0] z) (Ioi (0 : ℝ)) := by
    have h := Real.continuousOn_meijerG_two_four (α := 2 / δ) (b₀ := L - 1) (b₁ := 0)
      h2δ (by linarith) (by norm_num)
    rwa [hneg, hb0, hb1] at h
  have hterm : ∀ R : ℝ, 0 < R → ContinuousOn
      (fun γ : ℝ ↦ R ^ 2 *
        Real.meijerG 2 2 ![1, 1 - 2 / δ] ![L, 1, -2 / δ, 0] (R ^ δ * γ / (4 * γBarE)))
      (Ioi (0 : ℝ)) := by
    intro R hR_pos
    refine continuousOn_const.mul (hG.comp
      ((continuous_const.mul continuous_id).div_const (4 * γBarE)).continuousOn fun γ hγ ↦ ?_)
    have hγ_pos : 0 < γ := hγ
    rw [mem_Ioi]
    positivity
  unfold cdfEveCoherent
  exact continuousOn_const.mul ((hterm R₂ hR₂).sub (hterm R₁ hR₁))

/-- Joint density kernel factorization for Eve's coherent-phase SNR:
$\frac{1}{\bar{\gamma}_E} y f_B^C(L, 1, \gamma y / \bar{\gamma}_E) f_Y(y) =
  f_Y(y) f_B^C(L, \bar{\gamma}_E / y, \gamma)$. -/
private lemma eveCoherentJointKernel_eq {δ L γBarE R₁ R₂ γ y : ℝ} (hE : 0 < γBarE) (hy : 0 < y) :
    (1 / γBarE) * (y * pdfBobCoherent L 1 (γ * y / γBarE) * distPowerDensity δ R₁ R₂ y) =
      distPowerDensity δ R₁ R₂ y * pdfBobCoherent L (γBarE / y) γ := by
  rw [pdfBobCoherent_def, pdfBobCoherent_def]
  have harg : γ * y / γBarE / 1 = γ / (γBarE / y) := by
    have hE' : γBarE ≠ 0 := hE.ne'
    have hy' : y ≠ 0 := hy.ne'
    field_simp
  rw [harg]
  have hE' : γBarE ≠ 0 := hE.ne'
  have hy' : y ≠ 0 := hy.ne'
  simp only [div_eq_mul_inv, mul_inv, inv_inv, mul_one]
  ring

/-- Product integrability of the coherent joint density kernel
$(\gamma, y) \mapsto \frac{1}{\bar{\gamma}_E} y f_B^C(L, 1, \gamma y / \bar{\gamma}_E) f_Y(y)$
on $(0, \infty) \times [R_1^\delta, R_2^\delta]$. -/
private lemma integrable_eveCoherentJointKernel {δ L γBarE R₁ R₂ : ℝ} (hδ : 0 < δ) (hL : 0 < L)
    (hE : 0 < γBarE) (hR₁ : 0 < R₁) (hR : R₁ < R₂) :
    Integrable
      (fun p : ℝ × ℝ ↦
        (1 / γBarE) *
          (p.2 * pdfBobCoherent L 1 (p.1 * p.2 / γBarE) * distPowerDensity δ R₁ R₂ p.2))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Icc (R₁ ^ δ) (R₂ ^ δ)))) := by
  set μ := volume.restrict (Ioi (0 : ℝ))
  set ν := volume.restrict (Icc (R₁ ^ δ) (R₂ ^ δ))
  set K : ℝ × ℝ → ℝ := fun p ↦
    (1 / γBarE) * (p.2 * pdfBobCoherent L 1 (p.1 * p.2 / γBarE) * distPowerDensity δ R₁ R₂ p.2)
  rw [MeasureTheory.integrable_prod_iff']
  · refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      have hy_pos : 0 < y := lt_of_lt_of_le (Real.rpow_pos_of_pos hR₁ δ) hy.1
      have hcongr : (fun γ : ℝ ↦ K (γ, y)) =
          fun γ : ℝ ↦ distPowerDensity δ R₁ R₂ y * pdfBobCoherent L (γBarE / y) γ := by
        ext γ
        exact eveCoherentJointKernel_eq hE hy_pos
      rw [hcongr]
      exact (integrableOn_pdfBobCoherent hL (div_pos hE hy_pos)).const_mul _
    · refine (integrableOn_distPowerDensity hR₁).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      have hy_pos : 0 < y := lt_of_lt_of_le (Real.rpow_pos_of_pos hR₁ δ) hy.1
      have hfY_nn : 0 ≤ distPowerDensity δ R₁ R₂ y := distPowerDensity_nonneg hδ hR₁ hR hy_pos.le
      have hinner : (∫ γ in Ioi (0 : ℝ), ‖K (γ, y)‖) = distPowerDensity δ R₁ R₂ y := by
        have hEq : (∫ γ in Ioi (0 : ℝ), ‖K (γ, y)‖) =
            ∫ γ in Ioi (0 : ℝ), distPowerDensity δ R₁ R₂ y * pdfBobCoherent L (γBarE / y) γ := by
          refine setIntegral_congr_fun measurableSet_Ioi fun γ hγ ↦ ?_
          rw [show K (γ, y) = distPowerDensity δ R₁ R₂ y * pdfBobCoherent L (γBarE / y) γ from
            eveCoherentJointKernel_eq hE hy_pos]
          exact Real.norm_of_nonneg (mul_nonneg hfY_nn
            (pdfBobCoherent_nonneg hL (div_pos hE hy_pos) hγ))
        rw [hEq, MeasureTheory.integral_const_mul,
          integral_Ioi_pdfBobCoherent hL (div_pos hE hy_pos), mul_one]
      exact hinner.symm
  · have hcont : ContinuousOn K (Ioi (0 : ℝ) ×ˢ Icc (R₁ ^ δ) (R₂ ^ δ)) := by
      have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ p.2) (Ioi (0 : ℝ) ×ˢ Icc (R₁ ^ δ) (R₂ ^ δ)) :=
        continuous_snd.continuousOn
      have h2 : ContinuousOn (fun p : ℝ × ℝ ↦ pdfBobCoherent L 1 (p.1 * p.2 / γBarE))
          (Ioi (0 : ℝ) ×ˢ Icc (R₁ ^ δ) (R₂ ^ δ)) := by
        refine (continuousOn_pdfBobCoherent (L := L) one_pos).comp
          ((continuous_fst.mul continuous_snd).div_const γBarE).continuousOn fun p hp ↦ ?_
        have h1_pos : 0 < p.1 := hp.1
        have h2_pos : 0 < p.2 := lt_of_lt_of_le (Real.rpow_pos_of_pos hR₁ δ) hp.2.1
        exact div_pos (mul_pos h1_pos h2_pos) hE
      have h3 : ContinuousOn (fun p : ℝ × ℝ ↦ distPowerDensity δ R₁ R₂ p.2)
          (Ioi (0 : ℝ) ×ˢ Icc (R₁ ^ δ) (R₂ ^ δ)) :=
        (continuousOn_distPowerDensity hR₁).comp continuous_snd.continuousOn (fun _ hp ↦ hp.2)
      exact continuousOn_const.mul ((h1.mul h2).mul h3)
    rw [show μ.prod ν = (volume.prod volume).restrict (Ioi (0 : ℝ) ×ˢ Icc (R₁ ^ δ) (R₂ ^ δ)) from
      Measure.prod_restrict (Ioi (0 : ℝ)) (Icc (R₁ ^ δ) (R₂ ^ δ))]
    exact hcont.aestronglyMeasurable (measurableSet_Ioi.prod measurableSet_Icc)

/-- Eve's coherent-phase SNR PDF $f_E^C(\gamma)$ is integrable on $(0, \infty)$ for $\delta > 0$,
$L > 0$, $\bar{\gamma}_E > 0$, and $0 < R_1 < R_2$. -/
theorem integrableOn_pdfEveCoherent {δ L γBarE R₁ R₂ : ℝ} (hδ : 0 < δ) (hL : 0 < L)
    (hE : 0 < γBarE) (hR₁ : 0 < R₁) (hR : R₁ < R₂) :
    IntegrableOn (pdfEveCoherent δ L γBarE R₁ R₂) (Ioi (0 : ℝ)) := by
  have hprod := integrable_eveCoherentJointKernel hδ hL hE hR₁ hR
  refine hprod.integral_prod_left.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with γ hγ
  rw [MeasureTheory.integral_const_mul, ← prop_pdfEveCoherent_eq_integral hδ hL hE hR₁ hR hγ]

/-- Eve's coherent-phase SNR PDF $f_E^C(\gamma)$ integrates to $1$ over $(0, \infty)$ for
$\delta > 0$, $L > 0$, $\bar{\gamma}_E > 0$, and $0 < R_1 < R_2$. -/
theorem integral_Ioi_pdfEveCoherent {δ L γBarE R₁ R₂ : ℝ} (hδ : 0 < δ) (hL : 0 < L)
    (hE : 0 < γBarE) (hR₁ : 0 < R₁) (hR : R₁ < R₂) :
    (∫ γ in Ioi (0 : ℝ), pdfEveCoherent δ L γBarE R₁ R₂ γ) = 1 := by
  have hprod := integrable_eveCoherentJointKernel hδ hL hE hR₁ hR
  have hEq :
      (∫ γ in Ioi (0 : ℝ), pdfEveCoherent δ L γBarE R₁ R₂ γ) =
        ∫ γ in Ioi (0 : ℝ), ∫ y in Icc (R₁ ^ δ) (R₂ ^ δ),
          (1 / γBarE) * (y * pdfBobCoherent L 1 (γ * y / γBarE) * distPowerDensity δ R₁ R₂ y) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun γ hγ ↦ ?_
    rw [MeasureTheory.integral_const_mul, ← prop_pdfEveCoherent_eq_integral hδ hL hE hR₁ hR hγ]
  rw [hEq, MeasureTheory.integral_integral_swap hprod]
  have hInner :
      (∫ y in Icc (R₁ ^ δ) (R₂ ^ δ), ∫ γ in Ioi (0 : ℝ),
          (1 / γBarE) * (y * pdfBobCoherent L 1 (γ * y / γBarE) * distPowerDensity δ R₁ R₂ y)) =
        ∫ y in Icc (R₁ ^ δ) (R₂ ^ δ), distPowerDensity δ R₁ R₂ y := by
    refine setIntegral_congr_fun measurableSet_Icc fun y hy ↦ ?_
    have hy_pos : 0 < y := lt_of_lt_of_le (Real.rpow_pos_of_pos hR₁ δ) hy.1
    have hfun : (fun γ : ℝ ↦
          (1 / γBarE) * (y * pdfBobCoherent L 1 (γ * y / γBarE) * distPowerDensity δ R₁ R₂ y)) =
        fun γ : ℝ ↦ distPowerDensity δ R₁ R₂ y * pdfBobCoherent L (γBarE / y) γ := by
      ext γ
      exact eveCoherentJointKernel_eq hE hy_pos
    rw [hfun, MeasureTheory.integral_const_mul,
      integral_Ioi_pdfBobCoherent hL (div_pos hE hy_pos), mul_one]
  rw [hInner, integral_distPowerDensity hδ hR₁ hR]

/-- Eve's coherent-phase SNR CDF $F_E^C(\gamma)$ is nonnegative for $\gamma > 0$. -/
theorem cdfEveCoherent_nonneg {δ L γBarE R₁ R₂ γ : ℝ} (hδ : 0 < δ) (hL : 0 < L)
    (hE : 0 < γBarE) (hR₁ : 0 < R₁) (hR : R₁ < R₂) (hγ : 0 < γ) :
    0 ≤ cdfEveCoherent δ L γBarE R₁ R₂ γ := by
  rw [prop_cdfEveCoherent_eq_integral hδ hL hE hR₁ hR hγ]
  refine setIntegral_nonneg measurableSet_Ioo fun t ht ↦ ?_
  exact pdfEveCoherent_nonneg hδ hL hE hR₁ hR ht.1

/-- Eve's coherent-phase SNR CDF $F_E^C(\gamma)$ is at most $1$ for $\gamma > 0$. -/
theorem cdfEveCoherent_le_one {δ L γBarE R₁ R₂ γ : ℝ} (hδ : 0 < δ) (hL : 0 < L)
    (hE : 0 < γBarE) (hR₁ : 0 < R₁) (hR : R₁ < R₂) (hγ : 0 < γ) :
    cdfEveCoherent δ L γBarE R₁ R₂ γ ≤ 1 := by
  rw [prop_cdfEveCoherent_eq_integral hδ hL hE hR₁ hR hγ,
    ← integral_Ioi_pdfEveCoherent hδ hL hE hR₁ hR]
  refine setIntegral_mono_set (integrableOn_pdfEveCoherent hδ hL hE hR₁ hR) ?_
    (Filter.Eventually.of_forall Ioo_subset_Ioi_self)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact pdfEveCoherent_nonneg hδ hL hE hR₁ hR ht

/-- The derivative of Eve's coherent-phase SNR CDF $F_E^C(\gamma)$ at any $\gamma > 0$ equals
Eve's PDF $f_E^C(\gamma)$. -/
theorem hasDerivAt_cdfEveCoherent {δ L γBarE R₁ R₂ γ : ℝ} (hδ : 0 < δ) (hL : 0 < L)
    (hE : 0 < γBarE) (hR₁ : 0 < R₁) (hR : R₁ < R₂) (hγ : 0 < γ) :
    HasDerivAt (cdfEveCoherent δ L γBarE R₁ R₂) (pdfEveCoherent δ L γBarE R₁ R₂ γ) γ := by
  set f := pdfEveCoherent δ L γBarE R₁ R₂
  have hint_all : IntegrableOn f (Ioi (0 : ℝ)) := integrableOn_pdfEveCoherent hδ hL hE hR₁ hR
  have hcont_at : ContinuousAt f γ :=
    (continuousOn_pdfEveCoherent hδ hL hE hR₁ hR).continuousAt (Ioi_mem_nhds hγ)
  have hhalf : 0 < γ / 2 := half_pos hγ
  have hmeas : StronglyMeasurableAtFilter f (𝓝 γ) volume :=
    ⟨Ioi 0, Ioi_mem_nhds hγ,
      (continuousOn_pdfEveCoherent hδ hL hE hR₁ hR).aestronglyMeasurable measurableSet_Ioi⟩
  have hint_right : IntervalIntegrable f volume (γ / 2) γ :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)).mpr
      (hint_all.mono_set fun _ ht ↦ hhalf.trans ht.1)
  have hd : HasDerivAt (fun x : ℝ ↦ (∫ t in (0 : ℝ)..(γ / 2), f t) + ∫ t in (γ / 2)..x, f t)
      (f γ) γ := by
    have h := (hasDerivAt_const γ (∫ t in (0 : ℝ)..(γ / 2), f t)).add
      (intervalIntegral.integral_hasDerivAt_right hint_right hmeas hcont_at)
    rwa [zero_add] at h
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds (show γ / 2 < γ by linarith)] with x hx
  have hx0 : 0 < x := hhalf.trans hx
  rw [prop_cdfEveCoherent_eq_integral hδ hL hE hR₁ hR hx0,
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hx0.le]
  have hint1 : IntervalIntegrable f volume 0 (γ / 2) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hhalf.le).mpr
      (hint_all.mono_set Ioo_subset_Ioi_self)
  have hint2 : IntervalIntegrable f volume (γ / 2) x :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hx.le).mpr
      (hint_all.mono_set fun _ ht ↦ hhalf.trans ht.1)
  exact (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm

end Papers.arxiv_2202_05979

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingyao Cui, Linglong Dai, Zhaocheng Wang,
   Shidong Zhou, Ning Ge, "Near-Field Rainbow: Wideband Beam Training for XL-MIMO",
   arXiv:2205.03543 (v1), https://arxiv.org/abs/2205.03543. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2205_03543.BeamTraining
public import Papers.arxiv_2205_03543.ChannelModel

/-!
# Formalization Notes Counterexample and Repair (`arXiv:2205.03543v1`)

This module formalizes a compiling counterexample and sharp repair for a formula discrepancy
in `NF_BT_single.tex` (`arXiv:2205.03543v1`):

- Section II-A (`NF_BT_single.tex`, line 353) defines the central wavelength as
  $\lambda_c = c / f_c$, and line 378 defines the subcarrier wavenumber as
  $k_m = 2\pi f_m / c$.
- However, line 393 writes $\lambda_m = f_m / c$ in the free-space path gain
  $\beta_m = \sqrt{G_t F(\vartheta_0)} \frac{\lambda_m}{4\pi r_0}$ (lines 391 and 408).
- Section IV-B (`NF_BT_single.tex`, lines 1238–1242) subsequently states that
  $\|\hat{g}_{m,t}\|^2 = \frac{1}{P_t N_t} \frac{\|y_{m,t}\|^2}{\|\beta_m\|^2}
  = C \|f_m y_{m,t}\|^2$ for a constant $C$ independent of $f_m$.

If the literal expression $\lambda_m^{\mathrm{lit}} = f_m / c$ from line 393 is used, then
$|\beta_m^{\mathrm{lit}}|^2 \propto f_m^2$, so $\frac{\|y_{m,t}\|^2}{P_t N_t
|\beta_m^{\mathrm{lit}}|^2} \propto f_m^{-4} \|f_m y_{m,t}\|^2$, which is not proportional to
$\|f_m y_{m,t}\|^2$ with a frequency-independent constant $C$. Replacing $\lambda_m^{\mathrm{lit}}
= f_m / c$ by the physical wavelength $\lambda_m = c / f_m$ (`wavelength c fm`) restores
$\|\hat{g}_{m,t}\|^2 = C \|f_m y_{m,t}\|^2$ with $C = \frac{16\pi^2 r_0^2}{P_t N_t G_t F_0 c^2}$.

## Main declarations

- `literalWavelength`: the inverted expression $\lambda_m^{\mathrm{lit}} = f_m / c$ printed in
  `NF_BT_single.tex` (line 393).
- `errata_literal_wavelength_counterexample`: explicit counterexample showing that under
  $\lambda_m^{\mathrm{lit}} = f_m / c$, no frequency-independent constant $C$ satisfies
  $\frac{\|y_{m,t}\|^2}{P_t N_t |\beta_m^{\mathrm{lit}}|^2} = C \|f_m y_{m,t}\|^2$ across two
  distinct positive subcarrier frequencies ($f_1 = 59.25$, $f_2 = 60.75$ for $f_c = 60, B = 3,
  M = 2$).
- `errata_physical_wavelength_repair`: confirmation that replacing $\lambda_m^{\mathrm{lit}}$
  by `wavelength c fm` ($c / f_m$) makes the ratio equal $C \|f_m y_{m,t}\|^2$ for all
  $f_m > 0$.

## Source correspondence

- `NF_BT_single.tex`, Section II-A (lines 353, 378, 391–393, 408)
  and Section IV-B (lines 1238–1242).
-/

public section

noncomputable section

namespace Papers.arxiv_2205_03543

/-- Literal inverted expression $\lambda_m^{\mathrm{lit}} = f_m / c$ printed in
`NF_BT_single.tex` (line 393). -/
def literalWavelength (c f : ℝ) : ℝ := f / c

/-- Unfolding lemma for `literalWavelength`. -/
theorem literalWavelength_def (c f : ℝ) : literalWavelength c f = f / c := by
  unfold literalWavelength
  rfl

/-- Counterexample showing that under the literal formula $\lambda_m^{\mathrm{lit}} = f_m / c$
(`NF_BT_single.tex`, line 393), there is no constant $C \in \mathbb{R}$ independent of $f_m$
such that $\frac{\|y_{m,t}\|^2}{P_t N_t |\beta_m^{\mathrm{lit}}|^2} = C \|f_m y_{m,t}\|^2$
across the subcarriers $f_1, f_2$ of a wideband system ($f_c = 60$, $B = 3$, $M = 2$). -/
theorem errata_literal_wavelength_counterexample :
    let N : ℕ := 1
    let Pt : ℝ := 1
    let Gt : ℝ := 1
    let F0 : ℝ := 1
    let r0 : ℝ := 1
    let c : ℝ := 1
    let f1 : ℝ := subcarrierFreq 60 3 2 1
    let f2 : ℝ := subcarrierFreq 60 3 2 2
    let y : ℂ := 1
    let beta1 := freeSpacePathGain Gt F0 r0 (literalWavelength c f1)
    let beta2 := freeSpacePathGain Gt F0 r0 (literalWavelength c f2)
    ¬ ∃ C : ℝ,
      ‖y‖ ^ 2 / (Pt * (ulaCount N : ℝ) * ‖(beta1 : ℂ)‖ ^ 2) = C * ‖(f1 : ℂ) * y‖ ^ 2 ∧
      ‖y‖ ^ 2 / (Pt * (ulaCount N : ℝ) * ‖(beta2 : ℂ)‖ ^ 2) = C * ‖(f2 : ℂ) * y‖ ^ 2 := by
  intro N Pt Gt F0 r0 c f1 f2 y beta1 beta2
  rintro ⟨C, hC1, hC2⟩
  have hf1 : f1 = 237 / 4 := by
    dsimp only [f1]
    rw [subcarrierFreq_def]
    norm_num
  have hf2 : f2 = 243 / 4 := by
    dsimp only [f2]
    rw [subcarrierFreq_def]
    norm_num
  have hb1 : ‖(beta1 : ℂ)‖ ^ 2 = (237 / (16 * Real.pi)) ^ 2 := by
    dsimp only [beta1]
    rw [freeSpacePathGain_def, literalWavelength_def, hf1, Complex.norm_real, Real.norm_eq_abs,
      sq_abs]
    norm_num
    ring
  have hb2 : ‖(beta2 : ℂ)‖ ^ 2 = (243 / (16 * Real.pi)) ^ 2 := by
    dsimp only [beta2]
    rw [freeSpacePathGain_def, literalWavelength_def, hf2, Complex.norm_real, Real.norm_eq_abs,
      sq_abs]
    norm_num
    ring
  have hNt : (ulaCount N : ℝ) = 3 := by
    dsimp only [N]
    rw [ulaCount_def]
    norm_num
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [hb1, hf1, hNt] at hC1
  rw [hb2, hf2, hNt] at hC2
  dsimp only [Pt, y] at hC1 hC2
  simp only [norm_one, one_pow, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hC1 hC2
  have hC_eq1 : C = 4096 * Real.pi ^ 2 / (3 * 237 ^ 4) := by
    field_simp [hpi] at hC1 ⊢
    linear_combination -hC1
  have hC_eq2 : C = 4096 * Real.pi ^ 2 / (3 * 243 ^ 4) := by
    field_simp [hpi] at hC2 ⊢
    linear_combination -hC2
  have hpi_sq_pos : 0 < Real.pi ^ 2 := sq_pos_of_ne_zero hpi
  rw [hC_eq1] at hC_eq2
  field_simp [hpi_sq_pos.ne'] at hC_eq2
  norm_num at hC_eq2

/-- Repair under the physical wavelength $\lambda_m = c / f_m$ (`wavelength c fm`):
for every $f_m > 0$, the normalized power ratio equals $C \|f_m y_{m,t}\|^2$ with the
frequency-independent constant $C = \frac{16\pi^2 r_0^2}{P_t N_t G_t F_0 c^2}$. -/
theorem errata_physical_wavelength_repair (N : ℕ) {Pt Gt F0 r0 c fm : ℝ}
    (hPt : 0 < Pt) (hGt : 0 < Gt) (hF0 : 0 < F0) (hr0 : 0 < r0) (hc : 0 < c) (hfm : 0 < fm)
    (ymt : ℂ) :
    let betam := freeSpacePathGain Gt F0 r0 (wavelength c fm)
    let C := 16 * Real.pi ^ 2 * r0 ^ 2 / (Pt * (ulaCount N : ℝ) * Gt * F0 * c ^ 2)
    ‖ymt‖ ^ 2 / (Pt * (ulaCount N : ℝ) * ‖(betam : ℂ)‖ ^ 2) =
      C * ‖(fm : ℂ) * ymt‖ ^ 2 := by
  let gmt : ℂ :=
    ymt / ((Real.sqrt (Pt * (ulaCount N : ℝ)) *
      freeSpacePathGain Gt F0 r0 (wavelength c fm) : ℝ) : ℂ)
  have hpref_ne :
      ((Real.sqrt (Pt * (ulaCount N : ℝ)) *
        freeSpacePathGain Gt F0 r0 (wavelength c fm) : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]
    have hNt : 0 < (ulaCount N : ℝ) := ulaCount_pos N
    have hbeta_pos : 0 < freeSpacePathGain Gt F0 r0 (wavelength c fm) := by
      rw [freeSpacePathGain_def, wavelength_def]
      positivity
    positivity
  have hy :
      ymt =
        ((Real.sqrt (Pt * (ulaCount N : ℝ)) *
            freeSpacePathGain Gt F0 r0 (wavelength c fm) : ℝ) : ℂ) * gmt * 1 := by
    dsimp only [gmt]
    rw [mul_one, mul_div_cancel₀ _ hpref_ne]
  exact (mlGainCompensation_eq N hPt hGt hF0 hr0 hc hfm ymt gmt 1 norm_one hy).1

end Papers.arxiv_2205_03543

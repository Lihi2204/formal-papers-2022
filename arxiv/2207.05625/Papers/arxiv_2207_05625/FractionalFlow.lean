module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A.C. Alvarez, J. Bruining, D. Marchesin,
   "Nonlinear wave interactions in geochemical modeling", arXiv:2207.05625 (arXiv:2207.05625v2),
   https://arxiv.org/abs/2207.05625, DOI: https://doi.org/10.1016/j.jde.2022.12.034. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ConservationLaw.BrooksCorey

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Connate-Water Brooks–Corey Relative Permeabilities and Fractional Flows

Formalization of the connate-water effective saturation, Brooks–Corey water and oil relative
permeabilities, and two-phase mobility-ratio fractional flow correlations from Section 2
(Eqs. (7)–(8)) of A. C. Alvarez, J. Bruining, and D. Marchesin,
*Nonlinear wave interactions in geochemical modeling* (`arXiv:2207.05625v2`), proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2207_05625.effectiveSaturation`: normalized connate-water effective saturation
  $s_e = (s - s_{wc}) / (1 - s_{wc})$ for $s \ge s_{wc}$ and $s_e = 0$ for $s < s_{wc}$, together
  with clamping identity `effectiveSaturation_eq_max`, unit-interval bounds, global continuity
  and monotonicity for $s_{wc} < 1$, strict monotonicity on $[s_{wc}, 1]$, and reduction to $s$
  at $s_{wc} = 0$.
- `Papers.arxiv_2207_05625.connateBrooksCoreyRelPermWater`,
  `Papers.arxiv_2207_05625.connateBrooksCoreyRelPermOil`: connate-water Brooks–Corey water and
  oil relative permeabilities $k_{rw}(s) = s_e^{2 / \lambda + 3}$ and
  $k_{ro}(s) = (1 - s_e)^2 (1 - s_e^{2 / \lambda + 1})$ parameterized by water saturation $s$
  (with oil saturation $s_o = 1 - s$), endpoint clamping, continuity, positivity, and strict
  monotonicity / antitonicity on $[s_{wc}, 1]$.
- `Papers.arxiv_2207_05625.connateBrooksCoreyFlow`,
  `Papers.arxiv_2207_05625.connateOilFractionalFlow`: connate-water Brooks–Corey water and oil
  fractional flows $f_w(s)$ and $f_o(s) = 1 - f_w(s)$, explicit mobility-ratio formulas,
  phase-sum conservation $f_o(s) + f_w(s) = 1$, immobile-regime clamping on $(-\infty, s_{wc}]$,
  reduction to `ConservationLaw.brooksCoreyFlow` at $s_{wc} = 0$, continuity and monotonicity on
  $[0, 1]$, and strict monotonicity / antitonicity on $[s_{wc}, 1]$.

## Source correspondence

- Connate-water effective saturation $s_e$ and Brooks–Corey relative permeabilities
  $k_{rw}, k_{ro}$ (`Surfacecomplexx1.tex`, Section 2, lines 225–228): `effectiveSaturation`,
  `effectiveSaturation_eq_max`, `effectiveSaturation_mem_Icc`, `effectiveSaturation_mem_Ioo`,
  `monotone_effectiveSaturation`, `strictMonoOn_effectiveSaturation`,
  `continuous_effectiveSaturation`, `continuousOn_effectiveSaturation`,
  `effectiveSaturation_zero`, `connateBrooksCoreyRelPermWater`,
  `connateBrooksCoreyRelPermWater_eq_rpow`, `connateBrooksCoreyRelPermOil`,
  `connateBrooksCoreyRelPermOil_eq_mul`.
- Water and oil fractional flow correlations Eq. (8) (`Surfacecomplexx1.tex`, Section 2,
  lines 229–232): `connateBrooksCoreyFlow`, `connateOilFractionalFlow`,
  `connateBrooksCoreyFlow_eq_div`, `connateOilFractionalFlow_eq_div`,
  `connateOilFractionalFlow_add`, `add_connateOilFractionalFlow`,
  `connateBrooksCoreyFlow_of_le`, `connateBrooksCoreyFlow_one`,
  `connateBrooksCoreyFlow_zero_swc`, `continuousOn_connateBrooksCoreyFlow`,
  `monotoneOn_connateBrooksCoreyFlow`, `strictMonoOn_connateBrooksCoreyFlow`,
  `continuousOn_connateOilFractionalFlow`, `antitoneOn_connateOilFractionalFlow`,
  `strictAntiOn_connateOilFractionalFlow`.

## Formalization Notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2207_05625

open Set

/-! ### Connate-water effective saturation -/

section EffectiveSaturation

/-- Normalized effective water saturation $s_e = (s - s_{wc}) / (1 - s_{wc})$ for $s \ge s_{wc}$
and $s_e = 0$ below the connate water saturation $s_{wc}$. -/
def effectiveSaturation (swc s : ℝ) : ℝ :=
  if s < swc then 0 else (s - swc) / (1 - swc)

/-- Piecewise formula defining `effectiveSaturation`. -/
theorem effectiveSaturation_def (swc s : ℝ) :
    effectiveSaturation swc s = if s < swc then 0 else (s - swc) / (1 - swc) := by rfl

/-- Below the connate water saturation $s < s_{wc}$, `effectiveSaturation` vanishes. -/
@[simp, grind =]
theorem effectiveSaturation_of_lt {swc s : ℝ} (hs : s < swc) :
    effectiveSaturation swc s = 0 := by
  simp [effectiveSaturation_def, hs]

/-- For $s \ge s_{wc}$, `effectiveSaturation` is given by $(s - s_{wc}) / (1 - s_{wc})$. -/
theorem effectiveSaturation_of_ge {swc s : ℝ} (hs : swc ≤ s) :
    effectiveSaturation swc s = (s - swc) / (1 - swc) := by
  simp [effectiveSaturation_def, not_lt.2 hs]

/-- Below or at the connate water saturation $s \le s_{wc}$ with $s_{wc} < 1$, the effective
saturation vanishes. -/
theorem effectiveSaturation_of_le {swc s : ℝ} (hswc : swc < 1) (hs : s ≤ swc) :
    effectiveSaturation swc s = 0 := by
  rcases lt_or_eq_of_le hs with hlt | rfl
  · exact effectiveSaturation_of_lt hlt
  · have _ := hswc
    rw [effectiveSaturation_of_ge le_rfl, sub_self, zero_div]

/-- At the connate water saturation $s = s_{wc}$ with $s_{wc} < 1$, `effectiveSaturation` vanishes.
-/
@[simp, grind =]
theorem effectiveSaturation_self {swc : ℝ} (hswc : swc < 1) :
    effectiveSaturation swc swc = 0 :=
  effectiveSaturation_of_le hswc le_rfl

/-- At full water saturation $s = 1$ with $s_{wc} < 1$, the effective saturation equals $1$. -/
theorem effectiveSaturation_one {swc : ℝ} (hswc : swc < 1) :
    effectiveSaturation swc 1 = 1 := by
  rw [effectiveSaturation_of_ge hswc.le, div_self (sub_ne_zero.2 hswc.ne')]

/-- For $s_{wc} < 1$, `effectiveSaturation` equals $\max(0, (s - s_{wc}) / (1 - s_{wc}))$. -/
theorem effectiveSaturation_eq_max {swc : ℝ} (hswc : swc < 1) (s : ℝ) :
    effectiveSaturation swc s = max 0 ((s - swc) / (1 - swc)) := by
  have hden : 0 < 1 - swc := sub_pos.2 hswc
  by_cases hs : s < swc
  · rw [effectiveSaturation_of_lt hs,
      max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hs.le) hden.le)]
  · have hge : swc ≤ s := not_lt.1 hs
    rw [effectiveSaturation_of_ge hge, max_eq_right (div_nonneg (sub_nonneg.2 hge) hden.le)]

/-- For $s_{wc} < 1$, the effective saturation is nonnegative at every $s \in \mathbb{R}$. -/
theorem effectiveSaturation_nonneg {swc : ℝ} (hswc : swc < 1) (s : ℝ) :
    0 ≤ effectiveSaturation swc s := by
  rw [effectiveSaturation_eq_max hswc]
  exact le_max_left 0 _

/-- For $s_{wc} < 1$ and $s \le 1$, the effective saturation is at most $1$. -/
theorem effectiveSaturation_le_one {swc s : ℝ} (hswc : swc < 1) (hs : s ≤ 1) :
    effectiveSaturation swc s ≤ 1 := by
  rw [effectiveSaturation_eq_max hswc]
  refine max_le zero_le_one ?_
  rw [div_le_one (sub_pos.2 hswc)]
  exact sub_le_sub_right hs swc

/-- For $s_{wc} < 1$ and $s \le 1$, the effective saturation lies in $[0, 1]$. -/
theorem effectiveSaturation_mem_Icc {swc s : ℝ} (hswc : swc < 1) (hs : s ≤ 1) :
    effectiveSaturation swc s ∈ Icc 0 1 :=
  ⟨effectiveSaturation_nonneg hswc s, effectiveSaturation_le_one hswc hs⟩

/-- On the open mobile-water interval $(s_{wc}, 1)$, the effective saturation lies strictly in
$(0, 1)$. -/
theorem effectiveSaturation_mem_Ioo {swc s : ℝ} (hs : s ∈ Ioo swc 1) :
    effectiveSaturation swc s ∈ Ioo 0 1 := by
  have hden : 0 < 1 - swc := sub_pos.2 (hs.1.trans hs.2)
  rw [effectiveSaturation_of_ge hs.1.le]
  exact ⟨div_pos (sub_pos.2 hs.1) hden, (div_lt_one hden).2 (sub_lt_sub_right hs.2 swc)⟩

/-- Global monotonicity of `effectiveSaturation` on $\mathbb{R}$ when $s_{wc} < 1$. -/
theorem monotone_effectiveSaturation {swc : ℝ} (hswc : swc < 1) :
    Monotone (effectiveSaturation swc) := by
  intro s₁ s₂ hle
  rw [effectiveSaturation_eq_max hswc s₁, effectiveSaturation_eq_max hswc s₂]
  exact max_le_max_left 0
    (div_le_div_of_nonneg_right (sub_le_sub_right hle swc) (sub_pos.2 hswc).le)

/-- Strict monotonicity of `effectiveSaturation` on the mobile interval $[s_{wc}, 1]$. -/
theorem strictMonoOn_effectiveSaturation (swc : ℝ) :
    StrictMonoOn (effectiveSaturation swc) (Icc swc 1) := by
  intro s₁ hs₁ s₂ hs₂ hlt
  have hden : 0 < 1 - swc := sub_pos.2 (hs₁.1.trans_lt (hlt.trans_le hs₂.2))
  rw [effectiveSaturation_of_ge hs₁.1, effectiveSaturation_of_ge hs₂.1]
  exact div_lt_div_of_pos_right (sub_lt_sub_right hlt swc) hden

/-- Global continuity of `effectiveSaturation` on $\mathbb{R}$ when $s_{wc} < 1$. -/
theorem continuous_effectiveSaturation {swc : ℝ} (hswc : swc < 1) :
    Continuous (effectiveSaturation swc) := by
  have heq : effectiveSaturation swc = fun s ↦ max 0 ((s - swc) / (1 - swc)) :=
    funext (effectiveSaturation_eq_max hswc)
  rw [heq]
  exact continuous_const.max ((continuous_id.sub continuous_const).div_const (1 - swc))

/-- Continuity of `effectiveSaturation` on any subset of $\mathbb{R}$ when $s_{wc} < 1$. -/
theorem continuousOn_effectiveSaturation {swc : ℝ} (hswc : swc < 1) {t : Set ℝ} :
    ContinuousOn (effectiveSaturation swc) t :=
  (continuous_effectiveSaturation hswc).continuousOn

/-- At zero connate water saturation $s_{wc} = 0$, `effectiveSaturation` simplifies to $s$ for all
$s \ge 0$. -/
theorem effectiveSaturation_zero {s : ℝ} (hs : 0 ≤ s) :
    effectiveSaturation 0 s = s := by
  rw [effectiveSaturation_of_ge hs, sub_zero, sub_zero, div_one]

end EffectiveSaturation

/-! ### Connate-water Brooks–Corey relative permeabilities and fractional flows -/

section ConnateBrooksCorey

/-- Connate-water Brooks–Corey water relative permeability
$k_{rw}(s) = s_e^{2 / \lambda + 3}$ with pore-size distribution index $\lambda$ and connate water
saturation $s_{wc}$. -/
def connateBrooksCoreyRelPermWater (lam swc s : ℝ) : ℝ :=
  ConservationLaw.brooksCoreyRelPermWater lam (effectiveSaturation swc s)

/-- Defining composition formula for `connateBrooksCoreyRelPermWater`. -/
theorem connateBrooksCoreyRelPermWater_def (lam swc s : ℝ) :
    connateBrooksCoreyRelPermWater lam swc s =
      ConservationLaw.brooksCoreyRelPermWater lam (effectiveSaturation swc s) := by rfl

/-- Explicit real-power formula $k_{rw}(s) = s_e^{2 / \lambda + 3}$ for
`connateBrooksCoreyRelPermWater`. -/
theorem connateBrooksCoreyRelPermWater_eq_rpow (lam swc s : ℝ) :
    connateBrooksCoreyRelPermWater lam swc s = (effectiveSaturation swc s) ^ (2 / lam + 3) := by
  rw [connateBrooksCoreyRelPermWater_def, ConservationLaw.brooksCoreyRelPermWater_def]

/-- Below or at connate water saturation $s \le s_{wc}$ with $s_{wc} < 1$, the water relative
permeability vanishes for $\lambda > 0$. -/
theorem connateBrooksCoreyRelPermWater_of_le {lam swc s : ℝ} (hlam : 0 < lam) (hswc : swc < 1)
    (hs : s ≤ swc) :
    connateBrooksCoreyRelPermWater lam swc s = 0 := by
  rw [connateBrooksCoreyRelPermWater_def, effectiveSaturation_of_le hswc hs,
    ConservationLaw.brooksCoreyRelPermWater_zero hlam]

/-- At full water saturation $s = 1$ with $\lambda > 0$ and $s_{wc} < 1$, the water relative
permeability equals $1$. -/
theorem connateBrooksCoreyRelPermWater_one {lam swc : ℝ} (hlam : 0 < lam) (hswc : swc < 1) :
    connateBrooksCoreyRelPermWater lam swc 1 = 1 := by
  have _ := hlam
  rw [connateBrooksCoreyRelPermWater_def, effectiveSaturation_one hswc,
    ConservationLaw.brooksCoreyRelPermWater_one]

/-- At $s_{wc} = 0$ and $s \ge 0$, `connateBrooksCoreyRelPermWater` reduces to
`ConservationLaw.brooksCoreyRelPermWater`. -/
theorem connateBrooksCoreyRelPermWater_zero_swc (lam : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    connateBrooksCoreyRelPermWater lam 0 s = ConservationLaw.brooksCoreyRelPermWater lam s := by
  rw [connateBrooksCoreyRelPermWater_def, effectiveSaturation_zero hs]

/-- Nonnegativity of `connateBrooksCoreyRelPermWater` for $\lambda > 0$ and $s_{wc} < 1$. -/
theorem connateBrooksCoreyRelPermWater_nonneg {lam swc : ℝ} (hlam : 0 < lam) (hswc : swc < 1)
    (s : ℝ) :
    0 ≤ connateBrooksCoreyRelPermWater lam swc s := by
  have _ := hlam
  exact ConservationLaw.brooksCoreyRelPermWater_nonneg lam (effectiveSaturation_nonneg hswc s)

/-- Strict positivity of `connateBrooksCoreyRelPermWater` above connate water saturation
($s_{wc} < s$) when $\lambda > 0$ and $s_{wc} < 1$. -/
theorem connateBrooksCoreyRelPermWater_pos {lam swc s : ℝ} (hlam : 0 < lam) (hswc : swc < 1)
    (hs : swc < s) : 0 < connateBrooksCoreyRelPermWater lam swc s := by
  have _ := hlam
  rw [connateBrooksCoreyRelPermWater_def]
  refine ConservationLaw.brooksCoreyRelPermWater_pos lam ?_
  rw [effectiveSaturation_of_ge hs.le]
  exact div_pos (sub_pos.2 hs) (sub_pos.2 hswc)

/-- Global continuity of `connateBrooksCoreyRelPermWater` on $\mathbb{R}$ when $\lambda > 0$ and
$s_{wc} < 1$. -/
theorem continuous_connateBrooksCoreyRelPermWater {lam swc : ℝ} (hlam : 0 < lam)
    (hswc : swc < 1) : Continuous (connateBrooksCoreyRelPermWater lam swc) := by
  have heq : connateBrooksCoreyRelPermWater lam swc =
      fun s ↦ (effectiveSaturation swc s) ^ (2 / lam + 3) :=
    funext (connateBrooksCoreyRelPermWater_eq_rpow lam swc)
  rw [heq]
  exact (continuous_effectiveSaturation hswc).rpow_const fun _ ↦ Or.inr (by positivity)

/-- Strict monotonicity of `connateBrooksCoreyRelPermWater` on $[s_{wc}, 1]$ for $\lambda > 0$. -/
theorem strictMonoOn_connateBrooksCoreyRelPermWater {lam swc : ℝ} (hlam : 0 < lam) :
    StrictMonoOn (connateBrooksCoreyRelPermWater lam swc) (Icc swc 1) := by
  intro s₁ hs₁ s₂ hs₂ hlt
  have hswc : swc < 1 := hs₁.1.trans_lt (hlt.trans_le hs₂.2)
  exact ConservationLaw.strictMonoOn_brooksCoreyRelPermWater hlam
    (effectiveSaturation_nonneg hswc s₁) (effectiveSaturation_nonneg hswc s₂)
    (strictMonoOn_effectiveSaturation swc hs₁ hs₂ hlt)

/-- Connate-water Brooks–Corey oil relative permeability
$k_{ro}(s) = (1 - s_e)^2 (1 - s_e^{2 / \lambda + 1})$ parameterized by water saturation $s$
(corresponding to oil saturation $s_o = 1 - s$) with pore-size distribution index $\lambda$ and
connate water saturation $s_{wc}$. -/
def connateBrooksCoreyRelPermOil (lam swc s : ℝ) : ℝ :=
  ConservationLaw.brooksCoreyRelPermOil lam (effectiveSaturation swc s)

/-- Defining composition formula for `connateBrooksCoreyRelPermOil`. -/
theorem connateBrooksCoreyRelPermOil_def (lam swc s : ℝ) :
    connateBrooksCoreyRelPermOil lam swc s =
      ConservationLaw.brooksCoreyRelPermOil lam (effectiveSaturation swc s) := by rfl

/-- Explicit product formula $k_{ro}(s) = (1 - s_e)^2 (1 - s_e^{2 / \lambda + 1})$ for
`connateBrooksCoreyRelPermOil`. -/
theorem connateBrooksCoreyRelPermOil_eq_mul (lam swc s : ℝ) :
    connateBrooksCoreyRelPermOil lam swc s =
      (1 - effectiveSaturation swc s) ^ 2 *
        (1 - (effectiveSaturation swc s) ^ (2 / lam + 1)) := by
  rw [connateBrooksCoreyRelPermOil_def, ConservationLaw.brooksCoreyRelPermOil_def]

/-- Below or at connate water saturation $s \le s_{wc}$ with $s_{wc} < 1$, the oil relative
permeability equals $1$ for $\lambda > 0$. -/
theorem connateBrooksCoreyRelPermOil_of_le {lam swc s : ℝ} (hlam : 0 < lam) (hswc : swc < 1)
    (hs : s ≤ swc) :
    connateBrooksCoreyRelPermOil lam swc s = 1 := by
  rw [connateBrooksCoreyRelPermOil_def, effectiveSaturation_of_le hswc hs,
    ConservationLaw.brooksCoreyRelPermOil_zero hlam]

/-- At full water saturation $s = 1$ with $\lambda > 0$ and $s_{wc} < 1$, the oil relative
permeability vanishes. -/
theorem connateBrooksCoreyRelPermOil_one {lam swc : ℝ} (hlam : 0 < lam) (hswc : swc < 1) :
    connateBrooksCoreyRelPermOil lam swc 1 = 0 := by
  have _ := hlam
  rw [connateBrooksCoreyRelPermOil_def, effectiveSaturation_one hswc,
    ConservationLaw.brooksCoreyRelPermOil_one]

/-- At $s_{wc} = 0$ and $s \ge 0$, `connateBrooksCoreyRelPermOil` reduces to
`ConservationLaw.brooksCoreyRelPermOil`. -/
theorem connateBrooksCoreyRelPermOil_zero_swc (lam : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    connateBrooksCoreyRelPermOil lam 0 s = ConservationLaw.brooksCoreyRelPermOil lam s := by
  rw [connateBrooksCoreyRelPermOil_def, effectiveSaturation_zero hs]

/-- Nonnegativity of the connate-water Brooks–Corey oil relative permeability for $\lambda > 0$,
$s_{wc} < 1$, and $s \le 1$. -/
theorem connateBrooksCoreyRelPermOil_nonneg {lam swc s : ℝ} (hlam : 0 < lam) (hswc : swc < 1)
    (hs : s ≤ 1) : 0 ≤ connateBrooksCoreyRelPermOil lam swc s :=
  ConservationLaw.brooksCoreyRelPermOil_nonneg hlam (effectiveSaturation_mem_Icc hswc hs)

/-- Strict positivity of `connateBrooksCoreyRelPermOil` for $s < 1$ when $\lambda > 0$ and
$s_{wc} < 1$. -/
theorem connateBrooksCoreyRelPermOil_pos {lam swc s : ℝ} (hlam : 0 < lam) (hswc : swc < 1)
    (hs : s < 1) : 0 < connateBrooksCoreyRelPermOil lam swc s := by
  rw [connateBrooksCoreyRelPermOil_def]
  refine ConservationLaw.brooksCoreyRelPermOil_pos hlam ⟨effectiveSaturation_nonneg hswc s, ?_⟩
  rw [effectiveSaturation_eq_max hswc]
  exact max_lt zero_lt_one ((div_lt_one (sub_pos.2 hswc)).2 (sub_lt_sub_right hs swc))

/-- Global continuity of `connateBrooksCoreyRelPermOil` on $\mathbb{R}$ when $\lambda > 0$ and
$s_{wc} < 1$. -/
theorem continuous_connateBrooksCoreyRelPermOil {lam swc : ℝ} (hlam : 0 < lam)
    (hswc : swc < 1) : Continuous (connateBrooksCoreyRelPermOil lam swc) := by
  have heq : connateBrooksCoreyRelPermOil lam swc =
      fun s ↦ (1 - effectiveSaturation swc s) ^ 2 *
        (1 - (effectiveSaturation swc s) ^ (2 / lam + 1)) :=
    funext (connateBrooksCoreyRelPermOil_eq_mul lam swc)
  rw [heq]
  exact ((continuous_const.sub (continuous_effectiveSaturation hswc)).pow 2).mul
    (continuous_const.sub ((continuous_effectiveSaturation hswc).rpow_const fun _ ↦
      Or.inr (by positivity)))

/-- Strict antitonicity of `connateBrooksCoreyRelPermOil` on $[s_{wc}, 1]$ when $\lambda > 0$. -/
theorem strictAntiOn_connateBrooksCoreyRelPermOil {lam swc : ℝ} (hlam : 0 < lam) :
    StrictAntiOn (connateBrooksCoreyRelPermOil lam swc) (Icc swc 1) := by
  intro s₁ hs₁ s₂ hs₂ hlt
  have hswc : swc < 1 := hs₁.1.trans_lt (hlt.trans_le hs₂.2)
  exact ConservationLaw.strictAntiOn_brooksCoreyRelPermOil hlam
    (effectiveSaturation_mem_Icc hswc hs₁.2) (effectiveSaturation_mem_Icc hswc hs₂.2)
    (strictMonoOn_effectiveSaturation swc hs₁ hs₂ hlt)

/-- Connate-water Brooks–Corey water fractional flow
$f_w(s) = \frac{k_{rw}(s) / \mu_w}{k_{rw}(s) / \mu_w + k_{ro}(s) / \mu_o}$ with pore-size
distribution index $\lambda$, connate water saturation $s_{wc}$, and phase viscosities
$\mu_w, \mu_o$. -/
def connateBrooksCoreyFlow (lam swc μw μo s : ℝ) : ℝ :=
  ConservationLaw.brooksCoreyFlow lam μw μo (effectiveSaturation swc s)

/-- Defining composition formula for `connateBrooksCoreyFlow`. -/
theorem connateBrooksCoreyFlow_def (lam swc μw μo s : ℝ) :
    connateBrooksCoreyFlow lam swc μw μo s =
      ConservationLaw.brooksCoreyFlow lam μw μo (effectiveSaturation swc s) := by rfl

/-- Explicit mobility-ratio representation of `connateBrooksCoreyFlow` in terms of
`connateBrooksCoreyRelPermWater` and `connateBrooksCoreyRelPermOil`. -/
theorem connateBrooksCoreyFlow_eq_div (lam swc μw μo s : ℝ) :
    connateBrooksCoreyFlow lam swc μw μo s =
      (connateBrooksCoreyRelPermWater lam swc s / μw) /
        (connateBrooksCoreyRelPermWater lam swc s / μw +
          connateBrooksCoreyRelPermOil lam swc s / μo) := by
  rw [connateBrooksCoreyFlow_def, ConservationLaw.brooksCoreyFlow_def,
    connateBrooksCoreyRelPermWater_def, connateBrooksCoreyRelPermOil_def]

/-- Below or at connate water saturation $s \le s_{wc}$ with $s_{wc} < 1$, $\mu_w > 0$,
$\mu_o > 0$, and $\lambda > 0$, the water fractional flow vanishes. -/
theorem connateBrooksCoreyFlow_of_le {lam swc μw μo s : ℝ} (hlam : 0 < lam) (hswc : swc < 1)
    (hμw : 0 < μw) (hμo : 0 < μo) (hs : s ≤ swc) :
    connateBrooksCoreyFlow lam swc μw μo s = 0 := by
  have _ := hμw
  have _ := hμo
  rw [connateBrooksCoreyFlow_def, effectiveSaturation_of_le hswc hs,
    ConservationLaw.brooksCoreyFlow_zero hlam]

/-- At $s = 0$ with $0 \le s_{wc} < 1$, $\lambda > 0$, $\mu_w > 0$, and $\mu_o > 0$, the water
fractional flow vanishes. -/
theorem connateBrooksCoreyFlow_zero {lam swc μw μo : ℝ} (hlam : 0 < lam) (hswc0 : 0 ≤ swc)
    (hswc1 : swc < 1) (hμw : 0 < μw) (hμo : 0 < μo) :
    connateBrooksCoreyFlow lam swc μw μo 0 = 0 :=
  connateBrooksCoreyFlow_of_le hlam hswc1 hμw hμo hswc0

/-- At full water saturation $s = 1$ with $\lambda > 0$, $s_{wc} < 1$, $\mu_w > 0$, and
$\mu_o > 0$, the water fractional flow equals $1$. -/
theorem connateBrooksCoreyFlow_one {lam swc μw μo : ℝ} (hlam : 0 < lam) (hswc : swc < 1)
    (hμw : 0 < μw) (hμo : 0 < μo) :
    connateBrooksCoreyFlow lam swc μw μo 1 = 1 := by
  have _ := hlam
  have _ := hμo
  rw [connateBrooksCoreyFlow_def, effectiveSaturation_one hswc,
    ConservationLaw.brooksCoreyFlow_one lam hμw.ne' μo]

/-- At $s_{wc} = 0$, `connateBrooksCoreyFlow` agrees with `ConservationLaw.brooksCoreyFlow` for
all $s \ge 0$. -/
theorem connateBrooksCoreyFlow_zero_swc (lam μw μo : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    connateBrooksCoreyFlow lam 0 μw μo s = ConservationLaw.brooksCoreyFlow lam μw μo s := by
  rw [connateBrooksCoreyFlow_def, effectiveSaturation_zero hs]

/-- Set-level bridge on $[0, \infty)$ between `connateBrooksCoreyFlow` at $s_{wc} = 0$ and
`ConservationLaw.brooksCoreyFlow`. -/
theorem eqOn_connateBrooksCoreyFlow_zero (lam μw μo : ℝ) :
    EqOn (connateBrooksCoreyFlow lam 0 μw μo) (ConservationLaw.brooksCoreyFlow lam μw μo)
      (Ici 0) :=
  fun _ hs ↦ connateBrooksCoreyFlow_zero_swc lam μw μo hs

/-- Nonnegativity of `connateBrooksCoreyFlow` for $\lambda > 0$, $s_{wc} < 1$, $\mu_w > 0$,
$\mu_o > 0$, and $s \le 1$. -/
theorem connateBrooksCoreyFlow_nonneg {lam swc μw μo s : ℝ} (hlam : 0 < lam) (hswc : swc < 1)
    (hμw : 0 < μw) (hμo : 0 < μo) (hs : s ≤ 1) :
    0 ≤ connateBrooksCoreyFlow lam swc μw μo s :=
  ConservationLaw.brooksCoreyFlow_nonneg hlam hμw hμo (effectiveSaturation_mem_Icc hswc hs)

/-- Upper bound $f_w(s) \le 1$ on `connateBrooksCoreyFlow` for $\lambda > 0$, $s_{wc} < 1$,
$\mu_w > 0$, $\mu_o > 0$, and $s \le 1$. -/
theorem connateBrooksCoreyFlow_le_one {lam swc μw μo s : ℝ} (hlam : 0 < lam) (hswc : swc < 1)
    (hμw : 0 < μw) (hμo : 0 < μo) (hs : s ≤ 1) :
    connateBrooksCoreyFlow lam swc μw μo s ≤ 1 :=
  ConservationLaw.brooksCoreyFlow_le_one hlam hμw hμo (effectiveSaturation_mem_Icc hswc hs)

/-- Unit-interval range bound $f_w(s) \in [0, 1]$ for `connateBrooksCoreyFlow`. -/
theorem connateBrooksCoreyFlow_mem_Icc {lam swc μw μo s : ℝ} (hlam : 0 < lam) (hswc : swc < 1)
    (hμw : 0 < μw) (hμo : 0 < μo) (hs : s ≤ 1) :
    connateBrooksCoreyFlow lam swc μw μo s ∈ Icc 0 1 :=
  ⟨connateBrooksCoreyFlow_nonneg hlam hswc hμw hμo hs,
    connateBrooksCoreyFlow_le_one hlam hswc hμw hμo hs⟩

/-- Strict interior range bound $f_w(s) \in (0, 1)$ on the open mobile-water interval
$(s_{wc}, 1)$. -/
theorem connateBrooksCoreyFlow_mem_Ioo {lam swc μw μo s : ℝ} (hlam : 0 < lam) (hμw : 0 < μw)
    (hμo : 0 < μo) (hs : s ∈ Ioo swc 1) :
    connateBrooksCoreyFlow lam swc μw μo s ∈ Ioo 0 1 :=
  ConservationLaw.brooksCoreyFlow_mem_Ioo hlam hμw hμo (effectiveSaturation_mem_Ioo hs)

/-- Continuity of `connateBrooksCoreyFlow` on $[0, 1]$ for $\lambda > 0$, $s_{wc} < 1$,
$\mu_w > 0$, and $\mu_o > 0$. -/
theorem continuousOn_connateBrooksCoreyFlow {lam swc μw μo : ℝ} (hlam : 0 < lam)
    (hswc : swc < 1) (hμw : 0 < μw) (hμo : 0 < μo) :
    ContinuousOn (connateBrooksCoreyFlow lam swc μw μo) (Icc 0 1) :=
  (ConservationLaw.continuousOn_brooksCoreyFlow hlam hμw hμo).comp
    (continuousOn_effectiveSaturation hswc) fun _ hs ↦ effectiveSaturation_mem_Icc hswc hs.2

/-- Continuity of `connateBrooksCoreyFlow` on $[s_{wc}, 1]$ for $\lambda > 0$, $s_{wc} < 1$,
$\mu_w > 0$, and $\mu_o > 0$. -/
theorem continuousOn_connateBrooksCoreyFlow_Icc_swc {lam swc μw μo : ℝ} (hlam : 0 < lam)
    (hswc : swc < 1) (hμw : 0 < μw) (hμo : 0 < μo) :
    ContinuousOn (connateBrooksCoreyFlow lam swc μw μo) (Icc swc 1) :=
  (ConservationLaw.continuousOn_brooksCoreyFlow hlam hμw hμo).comp
    (continuousOn_effectiveSaturation hswc) fun _ hs ↦ effectiveSaturation_mem_Icc hswc hs.2

/-- Monotonicity of `connateBrooksCoreyFlow` on $[0, 1]$ across the clamped and mobile saturation
regimes for $\lambda > 0$, $s_{wc} < 1$, $\mu_w > 0$, and $\mu_o > 0$. -/
theorem monotoneOn_connateBrooksCoreyFlow {lam swc μw μo : ℝ} (hlam : 0 < lam)
    (hswc : swc < 1) (hμw : 0 < μw) (hμo : 0 < μo) :
    MonotoneOn (connateBrooksCoreyFlow lam swc μw μo) (Icc 0 1) :=
  fun _ hs₁ _ hs₂ hle ↦ (ConservationLaw.strictMonoOn_brooksCoreyFlow hlam hμw hμo).monotoneOn
    (effectiveSaturation_mem_Icc hswc hs₁.2) (effectiveSaturation_mem_Icc hswc hs₂.2)
    (monotone_effectiveSaturation hswc hle)

/-- Strict monotonicity of `connateBrooksCoreyFlow` on $[s_{wc}, 1]$ for $\lambda > 0$,
$\mu_w > 0$, and $\mu_o > 0$. -/
theorem strictMonoOn_connateBrooksCoreyFlow {lam swc μw μo : ℝ} (hlam : 0 < lam) (hμw : 0 < μw)
    (hμo : 0 < μo) : StrictMonoOn (connateBrooksCoreyFlow lam swc μw μo) (Icc swc 1) := by
  intro s₁ hs₁ s₂ hs₂ hlt
  have hswc : swc < 1 := hs₁.1.trans_lt (hlt.trans_le hs₂.2)
  exact ConservationLaw.strictMonoOn_brooksCoreyFlow hlam hμw hμo
    (effectiveSaturation_mem_Icc hswc hs₁.2) (effectiveSaturation_mem_Icc hswc hs₂.2)
    (strictMonoOn_effectiveSaturation swc hs₁ hs₂ hlt)

/-- Connate-water Brooks–Corey oil fractional flow $f_o(s) = 1 - f_w(s)$. -/
def connateOilFractionalFlow (lam swc μw μo s : ℝ) : ℝ :=
  1 - connateBrooksCoreyFlow lam swc μw μo s

/-- Defining phase-complement formula for `connateOilFractionalFlow`. -/
theorem connateOilFractionalFlow_def (lam swc μw μo s : ℝ) :
    connateOilFractionalFlow lam swc μw μo s =
      1 - connateBrooksCoreyFlow lam swc μw μo s := by rfl

/-- Phase fractional flow conservation $f_o(s) + f_w(s) = 1$. -/
@[simp, grind =]
theorem connateOilFractionalFlow_add (lam swc μw μo s : ℝ) :
    connateOilFractionalFlow lam swc μw μo s + connateBrooksCoreyFlow lam swc μw μo s = 1 :=
  sub_add_cancel 1 _

/-- Commuted phase fractional flow conservation $f_w(s) + f_o(s) = 1$. -/
@[simp, grind =]
theorem add_connateOilFractionalFlow (lam swc μw μo s : ℝ) :
    connateBrooksCoreyFlow lam swc μw μo s + connateOilFractionalFlow lam swc μw μo s = 1 :=
  add_sub_cancel _ 1

/-- Below or at connate water saturation $s \le s_{wc}$ with $s_{wc} < 1$, $\mu_w > 0$,
$\mu_o > 0$, and $\lambda > 0$, the oil fractional flow equals $1$. -/
theorem connateOilFractionalFlow_of_le {lam swc μw μo s : ℝ} (hlam : 0 < lam) (hswc : swc < 1)
    (hμw : 0 < μw) (hμo : 0 < μo) (hs : s ≤ swc) :
    connateOilFractionalFlow lam swc μw μo s = 1 := by
  rw [connateOilFractionalFlow_def, connateBrooksCoreyFlow_of_le hlam hswc hμw hμo hs, sub_zero]

/-- At $s = 0$ with $0 \le s_{wc} < 1$, $\lambda > 0$, $\mu_w > 0$, and $\mu_o > 0$, the oil
fractional flow equals $1$. -/
theorem connateOilFractionalFlow_zero {lam swc μw μo : ℝ} (hlam : 0 < lam) (hswc0 : 0 ≤ swc)
    (hswc1 : swc < 1) (hμw : 0 < μw) (hμo : 0 < μo) :
    connateOilFractionalFlow lam swc μw μo 0 = 1 :=
  connateOilFractionalFlow_of_le hlam hswc1 hμw hμo hswc0

/-- At full water saturation $s = 1$ with $\lambda > 0$, $s_{wc} < 1$, $\mu_w > 0$, and
$\mu_o > 0$, the oil fractional flow vanishes. -/
theorem connateOilFractionalFlow_one {lam swc μw μo : ℝ} (hlam : 0 < lam) (hswc : swc < 1)
    (hμw : 0 < μw) (hμo : 0 < μo) :
    connateOilFractionalFlow lam swc μw μo 1 = 0 := by
  rw [connateOilFractionalFlow_def, connateBrooksCoreyFlow_one hlam hswc hμw hμo, sub_self]

/-- Unit-interval range bound $f_o(s) \in [0, 1]$ for `connateOilFractionalFlow`. -/
theorem connateOilFractionalFlow_mem_Icc {lam swc μw μo s : ℝ} (hlam : 0 < lam)
    (hswc : swc < 1) (hμw : 0 < μw) (hμo : 0 < μo) (hs : s ≤ 1) :
    connateOilFractionalFlow lam swc μw μo s ∈ Icc 0 1 := by
  rw [connateOilFractionalFlow_def]
  exact ⟨sub_nonneg.2 (connateBrooksCoreyFlow_le_one hlam hswc hμw hμo hs),
    sub_le_self 1 (connateBrooksCoreyFlow_nonneg hlam hswc hμw hμo hs)⟩

/-- Strict interior range bound $f_o(s) \in (0, 1)$ on the open mobile-water interval
$(s_{wc}, 1)$. -/
theorem connateOilFractionalFlow_mem_Ioo {lam swc μw μo s : ℝ} (hlam : 0 < lam) (hμw : 0 < μw)
    (hμo : 0 < μo) (hs : s ∈ Ioo swc 1) :
    connateOilFractionalFlow lam swc μw μo s ∈ Ioo 0 1 := by
  have hfw := connateBrooksCoreyFlow_mem_Ioo hlam hμw hμo hs
  rw [connateOilFractionalFlow_def]
  exact ⟨sub_pos.2 hfw.2, sub_lt_self 1 hfw.1⟩

/-- Mobility-ratio identity $f_o(s) = \frac{k_{ro}(s) / \mu_o}{k_{rw}(s) / \mu_w +
k_{ro}(s) / \mu_o}$ for `connateOilFractionalFlow` when $\lambda > 0$, $s_{wc} < 1$,
$\mu_w > 0$, $\mu_o > 0$, and $s \le 1$. -/
theorem connateOilFractionalFlow_eq_div {lam swc μw μo s : ℝ} (hlam : 0 < lam) (hswc : swc < 1)
    (hμw : 0 < μw) (hμo : 0 < μo) (hs : s ≤ 1) :
    connateOilFractionalFlow lam swc μw μo s =
      (connateBrooksCoreyRelPermOil lam swc s / μo) /
        (connateBrooksCoreyRelPermWater lam swc s / μw +
          connateBrooksCoreyRelPermOil lam swc s / μo) := by
  have hse : effectiveSaturation swc s ∈ Icc 0 1 := effectiveSaturation_mem_Icc hswc hs
  have hpos : 0 < connateBrooksCoreyRelPermWater lam swc s / μw +
      connateBrooksCoreyRelPermOil lam swc s / μo := by
    rw [connateBrooksCoreyRelPermWater_def, connateBrooksCoreyRelPermOil_def]
    rcases eq_or_lt_of_le hse.1 with h0 | hgt
    · rw [← h0, ConservationLaw.brooksCoreyRelPermWater_zero hlam,
        ConservationLaw.brooksCoreyRelPermOil_zero hlam]
      positivity
    · exact add_pos_of_pos_of_nonneg
        (div_pos (ConservationLaw.brooksCoreyRelPermWater_pos lam hgt) hμw)
        (div_nonneg (ConservationLaw.brooksCoreyRelPermOil_nonneg hlam hse) hμo.le)
  rw [connateOilFractionalFlow_def, connateBrooksCoreyFlow_eq_div, one_sub_div hpos.ne',
    add_sub_cancel_left]

/-- Continuity of `connateOilFractionalFlow` on $[0, 1]$ for $\lambda > 0$, $s_{wc} < 1$,
$\mu_w > 0$, and $\mu_o > 0$. -/
theorem continuousOn_connateOilFractionalFlow {lam swc μw μo : ℝ} (hlam : 0 < lam)
    (hswc : swc < 1) (hμw : 0 < μw) (hμo : 0 < μo) :
    ContinuousOn (connateOilFractionalFlow lam swc μw μo) (Icc 0 1) :=
  continuousOn_const.sub (continuousOn_connateBrooksCoreyFlow hlam hswc hμw hμo)

/-- Antitonicity of `connateOilFractionalFlow` on $[0, 1]$ for $\lambda > 0$, $s_{wc} < 1$,
$\mu_w > 0$, and $\mu_o > 0$. -/
theorem antitoneOn_connateOilFractionalFlow {lam swc μw μo : ℝ} (hlam : 0 < lam)
    (hswc : swc < 1) (hμw : 0 < μw) (hμo : 0 < μo) :
    AntitoneOn (connateOilFractionalFlow lam swc μw μo) (Icc 0 1) :=
  fun _ hs₁ _ hs₂ hle ↦ sub_le_sub_left
    (monotoneOn_connateBrooksCoreyFlow hlam hswc hμw hμo hs₁ hs₂ hle) 1

/-- Strict antitonicity of `connateOilFractionalFlow` on $[s_{wc}, 1]$ for $\lambda > 0$,
$\mu_w > 0$, and $\mu_o > 0$. -/
theorem strictAntiOn_connateOilFractionalFlow {lam swc μw μo : ℝ} (hlam : 0 < lam)
    (hμw : 0 < μw) (hμo : 0 < μo) :
    StrictAntiOn (connateOilFractionalFlow lam swc μw μo) (Icc swc 1) :=
  fun _ hs₁ _ hs₂ hlt ↦ sub_lt_sub_left
    (strictMonoOn_connateBrooksCoreyFlow hlam hμw hμo hs₁ hs₂ hlt) 1

end ConnateBrooksCorey

end Papers.arxiv_2207_05625

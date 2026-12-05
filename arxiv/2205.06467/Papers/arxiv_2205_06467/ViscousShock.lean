module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry E. Pelinovsky, Bjorn de Rijk,
   "Extinction of multiple shocks in the modular Burgers equation", arXiv:2205.06467 (2022-06-16),
   https://arxiv.org/abs/2205.06467, DOI: https://doi.org/10.1007/s11071-022-07873-x. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Papers.arxiv_2205_06467.ModularBurgers

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Single-Interface Traveling Viscous Shocks in the Modular Burgers' Equation

This module constructs and analyzes the exact family of single-interface traveling viscous shock
solutions $u(t, x) = U_c(x - c t)$ of the modular Burgers' equation connecting asymptotic states
$U_- < 0 < U_+$.

We define the wave speed $c = -(U_+ + U_-) / (U_+ - U_-)$ and piecewise exponential profile $U_c$,
establish the sub-characteristic bound $|c| < 1$, global $C^1(\mathbb{R})$ regularity, smoothness
and continuity of $U_c''$ away from the interface $\xi_0$, strict monotonicity, spatial limits at
$\pm \infty$, the exact second-derivative jump condition
$[U_c'']^+_-(\xi_0) = -2 |U_c'(\xi_0)|$ (with discontinuity of $U_c''$ at $\xi_0$), and
classical PDE satisfaction away from the moving interface $x = \xi_0 + c t$.

## Main declarations

* `Papers.arxiv_2205_06467.viscousShockSpeed`,
  `Papers.arxiv_2205_06467.one_add_viscousShockSpeed_eq`,
  `Papers.arxiv_2205_06467.one_sub_viscousShockSpeed_eq`,
  `Papers.arxiv_2205_06467.abs_viscousShockSpeed_lt_one`: traveling viscous shock speed and
  exponential decay rates.
* `Papers.arxiv_2205_06467.viscousShockProfile`,
  `Papers.arxiv_2205_06467.odd_viscousShockProfile_neg_self`,
  `Papers.arxiv_2205_06467.strictMono_viscousShockProfile`,
  `Papers.arxiv_2205_06467.tendsto_viscousShockProfile_atTop`,
  `Papers.arxiv_2205_06467.tendsto_viscousShockProfile_atBot`: piecewise exponential
  single-interface shock profile, oddness for $U_- = -U_+$, strict monotonicity, and asymptotics.
* `Papers.arxiv_2205_06467.contDiff_viscousShockProfile`,
  `Papers.arxiv_2205_06467.contDiffOn_viscousShockProfile_Ioi`,
  `Papers.arxiv_2205_06467.contDiffOn_viscousShockProfile_Iio`,
  `Papers.arxiv_2205_06467.deriv_viscousShockProfile_self`,
  `Papers.arxiv_2205_06467.tendsto_deriv2_viscousShockProfile_nhdsGT`,
  `Papers.arxiv_2205_06467.tendsto_deriv2_viscousShockProfile_nhdsLT`,
  `Papers.arxiv_2205_06467.viscousShockProfile_deriv2_jump`,
  `Papers.arxiv_2205_06467.continuousAt_deriv2_viscousShockProfile_of_ne`,
  `Papers.arxiv_2205_06467.not_continuousAt_deriv2_viscousShockProfile_self`: $C^1(\mathbb{R})$
  regularity, interface second-derivative jump relation, and piecewise continuity of $U_c''$.
* `Papers.arxiv_2205_06467.viscousShockWave`,
  `Papers.arxiv_2205_06467.contDiff_viscousShockWave`,
  `Papers.arxiv_2205_06467.modularBurgersResidual_viscousShockWave_eq_zero`: traveling shock wave
  and classical PDE satisfaction away from $x = \xi_0 + c t$.

## Source correspondence

- Paper: Dmitry E. Pelinovsky and Björn de Rijk, *Extinction of multiple shocks in the modular
  Burgers' equation* (`MBevaporation7.tex`, `arXiv:2205.06467`, updated 2022-06-16).
- `\label{shock}`, `\label{speed}` (Section 1): `viscousShockSpeed`, `viscousShockProfile`,
  `viscousShockWave`, `tendsto_viscousShockProfile_atTop`, `tendsto_viscousShockProfile_atBot`,
  `modularBurgersResidual_viscousShockWave_eq_zero`.
- `\label{interface-ode}` (Section 1): `contDiff_viscousShockProfile`,
  `tendsto_deriv2_viscousShockProfile_nhdsGT`, `tendsto_deriv2_viscousShockProfile_nhdsLT`,
  `viscousShockProfile_deriv2_jump`, `continuousAt_deriv2_viscousShockProfile_of_ne`,
  `not_continuousAt_deriv2_viscousShockProfile_self`.

## Formalization notes

See `Papers/arxiv_2205_06467/README.md` (`## Formalization Notes`) for the sign discrepancy in
the displayed PDE for $z(t, x) = 1 - u(t, x)$ in Subsection 3.1 (`MBevaporation7.tex`, line 235)
of `arXiv:2205.06467` (updated 2022-06-16).
-/

public section

noncomputable section

namespace Papers.arxiv_2205_06467

open Filter Set Topology

/-! ### Traveling viscous shock speed -/

section ViscousShockSpeed

/-- Propagation speed $c = -(U_+ + U_-) / (U_+ - U_-)$ of a single-interface traveling viscous
shock connecting asymptotic states $U_-$ at $-\infty$ and $U_+$ at $+\infty$. -/
def viscousShockSpeed (uPos uNeg : ℝ) : ℝ :=
  -(uPos + uNeg) / (uPos - uNeg)

theorem viscousShockSpeed_def (uPos uNeg : ℝ) :
    viscousShockSpeed uPos uNeg = -(uPos + uNeg) / (uPos - uNeg) := by
  rfl

@[simp, grind =]
theorem viscousShockSpeed_neg_self (uPos : ℝ) :
    viscousShockSpeed uPos (-uPos) = 0 := by
  simp [viscousShockSpeed_def]

@[simp, grind =]
theorem viscousShockSpeed_self_neg (uNeg : ℝ) :
    viscousShockSpeed (-uNeg) uNeg = 0 := by
  simp [viscousShockSpeed_def]

/-- Reversing and negating the asymptotic states negates the shock propagation speed. -/
theorem viscousShockSpeed_neg_swap (uPos uNeg : ℝ) :
    viscousShockSpeed (-uNeg) (-uPos) = -viscousShockSpeed uPos uNeg := by
  rw [viscousShockSpeed_def, viscousShockSpeed_def]
  ring

private lemma shock_sub_pos {uPos uNeg : ℝ} (huNeg : uNeg < 0) (huPos : 0 < uPos) :
    0 < uPos - uNeg :=
  _root_.sub_pos.mpr (huNeg.trans huPos)

/-- Identity $1 + c = -2 U_- / (U_+ - U_-)$ for the viscous shock speed when $U_- < 0 < U_+$. -/
theorem one_add_viscousShockSpeed_eq {uPos uNeg : ℝ} (huNeg : uNeg < 0) (huPos : 0 < uPos) :
    1 + viscousShockSpeed uPos uNeg = -2 * uNeg / (uPos - uNeg) := by
  have hden : uPos - uNeg ≠ 0 := (shock_sub_pos huNeg huPos).ne'
  rw [viscousShockSpeed_def]
  field_simp [hden]
  ring

/-- Positivity $0 < 1 + c$ of the right exponential decay rate when $U_- < 0 < U_+$. -/
theorem one_add_viscousShockSpeed_pos {uPos uNeg : ℝ} (huNeg : uNeg < 0) (huPos : 0 < uPos) :
    0 < 1 + viscousShockSpeed uPos uNeg := by
  rw [one_add_viscousShockSpeed_eq huNeg huPos]
  exact div_pos (by linarith) (shock_sub_pos huNeg huPos)

/-- Identity $1 - c = 2 U_+ / (U_+ - U_-)$ for the viscous shock speed when $U_- < 0 < U_+$. -/
theorem one_sub_viscousShockSpeed_eq {uPos uNeg : ℝ} (huNeg : uNeg < 0) (huPos : 0 < uPos) :
    1 - viscousShockSpeed uPos uNeg = 2 * uPos / (uPos - uNeg) := by
  have hden : uPos - uNeg ≠ 0 := (shock_sub_pos huNeg huPos).ne'
  rw [viscousShockSpeed_def]
  field_simp [hden]
  ring

/-- Positivity $0 < 1 - c$ of the left exponential decay rate when $U_- < 0 < U_+$. -/
theorem one_sub_viscousShockSpeed_pos {uPos uNeg : ℝ} (huNeg : uNeg < 0) (huPos : 0 < uPos) :
    0 < 1 - viscousShockSpeed uPos uNeg := by
  rw [one_sub_viscousShockSpeed_eq huNeg huPos]
  exact div_pos (by linarith) (shock_sub_pos huNeg huPos)

/-- Lower speed bound $-1 < c$ when $U_- < 0 < U_+$. -/
theorem neg_one_lt_viscousShockSpeed {uPos uNeg : ℝ} (huNeg : uNeg < 0) (huPos : 0 < uPos) :
    -1 < viscousShockSpeed uPos uNeg := by
  linarith [one_add_viscousShockSpeed_pos huNeg huPos]

/-- Upper speed bound $c < 1$ when $U_- < 0 < U_+$. -/
theorem viscousShockSpeed_lt_one {uPos uNeg : ℝ} (huNeg : uNeg < 0) (huPos : 0 < uPos) :
    viscousShockSpeed uPos uNeg < 1 := by
  linarith [one_sub_viscousShockSpeed_pos huNeg huPos]

/-- Sub-characteristic speed bound $|c| < 1$ for any traveling viscous shock with
$U_- < 0 < U_+$. -/
theorem abs_viscousShockSpeed_lt_one {uPos uNeg : ℝ} (huNeg : uNeg < 0) (huPos : 0 < uPos) :
    |viscousShockSpeed uPos uNeg| < 1 :=
  abs_lt.mpr ⟨neg_one_lt_viscousShockSpeed huNeg huPos, viscousShockSpeed_lt_one huNeg huPos⟩

end ViscousShockSpeed

/-! ### Single-interface viscous shock profile: sign, monotonicity, and asymptotics -/

section ViscousShockProfile

/-- Piecewise exponential profile $U_c(\xi)$ of the single-interface traveling viscous shock with
interface $\xi_0 \in \mathbb{R}$ and asymptotic limits $U_-$ at $-\infty$ and $U_+$ at $+\infty$. -/
def viscousShockProfile (uPos uNeg ξ₀ ξ : ℝ) : ℝ :=
  if ξ₀ < ξ then
    uPos * (1 - Real.exp ((1 + viscousShockSpeed uPos uNeg) * (ξ₀ - ξ)))
  else
    uNeg * (1 - Real.exp ((1 - viscousShockSpeed uPos uNeg) * (ξ - ξ₀)))

theorem viscousShockProfile_def (uPos uNeg ξ₀ ξ : ℝ) :
    viscousShockProfile uPos uNeg ξ₀ ξ =
      if ξ₀ < ξ then
        uPos * (1 - Real.exp ((1 + viscousShockSpeed uPos uNeg) * (ξ₀ - ξ)))
      else
        uNeg * (1 - Real.exp ((1 - viscousShockSpeed uPos uNeg) * (ξ - ξ₀))) := by
  rfl

/-- Right-branch evaluation of `viscousShockProfile` for $\xi_0 < \xi$. -/
theorem viscousShockProfile_of_lt {uPos uNeg ξ₀ ξ : ℝ} (hξ : ξ₀ < ξ) :
    viscousShockProfile uPos uNeg ξ₀ ξ =
      uPos * (1 - Real.exp ((1 + viscousShockSpeed uPos uNeg) * (ξ₀ - ξ))) := by
  simp [viscousShockProfile_def, hξ]

/-- Left-branch evaluation of `viscousShockProfile` for $\xi \le \xi_0$. -/
theorem viscousShockProfile_of_le {uPos uNeg ξ₀ ξ : ℝ} (hξ : ξ ≤ ξ₀) :
    viscousShockProfile uPos uNeg ξ₀ ξ =
      uNeg * (1 - Real.exp ((1 - viscousShockSpeed uPos uNeg) * (ξ - ξ₀))) := by
  simp [viscousShockProfile_def, not_lt.mpr hξ]

@[simp, grind =]
theorem viscousShockProfile_self (uPos uNeg ξ₀ : ℝ) :
    viscousShockProfile uPos uNeg ξ₀ ξ₀ = 0 := by
  simp [viscousShockProfile_def]

/-- Spatial odd reflection symmetry of `viscousShockProfile` under $(U_+, U_-, \xi_0, \xi) \mapsto
(-U_-, -U_+, -\xi_0, -\xi)$. -/
theorem viscousShockProfile_neg_swap (uPos uNeg ξ₀ ξ : ℝ) :
    viscousShockProfile (-uNeg) (-uPos) (-ξ₀) (-ξ) = -viscousShockProfile uPos uNeg ξ₀ ξ := by
  rcases lt_trichotomy ξ ξ₀ with hlt | h_eq | hgt
  · rw [viscousShockProfile_of_lt (by linarith : -ξ₀ < -ξ),
      viscousShockProfile_of_le hlt.le, viscousShockSpeed_neg_swap]
    have hexp : (1 + -viscousShockSpeed uPos uNeg) * (-ξ₀ - -ξ) =
        (1 - viscousShockSpeed uPos uNeg) * (ξ - ξ₀) := by ring
    rw [hexp]
    ring
  · subst h_eq
    simp
  · rw [viscousShockProfile_of_le (by linarith : -ξ ≤ -ξ₀),
      viscousShockProfile_of_lt hgt, viscousShockSpeed_neg_swap]
    have hexp : (1 - -viscousShockSpeed uPos uNeg) * (-ξ - -ξ₀) =
        (1 + viscousShockSpeed uPos uNeg) * (ξ₀ - ξ) := by ring
    rw [hexp]
    ring

/-- The symmetric stationary viscous shock profile with $U_- = -U_+$ and interface $\xi_0 = 0$ is
an odd function on $\mathbb{R}$. -/
theorem odd_viscousShockProfile_neg_self (uPos : ℝ) :
    Function.Odd (viscousShockProfile uPos (-uPos) 0) := by
  intro ξ
  simpa using viscousShockProfile_neg_swap uPos (-uPos) 0 ξ

/-- For $U_- < 0 < U_+$, the shock profile is strictly positive to the right of $\xi_0$. -/
theorem viscousShockProfile_pos_of_gt {uPos uNeg : ℝ} (huNeg : uNeg < 0) (huPos : 0 < uPos)
    {ξ₀ ξ : ℝ} (hξ : ξ₀ < ξ) :
    0 < viscousShockProfile uPos uNeg ξ₀ ξ := by
  rw [viscousShockProfile_of_lt hξ]
  have hexp_neg : (1 + viscousShockSpeed uPos uNeg) * (ξ₀ - ξ) < 0 :=
    mul_neg_of_pos_of_neg (one_add_viscousShockSpeed_pos huNeg huPos) (sub_neg.mpr hξ)
  have hexp_lt : Real.exp ((1 + viscousShockSpeed uPos uNeg) * (ξ₀ - ξ)) < 1 :=
    Real.exp_lt_one_iff.mpr hexp_neg
  exact mul_pos huPos (by linarith)

/-- For $U_- < 0 < U_+$, the shock profile is strictly negative to the left of $\xi_0$. -/
theorem viscousShockProfile_neg_of_lt {uPos uNeg : ℝ} (huNeg : uNeg < 0) (huPos : 0 < uPos)
    {ξ₀ ξ : ℝ} (hξ : ξ < ξ₀) :
    viscousShockProfile uPos uNeg ξ₀ ξ < 0 := by
  rw [viscousShockProfile_of_le hξ.le]
  have hexp_neg : (1 - viscousShockSpeed uPos uNeg) * (ξ - ξ₀) < 0 :=
    mul_neg_of_pos_of_neg (one_sub_viscousShockSpeed_pos huNeg huPos) (sub_neg.mpr hξ)
  have hexp_lt : Real.exp ((1 - viscousShockSpeed uPos uNeg) * (ξ - ξ₀)) < 1 :=
    Real.exp_lt_one_iff.mpr hexp_neg
  exact mul_neg_of_neg_of_pos huNeg (by linarith)

/-- For $U_- < 0 < U_+$, `viscousShockProfile uPos uNeg ξ₀ ξ > 0` holds if and only if
$\xi_0 < \xi$. -/
theorem viscousShockProfile_pos_iff {uPos uNeg : ℝ} (huNeg : uNeg < 0) (huPos : 0 < uPos)
    {ξ₀ ξ : ℝ} :
    0 < viscousShockProfile uPos uNeg ξ₀ ξ ↔ ξ₀ < ξ := by
  refine ⟨fun h ↦ ?_, viscousShockProfile_pos_of_gt huNeg huPos⟩
  rcases lt_trichotomy ξ ξ₀ with hlt | h_eq | hgt
  · exact absurd h (not_lt.mpr (viscousShockProfile_neg_of_lt huNeg huPos hlt).le)
  · subst h_eq
    simp at h
  · exact hgt

/-- For $U_- < 0 < U_+$, `viscousShockProfile uPos uNeg ξ₀ ξ < 0` holds if and only if
$\xi < \xi_0$. -/
theorem viscousShockProfile_neg_iff {uPos uNeg : ℝ} (huNeg : uNeg < 0) (huPos : 0 < uPos)
    {ξ₀ ξ : ℝ} :
    viscousShockProfile uPos uNeg ξ₀ ξ < 0 ↔ ξ < ξ₀ := by
  refine ⟨fun h ↦ ?_, viscousShockProfile_neg_of_lt huNeg huPos⟩
  rcases lt_trichotomy ξ ξ₀ with hlt | h_eq | hgt
  · exact hlt
  · subst h_eq
    simp at h
  · exact absurd h (not_lt.mpr (viscousShockProfile_pos_of_gt huNeg huPos hgt).le)

/-- Single-interface characterization: for $U_- < 0 < U_+$, `viscousShockProfile` vanishes solely
at $\xi = \xi_0$. -/
theorem viscousShockProfile_eq_zero_iff {uPos uNeg : ℝ} (huNeg : uNeg < 0) (huPos : 0 < uPos)
    {ξ₀ ξ : ℝ} :
    viscousShockProfile uPos uNeg ξ₀ ξ = 0 ↔ ξ = ξ₀ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ viscousShockProfile_self uPos uNeg ξ₀⟩
  rcases lt_trichotomy ξ ξ₀ with hlt | h_eq | hgt
  · exact absurd h (viscousShockProfile_neg_of_lt huNeg huPos hlt).ne
  · exact h_eq
  · exact absurd h (viscousShockProfile_pos_of_gt huNeg huPos hgt).ne'

/-- Upper bound $U_c(\xi) < U_+$ everywhere on $\mathbb{R}$ when $U_- < 0 < U_+$. -/
theorem viscousShockProfile_lt_uPos {uPos uNeg : ℝ} (huNeg : uNeg < 0) (huPos : 0 < uPos)
    (ξ₀ ξ : ℝ) :
    viscousShockProfile uPos uNeg ξ₀ ξ < uPos := by
  rcases lt_trichotomy ξ ξ₀ with hlt | h_eq | hgt
  · exact (viscousShockProfile_neg_of_lt huNeg huPos hlt).trans huPos
  · subst h_eq
    simpa using huPos
  · rw [viscousShockProfile_of_lt hgt]
    have hexp_pos : 0 < Real.exp ((1 + viscousShockSpeed uPos uNeg) * (ξ₀ - ξ)) := Real.exp_pos _
    nlinarith

/-- Lower bound $U_- < U_c(\xi)$ everywhere on $\mathbb{R}$ when $U_- < 0 < U_+$. -/
theorem uNeg_lt_viscousShockProfile {uPos uNeg : ℝ} (huNeg : uNeg < 0) (huPos : 0 < uPos)
    (ξ₀ ξ : ℝ) :
    uNeg < viscousShockProfile uPos uNeg ξ₀ ξ := by
  rcases lt_trichotomy ξ ξ₀ with hlt | h_eq | hgt
  · rw [viscousShockProfile_of_le hlt.le]
    have hexp_pos : 0 < Real.exp ((1 - viscousShockSpeed uPos uNeg) * (ξ - ξ₀)) := Real.exp_pos _
    nlinarith
  · subst h_eq
    simpa using huNeg
  · exact huNeg.trans (viscousShockProfile_pos_of_gt huNeg huPos hgt)

/-- For $U_- < 0 < U_+$, the single-interface shock profile $U_c$ is strictly increasing on
$\mathbb{R}$. -/
theorem strictMono_viscousShockProfile {uPos uNeg : ℝ} (huNeg : uNeg < 0) (huPos : 0 < uPos)
    (ξ₀ : ℝ) :
    StrictMono (viscousShockProfile uPos uNeg ξ₀) := by
  intro ξ₁ ξ₂ h12
  rcases lt_or_ge ξ₀ ξ₁ with h₁ | h₁
  · have h₂ : ξ₀ < ξ₂ := h₁.trans h12
    rw [viscousShockProfile_of_lt h₁, viscousShockProfile_of_lt h₂]
    have hrate := one_add_viscousShockSpeed_pos huNeg huPos
    have hexp : Real.exp ((1 + viscousShockSpeed uPos uNeg) * (ξ₀ - ξ₂)) <
        Real.exp ((1 + viscousShockSpeed uPos uNeg) * (ξ₀ - ξ₁)) :=
      Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left (by linarith) hrate)
    nlinarith
  · rcases lt_or_ge ξ₀ ξ₂ with h₂ | h₂
    · have hle : viscousShockProfile uPos uNeg ξ₀ ξ₁ ≤ 0 := by
        rcases h₁.eq_or_lt with h_eq | hlt
        · subst h_eq
          simp
        · exact (viscousShockProfile_neg_of_lt huNeg huPos hlt).le
      exact hle.trans_lt (viscousShockProfile_pos_of_gt huNeg huPos h₂)
    · rw [viscousShockProfile_of_le h₁, viscousShockProfile_of_le h₂]
      have hrate := one_sub_viscousShockSpeed_pos huNeg huPos
      have hexp : Real.exp ((1 - viscousShockSpeed uPos uNeg) * (ξ₁ - ξ₀)) <
          Real.exp ((1 - viscousShockSpeed uPos uNeg) * (ξ₂ - ξ₀)) :=
        Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left (by linarith) hrate)
      nlinarith

/-- Right spatial asymptotic limit $\lim_{\xi \to +\infty} U_c(\xi) = U_+$ when $U_- < 0 < U_+$. -/
theorem tendsto_viscousShockProfile_atTop {uPos uNeg : ℝ} (huNeg : uNeg < 0) (huPos : 0 < uPos)
    (ξ₀ : ℝ) :
    Tendsto (viscousShockProfile uPos uNeg ξ₀) atTop (𝓝 uPos) := by
  have hsub : Tendsto (fun ξ ↦ ξ₀ - ξ) atTop atBot := by
    simpa [sub_eq_add_neg, add_comm] using
      tendsto_atBot_add_const_right atTop ξ₀ tendsto_neg_atTop_atBot
  have hmul : Tendsto (fun ξ ↦ (1 + viscousShockSpeed uPos uNeg) * (ξ₀ - ξ)) atTop atBot :=
    Tendsto.const_mul_atBot (one_add_viscousShockSpeed_pos huNeg huPos) hsub
  have hexp : Tendsto
      (fun ξ ↦ uPos * (1 - Real.exp ((1 + viscousShockSpeed uPos uNeg) * (ξ₀ - ξ))))
      atTop (𝓝 (uPos * (1 - 0))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.sub (Real.tendsto_exp_atBot.comp hmul))
  rw [sub_zero, mul_one] at hexp
  refine hexp.congr' ?_
  filter_upwards [eventually_gt_atTop ξ₀] with ξ hξ
  exact (viscousShockProfile_of_lt hξ).symm

/-- Left spatial asymptotic limit $\lim_{\xi \to -\infty} U_c(\xi) = U_-$ when $U_- < 0 < U_+$. -/
theorem tendsto_viscousShockProfile_atBot {uPos uNeg : ℝ} (huNeg : uNeg < 0) (huPos : 0 < uPos)
    (ξ₀ : ℝ) :
    Tendsto (viscousShockProfile uPos uNeg ξ₀) atBot (𝓝 uNeg) := by
  have hsub : Tendsto (fun ξ ↦ ξ - ξ₀) atBot atBot :=
    tendsto_atBot_add_const_right atBot (-ξ₀) tendsto_id
  have hmul : Tendsto (fun ξ ↦ (1 - viscousShockSpeed uPos uNeg) * (ξ - ξ₀)) atBot atBot :=
    Tendsto.const_mul_atBot (one_sub_viscousShockSpeed_pos huNeg huPos) hsub
  have hexp : Tendsto
      (fun ξ ↦ uNeg * (1 - Real.exp ((1 - viscousShockSpeed uPos uNeg) * (ξ - ξ₀))))
      atBot (𝓝 (uNeg * (1 - 0))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.sub (Real.tendsto_exp_atBot.comp hmul))
  rw [sub_zero, mul_one] at hexp
  refine hexp.congr' ?_
  filter_upwards [eventually_le_atBot ξ₀] with ξ hξ
  exact (viscousShockProfile_of_le hξ).symm

end ViscousShockProfile

/-! ### Global $C^1(\mathbb{R})$ regularity, smooth branches, and interface jump condition -/

section ViscousShockRegularity

private lemma hasDerivAt_rightBranch (uPos uNeg ξ₀ ξ : ℝ) :
    HasDerivAt
      (fun y ↦ uPos * (1 - Real.exp ((1 + viscousShockSpeed uPos uNeg) * (ξ₀ - y))))
      (uPos * (1 + viscousShockSpeed uPos uNeg) *
        Real.exp ((1 + viscousShockSpeed uPos uNeg) * (ξ₀ - ξ)))
      ξ := by
  have hlin : HasDerivAt (fun y ↦ (1 + viscousShockSpeed uPos uNeg) * (ξ₀ - y))
      (-(1 + viscousShockSpeed uPos uNeg)) ξ := by
    have hsub : HasDerivAt (fun y ↦ ξ₀ - y) (0 - 1) ξ :=
      (hasDerivAt_const ξ ξ₀).sub (hasDerivAt_id ξ)
    exact (hsub.const_mul (1 + viscousShockSpeed uPos uNeg)).congr_deriv (by ring)
  have hexp := hlin.exp
  have hsub := (hasDerivAt_const ξ (1 : ℝ)).sub hexp
  exact (hsub.const_mul uPos).congr_deriv (by ring)

private lemma hasDerivAt_leftBranch (uPos uNeg ξ₀ ξ : ℝ) :
    HasDerivAt
      (fun y ↦ uNeg * (1 - Real.exp ((1 - viscousShockSpeed uPos uNeg) * (y - ξ₀))))
      (-uNeg * (1 - viscousShockSpeed uPos uNeg) *
        Real.exp ((1 - viscousShockSpeed uPos uNeg) * (ξ - ξ₀)))
      ξ := by
  have hlin : HasDerivAt (fun y ↦ (1 - viscousShockSpeed uPos uNeg) * (y - ξ₀))
      (1 - viscousShockSpeed uPos uNeg) ξ := by
    have hsub : HasDerivAt (fun y ↦ y - ξ₀) (1 - 0) ξ :=
      (hasDerivAt_id ξ).sub (hasDerivAt_const ξ ξ₀)
    exact (hsub.const_mul (1 - viscousShockSpeed uPos uNeg)).congr_deriv (by ring)
  have hexp := hlin.exp
  have hsub := (hasDerivAt_const ξ (1 : ℝ)).sub hexp
  exact (hsub.const_mul uNeg).congr_deriv (by ring)

/-- Analytic ($C^\omega$) smoothness of `viscousShockProfile` on the right open ray
$(\xi_0, +\infty)$. -/
theorem contDiffOn_viscousShockProfile_Ioi (uPos uNeg ξ₀ : ℝ) :
    ContDiffOn ℝ ⊤ (viscousShockProfile uPos uNeg ξ₀) (Ioi ξ₀) := by
  have hbranch : ContDiff ℝ ⊤
      (fun y ↦ uPos * (1 - Real.exp ((1 + viscousShockSpeed uPos uNeg) * (ξ₀ - y)))) := by
    refine contDiff_const.mul (contDiff_const.sub (Real.contDiff_exp.comp ?_))
    exact contDiff_const.mul (contDiff_const.sub contDiff_id)
  exact hbranch.contDiffOn.congr fun ξ hξ ↦ viscousShockProfile_of_lt hξ

/-- Analytic ($C^\omega$) smoothness of `viscousShockProfile` on the left open ray
$(-\infty, \xi_0)$. -/
theorem contDiffOn_viscousShockProfile_Iio (uPos uNeg ξ₀ : ℝ) :
    ContDiffOn ℝ ⊤ (viscousShockProfile uPos uNeg ξ₀) (Iio ξ₀) := by
  have hbranch : ContDiff ℝ ⊤
      (fun y ↦ uNeg * (1 - Real.exp ((1 - viscousShockSpeed uPos uNeg) * (y - ξ₀)))) := by
    refine contDiff_const.mul (contDiff_const.sub (Real.contDiff_exp.comp ?_))
    exact contDiff_const.mul (contDiff_id.sub contDiff_const)
  exact hbranch.contDiffOn.congr fun ξ hξ ↦ viscousShockProfile_of_le (le_of_lt hξ)

/-- Exact `HasDerivAt` of `viscousShockProfile` for $\xi_0 < \xi$. -/
theorem hasDerivAt_viscousShockProfile_of_gt {uPos uNeg ξ₀ ξ : ℝ} (hξ : ξ₀ < ξ) :
    HasDerivAt (viscousShockProfile uPos uNeg ξ₀)
      (uPos * (1 + viscousShockSpeed uPos uNeg) *
        Real.exp ((1 + viscousShockSpeed uPos uNeg) * (ξ₀ - ξ)))
      ξ := by
  refine (hasDerivAt_rightBranch uPos uNeg ξ₀ ξ).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hξ] with y hy
  exact viscousShockProfile_of_lt hy

/-- First derivative of `viscousShockProfile` on $(\xi_0, +\infty)$. -/
theorem deriv_viscousShockProfile_of_gt {uPos uNeg ξ₀ ξ : ℝ} (hξ : ξ₀ < ξ) :
    deriv (viscousShockProfile uPos uNeg ξ₀) ξ =
      uPos * (1 + viscousShockSpeed uPos uNeg) *
        Real.exp ((1 + viscousShockSpeed uPos uNeg) * (ξ₀ - ξ)) :=
  (hasDerivAt_viscousShockProfile_of_gt hξ).deriv

/-- Exact `HasDerivAt` of `viscousShockProfile` for $\xi < \xi_0$. -/
theorem hasDerivAt_viscousShockProfile_of_lt {uPos uNeg ξ₀ ξ : ℝ} (hξ : ξ < ξ₀) :
    HasDerivAt (viscousShockProfile uPos uNeg ξ₀)
      (-uNeg * (1 - viscousShockSpeed uPos uNeg) *
        Real.exp ((1 - viscousShockSpeed uPos uNeg) * (ξ - ξ₀)))
      ξ := by
  refine (hasDerivAt_leftBranch uPos uNeg ξ₀ ξ).congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds hξ] with y hy
  exact viscousShockProfile_of_le (le_of_lt hy)

/-- First derivative of `viscousShockProfile` on $(-\infty, \xi_0)$. -/
theorem deriv_viscousShockProfile_of_lt {uPos uNeg ξ₀ ξ : ℝ} (hξ : ξ < ξ₀) :
    deriv (viscousShockProfile uPos uNeg ξ₀) ξ =
      (-uNeg * (1 - viscousShockSpeed uPos uNeg) *
        Real.exp ((1 - viscousShockSpeed uPos uNeg) * (ξ - ξ₀))) :=
  (hasDerivAt_viscousShockProfile_of_lt hξ).deriv

/-- At the interface $\xi_0$, both one-sided derivatives of `viscousShockProfile` match and equal
$-2 U_+ U_- / (U_+ - U_-)$ when $U_- < 0 < U_+$. -/
theorem hasDerivAt_viscousShockProfile_self {uPos uNeg : ℝ} (huNeg : uNeg < 0) (huPos : 0 < uPos)
    (ξ₀ : ℝ) :
    HasDerivAt (viscousShockProfile uPos uNeg ξ₀)
      (-2 * uPos * uNeg / (uPos - uNeg)) ξ₀ := by
  have hright_val : uPos * (1 + viscousShockSpeed uPos uNeg) *
      Real.exp ((1 + viscousShockSpeed uPos uNeg) * (ξ₀ - ξ₀)) =
      -2 * uPos * uNeg / (uPos - uNeg) := by
    rw [sub_self, mul_zero, Real.exp_zero, mul_one, one_add_viscousShockSpeed_eq huNeg huPos]
    ring
  have hleft_val : -uNeg * (1 - viscousShockSpeed uPos uNeg) *
      Real.exp ((1 - viscousShockSpeed uPos uNeg) * (ξ₀ - ξ₀)) =
      -2 * uPos * uNeg / (uPos - uNeg) := by
    rw [sub_self, mul_zero, Real.exp_zero, mul_one, one_sub_viscousShockSpeed_eq huNeg huPos]
    ring
  have hIci : HasDerivWithinAt (viscousShockProfile uPos uNeg ξ₀)
      (-2 * uPos * uNeg / (uPos - uNeg)) (Ici ξ₀) ξ₀ := by
    have hb := (hasDerivAt_rightBranch uPos uNeg ξ₀ ξ₀).congr_deriv hright_val
    refine hb.hasDerivWithinAt.congr (fun y hy ↦ ?_) (by simp)
    rcases (mem_Ici.mp hy).eq_or_lt with h_eq | hgt
    · subst h_eq
      simp
    · exact viscousShockProfile_of_lt hgt
  have hIic : HasDerivWithinAt (viscousShockProfile uPos uNeg ξ₀)
      (-2 * uPos * uNeg / (uPos - uNeg)) (Iic ξ₀) ξ₀ := by
    have hb := (hasDerivAt_leftBranch uPos uNeg ξ₀ ξ₀).congr_deriv hleft_val
    refine hb.hasDerivWithinAt.congr (fun y hy ↦ ?_) (by simp)
    exact viscousShockProfile_of_le hy
  rw [← hasDerivWithinAt_univ, ← Iic_union_Ici]
  exact hIic.union hIci

/-- Slope of `viscousShockProfile` at the interface $\xi_0$ when $U_- < 0 < U_+$. -/
theorem deriv_viscousShockProfile_self {uPos uNeg : ℝ} (huNeg : uNeg < 0) (huPos : 0 < uPos)
    (ξ₀ : ℝ) :
    deriv (viscousShockProfile uPos uNeg ξ₀) ξ₀ = -2 * uPos * uNeg / (uPos - uNeg) :=
  (hasDerivAt_viscousShockProfile_self huNeg huPos ξ₀).deriv

/-- Global differentiability of `viscousShockProfile` on $\mathbb{R}$ when $U_- < 0 < U_+$. -/
theorem differentiable_viscousShockProfile {uPos uNeg : ℝ} (huNeg : uNeg < 0) (huPos : 0 < uPos)
    (ξ₀ : ℝ) :
    Differentiable ℝ (viscousShockProfile uPos uNeg ξ₀) := by
  intro ξ
  rcases lt_trichotomy ξ ξ₀ with hlt | h_eq | hgt
  · exact (hasDerivAt_viscousShockProfile_of_lt hlt).differentiableAt
  · subst h_eq
    exact (hasDerivAt_viscousShockProfile_self huNeg huPos ξ).differentiableAt
  · exact (hasDerivAt_viscousShockProfile_of_gt hgt).differentiableAt

/-- Strict positivity $U_c'(\xi) > 0$ of the derivative everywhere on $\mathbb{R}$ when
$U_- < 0 < U_+$. -/
theorem deriv_viscousShockProfile_pos {uPos uNeg : ℝ} (huNeg : uNeg < 0) (huPos : 0 < uPos)
    (ξ₀ ξ : ℝ) :
    0 < deriv (viscousShockProfile uPos uNeg ξ₀) ξ := by
  rcases lt_trichotomy ξ ξ₀ with hlt | h_eq | hgt
  · rw [deriv_viscousShockProfile_of_lt hlt]
    exact mul_pos (mul_pos (by linarith) (one_sub_viscousShockSpeed_pos huNeg huPos))
      (Real.exp_pos _)
  · subst h_eq
    rw [deriv_viscousShockProfile_self huNeg huPos ξ]
    exact div_pos (by nlinarith) (shock_sub_pos huNeg huPos)
  · rw [deriv_viscousShockProfile_of_gt hgt]
    exact mul_pos (mul_pos huPos (one_add_viscousShockSpeed_pos huNeg huPos)) (Real.exp_pos _)

/-- Global $C^1(\mathbb{R})$ regularity of `viscousShockProfile` when $U_- < 0 < U_+$. -/
theorem contDiff_viscousShockProfile {uPos uNeg : ℝ} (huNeg : uNeg < 0) (huPos : 0 < uPos)
    (ξ₀ : ℝ) :
    ContDiff ℝ 1 (viscousShockProfile uPos uNeg ξ₀) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨differentiable_viscousShockProfile huNeg huPos ξ₀, ?_⟩
  have hcont_right : ContinuousOn (deriv (viscousShockProfile uPos uNeg ξ₀)) (Ici ξ₀) := by
    have hc : Continuous (fun ξ ↦ uPos * (1 + viscousShockSpeed uPos uNeg) *
        Real.exp ((1 + viscousShockSpeed uPos uNeg) * (ξ₀ - ξ))) :=
      continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.sub continuous_id)))
    refine hc.continuousOn.congr fun ξ hξ ↦ ?_
    rcases (mem_Ici.mp hξ).eq_or_lt with h_eq | hgt
    · subst h_eq
      dsimp only
      rw [deriv_viscousShockProfile_self huNeg huPos ξ₀, sub_self, mul_zero, Real.exp_zero,
        mul_one, one_add_viscousShockSpeed_eq huNeg huPos]
      ring
    · exact deriv_viscousShockProfile_of_gt hgt
  have hcont_left : ContinuousOn (deriv (viscousShockProfile uPos uNeg ξ₀)) (Iic ξ₀) := by
    have hc : Continuous (fun ξ ↦ -uNeg * (1 - viscousShockSpeed uPos uNeg) *
        Real.exp ((1 - viscousShockSpeed uPos uNeg) * (ξ - ξ₀))) :=
      continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.sub continuous_const)))
    refine hc.continuousOn.congr fun ξ hξ ↦ ?_
    rcases (mem_Iic.mp hξ).eq_or_lt with h_eq | hlt
    · subst h_eq
      dsimp only
      rw [deriv_viscousShockProfile_self huNeg huPos ξ, sub_self, mul_zero, Real.exp_zero,
        mul_one, one_sub_viscousShockSpeed_eq huNeg huPos]
      ring
    · exact deriv_viscousShockProfile_of_lt hlt
  rw [← continuousOn_univ, ← Iic_union_Ici (a := ξ₀)]
  exact hcont_left.union_of_isClosed hcont_right isClosed_Iic isClosed_Ici

/-- Exact `HasDerivAt` of `deriv (viscousShockProfile uPos uNeg ξ₀)` on $(\xi_0, +\infty)$. -/
theorem hasDerivAt_deriv_viscousShockProfile_of_gt {uPos uNeg ξ₀ ξ : ℝ} (hξ : ξ₀ < ξ) :
    HasDerivAt (deriv (viscousShockProfile uPos uNeg ξ₀))
      (-uPos * (1 + viscousShockSpeed uPos uNeg) ^ 2 *
        Real.exp ((1 + viscousShockSpeed uPos uNeg) * (ξ₀ - ξ)))
      ξ := by
  have hlin : HasDerivAt (fun y ↦ (1 + viscousShockSpeed uPos uNeg) * (ξ₀ - y))
      (-(1 + viscousShockSpeed uPos uNeg)) ξ := by
    have hsub : HasDerivAt (fun y ↦ ξ₀ - y) (0 - 1) ξ :=
      (hasDerivAt_const ξ ξ₀).sub (hasDerivAt_id ξ)
    exact (hsub.const_mul (1 + viscousShockSpeed uPos uNeg)).congr_deriv (by ring)
  have hb : HasDerivAt
      (fun y ↦ uPos * (1 + viscousShockSpeed uPos uNeg) *
        Real.exp ((1 + viscousShockSpeed uPos uNeg) * (ξ₀ - y)))
      (-uPos * (1 + viscousShockSpeed uPos uNeg) ^ 2 *
        Real.exp ((1 + viscousShockSpeed uPos uNeg) * (ξ₀ - ξ)))
      ξ :=
    (hlin.exp.const_mul (uPos * (1 + viscousShockSpeed uPos uNeg))).congr_deriv (by ring)
  refine hb.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hξ] with y hy
  exact deriv_viscousShockProfile_of_gt hy

/-- Second derivative $U_c''(\xi)$ on $(\xi_0, +\infty)$. -/
theorem deriv2_viscousShockProfile_of_gt {uPos uNeg ξ₀ ξ : ℝ} (hξ : ξ₀ < ξ) :
    deriv (deriv (viscousShockProfile uPos uNeg ξ₀)) ξ =
      -uPos * (1 + viscousShockSpeed uPos uNeg) ^ 2 *
        Real.exp ((1 + viscousShockSpeed uPos uNeg) * (ξ₀ - ξ)) :=
  (hasDerivAt_deriv_viscousShockProfile_of_gt hξ).deriv

/-- Exact `HasDerivAt` of `deriv (viscousShockProfile uPos uNeg ξ₀)` on $(-\infty, \xi_0)$. -/
theorem hasDerivAt_deriv_viscousShockProfile_of_lt {uPos uNeg ξ₀ ξ : ℝ} (hξ : ξ < ξ₀) :
    HasDerivAt (deriv (viscousShockProfile uPos uNeg ξ₀))
      (-uNeg * (1 - viscousShockSpeed uPos uNeg) ^ 2 *
        Real.exp ((1 - viscousShockSpeed uPos uNeg) * (ξ - ξ₀)))
      ξ := by
  have hlin : HasDerivAt (fun y ↦ (1 - viscousShockSpeed uPos uNeg) * (y - ξ₀))
      (1 - viscousShockSpeed uPos uNeg) ξ := by
    have hsub : HasDerivAt (fun y ↦ y - ξ₀) (1 - 0) ξ :=
      (hasDerivAt_id ξ).sub (hasDerivAt_const ξ ξ₀)
    exact (hsub.const_mul (1 - viscousShockSpeed uPos uNeg)).congr_deriv (by ring)
  have hb : HasDerivAt
      (fun y ↦ -uNeg * (1 - viscousShockSpeed uPos uNeg) *
        Real.exp ((1 - viscousShockSpeed uPos uNeg) * (y - ξ₀)))
      (-uNeg * (1 - viscousShockSpeed uPos uNeg) ^ 2 *
        Real.exp ((1 - viscousShockSpeed uPos uNeg) * (ξ - ξ₀)))
      ξ :=
    (hlin.exp.const_mul (-uNeg * (1 - viscousShockSpeed uPos uNeg))).congr_deriv (by ring)
  refine hb.congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds hξ] with y hy
  exact deriv_viscousShockProfile_of_lt hy

/-- Second derivative $U_c''(\xi)$ on $(-\infty, \xi_0)$. -/
theorem deriv2_viscousShockProfile_of_lt {uPos uNeg ξ₀ ξ : ℝ} (hξ : ξ < ξ₀) :
    deriv (deriv (viscousShockProfile uPos uNeg ξ₀)) ξ =
      -uNeg * (1 - viscousShockSpeed uPos uNeg) ^ 2 *
        Real.exp ((1 - viscousShockSpeed uPos uNeg) * (ξ - ξ₀)) :=
  (hasDerivAt_deriv_viscousShockProfile_of_lt hξ).deriv

/-- Right-hand limit $U_c''(\xi_0 + 0) = -U_+ (1 + c)^2$ of the second derivative at $\xi_0$. -/
theorem tendsto_deriv2_viscousShockProfile_nhdsGT (uPos uNeg ξ₀ : ℝ) :
    Tendsto (deriv (deriv (viscousShockProfile uPos uNeg ξ₀))) (𝓝[>] ξ₀)
      (𝓝 (-uPos * (1 + viscousShockSpeed uPos uNeg) ^ 2)) := by
  have hc : Continuous (fun ξ ↦ -uPos * (1 + viscousShockSpeed uPos uNeg) ^ 2 *
      Real.exp ((1 + viscousShockSpeed uPos uNeg) * (ξ₀ - ξ))) :=
    continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub continuous_id)))
  have hlim : Tendsto (fun ξ ↦ -uPos * (1 + viscousShockSpeed uPos uNeg) ^ 2 *
      Real.exp ((1 + viscousShockSpeed uPos uNeg) * (ξ₀ - ξ))) (𝓝[>] ξ₀)
      (𝓝 (-uPos * (1 + viscousShockSpeed uPos uNeg) ^ 2)) := by
    have h0 := (hc.continuousAt (x := ξ₀)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi ξ₀))
    simpa using h0
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ξ hξ
  exact (deriv2_viscousShockProfile_of_gt hξ).symm

/-- Left-hand limit $U_c''(\xi_0 - 0) = -U_- (1 - c)^2$ of the second derivative at $\xi_0$. -/
theorem tendsto_deriv2_viscousShockProfile_nhdsLT (uPos uNeg ξ₀ : ℝ) :
    Tendsto (deriv (deriv (viscousShockProfile uPos uNeg ξ₀))) (𝓝[<] ξ₀)
      (𝓝 (-uNeg * (1 - viscousShockSpeed uPos uNeg) ^ 2)) := by
  have hc : Continuous (fun ξ ↦ -uNeg * (1 - viscousShockSpeed uPos uNeg) ^ 2 *
      Real.exp ((1 - viscousShockSpeed uPos uNeg) * (ξ - ξ₀))) :=
    continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const)))
  have hlim : Tendsto (fun ξ ↦ -uNeg * (1 - viscousShockSpeed uPos uNeg) ^ 2 *
      Real.exp ((1 - viscousShockSpeed uPos uNeg) * (ξ - ξ₀))) (𝓝[<] ξ₀)
      (𝓝 (-uNeg * (1 - viscousShockSpeed uPos uNeg) ^ 2)) := by
    have h0 := (hc.continuousAt (x := ξ₀)).tendsto.mono_left (nhdsWithin_le_nhds (s := Iio ξ₀))
    simpa using h0
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ξ hξ
  exact (deriv2_viscousShockProfile_of_lt hξ).symm

/-- Interface jump identity $U_c''(\xi_0 + 0) - U_c''(\xi_0 - 0) = -2 |U_c'(\xi_0)|$ for
$U_- < 0 < U_+$. -/
theorem viscousShockProfile_deriv2_jump {uPos uNeg : ℝ} (huNeg : uNeg < 0) (huPos : 0 < uPos)
    (ξ₀ : ℝ) :
    (-uPos * (1 + viscousShockSpeed uPos uNeg) ^ 2) -
        (-uNeg * (1 - viscousShockSpeed uPos uNeg) ^ 2) =
      -2 * |deriv (viscousShockProfile uPos uNeg ξ₀) ξ₀| := by
  have hpos_slope : 0 < deriv (viscousShockProfile uPos uNeg ξ₀) ξ₀ :=
    deriv_viscousShockProfile_pos huNeg huPos ξ₀ ξ₀
  rw [abs_of_pos hpos_slope, deriv_viscousShockProfile_self huNeg huPos ξ₀,
    one_add_viscousShockSpeed_eq huNeg huPos, one_sub_viscousShockSpeed_eq huNeg huPos]
  have hden : uPos - uNeg ≠ 0 := (shock_sub_pos huNeg huPos).ne'
  field_simp [hden]
  ring

/-- Continuity of the second derivative $U_c''(\xi)$ at every point $\xi \neq \xi_0$ away from
the interface. -/
theorem continuousAt_deriv2_viscousShockProfile_of_ne (uPos uNeg ξ₀ ξ : ℝ) (hξ : ξ ≠ ξ₀) :
    ContinuousAt (deriv (deriv (viscousShockProfile uPos uNeg ξ₀))) ξ := by
  rcases hξ.lt_or_gt with hlt | hgt
  · have hc : Continuous (fun y ↦ -uNeg * (1 - viscousShockSpeed uPos uNeg) ^ 2 *
        Real.exp ((1 - viscousShockSpeed uPos uNeg) * (y - ξ₀))) :=
      continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.sub continuous_const)))
    refine hc.continuousAt.congr ?_
    filter_upwards [Iio_mem_nhds hlt] with y hy
    exact (deriv2_viscousShockProfile_of_lt hy).symm
  · have hc : Continuous (fun y ↦ -uPos * (1 + viscousShockSpeed uPos uNeg) ^ 2 *
        Real.exp ((1 + viscousShockSpeed uPos uNeg) * (ξ₀ - y))) :=
      continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.sub continuous_id)))
    refine hc.continuousAt.congr ?_
    filter_upwards [Ioi_mem_nhds hgt] with y hy
    exact (deriv2_viscousShockProfile_of_gt hy).symm

/-- Discontinuity of the second derivative $U_c''$ at the interface $\xi = \xi_0$ when
$U_- < 0 < U_+$. -/
theorem not_continuousAt_deriv2_viscousShockProfile_self {uPos uNeg : ℝ}
    (huNeg : uNeg < 0) (huPos : 0 < uPos) (ξ₀ : ℝ) :
    ¬ ContinuousAt (deriv (deriv (viscousShockProfile uPos uNeg ξ₀))) ξ₀ := by
  intro hcont
  have hgt : Tendsto (deriv (deriv (viscousShockProfile uPos uNeg ξ₀))) (𝓝[>] ξ₀)
      (𝓝 (deriv (deriv (viscousShockProfile uPos uNeg ξ₀)) ξ₀)) :=
    hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi ξ₀))
  have hlt : Tendsto (deriv (deriv (viscousShockProfile uPos uNeg ξ₀))) (𝓝[<] ξ₀)
      (𝓝 (deriv (deriv (viscousShockProfile uPos uNeg ξ₀)) ξ₀)) :=
    hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio ξ₀))
  have heq_gt := tendsto_nhds_unique (tendsto_deriv2_viscousShockProfile_nhdsGT uPos uNeg ξ₀) hgt
  have heq_lt := tendsto_nhds_unique (tendsto_deriv2_viscousShockProfile_nhdsLT uPos uNeg ξ₀) hlt
  have hjump := viscousShockProfile_deriv2_jump huNeg huPos ξ₀
  have hpos_slope : 0 < deriv (viscousShockProfile uPos uNeg ξ₀) ξ₀ :=
    deriv_viscousShockProfile_pos huNeg huPos ξ₀ ξ₀
  have habs_pos : 0 < |deriv (viscousShockProfile uPos uNeg ξ₀) ξ₀| := abs_pos.mpr hpos_slope.ne'
  linarith

/-- Away from $\xi = \xi_0$, `viscousShockProfile` satisfies the traveling-wave ODE
$-c U_c'(\xi) = (|U_c|)'(\xi) + U_c''(\xi)$ when $U_- < 0 < U_+$. -/
theorem viscousShockProfile_ode {uPos uNeg : ℝ} (huNeg : uNeg < 0) (huPos : 0 < uPos)
    (ξ₀ ξ : ℝ) (hξ : ξ ≠ ξ₀) :
    -viscousShockSpeed uPos uNeg * deriv (viscousShockProfile uPos uNeg ξ₀) ξ =
      deriv (fun y ↦ |viscousShockProfile uPos uNeg ξ₀ y|) ξ +
        deriv (deriv (viscousShockProfile uPos uNeg ξ₀)) ξ := by
  rcases hξ.lt_or_gt with hlt | hgt
  · have habs : deriv (fun y ↦ |viscousShockProfile uPos uNeg ξ₀ y|) ξ =
        -deriv (viscousShockProfile uPos uNeg ξ₀) ξ := by
      refine (EventuallyEq.deriv_eq ?_).trans deriv.neg
      filter_upwards [Iio_mem_nhds hlt] with y hy
      exact abs_of_neg (viscousShockProfile_neg_of_lt huNeg huPos hy)
    rw [habs, deriv_viscousShockProfile_of_lt hlt, deriv2_viscousShockProfile_of_lt hlt]
    ring
  · have habs : deriv (fun y ↦ |viscousShockProfile uPos uNeg ξ₀ y|) ξ =
        deriv (viscousShockProfile uPos uNeg ξ₀) ξ := by
      refine EventuallyEq.deriv_eq ?_
      filter_upwards [Ioi_mem_nhds hgt] with y hy
      exact abs_of_pos (viscousShockProfile_pos_of_gt huNeg huPos hy)
    rw [habs, deriv_viscousShockProfile_of_gt hgt, deriv2_viscousShockProfile_of_gt hgt]
    ring

end ViscousShockRegularity

/-! ### Traveling-wave PDE solution -/

section TravelingShockWave

/-- Traveling viscous shock wave $u(t, x) = U_c(x - c t)$ of the one-dimensional modular Burgers'
equation. -/
def viscousShockWave (uPos uNeg ξ₀ t x : ℝ) : ℝ :=
  viscousShockProfile uPos uNeg ξ₀ (x - viscousShockSpeed uPos uNeg * t)

theorem viscousShockWave_def (uPos uNeg ξ₀ : ℝ) :
    viscousShockWave uPos uNeg ξ₀ = fun t x ↦
      viscousShockProfile uPos uNeg ξ₀ (x - viscousShockSpeed uPos uNeg * t) := by
  rfl

@[simp, grind =]
theorem viscousShockWave_apply (uPos uNeg ξ₀ t x : ℝ) :
    viscousShockWave uPos uNeg ξ₀ t x =
      viscousShockProfile uPos uNeg ξ₀ (x - viscousShockSpeed uPos uNeg * t) := by
  rfl

/-- Space-time $C^1(\mathbb{R}^2)$ regularity of the traveling viscous shock wave when
$U_- < 0 < U_+$. -/
theorem contDiff_viscousShockWave {uPos uNeg : ℝ} (huNeg : uNeg < 0) (huPos : 0 < uPos)
    (ξ₀ : ℝ) :
    ContDiff ℝ 1 (Function.uncurry (viscousShockWave uPos uNeg ξ₀)) := by
  have hphase : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ p.2 - viscousShockSpeed uPos uNeg * p.1) :=
    contDiff_snd.sub (contDiff_const.mul contDiff_fst)
  exact (contDiff_viscousShockProfile huNeg huPos ξ₀).comp hphase

/-- For $U_- < 0 < U_+$, `viscousShockWave` satisfies the modular Burgers' equation pointwise at
every $(t, x)$ off the moving interface $x = \xi_0 + c t$. -/
theorem modularBurgersResidual_viscousShockWave_eq_zero {uPos uNeg : ℝ}
    (huNeg : uNeg < 0) (huPos : 0 < uPos) (ξ₀ t x : ℝ)
    (hx : x ≠ ξ₀ + viscousShockSpeed uPos uNeg * t) :
    modularBurgersResidual (viscousShockWave uPos uNeg ξ₀) t x = 0 := by
  let c := viscousShockSpeed uPos uNeg
  let U := viscousShockProfile uPos uNeg ξ₀
  have hξ : x - c * t ≠ ξ₀ := fun h ↦ hx (by linarith)
  have hU_diff := differentiable_viscousShockProfile huNeg huPos ξ₀
  have ht : deriv (fun s ↦ viscousShockWave uPos uNeg ξ₀ s x) t =
      -c * deriv U (x - c * t) := by
    have hinner : HasDerivAt (fun s ↦ x - c * s) (-c) t := by
      have hm : HasDerivAt (fun s ↦ c * s) (c * 1) t := (hasDerivAt_id t).const_mul c
      exact ((hasDerivAt_const t x).sub hm).congr_deriv (by ring)
    have hcomp := (hU_diff (x - c * t)).hasDerivAt.comp t hinner
    have heq : (fun s ↦ viscousShockWave uPos uNeg ξ₀ s x) = U ∘ fun s ↦ x - c * s := rfl
    rw [heq, hcomp.deriv]
    ring
  have hx1 : ∀ y, deriv (viscousShockWave uPos uNeg ξ₀ t) y = deriv U (y - c * t) := by
    intro y
    have hinner : HasDerivAt (fun z ↦ z - c * t) 1 y :=
      ((hasDerivAt_id y).sub (hasDerivAt_const y (c * t))).congr_deriv (by ring)
    have hcomp := (hU_diff (y - c * t)).hasDerivAt.comp y hinner
    have heq : viscousShockWave uPos uNeg ξ₀ t = U ∘ fun z ↦ z - c * t := rfl
    rw [heq, hcomp.deriv, mul_one]
  have hx2 : deriv (deriv (viscousShockWave uPos uNeg ξ₀ t)) x =
      deriv (deriv U) (x - c * t) := by
    rw [funext hx1]
    have hU'_diff : DifferentiableAt ℝ (deriv U) (x - c * t) := by
      rcases hξ.lt_or_gt with hlt | hgt
      · exact (hasDerivAt_deriv_viscousShockProfile_of_lt hlt).differentiableAt
      · exact (hasDerivAt_deriv_viscousShockProfile_of_gt hgt).differentiableAt
    have hinner : HasDerivAt (fun y ↦ y - c * t) 1 x :=
      ((hasDerivAt_id x).sub (hasDerivAt_const x (c * t))).congr_deriv (by ring)
    have hcomp := hU'_diff.hasDerivAt.comp x hinner
    have heq : (fun y ↦ deriv U (y - c * t)) = deriv U ∘ fun y ↦ y - c * t := rfl
    rw [heq, hcomp.deriv, mul_one]
  have habs : deriv (fun y ↦ |viscousShockWave uPos uNeg ξ₀ t y|) x =
      deriv (fun z ↦ |U z|) (x - c * t) := by
    rcases hξ.lt_or_gt with hlt | hgt
    · have hneg_x : ∀ᶠ y in 𝓝 x, viscousShockWave uPos uNeg ξ₀ t y < 0 := by
        filter_upwards [Iio_mem_nhds (by linarith : x < ξ₀ + c * t)] with y hy
        have hy' : y - c * t < ξ₀ := by linarith [mem_Iio.mp hy]
        exact viscousShockProfile_neg_of_lt huNeg huPos hy'
      have hneg_ξ : ∀ᶠ z in 𝓝 (x - c * t), U z < 0 := by
        filter_upwards [Iio_mem_nhds hlt] with z hz
        exact viscousShockProfile_neg_of_lt huNeg huPos hz
      rw [deriv_abs_of_eventually_neg hneg_x, hx1 x,
        (EventuallyEq.deriv_eq (hneg_ξ.mono fun _ hz ↦ abs_of_neg hz)).trans deriv.neg]
    · have hpos_x : ∀ᶠ y in 𝓝 x, 0 < viscousShockWave uPos uNeg ξ₀ t y := by
        filter_upwards [Ioi_mem_nhds (by linarith : ξ₀ + c * t < x)] with y hy
        have hy' : ξ₀ < y - c * t := by linarith [mem_Ioi.mp hy]
        exact viscousShockProfile_pos_of_gt huNeg huPos hy'
      have hpos_ξ : ∀ᶠ z in 𝓝 (x - c * t), 0 < U z := by
        filter_upwards [Ioi_mem_nhds hgt] with z hz
        exact viscousShockProfile_pos_of_gt huNeg huPos hz
      rw [deriv_abs_of_eventually_pos hpos_x, hx1 x,
        EventuallyEq.deriv_eq (hpos_ξ.mono fun _ hz ↦ abs_of_pos hz)]
  rw [modularBurgersResidual_eq_zero_iff, ht, habs, hx2]
  exact viscousShockProfile_ode huNeg huPos ξ₀ (x - c * t) hξ

end TravelingShockWave

end Papers.arxiv_2205_06467

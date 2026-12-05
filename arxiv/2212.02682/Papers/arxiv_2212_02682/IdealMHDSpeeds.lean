module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alina Chertock, Alexander Kurganov, Michael
   Redle, Kailiang Wu, "A New Locally Divergence-Free Path-Conservative Central-Upwind Scheme
   for Ideal and Shallow Water Magnetohydrodynamics", arXiv:2212.02682,
   https://arxiv.org/abs/2212.02682, DOI: https://doi.org/10.1137/22m1539009. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.GroupTheory.Perm.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fast Magneto-Acoustic and One-Sided Propagation Speeds for Ideal MHD

Formalization of the fast magneto-acoustic wave speeds, Roe-averaged interface velocities,
magnetic-field jump terms, and one-sided directional propagation speeds from
Chertock, Kurganov, Redle, and Wu (`arXiv:2212.02682v1`) under standard Lean axioms.

## Main declarations

- `idealMHDFastDiscr`, `idealMHDFastSpeedSq`, `idealMHDFastSpeedX`, `idealMHDFastSpeedY`,
  `idealMHDFastDiscr_nonneg`, `idealMHDFastSpeedSq_nonneg`, `idealMHDFastSpeedSq_pos`,
  `idealMHDFastSpeedX_swap`, `idealMHDFastSpeedY_swap`, `idealMHDFastSpeedY_ne_line590_typo`.
- `idealMHDRoeVel`, `idealMHDBetaJump`, `idealMHDRoeVel_mem_Icc`, `idealMHDBetaJump_nonneg`.
- `idealMHDSpeedPlus`, `idealMHDSpeedMinus`, `idealMHDSpeedXPlus`, `idealMHDSpeedXMinus`,
  `idealMHDSpeedYPlus`, `idealMHDSpeedYMinus`, `idealMHDSpeedXMinus_lt_idealMHDSpeedXPlus`,
  `idealMHDSpeedYMinus_lt_idealMHDSpeedYPlus`.

## Source correspondence

- `main.tex` lines 542–592 (`arXiv:2212.02682v1`): `\label{sec222}`.

## Formalization Notes

- On line 590 of `main.tex` (`arXiv:2212.02682v1`), the displayed formula for
  $(c^{\mathrm{N(S)}}_{j,k})^2$ writes $-4\gamma p ((b_1)^{\mathrm{N(S)}}_{j,k})^2$ in place of the
  $y$-normal magnetic component $-4\gamma p ((b_2)^{\mathrm{N(S)}}_{j,k})^2$; `idealMHDFastSpeedY`
  passes `W 5` ($b_2$), restoring rotational symmetry with `idealMHDFastSpeedX`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2212_02682

section WaveSpeeds

/-- Fast magneto-acoustic discriminant $(\gamma p + |\bm b|^2)^2 - 4 \gamma p b_n^2$. -/
def idealMHDFastDiscr (γ p bSq bn : ℝ) : ℝ :=
  (γ * p + bSq) ^ 2 - 4 * γ * p * bn ^ 2

lemma idealMHDFastDiscr_def (γ p bSq bn : ℝ) :
    idealMHDFastDiscr γ p bSq bn = (γ * p + bSq) ^ 2 - 4 * γ * p * bn ^ 2 := rfl

/-- Nonnegativity of the fast magneto-acoustic discriminant whenever $b_n^2 \le |\bm b|^2$ and
$\gamma p \ge 0$. -/
theorem idealMHDFastDiscr_nonneg {γ p bSq bn : ℝ} (hbn : bn ^ 2 ≤ bSq) (hγp : 0 ≤ γ * p) :
    0 ≤ idealMHDFastDiscr γ p bSq bn := by
  rw [idealMHDFastDiscr_def]
  nlinarith [sq_nonneg (γ * p - bn ^ 2)]

/-- Squared fast magneto-acoustic wave speed
$c_n^2 = \frac{1}{2\rho}\Bigl(\gamma p + |\bm b|^2 +
\sqrt{(\gamma p + |\bm b|^2)^2 - 4 \gamma p b_n^2}\Bigr)$. -/
def idealMHDFastSpeedSq (γ ρ p b1 b2 b3 bn : ℝ) : ℝ :=
  (1 / (2 * ρ)) *
    (γ * p + (b1 ^ 2 + b2 ^ 2 + b3 ^ 2) +
      Real.sqrt (idealMHDFastDiscr γ p (b1 ^ 2 + b2 ^ 2 + b3 ^ 2) bn))

lemma idealMHDFastSpeedSq_def (γ ρ p b1 b2 b3 bn : ℝ) :
    idealMHDFastSpeedSq γ ρ p b1 b2 b3 bn =
      (1 / (2 * ρ)) *
        (γ * p + (b1 ^ 2 + b2 ^ 2 + b3 ^ 2) +
          Real.sqrt (idealMHDFastDiscr γ p (b1 ^ 2 + b2 ^ 2 + b3 ^ 2) bn)) := rfl

/-- Nonnegativity of `idealMHDFastSpeedSq` for $\rho \ge 0$ and $\gamma p \ge 0$. -/
theorem idealMHDFastSpeedSq_nonneg {γ ρ p b1 b2 b3 bn : ℝ} (hρ : 0 ≤ ρ) (hγp : 0 ≤ γ * p) :
    0 ≤ idealMHDFastSpeedSq γ ρ p b1 b2 b3 bn := by
  rw [idealMHDFastSpeedSq_def]
  refine mul_nonneg (one_div_nonneg.mpr (by linarith)) ?_
  exact add_nonneg (add_nonneg hγp (by positivity)) (Real.sqrt_nonneg _)

/-- Strict positivity of `idealMHDFastSpeedSq` for $\rho > 0$, $\gamma > 0$, and $p > 0$. -/
theorem idealMHDFastSpeedSq_pos {γ ρ p b1 b2 b3 bn : ℝ}
    (hρ : 0 < ρ) (hγ : 0 < γ) (hp : 0 < p) :
    0 < idealMHDFastSpeedSq γ ρ p b1 b2 b3 bn := by
  rw [idealMHDFastSpeedSq_def]
  have h1 : 0 < 1 / (2 * ρ) := one_div_pos.mpr (by linarith)
  have h2 : 0 < γ * p + (b1 ^ 2 + b2 ^ 2 + b3 ^ 2) +
      Real.sqrt (idealMHDFastDiscr γ p (b1 ^ 2 + b2 ^ 2 + b3 ^ 2) bn) := by
    have hγp : 0 < γ * p := mul_pos hγ hp
    have hb : 0 ≤ b1 ^ 2 + b2 ^ 2 + b3 ^ 2 := by positivity
    have hs : 0 ≤ Real.sqrt (idealMHDFastDiscr γ p (b1 ^ 2 + b2 ^ 2 + b3 ^ 2) bn) :=
      Real.sqrt_nonneg _
    linarith
  exact mul_pos h1 h2

/-- Fast magneto-acoustic wave speed $c_x = \sqrt{c_x^2}$ in the $x$-direction,
taking normal magnetic field component $b_n = W_4 = b_1$. -/
def idealMHDFastSpeedX (γ : ℝ) (W : Fin 10 → ℝ) : ℝ :=
  Real.sqrt (idealMHDFastSpeedSq γ (W 0) (W 7) (W 4) (W 5) (W 6) (W 4))

lemma idealMHDFastSpeedX_def (γ : ℝ) (W : Fin 10 → ℝ) :
    idealMHDFastSpeedX γ W =
      Real.sqrt (idealMHDFastSpeedSq γ (W 0) (W 7) (W 4) (W 5) (W 6) (W 4)) := rfl

/-- Fast magneto-acoustic wave speed $c_y = \sqrt{c_y^2}$ in the $y$-direction,
taking normal magnetic field component $b_n = W_5 = b_2$. -/
def idealMHDFastSpeedY (γ : ℝ) (W : Fin 10 → ℝ) : ℝ :=
  Real.sqrt (idealMHDFastSpeedSq γ (W 0) (W 7) (W 4) (W 5) (W 6) (W 5))

lemma idealMHDFastSpeedY_def (γ : ℝ) (W : Fin 10 → ℝ) :
    idealMHDFastSpeedY γ W =
      Real.sqrt (idealMHDFastSpeedSq γ (W 0) (W 7) (W 4) (W 5) (W 6) (W 5)) := rfl

theorem idealMHDFastSpeedX_nonneg (γ : ℝ) (W : Fin 10 → ℝ) : 0 ≤ idealMHDFastSpeedX γ W :=
  Real.sqrt_nonneg _

theorem idealMHDFastSpeedY_nonneg (γ : ℝ) (W : Fin 10 → ℝ) : 0 ≤ idealMHDFastSpeedY γ W :=
  Real.sqrt_nonneg _

theorem idealMHDFastSpeedX_pos {γ : ℝ} {W : Fin 10 → ℝ}
    (hρ : 0 < W 0) (hγ : 0 < γ) (hp : 0 < W 7) : 0 < idealMHDFastSpeedX γ W :=
  Real.sqrt_pos.mpr (idealMHDFastSpeedSq_pos hρ hγ hp)

theorem idealMHDFastSpeedY_pos {γ : ℝ} {W : Fin 10 → ℝ}
    (hρ : 0 < W 0) (hγ : 0 < γ) (hp : 0 < W 7) : 0 < idealMHDFastSpeedY γ W :=
  Real.sqrt_pos.mpr (idealMHDFastSpeedSq_pos hρ hγ hp)

private lemma idealMHDFastSpeedSq_swap_b1_b2 (γ ρ p b1 b2 b3 bn : ℝ) :
    idealMHDFastSpeedSq γ ρ p b2 b1 b3 bn = idealMHDFastSpeedSq γ ρ p b1 b2 b3 bn := by
  have hsq : b2 ^ 2 + b1 ^ 2 + b3 ^ 2 = b1 ^ 2 + b2 ^ 2 + b3 ^ 2 := by ring
  simp only [idealMHDFastSpeedSq_def, hsq]

/-- Rotational symmetry of the repaired fast magneto-acoustic wave speeds: swapping $b_1$
(index `4`) and $b_2$ (index `5`) transforms `idealMHDFastSpeedX` into `idealMHDFastSpeedY`. -/
theorem idealMHDFastSpeedX_swap (γ : ℝ) (W : Fin 10 → ℝ) :
    idealMHDFastSpeedX γ (W ∘ Equiv.swap 4 5) = idealMHDFastSpeedY γ W := by
  rw [idealMHDFastSpeedX_def, idealMHDFastSpeedY_def]
  change Real.sqrt (idealMHDFastSpeedSq γ (W 0) (W 7) (W 5) (W 4) (W 6) (W 5)) = _
  rw [idealMHDFastSpeedSq_swap_b1_b2]

/-- Rotational symmetry of the repaired fast magneto-acoustic wave speeds: swapping $b_1$
(index `4`) and $b_2$ (index `5`) transforms `idealMHDFastSpeedY` into `idealMHDFastSpeedX`. -/
theorem idealMHDFastSpeedY_swap (γ : ℝ) (W : Fin 10 → ℝ) :
    idealMHDFastSpeedY γ (W ∘ Equiv.swap 4 5) = idealMHDFastSpeedX γ W := by
  rw [idealMHDFastSpeedY_def, idealMHDFastSpeedX_def]
  change Real.sqrt (idealMHDFastSpeedSq γ (W 0) (W 7) (W 5) (W 4) (W 6) (W 4)) = _
  rw [idealMHDFastSpeedSq_swap_b1_b2]

/-- Discrepancy witness (`\label{sec222}`, line 590): the unnumbered $y$-direction formula printed
with $b_n = b_1$ instead of $b_n = b_2$ disagrees with `idealMHDFastSpeedY` on
$(\rho, p, b_1, b_2, b_3) = (1, 1, 1, 0, 0)$ at $\gamma = 2$. -/
theorem idealMHDFastSpeedY_ne_line590_typo :
    ∃ W : Fin 10 → ℝ, 0 < W 0 ∧ 0 < W 7 ∧
      idealMHDFastSpeedY 2 W ≠
        Real.sqrt (idealMHDFastSpeedSq 2 (W 0) (W 7) (W 4) (W 5) (W 6) (W 4)) := by
  let W : Fin 10 → ℝ := fun | 0 => 1 | 4 => 1 | 7 => 1 | _ => 0
  refine ⟨W, by simp [W], by simp [W], fun heq ↦ ?_⟩
  rw [idealMHDFastSpeedY_def, idealMHDFastSpeedSq_def, idealMHDFastSpeedSq_def,
    idealMHDFastDiscr_def, idealMHDFastDiscr_def] at heq
  simp only [W] at heq
  have h1 : (2 * 1 + (1 ^ 2 + 0 ^ 2 + 0 ^ 2)) ^ 2 - 4 * 2 * 1 * (0 : ℝ) ^ 2 = 3 ^ 2 := by
    norm_num
  have h2 : (2 * 1 + (1 ^ 2 + 0 ^ 2 + 0 ^ 2)) ^ 2 - 4 * 2 * 1 * (1 : ℝ) ^ 2 = 1 ^ 2 := by
    norm_num
  rw [h1, h2, Real.sqrt_sq (by norm_num), Real.sqrt_sq (by norm_num)] at heq
  have hsq := congr_arg (fun x ↦ x ^ 2) heq
  rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

/-- Roe-averaged normal velocity $\hat u = \frac{u_L \sqrt{\rho_L} + u_R \sqrt{\rho_R}}
{\sqrt{\rho_L} + \sqrt{\rho_R}}$. -/
def idealMHDRoeVel (ρL uL ρR uR : ℝ) : ℝ :=
  (uL * Real.sqrt ρL + uR * Real.sqrt ρR) / (Real.sqrt ρL + Real.sqrt ρR)

lemma idealMHDRoeVel_def (ρL uL ρR uR : ℝ) :
    idealMHDRoeVel ρL uL ρR uR =
      (uL * Real.sqrt ρL + uR * Real.sqrt ρR) / (Real.sqrt ρL + Real.sqrt ρR) := rfl

/-- Magnetic jump Alfvén correction $\beta = \frac{\|\bm b_L - \bm b_R\|_2}
{\sqrt{\rho_L} + \sqrt{\rho_R}}$. -/
def idealMHDBetaJump (ρL b1L b2L b3L ρR b1R b2R b3R : ℝ) : ℝ :=
  Real.sqrt ((b1L - b1R) ^ 2 + (b2L - b2R) ^ 2 + (b3L - b3R) ^ 2) /
    (Real.sqrt ρL + Real.sqrt ρR)

lemma idealMHDBetaJump_def (ρL b1L b2L b3L ρR b1R b2R b3R : ℝ) :
    idealMHDBetaJump ρL b1L b2L b3L ρR b1R b2R b3R =
      Real.sqrt ((b1L - b1R) ^ 2 + (b2L - b2R) ^ 2 + (b3L - b3R) ^ 2) /
        (Real.sqrt ρL + Real.sqrt ρR) := rfl

theorem idealMHDBetaJump_nonneg (ρL b1L b2L b3L ρR b1R b2R b3R : ℝ) :
    0 ≤ idealMHDBetaJump ρL b1L b2L b3L ρR b1R b2R b3R :=
  div_nonneg (Real.sqrt_nonneg _) (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-- Roe velocity enclosure: for $\rho_L, \rho_R > 0$, $\hat u \in [\min(u_L, u_R),
\max(u_L, u_R)]$. -/
theorem idealMHDRoeVel_mem_Icc {ρL uL ρR uR : ℝ} (hL : 0 < ρL) (hR : 0 < ρR) :
    idealMHDRoeVel ρL uL ρR uR ∈ Set.Icc (min uL uR) (max uL uR) := by
  rw [idealMHDRoeVel_def, Set.mem_Icc]
  have hsL : 0 < Real.sqrt ρL := Real.sqrt_pos.mpr hL
  have hsR : 0 < Real.sqrt ρR := Real.sqrt_pos.mpr hR
  have hden : 0 < Real.sqrt ρL + Real.sqrt ρR := add_pos hsL hsR
  refine ⟨(le_div_iff₀ hden).mpr ?_, (div_le_iff₀ hden).mpr ?_⟩
  · nlinarith [min_le_left uL uR, min_le_right uL uR]
  · nlinarith [le_max_left uL uR, le_max_right uL uR]

/-- One-sided right propagation speed $s^+$:
$\max\{\max(u_L, \hat u) + c_L + \beta, \max(u_R, \hat u) + c_R + \beta, 0\}$. -/
def idealMHDSpeedPlus (uL uR uRoe cL cR β : ℝ) : ℝ :=
  max (max (max uL uRoe + cL + β) (max uR uRoe + cR + β)) 0

lemma idealMHDSpeedPlus_def (uL uR uRoe cL cR β : ℝ) :
    idealMHDSpeedPlus uL uR uRoe cL cR β =
      max (max (max uL uRoe + cL + β) (max uR uRoe + cR + β)) 0 := rfl

/-- One-sided left propagation speed $s^-$:
$\min\{\min(u_L, \hat u) - c_L - \beta, \min(u_R, \hat u) - c_R - \beta, 0\}$. -/
def idealMHDSpeedMinus (uL uR uRoe cL cR β : ℝ) : ℝ :=
  min (min (min uL uRoe - cL - β) (min uR uRoe - cR - β)) 0

lemma idealMHDSpeedMinus_def (uL uR uRoe cL cR β : ℝ) :
    idealMHDSpeedMinus uL uR uRoe cL cR β =
      min (min (min uL uRoe - cL - β) (min uR uRoe - cR - β)) 0 := rfl

theorem idealMHDSpeedPlus_nonneg (uL uR uRoe cL cR β : ℝ) :
    0 ≤ idealMHDSpeedPlus uL uR uRoe cL cR β :=
  le_max_right _ _

theorem idealMHDSpeedMinus_nonpos (uL uR uRoe cL cR β : ℝ) :
    idealMHDSpeedMinus uL uR uRoe cL cR β ≤ 0 :=
  min_le_right _ _

theorem idealMHDSpeedMinus_le_idealMHDSpeedPlus (uL uR uRoe cL cR β : ℝ) :
    idealMHDSpeedMinus uL uR uRoe cL cR β ≤ idealMHDSpeedPlus uL uR uRoe cL cR β :=
  (idealMHDSpeedMinus_nonpos _ _ _ _ _ _).trans (idealMHDSpeedPlus_nonneg _ _ _ _ _ _)

theorem idealMHDSpeedMinus_lt_idealMHDSpeedPlus {cL β : ℝ} (hcL : 0 < cL) (hβ : 0 ≤ β)
    (uL uR uRoe cR : ℝ) :
    idealMHDSpeedMinus uL uR uRoe cL cR β < idealMHDSpeedPlus uL uR uRoe cL cR β := by
  have hm : idealMHDSpeedMinus uL uR uRoe cL cR β ≤ min uL uRoe - cL - β :=
    (min_le_left _ _).trans (min_le_left _ _)
  have hp1 : max uL uRoe + cL + β ≤ idealMHDSpeedPlus uL uR uRoe cL cR β :=
    (le_max_left _ _).trans (le_max_left _ _)
  linarith [min_le_left uL uRoe, le_max_left uL uRoe]

theorem idealMHDSpeedMinus_le_left {cL β : ℝ} (hc : 0 ≤ cL) (hβ : 0 ≤ β)
    (uL uR uRoe cR : ℝ) :
    idealMHDSpeedMinus uL uR uRoe cL cR β ≤ uL := by
  have h1 : idealMHDSpeedMinus uL uR uRoe cL cR β ≤ min uL uRoe - cL - β :=
    (min_le_left _ _).trans (min_le_left _ _)
  linarith [min_le_left uL uRoe]

theorem left_le_idealMHDSpeedPlus {cL β : ℝ} (hc : 0 ≤ cL) (hβ : 0 ≤ β)
    (uL uR uRoe cR : ℝ) :
    uL ≤ idealMHDSpeedPlus uL uR uRoe cL cR β := by
  have h1 : max uL uRoe + cL + β ≤ idealMHDSpeedPlus uL uR uRoe cL cR β :=
    (le_max_left _ _).trans (le_max_left _ _)
  linarith [le_max_left uL uRoe]

theorem idealMHDSpeedMinus_le_right {cR β : ℝ} (hc : 0 ≤ cR) (hβ : 0 ≤ β)
    (uL uR uRoe cL : ℝ) :
    idealMHDSpeedMinus uL uR uRoe cL cR β ≤ uR := by
  have h1 : idealMHDSpeedMinus uL uR uRoe cL cR β ≤ min uR uRoe - cR - β :=
    (min_le_left _ _).trans (min_le_right _ _)
  linarith [min_le_left uR uRoe]

theorem right_le_idealMHDSpeedPlus {cR β : ℝ} (hc : 0 ≤ cR) (hβ : 0 ≤ β)
    (uL uR uRoe cL : ℝ) :
    uR ≤ idealMHDSpeedPlus uL uR uRoe cL cR β := by
  have h1 : max uR uRoe + cR + β ≤ idealMHDSpeedPlus uL uR uRoe cL cR β :=
    (le_max_right _ _).trans (le_max_left _ _)
  linarith [le_max_left uR uRoe]

/-- Right $x$-directional interface propagation speed $s_{j+1/2,k}^+$. -/
def idealMHDSpeedXPlus (γ : ℝ) (WE WW : Fin 10 → ℝ) : ℝ :=
  idealMHDSpeedPlus (WE 1) (WW 1) (idealMHDRoeVel (WE 0) (WE 1) (WW 0) (WW 1))
    (idealMHDFastSpeedX γ WE) (idealMHDFastSpeedX γ WW)
    (idealMHDBetaJump (WE 0) (WE 4) (WE 5) (WE 6) (WW 0) (WW 4) (WW 5) (WW 6))

lemma idealMHDSpeedXPlus_def (γ : ℝ) (WE WW : Fin 10 → ℝ) :
    idealMHDSpeedXPlus γ WE WW = idealMHDSpeedPlus (WE 1) (WW 1)
      (idealMHDRoeVel (WE 0) (WE 1) (WW 0) (WW 1)) (idealMHDFastSpeedX γ WE)
      (idealMHDFastSpeedX γ WW)
      (idealMHDBetaJump (WE 0) (WE 4) (WE 5) (WE 6) (WW 0) (WW 4) (WW 5) (WW 6)) := rfl

/-- Left $x$-directional interface propagation speed $s_{j+1/2,k}^-$. -/
def idealMHDSpeedXMinus (γ : ℝ) (WE WW : Fin 10 → ℝ) : ℝ :=
  idealMHDSpeedMinus (WE 1) (WW 1) (idealMHDRoeVel (WE 0) (WE 1) (WW 0) (WW 1))
    (idealMHDFastSpeedX γ WE) (idealMHDFastSpeedX γ WW)
    (idealMHDBetaJump (WE 0) (WE 4) (WE 5) (WE 6) (WW 0) (WW 4) (WW 5) (WW 6))

lemma idealMHDSpeedXMinus_def (γ : ℝ) (WE WW : Fin 10 → ℝ) :
    idealMHDSpeedXMinus γ WE WW = idealMHDSpeedMinus (WE 1) (WW 1)
      (idealMHDRoeVel (WE 0) (WE 1) (WW 0) (WW 1)) (idealMHDFastSpeedX γ WE)
      (idealMHDFastSpeedX γ WW)
      (idealMHDBetaJump (WE 0) (WE 4) (WE 5) (WE 6) (WW 0) (WW 4) (WW 5) (WW 6)) := rfl

/-- Right $y$-directional interface propagation speed $s_{j,k+1/2}^+$. -/
def idealMHDSpeedYPlus (γ : ℝ) (WN WS : Fin 10 → ℝ) : ℝ :=
  idealMHDSpeedPlus (WN 2) (WS 2) (idealMHDRoeVel (WN 0) (WN 2) (WS 0) (WS 2))
    (idealMHDFastSpeedY γ WN) (idealMHDFastSpeedY γ WS)
    (idealMHDBetaJump (WN 0) (WN 4) (WN 5) (WN 6) (WS 0) (WS 4) (WS 5) (WS 6))

lemma idealMHDSpeedYPlus_def (γ : ℝ) (WN WS : Fin 10 → ℝ) :
    idealMHDSpeedYPlus γ WN WS = idealMHDSpeedPlus (WN 2) (WS 2)
      (idealMHDRoeVel (WN 0) (WN 2) (WS 0) (WS 2)) (idealMHDFastSpeedY γ WN)
      (idealMHDFastSpeedY γ WS)
      (idealMHDBetaJump (WN 0) (WN 4) (WN 5) (WN 6) (WS 0) (WS 4) (WS 5) (WS 6)) := rfl

/-- Left $y$-directional interface propagation speed $s_{j,k+1/2}^-$. -/
def idealMHDSpeedYMinus (γ : ℝ) (WN WS : Fin 10 → ℝ) : ℝ :=
  idealMHDSpeedMinus (WN 2) (WS 2) (idealMHDRoeVel (WN 0) (WN 2) (WS 0) (WS 2))
    (idealMHDFastSpeedY γ WN) (idealMHDFastSpeedY γ WS)
    (idealMHDBetaJump (WN 0) (WN 4) (WN 5) (WN 6) (WS 0) (WS 4) (WS 5) (WS 6))

lemma idealMHDSpeedYMinus_def (γ : ℝ) (WN WS : Fin 10 → ℝ) :
    idealMHDSpeedYMinus γ WN WS = idealMHDSpeedMinus (WN 2) (WS 2)
      (idealMHDRoeVel (WN 0) (WN 2) (WS 0) (WS 2)) (idealMHDFastSpeedY γ WN)
      (idealMHDFastSpeedY γ WS)
      (idealMHDBetaJump (WN 0) (WN 4) (WN 5) (WN 6) (WS 0) (WS 4) (WS 5) (WS 6)) := rfl

theorem idealMHDSpeedXPlus_nonneg (γ : ℝ) (WE WW : Fin 10 → ℝ) :
    0 ≤ idealMHDSpeedXPlus γ WE WW := idealMHDSpeedPlus_nonneg _ _ _ _ _ _

theorem idealMHDSpeedXMinus_nonpos (γ : ℝ) (WE WW : Fin 10 → ℝ) :
    idealMHDSpeedXMinus γ WE WW ≤ 0 := idealMHDSpeedMinus_nonpos _ _ _ _ _ _

theorem idealMHDSpeedXMinus_le_idealMHDSpeedXPlus (γ : ℝ) (WE WW : Fin 10 → ℝ) :
    idealMHDSpeedXMinus γ WE WW ≤ idealMHDSpeedXPlus γ WE WW :=
  idealMHDSpeedMinus_le_idealMHDSpeedPlus _ _ _ _ _ _

theorem idealMHDSpeedXMinus_le_left (γ : ℝ) (WE WW : Fin 10 → ℝ) :
    idealMHDSpeedXMinus γ WE WW ≤ WE 1 :=
  idealMHDSpeedMinus_le_left (idealMHDFastSpeedX_nonneg γ WE)
    (idealMHDBetaJump_nonneg _ _ _ _ _ _ _ _) _ _ _ _

theorem left_le_idealMHDSpeedXPlus (γ : ℝ) (WE WW : Fin 10 → ℝ) :
    WE 1 ≤ idealMHDSpeedXPlus γ WE WW :=
  left_le_idealMHDSpeedPlus (idealMHDFastSpeedX_nonneg γ WE)
    (idealMHDBetaJump_nonneg _ _ _ _ _ _ _ _) _ _ _ _

theorem idealMHDSpeedXMinus_le_right (γ : ℝ) (WE WW : Fin 10 → ℝ) :
    idealMHDSpeedXMinus γ WE WW ≤ WW 1 :=
  idealMHDSpeedMinus_le_right (idealMHDFastSpeedX_nonneg γ WW)
    (idealMHDBetaJump_nonneg _ _ _ _ _ _ _ _) _ _ _ _

theorem right_le_idealMHDSpeedXPlus (γ : ℝ) (WE WW : Fin 10 → ℝ) :
    WW 1 ≤ idealMHDSpeedXPlus γ WE WW :=
  right_le_idealMHDSpeedPlus (idealMHDFastSpeedX_nonneg γ WW)
    (idealMHDBetaJump_nonneg _ _ _ _ _ _ _ _) _ _ _ _

/-- Strict separation $s_{j+1/2,k}^- < s_{j+1/2,k}^+$ whenever $\gamma > 0$,
$\rho^{\mathrm{E}} > 0$, and $p^{\mathrm{E}} > 0$. -/
theorem idealMHDSpeedXMinus_lt_idealMHDSpeedXPlus {γ : ℝ} {WE WW : Fin 10 → ℝ}
    (hρ : 0 < WE 0) (hγ : 0 < γ) (hp : 0 < WE 7) :
    idealMHDSpeedXMinus γ WE WW < idealMHDSpeedXPlus γ WE WW :=
  idealMHDSpeedMinus_lt_idealMHDSpeedPlus (idealMHDFastSpeedX_pos hρ hγ hp)
    (idealMHDBetaJump_nonneg _ _ _ _ _ _ _ _) _ _ _ _

theorem idealMHDSpeedYPlus_nonneg (γ : ℝ) (WN WS : Fin 10 → ℝ) :
    0 ≤ idealMHDSpeedYPlus γ WN WS := idealMHDSpeedPlus_nonneg _ _ _ _ _ _

theorem idealMHDSpeedYMinus_nonpos (γ : ℝ) (WN WS : Fin 10 → ℝ) :
    idealMHDSpeedYMinus γ WN WS ≤ 0 := idealMHDSpeedMinus_nonpos _ _ _ _ _ _

theorem idealMHDSpeedYMinus_le_idealMHDSpeedYPlus (γ : ℝ) (WN WS : Fin 10 → ℝ) :
    idealMHDSpeedYMinus γ WN WS ≤ idealMHDSpeedYPlus γ WN WS :=
  idealMHDSpeedMinus_le_idealMHDSpeedPlus _ _ _ _ _ _

theorem idealMHDSpeedYMinus_le_left (γ : ℝ) (WN WS : Fin 10 → ℝ) :
    idealMHDSpeedYMinus γ WN WS ≤ WN 2 :=
  idealMHDSpeedMinus_le_left (idealMHDFastSpeedY_nonneg γ WN)
    (idealMHDBetaJump_nonneg _ _ _ _ _ _ _ _) _ _ _ _

theorem left_le_idealMHDSpeedYPlus (γ : ℝ) (WN WS : Fin 10 → ℝ) :
    WN 2 ≤ idealMHDSpeedYPlus γ WN WS :=
  left_le_idealMHDSpeedPlus (idealMHDFastSpeedY_nonneg γ WN)
    (idealMHDBetaJump_nonneg _ _ _ _ _ _ _ _) _ _ _ _

theorem idealMHDSpeedYMinus_le_right (γ : ℝ) (WN WS : Fin 10 → ℝ) :
    idealMHDSpeedYMinus γ WN WS ≤ WS 2 :=
  idealMHDSpeedMinus_le_right (idealMHDFastSpeedY_nonneg γ WS)
    (idealMHDBetaJump_nonneg _ _ _ _ _ _ _ _) _ _ _ _

theorem right_le_idealMHDSpeedYPlus (γ : ℝ) (WN WS : Fin 10 → ℝ) :
    WS 2 ≤ idealMHDSpeedYPlus γ WN WS :=
  right_le_idealMHDSpeedPlus (idealMHDFastSpeedY_nonneg γ WS)
    (idealMHDBetaJump_nonneg _ _ _ _ _ _ _ _) _ _ _ _

/-- Strict separation $s_{j,k+1/2}^- < s_{j,k+1/2}^+$ whenever $\gamma > 0$,
$\rho^{\mathrm{N}} > 0$, and $p^{\mathrm{N}} > 0$. -/
theorem idealMHDSpeedYMinus_lt_idealMHDSpeedYPlus {γ : ℝ} {WN WS : Fin 10 → ℝ}
    (hρ : 0 < WN 0) (hγ : 0 < γ) (hp : 0 < WN 7) :
    idealMHDSpeedYMinus γ WN WS < idealMHDSpeedYPlus γ WN WS :=
  idealMHDSpeedMinus_lt_idealMHDSpeedPlus (idealMHDFastSpeedY_pos hρ hγ hp)
    (idealMHDBetaJump_nonneg _ _ _ _ _ _ _ _) _ _ _ _

end WaveSpeeds

end Papers.arxiv_2212_02682

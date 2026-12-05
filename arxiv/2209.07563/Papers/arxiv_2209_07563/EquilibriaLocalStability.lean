module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruce Pell, Samantha Brozak, Tin Phan,
   Fuqing Wu, Yang Kuang, "The emergence of a virus variant: dynamics of a competition model
   with cross-immunity time-delay validated by wastewater surveillance data for COVID-19",
   arXiv:2209.07563 (v1), https://arxiv.org/abs/2209.07563v1. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_07563.Defs

import PaperLib.Analysis.ODE.LocalStability
import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import TauCeti.Analysis.ODE.ScalarLinear

/-!
# Steady-State Classification, Linearized Delay Stability, and Harmless Cross-Immunity Delay

Steady-state classification, coexistence threshold geometry, characteristic quasi-polynomials,
delay-independent linearized stability/instability, harmless-delay invariance, and zero-delay
nonlinear ODE stability/instability for Section 2.2 of Pell, Brozak, Phan, Wu, and Kuang
(`arXiv:2209.07563v1`).

## Main declarations

* Steady states and uniqueness: `isEquilibriumPoint_{diseaseFreeEq,strainOneEq,strainTwoEq}`,
  `diseaseFreeEq_mem_nonnegStateSet`, `isEquilibriumPoint_and_strain_zero_iff`,
  `strainOneEq_pos_iff`, `isEquilibriumPoint_and_strainOne_pos_iff`, `strainTwoEq_pos_iff`,
  `isEquilibriumPoint_and_strainTwo_pos_iff`, `basicReprodNum_lt_upper_cap`,
  `isEquilibriumPoint_coexistenceEq`, `coexistenceEq_mem_posStateSet_iff`,
  `mem_posStateSet_and_isEquilibriumPoint_iff`, `exists_pos_equilibrium_iff`,
  `existsUnique_pos_equilibrium_iff`, `paperDisplayedCoexistenceEq`,
  `not_isEquilibriumPoint_paperDisplayedCoexistenceEq_witness`, `PaperTableOneCoexistenceCond`,
  `paperTableOneCoexistenceCond_iff_reprod_two_lt_one`,
  `not_paperTableOneCoexistenceCond_iff_exists_pos_equilibrium_witness`.
* Threshold curve and Jacobians: `coexistenceThresholdCurve_eval_one`,
  `strainOneExclusionBound_eq_one_of_reprod_eq_one`, `one_lt_strainOneExclusionBound_and_lt_reprod`,
  `contDiff_competitionODEField`, `hasFDerivAt_competitionODEField`,
  `delayCharQuasipoly_{diseaseFreeEq,strainOneEq,strainTwoEq}`.
* Harmless delay and local stability/instability:
  `harmlessDelay_{diseaseFreeEq,strainOneEq,strainTwoEq}`,
  `isDelayIndepStable_{diseaseFreeEq,strainOneEq,strainTwoEq}`,
  `isHurwitzStable_{diseaseFreeEq,strainOneEq,strainTwoEq}`,
  `exists_pos_root_delayCharQuasipoly_{diseaseFreeEq,strainOneEq,strainTwoEq}`,
  `not_isDelayAsympStable_{diseaseFreeEq,strainOneEq,strainTwoEq}`,
  `isLocallyAsymptoticallyStable_{diseaseFreeEq,strainOneEq,strainTwoEq}`,
  `not_isLyapunovStable_{diseaseFreeEq,strainOneEq,strainTwoEq}`.

## Source correspondence

* `Draft6.tex` (`arXiv:2209.07563v1`), Section 2.2:
  `\label{eqn: E_0}`, `\label{eqn: E_c}` (L336–356),
  Proposition 3 (`\label{eq exist}`, L358–365), Remark 1 (`\label{eqn: R2 curve}`, L367–373),
  Propositions 4, 6, 8 (`\label{LAS E0}`, L375–585),
  Proposition 9 (L586–594, harmless delay), and Table 1 row 2 (`\label{tab: results}`, L1015).

## Formalization Notes

In display (6) (`Draft6.tex:354`), the numerator of $I_1^*$ is printed as
$d(R_1 - R_2)$ rather than $a(R_1 - R_2)$. On the Figure 4(d) coexistence parameter set,
`not_isEquilibriumPoint_paperDisplayedCoexistenceEq_witness` proves that `coexistenceEq` is the
unique positive equilibrium whereas `paperDisplayedCoexistenceEq` is not an equilibrium.

In Table 1, row 2 (`Draft6.tex:1015`), coexistence existence is written
as $\frac{a\beta_1}{d(\gamma_1 R_2 + d_1)} R_2 < R_1 < \frac{a\beta_1}{d d_1}$. Under positive
parameters this condition simplifies to $R_2 < 1$
(`paperTableOneCoexistenceCond_iff_reprod_two_lt_one`) and disagrees in both directions with
`exists_pos_equilibrium_iff` under all standing assumptions (`d ≤ d₁, d ≤ d₂`), as verified by
`not_paperTableOneCoexistenceCond_iff_exists_pos_equilibrium_witness`.
-/

public section

namespace Papers.arxiv_2209_07563

open Complex Filter Matrix ODE Polynomial Set Topology

variable {a d β₁ β₂ γ₁ γ₂ d₁ d₂ : ℝ}

private lemma forall_fin4 {P : Fin 4 → Prop} : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3⟩, fun ⟨h0, h1, h2, h3⟩ ⟨k, hk⟩ ↦
    match k, hk with
    | 0, _ => h0 | 1, _ => h1 | 2, _ => h2 | 3, _ => h3 | _ + 4, hk => absurd hk (by omega)⟩

private lemma ext_fin4_iff {α : Type*} {u v : Fin 4 → α} :
    u = v ↔ u 0 = v 0 ∧ u 1 = v 1 ∧ u 2 = v 2 ∧ u 3 = v 3 := by rw [funext_iff, forall_fin4]

private lemma isEquilibriumPoint_coords {x : Fin 4 → ℝ} :
    IsEquilibriumPoint a d β₁ β₂ γ₁ γ₂ d₁ d₂ x ↔
      a - d * x 0 - β₁ * x 0 * x 1 - β₂ * x 0 * x 2 = 0 ∧
      β₁ * x 0 * x 1 - γ₁ * x 1 - d₁ * x 1 = 0 ∧
      β₂ * x 0 * x 2 + β₂ * x 3 * x 2 - γ₂ * x 2 - d₂ * x 2 = 0 ∧
      γ₁ * x 1 - β₂ * x 3 * x 2 - d * x 3 = 0 := by
  rw [isEquilibriumPoint_iff, ext_fin4_iff]
  simp [competitionStepField_zero, competitionStepField_one, competitionStepField_two,
    competitionStepField_three]

/-! ### 1. Classification of Steady States and Display Discrepancy Counterexample -/

/-- Whenever $d \ne 0$, $E_0 = (a / d, 0, 0, 0)$ is a steady state of the competition system. -/
theorem isEquilibriumPoint_diseaseFreeEq (hd : d ≠ 0) :
    IsEquilibriumPoint a d β₁ β₂ γ₁ γ₂ d₁ d₂ (diseaseFreeEq a d) := by
  rw [isEquilibriumPoint_coords]; simp [mul_div_cancel₀ _ hd]

/-- For $a, d > 0$, $E_0$ lies in `nonnegStateSet` with strictly positive susceptible level. -/
theorem diseaseFreeEq_mem_nonnegStateSet (ha : 0 < a) (hd : 0 < d) :
    diseaseFreeEq a d ∈ nonnegStateSet ∧ 0 < diseaseFreeEq a d 0 := by
  rw [mem_nonnegStateSet_iff, forall_fin4]; simp [div_pos ha hd, (div_pos ha hd).le]

/-- When $d \ne 0$, $E_0$ is the unique steady state with $I_1 = 0$ and $I_2 = 0$. -/
theorem isEquilibriumPoint_and_strain_zero_iff {x : Fin 4 → ℝ} (hd : d ≠ 0) :
    (IsEquilibriumPoint a d β₁ β₂ γ₁ γ₂ d₁ d₂ x ∧ x 1 = 0 ∧ x 2 = 0) ↔ x = diseaseFreeEq a d := by
  rw [isEquilibriumPoint_coords, ext_fin4_iff]
  refine ⟨fun ⟨⟨h0, _, _, h3⟩, hx1, hx2⟩ ↦ ?_, fun ⟨hx0, hx1, hx2, hx3⟩ ↦
    by simp [hx0, hx1, hx2, hx3, mul_div_cancel₀ _ hd]⟩
  rw [hx1, hx2] at h0 h3
  have hx0 : x 0 = a / d := by field_simp [hd]; linarith
  have hx3 : x 3 = 0 := (mul_eq_zero.mp (by linarith : d * x 3 = 0)).resolve_left hd
  simp [hx0, hx1, hx2, hx3]

/-- Under positive strain-1 and demographic rates, $E_1$ is algebraically a steady state. -/
theorem isEquilibriumPoint_strainOneEq (hd : 0 < d) (hβ₁ : 0 < β₁) (hγ₁ : 0 < γ₁) (hd₁ : 0 < d₁) :
    IsEquilibriumPoint a d β₁ β₂ γ₁ γ₂ d₁ d₂ (strainOneEq a d β₁ γ₁ d₁) := by
  rw [isEquilibriumPoint_coords]
  simp only [strainOneEq_zero, strainOneEq_one, strainOneEq_two, strainOneEq_three,
    basicReprodNum_apply, mul_zero, sub_zero, add_zero]
  exact ⟨by field_simp [hd.ne', hβ₁.ne', (add_pos hd₁ hγ₁).ne']; ring,
    by field_simp [hβ₁.ne']; ring, trivial, by field_simp [hβ₁.ne']; ring⟩

/-- Under positive strain-1 and demographic rates, $E_1$ has strictly positive $S, I_1, R_l$
coordinates (with $I_2 = 0$) if and only if $1 < R_1$. -/
theorem strainOneEq_pos_iff (hd : 0 < d) (hβ₁ : 0 < β₁) (hγ₁ : 0 < γ₁) (hd₁ : 0 < d₁) :
    (0 < strainOneEq a d β₁ γ₁ d₁ 0 ∧ 0 < strainOneEq a d β₁ γ₁ d₁ 1 ∧
      strainOneEq a d β₁ γ₁ d₁ 2 = 0 ∧ 0 < strainOneEq a d β₁ γ₁ d₁ 3) ↔
      1 < basicReprodNum a d β₁ γ₁ d₁ := by
  simp only [strainOneEq_zero, strainOneEq_one, strainOneEq_two, strainOneEq_three, true_and]
  exact ⟨fun ⟨_, h1, _⟩ ↦ by linarith [pos_of_mul_pos_right h1 (div_pos hd hβ₁).le], fun hr₁ ↦
    ⟨div_pos (add_pos hγ₁ hd₁) hβ₁, mul_pos (div_pos hd hβ₁) (sub_pos.mpr hr₁),
      mul_pos (div_pos hγ₁ hβ₁) (sub_pos.mpr hr₁)⟩⟩

/-- Under positive strain-1 and demographic rates, $E_1$ is the unique steady state with
$I_1 > 0$ and $I_2 = 0$, existing if and only if $1 < R_1$. -/
theorem isEquilibriumPoint_and_strainOne_pos_iff {x : Fin 4 → ℝ}
    (hd : 0 < d) (hβ₁ : 0 < β₁) (hγ₁ : 0 < γ₁) (hd₁ : 0 < d₁) :
    (IsEquilibriumPoint a d β₁ β₂ γ₁ γ₂ d₁ d₂ x ∧ 0 < x 1 ∧ x 2 = 0) ↔
      x = strainOneEq a d β₁ γ₁ d₁ ∧ 1 < basicReprodNum a d β₁ γ₁ d₁ := by
  have hdγ₁ : 0 < d₁ + γ₁ := add_pos hd₁ hγ₁
  constructor
  · rintro ⟨heq, hx1, hx2⟩; obtain ⟨h0, h1, _, h3⟩ := isEquilibriumPoint_coords.mp heq
    rw [hx2] at h0 h3
    have hx0 : x 0 = (γ₁ + d₁) / β₁ := by
      have := (mul_eq_zero.mp (by linarith : (β₁ * x 0 - (γ₁ + d₁)) * x 1 = 0)).resolve_right
        hx1.ne'
      field_simp [hβ₁.ne']; linarith
    have hx1_eq : x 1 = (d / β₁) * (basicReprodNum a d β₁ γ₁ d₁ - 1) := by
      rw [hx0] at h0; rw [basicReprodNum_apply]; field_simp [hd.ne', hβ₁.ne', hdγ₁.ne'] at h0 ⊢
      linarith
    have hx3_eq : x 3 = (γ₁ / β₁) * (basicReprodNum a d β₁ γ₁ d₁ - 1) := by
      have hd3 : d * x 3 = γ₁ * x 1 := by linarith
      rw [hx1_eq] at hd3; field_simp [hd.ne', hβ₁.ne'] at hd3 ⊢; linarith
    exact ⟨ext_fin4_iff.mpr (by simp [hx0, hx1_eq, hx2, hx3_eq]),
      by rw [hx1_eq] at hx1; linarith [pos_of_mul_pos_right hx1 (div_pos hd hβ₁).le]⟩
  · rintro ⟨rfl, hr₁⟩; have hp := (strainOneEq_pos_iff hd hβ₁ hγ₁ hd₁).mpr hr₁
    exact ⟨isEquilibriumPoint_strainOneEq hd hβ₁ hγ₁ hd₁, hp.2.1, hp.2.2.1⟩

/-- Under positive strain-2 and demographic rates, $E_2$ is algebraically a steady state. -/
theorem isEquilibriumPoint_strainTwoEq (hd : 0 < d) (hβ₂ : 0 < β₂) (hγ₂ : 0 < γ₂) (hd₂ : 0 < d₂) :
    IsEquilibriumPoint a d β₁ β₂ γ₁ γ₂ d₁ d₂ (strainTwoEq a d β₂ γ₂ d₂) := by
  rw [isEquilibriumPoint_coords]
  simp only [strainTwoEq_zero, strainTwoEq_one, strainTwoEq_two, strainTwoEq_three,
    basicReprodNum_apply, mul_zero, sub_zero, zero_mul, add_zero]
  exact ⟨by field_simp [hd.ne', hβ₂.ne', (add_pos hd₂ hγ₂).ne']; ring, trivial,
    by field_simp [hβ₂.ne']; ring, trivial⟩

/-- Under positive strain-2 and demographic rates, $E_2$ has strictly positive $S$ and $I_2$
coordinates (with $I_1 = 0$ and $R_l = 0$) if and only if $1 < R_2$. -/
theorem strainTwoEq_pos_iff (hd : 0 < d) (hβ₂ : 0 < β₂) (hγ₂ : 0 < γ₂) (hd₂ : 0 < d₂) :
    (0 < strainTwoEq a d β₂ γ₂ d₂ 0 ∧ strainTwoEq a d β₂ γ₂ d₂ 1 = 0 ∧
      0 < strainTwoEq a d β₂ γ₂ d₂ 2 ∧ strainTwoEq a d β₂ γ₂ d₂ 3 = 0) ↔
      1 < basicReprodNum a d β₂ γ₂ d₂ := by
  simp only [strainTwoEq_zero, strainTwoEq_one, strainTwoEq_two, strainTwoEq_three, true_and,
    and_true]
  exact ⟨fun ⟨_, h2⟩ ↦ by linarith [pos_of_mul_pos_right h2 (div_pos hd hβ₂).le],
    fun hr₂ ↦ ⟨div_pos (add_pos hγ₂ hd₂) hβ₂, mul_pos (div_pos hd hβ₂) (sub_pos.mpr hr₂)⟩⟩

/-- Under positive strain-2 and demographic rates, $E_2$ is the unique steady state with
$I_1 = 0$ and $I_2 > 0$, existing if and only if $1 < R_2$. -/
theorem isEquilibriumPoint_and_strainTwo_pos_iff {x : Fin 4 → ℝ}
    (hd : 0 < d) (hβ₂ : 0 < β₂) (hγ₂ : 0 < γ₂) (hd₂ : 0 < d₂) :
    (IsEquilibriumPoint a d β₁ β₂ γ₁ γ₂ d₁ d₂ x ∧ x 1 = 0 ∧ 0 < x 2) ↔
      x = strainTwoEq a d β₂ γ₂ d₂ ∧ 1 < basicReprodNum a d β₂ γ₂ d₂ := by
  have hdγ₂ : 0 < d₂ + γ₂ := add_pos hd₂ hγ₂
  constructor
  · rintro ⟨heq, hx1, hx2⟩; obtain ⟨h0, _, h2, h3⟩ := isEquilibriumPoint_coords.mp heq
    rw [hx1] at h0 h3
    have hx3 : x 3 = 0 := (mul_eq_zero.mp (by linarith : (β₂ * x 2 + d) * x 3 = 0)).resolve_left
      (add_pos (mul_pos hβ₂ hx2) hd).ne'
    have hx0 : x 0 = (γ₂ + d₂) / β₂ := by
      rw [hx3] at h2
      have := (mul_eq_zero.mp (by linarith : (β₂ * x 0 - (γ₂ + d₂)) * x 2 = 0)).resolve_right
        hx2.ne'
      field_simp [hβ₂.ne']; linarith
    have hx2_eq : x 2 = (d / β₂) * (basicReprodNum a d β₂ γ₂ d₂ - 1) := by
      rw [hx0] at h0; rw [basicReprodNum_apply]; field_simp [hd.ne', hβ₂.ne', hdγ₂.ne'] at h0 ⊢
      linarith
    exact ⟨ext_fin4_iff.mpr (by simp [hx0, hx1, hx2_eq, hx3]),
      by rw [hx2_eq] at hx2; linarith [pos_of_mul_pos_right hx2 (div_pos hd hβ₂).le]⟩
  · rintro ⟨rfl, hr₂⟩; have hp := (strainTwoEq_pos_iff hd hβ₂ hγ₂ hd₂).mpr hr₂
    exact ⟨isEquilibriumPoint_strainTwoEq hd hβ₂ hγ₂ hd₂, hp.2.1, hp.2.2.1⟩

/-- For positive parameters $a, d, \beta_1, \gamma_1, d_1 > 0$, $R_1 < \frac{a \beta_1}{d d_1}$. -/
theorem basicReprodNum_lt_upper_cap
    (ha : 0 < a) (hd : 0 < d) (hβ₁ : 0 < β₁) (hγ₁ : 0 < γ₁) (hd₁ : 0 < d₁) :
    basicReprodNum a d β₁ γ₁ d₁ < a * β₁ / (d * d₁) := by
  rw [basicReprodNum_apply]
  exact div_lt_div_of_pos_left (mul_pos ha hβ₁) (mul_pos hd hd₁)
    (mul_lt_mul_of_pos_left (lt_add_of_pos_right d₁ hγ₁) hd)

/-- Under positive parameters with $R_2 \ne \frac{a \beta_1}{d d_1}$, `coexistenceEq` is an
algebraic steady state of the two-strain competition system. -/
theorem isEquilibriumPoint_coexistenceEq
    (ha : 0 < a) (hd : 0 < d) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hcap : basicReprodNum a d β₂ γ₂ d₂ ≠ a * β₁ / (d * d₁)) :
    IsEquilibriumPoint a d β₁ β₂ γ₁ γ₂ d₁ d₂ (coexistenceEq a d β₁ β₂ γ₁ γ₂ d₁ d₂) := by
  set r₁ := basicReprodNum a d β₁ γ₁ d₁; set r₂ := basicReprodNum a d β₂ γ₂ d₂
  have hdγ₁ : 0 < d₁ + γ₁ := add_pos hd₁ hγ₁; have hdγ₂ : 0 < d₂ + γ₂ := add_pos hd₂ hγ₂
  have hr₁_pos : 0 < r₁ := by
    dsimp [r₁]; rw [basicReprodNum_apply]; exact div_pos (mul_pos ha hβ₁) (mul_pos hd hdγ₁)
  have hr₂_pos : 0 < r₂ := by
    dsimp [r₂]; rw [basicReprodNum_apply]; exact div_pos (mul_pos ha hβ₂) (mul_pos hd hdγ₂)
  have haβ₁ : a * β₁ = r₁ * d * (d₁ + γ₁) := by
    dsimp [r₁]; rw [basicReprodNum_apply]; field_simp [hd.ne', hdγ₁.ne']
  set q := a * β₁ - d * d₁ * r₂
  have hq : q ≠ 0 := fun h0 ↦ hcap (by dsimp [q] at h0; field_simp [hd.ne', hd₁.ne']; linarith)
  set i₁ := coexistenceI₁ a d β₁ β₂ γ₁ γ₂ d₁ d₂; set i₂ := coexistenceI₂ a d β₁ β₂ γ₁ γ₂ d₁ d₂
  have hi₁ : i₁ * q = a * d * (r₁ - r₂) := by
    dsimp [i₁]; rw [coexistenceI₁_apply]
    change a * (r₁ - r₂) / (d₁ * (a * β₁ / (d * d₁) - r₂)) * q = _
    rw [show d₁ * (a * β₁ / (d * d₁) - r₂) = q / d by dsimp [q]; field_simp [hd.ne', hd₁.ne']]
    field_simp [hd.ne', hq]
  have hcurve_ne : d * (γ₁ * r₁ + d₁) ≠ 0 := (mul_pos hd (add_pos (mul_pos hγ₁ hr₁_pos) hd₁)).ne'
  have hβi₂ : β₂ * i₂ * q = d * (d * (γ₁ * r₁ + d₁) * r₂ - a * β₁) := by
    dsimp [i₂]; rw [coexistenceI₂_apply]
    change β₂ * (d * (γ₁ * r₁ + d₁) * (r₂ - a * β₁ / (d * (γ₁ * r₁ + d₁))) /
      (d₁ * β₂ * (a * β₁ / (d₁ * d) - r₂))) * q = _
    rw [show d₁ * β₂ * (a * β₁ / (d₁ * d) - r₂) = β₂ * q / d by
      dsimp [q]; field_simp [hd.ne', hd₁.ne']]
    field_simp [hβ₂.ne', hd.ne', hq, hcurve_ne]
  set r₃ := (a / d) * ((r₁ - r₂) / (r₁ * r₂))
  have hr₃ : r₃ * (d * r₁ * r₂) = a * (r₁ - r₂) := by
    dsimp [r₃]; field_simp [hd.ne', hr₁_pos.ne', hr₂_pos.ne']
  have hsum : (γ₁ + d₁) / β₁ + r₃ = (γ₂ + d₂) / β₂ := by
    dsimp [r₃, r₁, r₂]; rw [basicReprodNum_apply, basicReprodNum_apply]
    field_simp [ha.ne', hd.ne', hβ₁.ne', hβ₂.ne', hdγ₁.ne', hdγ₂.ne']; ring
  have hs₀ : ((γ₁ + d₁) / β₁) * β₁ = γ₁ + d₁ := div_mul_cancel₀ _ hβ₁.ne'
  rw [isEquilibriumPoint_coords]
  simp only [coexistenceEq_zero, coexistenceEq_one, coexistenceEq_two, coexistenceEq_three]
  change a - d * ((γ₁ + d₁) / β₁) - β₁ * ((γ₁ + d₁) / β₁) * i₁ -
      β₂ * ((γ₁ + d₁) / β₁) * i₂ = 0 ∧
    β₁ * ((γ₁ + d₁) / β₁) * i₁ - γ₁ * i₁ - d₁ * i₁ = 0 ∧
    β₂ * ((γ₁ + d₁) / β₁) * i₂ + β₂ * r₃ * i₂ - γ₂ * i₂ - d₂ * i₂ = 0 ∧
    γ₁ * i₁ - β₂ * r₃ * i₂ - d * r₃ = 0
  refine ⟨?_, by linear_combination i₁ * hs₀, ?_, ?_⟩
  · refine (mul_eq_zero.mp ((mul_eq_zero.mp ?_).resolve_right hq)).resolve_right hβ₁.ne'
    dsimp [q] at hi₁ hβi₂ ⊢
    linear_combination -(d * q + β₁ * i₁ * q + β₂ * i₂ * q) * hs₀ -
      (γ₁ + d₁) * (β₁ * hi₁ + hβi₂) + (a * β₁ + d * γ₁ * r₂) * haβ₁
  · rw [show β₂ * ((γ₁ + d₁) / β₁) * i₂ + β₂ * r₃ * i₂ - γ₂ * i₂ - d₂ * i₂ =
      (β₂ * ((γ₁ + d₁) / β₁ + r₃) - (γ₂ + d₂)) * i₂ by ring, hsum,
      mul_div_cancel₀ _ hβ₂.ne', sub_self, zero_mul]
  · refine (mul_eq_zero.mp ((mul_eq_zero.mp ?_).resolve_right hq)).resolve_right
      (mul_pos (mul_pos hd hr₁_pos) hr₂_pos).ne'
    dsimp [q] at hi₁ hβi₂ ⊢
    linear_combination d * r₁ * r₂ * γ₁ * hi₁ - r₃ * d * r₁ * r₂ * hβi₂ -
      d ^ 2 * γ₁ * r₁ * r₂ * hr₃

/-- Under positive parameters, `coexistenceEq` belongs to `posStateSet` if and only if
$\frac{a \beta_1}{d (\gamma_1 R_1 + d_1)} < R_2 < R_1$ and $R_2 < \frac{a \beta_1}{d d_1}$. -/
theorem coexistenceEq_mem_posStateSet_iff
    (ha : 0 < a) (hd : 0 < d) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) :
    coexistenceEq a d β₁ β₂ γ₁ γ₂ d₁ d₂ ∈ posStateSet ↔
      strainOneExclusionBound a d β₁ γ₁ d₁ < basicReprodNum a d β₂ γ₂ d₂ ∧
        basicReprodNum a d β₂ γ₂ d₂ < basicReprodNum a d β₁ γ₁ d₁ ∧
        basicReprodNum a d β₂ γ₂ d₂ < a * β₁ / (d * d₁) := by
  have hr₁_pos : 0 < basicReprodNum a d β₁ γ₁ d₁ := by
    rw [basicReprodNum_apply]; exact div_pos (mul_pos ha hβ₁) (mul_pos hd (add_pos hd₁ hγ₁))
  have hr₂_pos : 0 < basicReprodNum a d β₂ γ₂ d₂ := by
    rw [basicReprodNum_apply]; exact div_pos (mul_pos ha hβ₂) (mul_pos hd (add_pos hd₂ hγ₂))
  have hden_curve : 0 < d * (γ₁ * basicReprodNum a d β₁ γ₁ d₁ + d₁) :=
    mul_pos hd (add_pos (mul_pos hγ₁ hr₁_pos) hd₁)
  rw [mem_posStateSet_iff, forall_fin4]
  simp only [coexistenceEq_zero, coexistenceEq_one, coexistenceEq_two, coexistenceEq_three,
    coexistenceI₁_apply, coexistenceI₂_apply]
  refine ⟨fun ⟨_, _, h2, h3⟩ ↦ ?_, fun ⟨hlow, hmid, hcap⟩ ↦ ?_⟩
  · have hmid : basicReprodNum a d β₂ γ₂ d₂ < basicReprodNum a d β₁ γ₁ d₁ := by
      linarith [(div_pos_iff_of_pos_right (mul_pos hr₁_pos hr₂_pos)).mp
        (pos_of_mul_pos_right h3 (div_pos ha hd).le)]
    have hcap := hmid.trans (basicReprodNum_lt_upper_cap ha hd hβ₁ hγ₁ hd₁)
    have hden2 : 0 < d₁ * β₂ * (a * β₁ / (d₁ * d) - basicReprodNum a d β₂ γ₂ d₂) := by
      rw [mul_comm d₁ d]; exact mul_pos (mul_pos hd₁ hβ₂) (sub_pos.mpr hcap)
    have hnum2 := pos_of_mul_pos_right ((div_pos_iff_of_pos_right hden2).mp h2) hden_curve.le
    rw [strainOneExclusionBound_apply]; exact ⟨by linarith, hmid, hcap⟩
  · rw [strainOneExclusionBound_apply] at hlow
    have hden2 : 0 < d₁ * β₂ * (a * β₁ / (d₁ * d) - basicReprodNum a d β₂ γ₂ d₂) := by
      rw [mul_comm d₁ d]; exact mul_pos (mul_pos hd₁ hβ₂) (sub_pos.mpr hcap)
    exact ⟨div_pos (add_pos hγ₁ hd₁) hβ₁,
      div_pos (mul_pos ha (sub_pos.mpr hmid)) (mul_pos hd₁ (sub_pos.mpr hcap)),
      div_pos (mul_pos hden_curve (sub_pos.mpr hlow)) hden2,
      mul_pos (div_pos ha hd) (div_pos (sub_pos.mpr hmid) (mul_pos hr₁_pos hr₂_pos))⟩

/-- Under positive parameters, $x$ is an equilibrium in `posStateSet` if and only if $x = E_c$ and
$\frac{a \beta_1}{d (\gamma_1 R_1 + d_1)} < R_2 < R_1$ with $R_2 < \frac{a \beta_1}{d d_1}$. -/
theorem mem_posStateSet_and_isEquilibriumPoint_iff {x : Fin 4 → ℝ}
    (ha : 0 < a) (hd : 0 < d) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) :
    (x ∈ posStateSet ∧ IsEquilibriumPoint a d β₁ β₂ γ₁ γ₂ d₁ d₂ x) ↔
      x = coexistenceEq a d β₁ β₂ γ₁ γ₂ d₁ d₂ ∧
        strainOneExclusionBound a d β₁ γ₁ d₁ < basicReprodNum a d β₂ γ₂ d₂ ∧
        basicReprodNum a d β₂ γ₂ d₂ < basicReprodNum a d β₁ γ₁ d₁ ∧
        basicReprodNum a d β₂ γ₂ d₂ < a * β₁ / (d * d₁) := by
  have hdγ₁ : 0 < d₁ + γ₁ := add_pos hd₁ hγ₁; have hdγ₂ : 0 < d₂ + γ₂ := add_pos hd₂ hγ₂
  have hr₁_pos : 0 < basicReprodNum a d β₁ γ₁ d₁ := by
    rw [basicReprodNum_apply]; exact div_pos (mul_pos ha hβ₁) (mul_pos hd hdγ₁)
  have hr₂_pos : 0 < basicReprodNum a d β₂ γ₂ d₂ := by
    rw [basicReprodNum_apply]; exact div_pos (mul_pos ha hβ₂) (mul_pos hd hdγ₂)
  constructor
  · rintro ⟨hx_pos, hx_eq⟩; have hxp := mem_posStateSet_iff.mp hx_pos
    obtain ⟨hx_eq0, hx_eq1, hx_eq2, hx_eq3⟩ := isEquilibriumPoint_coords.mp hx_eq
    have hx0 : x 0 = (γ₁ + d₁) / β₁ := by
      have := (mul_eq_zero.mp (by linarith : (β₁ * x 0 - (γ₁ + d₁)) * x 1 = 0)).resolve_right
        (hxp 1).ne'
      field_simp [hβ₁.ne']; linarith
    have hx03 : x 0 + x 3 = (γ₂ + d₂) / β₂ := by
      have := (mul_eq_zero.mp (by linarith : (β₂ * (x 0 + x 3) - (γ₂ + d₂)) * x 2 = 0))
        |>.resolve_right (hxp 2).ne'
      field_simp [hβ₂.ne']; linarith
    have hx3 : x 3 = (a / d) * ((basicReprodNum a d β₁ γ₁ d₁ - basicReprodNum a d β₂ γ₂ d₂) /
        (basicReprodNum a d β₁ γ₁ d₁ * basicReprodNum a d β₂ γ₂ d₂)) := by
      rw [show x 3 = (γ₂ + d₂) / β₂ - (γ₁ + d₁) / β₁ by linarith, basicReprodNum_apply,
        basicReprodNum_apply]
      field_simp [ha.ne', hd.ne', hβ₁.ne', hβ₂.ne', hdγ₁.ne', hdγ₂.ne']; ring
    have hmid : basicReprodNum a d β₂ γ₂ d₂ < basicReprodNum a d β₁ γ₁ d₁ := by
      have h3 := hxp 3; rw [hx3] at h3
      linarith [(div_pos_iff_of_pos_right (mul_pos hr₁_pos hr₂_pos)).mp
        (pos_of_mul_pos_right h3 (div_pos ha hd).le)]
    have hcap := hmid.trans (basicReprodNum_lt_upper_cap ha hd hβ₁ hγ₁ hd₁)
    obtain ⟨hec_eq0, _, _, hec_eq3⟩ := isEquilibriumPoint_coords.mp
      (isEquilibriumPoint_coexistenceEq ha hd hβ₁ hβ₂ hγ₁ hγ₂ hd₁ hd₂ hcap.ne)
    rw [coexistenceEq_zero, ← hx0] at hec_eq0; rw [coexistenceEq_three, ← hx3] at hec_eq3
    set ec := coexistenceEq a d β₁ β₂ γ₁ γ₂ d₁ d₂
    have hβx0 : β₁ * x 0 = γ₁ + d₁ := by rw [hx0]; exact mul_div_cancel₀ _ hβ₁.ne'
    have hlin0 : (γ₁ + d₁) * (x 1 - ec 1) + β₂ * x 0 * (x 2 - ec 2) = 0 := by
      linear_combination hec_eq0 - hx_eq0 - (x 1 - ec 1) * hβx0
    have hlin3 : γ₁ * (x 1 - ec 1) - β₂ * x 3 * (x 2 - ec 2) = 0 := by
      linear_combination hx_eq3 - hec_eq3
    have hx1 : x 1 = ec 1 := sub_eq_zero.mp ((mul_eq_zero.mp
      (by linear_combination x 3 * hlin0 + x 0 * hlin3 :
        ((γ₁ + d₁) * x 3 + γ₁ * x 0) * (x 1 - ec 1) = 0)).resolve_left
        (add_pos (mul_pos (add_pos hγ₁ hd₁) (hxp 3)) (mul_pos hγ₁ (hxp 0))).ne')
    have hx2 : x 2 = ec 2 := sub_eq_zero.mp ((mul_eq_zero.mp
      (by linear_combination γ₁ * hx1 - hlin3 : β₂ * x 3 * (x 2 - ec 2) = 0)).resolve_left
        (mul_pos hβ₂ (hxp 3)).ne')
    have hx_ec : x = coexistenceEq a d β₁ β₂ γ₁ γ₂ d₁ d₂ := ext_fin4_iff.mpr
      ⟨by simp [hx0], hx1, hx2, by simp [hx3]⟩
    rw [hx_ec] at hx_pos
    exact ⟨hx_ec, (coexistenceEq_mem_posStateSet_iff ha hd hβ₁ hβ₂ hγ₁ hγ₂ hd₁ hd₂).mp hx_pos⟩
  · rintro ⟨rfl, hlow, hmid, hcap⟩
    exact ⟨(coexistenceEq_mem_posStateSet_iff ha hd hβ₁ hβ₂ hγ₁ hγ₂ hd₁ hd₂).mpr
      ⟨hlow, hmid, hcap⟩,
      isEquilibriumPoint_coexistenceEq ha hd hβ₁ hβ₂ hγ₁ hγ₂ hd₁ hd₂ hcap.ne⟩

/-- Under positive parameters, an equilibrium in `posStateSet` exists if and only if
$\frac{a \beta_1}{d (\gamma_1 R_1 + d_1)} < R_2 < R_1$ and $R_2 < \frac{a \beta_1}{d d_1}$. -/
theorem exists_pos_equilibrium_iff
    (ha : 0 < a) (hd : 0 < d) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) :
    (∃ x ∈ posStateSet, IsEquilibriumPoint a d β₁ β₂ γ₁ γ₂ d₁ d₂ x) ↔
      strainOneExclusionBound a d β₁ γ₁ d₁ < basicReprodNum a d β₂ γ₂ d₂ ∧
        basicReprodNum a d β₂ γ₂ d₂ < basicReprodNum a d β₁ γ₁ d₁ ∧
        basicReprodNum a d β₂ γ₂ d₂ < a * β₁ / (d * d₁) :=
  ⟨fun ⟨_, hxp, hxe⟩ ↦ ((mem_posStateSet_and_isEquilibriumPoint_iff
    ha hd hβ₁ hβ₂ hγ₁ hγ₂ hd₁ hd₂).mp ⟨hxp, hxe⟩).2,
   fun h ↦ ⟨coexistenceEq a d β₁ β₂ γ₁ γ₂ d₁ d₂,
    (mem_posStateSet_and_isEquilibriumPoint_iff ha hd hβ₁ hβ₂ hγ₁ hγ₂ hd₁ hd₂).mpr ⟨rfl, h⟩⟩⟩

/-- Under positive parameters, a unique equilibrium in `posStateSet` exists if and only if
$\frac{a \beta_1}{d (\gamma_1 R_1 + d_1)} < R_2 < R_1$ and $R_2 < \frac{a \beta_1}{d d_1}$. -/
theorem existsUnique_pos_equilibrium_iff
    (ha : 0 < a) (hd : 0 < d) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) :
    (∃! x : Fin 4 → ℝ, x ∈ posStateSet ∧ IsEquilibriumPoint a d β₁ β₂ γ₁ γ₂ d₁ d₂ x) ↔
      strainOneExclusionBound a d β₁ γ₁ d₁ < basicReprodNum a d β₂ γ₂ d₂ ∧
        basicReprodNum a d β₂ γ₂ d₂ < basicReprodNum a d β₁ γ₁ d₁ ∧
        basicReprodNum a d β₂ γ₂ d₂ < a * β₁ / (d * d₁) :=
  ⟨fun ⟨_, hx, _⟩ ↦ ((mem_posStateSet_and_isEquilibriumPoint_iff
    ha hd hβ₁ hβ₂ hγ₁ hγ₂ hd₁ hd₂).mp hx).2,
   fun h ↦ ⟨coexistenceEq a d β₁ β₂ γ₁ γ₂ d₁ d₂,
    (mem_posStateSet_and_isEquilibriumPoint_iff ha hd hβ₁ hβ₂ hγ₁ hγ₂ hd₁ hd₂).mpr ⟨rfl, h⟩,
    fun _ hy ↦ ((mem_posStateSet_and_isEquilibriumPoint_iff ha hd hβ₁ hβ₂ hγ₁ hγ₂ hd₁ hd₂).mp
      hy).1⟩⟩

/-- Candidate coexistence vector obtained when the numerator of the $I_1^*$ coordinate uses the
natural death rate $d (R_1 - R_2)$ in place of the recruitment rate $a (R_1 - R_2)$. -/
noncomputable def paperDisplayedCoexistenceEq (a d β₁ β₂ γ₁ γ₂ d₁ d₂ : ℝ) : Fin 4 → ℝ :=
  let r₁ := basicReprodNum a d β₁ γ₁ d₁; let r₂ := basicReprodNum a d β₂ γ₂ d₂
  ![(γ₁ + d₁) / β₁, d * (r₁ - r₂) / (d₁ * (a * β₁ / (d * d₁) - r₂)),
    coexistenceI₂ a d β₁ β₂ γ₁ γ₂ d₁ d₂, (a / d) * ((r₁ - r₂) / (r₁ * r₂))]

/-- Definitional formula for `paperDisplayedCoexistenceEq`. -/
theorem paperDisplayedCoexistenceEq_def (a d β₁ β₂ γ₁ γ₂ d₁ d₂ : ℝ) :
    paperDisplayedCoexistenceEq a d β₁ β₂ γ₁ γ₂ d₁ d₂ =
      ![(γ₁ + d₁) / β₁,
        d * (basicReprodNum a d β₁ γ₁ d₁ - basicReprodNum a d β₂ γ₂ d₂) /
          (d₁ * (a * β₁ / (d * d₁) - basicReprodNum a d β₂ γ₂ d₂)),
        coexistenceI₂ a d β₁ β₂ γ₁ γ₂ d₁ d₂,
        (a / d) * ((basicReprodNum a d β₁ γ₁ d₁ - basicReprodNum a d β₂ γ₂ d₂) /
          (basicReprodNum a d β₁ γ₁ d₁ * basicReprodNum a d β₂ γ₂ d₂))] := by rfl

/-- Susceptible coordinate of `paperDisplayedCoexistenceEq`. -/
@[simp, grind =] theorem paperDisplayedCoexistenceEq_zero (a d β₁ β₂ γ₁ γ₂ d₁ d₂ : ℝ) :
    paperDisplayedCoexistenceEq a d β₁ β₂ γ₁ γ₂ d₁ d₂ 0 = (γ₁ + d₁) / β₁ := by rfl

/-- Strain-1 infectious coordinate of `paperDisplayedCoexistenceEq`. -/
@[simp, grind =] theorem paperDisplayedCoexistenceEq_one (a d β₁ β₂ γ₁ γ₂ d₁ d₂ : ℝ) :
    paperDisplayedCoexistenceEq a d β₁ β₂ γ₁ γ₂ d₁ d₂ 1 =
      d * (basicReprodNum a d β₁ γ₁ d₁ - basicReprodNum a d β₂ γ₂ d₂) /
        (d₁ * (a * β₁ / (d * d₁) - basicReprodNum a d β₂ γ₂ d₂)) := by rfl

/-- Strain-2 infectious coordinate of `paperDisplayedCoexistenceEq`. -/
@[simp, grind =] theorem paperDisplayedCoexistenceEq_two (a d β₁ β₂ γ₁ γ₂ d₁ d₂ : ℝ) :
    paperDisplayedCoexistenceEq a d β₁ β₂ γ₁ γ₂ d₁ d₂ 2 =
      coexistenceI₂ a d β₁ β₂ γ₁ γ₂ d₁ d₂ := by rfl

/-- Recovered coordinate of `paperDisplayedCoexistenceEq`. -/
@[simp, grind =] theorem paperDisplayedCoexistenceEq_three (a d β₁ β₂ γ₁ γ₂ d₁ d₂ : ℝ) :
    paperDisplayedCoexistenceEq a d β₁ β₂ γ₁ γ₂ d₁ d₂ 3 =
      (a / d) * ((basicReprodNum a d β₁ γ₁ d₁ - basicReprodNum a d β₂ γ₂ d₂) /
        (basicReprodNum a d β₁ γ₁ d₁ * basicReprodNum a d β₂ γ₂ d₂)) := by rfl

/-- Concrete coexistence counterexample (`a = 10`, `d = 1/20`, `d₁ = d₂ = 3/20`, `γ₁ = 1/4`,
`γ₂ = 1/5`, `β₁ = 9/1000`, `β₂ = 3/1000`): `coexistenceEq` is a positive equilibrium in
`posStateSet`, whereas `paperDisplayedCoexistenceEq` is not an equilibrium. -/
theorem not_isEquilibriumPoint_paperDisplayedCoexistenceEq_witness :
    let a : ℝ := 10; let d : ℝ := 1 / 20; let β₁ : ℝ := 9 / 1000; let β₂ : ℝ := 3 / 1000
    let γ₁ : ℝ := 1 / 4; let γ₂ : ℝ := 1 / 5; let d₁ : ℝ := 3 / 20; let d₂ : ℝ := 3 / 20
    d ≤ d₁ ∧ d ≤ d₂ ∧
      strainOneExclusionBound a d β₁ γ₁ d₁ < basicReprodNum a d β₂ γ₂ d₂ ∧
      basicReprodNum a d β₂ γ₂ d₂ < basicReprodNum a d β₁ γ₁ d₁ ∧
      basicReprodNum a d β₁ γ₁ d₁ < a * β₁ / (d * d₁) ∧
      coexistenceEq a d β₁ β₂ γ₁ γ₂ d₁ d₂ ∈ posStateSet ∧
      IsEquilibriumPoint a d β₁ β₂ γ₁ γ₂ d₁ d₂ (coexistenceEq a d β₁ β₂ γ₁ γ₂ d₁ d₂) ∧
      ¬ IsEquilibriumPoint a d β₁ β₂ γ₁ γ₂ d₁ d₂
        (paperDisplayedCoexistenceEq a d β₁ β₂ γ₁ γ₂ d₁ d₂) := by
  dsimp only
  have hineq :
      strainOneExclusionBound 10 (1 / 20) (9 / 1000) (1 / 4) (3 / 20) <
        basicReprodNum 10 (1 / 20) (3 / 1000) (1 / 5) (3 / 20) ∧
      basicReprodNum 10 (1 / 20) (3 / 1000) (1 / 5) (3 / 20) <
        basicReprodNum 10 (1 / 20) (9 / 1000) (1 / 4) (3 / 20) ∧
      basicReprodNum 10 (1 / 20) (9 / 1000) (1 / 4) (3 / 20) <
        10 * (9 / 1000) / ((1 / 20) * (3 / 20)) := by
    simp only [strainOneExclusionBound_apply, basicReprodNum_apply]; norm_num
  have hpos_eq := (mem_posStateSet_and_isEquilibriumPoint_iff
    (a := 10) (d := 1 / 20) (β₁ := 9 / 1000) (β₂ := 3 / 1000) (γ₁ := 1 / 4) (γ₂ := 1 / 5)
    (d₁ := 3 / 20) (d₂ := 3 / 20) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mpr
    ⟨rfl, hineq.1, hineq.2.1, hineq.2.1.trans hineq.2.2⟩
  refine ⟨by norm_num, by norm_num, hineq.1, hineq.2.1, hineq.2.2, hpos_eq.1, hpos_eq.2, ?_⟩
  rw [isEquilibriumPoint_coords]; rintro ⟨_, _, _, h3⟩
  simp only [paperDisplayedCoexistenceEq_one, paperDisplayedCoexistenceEq_two,
    paperDisplayedCoexistenceEq_three, coexistenceI₂_apply, basicReprodNum_apply] at h3
  norm_num at h3

/-- Inequality condition
$\frac{a \beta_1}{d (\gamma_1 R_2 + d_1)} R_2 < R_1 < \frac{a \beta_1}{d d_1}$. -/
def PaperTableOneCoexistenceCond (a d β₁ β₂ γ₁ γ₂ d₁ d₂ : ℝ) : Prop :=
  let r₁ := basicReprodNum a d β₁ γ₁ d₁
  let r₂ := basicReprodNum a d β₂ γ₂ d₂
  a * β₁ / (d * (γ₁ * r₂ + d₁)) * r₂ < r₁ ∧ r₁ < a * β₁ / (d * d₁)

/-- Definitional equation for `PaperTableOneCoexistenceCond`. -/
theorem paperTableOneCoexistenceCond_def (a d β₁ β₂ γ₁ γ₂ d₁ d₂ : ℝ) :
    PaperTableOneCoexistenceCond a d β₁ β₂ γ₁ γ₂ d₁ d₂ =
      (a * β₁ / (d * (γ₁ * basicReprodNum a d β₂ γ₂ d₂ + d₁)) *
          basicReprodNum a d β₂ γ₂ d₂ < basicReprodNum a d β₁ γ₁ d₁ ∧
        basicReprodNum a d β₁ γ₁ d₁ < a * β₁ / (d * d₁)) := by rfl

/-- Equivalence characterization for `PaperTableOneCoexistenceCond`. -/
@[simp]
theorem paperTableOneCoexistenceCond_iff (a d β₁ β₂ γ₁ γ₂ d₁ d₂ : ℝ) :
    PaperTableOneCoexistenceCond a d β₁ β₂ γ₁ γ₂ d₁ d₂ ↔
      a * β₁ / (d * (γ₁ * basicReprodNum a d β₂ γ₂ d₂ + d₁)) *
          basicReprodNum a d β₂ γ₂ d₂ < basicReprodNum a d β₁ γ₁ d₁ ∧
        basicReprodNum a d β₁ γ₁ d₁ < a * β₁ / (d * d₁) := by rfl

/-- Under positive parameters, `PaperTableOneCoexistenceCond` simplifies algebraically to
$R_2 < 1$. -/
theorem paperTableOneCoexistenceCond_iff_reprod_two_lt_one
    (ha : 0 < a) (hd : 0 < d) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) :
    PaperTableOneCoexistenceCond a d β₁ β₂ γ₁ γ₂ d₁ d₂ ↔
      basicReprodNum a d β₂ γ₂ d₂ < 1 := by
  rw [paperTableOneCoexistenceCond_iff]
  let r₁ := basicReprodNum a d β₁ γ₁ d₁
  let r₂ := basicReprodNum a d β₂ γ₂ d₂
  have hr₂ : 0 < r₂ := by dsimp [r₂]; rw [basicReprodNum_apply]; positivity
  have hcap : r₁ < a * β₁ / (d * d₁) := by
    dsimp [r₁]; rw [basicReprodNum_apply]
    exact div_lt_div_of_pos_left (mul_pos ha hβ₁) (mul_pos hd hd₁)
      (by nlinarith [mul_pos hd hγ₁])
  have hden₁ : 0 < d * (d₁ + γ₁) := mul_pos hd (add_pos hd₁ hγ₁)
  have hden₂ : 0 < d * (γ₁ * r₂ + d₁) := mul_pos hd (by positivity)
  constructor
  · intro ⟨hlt, _⟩
    change a * β₁ / (d * (γ₁ * r₂ + d₁)) * r₂ < r₁ at hlt
    rw [div_mul_eq_mul_div] at hlt
    dsimp [r₁] at hlt; rw [basicReprodNum_apply, div_lt_div_iff₀ hden₂ hden₁] at hlt
    have hdiff : 0 < a * β₁ * d * d₁ * (1 - r₂) := by nlinarith
    linarith [pos_of_mul_pos_right hdiff (by positivity)]
  · intro hr₂_lt
    refine ⟨?_, hcap⟩
    change a * β₁ / (d * (γ₁ * r₂ + d₁)) * r₂ < r₁
    rw [div_mul_eq_mul_div]
    dsimp [r₁]; rw [basicReprodNum_apply, div_lt_div_iff₀ hden₂ hden₁]
    have hdiff : 0 < a * β₁ * d * d₁ * (1 - r₂) := mul_pos (by positivity) (sub_pos.mpr hr₂_lt)
    nlinarith

/-- Two-way counterexample showing that `PaperTableOneCoexistenceCond` does not characterize
positive equilibrium existence under positive parameters with `d ≤ d₁` and `d ≤ d₂`:
(1) on `a = 10, d = 1/20, β₁ = 9/1000, β₂ = 3/1000, γ₁ = 1/4, γ₂ = 1/5, d₁ = d₂ = 3/20`, a
positive equilibrium exists whereas `PaperTableOneCoexistenceCond` fails (`R₂ = 12/7 > 1`);
(2) on `a = d = β₁ = β₂ = γ₁ = γ₂ = d₁ = d₂ = 1`, `PaperTableOneCoexistenceCond` holds
(`R₁ = R₂ = 1/2 < 1`) whereas no positive equilibrium exists. -/
theorem not_paperTableOneCoexistenceCond_iff_exists_pos_equilibrium_witness :
    (let a : ℝ := 10; let d : ℝ := 1 / 20; let β₁ : ℝ := 9 / 1000; let β₂ : ℝ := 3 / 1000
     let γ₁ : ℝ := 1 / 4; let γ₂ : ℝ := 1 / 5; let d₁ : ℝ := 3 / 20; let d₂ : ℝ := 3 / 20
     d ≤ d₁ ∧ d ≤ d₂ ∧
       (∃ x ∈ posStateSet, IsEquilibriumPoint a d β₁ β₂ γ₁ γ₂ d₁ d₂ x) ∧
       ¬ PaperTableOneCoexistenceCond a d β₁ β₂ γ₁ γ₂ d₁ d₂) ∧
    (let a : ℝ := 1; let d : ℝ := 1; let β₁ : ℝ := 1; let β₂ : ℝ := 1
     let γ₁ : ℝ := 1; let γ₂ : ℝ := 1; let d₁ : ℝ := 1; let d₂ : ℝ := 1
     d ≤ d₁ ∧ d ≤ d₂ ∧
       PaperTableOneCoexistenceCond a d β₁ β₂ γ₁ γ₂ d₁ d₂ ∧
       ¬ (∃ x ∈ posStateSet, IsEquilibriumPoint a d β₁ β₂ γ₁ γ₂ d₁ d₂ x)) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨hd₁, hd₂, _, _, _, hpos, heq, _⟩ :=
      not_isEquilibriumPoint_paperDisplayedCoexistenceEq_witness
    refine ⟨hd₁, hd₂, ⟨_, hpos, heq⟩, ?_⟩
    rw [paperTableOneCoexistenceCond_iff_reprod_two_lt_one (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [basicReprodNum_apply]
  · refine ⟨le_rfl, le_rfl, ?_, ?_⟩
    · rw [paperTableOneCoexistenceCond_iff_reprod_two_lt_one one_pos one_pos one_pos one_pos
        one_pos one_pos one_pos one_pos]
      norm_num [basicReprodNum_apply]
    · rw [exists_pos_equilibrium_iff one_pos one_pos one_pos one_pos one_pos one_pos one_pos
        one_pos]
      rintro ⟨_, hlt, _⟩
      norm_num [basicReprodNum_apply] at hlt

/-! ### 2. Coexistence Threshold Curve Identities and Ordering -/

/-- Evaluating $f(r_1) = \frac{a \beta_1}{d (\gamma_1 r_1 + d_1)}$ at $r_1 = 1$ gives $R_1$. -/
theorem coexistenceThresholdCurve_eval_one (a d β₁ γ₁ d₁ : ℝ) :
    coexistenceThresholdCurve a d β₁ γ₁ d₁ 1 = basicReprodNum a d β₁ γ₁ d₁ := by
  simp only [coexistenceThresholdCurve_apply, basicReprodNum_apply]; ring

/-- When $R_1 = 1$, the strain-1 competitive-exclusion threshold equals $1$. -/
theorem strainOneExclusionBound_eq_one_of_reprod_eq_one (h : basicReprodNum a d β₁ γ₁ d₁ = 1) :
    strainOneExclusionBound a d β₁ γ₁ d₁ = 1 := by
  rw [strainOneExclusionBound_apply, h, mul_one, add_comm γ₁ d₁, ← basicReprodNum_apply, h]

/-- For $d, \gamma_1, d_1 > 0$ and $1 < R_1$, the exclusion threshold satisfies
$1 < \frac{a \beta_1}{d (\gamma_1 R_1 + d_1)} < R_1$. -/
theorem one_lt_strainOneExclusionBound_and_lt_reprod
    (hd : 0 < d) (hγ₁ : 0 < γ₁) (hd₁ : 0 < d₁) (hr₁ : 1 < basicReprodNum a d β₁ γ₁ d₁) :
    1 < strainOneExclusionBound a d β₁ γ₁ d₁ ∧
      strainOneExclusionBound a d β₁ γ₁ d₁ < basicReprodNum a d β₁ γ₁ d₁ := by
  have hdγ₁ : 0 < d₁ + γ₁ := add_pos hd₁ hγ₁; have hden0 : 0 < d * (d₁ + γ₁) := mul_pos hd hdγ₁
  have haβ₁ : d * (d₁ + γ₁) < a * β₁ := by
    have := hr₁; rwa [basicReprodNum_apply, one_lt_div hden0] at this
  have hden1 : 0 < d * (γ₁ * basicReprodNum a d β₁ γ₁ d₁ + d₁) :=
    mul_pos hd (add_pos (mul_pos hγ₁ (zero_lt_one.trans hr₁)) hd₁)
  rw [strainOneExclusionBound_apply]; refine ⟨(one_lt_div hden1).mpr ?_, ?_⟩
  · have hid : a * β₁ - d * (γ₁ * basicReprodNum a d β₁ γ₁ d₁ + d₁) =
        d * d₁ * (basicReprodNum a d β₁ γ₁ d₁ - 1) := by
      rw [basicReprodNum_apply]; field_simp [hd.ne', hdγ₁.ne']; ring
    linarith [mul_pos (mul_pos hd hd₁) (sub_pos.mpr hr₁)]
  · nth_rw 2 [basicReprodNum_apply]
    exact div_lt_div_of_pos_left (hden0.trans haβ₁) hden0 (mul_lt_mul_of_pos_left (by nlinarith) hd)

/-! ### 3. Smoothness, Fréchet Derivative, and Characteristic Quasi-Polynomials -/

/-- The zero-delay vector field `competitionODEField` is $C^\infty$ smooth on `Fin 4 → ℝ`. -/
theorem contDiff_competitionODEField (a d β₁ β₂ γ₁ γ₂ d₁ d₂ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (competitionODEField a d β₁ β₂ γ₁ γ₂ d₁ d₂) := by
  rw [contDiff_pi, forall_fin4]
  simp only [competitionODEField_apply, competitionStepField_zero, competitionStepField_one,
    competitionStepField_two, competitionStepField_three]
  exact ⟨by fun_prop, by fun_prop, by fun_prop, by fun_prop⟩

/-- At every state $x \in \mathbb{R}^4$, `competitionODEField` has Fréchet derivative given by the
sum of `competitionInstJacobian` at $x$ and `competitionDelayJacobian`. -/
theorem hasFDerivAt_competitionODEField (a d β₁ β₂ γ₁ γ₂ d₁ d₂ : ℝ) (x : Fin 4 → ℝ) :
    HasFDerivAt (competitionODEField a d β₁ β₂ γ₁ γ₂ d₁ d₂)
      ((competitionInstJacobian d β₁ β₂ γ₁ γ₂ d₁ d₂ x +
        competitionDelayJacobian γ₁).mulVecLin.toContinuousLinearMap) x := by
  let J := competitionInstJacobian d β₁ β₂ γ₁ γ₂ d₁ d₂ x + competitionDelayJacobian γ₁
  let L : Fin 4 → (Fin 4 → ℝ) →L[ℝ] ℝ := fun i ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i).comp
      J.mulVecLin.toContinuousLinearMap
  have hpi : HasFDerivAt (competitionODEField a d β₁ β₂ γ₁ γ₂ d₁ d₂)
      (ContinuousLinearMap.pi L) x := by
    rw [hasFDerivAt_pi, forall_fin4]
    simp only [competitionODEField_apply, competitionStepField_zero, competitionStepField_one,
      competitionStepField_two, competitionStepField_three]
    have hp : ∀ k : Fin 4, HasFDerivAt (fun y : Fin 4 → ℝ ↦ y k)
        (ContinuousLinearMap.proj k) x :=
      fun k ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) k).hasFDerivAt
    refine ⟨((((hasFDerivAt_const a x).sub ((hp 0).const_mul d)).sub
        (((hp 0).const_mul β₁).mul (hp 1))).sub (((hp 0).const_mul β₂).mul (hp 2))).congr_fderiv ?_,
      (((((hp 0).const_mul β₁).mul (hp 1)).sub ((hp 1).const_mul γ₁)).sub
        ((hp 1).const_mul d₁)).congr_fderiv ?_,
      ((((((hp 0).const_mul β₂).mul (hp 2)).add (((hp 3).const_mul β₂).mul (hp 2))).sub
        ((hp 2).const_mul γ₂)).sub ((hp 2).const_mul d₂)).congr_fderiv ?_,
      ((((hp 1).const_mul γ₁).sub (((hp 3).const_mul β₂).mul (hp 2))).sub
        ((hp 3).const_mul d)).congr_fderiv ?_⟩ <;>
      (ext h; simp [L, J, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
        competitionInstJacobian_apply, competitionDelayJacobian_apply]; ring)
  exact hpi.congr_fderiv (by ext h i; rfl)

private lemma det_fin4_of_strainTwo_zero {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R)
    (h03 : M 0 3 = 0) (h13 : M 1 3 = 0) (h23 : M 2 3 = 0) (h20 : M 2 0 = 0) (h21 : M 2 1 = 0) :
    M.det = M 3 3 * M 2 2 * (M 0 0 * M 1 1 - M 0 1 * M 1 0) := by
  rw [Matrix.det_succ_row M 2, Fin.sum_univ_four]
  simp only [h20, h21, h23, mul_zero, zero_mul, add_zero, zero_add]; rw [Matrix.det_fin_three]
  have s0 : Fin.succAbove (2 : Fin 4) 0 = 0 := rfl
  have s1 : Fin.succAbove (2 : Fin 4) 1 = 1 := rfl
  have s2 : Fin.succAbove (2 : Fin 4) 2 = 3 := rfl
  simp only [Matrix.submatrix_apply, s0, s1, s2, h03, h13]; norm_num; ring

private lemma det_fin4_of_strainOne_zero {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R)
    (h10 : M 1 0 = 0) (h12 : M 1 2 = 0) (h13 : M 1 3 = 0) (h30 : M 3 0 = 0) (h32 : M 3 2 = 0) :
    M.det = M 1 1 * M 3 3 * (M 0 0 * M 2 2 - M 0 2 * M 2 0) := by
  rw [Matrix.det_succ_row M 1, Fin.sum_univ_four]
  simp only [h10, h12, h13, mul_zero, zero_mul, add_zero, zero_add]; rw [Matrix.det_fin_three]
  have s0 : Fin.succAbove (1 : Fin 4) 0 = 0 := rfl
  have s1 : Fin.succAbove (1 : Fin 4) 1 = 2 := rfl
  have s2 : Fin.succAbove (1 : Fin 4) 2 = 3 := rfl
  simp only [Matrix.submatrix_apply, s0, s1, s2, h30, h32]; norm_num; ring

private lemma delayCharQuasipoly_of_strainTwo_zero (d β₁ β₂ γ₁ γ₂ d₁ d₂ τ : ℝ) (x : Fin 4 → ℝ)
    (hx2 : x 2 = 0) (z : ℂ) :
    delayCharQuasipoly (competitionInstJacobian d β₁ β₂ γ₁ γ₂ d₁ d₂ x)
      (competitionDelayJacobian γ₁) τ z =
      ((-d : ℝ) - z) * (((β₂ * (x 0 + x 3) - (γ₂ + d₂) : ℝ) : ℂ) - z) *
        (((((-d - β₁ * x 1 : ℝ) : ℂ) - z) * (((β₁ * x 0 - (γ₁ + d₁) : ℝ) : ℂ) - z)) -
          ((-β₁ * x 0 : ℝ) : ℂ) * ((β₁ * x 1 : ℝ) : ℂ)) := by
  rw [delayCharQuasipoly_def, det_fin4_of_strainTwo_zero] <;>
    simp [delayCharMatrix_def, competitionInstJacobian_apply, competitionDelayJacobian_apply, hx2]

private lemma delayCharQuasipoly_of_strainOne_zero (d β₁ β₂ γ₁ γ₂ d₁ d₂ τ : ℝ) (x : Fin 4 → ℝ)
    (hx1 : x 1 = 0) (hx3 : x 3 = 0) (z : ℂ) :
    delayCharQuasipoly (competitionInstJacobian d β₁ β₂ γ₁ γ₂ d₁ d₂ x)
      (competitionDelayJacobian γ₁) τ z =
      (((β₁ * x 0 - (γ₁ + d₁) : ℝ) : ℂ) - z) * (((-β₂ * x 2 - d : ℝ) : ℂ) - z) *
        (((((-d - β₂ * x 2 : ℝ) : ℂ) - z) * (((β₂ * x 0 - (γ₂ + d₂) : ℝ) : ℂ) - z)) -
          ((-β₂ * x 0 : ℝ) : ℂ) * ((β₂ * x 2 : ℝ) : ℂ)) := by
  rw [delayCharQuasipoly_def, det_fin4_of_strainOne_zero] <;>
    simp [delayCharMatrix_def, competitionInstJacobian_apply, competitionDelayJacobian_apply,
      hx1, hx3]

private lemma invasion_rate_diseaseFreeEq {β γ μ : ℝ} (hγ : 0 < γ) (hμ : 0 < μ) :
    β * (a / d) - (γ + μ) = (μ + γ) * (basicReprodNum a d β γ μ - 1) := by
  rw [basicReprodNum_apply]
  by_cases hd : d = 0 <;> [simp [hd]; field_simp [hd, (add_pos hμ hγ).ne']] <;> ring

private lemma invasion_rate_strainOneEq (ha : 0 < a) (hd : 0 < d) (hβ₁ : 0 < β₁)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) :
    let r₁ := basicReprodNum a d β₁ γ₁ d₁
    β₂ * (strainOneEq a d β₁ γ₁ d₁ 0 + strainOneEq a d β₁ γ₁ d₁ 3) - (γ₂ + d₂) =
      (d₂ + γ₂) * (d₁ * d + γ₁ * d * r₁) / (a * β₁) *
        (basicReprodNum a d β₂ γ₂ d₂ - a * β₁ / (d₁ * d + γ₁ * d * r₁)) := by
  dsimp only
  have hr₁_pos : 0 < basicReprodNum a d β₁ γ₁ d₁ := by
    rw [basicReprodNum_apply]; exact div_pos (mul_pos ha hβ₁) (mul_pos hd (add_pos hd₁ hγ₁))
  have hden : 0 < d₁ * d + γ₁ * d * basicReprodNum a d β₁ γ₁ d₁ :=
    add_pos (mul_pos hd₁ hd) (mul_pos (mul_pos hγ₁ hd) hr₁_pos)
  simp only [strainOneEq_zero, strainOneEq_three]
  rw [basicReprodNum_apply (a := a) (d := d) (β := β₂)]
  field_simp [ha.ne', hd.ne', hβ₁.ne', (add_pos hd₂ hγ₂).ne', hden.ne']; ring

private lemma invasion_rate_strainTwoEq (ha : 0 < a) (hd : 0 < d) (hβ₂ : 0 < β₂)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) :
    β₁ * strainTwoEq a d β₂ γ₂ d₂ 0 - (γ₁ + d₁) =
      (d₁ + γ₁) * (basicReprodNum a d β₁ γ₁ d₁ / basicReprodNum a d β₂ γ₂ d₂ - 1) := by
  simp only [strainTwoEq_zero]
  have hdiv : basicReprodNum a d β₁ γ₁ d₁ / basicReprodNum a d β₂ γ₂ d₂ =
      β₁ * (d₂ + γ₂) / (β₂ * (d₁ + γ₁)) := by
    rw [basicReprodNum_apply, basicReprodNum_apply]
    field_simp [ha.ne', hd.ne', hβ₂.ne', (add_pos hd₁ hγ₁).ne', (add_pos hd₂ hγ₂).ne']
  rw [hdiv]; field_simp [hβ₂.ne', (add_pos hd₁ hγ₁).ne']; ring

/-- Exact delay-independent factorization of the characteristic quasi-polynomial at $E_0$. -/
theorem delayCharQuasipoly_diseaseFreeEq
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (τ : ℝ) (z : ℂ) :
    delayCharQuasipoly (competitionInstJacobian d β₁ β₂ γ₁ γ₂ d₁ d₂ (diseaseFreeEq a d))
        (competitionDelayJacobian γ₁) τ z =
      ((-d : ℝ) - z) ^ 2 *
        ((((d₁ + γ₁) * (basicReprodNum a d β₁ γ₁ d₁ - 1) : ℝ) : ℂ) - z) *
        ((((d₂ + γ₂) * (basicReprodNum a d β₂ γ₂ d₂ - 1) : ℝ) : ℂ) - z) := by
  rw [delayCharQuasipoly_of_strainTwo_zero _ _ _ _ _ _ _ _ _ (diseaseFreeEq_two a d)]
  simp only [diseaseFreeEq_zero, diseaseFreeEq_one, diseaseFreeEq_three, add_zero, mul_zero,
    sub_zero, Complex.ofReal_zero, invasion_rate_diseaseFreeEq hγ₁ hd₁,
    invasion_rate_diseaseFreeEq hγ₂ hd₂]; ring

/-- Exact delay-independent factorization of the characteristic quasi-polynomial at $E_1$. -/
theorem delayCharQuasipoly_strainOneEq (ha : 0 < a) (hd : 0 < d) (hβ₁ : 0 < β₁)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (τ : ℝ) (z : ℂ) :
    let r₁ := basicReprodNum a d β₁ γ₁ d₁; let r₂ := basicReprodNum a d β₂ γ₂ d₂
    delayCharQuasipoly (competitionInstJacobian d β₁ β₂ γ₁ γ₂ d₁ d₂ (strainOneEq a d β₁ γ₁ d₁))
        (competitionDelayJacobian γ₁) τ z =
      ((-d : ℝ) - z) *
        (((((d₂ + γ₂) * (d₁ * d + γ₁ * d * r₁) / (a * β₁)) *
          (r₂ - a * β₁ / (d₁ * d + γ₁ * d * r₁)) : ℝ) : ℂ) - z) *
        (z ^ 2 + ((d * r₁ : ℝ) : ℂ) * z + ((d * (d₁ + γ₁) * (r₁ - 1) : ℝ) : ℂ)) := by
  dsimp only
  rw [delayCharQuasipoly_of_strainTwo_zero _ _ _ _ _ _ _ _ _ (strainOneEq_two a d β₁ γ₁ d₁),
    invasion_rate_strainOneEq ha hd hβ₁ hγ₁ hγ₂ hd₁ hd₂]
  simp only [strainOneEq_zero, strainOneEq_one]; set r₁ := basicReprodNum a d β₁ γ₁ d₁
  have hm00 : -d - β₁ * (d / β₁ * (r₁ - 1)) = -(d * r₁) := by field_simp [hβ₁.ne']; ring
  have hm11 : β₁ * ((γ₁ + d₁) / β₁) - (γ₁ + d₁) = 0 := by field_simp [hβ₁.ne']; ring
  have hm01 : -β₁ * ((γ₁ + d₁) / β₁) = -(γ₁ + d₁) := by field_simp [hβ₁.ne']
  have hm10 : β₁ * (d / β₁ * (r₁ - 1)) = d * (r₁ - 1) := by field_simp [hβ₁.ne']
  rw [hm00, hm11, hm01, hm10]; push_cast; ring

/-- Exact delay-independent factorization of the characteristic quasi-polynomial at $E_2$. -/
theorem delayCharQuasipoly_strainTwoEq (ha : 0 < a) (hd : 0 < d) (hβ₂ : 0 < β₂)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (τ : ℝ) (z : ℂ) :
    let r₁ := basicReprodNum a d β₁ γ₁ d₁; let r₂ := basicReprodNum a d β₂ γ₂ d₂
    delayCharQuasipoly (competitionInstJacobian d β₁ β₂ γ₁ γ₂ d₁ d₂ (strainTwoEq a d β₂ γ₂ d₂))
        (competitionDelayJacobian γ₁) τ z =
      ((((d₁ + γ₁) * (r₁ / r₂ - 1) : ℝ) : ℂ) - z) * ((-(d * r₂) : ℝ) - z) *
        (z ^ 2 + ((d * r₂ : ℝ) : ℂ) * z + ((d * (d₂ + γ₂) * (r₂ - 1) : ℝ) : ℂ)) := by
  dsimp only
  rw [delayCharQuasipoly_of_strainOne_zero _ _ _ _ _ _ _ _ _
      (strainTwoEq_one a d β₂ γ₂ d₂) (strainTwoEq_three a d β₂ γ₂ d₂),
    invasion_rate_strainTwoEq ha hd hβ₂ hγ₁ hγ₂ hd₁ hd₂]
  simp only [strainTwoEq_zero, strainTwoEq_two]; set r₂ := basicReprodNum a d β₂ γ₂ d₂
  have hm33 : -β₂ * (d / β₂ * (r₂ - 1)) - d = -(d * r₂) := by field_simp [hβ₂.ne']; ring
  have hm00 : -d - β₂ * (d / β₂ * (r₂ - 1)) = -(d * r₂) := by field_simp [hβ₂.ne']; ring
  have hm22 : β₂ * ((γ₂ + d₂) / β₂) - (γ₂ + d₂) = 0 := by field_simp [hβ₂.ne']; ring
  have hm02 : -β₂ * ((γ₂ + d₂) / β₂) = -(γ₂ + d₂) := by field_simp [hβ₂.ne']
  have hm20 : β₂ * (d / β₂ * (r₂ - 1)) = d * (r₂ - 1) := by field_simp [hβ₂.ne']
  rw [hm33, hm00, hm22, hm02, hm20]; push_cast; ring

/-! ### 4. Harmless Cross-Immunity Delay, Linearized Stability, and Nonlinear ODE Stability -/

private lemma harmlessDelay_of_eq {A B : Matrix (Fin 4) (Fin 4) ℝ}
    (heq : ∀ τ : ℝ, ∀ z : ℂ, delayCharQuasipoly A B τ z = delayCharQuasipoly A B 0 z) :
    (∀ τ : ℝ, ∀ z : ℂ, delayCharQuasipoly A B τ z = delayCharQuasipoly A B 0 z) ∧
      (∀ τ : ℝ, IsDelayAsympStable A B τ ↔ IsDelayAsympStable A B 0) ∧ ¬ IsDelayDepStable A B := by
  have hiff : ∀ τ : ℝ, IsDelayAsympStable A B τ ↔ IsDelayAsympStable A B 0 := fun τ ↦ by
    simp only [isDelayAsympStable_iff, heq τ]
  exact ⟨heq, hiff, fun h ↦ let ⟨h0, τ, _, hnot⟩ := (isDelayDepStable_iff A B).mp h
    hnot ((hiff τ).mpr h0)⟩

/-- Harmless cross-immunity delay at $E_0$: the characteristic quasi-polynomial and linearized
stability are independent of $\tau$, so no delay-induced stability switch can occur. -/
theorem harmlessDelay_diseaseFreeEq (a d β₁ β₂ γ₁ γ₂ d₁ d₂ : ℝ) :
    let A := competitionInstJacobian d β₁ β₂ γ₁ γ₂ d₁ d₂ (diseaseFreeEq a d)
    let B := competitionDelayJacobian γ₁
    (∀ τ : ℝ, ∀ z : ℂ, delayCharQuasipoly A B τ z = delayCharQuasipoly A B 0 z) ∧
      (∀ τ : ℝ, IsDelayAsympStable A B τ ↔ IsDelayAsympStable A B 0) ∧ ¬ IsDelayDepStable A B :=
  harmlessDelay_of_eq fun τ z ↦ by
    rw [delayCharQuasipoly_of_strainTwo_zero _ _ _ _ _ _ _ _ _ (diseaseFreeEq_two a d),
      delayCharQuasipoly_of_strainTwo_zero _ _ _ _ _ _ _ _ _ (diseaseFreeEq_two a d)]

/-- Harmless cross-immunity delay at $E_1$: the characteristic quasi-polynomial and linearized
stability are independent of $\tau$, so no delay-induced stability switch can occur. -/
theorem harmlessDelay_strainOneEq (a d β₁ β₂ γ₁ γ₂ d₁ d₂ : ℝ) :
    let A := competitionInstJacobian d β₁ β₂ γ₁ γ₂ d₁ d₂ (strainOneEq a d β₁ γ₁ d₁)
    let B := competitionDelayJacobian γ₁
    (∀ τ : ℝ, ∀ z : ℂ, delayCharQuasipoly A B τ z = delayCharQuasipoly A B 0 z) ∧
      (∀ τ : ℝ, IsDelayAsympStable A B τ ↔ IsDelayAsympStable A B 0) ∧ ¬ IsDelayDepStable A B :=
  harmlessDelay_of_eq fun τ z ↦ by
    rw [delayCharQuasipoly_of_strainTwo_zero _ _ _ _ _ _ _ _ _ (strainOneEq_two a d β₁ γ₁ d₁),
      delayCharQuasipoly_of_strainTwo_zero _ _ _ _ _ _ _ _ _ (strainOneEq_two a d β₁ γ₁ d₁)]

/-- Harmless cross-immunity delay at $E_2$: the characteristic quasi-polynomial and linearized
stability are independent of $\tau$, so no delay-induced stability switch can occur. -/
theorem harmlessDelay_strainTwoEq (a d β₁ β₂ γ₁ γ₂ d₁ d₂ : ℝ) :
    let A := competitionInstJacobian d β₁ β₂ γ₁ γ₂ d₁ d₂ (strainTwoEq a d β₂ γ₂ d₂)
    let B := competitionDelayJacobian γ₁
    (∀ τ : ℝ, ∀ z : ℂ, delayCharQuasipoly A B τ z = delayCharQuasipoly A B 0 z) ∧
      (∀ τ : ℝ, IsDelayAsympStable A B τ ↔ IsDelayAsympStable A B 0) ∧ ¬ IsDelayDepStable A B :=
  harmlessDelay_of_eq fun τ z ↦ by
    rw [delayCharQuasipoly_of_strainOne_zero _ _ _ _ _ _ _ _ _
        (strainTwoEq_one a d β₂ γ₂ d₂) (strainTwoEq_three a d β₂ γ₂ d₂),
      delayCharQuasipoly_of_strainOne_zero _ _ _ _ _ _ _ _ _
        (strainTwoEq_one a d β₂ γ₂ d₂) (strainTwoEq_three a d β₂ γ₂ d₂)]

private lemma not_isDelayAsympStable_of_exists_pos_root {A B : Matrix (Fin 4) (Fin 4) ℝ} {τ : ℝ}
    (h : ∃ μ : ℝ, 0 < μ ∧ delayCharQuasipoly A B τ (μ : ℂ) = 0) : ¬ IsDelayAsympStable A B τ :=
  let ⟨μ, hμ_pos, hμ_eq⟩ := h
  fun hstab ↦ not_lt.mpr (by simpa using hμ_pos.le) (hstab (μ : ℂ) hμ_eq)

private lemma isDelayIndepStable_of_linear_quad {A B : Matrix (Fin 4) (Fin 4) ℝ}
    {u₁ u₂ p q : ℝ} (hu₁ : u₁ < 0) (hu₂ : u₂ < 0) (hp : 0 < p) (hq : 0 < q)
    (hfac : ∀ τ z, delayCharQuasipoly A B τ z =
      ((u₁ : ℂ) - z) * ((u₂ : ℂ) - z) * (z ^ 2 + (p : ℂ) * z + (q : ℂ))) :
    IsDelayIndepStable A B := by
  have hquad := (forall_re_neg_of_quadratic_iff p q).mpr ⟨hp, hq⟩
  rw [isDelayIndepStable_iff]; intro τ _; rw [isDelayAsympStable_iff]; intro z hz
  rw [hfac τ z, mul_eq_zero, mul_eq_zero] at hz
  rcases hz with (hz1 | hz2) | hz3
  · rw [(sub_eq_zero.mp hz1).symm, Complex.ofReal_re]; exact hu₁
  · rw [(sub_eq_zero.mp hz2).symm, Complex.ofReal_re]; exact hu₂
  · exact hquad z hz3

private lemma strainOne_invasion_coeff_pos (ha : 0 < a) (hd : 0 < d) (hβ₁ : 0 < β₁)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) :
    0 < (d₂ + γ₂) * (d₁ * d + γ₁ * d * basicReprodNum a d β₁ γ₁ d₁) / (a * β₁) := by
  have hr₁ : 0 < basicReprodNum a d β₁ γ₁ d₁ := by
    rw [basicReprodNum_apply]; exact div_pos (mul_pos ha hβ₁) (mul_pos hd (add_pos hd₁ hγ₁))
  exact div_pos (mul_pos (add_pos hd₂ hγ₂) (add_pos (mul_pos hd₁ hd) (mul_pos (mul_pos hγ₁ hd)
    hr₁))) (mul_pos ha hβ₁)

private lemma strainOneExclusionBound_eq_alt (a d β₁ γ₁ d₁ : ℝ) :
    strainOneExclusionBound a d β₁ γ₁ d₁ =
      a * β₁ / (d₁ * d + γ₁ * d * basicReprodNum a d β₁ γ₁ d₁) := by
  rw [strainOneExclusionBound_apply,
    show d * (γ₁ * basicReprodNum a d β₁ γ₁ d₁ + d₁) =
      d₁ * d + γ₁ * d * basicReprodNum a d β₁ γ₁ d₁ by ring]

private lemma isLyapunovStable_euclidean_of_hurwitz
    {f : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)} {x₀ : EuclideanSpace ℝ (Fin 4)}
    {B : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)}
    (hf0 : f x₀ = 0) (hfderiv : HasFDerivAt f B x₀) (hB : B.IsHurwitzStable) :
    IsLyapunovStable f x₀ := by
  let c₁ : ℝ := 1 / (2 * (‖B‖ + 1)); have hc₁ : 0 < c₁ := by positivity
  have hlow := hB.le_lyapunovQuadratic; obtain ⟨c₂, hc₂, hub⟩ := hB.exists_abs_lyapunovBilinForm_le
  have hup : ∀ u, B.lyapunovQuadratic u ≤ c₂ * ‖u‖ ^ 2 := fun u ↦
    (le_abs_self _).trans ((hub u u).trans_eq (by ring))
  obtain ⟨ρ, hρ, hrem⟩ := Metric.eventually_nhds_iff.mp
    (Asymptotics.isLittleO_iff.mp hfderiv.isLittleO (by positivity : (0 : ℝ) < 1 / (4 * c₂)))
  refine isLyapunovStable_iff.mpr ⟨hf0, fun ε hε ↦ ?_⟩
  let r : ℝ := min ε (ρ / 2); have hr : 0 < r := lt_min hε (half_pos hρ)
  let Bbar : ℝ := c₁ * r ^ 2; have hBbar : 0 < Bbar := by positivity
  refine ⟨Real.sqrt (Bbar / c₂), Real.sqrt_pos.mpr (div_pos hBbar hc₂),
    fun T _ x hx hx0 t ht ↦ ?_⟩
  let V : ℝ → ℝ := fun s ↦ B.lyapunovQuadratic (x s - x₀)
  let V' : ℝ → ℝ := fun s ↦ 2 * B.lyapunovBilinForm (x s - x₀) (f (x s))
  have hV_cont : ContinuousOn V (Icc 0 T) :=
    hB.continuous_lyapunovQuadratic.comp_continuousOn (hx.continuousOn.sub continuousOn_const)
  have hV_deriv : ∀ s ∈ Ico 0 T, HasDerivWithinAt V (V' s) (Ici s) s := fun s hs ↦
    hB.hasDerivWithinAt_lyapunovQuadratic_comp ((hx.hasDerivWithinAt_Ici hs).sub_const x₀)
  have hV0 : V 0 < Bbar := by
    have hp := pow_lt_pow_left₀ hx0 (norm_nonneg _) two_ne_zero
    rw [Real.sq_sqrt (div_pos hBbar hc₂).le] at hp
    exact (hup _).trans_lt ((mul_lt_mul_of_pos_left hp hc₂).trans_eq (mul_div_cancel₀ Bbar hc₂.ne'))
  have hVt : V t < Bbar := by
    by_contra hnot; push Not at hnot
    let S : Set ℝ := {s ∈ Icc 0 t | Bbar ≤ V s}
    have hV_sub : ContinuousOn V (Icc 0 t) := hV_cont.mono (Icc_subset_Icc_right ht.2)
    have hmem : sInf S ∈ S :=
      (hV_sub.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).csInf_mem
        ⟨t, ⟨ht.1, le_rfl⟩, hnot⟩ ⟨0, fun _ hs ↦ hs.1.1⟩
    have hle := le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 0)
      (hV_sub.mono (Icc_subset_Icc_right hmem.1.2))
      (fun s hs ↦ hV_deriv s ⟨hs.1, hs.2.trans_le (hmem.1.2.trans ht.2)⟩)
      (fun s hs ↦ by
        have hlt_s : V s < Bbar := by
          by_contra hge; push Not at hge
          exact not_le_of_gt hs.2
            (csInf_le ⟨0, fun _ hr' ↦ hr'.1.1⟩ ⟨⟨hs.1, hs.2.le.trans hmem.1.2⟩, hge⟩)
        set u := x s - x₀; set w := f (x s) - B u
        have hu_le : ‖u‖ ≤ r :=
          le_of_sq_le_sq (le_of_mul_le_mul_left ((hlow u).trans hlt_s.le) hc₁) hr.le
        have hrem_s : ‖w‖ ≤ (1 / (4 * c₂)) * ‖u‖ := by
          simpa only [hf0, sub_zero, u, w] using hrem (by
            rw [dist_eq_norm]; exact hu_le.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hρ)))
        have hV's : V' s = -(‖u‖ ^ 2) + 2 * B.lyapunovBilinForm u w := by
          dsimp only [V']
          rw [show f (x s) = B u + w by simp [w], hB.lyapunovBilinForm_add_right, mul_add,
            hB.two_mul_lyapunovBilinForm_apply]
        have h1 := (le_abs_self _).trans (hub u w)
        have h2 := mul_le_mul_of_nonneg_left hrem_s (by positivity : 0 ≤ c₂ * ‖u‖)
        have h3 : c₂ * ‖u‖ * ((1 / (4 * c₂)) * ‖u‖) = (1 / 4 : ℝ) * ‖u‖ ^ 2 := by
          field_simp [hc₂.ne']
        simp only [zero_mul, neg_zero]; nlinarith [sq_nonneg ‖u‖]) ⟨hmem.1.1, le_rfl⟩
    simp only [zero_mul, neg_zero, Real.exp_zero, mul_one] at hle; linarith [hmem.2]
  exact (lt_of_pow_lt_pow_left₀ 2 hr.le
    (lt_of_mul_lt_mul_left ((hlow _).trans_lt hVt) hc₁.le)).trans_le (min_le_left _ _)

private lemma isLocallyAsymptoticallyStable_of_hurwitz_equilibrium {xStar : Fin 4 → ℝ}
    (heq : IsEquilibriumPoint a d β₁ β₂ γ₁ γ₂ d₁ d₂ xStar)
    (hhurw : (competitionInstJacobian d β₁ β₂ γ₁ γ₂ d₁ d₂ xStar +
      competitionDelayJacobian γ₁).IsHurwitzStable) :
    IsLocallyAsymptoticallyStable (competitionODEField a d β₁ β₂ γ₁ γ₂ d₁ d₂) xStar := by
  let f := competitionODEField a d β₁ β₂ γ₁ γ₂ d₁ d₂
  have hf0 : f xStar = 0 := by dsimp [f]; rwa [competitionODEField_apply, ← isEquilibriumPoint_iff]
  let A : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) := (competitionInstJacobian d β₁ β₂ γ₁ γ₂ d₁ d₂ xStar +
    competitionDelayJacobian γ₁).mulVecLin.toContinuousLinearMap
  have hfderiv : HasFDerivAt f A xStar :=
    hasFDerivAt_competitionODEField a d β₁ β₂ γ₁ γ₂ d₁ d₂ xStar
  let e : (Fin 4 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).symm.toContinuousLinearEquiv
  let B := e.toContinuousLinearMap.comp (A.comp e.symm.toContinuousLinearMap)
  have hB : B.IsHurwitzStable := (ContinuousLinearMap.isHurwitzStable_conj_iff e A).mpr
    ((Matrix.isHurwitzStable_toContinuousLinearMap_mulVecLin_iff _).mpr hhurw)
  let g : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) := fun y ↦ e (f (e.symm y))
  have hfderiv_symm : HasFDerivAt f A (e.symm (e xStar)) := by
    rwa [ContinuousLinearEquiv.symm_apply_apply]
  have hgderiv : HasFDerivAt g B (e xStar) :=
    e.toContinuousLinearMap.hasFDerivAt.comp (e xStar)
      (hfderiv_symm.comp (e xStar) e.symm.toContinuousLinearMap.hasFDerivAt)
  have hlyap : IsLyapunovStable f xStar := by
    simpa only [g, ContinuousLinearEquiv.apply_symm_apply] using
      (isLyapunovStable_conj_iff e f xStar).mp
        (isLyapunovStable_euclidean_of_hurwitz (by simp [hf0]) hgderiv hB)
  obtain ⟨δ, hδ, K, _, α, hα, hdec⟩ :=
    exists_ball_localExpDecay_of_hasFDerivAt_matrix_isHurwitzStable one_pos hf0 hfderiv hhurw
  refine isLocallyAsymptoticallyStable_iff.mpr ⟨hlyap, δ, hδ.1, fun x hx hx0 ↦ ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (g := fun t : ℝ ↦ K * Real.exp (-α * t) * ‖x 0 - xStar‖)
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (hdec x hx.continuousOn (fun s hs ↦ hx.hasDerivWithinAt hs) hx0 t ht).2
  · have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-α * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hα))
    simpa [mul_zero, zero_mul] using (hexp.const_mul K).mul_const ‖x 0 - xStar‖

private lemma not_isLyapunovStable_of_coord_growth {xStar : Fin 4 → ℝ} (k : Fin 4)
    {g : (Fin 4 → ℝ) → ℝ} (hxk : xStar k = 0) (hg_cont : Continuous g) (hg_pos : 0 < g xStar)
    (hcoord : ∀ x, competitionODEField a d β₁ β₂ γ₁ γ₂ d₁ d₂ x k = g x * x k) :
    ¬ IsLyapunovStable (competitionODEField a d β₁ β₂ γ₁ γ₂ d₁ d₂) xStar := by
  intro hstab; let f := competitionODEField a d β₁ β₂ γ₁ γ₂ d₁ d₂
  have hf_lip : LocallyLipschitzOn univ f :=
    ((contDiff_competitionODEField a d β₁ β₂ γ₁ γ₂ d₁ d₂).of_le
      (by simp)).locallyLipschitz.locallyLipschitzOn
  let η : ℝ := g xStar / 2; have hη : 0 < η := half_pos hg_pos
  obtain ⟨ρ, hρ, hρ_ball⟩ := Metric.continuousAt_iff.mp hg_cont.continuousAt η hη
  let ε : ℝ := ρ / 2; have hε : 0 < ε := half_pos hρ
  obtain ⟨δ, hδ, hδ_stab⟩ := hstab.2 ε hε
  let s : ℝ := min (δ / 2) (ε / 2); have hs : 0 < s := lt_min (half_pos hδ) (half_pos hε)
  let x₀ : Fin 4 → ℝ := xStar + Pi.single k s
  have hdiff_norm : ‖x₀ - xStar‖ = s := by
    simp only [x₀, add_sub_cancel_left, Pi.norm_single, Real.norm_eq_abs, abs_of_pos hs]
  obtain ⟨x, hx_sol, hx_ball⟩ := exists_globalForwardODESol_of_compact_trap
    isOpen_univ hf_lip (isCompact_closedBall xStar ε) (subset_univ _)
    (by rw [Metric.mem_closedBall, dist_eq_norm, hdiff_norm]
        exact (min_le_right _ _).trans (half_le_self hε.le))
    (fun T hT y hy t ht ↦ by
      have hlt := hδ_stab T hT y (by rwa [hy.apply_zero])
        (by rw [hy.apply_zero, hdiff_norm]; exact (min_le_left _ _).trans_lt (half_lt_self hδ)) t ht
      rw [Metric.mem_closedBall, dist_eq_norm]; exact hlt.le)
  let u : ℝ → ℝ := fun t ↦ x t k; have hu0 : u 0 = s := by simp [u, hx_sol.apply_zero, x₀, hxk]
  have hg_x_cont : ContinuousOn (fun r ↦ g (x r)) (Ici 0) :=
    hg_cont.comp_continuousOn hx_sol.continuousOn
  have hu_deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt u (g (x t) * u t) (Ici 0) t := fun t ht ↦ by
    simpa only [Function.comp_def, ContinuousLinearMap.proj_apply, f, hcoord, u] using
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) k).hasFDerivAt
        |>.comp_hasDerivWithinAt t (hx_sol.hasDerivWithinAt ht)
  let T : ℝ := (ε / s + 1) / η; have hT : 0 ≤ T := by positivity
  have hsol : u T = Real.exp (∫ r in 0..T, g (x r)) * u 0 := by
    simpa only [smul_eq_mul] using TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul
      ordConnected_Ici hg_x_cont hu_deriv self_mem_Ici hT
  have hint_le : η * T ≤ ∫ r in 0..T, g (x r) := by
    have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hT
      intervalIntegrable_const ((hg_x_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hT)
      (f := fun _ ↦ η) fun r hr ↦ by
        have hdist : dist (x r) xStar < ρ :=
          (Metric.mem_closedBall.mp (hx_ball r hr.1)).trans_lt (half_lt_self hρ)
        have habs := (abs_lt.mp (by simpa [Real.dist_eq] using hρ_ball hdist)).1
        dsimp [η] at habs ⊢; linarith
    simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm] using hmono
  have h1 : 1 + η * T ≤ Real.exp (∫ r in 0..T, g (x r)) :=
    (by linarith [Real.add_one_le_exp (η * T)] : 1 + η * T ≤ Real.exp (η * T)).trans
      (Real.exp_le_exp.mpr hint_le)
  have h2 : (1 + η * T) * s = ε + 2 * s := by dsimp [T]; field_simp [hη.ne', hs.ne']; ring
  have huT_le : u T ≤ ε := by
    have hnorm : |x T k - xStar k| ≤ ‖x T - xStar‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (x T - xStar) k
    have hball : ‖x T - xStar‖ ≤ ε := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hx_ball T hT
    simpa [u, hxk] using (le_abs_self _).trans (hnorm.trans hball)
  rw [hsol, hu0] at huT_le; nlinarith [mul_le_mul_of_nonneg_right h1 hs.le]

/-- When $\max(R_1, R_2) < 1$, the linearized retarded system at $E_0$ is delay-independent
asymptotically stable. -/
theorem isDelayIndepStable_diseaseFreeEq
    (hd : 0 < d) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hmax : max (basicReprodNum a d β₁ γ₁ d₁) (basicReprodNum a d β₂ γ₂ d₂) < 1) :
    IsDelayIndepStable (competitionInstJacobian d β₁ β₂ γ₁ γ₂ d₁ d₂ (diseaseFreeEq a d))
      (competitionDelayJacobian γ₁) := by
  obtain ⟨hr₁, hr₂⟩ := max_lt_iff.mp hmax
  rw [isDelayIndepStable_iff]; intro τ _; rw [isDelayAsympStable_iff]; intro z hz
  rw [delayCharQuasipoly_diseaseFreeEq hγ₁ hγ₂ hd₁ hd₂, mul_eq_zero, mul_eq_zero,
    pow_eq_zero_iff (by norm_num : 2 ≠ 0)] at hz
  rcases hz with (hz0 | hz1) | hz2
  · rw [(sub_eq_zero.mp hz0).symm, Complex.ofReal_re]; linarith
  · rw [(sub_eq_zero.mp hz1).symm, Complex.ofReal_re]
    exact mul_neg_of_pos_of_neg (add_pos hd₁ hγ₁) (sub_neg.mpr hr₁)
  · rw [(sub_eq_zero.mp hz2).symm, Complex.ofReal_re]
    exact mul_neg_of_pos_of_neg (add_pos hd₂ hγ₂) (sub_neg.mpr hr₂)

/-- When $\max(R_1, R_2) < 1$, the zero-delay Jacobian at $E_0$ is Hurwitz stable. -/
theorem isHurwitzStable_diseaseFreeEq
    (hd : 0 < d) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hmax : max (basicReprodNum a d β₁ γ₁ d₁) (basicReprodNum a d β₂ γ₂ d₂) < 1) :
    (competitionInstJacobian d β₁ β₂ γ₁ γ₂ d₁ d₂ (diseaseFreeEq a d) +
      competitionDelayJacobian γ₁).IsHurwitzStable :=
  (isDelayAsympStable_zero_iff _ _).mp
    (isDelayIndepStable_diseaseFreeEq hd hγ₁ hγ₂ hd₁ hd₂ hmax 0 le_rfl)

/-- When $1 < R_1$ or $1 < R_2$, the characteristic quasi-polynomial at $E_0$ admits a strictly
positive real root for every delay $\tau \in \mathbb{R}$. -/
theorem exists_pos_root_delayCharQuasipoly_diseaseFreeEq
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hunst : 1 < basicReprodNum a d β₁ γ₁ d₁ ∨ 1 < basicReprodNum a d β₂ γ₂ d₂) (τ : ℝ) :
    ∃ μ : ℝ, 0 < μ ∧ delayCharQuasipoly
      (competitionInstJacobian d β₁ β₂ γ₁ γ₂ d₁ d₂ (diseaseFreeEq a d))
      (competitionDelayJacobian γ₁) τ (μ : ℂ) = 0 := by
  rcases hunst with hr₁ | hr₂
  · exact ⟨(d₁ + γ₁) * (basicReprodNum a d β₁ γ₁ d₁ - 1),
      mul_pos (add_pos hd₁ hγ₁) (sub_pos.mpr hr₁), by
      rw [delayCharQuasipoly_diseaseFreeEq hγ₁ hγ₂ hd₁ hd₂]; ring⟩
  · exact ⟨(d₂ + γ₂) * (basicReprodNum a d β₂ γ₂ d₂ - 1),
      mul_pos (add_pos hd₂ hγ₂) (sub_pos.mpr hr₂), by
      rw [delayCharQuasipoly_diseaseFreeEq hγ₁ hγ₂ hd₁ hd₂]; ring⟩

/-- When $1 < R_1$ or $1 < R_2$, the linearized retarded system at $E_0$ is unstable for all $\tau$.
-/
theorem not_isDelayAsympStable_diseaseFreeEq
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hunst : 1 < basicReprodNum a d β₁ γ₁ d₁ ∨ 1 < basicReprodNum a d β₂ γ₂ d₂) (τ : ℝ) :
    ¬ IsDelayAsympStable (competitionInstJacobian d β₁ β₂ γ₁ γ₂ d₁ d₂ (diseaseFreeEq a d))
      (competitionDelayJacobian γ₁) τ :=
  not_isDelayAsympStable_of_exists_pos_root
    (exists_pos_root_delayCharQuasipoly_diseaseFreeEq hγ₁ hγ₂ hd₁ hd₂ hunst τ)

/-- When $\max(R_1, R_2) < 1$, $E_0$ is locally asymptotically stable for `competitionODEField`. -/
theorem isLocallyAsymptoticallyStable_diseaseFreeEq
    (hd : 0 < d) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hmax : max (basicReprodNum a d β₁ γ₁ d₁) (basicReprodNum a d β₂ γ₂ d₂) < 1) :
    IsLocallyAsymptoticallyStable (competitionODEField a d β₁ β₂ γ₁ γ₂ d₁ d₂)
      (diseaseFreeEq a d) :=
  isLocallyAsymptoticallyStable_of_hurwitz_equilibrium (isEquilibriumPoint_diseaseFreeEq hd.ne')
    (isHurwitzStable_diseaseFreeEq hd hγ₁ hγ₂ hd₁ hd₂ hmax)

/-- When $1 < R_1$ or $1 < R_2$, $E_0$ is Lyapunov unstable for `competitionODEField`. -/
theorem not_isLyapunovStable_diseaseFreeEq
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hunst : 1 < basicReprodNum a d β₁ γ₁ d₁ ∨ 1 < basicReprodNum a d β₂ γ₂ d₂) :
    ¬ IsLyapunovStable (competitionODEField a d β₁ β₂ γ₁ γ₂ d₁ d₂) (diseaseFreeEq a d) := by
  rcases hunst with hr₁ | hr₂
  · refine not_isLyapunovStable_of_coord_growth 1 (diseaseFreeEq_one a d)
      (by fun_prop : Continuous fun x : Fin 4 → ℝ ↦ β₁ * x 0 - (γ₁ + d₁)) ?_
      (fun x ↦ by simp [competitionODEField_apply, competitionStepField_one]; ring)
    rw [diseaseFreeEq_zero, invasion_rate_diseaseFreeEq hγ₁ hd₁]
    exact mul_pos (add_pos hd₁ hγ₁) (sub_pos.mpr hr₁)
  · refine not_isLyapunovStable_of_coord_growth 2 (diseaseFreeEq_two a d)
      (by fun_prop : Continuous fun x : Fin 4 → ℝ ↦ β₂ * (x 0 + x 3) - (γ₂ + d₂)) ?_
      (fun x ↦ by simp [competitionODEField_apply, competitionStepField_two]; ring)
    rw [diseaseFreeEq_zero, diseaseFreeEq_three, add_zero, invasion_rate_diseaseFreeEq hγ₂ hd₂]
    exact mul_pos (add_pos hd₂ hγ₂) (sub_pos.mpr hr₂)

/-- When $1 < R_1$ and $R_2 < \frac{a \beta_1}{d (\gamma_1 R_1 + d_1)}$, the linearized retarded
system at $E_1$ is delay-independent asymptotically stable. -/
theorem isDelayIndepStable_strainOneEq (ha : 0 < a) (hd : 0 < d) (hβ₁ : 0 < β₁)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hr₁ : 1 < basicReprodNum a d β₁ γ₁ d₁)
    (hbound : basicReprodNum a d β₂ γ₂ d₂ < strainOneExclusionBound a d β₁ γ₁ d₁) :
    IsDelayIndepStable (competitionInstJacobian d β₁ β₂ γ₁ γ₂ d₁ d₂ (strainOneEq a d β₁ γ₁ d₁))
      (competitionDelayJacobian γ₁) := by
  rw [strainOneExclusionBound_eq_alt] at hbound
  exact isDelayIndepStable_of_linear_quad (neg_lt_zero.mpr hd)
    (mul_neg_of_pos_of_neg (strainOne_invasion_coeff_pos ha hd hβ₁ hγ₁ hγ₂ hd₁ hd₂)
      (sub_neg.mpr hbound))
    (mul_pos hd (zero_lt_one.trans hr₁)) (mul_pos (mul_pos hd (add_pos hd₁ hγ₁)) (sub_pos.mpr hr₁))
    (delayCharQuasipoly_strainOneEq ha hd hβ₁ hγ₁ hγ₂ hd₁ hd₂)

/-- When $1 < R_1$ and $R_2 < \frac{a \beta_1}{d (\gamma_1 R_1 + d_1)}$, the zero-delay Jacobian
at $E_1$ is Hurwitz stable. -/
theorem isHurwitzStable_strainOneEq (ha : 0 < a) (hd : 0 < d) (hβ₁ : 0 < β₁)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hr₁ : 1 < basicReprodNum a d β₁ γ₁ d₁)
    (hbound : basicReprodNum a d β₂ γ₂ d₂ < strainOneExclusionBound a d β₁ γ₁ d₁) :
    (competitionInstJacobian d β₁ β₂ γ₁ γ₂ d₁ d₂ (strainOneEq a d β₁ γ₁ d₁) +
      competitionDelayJacobian γ₁).IsHurwitzStable :=
  (isDelayAsympStable_zero_iff _ _).mp
    (isDelayIndepStable_strainOneEq ha hd hβ₁ hγ₁ hγ₂ hd₁ hd₂ hr₁ hbound 0 le_rfl)

/-- When $\frac{a \beta_1}{d (\gamma_1 R_1 + d_1)} < R_2$, the characteristic quasi-polynomial at
$E_1$ admits a strictly positive real root for every delay $\tau \in \mathbb{R}$. -/
theorem exists_pos_root_delayCharQuasipoly_strainOneEq (ha : 0 < a) (hd : 0 < d) (hβ₁ : 0 < β₁)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hbound : strainOneExclusionBound a d β₁ γ₁ d₁ < basicReprodNum a d β₂ γ₂ d₂) (τ : ℝ) :
    ∃ μ : ℝ, 0 < μ ∧ delayCharQuasipoly
      (competitionInstJacobian d β₁ β₂ γ₁ γ₂ d₁ d₂ (strainOneEq a d β₁ γ₁ d₁))
      (competitionDelayJacobian γ₁) τ (μ : ℂ) = 0 := by
  rw [strainOneExclusionBound_eq_alt] at hbound
  refine ⟨_, mul_pos (strainOne_invasion_coeff_pos ha hd hβ₁ hγ₁ hγ₂ hd₁ hd₂)
    (sub_pos.mpr hbound), ?_⟩
  rw [delayCharQuasipoly_strainOneEq ha hd hβ₁ hγ₁ hγ₂ hd₁ hd₂]; ring

/-- When $\frac{a \beta_1}{d (\gamma_1 R_1 + d_1)} < R_2$, the linearized retarded system at $E_1$
is unstable for all $\tau$. -/
theorem not_isDelayAsympStable_strainOneEq (ha : 0 < a) (hd : 0 < d) (hβ₁ : 0 < β₁)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hbound : strainOneExclusionBound a d β₁ γ₁ d₁ < basicReprodNum a d β₂ γ₂ d₂) (τ : ℝ) :
    ¬ IsDelayAsympStable (competitionInstJacobian d β₁ β₂ γ₁ γ₂ d₁ d₂ (strainOneEq a d β₁ γ₁ d₁))
      (competitionDelayJacobian γ₁) τ :=
  not_isDelayAsympStable_of_exists_pos_root
    (exists_pos_root_delayCharQuasipoly_strainOneEq ha hd hβ₁ hγ₁ hγ₂ hd₁ hd₂ hbound τ)

/-- When $1 < R_1$ and $R_2 < \frac{a \beta_1}{d (\gamma_1 R_1 + d_1)}$, $E_1$ is locally
asymptotically stable for `competitionODEField`. -/
theorem isLocallyAsymptoticallyStable_strainOneEq (ha : 0 < a) (hd : 0 < d) (hβ₁ : 0 < β₁)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hr₁ : 1 < basicReprodNum a d β₁ γ₁ d₁)
    (hbound : basicReprodNum a d β₂ γ₂ d₂ < strainOneExclusionBound a d β₁ γ₁ d₁) :
    IsLocallyAsymptoticallyStable (competitionODEField a d β₁ β₂ γ₁ γ₂ d₁ d₂)
      (strainOneEq a d β₁ γ₁ d₁) :=
  isLocallyAsymptoticallyStable_of_hurwitz_equilibrium
    (isEquilibriumPoint_strainOneEq hd hβ₁ hγ₁ hd₁)
    (isHurwitzStable_strainOneEq ha hd hβ₁ hγ₁ hγ₂ hd₁ hd₂ hr₁ hbound)

/-- When $\frac{a \beta_1}{d (\gamma_1 R_1 + d_1)} < R_2$, $E_1$ is Lyapunov unstable for
`competitionODEField`. -/
theorem not_isLyapunovStable_strainOneEq (ha : 0 < a) (hd : 0 < d) (hβ₁ : 0 < β₁)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hbound : strainOneExclusionBound a d β₁ γ₁ d₁ < basicReprodNum a d β₂ γ₂ d₂) :
    ¬ IsLyapunovStable (competitionODEField a d β₁ β₂ γ₁ γ₂ d₁ d₂)
      (strainOneEq a d β₁ γ₁ d₁) := by
  rw [strainOneExclusionBound_eq_alt] at hbound
  refine not_isLyapunovStable_of_coord_growth 2 (strainOneEq_two a d β₁ γ₁ d₁)
    (by fun_prop : Continuous fun x : Fin 4 → ℝ ↦ β₂ * (x 0 + x 3) - (γ₂ + d₂)) ?_
    (fun x ↦ by simp [competitionODEField_apply, competitionStepField_two]; ring)
  rw [invasion_rate_strainOneEq ha hd hβ₁ hγ₁ hγ₂ hd₁ hd₂]
  exact mul_pos (strainOne_invasion_coeff_pos ha hd hβ₁ hγ₁ hγ₂ hd₁ hd₂) (sub_pos.mpr hbound)

/-- When $1 < R_2$ and $R_1 / R_2 < 1$, the linearized retarded system at $E_2$ is
delay-independent asymptotically stable. -/
theorem isDelayIndepStable_strainTwoEq (ha : 0 < a) (hd : 0 < d) (hβ₂ : 0 < β₂)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hr₂ : 1 < basicReprodNum a d β₂ γ₂ d₂)
    (hratio : basicReprodNum a d β₁ γ₁ d₁ / basicReprodNum a d β₂ γ₂ d₂ < 1) :
    IsDelayIndepStable (competitionInstJacobian d β₁ β₂ γ₁ γ₂ d₁ d₂ (strainTwoEq a d β₂ γ₂ d₂))
      (competitionDelayJacobian γ₁) := by
  have hr₂_pos : 0 < basicReprodNum a d β₂ γ₂ d₂ := zero_lt_one.trans hr₂
  exact isDelayIndepStable_of_linear_quad
    (mul_neg_of_pos_of_neg (add_pos hd₁ hγ₁) (sub_neg.mpr hratio))
    (neg_lt_zero.mpr (mul_pos hd hr₂_pos)) (mul_pos hd hr₂_pos)
    (mul_pos (mul_pos hd (add_pos hd₂ hγ₂)) (sub_pos.mpr hr₂))
    (delayCharQuasipoly_strainTwoEq ha hd hβ₂ hγ₁ hγ₂ hd₁ hd₂)

/-- When $1 < R_2$ and $R_1 / R_2 < 1$, the zero-delay Jacobian at $E_2$ is Hurwitz stable. -/
theorem isHurwitzStable_strainTwoEq (ha : 0 < a) (hd : 0 < d) (hβ₂ : 0 < β₂)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hr₂ : 1 < basicReprodNum a d β₂ γ₂ d₂)
    (hratio : basicReprodNum a d β₁ γ₁ d₁ / basicReprodNum a d β₂ γ₂ d₂ < 1) :
    (competitionInstJacobian d β₁ β₂ γ₁ γ₂ d₁ d₂ (strainTwoEq a d β₂ γ₂ d₂) +
      competitionDelayJacobian γ₁).IsHurwitzStable :=
  (isDelayAsympStable_zero_iff _ _).mp
    (isDelayIndepStable_strainTwoEq ha hd hβ₂ hγ₁ hγ₂ hd₁ hd₂ hr₂ hratio 0 le_rfl)

/-- When $1 < R_1 / R_2$, the characteristic quasi-polynomial at $E_2$ admits a strictly positive
real root for every delay $\tau \in \mathbb{R}$. -/
theorem exists_pos_root_delayCharQuasipoly_strainTwoEq (ha : 0 < a) (hd : 0 < d) (hβ₂ : 0 < β₂)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hratio : 1 < basicReprodNum a d β₁ γ₁ d₁ / basicReprodNum a d β₂ γ₂ d₂) (τ : ℝ) :
    ∃ μ : ℝ, 0 < μ ∧ delayCharQuasipoly
      (competitionInstJacobian d β₁ β₂ γ₁ γ₂ d₁ d₂ (strainTwoEq a d β₂ γ₂ d₂))
      (competitionDelayJacobian γ₁) τ (μ : ℂ) = 0 :=
  ⟨(d₁ + γ₁) * (basicReprodNum a d β₁ γ₁ d₁ / basicReprodNum a d β₂ γ₂ d₂ - 1),
    mul_pos (add_pos hd₁ hγ₁) (sub_pos.mpr hratio), by
    rw [delayCharQuasipoly_strainTwoEq ha hd hβ₂ hγ₁ hγ₂ hd₁ hd₂]; ring⟩

/-- When $1 < R_1 / R_2$, the linearized retarded system at $E_2$ is unstable for all $\tau$. -/
theorem not_isDelayAsympStable_strainTwoEq (ha : 0 < a) (hd : 0 < d) (hβ₂ : 0 < β₂)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hratio : 1 < basicReprodNum a d β₁ γ₁ d₁ / basicReprodNum a d β₂ γ₂ d₂) (τ : ℝ) :
    ¬ IsDelayAsympStable (competitionInstJacobian d β₁ β₂ γ₁ γ₂ d₁ d₂ (strainTwoEq a d β₂ γ₂ d₂))
      (competitionDelayJacobian γ₁) τ :=
  not_isDelayAsympStable_of_exists_pos_root
    (exists_pos_root_delayCharQuasipoly_strainTwoEq ha hd hβ₂ hγ₁ hγ₂ hd₁ hd₂ hratio τ)

/-- When $1 < R_2$ and $R_1 / R_2 < 1$, $E_2$ is locally asymptotically stable for
`competitionODEField`. -/
theorem isLocallyAsymptoticallyStable_strainTwoEq (ha : 0 < a) (hd : 0 < d) (hβ₂ : 0 < β₂)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hr₂ : 1 < basicReprodNum a d β₂ γ₂ d₂)
    (hratio : basicReprodNum a d β₁ γ₁ d₁ / basicReprodNum a d β₂ γ₂ d₂ < 1) :
    IsLocallyAsymptoticallyStable (competitionODEField a d β₁ β₂ γ₁ γ₂ d₁ d₂)
      (strainTwoEq a d β₂ γ₂ d₂) :=
  isLocallyAsymptoticallyStable_of_hurwitz_equilibrium
    (isEquilibriumPoint_strainTwoEq hd hβ₂ hγ₂ hd₂)
    (isHurwitzStable_strainTwoEq ha hd hβ₂ hγ₁ hγ₂ hd₁ hd₂ hr₂ hratio)

/-- When $1 < R_1 / R_2$, $E_2$ is Lyapunov unstable for `competitionODEField`. -/
theorem not_isLyapunovStable_strainTwoEq (ha : 0 < a) (hd : 0 < d) (hβ₂ : 0 < β₂)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hratio : 1 < basicReprodNum a d β₁ γ₁ d₁ / basicReprodNum a d β₂ γ₂ d₂) :
    ¬ IsLyapunovStable (competitionODEField a d β₁ β₂ γ₁ γ₂ d₁ d₂)
      (strainTwoEq a d β₂ γ₂ d₂) := by
  refine not_isLyapunovStable_of_coord_growth 1 (strainTwoEq_one a d β₂ γ₂ d₂)
    (by fun_prop : Continuous fun x : Fin 4 → ℝ ↦ β₁ * x 0 - (γ₁ + d₁)) ?_
    (fun x ↦ by simp [competitionODEField_apply, competitionStepField_one]; ring)
  rw [invasion_rate_strainTwoEq ha hd hβ₂ hγ₁ hγ₂ hd₁ hd₂]
  exact mul_pos (add_pos hd₁ hγ₁) (sub_pos.mpr hratio)

end Papers.arxiv_2209_07563

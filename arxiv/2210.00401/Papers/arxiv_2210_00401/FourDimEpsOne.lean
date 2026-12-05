module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rim Adenane, Eric Avila-Vales, Florin
   Avram, Andrei Halanay, Angel G. C. Pérez, "On a three-dimensional and two four-dimensional
   oncolytic viro-therapy models", arXiv:2210.00401, https://arxiv.org/abs/2210.00401, DOI:
   https://doi.org/10.1007/s40590-023-00534-y. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import Papers.arxiv_2210_00401.Defs

import PaperLib.Analysis.ODE.QuarticRouthHurwitz
import PaperLib.Analysis.Polynomial.CubicRoots.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Four-Dimensional Viro-Therapy Model with Quadratic Immune Clearance (`eps = 1`)

This module formalizes the interior equilibrium reduction, cubic `Q(y)` classification, trace
negativity, and infinite-`K` factorization for the four-dimensional viro-therapy and immunity
model `viroField ... 1` (`inter.tex:219-363`) in Adenane–Avila-Vales–Avram–Halanay–Pérez
(`arXiv:2210.00401`), using standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- Interior equilibrium reduction and cubic `Q`: `eps1F`, `eps1G`, `eps1H`, `eps1YBound`, `eps1P`,
  `eps1Q`, `eps1EquilibriumOfY`, `eps1A3`, `eps1A2`, `eps1A1`, `eps1A0`, `eps1Discr`,
  `eps1Q_eq_cubic`, `eps1A1PaperLiteral`, `eps1A1_paper_literal_diff`, `eps1A1_paper_literal_ne`.
- Counting and existence/multiplicity classification: `eps1_interior_equilibrium_iff`,
  `eps1Q_eval_yBound_neg`, `eps1_at_most_three_interior_equilibria`,
  `eps1_no_interior_equilibrium_of_R0_le_one`, `eps1QInf`, `eps1Q_tendsto_eps1QInf`,
  `eps1_infK_Q_factors`, `eps1_exists_interior_equilibrium_of_one_lt_R0`,
  `eps1_unique_interior_equilibrium_of_a3_pos`, `eps1_a3_neg_discriminant_cases`,
  `eps1_three_roots_sign_changes`, `eps1_large_beta_limits`.
- Jacobian trace: `viroJacobian_eps1_trace_eq_inter_formula`,
  `viroJacobian_eps1_trace_neg_of_interior_eq`.

## Formalization notes

- `inter.tex:278`: the formula for `a_1` omits the factor `s = rho * betaY` in
  `-beta * K * beta_y * lam * delta` (`eps1A1PaperLiteral`, `eps1A1_paper_literal_diff`,
  `eps1A1_paper_literal_ne`).
- `inter.tex:277, 298`: uses `r` in place of `lam` in `a_2` and `Q(y_b)`.
- `inter.tex:306`: states `R_0 < 1` for nonexistence of interior equilibria, which in fact holds
  for all `R_0 ≤ 1` (`eps1_no_interior_equilibrium_of_R0_le_one`).
-/

public section

open Filter Matrix Metric Polynomial Set Topology

namespace Papers.arxiv_2210_00401

/-! ### 1. Interior Equilibrium Reduction and Cubic Polynomial `Q(y)` -/

/-- Auxiliary linear factor `f(y) = c * γ * (b - 1) - y * β_y * s` with `s = ρ * β_y`. -/
noncomputable def eps1F (rho betaY gamma b c y : ℝ) : ℝ :=
  c * gamma * (b - 1) - y * betaY * (rho * betaY)

theorem eps1F_def (rho betaY gamma b c : ℝ) :
    eps1F rho betaY gamma b c =
      fun y ↦ c * gamma * (b - 1) - y * betaY * (rho * betaY) := by rfl

@[simp] theorem eps1F_apply (rho betaY gamma b c y : ℝ) :
    eps1F rho betaY gamma b c y = c * gamma * (b - 1) - y * betaY * (rho * betaY) := by rfl

/-- Auxiliary linear factor `g(y) = β_v * s * y + δ * c` with `s = ρ * β_y`. -/
noncomputable def eps1G (rho betaY delta betaV c y : ℝ) : ℝ :=
  betaV * (rho * betaY) * y + delta * c

theorem eps1G_def (rho betaY delta betaV c : ℝ) :
    eps1G rho betaY delta betaV c = fun y ↦ betaV * (rho * betaY) * y + delta * c := by rfl

@[simp] theorem eps1G_apply (rho betaY delta betaV c y : ℝ) :
    eps1G rho betaY delta betaV c y = betaV * (rho * betaY) * y + delta * c := by rfl

/-- Auxiliary linear factor `h(y) = y * (s * β_y / c) + γ` with `s = ρ * β_y`. -/
noncomputable def eps1H (rho betaY gamma c y : ℝ) : ℝ := y * ((rho * betaY) * betaY / c) + gamma

theorem eps1H_def (rho betaY gamma c : ℝ) :
    eps1H rho betaY gamma c = fun y ↦ y * ((rho * betaY) * betaY / c) + gamma := by rfl

@[simp] theorem eps1H_apply (rho betaY gamma c y : ℝ) :
    eps1H rho betaY gamma c y = y * ((rho * betaY) * betaY / c) + gamma := by rfl

/-- Upper bound `y_b = c * γ * (b - 1) / (β_y * s)` on the `y`-coordinate of interior
equilibria. -/
noncomputable def eps1YBound (rho betaY gamma b c : ℝ) : ℝ :=
  c * gamma * (b - 1) / (betaY * (rho * betaY))

theorem eps1YBound_def (rho betaY gamma b c : ℝ) :
    eps1YBound rho betaY gamma b c = c * gamma * (b - 1) / (betaY * (rho * betaY)) := by rfl

/-- Rational equilibrium condition `P(y)` after eliminating `x, v, z` in terms of `y`. -/
noncomputable def eps1P (lam K beta rho betaY gamma b delta betaV c y : ℝ) : ℝ :=
  lam * (1 - y / K) - (lam / K) * (eps1H rho betaY gamma c y *
    eps1G rho betaY delta betaV c y / (beta * eps1F rho betaY gamma b c y)) -
    y * (beta * eps1F rho betaY gamma b c y / eps1G rho betaY delta betaV c y)

theorem eps1P_def (lam K beta rho betaY gamma b delta betaV c : ℝ) :
    eps1P lam K beta rho betaY gamma b delta betaV c = fun y ↦
      lam * (1 - y / K) - (lam / K) * (eps1H rho betaY gamma c y *
        eps1G rho betaY delta betaV c y / (beta * eps1F rho betaY gamma b c y)) -
        y * (beta * eps1F rho betaY gamma b c y / eps1G rho betaY delta betaV c y) := by rfl

theorem eps1P_apply (lam K beta rho betaY gamma b delta betaV c y : ℝ) :
    eps1P lam K beta rho betaY gamma b delta betaV c y =
      lam * (1 - y / K) - (lam / K) * (eps1H rho betaY gamma c y *
        eps1G rho betaY delta betaV c y / (beta * eps1F rho betaY gamma b c y)) -
        y * (beta * eps1F rho betaY gamma b c y / eps1G rho betaY delta betaV c y) := by rfl

/-- Cubic equilibrium polynomial `Q(y)` clearing the denominator `f(y) * g(y)` from `P(y)`. -/
noncomputable def eps1Q (lam K beta rho betaY gamma b delta betaV c y : ℝ) : ℝ :=
  lam * eps1F rho betaY gamma b c y * eps1G rho betaY delta betaV c y * (1 - y / K) -
    lam * eps1H rho betaY gamma c y * eps1G rho betaY delta betaV c y ^ 2 / (beta * K) -
    beta * y * eps1F rho betaY gamma b c y ^ 2

theorem eps1Q_def (lam K beta rho betaY gamma b delta betaV c : ℝ) :
    eps1Q lam K beta rho betaY gamma b delta betaV c = fun y ↦
      lam * eps1F rho betaY gamma b c y * eps1G rho betaY delta betaV c y * (1 - y / K) -
        lam * eps1H rho betaY gamma c y * eps1G rho betaY delta betaV c y ^ 2 / (beta * K) -
        beta * y * eps1F rho betaY gamma b c y ^ 2 := by rfl

theorem eps1Q_apply (lam K beta rho betaY gamma b delta betaV c y : ℝ) :
    eps1Q lam K beta rho betaY gamma b delta betaV c y =
      lam * eps1F rho betaY gamma b c y * eps1G rho betaY delta betaV c y * (1 - y / K) -
        lam * eps1H rho betaY gamma c y * eps1G rho betaY delta betaV c y ^ 2 / (beta * K) -
        beta * y * eps1F rho betaY gamma b c y ^ 2 := by rfl

/-- Parametric reconstruction `(x(y), y, v(y), z(y))` of an interior equilibrium from its
`y`-coordinate. -/
noncomputable def eps1EquilibriumOfY (beta rho betaY gamma b delta betaV c y : ℝ) : Fin 4 → ℝ :=
  ![eps1H rho betaY gamma c y * eps1G rho betaY delta betaV c y /
      (beta * eps1F rho betaY gamma b c y), y,
    y * eps1F rho betaY gamma b c y / eps1G rho betaY delta betaV c y, y * (rho * betaY) / c]

theorem eps1EquilibriumOfY_def (beta rho betaY gamma b delta betaV c y : ℝ) :
    eps1EquilibriumOfY beta rho betaY gamma b delta betaV c y =
      ![eps1H rho betaY gamma c y * eps1G rho betaY delta betaV c y /
          (beta * eps1F rho betaY gamma b c y), y,
        y * eps1F rho betaY gamma b c y / eps1G rho betaY delta betaV c y,
        y * (rho * betaY) / c] := by rfl

theorem eps1EquilibriumOfY_apply_zero (beta rho betaY gamma b delta betaV c y : ℝ) :
    eps1EquilibriumOfY beta rho betaY gamma b delta betaV c y 0 =
      eps1H rho betaY gamma c y * eps1G rho betaY delta betaV c y /
        (beta * eps1F rho betaY gamma b c y) := by rfl

@[simp] theorem eps1EquilibriumOfY_apply_one (beta rho betaY gamma b delta betaV c y : ℝ) :
    eps1EquilibriumOfY beta rho betaY gamma b delta betaV c y 1 = y := by rfl

theorem eps1EquilibriumOfY_apply_two (beta rho betaY gamma b delta betaV c y : ℝ) :
    eps1EquilibriumOfY beta rho betaY gamma b delta betaV c y 2 =
      y * eps1F rho betaY gamma b c y / eps1G rho betaY delta betaV c y := by rfl

@[simp] theorem eps1EquilibriumOfY_apply_three (beta rho betaY gamma b delta betaV c y : ℝ) :
    eps1EquilibriumOfY beta rho betaY gamma b delta betaV c y 3 = y * (rho * betaY) / c := by rfl

/-- Cubic coefficient `a_3` of `Q(y)`. -/
noncomputable def eps1A3 (lam K beta rho betaY betaV c : ℝ) : ℝ :=
  (betaY * (rho * betaY) ^ 2 / (beta * K * c)) *
    (beta * betaV * c * lam - betaV ^ 2 * (rho * betaY) * lam - K * beta ^ 2 * betaY * c)

theorem eps1A3_def (lam K beta rho betaY betaV c : ℝ) :
    eps1A3 lam K beta rho betaY betaV c = (betaY * (rho * betaY) ^ 2 / (beta * K * c)) *
      (beta * betaV * c * lam - betaV ^ 2 * (rho * betaY) * lam -
        K * beta ^ 2 * betaY * c) := by rfl

/-- Cubic coefficient `a_2` of `Q(y)`. -/
noncomputable def eps1A2 (lam K beta rho betaY gamma b delta betaV c : ℝ) : ℝ :=
  ((rho * betaY) / (beta * K)) *
    (beta * betaY * c * lam * delta + 2 * K * beta ^ 2 * betaY * c * gamma * (b - 1) -
      beta * K * betaV * betaY * (rho * betaY) * lam - beta * betaV * c * gamma * (b - 1) * lam -
      2 * betaV * betaY * (rho * betaY) * lam * delta - betaV ^ 2 * (rho * betaY) * gamma * lam)

theorem eps1A2_def (lam K beta rho betaY gamma b delta betaV c : ℝ) :
    eps1A2 lam K beta rho betaY gamma b delta betaV c = ((rho * betaY) / (beta * K)) *
      (beta * betaY * c * lam * delta + 2 * K * beta ^ 2 * betaY * c * gamma * (b - 1) -
        beta * K * betaV * betaY * (rho * betaY) * lam -
        beta * betaV * c * gamma * (b - 1) * lam -
        2 * betaV * betaY * (rho * betaY) * lam * delta -
        betaV ^ 2 * (rho * betaY) * gamma * lam) := by rfl

/-- Cubic coefficient `a_1` of `Q(y)`, restoring the factor `s = ρ * β_y` in
`-β K β_y s λ δ`. -/
noncomputable def eps1A1 (lam K beta rho betaY gamma b delta betaV c : ℝ) : ℝ :=
  (c / (K * beta)) *
    (beta * K * betaV * (rho * betaY) * gamma * (b - 1) * lam -
      beta * K * betaY * (rho * betaY) * lam * delta - beta * c * gamma * (b - 1) * lam * delta -
      betaY * (rho * betaY) * lam * delta ^ 2 - 2 * betaV * (rho * betaY) * gamma * lam * delta -
      beta ^ 2 * K * c * gamma ^ 2 * (b - 1) ^ 2)

theorem eps1A1_def (lam K beta rho betaY gamma b delta betaV c : ℝ) :
    eps1A1 lam K beta rho betaY gamma b delta betaV c = (c / (K * beta)) *
      (beta * K * betaV * (rho * betaY) * gamma * (b - 1) * lam -
        beta * K * betaY * (rho * betaY) * lam * delta -
        beta * c * gamma * (b - 1) * lam * delta - betaY * (rho * betaY) * lam * delta ^ 2 -
        2 * betaV * (rho * betaY) * gamma * lam * delta -
        beta ^ 2 * K * c * gamma ^ 2 * (b - 1) ^ 2) := by rfl

/-- Constant term `a_0` of `Q(y)`. -/
noncomputable def eps1A0 (lam K beta gamma b delta c : ℝ) : ℝ :=
  (lam * c ^ 2 * gamma * delta / (beta * K)) * (beta * K * (b - 1) - delta)

theorem eps1A0_def (lam K beta gamma b delta c : ℝ) :
    eps1A0 lam K beta gamma b delta c =
      (lam * c ^ 2 * gamma * delta / (beta * K)) * (beta * K * (b - 1) - delta) := by rfl

/-- Literal source expression for `a_1` omitting the factor `s = ρ * β_y` in
`-β K β_y λ δ`. -/
noncomputable def eps1A1PaperLiteral (lam K beta rho betaY gamma b delta betaV c : ℝ) : ℝ :=
  (c / (K * beta)) *
    (beta * K * betaV * (rho * betaY) * gamma * (b - 1) * lam - beta * K * betaY * lam * delta -
      beta * c * gamma * (b - 1) * lam * delta - betaY * (rho * betaY) * lam * delta ^ 2 -
      2 * betaV * (rho * betaY) * gamma * lam * delta -
      beta ^ 2 * K * c * gamma ^ 2 * (b - 1) ^ 2)

theorem eps1A1PaperLiteral_def (lam K beta rho betaY gamma b delta betaV c : ℝ) :
    eps1A1PaperLiteral lam K beta rho betaY gamma b delta betaV c = (c / (K * beta)) *
      (beta * K * betaV * (rho * betaY) * gamma * (b - 1) * lam - beta * K * betaY * lam * delta -
        beta * c * gamma * (b - 1) * lam * delta - betaY * (rho * betaY) * lam * delta ^ 2 -
        2 * betaV * (rho * betaY) * gamma * lam * delta -
        beta ^ 2 * K * c * gamma ^ 2 * (b - 1) ^ 2) := by rfl

/-- Discriminant `b^2 c^2 - 4 a c^3 - 4 b^3 d - 27 a^2 d^2 + 18 a b c d` of a cubic
`a y^3 + b y^2 + c y + d`. -/
noncomputable def eps1Discr (a3 a2 a1 a0 : ℝ) : ℝ :=
  a2 ^ 2 * a1 ^ 2 - 4 * a3 * a1 ^ 3 - 4 * a2 ^ 3 * a0 -
    27 * a3 ^ 2 * a0 ^ 2 + 18 * a3 * a2 * a1 * a0

theorem eps1Discr_def (a3 a2 a1 a0 : ℝ) :
    eps1Discr a3 a2 a1 a0 = a2 ^ 2 * a1 ^ 2 - 4 * a3 * a1 ^ 3 - 4 * a2 ^ 3 * a0 -
      27 * a3 ^ 2 * a0 ^ 2 + 18 * a3 * a2 * a1 * a0 := by rfl

/-- Exact cubic expansion `Q(y) = a_3 y^3 + a_2 y^2 + a_1 y + a_0`. -/
theorem eps1Q_eq_cubic {lam K beta rho betaY gamma b delta betaV c : ℝ}
    (hK : K ≠ 0) (hbeta : beta ≠ 0) (hc : c ≠ 0) (y : ℝ) :
    eps1Q lam K beta rho betaY gamma b delta betaV c y =
      eps1A3 lam K beta rho betaY betaV c * y ^ 3 +
        eps1A2 lam K beta rho betaY gamma b delta betaV c * y ^ 2 +
        eps1A1 lam K beta rho betaY gamma b delta betaV c * y +
        eps1A0 lam K beta gamma b delta c := by
  rw [eps1Q_apply, eps1F_apply, eps1G_apply, eps1H_apply,
    eps1A3_def, eps1A2_def, eps1A1_def, eps1A0_def]
  field_simp [hK, hbeta, hc]; ring

/-- Difference between the literal source expression for `a_1` and the corrected coefficient
`eps1A1`. -/
theorem eps1A1_paper_literal_diff {lam K beta rho betaY gamma b delta betaV c : ℝ}
    (hK : K ≠ 0) (hbeta : beta ≠ 0) :
    eps1A1PaperLiteral lam K beta rho betaY gamma b delta betaV c -
        eps1A1 lam K beta rho betaY gamma b delta betaV c =
      c * betaY * (rho * betaY - 1) * lam * delta := by
  rw [eps1A1PaperLiteral_def, eps1A1_def]; field_simp [hK, hbeta]; ring

/-- The literal source expression for `a_1` differs from the true coefficient whenever
`ρ * β_y ≠ 1` and the nonzero parameter assumptions hold. -/
theorem eps1A1_paper_literal_ne {lam K beta rho betaY gamma b delta betaV c : ℝ}
    (hK : K ≠ 0) (hbeta : beta ≠ 0) (hc : c ≠ 0) (hbetaY : betaY ≠ 0)
    (hlam : lam ≠ 0) (hdelta : delta ≠ 0) (hs : rho * betaY ≠ 1) :
    eps1A1PaperLiteral lam K beta rho betaY gamma b delta betaV c ≠
      eps1A1 lam K beta rho betaY gamma b delta betaV c := by
  intro heq
  have hdiff := eps1A1_paper_literal_diff (lam := lam) (K := K) (beta := beta) (rho := rho)
    (betaY := betaY) (gamma := gamma) (b := b) (delta := delta) (betaV := betaV) (c := c) hK hbeta
  rw [heq, sub_self] at hdiff
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hc hbetaY) (sub_ne_zero.mpr hs)) hlam)
    hdelta hdiff.symm

/-- Relation `P(y) = Q(y) / (f(y) g(y))` away from the zeros of `f` and `g`. -/
theorem eps1P_eq_div {lam K beta rho betaY gamma b delta betaV c y : ℝ}
    (hbeta : beta ≠ 0) (hf : eps1F rho betaY gamma b c y ≠ 0)
    (hg : eps1G rho betaY delta betaV c y ≠ 0) :
    eps1P lam K beta rho betaY gamma b delta betaV c y =
      eps1Q lam K beta rho betaY gamma b delta betaV c y /
        (eps1F rho betaY gamma b c y * eps1G rho betaY delta betaV c y) := by
  rw [eps1P_apply, eps1Q_apply]; field_simp [hbeta, hf, hg]

/-! ### 2. Interior Equilibrium Reduction and at Most Three Equilibria -/

private lemma eps1F_pos_of_mem_Ioo {rho betaY gamma b c y : ℝ}
    (hrho : 0 < rho) (hbetaY : 0 < betaY) (hy : y ∈ Ioo 0 (eps1YBound rho betaY gamma b c)) :
    0 < eps1F rho betaY gamma b c y := by
  rw [eps1F_apply]; linarith [(lt_div_iff₀ (by positivity : 0 < betaY * (rho * betaY))).mp hy.2]

private lemma eps1G_pos_of_nonneg {rho betaY delta betaV c y : ℝ}
    (hrho : 0 < rho) (hbetaY : 0 < betaY) (hdelta : 0 < delta) (hbetaV : 0 ≤ betaV)
    (hc : 0 < c) (hy : 0 ≤ y) : 0 < eps1G rho betaY delta betaV c y := by
  rw [eps1G_apply]; positivity

private lemma eps1H_pos_of_nonneg {rho betaY gamma c y : ℝ}
    (hrho : 0 < rho) (hbetaY : 0 < betaY) (hgamma : 0 < gamma) (hc : 0 < c) (hy : 0 ≤ y) :
    0 < eps1H rho betaY gamma c y := by
  rw [eps1H_apply]; positivity

/-- Characterization of strictly positive equilibria of `viroField ... 1` via `Q(y) = 0` on
`(0, y_b)` and the reconstruction `eps1EquilibriumOfY`. -/
theorem eps1_interior_equilibrium_iff {lam K beta rho betaY gamma b delta betaV c : ℝ}
    (_hlam : 0 < lam) (hK : 0 < K) (hbeta : 0 < beta) (hrho : 0 < rho) (hbetaY : 0 < betaY)
    (hgamma : 0 < gamma) (hdelta : 0 < delta) (hbetaV : 0 ≤ betaV) (hc : 0 < c)
    (u : Fin 4 → ℝ) :
    (u ∈ posOrthant4 ∧ viroField lam K beta rho betaY gamma b delta betaV c 1 u = 0) ↔
      1 < b ∧ u 1 ∈ Ioo 0 (eps1YBound rho betaY gamma b c) ∧
      eps1Q lam K beta rho betaY gamma b delta betaV c (u 1) = 0 ∧
      u = eps1EquilibriumOfY beta rho betaY gamma b delta betaV c (u 1) := by
  set y : ℝ := u 1; set f := eps1F rho betaY gamma b c y
  set g := eps1G rho betaY delta betaV c y; set h := eps1H rho betaY gamma c y
  have hf' : f = c * gamma * (b - 1) - y * betaY * (rho * betaY) := eps1F_apply ..
  have hg' : g = betaV * (rho * betaY) * y + delta * c := eps1G_apply ..
  have hh' : h = y * ((rho * betaY) * betaY / c) + gamma := eps1H_apply ..
  constructor
  · rintro ⟨hu, hfield⟩; rw [mem_posOrthant4_iff] at hu
    have hx := hu 0; have hy := hu 1; have hv := hu 2; have hz := hu 3
    have h0 := congrFun hfield 0; simp only [viroField_apply_zero, Pi.zero_apply] at h0
    have h1 := congrFun hfield 1; simp only [viroField_apply_one, Pi.zero_apply] at h1
    have h2 := congrFun hfield 2; simp only [viroField_apply_two, Pi.zero_apply] at h2
    have h3 : u 3 * (rho * betaY * y - c * u 3) = 0 := by
      simpa [y, viroField_apply_three] using congrFun hfield 3
    have hz_eq : u 3 = y * (rho * betaY) / c :=
      eq_div_of_mul_eq hc.ne' (by linarith [(mul_eq_zero.mp h3).resolve_left hz.ne'])
    have hsum : y * f = u 2 * g := by
      have hm := congrArg (· * c) (show gamma * y * (b - 1) - betaY * y * u 3 =
        u 2 * (betaV * u 3 + delta) by linarith)
      rw [hz_eq] at hm; rw [hf', hg']; field_simp [hc.ne'] at hm; linarith
    have hg_pos : 0 < g := eps1G_pos_of_nonneg hrho hbetaY hdelta hbetaV hc hy.le
    have hf_pos : 0 < f := (mul_pos_iff_of_pos_left hy).mp (hsum ▸ mul_pos hv hg_pos)
    have hb_gt : 1 < b := by
      have hy0 : 0 ≤ y * betaY * (rho * betaY) := by positivity
      have hsub_pos : 0 < c * gamma * (b - 1) := by rw [hf'] at hf_pos; linarith
      linarith [pos_of_mul_pos_right hsub_pos (mul_pos hc hgamma).le]
    have hy_lt : y < eps1YBound rho betaY gamma b c := by
      rw [eps1YBound_def, lt_div_iff₀ (by positivity)]; rw [hf'] at hf_pos; linarith
    have hv_eq : u 2 = y * f / g := eq_div_of_mul_eq hg_pos.ne' hsum.symm
    have hxv : beta * u 0 * u 2 = y * h := by
      rw [show beta * u 0 * u 2 = gamma * y + betaY * y * u 3 by linarith, hz_eq, hh']
      field_simp [hc.ne']; ring
    have hx_eq : u 0 = h * g / (beta * f) := by
      have hm : beta * u 0 * (y * f) = y * (h * g) := by
        linear_combination g * hxv + beta * u 0 * hsum
      field_simp [(by positivity : beta * f ≠ 0)]
      exact mul_left_cancel₀ hy.ne' (by linear_combination hm)
    have hu_eq : u = eps1EquilibriumOfY beta rho betaY gamma b delta betaV c y := by
      rw [eps1EquilibriumOfY_def]; ext i; fin_cases i <;> simp [hx_eq, hv_eq, hz_eq, f, g, h, y]
    have hQ0 : eps1Q lam K beta rho betaY gamma b delta betaV c y = 0 := by
      have h0d := mul_left_cancel₀ hx.ne' (by linear_combination h0 :
        u 0 * (lam * (1 - (u 0 + y) / K) - beta * u 2) = u 0 * 0)
      rw [hx_eq, hv_eq] at h0d; rw [eps1Q_apply]
      have hclr : lam * f * g * (1 - y / K) - lam * h * g ^ 2 / (beta * K) -
          beta * y * f ^ 2 = (f * g) * (lam * (1 - (h * g / (beta * f) + y) / K) -
            beta * (y * f / g)) := by field_simp [hK.ne', hbeta.ne', hf_pos.ne', hg_pos.ne']; ring
      rw [hclr, h0d, mul_zero]
    exact ⟨hb_gt, ⟨hy, hy_lt⟩, hQ0, hu_eq⟩
  · rintro ⟨_, hy_mem, hQ0, hu_eq⟩; have hy := hy_mem.1
    have hf0 : f ≠ 0 := (eps1F_pos_of_mem_Ioo hrho hbetaY hy_mem).ne'
    have hg0 : g ≠ 0 := (eps1G_pos_of_nonneg hrho hbetaY hdelta hbetaV hc hy.le).ne'
    refine ⟨?_, ?_⟩
    · have hh_pos := eps1H_pos_of_nonneg hrho hbetaY hgamma hc hy.le
      have hf_pos := eps1F_pos_of_mem_Ioo hrho hbetaY hy_mem
      have hg_pos := eps1G_pos_of_nonneg hrho hbetaY hdelta hbetaV hc hy.le
      rw [mem_posOrthant4_iff, hu_eq, eps1EquilibriumOfY_def]
      intro i; fin_cases i <;> dsimp <;> positivity
    · have hu0' : u 0 = h * g / (beta * f) := by rw [hu_eq, eps1EquilibriumOfY_apply_zero]
      have hu1' : u 1 = y := by rw [hu_eq, eps1EquilibriumOfY_apply_one]
      have hu2' : u 2 = y * f / g := by rw [hu_eq, eps1EquilibriumOfY_apply_two]
      have hu3' : u 3 = y * (rho * betaY) / c := by rw [hu_eq, eps1EquilibriumOfY_apply_three]
      have hQ0' : lam * f * g * (1 - y / K) - lam * h * g ^ 2 / (beta * K) -
          beta * y * f ^ 2 = 0 := by simpa [eps1Q_apply, f, g, h] using hQ0
      ext i; fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, viroField_apply_zero, hu0', hu1', hu2',
          Pi.zero_apply]
        have hfac : lam * (h * g / (beta * f)) * (1 - (h * g / (beta * f) + y) / K) -
            beta * (h * g / (beta * f)) * (y * f / g) = (h / (beta * f ^ 2)) *
              (lam * f * g * (1 - y / K) - lam * h * g ^ 2 / (beta * K) -
                beta * y * f ^ 2) := by field_simp [hK.ne', hbeta.ne', hf0, hg0]; ring
        rw [hfac, hQ0', mul_zero]
      · simp only [Fin.mk_one, Fin.isValue, viroField_apply_one, hu0', hu1', hu2', hu3',
          Pi.zero_apply]
        rw [← sub_eq_zero]; field_simp [hbeta.ne', hf0, hg0, hc.ne']
        rw [hh']; field_simp [hc.ne']; ring
      · simp only [Fin.reduceFinMk, Fin.isValue, viroField_apply_two, hu0', hu1', hu2', hu3',
          Pi.zero_apply]
        rw [← sub_eq_zero]; field_simp [hbeta.ne', hf0, hg0, hc.ne']
        rw [hf', hg', hh']; field_simp [hc.ne']; ring
      · simp only [Fin.reduceFinMk, Fin.isValue, viroField_apply_three, hu1', hu3',
          pow_one, Pi.zero_apply]
        field_simp [hc.ne']; ring

/-- Evaluation of `Q` at `y = 0` equals `a_0`. -/
theorem eps1Q_eval_zero {lam K beta rho betaY gamma b delta betaV c : ℝ}
    (hK : K ≠ 0) (hbeta : beta ≠ 0) (hc : c ≠ 0) :
    eps1Q lam K beta rho betaY gamma b delta betaV c 0 = eps1A0 lam K beta gamma b delta c := by
  rw [eps1Q_eq_cubic hK hbeta hc]; ring

/-- Exact formula for `Q(y_b)`. -/
theorem eps1Q_eval_yBound_eq {lam K beta rho betaY gamma b delta betaV c : ℝ}
    (hrho : rho ≠ 0) (hbetaY : betaY ≠ 0) (hc : c ≠ 0) :
    eps1Q lam K beta rho betaY gamma b delta betaV c (eps1YBound rho betaY gamma b c) =
      -(lam * (gamma * b) *
        eps1G rho betaY delta betaV c (eps1YBound rho betaY gamma b c) ^ 2 / (beta * K)) := by
  have hf : eps1F rho betaY gamma b c (eps1YBound rho betaY gamma b c) = 0 := by
    rw [eps1F_apply, eps1YBound_def]; field_simp [hrho, hbetaY]; ring
  have hh : eps1H rho betaY gamma c (eps1YBound rho betaY gamma b c) = gamma * b := by
    rw [eps1H_apply, eps1YBound_def]; field_simp [hrho, hbetaY, hc]; ring
  rw [eps1Q_apply, hf, hh]; ring

/-- `Q(y_b) < 0` whenever `b > 1` and parameters are positive (`0 ≤ β_v`). -/
theorem eps1Q_eval_yBound_neg {lam K beta rho betaY gamma b delta betaV c : ℝ}
    (hlam : 0 < lam) (hK : 0 < K) (hbeta : 0 < beta) (hrho : 0 < rho) (hbetaY : 0 < betaY)
    (hgamma : 0 < gamma) (hdelta : 0 < delta) (hbetaV : 0 ≤ betaV) (hc : 0 < c) (hb : 1 < b) :
    eps1Q lam K beta rho betaY gamma b delta betaV c (eps1YBound rho betaY gamma b c) < 0 := by
  rw [eps1Q_eval_yBound_eq hrho.ne' hbetaY.ne' hc.ne']
  have hyb : 0 < eps1YBound rho betaY gamma b c := by
    rw [eps1YBound_def]; have : 0 < b - 1 := sub_pos.mpr hb; positivity
  have hg := eps1G_pos_of_nonneg hrho hbetaY hdelta hbetaV hc hyb.le
  have hb_pos := zero_lt_one.trans hb
  have hnum : 0 < lam * (gamma * b) *
      eps1G rho betaY delta betaV c (eps1YBound rho betaY gamma b c) ^ 2 / (beta * K) := by
    positivity
  linarith

private noncomputable def eps1QPoly (lam K beta rho betaY gamma b delta betaV c : ℝ) : ℝ[X] :=
  (⟨eps1A3 lam K beta rho betaY betaV c, eps1A2 lam K beta rho betaY gamma b delta betaV c,
    eps1A1 lam K beta rho betaY gamma b delta betaV c,
    eps1A0 lam K beta gamma b delta c⟩ : Cubic ℝ).toPoly

private lemma eps1QPoly_eval {lam K beta rho betaY gamma b delta betaV c : ℝ}
    (hK : K ≠ 0) (hbeta : beta ≠ 0) (hc : c ≠ 0) (y : ℝ) :
    (eps1QPoly lam K beta rho betaY gamma b delta betaV c).eval y =
      eps1Q lam K beta rho betaY gamma b delta betaV c y := by
  rw [eps1QPoly, Cubic.eval_toPoly, eps1Q_eq_cubic hK hbeta hc]

/-- **Theorem (At most three interior equilibria)**: for `eps = 1`, the set of strictly positive
equilibria in `posOrthant4` is finite and has cardinality at most `3`. -/
theorem eps1_at_most_three_interior_equilibria {lam K beta rho betaY gamma b delta betaV c : ℝ}
    (hlam : 0 < lam) (hK : 0 < K) (hbeta : 0 < beta) (hrho : 0 < rho) (hbetaY : 0 < betaY)
    (hgamma : 0 < gamma) (hdelta : 0 < delta) (hbetaV : 0 ≤ betaV) (hc : 0 < c) :
    let S : Set (Fin 4 → ℝ) :=
      {u ∈ posOrthant4 | viroField lam K beta rho betaY gamma b delta betaV c 1 u = 0}
    S.Finite ∧ S.ncard ≤ 3 ∧
      ∃ F : Finset (Fin 4 → ℝ), F.card ≤ 3 ∧ ∀ u, u ∈ F ↔ u ∈ S := by
  intro S; classical
  by_cases hb : 1 < b
  · have hQ_yb := eps1Q_eval_yBound_neg hlam hK hbeta hrho hbetaY hgamma hdelta hbetaV hc hb
    set P : ℝ[X] := eps1QPoly lam K beta rho betaY gamma b delta betaV c
    have hP_ne : P ≠ 0 := fun h0 ↦ by
      have hev := congrArg (Polynomial.eval (eps1YBound rho betaY gamma b c)) h0
      rw [eval_zero, eps1QPoly_eval hK.ne' hbeta.ne' hc.ne'] at hev; linarith
    have hP_deg : P.natDegree ≤ 3 := by dsimp [P, eps1QPoly, Cubic.toPoly]; compute_degree!
    let R := P.roots.toFinset.filter (fun y ↦ 0 < y ∧ y < eps1YBound rho betaY gamma b c)
    let F := R.image (eps1EquilibriumOfY beta rho betaY gamma b delta betaV c)
    have hF_card : F.card ≤ 3 := Finset.card_image_le.trans <|
      (Finset.card_filter_le _ _).trans <| (Multiset.toFinset_card_le _).trans <|
      (Polynomial.card_roots' P).trans hP_deg
    have hF_mem : ∀ u, u ∈ F ↔ u ∈ S := fun u ↦ by
      rw [Finset.mem_image]; constructor
      · rintro ⟨y, hyR, rfl⟩
        have hQy : eps1Q lam K beta rho betaY gamma b delta betaV c y = 0 := by
          rw [← eps1QPoly_eval hK.ne' hbeta.ne' hc.ne']
          exact (Polynomial.mem_roots hP_ne).mp
            (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hyR).1)
        exact (eps1_interior_equilibrium_iff hlam hK hbeta hrho hbetaY hgamma hdelta
          hbetaV hc _).mpr ⟨hb, by simpa using (Finset.mem_filter.mp hyR).2, hQy, rfl⟩
      · intro huS
        obtain ⟨_, hy_Ioo, hQy, hu_eq⟩ := (eps1_interior_equilibrium_iff hlam hK hbeta hrho
          hbetaY hgamma hdelta hbetaV hc u).mp huS
        refine ⟨u 1, Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ?_, hy_Ioo⟩, hu_eq.symm⟩
        rw [Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def,
          eps1QPoly_eval hK.ne' hbeta.ne' hc.ne']; exact hQy
    have hS_eq : S = (F : Set (Fin 4 → ℝ)) := by ext u; exact (hF_mem u).symm
    exact ⟨hS_eq ▸ F.finite_toSet, by rw [hS_eq, Set.ncard_coe_finset]; exact hF_card,
      F, hF_card, hF_mem⟩
  · have hS_empty : S = ∅ := by
      ext u; simp only [Set.mem_empty_iff_false, iff_false]; intro huS
      exact hb ((eps1_interior_equilibrium_iff hlam hK hbeta hrho hbetaY hgamma hdelta hbetaV
        hc u).mp huS).1
    exact ⟨hS_empty ▸ Set.finite_empty, by simp [hS_empty],
      ∅, by simp, fun _ ↦ by simp [hS_empty]⟩

/-! ### 3. Remark on `R_0 ≤ 1` and Limiting Cubic at `K = ∞` -/

/-- **Nonexistence of interior equilibria for `R_0 ≤ 1`**: whenever `basicReprNumber ≤ 1`,
there are no equilibria of `viroField ... 1` in `posOrthant4`, and `a_0 ≤ 0`. -/
theorem eps1_no_interior_equilibrium_of_R0_le_one
    {lam K beta rho betaY gamma b delta betaV c : ℝ}
    (hlam : 0 < lam) (hK : 0 < K) (hbeta : 0 < beta) (hbetaY : 0 < betaY)
    (hgamma : 0 < gamma) (hdelta : 0 < delta) (hbetaV : 0 ≤ betaV) (hc : 0 < c)
    (hR0 : basicReprNumber K beta b delta ≤ 1) :
    (∀ u ∈ posOrthant4, viroField lam K beta rho betaY gamma b delta betaV c 1 u ≠ 0) ∧
      eps1A0 lam K beta gamma b delta c ≤ 0 := by
  have hden : 0 < beta * K + delta := by positivity
  have hsub := sub_nonpos.mpr hR0; rw [basicReprNumber_sub_one_eq hden.ne'] at hsub
  have hnum_le : K * beta * (b - 1) - delta ≤ 0 :=
    (div_nonpos_iff.mp hsub).elim (fun h ↦ absurd h.2 (not_le_of_gt hden)) (·.1)
  have hA0_pre : 0 ≤ lam * c ^ 2 * gamma * delta / (beta * K) := by positivity
  refine ⟨fun u hu hfield ↦ ?_, by
    rw [eps1A0_def]; exact mul_nonpos_of_nonneg_of_nonpos hA0_pre (by linarith only [hnum_le])⟩
  rw [mem_posOrthant4_iff] at hu
  have hx := hu 0; have hy := hu 1; have hv := hu 2; have hz := hu 3
  have h0 := congrFun hfield 0; simp only [viroField_apply_zero, Pi.zero_apply] at h0
  have h1 := congrFun hfield 1; simp only [viroField_apply_one, Pi.zero_apply] at h1
  have h2 := congrFun hfield 2; simp only [viroField_apply_two, Pi.zero_apply] at h2
  have h0_div := mul_left_cancel₀ hx.ne' (by linear_combination h0 :
    u 0 * (lam * (1 - (u 0 + u 1) / K) - beta * u 2) = u 0 * 0)
  have hx_lt_K : u 0 < K := by
    have h1_lt : 0 < 1 - (u 0 + u 1) / K := (mul_pos_iff_of_pos_left hlam).mp
      (by linarith only [h0_div, show 0 < beta * u 2 by positivity])
    linarith only [(div_lt_one hK).mp (by linarith only [h1_lt] : (u 0 + u 1) / K < 1), hy]
  have hbxv_gt : gamma * u 1 < beta * u 0 * u 2 := by
    linarith only [h1, show 0 < betaY * u 1 * u 3 by positivity]
  have hdv_lt : delta * u 2 < gamma * u 1 * (b - 1) := by
    linarith only [h1, h2, show 0 < betaY * u 1 * u 3 by positivity,
      show 0 ≤ betaV * u 2 * u 3 by positivity]
  have hb_gt : 1 < b := by
    linarith only [(mul_pos_iff_of_pos_left (mul_pos hgamma hy)).mp
      (lt_trans (mul_pos hdelta hv) hdv_lt)]
  have hchain : gamma * u 1 * delta < gamma * u 1 * (beta * u 0 * (b - 1)) := by
    linarith only [mul_lt_mul_of_pos_right hbxv_gt hdelta,
      mul_lt_mul_of_pos_left hdv_lt (mul_pos hbeta hx)]
  have hdelta_lt := lt_of_mul_lt_mul_left hchain (mul_pos hgamma hy).le
  have hbx_lt :=
    mul_lt_mul_of_pos_right (by nlinarith : beta * u 0 < K * beta) (sub_pos.mpr hb_gt)
  linarith only [hdelta_lt, hbx_lt, hnum_le]

/-- Limiting cubic polynomial `Q_∞(y)` obtained by dropping `1 / K` terms as `K → ∞`. -/
noncomputable def eps1QInf (lam beta rho betaY gamma b delta betaV c y : ℝ) : ℝ :=
  eps1F rho betaY gamma b c y *
    (lam * eps1G rho betaY delta betaV c y - beta * y * eps1F rho betaY gamma b c y)

theorem eps1QInf_def (lam beta rho betaY gamma b delta betaV c : ℝ) :
    eps1QInf lam beta rho betaY gamma b delta betaV c = fun y ↦ eps1F rho betaY gamma b c y *
      (lam * eps1G rho betaY delta betaV c y - beta * y * eps1F rho betaY gamma b c y) := by rfl

theorem eps1QInf_apply (lam beta rho betaY gamma b delta betaV c y : ℝ) :
    eps1QInf lam beta rho betaY gamma b delta betaV c y = eps1F rho betaY gamma b c y *
      (lam * eps1G rho betaY delta betaV c y - beta * y * eps1F rho betaY gamma b c y) := by rfl

/-- Pointwise convergence of `Q(y)` to `Q_∞(y)` as `K → +∞`. -/
theorem eps1Q_tendsto_eps1QInf (lam beta rho betaY gamma b delta betaV c y : ℝ) :
    Tendsto (fun K ↦ eps1Q lam K beta rho betaY gamma b delta betaV c y) atTop
      (𝓝 (eps1QInf lam beta rho betaY gamma b delta betaV c y)) := by
  have heq : ∀ K : ℝ, eps1Q lam K beta rho betaY gamma b delta betaV c y =
      eps1QInf lam beta rho betaY gamma b delta betaV c y -
        (lam * eps1F rho betaY gamma b c y * eps1G rho betaY delta betaV c y * y +
          lam * eps1H rho betaY gamma c y * eps1G rho betaY delta betaV c y ^ 2 / beta) / K := by
    intro K; rw [eps1Q_apply, eps1QInf_apply]; ring
  simp_rw [heq]
  simpa only [sub_zero, id_eq] using
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop (tendsto_id (α := ℝ)))

/-- Exact factorization of the limiting `K = ∞` cubic into `(y_b - y)` and an explicit quadratic
polynomial. -/
theorem eps1_infK_Q_factors {lam beta rho betaY gamma b delta betaV c : ℝ}
    (hrho : rho ≠ 0) (hbetaY : betaY ≠ 0) (y : ℝ) :
    eps1QInf lam beta rho betaY gamma b delta betaV c y =
      (eps1YBound rho betaY gamma b c - y) * ((betaY * (rho * betaY)) *
        (beta * betaY * (rho * betaY) * y ^ 2 +
          (lam * betaV * (rho * betaY) - beta * c * gamma * (b - 1)) * y + lam * delta * c)) := by
  rw [eps1QInf_apply, eps1F_apply, eps1G_apply, eps1YBound_def]; field_simp [hrho, hbetaY]; ring

/-! ### 4. Existence and Discriminant Regimes for `R_0 > 1` -/

private lemma one_lt_b_of_one_lt_R0 {K beta b delta : ℝ}
    (hK : 0 < K) (hbeta : 0 < beta) (hdelta : 0 < delta)
    (hR0 : 1 < basicReprNumber K beta b delta) : 1 < b :=
  (one_lt_bCrit hK hbeta hdelta).trans ((one_lt_basicReprNumber_iff hK hbeta hdelta).mp hR0)

private lemma eps1A0_pos_of_one_lt_R0 {lam K beta gamma b delta c : ℝ}
    (hlam : 0 < lam) (hK : 0 < K) (hbeta : 0 < beta) (hgamma : 0 < gamma)
    (hdelta : 0 < delta) (hc : 0 < c) (hR0 : 1 < basicReprNumber K beta b delta) :
    0 < eps1A0 lam K beta gamma b delta c := by
  have hden : 0 < beta * K + delta := by positivity
  have hsub : 0 < basicReprNumber K beta b delta - 1 := sub_pos.mpr hR0
  rw [basicReprNumber_sub_one_eq hden.ne'] at hsub
  have hnum : 0 < K * beta * (b - 1) - delta :=
    (div_pos_iff.mp hsub).elim (·.1) fun h ↦ absurd h.2 (not_lt.mpr hden.le)
  rw [eps1A0_def]; exact mul_pos (by positivity) (by linarith)

theorem continuous_eps1Q {lam K beta rho betaY gamma b delta betaV c : ℝ}
    (hK : K ≠ 0) (hbeta : beta ≠ 0) (hc : c ≠ 0) :
    Continuous (eps1Q lam K beta rho betaY gamma b delta betaV c) := by
  have heq : eps1Q lam K beta rho betaY gamma b delta betaV c = fun y ↦
      eps1A3 lam K beta rho betaY betaV c * y ^ 3 +
        eps1A2 lam K beta rho betaY gamma b delta betaV c * y ^ 2 +
        eps1A1 lam K beta rho betaY gamma b delta betaV c * y +
        eps1A0 lam K beta gamma b delta c := funext (eps1Q_eq_cubic hK hbeta hc)
  rw [heq]; fun_prop

/-- **Existence of an interior equilibrium when `R_0 > 1`**. -/
theorem eps1_exists_interior_equilibrium_of_one_lt_R0
    {lam K beta rho betaY gamma b delta betaV c : ℝ}
    (hlam : 0 < lam) (hK : 0 < K) (hbeta : 0 < beta) (hrho : 0 < rho) (hbetaY : 0 < betaY)
    (hgamma : 0 < gamma) (hdelta : 0 < delta) (hbetaV : 0 ≤ betaV) (hc : 0 < c)
    (hR0 : 1 < basicReprNumber K beta b delta) :
    ∃ u ∈ posOrthant4, viroField lam K beta rho betaY gamma b delta betaV c 1 u = 0 := by
  have hb := one_lt_b_of_one_lt_R0 hK hbeta hdelta hR0; set yb := eps1YBound rho betaY gamma b c
  have hyb_pos : 0 < yb := by
    dsimp only [yb]; rw [eps1YBound_def]; have : 0 < b - 1 := sub_pos.mpr hb; positivity
  have hQ0_pos : 0 < eps1Q lam K beta rho betaY gamma b delta betaV c 0 := by
    rw [eps1Q_eval_zero hK.ne' hbeta.ne' hc.ne']
    exact eps1A0_pos_of_one_lt_R0 hlam hK hbeta hgamma hdelta hc hR0
  have hQyb_neg := eps1Q_eval_yBound_neg hlam hK hbeta hrho hbetaY hgamma hdelta hbetaV hc hb
  obtain ⟨y, hy_Icc, hy_root⟩ := intermediate_value_Icc' hyb_pos.le
    (continuous_eps1Q hK.ne' hbeta.ne' hc.ne').continuousOn ⟨hQyb_neg.le, hQ0_pos.le⟩
  have hy_Ioo : y ∈ Ioo 0 yb := ⟨lt_of_le_of_ne hy_Icc.1 (fun h ↦ by subst h; linarith),
    lt_of_le_of_ne hy_Icc.2 (fun h ↦ by subst h; linarith)⟩
  exact ⟨eps1EquilibriumOfY beta rho betaY gamma b delta betaV c y,
    (eps1_interior_equilibrium_iff hlam hK hbeta hrho hbetaY hgamma hdelta hbetaV hc _).mpr
      ⟨hb, by simpa using hy_Ioo, hy_root, rfl⟩⟩

private lemma cubic_eq_prod_of_three_roots {a3 a2 a1 a0 r1 r2 r3 : ℝ}
    (hr12 : r1 ≠ r2) (hr13 : r1 ≠ r3) (hr23 : r2 ≠ r3)
    (h1 : a3 * r1 ^ 3 + a2 * r1 ^ 2 + a1 * r1 + a0 = 0)
    (h2 : a3 * r2 ^ 3 + a2 * r2 ^ 2 + a1 * r2 + a0 = 0)
    (h3 : a3 * r3 ^ 3 + a2 * r3 ^ 2 + a1 * r3 + a0 = 0) (y : ℝ) :
    a3 * y ^ 3 + a2 * y ^ 2 + a1 * y + a0 = a3 * (y - r1) * (y - r2) * (y - r3) := by
  let D : ℝ[X] := C (a2 + a3 * (r1 + r2 + r3)) * X ^ 2 +
    C (a1 - a3 * (r1 * r2 + r1 * r3 + r2 * r3)) * X + C (a0 + a3 * (r1 * r2 * r3))
  have hD_deg : D.natDegree < 3 := by dsimp [D]; compute_degree!
  have hS_card : ({r1, r2, r3} : Finset ℝ).card = 3 := by simp [hr12, hr13, hr23]
  have hD0 := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' D {r1, r2, r3}
    (fun r hr ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      simp only [D, eval_add, eval_mul, eval_pow, eval_X, eval_C]
      rcases hr with rfl | rfl | rfl <;>
        [linear_combination h1; linear_combination h2; linear_combination h3]) (by omega)
  have hev := congrArg (Polynomial.eval y) hD0
  simp only [D, eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_zero] at hev
  linear_combination hev

/-- **Uniqueness of the interior equilibrium when `R_0 > 1` and `a_3 > 0`**: there is a unique
equilibrium in `posOrthant4`, and `Q` has a root in `(y_b, +∞)`. -/
theorem eps1_unique_interior_equilibrium_of_a3_pos
    {lam K beta rho betaY gamma b delta betaV c : ℝ}
    (hlam : 0 < lam) (hK : 0 < K) (hbeta : 0 < beta) (hrho : 0 < rho) (hbetaY : 0 < betaY)
    (hgamma : 0 < gamma) (hdelta : 0 < delta) (hbetaV : 0 ≤ betaV) (hc : 0 < c)
    (hR0 : 1 < basicReprNumber K beta b delta)
    (ha3 : 0 < eps1A3 lam K beta rho betaY betaV c) :
    (∃! u, u ∈ posOrthant4 ∧ viroField lam K beta rho betaY gamma b delta betaV c 1 u = 0) ∧
      ∃ y ∈ Ioi (eps1YBound rho betaY gamma b c),
        eps1Q lam K beta rho betaY gamma b delta betaV c y = 0 := by
  have hb := one_lt_b_of_one_lt_R0 hK hbeta hdelta hR0; set yb := eps1YBound rho betaY gamma b c
  have hQyb_neg := eps1Q_eval_yBound_neg hlam hK hbeta hrho hbetaY hgamma hdelta hbetaV hc hb
  set a3 := eps1A3 lam K beta rho betaY betaV c
  set a2 := eps1A2 lam K beta rho betaY gamma b delta betaV c
  set a1 := eps1A1 lam K beta rho betaY gamma b delta betaV c
  set a0 := eps1A0 lam K beta gamma b delta c
  have ha0 : 0 < a0 := eps1A0_pos_of_one_lt_R0 hlam hK hbeta hgamma hdelta hc hR0
  have hQ_eq := eps1Q_eq_cubic (lam := lam) (K := K) (beta := beta) (rho := rho) (betaY := betaY)
    (gamma := gamma) (b := b) (delta := delta) (betaV := betaV) (c := c) hK.ne' hbeta.ne' hc.ne'
  have hev : ∀ᶠ y : ℝ in atTop, y ^ 3 * (a3 + a2 / y + a1 / y ^ 2 + a0 / y ^ 3) =
      eps1Q lam K beta rho betaY gamma b delta betaV c y := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    rw [hQ_eq y]; field_simp [hy.ne']; ring
  have hten : Tendsto (eps1Q lam K beta rho betaY gamma b delta betaV c) atTop atTop :=
    Tendsto.congr' hev ((tendsto_pow_atTop (by decide : 3 ≠ 0)).atTop_mul_pos ha3 <| by
      simpa using ((tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
        (tendsto_id (α := ℝ)))).add (tendsto_const_nhds.div_atTop
        (tendsto_pow_atTop (by decide : 2 ≠ 0)))).add
        (tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide : 3 ≠ 0))))
  obtain ⟨M, hQM, hM_gt⟩ := ((hten.eventually_gt_atTop 0).and (eventually_gt_atTop yb)).exists
  obtain ⟨r3, hr3_Icc, hr3_root⟩ := intermediate_value_Icc hM_gt.le
    (continuous_eps1Q hK.ne' hbeta.ne' hc.ne').continuousOn ⟨hQyb_neg.le, hQM.le⟩
  have hr3_Ioi : r3 ∈ Ioi yb := lt_of_le_of_ne hr3_Icc.1 (fun h ↦ by subst h; linarith)
  refine ⟨?_, r3, hr3_Ioi, hr3_root⟩
  obtain ⟨u₀, hu₀_pos, hu₀_field⟩ := eps1_exists_interior_equilibrium_of_one_lt_R0 hlam hK hbeta
    hrho hbetaY hgamma hdelta hbetaV hc hR0
  refine ⟨u₀, ⟨hu₀_pos, hu₀_field⟩, fun u₁ ⟨hu₁_pos, hu₁_field⟩ ↦ ?_⟩
  obtain ⟨_, hy0, _, hu0_eq⟩ := (eps1_interior_equilibrium_iff hlam hK hbeta hrho hbetaY hgamma
    hdelta hbetaV hc u₀).mp ⟨hu₀_pos, hu₀_field⟩
  obtain ⟨_, hy1, _, hu1_eq⟩ := (eps1_interior_equilibrium_iff hlam hK hbeta hrho hbetaY hgamma
    hdelta hbetaV hc u₁).mp ⟨hu₁_pos, hu₁_field⟩
  have hy_eq : u₁ 1 = u₀ 1 := by
    by_contra hne
    have hfac := cubic_eq_prod_of_three_roots hne (ne_of_lt (hy1.2.trans hr3_Ioi))
      (ne_of_lt (hy0.2.trans hr3_Ioi)) (by rwa [← hQ_eq]) (by rwa [← hQ_eq]) (by rwa [← hQ_eq]) 0
    have := mul_pos ha3 (mul_pos (mul_pos hy1.1 hy0.1) ((hy0.1.trans hy0.2).trans hr3_Ioi))
    linarith [hfac, ha0]
  rw [hu1_eq, hu0_eq, hy_eq]

private lemma cubic_discr_nonneg_of_two_roots {P : Cubic ℝ} (ha : P.a ≠ 0) {r1 r2 : ℝ}
    (hne : r1 ≠ r2) (h1 : P.toPoly.eval r1 = 0) (h2 : P.toPoly.eval r2 = 0) : 0 ≤ P.discr := by
  obtain ⟨r3, hb⟩ : ∃ r3, P.b + P.a * (r1 + r2 + r3) = 0 :=
    ⟨-P.b / P.a - r1 - r2, by field_simp [ha]; ring⟩
  rw [Cubic.eval_toPoly] at h1 h2
  have hD1 : (P.c - P.a * (r1 * r2 + r1 * r3 + r2 * r3)) * r1 +
      (P.d + P.a * (r1 * r2 * r3)) = 0 := by linear_combination h1 - r1 ^ 2 * hb
  have hD2 : (P.c - P.a * (r1 * r2 + r1 * r3 + r2 * r3)) * r2 +
      (P.d + P.a * (r1 * r2 * r3)) = 0 := by linear_combination h2 - r2 ^ 2 * hb
  have hu : P.c - P.a * (r1 * r2 + r1 * r3 + r2 * r3) = 0 :=
    (mul_eq_zero.mp (by linear_combination hD1 - hD2 : (r1 - r2) * _ = 0)).resolve_left
      (sub_ne_zero.mpr hne)
  rw [show P.discr = (P.a ^ 2 * (r1 - r2) * (r1 - r3) * (r2 - r3)) ^ 2 by
    rw [Cubic.discr, show P.b = -P.a * (r1 + r2 + r3) by linarith,
      show P.c = P.a * (r1 * r2 + r1 * r3 + r2 * r3) by linear_combination hu,
      show P.d = -P.a * (r1 * r2 * r3) by linear_combination hD1 - r1 * hu]; ring]
  exact sq_nonneg _

/-- **Discriminant classification for `a_3 < 0` and `R_0 > 1`**: the number of interior
equilibria is `1` when `discr < 0`, `1` or `2` when `discr = 0`, and `1` or `3` when
`discr > 0`. -/
theorem eps1_a3_neg_discriminant_cases {lam K beta rho betaY gamma b delta betaV c : ℝ}
    (hlam : 0 < lam) (hK : 0 < K) (hbeta : 0 < beta) (hrho : 0 < rho) (hbetaY : 0 < betaY)
    (hgamma : 0 < gamma) (hdelta : 0 < delta) (hbetaV : 0 ≤ betaV) (hc : 0 < c)
    (hR0 : 1 < basicReprNumber K beta b delta)
    (ha3 : eps1A3 lam K beta rho betaY betaV c < 0) :
    let S : Set (Fin 4 → ℝ) :=
      {u ∈ posOrthant4 | viroField lam K beta rho betaY gamma b delta betaV c 1 u = 0}
    let D : ℝ := eps1Discr (eps1A3 lam K beta rho betaY betaV c)
      (eps1A2 lam K beta rho betaY gamma b delta betaV c)
      (eps1A1 lam K beta rho betaY gamma b delta betaV c)
      (eps1A0 lam K beta gamma b delta c)
    (D < 0 → S.ncard = 1 ∧ ∃! u, u ∈ S) ∧
    (D = 0 → S.ncard = 1 ∨ S.ncard = 2) ∧
    (0 < D → S.ncard = 1 ∨ S.ncard = 3) := by
  intro S D; classical
  have hb := one_lt_b_of_one_lt_R0 hK hbeta hdelta hR0; set yb := eps1YBound rho betaY gamma b c
  have hyb_pos : 0 < yb := by
    dsimp only [yb]; rw [eps1YBound_def]; have : 0 < b - 1 := sub_pos.mpr hb; positivity
  let P : Cubic ℝ := ⟨-eps1A3 lam K beta rho betaY betaV c,
    -eps1A2 lam K beta rho betaY gamma b delta betaV c,
    -eps1A1 lam K beta rho betaY gamma b delta betaV c, -eps1A0 lam K beta gamma b delta c⟩
  have hPa : 0 < P.a := neg_pos.mpr ha3
  have hP_eval : ∀ y, P.toPoly.eval y = -eps1Q lam K beta rho betaY gamma b delta betaV c y :=
    fun y ↦ by rw [Cubic.eval_toPoly, eps1Q_eq_cubic hK.ne' hbeta.ne' hc.ne']; dsimp [P]; ring
  have hP_discr : P.discr = D := by
    dsimp only [P]; rw [Cubic.discr_mk]; dsimp [D]; rw [eps1Discr_def]; ring
  have hP0_neg : P.toPoly.eval 0 < 0 := by
    rw [hP_eval, eps1Q_eval_zero hK.ne' hbeta.ne' hc.ne']
    linarith [eps1A0_pos_of_one_lt_R0 hlam hK hbeta hgamma hdelta hc hR0]
  have hPyb_pos : 0 < P.toPoly.eval yb := by
    rw [hP_eval]
    linarith [eps1Q_eval_yBound_neg hlam hK hbeta hrho hbetaY hgamma hdelta hbetaV hc hb]
  have hS_ne : S.Nonempty :=
    eps1_exists_interior_equilibrium_of_one_lt_R0 hlam hK hbeta hrho hbetaY hgamma hdelta hbetaV
      hc hR0
  obtain ⟨hS_fin, _, _⟩ :=
    eps1_at_most_three_interior_equilibria hlam hK hbeta hrho hbetaY hgamma hdelta hbetaV hc
  have hS_pos_card : 1 ≤ S.ncard := (Set.ncard_pos hS_fin).mpr hS_ne
  have hmem_S_iff : ∀ u, u ∈ S ↔ u 1 ∈ Ioo 0 yb ∧ P.toPoly.eval (u 1) = 0 ∧
      u = eps1EquilibriumOfY beta rho betaY gamma b delta betaV c (u 1) := fun u ↦ by
    dsimp only [S]; rw [Set.mem_ofPred_eq,
      eps1_interior_equilibrium_iff hlam hK hbeta hrho hbetaY hgamma hdelta hbetaV hc u]
    exact ⟨fun ⟨_, h1, h2, h3⟩ ↦ ⟨h1, by rw [hP_eval, h2, neg_zero], h3⟩,
      fun ⟨h1, h2, h3⟩ ↦ ⟨hb, h1, by rw [hP_eval, neg_eq_zero] at h2; exact h2, h3⟩⟩
  let e := eps1EquilibriumOfY beta rho betaY gamma b delta betaV c
  have hmake : ∀ r ∈ Ioo 0 yb, P.toPoly.eval r = 0 → e r ∈ S := fun r hr hp ↦
    (hmem_S_iff (e r)).mpr ⟨by simpa [e] using hr, by simpa [e] using hp, rfl⟩
  have huniq_card : (∀ u₁ u₂, u₁ ∈ S → u₂ ∈ S → u₁ = u₂) → S.ncard = 1 ∧ ∃! u, u ∈ S :=
    fun huniq ↦ by
      obtain ⟨u₀, hu₀⟩ := hS_ne
      have hS_eq : S = {u₀} := by ext u; exact ⟨fun hu ↦ huniq u u₀ hu hu₀, (· ▸ hu₀)⟩
      exact ⟨by rw [hS_eq, Set.ncard_singleton], u₀, hu₀, fun u hu ↦ huniq u u₀ hu hu₀⟩
  refine ⟨fun hD_neg ↦ huniq_card fun u₁ u₂ hu₁ hu₂ ↦ ?_, fun hD_zero ↦ ?_, fun hD_pos ↦ ?_⟩
  · obtain ⟨_, hp1, hueq1⟩ := (hmem_S_iff u₁).mp hu₁
    obtain ⟨_, hp2, hueq2⟩ := (hmem_S_iff u₂).mp hu₂
    have hy_eq : u₁ 1 = u₂ 1 := by
      by_contra hne; linarith [cubic_discr_nonneg_of_two_roots hPa.ne' hne hp1 hp2, hP_discr]
    rw [hueq1, hueq2, hy_eq]
  · have hP_discr0 : P.discr = 0 := hP_discr.trans hD_zero
    have hsyz := Cubic.twentySeven_mul_sq_mul_discr P; rw [hP_discr0, mul_zero] at hsyz
    by_cases hΔ₀ : P.deltaZero = 0
    · rw [hΔ₀, zero_pow (by decide : 3 ≠ 0), mul_zero, zero_sub] at hsyz
      have hPc : P.c = P.b ^ 2 / (3 * P.a) := by
        rw [Cubic.deltaZero_def] at hΔ₀; field_simp [hPa.ne']; linarith
      have hPd : P.d = P.b ^ 3 / (27 * P.a ^ 2) := by
        have h1 := sq_eq_zero_iff.mp (by linarith : P.deltaOne ^ 2 = 0)
        rw [Cubic.deltaOne_def, hPc] at h1; field_simp [hPa.ne'] at h1 ⊢; linarith
      have hcube : ∀ y, P.toPoly.eval y = P.a * (y + P.b / (3 * P.a)) ^ 3 := fun y ↦ by
        rw [Cubic.eval_toPoly, hPc, hPd]; field_simp [hPa.ne']; ring
      refine Or.inl (huniq_card fun u₁ u₂ hu₁ hu₂ ↦ ?_).1
      obtain ⟨_, hp1, hueq1⟩ := (hmem_S_iff u₁).mp hu₁
      obtain ⟨_, hp2, hueq2⟩ := (hmem_S_iff u₂).mp hu₂; rw [hcube] at hp1 hp2
      have hrt : ∀ {y}, P.a * (y + P.b / (3 * P.a)) ^ 3 = 0 → y + P.b / (3 * P.a) = 0 :=
        fun hp ↦ eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hp).resolve_left hPa.ne')
      rw [hueq1, hueq2, show u₁ 1 = u₂ 1 by linarith [hrt hp1, hrt hp2]]
    · have hP0_le : 0 ≤ P.discr := hP_discr0.symm.le
      have hΔ₀_pos : 0 < P.deltaZero :=
        lt_of_le_of_ne (Cubic.deltaZero_nonneg_of_discr_nonneg hP0_le) (Ne.symm hΔ₀)
      have hΔ₁_ne : P.deltaOne ≠ 0 := fun h0 ↦ by
        rw [h0, zero_pow two_ne_zero, sub_zero] at hsyz
        linarith [show 0 < 4 * P.deltaZero ^ 3 by positivity]
      have hS_sub : S ⊆ {e P.realRoot1, e P.realRoot3} := fun u hu ↦ by
        obtain ⟨_, hp, hueq⟩ := (hmem_S_iff u).mp hu
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        rcases (Cubic.eval_toPoly_eq_zero_iff hPa hP0_le hΔ₀_pos).mp hp with h | h | h
        · exact Or.inl (by rw [hueq, h])
        · rcases lt_or_gt_of_ne hΔ₁_ne with hneg | hpos
          · exact Or.inl (by
              rw [hueq, h, ← (Cubic.realRoot1_eq_and_lt_of_discr_eq_zero_of_deltaOne_neg
                hPa hP_discr0 hneg).1])
          · exact Or.inr (by
              rw [hueq, h, (Cubic.realRoot1_lt_and_eq_of_discr_eq_zero_of_deltaOne_pos
                hPa hP_discr0 hpos).2])
        · exact Or.inr (by rw [hueq, h])
      have hS_le2 : S.ncard ≤ 2 := (Set.ncard_le_ncard hS_sub (Set.toFinite _)).trans
        ((Set.ncard_insert_le _ _).trans (by simp [Set.ncard_singleton])); omega
  · have hP_discr_pos : 0 < P.discr := hP_discr ▸ hD_pos
    have hΔ₀_pos := Cubic.deltaZero_pos_of_discr_pos hPa.ne' hP_discr_pos
    have hr12 := Cubic.realRoot1_lt_realRoot2_of_discr_pos hPa hP_discr_pos
    have hr23 := Cubic.realRoot2_lt_realRoot3_of_discr_pos hPa hP_discr_pos
    have hinj : ∀ r s, e r = e s → r = s := fun r s h ↦ by simpa [e] using congrFun h 1
    have hsingle : ∀ r ∈ Ioo 0 yb, P.toPoly.eval r = 0 → (∀ u ∈ S, u 1 = r) → S.ncard = 1 :=
      fun r hr hp hsub ↦ by
        have hS_eq : S = {e r} := by
          ext u
          exact ⟨fun hu ↦ Set.mem_singleton_iff.mpr (by rw [((hmem_S_iff u).mp hu).2.2, hsub u hu]),
            (· ▸ hmake r hr hp)⟩
        rw [hS_eq, Set.ncard_singleton]
    rcases (Cubic.eval_toPoly_neg_iff hPa hP_discr_pos).mp hP0_neg with h0_lt | h0_Ioo <;>
      rcases (Cubic.eval_toPoly_pos_iff hPa hP_discr_pos).mp hPyb_pos with hyb_Ioo | hyb_gt
    · refine Or.inl (hsingle P.realRoot1 ⟨h0_lt, hyb_Ioo.1⟩
        (Cubic.eval_toPoly_realRoot1 hPa hP_discr_pos.le hΔ₀_pos) fun u hu ↦ by
          obtain ⟨hy, hp, _⟩ := (hmem_S_iff u).mp hu
          rcases (Cubic.eval_toPoly_eq_zero_iff hPa hP_discr_pos.le hΔ₀_pos).mp hp with
            h | h | h <;> first | exact h | (exfalso; linarith [hy.2, hyb_Ioo.2, hr23]))
    · have hS_eq : S = {e P.realRoot1, e P.realRoot2, e P.realRoot3} := by
        ext u; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        refine ⟨fun hu ↦ ?_, fun h ↦ ?_⟩
        · obtain ⟨_, hp, hueq⟩ := (hmem_S_iff u).mp hu
          rcases (Cubic.eval_toPoly_eq_zero_iff hPa hP_discr_pos.le hΔ₀_pos).mp hp with h | h | h
          · exact Or.inl (by rw [hueq, h])
          · exact Or.inr (Or.inl (by rw [hueq, h]))
          · exact Or.inr (Or.inr (by rw [hueq, h]))
        · rcases h with rfl | rfl | rfl
          · exact hmake _ ⟨h0_lt, (hr12.trans hr23).trans hyb_gt⟩
              (Cubic.eval_toPoly_realRoot1 hPa hP_discr_pos.le hΔ₀_pos)
          · exact hmake _ ⟨h0_lt.trans hr12, hr23.trans hyb_gt⟩
              (Cubic.eval_toPoly_realRoot2 hPa hP_discr_pos.le hΔ₀_pos)
          · exact hmake _ ⟨(h0_lt.trans hr12).trans hr23, hyb_gt⟩
              (Cubic.eval_toPoly_realRoot3 hPa hP_discr_pos.le hΔ₀_pos)
      rw [hS_eq, Set.ncard_insert_of_notMem
        (by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
          exact ⟨fun h ↦ hr12.ne (hinj _ _ h), fun h ↦ (hr12.trans hr23).ne (hinj _ _ h)⟩),
        Set.ncard_pair (fun h ↦ hr23.ne (hinj _ _ h))]; exact Or.inr rfl
    · exfalso; linarith [h0_Ioo.1, hyb_Ioo.2, hyb_pos]
    · refine Or.inl (hsingle P.realRoot3 ⟨h0_Ioo.2, hyb_gt⟩
        (Cubic.eval_toPoly_realRoot3 hPa hP_discr_pos.le hΔ₀_pos) fun u hu ↦ by
          obtain ⟨hy, hp, _⟩ := (hmem_S_iff u).mp hu
          rcases (Cubic.eval_toPoly_eq_zero_iff hPa hP_discr_pos.le hΔ₀_pos).mp hp with
            h | h | h <;> first | exact h | (exfalso; linarith [hy.1, hr12, h0_Ioo.1]))

/-- **Descartes sign-change constraint for three positive roots**: if `a_3 < 0` and `Q` has
three distinct roots in `(0, ∞)`, then `a_1 < 0` and `0 < a_2`. -/
theorem eps1_three_roots_sign_changes {lam K beta rho betaY gamma b delta betaV c : ℝ}
    (hK : K ≠ 0) (hbeta : beta ≠ 0) (hc : c ≠ 0)
    (ha3 : eps1A3 lam K beta rho betaY betaV c < 0)
    (hroots : ∃ y₁ y₂ y₃ : ℝ, 0 < y₁ ∧ y₁ < y₂ ∧ y₂ < y₃ ∧
      eps1Q lam K beta rho betaY gamma b delta betaV c y₁ = 0 ∧
      eps1Q lam K beta rho betaY gamma b delta betaV c y₂ = 0 ∧
      eps1Q lam K beta rho betaY gamma b delta betaV c y₃ = 0) :
    eps1A1 lam K beta rho betaY gamma b delta betaV c < 0 ∧
      0 < eps1A2 lam K beta rho betaY gamma b delta betaV c := by
  obtain ⟨y₁, y₂, y₃, hy₁, hy₁₂, hy₂₃, hQ1, hQ2, hQ3⟩ := hroots
  set a3 := eps1A3 lam K beta rho betaY betaV c
  set a2 := eps1A2 lam K beta rho betaY gamma b delta betaV c
  set a1 := eps1A1 lam K beta rho betaY gamma b delta betaV c
  have hQ_eq := eps1Q_eq_cubic (lam := lam) (K := K) (beta := beta) (rho := rho) (betaY := betaY)
    (gamma := gamma) (b := b) (delta := delta) (betaV := betaV) (c := c) hK hbeta hc
  have hfac := cubic_eq_prod_of_three_roots (a3 := a3) (a2 := a2) (a1 := a1)
    (a0 := eps1A0 lam K beta gamma b delta c) hy₁₂.ne (hy₁₂.trans hy₂₃).ne hy₂₃.ne
    (by linarith [hQ_eq y₁, hQ1]) (by linarith [hQ_eq y₂, hQ2]) (by linarith [hQ_eq y₃, hQ3])
  have ha2 : a2 = -a3 * (y₁ + y₂ + y₃) := by linear_combination (hfac 1 + hfac (-1)) / 2 - hfac 0
  have ha1 : a1 = a3 * (y₁ * y₂ + y₁ * y₃ + y₂ * y₃) := by
    linear_combination (hfac 1 - hfac (-1)) / 2
  have hy₂ : 0 < y₂ := hy₁.trans hy₁₂; have hy₃ : 0 < y₃ := hy₂.trans hy₂₃
  have hs1 : 0 < y₁ * y₂ + y₁ * y₃ + y₂ * y₃ := by positivity
  have hs2 : 0 < y₁ + y₂ + y₃ := by linarith
  exact ⟨by nlinarith, by nlinarith⟩

private lemma tendsto_laurent_atBot {c1 c0 cm1 : ℝ} (hc1 : c1 < 0) :
    Tendsto (fun x : ℝ ↦ c1 * x + c0 + cm1 / x) atTop atBot :=
  ((tendsto_id.const_mul_atTop_of_neg hc1).atBot_add tendsto_const_nhds).atBot_add
    (tendsto_const_nhds.div_atTop (tendsto_id (α := ℝ)))

private lemma tendsto_laurent_atTop {c1 c0 cm1 : ℝ} (hc1 : 0 < c1) :
    Tendsto (fun x : ℝ ↦ c1 * x + c0 + cm1 / x) atTop atTop :=
  ((tendsto_id.const_mul_atTop hc1).atTop_add tendsto_const_nhds).atTop_add
    (tendsto_const_nhds.div_atTop (tendsto_id (α := ℝ)))

/-- **Large-`β` asymptotic signs**: for `b > 1` and positive parameters, `a_1 → -∞`, `a_2 → +∞`,
and `a_3 → -∞` as `β → +∞`. -/
theorem eps1_large_beta_limits {lam K rho betaY gamma b delta betaV c : ℝ}
    (hK : 0 < K) (hrho : 0 < rho) (hbetaY : 0 < betaY)
    (hgamma : 0 < gamma) (hc : 0 < c) (hb : 1 < b) :
    Tendsto (fun beta ↦ eps1A1 lam K beta rho betaY gamma b delta betaV c) atTop atBot ∧
    Tendsto (fun beta ↦ eps1A2 lam K beta rho betaY gamma b delta betaV c) atTop atTop ∧
    Tendsto (fun beta ↦ eps1A3 lam K beta rho betaY betaV c) atTop atBot := by
  let s := rho * betaY; have hs : 0 < s := mul_pos hrho hbetaY
  have hb1 : 0 < b - 1 := sub_pos.mpr hb
  refine ⟨Tendsto.congr' ?_ (tendsto_laurent_atBot
      (c0 := c * (betaV * s * gamma * (b - 1) * lam - betaY * s * lam * delta -
        c * gamma * (b - 1) * lam * delta / K))
      (cm1 := -(c * (betaY * s * lam * delta ^ 2 + 2 * betaV * s * gamma * lam * delta) / K))
      (neg_lt_zero.mpr (by positivity : 0 < c ^ 2 * gamma ^ 2 * (b - 1) ^ 2))),
    Tendsto.congr' ?_ (tendsto_laurent_atTop
      (c0 := s * (betaY * c * lam * delta - K * betaV * betaY * s * lam -
        betaV * c * gamma * (b - 1) * lam) / K)
      (cm1 := -(s * (2 * betaV * betaY * s * lam * delta + betaV ^ 2 * s * gamma * lam) / K))
      (by positivity : 0 < 2 * s * betaY * c * gamma * (b - 1))),
    Tendsto.congr' ?_ (tendsto_laurent_atBot (c0 := betaY * s ^ 2 * betaV * lam / K)
      (cm1 := -(betaY * s ^ 2 * betaV ^ 2 * s * lam / (K * c)))
      (neg_lt_zero.mpr (by positivity : 0 < betaY ^ 2 * s ^ 2)))⟩ <;>
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with beta hbeta
  · rw [eps1A1_def]; dsimp [s]; field_simp [hK.ne', hbeta.ne']; ring
  · rw [eps1A2_def]; dsimp [s]; field_simp [hK.ne', hbeta.ne']; ring
  · rw [eps1A3_def]; dsimp [s]; field_simp [hK.ne', hbeta.ne', hc.ne']; ring

/-! ### 5. Trace of the Jacobian at Interior Equilibria -/

/-- Exact algebraic equality between the trace of `viroJacobian` along `eps1EquilibriumOfY` and
its expanded rational expression in terms of `y`. -/
theorem viroJacobian_eps1_trace_eq_inter_formula
    {lam K beta rho betaY gamma b delta betaV c y : ℝ}
    (hK : K ≠ 0) (hbeta : beta ≠ 0) (hc : c ≠ 0)
    (hf : eps1F rho betaY gamma b c y ≠ 0) (hg : eps1G rho betaY delta betaV c y ≠ 0) :
    let s := rho * betaY
    Matrix.trace (viroJacobian lam K beta rho betaY gamma b delta betaV c 1
      (eps1EquilibriumOfY beta rho betaY gamma b delta betaV c y)) =
      -(lam * (2 * ((s * y * betaY / c + gamma) * (c * delta + s * y * betaV) /
          (beta * ((b - 1) * c * gamma - s * y * betaY))) + y) / K) +
        beta * y * (c * (gamma - b * gamma) + s * y * betaY) / (c * delta + s * y * betaV) -
        ((s * y * betaY / c + gamma) * (c * delta + s * y * betaV) /
          ((b - 1) * c * gamma - s * y * betaY)) -
        s * y * betaV / c - s * y * betaY / c - gamma - delta + lam - s * y := by
  intro s; rw [Matrix.trace_fin_four]
  simp only [viroJacobian_0_0, viroJacobian_1_1, viroJacobian_2_2, viroJacobian_3_3,
    eps1EquilibriumOfY_apply_zero, eps1EquilibriumOfY_apply_one, eps1EquilibriumOfY_apply_two,
    eps1EquilibriumOfY_apply_three, Nat.cast_one, pow_one]
  rw [eps1F_apply] at hf; rw [eps1G_apply] at hg; rw [eps1F_apply, eps1G_apply, eps1H_apply]
  have hf' : (b - 1) * c * gamma - s * y * betaY ≠ 0 := by
    rwa [show (b - 1) * c * gamma - s * y * betaY =
      c * gamma * (b - 1) - y * betaY * (rho * betaY) by dsimp [s]; ring]
  have hg' : c * delta + s * y * betaV ≠ 0 := by
    rwa [show c * delta + s * y * betaV =
      betaV * (rho * betaY) * y + delta * c by dsimp [s]; ring]
  dsimp [s]; field_simp [hK, hbeta, hc, hf, hg, hf', hg']; ring

/-- **Strict negativity of the Jacobian trace at every interior equilibrium**: for `eps = 1` and
positive parameters (`0 ≤ β_v`), `Matrix.trace (viroJacobian ... 1 u) < 0` at every equilibrium
`u ∈ posOrthant4`. -/
theorem viroJacobian_eps1_trace_neg_of_interior_eq
    {lam K beta rho betaY gamma b delta betaV c : ℝ}
    (hlam : 0 < lam) (hK : 0 < K) (hbeta : 0 < beta) (hbetaY : 0 < betaY)
    (hgamma : 0 < gamma) (hdelta : 0 < delta) (hbetaV : 0 ≤ betaV) (hc : 0 < c)
    {u : Fin 4 → ℝ} (hu : u ∈ posOrthant4)
    (hfield : viroField lam K beta rho betaY gamma b delta betaV c 1 u = 0) :
    Matrix.trace (viroJacobian lam K beta rho betaY gamma b delta betaV c 1 u) < 0 := by
  rw [mem_posOrthant4_iff] at hu; have hx := hu 0; have hz := hu 3
  have h0 := congrFun hfield 0; simp only [viroField_apply_zero, Pi.zero_apply] at h0
  have h3 : u 3 * (rho * betaY * u 1 - c * u 3) = 0 := by
    simpa [viroField_apply_three] using congrFun hfield 3
  have h0_div := mul_left_cancel₀ hx.ne' (by linear_combination h0 :
    u 0 * (lam * (1 - (u 0 + u 1) / K) - beta * u 2) = u 0 * 0)
  have h3_div := mul_left_cancel₀ hz.ne' (by linear_combination h3 :
    u 3 * (rho * betaY * u 1 - c * u 3) = u 3 * 0)
  have hj00 : lam - lam * (2 * u 0 + u 1) / K - beta * u 2 = -(lam * u 0 / K) := by
    linear_combination h0_div
  have hj33 : rho * betaY * u 1 - c * ((1 : ℕ) + 1) * u 3 ^ 1 = -(c * u 3) := by
    norm_num; linear_combination h3_div
  rw [Matrix.trace_fin_four]
  simp only [viroJacobian_0_0, viroJacobian_1_1, viroJacobian_2_2, viroJacobian_3_3,
    Nat.cast_one, pow_one]
  rw [hj00]; norm_num at hj33 ⊢; rw [hj33]
  linarith [show 0 < lam * u 0 / K by positivity, show 0 < gamma + betaY * u 3 by positivity,
    show 0 < beta * u 0 + delta + betaV * u 3 by positivity, mul_pos hc hz]


end Papers.arxiv_2210_00401

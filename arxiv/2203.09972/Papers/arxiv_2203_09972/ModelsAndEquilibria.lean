module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xiaoliang Li, "Cournot duopoly games with isoelastic demands and diseconomies of scale",
arXiv:2203.09972 (v1), https://arxiv.org/abs/2203.09972. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Optimization.GameTheory.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Isoelastic Cournot Duopoly Models, Reaction Functions, and Unique Equilibria

This module formalizes the payoff functions, player best-response and adjustment rules, five
discrete-time Cournot duopoly dynamical systems (`GR`, `GB`, `GL`, `GA`, `GG`), and unique positive
Nash equilibria from Section 1 of Xiaoliang Li, *Cournot duopoly games with isoelastic demands and
diseconomies of scale* (`arXiv:2203.09972v1`).

## Main declarations

- `quadProfit`, `linProfit`, `quadGamePayoff`, `linGamePayoff`: isoelastic demand profits under
  quadratic costs $C_i(q_i) = c_i q_i^2$ and linear costs $C_i(q_i) = c_i q_i$.
- `rationalFOC`, `rationalResp`, `linRationalResp`, `lmaResp`, `linLmaResp`, `gradTerm`,
  `linGradTerm`: rational reaction functions (including Cardano's closed form), local
  monopolistic approximation (LMA) responses, and gradient adjustment terms.
- `stepGR`, `stepGR1D`, `stepGB`, `stepGL`, `stepGA`, `stepGG` and linear counterparts: the five
  Cournot duopoly iteration maps.
- `quadEq`, `linEq`, `isNashEquilibriumOn_quadGamePayoff_iff`,
  `isNashEquilibriumOn_linGamePayoff_iff`, `fixedPoint_quad_iff`, `fixedPoint_lin_iff`: unique
  positive Nash equilibria (in the sense of `GameTheory.IsNashEquilibriumOn`) and unique positive
  fixed points of all five models.

## Source correspondence

- `duopoly_G.tex` Section 1 (`\label{eq:rational-cd-r}`,
  `\label{eq:r_i}`, `\label{eq:sys-gr}`, `\label{eq:sys-gl}`, `\label{eq:sys-gg}`): payoffs,
  rational/boundedly-rational/LMA/adaptive/gradient players, Models `GR`, `GB`, `GL`, `GA`, `GG`,
  and the closed-form unique Nash equilibrium $E$.

## Formalization notes

- In `duopoly_G.tex:137` (`\label{eq:sys-gl}` for Model `GL`), firm 2's LMA update is printed as
  $S_2(q_1(t), q_2(t))$ with arguments ordered $(q_1, q_2)$ whereas line 87 defines
  $S_i(q_i(t), q_{-i}(t)) = (2q_i + q_{-i})/(2(1 + c_i(q_i + q_{-i})^2))$. With `lmaResp`
  parameterized by `(qSelf, qOther)`, firm 2's update is `lmaResp c₂ q₂ q₁`, which yields the
  unique positive equilibrium $E$ at line 171 and matches `\label{eq:semi-gl}` at line 375.
- In `duopoly_G.tex:184` (`\label{eq:gr-map-dim1}`), the one-dimensional `GR` map is printed with
  a duplicate factor $q_1(t)$ in front of $G_1$, whereas line 102 already includes $q_1(t)$ inside
  $G_1(q_1, q_2) = q_1 \partial \Pi_1 / \partial q_1$. Both `stepGR1D` and the 2D `stepGR` system
  use the exact $K G_1$ increment from line 110.
-/

public section

namespace Papers.arxiv_2203_09972

noncomputable section

/-! ### Profits and Strategic-Form Cournot Games -/

/-- Profit of a firm with quadratic cost $C(q) = c q^2$ under isoelastic demand $p(Q) = 1/Q$. -/
def quadProfit (c qSelf qOther : ℝ) : ℝ :=
  qSelf / (qSelf + qOther) - c * qSelf ^ 2

theorem quadProfit_def (c qSelf qOther : ℝ) :
    quadProfit c qSelf qOther = qSelf / (qSelf + qOther) - c * qSelf ^ 2 := by
  unfold quadProfit; rfl

/-- Profit of a firm with linear cost $C(q) = c q$ under isoelastic demand $p(Q) = 1/Q$. -/
def linProfit (c qSelf qOther : ℝ) : ℝ :=
  qSelf / (qSelf + qOther) - c * qSelf

theorem linProfit_def (c qSelf qOther : ℝ) :
    linProfit c qSelf qOther = qSelf / (qSelf + qOther) - c * qSelf := by
  unfold linProfit; rfl

/-- Two-player strategic-form Cournot payoff profile with quadratic costs $C_i(q_i) = c_i q_i^2$. -/
def quadGamePayoff (c₁ c₂ : ℝ) : Fin 2 → (Fin 2 → ℝ) → ℝ
  | 0, q => quadProfit c₁ (q 0) (q 1)
  | 1, q => quadProfit c₂ (q 1) (q 0)

@[simp]
theorem quadGamePayoff_zero (c₁ c₂ : ℝ) (q : Fin 2 → ℝ) :
    quadGamePayoff c₁ c₂ 0 q = quadProfit c₁ (q 0) (q 1) := by
  unfold quadGamePayoff; rfl

@[simp]
theorem quadGamePayoff_one (c₁ c₂ : ℝ) (q : Fin 2 → ℝ) :
    quadGamePayoff c₁ c₂ 1 q = quadProfit c₂ (q 1) (q 0) := by
  unfold quadGamePayoff; rfl

/-- Two-player strategic-form Cournot payoff profile with linear costs $C_i(q_i) = c_i q_i$. -/
def linGamePayoff (c₁ c₂ : ℝ) : Fin 2 → (Fin 2 → ℝ) → ℝ
  | 0, q => linProfit c₁ (q 0) (q 1)
  | 1, q => linProfit c₂ (q 1) (q 0)

@[simp]
theorem linGamePayoff_zero (c₁ c₂ : ℝ) (q : Fin 2 → ℝ) :
    linGamePayoff c₁ c₂ 0 q = linProfit c₁ (q 0) (q 1) := by
  unfold linGamePayoff; rfl

@[simp]
theorem linGamePayoff_one (c₁ c₂ : ℝ) (q : Fin 2 → ℝ) :
    linGamePayoff c₁ c₂ 1 q = linProfit c₂ (q 1) (q 0) := by
  unfold linGamePayoff; rfl

/-! ### Best-Response and Adjustment Operators -/

/-- First-order condition polynomial $F(q, y) = y - 2 c q (q + y)^2$ for a rational player with
quadratic cost $c q^2$. -/
def rationalFOC (c qSelf qOther : ℝ) : ℝ :=
  qOther - 2 * c * qSelf * (qSelf + qOther) ^ 2

theorem rationalFOC_def (c qSelf qOther : ℝ) :
    rationalFOC c qSelf qOther = qOther - 2 * c * qSelf * (qSelf + qOther) ^ 2 := by
  unfold rationalFOC; rfl

/-- Inner radicand $c^2 y (4 c y^2 + 3\sqrt{3}\sqrt{8 c y^2 + 27} + 27)$ in Cardano's formula. -/
def cardanoInner (c y : ℝ) : ℝ :=
  c ^ 2 * y * (4 * c * y ^ 2 + 3 * Real.sqrt 3 * Real.sqrt (8 * c * y ^ 2 + 27) + 27)

theorem cardanoInner_def (c y : ℝ) :
    cardanoInner c y =
      c ^ 2 * y * (4 * c * y ^ 2 + 3 * Real.sqrt 3 * Real.sqrt (8 * c * y ^ 2 + 27) + 27) := by
  unfold cardanoInner; rfl

/-- Cardano auxiliary quantity
$M = \sqrt[3]{c^2 y (4 c y^2 + 3\sqrt{3}\sqrt{8 c y^2 + 27} + 27)}$. -/
def cardanoM (c y : ℝ) : ℝ :=
  Real.rpow (cardanoInner c y) ((1 : ℝ) / 3)

theorem cardanoM_def (c y : ℝ) :
    cardanoM c y = Real.rpow (cardanoInner c y) ((1 : ℝ) / 3) := by
  unfold cardanoM; rfl

/-- Explicit rational reaction function $R(y)$ given by Cardano's formula `\label{eq:r_i}`. -/
def rationalResp (c y : ℝ) : ℝ :=
  Real.rpow 2 ((1 : ℝ) / 3) * cardanoM c y / (6 * c) +
    Real.rpow 4 ((1 : ℝ) / 3) * c * y ^ 2 / (3 * cardanoM c y) - 2 * y / 3

theorem rationalResp_def (c y : ℝ) :
    rationalResp c y =
      Real.rpow 2 ((1 : ℝ) / 3) * cardanoM c y / (6 * c) +
        Real.rpow 4 ((1 : ℝ) / 3) * c * y ^ 2 / (3 * cardanoM c y) - 2 * y / 3 := by
  unfold rationalResp; rfl

/-- Rational reaction function under linear costs $C(q) = c q$:
$R^{\mathrm{lin}}(y) = \sqrt{y/c} - y$. -/
def linRationalResp (c y : ℝ) : ℝ :=
  Real.sqrt (y / c) - y

theorem linRationalResp_def (c y : ℝ) :
    linRationalResp c y = Real.sqrt (y / c) - y := by
  unfold linRationalResp; rfl

/-- Local monopolistic approximation (LMA) response $S(q_{\mathrm{self}}, q_{\mathrm{other}})$
under quadratic costs. -/
def lmaResp (c qSelf qOther : ℝ) : ℝ :=
  (2 * qSelf + qOther) / (2 * (1 + c * (qSelf + qOther) ^ 2))

theorem lmaResp_def (c qSelf qOther : ℝ) :
    lmaResp c qSelf qOther = (2 * qSelf + qOther) / (2 * (1 + c * (qSelf + qOther) ^ 2)) := by
  unfold lmaResp; rfl

/-- Local monopolistic approximation (LMA) response under linear costs $C(q) = c q$. -/
def linLmaResp (c qSelf qOther : ℝ) : ℝ :=
  (qSelf + (qSelf + qOther) * (1 - c * (qSelf + qOther))) / 2

theorem linLmaResp_def (c qSelf qOther : ℝ) :
    linLmaResp c qSelf qOther =
      (qSelf + (qSelf + qOther) * (1 - c * (qSelf + qOther))) / 2 := by
  unfold linLmaResp; rfl

/-- Gradient adjustment term $G(q_{\mathrm{self}}, q_{\mathrm{other}}) =
q_{\mathrm{self}} \partial \Pi / \partial q_{\mathrm{self}}$ under quadratic costs. -/
def gradTerm (c qSelf qOther : ℝ) : ℝ :=
  qSelf * qOther / (qSelf + qOther) ^ 2 - 2 * c * qSelf ^ 2

theorem gradTerm_def (c qSelf qOther : ℝ) :
    gradTerm c qSelf qOther = qSelf * qOther / (qSelf + qOther) ^ 2 - 2 * c * qSelf ^ 2 := by
  unfold gradTerm; rfl

/-- Gradient adjustment term under linear costs $C(q) = c q$. -/
def linGradTerm (c qSelf qOther : ℝ) : ℝ :=
  qSelf * (qOther / (qSelf + qOther) ^ 2 - c)

theorem linGradTerm_def (c qSelf qOther : ℝ) :
    linGradTerm c qSelf qOther = qSelf * (qOther / (qSelf + qOther) ^ 2 - c) := by
  unfold linGradTerm; rfl

/-! ### Properties of Cardano's Rational Reaction Function -/

private lemma cardanoInner_pos {c y : ℝ} (hc : 0 < c) (hy : 0 < y) :
    0 < cardanoInner c y := by
  unfold cardanoInner
  have h1 : 0 < c ^ 2 * y := mul_pos (sq_pos_of_pos hc) hy
  have h2 : 0 < 4 * c * y ^ 2 := mul_pos (mul_pos (by norm_num) hc) (sq_pos_of_pos hy)
  have h3 : 0 ≤ 3 * Real.sqrt 3 * Real.sqrt (8 * c * y ^ 2 + 27) := by positivity
  have h4 : 0 < 4 * c * y ^ 2 + 3 * Real.sqrt 3 * Real.sqrt (8 * c * y ^ 2 + 27) + 27 := by
    linarith
  exact mul_pos h1 h4

private lemma cardanoM_pos {c y : ℝ} (hc : 0 < c) (hy : 0 < y) :
    0 < cardanoM c y :=
  Real.rpow_pos_of_pos (cardanoInner_pos hc hy) _

private lemma rpow_one_third_cube {x : ℝ} (hx : 0 ≤ x) :
    (Real.rpow x ((1 : ℝ) / 3)) ^ 3 = x := by
  calc
    (Real.rpow x ((1 : ℝ) / 3)) ^ 3
        = (x ^ ((1 : ℝ) / 3)) ^ ((3 : ℕ) : ℝ) := by norm_cast
    _ = x ^ (((1 : ℝ) / 3) * ((3 : ℕ) : ℝ)) := (Real.rpow_mul hx _ _).symm
    _ = x ^ (1 : ℝ) := by norm_num
    _ = x := Real.rpow_one x

private lemma cardanoM_cube {c y : ℝ} (hc : 0 < c) (hy : 0 < y) :
    (cardanoM c y) ^ 3 = cardanoInner c y :=
  rpow_one_third_cube (cardanoInner_pos hc hy).le

private lemma rpow_two_mul_four :
    Real.rpow 2 ((1 : ℝ) / 3) * Real.rpow 4 ((1 : ℝ) / 3) = 2 := by
  calc
    Real.rpow 2 ((1 : ℝ) / 3) * Real.rpow 4 ((1 : ℝ) / 3)
        = ((2 : ℝ) * 4) ^ ((1 : ℝ) / 3) :=
          (Real.mul_rpow (by norm_num) (by norm_num)).symm
    _ = ((2 : ℝ) ^ ((3 : ℕ) : ℝ)) ^ ((1 : ℝ) / 3) := by norm_num
    _ = (2 : ℝ) ^ (((3 : ℕ) : ℝ) * ((1 : ℝ) / 3)) :=
          (Real.rpow_mul (by norm_num) _ _).symm
    _ = (2 : ℝ) ^ (1 : ℝ) := by norm_num
    _ = 2 := Real.rpow_one 2

/-- Cardano's explicit formula `rationalResp c y` satisfies the first-order condition
$F(R(y), y) = 0$ for all $c > 0$ and $y > 0$. -/
theorem rationalFOC_rationalResp {c y : ℝ} (hc : 0 < c) (hy : 0 < y) :
    rationalFOC c (rationalResp c y) y = 0 := by
  have hM : 0 < cardanoM c y := cardanoM_pos hc hy
  have hMcube : (cardanoM c y) ^ 3 = cardanoInner c y := cardanoM_cube hc hy
  have h2c : (Real.rpow 2 ((1 : ℝ) / 3)) ^ 3 = 2 := rpow_one_third_cube (by norm_num)
  have h4c : (Real.rpow 4 ((1 : ℝ) / 3)) ^ 3 = 4 := rpow_one_third_cube (by norm_num)
  have h24 : Real.rpow 2 ((1 : ℝ) / 3) * Real.rpow 4 ((1 : ℝ) / 3) = 2 := rpow_two_mul_four
  have hsqrt3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hrad_nonneg : 0 ≤ 8 * c * y ^ 2 + 27 := by positivity
  have hsqrtR : (Real.sqrt (8 * c * y ^ 2 + 27)) ^ 2 = 8 * c * y ^ 2 + 27 :=
    Real.sq_sqrt hrad_nonneg
  let A : ℝ := Real.rpow 2 ((1 : ℝ) / 3) * cardanoM c y / (c * y)
  let B : ℝ := 2 * Real.rpow 4 ((1 : ℝ) / 3) * c * y / cardanoM c y
  have hAB : A * B = 4 := by
    have h1 : A * B = 2 * (Real.rpow 2 ((1 : ℝ) / 3) * Real.rpow 4 ((1 : ℝ) / 3)) := by
      dsimp [A, B]
      field_simp [hc.ne', hy.ne', hM.ne']
    rw [h1, h24]
    norm_num
  have hA3 : A ^ 3 =
      2 * (4 * c * y ^ 2 + 3 * Real.sqrt 3 * Real.sqrt (8 * c * y ^ 2 + 27) + 27) /
        (c * y ^ 2) := by
    calc
      A ^ 3 = (Real.rpow 2 ((1 : ℝ) / 3)) ^ 3 * (cardanoM c y) ^ 3 / (c ^ 3 * y ^ 3) := by
            dsimp [A]; ring
      _ = 2 * cardanoInner c y / (c ^ 3 * y ^ 3) := by rw [h2c, hMcube]
      _ = 2 * (4 * c * y ^ 2 + 3 * Real.sqrt 3 * Real.sqrt (8 * c * y ^ 2 + 27) + 27) /
            (c * y ^ 2) := by
          unfold cardanoInner
          field_simp [hc.ne', hy.ne']
  have hB3 : B ^ 3 =
      2 * (4 * c * y ^ 2 - 3 * Real.sqrt 3 * Real.sqrt (8 * c * y ^ 2 + 27) + 27) /
        (c * y ^ 2) := by
    have hprod : A ^ 3 * B ^ 3 = 64 := by
      calc
        A ^ 3 * B ^ 3 = (A * B) ^ 3 := by ring
        _ = 64 := by rw [hAB]; norm_num
    have hA3_ne : A ^ 3 ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hprod
      norm_num at hprod
    have hconj :
        (2 * (4 * c * y ^ 2 + 3 * Real.sqrt 3 * Real.sqrt (8 * c * y ^ 2 + 27) + 27) /
          (c * y ^ 2)) *
        (2 * (4 * c * y ^ 2 - 3 * Real.sqrt 3 * Real.sqrt (8 * c * y ^ 2 + 27) + 27) /
          (c * y ^ 2)) = 64 := by
      have hdiff :
          (4 * c * y ^ 2 + 3 * Real.sqrt 3 * Real.sqrt (8 * c * y ^ 2 + 27) + 27) *
          (4 * c * y ^ 2 - 3 * Real.sqrt 3 * Real.sqrt (8 * c * y ^ 2 + 27) + 27) =
          (4 * c * y ^ 2 + 27) ^ 2 -
            9 * (Real.sqrt 3) ^ 2 * (Real.sqrt (8 * c * y ^ 2 + 27)) ^ 2 := by ring
      rw [hsqrt3, hsqrtR] at hdiff
      have hdiff2 :
          (4 * c * y ^ 2 + 27) ^ 2 - 9 * 3 * (8 * c * y ^ 2 + 27) = 16 * c ^ 2 * y ^ 4 := by
        ring
      rw [hdiff2] at hdiff
      calc
        (2 * (4 * c * y ^ 2 + 3 * Real.sqrt 3 * Real.sqrt (8 * c * y ^ 2 + 27) + 27) /
            (c * y ^ 2)) *
          (2 * (4 * c * y ^ 2 - 3 * Real.sqrt 3 * Real.sqrt (8 * c * y ^ 2 + 27) + 27) /
            (c * y ^ 2))
            = 4 * ((4 * c * y ^ 2 + 3 * Real.sqrt 3 * Real.sqrt (8 * c * y ^ 2 + 27) + 27) *
                (4 * c * y ^ 2 - 3 * Real.sqrt 3 * Real.sqrt (8 * c * y ^ 2 + 27) + 27)) /
                (c ^ 2 * y ^ 4) := by ring
        _ = 4 * (16 * c ^ 2 * y ^ 4) / (c ^ 2 * y ^ 4) := by rw [hdiff]
        _ = 64 := by field_simp [hc.ne', hy.ne']; norm_num
    apply mul_left_cancel₀ hA3_ne
    rw [hprod, hA3, hconj]
  let t : ℝ := A + B
  have ht3 : t ^ 3 - 12 * t - 16 = 108 / (c * y ^ 2) := by
    have hexp : t ^ 3 = A ^ 3 + B ^ 3 + 3 * (A * B) * (A + B) := by
      dsimp [t]; ring
    rw [hexp, hA3, hB3, hAB]
    dsimp [t]
    field_simp [hc.ne', hy.ne']
    ring
  have hR : rationalResp c y = y * (t - 4) / 6 := by
    unfold rationalResp
    dsimp [t, A, B]
    field_simp [hc.ne', hy.ne', hM.ne']
    ring
  unfold rationalFOC
  rw [hR]
  have hid :
      y - 2 * c * (y * (t - 4) / 6) * (y * (t - 4) / 6 + y) ^ 2 =
        y * (1 - c * y ^ 2 / 108 * (t ^ 3 - 12 * t - 16)) := by
    ring
  rw [hid, ht3]
  field_simp [hc.ne', hy.ne']
  ring

/-- `rationalResp c y` is strictly positive whenever $c > 0$ and $y > 0$. -/
theorem rationalResp_pos {c y : ℝ} (hc : 0 < c) (hy : 0 < y) :
    0 < rationalResp c y := by
  have hfoc := rationalFOC_rationalResp hc hy
  unfold rationalFOC at hfoc
  by_contra hle
  push Not at hle
  have hsq : 0 ≤ (rationalResp c y + y) ^ 2 := sq_nonneg _
  have hprod_nonpos : 2 * c * rationalResp c y * (rationalResp c y + y) ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) hle) hsq
  linarith

/-- Uniqueness of the positive root of the rational player's first-order condition
$F(q, y) = 0$ for $c > 0$ and $y > 0$. -/
theorem rationalResp_unique {c y q : ℝ} (hc : 0 < c) (hy : 0 < y) (hq : 0 < q)
    (hfoc : rationalFOC c q y = 0) :
    q = rationalResp c y := by
  have hr_pos : 0 < rationalResp c y := rationalResp_pos hc hy
  have hfoc_r : rationalFOC c (rationalResp c y) y = 0 := rationalFOC_rationalResp hc hy
  unfold rationalFOC at hfoc hfoc_r
  set r := rationalResp c y
  have hdiff : 2 * c * (q - r) *
      ((q + y) ^ 2 + r * (q + r + 2 * y)) = 0 := by
    linear_combination -hfoc + hfoc_r
  have hpos_fac : 0 < 2 * c * ((q + y) ^ 2 + r * (q + r + 2 * y)) := by
    have h1 : 0 < (q + y) ^ 2 := sq_pos_of_pos (add_pos hq hy)
    have h2 : 0 < r * (q + r + 2 * y) := by positivity
    positivity
  have hqr : q - r = 0 := by
    rcases mul_eq_zero.mp hdiff with h1 | h2
    · exact (mul_eq_zero.mp h1).resolve_left (by positivity)
    · rw [h2, mul_zero] at hpos_fac
      exact (lt_irrefl 0 hpos_fac).elim
  linarith

/-! ### Five Discrete-Time Cournot Duopoly Models -/

/-- Model `GR` (`\label{eq:sys-gr}`): gradiently adjusting firm 1 and rational firm 2. -/
def stepGR (c₁ c₂ K : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  let q₁' := q.1 + K * gradTerm c₁ q.1 q.2
  (q₁', rationalResp c₂ q₁')

theorem stepGR_def (c₁ c₂ K : ℝ) (q : ℝ × ℝ) :
    stepGR c₁ c₂ K q =
      (q.1 + K * gradTerm c₁ q.1 q.2,
        rationalResp c₂ (q.1 + K * gradTerm c₁ q.1 q.2)) := by
  unfold stepGR; rfl

/-- One-dimensional reduction of Model `GR` (`\label{eq:gr-map-dim1}`). -/
def stepGR1D (c₁ c₂ K q₁ : ℝ) : ℝ :=
  q₁ + K * gradTerm c₁ q₁ (rationalResp c₂ q₁)

theorem stepGR1D_def (c₁ c₂ K q₁ : ℝ) :
    stepGR1D c₁ c₂ K q₁ = q₁ + K * gradTerm c₁ q₁ (rationalResp c₂ q₁) := by
  unfold stepGR1D; rfl

/-- Model `GB` (`\label{eq:sys-gr}` at line 119): gradiently adjusting firm 1 and boundedly
rational firm 2. -/
def stepGB (c₁ c₂ K : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (q.1 + K * gradTerm c₁ q.1 q.2, rationalResp c₂ q.1)

theorem stepGB_def (c₁ c₂ K : ℝ) (q : ℝ × ℝ) :
    stepGB c₁ c₂ K q = (q.1 + K * gradTerm c₁ q.1 q.2, rationalResp c₂ q.1) := by
  unfold stepGB; rfl

/-- Model `GL` (`\label{eq:sys-gl}`): gradiently adjusting firm 1 and LMA firm 2. -/
def stepGL (c₁ c₂ K : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (q.1 + K * gradTerm c₁ q.1 q.2, lmaResp c₂ q.2 q.1)

theorem stepGL_def (c₁ c₂ K : ℝ) (q : ℝ × ℝ) :
    stepGL c₁ c₂ K q = (q.1 + K * gradTerm c₁ q.1 q.2, lmaResp c₂ q.2 q.1) := by
  unfold stepGL; rfl

/-- Model `GA` (`\label{eq:sys-gl}` at line 146): gradiently adjusting firm 1 and adaptive
firm 2. -/
def stepGA (c₁ c₂ K L : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (q.1 + K * gradTerm c₁ q.1 q.2, (1 - L) * q.2 + L * rationalResp c₂ q.1)

theorem stepGA_def (c₁ c₂ K L : ℝ) (q : ℝ × ℝ) :
    stepGA c₁ c₂ K L q =
      (q.1 + K * gradTerm c₁ q.1 q.2, (1 - L) * q.2 + L * rationalResp c₂ q.1) := by
  unfold stepGA; rfl

/-- Model `GG` (`\label{eq:sys-gg}`): two gradiently adjusting firms. -/
def stepGG (c₁ c₂ K₁ K₂ : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (q.1 + K₁ * gradTerm c₁ q.1 q.2, q.2 + K₂ * gradTerm c₂ q.2 q.1)

theorem stepGG_def (c₁ c₂ K₁ K₂ : ℝ) (q : ℝ × ℝ) :
    stepGG c₁ c₂ K₁ K₂ q =
      (q.1 + K₁ * gradTerm c₁ q.1 q.2, q.2 + K₂ * gradTerm c₂ q.2 q.1) := by
  unfold stepGG; rfl

/-- Linear-cost counterpart of Model `GR`. -/
def linStepGR (c₁ c₂ K : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  let q₁' := q.1 + K * linGradTerm c₁ q.1 q.2
  (q₁', linRationalResp c₂ q₁')

theorem linStepGR_def (c₁ c₂ K : ℝ) (q : ℝ × ℝ) :
    linStepGR c₁ c₂ K q =
      (q.1 + K * linGradTerm c₁ q.1 q.2,
        linRationalResp c₂ (q.1 + K * linGradTerm c₁ q.1 q.2)) := by
  unfold linStepGR; rfl

/-- Linear-cost one-dimensional reduction of Model `GR`. -/
def linStepGR1D (c₁ c₂ K q₁ : ℝ) : ℝ :=
  q₁ + K * linGradTerm c₁ q₁ (linRationalResp c₂ q₁)

theorem linStepGR1D_def (c₁ c₂ K q₁ : ℝ) :
    linStepGR1D c₁ c₂ K q₁ = q₁ + K * linGradTerm c₁ q₁ (linRationalResp c₂ q₁) := by
  unfold linStepGR1D; rfl

/-- Linear-cost counterpart of Model `GB`. -/
def linStepGB (c₁ c₂ K : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (q.1 + K * linGradTerm c₁ q.1 q.2, linRationalResp c₂ q.1)

theorem linStepGB_def (c₁ c₂ K : ℝ) (q : ℝ × ℝ) :
    linStepGB c₁ c₂ K q = (q.1 + K * linGradTerm c₁ q.1 q.2, linRationalResp c₂ q.1) := by
  unfold linStepGB; rfl

/-- Linear-cost counterpart of Model `GL`. -/
def linStepGL (c₁ c₂ K : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (q.1 + K * linGradTerm c₁ q.1 q.2, linLmaResp c₂ q.2 q.1)

theorem linStepGL_def (c₁ c₂ K : ℝ) (q : ℝ × ℝ) :
    linStepGL c₁ c₂ K q = (q.1 + K * linGradTerm c₁ q.1 q.2, linLmaResp c₂ q.2 q.1) := by
  unfold linStepGL; rfl

/-- Linear-cost counterpart of Model `GA`. -/
def linStepGA (c₁ c₂ K L : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (q.1 + K * linGradTerm c₁ q.1 q.2, (1 - L) * q.2 + L * linRationalResp c₂ q.1)

theorem linStepGA_def (c₁ c₂ K L : ℝ) (q : ℝ × ℝ) :
    linStepGA c₁ c₂ K L q =
      (q.1 + K * linGradTerm c₁ q.1 q.2, (1 - L) * q.2 + L * linRationalResp c₂ q.1) := by
  unfold linStepGA; rfl

/-- Linear-cost counterpart of Model `GG`. -/
def linStepGG (c₁ c₂ K₁ K₂ : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (q.1 + K₁ * linGradTerm c₁ q.1 q.2, q.2 + K₂ * linGradTerm c₂ q.2 q.1)

theorem linStepGG_def (c₁ c₂ K₁ K₂ : ℝ) (q : ℝ × ℝ) :
    linStepGG c₁ c₂ K₁ K₂ q =
      (q.1 + K₁ * linGradTerm c₁ q.1 q.2, q.2 + K₂ * linGradTerm c₂ q.2 q.1) := by
  unfold linStepGG; rfl

/-! ### Closed-Form Unique Nash Equilibrium and Fixed Points -/

/-- Closed-form unique positive Nash equilibrium $E$ (`duopoly_G.tex:171`) for quadratic costs. -/
def quadEq (c₁ c₂ : ℝ) : ℝ × ℝ :=
  (Real.sqrt c₂ / (Real.sqrt c₁ + Real.sqrt c₂) * (1 / Real.sqrt (2 * Real.sqrt (c₁ * c₂))),
    Real.sqrt c₁ / (Real.sqrt c₁ + Real.sqrt c₂) * (1 / Real.sqrt (2 * Real.sqrt (c₁ * c₂))))

theorem quadEq_def (c₁ c₂ : ℝ) :
    quadEq c₁ c₂ =
      (Real.sqrt c₂ / (Real.sqrt c₁ + Real.sqrt c₂) * (1 / Real.sqrt (2 * Real.sqrt (c₁ * c₂))),
        Real.sqrt c₁ / (Real.sqrt c₁ + Real.sqrt c₂) *
          (1 / Real.sqrt (2 * Real.sqrt (c₁ * c₂)))) := by
  unfold quadEq; rfl

/-- Closed-form unique positive Nash equilibrium
$E^{\mathrm{lin}} = (c_2/(c_1+c_2)^2, c_1/(c_1+c_2)^2)$ for linear costs. -/
def linEq (c₁ c₂ : ℝ) : ℝ × ℝ :=
  (c₂ / (c₁ + c₂) ^ 2, c₁ / (c₁ + c₂) ^ 2)

theorem linEq_def (c₁ c₂ : ℝ) :
    linEq c₁ c₂ = (c₂ / (c₁ + c₂) ^ 2, c₁ / (c₁ + c₂) ^ 2) := by
  unfold linEq; rfl

/-- Both coordinates of `quadEq c₁ c₂` are strictly positive for $c_1, c_2 > 0$. -/
theorem quadEq_pos {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    0 < (quadEq c₁ c₂).1 ∧ 0 < (quadEq c₁ c₂).2 := by
  unfold quadEq
  have h1 : 0 < Real.sqrt c₁ := Real.sqrt_pos.mpr hc₁
  have h2 : 0 < Real.sqrt c₂ := Real.sqrt_pos.mpr hc₂
  have h3 : 0 < Real.sqrt (2 * Real.sqrt (c₁ * c₂)) :=
    Real.sqrt_pos.mpr (by positivity)
  exact ⟨mul_pos (div_pos h2 (add_pos h1 h2)) (one_div_pos.mpr h3),
    mul_pos (div_pos h1 (add_pos h1 h2)) (one_div_pos.mpr h3)⟩

/-- Both coordinates of `linEq c₁ c₂` are strictly positive for $c_1, c_2 > 0$. -/
theorem linEq_pos {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    0 < (linEq c₁ c₂).1 ∧ 0 < (linEq c₁ c₂).2 := by
  unfold linEq
  exact ⟨div_pos hc₂ (sq_pos_of_pos (add_pos hc₁ hc₂)),
    div_pos hc₁ (sq_pos_of_pos (add_pos hc₁ hc₂))⟩

theorem quadEq_sum {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    (quadEq c₁ c₂).1 + (quadEq c₁ c₂).2 = 1 / Real.sqrt (2 * Real.sqrt (c₁ * c₂)) := by
  unfold quadEq
  have h1 : 0 < Real.sqrt c₁ := Real.sqrt_pos.mpr hc₁
  have h2 : 0 < Real.sqrt c₂ := Real.sqrt_pos.mpr hc₂
  have hsum : Real.sqrt c₁ + Real.sqrt c₂ ≠ 0 := (add_pos h1 h2).ne'
  field_simp [hsum]
  ring

theorem quadEq_sum_sq {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    ((quadEq c₁ c₂).1 + (quadEq c₁ c₂).2) ^ 2 = 1 / (2 * Real.sqrt c₁ * Real.sqrt c₂) := by
  rw [quadEq_sum hc₁ hc₂, one_div_pow, Real.sq_sqrt (by positivity),
    Real.sqrt_mul hc₁.le]
  ring

theorem gradTerm_quadEq {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    gradTerm c₁ (quadEq c₁ c₂).1 (quadEq c₁ c₂).2 = 0 ∧
      gradTerm c₂ (quadEq c₁ c₂).2 (quadEq c₁ c₂).1 = 0 := by
  have hsum_sq := quadEq_sum_sq hc₁ hc₂
  have hu : (Real.sqrt c₁) ^ 2 = c₁ := Real.sq_sqrt hc₁.le
  have hv : (Real.sqrt c₂) ^ 2 = c₂ := Real.sq_sqrt hc₂.le
  have hu_ne : Real.sqrt c₁ ≠ 0 := (Real.sqrt_pos.mpr hc₁).ne'
  have hv_ne : Real.sqrt c₂ ≠ 0 := (Real.sqrt_pos.mpr hc₂).ne'
  have huv_ne : Real.sqrt c₁ + Real.sqrt c₂ ≠ 0 := by positivity
  constructor
  · unfold gradTerm
    rw [hsum_sq]
    unfold quadEq
    field_simp [hu_ne, hv_ne, huv_ne]
    nlinarith [hu, hv]
  · unfold gradTerm
    have hcomm : (quadEq c₁ c₂).2 + (quadEq c₁ c₂).1 = (quadEq c₁ c₂).1 + (quadEq c₁ c₂).2 :=
      add_comm _ _
    rw [hcomm, hsum_sq]
    unfold quadEq
    field_simp [hu_ne, hv_ne, huv_ne]
    nlinarith [hu, hv]

theorem rationalResp_quadEq {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    rationalResp c₂ (quadEq c₁ c₂).1 = (quadEq c₁ c₂).2 := by
  have hpos := quadEq_pos hc₁ hc₂
  have hg := (gradTerm_quadEq hc₁ hc₂).2
  unfold gradTerm at hg
  have hQne : (quadEq c₁ c₂).2 + (quadEq c₁ c₂).1 ≠ 0 := (add_pos hpos.2 hpos.1).ne'
  have hfoc : rationalFOC c₂ (quadEq c₁ c₂).2 (quadEq c₁ c₂).1 = 0 := by
    unfold rationalFOC
    have hmul : (quadEq c₁ c₂).2 * (quadEq c₁ c₂).1 -
        2 * c₂ * (quadEq c₁ c₂).2 ^ 2 * ((quadEq c₁ c₂).2 + (quadEq c₁ c₂).1) ^ 2 = 0 := by
      have hdiv := congrArg (· * ((quadEq c₁ c₂).2 + (quadEq c₁ c₂).1) ^ 2) hg
      field_simp [hQne] at hdiv
      linarith
    have hfac : (quadEq c₁ c₂).2 * rationalFOC c₂ (quadEq c₁ c₂).2 (quadEq c₁ c₂).1 = 0 := by
      unfold rationalFOC
      linarith
    exact (mul_eq_zero.mp hfac).resolve_left hpos.2.ne'
  exact (rationalResp_unique hc₂ hpos.1 hpos.2 hfoc).symm

theorem lmaResp_quadEq {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    lmaResp c₂ (quadEq c₁ c₂).2 (quadEq c₁ c₂).1 = (quadEq c₁ c₂).2 := by
  have hpos := quadEq_pos hc₁ hc₂
  have hg := (gradTerm_quadEq hc₁ hc₂).2
  unfold gradTerm at hg
  have hQne : (quadEq c₁ c₂).2 + (quadEq c₁ c₂).1 ≠ 0 := (add_pos hpos.2 hpos.1).ne'
  have hden : 2 * (1 + c₂ * ((quadEq c₁ c₂).2 + (quadEq c₁ c₂).1) ^ 2) ≠ 0 := by positivity
  unfold lmaResp
  rw [div_eq_iff hden]
  have hmul : (quadEq c₁ c₂).2 * (quadEq c₁ c₂).1 -
      2 * c₂ * (quadEq c₁ c₂).2 ^ 2 * ((quadEq c₁ c₂).2 + (quadEq c₁ c₂).1) ^ 2 = 0 := by
    have hdiv := congrArg (· * ((quadEq c₁ c₂).2 + (quadEq c₁ c₂).1) ^ 2) hg
    field_simp [hQne] at hdiv
    linarith
  have hfac : (quadEq c₁ c₂).2 *
      ((quadEq c₁ c₂).1 - 2 * c₂ * (quadEq c₁ c₂).2 * ((quadEq c₁ c₂).2 + (quadEq c₁ c₂).1) ^ 2) =
      0 := by linarith
  have h1 : 2 * c₂ * (quadEq c₁ c₂).2 * ((quadEq c₁ c₂).2 + (quadEq c₁ c₂).1) ^ 2 =
      (quadEq c₁ c₂).1 := by
    have := (mul_eq_zero.mp hfac).resolve_left hpos.2.ne'
    linarith
  linarith [show (quadEq c₁ c₂).2 * (2 * (1 + c₂ * ((quadEq c₁ c₂).2 + (quadEq c₁ c₂).1) ^ 2)) -
      (2 * (quadEq c₁ c₂).2 + (quadEq c₁ c₂).1) =
    2 * c₂ * (quadEq c₁ c₂).2 * ((quadEq c₁ c₂).2 + (quadEq c₁ c₂).1) ^ 2 -
      (quadEq c₁ c₂).1 by ring]

private lemma quadProfit_le_of_foc {c y q qStar : ℝ} (hc : 0 < c) (hy : 0 < y)
    (hq : 0 < q) (hqStar : 0 < qStar) (hfoc : rationalFOC c qStar y = 0) :
    quadProfit c q y ≤ quadProfit c qStar y := by
  unfold rationalFOC at hfoc
  unfold quadProfit
  have hQ : 0 < q + y := add_pos hq hy
  have hQStar : 0 < qStar + y := add_pos hqStar hy
  have hdiff : qStar / (qStar + y) - c * qStar ^ 2 - (q / (q + y) - c * q ^ 2) =
      c * (q - qStar) ^ 2 * (q + 2 * qStar + y) / (q + y) := by
    have hraw : qStar / (qStar + y) - c * qStar ^ 2 - (q / (q + y) - c * q ^ 2) =
        (c * (q - qStar) ^ 2 * (q + 2 * qStar + y) +
          (qStar - q) * (y - 2 * c * qStar * (qStar + y) ^ 2) / (qStar + y)) / (q + y) := by
      field_simp [hQStar.ne', hQ.ne']
      ring
    rw [hraw, hfoc, mul_zero, zero_div, add_zero]
  have hnonneg : 0 ≤ c * (q - qStar) ^ 2 * (q + 2 * qStar + y) / (q + y) := by positivity
  linarith

/-- Characterization of positive pure Nash equilibria of the quadratic-cost Cournot duopoly game
(`GameTheory.IsNashEquilibriumOn` on `Set.Ioi (0 : ℝ)`): `quadEq c₁ c₂` is the unique
equilibrium (`duopoly_G.tex:170-172`). -/
theorem isNashEquilibriumOn_quadGamePayoff_iff {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (q : Fin 2 → ℝ) :
    GameTheory.IsNashEquilibriumOn (fun _ => Set.Ioi (0 : ℝ)) (quadGamePayoff c₁ c₂) q ↔
      q 0 = (quadEq c₁ c₂).1 ∧ q 1 = (quadEq c₁ c₂).2 := by
  have hpos := quadEq_pos hc₁ hc₂
  have hr2 := rationalResp_quadEq hc₁ hc₂
  have hfoc2 : rationalFOC c₂ (quadEq c₁ c₂).2 (quadEq c₁ c₂).1 = 0 := by
    rw [← hr2]
    exact rationalFOC_rationalResp hc₂ hpos.1
  have hfoc1 : rationalFOC c₁ (quadEq c₁ c₂).1 (quadEq c₁ c₂).2 = 0 := by
    have hg1 := (gradTerm_quadEq hc₁ hc₂).1
    unfold gradTerm at hg1
    have hQne : (quadEq c₁ c₂).1 + (quadEq c₁ c₂).2 ≠ 0 := (add_pos hpos.1 hpos.2).ne'
    have hmul : (quadEq c₁ c₂).1 * (quadEq c₁ c₂).2 -
        2 * c₁ * (quadEq c₁ c₂).1 ^ 2 * ((quadEq c₁ c₂).1 + (quadEq c₁ c₂).2) ^ 2 = 0 := by
      have hdiv := congrArg (· * ((quadEq c₁ c₂).1 + (quadEq c₁ c₂).2) ^ 2) hg1
      field_simp [hQne] at hdiv
      linarith
    have hfac : (quadEq c₁ c₂).1 * rationalFOC c₁ (quadEq c₁ c₂).1 (quadEq c₁ c₂).2 = 0 := by
      unfold rationalFOC
      linarith
    exact (mul_eq_zero.mp hfac).resolve_left hpos.1.ne'
  constructor
  · intro hne
    rcases hne with ⟨hmem, hopt⟩
    have hq0 : 0 < q 0 := hmem 0
    have hq1 : 0 < q 1 := hmem 1
    have hfoc_q0 : rationalFOC c₁ (q 0) (q 1) = 0 := by
      have hmax : IsLocalMax (fun z => quadProfit c₁ z (q 1)) (q 0) :=
        Filter.eventually_of_mem (Ioi_mem_nhds hq0) fun z hz => by
          simpa [Function.update] using hopt 0 z hz
      have hder : HasDerivAt (fun z => quadProfit c₁ z (q 1))
          (((q 0 + q 1) - q 0) / (q 0 + q 1) ^ 2 - 2 * c₁ * q 0) (q 0) := by
        unfold quadProfit
        have hQne : q 0 + q 1 ≠ 0 := (add_pos hq0 hq1).ne'
        have h1 : HasDerivAt (fun z => z / (z + q 1))
            ((1 * (q 0 + q 1) - q 0 * 1) / (q 0 + q 1) ^ 2) (q 0) :=
          (hasDerivAt_id (q 0)).div ((hasDerivAt_id (q 0)).add_const (q 1)) hQne
        have h2 : HasDerivAt (fun z => c₁ * z ^ 2) (2 * c₁ * q 0) (q 0) := by
          simpa [mul_assoc, mul_comm, mul_left_comm] using
            ((hasDerivAt_pow 2 (q 0)).const_mul c₁)
        convert h1.fun_sub h2 using 1
        ring
      have hzero := IsLocalMax.hasDerivAt_eq_zero hmax hder
      unfold rationalFOC
      have hQne : q 0 + q 1 ≠ 0 := (add_pos hq0 hq1).ne'
      have hmul := congrArg (· * (q 0 + q 1) ^ 2) hzero
      field_simp [hQne] at hmul
      linarith
    have hfoc_q1 : rationalFOC c₂ (q 1) (q 0) = 0 := by
      have hmax : IsLocalMax (fun z => quadProfit c₂ z (q 0)) (q 1) :=
        Filter.eventually_of_mem (Ioi_mem_nhds hq1) fun z hz => by
          simpa [Function.update] using hopt 1 z hz
      have hder : HasDerivAt (fun z => quadProfit c₂ z (q 0))
          (((q 1 + q 0) - q 1) / (q 1 + q 0) ^ 2 - 2 * c₂ * q 1) (q 1) := by
        unfold quadProfit
        have hQne : q 1 + q 0 ≠ 0 := (add_pos hq1 hq0).ne'
        have h1 : HasDerivAt (fun z => z / (z + q 0))
            ((1 * (q 1 + q 0) - q 1 * 1) / (q 1 + q 0) ^ 2) (q 1) :=
          (hasDerivAt_id (q 1)).div ((hasDerivAt_id (q 1)).add_const (q 0)) hQne
        have h2 : HasDerivAt (fun z => c₂ * z ^ 2) (2 * c₂ * q 1) (q 1) := by
          simpa [mul_assoc, mul_comm, mul_left_comm] using
            ((hasDerivAt_pow 2 (q 1)).const_mul c₂)
        convert h1.fun_sub h2 using 1
        ring
      have hzero := IsLocalMax.hasDerivAt_eq_zero hmax hder
      unfold rationalFOC
      have hQne : q 1 + q 0 ≠ 0 := (add_pos hq1 hq0).ne'
      have hmul := congrArg (· * (q 1 + q 0) ^ 2) hzero
      field_simp [hQne] at hmul
      linarith
    unfold rationalFOC at hfoc_q0 hfoc_q1
    have hrel : c₁ * (q 0) ^ 2 = c₂ * (q 1) ^ 2 := by
      have h1 : q 0 * q 1 = 2 * c₁ * (q 0) ^ 2 * (q 0 + q 1) ^ 2 := by
        calc
          q 0 * q 1 = q 0 * (2 * c₁ * q 0 * (q 0 + q 1) ^ 2) := by
            congr 1; linarith
          _ = 2 * c₁ * (q 0) ^ 2 * (q 0 + q 1) ^ 2 := by ring
      have h2 : q 1 * q 0 = 2 * c₂ * (q 1) ^ 2 * (q 1 + q 0) ^ 2 := by
        calc
          q 1 * q 0 = q 1 * (2 * c₂ * q 1 * (q 1 + q 0) ^ 2) := by
            congr 1; linarith
          _ = 2 * c₂ * (q 1) ^ 2 * (q 1 + q 0) ^ 2 := by ring
      have hQsq : 2 * (q 0 + q 1) ^ 2 ≠ 0 := by positivity
      apply mul_left_cancel₀ hQsq
      linarith [show (q 0 + q 1) ^ 2 = (q 1 + q 0) ^ 2 by ring]
    have hlin_uv : Real.sqrt c₁ * q 0 = Real.sqrt c₂ * q 1 := by
      have hsq_eq : (Real.sqrt c₁ * q 0) ^ 2 = (Real.sqrt c₂ * q 1) ^ 2 := by
        calc
          (Real.sqrt c₁ * q 0) ^ 2 = (Real.sqrt c₁) ^ 2 * (q 0) ^ 2 := by ring
          _ = c₁ * (q 0) ^ 2 := by rw [Real.sq_sqrt hc₁.le]
          _ = c₂ * (q 1) ^ 2 := hrel
          _ = (Real.sqrt c₂) ^ 2 * (q 1) ^ 2 := by rw [Real.sq_sqrt hc₂.le]
          _ = (Real.sqrt c₂ * q 1) ^ 2 := by ring
      have hp1 : 0 < Real.sqrt c₁ * q 0 := mul_pos (Real.sqrt_pos.mpr hc₁) hq0
      have hp2 : 0 < Real.sqrt c₂ * q 1 := mul_pos (Real.sqrt_pos.mpr hc₂) hq1
      nlinarith
    have hQ4 : (q 0 + q 1) ^ 4 = ((quadEq c₁ c₂).1 + (quadEq c₁ c₂).2) ^ 4 := by
      have hsum_sq := quadEq_sum_sq hc₁ hc₂
      have hu : (Real.sqrt c₁) ^ 2 = c₁ := Real.sq_sqrt hc₁.le
      have hv : (Real.sqrt c₂) ^ 2 = c₂ := Real.sq_sqrt hc₂.le
      have hu_ne : Real.sqrt c₁ ≠ 0 := (Real.sqrt_pos.mpr hc₁).ne'
      have hv_ne : Real.sqrt c₂ ≠ 0 := (Real.sqrt_pos.mpr hc₂).ne'
      have hq1_expr : q 1 = Real.sqrt c₁ / Real.sqrt c₂ * q 0 := by
        field_simp [hv_ne]
        linarith
      have h1 : q 1 - 2 * c₁ * q 0 * (q 0 + q 1) ^ 2 = 0 := hfoc_q0
      rw [hq1_expr] at h1 ⊢
      have hq0_ne : q 0 ≠ 0 := hq0.ne'
      have hQ2 : (q 0 + Real.sqrt c₁ / Real.sqrt c₂ * q 0) ^ 2 =
          1 / (2 * Real.sqrt c₁ * Real.sqrt c₂) := by
        have hfac : q 0 * (Real.sqrt c₁ / Real.sqrt c₂ -
            2 * c₁ * (q 0 + Real.sqrt c₁ / Real.sqrt c₂ * q 0) ^ 2) = 0 := by
          linarith
        have hzero2 := (mul_eq_zero.mp hfac).resolve_left hq0_ne
        field_simp [hu_ne, hv_ne] at hzero2 ⊢
        have hfac2 : Real.sqrt c₁ *
            (Real.sqrt c₂ - 2 * Real.sqrt c₁ * q 0 ^ 2 * (Real.sqrt c₂ + Real.sqrt c₁) ^ 2) =
            0 := by
          have hc1_id : 2 * c₁ * q 0 ^ 2 * (Real.sqrt c₂ + Real.sqrt c₁) ^ 2 =
              2 * Real.sqrt c₁ ^ 2 * q 0 ^ 2 * (Real.sqrt c₂ + Real.sqrt c₁) ^ 2 := by
            rw [hu]
          linear_combination hzero2 + hc1_id
        have hzero3 := (mul_eq_zero.mp hfac2).resolve_left hu_ne
        linarith
      calc
        (q 0 + Real.sqrt c₁ / Real.sqrt c₂ * q 0) ^ 4
            = ((q 0 + Real.sqrt c₁ / Real.sqrt c₂ * q 0) ^ 2) ^ 2 := by ring
        _ = (1 / (2 * Real.sqrt c₁ * Real.sqrt c₂)) ^ 2 := by rw [hQ2]
        _ = (((quadEq c₁ c₂).1 + (quadEq c₁ c₂).2) ^ 2) ^ 2 := by rw [hsum_sq]
        _ = ((quadEq c₁ c₂).1 + (quadEq c₁ c₂).2) ^ 4 := by ring
    have hQ_eq : q 0 + q 1 = (quadEq c₁ c₂).1 + (quadEq c₁ c₂).2 := by
      have hQpos1 : 0 < q 0 + q 1 := add_pos hq0 hq1
      have hQpos2 : 0 < (quadEq c₁ c₂).1 + (quadEq c₁ c₂).2 := add_pos hpos.1 hpos.2
      have hsq2 : (q 0 + q 1) ^ 2 = ((quadEq c₁ c₂).1 + (quadEq c₁ c₂).2) ^ 2 := by
        nlinarith [sq_pos_of_pos hQpos1, sq_pos_of_pos hQpos2]
      nlinarith
    have hu_pos : 0 < Real.sqrt c₁ := Real.sqrt_pos.mpr hc₁
    have hv_pos : 0 < Real.sqrt c₂ := Real.sqrt_pos.mpr hc₂
    have hq0_final : q 0 = (quadEq c₁ c₂).1 := by
      have hlin_eq : Real.sqrt c₁ * (quadEq c₁ c₂).1 = Real.sqrt c₂ * (quadEq c₁ c₂).2 := by
        unfold quadEq; ring
      nlinarith
    exact ⟨hq0_final, by linarith⟩
  · rintro ⟨hq0, hq1⟩
    refine ⟨fun i => ?_, fun i z hz => ?_⟩
    · fin_cases i
      · simpa [hq0] using hpos.1
      · simpa [hq1] using hpos.2
    · fin_cases i
      · simp only [Fin.zero_eta, quadGamePayoff_zero, Function.update_self,
          Function.update_of_ne one_ne_zero, hq0, hq1]
        exact quadProfit_le_of_foc hc₁ hpos.2 hz hpos.1 hfoc1
      · simp only [Fin.mk_one, quadGamePayoff_one, Function.update_self,
          Function.update_of_ne zero_ne_one, hq0, hq1]
        exact quadProfit_le_of_foc hc₂ hpos.1 hz hpos.2 hfoc2

/-- Fixed-point uniqueness for all five quadratic-cost Cournot models: for
$c_1, c_2, K, K_1, K_2 > 0$ and $0 < L < 1$, a positive point $q \in \mathbb{R}_{>0}^2$ is a
fixed point of `stepGR`, `stepGB`, `stepGL`, `stepGA`, or `stepGG` if and only if
$q = quadEq\; c_1\; c_2$. -/
theorem fixedPoint_quad_iff {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (q : ℝ × ℝ)
    (hq₁ : 0 < q.1) (hq₂ : 0 < q.2) :
    (∀ K > 0, stepGR c₁ c₂ K q = q ↔ q = quadEq c₁ c₂) ∧
    (∀ K > 0, stepGB c₁ c₂ K q = q ↔ q = quadEq c₁ c₂) ∧
    (∀ K > 0, stepGL c₁ c₂ K q = q ↔ q = quadEq c₁ c₂) ∧
    (∀ K > 0, ∀ L, 0 < L → L < 1 → (stepGA c₁ c₂ K L q = q ↔ q = quadEq c₁ c₂)) ∧
    (∀ K₁ > 0, ∀ K₂ > 0, stepGG c₁ c₂ K₁ K₂ q = q ↔ q = quadEq c₁ c₂) := by
  have hQne : q.1 + q.2 ≠ 0 := (add_pos hq₁ hq₂).ne'
  have hg1_iff : gradTerm c₁ q.1 q.2 = 0 ↔ rationalFOC c₁ q.1 q.2 = 0 := by
    unfold gradTerm rationalFOC
    constructor
    · intro h
      have hmul := congrArg (· * (q.1 + q.2) ^ 2) h
      field_simp [hQne] at hmul
      have hfac : q.1 * (q.2 - 2 * c₁ * q.1 * (q.1 + q.2) ^ 2) = 0 := by linarith
      exact (mul_eq_zero.mp hfac).resolve_left hq₁.ne'
    · intro h
      field_simp [hQne]
      have hfac : q.1 * (q.2 - 2 * c₁ * q.1 * (q.1 + q.2) ^ 2) = 0 := by rw [h, mul_zero]
      linarith
  have hg2_iff : gradTerm c₂ q.2 q.1 = 0 ↔ rationalFOC c₂ q.2 q.1 = 0 := by
    unfold gradTerm rationalFOC
    have hQ2ne : q.2 + q.1 ≠ 0 := (add_pos hq₂ hq₁).ne'
    constructor
    · intro h
      have hmul := congrArg (· * (q.2 + q.1) ^ 2) h
      field_simp [hQ2ne] at hmul
      have hfac : q.2 * (q.1 - 2 * c₂ * q.2 * (q.2 + q.1) ^ 2) = 0 := by linarith
      exact (mul_eq_zero.mp hfac).resolve_left hq₂.ne'
    · intro h
      field_simp [hQ2ne]
      have hfac : q.2 * (q.1 - 2 * c₂ * q.2 * (q.2 + q.1) ^ 2) = 0 := by rw [h, mul_zero]
      linarith
  have hchar : gradTerm c₁ q.1 q.2 = 0 ∧ gradTerm c₂ q.2 q.1 = 0 ↔ q = quadEq c₁ c₂ := by
    constructor
    · rintro ⟨hg1, hg2⟩
      have hf1 := hg1_iff.mp hg1
      have hf2 := hg2_iff.mp hg2
      have hne : GameTheory.IsNashEquilibriumOn (fun _ => Set.Ioi (0 : ℝ))
          (quadGamePayoff c₁ c₂) ![q.1, q.2] := by
        refine ⟨fun i => ?_, fun i z hz => ?_⟩
        · fin_cases i <;> assumption
        · fin_cases i
          · simp only [Fin.zero_eta, quadGamePayoff_zero, Function.update_self,
              Function.update_of_ne one_ne_zero, Matrix.cons_val_zero, Matrix.cons_val_one]
            exact quadProfit_le_of_foc hc₁ hq₂ hz hq₁ hf1
          · simp only [Fin.mk_one, quadGamePayoff_one, Function.update_self,
              Function.update_of_ne zero_ne_one, Matrix.cons_val_zero, Matrix.cons_val_one]
            exact quadProfit_le_of_foc hc₂ hq₁ hz hq₂ hf2
      have hpair := (isNashEquilibriumOn_quadGamePayoff_iff hc₁ hc₂ ![q.1, q.2]).mp hne
      exact Prod.ext hpair.1 hpair.2
    · rintro rfl
      exact gradTerm_quadEq hc₁ hc₂
  have hlma_iff : lmaResp c₂ q.2 q.1 = q.2 ↔ rationalFOC c₂ q.2 q.1 = 0 := by
    unfold lmaResp rationalFOC
    have hden : 2 * (1 + c₂ * (q.2 + q.1) ^ 2) ≠ 0 := by positivity
    rw [div_eq_iff hden]
    constructor <;> intro h <;> linarith
  have hrat_iff : rationalResp c₂ q.1 = q.2 ↔ rationalFOC c₂ q.2 q.1 = 0 := by
    constructor
    · intro h
      rw [← h]
      exact rationalFOC_rationalResp hc₂ hq₁
    · intro h
      exact (rationalResp_unique hc₂ hq₁ hq₂ h).symm
  have hstep1 : ∀ K > 0, q.1 + K * gradTerm c₁ q.1 q.2 = q.1 ↔ gradTerm c₁ q.1 q.2 = 0 := by
    intro K hK
    constructor
    · intro h
      have : K * gradTerm c₁ q.1 q.2 = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hK.ne'
    · intro h
      rw [h, mul_zero, add_zero]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro K hK
    unfold stepGR
    rw [Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2⟩
      rw [h1] at h2
      exact hchar.mp ⟨(hstep1 K hK).mp h1, hg2_iff.mpr (hrat_iff.mp h2)⟩
    · intro hq
      rcases hchar.mpr hq with ⟨hg1, hg2⟩
      have h1 := (hstep1 K hK).mpr hg1
      refine ⟨h1, ?_⟩
      rw [h1]
      exact hrat_iff.mpr (hg2_iff.mp hg2)
  · intro K hK
    unfold stepGB
    rw [Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2⟩
      exact hchar.mp ⟨(hstep1 K hK).mp h1, hg2_iff.mpr (hrat_iff.mp h2)⟩
    · intro hq
      rcases hchar.mpr hq with ⟨hg1, hg2⟩
      exact ⟨(hstep1 K hK).mpr hg1, hrat_iff.mpr (hg2_iff.mp hg2)⟩
  · intro K hK
    unfold stepGL
    rw [Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2⟩
      exact hchar.mp ⟨(hstep1 K hK).mp h1, hg2_iff.mpr (hlma_iff.mp h2)⟩
    · intro hq
      rcases hchar.mpr hq with ⟨hg1, hg2⟩
      exact ⟨(hstep1 K hK).mpr hg1, hlma_iff.mpr (hg2_iff.mp hg2)⟩
  · intro K hK L hL _
    unfold stepGA
    rw [Prod.mk.injEq]
    have hL_iff : (1 - L) * q.2 + L * rationalResp c₂ q.1 = q.2 ↔ rationalResp c₂ q.1 = q.2 := by
      constructor
      · intro h
        have : L * (rationalResp c₂ q.1 - q.2) = 0 := by linarith
        have := (mul_eq_zero.mp this).resolve_left hL.ne'
        linarith
      · intro h
        rw [h]; ring
    constructor
    · rintro ⟨h1, h2⟩
      exact hchar.mp ⟨(hstep1 K hK).mp h1, hg2_iff.mpr (hrat_iff.mp (hL_iff.mp h2))⟩
    · intro hq
      rcases hchar.mpr hq with ⟨hg1, hg2⟩
      exact ⟨(hstep1 K hK).mpr hg1, hL_iff.mpr (hrat_iff.mpr (hg2_iff.mp hg2))⟩
  · intro K₁ hK₁ K₂ hK₂
    unfold stepGG
    rw [Prod.mk.injEq]
    have hstep2 : q.2 + K₂ * gradTerm c₂ q.2 q.1 = q.2 ↔ gradTerm c₂ q.2 q.1 = 0 := by
      constructor
      · intro h
        have : K₂ * gradTerm c₂ q.2 q.1 = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_left hK₂.ne'
      · intro h
        rw [h, mul_zero, add_zero]
    rw [hstep1 K₁ hK₁, hstep2]
    exact hchar

/-! ### Linear-Cost Nash Equilibrium and Fixed-Point Uniqueness -/

private lemma linProfit_le_of_foc {c y q qStar : ℝ} (hc : 0 < c) (hy : 0 < y)
    (hq : 0 < q) (hqStar : 0 < qStar) (hfoc : y / (qStar + y) ^ 2 - c = 0) :
    linProfit c q y ≤ linProfit c qStar y := by
  unfold linProfit
  have hQ : 0 < q + y := add_pos hq hy
  have hQStar : 0 < qStar + y := add_pos hqStar hy
  have hdiff : qStar / (qStar + y) - c * qStar - (q / (q + y) - c * q) =
      c * (q - qStar) ^ 2 / (q + y) := by
    have hraw : qStar / (qStar + y) - c * qStar - (q / (q + y) - c * q) =
        (c * (q - qStar) ^ 2 -
          (q - qStar) * (qStar + y) * (y / (qStar + y) ^ 2 - c)) / (q + y) := by
      field_simp [hQStar.ne', hQ.ne']
      ring
    rw [hraw, hfoc, mul_zero, sub_zero]
  have hnonneg : 0 ≤ c * (q - qStar) ^ 2 / (q + y) := by positivity
  linarith

/-- Characterization of positive pure Nash equilibria of the linear-cost Cournot duopoly game:
`linEq c₁ c₂ = (c₂/(c₁+c₂)^2, c₁/(c₁+c₂)^2)` is the unique equilibrium. -/
theorem isNashEquilibriumOn_linGamePayoff_iff {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (q : Fin 2 → ℝ) :
    GameTheory.IsNashEquilibriumOn (fun _ => Set.Ioi (0 : ℝ)) (linGamePayoff c₁ c₂) q ↔
      q 0 = (linEq c₁ c₂).1 ∧ q 1 = (linEq c₁ c₂).2 := by
  have hpos := linEq_pos hc₁ hc₂
  have hsum_eq : (linEq c₁ c₂).1 + (linEq c₁ c₂).2 = 1 / (c₁ + c₂) := by
    unfold linEq
    have hne : c₁ + c₂ ≠ 0 := (add_pos hc₁ hc₂).ne'
    field_simp [hne]
    ring
  have hfoc1 : (linEq c₁ c₂).2 / ((linEq c₁ c₂).1 + (linEq c₁ c₂).2) ^ 2 - c₁ = 0 := by
    rw [hsum_eq]
    unfold linEq
    have hne : c₁ + c₂ ≠ 0 := (add_pos hc₁ hc₂).ne'
    field_simp [hne]
    ring
  have hfoc2 : (linEq c₁ c₂).1 / ((linEq c₁ c₂).2 + (linEq c₁ c₂).1) ^ 2 - c₂ = 0 := by
    rw [add_comm, hsum_eq]
    unfold linEq
    have hne : c₁ + c₂ ≠ 0 := (add_pos hc₁ hc₂).ne'
    field_simp [hne]
    ring
  constructor
  · intro hne
    rcases hne with ⟨hmem, hopt⟩
    have hq0 : 0 < q 0 := hmem 0
    have hq1 : 0 < q 1 := hmem 1
    have hQne : q 0 + q 1 ≠ 0 := (add_pos hq0 hq1).ne'
    have h0 : q 1 / (q 0 + q 1) ^ 2 - c₁ = 0 := by
      have hmax : IsLocalMax (fun z => linProfit c₁ z (q 1)) (q 0) :=
        Filter.eventually_of_mem (Ioi_mem_nhds hq0) fun z hz => by
          simpa [Function.update] using hopt 0 z hz
      have hder : HasDerivAt (fun z => linProfit c₁ z (q 1))
          (((q 0 + q 1) - q 0) / (q 0 + q 1) ^ 2 - c₁) (q 0) := by
        unfold linProfit
        have h1 : HasDerivAt (fun z => z / (z + q 1))
            ((1 * (q 0 + q 1) - q 0 * 1) / (q 0 + q 1) ^ 2) (q 0) :=
          (hasDerivAt_id (q 0)).div ((hasDerivAt_id (q 0)).add_const (q 1)) hQne
        have h2 : HasDerivAt (fun z => c₁ * z) c₁ (q 0) := by
          simpa using (hasDerivAt_id (q 0)).const_mul c₁
        convert h1.fun_sub h2 using 1
        ring
      have hz := IsLocalMax.hasDerivAt_eq_zero hmax hder
      convert hz using 2
      ring
    have h1 : q 0 / (q 0 + q 1) ^ 2 - c₂ = 0 := by
      have hmax : IsLocalMax (fun z => linProfit c₂ z (q 0)) (q 1) :=
        Filter.eventually_of_mem (Ioi_mem_nhds hq1) fun z hz => by
          simpa [Function.update] using hopt 1 z hz
      have hder : HasDerivAt (fun z => linProfit c₂ z (q 0))
          (((q 1 + q 0) - q 1) / (q 1 + q 0) ^ 2 - c₂) (q 1) := by
        unfold linProfit
        have hQ2ne : q 1 + q 0 ≠ 0 := (add_pos hq1 hq0).ne'
        have h1' : HasDerivAt (fun z => z / (z + q 0))
            ((1 * (q 1 + q 0) - q 1 * 1) / (q 1 + q 0) ^ 2) (q 1) :=
          (hasDerivAt_id (q 1)).div ((hasDerivAt_id (q 1)).add_const (q 0)) hQ2ne
        have h2' : HasDerivAt (fun z => c₂ * z) c₂ (q 1) := by
          simpa using (hasDerivAt_id (q 1)).const_mul c₂
        convert h1'.fun_sub h2' using 1
        ring
      have hz := IsLocalMax.hasDerivAt_eq_zero hmax hder
      convert hz using 2
      ring
    have hsum_val : (q 0 + q 1) / (q 0 + q 1) ^ 2 = c₁ + c₂ := by
      have hadd : (q 1 + q 0) / (q 0 + q 1) ^ 2 = c₁ + c₂ := by
        rw [add_div]
        linarith
      rwa [add_comm (q 1) (q 0)] at hadd
    have hQ_inv : q 0 + q 1 = 1 / (c₁ + c₂) := by
      have hne_c : c₁ + c₂ ≠ 0 := (add_pos hc₁ hc₂).ne'
      field_simp [hQne, hne_c] at hsum_val ⊢
      linarith
    have hq1_eq : q 1 = c₁ / (c₁ + c₂) ^ 2 := by
      have hne_c : c₁ + c₂ ≠ 0 := (add_pos hc₁ hc₂).ne'
      have : q 1 = c₁ * (q 0 + q 1) ^ 2 := by
        field_simp [hQne] at h0
        linarith
      rw [this, hQ_inv]
      field_simp [hne_c]
    have hq0_eq : q 0 = c₂ / (c₁ + c₂) ^ 2 := by
      have hne_c : c₁ + c₂ ≠ 0 := (add_pos hc₁ hc₂).ne'
      have : q 0 = c₂ * (q 0 + q 1) ^ 2 := by
        field_simp [hQne] at h1
        linarith
      rw [this, hQ_inv]
      field_simp [hne_c]
    exact ⟨hq0_eq, hq1_eq⟩
  · rintro ⟨hq0, hq1⟩
    refine ⟨fun i => ?_, fun i z hz => ?_⟩
    · fin_cases i
      · simpa [hq0] using hpos.1
      · simpa [hq1] using hpos.2
    · fin_cases i
      · simp only [Fin.zero_eta, linGamePayoff_zero, Function.update_self,
          Function.update_of_ne one_ne_zero, hq0, hq1]
        exact linProfit_le_of_foc hc₁ hpos.2 hz hpos.1 hfoc1
      · simp only [Fin.mk_one, linGamePayoff_one, Function.update_self,
          Function.update_of_ne zero_ne_one, hq0, hq1]
        exact linProfit_le_of_foc hc₂ hpos.1 hz hpos.2 hfoc2

/-- Fixed-point uniqueness for all five linear-cost Cournot models: for $c_1, c_2, K, K_1, K_2 > 0$
and $0 < L < 1$, a positive point $q \in \mathbb{R}_{>0}^2$ is a fixed point of `linStepGR`,
`linStepGB`, `linStepGL`, `linStepGA`, or `linStepGG` if and only if $q = linEq\; c_1\; c_2$. -/
theorem fixedPoint_lin_iff {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (q : ℝ × ℝ)
    (hq₁ : 0 < q.1) (hq₂ : 0 < q.2) :
    (∀ K > 0, linStepGR c₁ c₂ K q = q ↔ q = linEq c₁ c₂) ∧
    (∀ K > 0, linStepGB c₁ c₂ K q = q ↔ q = linEq c₁ c₂) ∧
    (∀ K > 0, linStepGL c₁ c₂ K q = q ↔ q = linEq c₁ c₂) ∧
    (∀ K > 0, ∀ L, 0 < L → L < 1 → (linStepGA c₁ c₂ K L q = q ↔ q = linEq c₁ c₂)) ∧
    (∀ K₁ > 0, ∀ K₂ > 0, linStepGG c₁ c₂ K₁ K₂ q = q ↔ q = linEq c₁ c₂) := by
  have hg1_iff : linGradTerm c₁ q.1 q.2 = 0 ↔ q.2 / (q.1 + q.2) ^ 2 - c₁ = 0 := by
    unfold linGradTerm
    exact ⟨fun h => (mul_eq_zero.mp h).resolve_left hq₁.ne', fun h => by rw [h, mul_zero]⟩
  have hg2_iff : linGradTerm c₂ q.2 q.1 = 0 ↔ q.1 / (q.2 + q.1) ^ 2 - c₂ = 0 := by
    unfold linGradTerm
    exact ⟨fun h => (mul_eq_zero.mp h).resolve_left hq₂.ne', fun h => by rw [h, mul_zero]⟩
  have hchar : linGradTerm c₁ q.1 q.2 = 0 ∧ linGradTerm c₂ q.2 q.1 = 0 ↔ q = linEq c₁ c₂ := by
    constructor
    · rintro ⟨hg1, hg2⟩
      have hf1 := hg1_iff.mp hg1
      have hf2 := hg2_iff.mp hg2
      have hne : GameTheory.IsNashEquilibriumOn (fun _ => Set.Ioi (0 : ℝ))
          (linGamePayoff c₁ c₂) ![q.1, q.2] := by
        refine ⟨fun i => ?_, fun i z hz => ?_⟩
        · fin_cases i <;> assumption
        · fin_cases i
          · simp only [Fin.zero_eta, linGamePayoff_zero, Function.update_self,
              Function.update_of_ne one_ne_zero, Matrix.cons_val_zero, Matrix.cons_val_one]
            exact linProfit_le_of_foc hc₁ hq₂ hz hq₁ hf1
          · simp only [Fin.mk_one, linGamePayoff_one, Function.update_self,
              Function.update_of_ne zero_ne_one, Matrix.cons_val_zero, Matrix.cons_val_one]
            exact linProfit_le_of_foc hc₂ hq₁ hz hq₂ hf2
      have hpair := (isNashEquilibriumOn_linGamePayoff_iff hc₁ hc₂ ![q.1, q.2]).mp hne
      exact Prod.ext hpair.1 hpair.2
    · rintro rfl
      have hsum : (linEq c₁ c₂).1 + (linEq c₁ c₂).2 = 1 / (c₁ + c₂) := by
        unfold linEq
        have hne : c₁ + c₂ ≠ 0 := (add_pos hc₁ hc₂).ne'
        field_simp [hne]
        ring
      rw [hg1_iff, hg2_iff, add_comm (linEq c₁ c₂).2, hsum]
      unfold linEq
      have hne : c₁ + c₂ ≠ 0 := (add_pos hc₁ hc₂).ne'
      constructor <;> · field_simp [hne]; ring
  have hrat_iff : linRationalResp c₂ q.1 = q.2 ↔ q.1 / (q.2 + q.1) ^ 2 - c₂ = 0 := by
    unfold linRationalResp
    have hQ2 : 0 < q.2 + q.1 := add_pos hq₂ hq₁
    constructor
    · intro h
      have hsq_eq : Real.sqrt (q.1 / c₂) = q.2 + q.1 := by linarith
      have hdiv : q.1 / c₂ = (q.2 + q.1) ^ 2 := by
        rw [← hsq_eq, Real.sq_sqrt (by positivity)]
      field_simp [hc₂.ne', hQ2.ne'] at hdiv ⊢
      linarith
    · intro h
      have hdiv : q.1 / c₂ = (q.2 + q.1) ^ 2 := by
        field_simp [hc₂.ne', hQ2.ne'] at h ⊢
        linarith
      rw [hdiv, Real.sqrt_sq hQ2.le]
      ring
  have hlma_iff : linLmaResp c₂ q.2 q.1 = q.2 ↔ q.1 / (q.2 + q.1) ^ 2 - c₂ = 0 := by
    unfold linLmaResp
    have hQ2ne : q.2 + q.1 ≠ 0 := (add_pos hq₂ hq₁).ne'
    constructor
    · intro h
      have h1 : (q.2 + q.1) * (1 - c₂ * (q.2 + q.1)) = q.2 := by linarith
      have h2 : q.1 - c₂ * (q.2 + q.1) ^ 2 = 0 := by linarith [show
        (q.2 + q.1) * (1 - c₂ * (q.2 + q.1)) - q.2 = q.1 - c₂ * (q.2 + q.1) ^ 2 by ring]
      field_simp [hQ2ne]
      linarith
    · intro h
      have h2 : q.1 - c₂ * (q.2 + q.1) ^ 2 = 0 := by
        field_simp [hQ2ne] at h
        linarith
      linarith [show (q.2 + q.1) * (1 - c₂ * (q.2 + q.1)) - q.2 =
        q.1 - c₂ * (q.2 + q.1) ^ 2 by ring]
  have hstep1 : ∀ K > 0, q.1 + K * linGradTerm c₁ q.1 q.2 = q.1 ↔ linGradTerm c₁ q.1 q.2 = 0 := by
    intro K hK
    constructor
    · intro h
      have : K * linGradTerm c₁ q.1 q.2 = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hK.ne'
    · intro h
      rw [h, mul_zero, add_zero]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro K hK
    unfold linStepGR
    rw [Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2⟩
      rw [h1] at h2
      exact hchar.mp ⟨(hstep1 K hK).mp h1, hg2_iff.mpr (hrat_iff.mp h2)⟩
    · intro hq
      rcases hchar.mpr hq with ⟨hg1, hg2⟩
      have h1 := (hstep1 K hK).mpr hg1
      refine ⟨h1, ?_⟩
      rw [h1]
      exact hrat_iff.mpr (hg2_iff.mp hg2)
  · intro K hK
    unfold linStepGB
    rw [Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2⟩
      exact hchar.mp ⟨(hstep1 K hK).mp h1, hg2_iff.mpr (hrat_iff.mp h2)⟩
    · intro hq
      rcases hchar.mpr hq with ⟨hg1, hg2⟩
      exact ⟨(hstep1 K hK).mpr hg1, hrat_iff.mpr (hg2_iff.mp hg2)⟩
  · intro K hK
    unfold linStepGL
    rw [Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2⟩
      exact hchar.mp ⟨(hstep1 K hK).mp h1, hg2_iff.mpr (hlma_iff.mp h2)⟩
    · intro hq
      rcases hchar.mpr hq with ⟨hg1, hg2⟩
      exact ⟨(hstep1 K hK).mpr hg1, hlma_iff.mpr (hg2_iff.mp hg2)⟩
  · intro K hK L hL _
    unfold linStepGA
    rw [Prod.mk.injEq]
    have hL_iff : (1 - L) * q.2 + L * linRationalResp c₂ q.1 = q.2 ↔
        linRationalResp c₂ q.1 = q.2 := by
      constructor
      · intro h
        have : L * (linRationalResp c₂ q.1 - q.2) = 0 := by linarith
        have := (mul_eq_zero.mp this).resolve_left hL.ne'
        linarith
      · intro h
        rw [h]; ring
    constructor
    · rintro ⟨h1, h2⟩
      exact hchar.mp ⟨(hstep1 K hK).mp h1, hg2_iff.mpr (hrat_iff.mp (hL_iff.mp h2))⟩
    · intro hq
      rcases hchar.mpr hq with ⟨hg1, hg2⟩
      exact ⟨(hstep1 K hK).mpr hg1, hL_iff.mpr (hrat_iff.mpr (hg2_iff.mp hg2))⟩
  · intro K₁ hK₁ K₂ hK₂
    unfold linStepGG
    rw [Prod.mk.injEq]
    have hstep2 : q.2 + K₂ * linGradTerm c₂ q.2 q.1 = q.2 ↔ linGradTerm c₂ q.2 q.1 = 0 := by
      constructor
      · intro h
        have : K₂ * linGradTerm c₂ q.2 q.1 = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_left hK₂.ne'
      · intro h
        rw [h, mul_zero, add_zero]
    rw [hstep1 K₁ hK₁, hstep2]
    exact hchar

end

end Papers.arxiv_2203_09972

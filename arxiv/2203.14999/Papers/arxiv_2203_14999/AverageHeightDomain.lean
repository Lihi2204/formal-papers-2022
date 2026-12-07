module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helmut Prodinger, "Partial Skew Motzkin
   Paths", arXiv:2203.14999 (v2), https://arxiv.org/abs/2203.14999. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_14999.Defs
public import Papers.arxiv_2203_14999.BoundedHeight
public import Papers.arxiv_2203_14999.Asymptotics
public import Papers.arxiv_2203_14999.LogTransfer
public import PaperLib.Combinatorics.Analytic.DeltaDomain
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5 Constants and $\Delta$-Domain Contraction for Average Height

This module provides the exact constants, verified numerical bounds, analytic tail functions,
and Flajolet–Odlyzko $\Delta$-domain contraction theorem for Section 5 of Helmut Prodinger,
*Partial Skew Motzkin Paths* (`arXiv:2203.14999v2`, `main.tex:421-459`), working under standard
Lean axioms:

1. **Exact Section 5 constants and verified numerical bounds**: `cLead`, `cL0`, `cOm`, `cRatio1`,
   `cExp`, `cLog`, and `cAvgHeight`, matching the digits reported in `main.tex:423-458`.
2. **Analytic continuation setup**: definitions of `omAnalytic`, `A_analytic`, `Q_analytic`,
   `qAnalytic`, `bAnalytic`, `prefAnalytic`, `sGtAnalytic`, and `totalHeightAnalytic`, together
   with global denominator nonvanishing and algebraic factorizations.
3. **Key domain theorem**: `exists_avgHeightDeltaRadius` and `avgHeightR`, showing that
   `‖qAnalytic z‖ < 1` and `‖bAnalytic z‖ < 1` throughout
   `rescaledDeltaDomain (rho : ℂ) (π / 4) avgHeightR` with `1 < avgHeightR ≤ 11 / 10`.
-/

public section

namespace Papers.arxiv_2203_14999

open Filter Topology Asymptotics Combinatorics.Analytic
open scoped Topology Asymptotics

/-! ### Exact Section 5 Constants and Verified Numerical Bounds -/

/-- Leading square-root prefactor `2 * c1 ≈ 18.8549862752` (`main.tex:423`). -/
noncomputable def cLead : ℝ := 2 * c1

/-- Constant term `1 + rho ^ 3 + rho ^ 2 - rho = 2 - 4 * rho ≈ 0.8176090299` in `λ₁, λ₂`
(`main.tex:427`). -/
noncomputable def cL0 : ℝ := 1 + rho ^ 3 + rho ^ 2 - rho

/-- Square-root coefficient `(1 + rho) * sqrt(cRad) ≈ 2.1345121405` in `ω(z)` (`main.tex:427`). -/
noncomputable def cOm : ℝ := (1 + rho) * Real.sqrt cRad

/-- Ratio `cOm / cL0 ≈ 2.6106758394` (`main.tex:429`). -/
noncomputable def cRatio1 : ℝ := cOm / cL0

/-- Exponential rate constant `2 * cRatio1 ≈ 5.2213516789` (`main.tex:431-432`). -/
noncomputable def cExp : ℝ := 2 * cRatio1

/-- Logarithmic singularity coefficient `c1 / cExp ≈ 1.8055656308` (`main.tex:448-453`). -/
noncomputable def cLog : ℝ := c1 / cExp

/-- Average height constant `2 / (cExp * sqrt(rho)) ≈ 0.7045251377` (`main.tex:458`). -/
noncomputable def cAvgHeight : ℝ := 2 / (cExp * Real.sqrt rho)

/-- Definitional expansion of `cLead`. -/
theorem cLead_def : cLead = 2 * c1 := by rfl

/-- Definitional expansion of `cL0`. -/
theorem cL0_def : cL0 = 1 + rho ^ 3 + rho ^ 2 - rho := by rfl

/-- Definitional expansion of `cOm`. -/
theorem cOm_def : cOm = (1 + rho) * Real.sqrt cRad := by rfl

/-- Definitional expansion of `cRatio1`. -/
theorem cRatio1_def : cRatio1 = cOm / cL0 := by rfl

/-- Definitional expansion of `cExp`. -/
theorem cExp_def : cExp = 2 * cRatio1 := by rfl

/-- Definitional expansion of `cLog`. -/
theorem cLog_def : cLog = c1 / cExp := by rfl

/-- Definitional expansion of `cAvgHeight`. -/
theorem cAvgHeight_def : cAvgHeight = 2 / (cExp * Real.sqrt rho) := by rfl

/-- Linear identity `cL0 = 2 - 4 * rho` from the defining cubic equation of `rho`. -/
theorem cL0_eq_two_sub_four_rho : cL0 = 2 - 4 * rho := by
  rw [cL0_def]
  linarith [cubicPoly_rho]

/-- Positivity of `cLead`. -/
theorem cLead_pos : 0 < cLead := by
  rw [cLead_def]; linarith [c1_pos]

/-- Positivity of `cL0`. -/
theorem cL0_pos : 0 < cL0 := by
  rw [cL0_eq_two_sub_four_rho]
  linarith [rho_bounds.2]

/-- Positivity of `cOm`. -/
theorem cOm_pos : 0 < cOm := by
  rw [cOm_def]
  exact mul_pos (by linarith [rho_pos]) (Real.sqrt_pos.mpr cRad_pos)

/-- Positivity of `cRatio1`. -/
theorem cRatio1_pos : 0 < cRatio1 :=
  div_pos cOm_pos cL0_pos

/-- Positivity of `cExp`. -/
theorem cExp_pos : 0 < cExp := by
  rw [cExp_def]; linarith [cRatio1_pos]

/-- Positivity of `cLog`. -/
theorem cLog_pos : 0 < cLog :=
  div_pos c1_pos cExp_pos

/-- Positivity of `cAvgHeight`. -/
theorem cAvgHeight_pos : 0 < cAvgHeight := by
  rw [cAvgHeight_def]
  exact div_pos two_pos (mul_pos cExp_pos (Real.sqrt_pos.mpr rho_pos))

/-- Rational simplification `cLog = cL0 / (4 * rho ^ 2 * (1 + rho))`. -/
theorem cLog_eq_cL0_div : cLog = cL0 / (4 * rho ^ 2 * (1 + rho)) := by
  rw [cLog_def, cExp_def, cRatio1_def, cOm_def, c1_def]
  have hsqrt : Real.sqrt cRad ≠ 0 := (Real.sqrt_pos.mpr cRad_pos).ne'
  have hrho : rho ≠ 0 := rho_pos.ne'
  have h1rho : 1 + rho ≠ 0 := by linarith [rho_pos]
  have hL0 : cL0 ≠ 0 := cL0_pos.ne'
  field_simp [hsqrt, hrho, h1rho, hL0]
  ring

/-- Relation `2 * cLog / c2 = cAvgHeight`. -/
theorem two_mul_cLog_div_c2 : 2 * cLog / c2 = cAvgHeight := by
  rw [cLog_def, c2_def, cAvgHeight_def]
  have hc1 : c1 ≠ 0 := c1_pos.ne'
  have hcExp : cExp ≠ 0 := cExp_pos.ne'
  have hsqrt : Real.sqrt rho ≠ 0 := (Real.sqrt_pos.mpr rho_pos).ne'
  field_simp [hc1, hcExp, hsqrt]

/-- Verified numerical bounds `18.8549862 < cLead < 18.8549863` (`main.tex:423`). -/
theorem cLead_bounds :
    (188549862 / 10000000 : ℝ) < cLead ∧ cLead < (188549863 / 10000000 : ℝ) := by
  rw [cLead_def]
  obtain ⟨hlo, hhi⟩ := c1_bounds
  constructor <;> linarith

/-- Verified numerical bounds `0.8176090 < cL0 < 0.8176091` (`main.tex:427`). -/
theorem cL0_bounds :
    (8176090 / 10000000 : ℝ) < cL0 ∧ cL0 < (8176091 / 10000000 : ℝ) := by
  rw [cL0_eq_two_sub_four_rho]
  obtain ⟨hlo, hhi⟩ := rho_bounds
  constructor <;> linarith

private theorem sqrt_cRad_bounds :
    (1647511468 / 1000000000 : ℝ) < Real.sqrt cRad ∧
      Real.sqrt cRad < (1647511472 / 1000000000 : ℝ) := by
  obtain ⟨hlo, hhi⟩ := cRad_bounds
  constructor
  · calc (1647511468 / 1000000000 : ℝ)
        = Real.sqrt ((1647511468 / 1000000000 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ < Real.sqrt cRad := Real.sqrt_lt_sqrt (by norm_num) (by linarith [show
            (1647511468 / 1000000000 : ℝ) ^ 2 < (271429404 / 100000000 : ℝ) by norm_num])
  · calc Real.sqrt cRad
        < Real.sqrt ((1647511472 / 1000000000 : ℝ) ^ 2) :=
          Real.sqrt_lt_sqrt cRad_pos.le (by linarith [show
            (271429405 / 100000000 : ℝ) < (1647511472 / 1000000000 : ℝ) ^ 2 by norm_num])
      _ = (1647511472 / 1000000000 : ℝ) := Real.sqrt_sq (by norm_num)

private theorem cOm_bounds_tight :
    (2134512137 / 1000000000 : ℝ) < cOm ∧ cOm < (2134512144 / 1000000000 : ℝ) := by
  obtain ⟨hrlo, hrhi⟩ := rho_bounds
  obtain ⟨hslo, hshi⟩ := sqrt_cRad_bounds
  rw [cOm_def]
  constructor
  · have h1 : (1 + (295597742522 / 1000000000000 : ℝ)) * (1647511468 / 1000000000 : ℝ) <
        (1 + rho) * Real.sqrt cRad :=
      mul_lt_mul'' (by linarith) hslo (by norm_num) (by norm_num)
    linarith [show (2134512137 / 1000000000 : ℝ) <
      (1 + (295597742522 / 1000000000000 : ℝ)) * (1647511468 / 1000000000 : ℝ) by norm_num]
  · have h1 : (1 + rho) * Real.sqrt cRad <
        (1 + (295597742523 / 1000000000000 : ℝ)) * (1647511472 / 1000000000 : ℝ) :=
      mul_lt_mul'' (by linarith) hshi (by linarith [rho_pos]) (Real.sqrt_nonneg _)
    linarith [show (1 + (295597742523 / 1000000000000 : ℝ)) * (1647511472 / 1000000000 : ℝ) <
      (2134512144 / 1000000000 : ℝ) by norm_num]

/-- Verified numerical bounds `2.1345121 < cOm < 2.1345122` (`main.tex:427`). -/
theorem cOm_bounds :
    (21345121 / 10000000 : ℝ) < cOm ∧ cOm < (21345122 / 10000000 : ℝ) := by
  obtain ⟨hlo, hhi⟩ := cOm_bounds_tight
  constructor <;> linarith

private theorem cRatio1_bounds_tight :
    (261067583 / 100000000 : ℝ) < cRatio1 ∧ cRatio1 < (261067585 / 100000000 : ℝ) := by
  obtain ⟨hrlo, hrhi⟩ := rho_bounds
  obtain ⟨holo, hohi⟩ := cOm_bounds_tight
  have hL0_lo : (817609029 / 1000000000 : ℝ) < cL0 := by
    rw [cL0_eq_two_sub_four_rho]; linarith
  have hL0_hi : cL0 < (817609030 / 1000000000 : ℝ) := by
    rw [cL0_eq_two_sub_four_rho]; linarith
  rw [cRatio1_def, lt_div_iff₀ cL0_pos, div_lt_iff₀ cL0_pos]
  constructor <;> nlinarith

/-- Verified numerical bounds `2.6106758 < cRatio1 < 2.6106759` (`main.tex:429`). -/
theorem cRatio1_bounds :
    (26106758 / 10000000 : ℝ) < cRatio1 ∧ cRatio1 < (26106759 / 10000000 : ℝ) := by
  obtain ⟨hlo, hhi⟩ := cRatio1_bounds_tight
  constructor <;> linarith

private theorem cExp_bounds_tight :
    (522135166 / 100000000 : ℝ) < cExp ∧ cExp < (522135170 / 100000000 : ℝ) := by
  rw [cExp_def]
  obtain ⟨hlo, hhi⟩ := cRatio1_bounds_tight
  constructor <;> linarith

/-- Verified numerical bounds `5.2213516 < cExp < 5.2213517` (`main.tex:431-432`). -/
theorem cExp_bounds :
    (52213516 / 10000000 : ℝ) < cExp ∧ cExp < (52213517 / 10000000 : ℝ) := by
  obtain ⟨hlo, hhi⟩ := cExp_bounds_tight
  constructor <;> linarith

/-- Verified numerical bounds `1.8055656 < cLog < 1.8055657` (`main.tex:448-453`). -/
theorem cLog_bounds :
    (18055656 / 10000000 : ℝ) < cLog ∧ cLog < (18055657 / 10000000 : ℝ) := by
  obtain ⟨hrlo, hrhi⟩ := rho_bounds
  rw [cLog_eq_cL0_div, cL0_eq_two_sub_four_rho]
  have hden_pos : 0 < 4 * rho ^ 2 * (1 + rho) := by positivity [rho_pos]
  rw [lt_div_iff₀ hden_pos, div_lt_iff₀ hden_pos]
  have hden_lo : 4 * (295597742522 / 1000000000000 : ℝ) ^ 2 *
      (1 + (295597742522 / 1000000000000 : ℝ)) < 4 * rho ^ 2 * (1 + rho) := by
    have hsq : (295597742522 / 1000000000000 : ℝ) ^ 2 < rho ^ 2 := by nlinarith
    have h4 : 4 * (295597742522 / 1000000000000 : ℝ) ^ 2 < 4 * rho ^ 2 := by linarith
    exact mul_lt_mul'' h4 (by linarith) (by norm_num) (by norm_num)
  have hden_hi : 4 * rho ^ 2 * (1 + rho) <
      4 * (295597742523 / 1000000000000 : ℝ) ^ 2 * (1 + (295597742523 / 1000000000000 : ℝ)) := by
    have hsq : rho ^ 2 < (295597742523 / 1000000000000 : ℝ) ^ 2 := by nlinarith [rho_pos]
    have h4 : 4 * rho ^ 2 < 4 * (295597742523 / 1000000000000 : ℝ) ^ 2 := by linarith
    exact mul_lt_mul'' h4 (by linarith) (by positivity) (by linarith [rho_pos])
  constructor
  · have hchk : (18055656 / 10000000 : ℝ) *
        (4 * (295597742523 / 1000000000000 : ℝ) ^ 2 *
          (1 + (295597742523 / 1000000000000 : ℝ))) <
        2 - 4 * (295597742523 / 1000000000000 : ℝ) := by norm_num
    nlinarith
  · have hchk : 2 - 4 * (295597742522 / 1000000000000 : ℝ) <
        (18055657 / 10000000 : ℝ) *
        (4 * (295597742522 / 1000000000000 : ℝ) ^ 2 *
          (1 + (295597742522 / 1000000000000 : ℝ))) := by norm_num
    nlinarith

private theorem sqrt_rho_bounds :
    (543689012 / 1000000000 : ℝ) < Real.sqrt rho ∧
      Real.sqrt rho < (543689013 / 1000000000 : ℝ) := by
  obtain ⟨hlo, hhi⟩ := rho_bounds
  constructor
  · calc (543689012 / 1000000000 : ℝ)
        = Real.sqrt ((543689012 / 1000000000 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ < Real.sqrt rho := Real.sqrt_lt_sqrt (by norm_num) (by linarith [show
            (543689012 / 1000000000 : ℝ) ^ 2 < (295597742522 / 1000000000000 : ℝ) by norm_num])
  · calc Real.sqrt rho
        < Real.sqrt ((543689013 / 1000000000 : ℝ) ^ 2) :=
          Real.sqrt_lt_sqrt rho_pos.le (by linarith [show
            (295597742523 / 1000000000000 : ℝ) < (543689013 / 1000000000 : ℝ) ^ 2 by norm_num])
      _ = (543689013 / 1000000000 : ℝ) := Real.sqrt_sq (by norm_num)

/-- Verified numerical bounds `0.7045251 < cAvgHeight < 0.7045252` (`main.tex:458`). -/
theorem cAvgHeight_bounds :
    (7045251 / 10000000 : ℝ) < cAvgHeight ∧ cAvgHeight < (7045252 / 10000000 : ℝ) := by
  obtain ⟨helo, hehi⟩ := cExp_bounds_tight
  obtain ⟨hslo, hshi⟩ := sqrt_rho_bounds
  rw [cAvgHeight_def]
  have hden_pos : 0 < cExp * Real.sqrt rho := mul_pos cExp_pos (Real.sqrt_pos.mpr rho_pos)
  rw [lt_div_iff₀ hden_pos, div_lt_iff₀ hden_pos]
  have hprod_lo : (522135166 / 100000000 : ℝ) * (543689012 / 1000000000 : ℝ) <
      cExp * Real.sqrt rho := mul_lt_mul'' helo hslo (by norm_num) (by norm_num)
  have hprod_hi : cExp * Real.sqrt rho <
      (522135170 / 100000000 : ℝ) * (543689013 / 1000000000 : ℝ) :=
    mul_lt_mul'' hehi hshi cExp_pos.le (Real.sqrt_nonneg _)
  constructor <;> nlinarith

/-! ### Analytic Functions for Bounded-Height Tails and Total Height -/

/-- Analytic radical `ω(z) = (1 + z) W(z)`. -/
noncomputable def omAnalytic (z : ℂ) : ℂ := (1 + z) * W_analytic z

/-- Analytic polynomial `A(z) = 1 + z^3 + z^2 - z`. -/
def A_analytic (z : ℂ) : ℂ := 1 + z ^ 3 + z ^ 2 - z

/-- Analytic polynomial `Q(z) = z^3 - z^2 + 3 z - 1`. -/
def Q_analytic (z : ℂ) : ℂ := z ^ 3 - z ^ 2 + 3 * z - 1

/-- Analytic characteristic root ratio `q(z) = (A(z) - ω(z)) / (A(z) + ω(z))`. -/
noncomputable def qAnalytic (z : ℂ) : ℂ :=
  (A_analytic z - omAnalytic z) / (A_analytic z + omAnalytic z)

/-- Analytic twisting factor `b(z) = (Q(z) + (1 - z) W(z)) / (Q(z) - (1 - z) W(z))`. -/
noncomputable def bAnalytic (z : ℂ) : ℂ :=
  (Q_analytic z + (1 - z) * W_analytic z) / (Q_analytic z - (1 - z) * W_analytic z)

/-- Analytic tail prefactor `4 z^2 W(z) / (Q(z) - (1 - z) W(z))^2`. -/
noncomputable def prefAnalytic (z : ℂ) : ℂ :=
  4 * z ^ 2 * W_analytic z / (Q_analytic z - (1 - z) * W_analytic z) ^ 2

/-- Analytic tail generating function `s[>h](z) = pref(z) * q(z)^h / (1 - b(z) * q(z)^h)`. -/
noncomputable def sGtAnalytic (h : ℕ) (z : ℂ) : ℂ :=
  prefAnalytic z * qAnalytic z ^ h / (1 - bAnalytic z * qAnalytic z ^ h)

/-- Analytic continuation of the total-height generating function `∑_{h ≥ 0} s[>h](z)`. -/
noncomputable def totalHeightAnalytic (z : ℂ) : ℂ :=
  ∑' h : ℕ, sGtAnalytic h z

/-- Definitional expansion of `omAnalytic`. -/
theorem omAnalytic_def : omAnalytic = fun z : ℂ => (1 + z) * W_analytic z := by rfl

/-- Pointwise evaluation of `omAnalytic`. -/
@[simp] theorem omAnalytic_apply (z : ℂ) : omAnalytic z = (1 + z) * W_analytic z := by rfl

/-- Definitional expansion of `A_analytic`. -/
theorem A_analytic_def : A_analytic = fun z : ℂ => 1 + z ^ 3 + z ^ 2 - z := by rfl

/-- Pointwise evaluation of `A_analytic`. -/
@[simp] theorem A_analytic_apply (z : ℂ) : A_analytic z = 1 + z ^ 3 + z ^ 2 - z := by rfl

/-- Definitional expansion of `Q_analytic`. -/
theorem Q_analytic_def : Q_analytic = fun z : ℂ => z ^ 3 - z ^ 2 + 3 * z - 1 := by rfl

/-- Pointwise evaluation of `Q_analytic`. -/
@[simp] theorem Q_analytic_apply (z : ℂ) : Q_analytic z = z ^ 3 - z ^ 2 + 3 * z - 1 := by rfl

/-- Definitional expansion of `qAnalytic`. -/
theorem qAnalytic_def :
    qAnalytic = fun z : ℂ => (A_analytic z - omAnalytic z) / (A_analytic z + omAnalytic z) := by
  rfl

/-- Pointwise evaluation of `qAnalytic`. -/
@[simp] theorem qAnalytic_apply (z : ℂ) :
    qAnalytic z = (A_analytic z - omAnalytic z) / (A_analytic z + omAnalytic z) := by rfl

/-- Definitional expansion of `bAnalytic`. -/
theorem bAnalytic_def :
    bAnalytic = fun z : ℂ =>
      (Q_analytic z + (1 - z) * W_analytic z) / (Q_analytic z - (1 - z) * W_analytic z) := by
  rfl

/-- Pointwise evaluation of `bAnalytic`. -/
@[simp] theorem bAnalytic_apply (z : ℂ) :
    bAnalytic z =
      (Q_analytic z + (1 - z) * W_analytic z) / (Q_analytic z - (1 - z) * W_analytic z) := by
  rfl

/-- Definitional expansion of `prefAnalytic`. -/
theorem prefAnalytic_def :
    prefAnalytic = fun z : ℂ =>
      4 * z ^ 2 * W_analytic z / (Q_analytic z - (1 - z) * W_analytic z) ^ 2 := by
  rfl

/-- Pointwise evaluation of `prefAnalytic`. -/
@[simp] theorem prefAnalytic_apply (z : ℂ) :
    prefAnalytic z = 4 * z ^ 2 * W_analytic z / (Q_analytic z - (1 - z) * W_analytic z) ^ 2 := by
  rfl

/-- Definitional expansion of `sGtAnalytic`. -/
theorem sGtAnalytic_def (h : ℕ) :
    sGtAnalytic h = fun z : ℂ =>
      prefAnalytic z * qAnalytic z ^ h / (1 - bAnalytic z * qAnalytic z ^ h) := by
  rfl

/-- Pointwise evaluation of `sGtAnalytic`. -/
@[simp] theorem sGtAnalytic_apply (h : ℕ) (z : ℂ) :
    sGtAnalytic h z = prefAnalytic z * qAnalytic z ^ h / (1 - bAnalytic z * qAnalytic z ^ h) := by
  rfl

/-- Definitional expansion of `totalHeightAnalytic`. -/
theorem totalHeightAnalytic_def :
    totalHeightAnalytic = fun z : ℂ => ∑' h : ℕ, sGtAnalytic h z := by rfl

/-- Pointwise evaluation of `totalHeightAnalytic`. -/
theorem totalHeightAnalytic_apply (z : ℂ) :
    totalHeightAnalytic z = ∑' h : ℕ, sGtAnalytic h z := by rfl

/-! ### Algebraic Identities and Global Nonvanishing of Denominators -/

/-- Evaluation `W_analytic 0 = 1`. -/
theorem W_analytic_zero : W_analytic 0 = 1 := by
  simp [W_analytic_apply, gPoly_apply]

private theorem A_add_om_mul_sub (z : ℂ) :
    (A_analytic z + omAnalytic z) * (A_analytic z - omAnalytic z) = 4 * z ^ 2 * (2 - z ^ 2) := by
  rw [A_analytic_apply, omAnalytic_apply]
  linear_combination -(1 + z) ^ 2 * W_analytic_sq z

private theorem Q_sub_mul_Q_add (z : ℂ) :
    (Q_analytic z - (1 - z) * W_analytic z) * (Q_analytic z + (1 - z) * W_analytic z) =
      4 * z ^ 4 := by
  rw [Q_analytic_apply]
  linear_combination -(1 - z) ^ 2 * W_analytic_sq z

/-- The denominator `A(z) + ω(z)` never vanishes on the open unit disc `‖z‖ < 1`. -/
theorem A_add_om_ne_zero {z : ℂ} (hz : ‖z‖ < 1) : A_analytic z + omAnalytic z ≠ 0 := by
  intro h0
  have hprod := A_add_om_mul_sub z
  rw [h0, zero_mul] at hprod
  have h2z : (2 : ℂ) - z ^ 2 ≠ 0 := by
    intro h2
    have hsq : ‖z‖ ^ 2 = 2 := by
      have : z ^ 2 = 2 := by linear_combination -h2
      simpa [norm_pow] using congrArg norm this
    nlinarith [norm_nonneg z]
  have hz0 : z = 0 := by
    rcases mul_eq_zero.mp hprod.symm with h4z | h2
    · rcases mul_eq_zero.mp h4z with h4 | hz2
      · norm_num at h4
      · exact eq_zero_of_pow_eq_zero hz2
    · exact absurd h2 h2z
  subst hz0
  simp [A_analytic_apply, omAnalytic_apply] at h0

/-- The denominator `Q(z) - (1 - z) W(z)` never vanishes anywhere on `ℂ`. -/
theorem Q_sub_one_sub_mul_W_ne_zero (z : ℂ) : Q_analytic z - (1 - z) * W_analytic z ≠ 0 := by
  intro h0
  have hprod := Q_sub_mul_Q_add z
  rw [h0, zero_mul] at hprod
  have hz0 : z = 0 := by
    rcases mul_eq_zero.mp hprod.symm with h4 | hz4
    · norm_num at h4
    · exact eq_zero_of_pow_eq_zero hz4
  subst hz0
  simp [Q_analytic_apply] at h0
  norm_num at h0

/-- Exact algebraic identity `bAnalytic z = ((1 - z) * smAnalytic z - 1) ^ 2` for all `z : ℂ`. -/
theorem bAnalytic_eq_sq (z : ℂ) : bAnalytic z = ((1 - z) * smAnalytic z - 1) ^ 2 := by
  by_cases hz0 : z = 0
  · subst hz0
    simp [bAnalytic_apply, Q_analytic_apply]
  · have h2z : (2 : ℂ) * z ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hz0)
    have hsm : 2 * z ^ 2 * smAnalytic z = (1 - z) ^ 2 - W_analytic z := by
      rw [smAnalytic_of_ne_zero hz0, mul_div_cancel₀ _ h2z]
    have hu : 2 * z ^ 2 * ((1 - z) * smAnalytic z - 1) =
        -(Q_analytic z + (1 - z) * W_analytic z) := by
      rw [Q_analytic_apply]
      linear_combination (1 - z) * hsm
    have hden : Q_analytic z - (1 - z) * W_analytic z ≠ 0 := Q_sub_one_sub_mul_W_ne_zero z
    have h4z : (4 : ℂ) * z ^ 4 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 4 hz0)
    rw [bAnalytic_apply, div_eq_iff hden]
    apply mul_left_cancel₀ h4z
    linear_combination -(Q_analytic z - (1 - z) * W_analytic z) *
      (2 * z ^ 2 * ((1 - z) * smAnalytic z - 1) - (Q_analytic z + (1 - z) * W_analytic z)) * hu -
      (Q_analytic z + (1 - z) * W_analytic z) * Q_sub_mul_Q_add z

/-- Exact algebraic identity `qAnalytic z = z^2 * (1 + (1 + z) * smAnalytic z)^2 / (2 - z^2)`
on the open unit disc `‖z‖ < 1`. -/
theorem qAnalytic_eq_div {z : ℂ} (hz : ‖z‖ < 1) :
    qAnalytic z = z ^ 2 * (1 + (1 + z) * smAnalytic z) ^ 2 / (2 - z ^ 2) := by
  have h2z_ne : (2 : ℂ) - z ^ 2 ≠ 0 := by
    intro h2
    have hsq : ‖z‖ ^ 2 = 2 := by
      have : z ^ 2 = 2 := by linear_combination -h2
      simpa [norm_pow] using congrArg norm this
    nlinarith [norm_nonneg z]
  by_cases hz0 : z = 0
  · subst hz0
    simp [qAnalytic_apply, A_analytic_apply, omAnalytic_apply]
  · have h2z2 : (2 : ℂ) * z ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hz0)
    have hsm : 2 * z ^ 2 * smAnalytic z = (1 - z) ^ 2 - W_analytic z := by
      rw [smAnalytic_of_ne_zero hz0, mul_div_cancel₀ _ h2z2]
    have hlam2 : 2 * z ^ 2 * (1 + (1 + z) * smAnalytic z) = A_analytic z - omAnalytic z := by
      rw [A_analytic_apply, omAnalytic_apply]
      linear_combination (1 + z) * hsm
    have hden : A_analytic z + omAnalytic z ≠ 0 := A_add_om_ne_zero hz
    have h4z2 : (4 : ℂ) * z ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hz0)
    rw [qAnalytic_apply, div_eq_div_iff hden h2z_ne]
    apply mul_left_cancel₀ h4z2
    linear_combination -(A_analytic z + omAnalytic z) *
      (2 * z ^ 2 * (1 + (1 + z) * smAnalytic z) + (A_analytic z - omAnalytic z)) * hlam2 -
      (A_analytic z - omAnalytic z) * A_add_om_mul_sub z

/-! ### Power Series on the Closed Disc `‖z‖ ≤ rho` and Strict Contraction -/

/-- Every point in `rescaledDeltaDomain (rho : ℂ) (π / 4) (11 / 10)` lies inside the open unit
disc `‖z‖ < 1`. -/
theorem norm_lt_one_of_mem_delta11 {z : ℂ}
    (hz : z ∈ rescaledDeltaDomain (rho : ℂ) (Real.pi / 4) (11 / 10)) : ‖z‖ < 1 := by
  rw [mem_rescaledDeltaDomain_iff, mem_deltaDomain_iff, norm_div, Complex.norm_real,
    Real.norm_of_nonneg rho_pos.le] at hz
  have h1 : ‖z‖ < (11 / 10 : ℝ) * rho := (div_lt_iff₀ rho_pos).mp hz.1
  linarith [rho_bounds.2]

private theorem summable_skewMotzkin_mul_rho_pow :
    Summable fun n : ℕ => (skewMotzkinCount n : ℝ) * rho ^ n := by
  have hasymp := skewMotzkinCount_asymptotics
  have hO := hasymp.isBigO
  rw [Asymptotics.isBigO_iff] at hO
  obtain ⟨C, hC⟩ := hO
  rw [Filter.eventually_atTop] at hC
  obtain ⟨N, hN⟩ := hC
  have hp : Summable fun n : ℕ => (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
    have h := Real.summable_nat_rpow_inv.mpr (show (1 : ℝ) < 3 / 2 by norm_num)
    refine h.congr fun n => ?_
    rw [Real.rpow_neg (Nat.cast_nonneg n)]
  let M : ℝ := |C| * (c2 * (1 / (2 * Real.sqrt Real.pi)))
  have hdom : Summable fun n : ℕ => M * (n : ℝ) ^ (-(3 / 2 : ℝ)) := hp.mul_left M
  rw [← summable_nat_add_iff N] at hdom ⊢
  refine hdom.of_nonneg_of_le (fun n => by positivity [rho_pos]) fun n => ?_
  have hbd := hN (n + N) (by omega)
  have hrhs_nn : 0 ≤ c2 * (1 / (2 * Real.sqrt Real.pi)) * (rho ^ (n + N))⁻¹ *
      ((n + N : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
    have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    have hpow : 0 ≤ ((n + N : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hrho : 0 < rho ^ (n + N) := pow_pos rho_pos _
    have hc2 : 0 < c2 := c2_pos
    positivity
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hrhs_nn] at hbd
  have hC_le : C ≤ |C| := le_abs_self C
  have h1 : (skewMotzkinCount (n + N) : ℝ) ≤
      |C| * (c2 * (1 / (2 * Real.sqrt Real.pi)) * (rho ^ (n + N))⁻¹ *
        ((n + N : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) :=
    hbd.trans (mul_le_mul_of_nonneg_right hC_le hrhs_nn)
  have hrho_pos : 0 < rho ^ (n + N) := pow_pos rho_pos _
  calc (skewMotzkinCount (n + N) : ℝ) * rho ^ (n + N)
      ≤ |C| * (c2 * (1 / (2 * Real.sqrt Real.pi)) * (rho ^ (n + N))⁻¹ *
          ((n + N : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) * rho ^ (n + N) :=
        mul_le_mul_of_nonneg_right h1 hrho_pos.le
    _ = M * ((n + N : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
        dsimp [M]
        field_simp [hrho_pos.ne']

private theorem summable_norm_skewMotzkin_of_le_rho {z : ℂ} (hz : ‖z‖ ≤ rho) :
    Summable fun n : ℕ => ‖(skewMotzkinCount n : ℂ) * z ^ n‖ := by
  refine summable_skewMotzkin_mul_rho_pow.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
  rw [norm_mul, norm_pow, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz n) (Nat.cast_nonneg _)

private theorem hasSum_smAnalytic_of_norm_le_rho {z : ℂ} (hz : ‖z‖ ≤ rho) (hzne : z ≠ (rho : ℂ)) :
    HasSum (fun n : ℕ => (skewMotzkinCount n : ℂ) * z ^ n) (smAnalytic z) := by
  let S : ℂ → ℂ := fun w => ∑' n : ℕ, (skewMotzkinCount n : ℂ) * w ^ n
  have hsum_w : ∀ w ∈ Metric.closedBall (0 : ℂ) rho,
      HasSum (fun n : ℕ => (skewMotzkinCount n : ℂ) * w ^ n) (S w) := fun w hw => by
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    exact (summable_norm_skewMotzkin_of_le_rho hw).of_norm.hasSum
  have hS_cont : ContinuousOn S (Metric.closedBall (0 : ℂ) rho) := by
    have hunif : TendstoUniformlyOn
        (fun s : Finset ℕ => fun w : ℂ => ∑ n ∈ s, (skewMotzkinCount n : ℂ) * w ^ n)
        S atTop (Metric.closedBall (0 : ℂ) rho) := by
      refine tendstoUniformlyOn_tsum summable_skewMotzkin_mul_rho_pow fun n w hw => ?_
      rw [Metric.mem_closedBall, dist_zero_right] at hw
      rw [norm_mul, norm_pow, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) hw n) (Nat.cast_nonneg _)
    exact hunif.continuousOn (Filter.Eventually.of_forall fun s => by fun_prop).frequently
  have hS_diff : DifferentiableOn ℂ S (Metric.ball (0 : ℂ) rho) := by
    refine Complex.differentiableOn_tsum_of_summable_norm summable_skewMotzkin_mul_rho_pow
      (fun n => by fun_prop) Metric.isOpen_ball fun n w hw => ?_
    rw [Metric.mem_ball, dist_zero_right] at hw
    rw [norm_mul, norm_pow, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) hw.le n) (Nat.cast_nonneg _)
  have hball_sub : Metric.ball (0 : ℂ) rho ⊆
      rescaledDeltaDomain (rho : ℂ) (Real.pi / 4) (11 / 10) := fun w hw => by
    rw [Metric.mem_ball, dist_zero_right] at hw
    rw [mem_rescaledDeltaDomain_iff]
    refine ball_subset_deltaDomain (by linarith [Real.pi_pos]) (by norm_num) ?_
    rw [Metric.mem_ball, dist_zero_right, norm_div, Complex.norm_real,
      Real.norm_of_nonneg rho_pos.le, div_lt_one rho_pos]
    exact hw
  have hS_eq_ball : Set.EqOn S smAnalytic (Metric.ball (0 : ℂ) rho) := by
    have hanS : AnalyticOnNhd ℂ S (Metric.ball (0 : ℂ) rho) :=
      hS_diff.analyticOnNhd Metric.isOpen_ball
    have hanSm : AnalyticOnNhd ℂ smAnalytic (Metric.ball (0 : ℂ) rho) :=
      (differentiableOn_smAnalytic.mono hball_sub).analyticOnNhd Metric.isOpen_ball
    have hev : S =ᶠ[𝓝 (0 : ℂ)] smAnalytic := by
      filter_upwards [hasSum_smAnalytic_near_zero] with w hw
      exact hw.tsum_eq
    exact hanS.eqOn_of_preconnected_of_eventuallyEq hanSm (convex_ball (0 : ℂ) rho).isPreconnected
      (Metric.mem_ball_self rho_pos) hev
  have hz_mem_delta : z ∈ rescaledDeltaDomain (rho : ℂ) (Real.pi / 4) (11 / 10) := by
    rw [mem_rescaledDeltaDomain_iff]
    refine closedBall_sdiff_one_subset_deltaDomain (by linarith [Real.pi_pos]) (by norm_num) ?_
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right, norm_div, Complex.norm_real,
        Real.norm_of_nonneg rho_pos.le, div_le_one rho_pos]
      exact hz
    · intro h1
      rw [Set.mem_singleton_iff, div_eq_one_iff_eq (Complex.ofReal_ne_zero.mpr rho_pos.ne')] at h1
      exact hzne h1
  have hz_cb : z ∈ Metric.closedBall (0 : ℂ) rho := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hz
  have hopen := isOpen_rescaledDeltaDomain (ρ := (rho : ℂ)) (φ := Real.pi / 4) (R := 11 / 10)
    (by positivity) (by linarith [Real.pi_pos])
  have hsm_cont_z : ContinuousAt smAnalytic z :=
    (differentiableOn_smAnalytic.differentiableAt (hopen.mem_nhds hz_mem_delta)).continuousAt
  have ht_ball : ∀ n : ℕ, (1 - 1 / ((n : ℝ) + 2)) • z ∈ Metric.ball (0 : ℂ) rho := fun n => by
    have hge1 : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hdiv_le : 1 / ((n : ℝ) + 2) ≤ 1 := div_le_one_of_le₀ hge1 (by positivity)
    have hdiv_pos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    rw [Metric.mem_ball, dist_zero_right, Complex.real_smul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
    rcases eq_or_lt_of_le (norm_nonneg z) with hz0 | hzpos
    · rw [← hz0, mul_zero]; exact rho_pos
    · calc (1 - 1 / ((n : ℝ) + 2)) * ‖z‖ < 1 * ‖z‖ :=
          mul_lt_mul_of_pos_right (by linarith) hzpos
        _ ≤ rho := by linarith
  have hseq_tendsto : Tendsto (fun n : ℕ => (1 - 1 / ((n : ℝ) + 2)) • z) atTop (𝓝 z) := by
    have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      refine h.congr fun n => ?_
      simp; ring_nf
    have hsc : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
    simpa using hsc.smul_const z
  have h1 : Tendsto (fun n : ℕ => S ((1 - 1 / ((n : ℝ) + 2)) • z)) atTop (𝓝 (S z)) := by
    have hmem : ∀ n : ℕ, (1 - 1 / ((n : ℝ) + 2)) • z ∈ Metric.closedBall (0 : ℂ) rho :=
      fun n => Metric.ball_subset_closedBall (ht_ball n)
    exact (hS_cont z hz_cb).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hseq_tendsto, Filter.Eventually.of_forall hmem⟩)
  have h2 : Tendsto (fun n : ℕ => smAnalytic ((1 - 1 / ((n : ℝ) + 2)) • z)) atTop
      (𝓝 (smAnalytic z)) := hsm_cont_z.tendsto.comp hseq_tendsto
  have heq : (fun n : ℕ => S ((1 - 1 / ((n : ℝ) + 2)) • z)) =
      fun n : ℕ => smAnalytic ((1 - 1 / ((n : ℝ) + 2)) • z) :=
    funext fun n => hS_eq_ball (ht_ball n)
  rw [heq] at h1
  have hSz : S z = smAnalytic z := tendsto_nhds_unique h1 h2
  rw [← hSz]
  exact hsum_w z hz_cb

private theorem hasSum_skewMotzkin_rho_eq_c0 :
    HasSum (fun n : ℕ => (skewMotzkinCount n : ℝ) * rho ^ n) c0 := by
  let S : ℂ → ℂ := fun w => ∑' n : ℕ, (skewMotzkinCount n : ℂ) * w ^ n
  have hS_cont : ContinuousOn S (Metric.closedBall (0 : ℂ) rho) := by
    have hunif : TendstoUniformlyOn
        (fun s : Finset ℕ => fun w : ℂ => ∑ n ∈ s, (skewMotzkinCount n : ℂ) * w ^ n)
        S atTop (Metric.closedBall (0 : ℂ) rho) := by
      refine tendstoUniformlyOn_tsum summable_skewMotzkin_mul_rho_pow fun n w hw => ?_
      rw [Metric.mem_closedBall, dist_zero_right] at hw
      rw [norm_mul, norm_pow, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) hw n) (Nat.cast_nonneg _)
    exact hunif.continuousOn (Filter.Eventually.of_forall fun s => by fun_prop).frequently
  let pt : ℕ → ℝ := fun n => (1 - 1 / ((n : ℝ) + 2)) * rho
  have hseq : Tendsto (fun n : ℕ => (pt n : ℂ)) atTop (𝓝 (rho : ℂ)) := by
    have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      refine h.congr fun n => ?_
      simp; ring_nf
    have hreal : Tendsto pt atTop (𝓝 rho) := by
      have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).mul_const rho
      simpa [pt] using h
    exact (Complex.continuous_ofReal.tendsto rho).comp hreal
  have hmem_cb : ∀ n : ℕ, (pt n : ℂ) ∈ Metric.closedBall (0 : ℂ) rho := fun n => by
    have hge1 : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hdiv_le : 1 / ((n : ℝ) + 2) ≤ 1 := div_le_one_of_le₀ hge1 (by positivity)
    have hdiv_pos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real]
    change ‖(1 - 1 / ((n : ℝ) + 2)) * rho‖ ≤ rho
    rw [Real.norm_of_nonneg (mul_nonneg (by linarith) rho_pos.le)]
    nlinarith [rho_pos]
  have hmem_delta : ∀ n : ℕ, (pt n : ℂ) ∈
      rescaledDeltaDomain (rho : ℂ) (Real.pi / 4) (11 / 10) := fun n => by
    have hge1 : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hdiv_le : 1 / ((n : ℝ) + 2) ≤ 1 := div_le_one_of_le₀ hge1 (by positivity)
    have hdiv_pos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    rw [mem_rescaledDeltaDomain_iff]
    refine ball_subset_deltaDomain (by linarith [Real.pi_pos]) (by norm_num) ?_
    rw [Metric.mem_ball, dist_zero_right, ← Complex.ofReal_div, Complex.norm_real]
    have hdiv : pt n / rho = 1 - 1 / ((n : ℝ) + 2) := by
      dsimp [pt]; exact mul_div_cancel_right₀ _ rho_pos.ne'
    rw [hdiv, Real.norm_of_nonneg (by linarith)]
    linarith
  have hne_rho : ∀ n : ℕ, (pt n : ℂ) ≠ (rho : ℂ) := fun n h => by
    have hreal : pt n = rho := Complex.ofReal_injective h
    have hdiv_pos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    dsimp [pt] at hreal
    nlinarith [rho_pos]
  have hS_lim : Tendsto (fun n : ℕ => S (pt n : ℂ)) atTop (𝓝 (S (rho : ℂ))) := by
    have hrho_cb : (rho : ℂ) ∈ Metric.closedBall (0 : ℂ) rho := by
      rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real,
        Real.norm_of_nonneg rho_pos.le]
    exact (hS_cont (rho : ℂ) hrho_cb).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hseq, Filter.Eventually.of_forall hmem_cb⟩)
  have hsm_lim : Tendsto smAnalytic
      (𝓝[rescaledDeltaDomain (rho : ℂ) (Real.pi / 4) (11 / 10)] (rho : ℂ)) (𝓝 (c0 : ℂ)) := by
    have hexp := smAnalytic_singular_expansion
    have hnorm0 : Tendsto (fun z : ℂ => ‖1 - z / (rho : ℂ)‖ ^ (-(-1 / 2 : ℝ)))
        (𝓝[rescaledDeltaDomain (rho : ℂ) (Real.pi / 4) (11 / 10)] (rho : ℂ)) (𝓝 0) := by
      have hc : ContinuousAt (fun z : ℂ => ‖1 - z / (rho : ℂ)‖ ^ (1 / 2 : ℝ)) (rho : ℂ) :=
        (show ContinuousAt (fun z : ℂ => ‖1 - z / (rho : ℂ)‖) (rho : ℂ) by fun_prop).rpow_const
          (Or.inr (by norm_num))
      have h0 : Tendsto (fun z : ℂ => ‖1 - z / (rho : ℂ)‖ ^ (1 / 2 : ℝ))
          (𝓝[rescaledDeltaDomain (rho : ℂ) (Real.pi / 4) (11 / 10)] (rho : ℂ)) (𝓝 0) := by
        simpa [div_self (Complex.ofReal_ne_zero.mpr rho_pos.ne')] using
          hc.tendsto.mono_left nhdsWithin_le_nhds
      exact h0.congr fun z => by congr 1; norm_num
    have hterm0 : Tendsto (fun z : ℂ =>
        ((-c2 : ℝ) : ℂ) * (1 - z / (rho : ℂ)) ^ (-((-1 / 2 : ℝ) : ℂ)))
        (𝓝[rescaledDeltaDomain (rho : ℂ) (Real.pi / 4) (11 / 10)] (rho : ℂ)) (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hscaled : Tendsto (fun z : ℂ => ‖((-c2 : ℝ) : ℂ)‖ * ‖1 - z / (rho : ℂ)‖ ^ (1 / 2 : ℝ))
          (𝓝[rescaledDeltaDomain (rho : ℂ) (Real.pi / 4) (11 / 10)] (rho : ℂ)) (𝓝 0) := by
        simpa using (hnorm0.congr fun z => by congr 1; norm_num).const_mul ‖((-c2 : ℝ) : ℂ)‖
      refine hscaled.congr fun z => ?_
      rw [norm_mul, show (-((-1 / 2 : ℝ) : ℂ)) = (1 / 2 : ℂ) by push_cast; ring]
      by_cases h0 : 1 - z / (rho : ℂ) = 0
      · rw [h0, Complex.zero_cpow (by norm_num), norm_zero, Real.zero_rpow (by norm_num)]
      · rw [Complex.norm_cpow_of_ne_zero h0]; simp
    have hrem0 : Tendsto (fun z : ℂ =>
        smAnalytic z - (c0 : ℂ) - ((-c2 : ℝ) : ℂ) * (1 - z / (rho : ℂ)) ^ (-((-1 / 2 : ℝ) : ℂ)))
        (𝓝[rescaledDeltaDomain (rho : ℂ) (Real.pi / 4) (11 / 10)] (rho : ℂ)) (𝓝 0) :=
      hexp.trans_tendsto hnorm0
    have hadd := (hrem0.add hterm0).add_const (c0 : ℂ)
    simpa only [zero_add, sub_add_cancel] using hadd
  have hsm_seq : Tendsto (fun n : ℕ => smAnalytic (pt n : ℂ)) atTop (𝓝 (c0 : ℂ)) :=
    hsm_lim.comp (tendsto_nhdsWithin_iff.mpr ⟨hseq, Filter.Eventually.of_forall hmem_delta⟩)
  have heq : (fun n : ℕ => S (pt n : ℂ)) = fun n : ℕ => smAnalytic (pt n : ℂ) := funext fun n => by
    have hz := hmem_cb n
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    exact (hasSum_smAnalytic_of_norm_le_rho hz (hne_rho n)).tsum_eq
  rw [heq] at hS_lim
  have hSrho : S (rho : ℂ) = (c0 : ℂ) := tendsto_nhds_unique hS_lim hsm_seq
  have hcast : ((∑' n : ℕ, (skewMotzkinCount n : ℝ) * rho ^ n : ℝ) : ℂ) = S (rho : ℂ) := by
    rw [Complex.ofReal_tsum]
    congr 1; ext n; push_cast; rfl
  rw [hSrho] at hcast
  have hval : ∑' n : ℕ, (skewMotzkinCount n : ℝ) * rho ^ n = c0 := Complex.ofReal_injective hcast
  rw [← hval]
  exact summable_skewMotzkin_mul_rho_pow.hasSum

private theorem norm_add_mul_lt_of_norm_le_rho {a : ℝ} (ha : 0 < a) {z : ℂ}
    (hz : ‖z‖ ≤ rho) (hzne : z ≠ (rho : ℂ)) :
    ‖(1 : ℂ) + (a : ℂ) * z‖ < 1 + a * rho := by
  have hsq_eq : ‖(1 : ℂ) + (a : ℂ) * z‖ ^ 2 = 1 + 2 * a * z.re + a ^ 2 * ‖z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply]
    simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
    ring
  have hlt : z.re < rho ∨ ‖z‖ < rho := by
    by_contra h
    push Not at h
    have hre_eq : z.re = rho := le_antisymm ((Complex.re_le_norm z).trans hz) h.1
    have hnorm_eq : ‖z‖ = rho := le_antisymm hz h.2
    have him0 : z.im = 0 := by
      have hnsq : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      rw [hre_eq, hnorm_eq] at hnsq
      nlinarith
    exact hzne (Complex.ext hre_eq him0)
  have hsq_lt : ‖(1 : ℂ) + (a : ℂ) * z‖ ^ 2 < (1 + a * rho) ^ 2 := by
    rw [hsq_eq]
    have hre_le : z.re ≤ rho := (Complex.re_le_norm z).trans hz
    have hnsq_le : ‖z‖ ^ 2 ≤ rho ^ 2 := pow_le_pow_left₀ (norm_nonneg z) hz 2
    have ha2 : 0 < a ^ 2 := pow_pos ha 2
    rcases hlt with hre_lt | hnorm_lt
    · have h1 : 2 * a * z.re < 2 * a * rho := by nlinarith
      have h2 : a ^ 2 * ‖z‖ ^ 2 ≤ a ^ 2 * rho ^ 2 := mul_le_mul_of_nonneg_left hnsq_le ha2.le
      nlinarith
    · have h1 : 2 * a * z.re ≤ 2 * a * rho := by nlinarith
      have hnsq_lt : ‖z‖ ^ 2 < rho ^ 2 := by nlinarith [norm_nonneg z]
      have h2 : a ^ 2 * ‖z‖ ^ 2 < a ^ 2 * rho ^ 2 := mul_lt_mul_of_pos_left hnsq_lt ha2
      nlinarith
  have hpos_rhs : 0 < 1 + a * rho := by nlinarith [rho_pos]
  nlinarith [norm_nonneg ((1 : ℂ) + (a : ℂ) * z)]

private theorem norm_qAnalytic_lt_one_of_norm_le_rho {z : ℂ} (hz : ‖z‖ ≤ rho)
    (hzne : z ≠ (rho : ℂ)) : ‖qAnalytic z‖ < 1 := by
  have hz1 : ‖z‖ < 1 := lt_of_le_of_lt hz rho_lt_one
  rw [qAnalytic_eq_div hz1, norm_div, norm_mul, norm_pow, norm_pow]
  have hsm_le : ‖smAnalytic z‖ ≤ c0 := by
    have hsum := hasSum_smAnalytic_of_norm_le_rho hz hzne
    rw [← hsum.tsum_eq]
    calc ‖∑' n : ℕ, (skewMotzkinCount n : ℂ) * z ^ n‖
        ≤ ∑' n : ℕ, ‖(skewMotzkinCount n : ℂ) * z ^ n‖ :=
          norm_tsum_le_tsum_norm (summable_norm_skewMotzkin_of_le_rho hz)
      _ ≤ ∑' n : ℕ, (skewMotzkinCount n : ℝ) * rho ^ n := by
          refine (summable_norm_skewMotzkin_of_le_rho hz).tsum_le_tsum (fun n => ?_)
            summable_skewMotzkin_mul_rho_pow
          rw [norm_mul, norm_pow, Complex.norm_natCast]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg z) hz n) (Nat.cast_nonneg _)
      _ = c0 := hasSum_skewMotzkin_rho_eq_c0.tsum_eq
  have h1z : ‖(1 : ℂ) + z‖ < 1 + rho := by
    simpa using norm_add_mul_lt_of_norm_le_rho one_pos hz hzne
  have hfac : ‖1 + (1 + z) * smAnalytic z‖ < 1 + (1 + rho) * c0 := by
    calc ‖1 + (1 + z) * smAnalytic z‖
        ≤ ‖(1 : ℂ)‖ + ‖(1 + z) * smAnalytic z‖ := norm_add_le _ _
      _ = 1 + ‖1 + z‖ * ‖smAnalytic z‖ := by rw [norm_one, norm_mul]
      _ ≤ 1 + ‖1 + z‖ * c0 := by gcongr
      _ < 1 + (1 + rho) * c0 := by nlinarith [c0_pos]
  have hden_ge : 2 - rho ^ 2 ≤ ‖(2 : ℂ) - z ^ 2‖ := by
    have hrev := norm_sub_norm_le (2 : ℂ) (z ^ 2)
    rw [Complex.norm_ofNat, norm_pow] at hrev
    have hzsq : ‖z‖ ^ 2 ≤ rho ^ 2 := pow_le_pow_left₀ (norm_nonneg z) hz 2
    linarith
  have hden_pos : 0 < 2 - rho ^ 2 := by nlinarith [rho_pos, rho_lt_one]
  have htop_id : rho ^ 2 * (1 + (1 + rho) * c0) ^ 2 = 2 - rho ^ 2 := by
    rw [c0_def]
    have hrho_ne : rho ≠ 0 := rho_pos.ne'
    field_simp [hrho_ne]
    linear_combination (1 + rho - rho ^ 2 - rho ^ 3) * cubicPoly_rho
  rw [div_lt_one (lt_of_lt_of_le hden_pos hden_ge)]
  calc ‖z‖ ^ 2 * ‖1 + (1 + z) * smAnalytic z‖ ^ 2
      ≤ rho ^ 2 * ‖1 + (1 + z) * smAnalytic z‖ ^ 2 := by gcongr
    _ < rho ^ 2 * (1 + (1 + rho) * c0) ^ 2 := by
        have hpos : 0 < rho ^ 2 := pow_pos rho_pos 2
        nlinarith [norm_nonneg (1 + (1 + z) * smAnalytic z), c0_pos, rho_pos]
    _ = 2 - rho ^ 2 := htop_id
    _ ≤ ‖(2 : ℂ) - z ^ 2‖ := hden_ge

private theorem norm_bAnalytic_lt_one_of_norm_le_rho {z : ℂ} (hz : ‖z‖ ≤ rho)
    (hzne : z ≠ (rho : ℂ)) : ‖bAnalytic z‖ < 1 := by
  rw [bAnalytic_eq_sq, norm_pow]
  suffices hlt : ‖(1 - z) * smAnalytic z - 1‖ < 1 by
    nlinarith [norm_nonneg ((1 - z) * smAnalytic z - 1)]
  let gk : ℕ → ℕ := fun n => gCount n 0 + kCount n 0
  have hgk_le : ∀ n : ℕ, gk n ≤ skewMotzkinCount n := fun n => by
    rw [skewMotzkinCount_eq_partialZero, partialSkewMotzkinCount_eq_sum]
    dsimp [gk]; omega
  have hgk_sum_rho : Summable fun n : ℕ => (gk n : ℝ) * rho ^ n := by
    refine summable_skewMotzkin_mul_rho_pow.of_nonneg_of_le (fun _ => by positivity [rho_pos])
      fun n => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hgk_le n)) (pow_nonneg rho_pos.le n)
  have hgk_norm : Summable fun n : ℕ => ‖(gk n : ℂ) * z ^ n‖ := by
    refine hgk_sum_rho.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
    rw [norm_mul, norm_pow, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz n) (Nat.cast_nonneg _)
  have hgk_rel : ∀ n : ℕ, skewMotzkinCount (n + 1) = skewMotzkinCount n + gk (n + 1) := fun n => by
    have h1 := skewMotzkinCount_eq_partialZero (n + 1)
    have h2 := partialSkewMotzkinCount_eq_sum (n + 1) 0
    have h3 := fCount_succ_zero n
    have h4 := hCount_succ n 0
    have h5 := partialSkewMotzkinCount_eq_sum n 0
    have h6 := skewMotzkinCount_eq_partialZero n
    dsimp [gk]; omega
  have hgk_sum_z : ∑' n : ℕ, (gk n : ℂ) * z ^ n = (1 - z) * smAnalytic z - 1 := by
    have hsm := (hasSum_smAnalytic_of_norm_le_rho hz hzne).summable
    have hsm_val := (hasSum_smAnalytic_of_norm_le_rho hz hzne).tsum_eq
    have h1 : ∑' n : ℕ, (gk (n + 1) : ℂ) * z ^ (n + 1) =
        (∑' n : ℕ, (skewMotzkinCount (n + 1) : ℂ) * z ^ (n + 1)) -
          z * (∑' n : ℕ, (skewMotzkinCount n : ℂ) * z ^ n) := by
      have hshift1 : Summable fun n : ℕ => (skewMotzkinCount (n + 1) : ℂ) * z ^ (n + 1) :=
        (summable_nat_add_iff 1).mpr hsm
      have hshift2 : Summable fun n : ℕ => z * ((skewMotzkinCount n : ℂ) * z ^ n) :=
        hsm.mul_left z
      rw [← tsum_mul_left, ← hshift1.tsum_sub hshift2]
      refine tsum_congr fun n => ?_
      have hc : (skewMotzkinCount (n + 1) : ℂ) = (skewMotzkinCount n : ℂ) + (gk (n + 1) : ℂ) := by
        exact_mod_cast hgk_rel n
      rw [hc, pow_succ]; ring
    have hgk0 : gk 0 = 0 := by simp [gk]
    rw [hgk_norm.of_norm.tsum_eq_zero_add, hgk0, Nat.cast_zero, zero_mul, zero_add, h1]
    have hsm0 : ∑' n : ℕ, (skewMotzkinCount n : ℂ) * z ^ n =
        1 + ∑' n : ℕ, (skewMotzkinCount (n + 1) : ℂ) * z ^ (n + 1) := by
      rw [hsm.tsum_eq_zero_add, skewMotzkinCount_zero]; simp
    rw [hsm_val] at hsm0 ⊢
    linear_combination -hsm0
  have hgk_rho_val : ∑' n : ℕ, (gk n : ℝ) * rho ^ n = 1 := by
    have hsm := summable_skewMotzkin_mul_rho_pow
    have hsm_val := hasSum_skewMotzkin_rho_eq_c0.tsum_eq
    have h1 : ∑' n : ℕ, (gk (n + 1) : ℝ) * rho ^ (n + 1) =
        (∑' n : ℕ, (skewMotzkinCount (n + 1) : ℝ) * rho ^ (n + 1)) -
          rho * (∑' n : ℕ, (skewMotzkinCount n : ℝ) * rho ^ n) := by
      have hshift1 : Summable fun n : ℕ => (skewMotzkinCount (n + 1) : ℝ) * rho ^ (n + 1) :=
        (summable_nat_add_iff 1).mpr hsm
      have hshift2 : Summable fun n : ℕ => rho * ((skewMotzkinCount n : ℝ) * rho ^ n) :=
        hsm.mul_left rho
      rw [← tsum_mul_left, ← hshift1.tsum_sub hshift2]
      refine tsum_congr fun n => ?_
      have hc : (skewMotzkinCount (n + 1) : ℝ) = (skewMotzkinCount n : ℝ) + (gk (n + 1) : ℝ) := by
        exact_mod_cast hgk_rel n
      rw [hc, pow_succ]; ring
    have hgk0 : gk 0 = 0 := by simp [gk]
    rw [hgk_sum_rho.tsum_eq_zero_add, hgk0, Nat.cast_zero, zero_mul, zero_add, h1]
    have hsm0 : ∑' n : ℕ, (skewMotzkinCount n : ℝ) * rho ^ n =
        1 + ∑' n : ℕ, (skewMotzkinCount (n + 1) : ℝ) * rho ^ (n + 1) := by
      rw [hsm.tsum_eq_zero_add, skewMotzkinCount_zero]; simp
    rw [hsm_val] at hsm0 ⊢
    have hc0_id : (1 - rho) * c0 - 1 = 1 := by
      rw [c0_def]
      have hrho_ne : rho ≠ 0 := rho_pos.ne'
      field_simp [hrho_ne]
      linear_combination cubicPoly_rho
    linarith
  have hgk2 : gk 2 = 1 := by
    have h := coeff_one_sub_X_mul_sm_ps_sub_one 2
    have h4 := coeff_four_b_ps
    have hu0 : PowerSeries.coeff 0 ((1 - PowerSeries.X) * sm_ps - 1) = 0 := by
      rw [coeff_one_sub_X_mul_sm_ps_sub_one]; simp
    have hu1 : PowerSeries.coeff 1 ((1 - PowerSeries.X) * sm_ps - 1) = 0 := by
      rw [coeff_one_sub_X_mul_sm_ps_sub_one]
      have h1 : gCount 1 0 = 0 := by rw [gCount_succ 0 0]; simp
      have h2 : kCount 1 0 = 0 := by rw [kCount_succ 0 0]; simp
      simp [h1, h2]
    rw [b_ps_def, sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one] at h4
    simp only [Nat.sub_self, Nat.sub_zero, show 4 - 1 = 3 from rfl, show 4 - 2 = 2 from rfl,
      show 4 - 3 = 1 from rfl, hu0, hu1, mul_zero, zero_mul, add_zero, zero_add] at h4
    rw [h] at h4
    have hq : ((gk 2 : ℚ)) ^ 2 = 1 := by dsimp [gk]; rw [sq]; exact_mod_cast h4
    have hn : gk 2 * gk 2 = 1 := by
      exact_mod_cast (by simpa [sq] using hq : ((gk 2 * gk 2 : ℕ) : ℚ) = 1)
    nlinarith
  have hgk3 : gk 3 = 3 := by
    have h2q : PowerSeries.coeff 2 ((1 - PowerSeries.X) * sm_ps - 1) = 1 := by
      rw [coeff_one_sub_X_mul_sm_ps_sub_one]; exact_mod_cast hgk2
    have h3q := coeff_one_sub_X_mul_sm_ps_sub_one 3
    have h5 := coeff_five_b_ps
    have hu0 : PowerSeries.coeff 0 ((1 - PowerSeries.X) * sm_ps - 1) = 0 := by
      rw [coeff_one_sub_X_mul_sm_ps_sub_one]; simp
    have hu1 : PowerSeries.coeff 1 ((1 - PowerSeries.X) * sm_ps - 1) = 0 := by
      rw [coeff_one_sub_X_mul_sm_ps_sub_one]
      have h1 : gCount 1 0 = 0 := by rw [gCount_succ 0 0]; simp
      have h2 : kCount 1 0 = 0 := by rw [kCount_succ 0 0]; simp
      simp [h1, h2]
    rw [b_ps_def, sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one] at h5
    simp only [Nat.sub_self, Nat.sub_zero, show 5 - 1 = 4 from rfl, show 5 - 2 = 3 from rfl,
      show 5 - 3 = 2 from rfl, show 5 - 4 = 1 from rfl, hu0, hu1, h2q, mul_zero, zero_mul,
      add_zero, zero_add, one_mul, mul_one] at h5
    rw [h3q] at h5
    have hq : (2 : ℚ) * (gk 3 : ℚ) = 6 := by dsimp [gk]; push_cast; linarith
    have hn : 2 * gk 3 = 6 := by exact_mod_cast (by simpa using hq : ((2 * gk 3 : ℕ) : ℚ) = 6)
    omega
  rw [← hgk_sum_z]
  have hsplit_z : ∑' n : ℕ, (gk n : ℂ) * z ^ n =
      ((gk 0 : ℂ) * z ^ 0 + (gk 1 : ℂ) * z ^ 1 + ((gk 2 : ℂ) * z ^ 2 + (gk 3 : ℂ) * z ^ 3)) +
        ∑' n : ℕ, (gk (n + 4) : ℂ) * z ^ (n + 4) := by
    have h4 := hgk_norm.of_norm.sum_add_tsum_nat_add 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h4
    rw [← h4]; ring
  have hsplit_rho : ∑' n : ℕ, (gk n : ℝ) * rho ^ n =
      ((gk 0 : ℝ) * rho ^ 0 + (gk 1 : ℝ) * rho ^ 1 +
          ((gk 2 : ℝ) * rho ^ 2 + (gk 3 : ℝ) * rho ^ 3)) +
        ∑' n : ℕ, (gk (n + 4) : ℝ) * rho ^ (n + 4) := by
    have h4 := hgk_sum_rho.sum_add_tsum_nat_add 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h4
    rw [← h4]; ring
  have hgk0 : gk 0 = 0 := by simp [gk]
  have hgk1 : gk 1 = 0 := by
    have h1 : gCount 1 0 = 0 := by rw [gCount_succ 0 0]; simp
    have h2 : kCount 1 0 = 0 := by rw [kCount_succ 0 0]; simp
    simp [gk, h1, h2]
  rw [hsplit_z, hgk0, hgk1, hgk2, hgk3]
  simp only [Nat.cast_zero, zero_mul, add_zero, zero_add, Nat.cast_one, one_mul, Nat.cast_ofNat]
  have hpair_lt : ‖z ^ 2 + 3 * z ^ 3‖ < rho ^ 2 + 3 * rho ^ 3 := by
    have hfact : z ^ 2 + 3 * z ^ 3 = z ^ 2 * ((1 : ℂ) + (3 : ℂ) * z) := by ring
    rw [hfact, norm_mul, norm_pow]
    have h3z : ‖(1 : ℂ) + ((3 : ℝ) : ℂ) * z‖ < 1 + 3 * rho :=
      norm_add_mul_lt_of_norm_le_rho (by norm_num) hz hzne
    have h3z' : ‖(1 : ℂ) + (3 : ℂ) * z‖ < 1 + 3 * rho := by simpa using h3z
    calc ‖z‖ ^ 2 * ‖(1 : ℂ) + (3 : ℂ) * z‖
        ≤ rho ^ 2 * ‖(1 : ℂ) + (3 : ℂ) * z‖ := by gcongr
      _ < rho ^ 2 * (1 + 3 * rho) := mul_lt_mul_of_pos_left h3z' (pow_pos rho_pos 2)
      _ = rho ^ 2 + 3 * rho ^ 3 := by ring
  have htail_le : ‖∑' n : ℕ, (gk (n + 4) : ℂ) * z ^ (n + 4)‖ ≤
      ∑' n : ℕ, (gk (n + 4) : ℝ) * rho ^ (n + 4) := by
    have hnsum : Summable fun n : ℕ => ‖(gk (n + 4) : ℂ) * z ^ (n + 4)‖ :=
      (summable_nat_add_iff 4).mpr hgk_norm
    have hrsum : Summable fun n : ℕ => (gk (n + 4) : ℝ) * rho ^ (n + 4) :=
      (summable_nat_add_iff 4).mpr hgk_sum_rho
    refine (norm_tsum_le_tsum_norm hnsum).trans (hnsum.tsum_le_tsum (fun n => ?_) hrsum)
    rw [norm_mul, norm_pow, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz _) (Nat.cast_nonneg _)
  calc ‖z ^ 2 + 3 * z ^ 3 + ∑' n : ℕ, (gk (n + 4) : ℂ) * z ^ (n + 4)‖
      ≤ ‖z ^ 2 + 3 * z ^ 3‖ + ‖∑' n : ℕ, (gk (n + 4) : ℂ) * z ^ (n + 4)‖ := norm_add_le _ _
    _ < (rho ^ 2 + 3 * rho ^ 3) + ∑' n : ℕ, (gk (n + 4) : ℝ) * rho ^ (n + 4) :=
        add_lt_add_of_lt_of_le hpair_lt htail_le
    _ = ∑' n : ℕ, (gk n : ℝ) * rho ^ n := by
        rw [hsplit_rho, hgk0, hgk1, hgk2, hgk3]; simp
    _ = 1 := hgk_rho_val

/-! ### Sectorial Contraction near `z = rho` and Key Domain Theorem -/

private theorem abs_arg_one_sub_div_lt {R : ℝ} {z : ℂ}
    (hz : z ∈ rescaledDeltaDomain (rho : ℂ) (Real.pi / 4) R) :
    |(1 - z / (rho : ℂ)).arg| < 3 * Real.pi / 4 := by
  rw [mem_rescaledDeltaDomain_iff, mem_deltaDomain_iff] at hz
  obtain ⟨_, hne1, harg⟩ := hz
  set w : ℂ := z / (rho : ℂ) - 1
  have hw0 : w ≠ 0 := sub_ne_zero.mpr hne1
  have hrew : 1 - z / (rho : ℂ) = -w := by dsimp [w]; ring
  rw [hrew]
  have hpi : |(-w).arg| = Real.pi - |w.arg| := by
    by_cases him : 0 < w.im
    · have hnn : 0 ≤ w.arg := Complex.arg_nonneg_iff.mpr him.le
      have hle : w.arg ≤ Real.pi := Complex.arg_le_pi w
      rw [Complex.arg_neg_eq_arg_sub_pi_of_im_pos him, abs_of_nonpos (by linarith),
        abs_of_nonneg hnn]
      ring
    · push Not at him
      rcases eq_or_lt_of_le him with him0 | him_neg
      · by_cases hre : 0 < w.re
        · have harg0 : w.arg = 0 := Complex.arg_eq_zero_iff.mpr ⟨hre.le, him0⟩
          have hneg : (-w).arg = Real.pi := by
            rw [Complex.arg_eq_pi_iff]
            exact ⟨by simp [hre], by simp [him0]⟩
          rw [harg0, hneg, abs_zero, abs_of_pos Real.pi_pos, sub_zero]
        · push Not at hre
          have hre_neg : w.re < 0 := lt_of_le_of_ne hre fun h0 => hw0 (Complex.ext h0 him0)
          have hargpi : w.arg = Real.pi := Complex.arg_eq_pi_iff.mpr ⟨hre_neg, him0⟩
          have hneg0 : (-w).arg = 0 :=
            Complex.arg_eq_zero_iff.mpr ⟨by simp [hre_neg.le], by simp [him0]⟩
          rw [hargpi, hneg0, abs_zero, abs_of_pos Real.pi_pos, sub_self]
      · have hneg : w.arg < 0 := Complex.arg_neg_iff.mpr him_neg
        have hgt : -Real.pi < w.arg := Complex.neg_pi_lt_arg w
        rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg him_neg, abs_of_pos (by linarith),
          abs_of_neg hneg]
        ring
  rw [hpi]
  linarith

/-- Argument identity and sector bound `|arg((1 - z / rho)^(1/2))| < 3π / 8` on any rescaled
$\Delta$-domain of half-angle `π / 4`. -/
theorem sqrt_one_sub_div_arg_lt {R : ℝ} {z : ℂ}
    (hz : z ∈ rescaledDeltaDomain (rho : ℂ) (Real.pi / 4) R) :
    (((1 - z / (rho : ℂ)) ^ (1 / 2 : ℂ)).arg) = (1 - z / (rho : ℂ)).arg / 2 ∧
      |((1 - z / (rho : ℂ)) ^ (1 / 2 : ℂ)).arg| < 3 * Real.pi / 8 := by
  have harg := abs_arg_one_sub_div_lt hz
  have hne : 1 - z / (rho : ℂ) ≠ 0 := by
    rw [mem_rescaledDeltaDomain_iff, mem_deltaDomain_iff] at hz
    exact sub_ne_zero.mpr hz.2.1.symm
  have hcpow : (1 - z / (rho : ℂ)) ^ (1 / 2 : ℂ) =
      Complex.exp (Complex.log (1 - z / (rho : ℂ)) * (1 / 2 : ℂ)) :=
    Complex.cpow_def_of_ne_zero hne (1 / 2 : ℂ)
  have him : (Complex.log (1 - z / (rho : ℂ)) * (1 / 2 : ℂ)).im =
      (1 - z / (rho : ℂ)).arg / 2 := by
    rw [Complex.mul_im]
    simp [Complex.log_im]
    ring
  have hlo : -Real.pi < (Complex.log (1 - z / (rho : ℂ)) * (1 / 2 : ℂ)).im := by
    rw [him]; linarith [(abs_lt.mp harg).1, Real.pi_pos]
  have hhi : (Complex.log (1 - z / (rho : ℂ)) * (1 / 2 : ℂ)).im ≤ Real.pi := by
    rw [him]; linarith [(abs_lt.mp harg).2, Real.pi_pos]
  have harg_eq : ((1 - z / (rho : ℂ)) ^ (1 / 2 : ℂ)).arg = (1 - z / (rho : ℂ)).arg / 2 := by
    rw [hcpow, ← Complex.log_im, Complex.log_exp hlo hhi, him]
  refine ⟨harg_eq, ?_⟩
  rw [harg_eq, abs_div, abs_of_pos (two_pos (α := ℝ))]
  linarith

private theorem norm_one_sub_div_one_add_lt_one {u : ℂ} (hu : 0 < u.re) :
    ‖(1 - u) / (1 + u)‖ < 1 := by
  have hdiff : ‖1 + u‖ ^ 2 - ‖1 - u‖ ^ 2 = 4 * u.re := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.normSq_apply]
    simp [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
    ring
  have hlt_sq : ‖1 - u‖ ^ 2 < ‖1 + u‖ ^ 2 := by linarith
  have hlt : ‖1 - u‖ < ‖1 + u‖ := by nlinarith [norm_nonneg (1 - u), norm_nonneg (1 + u)]
  rw [norm_div, div_lt_one (lt_of_le_of_lt (norm_nonneg _) hlt)]
  exact hlt

private theorem re_mul_sqrt_pos_near_rho {f : ℂ → ℂ} {c : ℝ} (hc : 0 < c)
    (hf : ContinuousAt f (rho : ℂ)) (hf_rho : f (rho : ℂ) = (c : ℂ)) :
    ∀ᶠ z in 𝓝[rescaledDeltaDomain (rho : ℂ) (Real.pi / 4) (11 / 10)] (rho : ℂ),
      0 < (f z * (1 - z / (rho : ℂ)) ^ (1 / 2 : ℂ)).re := by
  have hcos : 0 < Real.cos (3 * Real.pi / 8) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hε : 0 < c * Real.cos (3 * Real.pi / 8) := mul_pos hc hcos
  have hnear : ∀ᶠ z in 𝓝 (rho : ℂ), ‖f z - (c : ℂ)‖ < c * Real.cos (3 * Real.pi / 8) := by
    have ht : Tendsto (fun z : ℂ => ‖f z - (c : ℂ)‖) (𝓝 (rho : ℂ)) (𝓝 0) := by
      simpa [hf_rho] using ((hf.sub (continuousAt_const (y := (c : ℂ)))).norm).tendsto
    exact ht.eventually (gt_mem_nhds hε)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hnear] with z hz hfz
  set s : ℂ := (1 - z / (rho : ℂ)) ^ (1 / 2 : ℂ)
  have hs_ne : s ≠ 0 := by
    have h1 : 1 - z / (rho : ℂ) ≠ 0 := by
      rw [mem_rescaledDeltaDomain_iff, mem_deltaDomain_iff] at hz
      exact sub_ne_zero.mpr hz.2.1.symm
    exact Complex.cpow_ne_zero_iff.mpr (Or.inl h1)
  have hs_arg : |s.arg| < 3 * Real.pi / 8 := (sqrt_one_sub_div_arg_lt hz).2
  have hcos_le : Real.cos (3 * Real.pi / 8) ≤ Real.cos s.arg := by
    rw [← Real.cos_abs s.arg]
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨abs_nonneg _, hs_arg.le.trans (by linarith [Real.pi_pos])⟩
      ⟨by positivity [Real.pi_pos], by linarith [Real.pi_pos]⟩ hs_arg.le
  have hs_re : ‖s‖ * Real.cos (3 * Real.pi / 8) ≤ s.re := by
    calc ‖s‖ * Real.cos (3 * Real.pi / 8)
        ≤ ‖s‖ * Real.cos s.arg := mul_le_mul_of_nonneg_left hcos_le (norm_nonneg s)
      _ = s.re := Complex.norm_mul_cos_arg s
  have hsplit : (f z * s).re = c * s.re + ((f z - (c : ℂ)) * s).re := by
    have heq : f z * s = (c : ℂ) * s + (f z - (c : ℂ)) * s := by ring
    rw [heq, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero]
  have hrem : -‖f z - (c : ℂ)‖ * ‖s‖ ≤ ((f z - (c : ℂ)) * s).re := by
    have h := Complex.re_le_norm (-((f z - (c : ℂ)) * s))
    rw [Complex.neg_re, norm_neg, norm_mul] at h
    linarith
  rw [hsplit]
  have hs_pos : 0 < ‖s‖ := norm_pos_iff.mpr hs_ne
  nlinarith

/-- Evaluation `A_analytic rho = cL0`. -/
theorem A_analytic_rho : A_analytic (rho : ℂ) = (cL0 : ℂ) := by
  rw [A_analytic_apply, cL0_def]
  push_cast; rfl

/-- Evaluation `Q_analytic rho = -2 * rho ^ 2`. -/
theorem Q_analytic_rho : Q_analytic (rho : ℂ) = ((-2 * rho ^ 2 : ℝ) : ℂ) := by
  rw [Q_analytic_apply]
  have hcubic : (1 : ℂ) - 3 * (rho : ℂ) - (rho : ℂ) ^ 2 - (rho : ℂ) ^ 3 = 0 := by
    exact_mod_cast cubicPoly_rho
  push_cast
  linear_combination -hcubic

/-- Evaluation `(gPoly rho) ^ (1 / 2) = sqrt(rho * cRad)`. -/
theorem gPoly_sqrt_rho :
    (gPoly (rho : ℂ)) ^ (1 / 2 : ℂ) = ((Real.sqrt (rho * cRad) : ℝ) : ℂ) := by
  rw [gPoly_rho, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
    ← Complex.ofReal_cpow (mul_nonneg rho_pos.le cRad_pos.le), ← Real.sqrt_eq_rpow]

/-- Continuity of `(gPoly z) ^ (1 / 2)` at `z = rho`. -/
theorem continuousAt_gPoly_sqrt_rho :
    ContinuousAt (fun z : ℂ => (gPoly z) ^ (1 / 2 : ℂ)) (rho : ℂ) := by
  have hg : ContinuousAt gPoly (rho : ℂ) := by rw [gPoly_def]; fun_prop
  have hre : 0 < (gPoly (rho : ℂ)).re := by
    refine gPoly_re_pos ?_
    rw [Complex.norm_real, Real.norm_of_nonneg rho_pos.le]
    linarith [rho_pos]
  exact hg.cpow continuousAt_const (Or.inl hre)

/-- **Key Domain Theorem**: there exists `R ∈ (1, 11 / 10]` such that throughout
`rescaledDeltaDomain (rho : ℂ) (π / 4) R`, both `‖qAnalytic z‖ < 1` and `‖bAnalytic z‖ < 1`, and
the denominators `A_analytic z + omAnalytic z` and `Q_analytic z - (1 - z) * W_analytic z` are
nowhere zero. -/
theorem exists_avgHeightDeltaRadius :
    ∃ R : ℝ, 1 < R ∧ R ≤ 11 / 10 ∧
      ∀ z ∈ rescaledDeltaDomain (rho : ℂ) (Real.pi / 4) R,
        ‖qAnalytic z‖ < 1 ∧ ‖bAnalytic z‖ < 1 ∧
          A_analytic z + omAnalytic z ≠ 0 ∧ Q_analytic z - (1 - z) * W_analytic z ≠ 0 := by
  let Δ0 := rescaledDeltaDomain (rho : ℂ) (Real.pi / 4) (11 / 10)
  have hΔ0_open : IsOpen Δ0 :=
    isOpen_rescaledDeltaDomain (by positivity) (by linarith [Real.pi_pos])
  -- Step 1: Near `rho` inside `Δ0`, `‖qAnalytic z‖ < 1` and `‖bAnalytic z‖ < 1`.
  have hA_ne : A_analytic (rho : ℂ) ≠ 0 := by
    rw [A_analytic_rho]; exact Complex.ofReal_ne_zero.mpr cL0_pos.ne'
  have hQ_ne : -Q_analytic (rho : ℂ) ≠ 0 := by
    rw [Q_analytic_rho]
    have hpos : (0 : ℝ) < 2 * rho ^ 2 := by positivity [rho_pos]
    intro h0
    have : ((-2 * rho ^ 2 : ℝ) : ℂ) = 0 := neg_eq_zero.mp h0
    have : -2 * rho ^ 2 = 0 := Complex.ofReal_eq_zero.mp this
    linarith
  let fq : ℂ → ℂ := fun z => (1 + z) * (gPoly z) ^ (1 / 2 : ℂ) / A_analytic z
  let fb : ℂ → ℂ := fun z => (1 - z) * (gPoly z) ^ (1 / 2 : ℂ) / (-Q_analytic z)
  have hfq_cont : ContinuousAt fq (rho : ℂ) := by
    have hA_cont : ContinuousAt A_analytic (rho : ℂ) := by rw [A_analytic_def]; fun_prop
    exact (((continuousAt_const.add continuousAt_id).mul continuousAt_gPoly_sqrt_rho).div
      hA_cont hA_ne)
  have hfb_cont : ContinuousAt fb (rho : ℂ) := by
    have hQ_cont : ContinuousAt (fun z : ℂ => -Q_analytic z) (rho : ℂ) := by
      rw [Q_analytic_def]; fun_prop
    exact (((continuousAt_const.sub continuousAt_id).mul continuousAt_gPoly_sqrt_rho).div
      hQ_cont hQ_ne)
  have hfq_rho : fq (rho : ℂ) = (((1 + rho) * Real.sqrt (rho * cRad) / cL0 : ℝ) : ℂ) := by
    simp only [fq, A_analytic_rho, gPoly_sqrt_rho]; push_cast; rfl
  have hfb_rho : fb (rho : ℂ) = (((1 - rho) * Real.sqrt (rho * cRad) / (2 * rho ^ 2) : ℝ) : ℂ) := by
    simp only [fb, Q_analytic_rho, gPoly_sqrt_rho]; push_cast; ring
  have hcq_pos : 0 < (1 + rho) * Real.sqrt (rho * cRad) / cL0 :=
    div_pos (mul_pos (by linarith [rho_pos]) (Real.sqrt_pos.mpr (mul_pos rho_pos cRad_pos))) cL0_pos
  have hcb_pos : 0 < (1 - rho) * Real.sqrt (rho * cRad) / (2 * rho ^ 2) :=
    div_pos (mul_pos (sub_pos.mpr rho_lt_one) (Real.sqrt_pos.mpr (mul_pos rho_pos cRad_pos)))
      (by positivity [rho_pos])
  have hnear_q : ∀ᶠ z in 𝓝[Δ0] (rho : ℂ), ‖qAnalytic z‖ < 1 := by
    have hA_nz : ∀ᶠ z in 𝓝 (rho : ℂ), A_analytic z ≠ 0 := by
      have hA_cont : ContinuousAt A_analytic (rho : ℂ) := by rw [A_analytic_def]; fun_prop
      exact hA_cont.eventually_ne hA_ne
    filter_upwards [re_mul_sqrt_pos_near_rho hcq_pos hfq_cont hfq_rho,
      nhdsWithin_le_nhds hA_nz] with z hre hAz
    have hq_rew : qAnalytic z =
        (1 - fq z * (1 - z / (rho : ℂ)) ^ (1 / 2 : ℂ)) /
          (1 + fq z * (1 - z / (rho : ℂ)) ^ (1 / 2 : ℂ)) := by
      simp only [qAnalytic_apply, omAnalytic_apply, W_analytic_apply, fq]
      field_simp [hAz]
    rw [hq_rew]
    exact norm_one_sub_div_one_add_lt_one hre
  have hnear_b : ∀ᶠ z in 𝓝[Δ0] (rho : ℂ), ‖bAnalytic z‖ < 1 := by
    have hQ_nz : ∀ᶠ z in 𝓝 (rho : ℂ), -Q_analytic z ≠ 0 := by
      have hQ_cont : ContinuousAt (fun z : ℂ => -Q_analytic z) (rho : ℂ) := by
        rw [Q_analytic_def]; fun_prop
      exact hQ_cont.eventually_ne hQ_ne
    filter_upwards [re_mul_sqrt_pos_near_rho hcb_pos hfb_cont hfb_rho,
      nhdsWithin_le_nhds hQ_nz] with z hre hQz
    have hb_rew : bAnalytic z =
        (1 - fb z * (1 - z / (rho : ℂ)) ^ (1 / 2 : ℂ)) /
          (1 + fb z * (1 - z / (rho : ℂ)) ^ (1 / 2 : ℂ)) := by
      simp only [bAnalytic_apply, W_analytic_apply, fb]
      have hQz' : Q_analytic z ≠ 0 := neg_ne_zero.mp hQz
      field_simp [hQz, hQz']
      ring
    rw [hb_rew]
    exact norm_one_sub_div_one_add_lt_one hre
  have hnear_both : ∀ᶠ z in 𝓝[Δ0] (rho : ℂ), ‖qAnalytic z‖ < 1 ∧ ‖bAnalytic z‖ < 1 :=
    hnear_q.and hnear_b
  obtain ⟨δ, hδ_pos, hδ_sub⟩ :=
    (Metric.nhds_basis_ball.inf_principal Δ0).eventually_iff.mp hnear_both
  have hδ : ∀ {z : ℂ}, dist z (rho : ℂ) < δ → z ∈ Δ0 → ‖qAnalytic z‖ < 1 ∧ ‖bAnalytic z‖ < 1 :=
    fun hdist hzΔ => hδ_sub ⟨hdist, hzΔ⟩
  -- Step 2: Compactness away from `rho` on `‖z‖ ≤ rho` extends to an open thickening.
  let U : Set ℂ := {z ∈ Δ0 | ‖qAnalytic z‖ < 1 ∧ ‖bAnalytic z‖ < 1}
  have hq_cont_Δ0 : ContinuousOn qAnalytic Δ0 := by
    rw [qAnalytic_def]
    have hA_c : ContinuousOn A_analytic Δ0 := by rw [A_analytic_def]; fun_prop
    have hom_c : ContinuousOn omAnalytic Δ0 := by
      rw [omAnalytic_def]
      exact (continuousOn_const.add continuousOn_id).mul differentiableOn_W_analytic.continuousOn
    exact (hA_c.sub hom_c).div (hA_c.add hom_c) fun z hz =>
      A_add_om_ne_zero (norm_lt_one_of_mem_delta11 hz)
  have hb_cont_Δ0 : ContinuousOn bAnalytic Δ0 := by
    rw [bAnalytic_def]
    have hQ_c : ContinuousOn Q_analytic Δ0 := by rw [Q_analytic_def]; fun_prop
    have hw_c : ContinuousOn (fun z : ℂ => (1 - z) * W_analytic z) Δ0 :=
      (continuousOn_const.sub continuousOn_id).mul differentiableOn_W_analytic.continuousOn
    exact (hQ_c.add hw_c).div (hQ_c.sub hw_c) fun z _ => Q_sub_one_sub_mul_W_ne_zero z
  have hU_open : IsOpen U := by
    have h1 : IsOpen {z ∈ Δ0 | ‖qAnalytic z‖ < 1} :=
      hq_cont_Δ0.norm.isOpen_inter_preimage hΔ0_open isOpen_Iio
    have h2 : IsOpen {z ∈ Δ0 | ‖bAnalytic z‖ < 1} :=
      hb_cont_Δ0.norm.isOpen_inter_preimage hΔ0_open isOpen_Iio
    have heq : U = {z ∈ Δ0 | ‖qAnalytic z‖ < 1} ∩ {z ∈ Δ0 | ‖bAnalytic z‖ < 1} := by
      ext z; simp only [U, Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
    rw [heq]; exact h1.inter h2
  let K : Set ℂ := Metric.closedBall (0 : ℂ) rho ∩ {z : ℂ | δ / 2 ≤ ‖z - (rho : ℂ)‖}
  have hK_compact : IsCompact K := by
    refine (isCompact_closedBall (0 : ℂ) rho).inter_right ?_
    exact isClosed_le continuous_const (continuous_id.sub continuous_const).norm
  have hK_sub_U : K ⊆ U := fun z hz => by
    have hz_le : ‖z‖ ≤ rho := by simpa [Metric.mem_closedBall, dist_zero_right] using hz.1
    have hzne : z ≠ (rho : ℂ) := by
      intro h0
      have hge : δ / 2 ≤ ‖z - (rho : ℂ)‖ := hz.2
      rw [h0, sub_self, norm_zero] at hge
      linarith
    have hz_Δ0 : z ∈ Δ0 := by
      rw [mem_rescaledDeltaDomain_iff]
      refine closedBall_sdiff_one_subset_deltaDomain (by linarith [Real.pi_pos]) (by norm_num) ?_
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right, norm_div, Complex.norm_real,
          Real.norm_of_nonneg rho_pos.le, div_le_one rho_pos]
        exact hz_le
      · intro h1
        rw [Set.mem_singleton_iff, div_eq_one_iff_eq (Complex.ofReal_ne_zero.mpr rho_pos.ne')] at h1
        exact hzne h1
    exact ⟨hz_Δ0, norm_qAnalytic_lt_one_of_norm_le_rho hz_le hzne,
      norm_bAnalytic_lt_one_of_norm_le_rho hz_le hzne⟩
  obtain ⟨ε, hε_pos, hthick⟩ := hK_compact.exists_thickening_subset_open hU_open hK_sub_U
  -- Step 3: Choose `R ∈ (1, 11 / 10]` so every point of `Δ_R` lies either in the `δ`-ball or in
  -- `Metric.thickening ε K`.
  let η : ℝ := min (ε / 2) (δ / 2)
  have hη_pos : 0 < η := lt_min (half_pos hε_pos) (half_pos hδ_pos)
  let R : ℝ := min (11 / 10) (1 + η / rho)
  have hR_gt : 1 < R := lt_min (by norm_num) (by linarith [div_pos hη_pos rho_pos])
  have hR_le : R ≤ 11 / 10 := min_le_left _ _
  refine ⟨R, hR_gt, hR_le, fun z hz => ?_⟩
  have hz_Δ0 : z ∈ Δ0 := rescaledDeltaDomain_mono le_rfl hR_le hz
  have hA_nz := A_add_om_ne_zero (norm_lt_one_of_mem_delta11 hz_Δ0)
  have hQ_nz := Q_sub_one_sub_mul_W_ne_zero z
  suffices hqb : ‖qAnalytic z‖ < 1 ∧ ‖bAnalytic z‖ < 1 from ⟨hqb.1, hqb.2, hA_nz, hQ_nz⟩
  by_cases hclose : dist z (rho : ℂ) < δ
  · exact hδ hclose hz_Δ0
  · push Not at hclose
    have hnorm_lt : ‖z‖ < R * rho := by
      rw [mem_rescaledDeltaDomain_iff, mem_deltaDomain_iff, norm_div, Complex.norm_real,
        Real.norm_of_nonneg rho_pos.le, div_lt_iff₀ rho_pos] at hz
      exact hz.1
    by_cases hle : ‖z‖ ≤ rho
    · have hzK : z ∈ K := ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hle, by
        change δ / 2 ≤ ‖z - (rho : ℂ)‖
        rw [← dist_eq_norm]; linarith⟩
      exact (hK_sub_U hzK).2
    · push Not at hle
      have hz_pos : 0 < ‖z‖ := rho_pos.trans hle
      let z₀ : ℂ := ((rho / ‖z‖ : ℝ) : ℂ) * z
      have hz₀_norm : ‖z₀‖ = rho := by
        simp only [z₀, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (div_nonneg rho_pos.le hz_pos.le)]
        exact div_mul_cancel₀ rho hz_pos.ne'
      have hdist_z₀ : dist z z₀ < η := by
        have hsub : z - z₀ = (((1 - rho / ‖z‖ : ℝ) : ℂ)) * z := by
          dsimp [z₀]; push_cast; ring
        have h1_nn : 0 ≤ 1 - rho / ‖z‖ := sub_nonneg.mpr ((div_le_one hz_pos).mpr hle.le)
        rw [dist_eq_norm, hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg h1_nn, sub_mul,
          one_mul, div_mul_cancel₀ rho hz_pos.ne']
        have hR_le2 : R ≤ 1 + η / rho := min_le_right _ _
        have hmul : R * rho ≤ rho + η := by
          calc R * rho ≤ (1 + η / rho) * rho := mul_le_mul_of_nonneg_right hR_le2 rho_pos.le
            _ = rho + η := by field_simp [rho_pos.ne']
        linarith
      have hz₀_K : z₀ ∈ K := by
        refine ⟨by rw [Metric.mem_closedBall, dist_zero_right, hz₀_norm], ?_⟩
        change δ / 2 ≤ ‖z₀ - (rho : ℂ)‖
        have htri := dist_triangle z z₀ (rho : ℂ)
        rw [← dist_eq_norm]
        have hη_le : η ≤ δ / 2 := min_le_right _ _
        linarith
      have hz_thick : z ∈ Metric.thickening ε K := by
        rw [Metric.mem_thickening_iff]
        refine ⟨z₀, hz₀_K, ?_⟩
        have hη_le : η ≤ ε / 2 := min_le_left _ _
        linarith
      exact (hthick hz_thick).2

/-- Chosen $\Delta$-domain radius `avgHeightR ∈ (1, 11 / 10]` on which `‖qAnalytic‖ < 1` and
`‖bAnalytic‖ < 1`. -/
noncomputable def avgHeightR : ℝ := exists_avgHeightDeltaRadius.choose

/-- Lower bound `1 < avgHeightR`. -/
theorem avgHeightR_gt_one : 1 < avgHeightR :=
  exists_avgHeightDeltaRadius.choose_spec.1

/-- Upper bound `avgHeightR ≤ 11 / 10`. -/
theorem avgHeightR_le : avgHeightR ≤ 11 / 10 :=
  exists_avgHeightDeltaRadius.choose_spec.2.1

/-- Strict contraction and denominator nonvanishing throughout
`rescaledDeltaDomain (rho : ℂ) (π / 4) avgHeightR`. -/
theorem avgHeightR_mem_bounds {z : ℂ}
    (hz : z ∈ rescaledDeltaDomain (rho : ℂ) (Real.pi / 4) avgHeightR) :
    ‖qAnalytic z‖ < 1 ∧ ‖bAnalytic z‖ < 1 ∧
      A_analytic z + omAnalytic z ≠ 0 ∧ Q_analytic z - (1 - z) * W_analytic z ≠ 0 :=
  exists_avgHeightDeltaRadius.choose_spec.2.2 z hz

end Papers.arxiv_2203_14999

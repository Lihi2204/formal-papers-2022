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
public import PaperLib.Combinatorics.Analytic.DeltaDomain
public import PaperLib.Combinatorics.Analytic.DeltaTransfer
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymptotics for the Number of Skew Motzkin Paths

This module formalizes Section 4 of Helmut Prodinger, *Partial Skew Motzkin Paths*
(`arXiv:2203.14999v2`), working under standard Lean axioms:

1. **Dominant singularity `rho`**: unique root of `cubicPoly x = 1 - 3 x - x ^ 2 - x ^ 3` in
   `(0, 1)`, with verified 12-digit bounds `0.295597742522 < rho < 0.295597742523`.
2. **Exact algebraic constants `cRad`, `c0`, `c1`, `c2`**: positivity and verified 8-digit
   numerical bounds matching the paper's singular expansion around `rho`.
3. **Analytic continuation on a Flajolet–Odlyzko $\Delta$-domain**: factorization of the radicand
   `(1 - z) (1 - 3 z - z ^ 2 - z ^ 3) = (1 - z / rho) * gPoly z`, slit-plane membership of
   `gPoly z` on the ball of radius `(11 / 10) * rho`, holomorphic continuation `smAnalytic` of the
   generating function `SM(z)` on `rescaledDeltaDomain (rho : ℂ) (Real.pi / 4) (11 / 10)`, and
   agreement with the combinatorial power series near `0`.
4. **Singularity analysis and asymptotic formula**: square-root singular expansion at `rho` and the
   Section 4 main asymptotic theorem `skewMotzkinCount_asymptotics`:
   `skewMotzkinCount n ~ c2 * (1 / (2 * Real.sqrt Real.pi)) * (rho ^ n)⁻¹ * n ^ (-3 / 2)`.
-/

public section

namespace Papers.arxiv_2203_14999

open Filter Topology Asymptotics Combinatorics.Analytic
open scoped Topology Asymptotics

/-! ### Dominant Singularity `rho` -/

/-- The cubic polynomial `1 - 3 x - x ^ 2 - x ^ 3` governing the dominant singularity of `SM(z)`. -/
def cubicPoly (x : ℝ) : ℝ :=
  1 - 3 * x - x ^ 2 - x ^ 3

/-- Definitional expansion of `cubicPoly`. -/
theorem cubicPoly_def :
    cubicPoly = fun x : ℝ => 1 - 3 * x - x ^ 2 - x ^ 3 := by rfl

/-- Evaluation of `cubicPoly` at a real point. -/
@[simp] theorem cubicPoly_apply (x : ℝ) :
    cubicPoly x = 1 - 3 * x - x ^ 2 - x ^ 3 := by rfl

private theorem cubicPoly_strictAntiOn_nonneg :
    StrictAntiOn cubicPoly (Set.Ici (0 : ℝ)) := by
  intro x hx y hy hxy
  simp only [Set.mem_Ici] at hx hy
  simp only [cubicPoly_apply]
  have hdiff : (1 - 3 * x - x ^ 2 - x ^ 3) - (1 - 3 * y - y ^ 2 - y ^ 3) =
      (y - x) * (3 + (x + y) + (x ^ 2 + x * y + y ^ 2)) := by ring
  have hpos : 0 < (y - x) * (3 + (x + y) + (x ^ 2 + x * y + y ^ 2)) := by
    have h1 : 0 < y - x := sub_pos.mpr hxy
    have h2 : 0 < 3 + (x + y) + (x ^ 2 + x * y + y ^ 2) := by nlinarith
    exact mul_pos h1 h2
  linarith

/-- Existence and uniqueness of the dominant singularity `rho ∈ (0, 1)` solving
`1 - 3 x - x ^ 2 - x ^ 3 = 0`. -/
theorem existsUnique_rho :
    ∃! x : ℝ, 0 < x ∧ x < 1 ∧ cubicPoly x = 0 := by
  have hcont : ContinuousOn cubicPoly (Set.Icc (0 : ℝ) 1) := by
    rw [cubicPoly_def]
    fun_prop
  have hmem : (0 : ℝ) ∈ Set.Icc (cubicPoly 1) (cubicPoly 0) := by
    simp only [cubicPoly_apply, Set.mem_Icc]
    norm_num
  obtain ⟨x, hxIcc, hx0⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hcont hmem
  have hx_pos : 0 < x := by
    rcases eq_or_lt_of_le hxIcc.1 with rfl | hlt
    · simp only [cubicPoly_apply] at hx0; norm_num at hx0
    · exact hlt
  have hx_lt : x < 1 := by
    rcases eq_or_lt_of_le hxIcc.2 with rfl | hlt
    · simp only [cubicPoly_apply] at hx0; norm_num at hx0
    · exact hlt
  refine ⟨x, ⟨hx_pos, hx_lt, hx0⟩, ?_⟩
  rintro y ⟨hy_pos, _, hy0⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := cubicPoly_strictAntiOn_nonneg hy_pos.le hx_pos.le hlt
    linarith
  · have := cubicPoly_strictAntiOn_nonneg hx_pos.le hy_pos.le hgt
    linarith

/-- The dominant singularity `rho` of the skew Motzkin generating function `SM(z)`, defined as
the unique root of `1 - 3 x - x ^ 2 - x ^ 3 = 0` in `(0, 1)`. -/
noncomputable def rho : ℝ :=
  existsUnique_rho.choose

/-- Positivity of the dominant singularity `rho`. -/
theorem rho_pos : 0 < rho :=
  existsUnique_rho.choose_spec.1.1

/-- Upper bound `rho < 1`. -/
theorem rho_lt_one : rho < 1 :=
  existsUnique_rho.choose_spec.1.2.1

/-- Defining cubic equation `1 - 3 rho - rho ^ 2 - rho ^ 3 = 0`. -/
theorem cubicPoly_rho : 1 - 3 * rho - rho ^ 2 - rho ^ 3 = 0 :=
  existsUnique_rho.choose_spec.1.2.2

/-- Uniqueness characterization of `rho` in `(0, 1)`. -/
theorem rho_unique {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hroot : cubicPoly x = 0) :
    x = rho :=
  existsUnique_rho.choose_spec.2 x ⟨hx0, hx1, hroot⟩

/-- Verified 12-digit interval bounds `0.295597742522 < rho < 0.295597742523`. -/
theorem rho_bounds :
    (295597742522 / 1000000000000 : ℝ) < rho ∧ rho < (295597742523 / 1000000000000 : ℝ) := by
  have hrho0 : cubicPoly rho = 0 := cubicPoly_rho
  constructor
  · by_contra hle
    push Not at hle
    have hval : 0 < cubicPoly (295597742522 / 1000000000000 : ℝ) := by
      simp only [cubicPoly_apply]; norm_num
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [heq] at hrho0; linarith
    · have := cubicPoly_strictAntiOn_nonneg rho_pos.le (by norm_num) hlt
      linarith
  · by_contra hle
    push Not at hle
    have hval : cubicPoly (295597742523 / 1000000000000 : ℝ) < 0 := by
      simp only [cubicPoly_apply]; norm_num
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [← heq] at hrho0; linarith
    · have := cubicPoly_strictAntiOn_nonneg (by norm_num) rho_pos.le hlt
      linarith

/-! ### Exact Algebraic Constants and Verified Numerical Bounds -/

/-- Exact radicand slope constant `(1 - rho) * (3 + 2 rho + 3 rho ^ 2)` at `z = rho`. -/
noncomputable def cRad : ℝ :=
  (1 - rho) * (3 + 2 * rho + 3 * rho ^ 2)

/-- Exact constant term `c0 = (1 - rho) ^ 2 / (2 * rho ^ 2)` in the singular expansion of `SM`. -/
noncomputable def c0 : ℝ :=
  (1 - rho) ^ 2 / (2 * rho ^ 2)

/-- Exact coefficient `c1 = sqrt(cRad) / (2 * rho ^ 2)` of `sqrt(rho - z)`. -/
noncomputable def c1 : ℝ :=
  Real.sqrt cRad / (2 * rho ^ 2)

/-- Exact coefficient `c2 = c1 * sqrt(rho)` of `sqrt(1 - z / rho)` in the singular expansion. -/
noncomputable def c2 : ℝ :=
  c1 * Real.sqrt rho

/-- Definitional expansion of `cRad`. -/
theorem cRad_def : cRad = (1 - rho) * (3 + 2 * rho + 3 * rho ^ 2) := by rfl

/-- Definitional expansion of `c0`. -/
theorem c0_def : c0 = (1 - rho) ^ 2 / (2 * rho ^ 2) := by rfl

/-- Definitional expansion of `c1`. -/
theorem c1_def : c1 = Real.sqrt cRad / (2 * rho ^ 2) := by rfl

/-- Definitional expansion of `c2`. -/
theorem c2_def : c2 = c1 * Real.sqrt rho := by rfl

/-- Positivity of `cRad`. -/
theorem cRad_pos : 0 < cRad := by
  rw [cRad_def]
  have h1 : 0 < 1 - rho := sub_pos.mpr rho_lt_one
  have h2 : 0 < 3 + 2 * rho + 3 * rho ^ 2 := by nlinarith [rho_pos]
  exact mul_pos h1 h2

/-- Positivity of `c0`. -/
theorem c0_pos : 0 < c0 := by
  rw [c0_def]
  have h1 : 0 < 1 - rho := sub_pos.mpr rho_lt_one
  have h2 : 0 < rho := rho_pos
  positivity

/-- Positivity of `c1`. -/
theorem c1_pos : 0 < c1 := by
  rw [c1_def]
  have h1 : 0 < Real.sqrt cRad := Real.sqrt_pos.mpr cRad_pos
  have h2 : 0 < rho := rho_pos
  positivity

/-- Positivity of `c2`. -/
theorem c2_pos : 0 < c2 := by
  rw [c2_def]
  exact mul_pos c1_pos (Real.sqrt_pos.mpr rho_pos)

private theorem cRad_bounds_tight :
    (2714294041 / 1000000000 : ℝ) < cRad ∧ cRad < (2714294042 / 1000000000 : ℝ) := by
  obtain ⟨hlo, hhi⟩ := rho_bounds
  rw [cRad_def]
  have h1lo : 1 - (295597742523 / 1000000000000 : ℝ) < 1 - rho := by linarith
  have h1hi : 1 - rho < 1 - (295597742522 / 1000000000000 : ℝ) := by linarith
  have h2lo : 3 + 2 * (295597742522 / 1000000000000 : ℝ) +
      3 * (295597742522 / 1000000000000 : ℝ) ^ 2 < 3 + 2 * rho + 3 * rho ^ 2 := by nlinarith
  have h2hi : 3 + 2 * rho + 3 * rho ^ 2 < 3 + 2 * (295597742523 / 1000000000000 : ℝ) +
      3 * (295597742523 / 1000000000000 : ℝ) ^ 2 := by nlinarith
  constructor
  · have hmul : (1 - (295597742523 / 1000000000000 : ℝ)) *
        (3 + 2 * (295597742522 / 1000000000000 : ℝ) +
          3 * (295597742522 / 1000000000000 : ℝ) ^ 2) <
        (1 - rho) * (3 + 2 * rho + 3 * rho ^ 2) :=
      mul_lt_mul'' h1lo h2lo (by norm_num) (by norm_num)
    linarith [show (2714294041 / 1000000000 : ℝ) <
      (1 - (295597742523 / 1000000000000 : ℝ)) *
        (3 + 2 * (295597742522 / 1000000000000 : ℝ) +
          3 * (295597742522 / 1000000000000 : ℝ) ^ 2) by norm_num]
  · have hmul : (1 - rho) * (3 + 2 * rho + 3 * rho ^ 2) <
        (1 - (295597742522 / 1000000000000 : ℝ)) *
        (3 + 2 * (295597742523 / 1000000000000 : ℝ) +
          3 * (295597742523 / 1000000000000 : ℝ) ^ 2) :=
      mul_lt_mul'' h1hi h2hi (sub_nonneg.mpr rho_lt_one.le) (by nlinarith [rho_pos])
    linarith [show (1 - (295597742522 / 1000000000000 : ℝ)) *
        (3 + 2 * (295597742523 / 1000000000000 : ℝ) +
          3 * (295597742523 / 1000000000000 : ℝ) ^ 2) <
        (2714294042 / 1000000000 : ℝ) by norm_num]

/-- Verified 8-digit bounds `2.71429404 < cRad < 2.71429405`. -/
theorem cRad_bounds :
    (271429404 / 100000000 : ℝ) < cRad ∧ cRad < (271429405 / 100000000 : ℝ) := by
  obtain ⟨hlo, hhi⟩ := cRad_bounds_tight
  constructor <;> linarith

/-- Verified 8-digit bounds `2.83928675 < c0 < 2.83928676`. -/
theorem c0_bounds :
    (283928675 / 100000000 : ℝ) < c0 ∧ c0 < (283928676 / 100000000 : ℝ) := by
  obtain ⟨hlo, hhi⟩ := rho_bounds
  rw [c0_def]
  have hden : 0 < 2 * rho ^ 2 := by positivity [rho_pos]
  rw [lt_div_iff₀ hden, div_lt_iff₀ hden]
  constructor
  · have hnum : (1 - (295597742523 / 1000000000000 : ℝ)) ^ 2 < (1 - rho) ^ 2 := by nlinarith
    have hden_hi : 2 * rho ^ 2 < 2 * (295597742523 / 1000000000000 : ℝ) ^ 2 := by nlinarith
    have hcheck : (283928675 / 100000000 : ℝ) * (2 * (295597742523 / 1000000000000 : ℝ) ^ 2) <
        (1 - (295597742523 / 1000000000000 : ℝ)) ^ 2 := by norm_num
    nlinarith
  · have hnum : (1 - rho) ^ 2 < (1 - (295597742522 / 1000000000000 : ℝ)) ^ 2 := by nlinarith
    have hden_lo : 2 * (295597742522 / 1000000000000 : ℝ) ^ 2 < 2 * rho ^ 2 := by nlinarith
    have hcheck : (1 - (295597742522 / 1000000000000 : ℝ)) ^ 2 <
        (283928676 / 100000000 : ℝ) * (2 * (295597742522 / 1000000000000 : ℝ) ^ 2) := by norm_num
    nlinarith

/-- Verified 8-digit bounds `9.42749313 < c1 < 9.42749314`. -/
theorem c1_bounds :
    (942749313 / 100000000 : ℝ) < c1 ∧ c1 < (942749314 / 100000000 : ℝ) := by
  obtain ⟨hlo, hhi⟩ := rho_bounds
  obtain ⟨hrlo, hrhi⟩ := cRad_bounds_tight
  rw [c1_def]
  have hden : 0 < 2 * rho ^ 2 := by positivity [rho_pos]
  rw [lt_div_iff₀ hden, div_lt_iff₀ hden]
  constructor
  · have hsq : ((942749313 / 100000000 : ℝ) * (2 * rho ^ 2)) ^ 2 < cRad := by
      have h1 : (942749313 / 100000000 : ℝ) * (2 * rho ^ 2) <
          (942749313 / 100000000 : ℝ) * (2 * (295597742523 / 1000000000000 : ℝ) ^ 2) := by
        nlinarith
      have h2 : ((942749313 / 100000000 : ℝ) *
          (2 * (295597742523 / 1000000000000 : ℝ) ^ 2)) ^ 2 < (2714294041 / 1000000000 : ℝ) := by
        norm_num
      nlinarith [mul_pos (show (0 : ℝ) < 942749313 / 100000000 by norm_num) hden]
    calc (942749313 / 100000000 : ℝ) * (2 * rho ^ 2)
        = Real.sqrt (((942749313 / 100000000 : ℝ) * (2 * rho ^ 2)) ^ 2) :=
          (Real.sqrt_sq (by positivity)).symm
      _ < Real.sqrt cRad := Real.sqrt_lt_sqrt (sq_nonneg _) hsq
  · have hsq : cRad < ((942749314 / 100000000 : ℝ) * (2 * rho ^ 2)) ^ 2 := by
      have h1 : (942749314 / 100000000 : ℝ) * (2 * (295597742522 / 1000000000000 : ℝ) ^ 2) <
          (942749314 / 100000000 : ℝ) * (2 * rho ^ 2) := by
        nlinarith
      have h2 : (2714294042 / 1000000000 : ℝ) <
          ((942749314 / 100000000 : ℝ) * (2 * (295597742522 / 1000000000000 : ℝ) ^ 2)) ^ 2 := by
        norm_num
      nlinarith [mul_pos (show (0 : ℝ) < 942749314 / 100000000 by norm_num) hden]
    calc Real.sqrt cRad
        < Real.sqrt (((942749314 / 100000000 : ℝ) * (2 * rho ^ 2)) ^ 2) :=
          Real.sqrt_lt_sqrt cRad_pos.le hsq
      _ = (942749314 / 100000000 : ℝ) * (2 * rho ^ 2) := Real.sqrt_sq (by positivity)

/-- Alternative expression `c2 = sqrt(rho * cRad) / (2 * rho ^ 2)`. -/
theorem c2_eq_sqrt_rho_mul_cRad_div :
    c2 = Real.sqrt (rho * cRad) / (2 * rho ^ 2) := by
  rw [c2_def, c1_def, div_mul_eq_mul_div, ← Real.sqrt_mul cRad_pos.le rho, mul_comm cRad rho]

/-- Verified 8-digit bounds `5.12562443 < c2 < 5.12562444`. -/
theorem c2_bounds :
    (512562443 / 100000000 : ℝ) < c2 ∧ c2 < (512562444 / 100000000 : ℝ) := by
  obtain ⟨hlo, hhi⟩ := rho_bounds
  obtain ⟨hrlo, hrhi⟩ := cRad_bounds_tight
  rw [c2_eq_sqrt_rho_mul_cRad_div]
  have hden : 0 < 2 * rho ^ 2 := by positivity [rho_pos]
  rw [lt_div_iff₀ hden, div_lt_iff₀ hden]
  have hprod_lo : (295597742522 / 1000000000000 : ℝ) * (2714294041 / 1000000000 : ℝ) <
      rho * cRad := mul_lt_mul'' hlo hrlo (by norm_num) (by norm_num)
  have hprod_hi : rho * cRad <
      (295597742523 / 1000000000000 : ℝ) * (2714294042 / 1000000000 : ℝ) :=
    mul_lt_mul'' hhi hrhi rho_pos.le cRad_pos.le
  constructor
  · have hsq : ((512562443 / 100000000 : ℝ) * (2 * rho ^ 2)) ^ 2 < rho * cRad := by
      have h1 : (512562443 / 100000000 : ℝ) * (2 * rho ^ 2) <
          (512562443 / 100000000 : ℝ) * (2 * (295597742523 / 1000000000000 : ℝ) ^ 2) := by
        nlinarith
      have h2 : ((512562443 / 100000000 : ℝ) *
          (2 * (295597742523 / 1000000000000 : ℝ) ^ 2)) ^ 2 <
          (295597742522 / 1000000000000 : ℝ) * (2714294041 / 1000000000 : ℝ) := by norm_num
      nlinarith [mul_pos (show (0 : ℝ) < 512562443 / 100000000 by norm_num) hden]
    calc (512562443 / 100000000 : ℝ) * (2 * rho ^ 2)
        = Real.sqrt (((512562443 / 100000000 : ℝ) * (2 * rho ^ 2)) ^ 2) :=
          (Real.sqrt_sq (by positivity)).symm
      _ < Real.sqrt (rho * cRad) := Real.sqrt_lt_sqrt (sq_nonneg _) hsq
  · have hsq : rho * cRad < ((512562444 / 100000000 : ℝ) * (2 * rho ^ 2)) ^ 2 := by
      have h1 : (512562444 / 100000000 : ℝ) * (2 * (295597742522 / 1000000000000 : ℝ) ^ 2) <
          (512562444 / 100000000 : ℝ) * (2 * rho ^ 2) := by
        nlinarith
      have h2 : (295597742523 / 1000000000000 : ℝ) * (2714294042 / 1000000000 : ℝ) <
          ((512562444 / 100000000 : ℝ) * (2 * (295597742522 / 1000000000000 : ℝ) ^ 2)) ^ 2 := by
        norm_num
      nlinarith [mul_pos (show (0 : ℝ) < 512562444 / 100000000 by norm_num) hden]
    calc Real.sqrt (rho * cRad)
        < Real.sqrt (((512562444 / 100000000 : ℝ) * (2 * rho ^ 2)) ^ 2) :=
          Real.sqrt_lt_sqrt (mul_nonneg rho_pos.le cRad_pos.le) hsq
      _ = (512562444 / 100000000 : ℝ) * (2 * rho ^ 2) := Real.sqrt_sq (by positivity)

/-! ### Complex Analytic Continuation on a $\Delta$-Domain -/

/-- The nonsingular polynomial factor `gPoly z` in `(1 - z)(1 - 3z - z^2 - z^3) =
(1 - z / rho) * gPoly z`. -/
noncomputable def gPoly (z : ℂ) : ℂ :=
  (1 - z) * (1 + ((rho * (1 + rho) : ℝ) : ℂ) * z + (rho : ℂ) * z ^ 2)

/-- Definitional expansion of `gPoly`. -/
theorem gPoly_def :
    gPoly = fun z : ℂ => (1 - z) * (1 + ((rho * (1 + rho) : ℝ) : ℂ) * z + (rho : ℂ) * z ^ 2) := by
  rfl

/-- Pointwise evaluation of `gPoly`. -/
@[simp] theorem gPoly_apply (z : ℂ) :
    gPoly z = (1 - z) * (1 + ((rho * (1 + rho) : ℝ) : ℂ) * z + (rho : ℂ) * z ^ 2) := by rfl

/-- Exact polynomial factorization `(1 - z)(1 - 3z - z^2 - z^3) = (1 - z / rho) * gPoly z`. -/
theorem radicand_factor (z : ℂ) :
    (1 - z) * (1 - 3 * z - z ^ 2 - z ^ 3) = (1 - z / (rho : ℂ)) * gPoly z := by
  have hrho_ne : (rho : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr rho_pos.ne'
  have hcubic : (1 : ℂ) - 3 * (rho : ℂ) - (rho : ℂ) ^ 2 - (rho : ℂ) ^ 3 = 0 := by
    exact_mod_cast cubicPoly_rho
  rw [gPoly_apply]
  field_simp [hrho_ne]
  push_cast
  linear_combination (1 - z) * z * hcubic

/-- Value of `gPoly` at the dominant singularity `rho`: `gPoly rho = rho * cRad`. -/
theorem gPoly_rho : gPoly (rho : ℂ) = ((rho * cRad : ℝ) : ℂ) := by
  rw [gPoly_apply, cRad_def]
  push_cast
  have hcubic : (1 : ℂ) - 3 * (rho : ℂ) - (rho : ℂ) ^ 2 - (rho : ℂ) ^ 3 = 0 := by
    exact_mod_cast cubicPoly_rho
  linear_combination (1 - (rho : ℂ)) * hcubic

/-- The real part of `gPoly z` stays strictly positive throughout the open disc of radius
`(11 / 10) * rho`, placing `gPoly z` in `Complex.slitPlane`. -/
theorem gPoly_re_pos {z : ℂ} (hz : ‖z‖ < (11 / 10 : ℝ) * rho) :
    0 < (gPoly z).re := by
  have hexpand : 1 - gPoly z =
      ((1 - rho - rho ^ 2 : ℝ) : ℂ) * z + ((rho ^ 2 : ℝ) : ℂ) * z ^ 2 + (rho : ℂ) * z ^ 3 := by
    rw [gPoly_apply]
    push_cast
    ring
  obtain ⟨hlo, hhi⟩ := rho_bounds
  have hrho_lt : rho < 3 / 10 := by linarith
  have hz_lt : ‖z‖ < 33 / 100 := by nlinarith
  have hc1_nn : 0 ≤ 1 - rho - rho ^ 2 := by nlinarith
  have hc1_lt : 1 - rho - rho ^ 2 < 7 / 10 := by nlinarith
  have hnorm_lt : ‖1 - gPoly z‖ < 1 := by
    calc ‖1 - gPoly z‖
        = ‖((1 - rho - rho ^ 2 : ℝ) : ℂ) * z +
            ((rho ^ 2 : ℝ) : ℂ) * z ^ 2 + (rho : ℂ) * z ^ 3‖ := by rw [hexpand]
      _ ≤ ‖((1 - rho - rho ^ 2 : ℝ) : ℂ) * z + ((rho ^ 2 : ℝ) : ℂ) * z ^ 2‖ +
            ‖(rho : ℂ) * z ^ 3‖ := norm_add_le _ _
      _ ≤ ‖((1 - rho - rho ^ 2 : ℝ) : ℂ) * z‖ + ‖((rho ^ 2 : ℝ) : ℂ) * z ^ 2‖ +
            ‖(rho : ℂ) * z ^ 3‖ := add_le_add_left (norm_add_le _ _) _
      _ = (1 - rho - rho ^ 2) * ‖z‖ + rho ^ 2 * ‖z‖ ^ 2 + rho * ‖z‖ ^ 3 := by
            simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hc1_nn,
              Real.norm_of_nonneg (sq_nonneg rho), Real.norm_of_nonneg rho_pos.le]
      _ < (7 / 10) * (33 / 100) + (3 / 10) ^ 2 * (33 / 100) ^ 2 +
            (3 / 10) * (33 / 100) ^ 3 := by
            have hz0 : 0 ≤ ‖z‖ := norm_nonneg z
            have hsq_rho : rho ^ 2 < (3 / 10) ^ 2 := by nlinarith [rho_pos]
            have hsq_z : ‖z‖ ^ 2 < (33 / 100) ^ 2 := by nlinarith
            have h1 : (1 - rho - rho ^ 2) * ‖z‖ < (7 / 10) * (33 / 100) := by nlinarith
            have h2 : rho ^ 2 * ‖z‖ ^ 2 < (3 / 10) ^ 2 * (33 / 100) ^ 2 := by nlinarith
            have h3 : rho * ‖z‖ ^ 3 < (3 / 10) * (33 / 100) ^ 3 := by
              have hcube : ‖z‖ ^ 3 < (33 / 100) ^ 3 := by nlinarith
              nlinarith [rho_pos]
            linarith
      _ < 1 := by norm_num
  have hre : (1 - gPoly z).re < 1 := (Complex.re_le_norm _).trans_lt hnorm_lt
  simp only [Complex.sub_re, Complex.one_re] at hre
  linarith

/-- Slit-plane containment of `gPoly z` on the disc `‖z‖ < (11 / 10) * rho`. -/
theorem gPoly_mem_slitPlane {z : ℂ} (hz : ‖z‖ < (11 / 10 : ℝ) * rho) :
    gPoly z ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inl (gPoly_re_pos hz))

/-- Analytic branch of the radical `W(z) = √((1 - z)(1 - 3z - z^2 - z^3))` on the rescaled
$\Delta$-domain around `rho`. -/
noncomputable def W_analytic (z : ℂ) : ℂ :=
  (1 - z / (rho : ℂ)) ^ (1 / 2 : ℂ) * (gPoly z) ^ (1 / 2 : ℂ)

/-- Definitional expansion of `W_analytic`. -/
theorem W_analytic_def :
    W_analytic = fun z : ℂ => (1 - z / (rho : ℂ)) ^ (1 / 2 : ℂ) * (gPoly z) ^ (1 / 2 : ℂ) := by
  rfl

/-- Pointwise evaluation of `W_analytic`. -/
@[simp] theorem W_analytic_apply (z : ℂ) :
    W_analytic z = (1 - z / (rho : ℂ)) ^ (1 / 2 : ℂ) * (gPoly z) ^ (1 / 2 : ℂ) := by rfl

/-- Analytic continuation `smAnalytic` of the skew Motzkin generating function `SM(z)` on the
rescaled $\Delta$-domain around `rho`. -/
noncomputable def smAnalytic (z : ℂ) : ℂ :=
  if z = 0 then 1 else ((1 - z) ^ 2 - W_analytic z) / (2 * z ^ 2)

/-- Definitional expansion of `smAnalytic`. -/
theorem smAnalytic_def :
    smAnalytic = fun z : ℂ => if z = 0 then 1 else ((1 - z) ^ 2 - W_analytic z) / (2 * z ^ 2) := by
  rfl

/-- Value of `smAnalytic` at `0`. -/
@[simp] theorem smAnalytic_zero : smAnalytic 0 = 1 := by
  rw [smAnalytic_def]
  simp

/-- Value of `smAnalytic` away from `0`. -/
theorem smAnalytic_of_ne_zero {z : ℂ} (hz : z ≠ 0) :
    smAnalytic z = ((1 - z) ^ 2 - W_analytic z) / (2 * z ^ 2) := by
  rw [smAnalytic_def]
  exact ite_eq_right_iff.mpr fun h => absurd h hz

private theorem cpow_one_half_sq (w : ℂ) : (w ^ (1 / 2 : ℂ)) ^ 2 = w := by
  by_cases hw : w = 0
  · subst hw
    rw [Complex.zero_cpow (by norm_num)]
    ring
  · rw [sq, ← Complex.cpow_add _ _ hw]
    norm_num

/-- Squaring `W_analytic z` recovers the polynomial radicand `(1 - z)(1 - 3z - z^2 - z^3)`. -/
theorem W_analytic_sq (z : ℂ) :
    W_analytic z ^ 2 = (1 - z) * (1 - 3 * z - z ^ 2 - z ^ 3) := by
  rw [W_analytic_apply, mul_pow, cpow_one_half_sq, cpow_one_half_sq, radicand_factor]

private theorem norm_lt_of_mem_rescaledDeltaDomain {z : ℂ}
    (hz : z ∈ rescaledDeltaDomain (rho : ℂ) (Real.pi / 4) (11 / 10)) :
    ‖z‖ < (11 / 10 : ℝ) * rho := by
  rw [mem_rescaledDeltaDomain_iff, mem_deltaDomain_iff, norm_div, Complex.norm_real,
    Real.norm_of_nonneg rho_pos.le] at hz
  exact (div_lt_iff₀ rho_pos).mp hz.1

/-- `W_analytic` is complex-differentiable on `rescaledDeltaDomain (rho : ℂ) (π / 4) (11 / 10)`. -/
theorem differentiableOn_W_analytic :
    DifferentiableOn ℂ W_analytic (rescaledDeltaDomain (rho : ℂ) (Real.pi / 4) (11 / 10)) := by
  rw [W_analytic_def]
  have h1 : DifferentiableOn ℂ (fun z : ℂ => (1 - z / (rho : ℂ)) ^ (1 / 2 : ℂ))
      (rescaledDeltaDomain (rho : ℂ) (Real.pi / 4) (11 / 10)) :=
    ((differentiableOn_const 1).sub (differentiableOn_id.div_const (rho : ℂ))).cpow_const
      fun z hz => one_sub_div_mem_slitPlane_of_mem_rescaledDeltaDomain (by positivity) hz
  have hg_diff : DifferentiableOn ℂ gPoly
      (rescaledDeltaDomain (rho : ℂ) (Real.pi / 4) (11 / 10)) := by
    rw [gPoly_def]
    fun_prop
  have h2 : DifferentiableOn ℂ (fun z : ℂ => (gPoly z) ^ (1 / 2 : ℂ))
      (rescaledDeltaDomain (rho : ℂ) (Real.pi / 4) (11 / 10)) :=
    hg_diff.cpow_const fun z hz => gPoly_mem_slitPlane (norm_lt_of_mem_rescaledDeltaDomain hz)
  exact h1.mul h2

/-! ### Power Series Identification near `0` and Holomorphicity of `smAnalytic` -/

private theorem summable_norm_skewMotzkin {z : ℂ} (hz : ‖z‖ < 1 / 5) :
    Summable fun n : ℕ => ‖(skewMotzkinCount n : ℂ) * z ^ n‖ := by
  have hgeom : Summable fun n : ℕ => (4 / 5 : ℝ) ^ n :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  refine hgeom.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
  rw [norm_mul, norm_pow, Complex.norm_natCast]
  have hle : (skewMotzkinCount n : ℝ) ≤ 4 ^ n := by
    exact_mod_cast skewMotzkinCount_le_four_pow n
  have hzpow : ‖z‖ ^ n ≤ (1 / 5 : ℝ) ^ n := pow_le_pow_left₀ (norm_nonneg z) hz.le n
  calc (skewMotzkinCount n : ℝ) * ‖z‖ ^ n
      ≤ 4 ^ n * (1 / 5 : ℝ) ^ n := mul_le_mul hle hzpow (by positivity) (by positivity)
    _ = (4 / 5 : ℝ) ^ n := by rw [← mul_pow]; ring

private theorem norm_tsum_skewMotzkin_le {z : ℂ} (hz : ‖z‖ < 1 / 5) :
    ‖∑' n : ℕ, (skewMotzkinCount n : ℂ) * z ^ n‖ ≤ 5 := by
  have hsum_norm := summable_norm_skewMotzkin hz
  have hgeom : Summable fun n : ℕ => (4 / 5 : ℝ) ^ n :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  calc ‖∑' n : ℕ, (skewMotzkinCount n : ℂ) * z ^ n‖
      ≤ ∑' n : ℕ, ‖(skewMotzkinCount n : ℂ) * z ^ n‖ := norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' n : ℕ, (4 / 5 : ℝ) ^ n := by
        refine hsum_norm.tsum_le_tsum (fun n => ?_) hgeom
        rw [norm_mul, norm_pow, Complex.norm_natCast]
        have hle : (skewMotzkinCount n : ℝ) ≤ 4 ^ n := by
          exact_mod_cast skewMotzkinCount_le_four_pow n
        have hzpow : ‖z‖ ^ n ≤ (1 / 5 : ℝ) ^ n := pow_le_pow_left₀ (norm_nonneg z) hz.le n
        calc (skewMotzkinCount n : ℝ) * ‖z‖ ^ n
            ≤ 4 ^ n * (1 / 5 : ℝ) ^ n := mul_le_mul hle hzpow (by positivity) (by positivity)
          _ = (4 / 5 : ℝ) ^ n := by rw [← mul_pow]; ring
    _ = 5 := by
        rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        norm_num

private theorem alg_eq_tsum_skewMotzkin {z : ℂ} (hz : ‖z‖ < 1 / 5) :
    ((1 - z) ^ 2 - 2 * z ^ 2 * ∑' n : ℕ, (skewMotzkinCount n : ℂ) * z ^ n) ^ 2 =
      (1 - z) * (1 - 3 * z - z ^ 2 - z ^ 3) := by
  let p : PowerSeries ℚ := (1 - PowerSeries.X) ^ 2 - 2 * PowerSeries.X ^ 2 * sm_ps
  let a : ℕ → ℂ := fun n => ((PowerSeries.coeff n p : ℚ) : ℂ) * z ^ n
  have hsm_norm : Summable fun n : ℕ => ‖(skewMotzkinCount n : ℂ) * z ^ n‖ :=
    summable_norm_skewMotzkin hz
  have hsm_sum : Summable fun n : ℕ => (skewMotzkinCount n : ℂ) * z ^ n :=
    hsm_norm.of_norm
  let b1 : ℕ → ℂ := fun n =>
    ((PowerSeries.coeff n ((1 - PowerSeries.X : PowerSeries ℚ) ^ 2) : ℚ) : ℂ) * z ^ n
  let b2 : ℕ → ℂ := fun n =>
    ((PowerSeries.coeff n (2 * PowerSeries.X ^ 2 * sm_ps) : ℚ) : ℂ) * z ^ n
  have ha_eq : ∀ n : ℕ, a n = b1 n - b2 n := fun n => by
    simp only [a, b1, b2, p, map_sub, Rat.cast_sub, sub_mul]
  have hb1_zero : ∀ n : ℕ, n ∉ Finset.range 3 → b1 n = 0 := by
    intro n hn
    have hge : 3 ≤ n := by simpa [Finset.mem_range] using hn
    have h1 : (1 - PowerSeries.X : PowerSeries ℚ) ^ 2 =
        1 - 2 * PowerSeries.X + PowerSeries.X ^ 2 := by ring
    have hc : PowerSeries.coeff n ((1 - PowerSeries.X : PowerSeries ℚ) ^ 2) = 0 := by
      rw [h1, map_add, map_sub, PowerSeries.coeff_one,
        show (2 : PowerSeries ℚ) * PowerSeries.X = (2 : ℚ) • PowerSeries.X by
          rw [Algebra.smul_def]; rfl,
        map_smul, PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
      have h0 : n ≠ 0 := by omega
      have h1' : n ≠ 1 := by omega
      have h2' : n ≠ 2 := by omega
      simp [h0, h1', h2']
    simp [b1, hc]
  have hb1_sum : ∑' n : ℕ, b1 n = (1 - z) ^ 2 := by
    rw [tsum_eq_sum hb1_zero]
    have h1 : (1 - PowerSeries.X : PowerSeries ℚ) ^ 2 =
        1 - 2 * PowerSeries.X + PowerSeries.X ^ 2 := by ring
    simp only [b1, h1, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    have hc0 : PowerSeries.coeff 0 (1 - 2 * PowerSeries.X + PowerSeries.X ^ 2 : PowerSeries ℚ) =
        1 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff]
      simp
    have hc1 : PowerSeries.coeff 1 (1 - 2 * PowerSeries.X + PowerSeries.X ^ 2 : PowerSeries ℚ) =
        -2 := by
      rw [map_add, map_sub, PowerSeries.coeff_one,
        show (2 : PowerSeries ℚ) * PowerSeries.X = (2 : ℚ) • PowerSeries.X by
          rw [Algebra.smul_def]; rfl,
        map_smul, PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
      norm_num
    have hc2 : PowerSeries.coeff 2 (1 - 2 * PowerSeries.X + PowerSeries.X ^ 2 : PowerSeries ℚ) =
        1 := by
      rw [map_add, map_sub, PowerSeries.coeff_one,
        show (2 : PowerSeries ℚ) * PowerSeries.X = (2 : ℚ) • PowerSeries.X by
          rw [Algebra.smul_def]; rfl,
        map_smul, PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
      norm_num
    rw [hc0, hc1, hc2]
    push_cast
    ring
  have hb2_eval : ∀ n : ℕ, b2 (n + 2) = 2 * z ^ 2 * ((skewMotzkinCount n : ℂ) * z ^ n) := by
    intro n
    have hcoeff : PowerSeries.coeff (n + 2) (2 * PowerSeries.X ^ 2 * sm_ps) =
        2 * (skewMotzkinCount n : ℚ) := by
      rw [show (2 : PowerSeries ℚ) * PowerSeries.X ^ 2 * sm_ps =
          PowerSeries.X ^ 2 * ((2 : ℚ) • sm_ps) by
            rw [Algebra.smul_def]; change _ = PowerSeries.X ^ 2 * ((2 : PowerSeries ℚ) * sm_ps)
            ring,
        PowerSeries.coeff_X_pow_mul', ite_eq_left_iff.mpr (by omega), Nat.add_sub_cancel,
        map_smul, coeff_sm_ps, smul_eq_mul]
    simp only [b2, hcoeff]
    push_cast
    ring
  have hb2_zero0 : b2 0 = 0 := by
    have hcoeff : PowerSeries.coeff 0 (2 * PowerSeries.X ^ 2 * sm_ps) = 0 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff]
      simp
    simp [b2, hcoeff]
  have hb2_zero1 : b2 1 = 0 := by
    have hcoeff : PowerSeries.coeff 1 (2 * PowerSeries.X ^ 2 * sm_ps) = 0 := by
      rw [show (2 : PowerSeries ℚ) * PowerSeries.X ^ 2 * sm_ps =
          PowerSeries.X ^ 2 * (2 * sm_ps) by ring,
        PowerSeries.coeff_X_pow_mul']
      simp
    simp [b2, hcoeff]
  have hb2_norm : Summable fun n : ℕ => ‖b2 n‖ := by
    rw [← summable_nat_add_iff 2]
    have hshift : (fun n : ℕ => ‖b2 (n + 2)‖) =
        fun n : ℕ => ‖2 * z ^ 2‖ * ‖(skewMotzkinCount n : ℂ) * z ^ n‖ := by
      ext n
      rw [hb2_eval n, norm_mul]
    rw [hshift]
    exact hsm_norm.mul_left _
  have hb2_sum : ∑' n : ℕ, b2 n = 2 * z ^ 2 * ∑' n : ℕ, (skewMotzkinCount n : ℂ) * z ^ n := by
    have h2 : Summable b2 := hb2_norm.of_norm
    rw [h2.tsum_eq_zero_add, hb2_zero0, zero_add,
      ((summable_nat_add_iff 1).mpr h2).tsum_eq_zero_add, hb2_zero1, zero_add]
    have hshift : (fun n : ℕ => b2 (n + 1 + 1)) =
        fun n : ℕ => 2 * z ^ 2 * ((skewMotzkinCount n : ℂ) * z ^ n) := by
      ext n
      exact hb2_eval n
    rw [hshift, tsum_mul_left]
  have hb1_norm : Summable fun n : ℕ => ‖b1 n‖ :=
    summable_of_ne_finset_zero (s := Finset.range 3) fun n hn => by rw [hb1_zero n hn, norm_zero]
  have ha_norm : Summable fun n : ℕ => ‖a n‖ := by
    refine (hb1_norm.add hb2_norm).of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
    rw [ha_eq n]
    exact norm_sub_le _ _
  have ha_sum : ∑' n : ℕ, a n =
      (1 - z) ^ 2 - 2 * z ^ 2 * ∑' n : ℕ, (skewMotzkinCount n : ℂ) * z ^ n := by
    have hsub : (fun n : ℕ => a n) = fun n : ℕ => b1 n - b2 n := funext ha_eq
    rw [hsub, hb1_norm.of_norm.tsum_sub hb2_norm.of_norm, hb1_sum, hb2_sum]
  rw [← ha_sum, sq, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm ha_norm ha_norm]
  have hp_sq : p * p = 1 - 4 * PowerSeries.X + 2 * PowerSeries.X ^ 2 + PowerSeries.X ^ 4 := by
    have hpW : p = W_ps := by
      simp only [p]
      linear_combination -two_mul_X_sq_mul_sm_ps
    rw [hpW, ← sq, W_ps_sq]
    ring
  have hterm : ∀ n : ℕ, ∑ kl ∈ Finset.antidiagonal n, a kl.1 * a kl.2 =
      ((PowerSeries.coeff n (p * p) : ℚ) : ℂ) * z ^ n := by
    intro n
    rw [PowerSeries.coeff_mul, Rat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl hkl => ?_
    have hsum : kl.1 + kl.2 = n := Finset.mem_antidiagonal.mp hkl
    simp only [a, Rat.cast_mul]
    rw [← hsum, pow_add]
    ring
  simp_rw [hterm, hp_sq]
  have hzero5 : ∀ n : ℕ, n ∉ Finset.range 5 →
      ((PowerSeries.coeff n (1 - 4 * PowerSeries.X + 2 * PowerSeries.X ^ 2 +
        PowerSeries.X ^ 4 : PowerSeries ℚ) : ℚ) : ℂ) * z ^ n = 0 := by
    intro n hn
    have hge : 5 ≤ n := by simpa [Finset.mem_range] using hn
    have hc : PowerSeries.coeff n (1 - 4 * PowerSeries.X + 2 * PowerSeries.X ^ 2 +
        PowerSeries.X ^ 4 : PowerSeries ℚ) = 0 := by
      rw [map_add, map_add, map_sub, PowerSeries.coeff_one,
        show (4 : PowerSeries ℚ) * PowerSeries.X = (4 : ℚ) • PowerSeries.X by
          rw [Algebra.smul_def]; rfl,
        show (2 : PowerSeries ℚ) * PowerSeries.X ^ 2 = (2 : ℚ) • PowerSeries.X ^ 2 by
          rw [Algebra.smul_def]; rfl,
        map_smul, map_smul, PowerSeries.coeff_X, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow]
      have h0 : n ≠ 0 := by omega
      have h1 : n ≠ 1 := by omega
      have h2 : n ≠ 2 := by omega
      have h4 : n ≠ 4 := by omega
      simp [h0, h1, h2, h4]
    simp [hc]
  rw [tsum_eq_sum hzero5]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have hq : ∀ k : ℕ, PowerSeries.coeff k (1 - 4 * PowerSeries.X + 2 * PowerSeries.X ^ 2 +
      PowerSeries.X ^ 4 : PowerSeries ℚ) =
      (if k = 0 then 1 else 0) - 4 * (if k = 1 then 1 else 0) +
        2 * (if k = 2 then 1 else 0) + (if k = 4 then 1 else 0) := by
    intro k
    rw [map_add, map_add, map_sub, PowerSeries.coeff_one,
      show (4 : PowerSeries ℚ) * PowerSeries.X = (4 : ℚ) • PowerSeries.X by
        rw [Algebra.smul_def]; rfl,
      show (2 : PowerSeries ℚ) * PowerSeries.X ^ 2 = (2 : ℚ) • PowerSeries.X ^ 2 by
        rw [Algebra.smul_def]; rfl,
      map_smul, map_smul, PowerSeries.coeff_X, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow]
    simp [smul_eq_mul]
  simp only [hq]
  norm_num
  ring

/-- Near `0`, the combinatorial power series `∑ (skewMotzkinCount n : ℂ) * z ^ n` sums to
`smAnalytic z`. -/
theorem hasSum_smAnalytic_near_zero :
    ∀ᶠ z in 𝓝 (0 : ℂ),
      HasSum (fun n : ℕ => (skewMotzkinCount n : ℂ) * z ^ n) (smAnalytic z) := by
  have hW_cont : ContinuousAt W_analytic 0 := by
    have h0_mem : (0 : ℂ) ∈ rescaledDeltaDomain (rho : ℂ) (Real.pi / 4) (11 / 10) := by
      rw [mem_rescaledDeltaDomain_iff, zero_div]
      exact zero_mem_deltaDomain (by linarith [Real.pi_pos]) (by norm_num)
    have hopen : IsOpen (rescaledDeltaDomain (rho : ℂ) (Real.pi / 4) (11 / 10)) :=
      isOpen_rescaledDeltaDomain (by positivity) (by linarith [Real.pi_pos])
    exact (differentiableOn_W_analytic.differentiableAt (hopen.mem_nhds h0_mem)).continuousAt
  have hW0 : W_analytic 0 = 1 := by
    simp [W_analytic_apply, gPoly_apply]
  have hW_near : ∀ᶠ z in 𝓝 (0 : ℂ), ‖W_analytic z - 1‖ < 1 / 2 := by
    have ht : Tendsto (fun z : ℂ => ‖W_analytic z - 1‖) (𝓝 0) (𝓝 0) := by
      have hc : ContinuousAt (fun z : ℂ => ‖W_analytic z - 1‖) 0 :=
        (hW_cont.sub (continuousAt_const (y := (1 : ℂ)))).norm
      simpa [hW0] using hc.tendsto
    exact ht.eventually (gt_mem_nhds (by norm_num))
  have hball : ∀ᶠ z in 𝓝 (0 : ℂ), ‖z‖ < 1 / 10 := by
    have ht : Tendsto (fun z : ℂ => ‖z‖) (𝓝 (0 : ℂ)) (𝓝 0) := by
      simpa using (continuous_norm.continuousAt (x := (0 : ℂ))).tendsto
    exact ht.eventually (gt_mem_nhds (by norm_num))
  filter_upwards [hW_near, hball] with z hWz hz10
  have hz5 : ‖z‖ < 1 / 5 := by linarith
  have hsum : HasSum (fun n : ℕ => (skewMotzkinCount n : ℂ) * z ^ n)
      (∑' n : ℕ, (skewMotzkinCount n : ℂ) * z ^ n) :=
    (summable_norm_skewMotzkin hz5).of_norm.hasSum
  suffices hval : (∑' n : ℕ, (skewMotzkinCount n : ℂ) * z ^ n) = smAnalytic z by
    rwa [hval] at hsum
  by_cases hz0 : z = 0
  · subst hz0
    rw [smAnalytic_zero]
    rw [tsum_eq_single 0]
    · simp [skewMotzkinCount_zero]
    · intro n hn
      simp [zero_pow hn]
  · set S : ℂ := ∑' n : ℕ, (skewMotzkinCount n : ℂ) * z ^ n
    have hsq : ((1 - z) ^ 2 - 2 * z ^ 2 * S) ^ 2 = W_analytic z ^ 2 := by
      rw [alg_eq_tsum_skewMotzkin hz5, W_analytic_sq]
    have hprod : ((1 - z) ^ 2 - 2 * z ^ 2 * S - W_analytic z) *
        ((1 - z) ^ 2 - 2 * z ^ 2 * S + W_analytic z) = 0 := by
      linear_combination hsq
    have hSbd : ‖S‖ ≤ 5 := norm_tsum_skewMotzkin_le hz5
    have hA_near : ‖((1 - z) ^ 2 - 2 * z ^ 2 * S) - 1‖ < 1 / 2 := by
      have hexp : ((1 - z) ^ 2 - 2 * z ^ 2 * S) - 1 = -2 * z + z ^ 2 - 2 * z ^ 2 * S := by ring
      rw [hexp]
      calc ‖-2 * z + z ^ 2 - 2 * z ^ 2 * S‖
          ≤ ‖-2 * z + z ^ 2‖ + ‖2 * z ^ 2 * S‖ := norm_sub_le _ _
        _ ≤ ‖-2 * z‖ + ‖z ^ 2‖ + ‖2 * z ^ 2 * S‖ := add_le_add_left (norm_add_le _ _) _
        _ = 2 * ‖z‖ + ‖z‖ ^ 2 + 2 * ‖z‖ ^ 2 * ‖S‖ := by
              simp [norm_pow, norm_neg]
        _ ≤ 2 * ‖z‖ + ‖z‖ ^ 2 + 2 * ‖z‖ ^ 2 * 5 := by
              have hnn : 0 ≤ 2 * ‖z‖ ^ 2 := by positivity
              nlinarith
        _ < 2 * (1 / 10) + (1 / 10) ^ 2 + 2 * (1 / 10) ^ 2 * 5 := by
              have hz_nn : 0 ≤ ‖z‖ := norm_nonneg z
              nlinarith
        _ < 1 / 2 := by norm_num
    have hsum_ne : (1 - z) ^ 2 - 2 * z ^ 2 * S + W_analytic z ≠ 0 := by
      intro hzero
      have h2 : ‖(2 : ℂ)‖ < 1 := by
        calc ‖(2 : ℂ)‖
            = ‖(2 : ℂ) - ((1 - z) ^ 2 - 2 * z ^ 2 * S + W_analytic z)‖ := by rw [hzero, sub_zero]
          _ = ‖(1 - ((1 - z) ^ 2 - 2 * z ^ 2 * S)) + (1 - W_analytic z)‖ := by
                congr 1; ring
          _ ≤ ‖1 - ((1 - z) ^ 2 - 2 * z ^ 2 * S)‖ + ‖1 - W_analytic z‖ := norm_add_le _ _
          _ = ‖((1 - z) ^ 2 - 2 * z ^ 2 * S) - 1‖ + ‖W_analytic z - 1‖ := by
                rw [norm_sub_rev, norm_sub_rev (1 : ℂ)]
          _ < 1 / 2 + 1 / 2 := add_lt_add hA_near hWz
          _ = 1 := by norm_num
      norm_num at h2
    have heq : (1 - z) ^ 2 - 2 * z ^ 2 * S = W_analytic z :=
      sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hsum_ne)
    rw [smAnalytic_of_ne_zero hz0]
    have h2z : (2 : ℂ) * z ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hz0)
    field_simp [h2z]
    linear_combination -heq

/-- `smAnalytic` is holomorphic on `rescaledDeltaDomain (rho : ℂ) (Real.pi / 4) (11 / 10)`. -/
theorem differentiableOn_smAnalytic :
    DifferentiableOn ℂ smAnalytic (rescaledDeltaDomain (rho : ℂ) (Real.pi / 4) (11 / 10)) := by
  have hopen : IsOpen (rescaledDeltaDomain (rho : ℂ) (Real.pi / 4) (11 / 10)) :=
    isOpen_rescaledDeltaDomain (by positivity) (by linarith [Real.pi_pos])
  intro z hz
  refine (DifferentiableAt.differentiableWithinAt ?_)
  by_cases hz0 : z = 0
  · subst hz0
    obtain ⟨r₀, hr₀, hsum_ball⟩ := Metric.eventually_nhds_iff.mp hasSum_smAnalytic_near_zero
    let r : ℝ := min r₀ (1 / 4)
    have hr : 0 < r := lt_min hr₀ (by norm_num)
    have hfps : HasFPowerSeriesOnBall smAnalytic
        (.ofScalars ℂ fun n : ℕ => (skewMotzkinCount n : ℂ)) 0 (ENNReal.ofReal r) := by
      refine ⟨ENNReal.le_of_forall_nnreal_lt fun r' hr' => ?_,
        ENNReal.ofReal_pos.mpr hr, fun {y} hy => ?_⟩
      · have hr'_lt : (r' : ℝ) < r := by
          rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff hr] at hr'
          exact hr'
        have hr'_le : (r' : ℝ) ≤ 1 / 4 := (hr'_lt.trans_le (min_le_right _ _)).le
        refine FormalMultilinearSeries.le_radius_of_bound _ 1 fun n => ?_
        rw [FormalMultilinearSeries.ofScalars_norm, Complex.norm_natCast]
        have hle : (skewMotzkinCount n : ℝ) ≤ 4 ^ n := by
          exact_mod_cast skewMotzkinCount_le_four_pow n
        calc (skewMotzkinCount n : ℝ) * (r' : ℝ) ^ n
            ≤ 4 ^ n * (1 / 4 : ℝ) ^ n :=
              mul_le_mul hle (pow_le_pow_left₀ r'.2 hr'_le n) (by positivity) (by positivity)
          _ = 1 := by rw [← mul_pow]; norm_num
      · have hy_lt : ‖y‖ < r₀ := by
          rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm,
            ENNReal.ofReal_lt_ofReal_iff hr] at hy
          exact hy.trans_le (min_le_left _ _)
        simpa [zero_add, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using
          hsum_ball (by simpa [dist_zero_right] using hy_lt)
    exact hfps.analyticAt.differentiableAt
  · have hW_at : DifferentiableAt ℂ W_analytic z :=
      differentiableOn_W_analytic.differentiableAt (hopen.mem_nhds hz)
    have hquot : DifferentiableAt ℂ (fun w : ℂ => ((1 - w) ^ 2 - W_analytic w) / (2 * w ^ 2)) z :=
      ((((differentiableAt_const (1 : ℂ)).sub differentiableAt_id).pow 2).sub hW_at).div
        ((differentiableAt_id.pow 2).const_mul 2)
        (mul_ne_zero (by norm_num) (pow_ne_zero 2 hz0))
    have hev : (fun w : ℂ => ((1 - w) ^ 2 - W_analytic w) / (2 * w ^ 2)) =ᶠ[𝓝 z] smAnalytic := by
      filter_upwards [isOpen_ne.mem_nhds hz0] with w hw
      exact (smAnalytic_of_ne_zero hw).symm
    exact hquot.congr_of_eventuallyEq hev.symm

/-! ### Square-Root Singular Expansion and Main Asymptotic Theorem -/

/-- Square-root singular expansion of `smAnalytic` at `rho` in the rescaled $\Delta$-domain:
`smAnalytic z = c0 - c2 * (1 - z / rho) ^ (1 / 2) + o(|1 - z / rho| ^ (1 / 2))` as `z → rho`. -/
theorem smAnalytic_singular_expansion :
    (fun z : ℂ =>
      smAnalytic z - (c0 : ℂ) - ((-c2 : ℝ) : ℂ) * (1 - z / (rho : ℂ)) ^ (-((-1 / 2 : ℝ) : ℂ)))
      =o[𝓝[rescaledDeltaDomain (rho : ℂ) (Real.pi / 4) (11 / 10)] (rho : ℂ)]
      (fun z : ℂ => ‖1 - z / (rho : ℂ)‖ ^ (-(-1 / 2 : ℝ))) := by
  let Δ := rescaledDeltaDomain (rho : ℂ) (Real.pi / 4) (11 / 10)
  let A : ℂ → ℂ := fun z => (1 - z) ^ 2 / (2 * z ^ 2)
  let B : ℂ → ℂ := fun z => (gPoly z) ^ (1 / 2 : ℂ) / (2 * z ^ 2)
  have hrho_ne : (rho : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr rho_pos.ne'
  have h2rho_ne : (2 : ℂ) * (rho : ℂ) ^ 2 ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero 2 hrho_ne)
  have hA_rho : A (rho : ℂ) = (c0 : ℂ) := by
    simp only [A, c0_def]
    push_cast
    rfl
  have hB_rho : B (rho : ℂ) = (c2 : ℂ) := by
    simp only [B, gPoly_rho, c2_eq_sqrt_rho_mul_cRad_div]
    have hpos : 0 ≤ rho * cRad := mul_nonneg rho_pos.le cRad_pos.le
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow hpos,
      ← Real.sqrt_eq_rpow]
    push_cast
    rfl
  have hA_diff : DifferentiableAt ℂ A (rho : ℂ) :=
    (((differentiableAt_const (1 : ℂ)).sub differentiableAt_id).pow 2).div
      ((differentiableAt_id.pow 2).const_mul 2) h2rho_ne
  have hA_bigO : (fun z : ℂ => A z - (c0 : ℂ)) =O[𝓝 (rho : ℂ)] (fun z : ℂ => z - (rho : ℂ)) := by
    rw [← hA_rho]
    exact hA_diff.isBigO_sub
  have hnorm_rel : ∀ z : ℂ, ‖z - (rho : ℂ)‖ = rho * ‖1 - z / (rho : ℂ)‖ := fun z => by
    have h1 : z - (rho : ℂ) = -((rho : ℂ) * (1 - z / (rho : ℂ))) := by
      field_simp [hrho_ne]
      ring
    rw [h1, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg rho_pos.le]
  have hA_o : (fun z : ℂ => A z - (c0 : ℂ)) =o[𝓝[Δ] (rho : ℂ)]
      (fun z : ℂ => ‖1 - z / (rho : ℂ)‖ ^ (1 / 2 : ℝ)) := by
    have hA_O1 : (fun z : ℂ => A z - (c0 : ℂ)) =O[𝓝[Δ] (rho : ℂ)]
        (fun z : ℂ => ‖1 - z / (rho : ℂ)‖) := by
      refine (hA_bigO.mono nhdsWithin_le_nhds).trans (Asymptotics.IsBigO.of_bound rho ?_)
      refine Filter.Eventually.of_forall fun z => ?_
      rw [hnorm_rel, Real.norm_of_nonneg (norm_nonneg _)]
    have htend0 : Tendsto (fun z : ℂ => ‖1 - z / (rho : ℂ)‖ ^ (1 / 2 : ℝ))
        (𝓝[Δ] (rho : ℂ)) (𝓝 0) := by
      have hcont : ContinuousAt (fun z : ℂ => ‖1 - z / (rho : ℂ)‖ ^ (1 / 2 : ℝ)) (rho : ℂ) := by
        have h1 : ContinuousAt (fun z : ℂ => ‖1 - z / (rho : ℂ)‖) (rho : ℂ) := by fun_prop
        exact h1.rpow_const (Or.inr (by norm_num))
      simpa [div_self hrho_ne] using hcont.mono_left nhdsWithin_le_nhds
    have hlin_o : (fun z : ℂ => ‖1 - z / (rho : ℂ)‖) =o[𝓝[Δ] (rho : ℂ)]
        (fun z : ℂ => ‖1 - z / (rho : ℂ)‖ ^ (1 / 2 : ℝ)) := by
      rw [Asymptotics.isLittleO_iff]
      intro ε hε
      filter_upwards [htend0.eventually (gt_mem_nhds hε)] with z hz
      have hnn : 0 ≤ ‖1 - z / (rho : ℂ)‖ := norm_nonneg _
      have hrnn : 0 ≤ ‖1 - z / (rho : ℂ)‖ ^ (1 / 2 : ℝ) := Real.rpow_nonneg hnn _
      rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg hrnn]
      have hsq : ‖1 - z / (rho : ℂ)‖ =
          ‖1 - z / (rho : ℂ)‖ ^ (1 / 2 : ℝ) * ‖1 - z / (rho : ℂ)‖ ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add' hnn (by norm_num)]
        norm_num
      conv_lhs => rw [hsq]
      exact mul_le_mul_of_nonneg_right hz.le hrnn
    exact hA_O1.trans_isLittleO hlin_o
  have hB_cont : ContinuousAt B (rho : ℂ) := by
    have hg_cont : ContinuousAt gPoly (rho : ℂ) := by
      rw [gPoly_def]
      fun_prop
    have hg_re : 0 < (gPoly (rho : ℂ)).re := by
      refine gPoly_re_pos ?_
      rw [Complex.norm_real, Real.norm_of_nonneg rho_pos.le]
      linarith [rho_pos]
    have hcpow_cont : ContinuousAt (fun z : ℂ => (gPoly z) ^ (1 / 2 : ℂ)) (rho : ℂ) :=
      hg_cont.cpow continuousAt_const (Or.inl hg_re)
    exact hcpow_cont.div (by fun_prop) h2rho_ne
  have hB_o : (fun z : ℂ => (B z - (c2 : ℂ)) * (1 - z / (rho : ℂ)) ^ (1 / 2 : ℂ))
      =o[𝓝[Δ] (rho : ℂ)] (fun z : ℂ => ‖1 - z / (rho : ℂ)‖ ^ (1 / 2 : ℝ)) := by
    have htend : Tendsto (fun z : ℂ => ‖B z - (c2 : ℂ)‖) (𝓝[Δ] (rho : ℂ)) (𝓝 0) := by
      have hc : ContinuousAt (fun z : ℂ => ‖B z - (c2 : ℂ)‖) (rho : ℂ) :=
        (hB_cont.sub (continuousAt_const (y := (c2 : ℂ)))).norm
      simpa [hB_rho] using hc.tendsto.mono_left nhdsWithin_le_nhds
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    filter_upwards [htend.eventually (gt_mem_nhds hε)] with z hz
    have hcpow_norm : ‖(1 - z / (rho : ℂ)) ^ (1 / 2 : ℂ)‖ = ‖1 - z / (rho : ℂ)‖ ^ (1 / 2 : ℝ) := by
      by_cases h0 : 1 - z / (rho : ℂ) = 0
      · rw [h0, Complex.zero_cpow (by norm_num), norm_zero, Real.zero_rpow (by norm_num)]
      · rw [Complex.norm_cpow_of_ne_zero h0]
        simp
    rw [norm_mul, hcpow_norm, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact mul_le_mul_of_nonneg_right hz.le (Real.rpow_nonneg (norm_nonneg _) _)
  have hdiff_o : (fun z : ℂ =>
      (A z - (c0 : ℂ)) - (B z - (c2 : ℂ)) * (1 - z / (rho : ℂ)) ^ (1 / 2 : ℂ))
      =o[𝓝[Δ] (rho : ℂ)] (fun z : ℂ => ‖1 - z / (rho : ℂ)‖ ^ (1 / 2 : ℝ)) :=
    hA_o.sub hB_o
  have hev_eq : (fun z : ℂ =>
      smAnalytic z - (c0 : ℂ) - ((-c2 : ℝ) : ℂ) * (1 - z / (rho : ℂ)) ^ (-((-1 / 2 : ℝ) : ℂ)))
      =ᶠ[𝓝[Δ] (rho : ℂ)]
      (fun z : ℂ => (A z - (c0 : ℂ)) - (B z - (c2 : ℂ)) * (1 - z / (rho : ℂ)) ^ (1 / 2 : ℂ)) := by
    have hne : ∀ᶠ z in 𝓝[Δ] (rho : ℂ), z ≠ 0 :=
      nhdsWithin_le_nhds (isOpen_ne.mem_nhds hrho_ne)
    filter_upwards [hne] with z hz
    rw [smAnalytic_of_ne_zero hz, W_analytic_apply]
    simp only [A, B, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_ofNat]
    have hexp : -((-1 : ℂ) / 2) = (1 / 2 : ℂ) := by ring
    rw [hexp]
    ring
  have hrhs_eq : (fun z : ℂ => ‖1 - z / (rho : ℂ)‖ ^ (-(-1 / 2 : ℝ))) =
      fun z : ℂ => ‖1 - z / (rho : ℂ)‖ ^ (1 / 2 : ℝ) := by
    ext z; norm_num
  rw [hrhs_eq]
  exact hdiff_o.congr' hev_eq.symm EventuallyEq.rfl

private theorem gamma_neg_one_half :
    Real.Gamma (-1 / 2 : ℝ) = -2 * Real.sqrt Real.pi := by
  have h := Real.Gamma_add_one (by norm_num : (-1 / 2 : ℝ) ≠ 0)
  have h1 : (-1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
  rw [h1, Real.Gamma_one_half_eq] at h
  linarith

/-- **Section 4 Main Theorem**: asymptotic enumeration of skew Motzkin paths of length `n`:
`skewMotzkinCount n ~ c2 * (1 / (2 * √π)) * rho ^ (-n) * n ^ (-3 / 2)` as `n → ∞`, where
`rho ≈ 0.295597742522` is the dominant root of `1 - 3 z - z ^ 2 - z ^ 3 = 0` and
`c2 ≈ 5.125624436143`. -/
theorem skewMotzkinCount_asymptotics :
    (fun n : ℕ => (skewMotzkinCount n : ℝ)) ~[Filter.atTop]
      (fun n : ℕ =>
        c2 * (1 / (2 * Real.sqrt Real.pi)) * (rho ^ n)⁻¹ * (n : ℝ) ^ (-(3 / 2 : ℝ))) := by
  have hα : ∀ k : ℕ, (-1 / 2 : ℝ) ≠ -(k : ℝ) := by
    intro k hk
    have h2 : (2 * k : ℕ) = 1 := by
      have : ((2 * k : ℕ) : ℝ) = (1 : ℝ) := by push_cast; linarith
      exact_mod_cast this
    omega
  have ha : ∀ᶠ z in 𝓝 (0 : ℂ),
      HasSum (fun n : ℕ => (((skewMotzkinCount n : ℝ) : ℂ)) * z ^ n) (smAnalytic z) := by
    simpa using hasSum_smAnalytic_near_zero
  have htransfer := isEquivalent_coeff_of_deltaDomain_real
    (φ := Real.pi / 4) (R := 11 / 10)
    (by positivity) (by linarith [Real.pi_pos]) (by norm_num)
    (c := -c2) (ρ := rho) (α := -1 / 2) (a₀ := c0)
    (neg_ne_zero.mpr c2_pos.ne') rho_pos hα
    ha differentiableOn_smAnalytic smAnalytic_singular_expansion
  refine htransfer.congr_right (Filter.Eventually.of_forall fun n => ?_)
  rw [gamma_neg_one_half]
  have hsqrt_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hexp : (-1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) := by norm_num
  rw [hexp]
  field_simp [hsqrt_ne]

end Papers.arxiv_2203_14999

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nam H Nguyen, Marek Kimmel, "Stochastic
   Models of Stem Cells and Their Descendants under Different Criticality Assumptions",
   arXiv:2204.11941 (v1), https://arxiv.org/abs/2204.11941v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_11941.AsymptoticExtinction
public import Papers.arxiv_2204_11941.BicriticalAsymptotics

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Kummer
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
import PaperLib.Analysis.SpecialFunctions.Whittaker
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.BesselI
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Critical-B Interior Joint-Hypothesis Witnesses (`arXiv:2204.11941v1`)

Constructs explicit interior parameter bundles `P : StemCellParams` satisfying
`0 < P.lamA ∧ 0 < P.lamB ∧ 0 < P.alpha ∧ P.alpha < 1 ∧ 0 < P.p ∧ P.p < 1` and verifies all
hypotheses on `S = Ici (0 : ℝ)` at `x = 0, y = 0` for Theorems 1(a)–(b) and Theorems 2(a)–(b)
(both closed-form PGF and ODE-coupled backward-system forms) of Nam H. Nguyen and Marek Kimmel,
*Stochastic Models of Stem Cells and Their Descendants under Different Criticality Assumptions*
(`arXiv:2204.11941v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2204_11941.witness_theorem1a_and_2a_interior`
- `Papers.arxiv_2204_11941.witness_theorem1b_and_2b_supercriticalA_interior`
- `Papers.arxiv_2204_11941.witness_theorem1b_and_2b_subcriticalA_interior`

## Source correspondence

- `arxiv.tex`:
  - Section 4.2–4.3, Theorems 1(a) and 2(a) (`witness_theorem1a_and_2a_interior`).
  - Section 4.2–4.3, Theorems 1(b) and 2(b) (`witness_theorem1b_and_2b_supercriticalA_interior`,
    `witness_theorem1b_and_2b_subcriticalA_interior`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped Nat Topology Real

namespace Papers.arxiv_2204_11941

/-! ### 1. Part 1 (Theorems 1(a) & 2(a)): Bi-critical interior witness -/

private lemma besselI_neg_one_half_series {x : ℝ} (hx : 0 < x) :
    Real.besselI (-1 / 2) x = Real.sqrt (2 / (π * x)) * Real.cosh x := by
  have hx2 : 0 < x / 2 := half_pos hx
  refine (Real.hasSum_besselI (-1 / 2) x).unique
    (((Real.hasSum_cosh x).mul_left (Real.sqrt (2 / (π * x)))).congr_fun fun j ↦ ?_)
  have hpow : (x / 2) ^ (2 * (j : ℝ) + -1 / 2) =
      Real.sqrt (2 / x) * (x ^ (2 * j) / 4 ^ j) := by
    have hbase : (x / 2) ^ (-1 / 2 : ℝ) = Real.sqrt (2 / x) := by
      rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg hx2.le, ← Real.sqrt_eq_rpow,
        ← Real.sqrt_inv, inv_div]
    rw [show 2 * (j : ℝ) + -1 / 2 = (-1 / 2 : ℝ) + ((2 * j : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_add hx2, Real.rpow_natCast, hbase, div_pow, pow_mul 2,
      show (2 : ℝ) ^ 2 = 4 by norm_num]
  have hsqrt : Real.sqrt (2 / (π * x)) = Real.sqrt (2 / x) / Real.sqrt π := by
    rw [show 2 / (π * x) = (2 / x) / π by ring, Real.sqrt_div (by positivity)]
  rw [show (j : ℝ) + -1 / 2 + 1 = (j : ℝ) + 1 / 2 by ring, hpow, hsqrt,
    Real.Gamma_nat_add_half_eq_factorial j]
  field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', show (j.factorial : ℝ) ≠ 0 by positivity,
    show (4 : ℝ) ^ j ≠ 0 by positivity, show ((2 * j).factorial : ℝ) ≠ 0 by positivity]

private lemma besselI_one_half_series {x : ℝ} (hx : 0 < x) :
    Real.besselI (1 / 2) x = Real.sqrt (2 / (π * x)) * Real.sinh x := by
  have hx2 : 0 < x / 2 := half_pos hx
  refine (Real.hasSum_besselI (1 / 2) x).unique
    (((Real.hasSum_sinh x).mul_left (Real.sqrt (2 / (π * x)))).congr_fun fun j ↦ ?_)
  have hpow : (x / 2) ^ (2 * (j : ℝ) + 1 / 2) =
      Real.sqrt (x / 2) * (x ^ (2 * j) / 4 ^ j) := by
    have hbase : (x / 2) ^ (1 / 2 : ℝ) = Real.sqrt (x / 2) := (Real.sqrt_eq_rpow _).symm
    rw [show 2 * (j : ℝ) + 1 / 2 = (1 / 2 : ℝ) + ((2 * j : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_add hx2, Real.rpow_natCast, hbase, div_pow, pow_mul 2,
      show (2 : ℝ) ^ 2 = 4 by norm_num]
  have hgam : Real.Gamma ((j : ℝ) + 1 / 2 + 1) =
      ((2 * j + 1).factorial : ℝ) * Real.sqrt π / (2 * 4 ^ j * (j.factorial : ℝ)) := by
    have hpos : (0 : ℝ) < (j : ℝ) + 1 / 2 := by positivity
    rw [Real.Gamma_add_one hpos.ne', Real.Gamma_nat_add_half_eq_factorial j,
      Nat.factorial_succ (2 * j)]
    push_cast; ring
  have hsqrt : Real.sqrt (x / 2) * Real.sqrt (2 / (π * x)) = 1 / Real.sqrt π := by
    rw [← Real.sqrt_mul (by positivity : 0 ≤ x / 2),
      show x / 2 * (2 / (π * x)) = 1 / π by field_simp [hx.ne'],
      Real.sqrt_div zero_le_one, Real.sqrt_one]
  rw [hpow, hgam]
  have hsqrt_ne : Real.sqrt π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hfac_ne : (j.factorial : ℝ) ≠ 0 := by positivity
  have h2j1_ne : ((2 * j + 1).factorial : ℝ) ≠ 0 := by positivity
  have h4_ne : (4 : ℝ) ^ j ≠ 0 := by positivity
  calc Real.sqrt (x / 2) * (x ^ (2 * j) / 4 ^ j) /
        ((j.factorial : ℝ) *
          (((2 * j + 1).factorial : ℝ) * Real.sqrt π / (2 * 4 ^ j * (j.factorial : ℝ))))
      = (Real.sqrt (x / 2) * (1 / Real.sqrt π)) *
          (2 * x ^ (2 * j) / ((2 * j + 1).factorial : ℝ)) := by
          field_simp [hsqrt_ne, hfac_ne, h2j1_ne, h4_ne]
    _ = (Real.sqrt (x / 2) * (Real.sqrt (x / 2) * Real.sqrt (2 / (π * x)))) *
          (2 * x ^ (2 * j) / ((2 * j + 1).factorial : ℝ)) := by rw [← hsqrt]
    _ = (Real.sqrt (x / 2) ^ 2 * 2) * Real.sqrt (2 / (π * x)) *
          (x ^ (2 * j) / ((2 * j + 1).factorial : ℝ)) := by ring
    _ = Real.sqrt (2 / (π * x)) * (x ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ)) := by
          rw [Real.sq_sqrt hx2.le, pow_succ]; ring

private lemma complex_besselI_neg_one_half_ofReal {x : ℝ} (hx : 0 < x) :
    Complex.besselI (-1 / 2) (x : ℂ) = ((Real.sqrt (2 / (π * x)) * Real.cosh x : ℝ) : ℂ) := by
  have hre : (Complex.besselI (-1 / 2) (x : ℂ)).re = Real.sqrt (2 / (π * x)) * Real.cosh x := by
    rw [show (-1 / 2 : ℂ) = ((-1 / 2 : ℝ) : ℂ) by norm_num, Complex.besselI_ofReal_re]
    exact besselI_neg_one_half_series hx
  have him : (Complex.besselI (-1 / 2) (x : ℂ)).im = 0 := by
    have h0 := Complex.regularizedHGFun_zero_singleton_ofReal_im (-1 / 2 + 1) ((x / 2) ^ 2)
    have h1 : (((x : ℂ) / 2) ^ (-1 / 2 : ℂ)).im = 0 := by
      have hcast : (x : ℂ) / 2 = ((x / 2 : ℝ) : ℂ) := by push_cast; rfl
      have hhalf : (-1 / 2 : ℂ) = ((-1 / 2 : ℝ) : ℂ) := by norm_num
      rw [hcast, hhalf, ← Complex.ofReal_cpow (by positivity : 0 ≤ x / 2), Complex.ofReal_im]
    rw [Complex.besselI_def]
    have hsq : (((x : ℂ) / 2) ^ 2) = (((((x / 2) ^ 2 : ℝ)) : ℂ)) := by push_cast; rfl
    have hb : (-1 / 2 : ℂ) + 1 = (((-1 / 2 + 1 : ℝ)) : ℂ) := by norm_num
    rw [hsq, hb, Complex.mul_im, h0, h1, mul_zero, zero_mul, add_zero]
  exact Complex.ext hre (by simpa using him)

private lemma complex_besselI_one_half_ofReal {x : ℝ} (hx : 0 < x) :
    Complex.besselI (1 / 2) (x : ℂ) = ((Real.sqrt (2 / (π * x)) * Real.sinh x : ℝ) : ℂ) := by
  have hre : (Complex.besselI (1 / 2) (x : ℂ)).re = Real.sqrt (2 / (π * x)) * Real.sinh x := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.besselI_ofReal_re]
    exact besselI_one_half_series hx
  have him : (Complex.besselI (1 / 2) (x : ℂ)).im = 0 := by
    have h0 := Complex.regularizedHGFun_zero_singleton_ofReal_im (1 / 2 + 1) ((x / 2) ^ 2)
    have h1 : (((x : ℂ) / 2) ^ (1 / 2 : ℂ)).im = 0 := by
      have hcast : (x : ℂ) / 2 = ((x / 2 : ℝ) : ℂ) := by push_cast; rfl
      have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
      rw [hcast, hhalf, ← Complex.ofReal_cpow (by positivity : 0 ≤ x / 2), Complex.ofReal_im]
    rw [Complex.besselI_def]
    have hsq : (((x : ℂ) / 2) ^ 2) = (((((x / 2) ^ 2 : ℝ)) : ℂ)) := by push_cast; rfl
    have hb : (1 / 2 : ℂ) + 1 = (((1 / 2 + 1 : ℝ)) : ℂ) := by norm_num
    rw [hsq, hb, Complex.mul_im, h0, h1, mul_zero, zero_mul, add_zero]
  exact Complex.ext hre (by simpa using him)

private lemma complex_besselI_three_halves_ofReal {x : ℝ} (hx : 0 < x) :
    Complex.besselI (3 / 2) (x : ℂ) =
      ((Real.sqrt (2 / (π * x)) * (Real.cosh x - Real.sinh x / x) : ℝ) : ℂ) := by
  have hrec := Real.besselI_sub_besselI (1 / 2) hx.ne'
  rw [show (1 / 2 : ℝ) - 1 = -1 / 2 by norm_num,
    show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num,
    besselI_neg_one_half_series hx, besselI_one_half_series hx] at hrec
  have hreal : Real.besselI (3 / 2) x =
      Real.sqrt (2 / (π * x)) * (Real.cosh x - Real.sinh x / x) := by
    have hsub : Real.besselI (3 / 2) x =
        Real.sqrt (2 / (π * x)) * Real.cosh x -
          2 * (1 / 2) / x * (Real.sqrt (2 / (π * x)) * Real.sinh x) := by
      linarith
    rw [hsub]
    field_simp [hx.ne']
  rw [show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by norm_num,
    ← Real.ofReal_besselI_of_pos (3 / 2) hx, hreal]

/-- Interior joint-hypothesis witness for Theorems 1(a) and 2(a) (bi-critical regime
$\alpha = 1/2$, $p = 1/2$) on `S = Ici (0 : ℝ)` at `x = 0, y = 0`, with
$\lambda_A = 3$, $\lambda_B = 16$ ($\mu = 3/4$, $\theta = 1/2$). -/
theorem witness_theorem1a_and_2a_interior :
    ∃ P : StemCellParams,
      P.IsBicritical ∧
      (0 < P.lamA ∧ 0 < P.lamB ∧ 0 < P.alpha ∧ P.alpha < 1 ∧ 0 < P.p ∧ P.p < 1) ∧
      SatisfiesBackwardSystem P 0 0 (Ici 0) (bicriticalFA P 0 0) (bicriticalFB P 0 0) ∧
      Tendsto (bicriticalExtinctionProb P) atTop (𝓝 1) ∧
      Tendsto (fun t : ℝ ↦ (Real.sqrt t : ℂ) * (1 - bicriticalExtinctionProb P t))
        atTop (𝓝 ((4 / Real.sqrt P.lamB : ℝ) : ℂ)) := by
  let P : StemCellParams := StemCellParams.ofStrict 3 16 (1 / 2) (1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨P, ?_⟩
  have hP : P.IsBicritical := ⟨rfl, rfl⟩
  have hint : 0 < P.lamA ∧ 0 < P.lamB ∧ 0 < P.alpha ∧ P.alpha < 1 ∧ 0 < P.p ∧ P.p < 1 := by
    dsimp only [P]
    rw [StemCellParams.ofStrict_lamA, StemCellParams.ofStrict_lamB, StemCellParams.ofStrict_alpha,
      StemCellParams.ofStrict_p]
    norm_num
  have hμ : bicriticalMu P = 3 / 4 := by
    dsimp only [P]
    rw [bicriticalMu_def, StemCellParams.ofStrict_lamA, StemCellParams.ofStrict_lamB]
    norm_num
  have hθ : bicriticalTheta P = 1 / 2 := by
    rw [bicriticalTheta_def, hμ, show (1 : ℂ) - 3 / 4 = ((1 / 4 : ℝ) : ℂ) by norm_num,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow (by norm_num)]
    norm_num
  have hκ : bicriticalKappa P 0 0 = -1 / 3 := by
    rw [bicriticalKappa_def, hμ]; norm_num
  have hx34 : (0 : ℝ) < 3 / 4 := by norm_num
  have hI0m1 : bicriticalI0Minus P 1 =
      ((Real.sqrt (2 / (π * (3 / 4))) * Real.cosh (3 / 4) : ℝ) : ℂ) := by
    rw [bicriticalI0Minus_def, hθ, hμ, Complex.one_cpow, mul_one,
      show -(1 / 2 : ℂ) = -1 / 2 by norm_num, show (3 / 4 : ℂ) = ((3 / 4 : ℝ) : ℂ) by norm_num]
    exact complex_besselI_neg_one_half_ofReal hx34
  have hI0p1 : bicriticalI0Plus P 1 =
      ((Real.sqrt (2 / (π * (3 / 4))) * Real.sinh (3 / 4) : ℝ) : ℂ) := by
    rw [bicriticalI0Plus_def, hθ, hμ, Complex.one_cpow, mul_one,
      show (3 / 4 : ℂ) = ((3 / 4 : ℝ) : ℂ) by norm_num]
    exact complex_besselI_one_half_ofReal hx34
  have hI1m1 : bicriticalI1Minus P 1 =
      ((Real.sqrt (2 / (π * (3 / 4))) * Real.sinh (3 / 4) : ℝ) : ℂ) := by
    rw [bicriticalI1Minus_def, hθ, hμ, Complex.one_cpow, mul_one,
      show -(1 / 2 : ℂ) + 1 = 1 / 2 by norm_num,
      show (3 / 4 : ℂ) = ((3 / 4 : ℝ) : ℂ) by norm_num]
    exact complex_besselI_one_half_ofReal hx34
  have hI1p1 : bicriticalI1Plus P 1 =
      ((Real.sqrt (2 / (π * (3 / 4))) *
        (Real.cosh (3 / 4) - Real.sinh (3 / 4) / (3 / 4)) : ℝ) : ℂ) := by
    rw [bicriticalI1Plus_def, hθ, hμ, Complex.one_cpow, mul_one,
      show (1 / 2 : ℂ) + 1 = 3 / 2 by norm_num,
      show (3 / 4 : ℂ) = ((3 / 4 : ℝ) : ℂ) by norm_num]
    exact complex_besselI_three_halves_ofReal hx34
  have hs_pos : 0 < Real.sqrt (2 / (π * (3 / 4))) := Real.sqrt_pos.mpr (by positivity)
  have hcosh_pos : 0 < Real.cosh (3 / 4) := Real.cosh_pos (3 / 4)
  have hsinh_pos : 0 < Real.sinh (3 / 4) := Real.sinh_pos_iff.mpr hx34
  have hsinh_lt_cosh : Real.sinh (3 / 4) < Real.cosh (3 / 4) := Real.sinh_lt_cosh (3 / 4)
  have hden_real : Real.cosh (3 / 4) - (1 / 3 : ℝ) * Real.sinh (3 / 4) > 0 := by linarith
  have hC_den_val :
      (bicriticalTheta P / bicriticalMu P * bicriticalI0Plus P 1 + bicriticalI1Plus P 1) -
        bicriticalKappa P 0 0 * bicriticalI0Plus P 1 =
      ((Real.sqrt (2 / (π * (3 / 4))) *
        (Real.cosh (3 / 4) - (1 / 3 : ℝ) * Real.sinh (3 / 4)) : ℝ) : ℂ) := by
    rw [hθ, hμ, hκ, hI0p1, hI1p1]
    push_cast
    ring
  have hC_den :
      (bicriticalTheta P / bicriticalMu P * bicriticalI0Plus P 1 + bicriticalI1Plus P 1) -
        bicriticalKappa P 0 0 * bicriticalI0Plus P 1 ≠ 0 := by
    rw [hC_den_val]
    exact Complex.ofReal_ne_zero.mpr (mul_pos hs_pos hden_real).ne'
  let c0 : ℝ := ((1 / 3 : ℝ) * Real.cosh (3 / 4) - Real.sinh (3 / 4)) /
    (Real.cosh (3 / 4) - (1 / 3 : ℝ) * Real.sinh (3 / 4))
  have hc0_eq : bicriticalConstC P 0 0 = (c0 : ℂ) := by
    rw [bicriticalConstC_def]
    dsimp only
    rw [sub_zero, div_one, Complex.one_cpow, mul_one, hθ, hμ, hκ, hI0m1, hI0p1, hI1m1, hI1p1]
    have hnum_r :
        -(1 / 3 : ℝ) * (Real.sqrt (2 / (π * (3 / 4))) * Real.cosh (3 / 4)) -
          (-(1 / 2 : ℝ) * 1 / (3 / 4) * (Real.sqrt (2 / (π * (3 / 4))) * Real.cosh (3 / 4)) +
            Real.sqrt (2 / (π * (3 / 4))) * Real.sinh (3 / 4)) =
        Real.sqrt (2 / (π * (3 / 4))) * ((1 / 3 : ℝ) * Real.cosh (3 / 4) - Real.sinh (3 / 4)) := by
      ring
    have hden_r :
        (1 / 2 : ℝ) * 1 / (3 / 4) * (Real.sqrt (2 / (π * (3 / 4))) * Real.sinh (3 / 4)) +
          Real.sqrt (2 / (π * (3 / 4))) * (Real.cosh (3 / 4) - Real.sinh (3 / 4) / (3 / 4)) -
          -(1 / 3 : ℝ) * (Real.sqrt (2 / (π * (3 / 4))) * Real.sinh (3 / 4)) =
        Real.sqrt (2 / (π * (3 / 4))) * (Real.cosh (3 / 4) - (1 / 3 : ℝ) * Real.sinh (3 / 4)) := by
      ring
    have hc0_r :
        (-(1 / 3 : ℝ) * (Real.sqrt (2 / (π * (3 / 4))) * Real.cosh (3 / 4)) -
          (-(1 / 2 : ℝ) * 1 / (3 / 4) * (Real.sqrt (2 / (π * (3 / 4))) * Real.cosh (3 / 4)) +
            Real.sqrt (2 / (π * (3 / 4))) * Real.sinh (3 / 4))) /
        ((1 / 2 : ℝ) * 1 / (3 / 4) * (Real.sqrt (2 / (π * (3 / 4))) * Real.sinh (3 / 4)) +
          Real.sqrt (2 / (π * (3 / 4))) * (Real.cosh (3 / 4) - Real.sinh (3 / 4) / (3 / 4)) -
          -(1 / 3 : ℝ) * (Real.sqrt (2 / (π * (3 / 4))) * Real.sinh (3 / 4))) = c0 := by
      rw [hnum_r, hden_r]
      dsimp only [c0]
      field_simp [hs_pos.ne', hden_real.ne']
    rw [← hc0_r, Complex.ofReal_div]
    refine congrArg₂ (· / ·) ?_ ?_ <;> · push_cast; ring
  have hc0_gt : -1 < c0 := by
    dsimp only [c0]
    rw [lt_div_iff₀ hden_real]
    linarith
  have hC0 : 1 + bicriticalConstC P 0 0 ≠ 0 := by
    rw [hc0_eq, ← Complex.ofReal_one, ← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr (by linarith)
  have hS_nz : ∀ t ∈ Ici (0 : ℝ),
      bicriticalI0Minus P (bicriticalW P 0 t) +
        bicriticalConstC P 0 0 * bicriticalI0Plus P (bicriticalW P 0 t) ≠ 0 := by
    intro t ht
    have ht0 : 0 ≤ t := mem_Ici.mp ht
    have hw_pos : 0 < 4 * t + 1 := by linarith
    have hw_eq : bicriticalW P 0 t = ((4 * t + 1 : ℝ) : ℂ) := by
      dsimp only [P]
      rw [bicriticalW_def, StemCellParams.ofStrict_lamB]
      push_cast
      ring
    set z : ℝ := (3 / 4) * Real.sqrt (4 * t + 1)
    have hz_pos : 0 < z := by positivity
    have harg_eq : bicriticalMu P * (bicriticalW P 0 t) ^ (1 / 2 : ℂ) = (z : ℂ) := by
      rw [hw_eq, hμ, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
        ← Complex.ofReal_cpow hw_pos.le, ← Real.sqrt_eq_rpow]
      dsimp only [z]
      push_cast
      ring
    rw [bicriticalI0Minus_def, bicriticalI0Plus_def, hθ, harg_eq,
      show -(1 / 2 : ℂ) = -1 / 2 by norm_num,
      complex_besselI_neg_one_half_ofReal hz_pos, complex_besselI_one_half_ofReal hz_pos, hc0_eq]
    have hval_eq :
        ((Real.sqrt (2 / (π * z)) * Real.cosh z : ℝ) : ℂ) +
          (c0 : ℂ) * ((Real.sqrt (2 / (π * z)) * Real.sinh z : ℝ) : ℂ) =
        ((Real.sqrt (2 / (π * z)) * (Real.cosh z + c0 * Real.sinh z) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hval_eq]
    have hsz_pos : 0 < Real.sqrt (2 / (π * z)) := Real.sqrt_pos.mpr (by positivity)
    have hcomb_pos : 0 < Real.cosh z + c0 * Real.sinh z := by
      have hsinh_z_pos : 0 < Real.sinh z := Real.sinh_pos_iff.mpr hz_pos
      have hsinh_z_lt : Real.sinh z < Real.cosh z := Real.sinh_lt_cosh z
      nlinarith
    exact Complex.ofReal_ne_zero.mpr (mul_pos hsz_pos hcomb_pos).ne'
  have hT0 : bicriticalI0Minus P 1 + bicriticalConstC P 0 0 * bicriticalI0Plus P 1 ≠ 0 := by
    simpa [bicriticalW_def] using hS_nz 0 self_mem_Ici
  have hy : 1 - (0 : ℂ) ∈ Complex.slitPlane := by
    rw [sub_zero, Complex.mem_slitPlane_iff]
    exact Or.inl (by norm_num)
  have hC_den' :
      (let w0 : ℂ := 1 / (1 - (0 : ℂ))
      let sqrt1y : ℂ := (1 - (0 : ℂ)) ^ (1 / 2 : ℂ)
      (bicriticalTheta P * sqrt1y / bicriticalMu P * bicriticalI0Plus P w0 +
        bicriticalI1Plus P w0) - bicriticalKappa P 0 0 * bicriticalI0Plus P w0 ≠ 0) := by
    dsimp only
    rw [sub_zero, div_one, Complex.one_cpow, mul_one]
    exact hC_den
  have hT0' :
      (let w0 : ℂ := 1 / (1 - (0 : ℂ))
      bicriticalI0Minus P w0 + bicriticalConstC P 0 0 * bicriticalI0Plus P w0 ≠ 0) := by
    dsimp only
    rw [sub_zero, div_one]
    exact hT0
  have hS_slit : ∀ t ∈ Ici (0 : ℝ), bicriticalW P 0 t ∈ Complex.slitPlane := by
    intro t ht
    have ht0 : 0 ≤ t := mem_Ici.mp ht
    have hw_eq : bicriticalW P 0 t = ((4 * t + 1 : ℝ) : ℂ) := by
      dsimp only [P]
      rw [bicriticalW_def, StemCellParams.ofStrict_lamB]
      push_cast
      ring
    rw [hw_eq]
    exact Complex.ofReal_mem_slitPlane.mpr (by linarith)
  have hsys := theorem1a_bicritical_pgf hP 0 0 (Ici 0) hy hC_den' hT0' hS_slit hS_nz
  obtain ⟨hlim1, hlim2⟩ := theorem2a_bicritical_backward_asymptotics hP hsys hC_den hT0 hS_nz hC0
  have hprob : bicriticalExtinctionProb P = bicriticalFA P 0 0 :=
    funext fun t ↦ bicriticalExtinctionProb_def P t
  rw [hprob]
  exact ⟨hP, hint, hsys, hlim1, hlim2⟩

/-! ### 2. Part 2 (Theorems 1(b) & 2(b)): Non-critical $A$, critical $B$ interior witnesses -/

private lemma kummerU_one_one_two_thirds_re_le :
    (Complex.kummerU 1 1 ((2 / 3 : ℝ) : ℂ)).re ≤ 3 / 2 := by
  have hdef : Complex.kummerU 1 1 ((2 / 3 : ℝ) : ℂ) =
      ∫ t in Ioi (0 : ℝ), Complex.exp (-((2 / 3 : ℝ) : ℂ) * (t : ℂ)) * (1 + (t : ℂ))⁻¹ := by
    rw [Complex.kummerU_def, Complex.Gamma_one, inv_one, one_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [sub_self, Complex.cpow_zero, mul_one, zero_sub, Complex.cpow_neg_one]
  have hint_exp : IntegrableOn (fun t : ℝ ↦ Real.exp (-(2 / 3 : ℝ) * t)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (by norm_num) 0
  have hint_u : IntegrableOn
      (fun t : ℝ ↦ Complex.exp (-((2 / 3 : ℝ) : ℂ) * (t : ℂ)) * (1 + (t : ℂ))⁻¹) (Ioi 0) := by
    refine hint_exp.mono'
      (((Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal)).continuousOn.mul
        ((continuous_const.add Complex.continuous_ofReal).continuousOn.inv₀
          fun t (ht : 0 < t) h0 ↦ by
            have hre := congrArg Complex.re h0
            simp at hre
            linarith)).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    have hexp_norm : ‖Complex.exp (-((2 / 3 : ℝ) : ℂ) * (t : ℂ))‖ =
      Real.exp (-(2 / 3 : ℝ) * t) := by
      rw [Complex.norm_exp]; simp
    have h1t_norm : ‖(1 + (t : ℂ))⁻¹‖ ≤ 1 := by
      rw [norm_inv, show (1 : ℂ) + (t : ℂ) = ((1 + t : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      exact inv_le_one_of_one_le₀ (by linarith)
    rw [norm_mul, hexp_norm]
    exact mul_le_of_le_one_right (Real.exp_pos _).le h1t_norm
  have hnorm_le : ‖Complex.kummerU 1 1 ((2 / 3 : ℝ) : ℂ)‖ ≤
      ∫ t in Ioi (0 : ℝ), Real.exp (-(2 / 3 : ℝ) * t) := by
    rw [hdef]
    refine (norm_integral_le_integral_norm _).trans (setIntegral_mono_on hint_u.norm hint_exp
      measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_)
    have hexp_norm : ‖Complex.exp (-((2 / 3 : ℝ) : ℂ) * (t : ℂ))‖ =
      Real.exp (-(2 / 3 : ℝ) * t) := by
      rw [Complex.norm_exp]; simp
    have h1t_norm : ‖(1 + (t : ℂ))⁻¹‖ ≤ 1 := by
      rw [norm_inv, show (1 : ℂ) + (t : ℂ) = ((1 + t : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      exact inv_le_one_of_one_le₀ (by linarith)
    rw [norm_mul, hexp_norm]
    exact mul_le_of_le_one_right (Real.exp_pos _).le h1t_norm
  have hint_val : ∫ t in Ioi (0 : ℝ), Real.exp (-(2 / 3 : ℝ) * t) = 3 / 2 := by
    have hderiv : ∀ t ∈ Ici (0 : ℝ),
        HasDerivAt (fun s : ℝ ↦ -(3 / 2 : ℝ) * Real.exp (-(2 / 3 : ℝ) * s))
          (Real.exp (-(2 / 3 : ℝ) * t)) t := fun t _ ↦ by
      have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (-(2 / 3 : ℝ) * s))
          (-(2 / 3 : ℝ) * Real.exp (-(2 / 3 : ℝ) * t)) t :=
        (((hasDerivAt_id' t).const_mul (-(2 / 3 : ℝ))).congr_deriv (mul_one _)).exp.congr_deriv
          (by ring)
      exact (hd.const_mul (-(3 / 2 : ℝ))).congr_deriv (by ring)
    have hlim : Tendsto (fun s : ℝ ↦ -(3 / 2 : ℝ) * Real.exp (-(2 / 3 : ℝ) * s)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun s : ℝ ↦ Real.exp (-(2 / 3 : ℝ) * s)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
      simpa using h0.const_mul (-(3 / 2 : ℝ))
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_exp hlim
    simpa using hftc
  exact (Complex.re_le_norm _).trans (hnorm_le.trans_eq hint_val)

private lemma noncriticalACriticalB_shared_witness
    (P : StemCellParams) (hα_half : P.alpha ≠ 1 / 2) (hα_one : P.alpha ≠ 1)
    (hB : P.p = 1 / 2) (hlamA : P.lamA = 1) (hlamB : P.lamB = 3)
    (habs : |1 - 2 * P.alpha| = 1 / 2)
    (hα_prod : (1 - P.alpha) * P.alpha = 3 / 16) :
    SatisfiesBackwardSystem P 0 0 (Ici 0) (noncriticalACriticalBFA P 0 0) (bicriticalFB P 0 0) ∧
      noncriticalACriticalBKappa P 0 0 * noncriticalACriticalBW0 P 1 +
        noncriticalACriticalBW1 P 1 ≠ 0 ∧
      (∀ t ∈ Ici (0 : ℝ),
        noncriticalACriticalBM0 P (bicriticalW P 0 t) +
          noncriticalACriticalBConstC P 0 0 * noncriticalACriticalBW0 P (bicriticalW P 0 t) ≠
            0) := by
  have hP : P.IsNoncriticalACriticalB := ⟨hα_half, hB⟩
  have hμ : bicriticalMu P = 4 / 3 := by
    rw [bicriticalMu_def, hlamA, hlamB]; norm_num
  have hθ : noncriticalACriticalBTheta P = 2 / 3 := by
    rw [noncriticalACriticalBTheta_def, habs, hμ]; norm_num
  have hθ₁ : noncriticalACriticalBTheta1 P = -1 / 2 := by
    have hprodC : (1 - (P.alpha : ℂ)) * (P.alpha : ℂ) = 3 / 16 := by
      have h1 : (1 - (P.alpha : ℂ)) * (P.alpha : ℂ) = (((1 - P.alpha) * P.alpha : ℝ) : ℂ) := by
        push_cast; ring
      rw [h1, hα_prod]
      norm_num
    have habsC : ((|1 - 2 * P.alpha| : ℝ) : ℂ) = 1 / 2 := by
      rw [habs]
      norm_num
    rw [noncriticalACriticalBTheta1_def, hμ, habsC, mul_assoc, hprodC]
    norm_num
  have hθ₂ : noncriticalACriticalBTheta2 P = 0 := by
    have hpoly : 1 - 4 * bicriticalMu P * (P.alpha : ℂ) +
        4 * bicriticalMu P * (P.alpha : ℂ) ^ 2 = 0 := by
      have hprodC : (1 - (P.alpha : ℂ)) * (P.alpha : ℂ) = 3 / 16 := by
        have h1 : (1 - (P.alpha : ℂ)) * (P.alpha : ℂ) = (((1 - P.alpha) * P.alpha : ℝ) : ℂ) := by
          push_cast; ring
        rw [h1, hα_prod]
        norm_num
      rw [hμ]
      linear_combination -(16 / 3 : ℂ) * hprodC
    rw [noncriticalACriticalBTheta2_def, hpoly, Complex.zero_cpow (by norm_num), mul_zero]
  have hκ : noncriticalACriticalBKappa P 0 0 = -1 / 6 := by
    rw [noncriticalACriticalBKappa_def, hμ, hθ, hθ₁]; norm_num
  have hM0_formula : ∀ w : ℝ, 0 < w →
      noncriticalACriticalBM0 P (w : ℂ) =
        (((2 / 3 * w) ^ (1 / 2 : ℝ) * Real.exp ((1 / 3 : ℝ) * w) : ℝ) : ℂ) := by
    intro w hw
    rw [noncriticalACriticalBM0_def, hθ, hθ₁, hθ₂, Complex.whittakerM_def]
    have harg : (2 / 3 : ℂ) * (w : ℂ) = ((2 / 3 * w : ℝ) : ℂ) := by push_cast; ring
    have hb : ∀ n : ℕ, (1 : ℂ) + 2 * (0 : ℂ) + n ≠ 0 := fun n ↦ by
      rw [mul_zero, add_zero, show (1 : ℂ) + n = (((n + 1 : ℕ) : ℝ) : ℂ) by push_cast; ring]
      exact Complex.ofReal_ne_zero.mpr (by positivity)
    rw [harg, show (0 : ℂ) - (-1 / 2 : ℂ) + 1 / 2 = 1 by norm_num,
      show (1 : ℂ) + 2 * (0 : ℂ) = 1 by norm_num,
      Complex.kummerM_self (by simpa using hb) ((2 / 3 * w : ℝ) : ℂ)]
    have hexp_prod : Complex.exp (-((2 / 3 * w : ℝ) : ℂ) / 2) *
        Complex.exp ((2 / 3 * w : ℝ) : ℂ) = ((Real.exp ((1 / 3 : ℝ) * w) : ℝ) : ℂ) := by
      rw [← Complex.exp_add, show -((2 / 3 * w : ℝ) : ℂ) / 2 + ((2 / 3 * w : ℝ) : ℂ) =
        (((1 / 3 : ℝ) * w : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp]
    have hpow_eq : ((2 / 3 * w : ℝ) : ℂ) ^ ((0 : ℂ) + 1 / 2) =
        (((2 / 3 * w) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
      rw [zero_add, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
        ← Complex.ofReal_cpow (by positivity)]
    rw [mul_comm (Complex.exp _) (((2 / 3 * w : ℝ) : ℂ) ^ _), mul_assoc, hexp_prod, hpow_eq,
      ← Complex.ofReal_mul]
  have hW0_formula : ∀ w : ℝ, 0 < w →
      noncriticalACriticalBW0 P (w : ℂ) =
        (((2 / 3 * w) ^ (1 / 2 : ℝ) * Real.exp (-(1 / 3 : ℝ) * w) *
          (Complex.kummerU 1 1 ((2 / 3 * w : ℝ) : ℂ)).re : ℝ) : ℂ) := by
    intro w hw
    rw [noncriticalACriticalBW0_def, hθ, hθ₁, hθ₂, Complex.whittakerW_def]
    have harg : (2 / 3 : ℂ) * (w : ℂ) = ((2 / 3 * w : ℝ) : ℂ) := by push_cast; ring
    have hzw : 0 < ((2 / 3 * w : ℝ) : ℂ).re := by simpa using (by positivity : 0 < 2 / 3 * w)
    rw [harg, show (0 : ℂ) - (-1 / 2 : ℂ) + 1 / 2 = 1 by norm_num,
      show (1 : ℂ) + 2 * (0 : ℂ) = 1 by norm_num,
      Complex.tricomiU_eq_kummerU (by norm_num) 1 hzw]
    have hU_real : Complex.kummerU 1 1 ((2 / 3 * w : ℝ) : ℂ) =
        (((Complex.kummerU 1 1 ((2 / 3 * w : ℝ) : ℂ)).re : ℝ) : ℂ) :=
      Complex.ext rfl (by simpa using Complex.kummerU_ofReal_im 1 1 (2 / 3 * w))
    have hexp_eq : Complex.exp (-((2 / 3 * w : ℝ) : ℂ) / 2) =
        ((Real.exp (-(1 / 3 : ℝ) * w) : ℝ) : ℂ) := by
      rw [show -((2 / 3 * w : ℝ) : ℂ) / 2 = ((-(1 / 3 : ℝ) * w : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_exp]
    have hpow_eq : ((2 / 3 * w : ℝ) : ℂ) ^ ((0 : ℂ) + 1 / 2) =
        (((2 / 3 * w) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
      rw [zero_add, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
        ← Complex.ofReal_cpow (by positivity)]
    rw [hU_real, Complex.ofReal_re, hexp_eq, hpow_eq,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    refine congrArg (fun r : ℝ ↦ (r : ℂ)) ?_
    ring
  have hW1_one : noncriticalACriticalBW1 P 1 =
      (((2 / 3 : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-(1 / 3 : ℝ)) : ℝ) : ℂ) := by
    rw [noncriticalACriticalBW1_def, hθ, hθ₁, hθ₂, mul_one,
      show (-1 / 2 : ℂ) + 1 = 1 / 2 by norm_num,
      Complex.whittakerW_half_zero (by norm_num)]
    have hpow_eq : (2 / 3 : ℂ) ^ (1 / 2 : ℂ) = (((2 / 3 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
      rw [show (2 / 3 : ℂ) = ((2 / 3 : ℝ) : ℂ) by norm_num,
        show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
        ← Complex.ofReal_cpow (by norm_num)]
    have hexp_eq : Complex.exp (-(2 / 3 : ℂ) / 2) = ((Real.exp (-(1 / 3 : ℝ)) : ℝ) : ℂ) := by
      rw [show -(2 / 3 : ℂ) / 2 = ((-(1 / 3 : ℝ) : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_exp]
    rw [hpow_eq, hexp_eq, ← Complex.ofReal_mul]
  have hU_pos1 : 0 < (Complex.kummerU 1 1 ((2 / 3 : ℝ) : ℂ)).re :=
    Complex.kummerU_ofReal_re_pos zero_lt_one 1 (by norm_num)
  have hU_le1 : (Complex.kummerU 1 1 ((2 / 3 : ℝ) : ℂ)).re ≤ 3 / 2 :=
    kummerU_one_one_two_thirds_re_le
  set u0 : ℝ := (Complex.kummerU 1 1 ((2 / 3 : ℝ) : ℂ)).re
  have hden_real : 0 < 1 - (1 / 6 : ℝ) * u0 := by linarith
  have hW0_one : noncriticalACriticalBW0 P 1 =
      (((2 / 3 : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-(1 / 3 : ℝ)) * u0 : ℝ) : ℂ) := by
    simpa [u0] using hW0_formula 1 zero_lt_one
  have hM0_one : noncriticalACriticalBM0 P 1 =
      (((2 / 3 : ℝ) ^ (1 / 2 : ℝ) * Real.exp (1 / 3 : ℝ) : ℝ) : ℂ) := by
    simpa using hM0_formula 1 zero_lt_one
  have hC_den :
      noncriticalACriticalBKappa P 0 0 * noncriticalACriticalBW0 P 1 +
        noncriticalACriticalBW1 P 1 ≠ 0 := by
    rw [hκ, hW0_one, hW1_one]
    have hcomb_r :
        -(1 / 6 : ℝ) * ((2 / 3 : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-(1 / 3 : ℝ)) * u0) +
          (2 / 3 : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-(1 / 3 : ℝ)) =
        (2 / 3 : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-(1 / 3 : ℝ)) * (1 - (1 / 6 : ℝ) * u0) := by ring
    have hcomb_pos :
        0 < -(1 / 6 : ℝ) * ((2 / 3 : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-(1 / 3 : ℝ)) * u0) +
          (2 / 3 : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-(1 / 3 : ℝ)) := by
      rw [hcomb_r]; positivity
    have hcast :
        (-1 / 6 : ℂ) * (((2 / 3 : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-(1 / 3 : ℝ)) * u0 : ℝ) : ℂ) +
          (((2 / 3 : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-(1 / 3 : ℝ)) : ℝ) : ℂ) =
        ((-(1 / 6 : ℝ) * ((2 / 3 : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-(1 / 3 : ℝ)) * u0) +
          (2 / 3 : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-(1 / 3 : ℝ)) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hcast]
    exact Complex.ofReal_ne_zero.mpr hcomb_pos.ne'
  let c0 : ℝ := (1 / 6 : ℝ) * Real.exp (2 / 3 : ℝ) / (1 - (1 / 6 : ℝ) * u0)
  have hc0_pos : 0 < c0 := by dsimp only [c0]; positivity
  have hc0_eq : noncriticalACriticalBConstC P 0 0 = (c0 : ℂ) := by
    rw [noncriticalACriticalBConstC_def]
    dsimp only
    rw [sub_zero, div_one, hθ₁, hθ₂, hκ,
      show (1 / 2 : ℂ) + (-1 / 2 : ℂ) + 0 = 0 by norm_num, zero_mul, zero_sub,
      hM0_one, hW0_one, hW1_one]
    have hc0_r :
        -(-(1 / 6 : ℝ) * ((2 / 3 : ℝ) ^ (1 / 2 : ℝ) * Real.exp (1 / 3 : ℝ))) /
        (-(1 / 6 : ℝ) * ((2 / 3 : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-(1 / 3 : ℝ)) * u0) +
          (2 / 3 : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-(1 / 3 : ℝ))) = c0 := by
      dsimp only [c0]
      have hp_pos : (0 : ℝ) < (2 / 3 : ℝ) ^ (1 / 2 : ℝ) := by positivity
      have he_pos : 0 < Real.exp (-(1 / 3 : ℝ)) := Real.exp_pos _
      have hexp_eq : Real.exp (1 / 3 : ℝ) = Real.exp (2 / 3 : ℝ) * Real.exp (-(1 / 3 : ℝ)) := by
        rw [← Real.exp_add]; ring_nf
      rw [hexp_eq]
      field_simp [hp_pos.ne', he_pos.ne', hden_real.ne']
      ring
    rw [← hc0_r, Complex.ofReal_div]
    refine congrArg₂ (· / ·) ?_ ?_ <;> · push_cast; ring
  have hS_nz : ∀ t ∈ Ici (0 : ℝ),
      noncriticalACriticalBM0 P (bicriticalW P 0 t) +
        noncriticalACriticalBConstC P 0 0 * noncriticalACriticalBW0 P (bicriticalW P 0 t) ≠ 0 := by
    intro t ht
    have ht0 : 0 ≤ t := mem_Ici.mp ht
    set w : ℝ := 3 / 4 * t + 1
    have hw_pos : 0 < w := by dsimp only [w]; linarith
    have hw_eq : bicriticalW P 0 t = (w : ℂ) := by
      rw [bicriticalW_def, hlamB]
      dsimp only [w]
      push_cast
      ring
    rw [hw_eq, hM0_formula w hw_pos, hW0_formula w hw_pos, hc0_eq]
    have hU_w_pos : 0 < (Complex.kummerU 1 1 ((2 / 3 * w : ℝ) : ℂ)).re :=
      Complex.kummerU_ofReal_re_pos zero_lt_one 1 (by positivity)
    have hsum_pos : 0 <
        (2 / 3 * w) ^ (1 / 2 : ℝ) * Real.exp ((1 / 3 : ℝ) * w) +
        c0 * ((2 / 3 * w) ^ (1 / 2 : ℝ) * Real.exp (-(1 / 3 : ℝ) * w) *
          (Complex.kummerU 1 1 ((2 / 3 * w : ℝ) : ℂ)).re) := by positivity
    rw [← Complex.ofReal_mul, ← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr hsum_pos.ne'
  have hT0 :
      (let w0 : ℂ := 1 / (1 - (0 : ℂ))
      noncriticalACriticalBM0 P w0 +
        noncriticalACriticalBConstC P 0 0 * noncriticalACriticalBW0 P w0 ≠ 0) := by
    dsimp only
    rw [sub_zero, div_one]
    simpa [bicriticalW_def] using hS_nz 0 self_mem_Ici
  have hC_den' :
      (let w0 : ℂ := 1 / (1 - (0 : ℂ))
      noncriticalACriticalBKappa P 0 0 * noncriticalACriticalBW0 P w0 +
        noncriticalACriticalBW1 P w0 ≠ 0) := by
    dsimp only
    rw [sub_zero, div_one]
    exact hC_den
  have hS_re : ∀ t ∈ Ici (0 : ℝ), 0 < (bicriticalW P 0 t).re := by
    intro t ht
    have ht0 : 0 ≤ t := mem_Ici.mp ht
    have hw_eq : bicriticalW P 0 t = ((3 / 4 * t + 1 : ℝ) : ℂ) := by
      rw [bicriticalW_def, hlamB]; push_cast; ring
    rw [hw_eq, Complex.ofReal_re]
    linarith
  have hsys := theorem1b_noncriticalA_criticalB_pgf hP hα_one 0 0 (Ici 0) (by norm_num)
    hC_den' hT0 hS_re hS_nz
  exact ⟨hsys, hC_den, hS_nz⟩

/-- Interior joint-hypothesis witness for Theorems 1(b) and 2(b) in the supercritical-$A$,
critical-$B$ regime ($\alpha = 1/4 < 1/2$, $p = 1/2$) on `S = Ici (0 : ℝ)` at `x = 0, y = 0`,
with $\lambda_A = 1$, $\lambda_B = 3$ ($\mu = 4/3$, $\theta = 2/3$, $\theta_1 = -1/2$,
$\theta_2 = 0$). -/
theorem witness_theorem1b_and_2b_supercriticalA_interior :
    ∃ P : StemCellParams,
      P.IsNoncriticalACriticalB ∧ P.alpha < 1 / 2 ∧
      (0 < P.lamA ∧ 0 < P.lamB ∧ 0 < P.alpha ∧ P.alpha < 1 ∧ 0 < P.p ∧ P.p < 1) ∧
      SatisfiesBackwardSystem P 0 0 (Ici 0) (noncriticalACriticalBFA P 0 0) (bicriticalFB P 0 0) ∧
      Tendsto (noncriticalACriticalBExtinctionProb P) atTop
        (𝓝 (((P.alpha / (1 - P.alpha)) ^ 2 : ℝ) : ℂ)) ∧
      Tendsto (fun t : ℝ ↦ (t : ℂ) *
          ((((P.alpha / (1 - P.alpha)) ^ 2 : ℝ) : ℂ) -
            noncriticalACriticalBExtinctionProb P t))
        atTop
        (𝓝 (((8 * P.alpha ^ 2 / ((1 - P.alpha) * (1 - 2 * P.alpha) * P.lamB) : ℝ) : ℂ))) := by
  let P : StemCellParams := StemCellParams.ofStrict 1 3 (1 / 4) (1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨P, ?_⟩
  have hlamA : P.lamA = 1 := by dsimp only [P]; rw [StemCellParams.ofStrict_lamA]
  have hlamB : P.lamB = 3 := by dsimp only [P]; rw [StemCellParams.ofStrict_lamB]
  have halpha : P.alpha = 1 / 4 := by dsimp only [P]; rw [StemCellParams.ofStrict_alpha]
  have hp : P.p = 1 / 2 := by dsimp only [P]; rw [StemCellParams.ofStrict_p]
  have hP : P.IsNoncriticalACriticalB := ⟨by rw [halpha]; norm_num, hp⟩
  have hα_lt : P.alpha < 1 / 2 := by rw [halpha]; norm_num
  have hint : 0 < P.lamA ∧ 0 < P.lamB ∧ 0 < P.alpha ∧ P.alpha < 1 ∧ 0 < P.p ∧ P.p < 1 := by
    rw [hlamA, hlamB, halpha, hp]; norm_num
  obtain ⟨hsys, hC_den, hS_nz⟩ := noncriticalACriticalB_shared_witness P
    (by rw [halpha]; norm_num) (by rw [halpha]; norm_num) hp hlamA hlamB
    (by rw [halpha]; norm_num) (by rw [halpha]; norm_num)
  have h2b := theorem2b_noncriticalA_criticalB_backward_asymptotics hP
    (by rw [halpha]; norm_num) hsys hC_den hS_nz
  have hprob : noncriticalACriticalBExtinctionProb P = noncriticalACriticalBFA P 0 0 :=
    funext fun t ↦ noncriticalACriticalBExtinctionProb_def P t
  rw [hprob]
  rcases h2b with ⟨_, hlim1, hlim2⟩ | ⟨hgt, _, _⟩
  · exact ⟨hP, hα_lt, hint, hsys, hlim1, hlim2⟩
  · linarith

/-- Interior joint-hypothesis witness for Theorems 1(b) and 2(b) in the subcritical-$A$,
critical-$B$ regime ($1/2 < \alpha = 3/4 < 1$, $p = 1/2$) on `S = Ici (0 : ℝ)` at `x = 0, y = 0`,
with $\lambda_A = 1$, $\lambda_B = 3$ ($\mu = 4/3$, $\theta = 2/3$, $\theta_1 = -1/2$,
$\theta_2 = 0$). -/
theorem witness_theorem1b_and_2b_subcriticalA_interior :
    ∃ P : StemCellParams,
      P.IsNoncriticalACriticalB ∧ 1 / 2 < P.alpha ∧
      (0 < P.lamA ∧ 0 < P.lamB ∧ 0 < P.alpha ∧ P.alpha < 1 ∧ 0 < P.p ∧ P.p < 1) ∧
      SatisfiesBackwardSystem P 0 0 (Ici 0) (noncriticalACriticalBFA P 0 0) (bicriticalFB P 0 0) ∧
      Tendsto (noncriticalACriticalBExtinctionProb P) atTop (𝓝 1) ∧
      Tendsto (fun t : ℝ ↦ (t : ℂ) * (1 - noncriticalACriticalBExtinctionProb P t)) atTop
        (𝓝 (((8 * P.alpha / ((2 * P.alpha - 1) * P.lamB) : ℝ) : ℂ))) := by
  let P : StemCellParams := StemCellParams.ofStrict 1 3 (3 / 4) (1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨P, ?_⟩
  have hlamA : P.lamA = 1 := by dsimp only [P]; rw [StemCellParams.ofStrict_lamA]
  have hlamB : P.lamB = 3 := by dsimp only [P]; rw [StemCellParams.ofStrict_lamB]
  have halpha : P.alpha = 3 / 4 := by dsimp only [P]; rw [StemCellParams.ofStrict_alpha]
  have hp : P.p = 1 / 2 := by dsimp only [P]; rw [StemCellParams.ofStrict_p]
  have hP : P.IsNoncriticalACriticalB := ⟨by rw [halpha]; norm_num, hp⟩
  have hα_gt : 1 / 2 < P.alpha := by rw [halpha]; norm_num
  have hint : 0 < P.lamA ∧ 0 < P.lamB ∧ 0 < P.alpha ∧ P.alpha < 1 ∧ 0 < P.p ∧ P.p < 1 := by
    rw [hlamA, hlamB, halpha, hp]; norm_num
  obtain ⟨hsys, hC_den, hS_nz⟩ := noncriticalACriticalB_shared_witness P
    (by rw [halpha]; norm_num) (by rw [halpha]; norm_num) hp hlamA hlamB
    (by rw [halpha]; norm_num) (by rw [halpha]; norm_num)
  have h2b := theorem2b_noncriticalA_criticalB_backward_asymptotics hP
    (by rw [halpha]; norm_num) hsys hC_den hS_nz
  have hprob : noncriticalACriticalBExtinctionProb P = noncriticalACriticalBFA P 0 0 :=
    funext fun t ↦ noncriticalACriticalBExtinctionProb_def P t
  rw [hprob]
  rcases h2b with ⟨hlt, _, _⟩ | ⟨_, hlim1, hlim2⟩
  · linarith
  · exact ⟨hP, hα_gt, hint, hsys, hlim1, hlim2⟩

end Papers.arxiv_2204_11941

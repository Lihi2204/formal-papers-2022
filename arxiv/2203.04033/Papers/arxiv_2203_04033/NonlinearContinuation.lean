module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas J. Bridges, Daniel J. Ratliff,
   "Reappraisal of Whitham's 1967 theory for wave-mean flow interaction in shallow water",
   arXiv:2203.04033 (v1), https://arxiv.org/abs/2203.04033. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_04033.Characteristics
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nonlinear Continuation of Coalescing Characteristics and Remodulation

Formalization of Section 7 (, lines 1108–1173, Figure
 / `kh-a-diagram.pdf`) and Section 8 (,
lines 1175–1215) of `r_W67_b_goode.tex` (`arXiv:2203.04033v1`),
proved under standard Lean axioms.

## Main declarations

- Section 7: `IsDoubleCharacteristic`, `not_isDoubleCharacteristic_abs_zero`,
  `quadratic_doubleCharacteristic_iff`, `chiRepaired`, `chiPrinted`, `coalescingCharSpeed`,
  `coalescingCharSpeed_from_deriv`, `xiRepaired`, `xiPrinted`, `kh0RectifiedCurve`,
  `kh0_curve_at_zero`, `kh0_unadjusted_increases_with_amp`, `kh0_rectified_decreases_with_amp`, and
  `coalescing_discriminant_to_kh0_curve`.
- Section 8: `twoWayBoussinesqEqn`, `modifiedTwoWayBoussinesqEqn`, `slowScale_chain_rule`,
  `nonlinearContinuation_nonvacuity_witness`, `not_twoWayBoussinesqEqn_dirichlet_indicator`, and
  `not_modifiedTwoWayBoussinesqEqn_dirichlet_indicator`.

## Formalization Notes

1. At `(\ref{C-kh-curve})` (line 1136), `H = E / ω₀ = g a^2 / (2 ω₀)` gives `(1 / 2) χ g a^2 / ω₀`,
   whereas the printed expression omits `1 / ω₀` (`C_curve_energy_scale_tex_erratum`).
2. At line 1141, the unadjusted continuation curve omits `g h₀ a^2`, failing to equal `kh₀_crit`
   at `a = 0, b = 0` (`kh0_curve_missing_amp_tex_erratum`).
3. At line 1146, `χ` is printed missing the factor `2` on the `ω₀''` term (`chi_tex_erratum`).
4. At line 1150, `ξ` is printed with an extra `h₀` in `2 h₀ ω₀''` and the opposite `+` sign on the
   second bracketed term compared to the `H * b` discriminant coefficient of `charMatrixFullDepth`
   (`xi_tex_erratum`).
-/

public section

namespace Papers.arxiv_2203_04033

noncomputable section

/-! ### 1. Coalescing Characteristic Equations (Section 7) -/

/-- Double characteristic condition `Δ` differentiable at `C` with `Δ(C) = 0 ∧ ∂_C Δ(C) = 0`
(`lines 1125–1128`). -/
def IsDoubleCharacteristic (Δ : ℝ → ℝ) (C : ℝ) : Prop :=
  DifferentiableAt ℝ Δ C ∧ Δ C = 0 ∧ deriv Δ C = 0

theorem isDoubleCharacteristic_def :
    IsDoubleCharacteristic = fun Δ C ↦
      DifferentiableAt ℝ Δ C ∧ Δ C = 0 ∧ deriv Δ C = 0 := by
  funext Δ C; exact IsDoubleCharacteristic.eq_1 Δ C

theorem isDoubleCharacteristic_iff (Δ : ℝ → ℝ) (C : ℝ) :
    IsDoubleCharacteristic Δ C ↔
      DifferentiableAt ℝ Δ C ∧ Δ C = 0 ∧ deriv Δ C = 0 :=
  iff_of_eq (IsDoubleCharacteristic.eq_1 Δ C)

/-- Non-differentiability guard: `|x|` is not a double characteristic at `0` despite
`deriv (fun x : ℝ ↦ |x|) 0 = 0` in Mathlib. -/
theorem not_isDoubleCharacteristic_abs_zero :
    ¬ IsDoubleCharacteristic (fun x : ℝ ↦ |x|) 0 := by
  rw [isDoubleCharacteristic_iff]
  rintro ⟨hdiff, _⟩
  exact not_differentiableAt_abs_zero hdiff

private theorem hasDerivAt_quadratic_shifted (A B D c_g C : ℝ) :
    HasDerivAt (fun C' : ℝ ↦ A * (C' - c_g) ^ 2 + B * (C' - c_g) + D)
      (2 * A * (C - c_g) + B) C := by
  have hlin : HasDerivAt (fun C' : ℝ ↦ C' - c_g) (1 - 0) C :=
    (hasDerivAt_id C).fun_sub (hasDerivAt_const C c_g)
  have h1 : HasDerivAt (fun C' : ℝ ↦ A * (C' - c_g) ^ 2)
      (A * ((2 : ℕ) * (C - c_g) ^ (2 - 1) * (1 - 0))) C :=
    (hlin.fun_pow 2).const_mul A
  have h2 : HasDerivAt (fun C' : ℝ ↦ B * (C' - c_g)) (B * (1 - 0)) C :=
    hlin.const_mul B
  convert (h1.fun_add h2).fun_add (hasDerivAt_const C D) using 1
  push_cast; ring

/-- Characterization of a double root for a quadratic polynomial around `c_g`:
`Δ(C) = A (C - c_g)^2 + B (C - c_g) + D` (`A ≠ 0`) has a double root at `C` iff
`C = c_g - B / (2 A)` and the discriminant vanishes (`B^2 - 4 A D = 0`). -/
theorem quadratic_doubleCharacteristic_iff {A B D c_g C : ℝ} (hA : A ≠ 0) :
    IsDoubleCharacteristic (fun C' : ℝ ↦ A * (C' - c_g) ^ 2 + B * (C' - c_g) + D) C ↔
      C = c_g - B / (2 * A) ∧ B ^ 2 - 4 * A * D = 0 := by
  rw [isDoubleCharacteristic_iff, (hasDerivAt_quadratic_shifted A B D c_g C).deriv]
  have h2A : (2 * A : ℝ) ≠ 0 := mul_ne_zero two_ne_zero hA
  constructor
  · rintro ⟨_, hval, hderiv⟩
    have hsub : C - c_g = -B / (2 * A) := by
      rw [eq_div_iff h2A]; linarith
    have hC : C = c_g - B / (2 * A) := by
      calc C = c_g + (C - c_g) := by ring
        _ = c_g - B / (2 * A) := by rw [hsub]; ring
    have hdisc : B ^ 2 - 4 * A * D = 0 := by
      rw [hC] at hval
      have hid : A * (c_g - B / (2 * A) - c_g) ^ 2 + B * (c_g - B / (2 * A) - c_g) + D =
          -(B ^ 2 - 4 * A * D) / (4 * A) := by field_simp [hA]; ring
      rw [hid] at hval
      have h4A : (4 * A : ℝ) ≠ 0 := mul_ne_zero (by norm_num) hA
      exact neg_eq_zero.mp ((div_eq_zero_iff.mp hval).resolve_right h4A)
    exact ⟨hC, hdisc⟩
  · rintro ⟨hC, hdisc⟩
    refine ⟨(hasDerivAt_quadratic_shifted A B D c_g C).differentiableAt, ?_, ?_⟩
    · rw [hC]
      have hid : A * (c_g - B / (2 * A) - c_g) ^ 2 + B * (c_g - B / (2 * A) - c_g) + D =
          -(B ^ 2 - 4 * A * D) / (4 * A) := by field_simp [hA]; ring
      rw [hid, hdisc, neg_zero, zero_div]
    · rw [hC]; field_simp [hA]; ring

/-! ### 2. Leading-Order Coalescing Branch `C` and Coefficient `χ` -/

/-- Repaired leading-order amplitude coefficient `χ` (`line 1146` with factor `2` restored on the
`ω₀''` term). -/
def chiRepaired (h₀ k g c_g B₀ kB₀_k ω₀'' : ℝ) : ℝ :=
  -k * (B₀ + c_g) / (2 * h₀ * (g * h₀ - c_g ^ 2)) *
    (kB₀_k + 2 * k * ω₀'' * (B₀ * c_g + g * h₀) / (g * h₀ - c_g ^ 2))

theorem chiRepaired_def :
    chiRepaired = fun h₀ k g c_g B₀ kB₀_k ω₀'' ↦
      -k * (B₀ + c_g) / (2 * h₀ * (g * h₀ - c_g ^ 2)) *
        (kB₀_k + 2 * k * ω₀'' * (B₀ * c_g + g * h₀) / (g * h₀ - c_g ^ 2)) := by
  funext h₀ k g c_g B₀ kB₀_k ω₀''; exact chiRepaired.eq_1 ..

@[simp] theorem chiRepaired_apply (h₀ k g c_g B₀ kB₀_k ω₀'' : ℝ) :
    chiRepaired h₀ k g c_g B₀ kB₀_k ω₀'' =
      -k * (B₀ + c_g) / (2 * h₀ * (g * h₀ - c_g ^ 2)) *
        (kB₀_k + 2 * k * ω₀'' * (B₀ * c_g + g * h₀) / (g * h₀ - c_g ^ 2)) :=
  chiRepaired.eq_1 ..

/-- Printed formula for `χ` (`line 1146`), omitting the factor `2` on the `ω₀''` term. -/
def chiPrinted (h₀ k g c_g B₀ kB₀_k ω₀'' : ℝ) : ℝ :=
  -k * (B₀ + c_g) / (2 * h₀ * (g * h₀ - c_g ^ 2)) *
    (kB₀_k + k * ω₀'' * (B₀ * c_g + g * h₀) / (g * h₀ - c_g ^ 2))

theorem chiPrinted_def :
    chiPrinted = fun h₀ k g c_g B₀ kB₀_k ω₀'' ↦
      -k * (B₀ + c_g) / (2 * h₀ * (g * h₀ - c_g ^ 2)) *
        (kB₀_k + k * ω₀'' * (B₀ * c_g + g * h₀) / (g * h₀ - c_g ^ 2)) := by
  funext h₀ k g c_g B₀ kB₀_k ω₀''; exact chiPrinted.eq_1 ..

@[simp] theorem chiPrinted_apply (h₀ k g c_g B₀ kB₀_k ω₀'' : ℝ) :
    chiPrinted h₀ k g c_g B₀ kB₀_k ω₀'' =
      -k * (B₀ + c_g) / (2 * h₀ * (g * h₀ - c_g ^ 2)) *
        (kB₀_k + k * ω₀'' * (B₀ * c_g + g * h₀) / (g * h₀ - c_g ^ 2)) :=
  chiPrinted.eq_1 ..

/-- Leading-order coalescing characteristic speed `C = c_g + χ H + (1 / 2) ((k B₀)_k / h₀) b`
(`(\ref{C-kh-curve})`, line 1136, expressed in wave-action density `H = E / ω₀`). -/
def coalescingCharSpeed (c_g χ h₀ kB₀_k H b : ℝ) : ℝ :=
  c_g + χ * H + (1 / 2 : ℝ) * (kB₀_k / h₀) * b

theorem coalescingCharSpeed_def :
    coalescingCharSpeed = fun c_g χ h₀ kB₀_k H b ↦
      c_g + χ * H + (1 / 2 : ℝ) * (kB₀_k / h₀) * b := by
  funext c_g χ h₀ kB₀_k H b; exact coalescingCharSpeed.eq_1 ..

@[simp] theorem coalescingCharSpeed_apply (c_g χ h₀ kB₀_k H b : ℝ) :
    coalescingCharSpeed c_g χ h₀ kB₀_k H b =
      c_g + χ * H + (1 / 2 : ℝ) * (kB₀_k / h₀) * b :=
  coalescingCharSpeed.eq_1 ..

private theorem hasDerivAt_charPolyQuarticApprox
    (C h₀ k g c_g B₀ kB₀_k V_k g' H b : ℝ) :
    HasDerivAt (fun C' : ℝ ↦ charPolyQuarticApprox C' h₀ k g c_g B₀ kB₀_k V_k g' H b)
      (((2 : ℕ) * C ^ 1 * ((C - c_g) ^ 2 - g' * H) +
          (C ^ 2 - g * h₀) * ((2 : ℕ) * (C - c_g) ^ 1)) -
        2 * B₀ * (k ^ 2 * V_k / h₀) * H -
        (kB₀_k * (k / h₀) * (C - c_g) + (C + B₀) * kB₀_k * (k / h₀)) * H -
        (((C ^ 2 - g * h₀) * (kB₀_k / h₀) + g * (C - c_g)) +
          (C - c_g) * ((2 : ℕ) * C ^ 1 * (kB₀_k / h₀) + g)) * b) C := by
  simp_rw [charPolyQuarticApprox_apply]
  have hid := hasDerivAt_id C
  have hsub : HasDerivAt (fun C' : ℝ ↦ C' - c_g) 1 C := by
    simpa using hid.fun_sub (hasDerivAt_const C c_g)
  have hC2 : HasDerivAt (fun C' : ℝ ↦ C' ^ 2 - g * h₀) ((2 : ℕ) * C ^ 1) C := by
    simpa using (hasDerivAt_pow 2 C).fun_sub (hasDerivAt_const C (g * h₀))
  have hdC2 : HasDerivAt (fun C' : ℝ ↦ (C' - c_g) ^ 2 - g' * H)
      ((2 : ℕ) * (C - c_g) ^ 1) C := by
    simpa using (hsub.fun_pow 2).fun_sub (hasDerivAt_const C (g' * H))
  have ht1 := hC2.fun_mul hdC2
  have ht2 : HasDerivAt (fun C' : ℝ ↦ (g * h₀ + 2 * B₀ * C' + B₀ ^ 2) * (k ^ 2 * V_k / h₀) * H)
      (2 * B₀ * (k ^ 2 * V_k / h₀) * H) C := by
    have hlin : HasDerivAt (fun C' : ℝ ↦ g * h₀ + 2 * B₀ * C' + B₀ ^ 2) (2 * B₀) C := by
      simpa using (((hasDerivAt_const C (g * h₀)).fun_add (hid.const_mul (2 * B₀))).fun_add
        (hasDerivAt_const C (B₀ ^ 2)))
    simpa using (hlin.mul_const (k ^ 2 * V_k / h₀)).mul_const H
  have ht3 : HasDerivAt (fun C' : ℝ ↦ (C' + B₀) * kB₀_k * (k / h₀) * (C' - c_g) * H)
      ((kB₀_k * (k / h₀) * (C - c_g) + (C + B₀) * kB₀_k * (k / h₀)) * H) C := by
    have hadd : HasDerivAt (fun C' : ℝ ↦ C' + B₀) 1 C := by
      simpa using hid.add_const B₀
    have hmul := ((hadd.mul_const kB₀_k).mul_const (k / h₀)).fun_mul hsub
    convert hmul.mul_const H using 1
    ring
  have ht4 : HasDerivAt
      (fun C' : ℝ ↦ (C' - c_g) * ((C' ^ 2 - g * h₀) * (kB₀_k / h₀) + g * (C' - c_g)) * b)
      ((((C ^ 2 - g * h₀) * (kB₀_k / h₀) + g * (C - c_g)) +
        (C - c_g) * ((2 : ℕ) * C ^ 1 * (kB₀_k / h₀) + g)) * b) C := by
    have hinner := (hC2.mul_const (kB₀_k / h₀)).fun_add (hsub.const_mul g)
    have hmul := hsub.fun_mul hinner
    convert hmul.mul_const b using 1
    ring
  exact ((ht1.fun_sub ht2).fun_sub ht3).fun_sub ht4

/-- Exact linear-order `∂_C Δ = 0` derivation of `coalescingCharSpeed`: writing
`C = c_g + dC` and taking `g' = g'_crit` at the Benjamin–Feir threshold, the `C`-derivative of
`charPolyQuarticApprox` splits into its `(dC, H, b)`-linear part plus `O(dC^2, dC H, dC b)`
remainder, and the linear part vanishes iff `dC = chiRepaired * H + (1 / 2) * (kB₀_k / h₀) * b`.
-/
theorem coalescingCharSpeed_from_deriv
    {h₀ k g c_g B₀ kB₀_k ω₀'' H b dC : ℝ}
    (hh₀ : h₀ ≠ 0) (hsub : g * h₀ - c_g ^ 2 ≠ 0) :
    let g'_crit := (g * h₀ + 2 * B₀ * c_g + B₀ ^ 2) / (g * h₀ - c_g ^ 2) *
      (k ^ 2 * ω₀'' / h₀)
    let C := c_g + dC
    let dDelta := deriv (fun C' : ℝ ↦
      charPolyQuarticApprox C' h₀ k g c_g B₀ kB₀_k ω₀'' g'_crit H b) C
    let linPart := -2 * (g * h₀ - c_g ^ 2) * dC +
      (-2 * c_g * g'_crit - 2 * B₀ * (k ^ 2 * ω₀'' / h₀) -
        (c_g + B₀) * kB₀_k * (k / h₀)) * H +
      (g * h₀ - c_g ^ 2) * (kB₀_k / h₀) * b
    let rem := dC * (4 * dC ^ 2 + 6 * c_g * dC - 2 * g'_crit * H -
      2 * k * kB₀_k / h₀ * H - (4 * c_g * (kB₀_k / h₀) + 2 * g) * b - 3 * (kB₀_k / h₀) * b * dC)
    dDelta = linPart + rem ∧
      (linPart = 0 ↔
        C = coalescingCharSpeed c_g (chiRepaired h₀ k g c_g B₀ kB₀_k ω₀'') h₀ kB₀_k H b) := by
  dsimp only
  rw [(hasDerivAt_charPolyQuarticApprox (c_g + dC) h₀ k g c_g B₀ kB₀_k ω₀'' _ H b).deriv]
  refine ⟨by push_cast; ring, ?_⟩
  have hchi :
      (-2 * c_g * ((g * h₀ + 2 * B₀ * c_g + B₀ ^ 2) / (g * h₀ - c_g ^ 2) *
          (k ^ 2 * ω₀'' / h₀)) -
        2 * B₀ * (k ^ 2 * ω₀'' / h₀) - (c_g + B₀) * kB₀_k * (k / h₀)) =
      2 * (g * h₀ - c_g ^ 2) * chiRepaired h₀ k g c_g B₀ kB₀_k ω₀'' := by
    rw [chiRepaired_apply]; field_simp [hh₀, hsub]; ring
  rw [hchi, coalescingCharSpeed_apply]
  have hlin :
      -2 * (g * h₀ - c_g ^ 2) * dC +
          2 * (g * h₀ - c_g ^ 2) * chiRepaired h₀ k g c_g B₀ kB₀_k ω₀'' * H +
          (g * h₀ - c_g ^ 2) * (kB₀_k / h₀) * b =
        -2 * (g * h₀ - c_g ^ 2) *
          (dC - (chiRepaired h₀ k g c_g B₀ kB₀_k ω₀'' * H + (1 / 2 : ℝ) * (kB₀_k / h₀) * b)) := by
    ring
  rw [hlin, mul_eq_zero, or_iff_right_of_imp (fun h ↦ False.elim (hsub (by linarith)))]
  constructor <;> intro h <;> linarith

/-- Counterexample witnessing the missing factor `2` in the printed expression `chiPrinted` at
`line 1146` compared to `chiRepaired`. -/
theorem chi_tex_erratum :
    let h₀ : ℝ := 1; let k : ℝ := 1; let g : ℝ := 2; let c_g : ℝ := 1
    let B₀ : ℝ := 1; let kB₀_k : ℝ := 1; let ω₀'' : ℝ := -1
    chiPrinted h₀ k g c_g B₀ kB₀_k ω₀'' = 2 ∧
      chiRepaired h₀ k g c_g B₀ kB₀_k ω₀'' = 5 ∧
      chiPrinted h₀ k g c_g B₀ kB₀_k ω₀'' ≠ chiRepaired h₀ k g c_g B₀ kB₀_k ω₀'' := by
  dsimp only
  rw [chiPrinted_apply, chiRepaired_apply]
  norm_num

/-- Energy scaling erratum in `(\ref{C-kh-curve})` (`line 1136`): since
`H = E / ω₀ = (1 / 2) g a^2 / ω₀`, `χ * H = (1 / 2) * χ * g * a^2 / ω₀`, whereas line 1136 omits
the `1 / ω₀` factor and writes `(1 / 2) χ g a^2`. -/
theorem C_curve_energy_scale_tex_erratum :
    (∀ c_g χ h₀ kB₀_k g a ω₀ b : ℝ, ω₀ ≠ 0 →
      coalescingCharSpeed c_g χ h₀ kB₀_k (waveEnergyDensity g a / ω₀) b =
        c_g + (1 / 2 : ℝ) * χ * g * a ^ 2 / ω₀ + (1 / 2 : ℝ) * (kB₀_k / h₀) * b) ∧
      (let c_g : ℝ := 1; let χ : ℝ := 1; let h₀ : ℝ := 1; let kB₀_k : ℝ := 0
       let g : ℝ := 1; let a : ℝ := 1; let ω₀ : ℝ := 2; let b : ℝ := 0
       coalescingCharSpeed c_g χ h₀ kB₀_k (waveEnergyDensity g a / ω₀) b ≠
         c_g + (1 / 2 : ℝ) * χ * g * a ^ 2 + (1 / 2 : ℝ) * (kB₀_k / h₀) * b) := by
  refine ⟨fun c_g χ h₀ kB₀_k g a ω₀ b hω₀ ↦ ?_, ?_⟩
  · rw [coalescingCharSpeed_apply, waveEnergyDensity_apply]; field_simp [hω₀]
  · dsimp only
    rw [coalescingCharSpeed_apply, waveEnergyDensity_apply]
    norm_num

/-! ### 3. Nonlinear Continuation Curve in `(k h₀, a, b)` and `kh-a-diagram.pdf` -/

/-- Repaired mean-level slope `ξ` from the exact `H^1 b^1` discriminant coefficient of
`charMatrixFullDepth` (restoring the sign of the second term and removing the spurious `h₀` factor
in the first denominator of line 1150). -/
def xiRepaired (h₀ k g c_g B₀ kB₀_k ω₀'' ω₂_h0 : ℝ) : ℝ :=
  (k / (h₀ ^ 2 * (g * h₀ - c_g ^ 2) * ω₂_h0)) *
    ((c_g + B₀) * kB₀_k ^ 2 / (2 * ω₀'') -
      k * (B₀ * c_g + g * h₀) / (g * h₀ - c_g ^ 2) *
        ((B₀ * c_g + g * h₀) - (B₀ + c_g) * kB₀_k))

theorem xiRepaired_def :
    xiRepaired = fun h₀ k g c_g B₀ kB₀_k ω₀'' ω₂_h0 ↦
      (k / (h₀ ^ 2 * (g * h₀ - c_g ^ 2) * ω₂_h0)) *
        ((c_g + B₀) * kB₀_k ^ 2 / (2 * ω₀'') -
          k * (B₀ * c_g + g * h₀) / (g * h₀ - c_g ^ 2) *
            ((B₀ * c_g + g * h₀) - (B₀ + c_g) * kB₀_k)) := by
  funext h₀ k g c_g B₀ kB₀_k ω₀'' ω₂_h0; exact xiRepaired.eq_1 ..

@[simp] theorem xiRepaired_apply (h₀ k g c_g B₀ kB₀_k ω₀'' ω₂_h0 : ℝ) :
    xiRepaired h₀ k g c_g B₀ kB₀_k ω₀'' ω₂_h0 =
      (k / (h₀ ^ 2 * (g * h₀ - c_g ^ 2) * ω₂_h0)) *
        ((c_g + B₀) * kB₀_k ^ 2 / (2 * ω₀'') -
          k * (B₀ * c_g + g * h₀) / (g * h₀ - c_g ^ 2) *
            ((B₀ * c_g + g * h₀) - (B₀ + c_g) * kB₀_k)) :=
  xiRepaired.eq_1 ..

/-- Verbatim printed mean-level slope `ξ` at `line 1150`. -/
def xiPrinted (h₀ k g c_g B₀ kB₀_k ω₀'' ω₂_h0 : ℝ) : ℝ :=
  (k / (h₀ ^ 2 * (g * h₀ - c_g ^ 2) * ω₂_h0)) *
    ((c_g + B₀) * kB₀_k ^ 2 / (2 * h₀ * ω₀'') +
      k * (B₀ * c_g + g * h₀) / (g * h₀ - c_g ^ 2) *
        ((B₀ * c_g + g * h₀) - (B₀ + c_g) * kB₀_k))

theorem xiPrinted_def :
    xiPrinted = fun h₀ k g c_g B₀ kB₀_k ω₀'' ω₂_h0 ↦
      (k / (h₀ ^ 2 * (g * h₀ - c_g ^ 2) * ω₂_h0)) *
        ((c_g + B₀) * kB₀_k ^ 2 / (2 * h₀ * ω₀'') +
          k * (B₀ * c_g + g * h₀) / (g * h₀ - c_g ^ 2) *
            ((B₀ * c_g + g * h₀) - (B₀ + c_g) * kB₀_k)) := by
  funext h₀ k g c_g B₀ kB₀_k ω₀'' ω₂_h0; exact xiPrinted.eq_1 ..

@[simp] theorem xiPrinted_apply (h₀ k g c_g B₀ kB₀_k ω₀'' ω₂_h0 : ℝ) :
    xiPrinted h₀ k g c_g B₀ kB₀_k ω₀'' ω₂_h0 =
      (k / (h₀ ^ 2 * (g * h₀ - c_g ^ 2) * ω₂_h0)) *
        ((c_g + B₀) * kB₀_k ^ 2 / (2 * h₀ * ω₀'') +
          k * (B₀ * c_g + g * h₀) / (g * h₀ - c_g ^ 2) *
            ((B₀ * c_g + g * h₀) - (B₀ + c_g) * kB₀_k)) :=
  xiPrinted.eq_1 ..

/-- Counterexample witnessing `xiPrinted ≠ xiRepaired` (`line 1150`). -/
theorem xi_tex_erratum :
    let h₀ : ℝ := 2; let k : ℝ := 1; let g : ℝ := 1; let c_g : ℝ := 1
    let B₀ : ℝ := 1; let kB₀_k : ℝ := 1; let ω₀'' : ℝ := -1; let ω₂_h0 : ℝ := 1
    xiPrinted h₀ k g c_g B₀ kB₀_k ω₀'' ω₂_h0 = 5 / 8 ∧
      xiRepaired h₀ k g c_g B₀ kB₀_k ω₀'' ω₂_h0 = -1 ∧
      xiPrinted h₀ k g c_g B₀ kB₀_k ω₀'' ω₂_h0 ≠ xiRepaired h₀ k g c_g B₀ kB₀_k ω₀'' ω₂_h0 := by
  dsimp only
  rw [xiPrinted_apply, xiRepaired_apply]
  norm_num

/-- Rectified finite-amplitude continuation curve in `(k h₀, a, b)` including the higher-order
Stokes frequency correction `ω₄_eff` (`line 1158` and Figure `\ref{fig_kh-a-diagram}`). -/
def kh0RectifiedCurve (kh₀_crit ω₄_eff χ ω₀'' ω₂_k g h₀ ξ b a : ℝ) : ℝ :=
  kh₀_crit - (1 / 2 : ℝ) * (ω₄_eff + χ ^ 2 / ω₀'') * (g * h₀ * a ^ 2 / ω₂_k) + ξ * b

theorem kh0RectifiedCurve_def :
    kh0RectifiedCurve = fun kh₀_crit ω₄_eff χ ω₀'' ω₂_k g h₀ ξ b a ↦
      kh₀_crit - (1 / 2 : ℝ) * (ω₄_eff + χ ^ 2 / ω₀'') * (g * h₀ * a ^ 2 / ω₂_k) + ξ * b := by
  funext kh₀_crit ω₄_eff χ ω₀'' ω₂_k g h₀ ξ b a; exact kh0RectifiedCurve.eq_1 ..

@[simp] theorem kh0RectifiedCurve_apply (kh₀_crit ω₄_eff χ ω₀'' ω₂_k g h₀ ξ b a : ℝ) :
    kh0RectifiedCurve kh₀_crit ω₄_eff χ ω₀'' ω₂_k g h₀ ξ b a =
      kh₀_crit - (1 / 2 : ℝ) * (ω₄_eff + χ ^ 2 / ω₀'') * (g * h₀ * a ^ 2 / ω₂_k) + ξ * b :=
  kh0RectifiedCurve.eq_1 ..

/-- At zero wave amplitude `a = 0` and zero mean level `b = 0`, `kh0RectifiedCurve` reduces to
`kh₀_crit` (`1.363`). -/
theorem kh0_curve_at_zero (kh₀_crit ω₄_eff χ ω₀'' ω₂_k g h₀ ξ : ℝ) :
    kh0RectifiedCurve kh₀_crit ω₄_eff χ ω₀'' ω₂_k g h₀ ξ 0 0 = kh₀_crit := by
  rw [kh0RectifiedCurve_apply]; ring

/-- Missing amplitude factor erratum at `line 1141`: omitting `g h₀ a^2` produces a constant
offset `kh₀_crit - χ^2 / (2 ω₀'' ω₂_k)` that fails to pass through `(kh₀_crit, 0)` at `a = 0,
b = 0`. -/
theorem kh0_curve_missing_amp_tex_erratum :
    let kh₀_crit : ℝ := 1363 / 1000; let χ : ℝ := 1; let ω₀'' : ℝ := -1
    let ω₂_k : ℝ := 1; let g : ℝ := 1; let h₀ : ℝ := 1; let ξ : ℝ := 1
    let printedUnadj : ℝ := kh₀_crit - χ ^ 2 / (2 * ω₀'' * ω₂_k) + ξ * 0
    printedUnadj = 1863 / 1000 ∧
      kh0RectifiedCurve kh₀_crit 0 χ ω₀'' ω₂_k g h₀ ξ 0 0 = kh₀_crit ∧
      printedUnadj ≠ kh0RectifiedCurve kh₀_crit 0 χ ω₀'' ω₂_k g h₀ ξ 0 0 := by
  dsimp only
  rw [kh0_curve_at_zero]
  norm_num

/-- Unadjusted leading-order continuation curve (`ω₄_eff = 0`) with `ω₀'' < 0`, `0 < ω₂_k`,
`χ ≠ 0`, `0 < g`, `0 < h₀`, and `b = 0` strictly increases with wave amplitude `a ≥ 0`
(`lines 1152–1153`). -/
theorem kh0_unadjusted_increases_with_amp
    {kh₀_crit χ ω₀'' ω₂_k g h₀ ξ a₁ a₂ : ℝ}
    (hω₀'' : ω₀'' < 0) (hω₂_k : 0 < ω₂_k) (hχ : χ ≠ 0) (hg : 0 < g) (hh₀ : 0 < h₀)
    (ha₁ : 0 ≤ a₁) (ha : a₁ < a₂) :
    kh0RectifiedCurve kh₀_crit 0 χ ω₀'' ω₂_k g h₀ ξ 0 a₁ <
      kh0RectifiedCurve kh₀_crit 0 χ ω₀'' ω₂_k g h₀ ξ 0 a₂ := by
  rw [kh0RectifiedCurve_apply, kh0RectifiedCurve_apply]
  have hχ2 : 0 < χ ^ 2 := sq_pos_of_ne_zero hχ
  have hfac : 0 < (1 / 2 : ℝ) * (-(χ ^ 2 / ω₀'')) * (g * h₀ / ω₂_k) := by
    have hneg : 0 < -(χ ^ 2 / ω₀'') := neg_pos.mpr (div_neg_of_pos_of_neg hχ2 hω₀'')
    positivity
  have hsq : a₁ ^ 2 < a₂ ^ 2 := sq_lt_sq' (by linarith) ha
  have hdiff :
      (kh₀_crit - (1 / 2 : ℝ) * (0 + χ ^ 2 / ω₀'') * (g * h₀ * a₂ ^ 2 / ω₂_k) + ξ * 0) -
        (kh₀_crit - (1 / 2 : ℝ) * (0 + χ ^ 2 / ω₀'') * (g * h₀ * a₁ ^ 2 / ω₂_k) + ξ * 0) =
      (1 / 2 : ℝ) * (-(χ ^ 2 / ω₀'')) * (g * h₀ / ω₂_k) * (a₂ ^ 2 - a₁ ^ 2) := by
    ring
  linarith [mul_pos hfac (sub_pos.mpr hsq)]

/-- Rectified continuation curve (`Figure \ref{fig_kh-a-diagram}` / `kh-a-diagram.pdf`,
`lines 1153–1161`): for `ω₀'' < 0`, `0 < ω₂_k`, `ω₄_eff > -χ^2 / ω₀''`, `0 < g`, `0 < h₀`, and
`b = 0`, `0 < ω₄_eff` and `kh0RectifiedCurve` strictly decreases below `kh₀_crit` as wave
amplitude `a ≥ 0` increases. -/
theorem kh0_rectified_decreases_with_amp
    {kh₀_crit ω₄_eff χ ω₀'' ω₂_k g h₀ ξ a₁ a₂ : ℝ}
    (hω₀'' : ω₀'' < 0) (hω₂_k : 0 < ω₂_k) (hω₄ : -χ ^ 2 / ω₀'' < ω₄_eff)
    (hg : 0 < g) (hh₀ : 0 < h₀) (ha₁ : 0 ≤ a₁) (ha : a₁ < a₂) :
    0 < ω₄_eff ∧
      kh0RectifiedCurve kh₀_crit ω₄_eff χ ω₀'' ω₂_k g h₀ ξ 0 a₂ <
        kh0RectifiedCurve kh₀_crit ω₄_eff χ ω₀'' ω₂_k g h₀ ξ 0 a₁ ∧
      kh0RectifiedCurve kh₀_crit ω₄_eff χ ω₀'' ω₂_k g h₀ ξ 0 a₁ ≤ kh₀_crit := by
  have hnonneg : 0 ≤ -χ ^ 2 / ω₀'' := by
    rw [neg_div]; exact neg_nonneg.mpr (div_nonpos_of_nonneg_of_nonpos (sq_nonneg χ) hω₀''.le)
  have hω₄_pos : 0 < ω₄_eff := hnonneg.trans_lt hω₄
  have hsum : 0 < ω₄_eff + χ ^ 2 / ω₀'' := by
    have : -χ ^ 2 / ω₀'' = -(χ ^ 2 / ω₀'') := neg_div _ _
    linarith
  have hfac : 0 < (1 / 2 : ℝ) * (ω₄_eff + χ ^ 2 / ω₀'') * (g * h₀ / ω₂_k) := by positivity
  have hsq : a₁ ^ 2 < a₂ ^ 2 := sq_lt_sq' (by linarith) ha
  rw [kh0RectifiedCurve_apply, kh0RectifiedCurve_apply]
  have hdiff :
      (kh₀_crit - (1 / 2 : ℝ) * (ω₄_eff + χ ^ 2 / ω₀'') * (g * h₀ * a₁ ^ 2 / ω₂_k) + ξ * 0) -
        (kh₀_crit - (1 / 2 : ℝ) * (ω₄_eff + χ ^ 2 / ω₀'') * (g * h₀ * a₂ ^ 2 / ω₂_k) + ξ * 0) =
      (1 / 2 : ℝ) * (ω₄_eff + χ ^ 2 / ω₀'') * (g * h₀ / ω₂_k) * (a₂ ^ 2 - a₁ ^ 2) := by
    ring
  have hzero :
      kh₀_crit - (1 / 2 : ℝ) * (ω₄_eff + χ ^ 2 / ω₀'') * (g * h₀ * a₁ ^ 2 / ω₂_k) + ξ * 0 ≤
        kh₀_crit := by
    have hnn : 0 ≤ (1 / 2 : ℝ) * (ω₄_eff + χ ^ 2 / ω₀'') * (g * h₀ / ω₂_k) * a₁ ^ 2 := by
      positivity
    linarith [show (1 / 2 : ℝ) * (ω₄_eff + χ ^ 2 / ω₀'') * (g * h₀ * a₁ ^ 2 / ω₂_k) =
      (1 / 2 : ℝ) * (ω₄_eff + χ ^ 2 / ω₀'') * (g * h₀ / ω₂_k) * a₁ ^ 2 by ring]
  exact ⟨hω₄_pos, by linarith [mul_pos hfac (sub_pos.mpr hsq)], hzero⟩

/-- Exact discriminant expansion of `charMatrixFullDepth` around `C = c_g + dC` and
`g' = g'_crit + δΥ²` (`δΥ² = ω₀'' * (ω₂_k * δk + ω₂_h0 * b)`): computes the exact `dC^0`, `dC^1`,
and `dC^2` coefficients `(D_c, B_c, A_c)` of `(charMatrixFullDepth 0 ... - (c_g + dC) • 1).det`,
identifies the `H * δΥ²`, `H^2`, and `H * b` discriminant coefficients `(c_HdUps, c_H2, c_Hb)` of
`B_c^2 - 4 A_c D_c` in terms of `chiRepaired` and `xiRepaired` (with explicit cubic-order
remainder), and connects vanishing of `c_HdUps * H * δΥ² + c_H2 * H^2 + c_Hb * H * b = 0`
(`H ≠ 0`) to `δ(k h₀) = h₀ * δk`. -/
theorem coalescing_discriminant_to_kh0_curve
    {h₀ k g c_g B₀ kB₀_k ω₀'' ω₂_k ω₂_h0 H b δk dC : ℝ}
    (hh₀ : h₀ ≠ 0) (hω₀'' : ω₀'' ≠ 0) (hω₂_k : ω₂_k ≠ 0) (hω₂_h0 : ω₂_h0 ≠ 0)
    (hsub : g * h₀ - c_g ^ 2 ≠ 0) :
    let g'_crit := (g * h₀ + 2 * B₀ * c_g + B₀ ^ 2) / (g * h₀ - c_g ^ 2) *
      (k ^ 2 * ω₀'' / h₀)
    let δΥSq := ω₀'' * (ω₂_k * δk + ω₂_h0 * b)
    let g' := g'_crit + δΥSq
    let χ := chiRepaired h₀ k g c_g B₀ kB₀_k ω₀''
    let ξ := xiRepaired h₀ k g c_g B₀ kB₀_k ω₀'' ω₂_h0
    let D_c := (g * h₀ - c_g ^ 2) * δΥSq * H +
      (k ^ 2 * ω₀'' * (B₀ * c_g + g * h₀) ^ 2 / (h₀ ^ 2 * (g * h₀ - c_g ^ 2)) +
        g * δΥSq) * H * b
    let B_lin := (g * h₀ - c_g ^ 2) * (2 * χ * H + (kB₀_k / h₀) * b)
    let B_hi := -2 * c_g * δΥSq * H + (g * kB₀_k / h₀) * b ^ 2 -
      (B₀ * k * kB₀_k / h₀ ^ 2) * H * b
    let B_c := B_lin + B_hi
    let A_0 := -(g * h₀ - c_g ^ 2)
    let A_hi := -g' * H - (k * kB₀_k / h₀) * H - (2 * c_g * (kB₀_k / h₀) + g) * b
    let A_c := A_0 + A_hi
    let C_3 := 2 * c_g - (kB₀_k / h₀) * b
    let c_HdUps := 4 * (g * h₀ - c_g ^ 2) ^ 2
    let c_H2 := 4 * (g * h₀ - c_g ^ 2) ^ 2 * χ ^ 2
    let c_Hb := -4 * (g * h₀ - c_g ^ 2) ^ 2 * ω₀'' * ω₂_h0 * ξ
    let discRem := 2 * B_lin * B_hi + B_hi ^ 2 - 4 * A_hi * D_c +
      4 * (g * h₀ - c_g ^ 2) * g * δΥSq * H * b
    (charMatrixFullDepth 0 h₀ k g c_g B₀ kB₀_k ω₀'' g' H b -
        (c_g + dC) • (1 : Matrix (Fin 4) (Fin 4) ℝ)).det =
      D_c + B_c * dC + A_c * dC ^ 2 + C_3 * dC ^ 3 + dC ^ 4 ∧
    B_c ^ 2 - 4 * A_c * D_c =
      c_HdUps * H * δΥSq + c_H2 * H ^ 2 + c_Hb * H * b +
        (g * h₀ - c_g ^ 2) ^ 2 * (kB₀_k / h₀) ^ 2 * b ^ 2 + discRem ∧
    (H ≠ 0 →
      (c_HdUps * H * δΥSq + c_H2 * H ^ 2 + c_Hb * H * b = 0 ↔
        h₀ * δk = -(χ ^ 2 * h₀ * H) / (ω₀'' * ω₂_k) +
          (ξ - 1) * (h₀ * ω₂_h0 / ω₂_k) * b)) := by
  dsimp only
  set g'_crit := (g * h₀ + 2 * B₀ * c_g + B₀ ^ 2) / (g * h₀ - c_g ^ 2) *
    (k ^ 2 * ω₀'' / h₀)
  set δΥSq := ω₀'' * (ω₂_k * δk + ω₂_h0 * b)
  set g' := g'_crit + δΥSq
  set χ := chiRepaired h₀ k g c_g B₀ kB₀_k ω₀''
  set ξ := xiRepaired h₀ k g c_g B₀ kB₀_k ω₀'' ω₂_h0
  set D_c := (g * h₀ - c_g ^ 2) * δΥSq * H +
    (k ^ 2 * ω₀'' * (B₀ * c_g + g * h₀) ^ 2 / (h₀ ^ 2 * (g * h₀ - c_g ^ 2)) +
      g * δΥSq) * H * b
  set B_lin := (g * h₀ - c_g ^ 2) * (2 * χ * H + (kB₀_k / h₀) * b)
  set B_hi := -2 * c_g * δΥSq * H + (g * kB₀_k / h₀) * b ^ 2 -
    (B₀ * k * kB₀_k / h₀ ^ 2) * H * b
  set B_c := B_lin + B_hi
  set A_0 := -(g * h₀ - c_g ^ 2)
  set A_hi := -g' * H - (k * kB₀_k / h₀) * H - (2 * c_g * (kB₀_k / h₀) + g) * b
  set A_c := A_0 + A_hi
  set C_3 := 2 * c_g - (kB₀_k / h₀) * b
  set c_HdUps := 4 * (g * h₀ - c_g ^ 2) ^ 2
  set c_H2 := 4 * (g * h₀ - c_g ^ 2) ^ 2 * χ ^ 2
  set c_Hb := -4 * (g * h₀ - c_g ^ 2) ^ 2 * ω₀'' * ω₂_h0 * ξ
  refine ⟨?_, ?_, ?_⟩
  · rw [charMatrixFullDepth_det_eq hh₀ hω₀'', charPolyQuarticApprox_apply]
    simp only [D_c, B_c, B_lin, B_hi, A_c, A_0, A_hi, C_3, χ, chiRepaired_apply, g', g'_crit,
      δΥSq]
    field_simp [hh₀, hsub]
    ring
  · simp only [B_c, B_lin, A_c, A_0, D_c, c_HdUps, c_H2, c_Hb, χ, chiRepaired_apply, ξ,
      xiRepaired_apply]
    field_simp [hh₀, hω₀'', hω₂_h0, hsub]
    ring
  · intro hH
    have hid :
        c_HdUps * H * δΥSq + c_H2 * H ^ 2 + c_Hb * H * b =
          4 * (g * h₀ - c_g ^ 2) ^ 2 * H * ω₀'' * ω₂_k / h₀ *
            (h₀ * δk - (-(χ ^ 2 * h₀ * H) / (ω₀'' * ω₂_k) +
              (ξ - 1) * (h₀ * ω₂_h0 / ω₂_k) * b)) := by
      simp only [c_HdUps, c_H2, c_Hb, δΥSq]
      field_simp [hh₀, hω₀'', hω₂_k]
      ring
    have hfac : 4 * (g * h₀ - c_g ^ 2) ^ 2 * H * ω₀'' * ω₂_k / h₀ ≠ 0 := by
      have hsq : (g * h₀ - c_g ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 hsub
      exact div_ne_zero
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hsq) hH) hω₀'') hω₂_k)
        hh₀
    rw [hid, mul_eq_zero, or_iff_right_of_imp (fun h ↦ False.elim (hfac h)), sub_eq_zero]

/-! ### 4. Two-Way Boussinesq and Modified Remodulation Equations (Section 8) -/

/-- Two-way Boussinesq modulation equation `μ U_{TT} + κ U U_X + K U_{XXXX} = 0`
(`(\ref{two-way-bouss})`, lines 1188–1190), with `C^4`/`C^2` regularity guards. -/
def twoWayBoussinesqEqn (μ κ K : ℝ) (U : ℝ → ℝ → ℝ) (X T : ℝ) : Prop :=
  ContDiffAt ℝ (4 : ℕ) (fun ξ ↦ U ξ T) X ∧
    ContDiffAt ℝ (2 : ℕ) (fun τ ↦ U X τ) T ∧
    μ * (deriv^[2] (fun τ ↦ U X τ)) T + κ * U X T * deriv (fun ξ ↦ U ξ T) X +
      K * (deriv^[4] (fun ξ ↦ U ξ T)) X = 0

theorem twoWayBoussinesqEqn_def :
    twoWayBoussinesqEqn = fun μ κ K U X T ↦
      ContDiffAt ℝ (4 : ℕ) (fun ξ ↦ U ξ T) X ∧
        ContDiffAt ℝ (2 : ℕ) (fun τ ↦ U X τ) T ∧
        μ * (deriv^[2] (fun τ ↦ U X τ)) T + κ * U X T * deriv (fun ξ ↦ U ξ T) X +
          K * (deriv^[4] (fun ξ ↦ U ξ T)) X = 0 := by
  funext μ κ K U X T; exact twoWayBoussinesqEqn.eq_1 ..

theorem twoWayBoussinesqEqn_iff (μ κ K : ℝ) (U : ℝ → ℝ → ℝ) (X T : ℝ) :
    twoWayBoussinesqEqn μ κ K U X T ↔
      ContDiffAt ℝ (4 : ℕ) (fun ξ ↦ U ξ T) X ∧
        ContDiffAt ℝ (2 : ℕ) (fun τ ↦ U X τ) T ∧
        μ * (deriv^[2] (fun τ ↦ U X τ)) T + κ * U X T * deriv (fun ξ ↦ U ξ T) X +
          K * (deriv^[4] (fun ξ ↦ U ξ T)) X = 0 :=
  iff_of_eq (twoWayBoussinesqEqn.eq_1 ..)

/-- Higher-order modified two-way Boussinesq equation
`μ U_{TT} + α₁ (U^3)_{XX} + α₂ (2 U U_T + U_X ∂_X^{-1} U_T) + K U_{XXXX} = 0` (`line 1203`)
together with `W` differentiable in `X`, `U` `C^4` in `X` and `C^2` in `T`, and `W_X = U_T`. -/
def modifiedTwoWayBoussinesqEqn (μ α₁ α₂ K : ℝ) (U W : ℝ → ℝ → ℝ) (X T : ℝ) : Prop :=
  DifferentiableAt ℝ (fun ξ ↦ W ξ T) X ∧
    ContDiffAt ℝ (4 : ℕ) (fun ξ ↦ U ξ T) X ∧
    ContDiffAt ℝ (2 : ℕ) (fun τ ↦ U X τ) T ∧
    deriv (fun ξ ↦ W ξ T) X = deriv (fun τ ↦ U X τ) T ∧
      μ * (deriv^[2] (fun τ ↦ U X τ)) T +
        α₁ * (deriv^[2] (fun ξ ↦ U ξ T ^ 3)) X +
        α₂ * (2 * U X T * deriv (fun τ ↦ U X τ) T + deriv (fun ξ ↦ U ξ T) X * W X T) +
        K * (deriv^[4] (fun ξ ↦ U ξ T)) X = 0

theorem modifiedTwoWayBoussinesqEqn_def :
    modifiedTwoWayBoussinesqEqn = fun μ α₁ α₂ K U W X T ↦
      DifferentiableAt ℝ (fun ξ ↦ W ξ T) X ∧
        ContDiffAt ℝ (4 : ℕ) (fun ξ ↦ U ξ T) X ∧
        ContDiffAt ℝ (2 : ℕ) (fun τ ↦ U X τ) T ∧
        deriv (fun ξ ↦ W ξ T) X = deriv (fun τ ↦ U X τ) T ∧
          μ * (deriv^[2] (fun τ ↦ U X τ)) T +
            α₁ * (deriv^[2] (fun ξ ↦ U ξ T ^ 3)) X +
            α₂ * (2 * U X T * deriv (fun τ ↦ U X τ) T + deriv (fun ξ ↦ U ξ T) X * W X T) +
            K * (deriv^[4] (fun ξ ↦ U ξ T)) X = 0 := by
  funext μ α₁ α₂ K U W X T; exact modifiedTwoWayBoussinesqEqn.eq_1 ..

theorem modifiedTwoWayBoussinesqEqn_iff (μ α₁ α₂ K : ℝ) (U W : ℝ → ℝ → ℝ)
    (X T : ℝ) :
    modifiedTwoWayBoussinesqEqn μ α₁ α₂ K U W X T ↔
      DifferentiableAt ℝ (fun ξ ↦ W ξ T) X ∧
        ContDiffAt ℝ (4 : ℕ) (fun ξ ↦ U ξ T) X ∧
        ContDiffAt ℝ (2 : ℕ) (fun τ ↦ U X τ) T ∧
        deriv (fun ξ ↦ W ξ T) X = deriv (fun τ ↦ U X τ) T ∧
          μ * (deriv^[2] (fun τ ↦ U X τ)) T +
            α₁ * (deriv^[2] (fun ξ ↦ U ξ T ^ 3)) X +
            α₂ * (2 * U X T * deriv (fun τ ↦ U X τ) T + deriv (fun ξ ↦ U ξ T) X * W X T) +
            K * (deriv^[4] (fun ξ ↦ U ξ T)) X = 0 :=
  iff_of_eq (modifiedTwoWayBoussinesqEqn.eq_1 ..)

private theorem iterate_deriv_comp_const_mul {f : ℝ → ℝ} :
    ∀ (n : ℕ), ContDiff ℝ n f → ∀ c x : ℝ,
      (deriv^[n] (fun y ↦ f (c * y))) x = c ^ n * (deriv^[n] f) (c * x)
  | 0, _, _, _ => by simp
  | n + 1, hf, c, x => by
    have hprev : (fun y ↦ (deriv^[n] (fun z ↦ f (c * z))) y) =
        fun y ↦ c ^ n * (deriv^[n] f) (c * y) :=
      funext (iterate_deriv_comp_const_mul n (hf.of_le (by exact_mod_cast Nat.le_succ n)) c)
    rw [Function.iterate_succ_apply']
    change deriv (fun y ↦ (deriv^[n] (fun z ↦ f (c * z))) y) x =
      c ^ (n + 1) * (deriv^[n + 1] f) (c * x)
    rw [hprev]
    have hcd : ContDiff ℝ (1 + n : ℕ) f := by
      simpa only [Nat.add_comm] using hf
    have hdiff : DifferentiableAt ℝ (deriv^[n] f) (c * x) :=
      ((hcd.iterate_deriv' 1 n).differentiable (by norm_num)) (c * x)
    have hlin : HasDerivAt (fun y : ℝ ↦ c * y) c x := by
      simpa using (hasDerivAt_id x).const_mul c
    have hcomp : HasDerivAt (fun y ↦ c ^ n * (deriv^[n] f) (c * y))
        (c ^ n * (deriv (deriv^[n] f) (c * x) * c)) x :=
      (hdiff.hasDerivAt.comp x hlin).const_mul (c ^ n)
    rw [hcomp.deriv, Function.iterate_succ_apply']
    ring

/-- Slow-scale chain rule (`line 1193`): for `X = ε x` and `T = ε^2 t`, differentiating
`u(x, t) = U(ε x, ε^2 t)` scales `∂_x` by `ε`, `∂_t` by `ε^2`, `∂_t^2` by `ε^4`, and
`∂_x^4` by `ε^4`. -/
theorem slowScale_chain_rule {U : ℝ → ℝ → ℝ} {ε x t : ℝ}
    (hX : ContDiff ℝ (4 : ℕ) (fun ξ ↦ U ξ (ε ^ 2 * t)))
    (hT : ContDiff ℝ (2 : ℕ) (fun τ ↦ U (ε * x) τ)) :
    let u : ℝ → ℝ → ℝ := fun x' t' ↦ U (ε * x') (ε ^ 2 * t')
    deriv (fun ξ ↦ u ξ t) x = ε * deriv (fun ξ ↦ U ξ (ε ^ 2 * t)) (ε * x) ∧
      deriv (fun τ ↦ u x τ) t = ε ^ 2 * deriv (fun τ ↦ U (ε * x) τ) (ε ^ 2 * t) ∧
      (deriv^[2] (fun τ ↦ u x τ)) t =
        ε ^ 4 * (deriv^[2] (fun τ ↦ U (ε * x) τ)) (ε ^ 2 * t) ∧
      (deriv^[4] (fun ξ ↦ u ξ t)) x =
        ε ^ 4 * (deriv^[4] (fun ξ ↦ U ξ (ε ^ 2 * t))) (ε * x) := by
  have hx1 := iterate_deriv_comp_const_mul 1 (hX.of_le (by norm_num)) ε x
  have hx4 := iterate_deriv_comp_const_mul 4 hX ε x
  have ht1 := iterate_deriv_comp_const_mul 1 (hT.of_le (by norm_num)) (ε ^ 2) t
  have ht2 := iterate_deriv_comp_const_mul 2 hT (ε ^ 2) t
  simp only [Function.iterate_one, pow_one] at hx1 ht1
  refine ⟨hx1, ht1, ?_, hx4⟩
  rw [ht2]
  ring

private theorem deriv_poly_fourth (c x : ℝ) :
    deriv (fun ξ : ℝ ↦ ξ ^ 4 + c) x = 4 * x ^ 3 ∧
      (deriv^[2] (fun ξ : ℝ ↦ ξ ^ 4 + c)) x = 12 * x ^ 2 ∧
      (deriv^[4] (fun ξ : ℝ ↦ ξ ^ 4 + c)) x = 24 ∧
      (deriv^[2] (fun ξ : ℝ ↦ (ξ ^ 4 + c) ^ 3)) x =
        6 * (x ^ 4 + c) * (4 * x ^ 3) ^ 2 + 3 * (x ^ 4 + c) ^ 2 * (12 * x ^ 2) := by
  have hd1 : ∀ ξ : ℝ, deriv (fun s : ℝ ↦ s ^ 4 + c) ξ = 4 * ξ ^ 3 := fun ξ ↦ by
    have h : HasDerivAt (fun s : ℝ ↦ s ^ 4 + c) ((4 : ℕ) * ξ ^ 3 + 0) ξ :=
      (hasDerivAt_pow 4 ξ).add (hasDerivAt_const ξ c)
    rw [h.deriv]; push_cast; ring
  have hd2 : ∀ ξ : ℝ, (deriv^[2] (fun s : ℝ ↦ s ^ 4 + c)) ξ = 12 * ξ ^ 2 := fun ξ ↦ by
    rw [Function.iterate_succ_apply', Function.iterate_one, funext hd1]
    have h : HasDerivAt (fun s : ℝ ↦ 4 * s ^ 3) (4 * ((3 : ℕ) * ξ ^ 2)) ξ :=
      (hasDerivAt_pow 3 ξ).const_mul 4
    rw [h.deriv]; push_cast; ring
  have hd3 : ∀ ξ : ℝ, (deriv^[3] (fun s : ℝ ↦ s ^ 4 + c)) ξ = 24 * ξ := fun ξ ↦ by
    rw [Function.iterate_succ_apply', funext hd2]
    have h : HasDerivAt (fun s : ℝ ↦ 12 * s ^ 2) (12 * ((2 : ℕ) * ξ ^ 1)) ξ :=
      (hasDerivAt_pow 2 ξ).const_mul 12
    rw [h.deriv]; push_cast; ring
  have hd4 : (deriv^[4] (fun s : ℝ ↦ s ^ 4 + c)) x = 24 := by
    rw [Function.iterate_succ_apply', funext hd3]
    have h : HasDerivAt (fun s : ℝ ↦ 24 * s) 24 x := by
      simpa using (hasDerivAt_id x).const_mul 24
    exact h.deriv
  have hd3_1 : ∀ ξ : ℝ, deriv (fun s : ℝ ↦ (s ^ 4 + c) ^ 3) ξ =
      3 * (ξ ^ 4 + c) ^ 2 * (4 * ξ ^ 3) := fun ξ ↦ by
    have hf : HasDerivAt (fun s : ℝ ↦ s ^ 4 + c) ((4 : ℕ) * ξ ^ 3 + 0) ξ :=
      (hasDerivAt_pow 4 ξ).add (hasDerivAt_const ξ c)
    have h : HasDerivAt (fun s : ℝ ↦ (s ^ 4 + c) ^ 3)
        ((3 : ℕ) * (ξ ^ 4 + c) ^ 2 * ((4 : ℕ) * ξ ^ 3 + 0)) ξ := hf.fun_pow 3
    rw [h.deriv]; push_cast; ring
  have hd3_2 : (deriv^[2] (fun s : ℝ ↦ (s ^ 4 + c) ^ 3)) x =
      6 * (x ^ 4 + c) * (4 * x ^ 3) ^ 2 + 3 * (x ^ 4 + c) ^ 2 * (12 * x ^ 2) := by
    rw [Function.iterate_succ_apply', Function.iterate_one, funext hd3_1]
    have ha : HasDerivAt (fun s : ℝ ↦ 3 * (s ^ 4 + c) ^ 2)
        (3 * ((2 : ℕ) * (x ^ 4 + c) ^ 1 * ((4 : ℕ) * x ^ 3 + 0))) x :=
      (((hasDerivAt_pow 4 x).add (hasDerivAt_const x c)).fun_pow 2).const_mul 3
    have hb : HasDerivAt (fun s : ℝ ↦ 4 * s ^ 3) (4 * ((3 : ℕ) * x ^ 2)) x :=
      (hasDerivAt_pow 3 x).const_mul 4
    rw [(ha.fun_mul hb).deriv]; push_cast; ring
  exact ⟨hd1 x, hd2 x, hd4, hd3_2⟩

private theorem deriv_poly_quad (c t : ℝ) :
    deriv (fun τ : ℝ ↦ c + τ ^ 2) t = 2 * t ∧
      (deriv^[2] (fun τ : ℝ ↦ c + τ ^ 2)) t = 2 := by
  have hd1 : ∀ τ : ℝ, deriv (fun s : ℝ ↦ c + s ^ 2) τ = 2 * τ := fun τ ↦ by
    have h : HasDerivAt (fun s : ℝ ↦ c + s ^ 2) (0 + (2 : ℕ) * τ ^ 1) τ :=
      (hasDerivAt_const τ c).add (hasDerivAt_pow 2 τ)
    rw [h.deriv]; push_cast; ring
  have hd2 : (deriv^[2] (fun s : ℝ ↦ c + s ^ 2)) t = 2 := by
    rw [Function.iterate_succ_apply', Function.iterate_one, funext hd1]
    have h : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by
      simpa using (hasDerivAt_id t).const_mul 2
    exact h.deriv
  exact ⟨hd1 t, hd2⟩

/-- Non-vacuity witness for Section 7 (`kh0RectifiedCurve` decreasing below `kh₀_crit = 1.363`)
and Section 8 (`twoWayBoussinesqEqn` and `modifiedTwoWayBoussinesqEqn` with `U(X, T) = X^4 + T^2`,
`W(X, T) = 2 X T`, and all PDE coefficients and derivative terms nonzero). -/
theorem nonlinearContinuation_nonvacuity_witness :
    let kh₀_crit : ℝ := 1363 / 1000
    let U : ℝ → ℝ → ℝ := fun X T ↦ X ^ 4 + T ^ 2
    let W : ℝ → ℝ → ℝ := fun X T ↦ 2 * X * T
    kh0RectifiedCurve kh₀_crit 2 1 (-1) 1 1 1 1 0 1 <
        kh0RectifiedCurve kh₀_crit 2 1 (-1) 1 1 1 1 0 0 ∧
      kh0RectifiedCurve kh₀_crit 2 1 (-1) 1 1 1 1 0 0 = kh₀_crit ∧
      twoWayBoussinesqEqn 2 1 (-1 / 2) U 1 1 ∧
      modifiedTwoWayBoussinesqEqn 4 1 1 (-15) U W 1 1 := by
  dsimp only
  have hdec := kh0_rectified_decreases_with_amp (kh₀_crit := 1363 / 1000) (ω₄_eff := 2)
    (χ := 1) (ω₀'' := -1) (ω₂_k := 1) (g := 1) (h₀ := 1) (ξ := 1) (a₁ := 0) (a₂ := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl one_pos
  have hx := deriv_poly_fourth (1 ^ 2 : ℝ) 1
  have ht := deriv_poly_quad (1 ^ 4 : ℝ) 1
  have hw : HasDerivAt (fun ξ : ℝ ↦ 2 * ξ * 1) 2 1 := by
    simpa using ((hasDerivAt_id (1 : ℝ)).const_mul 2).mul_const 1
  have hU_X : ContDiffAt ℝ (4 : ℕ) (fun ξ : ℝ ↦ ξ ^ 4 + (1 : ℝ) ^ 2) 1 :=
    ((contDiff_id.pow 4).add contDiff_const).contDiffAt
  have hU_T : ContDiffAt ℝ (2 : ℕ) (fun τ : ℝ ↦ (1 : ℝ) ^ 4 + τ ^ 2) 1 :=
    (contDiff_const.add (contDiff_id.pow 2)).contDiffAt
  refine ⟨hdec.2.1, kh0_curve_at_zero _ _ _ _ _ _ _ _, ?_, ?_⟩
  · rw [twoWayBoussinesqEqn_iff]
    refine ⟨hU_X, hU_T, ?_⟩
    rw [ht.2, hx.1, hx.2.2.1]
    norm_num
  · rw [modifiedTwoWayBoussinesqEqn_iff]
    refine ⟨hw.differentiableAt, hU_X, hU_T, ?_, ?_⟩
    · rw [hw.deriv, ht.1, mul_one]
    · rw [ht.2, hx.2.2.2, ht.1, hx.1, hx.2.2.1]
      norm_num

private theorem not_contDiffAt_dirichlet_indicator :
    ¬ ContDiffAt ℝ (4 : ℕ)
      (Set.indicator (Set.range ((↑) : ℚ → ℝ)) (fun _ ↦ (1 : ℝ))) 0 := by
  intro hcd
  have hcont : ContinuousAt
      (Set.indicator (Set.range ((↑) : ℚ → ℝ)) (fun _ ↦ (1 : ℝ))) 0 :=
    hcd.continuousAt
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont (1 / 2) (by norm_num)
  obtain ⟨r, hr_irr, hr_pos, hr_lt⟩ := exists_irrational_btwn hδ_pos
  have h0 : (0 : ℝ) ∈ Set.range ((↑) : ℚ → ℝ) := ⟨0, Rat.cast_zero⟩
  have hdist : dist r 0 < δ := by
    simpa [Real.dist_eq, abs_of_pos hr_pos] using hr_lt
  have hval := hδ hdist
  rw [Real.dist_eq, Set.indicator_of_mem h0, Set.indicator_of_notMem hr_irr] at hval
  norm_num at hval

/-- Regularity guard counterexample for `twoWayBoussinesqEqn`: the Dirichlet indicator
`U(X, T) = 1_{ℚ}(X)` is not `C^4` in `X` at `(0, 0)`, so it fails `twoWayBoussinesqEqn`
regardless of PDE coefficients despite `deriv` returning `0` everywhere. -/
theorem not_twoWayBoussinesqEqn_dirichlet_indicator (μ κ K : ℝ) :
    let U : ℝ → ℝ → ℝ := fun X _ ↦ Set.indicator (Set.range ((↑) : ℚ → ℝ)) (fun _ ↦ (1 : ℝ)) X
    ¬ twoWayBoussinesqEqn μ κ K U 0 0 := by
  intro U h
  rw [twoWayBoussinesqEqn_iff] at h
  exact not_contDiffAt_dirichlet_indicator h.1

/-- Regularity guard counterexample for `modifiedTwoWayBoussinesqEqn`: the Dirichlet indicator
`U(X, T) = 1_{ℚ}(X)` fails `modifiedTwoWayBoussinesqEqn` at `(0, 0)` for any coefficients
and auxiliary `W`. -/
theorem not_modifiedTwoWayBoussinesqEqn_dirichlet_indicator
    (μ α₁ α₂ K : ℝ) (W : ℝ → ℝ → ℝ) :
    let U : ℝ → ℝ → ℝ := fun X _ ↦ Set.indicator (Set.range ((↑) : ℚ → ℝ)) (fun _ ↦ (1 : ℝ)) X
    ¬ modifiedTwoWayBoussinesqEqn μ α₁ α₂ K U W 0 0 := by
  intro U h
  rw [modifiedTwoWayBoussinesqEqn_iff] at h
  exact not_contDiffAt_dirichlet_indicator h.2.1

end

end Papers.arxiv_2203_04033

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying Sui, Weiqiang Wang, Huimin Yu, "Vacuum
   and singularity formation for compressible Euler equations with time-dependent damping",
   arXiv:2201.07957 (v1), https://arxiv.org/abs/2201.07957, DOI:
   https://doi.org/10.3934/dcds.2022184. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2201_07957.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Counterexamples for Printed Formula Discrepancies

Constructs explicit counterexamples on genuine classical solutions of the 1D isentropic
compressible Euler equations (1.1)–(1.3) for three printed formula discrepancies in
`arXiv:2201.07957v1`, proved under standard Lean axioms.

## Main declarations
- `Papers.arxiv_2201_07957.kP_printed_formula_counterexample`: Shows that the printed constant
  `K * K ^ (-γ)` fails the conversion identity `p = K_p φ^{2γ/(γ-1)}` at `(K, γ, τ) = (2, 3, 1)`.
- `Papers.arxiv_2201_07957.printedRiccatiY`, `printedRiccatiA0`, `printedRiccatiA2`,
  `lem1_2_printed_formula_counterexample`: Shows that the printed exponent `(1 + t)^{-λ}` in the
  Riccati variable `y` violates `y' = a₀ - a₂ y²` along a forward characteristic of the constant
  Euler solution `(τ, u) ≡ (1, 0)` with `(K, γ, α, λ) = (1/2, 2, 1, 0)`.
- `Papers.arxiv_2201_07957.lem1_1_printed_constant_counterexample`: Constructs an explicit
  smooth undamped `γ = 3` Euler solution via decoupled Eulerian Burgers waves and an explicit
  Lagrangian coordinate transform, showing that the printed `K`-independent bound
  `max {C₀ + C₀^{(γ-1)/2}, (C₀ + C₀^{(γ-1)/2})^{2/(γ-1)}}` fails for `K = 400 / 3`.

## Source correspondence
- `main.tex` (`arXiv:2201.07957v1`): Section 2 unnumbered display
  at line 185 (`K_p := K K^{-γ}`), Lemma 2.10 (`\ref{lem1.1}`, line 406), and Lemma 2.12
  (`\ref{lem1.2}`, eqs. `\eqref{1.14-1}`–`\eqref{1.15}`, lines 431–446).
-/

public section

namespace Papers.arxiv_2201_07957

open Set Filter

/-! ### Counterexample 1: Printed conversion constant `K * K ^ (-γ)` -/

/-- The printed conversion constant `K * K ^ (-γ)` does not satisfy
`p(τ) = K_p φ(τ)^{2γ/(γ-1)}` for all `K > 0`, `γ > 1`, `τ > 0`: at `(K, γ, τ) = (2, 3, 1)`,
the left-hand side is `2` while the right-hand side squares to `27 / 2`. -/
theorem kP_printed_formula_counterexample :
    ∃ K γ τ : ℝ, 0 < K ∧ 1 < γ ∧ 0 < τ ∧
      pressure K γ τ ≠ (K * K ^ (-γ)) * (phiFun K γ τ) ^ (2 * γ / (γ - 1)) := by
  refine ⟨2, 3, 1, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [pressure_apply, phiFun_gamma_three, Real.one_rpow, mul_one, inv_one, mul_one,
    show (2 : ℝ) * 3 / (3 - 1) = (3 : ℕ) by norm_num, Real.rpow_natCast,
    show (-(3 : ℝ)) = (-3 : ℤ) by norm_num, Real.rpow_intCast,
    show (3 : ℝ) * 2 = 6 by norm_num]
  intro heq
  have hsq : (2 : ℝ) ^ 2 = ((2 * (2 : ℝ) ^ (-3 : ℤ)) * (Real.sqrt 6) ^ 3) ^ 2 :=
    congrArg (· ^ 2) heq
  have hpow6 : ((Real.sqrt 6) ^ 3) ^ 2 = 216 := by
    calc ((Real.sqrt 6) ^ 3) ^ 2 = ((Real.sqrt 6) ^ 2) ^ 3 := by ring
      _ = 6 ^ 3 := by rw [Real.sq_sqrt (by norm_num)]
      _ = 216 := by norm_num
  rw [mul_pow, hpow6] at hsq
  norm_num at hsq

/-! ### Counterexample 2: Printed `(1 + t)^{-λ}` exponent in the Riccati variable -/

/-- Literal printed Riccati variable `y` carrying the exponent `(1 + t) ^ (-lam)` in the
exponential factor. -/
noncomputable def printedRiccatiY (K γ α lam : ℝ) (τ u : ℝ × ℝ → ℝ) (x t : ℝ) : ℝ :=
  ((phiFun K γ (τ (x, t))) ^ ((γ + 1) / (2 * (γ - 1))) * px (riemannW K γ τ u) x t -
    (α * (γ - 1)) / (kC K γ * (γ - 3) * (1 + t) ^ lam) *
      (phiFun K γ (τ (x, t))) ^ ((γ - 3) / (2 * (γ - 1)))) *
  Real.exp ((α * (3 * γ - 1)) / (2 * (γ - 3) * (1 - lam)) * (1 + t) ^ (-lam))

theorem printedRiccatiY_def (K γ α lam : ℝ) (τ u : ℝ × ℝ → ℝ) :
    printedRiccatiY K γ α lam τ u = fun x t ↦
      ((phiFun K γ (τ (x, t))) ^ ((γ + 1) / (2 * (γ - 1))) * px (riemannW K γ τ u) x t -
        (α * (γ - 1)) / (kC K γ * (γ - 3) * (1 + t) ^ lam) *
          (phiFun K γ (τ (x, t))) ^ ((γ - 3) / (2 * (γ - 1)))) *
      Real.exp ((α * (3 * γ - 1)) / (2 * (γ - 3) * (1 - lam)) * (1 + t) ^ (-lam)) := by rfl

@[simp]
theorem printedRiccatiY_apply (K γ α lam : ℝ) (τ u : ℝ × ℝ → ℝ) (x t : ℝ) :
    printedRiccatiY K γ α lam τ u x t =
      ((phiFun K γ (τ (x, t))) ^ ((γ + 1) / (2 * (γ - 1))) * px (riemannW K γ τ u) x t -
        (α * (γ - 1)) / (kC K γ * (γ - 3) * (1 + t) ^ lam) *
          (phiFun K γ (τ (x, t))) ^ ((γ - 3) / (2 * (γ - 1)))) *
      Real.exp ((α * (3 * γ - 1)) / (2 * (γ - 3) * (1 - lam)) * (1 + t) ^ (-lam)) := by rfl

/-- Riccati source coefficient `a₀` carrying the exponent `(1 + t) ^ (1 - lam)`. -/
noncomputable def printedRiccatiA0 (K γ α lam : ℝ) (τ : ℝ × ℝ → ℝ) (x t : ℝ) : ℝ :=
  ((lam * α * (γ - 1) * (γ - 3) * (1 + t) ^ (lam - 1) - α ^ 2 * (γ - 1) ^ 2) /
    (kC K γ * (γ - 3) ^ 2 * (1 + t) ^ (2 * lam))) *
  (phiFun K γ (τ (x, t))) ^ ((γ - 3) / (2 * (γ - 1))) *
  Real.exp ((α * (3 * γ - 1)) / (2 * (γ - 3) * (1 - lam)) * (1 + t) ^ (1 - lam))

theorem printedRiccatiA0_def (K γ α lam : ℝ) (τ : ℝ × ℝ → ℝ) :
    printedRiccatiA0 K γ α lam τ = fun x t ↦
      ((lam * α * (γ - 1) * (γ - 3) * (1 + t) ^ (lam - 1) - α ^ 2 * (γ - 1) ^ 2) /
        (kC K γ * (γ - 3) ^ 2 * (1 + t) ^ (2 * lam))) *
      (phiFun K γ (τ (x, t))) ^ ((γ - 3) / (2 * (γ - 1))) *
      Real.exp ((α * (3 * γ - 1)) / (2 * (γ - 3) * (1 - lam)) * (1 + t) ^ (1 - lam)) := by rfl

@[simp]
theorem printedRiccatiA0_apply (K γ α lam : ℝ) (τ : ℝ × ℝ → ℝ) (x t : ℝ) :
    printedRiccatiA0 K γ α lam τ x t =
      ((lam * α * (γ - 1) * (γ - 3) * (1 + t) ^ (lam - 1) - α ^ 2 * (γ - 1) ^ 2) /
        (kC K γ * (γ - 3) ^ 2 * (1 + t) ^ (2 * lam))) *
      (phiFun K γ (τ (x, t))) ^ ((γ - 3) / (2 * (γ - 1))) *
      Real.exp ((α * (3 * γ - 1)) / (2 * (γ - 3) * (1 - lam)) * (1 + t) ^ (1 - lam)) := by rfl

/-- Riccati quadratic coefficient `a₂` carrying the exponent `(1 + t) ^ (1 - lam)`. -/
noncomputable def printedRiccatiA2 (K γ α lam : ℝ) (τ : ℝ × ℝ → ℝ) (x t : ℝ) : ℝ :=
  (kC K γ * (γ + 1) / (2 * (γ - 1))) *
  (phiFun K γ (τ (x, t))) ^ (-((γ - 3) / (2 * (γ - 1)))) *
  Real.exp (-((α * (3 * γ - 1)) / (2 * (γ - 3) * (1 - lam)) * (1 + t) ^ (1 - lam)))

theorem printedRiccatiA2_def (K γ α lam : ℝ) (τ : ℝ × ℝ → ℝ) :
    printedRiccatiA2 K γ α lam τ = fun x t ↦
      (kC K γ * (γ + 1) / (2 * (γ - 1))) *
      (phiFun K γ (τ (x, t))) ^ (-((γ - 3) / (2 * (γ - 1)))) *
      Real.exp (-((α * (3 * γ - 1)) / (2 * (γ - 3) * (1 - lam)) *
        (1 + t) ^ (1 - lam))) := by rfl

@[simp]
theorem printedRiccatiA2_apply (K γ α lam : ℝ) (τ : ℝ × ℝ → ℝ) (x t : ℝ) :
    printedRiccatiA2 K γ α lam τ x t =
      (kC K γ * (γ + 1) / (2 * (γ - 1))) *
      (phiFun K γ (τ (x, t))) ^ (-((γ - 3) / (2 * (γ - 1)))) *
      Real.exp (-((α * (3 * γ - 1)) / (2 * (γ - 3) * (1 - lam)) *
        (1 + t) ^ (1 - lam))) := by rfl

/-- The constant equilibrium `(τ, u) ≡ (1, 0)` with `(K, γ, α, λ) = (1/2, 2, 1, 0)` on `strip 2`
is a classical `C¹` Euler solution satisfying `InitBound110 2`. Along its forward characteristic
`γf(t) = c(1) * t`, `printedRiccatiY` is constant (derivative `0` at `t = 0`), whereas
`printedRiccatiA0 - printedRiccatiA2 * printedRiccatiY ^ 2` is strictly negative at `t = 0`. -/
theorem lem1_2_printed_formula_counterexample :
    ∃ (K γ α lam T C₀ : ℝ) (τ₀ u₀ : ℝ → ℝ) (τ u : ℝ × ℝ → ℝ) (γf : ℝ → ℝ),
      0 < K ∧ 1 < γ ∧ γ < 3 ∧ 0 < α ∧ 0 ≤ lam ∧ lam < 1 ∧ 1 < T ∧
      ContDiff ℝ 1 τ₀ ∧ ContDiff ℝ 1 u₀ ∧
      IsEulerSolution K γ α lam T τ₀ u₀ τ u ∧
      InitBound110 C₀ τ₀ u₀ ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt γf (soundSpeed K γ (τ (γf t, t))) (Icc 0 1) t) ∧
      HasDerivWithinAt (fun t ↦ printedRiccatiY K γ α lam τ u (γf t) t) 0 (Icc 0 1) 0 ∧
      printedRiccatiA0 K γ α lam τ (γf 0) 0 -
        printedRiccatiA2 K γ α lam τ (γf 0) 0 *
          (printedRiccatiY K γ α lam τ u (γf 0) 0) ^ 2 ≠ 0 ∧
      ¬ HasDerivWithinAt (fun t ↦ printedRiccatiY K γ α lam τ u (γf t) t)
        (printedRiccatiA0 K γ α lam τ (γf 0) 0 -
          printedRiccatiA2 K γ α lam τ (γf 0) 0 *
            (printedRiccatiY K γ α lam τ u (γf 0) 0) ^ 2)
        (Icc 0 1) 0 := by
  let τ₀ : ℝ → ℝ := fun _ ↦ 1
  let u₀ : ℝ → ℝ := fun _ ↦ 0
  let τ : ℝ × ℝ → ℝ := fun _ ↦ 1
  let u : ℝ × ℝ → ℝ := fun _ ↦ 0
  let γf : ℝ → ℝ := fun t ↦ soundSpeed (1 / 2) 2 1 * t
  have hsol : IsEulerSolution (1 / 2) 2 1 0 2 τ₀ u₀ τ u :=
    { pos_T := by norm_num
      contDiff_τ := contDiffOn_const
      contDiff_u := contDiffOn_const
      pos_τ := fun _ _ _ ↦ zero_lt_one
      inf_pos_τ := fun _ _ ↦ ⟨1, zero_lt_one, fun _ _ _ ↦ le_rfl⟩
      eq_mass := fun x t ht ↦ by
        rw [pt_def, px_def,
          (hasDerivWithinAt_const t (Ici 0) (1 : ℝ)).derivWithin (uniqueDiffOn_Ici 0 t ht.1),
          deriv_const, sub_self]
      eq_mom := fun x t ht ↦ by
        rw [pt_def, px_def,
          (hasDerivWithinAt_const t (Ici 0) (0 : ℝ)).derivWithin (uniqueDiffOn_Ici 0 t ht.1)]
        simp [τ, u]
      init_τ := fun _ ↦ rfl
      init_u := fun _ ↦ rfl }
  have hinit : InitBound110 2 τ₀ u₀ :=
    { pos_C₀ := by norm_num
      abs_u₀_le := fun _ ↦ by simp [u₀]
      abs_deriv_u₀_le := fun _ ↦ by simp [u₀]
      abs_τ₀_le := fun _ ↦ by norm_num [τ₀]
      abs_deriv_τ₀_le := fun _ ↦ by simp [τ₀]
      inv_lt_τ₀ := fun _ ↦ by norm_num [τ₀] }
  have hγf : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt γf (soundSpeed (1 / 2) 2 1) (Icc 0 1) t := fun t _ ↦ by
    simpa [γf] using ((hasDerivAt_id t).const_mul (soundSpeed (1 / 2) 2 1)).hasDerivWithinAt
  have hphi : phiFun (1 / 2) 2 1 = 2 := by rw [phiFun_apply]; norm_num
  have hkTau : kTau (1 / 2) 2 = 4 := by
    rw [kTau_def, show (2 : ℝ) / (2 - 1) = (2 : ℕ) by norm_num, Real.rpow_natCast]; norm_num
  have hkC : kC (1 / 2) 2 = 1 / 8 := by
    rw [kC_def, hkTau, show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      show (2 : ℝ) * (-(2 + 1) / 2) = (-3 : ℤ) by norm_num, Real.rpow_intCast]
    norm_num
  have hpxW : ∀ x t, px (riemannW (1 / 2) 2 τ u) x t = 0 := fun x t ↦ by
    rw [px_def, show (fun ξ : ℝ ↦ riemannW (1 / 2) 2 τ u (ξ, t)) = fun _ ↦ 2 from
      funext fun ξ ↦ by simp only [riemannW_apply, u, τ, hphi, zero_add], deriv_const]
  have hy_val : ∀ t : ℝ,
      printedRiccatiY (1 / 2) 2 1 0 τ u (γf t) t =
        8 * (2 : ℝ) ^ (-(1 : ℝ) / 2) * Real.exp (-5 / 2) := fun t ↦ by
    simp only [printedRiccatiY_apply, hpxW, τ, hphi, hkC, neg_zero, Real.rpow_zero]
    rw [show ((2 : ℝ) - 3) / (2 * (2 - 1)) = -(1 : ℝ) / 2 by norm_num,
      show (1 * (3 * (2 : ℝ) - 1)) / (2 * (2 - 3) * (1 - 0)) * 1 = -5 / 2 by norm_num]
    ring
  have hdy : HasDerivWithinAt (fun t ↦ printedRiccatiY (1 / 2) 2 1 0 τ u (γf t) t)
      0 (Icc 0 1) 0 := by
    rw [show (fun t ↦ printedRiccatiY (1 / 2) 2 1 0 τ u (γf t) t) =
      fun _ ↦ 8 * (2 : ℝ) ^ (-(1 : ℝ) / 2) * Real.exp (-5 / 2) from funext hy_val]
    exact hasDerivWithinAt_const 0 (Icc 0 1) _
  have ha0 : printedRiccatiA0 (1 / 2) 2 1 0 τ (γf 0) 0 =
      -8 * (2 : ℝ) ^ (-(1 : ℝ) / 2) * Real.exp (-5 / 2) := by
    simp only [printedRiccatiA0_apply, τ, hphi, hkC]
    rw [show (1 + (0 : ℝ)) ^ (2 * (0 : ℝ)) = 1 by norm_num,
      show (1 + (0 : ℝ)) ^ ((1 : ℝ) - 0) = 1 by norm_num,
      show ((2 : ℝ) - 3) / (2 * (2 - 1)) = -(1 : ℝ) / 2 by norm_num,
      show (1 * (3 * (2 : ℝ) - 1)) / (2 * (2 - 3) * (1 - 0)) * 1 = -5 / 2 by norm_num]
    ring
  have ha2 : printedRiccatiA2 (1 / 2) 2 1 0 τ (γf 0) 0 =
      (3 / 16) * (2 : ℝ) ^ ((1 : ℝ) / 2) * Real.exp (5 / 2) := by
    simp only [printedRiccatiA2_apply, τ, hphi, hkC]
    rw [show (1 + (0 : ℝ)) ^ ((1 : ℝ) - 0) = 1 by norm_num,
      show -(((2 : ℝ) - 3) / (2 * (2 - 1))) = (1 : ℝ) / 2 by norm_num,
      show -((1 * (3 * (2 : ℝ) - 1)) / (2 * (2 - 3) * (1 - 0)) * 1) = 5 / 2 by norm_num]
    ring
  have hrhs_ne : printedRiccatiA0 (1 / 2) 2 1 0 τ (γf 0) 0 -
      printedRiccatiA2 (1 / 2) 2 1 0 τ (γf 0) 0 *
        (printedRiccatiY (1 / 2) 2 1 0 τ u (γf 0) 0) ^ 2 ≠ 0 := by
    rw [ha0, ha2, hy_val 0]
    have h2p : (2 : ℝ) ^ ((1 : ℝ) / 2) * (2 : ℝ) ^ (-(1 : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add two_pos]; norm_num
    have hexpp : Real.exp (5 / 2) * Real.exp (-5 / 2) = 1 := by
      rw [← Real.exp_add]; norm_num
    have hcalc : -8 * (2 : ℝ) ^ (-(1 : ℝ) / 2) * Real.exp (-5 / 2) -
        (3 / 16) * (2 : ℝ) ^ ((1 : ℝ) / 2) * Real.exp (5 / 2) *
          (8 * (2 : ℝ) ^ (-(1 : ℝ) / 2) * Real.exp (-5 / 2)) ^ 2 =
        -20 * (2 : ℝ) ^ (-(1 : ℝ) / 2) * Real.exp (-5 / 2) := by
      calc _ = -8 * (2 : ℝ) ^ (-(1 : ℝ) / 2) * Real.exp (-5 / 2) -
            12 * ((2 : ℝ) ^ ((1 : ℝ) / 2) * (2 : ℝ) ^ (-(1 : ℝ) / 2)) *
              (Real.exp (5 / 2) * Real.exp (-5 / 2)) *
              (2 : ℝ) ^ (-(1 : ℝ) / 2) * Real.exp (-5 / 2) := by ring
        _ = -20 * (2 : ℝ) ^ (-(1 : ℝ) / 2) * Real.exp (-5 / 2) := by rw [h2p, hexpp]; ring
    rw [hcalc]
    have hpos : 0 < (2 : ℝ) ^ (-(1 : ℝ) / 2) * Real.exp (-5 / 2) :=
      mul_pos (Real.rpow_pos_of_pos two_pos _) (Real.exp_pos _)
    nlinarith
  have hnot : ¬ HasDerivWithinAt (fun t ↦ printedRiccatiY (1 / 2) 2 1 0 τ u (γf t) t)
      (printedRiccatiA0 (1 / 2) 2 1 0 τ (γf 0) 0 -
        printedRiccatiA2 (1 / 2) 2 1 0 τ (γf 0) 0 *
          (printedRiccatiY (1 / 2) 2 1 0 τ u (γf 0) 0) ^ 2)
      (Icc 0 1) 0 := fun hbad ↦ by
    have huniq := uniqueDiffOn_Icc (zero_lt_one (α := ℝ)) 0 ⟨le_rfl, zero_le_one⟩
    exact hrhs_ne ((hbad.derivWithin huniq).symm.trans (hdy.derivWithin huniq))
  exact ⟨1 / 2, 2, 1, 0, 2, 2, τ₀, u₀, τ, u, γf,
    by norm_num, by norm_num, by norm_num, by norm_num, le_rfl, by norm_num, by norm_num,
    contDiff_const, contDiff_const, hsol, hinit, hγf, hdy, hrhs_ne, hnot⟩

/-! ### Counterexample 3: Smooth `γ = 3` Euler solution refuting the printed bound -/

/-- Shear continuous linear equivalence `(x, y) ↦ (α x + β y, y)` on `ℝ × ℝ` for `α ≠ 0`. -/
private noncomputable def shearCLE (α β : ℝ) (hα : α ≠ 0) : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  ContinuousLinearEquiv.equivOfInverse
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight α +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight β).prod (ContinuousLinearMap.snd ℝ ℝ ℝ))
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight α⁻¹ +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (-(β / α))).prod
      (ContinuousLinearMap.snd ℝ ℝ ℝ))
    (fun ⟨x, y⟩ ↦ by ext <;> simp; field_simp [hα]; ring)
    (fun ⟨x, y⟩ ↦ by ext <;> simp; field_simp [hα]; ring)

/-- A `C¹` function on an open strip `ℝ × (a, b)` with known partial derivatives has Fréchet
derivative `(dx, dt) ↦ dx * fx + dt * ft`. -/
private lemma hasFDerivAt_of_partials {a b : ℝ} {f fx ft : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f ((univ : Set ℝ) ×ˢ Ioo a b))
    (hdx : ∀ x, ∀ t ∈ Ioo a b, HasDerivAt (fun ξ ↦ f (ξ, t)) (fx (x, t)) x)
    (hdt : ∀ x, ∀ t ∈ Ioo a b, HasDerivAt (fun s ↦ f (x, s)) (ft (x, t)) t)
    {p : ℝ × ℝ} (hp : p ∈ (univ : Set ℝ) ×ˢ Ioo a b) :
    HasFDerivAt f ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (fx p) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ft p)) p := by
  have hopen : IsOpen ((univ : Set ℝ) ×ˢ Ioo a b) := isOpen_univ.prod isOpen_Ioo
  have hfd : HasFDerivAt f (fderiv ℝ f p) p :=
    ((hf.contDiffAt (hopen.mem_nhds hp)).differentiableAt one_ne_zero).hasFDerivAt
  have hfx : fderiv ℝ f p (1, 0) = fx p :=
    (by simpa [Function.comp_def] using
      hfd.comp_hasDerivAt p.1 (HasDerivAt.prodMk (hasDerivAt_id p.1) (hasDerivAt_const p.1 p.2))
      : HasDerivAt (fun ξ : ℝ ↦ f (ξ, p.2)) (fderiv ℝ f p (1, 0)) p.1).unique (hdx p.1 p.2 hp.2)
  have hft : fderiv ℝ f p (0, 1) = ft p :=
    (by simpa [Function.comp_def] using
      hfd.comp_hasDerivAt p.2 (HasDerivAt.prodMk (hasDerivAt_const p.2 p.1) (hasDerivAt_id p.2))
      : HasDerivAt (fun s : ℝ ↦ f (p.1, s)) (fderiv ℝ f p (0, 1)) p.2).unique (hdt p.1 p.2 hp.2)
  convert hfd using 1
  ext <;> simp [hfx, hft]

/-- A real differentiable function with derivative bounded below by `δ > 0` is surjective. -/
private lemma surjective_of_hasDerivAt_ge_pos {f f' : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hd : ∀ x, HasDerivAt f (f' x) x) (hge : ∀ x, δ ≤ f' x) : Function.Surjective f := by
  intro y
  have hcont : Continuous f := continuous_iff_continuousAt.mpr fun x ↦ (hd x).continuousAt
  have hinc : ∀ u v : ℝ, u < v → δ * (v - u) ≤ f v - f u := fun u v huv ↦ by
    obtain ⟨θ, _, hθ⟩ := exists_hasDerivAt_eq_slope f f' huv hcont.continuousOn (fun x _ ↦ hd x)
    exact (le_div_iff₀ (sub_pos.mpr huv)).mp (hθ.symm ▸ hge θ)
  set R : ℝ := |y - f 0| / δ + 1
  have hR : 0 < R := by positivity
  have hδR : δ * R = |y - f 0| + δ := by dsimp [R]; field_simp [hδ.ne']
  have hhi : y ≤ f R := by have := hinc 0 R hR; have := le_abs_self (y - f 0); linarith
  have hlo : f (-R) ≤ y := by
    have := hinc (-R) 0 (by linarith); have := neg_le_abs (y - f 0); linarith
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc (by linarith : -R ≤ R) hcont.continuousOn ⟨hlo, hhi⟩
  exact ⟨x, hx⟩

/-- Fiberwise inverse `y ↦ (g(·, t))⁻¹(y)` of a shear map `(u, t) ↦ (g(u, t), t)`. -/
private noncomputable def fiberInv (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  Function.invFun (fun u ↦ g (u, p.2)) p.1

/-- Regularity and exact partial derivatives of the fiberwise inverse of a `C¹` shear map
`(u, t) ↦ (g(u, t), t)` on an open strip `ℝ × (a, b)` with strictly positive `∂_u g`. -/
private lemma fibered_c1_inverse {a b : ℝ} {g gu gt : ℝ × ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g ((univ : Set ℝ) ×ˢ Ioo a b))
    (hdu : ∀ u, ∀ t ∈ Ioo a b, HasDerivAt (fun ξ ↦ g (ξ, t)) (gu (u, t)) u)
    (hdt : ∀ u, ∀ t ∈ Ioo a b, HasDerivAt (fun s ↦ g (u, s)) (gt (u, t)) t)
    (hgu_pos : ∀ u, ∀ t ∈ Ioo a b, 0 < gu (u, t))
    (hsurj : ∀ t ∈ Ioo a b, Function.Surjective (fun u ↦ g (u, t))) :
    (∀ y, ∀ t ∈ Ioo a b, g (fiberInv g (y, t), t) = y) ∧
    (∀ u, ∀ t ∈ Ioo a b, fiberInv g (g (u, t), t) = u) ∧
    ContDiffOn ℝ 1 (fiberInv g) ((univ : Set ℝ) ×ˢ Ioo a b) ∧
    (∀ y, ∀ t ∈ Ioo a b,
      HasDerivAt (fun ξ ↦ fiberInv g (ξ, t)) ((gu (fiberInv g (y, t), t))⁻¹) y) ∧
    (∀ y, ∀ t ∈ Ioo a b,
      HasDerivAt (fun s ↦ fiberInv g (y, s))
        (-(gt (fiberInv g (y, t), t) / gu (fiberInv g (y, t), t))) t) := by
  have hopen : IsOpen ((univ : Set ℝ) ×ˢ Ioo a b) := isOpen_univ.prod isOpen_Ioo
  have hmono : ∀ t ∈ Ioo a b, StrictMono (fun u ↦ g (u, t)) := fun t ht ↦
    strictMono_of_deriv_pos fun u ↦ by rw [(hdu u t ht).deriv]; exact hgu_pos u t ht
  have hright : ∀ y, ∀ t ∈ Ioo a b, g (fiberInv g (y, t), t) = y := fun y t ht ↦
    Function.invFun_eq (hsurj t ht y)
  have hleft : ∀ u, ∀ t ∈ Ioo a b, fiberInv g (g (u, t), t) = u := fun u t ht ↦
    Function.leftInverse_invFun (hmono t ht).injective u
  let F : ℝ × ℝ → ℝ × ℝ := fun p ↦ (g p, p.2)
  let H : ℝ × ℝ → ℝ × ℝ := fun q ↦ (fiberInv g q, q.2)
  have hH_loc : ∀ q, ∀ hq : q ∈ (univ : Set ℝ) ×ˢ Ioo a b,
      ContDiffAt ℝ 1 H q ∧
      HasFDerivAt H
        ((shearCLE (gu (fiberInv g q, q.2)) (gt (fiberInv g q, q.2))
            (hgu_pos (fiberInv g q) q.2 hq.2).ne').symm :
          (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) q := by
    intro q hq
    let p : ℝ × ℝ := (fiberInv g q, q.2)
    have hp : p ∈ (univ : Set ℝ) ×ˢ Ioo a b := ⟨trivial, hq.2⟩
    have hFp : F p = q := Prod.ext (hright q.1 q.2 hq.2) rfl
    have hF_cd : ContDiffAt ℝ 1 F p :=
      (hg.prodMk contDiffOn_snd).contDiffAt (hopen.mem_nhds hp)
    let L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
      shearCLE (gu p) (gt p) (hgu_pos p.1 p.2 hp.2).ne'
    have hF_fd : HasFDerivAt F (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) p :=
      (hasFDerivAt_of_partials hg hdu hdt hp).prodMk hasFDerivAt_snd
    have hF_strict : HasStrictFDerivAt F (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) p :=
      hF_cd.hasStrictFDerivAt hF_fd one_ne_zero
    have hleft_ev : ∀ᶠ z in nhds p, H (F z) = z := by
      filter_upwards [hopen.mem_nhds hp] with z hz
      exact Prod.ext (hleft z.1 z.2 hz.2) rfl
    have hcd_inv : ContDiffAt ℝ 1 H (F p) :=
      (hF_cd.to_localInverse hF_fd one_ne_zero).congr_of_eventuallyEq
        (hF_strict.localInverse_unique hleft_ev)
    have hfd_inv : HasFDerivAt H (L.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (F p) :=
      (hF_strict.to_local_left_inverse hleft_ev).hasFDerivAt
    rw [hFp] at hcd_inv hfd_inv
    exact ⟨hcd_inv, hfd_inv⟩
  refine ⟨hright, hleft, fun q hq ↦ (contDiffAt_fst.comp q (hH_loc q hq).1).contDiffWithinAt,
    ?_, ?_⟩
  · intro y t ht
    have hfd := hasFDerivAt_fst.comp (y, t) (hH_loc (y, t) ⟨trivial, ht⟩).2
    simpa [Function.comp_def, H, shearCLE] using
      hfd.comp_hasDerivAt y (HasDerivAt.prodMk (hasDerivAt_id y) (hasDerivAt_const y t))
  · intro y t ht
    have hfd := hasFDerivAt_fst.comp (y, t) (hH_loc (y, t) ⟨trivial, ht⟩).2
    simpa [Function.comp_def, H, shearCLE] using
      hfd.comp_hasDerivAt t (HasDerivAt.prodMk (hasDerivAt_const t y) (hasDerivAt_id t))

/-- Open time interval `(-1/10, 10/9)` and open strip `ℝ × (-1/10, 10/9)`. -/
private noncomputable abbrev ce3I : Set ℝ := Ioo (-1 / 10 : ℝ) (10 / 9)
private noncomputable abbrev ce3Omega : Set (ℝ × ℝ) := (univ : Set ℝ) ×ˢ ce3I

/-- Smooth Eulerian profile `φ₀(s) = 10 - 9 s / √(100 + s²)`, derivative `φ₀'`, and primitive. -/
private noncomputable def ce3Phi0 (s : ℝ) : ℝ := 10 - 9 * s / Real.sqrt (100 + s ^ 2)
private noncomputable def ce3Phi0' (s : ℝ) : ℝ := -900 / (Real.sqrt (100 + s ^ 2)) ^ 3
private noncomputable def ce3W (s : ℝ) : ℝ := 10 * s - 9 * Real.sqrt (100 + s ^ 2)

private lemma ce3Phi0_bounds (s : ℝ) : 1 < ce3Phi0 s ∧ ce3Phi0 s < 19 := by
  have hsq_pos : 0 < Real.sqrt (100 + s ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have habs_lt : |s| < Real.sqrt (100 + s ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg s) (by linarith)
  have hdiv_lt : |s / Real.sqrt (100 + s ^ 2)| < 1 := by
    rw [abs_div, abs_of_pos hsq_pos, div_lt_one hsq_pos]; exact habs_lt
  unfold ce3Phi0
  rw [mul_div_assoc]
  constructor <;> linarith [(abs_lt.mp hdiv_lt).1, (abs_lt.mp hdiv_lt).2]

private lemma ce3Phi0'_bounds (s : ℝ) : -(9 / 10 : ℝ) ≤ ce3Phi0' s ∧ ce3Phi0' s < 0 := by
  have h10 : (10 : ℝ) ≤ Real.sqrt (100 + s ^ 2) := by
    calc (10 : ℝ) = Real.sqrt (10 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt (100 + s ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
  have hcube : (1000 : ℝ) ≤ (Real.sqrt (100 + s ^ 2)) ^ 3 := by
    calc (1000 : ℝ) = 10 ^ 3 := by norm_num
      _ ≤ (Real.sqrt (100 + s ^ 2)) ^ 3 := pow_le_pow_left₀ (by norm_num) h10 3
  have hpos : 0 < (Real.sqrt (100 + s ^ 2)) ^ 3 := by positivity
  unfold ce3Phi0'
  exact ⟨by rw [neg_div, neg_le_neg_iff, div_le_iff₀ hpos]; linarith,
    div_neg_of_neg_of_pos (by norm_num) hpos⟩

private lemma hasDerivAt_ce3Sqrt (s : ℝ) :
    HasDerivAt (fun ξ : ℝ ↦ Real.sqrt (100 + ξ ^ 2)) (s / Real.sqrt (100 + s ^ 2)) s := by
  have hinner : HasDerivAt (fun ξ : ℝ ↦ (100 : ℝ) + ξ ^ 2) (2 * s) s := by
    simpa using (hasDerivAt_const s (100 : ℝ)).fun_add (HasDerivAt.pow (hasDerivAt_id s) 2)
  have hpow : HasDerivAt (fun x : ℝ ↦ x ^ ((1 : ℝ) / 2))
      (((1 : ℝ) / 2) * (100 + s ^ 2) ^ (((1 : ℝ) / 2) - 1)) (100 + s ^ 2) :=
    Real.hasDerivAt_rpow_const (Or.inl (by positivity))
  have hcomp : HasDerivAt (fun ξ : ℝ ↦ (100 + ξ ^ 2) ^ ((1 : ℝ) / 2))
      (((1 : ℝ) / 2) * (100 + s ^ 2) ^ (((1 : ℝ) / 2) - 1) * (2 * s)) s := by
    simpa only [Function.comp_def] using hpow.comp s hinner
  rw [show (fun ξ : ℝ ↦ Real.sqrt (100 + ξ ^ 2)) = fun ξ ↦ (100 + ξ ^ 2) ^ ((1 : ℝ) / 2) from
    funext fun ξ ↦ Real.sqrt_eq_rpow _]
  refine hcomp.congr_deriv ?_
  rw [show (1 : ℝ) / 2 - 1 = -(1 / 2 : ℝ) by norm_num,
    Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]
  have hsq_pos : 0 < Real.sqrt (100 + s ^ 2) := Real.sqrt_pos.mpr (by positivity)
  field_simp [hsq_pos.ne']

private lemma contDiff_ce3Sqrt : ContDiff ℝ 1 (fun s : ℝ ↦ Real.sqrt (100 + s ^ 2)) := by
  rw [show (fun s : ℝ ↦ Real.sqrt (100 + s ^ 2)) = fun s ↦ (100 + s ^ 2) ^ ((1 : ℝ) / 2) from
    funext fun s ↦ Real.sqrt_eq_rpow _]
  exact (contDiff_const.add (contDiff_id.pow 2)).rpow_const_of_ne fun s ↦ by positivity

private lemma contDiff_ce3Phi0 : ContDiff ℝ 1 ce3Phi0 :=
  contDiff_const.sub ((contDiff_const.mul contDiff_id).div contDiff_ce3Sqrt
    fun s ↦ (Real.sqrt_pos.mpr (by positivity)).ne')

private lemma contDiff_ce3W : ContDiff ℝ 1 ce3W :=
  (contDiff_const.mul contDiff_id).sub (contDiff_const.mul contDiff_ce3Sqrt)

private lemma hasDerivAt_ce3W (s : ℝ) : HasDerivAt ce3W (ce3Phi0 s) s := by
  have hd : HasDerivAt (fun ξ : ℝ ↦ 10 * ξ - 9 * Real.sqrt (100 + ξ ^ 2))
      (10 * 1 - 9 * (s / Real.sqrt (100 + s ^ 2))) s :=
    ((hasDerivAt_id s).const_mul 10).fun_sub ((hasDerivAt_ce3Sqrt s).const_mul 9)
  exact hd.congr_deriv (by unfold ce3Phi0; ring)

private lemma hasDerivAt_ce3Phi0 (s : ℝ) : HasDerivAt ce3Phi0 (ce3Phi0' s) s := by
  have hsq_pos : 0 < Real.sqrt (100 + s ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hnum : HasDerivAt (fun ξ : ℝ ↦ 9 * ξ) 9 s := by simpa using (hasDerivAt_id s).const_mul 9
  have hd := (hasDerivAt_const s (10 : ℝ)).fun_sub (hnum.fun_div (hasDerivAt_ce3Sqrt s) hsq_pos.ne')
  refine hd.congr_deriv ?_
  have hsq2 : (Real.sqrt (100 + s ^ 2)) ^ 2 = 100 + s ^ 2 := Real.sq_sqrt (by positivity)
  unfold ce3Phi0'
  field_simp [hsq_pos.ne']
  nlinarith [hsq2]

/-- Signed Burgers characteristic map `(s, t) ↦ s + σ t φ₀(s)` (`σ = ±1`) and its inverse. -/
private noncomputable def ce3G (σ : ℝ) (p : ℝ × ℝ) : ℝ := p.1 + σ * p.2 * ce3Phi0 p.1
private noncomputable def ce3S (σ : ℝ) : ℝ × ℝ → ℝ := fiberInv (ce3G σ)

private lemma ce3G_deriv_ge {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (s : ℝ) {t : ℝ} (ht : t ∈ ce3I) :
    min (1 / 2 : ℝ) (1 - (9 / 10 : ℝ) * max t 0) ≤ 1 + σ * t * ce3Phi0' s ∧
    0 < min (1 / 2 : ℝ) (1 - (9 / 10 : ℝ) * max t 0) := by
  have hbd := ce3Phi0'_bounds s
  have ht1 : -1 / 10 < t := ht.1
  have ht2 : t < 10 / 9 := ht.2
  have hpos : 0 < 1 - (9 / 10 : ℝ) * max t 0 := by
    rcases le_total t 0 with hle | hge
    · rw [max_eq_right hle]; norm_num
    · rw [max_eq_left hge]; linarith
  refine ⟨?_, lt_min (by norm_num) hpos⟩
  rcases hσ with rfl | rfl
  · refine le_trans (min_le_right _ _) ?_
    rcases le_total t 0 with hle | hge
    · rw [max_eq_right hle]; nlinarith
    · rw [max_eq_left hge]; nlinarith
  · refine le_trans (min_le_left _ _) ?_
    rcases le_total t 0 with hle | hge <;> nlinarith

private lemma ce3S_props {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    (∀ y, ∀ t ∈ ce3I, ce3S σ (y, t) + σ * t * ce3Phi0 (ce3S σ (y, t)) = y) ∧
    (∀ s, ∀ t ∈ ce3I, ce3S σ (s + σ * t * ce3Phi0 s, t) = s) ∧
    ContDiffOn ℝ 1 (ce3S σ) ce3Omega ∧
    (∀ y, ∀ t ∈ ce3I,
      HasDerivAt (fun ξ ↦ ce3S σ (ξ, t)) ((1 + σ * t * ce3Phi0' (ce3S σ (y, t)))⁻¹) y) ∧
    (∀ y, ∀ t ∈ ce3I,
      HasDerivAt (fun r ↦ ce3S σ (y, r))
        (-(σ * ce3Phi0 (ce3S σ (y, t)) / (1 + σ * t * ce3Phi0' (ce3S σ (y, t))))) t) := by
  have hcd : ContDiffOn ℝ 1 (ce3G σ) ce3Omega :=
    (contDiff_fst.add ((contDiff_const.mul contDiff_snd).mul
      (contDiff_ce3Phi0.comp contDiff_fst))).contDiffOn
  have hdu : ∀ s, ∀ t ∈ ce3I,
      HasDerivAt (fun ξ ↦ ce3G σ (ξ, t)) (1 + σ * t * ce3Phi0' s) s := fun s t _ ↦
    (hasDerivAt_id s).fun_add ((hasDerivAt_ce3Phi0 s).const_mul (σ * t))
  have hdt : ∀ s, ∀ t ∈ ce3I,
      HasDerivAt (fun r ↦ ce3G σ (s, r)) (σ * ce3Phi0 s) t := fun s t _ ↦ by
    have h1 : HasDerivAt (fun r : ℝ ↦ σ * r * ce3Phi0 s) (σ * ce3Phi0 s) t := by
      simpa [mul_assoc] using ((hasDerivAt_id t).const_mul σ).mul_const (ce3Phi0 s)
    simpa [ce3G] using (hasDerivAt_const t s).fun_add h1
  have hpos : ∀ s, ∀ t ∈ ce3I, 0 < 1 + σ * t * ce3Phi0' s := fun s t ht ↦
    lt_of_lt_of_le (ce3G_deriv_ge hσ s ht).2 (ce3G_deriv_ge hσ s ht).1
  have hsurj : ∀ t ∈ ce3I, Function.Surjective (fun s ↦ ce3G σ (s, t)) := fun t ht ↦
    surjective_of_hasDerivAt_ge_pos (ce3G_deriv_ge hσ 0 ht).2
      (fun s ↦ hdu s t ht) (fun s ↦ (ce3G_deriv_ge hσ s ht).1)
  exact fibered_c1_inverse (g := ce3G σ)
    (gu := fun p ↦ 1 + σ * p.2 * ce3Phi0' p.1) (gt := fun p ↦ σ * ce3Phi0 p.1)
    hcd hdu hdt hpos hsurj

/-- Signed Eulerian Burgers waves, closed-form Lagrangian coordinate `X`, and inverse `Y`. -/
private noncomputable def ce3E (σ : ℝ) (p : ℝ × ℝ) : ℝ := σ * ce3Phi0 (ce3S σ p)

private noncomputable def ce3X (p : ℝ × ℝ) : ℝ :=
  (ce3W (ce3S 1 p) + ce3W (ce3S (-1) p) +
    (p.2 / 2) * ((ce3Phi0 (ce3S 1 p)) ^ 2 - (ce3Phi0 (ce3S (-1) p)) ^ 2)) / 40

private noncomputable def ce3Y : ℝ × ℝ → ℝ := fiberInv ce3X

private lemma ce3X_hasDerivAt (y : ℝ) {t : ℝ} (ht : t ∈ ce3I) :
    HasDerivAt (fun ξ ↦ ce3X (ξ, t)) ((ce3E 1 (y, t) - ce3E (-1) (y, t)) / 40) y ∧
    HasDerivAt (fun r ↦ ce3X (y, r))
      (-(((ce3E 1 (y, t)) ^ 2 - (ce3E (-1) (y, t)) ^ 2) / 80)) t := by
  set a := ce3S 1 (y, t)
  set b := ce3S (-1) (y, t)
  have hdp : 1 + t * ce3Phi0' (ce3S 1 (y, t)) ≠ 0 := by
    have := lt_of_lt_of_le (ce3G_deriv_ge (Or.inl rfl) a ht).2 (ce3G_deriv_ge (Or.inl rfl) a ht).1
    linarith
  have hdm : 1 - t * ce3Phi0' (ce3S (-1) (y, t)) ≠ 0 := by
    have := lt_of_lt_of_le (ce3G_deriv_ge (Or.inr rfl) b ht).2 (ce3G_deriv_ge (Or.inr rfl) b ht).1
    linarith
  constructor
  · have hp := (ce3S_props (Or.inl rfl)).2.2.2.1 y t ht
    have hm := (ce3S_props (Or.inr rfl)).2.2.2.1 y t ht
    have hWp := (hasDerivAt_ce3W a).comp y hp
    have hWm := (hasDerivAt_ce3W b).comp y hm
    have hFp := HasDerivAt.pow ((hasDerivAt_ce3Phi0 a).comp y hp) 2
    have hFm := HasDerivAt.pow ((hasDerivAt_ce3Phi0 b).comp y hm) 2
    change HasDerivAt (fun ξ ↦ ce3W (ce3S 1 (ξ, t))) _ y at hWp
    change HasDerivAt (fun ξ ↦ ce3W (ce3S (-1) (ξ, t))) _ y at hWm
    change HasDerivAt (fun ξ ↦ (ce3Phi0 (ce3S 1 (ξ, t))) ^ 2) _ y at hFp
    change HasDerivAt (fun ξ ↦ (ce3Phi0 (ce3S (-1) (ξ, t))) ^ 2) _ y at hFm
    refine (((hWp.fun_add hWm).fun_add
      ((hFp.fun_sub hFm).const_mul (t / 2))).div_const 40).congr_deriv ?_
    dsimp only [ce3E, a, b, Function.comp_def]
    simp only [one_mul, neg_mul, ← sub_eq_add_neg]
    field_simp [hdp, hdm]; ring
  · have hp := (ce3S_props (Or.inl rfl)).2.2.2.2 y t ht
    have hm := (ce3S_props (Or.inr rfl)).2.2.2.2 y t ht
    have hWp := (hasDerivAt_ce3W a).comp t hp
    have hWm := (hasDerivAt_ce3W b).comp t hm
    have hFp := HasDerivAt.pow ((hasDerivAt_ce3Phi0 a).comp t hp) 2
    have hFm := HasDerivAt.pow ((hasDerivAt_ce3Phi0 b).comp t hm) 2
    change HasDerivAt (fun r ↦ ce3W (ce3S 1 (y, r))) _ t at hWp
    change HasDerivAt (fun r ↦ ce3W (ce3S (-1) (y, r))) _ t at hWm
    change HasDerivAt (fun r ↦ (ce3Phi0 (ce3S 1 (y, r))) ^ 2) _ t at hFp
    change HasDerivAt (fun r ↦ (ce3Phi0 (ce3S (-1) (y, r))) ^ 2) _ t at hFm
    have hprod := ((hasDerivAt_id t).div_const 2).fun_mul (hFp.fun_sub hFm)
    refine (((hWp.fun_add hWm).fun_add hprod).div_const 40).congr_deriv ?_
    dsimp only [ce3E, a, b, Function.comp_def, id_eq]
    simp only [one_mul, neg_mul, ← sub_eq_add_neg]
    field_simp [hdp, hdm]; ring

private lemma ce3Y_props :
    (∀ x, ∀ t ∈ ce3I, ce3X (ce3Y (x, t), t) = x) ∧
    (∀ y, ∀ t ∈ ce3I, ce3Y (ce3X (y, t), t) = y) ∧
    ContDiffOn ℝ 1 ce3Y ce3Omega ∧
    (∀ x, ∀ t ∈ ce3I,
      HasDerivAt (fun ξ ↦ ce3Y (ξ, t))
        (40 / (ce3E 1 (ce3Y (x, t), t) - ce3E (-1) (ce3Y (x, t), t))) x) ∧
    (∀ x, ∀ t ∈ ce3I,
      HasDerivAt (fun r ↦ ce3Y (x, r))
        ((ce3E 1 (ce3Y (x, t), t) + ce3E (-1) (ce3Y (x, t), t)) / 2) t) := by
  have hSp := (ce3S_props (Or.inl rfl)).2.2.1
  have hSm := (ce3S_props (Or.inr rfl)).2.2.1
  have hcdX : ContDiffOn ℝ 1 ce3X ce3Omega :=
    (((contDiff_ce3W.comp_contDiffOn hSp).add (contDiff_ce3W.comp_contDiffOn hSm)).add
      ((contDiffOn_snd.div_const 2).mul
        (((contDiff_ce3Phi0.comp_contDiffOn hSp).pow 2).sub
          ((contDiff_ce3Phi0.comp_contDiffOn hSm).pow 2)))).div_const 40
  have hge : ∀ y, ∀ t ∈ ce3I, (1 / 20 : ℝ) ≤ (ce3E 1 (y, t) - ce3E (-1) (y, t)) / 40 :=
    fun y t _ ↦ by
      unfold ce3E
      linarith [(ce3Phi0_bounds (ce3S 1 (y, t))).1, (ce3Phi0_bounds (ce3S (-1) (y, t))).1]
  have hpos : ∀ y, ∀ t ∈ ce3I, 0 < (ce3E 1 (y, t) - ce3E (-1) (y, t)) / 40 := fun y t ht ↦
    lt_of_lt_of_le (by norm_num) (hge y t ht)
  have hsurj : ∀ t ∈ ce3I, Function.Surjective (fun y ↦ ce3X (y, t)) := fun t ht ↦
    surjective_of_hasDerivAt_ge_pos (by norm_num : (0 : ℝ) < 1 / 20)
      (fun y ↦ (ce3X_hasDerivAt y ht).1) (fun y ↦ hge y t ht)
  obtain ⟨hr, hl, hcdY, hdxY, hdtY⟩ :=
    fibered_c1_inverse (g := ce3X)
      (gu := fun p ↦ (ce3E 1 p - ce3E (-1) p) / 40)
      (gt := fun p ↦ -(((ce3E 1 p) ^ 2 - (ce3E (-1) p) ^ 2) / 80))
      hcdX (fun y t ht ↦ (ce3X_hasDerivAt y ht).1)
      (fun y t ht ↦ (ce3X_hasDerivAt y ht).2) hpos hsurj
  refine ⟨hr, hl, hcdY, fun x t ht ↦ (hdxY x t ht).congr_deriv (inv_div _ _), fun x t ht ↦ ?_⟩
  refine (hdtY x t ht).congr_deriv ?_
  change -(-(((ce3E 1 (ce3Y (x, t), t)) ^ 2 - (ce3E (-1) (ce3Y (x, t), t)) ^ 2) / 80) /
    ((ce3E 1 (ce3Y (x, t), t) - ce3E (-1) (ce3Y (x, t), t)) / 40)) = _
  have hDne : ce3E 1 (ce3Y (x, t), t) - ce3E (-1) (ce3Y (x, t), t) ≠ 0 := by
    have := hpos (ce3Y (x, t)) t ht; linarith
  field_simp [hDne]; ring

/-- Lagrangian Riemann invariants `ce3L 1, ce3L (-1)` and physical fields `(τ, u)`. -/
private noncomputable def ce3L (σ : ℝ) (q : ℝ × ℝ) : ℝ := ce3E σ (ce3Y q, q.2)
private noncomputable def ce3Tau (q : ℝ × ℝ) : ℝ := 40 / (ce3L 1 q - ce3L (-1) q)
private noncomputable def ce3U (q : ℝ × ℝ) : ℝ := (ce3L 1 q + ce3L (-1) q) / 2

private lemma ce3Diff_bounds (q : ℝ × ℝ) :
    2 < ce3L 1 q - ce3L (-1) q ∧ ce3L 1 q - ce3L (-1) q < 38 := by
  unfold ce3L ce3E
  have ha := ce3Phi0_bounds (ce3S 1 (ce3Y q, q.2))
  have hb := ce3Phi0_bounds (ce3S (-1) (ce3Y q, q.2))
  constructor <;> linarith

private lemma ce3Tau_gt_20_19 (q : ℝ × ℝ) : (20 / 19 : ℝ) < ce3Tau q := by
  have hD := ce3Diff_bounds q
  unfold ce3Tau
  rw [div_lt_div_iff₀ (by norm_num) (by linarith)]
  linarith

private lemma ce3L_hasDerivAt {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (x : ℝ) {t : ℝ} (ht : t ∈ ce3I) :
    let y := ce3Y (x, t)
    let d := σ * (ce3Phi0' (ce3S σ (y, t)) * (1 + σ * t * ce3Phi0' (ce3S σ (y, t)))⁻¹)
    HasDerivAt (fun ξ ↦ ce3L σ (ξ, t)) (d * (40 / (ce3L 1 (x, t) - ce3L (-1) (x, t)))) x ∧
    HasDerivAt (fun r ↦ ce3L σ (x, r)) (-σ * ((ce3L 1 (x, t) - ce3L (-1) (x, t)) / 2) * d) t := by
  intro y d
  let fx : ℝ × ℝ → ℝ := fun p ↦
    σ * (ce3Phi0' (ce3S σ p) * (1 + σ * p.2 * ce3Phi0' (ce3S σ p))⁻¹)
  let ft : ℝ × ℝ → ℝ := fun p ↦
    σ * (ce3Phi0' (ce3S σ p) * -(σ * ce3Phi0 (ce3S σ p) / (1 + σ * p.2 * ce3Phi0' (ce3S σ p))))
  have hE_cd : ContDiffOn ℝ 1 (ce3E σ) ce3Omega :=
    contDiffOn_const.mul (contDiff_ce3Phi0.comp_contDiffOn (ce3S_props hσ).2.2.1)
  have hE_dx : ∀ η, ∀ r ∈ ce3I, HasDerivAt (fun ξ ↦ ce3E σ (ξ, r)) (fx (η, r)) η :=
    fun η r hr ↦ by
      have h := ((hasDerivAt_ce3Phi0 (ce3S σ (η, r))).comp η
        ((ce3S_props hσ).2.2.2.1 η r hr)).const_mul σ
      exact h
  have hE_dt : ∀ η, ∀ r ∈ ce3I, HasDerivAt (fun s ↦ ce3E σ (η, s)) (ft (η, r)) r :=
    fun η r hr ↦ by
      have h := ((hasDerivAt_ce3Phi0 (ce3S σ (η, r))).comp r
        ((ce3S_props hσ).2.2.2.2 η r hr)).const_mul σ
      exact h
  constructor
  · have h := (hE_dx y t ht).comp x (ce3Y_props.2.2.2.1 x t ht)
    exact h
  · have hfd := hasFDerivAt_of_partials (fx := fx) (ft := ft) hE_cd hE_dx hE_dt
      (p := (y, t)) ⟨trivial, ht⟩
    have hcur : HasDerivAt (fun r ↦ (ce3Y (x, r), r))
        ((ce3E 1 (y, t) + ce3E (-1) (y, t)) / 2, 1) t :=
      HasDerivAt.prodMk (ce3Y_props.2.2.2.2 x t ht) (hasDerivAt_id t)
    have hcomp : HasDerivAt (fun r ↦ ce3L σ (x, r))
        (((ce3E 1 (y, t) + ce3E (-1) (y, t)) / 2) * fx (y, t) + ft (y, t)) t := by
      simpa [Function.comp_def, ce3L, smul_eq_mul] using
        HasFDerivAt.comp_hasDerivAt (f := fun r ↦ (ce3Y (x, r), r)) t hfd hcur
    refine hcomp.congr_deriv ?_
    have hden : 1 + σ * t * ce3Phi0' (ce3S σ (y, t)) ≠ 0 :=
      (lt_of_lt_of_le (ce3G_deriv_ge hσ (ce3S σ (y, t)) ht).2
        (ce3G_deriv_ge hσ (ce3S σ (y, t)) ht).1).ne'
    dsimp only [fx, ft, d, ce3L]
    rcases hσ with rfl | rfl <;> unfold ce3E <;> field_simp [hden] <;> ring

/-- The printed `K`-independent uniform bound fails for the undamped `γ = 3` compressible Euler
system with `K = 400 / 3`, `C₀ = 1`, and `Ctilde = 3 > max {1 + 1¹, (1 + 1¹)¹} = 2`: there exists
a smooth classical `C¹` Euler solution on `strip (10 / 9)` whose initial data satisfy
`u₀ ≡ 0`, `τ₀ > 20 / 19 > 1` (hence `InitBound17 1 τ₀ u₀`), while `|u(x*, 1)| > 3` at
`x* = X(0, 1)`. -/
theorem lem1_1_printed_constant_counterexample :
    ∃ (K γ α lam T C₀ Ctilde x_star t_star : ℝ)
      (τ₀ u₀ : ℝ → ℝ) (τ u : ℝ × ℝ → ℝ),
      0 < K ∧ 1 < γ ∧ 0 ≤ α ∧ 0 < T ∧
      ContDiff ℝ 1 τ₀ ∧ ContDiff ℝ 1 u₀ ∧
      IsEulerSolution K γ α lam T τ₀ u₀ τ u ∧
      InitBound17 C₀ τ₀ u₀ ∧
      max (C₀ + C₀ ^ ((γ - 1) / 2))
        ((C₀ + C₀ ^ ((γ - 1) / 2)) ^ (2 / (γ - 1))) < Ctilde ∧
      (x_star, t_star) ∈ strip T ∧
      Ctilde < |u (x_star, t_star)| := by
  let τ₀ : ℝ → ℝ := fun x ↦ ce3Tau (x, 0)
  let u₀ : ℝ → ℝ := fun x ↦ ce3U (x, 0)
  have hsub : strip (10 / 9) ⊆ ce3Omega := fun p hp ↦ by
    rw [mem_strip_iff] at hp; exact ⟨trivial, by linarith, hp.2⟩
  have hmapsY : MapsTo (fun q : ℝ × ℝ ↦ (ce3Y q, q.2)) ce3Omega ce3Omega :=
    fun q hq ↦ ⟨trivial, hq.2⟩
  have hL_cd : ∀ {σ : ℝ}, (σ = 1 ∨ σ = -1) → ContDiffOn ℝ 1 (ce3L σ) ce3Omega := fun hσ ↦
    (contDiffOn_const.mul (contDiff_ce3Phi0.comp_contDiffOn (ce3S_props hσ).2.2.1)).comp
      (ce3Y_props.2.2.1.prodMk contDiffOn_snd) hmapsY
  have hTau_cd : ContDiffOn ℝ 1 ce3Tau ce3Omega :=
    contDiffOn_const.div ((hL_cd (Or.inl rfl)).sub (hL_cd (Or.inr rfl)))
      fun q _ ↦ by linarith [(ce3Diff_bounds q).1]
  have hU_cd : ContDiffOn ℝ 1 ce3U ce3Omega :=
    ((hL_cd (Or.inl rfl)).add (hL_cd (Or.inr rfl))).div_const 2
  have h0I : (0 : ℝ) ∈ ce3I := ⟨by norm_num, by norm_num⟩
  have hopen : IsOpen ce3Omega := isOpen_univ.prod isOpen_Ioo
  have hτ₀_cd : ContDiff ℝ 1 τ₀ := contDiff_iff_contDiffAt.mpr fun x ↦
    (hTau_cd.contDiffAt (hopen.mem_nhds ⟨trivial, h0I⟩)).comp x
      (contDiffAt_id.prodMk contDiffAt_const)
  have hu₀_cd : ContDiff ℝ 1 u₀ := contDiff_iff_contDiffAt.mpr fun x ↦
    (hU_cd.contDiffAt (hopen.mem_nhds ⟨trivial, h0I⟩)).comp x
      (contDiffAt_id.prodMk contDiffAt_const)
  have hpde : ∀ x, ∀ t ∈ Ico (0 : ℝ) (10 / 9),
      (pt ce3Tau x t - px ce3U x t = 0) ∧
      (pt ce3U x t + px (fun q ↦ pressure (400 / 3) 3 (ce3Tau q)) x t =
        -(damping 0 0 t) * ce3U (x, t)) := by
    intro x t ht
    have htI : t ∈ ce3I := ⟨by linarith [ht.1], ht.2⟩
    have hDpos : 0 < ce3L 1 (x, t) - ce3L (-1) (x, t) := by linarith [(ce3Diff_bounds (x, t)).1]
    have hTau_pos : 0 < ce3Tau (x, t) := lt_trans (by norm_num) (ce3Tau_gt_20_19 (x, t))
    obtain ⟨hwx, hwt⟩ := ce3L_hasDerivAt (Or.inl rfl) x htI
    obtain ⟨hzx, hzt⟩ := ce3L_hasDerivAt (Or.inr rfl) x htI
    set D := ce3L 1 (x, t) - ce3L (-1) (x, t)
    have hTau_t : HasDerivAt (fun r ↦ ce3Tau (x, r)) _ t :=
      (hasDerivAt_const t (40 : ℝ)).fun_div (hwt.fun_sub hzt) hDpos.ne'
    have hTau_x : HasDerivAt (fun ξ ↦ ce3Tau (ξ, t)) _ x :=
      (hasDerivAt_const x (40 : ℝ)).fun_div (hwx.fun_sub hzx) hDpos.ne'
    have hU_x : HasDerivAt (fun ξ ↦ ce3U (ξ, t)) _ x := (hwx.fun_add hzx).div_const 2
    have hU_t : HasDerivAt (fun r ↦ ce3U (x, r)) _ t := (hwt.fun_add hzt).div_const 2
    have hp_x := (hasDerivAt_pressure (K := 400 / 3) (γ := 3)
      (by norm_num) (by norm_num) hTau_pos).comp x hTau_x
    change HasDerivAt (fun ξ ↦ pressure (400 / 3) 3 (ce3Tau (ξ, t))) _ x at hp_x
    have hc_sq : (soundSpeed (400 / 3) 3 (ce3Tau (x, t))) ^ 2 = 400 * (D / 40) ^ 4 := by
      rw [soundSpeed_apply, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ (400 / 3) * 3),
        show (400 / 3 : ℝ) * 3 = 400 by norm_num,
        show -((3 : ℝ) + 1) / 2 = (-2 : ℤ) by norm_num,
        Real.rpow_intCast, zpow_neg, zpow_two, ce3Tau]
      change 400 * (40 / D * (40 / D))⁻¹ ^ 2 = 400 * (D / 40) ^ 4
      field_simp [hDpos.ne']
    constructor
    · rw [pt_def, px_def,
        hTau_t.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht.1), hU_x.deriv]
      dsimp only [D] at hDpos ⊢
      field_simp [hDpos.ne']; ring
    · rw [pt_def, px_def,
        hU_t.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht.1), hp_x.deriv, hc_sq]
      simp only [damping_apply, zero_div, neg_zero, zero_mul]
      dsimp only [D] at hDpos ⊢
      field_simp [hDpos.ne']; ring
  have hsol : IsEulerSolution (400 / 3) 3 0 0 (10 / 9) τ₀ u₀ ce3Tau ce3U :=
    { pos_T := by norm_num
      contDiff_τ := hTau_cd.mono hsub
      contDiff_u := hU_cd.mono hsub
      pos_τ := fun x t _ ↦ lt_trans (by norm_num) (ce3Tau_gt_20_19 (x, t))
      inf_pos_τ := fun _ _ ↦ ⟨1, zero_lt_one, fun x t _ ↦ by linarith [ce3Tau_gt_20_19 (x, t)]⟩
      eq_mass := fun x t ht ↦ (hpde x t ht).1
      eq_mom := fun x t ht ↦ (hpde x t ht).2
      init_τ := fun _ ↦ rfl
      init_u := fun _ ↦ rfl }
  have hu₀_zero : ∀ x, u₀ x = 0 := fun x ↦ by
    have hsp0 : ce3S 1 (ce3Y (x, 0), 0) = ce3Y (x, 0) := by
      simpa using (ce3S_props (Or.inl rfl)).2.1 (ce3Y (x, 0)) 0 h0I
    have hsm0 : ce3S (-1) (ce3Y (x, 0), 0) = ce3Y (x, 0) := by
      simpa using (ce3S_props (Or.inr rfl)).2.1 (ce3Y (x, 0)) 0 h0I
    dsimp only [u₀, ce3U, ce3L, ce3E]
    rw [hsp0, hsm0]; ring
  have hinit : InitBound17 1 τ₀ u₀ :=
    { pos_C₀ := zero_lt_one
      abs_u₀_le := fun x ↦ by rw [hu₀_zero x, abs_zero]; exact zero_le_one
      inv_lt_τ₀ := fun x ↦ by rw [inv_one]; exact lt_trans (by norm_num) (ce3Tau_gt_20_19 (x, 0)) }
  have h1I : (1 : ℝ) ∈ ce3I := ⟨by norm_num, by norm_num⟩
  let x_star : ℝ := ce3X (0, 1)
  have hYstar : ce3Y (x_star, 1) = 0 := ce3Y_props.2.1 0 1 h1I
  have hu_gt : (3 : ℝ) < |ce3U (x_star, 1)| := by
    set a := ce3S 1 (0, 1)
    set b := ce3S (-1) (0, 1)
    have ha_eq : a + ce3Phi0 a = 0 := by simpa [a] using (ce3S_props (Or.inl rfl)).1 0 1 h1I
    have hb_eq : b - ce3Phi0 b = 0 := by
      have h := (ce3S_props (Or.inr rfl)).1 0 1 h1I
      change b + -1 * 1 * ce3Phi0 b = 0 at h
      linarith
    have hmono_p : StrictMono (fun s ↦ s + ce3Phi0 s) := strictMono_of_deriv_pos fun s ↦ by
      rw [((hasDerivAt_id' s).fun_add (hasDerivAt_ce3Phi0 s)).deriv]
      linarith [(ce3Phi0'_bounds s).1]
    have hmono_m : StrictMono (fun s ↦ s - ce3Phi0 s) := strictMono_of_deriv_pos fun s ↦ by
      rw [((hasDerivAt_id' s).fun_sub (hasDerivAt_ce3Phi0 s)).deriv]
      linarith [(ce3Phi0'_bounds s).2]
    have ha_lt : a < -16 := by
      refine hmono_p.lt_iff_lt.mp ?_
      rw [ha_eq]; unfold ce3Phi0
      rw [show (100 : ℝ) + (-16 : ℝ) ^ 2 = 356 by norm_num]
      have hsq : Real.sqrt 356 < 24 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      have h144 : (6 : ℝ) < 144 / Real.sqrt 356 := by
        rw [lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]; linarith
      linarith [show 9 * (-16 : ℝ) / Real.sqrt 356 = -(144 / Real.sqrt 356) by ring]
    have hb_lt : b < 6 := by
      refine hmono_m.lt_iff_lt.mp ?_
      rw [hb_eq]; unfold ce3Phi0
      rw [show (100 : ℝ) + (6 : ℝ) ^ 2 = 136 by norm_num]
      have hsq : Real.sqrt 136 < 12 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      have h54 : (4 : ℝ) < 54 / Real.sqrt 136 := by
        rw [lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]; linarith
      linarith [show 9 * (6 : ℝ) / Real.sqrt 136 = 54 / Real.sqrt 136 by ring]
    have hu_val : ce3U (x_star, 1) = (-a - b) / 2 := by
      dsimp only [ce3U, ce3L, ce3E]
      rw [hYstar]
      change (1 * ce3Phi0 a + -1 * ce3Phi0 b) / 2 = (-a - b) / 2
      linarith
    exact lt_of_lt_of_le (by rw [hu_val]; linarith) (le_abs_self _)
  have hmax_lt : max ((1 : ℝ) + (1 : ℝ) ^ (((3 : ℝ) - 1) / 2))
      (((1 : ℝ) + (1 : ℝ) ^ (((3 : ℝ) - 1) / 2)) ^ (2 / ((3 : ℝ) - 1))) < 3 := by
    rw [show ((3 : ℝ) - 1) / 2 = 1 by norm_num, show (2 : ℝ) / (3 - 1) = 1 by norm_num,
      Real.rpow_one, Real.rpow_one]
    norm_num
  exact ⟨400 / 3, 3, 0, 0, 10 / 9, 1, 3, x_star, 1, τ₀, u₀, ce3Tau, ce3U,
    by norm_num, by norm_num, le_rfl, by norm_num, hτ₀_cd, hu₀_cd, hsol, hinit, hmax_lt,
    mem_strip_iff.mpr ⟨zero_le_one, by norm_num⟩, hu_gt⟩

end Papers.arxiv_2201_07957

end

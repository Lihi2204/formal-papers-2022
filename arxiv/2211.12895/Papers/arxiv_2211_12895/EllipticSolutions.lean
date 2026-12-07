module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksandr O. Smirnov, Aleksandra A.
   Caplieva, "The vector form of Kundu-Eckhaus equation and its simplest solutions",
   arXiv:2211.12895 (v2), https://arxiv.org/abs/2211.12895, DOI:
   https://doi.org/10.13108/2023-15-3-148. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_12895.TravelingWave
public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Jacobi Elliptic One-Phase Solutions

Formalizes Section 3.1 of `arXiv:2211.12895v2`: smooth regularity and second derivatives of the
Jacobi elliptic functions `jacobiSn`, `jacobiCn`, `jacobiDn`, the Jacobi elliptic Weierstrass
potential `u` and integration constants `\widehat{c}_1, \widehat{c}_2`, the component intensities
`u_1, u_2`, Lamé stationary Schrödinger equations, the Wronskian cubic identity connected to the
Ermakov–Pinney phase-amplitude representation, all three explicit two-component Jacobi elliptic
solution families (`(dn, cn)`, `(dn, sn)`, `(cn, sn)`) of the vector Kundu–Eckhaus and Manakov
systems, and counterexamples showing that the single-phase `\theta` expressions in
`arXiv:2211.12895v2` do not satisfy the PDE when `c_2 \ne c_3`, all proved under standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-2211.12895».contDiff_jacobiElliptic`, `second_deriv_jacobiSn`,
  `second_deriv_jacobiCn`, `second_deriv_jacobiDn`: arbitrary `ContDiff ℝ n` smoothness and exact
  second derivatives for `TauCeti.Real.jacobiSn`, `jacobiCn`, and `jacobiDn` (`k ^ 2 < 1`).
* `Papers.«arxiv-2211.12895».ellipticPotentialU`, `ellipticConstHc1`, `ellipticConstHc2`,
  `isWeierstrassODE_ellipticPotentialU`, `isUVSystem_ellipticPotentialU`, `ellipticU1`,
  `ellipticU2`, `isAppellSystem_ellipticU12`: Jacobi `sn²` Weierstrass potential, integration
  constants, and coupled `(u, v)` / Appell solutions.
* `Papers.«arxiv-2211.12895».ellipticLamePotential`, `ellipticComponentU`,
  `ellipticWronskianCubic`, `elliptic_wronskian_cubic_identity`,
  `phaseAmplitude_ellipticLame_iff`, `ellipticWronskianCubic_eq_zero_iff`,
  `ellipticWronskianCubic_both_zero_iff`: Lamé ODE, Wronskian cubic identity, Ermakov–Pinney
  characterization, and classification of the three distinct zero-Wronskian root pairs.
* `Papers.«arxiv-2211.12895».ellipticSol1P`, `ellipticSol1Q`, `isKunduEckhausSolution_ellipticSol1`,
  `isDiagonalReduction_ellipticSol1`, `isManakovSolution_ellipticSol1`,
  `ellipticSol1_linear_independent`, `ellipticSol1_printed_singlePhase_counterexample`: `(dn, cn)`
  solution family and single-phase counterexample at `k = 7 / 10, c₁ = 1, α = 0`.
* `Papers.«arxiv-2211.12895».ellipticSol2P`, `ellipticSol2Q`, `isKunduEckhausSolution_ellipticSol2`,
  `isDiagonalReduction_ellipticSol2`, `isManakovSolution_ellipticSol2`,
  `ellipticSol2_printed_singlePhase_counterexample`: `(dn, sn)` solution family and single-phase
  counterexample at `k = 1 / 2, c₁ = 0, α = 0`.
* `Papers.«arxiv-2211.12895».ellipticSol3P`, `ellipticSol3Q`, `isKunduEckhausSolution_ellipticSol3`,
  `isDiagonalReduction_ellipticSol3`, `isManakovSolution_ellipticSol3`,
  `ellipticSol3_printed_singlePhase_counterexample`: `(cn, sn)` solution family and single-phase
  counterexample at `k = 1 / 2, c₁ = 0, α = 0`.

## Source correspondence

* `manres.tex` (`arXiv:2211.12895v2`):
  * Section 3.1 (`\label{u.sn}`, `\label{uj.sn}`, `\label{eq.whp.sn}`, `\label{whpq.u}`,
    `\label{eq.Wj}`, `\label{sol.1}`, `\label{sol.2}`, `\label{sol.3}`): `ellipticPotentialU`,
    `ellipticConstHc1`, `ellipticConstHc2`, `isWeierstrassODE_ellipticPotentialU`, `ellipticU1`,
    `ellipticU2`, `ellipticLamePotential`, `ellipticWronskianCubic`,
    `elliptic_wronskian_cubic_identity`, `phaseAmplitude_ellipticLame_iff`, `ellipticSol1P`,
    `ellipticSol1Q`, `ellipticSol2P`, `ellipticSol2Q`, `ellipticSol3P`, `ellipticSol3Q`.
-/

public section

namespace Papers.arxiv_2211_12895

open Complex Matrix TauCeti.Real
open scoped ComplexConjugate

/-! ### Smoothness and second derivatives of Jacobi elliptic functions -/

private theorem contDiff_succ_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {n : ℕ} (hf : ContDiff ℝ (n + 1) f) : ContDiff ℝ n (deriv f) :=
  (contDiff_succ_iff_deriv.mp hf).2.2

private theorem contDiff_of_deriv_real {f : ℝ → ℝ} {n : ℕ}
    (hf : Differentiable ℝ f) (hdf : ContDiff ℝ n (deriv f)) : ContDiff ℝ (n + 1) f :=
  contDiff_succ_iff_deriv.mpr ⟨hf, fun h ↦ absurd h WithTop.coe_ne_top, hdf⟩

/-- For modulus `k ^ 2 < 1`, `jacobiSn k`, `jacobiCn k`, and `jacobiDn k` are $C^n$ on `ℝ` for
every `n : ℕ`. -/
theorem contDiff_jacobiElliptic {k : ℝ} (hk : k ^ 2 < 1) (n : ℕ) :
    ContDiff ℝ n (jacobiSn k) ∧ ContDiff ℝ n (jacobiCn k) ∧ ContDiff ℝ n (jacobiDn k) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, contDiff_zero]
    exact ⟨continuous_jacobiSn k, continuous_jacobiCn k, continuous_jacobiDn k⟩
  | succ m ih =>
    rcases ih with ⟨hsn, hcn, hdn⟩
    have dsn : deriv (jacobiSn k) = fun t ↦ jacobiCn k t * jacobiDn k t :=
      funext fun t ↦ (hasDerivAt_jacobiSn hk t).deriv
    have dcn : deriv (jacobiCn k) = fun t ↦ -jacobiSn k t * jacobiDn k t :=
      funext fun t ↦ (hasDerivAt_jacobiCn hk t).deriv
    have ddn : deriv (jacobiDn k) = fun t ↦ -k ^ 2 * jacobiSn k t * jacobiCn k t :=
      funext fun t ↦ (hasDerivAt_jacobiDn hk t).deriv
    exact ⟨contDiff_of_deriv_real (fun t ↦ (hasDerivAt_jacobiSn hk t).differentiableAt)
        (by rw [dsn]; exact hcn.mul hdn),
      contDiff_of_deriv_real (fun t ↦ (hasDerivAt_jacobiCn hk t).differentiableAt)
        (by rw [dcn]; exact hsn.neg.mul hdn),
      contDiff_of_deriv_real (fun t ↦ (hasDerivAt_jacobiDn hk t).differentiableAt)
        (by rw [ddn]; exact (contDiff_const.mul hsn).mul hcn)⟩

/-- Second derivative of `jacobiSn k` (`k ^ 2 < 1`):
`sn''(t; k) = (2 k² sn²(t; k) - (1 + k²)) sn(t; k)`. -/
theorem second_deriv_jacobiSn {k : ℝ} (hk : k ^ 2 < 1) (t : ℝ) :
    deriv (deriv (jacobiSn k)) t =
      (2 * k ^ 2 * jacobiSn k t ^ 2 - (1 + k ^ 2)) * jacobiSn k t := by
  have dsn : deriv (jacobiSn k) = fun τ ↦ jacobiCn k τ * jacobiDn k τ :=
    funext fun τ ↦ (hasDerivAt_jacobiSn hk τ).deriv
  have hd : HasDerivAt (fun τ ↦ jacobiCn k τ * jacobiDn k τ)
      ((-jacobiSn k t * jacobiDn k t) * jacobiDn k t +
        jacobiCn k t * (-k ^ 2 * jacobiSn k t * jacobiCn k t)) t :=
    (hasDerivAt_jacobiCn hk t).mul (hasDerivAt_jacobiDn hk t)
  rw [dsn, hd.deriv]
  have hcn2 : jacobiCn k t ^ 2 = 1 - jacobiSn k t ^ 2 := by
    linear_combination jacobiSn_sq_add_jacobiCn_sq k t
  have hdn2 : jacobiDn k t ^ 2 = 1 - k ^ 2 * jacobiSn k t ^ 2 := jacobiDn_sq hk.le t
  linear_combination -(jacobiSn k t * hdn2) - k ^ 2 * jacobiSn k t * hcn2

/-- Second derivative of `jacobiCn k` (`k ^ 2 < 1`):
`cn''(t; k) = (2 k² sn²(t; k) - 1) cn(t; k)`. -/
theorem second_deriv_jacobiCn {k : ℝ} (hk : k ^ 2 < 1) (t : ℝ) :
    deriv (deriv (jacobiCn k)) t =
      (2 * k ^ 2 * jacobiSn k t ^ 2 - 1) * jacobiCn k t := by
  have dcn : deriv (jacobiCn k) = fun τ ↦ -jacobiSn k τ * jacobiDn k τ :=
    funext fun τ ↦ (hasDerivAt_jacobiCn hk τ).deriv
  have hd : HasDerivAt (fun τ ↦ -jacobiSn k τ * jacobiDn k τ)
      (-(jacobiCn k t * jacobiDn k t) * jacobiDn k t +
        -jacobiSn k t * (-k ^ 2 * jacobiSn k t * jacobiCn k t)) t :=
    (hasDerivAt_jacobiSn hk t).neg.mul (hasDerivAt_jacobiDn hk t)
  rw [dcn, hd.deriv]
  linear_combination -(jacobiCn k t * jacobiDn_sq hk.le t)

/-- Second derivative of `jacobiDn k` (`k ^ 2 < 1`):
`dn''(t; k) = (2 k² sn²(t; k) - k²) dn(t; k)`. -/
theorem second_deriv_jacobiDn {k : ℝ} (hk : k ^ 2 < 1) (t : ℝ) :
    deriv (deriv (jacobiDn k)) t =
      (2 * k ^ 2 * jacobiSn k t ^ 2 - k ^ 2) * jacobiDn k t := by
  have ddn : deriv (jacobiDn k) = fun τ ↦ -k ^ 2 * jacobiSn k τ * jacobiCn k τ :=
    funext fun τ ↦ (hasDerivAt_jacobiDn hk τ).deriv
  have hd : HasDerivAt (fun τ ↦ -k ^ 2 * jacobiSn k τ * jacobiCn k τ)
      ((-k ^ 2 * (jacobiCn k t * jacobiDn k t)) * jacobiCn k t +
        (-k ^ 2 * jacobiSn k t) * (-jacobiSn k t * jacobiDn k t)) t :=
    ((hasDerivAt_jacobiSn hk t).const_mul (-k ^ 2)).mul (hasDerivAt_jacobiCn hk t)
  rw [ddn, hd.deriv]
  have hcn2 : jacobiCn k t ^ 2 = 1 - jacobiSn k t ^ 2 := by
    linear_combination jacobiSn_sq_add_jacobiCn_sq k t
  linear_combination -k ^ 2 * jacobiDn k t * hcn2

private theorem jacobiCn_sq_ofReal (k t : ℝ) :
    (jacobiCn k t : ℂ) ^ 2 = 1 - (jacobiSn k t : ℂ) ^ 2 := by
  have hr : jacobiCn k t ^ 2 = 1 - jacobiSn k t ^ 2 := by
    linear_combination jacobiSn_sq_add_jacobiCn_sq k t
  exact_mod_cast hr

private theorem jacobiDn_sq_ofReal {k : ℝ} (hk : k ^ 2 < 1) (t : ℝ) :
    (jacobiDn k t : ℂ) ^ 2 = 1 - (k : ℂ) ^ 2 * (jacobiSn k t : ℂ) ^ 2 := by
  exact_mod_cast jacobiDn_sq hk.le t

private theorem hasDerivAt_ofReal_comp {f : ℝ → ℝ} {v t : ℝ} (hf : HasDerivAt f v t) :
    HasDerivAt (fun τ : ℝ ↦ (f τ : ℂ)) (Complex.ofReal v) t := by
  simpa [Function.comp_def] using Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hf

private theorem hasDerivAt_ofReal_sn {k : ℝ} (hk : k ^ 2 < 1) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ (jacobiSn k τ : ℂ)) ((jacobiCn k t : ℂ) * (jacobiDn k t : ℂ)) t := by
  simpa only [Complex.ofReal_mul] using hasDerivAt_ofReal_comp (hasDerivAt_jacobiSn hk t)

private theorem hasDerivAt_ofReal_cn {k : ℝ} (hk : k ^ 2 < 1) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ (jacobiCn k τ : ℂ)) (-(jacobiSn k t : ℂ) * (jacobiDn k t : ℂ)) t := by
  simpa only [Complex.ofReal_mul, Complex.ofReal_neg] using
    hasDerivAt_ofReal_comp (hasDerivAt_jacobiCn hk t)

private theorem hasDerivAt_ofReal_dn {k : ℝ} (hk : k ^ 2 < 1) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ (jacobiDn k τ : ℂ))
      (-(k : ℂ) ^ 2 * (jacobiSn k t : ℂ) * (jacobiCn k t : ℂ)) t := by
  simpa only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_pow] using
    hasDerivAt_ofReal_comp (hasDerivAt_jacobiDn hk t)

private theorem hasDerivAt_sn_sq_ofReal {k : ℝ} (hk : k ^ 2 < 1) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ (jacobiSn k τ : ℂ) ^ 2)
      (2 * (jacobiSn k t : ℂ) * (jacobiCn k t : ℂ) * (jacobiDn k t : ℂ)) t := by
  convert (hasDerivAt_ofReal_sn hk t).pow 2 using 1; ring

private theorem second_deriv_sn_sq_ofReal {k : ℝ} (hk : k ^ 2 < 1) (t : ℝ) :
    deriv (deriv (fun τ : ℝ ↦ (jacobiSn k τ : ℂ) ^ 2)) t =
      2 - 4 * (1 + (k : ℂ) ^ 2) * (jacobiSn k t : ℂ) ^ 2 +
        6 * (k : ℂ) ^ 2 * (jacobiSn k t : ℂ) ^ 4 := by
  have hd1 : deriv (fun τ : ℝ ↦ (jacobiSn k τ : ℂ) ^ 2) =
      fun τ ↦ 2 * (jacobiSn k τ : ℂ) * (jacobiCn k τ : ℂ) * (jacobiDn k τ : ℂ) :=
    funext fun τ ↦ (hasDerivAt_sn_sq_ofReal hk τ).deriv
  have hd2 : HasDerivAt
      (fun τ : ℝ ↦ 2 * (jacobiSn k τ : ℂ) * (jacobiCn k τ : ℂ) * (jacobiDn k τ : ℂ))
      ((2 * ((jacobiCn k t : ℂ) * (jacobiDn k t : ℂ)) * (jacobiCn k t : ℂ) +
          2 * (jacobiSn k t : ℂ) * (-(jacobiSn k t : ℂ) * (jacobiDn k t : ℂ))) *
        (jacobiDn k t : ℂ) +
        2 * (jacobiSn k t : ℂ) * (jacobiCn k t : ℂ) *
          (-(k : ℂ) ^ 2 * (jacobiSn k t : ℂ) * (jacobiCn k t : ℂ))) t :=
    (((hasDerivAt_ofReal_sn hk t).const_mul 2).mul (hasDerivAt_ofReal_cn hk t)).mul
      (hasDerivAt_ofReal_dn hk t)
  rw [hd1, hd2.deriv]
  linear_combination
    (2 * (jacobiDn k t : ℂ) ^ 2 - 2 * (k : ℂ) ^ 2 * (jacobiSn k t : ℂ) ^ 2) *
      jacobiCn_sq_ofReal k t + (2 - 4 * (jacobiSn k t : ℂ) ^ 2) * jacobiDn_sq_ofReal hk t

private theorem third_deriv_sn_sq_ofReal {k : ℝ} (hk : k ^ 2 < 1) (t : ℝ) :
    deriv (deriv (deriv (fun τ : ℝ ↦ (jacobiSn k τ : ℂ) ^ 2))) t =
      (-8 * (1 + (k : ℂ) ^ 2) + 24 * (k : ℂ) ^ 2 * (jacobiSn k t : ℂ) ^ 2) *
        ((jacobiSn k t : ℂ) * (jacobiCn k t : ℂ) * (jacobiDn k t : ℂ)) := by
  have hd2 : deriv (deriv (fun τ : ℝ ↦ (jacobiSn k τ : ℂ) ^ 2)) =
      fun τ ↦ 2 - 4 * (1 + (k : ℂ) ^ 2) * (jacobiSn k τ : ℂ) ^ 2 +
        6 * (k : ℂ) ^ 2 * (jacobiSn k τ : ℂ) ^ 4 :=
    funext fun τ ↦ second_deriv_sn_sq_ofReal hk τ
  have hsq2 := hasDerivAt_sn_sq_ofReal hk t
  have hsq4 : HasDerivAt (fun τ : ℝ ↦ (jacobiSn k τ : ℂ) ^ 4)
      (4 * (jacobiSn k t : ℂ) ^ 3 * (jacobiCn k t : ℂ) * (jacobiDn k t : ℂ)) t := by
    convert hsq2.mul hsq2 using 1
    · ext τ; simp only [Pi.mul_apply]; ring
    · ring
  have hd3 : HasDerivAt
      (fun τ : ℝ ↦ 2 - 4 * (1 + (k : ℂ) ^ 2) * (jacobiSn k τ : ℂ) ^ 2 +
        6 * (k : ℂ) ^ 2 * (jacobiSn k τ : ℂ) ^ 4)
      (-(4 * (1 + (k : ℂ) ^ 2) *
          (2 * (jacobiSn k t : ℂ) * (jacobiCn k t : ℂ) * (jacobiDn k t : ℂ))) +
        6 * (k : ℂ) ^ 2 *
          (4 * (jacobiSn k t : ℂ) ^ 3 * (jacobiCn k t : ℂ) * (jacobiDn k t : ℂ))) t :=
    ((hsq2.const_mul (4 * (1 + (k : ℂ) ^ 2))).const_sub 2).add
      (hsq4.const_mul (6 * (k : ℂ) ^ 2))
  rw [hd2, hd3.deriv]; ring

/-! ### Jacobi elliptic Weierstrass potential and `(u, v)` / Appell systems -/

/-- Jacobi elliptic Weierstrass potential
`u(t) = k² sn²(t; k) + c₁² / 12 - (c₂ + c₃) / 2 - (1 + k²) / 3`. -/
noncomputable def ellipticPotentialU (k : ℝ) (c₁ c₂ c₃ : ℂ) (t : ℝ) : ℂ :=
  (k : ℂ) ^ 2 * (jacobiSn k t : ℂ) ^ 2 + c₁ ^ 2 / 12 - (c₂ + c₃) / 2 - (1 + (k : ℂ) ^ 2) / 3

theorem ellipticPotentialU_def (k : ℝ) (c₁ c₂ c₃ : ℂ) :
    ellipticPotentialU k c₁ c₂ c₃ = fun t ↦
      (k : ℂ) ^ 2 * (jacobiSn k t : ℂ) ^ 2 + c₁ ^ 2 / 12 - (c₂ + c₃) / 2 -
        (1 + (k : ℂ) ^ 2) / 3 := by rfl

@[simp, grind =] theorem ellipticPotentialU_apply (k : ℝ) (c₁ c₂ c₃ : ℂ) (t : ℝ) :
    ellipticPotentialU k c₁ c₂ c₃ t =
      (k : ℂ) ^ 2 * (jacobiSn k t : ℂ) ^ 2 + c₁ ^ 2 / 12 - (c₂ + c₃) / 2 -
        (1 + (k : ℂ) ^ 2) / 3 := by rfl

/-- First Weierstrass integration constant `ĉ₁` for `ellipticPotentialU`. -/
noncomputable def ellipticConstHc1 (k : ℝ) (c₁ c₂ c₃ : ℂ) : ℂ :=
  c₁ ^ 4 / 24 - (c₂ + c₃) * c₁ ^ 2 / 2 + 3 * (c₂ + c₃) ^ 2 / 2 -
    2 * (1 - (k : ℂ) ^ 2 + (k : ℂ) ^ 4) / 3

theorem ellipticConstHc1_def (k : ℝ) (c₁ c₂ c₃ : ℂ) :
    ellipticConstHc1 k c₁ c₂ c₃ =
      c₁ ^ 4 / 24 - (c₂ + c₃) * c₁ ^ 2 / 2 + 3 * (c₂ + c₃) ^ 2 / 2 -
        2 * (1 - (k : ℂ) ^ 2 + (k : ℂ) ^ 4) / 3 := by rfl

@[simp, grind =] theorem ellipticConstHc1_apply (k : ℝ) (c₁ c₂ c₃ : ℂ) :
    ellipticConstHc1 k c₁ c₂ c₃ =
      c₁ ^ 4 / 24 - (c₂ + c₃) * c₁ ^ 2 / 2 + 3 * (c₂ + c₃) ^ 2 / 2 -
        2 * (1 - (k : ℂ) ^ 2 + (k : ℂ) ^ 4) / 3 := by rfl

/-- Second Weierstrass integration constant `ĉ₂` for `ellipticPotentialU`. -/
noncomputable def ellipticConstHc2 (k : ℝ) (c₁ c₂ c₃ : ℂ) : ℂ :=
  -c₁ ^ 6 / 432 + (c₂ + c₃) * c₁ ^ 4 / 24 - (c₂ + c₃) ^ 2 * c₁ ^ 2 / 4 +
    (1 - (k : ℂ) ^ 2 + (k : ℂ) ^ 4) * c₁ ^ 2 / 9 + (c₂ + c₃) ^ 3 / 2 -
    2 * (c₂ + c₃) * (1 - (k : ℂ) ^ 2 + (k : ℂ) ^ 4) / 3 -
    4 * (2 - 3 * (k : ℂ) ^ 2 - 3 * (k : ℂ) ^ 4 + 2 * (k : ℂ) ^ 6) / 27

theorem ellipticConstHc2_def (k : ℝ) (c₁ c₂ c₃ : ℂ) :
    ellipticConstHc2 k c₁ c₂ c₃ =
      -c₁ ^ 6 / 432 + (c₂ + c₃) * c₁ ^ 4 / 24 - (c₂ + c₃) ^ 2 * c₁ ^ 2 / 4 +
        (1 - (k : ℂ) ^ 2 + (k : ℂ) ^ 4) * c₁ ^ 2 / 9 + (c₂ + c₃) ^ 3 / 2 -
        2 * (c₂ + c₃) * (1 - (k : ℂ) ^ 2 + (k : ℂ) ^ 4) / 3 -
        4 * (2 - 3 * (k : ℂ) ^ 2 - 3 * (k : ℂ) ^ 4 + 2 * (k : ℂ) ^ 6) / 27 := by rfl

@[simp, grind =] theorem ellipticConstHc2_apply (k : ℝ) (c₁ c₂ c₃ : ℂ) :
    ellipticConstHc2 k c₁ c₂ c₃ =
      -c₁ ^ 6 / 432 + (c₂ + c₃) * c₁ ^ 4 / 24 - (c₂ + c₃) ^ 2 * c₁ ^ 2 / 4 +
        (1 - (k : ℂ) ^ 2 + (k : ℂ) ^ 4) * c₁ ^ 2 / 9 + (c₂ + c₃) ^ 3 / 2 -
        2 * (c₂ + c₃) * (1 - (k : ℂ) ^ 2 + (k : ℂ) ^ 4) / 3 -
        4 * (2 - 3 * (k : ℂ) ^ 2 - 3 * (k : ℂ) ^ 4 + 2 * (k : ℂ) ^ 6) / 27 := by rfl

private theorem hasDerivAt_ellipticPotentialU {k : ℝ} (hk : k ^ 2 < 1) (c₁ c₂ c₃ : ℂ) (t : ℝ) :
    HasDerivAt (ellipticPotentialU k c₁ c₂ c₃)
      (2 * (k : ℂ) ^ 2 * (jacobiSn k t : ℂ) * (jacobiCn k t : ℂ) * (jacobiDn k t : ℂ)) t := by
  rw [ellipticPotentialU_def]
  convert ((((hasDerivAt_sn_sq_ofReal hk t).const_mul ((k : ℂ) ^ 2)).add_const
    (c₁ ^ 2 / 12)).sub_const ((c₂ + c₃) / 2)).sub_const ((1 + (k : ℂ) ^ 2) / 3) using 1
  ring

/-- For `k ^ 2 < 1`, `ellipticPotentialU k c₁ c₂ c₃` satisfies `IsWeierstrassODE` with constants
`ellipticConstHc1` and `ellipticConstHc2`. -/
theorem isWeierstrassODE_ellipticPotentialU {k : ℝ} (hk : k ^ 2 < 1) (c₁ c₂ c₃ : ℂ) :
    IsWeierstrassODE c₁ c₂ c₃
      (ellipticConstHc1 k c₁ c₂ c₃) (ellipticConstHc2 k c₁ c₂ c₃)
      (ellipticPotentialU k c₁ c₂ c₃) := by
  rw [isWeierstrassODE_def]
  refine ⟨fun t ↦ (hasDerivAt_ellipticPotentialU hk c₁ c₂ c₃ t).differentiableAt, fun t ↦ ?_⟩
  rw [(hasDerivAt_ellipticPotentialU hk c₁ c₂ c₃ t).deriv,
    ellipticPotentialU_apply, ellipticConstHc1_apply, ellipticConstHc2_apply]
  linear_combination
    4 * (k : ℂ) ^ 4 * (jacobiSn k t : ℂ) ^ 2 * (jacobiDn k t : ℂ) ^ 2 * jacobiCn_sq_ofReal k t +
      4 * (k : ℂ) ^ 4 * (jacobiSn k t : ℂ) ^ 2 * (1 - (jacobiSn k t : ℂ) ^ 2) *
        jacobiDn_sq_ofReal hk t

/-- Together with constant `v(t) = (c₃ - c₂) / 2`, `ellipticPotentialU k c₁ c₂ c₃` (`k ^ 2 < 1`)
solves `IsUVSystem c₁ c₂ c₃`. -/
theorem isUVSystem_ellipticPotentialU {k : ℝ} (hk : k ^ 2 < 1) (c₁ c₂ c₃ : ℂ) :
    IsUVSystem c₁ c₂ c₃ (ellipticPotentialU k c₁ c₂ c₃) (fun _ ↦ (c₃ - c₂) / 2) := by
  rw [isUVSystem_def]
  have hsn_cd : ContDiff ℝ 3 (fun t ↦ (jacobiSn k t : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_jacobiElliptic hk 3).1
  have hu_cd : ContDiff ℝ 3 (ellipticPotentialU k c₁ c₂ c₃) := by
    rw [ellipticPotentialU_def]
    exact (((contDiff_const.mul (hsn_cd.pow 2)).add contDiff_const).sub contDiff_const).sub
      contDiff_const
  refine ⟨hu_cd, contDiff_const, fun t ↦ ?_⟩
  have h1 : ContDiff ℝ 3 (fun x : ℝ ↦ (jacobiSn k x : ℂ) ^ 2) := hsn_cd.pow 2
  have hdu : deriv (ellipticPotentialU k c₁ c₂ c₃) =
      fun τ ↦ (k : ℂ) ^ 2 * deriv (fun x : ℝ ↦ (jacobiSn k x : ℂ) ^ 2) τ := by
    ext τ
    rw [(hasDerivAt_ellipticPotentialU hk c₁ c₂ c₃ τ).deriv, (hasDerivAt_sn_sq_ofReal hk τ).deriv]
    ring
  have hddu : deriv (deriv (ellipticPotentialU k c₁ c₂ c₃)) =
      fun τ ↦ (k : ℂ) ^ 2 * deriv (deriv (fun x : ℝ ↦ (jacobiSn k x : ℂ) ^ 2)) τ := by
    rw [hdu]; ext τ
    exact (((contDiff_succ_deriv h1).differentiable (by norm_num) τ).hasDerivAt.const_mul
      ((k : ℂ) ^ 2)).deriv
  have hdddu : deriv (deriv (deriv (ellipticPotentialU k c₁ c₂ c₃))) t =
      (k : ℂ) ^ 2 * deriv (deriv (deriv (fun x : ℝ ↦ (jacobiSn k x : ℂ) ^ 2))) t := by
    rw [hddu]
    have h2 := contDiff_succ_deriv (contDiff_succ_deriv h1)
    exact ((h2.differentiable (by norm_num) t).hasDerivAt.const_mul ((k : ℂ) ^ 2)).deriv
  have hdv : deriv (fun _ : ℝ ↦ (c₃ - c₂) / 2) = fun _ ↦ 0 := funext fun _ ↦ deriv_const _ _
  have hdddv : deriv (deriv (deriv (fun _ : ℝ ↦ (c₃ - c₂) / 2))) t = 0 := by simp [hdv]
  dsimp only
  rw [hdddu, third_deriv_sn_sq_ofReal hk t, (hasDerivAt_ellipticPotentialU hk c₁ c₂ c₃ t).deriv,
    congrFun hdv t, hdddv, ellipticPotentialU_apply]
  constructor <;> ring

/-- Jacobi elliptic component intensity
`u_j(t) = (k² / 2) sn²(t; k) + c₁² / 24 - c_{j+1} / 2 - (1 + k²) / 6`. -/
noncomputable def ellipticComponentU (k : ℝ) (c₁ c_next : ℂ) (t : ℝ) : ℂ :=
  ((k : ℂ) ^ 2 / 2) * (jacobiSn k t : ℂ) ^ 2 + c₁ ^ 2 / 24 - c_next / 2 - (1 + (k : ℂ) ^ 2) / 6

theorem ellipticComponentU_def (k : ℝ) (c₁ c_next : ℂ) :
    ellipticComponentU k c₁ c_next = fun t ↦
      ((k : ℂ) ^ 2 / 2) * (jacobiSn k t : ℂ) ^ 2 + c₁ ^ 2 / 24 - c_next / 2 -
        (1 + (k : ℂ) ^ 2) / 6 := by rfl

@[simp, grind =] theorem ellipticComponentU_apply (k : ℝ) (c₁ c_next : ℂ) (t : ℝ) :
    ellipticComponentU k c₁ c_next t =
      ((k : ℂ) ^ 2 / 2) * (jacobiSn k t : ℂ) ^ 2 + c₁ ^ 2 / 24 - c_next / 2 -
        (1 + (k : ℂ) ^ 2) / 6 := by rfl

/-- First Jacobi elliptic component intensity `u₁(t) = (u(t) + v) / 2`. -/
noncomputable def ellipticU1 (k : ℝ) (c₁ c₂ : ℂ) (t : ℝ) : ℂ := ellipticComponentU k c₁ c₂ t

/-- Second Jacobi elliptic component intensity `u₂(t) = (u(t) - v) / 2`. -/
noncomputable def ellipticU2 (k : ℝ) (c₁ c₃ : ℂ) (t : ℝ) : ℂ := ellipticComponentU k c₁ c₃ t

theorem ellipticU1_def (k : ℝ) (c₁ c₂ : ℂ) :
    ellipticU1 k c₁ c₂ = ellipticComponentU k c₁ c₂ := by rfl

@[simp, grind =] theorem ellipticU1_apply (k : ℝ) (c₁ c₂ : ℂ) (t : ℝ) :
    ellipticU1 k c₁ c₂ t =
      ((k : ℂ) ^ 2 / 2) * (jacobiSn k t : ℂ) ^ 2 + c₁ ^ 2 / 24 - c₂ / 2 -
        (1 + (k : ℂ) ^ 2) / 6 := by rfl

theorem ellipticU2_def (k : ℝ) (c₁ c₃ : ℂ) :
    ellipticU2 k c₁ c₃ = ellipticComponentU k c₁ c₃ := by rfl

@[simp, grind =] theorem ellipticU2_apply (k : ℝ) (c₁ c₃ : ℂ) (t : ℝ) :
    ellipticU2 k c₁ c₃ t =
      ((k : ℂ) ^ 2 / 2) * (jacobiSn k t : ℂ) ^ 2 + c₁ ^ 2 / 24 - c₃ / 2 -
        (1 + (k : ℂ) ^ 2) / 6 := by rfl

/-- The pair `(ellipticU1 k c₁ c₂, ellipticU2 k c₁ c₃)` (`k ^ 2 < 1`) satisfies `u₁ = (u + v) / 2`,
`u₂ = (u - v) / 2` and solves Appell's system `IsAppellSystem c₁ c₂ c₃`. -/
theorem isAppellSystem_ellipticU12 {k : ℝ} (hk : k ^ 2 < 1) (c₁ c₂ c₃ : ℂ) :
    (∀ t, ellipticU1 k c₁ c₂ t = (ellipticPotentialU k c₁ c₂ c₃ t + (c₃ - c₂) / 2) / 2) ∧
    (∀ t, ellipticU2 k c₁ c₃ t = (ellipticPotentialU k c₁ c₂ c₃ t - (c₃ - c₂) / 2) / 2) ∧
    IsAppellSystem c₁ c₂ c₃ (ellipticU1 k c₁ c₂) (ellipticU2 k c₁ c₃) := by
  refine ⟨fun t ↦ by simp only [ellipticU1_apply, ellipticPotentialU_apply]; ring,
    fun t ↦ by simp only [ellipticU2_apply, ellipticPotentialU_apply]; ring, ?_⟩
  rw [isUVSystem_iff_isAppellSystem]
  have hsum : (fun t ↦ ellipticU1 k c₁ c₂ t + ellipticU2 k c₁ c₃ t) =
      ellipticPotentialU k c₁ c₂ c₃ := by
    ext t; simp only [ellipticU1_apply, ellipticU2_apply, ellipticPotentialU_apply]; ring
  have hdiff : (fun t ↦ ellipticU1 k c₁ c₂ t - ellipticU2 k c₁ c₃ t) =
      fun _ ↦ (c₃ - c₂) / 2 := by
    ext t; simp only [ellipticU1_apply, ellipticU2_apply]; ring
  rw [hsum, hdiff]; exact isUVSystem_ellipticPotentialU hk c₁ c₂ c₃

/-! ### Lamé equations, Wronskian cubic identity, and Ermakov–Pinney bridge -/

/-- Lamé potential `κ_j(t) = 2 k² sn²(t; k) - 2 (1 + k²) / 3 - c₁² / 12 + c_{j+1}`. -/
noncomputable def ellipticLamePotential (k : ℝ) (c₁ c_next : ℂ) (t : ℝ) : ℂ :=
  2 * (k : ℂ) ^ 2 * (jacobiSn k t : ℂ) ^ 2 - 2 * (1 + (k : ℂ) ^ 2) / 3 - c₁ ^ 2 / 12 + c_next

theorem ellipticLamePotential_def (k : ℝ) (c₁ c_next : ℂ) :
    ellipticLamePotential k c₁ c_next = fun t ↦
      2 * (k : ℂ) ^ 2 * (jacobiSn k t : ℂ) ^ 2 - 2 * (1 + (k : ℂ) ^ 2) / 3 -
        c₁ ^ 2 / 12 + c_next := by rfl

@[simp, grind =] theorem ellipticLamePotential_apply (k : ℝ) (c₁ c_next : ℂ) (t : ℝ) :
    ellipticLamePotential k c₁ c_next t =
      2 * (k : ℂ) ^ 2 * (jacobiSn k t : ℂ) ^ 2 - 2 * (1 + (k : ℂ) ^ 2) / 3 -
        c₁ ^ 2 / 12 + c_next := by rfl

/-- Cubic polynomial in `c_{j+1}` giving the squared Wronskian `W_j²` of the Lamé equation:
`(1 / 6912) (c₁² - 12 c_{j+1} - 4 - 4 k²) (c₁² - 12 c_{j+1} + 8 - 4 k²)
(c₁² - 12 c_{j+1} - 4 + 8 k²)`. -/
noncomputable def ellipticWronskianCubic (k : ℝ) (c₁ c_next : ℂ) : ℂ :=
  (1 / 6912 : ℂ) * (c₁ ^ 2 - 12 * c_next - 4 - 4 * (k : ℂ) ^ 2) *
    (c₁ ^ 2 - 12 * c_next + 8 - 4 * (k : ℂ) ^ 2) *
    (c₁ ^ 2 - 12 * c_next - 4 + 8 * (k : ℂ) ^ 2)

theorem ellipticWronskianCubic_def (k : ℝ) (c₁ c_next : ℂ) :
    ellipticWronskianCubic k c₁ c_next =
      (1 / 6912 : ℂ) * (c₁ ^ 2 - 12 * c_next - 4 - 4 * (k : ℂ) ^ 2) *
        (c₁ ^ 2 - 12 * c_next + 8 - 4 * (k : ℂ) ^ 2) *
        (c₁ ^ 2 - 12 * c_next - 4 + 8 * (k : ℂ) ^ 2) := by rfl

@[simp, grind =] theorem ellipticWronskianCubic_apply (k : ℝ) (c₁ c_next : ℂ) :
    ellipticWronskianCubic k c₁ c_next =
      (1 / 6912 : ℂ) * (c₁ ^ 2 - 12 * c_next - 4 - 4 * (k : ℂ) ^ 2) *
        (c₁ ^ 2 - 12 * c_next + 8 - 4 * (k : ℂ) ^ 2) *
        (c₁ ^ 2 - 12 * c_next - 4 + 8 * (k : ℂ) ^ 2) := by rfl

/-- Differential-algebraic Wronskian cubic identity: for `u_j = ellipticComponentU` and
`κ_j = ellipticLamePotential`, `(1 / 2) u_j u_j'' - (1 / 4) (u_j')² - κ_j u_j²` is independent of
`t` and equals `ellipticWronskianCubic k c₁ c_next`. -/
theorem elliptic_wronskian_cubic_identity {k : ℝ} (hk : k ^ 2 < 1) (c₁ c_next : ℂ) (t : ℝ) :
    let u := ellipticComponentU k c₁ c_next
    let κ := ellipticLamePotential k c₁ c_next
    (1 / 2 : ℂ) * u t * deriv (deriv u) t - (1 / 4 : ℂ) * deriv u t ^ 2 - κ t * u t ^ 2 =
      ellipticWronskianCubic k c₁ c_next := by
  intro u κ
  have hdu_at : ∀ τ : ℝ, HasDerivAt u
      ((k : ℂ) ^ 2 * (jacobiSn k τ : ℂ) * (jacobiCn k τ : ℂ) * (jacobiDn k τ : ℂ)) τ := fun τ ↦ by
    dsimp only [u]; rw [ellipticComponentU_def]
    convert ((((hasDerivAt_sn_sq_ofReal hk τ).const_mul ((k : ℂ) ^ 2 / 2)).add_const
      (c₁ ^ 2 / 24)).sub_const (c_next / 2)).sub_const ((1 + (k : ℂ) ^ 2) / 6) using 1
    ring
  have hdu : deriv u =
      fun τ ↦ ((k : ℂ) ^ 2 / 2) * deriv (fun x : ℝ ↦ (jacobiSn k x : ℂ) ^ 2) τ := by
    ext τ; rw [(hdu_at τ).deriv, (hasDerivAt_sn_sq_ofReal hk τ).deriv]; ring
  have hddu : deriv (deriv u) t =
      ((k : ℂ) ^ 2 / 2) * deriv (deriv (fun x : ℝ ↦ (jacobiSn k x : ℂ) ^ 2)) t := by
    rw [hdu]
    have h1 : ContDiff ℝ 2 (fun x : ℝ ↦ (jacobiSn k x : ℂ) ^ 2) :=
      (Complex.ofRealCLM.contDiff.comp (contDiff_jacobiElliptic hk 2).1).pow 2
    exact (((contDiff_succ_deriv h1).differentiable (by norm_num) t).hasDerivAt.const_mul
      ((k : ℂ) ^ 2 / 2)).deriv
  rw [hddu, second_deriv_sn_sq_ofReal hk t, (hdu_at t).deriv]
  dsimp only [u, κ]
  rw [ellipticComponentU_apply, ellipticLamePotential_apply, ellipticWronskianCubic_apply]
  linear_combination
    -(1 / 4 : ℂ) * (k : ℂ) ^ 4 * (jacobiSn k t : ℂ) ^ 2 * (jacobiDn k t : ℂ) ^ 2 *
      jacobiCn_sq_ofReal k t -
    (1 / 4 : ℂ) * (k : ℂ) ^ 4 * (jacobiSn k t : ℂ) ^ 2 * (1 - (jacobiSn k t : ℂ) ^ 2) *
      jacobiDn_sq_ofReal hk t

/-- Real-valued Jacobi elliptic component intensity `u_j(t)` for connecting the Wronskian cubic
directly to `phaseAmplitudeP` and `phaseAmplitudeQ`. -/
noncomputable def ellipticComponentUReal (k c₁ c_next t : ℝ) : ℝ :=
  (k ^ 2 / 2) * jacobiSn k t ^ 2 + c₁ ^ 2 / 24 - c_next / 2 - (1 + k ^ 2) / 6

theorem ellipticComponentUReal_def (k c₁ c_next : ℝ) :
    ellipticComponentUReal k c₁ c_next = fun t ↦
      (k ^ 2 / 2) * jacobiSn k t ^ 2 + c₁ ^ 2 / 24 - c_next / 2 - (1 + k ^ 2) / 6 := by rfl

@[simp, grind =] theorem ellipticComponentUReal_apply (k c₁ c_next t : ℝ) :
    ellipticComponentUReal k c₁ c_next t =
      (k ^ 2 / 2) * jacobiSn k t ^ 2 + c₁ ^ 2 / 24 - c_next / 2 - (1 + k ^ 2) / 6 := by rfl

/-- Ermakov–Pinney characterization for the Lamé equation: when `ellipticComponentUReal` is
strictly positive on `ℝ`, `phaseAmplitudeP` and `phaseAmplitudeQ` satisfy `y'' = κ_j y` if and only
if `W² = ellipticWronskianCubic k (c₁ : ℂ) (c_next : ℂ)`. -/
theorem phaseAmplitude_ellipticLame_iff {k : ℝ} (hk : k ^ 2 < 1) (c₁ c_next : ℝ) (W : ℂ)
    (hu_pos : ∀ t, 0 < ellipticComponentUReal k c₁ c_next t) (t : ℝ) :
    let u := ellipticComponentUReal k c₁ c_next
    let κ := ellipticLamePotential k (c₁ : ℂ) (c_next : ℂ)
    (deriv (deriv (phaseAmplitudeP u W)) t = κ t * phaseAmplitudeP u W t ↔
      W ^ 2 = ellipticWronskianCubic k (c₁ : ℂ) (c_next : ℂ)) ∧
    (deriv (deriv (phaseAmplitudeQ u W)) t = κ t * phaseAmplitudeQ u W t ↔
      W ^ 2 = ellipticWronskianCubic k (c₁ : ℂ) (c_next : ℂ)) := by
  intro u κ
  have hu_cd : ContDiff ℝ 2 u := by
    dsimp only [u]; rw [ellipticComponentUReal_def]
    exact (((contDiff_const.mul ((contDiff_jacobiElliptic hk 2).1.pow 2)).add
      contDiff_const).sub contDiff_const).sub contDiff_const
  obtain ⟨hp_iff, hq_iff⟩ := phaseAmplitude_second_deriv_eq_iff u W κ hu_pos hu_cd t
  let uc := ellipticComponentU k (c₁ : ℂ) (c_next : ℂ)
  have huc_eq : uc = fun τ ↦ (u τ : ℂ) := by
    ext τ
    simp only [uc, u, ellipticComponentU_apply, ellipticComponentUReal_apply,
      Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_pow, Complex.ofReal_one, Complex.ofReal_ofNat]
  have hu_diff : Differentiable ℝ u := hu_cd.differentiable (by norm_num)
  have hdu_diff : Differentiable ℝ (deriv u) :=
    (contDiff_succ_deriv hu_cd).differentiable (by norm_num)
  have hduc : ∀ τ, deriv uc τ = Complex.ofReal (deriv u τ) := fun τ ↦ by
    rw [huc_eq]; exact (hasDerivAt_ofReal_comp (hu_diff τ).hasDerivAt).deriv
  have hdduc : deriv (deriv uc) t = Complex.ofReal (deriv (deriv u) t) := by
    rw [funext hduc]; exact (hasDerivAt_ofReal_comp (hdu_diff t).hasDerivAt).deriv
  have hcub := elliptic_wronskian_cubic_identity hk (c₁ : ℂ) (c_next : ℂ) t
  dsimp only at hcub
  rw [show ellipticComponentU k (c₁ : ℂ) (c_next : ℂ) = uc from rfl,
    hdduc, hduc t, congrFun huc_eq t] at hcub
  dsimp only [κ] at hp_iff hq_iff ⊢
  rw [hcub] at hp_iff hq_iff
  exact ⟨hp_iff, hq_iff⟩

/-- Root characterization of `ellipticWronskianCubic k c₁ c_next = 0`: `c_next` equals one of the
three Lamé branch values `(c₁² + 8 - 4 k²) / 12`, `(c₁² + 8 k² - 4) / 12`, or
`(c₁² - 4 k² - 4) / 12`. -/
theorem ellipticWronskianCubic_eq_zero_iff (k : ℝ) (c₁ c_next : ℂ) :
    ellipticWronskianCubic k c₁ c_next = 0 ↔
      c_next = (c₁ ^ 2 + 8 - 4 * (k : ℂ) ^ 2) / 12 ∨
      c_next = (c₁ ^ 2 + 8 * (k : ℂ) ^ 2 - 4) / 12 ∨
      c_next = (c₁ ^ 2 - 4 * (k : ℂ) ^ 2 - 4) / 12 := by
  rw [ellipticWronskianCubic_apply]
  have hc6912 : (1 / 6912 : ℂ) ≠ 0 := by norm_num
  simp only [mul_assoc, mul_eq_zero, hc6912, false_or]
  have h1 : c₁ ^ 2 - 12 * c_next - 4 - 4 * (k : ℂ) ^ 2 = 0 ↔
      c_next = (c₁ ^ 2 - 4 * (k : ℂ) ^ 2 - 4) / 12 := by
    constructor <;> intro h <;> [linear_combination -(1 / 12 : ℂ) * h; linear_combination -12 * h]
  have h2 : c₁ ^ 2 - 12 * c_next + 8 - 4 * (k : ℂ) ^ 2 = 0 ↔
      c_next = (c₁ ^ 2 + 8 - 4 * (k : ℂ) ^ 2) / 12 := by
    constructor <;> intro h <;> [linear_combination -(1 / 12 : ℂ) * h; linear_combination -12 * h]
  have h3 : c₁ ^ 2 - 12 * c_next - 4 + 8 * (k : ℂ) ^ 2 = 0 ↔
      c_next = (c₁ ^ 2 + 8 * (k : ℂ) ^ 2 - 4) / 12 := by
    constructor <;> intro h <;> [linear_combination -(1 / 12 : ℂ) * h; linear_combination -12 * h]
  rw [h1, h2, h3]; tauto

/-- Classification of distinct pairs `(c₂, c₃)` (`c₂ ≠ c₃`) for which both Wronskian cubics vanish:
up to swapping `c₂` and `c₃`, there are three unordered pairs of Lamé branch roots. -/
theorem ellipticWronskianCubic_both_zero_iff (k : ℝ) (c₁ c₂ c₃ : ℂ) :
    (ellipticWronskianCubic k c₁ c₂ = 0 ∧ ellipticWronskianCubic k c₁ c₃ = 0 ∧ c₂ ≠ c₃) ↔
      c₂ ≠ c₃ ∧
      let r₁ := (c₁ ^ 2 + 8 - 4 * (k : ℂ) ^ 2) / 12
      let r₂ := (c₁ ^ 2 + 8 * (k : ℂ) ^ 2 - 4) / 12
      let r₃ := (c₁ ^ 2 - 4 * (k : ℂ) ^ 2 - 4) / 12
      ((c₂ = r₁ ∧ c₃ = r₂) ∨ (c₂ = r₂ ∧ c₃ = r₁) ∨
       (c₂ = r₁ ∧ c₃ = r₃) ∨ (c₂ = r₃ ∧ c₃ = r₁) ∨
       (c₂ = r₂ ∧ c₃ = r₃) ∨ (c₂ = r₃ ∧ c₃ = r₂)) := by
  rw [ellipticWronskianCubic_eq_zero_iff, ellipticWronskianCubic_eq_zero_iff]
  dsimp only
  constructor
  · rintro ⟨h2, h3, hne⟩
    refine ⟨hne, ?_⟩
    rcases h2 with rfl | rfl | rfl <;> rcases h3 with rfl | rfl | rfl <;>
      first | exact absurd rfl hne | tauto
  · rintro ⟨hne, hpairs⟩
    rcases hpairs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto

/-! ### Common helpers for the three zero-Wronskian Jacobi elliptic families -/

private theorem hasDerivAt_cexp_comp_ell {f : ℝ → ℂ} {v : ℂ} {t : ℝ} (hf : HasDerivAt f v t) :
    HasDerivAt (fun τ ↦ Complex.exp (f τ)) (Complex.exp (f t) * v) t :=
  (Complex.hasDerivAt_exp (f t)).comp t hf

private theorem hasDerivAt_fin2_ell {f₀ f₁ : ℝ → ℂ} {v₀ v₁ : ℂ} {t : ℝ}
    (h0 : HasDerivAt f₀ v₀ t) (h1 : HasDerivAt f₁ v₁ t) :
    HasDerivAt (fun τ ↦ ![f₀ τ, f₁ τ]) ![v₀, v₁] t := by
  have h := (h0.smul_const (![1, 0] : Fin 2 → ℂ)).add (h1.smul_const (![0, 1] : Fin 2 → ℂ))
  convert h using 1
  · ext τ j; fin_cases j <;> simp
  · ext j; fin_cases j <;> simp

private theorem dotProduct_fin2_ell (u v : Fin 2 → ℂ) :
    dotProduct u v = u 0 * v 0 + u 1 * v 1 := by
  simp [dotProduct, Fin.sum_univ_two]

private theorem zeroWronskian_travelingWave_eq
    (σ₁ σ₂ c₁ α : ℝ) {m₁ m₂ : ℝ} (c₂ c₃ : ℂ) (a₁ a₂ : ℝ → ℂ) (Sr : ℝ → ℝ) (θ₁ θ₂ : ℝ → ℝ → ℝ)
    (p q : ℝ → ℝ → Fin 2 → ℂ)
    (ha1 : ContDiff ℝ 2 a₁) (ha2 : ContDiff ℝ 2 a₂)
    (hc2 : star c₂ = c₂) (hc3 : star c₃ = c₃)
    (hst1 : ∀ t, a₁ t = (σ₁ : ℂ) * star (a₁ t)) (hst2 : ∀ t, a₂ t = (σ₂ : ℂ) * star (a₂ t))
    (hS : ∀ τ, a₁ τ * a₁ τ + a₂ τ * a₂ τ = (Sr τ : ℂ))
    (hθ1 : ∀ t z, θ₁ t z = (c₁ / 2) * t + m₁ * z + α * ∫ τ in (0 : ℝ)..(t - c₁ * z), Sr τ)
    (hθ2 : ∀ t z, θ₂ t z = (c₁ / 2) * t + m₂ * z + α * ∫ τ in (0 : ℝ)..(t - c₁ * z), Sr τ)
    (hm1 : (m₁ : ℂ) = 2 * c₂ + c₃ - (c₁ : ℂ) ^ 2 / 2)
    (hm2 : (m₂ : ℂ) = c₂ + 2 * c₃ - (c₁ : ℂ) ^ 2 / 2)
    (hp_def : ∀ t z, p t z =
      ![a₁ (t - c₁ * z) * Complex.exp (Complex.I * (θ₁ t z : ℂ)),
        a₂ (t - c₁ * z) * Complex.exp (Complex.I * (θ₂ t z : ℂ))])
    (hq_def : ∀ t z, q t z 0 = (σ₁ : ℂ) * star (p t z 0) ∧ q t z 1 = (σ₂ : ℂ) * star (p t z 1)) :
    p = travelingWaveP c₁ c₂ c₃ (α : ℂ) a₁ a₂ a₁ a₂ ∧
    q = travelingWaveQ c₁ c₂ c₃ (α : ℂ) a₁ a₂ a₁ a₂ := by
  let S : ℝ → ℂ := fun τ ↦ a₁ τ * a₁ τ + a₂ τ * a₂ τ
  have hIS : ∀ T : ℝ, ∫ τ in (0 : ℝ)..T, S τ = Complex.ofReal (∫ τ in (0 : ℝ)..T, Sr τ) :=
    fun T ↦ by dsimp only [S]; simp_rw [hS]; exact intervalIntegral.integral_ofReal
  let Wtot : ℂ := deriv a₁ 0 * a₁ 0 - a₁ 0 * deriv a₁ 0 + (deriv a₂ 0 * a₂ 0 - a₂ 0 * deriv a₂ 0)
  have hW : Wtot = 0 := by dsimp only [Wtot]; ring
  have hph1 : ∀ t z, (θ₁ t z : ℂ) = travelingWavePhase c₁ (α : ℂ) (2 * c₂ + c₃) S Wtot t z :=
    fun t z ↦ by
      rw [hθ1 t z, travelingWavePhase_apply, hIS (t - c₁ * z), hW]
      generalize ∫ τ in (0 : ℝ)..(t - c₁ * z), Sr τ = Iv
      simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat,
        hm1]
      ring
  have hph2 : ∀ t z, (θ₂ t z : ℂ) = travelingWavePhase c₁ (α : ℂ) (c₂ + 2 * c₃) S Wtot t z :=
    fun t z ↦ by
      rw [hθ2 t z, travelingWavePhase_apply, hIS (t - c₁ * z), hW]
      generalize ∫ τ in (0 : ℝ)..(t - c₁ * z), Sr τ = Iv
      simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat,
        hm2]
      ring
  have hp_eq : p = travelingWaveP c₁ c₂ c₃ (α : ℂ) a₁ a₂ a₁ a₂ := by
    ext t z j; rw [hp_def t z, travelingWaveP_def]; fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      exact congrArg (fun θ ↦ a₁ (t - c₁ * z) * Complex.exp (Complex.I * θ)) (hph1 t z)
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
      exact congrArg (fun θ ↦ a₂ (t - c₁ * z) * Complex.exp (Complex.I * θ)) (hph2 t z)
  refine ⟨hp_eq, ?_⟩
  have hdiag := isDiagonalReduction_travelingWave σ₁ σ₂ c₁ c₂ c₃ (α : ℂ) a₁ a₂ a₁ a₂
    (ha1.differentiable (by norm_num) 0) (ha2.differentiable (by norm_num) 0)
    hc2 hc3 (by simp) hst1 hst2
  rw [isDiagonalReduction_def] at hdiag
  ext t z j; fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, (hq_def t z).1, hp_eq]
    exact (hdiag t z).1.symm
  · simp only [Fin.mk_one, Fin.isValue, (hq_def t z).2, hp_eq]
    exact (hdiag t z).2.symm

private theorem singlePhase_manakov_not_solution
    (c₁ m₁ m₂ σ₁ σ₂ t₀ : ℝ) (c₂ c₃ : ℂ) (hp₁ hp₂ : ℝ → ℂ) (p q : ℝ → ℝ → Fin 2 → ℂ)
    (hode : IsReducedLinearODE (c₁ : ℂ) c₂ c₃ hp₁ hp₂ hp₁ hp₂)
    (hst1 : ∀ t, hp₁ t = (σ₁ : ℂ) * star (hp₁ t))
    (hst2 : ∀ t, hp₂ t = (σ₂ : ℂ) * star (hp₂ t))
    (hm2 : (m₂ : ℂ) = c₂ + 2 * c₃ - (c₁ : ℂ) ^ 2 / 2)
    (hm : m₁ ≠ m₂) (hp2_ne : hp₂ t₀ ≠ 0)
    (hp_def : ∀ t z, p t z =
      let E := Complex.exp (Complex.I * (((c₁ / 2) * t + m₁ * z : ℝ) : ℂ))
      ![hp₁ (t - c₁ * z) * E, hp₂ (t - c₁ * z) * E])
    (hq_def : ∀ t z, q t z 0 = (σ₁ : ℂ) * star (p t z 0) ∧ q t z 1 = (σ₂ : ℂ) * star (p t z 1)) :
    ¬ IsKunduEckhausSolution 0 p q := by
  intro hsol
  rw [isReducedLinearODE_def] at hode
  rcases hode with ⟨hp1_cd, hp2_cd, _, _, hode_pt⟩
  have hode2 : deriv (deriv hp₂) t₀ =
      (2 * (hp₁ t₀ * ((σ₁ : ℂ) * star (hp₁ t₀)) + hp₂ t₀ * ((σ₂ : ℂ) * star (hp₂ t₀))) +
        (m₂ : ℂ) + (c₁ : ℂ) ^ 2 / 4) * hp₂ t₀ := by
    rw [← hst1 t₀, ← hst2 t₀, (hode_pt t₀).2.1, hm2]; ring
  rw [isKunduEckhausSolution_def] at hsol
  have hpde := congrFun ((hsol.2.2 t₀ 0).1) 1
  have hp1_d1 : Differentiable ℝ hp₁ := hp1_cd.differentiable (by norm_num)
  have hp2_d1 : Differentiable ℝ hp₂ := hp2_cd.differentiable (by norm_num)
  have hp1_d2 : Differentiable ℝ (deriv hp₁) :=
    (contDiff_succ_deriv hp1_cd).differentiable (by norm_num)
  have hp2_d2 : Differentiable ℝ (deriv hp₂) :=
    (contDiff_succ_deriv hp2_cd).differentiable (by norm_num)
  let Et : ℝ → ℂ := fun τ ↦ Complex.exp (Complex.I * (((c₁ / 2) * τ : ℝ) : ℂ))
  have hEt : ∀ τ : ℝ, HasDerivAt Et (Et τ * (Complex.I * ((c₁ : ℂ) / 2))) τ := fun τ ↦ by
    have hlin : HasDerivAt (fun x : ℝ ↦ ((c₁ / 2) * x : ℝ)) (c₁ / 2) τ := by
      simpa using (hasDerivAt_id τ).const_mul (c₁ / 2)
    have hc : HasDerivAt (fun x : ℝ ↦ (((c₁ / 2) * x : ℝ) : ℂ)) ((c₁ : ℂ) / 2) τ := by
      simpa only [Complex.ofReal_div, Complex.ofReal_ofNat] using hasDerivAt_ofReal_comp hlin
    exact hasDerivAt_cexp_comp_ell (hc.const_mul Complex.I)
  have hp_t0 : (fun τ : ℝ ↦ p τ 0) = fun τ ↦ ![hp₁ τ * Et τ, hp₂ τ * Et τ] := by
    ext τ j; rw [hp_def τ 0]; fin_cases j <;> simp [Et]
  let g₀ : ℝ → ℂ := fun τ ↦ (deriv hp₁ τ + Complex.I * ((c₁ : ℂ) / 2) * hp₁ τ) * Et τ
  let g₁ : ℝ → ℂ := fun τ ↦ (deriv hp₂ τ + Complex.I * ((c₁ : ℂ) / 2) * hp₂ τ) * Et τ
  have hg₀ : ∀ τ, HasDerivAt (fun x ↦ hp₁ x * Et x) (g₀ τ) τ := fun τ ↦ by
    convert (hp1_d1 τ).hasDerivAt.mul (hEt τ) using 1; dsimp only [g₀]; ring
  have hg₁ : ∀ τ, HasDerivAt (fun x ↦ hp₂ x * Et x) (g₁ τ) τ := fun τ ↦ by
    convert (hp2_d1 τ).hasDerivAt.mul (hEt τ) using 1; dsimp only [g₁]; ring
  have hdt_eq : ∀ τ, dt p τ 0 = ![g₀ τ, g₁ τ] := fun τ ↦ by
    rw [dt_def, hp_t0]; exact (hasDerivAt_fin2_ell (hg₀ τ) (hg₁ τ)).deriv
  have hdg₀ : DifferentiableAt ℝ g₀ t₀ :=
    ((hp1_d2 t₀).add ((differentiableAt_const _).mul (hp1_d1 t₀))).mul (hEt t₀).differentiableAt
  have hdg₁ : HasDerivAt g₁
      ((deriv (deriv hp₂) t₀ + Complex.I * (c₁ : ℂ) * deriv hp₂ t₀ -
        ((c₁ : ℂ) ^ 2 / 4) * hp₂ t₀) * Et t₀) t₀ := by
    have hamp : HasDerivAt (fun τ ↦ deriv hp₂ τ + Complex.I * ((c₁ : ℂ) / 2) * hp₂ τ)
        (deriv (deriv hp₂) t₀ + Complex.I * ((c₁ : ℂ) / 2) * deriv hp₂ t₀) t₀ :=
      (hp2_d2 t₀).hasDerivAt.add ((hp2_d1 t₀).hasDerivAt.const_mul (Complex.I * ((c₁ : ℂ) / 2)))
    have hprod : HasDerivAt g₁
        ((deriv (deriv hp₂) t₀ + Complex.I * ((c₁ : ℂ) / 2) * deriv hp₂ t₀) * Et t₀ +
          (deriv hp₂ t₀ + Complex.I * ((c₁ : ℂ) / 2) * hp₂ t₀) *
            (Et t₀ * (Complex.I * ((c₁ : ℂ) / 2)))) t₀ :=
      hamp.mul (hEt t₀)
    convert hprod using 1
    linear_combination -((c₁ : ℂ) ^ 2 / 4) * hp₂ t₀ * Et t₀ * Complex.I_sq
  have hdtt_val : dtt p t₀ 0 1 =
      (deriv (deriv hp₂) t₀ + Complex.I * (c₁ : ℂ) * deriv hp₂ t₀ -
        ((c₁ : ℂ) ^ 2 / 4) * hp₂ t₀) * Et t₀ := by
    rw [dtt_def, funext hdt_eq, (hasDerivAt_fin2_ell hdg₀.hasDerivAt hdg₁).deriv]; simp
  let Ez : ℝ → ℂ := fun ζ ↦ Complex.exp (Complex.I * (((c₁ / 2) * t₀ + m₁ * ζ : ℝ) : ℂ))
  have hEz0 : Ez 0 = Et t₀ := by simp [Ez, Et]
  have hEz : HasDerivAt Ez (Ez 0 * (Complex.I * (m₁ : ℂ))) 0 := by
    have hlin : HasDerivAt (fun ζ : ℝ ↦ (c₁ / 2) * t₀ + m₁ * ζ) m₁ 0 := by
      simpa using ((hasDerivAt_id 0).const_mul m₁).const_add ((c₁ / 2) * t₀)
    exact hasDerivAt_cexp_comp_ell ((hasDerivAt_ofReal_comp hlin).const_mul Complex.I)
  have hlinz : HasDerivAt (fun ζ : ℝ ↦ t₀ - c₁ * ζ) (-c₁) 0 := by
    simpa using ((hasDerivAt_id 0).const_mul c₁).const_sub t₀
  have hz0 : DifferentiableAt ℝ (fun ζ : ℝ ↦ hp₁ (t₀ - c₁ * ζ) * Ez ζ) 0 :=
    ((hp1_d1 (t₀ - c₁ * 0)).comp 0 hlinz.differentiableAt).mul hEz.differentiableAt
  have hz1 : HasDerivAt (fun ζ : ℝ ↦ hp₂ (t₀ - c₁ * ζ) * Ez ζ)
      ((-(c₁ : ℂ) * deriv hp₂ t₀ + Complex.I * (m₁ : ℂ) * hp₂ t₀) * Et t₀) 0 := by
    have h0 : t₀ - c₁ * 0 = t₀ := by ring
    have ha2 : HasDerivAt (fun ζ : ℝ ↦ hp₂ (t₀ - c₁ * ζ)) ((-c₁ : ℝ) • deriv hp₂ t₀) 0 := by
      have hs := (hp2_d1 (t₀ - c₁ * 0)).hasDerivAt.scomp 0 hlinz
      rw [h0] at hs; simpa only [Function.comp_def] using hs
    convert ha2.mul (show HasDerivAt (fun ζ ↦ Ez ζ) _ 0 from hEz) using 1
    rw [hEz0]; simp [Complex.real_smul]; ring
  have hp_z0 : (fun ζ : ℝ ↦ p t₀ ζ) =
      fun ζ : ℝ ↦ ![hp₁ (t₀ - c₁ * ζ) * Ez ζ, hp₂ (t₀ - c₁ * ζ) * Ez ζ] :=
    funext fun ζ ↦ hp_def t₀ ζ
  have hdz_val : dz p t₀ 0 1 =
      (-(c₁ : ℂ) * deriv hp₂ t₀ + Complex.I * (m₁ : ℂ) * hp₂ t₀) * Et t₀ := by
    rw [dz_def, hp_z0, (hasDerivAt_fin2_ell hz0.hasDerivAt hz1).deriv]; simp
  have hpq_val : dotProduct (p t₀ 0) (q t₀ 0) =
      hp₁ t₀ * ((σ₁ : ℂ) * star (hp₁ t₀)) + hp₂ t₀ * ((σ₂ : ℂ) * star (hp₂ t₀)) := by
    rw [dotProduct_fin2_ell, (hq_def t₀ 0).1, (hq_def t₀ 0).2, congrFun hp_t0 t₀]
    have hEt_star : star (Et t₀) = Complex.exp (-Complex.I * (((c₁ / 2) * t₀ : ℝ) : ℂ)) := by
      dsimp only [Et]; rw [Complex.star_def, ← Complex.exp_conj, ← Complex.star_def]
      congr 1; simp only [star_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_I]; ring
    have hEt_unit : Et t₀ * star (Et t₀) = 1 := by
      rw [hEt_star]; dsimp only [Et]; rw [← Complex.exp_add]
      have harg : Complex.I * (((c₁ / 2) * t₀ : ℝ) : ℂ) +
          -Complex.I * (((c₁ / 2) * t₀ : ℝ) : ℂ) = 0 := by ring
      rw [harg, Complex.exp_zero]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, star_mul]
    linear_combination
      (hp₁ t₀ * ((σ₁ : ℂ) * star (hp₁ t₀)) + hp₂ t₀ * ((σ₂ : ℂ) * star (hp₂ t₀))) * hEt_unit
  have hp1_val : p t₀ 0 1 = hp₂ t₀ * Et t₀ := by rw [congrFun hp_t0 t₀]; simp
  simp only [Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul, mul_zero, zero_mul,
    zero_pow (by norm_num : 2 ≠ 0), sub_zero, add_zero] at hpde
  change Complex.I * dz p t₀ 0 1 =
      -dtt p t₀ 0 1 + 2 * dotProduct (p t₀ 0) (q t₀ 0) * p t₀ 0 1 at hpde
  rw [hdz_val, hdtt_val, hpq_val, hp1_val, hode2] at hpde
  have hprod_zero : ((m₂ : ℂ) - (m₁ : ℂ)) * hp₂ t₀ * Et t₀ = 0 := by
    linear_combination hpde - (m₁ : ℂ) * hp₂ t₀ * Et t₀ * Complex.I_sq
  have hEt_ne : Et t₀ ≠ 0 := Complex.exp_ne_zero _
  have hm_ne : (m₂ : ℂ) - (m₁ : ℂ) ≠ 0 :=
    sub_ne_zero.mpr (Complex.ofReal_inj.not.mpr hm.symm)
  exact mul_ne_zero (mul_ne_zero hm_ne hp2_ne) hEt_ne hprod_zero

/-! ### Stationary building blocks (`dn`, `cn`, `sn`) -/

/-- Stationary `dn` amplitude `(i / √2) dn(t; k)`. -/
noncomputable def ellipticAmpDn (k t : ℝ) : ℂ :=
  (Complex.I / (Real.sqrt 2 : ℂ)) * (jacobiDn k t : ℂ)

/-- Stationary `cn` amplitude `(i k / √2) cn(t; k)`. -/
noncomputable def ellipticAmpCn (k t : ℝ) : ℂ :=
  (Complex.I * (k : ℂ) / (Real.sqrt 2 : ℂ)) * (jacobiCn k t : ℂ)

/-- Stationary `sn` amplitude `(k / √2) sn(t; k)`. -/
noncomputable def ellipticAmpSn (k t : ℝ) : ℂ :=
  ((k : ℂ) / (Real.sqrt 2 : ℂ)) * (jacobiSn k t : ℂ)

theorem ellipticAmpDn_def (k : ℝ) :
    ellipticAmpDn k = fun t ↦ (Complex.I / (Real.sqrt 2 : ℂ)) * (jacobiDn k t : ℂ) := by rfl

@[simp, grind =] theorem ellipticAmpDn_apply (k t : ℝ) :
    ellipticAmpDn k t = (Complex.I / (Real.sqrt 2 : ℂ)) * (jacobiDn k t : ℂ) := by rfl

theorem ellipticAmpCn_def (k : ℝ) :
    ellipticAmpCn k =
      fun t ↦ (Complex.I * (k : ℂ) / (Real.sqrt 2 : ℂ)) * (jacobiCn k t : ℂ) := by rfl

@[simp, grind =] theorem ellipticAmpCn_apply (k t : ℝ) :
    ellipticAmpCn k t = (Complex.I * (k : ℂ) / (Real.sqrt 2 : ℂ)) * (jacobiCn k t : ℂ) := by rfl

theorem ellipticAmpSn_def (k : ℝ) :
    ellipticAmpSn k = fun t ↦ ((k : ℂ) / (Real.sqrt 2 : ℂ)) * (jacobiSn k t : ℂ) := by rfl

@[simp, grind =] theorem ellipticAmpSn_apply (k t : ℝ) :
    ellipticAmpSn k t = ((k : ℂ) / (Real.sqrt 2 : ℂ)) * (jacobiSn k t : ℂ) := by rfl

private theorem ellipticAmp_props {k : ℝ} (hk : k ^ 2 < 1) :
    ContDiff ℝ 2 (ellipticAmpDn k) ∧
    ContDiff ℝ 2 (ellipticAmpCn k) ∧
    ContDiff ℝ 2 (ellipticAmpSn k) ∧
    (∀ t, ellipticAmpDn k t * ellipticAmpDn k t =
      ((k : ℂ) ^ 2 * (jacobiSn k t : ℂ) ^ 2 - 1) / 2) ∧
    (∀ t, ellipticAmpCn k t * ellipticAmpCn k t =
      ((k : ℂ) ^ 2 * (jacobiSn k t : ℂ) ^ 2 - (k : ℂ) ^ 2) / 2) ∧
    (∀ t, ellipticAmpSn k t * ellipticAmpSn k t =
      ((k : ℂ) ^ 2 * (jacobiSn k t : ℂ) ^ 2) / 2) ∧
    (∀ t, deriv (deriv (ellipticAmpDn k)) t =
      (2 * (k : ℂ) ^ 2 * (jacobiSn k t : ℂ) ^ 2 - (k : ℂ) ^ 2) * ellipticAmpDn k t) ∧
    (∀ t, deriv (deriv (ellipticAmpCn k)) t =
      (2 * (k : ℂ) ^ 2 * (jacobiSn k t : ℂ) ^ 2 - 1) * ellipticAmpCn k t) ∧
    (∀ t, deriv (deriv (ellipticAmpSn k)) t =
      (2 * (k : ℂ) ^ 2 * (jacobiSn k t : ℂ) ^ 2 - (1 + (k : ℂ) ^ 2)) * ellipticAmpSn k t) ∧
    (∀ t, ellipticAmpDn k t = ((-1 : ℝ) : ℂ) * star (ellipticAmpDn k t)) ∧
    (∀ t, ellipticAmpCn k t = ((-1 : ℝ) : ℂ) * star (ellipticAmpCn k t)) ∧
    (∀ t, ellipticAmpSn k t = ((1 : ℝ) : ℂ) * star (ellipticAmpSn k t)) := by
  rcases contDiff_jacobiElliptic hk 2 with ⟨hsn, hcn, hdn⟩
  have hsn_c : ContDiff ℝ 2 (fun t ↦ (jacobiSn k t : ℂ)) := Complex.ofRealCLM.contDiff.comp hsn
  have hcn_c : ContDiff ℝ 2 (fun t ↦ (jacobiCn k t : ℂ)) := Complex.ofRealCLM.contDiff.comp hcn
  have hdn_c : ContDiff ℝ 2 (fun t ↦ (jacobiDn k t : ℂ)) := Complex.ofRealCLM.contDiff.comp hdn
  have hsqrt2_ne : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsqrt2_sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have const_second_deriv : ∀ (α : ℂ) (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (t : ℝ),
      deriv (deriv (fun τ ↦ α * (f τ : ℂ))) t = α * Complex.ofReal (deriv (deriv f) t) := by
    intro α f hf t
    have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
    have hf2 : Differentiable ℝ (deriv f) := (contDiff_succ_deriv hf).differentiable (by norm_num)
    have hd1 : deriv (fun τ ↦ α * (f τ : ℂ)) = fun τ ↦ α * Complex.ofReal (deriv f τ) :=
      funext fun τ ↦ ((hasDerivAt_ofReal_comp (hf1 τ).hasDerivAt).const_mul α).deriv
    rw [hd1]
    exact ((hasDerivAt_ofReal_comp (hf2 t).hasDerivAt).const_mul α).deriv
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ellipticAmpDn_def]; exact contDiff_const.mul hdn_c
  · rw [ellipticAmpCn_def]; exact contDiff_const.mul hcn_c
  · rw [ellipticAmpSn_def]; exact contDiff_const.mul hsn_c
  · intro t; rw [ellipticAmpDn_apply]; field_simp; rw [hsqrt2_sq]
    linear_combination 2 * (jacobiDn k t : ℂ) ^ 2 * Complex.I_sq - 2 * jacobiDn_sq_ofReal hk t
  · intro t; rw [ellipticAmpCn_apply]; field_simp; rw [hsqrt2_sq]
    linear_combination
      2 * (k : ℂ) ^ 2 * (jacobiCn k t : ℂ) ^ 2 * Complex.I_sq -
        2 * (k : ℂ) ^ 2 * jacobiCn_sq_ofReal k t
  · intro t; rw [ellipticAmpSn_apply]; field_simp; rw [hsqrt2_sq]; ring
  · intro t
    have hd : deriv (deriv (ellipticAmpDn k)) t =
        (Complex.I / (Real.sqrt 2 : ℂ)) * Complex.ofReal (deriv (deriv (jacobiDn k)) t) :=
      const_second_deriv _ _ hdn t
    rw [hd, second_deriv_jacobiDn hk t, ellipticAmpDn_apply]
    simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_ofNat]
    ring
  · intro t
    have hd : deriv (deriv (ellipticAmpCn k)) t =
        (Complex.I * (k : ℂ) / (Real.sqrt 2 : ℂ)) * Complex.ofReal (deriv (deriv (jacobiCn k)) t) :=
      const_second_deriv _ _ hcn t
    rw [hd, second_deriv_jacobiCn hk t, ellipticAmpCn_apply]
    simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_one,
      Complex.ofReal_ofNat]
    ring
  · intro t
    have hd : deriv (deriv (ellipticAmpSn k)) t =
        ((k : ℂ) / (Real.sqrt 2 : ℂ)) * Complex.ofReal (deriv (deriv (jacobiSn k)) t) :=
      const_second_deriv _ _ hsn t
    rw [hd, second_deriv_jacobiSn hk t, ellipticAmpSn_apply]
    simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_pow,
      Complex.ofReal_one, Complex.ofReal_ofNat]
    ring
  · intro t; rw [ellipticAmpDn_apply]
    simp only [star_mul, star_div₀, Complex.star_def, Complex.conj_I, Complex.conj_ofReal,
      Complex.ofReal_neg, Complex.ofReal_one]; ring
  · intro t; rw [ellipticAmpCn_apply]
    simp only [star_mul, star_div₀, Complex.star_def, Complex.conj_I, Complex.conj_ofReal,
      Complex.ofReal_neg, Complex.ofReal_one]; ring
  · intro t; rw [ellipticAmpSn_apply]
    simp only [star_mul, star_div₀, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_one]; ring

/-! ### Family 1 (`dn`, `cn`) -/

/-- First zero-Wronskian Lamé branch parameter `(c₁² + 8 - 4 k²) / 12`. -/
noncomputable def ellipticSol1C2 (k c₁ : ℝ) : ℂ := ((c₁ : ℂ) ^ 2 + 8 - 4 * (k : ℂ) ^ 2) / 12

/-- Second zero-Wronskian Lamé branch parameter `(c₁² + 8 k² - 4) / 12`. -/
noncomputable def ellipticSol1C3 (k c₁ : ℝ) : ℂ := ((c₁ : ℂ) ^ 2 + 8 * (k : ℂ) ^ 2 - 4) / 12

theorem ellipticSol1C2_def (k c₁ : ℝ) :
    ellipticSol1C2 k c₁ = ((c₁ : ℂ) ^ 2 + 8 - 4 * (k : ℂ) ^ 2) / 12 := by rfl

@[simp, grind =] theorem ellipticSol1C2_apply (k c₁ : ℝ) :
    ellipticSol1C2 k c₁ = ((c₁ : ℂ) ^ 2 + 8 - 4 * (k : ℂ) ^ 2) / 12 := by rfl

theorem ellipticSol1C3_def (k c₁ : ℝ) :
    ellipticSol1C3 k c₁ = ((c₁ : ℂ) ^ 2 + 8 * (k : ℂ) ^ 2 - 4) / 12 := by rfl

@[simp, grind =] theorem ellipticSol1C3_apply (k c₁ : ℝ) :
    ellipticSol1C3 k c₁ = ((c₁ : ℂ) ^ 2 + 8 * (k : ℂ) ^ 2 - 4) / 12 := by rfl

/-- For `k ^ 2 < 1`, the `(dn, cn)` stationary quadruple solves `IsReducedLinearODE`. -/
theorem isReducedLinearODE_ellipticSol1 {k : ℝ} (hk : k ^ 2 < 1) (c₁ : ℝ) :
    IsReducedLinearODE (c₁ : ℂ) (ellipticSol1C2 k c₁) (ellipticSol1C3 k c₁)
      (ellipticAmpDn k) (ellipticAmpCn k) (ellipticAmpDn k) (ellipticAmpCn k) := by
  rcases ellipticAmp_props hk with
    ⟨hdn_cd, hcn_cd, _, hdn_sq, hcn_sq, _, hdn2, hcn2, _, _, _, _⟩
  rw [isReducedLinearODE_def]
  refine ⟨hdn_cd, hcn_cd, hdn_cd, hcn_cd, fun t ↦ ?_⟩
  dsimp only
  rw [hdn2 t, hcn2 t, hdn_sq t, hcn_sq t, ellipticSol1C2_apply, ellipticSol1C3_apply]
  exact ⟨by ring, by ring, by ring, by ring⟩

/-- First component phase angle `θ₁(t, z₁)` for the `(dn, cn)` elliptic wave. -/
noncomputable def ellipticSol1Phase1 (k c₁ α t z₁ : ℝ) : ℝ :=
  (c₁ / 2) * t + (1 - c₁ ^ 2 / 4) * z₁ +
    α * ∫ τ in (0 : ℝ)..(t - c₁ * z₁), (k ^ 2 * jacobiSn k τ ^ 2 - (1 + k ^ 2) / 2)

/-- Second component phase angle `θ₂(t, z₁)` for the `(dn, cn)` elliptic wave. -/
noncomputable def ellipticSol1Phase2 (k c₁ α t z₁ : ℝ) : ℝ :=
  (c₁ / 2) * t + (k ^ 2 - c₁ ^ 2 / 4) * z₁ +
    α * ∫ τ in (0 : ℝ)..(t - c₁ * z₁), (k ^ 2 * jacobiSn k τ ^ 2 - (1 + k ^ 2) / 2)

theorem ellipticSol1Phase1_def (k c₁ α : ℝ) :
    ellipticSol1Phase1 k c₁ α = fun t z₁ ↦ (c₁ / 2) * t + (1 - c₁ ^ 2 / 4) * z₁ +
      α * ∫ τ in (0 : ℝ)..(t - c₁ * z₁), (k ^ 2 * jacobiSn k τ ^ 2 - (1 + k ^ 2) / 2) := by rfl

@[simp, grind =] theorem ellipticSol1Phase1_apply (k c₁ α t z₁ : ℝ) :
    ellipticSol1Phase1 k c₁ α t z₁ = (c₁ / 2) * t + (1 - c₁ ^ 2 / 4) * z₁ +
      α * ∫ τ in (0 : ℝ)..(t - c₁ * z₁), (k ^ 2 * jacobiSn k τ ^ 2 - (1 + k ^ 2) / 2) := by rfl

theorem ellipticSol1Phase2_def (k c₁ α : ℝ) :
    ellipticSol1Phase2 k c₁ α = fun t z₁ ↦ (c₁ / 2) * t + (k ^ 2 - c₁ ^ 2 / 4) * z₁ +
      α * ∫ τ in (0 : ℝ)..(t - c₁ * z₁), (k ^ 2 * jacobiSn k τ ^ 2 - (1 + k ^ 2) / 2) := by rfl

@[simp, grind =] theorem ellipticSol1Phase2_apply (k c₁ α t z₁ : ℝ) :
    ellipticSol1Phase2 k c₁ α t z₁ = (c₁ / 2) * t + (k ^ 2 - c₁ ^ 2 / 4) * z₁ +
      α * ∫ τ in (0 : ℝ)..(t - c₁ * z₁), (k ^ 2 * jacobiSn k τ ^ 2 - (1 + k ^ 2) / 2) := by rfl

/-- Two-phase-angle `(dn, cn)` potential `p(t, z₁)`. -/
noncomputable def ellipticSol1P (k c₁ α t z₁ : ℝ) : Fin 2 → ℂ :=
  ![ellipticAmpDn k (t - c₁ * z₁) * Complex.exp (Complex.I * (ellipticSol1Phase1 k c₁ α t z₁ : ℂ)),
    ellipticAmpCn k (t - c₁ * z₁) * Complex.exp (Complex.I * (ellipticSol1Phase2 k c₁ α t z₁ : ℂ))]

/-- Two-phase-angle `(dn, cn)` conjugate potential `q = -p^*`. -/
noncomputable def ellipticSol1Q (k c₁ α t z₁ : ℝ) : Fin 2 → ℂ :=
  fun j ↦ -star (ellipticSol1P k c₁ α t z₁ j)

theorem ellipticSol1P_def (k c₁ α t z₁ : ℝ) :
    ellipticSol1P k c₁ α t z₁ =
      ![ellipticAmpDn k (t - c₁ * z₁) *
          Complex.exp (Complex.I * (ellipticSol1Phase1 k c₁ α t z₁ : ℂ)),
        ellipticAmpCn k (t - c₁ * z₁) *
          Complex.exp (Complex.I * (ellipticSol1Phase2 k c₁ α t z₁ : ℂ))] := by rfl

@[simp, grind =] theorem ellipticSol1P_apply (k c₁ α t z₁ : ℝ) (j : Fin 2) :
    ellipticSol1P k c₁ α t z₁ j =
      if j = 0 then
        ellipticAmpDn k (t - c₁ * z₁) *
          Complex.exp (Complex.I * (ellipticSol1Phase1 k c₁ α t z₁ : ℂ))
      else
        ellipticAmpCn k (t - c₁ * z₁) *
          Complex.exp (Complex.I * (ellipticSol1Phase2 k c₁ α t z₁ : ℂ)) := by
  fin_cases j <;> rfl

theorem ellipticSol1Q_def (k c₁ α t z₁ : ℝ) :
    ellipticSol1Q k c₁ α t z₁ = fun j ↦ -star (ellipticSol1P k c₁ α t z₁ j) := by rfl

@[simp, grind =] theorem ellipticSol1Q_apply (k c₁ α t z₁ : ℝ) (j : Fin 2) :
    ellipticSol1Q k c₁ α t z₁ j = -star (ellipticSol1P k c₁ α t z₁ j) := by rfl

/-- Identification of `(ellipticSol1P, ellipticSol1Q)` with `(travelingWaveP, travelingWaveQ)`. -/
theorem ellipticSol1_eq_travelingWave {k : ℝ} (hk : k ^ 2 < 1) (c₁ α : ℝ) :
    ellipticSol1P k c₁ α =
      travelingWaveP c₁ (ellipticSol1C2 k c₁) (ellipticSol1C3 k c₁) (α : ℂ)
        (ellipticAmpDn k) (ellipticAmpCn k) (ellipticAmpDn k) (ellipticAmpCn k) ∧
    ellipticSol1Q k c₁ α =
      travelingWaveQ c₁ (ellipticSol1C2 k c₁) (ellipticSol1C3 k c₁) (α : ℂ)
        (ellipticAmpDn k) (ellipticAmpCn k) (ellipticAmpDn k) (ellipticAmpCn k) := by
  rcases ellipticAmp_props hk with
    ⟨hdn_cd, hcn_cd, _, hdn_sq, hcn_sq, _, _, _, _, hdn_st, hcn_st, _⟩
  exact zeroWronskian_travelingWave_eq (-1) (-1) c₁ α
    (ellipticSol1C2 k c₁) (ellipticSol1C3 k c₁) (ellipticAmpDn k) (ellipticAmpCn k)
    (fun τ ↦ k ^ 2 * jacobiSn k τ ^ 2 - (1 + k ^ 2) / 2)
    (ellipticSol1Phase1 k c₁ α) (ellipticSol1Phase2 k c₁ α)
    (ellipticSol1P k c₁ α) (ellipticSol1Q k c₁ α)
    (m₁ := 1 - c₁ ^ 2 / 4) (m₂ := k ^ 2 - c₁ ^ 2 / 4) hdn_cd hcn_cd
    (by rw [ellipticSol1C2_apply]; simp) (by rw [ellipticSol1C3_apply]; simp) hdn_st hcn_st
    (fun τ ↦ by
      rw [hdn_sq τ, hcn_sq τ]
      simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_div,
        Complex.ofReal_pow, Complex.ofReal_one, Complex.ofReal_ofNat]; ring)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (by rw [ellipticSol1C2_apply, ellipticSol1C3_apply]
        simp only [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_one,
          Complex.ofReal_ofNat]; ring)
    (by rw [ellipticSol1C2_apply, ellipticSol1C3_apply]
        simp only [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_pow,
          Complex.ofReal_ofNat]; ring)
    (fun _ _ ↦ rfl) (fun t z ↦ by simp)

/-- For `k ^ 2 < 1`, `(ellipticSol1P, ellipticSol1Q)` satisfies `IsKunduEckhausSolution (α : ℂ)`. -/
theorem isKunduEckhausSolution_ellipticSol1 {k : ℝ} (hk : k ^ 2 < 1) (c₁ α : ℝ) :
    IsKunduEckhausSolution (α : ℂ) (ellipticSol1P k c₁ α) (ellipticSol1Q k c₁ α) := by
  obtain ⟨hp, hq⟩ := ellipticSol1_eq_travelingWave hk c₁ α
  rw [hp, hq]
  exact isKunduEckhausSolution_travelingWave c₁ (ellipticSol1C2 k c₁) (ellipticSol1C3 k c₁)
    (α : ℂ) (ellipticAmpDn k) (ellipticAmpCn k) (ellipticAmpDn k) (ellipticAmpCn k)
    (isReducedLinearODE_ellipticSol1 hk c₁)

/-- `(ellipticSol1P, ellipticSol1Q)` satisfies `IsDiagonalReduction (-1) (-1)` (`q = -p^*`). -/
theorem isDiagonalReduction_ellipticSol1 (k c₁ α : ℝ) :
    IsDiagonalReduction (-1) (-1) (ellipticSol1P k c₁ α) (ellipticSol1Q k c₁ α) := by
  rw [isDiagonalReduction_def]; intro t z; simp

/-- At `α = 0` and `k ^ 2 < 1`, `(ellipticSol1P, ellipticSol1Q)` solves `IsManakovSolution`. -/
theorem isManakovSolution_ellipticSol1 {k : ℝ} (hk : k ^ 2 < 1) (c₁ : ℝ) :
    IsManakovSolution (ellipticSol1P k c₁ 0) (ellipticSol1Q k c₁ 0) := by
  rw [isManakovSolution_def]; simpa using isKunduEckhausSolution_ellipticSol1 hk c₁ 0

/-- For `k ≠ 0` and `k ^ 2 < 1`, the two components of `ellipticSol1P k c₁ α · z₁` are `ℂ`-linearly
independent functions of `t`. -/
theorem ellipticSol1_linear_independent {k : ℝ} (hk0 : k ≠ 0) (hk : k ^ 2 < 1)
    (c₁ α z₁ : ℝ) (a b : ℂ)
    (hlin : ∀ t : ℝ, a * ellipticSol1P k c₁ α t z₁ 0 + b * ellipticSol1P k c₁ α t z₁ 1 = 0) :
    a = 0 ∧ b = 0 := by
  have hsqrt2_ne : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have ha : a = 0 := by
    have ht := hlin (legendreK k + c₁ * z₁)
    have hT : legendreK k + c₁ * z₁ - c₁ * z₁ = legendreK k := by ring
    simp only [ellipticSol1P_apply, ↓reduceIte, h10, hT, ellipticAmpDn_apply, ellipticAmpCn_apply,
      jacobiCn_legendreK hk, Complex.ofReal_zero, mul_zero] at ht
    have hdn_ne : (jacobiDn k (legendreK k) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (jacobiDn_pos hk (legendreK k)).ne'
    have hamp_ne : (Complex.I / (Real.sqrt 2 : ℂ)) * (jacobiDn k (legendreK k) : ℂ) ≠ 0 :=
      mul_ne_zero (div_ne_zero Complex.I_ne_zero hsqrt2_ne) hdn_ne
    exact (mul_eq_zero.mp (by linear_combination ht)).resolve_right
      (mul_ne_zero hamp_ne (Complex.exp_ne_zero _))
  refine ⟨ha, ?_⟩
  have ht0 := hlin (c₁ * z₁)
  have hT0 : c₁ * z₁ - c₁ * z₁ = 0 := by ring
  simp only [ha, zero_mul, zero_add, ellipticSol1P_apply, h10, ↓reduceIte, hT0,
    ellipticAmpCn_apply, jacobiCn_zero, Complex.ofReal_one, mul_one] at ht0
  have hamp_ne : Complex.I * (k : ℂ) / (Real.sqrt 2 : ℂ) ≠ 0 :=
    div_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hk0)) hsqrt2_ne
  exact (mul_eq_zero.mp (by linear_combination ht0)).resolve_right
    (mul_ne_zero hamp_ne (Complex.exp_ne_zero _))

/-- Single-phase `(dn, cn)` potential using `ellipticSol1Phase1` in both components. -/
noncomputable def ellipticPrintedSol1P (k c₁ α t z₁ : ℝ) : Fin 2 → ℂ :=
  let E := Complex.exp (Complex.I * (ellipticSol1Phase1 k c₁ α t z₁ : ℂ))
  ![ellipticAmpDn k (t - c₁ * z₁) * E, ellipticAmpCn k (t - c₁ * z₁) * E]

/-- Single-phase `(dn, cn)` conjugate potential `q = -p^*`. -/
noncomputable def ellipticPrintedSol1Q (k c₁ α t z₁ : ℝ) : Fin 2 → ℂ :=
  fun j ↦ -star (ellipticPrintedSol1P k c₁ α t z₁ j)

theorem ellipticPrintedSol1P_def (k c₁ α t z₁ : ℝ) :
    ellipticPrintedSol1P k c₁ α t z₁ =
      let E := Complex.exp (Complex.I * (ellipticSol1Phase1 k c₁ α t z₁ : ℂ))
      ![ellipticAmpDn k (t - c₁ * z₁) * E, ellipticAmpCn k (t - c₁ * z₁) * E] := by rfl

@[simp, grind =] theorem ellipticPrintedSol1P_apply (k c₁ α t z₁ : ℝ) (j : Fin 2) :
    ellipticPrintedSol1P k c₁ α t z₁ j =
      if j = 0 then
        ellipticAmpDn k (t - c₁ * z₁) *
          Complex.exp (Complex.I * (ellipticSol1Phase1 k c₁ α t z₁ : ℂ))
      else
        ellipticAmpCn k (t - c₁ * z₁) *
          Complex.exp (Complex.I * (ellipticSol1Phase1 k c₁ α t z₁ : ℂ)) := by
  fin_cases j <;> rfl

theorem ellipticPrintedSol1Q_def (k c₁ α t z₁ : ℝ) :
    ellipticPrintedSol1Q k c₁ α t z₁ =
      fun j ↦ -star (ellipticPrintedSol1P k c₁ α t z₁ j) := by rfl

@[simp, grind =] theorem ellipticPrintedSol1Q_apply (k c₁ α t z₁ : ℝ) (j : Fin 2) :
    ellipticPrintedSol1Q k c₁ α t z₁ j = -star (ellipticPrintedSol1P k c₁ α t z₁ j) := by rfl

/-- Counterexample showing that the single-phase `(dn, cn)` formula does not solve the vector
Kundu–Eckhaus PDE for `k = 7 / 10`, `c₁ = 1`, and `α = 0` (`(7 / 10) ^ 2 < 1`). -/
theorem ellipticSol1_printed_singlePhase_counterexample :
    ¬ IsKunduEckhausSolution 0
      (ellipticPrintedSol1P (7 / 10) 1 0) (ellipticPrintedSol1Q (7 / 10) 1 0) := by
  have hk : ((7 : ℝ) / 10) ^ 2 < 1 := by norm_num
  rcases ellipticAmp_props hk with ⟨_, _, _, _, _, _, _, _, _, hdn_st, hcn_st, _⟩
  exact singlePhase_manakov_not_solution 1 (1 - 1 ^ 2 / 4) ((7 / 10) ^ 2 - 1 ^ 2 / 4)
    (-1) (-1) 0 (ellipticSol1C2 (7 / 10) 1) (ellipticSol1C3 (7 / 10) 1)
    (ellipticAmpDn (7 / 10)) (ellipticAmpCn (7 / 10))
    (ellipticPrintedSol1P (7 / 10) 1 0) (ellipticPrintedSol1Q (7 / 10) 1 0)
    (isReducedLinearODE_ellipticSol1 hk 1) hdn_st hcn_st
    (by rw [ellipticSol1C2_apply, ellipticSol1C3_apply]
        simp only [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_one,
          Complex.ofReal_ofNat]; ring)
    (by norm_num)
    (by rw [ellipticAmpCn_apply, jacobiCn_zero, Complex.ofReal_one, mul_one]
        exact div_ne_zero (mul_ne_zero Complex.I_ne_zero (by norm_num))
          (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'))
    (fun t z ↦ by ext j; fin_cases j <;> simp)
    (fun t z ↦ by simp)

/-! ### Family 2 (`dn`, `sn`) -/

/-- Third zero-Wronskian Lamé branch parameter `(c₁² - 4 k² - 4) / 12`. -/
noncomputable def ellipticSol2C3 (k c₁ : ℝ) : ℂ := ((c₁ : ℂ) ^ 2 - 4 * (k : ℂ) ^ 2 - 4) / 12

theorem ellipticSol2C3_def (k c₁ : ℝ) :
    ellipticSol2C3 k c₁ = ((c₁ : ℂ) ^ 2 - 4 * (k : ℂ) ^ 2 - 4) / 12 := by rfl

@[simp, grind =] theorem ellipticSol2C3_apply (k c₁ : ℝ) :
    ellipticSol2C3 k c₁ = ((c₁ : ℂ) ^ 2 - 4 * (k : ℂ) ^ 2 - 4) / 12 := by rfl

/-- For `k ^ 2 < 1`, the `(dn, sn)` stationary quadruple solves `IsReducedLinearODE`. -/
theorem isReducedLinearODE_ellipticSol2 {k : ℝ} (hk : k ^ 2 < 1) (c₁ : ℝ) :
    IsReducedLinearODE (c₁ : ℂ) (ellipticSol1C2 k c₁) (ellipticSol2C3 k c₁)
      (ellipticAmpDn k) (ellipticAmpSn k) (ellipticAmpDn k) (ellipticAmpSn k) := by
  rcases ellipticAmp_props hk with
    ⟨hdn_cd, _, hsn_cd, hdn_sq, _, hsn_sq, hdn2, _, hsn2, _, _, _⟩
  rw [isReducedLinearODE_def]
  refine ⟨hdn_cd, hsn_cd, hdn_cd, hsn_cd, fun t ↦ ?_⟩
  dsimp only
  rw [hdn2 t, hsn2 t, hdn_sq t, hsn_sq t, ellipticSol1C2_apply, ellipticSol2C3_apply]
  exact ⟨by ring, by ring, by ring, by ring⟩

/-- First component phase angle `θ₁(t, z₁)` for the `(dn, sn)` elliptic wave. -/
noncomputable def ellipticSol2Phase1 (k c₁ α t z₁ : ℝ) : ℝ :=
  (c₁ / 2) * t + (1 - k ^ 2 - c₁ ^ 2 / 4) * z₁ +
    α * ∫ τ in (0 : ℝ)..(t - c₁ * z₁), (k ^ 2 * jacobiSn k τ ^ 2 - 1 / 2)

/-- Second component phase angle `θ₂(t, z₁)` for the `(dn, sn)` elliptic wave. -/
noncomputable def ellipticSol2Phase2 (k c₁ α t z₁ : ℝ) : ℝ :=
  (c₁ / 2) * t + (-k ^ 2 - c₁ ^ 2 / 4) * z₁ +
    α * ∫ τ in (0 : ℝ)..(t - c₁ * z₁), (k ^ 2 * jacobiSn k τ ^ 2 - 1 / 2)

theorem ellipticSol2Phase1_def (k c₁ α : ℝ) :
    ellipticSol2Phase1 k c₁ α = fun t z₁ ↦ (c₁ / 2) * t + (1 - k ^ 2 - c₁ ^ 2 / 4) * z₁ +
      α * ∫ τ in (0 : ℝ)..(t - c₁ * z₁), (k ^ 2 * jacobiSn k τ ^ 2 - 1 / 2) := by rfl

@[simp, grind =] theorem ellipticSol2Phase1_apply (k c₁ α t z₁ : ℝ) :
    ellipticSol2Phase1 k c₁ α t z₁ = (c₁ / 2) * t + (1 - k ^ 2 - c₁ ^ 2 / 4) * z₁ +
      α * ∫ τ in (0 : ℝ)..(t - c₁ * z₁), (k ^ 2 * jacobiSn k τ ^ 2 - 1 / 2) := by rfl

theorem ellipticSol2Phase2_def (k c₁ α : ℝ) :
    ellipticSol2Phase2 k c₁ α = fun t z₁ ↦ (c₁ / 2) * t + (-k ^ 2 - c₁ ^ 2 / 4) * z₁ +
      α * ∫ τ in (0 : ℝ)..(t - c₁ * z₁), (k ^ 2 * jacobiSn k τ ^ 2 - 1 / 2) := by rfl

@[simp, grind =] theorem ellipticSol2Phase2_apply (k c₁ α t z₁ : ℝ) :
    ellipticSol2Phase2 k c₁ α t z₁ = (c₁ / 2) * t + (-k ^ 2 - c₁ ^ 2 / 4) * z₁ +
      α * ∫ τ in (0 : ℝ)..(t - c₁ * z₁), (k ^ 2 * jacobiSn k τ ^ 2 - 1 / 2) := by rfl

/-- Two-phase-angle `(dn, sn)` potential `p(t, z₁)`. -/
noncomputable def ellipticSol2P (k c₁ α t z₁ : ℝ) : Fin 2 → ℂ :=
  ![ellipticAmpDn k (t - c₁ * z₁) * Complex.exp (Complex.I * (ellipticSol2Phase1 k c₁ α t z₁ : ℂ)),
    ellipticAmpSn k (t - c₁ * z₁) * Complex.exp (Complex.I * (ellipticSol2Phase2 k c₁ α t z₁ : ℂ))]

/-- Two-phase-angle `(dn, sn)` conjugate potential `q` (`q₁ = -p₁^*`, `q₂ = p₂^*`). -/
noncomputable def ellipticSol2Q (k c₁ α t z₁ : ℝ) : Fin 2 → ℂ :=
  ![-star (ellipticSol2P k c₁ α t z₁ 0), star (ellipticSol2P k c₁ α t z₁ 1)]

theorem ellipticSol2P_def (k c₁ α t z₁ : ℝ) :
    ellipticSol2P k c₁ α t z₁ =
      ![ellipticAmpDn k (t - c₁ * z₁) *
          Complex.exp (Complex.I * (ellipticSol2Phase1 k c₁ α t z₁ : ℂ)),
        ellipticAmpSn k (t - c₁ * z₁) *
          Complex.exp (Complex.I * (ellipticSol2Phase2 k c₁ α t z₁ : ℂ))] := by rfl

@[simp, grind =] theorem ellipticSol2P_apply (k c₁ α t z₁ : ℝ) (j : Fin 2) :
    ellipticSol2P k c₁ α t z₁ j =
      if j = 0 then
        ellipticAmpDn k (t - c₁ * z₁) *
          Complex.exp (Complex.I * (ellipticSol2Phase1 k c₁ α t z₁ : ℂ))
      else
        ellipticAmpSn k (t - c₁ * z₁) *
          Complex.exp (Complex.I * (ellipticSol2Phase2 k c₁ α t z₁ : ℂ)) := by
  fin_cases j <;> rfl

theorem ellipticSol2Q_def (k c₁ α t z₁ : ℝ) :
    ellipticSol2Q k c₁ α t z₁ =
      ![-star (ellipticSol2P k c₁ α t z₁ 0), star (ellipticSol2P k c₁ α t z₁ 1)] := by rfl

@[simp, grind =] theorem ellipticSol2Q_apply (k c₁ α t z₁ : ℝ) (j : Fin 2) :
    ellipticSol2Q k c₁ α t z₁ j =
      if j = 0 then -star (ellipticSol2P k c₁ α t z₁ 0)
      else star (ellipticSol2P k c₁ α t z₁ 1) := by
  fin_cases j <;> rfl

/-- Identification of `(ellipticSol2P, ellipticSol2Q)` with `(travelingWaveP, travelingWaveQ)`. -/
theorem ellipticSol2_eq_travelingWave {k : ℝ} (hk : k ^ 2 < 1) (c₁ α : ℝ) :
    ellipticSol2P k c₁ α =
      travelingWaveP c₁ (ellipticSol1C2 k c₁) (ellipticSol2C3 k c₁) (α : ℂ)
        (ellipticAmpDn k) (ellipticAmpSn k) (ellipticAmpDn k) (ellipticAmpSn k) ∧
    ellipticSol2Q k c₁ α =
      travelingWaveQ c₁ (ellipticSol1C2 k c₁) (ellipticSol2C3 k c₁) (α : ℂ)
        (ellipticAmpDn k) (ellipticAmpSn k) (ellipticAmpDn k) (ellipticAmpSn k) := by
  rcases ellipticAmp_props hk with
    ⟨hdn_cd, _, hsn_cd, hdn_sq, _, hsn_sq, _, _, _, hdn_st, _, hsn_st⟩
  exact zeroWronskian_travelingWave_eq (-1) 1 c₁ α
    (ellipticSol1C2 k c₁) (ellipticSol2C3 k c₁) (ellipticAmpDn k) (ellipticAmpSn k)
    (fun τ ↦ k ^ 2 * jacobiSn k τ ^ 2 - 1 / 2)
    (ellipticSol2Phase1 k c₁ α) (ellipticSol2Phase2 k c₁ α)
    (ellipticSol2P k c₁ α) (ellipticSol2Q k c₁ α)
    (m₁ := 1 - k ^ 2 - c₁ ^ 2 / 4) (m₂ := -k ^ 2 - c₁ ^ 2 / 4) hdn_cd hsn_cd
    (by rw [ellipticSol1C2_apply]; simp) (by rw [ellipticSol2C3_apply]; simp) hdn_st hsn_st
    (fun τ ↦ by
      rw [hdn_sq τ, hsn_sq τ]
      simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div,
        Complex.ofReal_pow, Complex.ofReal_one, Complex.ofReal_ofNat]; ring)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (by rw [ellipticSol1C2_apply, ellipticSol2C3_apply]
        simp only [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_one,
          Complex.ofReal_ofNat]; ring)
    (by rw [ellipticSol1C2_apply, ellipticSol2C3_apply]
        simp only [Complex.ofReal_sub, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_pow,
          Complex.ofReal_ofNat]; ring)
    (fun _ _ ↦ rfl) (fun t z ↦ by simp)

/-- For `k ^ 2 < 1`, `(ellipticSol2P, ellipticSol2Q)` satisfies `IsKunduEckhausSolution (α : ℂ)`. -/
theorem isKunduEckhausSolution_ellipticSol2 {k : ℝ} (hk : k ^ 2 < 1) (c₁ α : ℝ) :
    IsKunduEckhausSolution (α : ℂ) (ellipticSol2P k c₁ α) (ellipticSol2Q k c₁ α) := by
  obtain ⟨hp, hq⟩ := ellipticSol2_eq_travelingWave hk c₁ α
  rw [hp, hq]
  exact isKunduEckhausSolution_travelingWave c₁ (ellipticSol1C2 k c₁) (ellipticSol2C3 k c₁)
    (α : ℂ) (ellipticAmpDn k) (ellipticAmpSn k) (ellipticAmpDn k) (ellipticAmpSn k)
    (isReducedLinearODE_ellipticSol2 hk c₁)

/-- `(ellipticSol2P, ellipticSol2Q)` satisfies mixed involution `IsDiagonalReduction (-1) 1`. -/
theorem isDiagonalReduction_ellipticSol2 (k c₁ α : ℝ) :
    IsDiagonalReduction (-1) 1 (ellipticSol2P k c₁ α) (ellipticSol2Q k c₁ α) := by
  rw [isDiagonalReduction_def]; intro t z; simp

/-- At `α = 0` and `k ^ 2 < 1`, `(ellipticSol2P, ellipticSol2Q)` solves `IsManakovSolution`. -/
theorem isManakovSolution_ellipticSol2 {k : ℝ} (hk : k ^ 2 < 1) (c₁ : ℝ) :
    IsManakovSolution (ellipticSol2P k c₁ 0) (ellipticSol2Q k c₁ 0) := by
  rw [isManakovSolution_def]; simpa using isKunduEckhausSolution_ellipticSol2 hk c₁ 0

/-- Single-phase `(dn, sn)` potential using `ellipticSol2Phase1` in both components. -/
noncomputable def ellipticPrintedSol2P (k c₁ α t z₁ : ℝ) : Fin 2 → ℂ :=
  let E := Complex.exp (Complex.I * (ellipticSol2Phase1 k c₁ α t z₁ : ℂ))
  ![ellipticAmpDn k (t - c₁ * z₁) * E, ellipticAmpSn k (t - c₁ * z₁) * E]

/-- Single-phase `(dn, sn)` conjugate potential `q` (`q₁ = -p₁^*`, `q₂ = p₂^*`). -/
noncomputable def ellipticPrintedSol2Q (k c₁ α t z₁ : ℝ) : Fin 2 → ℂ :=
  ![-star (ellipticPrintedSol2P k c₁ α t z₁ 0), star (ellipticPrintedSol2P k c₁ α t z₁ 1)]

theorem ellipticPrintedSol2P_def (k c₁ α t z₁ : ℝ) :
    ellipticPrintedSol2P k c₁ α t z₁ =
      let E := Complex.exp (Complex.I * (ellipticSol2Phase1 k c₁ α t z₁ : ℂ))
      ![ellipticAmpDn k (t - c₁ * z₁) * E, ellipticAmpSn k (t - c₁ * z₁) * E] := by rfl

@[simp, grind =] theorem ellipticPrintedSol2P_apply (k c₁ α t z₁ : ℝ) (j : Fin 2) :
    ellipticPrintedSol2P k c₁ α t z₁ j =
      if j = 0 then
        ellipticAmpDn k (t - c₁ * z₁) *
          Complex.exp (Complex.I * (ellipticSol2Phase1 k c₁ α t z₁ : ℂ))
      else
        ellipticAmpSn k (t - c₁ * z₁) *
          Complex.exp (Complex.I * (ellipticSol2Phase1 k c₁ α t z₁ : ℂ)) := by
  fin_cases j <;> rfl

theorem ellipticPrintedSol2Q_def (k c₁ α t z₁ : ℝ) :
    ellipticPrintedSol2Q k c₁ α t z₁ =
      ![-star (ellipticPrintedSol2P k c₁ α t z₁ 0),
        star (ellipticPrintedSol2P k c₁ α t z₁ 1)] := by rfl

@[simp, grind =] theorem ellipticPrintedSol2Q_apply (k c₁ α t z₁ : ℝ) (j : Fin 2) :
    ellipticPrintedSol2Q k c₁ α t z₁ j =
      if j = 0 then -star (ellipticPrintedSol2P k c₁ α t z₁ 0)
      else star (ellipticPrintedSol2P k c₁ α t z₁ 1) := by
  fin_cases j <;> rfl

/-- Counterexample showing that the single-phase `(dn, sn)` formula does not solve the vector
Kundu–Eckhaus PDE for `k = 1 / 2`, `c₁ = 0`, `α = 0` (`(1 / 2) ^ 2 < 1`), evaluated at the
quarter-period `legendreK (1 / 2)`. -/
theorem ellipticSol2_printed_singlePhase_counterexample :
    ¬ IsKunduEckhausSolution 0
      (ellipticPrintedSol2P (1 / 2) 0 0) (ellipticPrintedSol2Q (1 / 2) 0 0) := by
  have hk : ((1 : ℝ) / 2) ^ 2 < 1 := by norm_num
  rcases ellipticAmp_props hk with ⟨_, _, _, _, _, _, _, _, _, hdn_st, _, hsn_st⟩
  exact singlePhase_manakov_not_solution 0 (1 - (1 / 2) ^ 2 - 0 ^ 2 / 4)
    (-(1 / 2) ^ 2 - 0 ^ 2 / 4) (-1) 1 (legendreK (1 / 2))
    (ellipticSol1C2 (1 / 2) 0) (ellipticSol2C3 (1 / 2) 0)
    (ellipticAmpDn (1 / 2)) (ellipticAmpSn (1 / 2))
    (ellipticPrintedSol2P (1 / 2) 0 0) (ellipticPrintedSol2Q (1 / 2) 0 0)
    (isReducedLinearODE_ellipticSol2 hk 0) hdn_st hsn_st
    (by rw [ellipticSol1C2_apply, ellipticSol2C3_apply]
        simp only [Complex.ofReal_sub, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_pow,
          Complex.ofReal_zero, Complex.ofReal_one, Complex.ofReal_ofNat]; ring)
    (by norm_num)
    (by rw [ellipticAmpSn_apply, jacobiSn_legendreK hk, Complex.ofReal_one, mul_one]
        exact div_ne_zero (by norm_num)
          (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'))
    (fun t z ↦ by ext j; fin_cases j <;> simp)
    (fun t z ↦ by simp)

/-! ### Family 3 (`cn`, `sn`) -/

/-- For `k ^ 2 < 1`, the `(cn, sn)` stationary quadruple solves `IsReducedLinearODE`. -/
theorem isReducedLinearODE_ellipticSol3 {k : ℝ} (hk : k ^ 2 < 1) (c₁ : ℝ) :
    IsReducedLinearODE (c₁ : ℂ) (ellipticSol1C3 k c₁) (ellipticSol2C3 k c₁)
      (ellipticAmpCn k) (ellipticAmpSn k) (ellipticAmpCn k) (ellipticAmpSn k) := by
  rcases ellipticAmp_props hk with
    ⟨_, hcn_cd, hsn_cd, _, hcn_sq, hsn_sq, _, hcn2, hsn2, _, _, _⟩
  rw [isReducedLinearODE_def]
  refine ⟨hcn_cd, hsn_cd, hcn_cd, hsn_cd, fun t ↦ ?_⟩
  dsimp only
  rw [hcn2 t, hsn2 t, hcn_sq t, hsn_sq t, ellipticSol1C3_apply, ellipticSol2C3_apply]
  exact ⟨by ring, by ring, by ring, by ring⟩

/-- First component phase angle `θ₁(t, z₁)` for the `(cn, sn)` elliptic wave. -/
noncomputable def ellipticSol3Phase1 (k c₁ α t z₁ : ℝ) : ℝ :=
  (c₁ / 2) * t + (k ^ 2 - 1 - c₁ ^ 2 / 4) * z₁ +
    α * ∫ τ in (0 : ℝ)..(t - c₁ * z₁), (k ^ 2 * jacobiSn k τ ^ 2 - k ^ 2 / 2)

/-- Second component phase angle `θ₂(t, z₁)` for the `(cn, sn)` elliptic wave. -/
noncomputable def ellipticSol3Phase2 (k c₁ α t z₁ : ℝ) : ℝ :=
  (c₁ / 2) * t + (-1 - c₁ ^ 2 / 4) * z₁ +
    α * ∫ τ in (0 : ℝ)..(t - c₁ * z₁), (k ^ 2 * jacobiSn k τ ^ 2 - k ^ 2 / 2)

theorem ellipticSol3Phase1_def (k c₁ α : ℝ) :
    ellipticSol3Phase1 k c₁ α = fun t z₁ ↦ (c₁ / 2) * t + (k ^ 2 - 1 - c₁ ^ 2 / 4) * z₁ +
      α * ∫ τ in (0 : ℝ)..(t - c₁ * z₁), (k ^ 2 * jacobiSn k τ ^ 2 - k ^ 2 / 2) := by rfl

@[simp, grind =] theorem ellipticSol3Phase1_apply (k c₁ α t z₁ : ℝ) :
    ellipticSol3Phase1 k c₁ α t z₁ = (c₁ / 2) * t + (k ^ 2 - 1 - c₁ ^ 2 / 4) * z₁ +
      α * ∫ τ in (0 : ℝ)..(t - c₁ * z₁), (k ^ 2 * jacobiSn k τ ^ 2 - k ^ 2 / 2) := by rfl

theorem ellipticSol3Phase2_def (k c₁ α : ℝ) :
    ellipticSol3Phase2 k c₁ α = fun t z₁ ↦ (c₁ / 2) * t + (-1 - c₁ ^ 2 / 4) * z₁ +
      α * ∫ τ in (0 : ℝ)..(t - c₁ * z₁), (k ^ 2 * jacobiSn k τ ^ 2 - k ^ 2 / 2) := by rfl

@[simp, grind =] theorem ellipticSol3Phase2_apply (k c₁ α t z₁ : ℝ) :
    ellipticSol3Phase2 k c₁ α t z₁ = (c₁ / 2) * t + (-1 - c₁ ^ 2 / 4) * z₁ +
      α * ∫ τ in (0 : ℝ)..(t - c₁ * z₁), (k ^ 2 * jacobiSn k τ ^ 2 - k ^ 2 / 2) := by rfl

/-- Two-phase-angle `(cn, sn)` potential `p(t, z₁)`. -/
noncomputable def ellipticSol3P (k c₁ α t z₁ : ℝ) : Fin 2 → ℂ :=
  ![ellipticAmpCn k (t - c₁ * z₁) * Complex.exp (Complex.I * (ellipticSol3Phase1 k c₁ α t z₁ : ℂ)),
    ellipticAmpSn k (t - c₁ * z₁) * Complex.exp (Complex.I * (ellipticSol3Phase2 k c₁ α t z₁ : ℂ))]

/-- Two-phase-angle `(cn, sn)` conjugate potential `q` (`q₁ = -p₁^*`, `q₂ = p₂^*`). -/
noncomputable def ellipticSol3Q (k c₁ α t z₁ : ℝ) : Fin 2 → ℂ :=
  ![-star (ellipticSol3P k c₁ α t z₁ 0), star (ellipticSol3P k c₁ α t z₁ 1)]

theorem ellipticSol3P_def (k c₁ α t z₁ : ℝ) :
    ellipticSol3P k c₁ α t z₁ =
      ![ellipticAmpCn k (t - c₁ * z₁) *
          Complex.exp (Complex.I * (ellipticSol3Phase1 k c₁ α t z₁ : ℂ)),
        ellipticAmpSn k (t - c₁ * z₁) *
          Complex.exp (Complex.I * (ellipticSol3Phase2 k c₁ α t z₁ : ℂ))] := by rfl

@[simp, grind =] theorem ellipticSol3P_apply (k c₁ α t z₁ : ℝ) (j : Fin 2) :
    ellipticSol3P k c₁ α t z₁ j =
      if j = 0 then
        ellipticAmpCn k (t - c₁ * z₁) *
          Complex.exp (Complex.I * (ellipticSol3Phase1 k c₁ α t z₁ : ℂ))
      else
        ellipticAmpSn k (t - c₁ * z₁) *
          Complex.exp (Complex.I * (ellipticSol3Phase2 k c₁ α t z₁ : ℂ)) := by
  fin_cases j <;> rfl

theorem ellipticSol3Q_def (k c₁ α t z₁ : ℝ) :
    ellipticSol3Q k c₁ α t z₁ =
      ![-star (ellipticSol3P k c₁ α t z₁ 0), star (ellipticSol3P k c₁ α t z₁ 1)] := by rfl

@[simp, grind =] theorem ellipticSol3Q_apply (k c₁ α t z₁ : ℝ) (j : Fin 2) :
    ellipticSol3Q k c₁ α t z₁ j =
      if j = 0 then -star (ellipticSol3P k c₁ α t z₁ 0)
      else star (ellipticSol3P k c₁ α t z₁ 1) := by
  fin_cases j <;> rfl

/-- Identification of `(ellipticSol3P, ellipticSol3Q)` with `(travelingWaveP, travelingWaveQ)`. -/
theorem ellipticSol3_eq_travelingWave {k : ℝ} (hk : k ^ 2 < 1) (c₁ α : ℝ) :
    ellipticSol3P k c₁ α =
      travelingWaveP c₁ (ellipticSol1C3 k c₁) (ellipticSol2C3 k c₁) (α : ℂ)
        (ellipticAmpCn k) (ellipticAmpSn k) (ellipticAmpCn k) (ellipticAmpSn k) ∧
    ellipticSol3Q k c₁ α =
      travelingWaveQ c₁ (ellipticSol1C3 k c₁) (ellipticSol2C3 k c₁) (α : ℂ)
        (ellipticAmpCn k) (ellipticAmpSn k) (ellipticAmpCn k) (ellipticAmpSn k) := by
  rcases ellipticAmp_props hk with
    ⟨_, hcn_cd, hsn_cd, _, hcn_sq, hsn_sq, _, _, _, _, hcn_st, hsn_st⟩
  exact zeroWronskian_travelingWave_eq (-1) 1 c₁ α
    (ellipticSol1C3 k c₁) (ellipticSol2C3 k c₁) (ellipticAmpCn k) (ellipticAmpSn k)
    (fun τ ↦ k ^ 2 * jacobiSn k τ ^ 2 - k ^ 2 / 2)
    (ellipticSol3Phase1 k c₁ α) (ellipticSol3Phase2 k c₁ α)
    (ellipticSol3P k c₁ α) (ellipticSol3Q k c₁ α)
    (m₁ := k ^ 2 - 1 - c₁ ^ 2 / 4) (m₂ := -1 - c₁ ^ 2 / 4) hcn_cd hsn_cd
    (by rw [ellipticSol1C3_apply]; simp) (by rw [ellipticSol2C3_apply]; simp) hcn_st hsn_st
    (fun τ ↦ by
      rw [hcn_sq τ, hsn_sq τ]
      simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div,
        Complex.ofReal_pow, Complex.ofReal_ofNat]; ring)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (by rw [ellipticSol1C3_apply, ellipticSol2C3_apply]
        simp only [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_one,
          Complex.ofReal_ofNat]; ring)
    (by rw [ellipticSol1C3_apply, ellipticSol2C3_apply]
        simp only [Complex.ofReal_sub, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_pow,
          Complex.ofReal_one, Complex.ofReal_ofNat]; ring)
    (fun _ _ ↦ rfl) (fun t z ↦ by simp)

/-- For `k ^ 2 < 1`, `(ellipticSol3P, ellipticSol3Q)` satisfies `IsKunduEckhausSolution (α : ℂ)`. -/
theorem isKunduEckhausSolution_ellipticSol3 {k : ℝ} (hk : k ^ 2 < 1) (c₁ α : ℝ) :
    IsKunduEckhausSolution (α : ℂ) (ellipticSol3P k c₁ α) (ellipticSol3Q k c₁ α) := by
  obtain ⟨hp, hq⟩ := ellipticSol3_eq_travelingWave hk c₁ α
  rw [hp, hq]
  exact isKunduEckhausSolution_travelingWave c₁ (ellipticSol1C3 k c₁) (ellipticSol2C3 k c₁)
    (α : ℂ) (ellipticAmpCn k) (ellipticAmpSn k) (ellipticAmpCn k) (ellipticAmpSn k)
    (isReducedLinearODE_ellipticSol3 hk c₁)

/-- `(ellipticSol3P, ellipticSol3Q)` satisfies mixed involution `IsDiagonalReduction (-1) 1`. -/
theorem isDiagonalReduction_ellipticSol3 (k c₁ α : ℝ) :
    IsDiagonalReduction (-1) 1 (ellipticSol3P k c₁ α) (ellipticSol3Q k c₁ α) := by
  rw [isDiagonalReduction_def]; intro t z; simp

/-- At `α = 0` and `k ^ 2 < 1`, `(ellipticSol3P, ellipticSol3Q)` solves `IsManakovSolution`. -/
theorem isManakovSolution_ellipticSol3 {k : ℝ} (hk : k ^ 2 < 1) (c₁ : ℝ) :
    IsManakovSolution (ellipticSol3P k c₁ 0) (ellipticSol3Q k c₁ 0) := by
  rw [isManakovSolution_def]; simpa using isKunduEckhausSolution_ellipticSol3 hk c₁ 0

/-- Single-phase `(cn, sn)` potential using `ellipticSol3Phase1` in both components. -/
noncomputable def ellipticPrintedSol3P (k c₁ α t z₁ : ℝ) : Fin 2 → ℂ :=
  let E := Complex.exp (Complex.I * (ellipticSol3Phase1 k c₁ α t z₁ : ℂ))
  ![ellipticAmpCn k (t - c₁ * z₁) * E, ellipticAmpSn k (t - c₁ * z₁) * E]

/-- Single-phase `(cn, sn)` conjugate potential `q` (`q₁ = -p₁^*`, `q₂ = p₂^*`). -/
noncomputable def ellipticPrintedSol3Q (k c₁ α t z₁ : ℝ) : Fin 2 → ℂ :=
  ![-star (ellipticPrintedSol3P k c₁ α t z₁ 0), star (ellipticPrintedSol3P k c₁ α t z₁ 1)]

theorem ellipticPrintedSol3P_def (k c₁ α t z₁ : ℝ) :
    ellipticPrintedSol3P k c₁ α t z₁ =
      let E := Complex.exp (Complex.I * (ellipticSol3Phase1 k c₁ α t z₁ : ℂ))
      ![ellipticAmpCn k (t - c₁ * z₁) * E, ellipticAmpSn k (t - c₁ * z₁) * E] := by rfl

@[simp, grind =] theorem ellipticPrintedSol3P_apply (k c₁ α t z₁ : ℝ) (j : Fin 2) :
    ellipticPrintedSol3P k c₁ α t z₁ j =
      if j = 0 then
        ellipticAmpCn k (t - c₁ * z₁) *
          Complex.exp (Complex.I * (ellipticSol3Phase1 k c₁ α t z₁ : ℂ))
      else
        ellipticAmpSn k (t - c₁ * z₁) *
          Complex.exp (Complex.I * (ellipticSol3Phase1 k c₁ α t z₁ : ℂ)) := by
  fin_cases j <;> rfl

theorem ellipticPrintedSol3Q_def (k c₁ α t z₁ : ℝ) :
    ellipticPrintedSol3Q k c₁ α t z₁ =
      ![-star (ellipticPrintedSol3P k c₁ α t z₁ 0),
        star (ellipticPrintedSol3P k c₁ α t z₁ 1)] := by rfl

@[simp, grind =] theorem ellipticPrintedSol3Q_apply (k c₁ α t z₁ : ℝ) (j : Fin 2) :
    ellipticPrintedSol3Q k c₁ α t z₁ j =
      if j = 0 then -star (ellipticPrintedSol3P k c₁ α t z₁ 0)
      else star (ellipticPrintedSol3P k c₁ α t z₁ 1) := by
  fin_cases j <;> rfl

/-- Counterexample showing that the single-phase `(cn, sn)` formula does not solve the vector
Kundu–Eckhaus PDE for `k = 1 / 2`, `c₁ = 0`, `α = 0` (`(1 / 2) ^ 2 < 1`), evaluated at the
quarter-period `legendreK (1 / 2)`. -/
theorem ellipticSol3_printed_singlePhase_counterexample :
    ¬ IsKunduEckhausSolution 0
      (ellipticPrintedSol3P (1 / 2) 0 0) (ellipticPrintedSol3Q (1 / 2) 0 0) := by
  have hk : ((1 : ℝ) / 2) ^ 2 < 1 := by norm_num
  rcases ellipticAmp_props hk with ⟨_, _, _, _, _, _, _, _, _, _, hcn_st, hsn_st⟩
  exact singlePhase_manakov_not_solution 0 ((1 / 2) ^ 2 - 1 - 0 ^ 2 / 4)
    (-1 - 0 ^ 2 / 4) (-1) 1 (legendreK (1 / 2))
    (ellipticSol1C3 (1 / 2) 0) (ellipticSol2C3 (1 / 2) 0)
    (ellipticAmpCn (1 / 2)) (ellipticAmpSn (1 / 2))
    (ellipticPrintedSol3P (1 / 2) 0 0) (ellipticPrintedSol3Q (1 / 2) 0 0)
    (isReducedLinearODE_ellipticSol3 hk 0) hcn_st hsn_st
    (by rw [ellipticSol1C3_apply, ellipticSol2C3_apply]
        simp only [Complex.ofReal_sub, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_pow,
          Complex.ofReal_zero, Complex.ofReal_one, Complex.ofReal_ofNat]; ring)
    (by norm_num)
    (by rw [ellipticAmpSn_apply, jacobiSn_legendreK hk, Complex.ofReal_one, mul_one]
        exact div_ne_zero (by norm_num)
          (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'))
    (fun t z ↦ by ext j; fin_cases j <;> simp)
    (fun t z ↦ by simp)

end Papers.arxiv_2211_12895

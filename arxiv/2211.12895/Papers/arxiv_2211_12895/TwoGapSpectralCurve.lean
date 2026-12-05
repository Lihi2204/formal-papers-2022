module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksandr O. Smirnov, Aleksandra A.
   Caplieva, "The vector form of Kundu-Eckhaus equation and its simplest solutions",
   arXiv:2211.12895 (v1), https://arxiv.org/abs/2211.12895, DOI:
   https://doi.org/10.13108/2023-15-3-148. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Topology.MetricSpace.Bounded
public import Papers.arxiv_2211_12895.TravelingWave

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Spectral Curve and Baker–Akhiezer Representation of Two-Gap Potentials

Develops the general genus-two Schrödinger spectral curve, first integrals $C_3$ and $C_4$,
Ermakov–Pinney / Baker–Akhiezer eigenfunction formulas, stationary component reconstruction, and
boundedness criterion on $\mathbb{R}$ for two-gap potentials in `arXiv:2211.12895v1`, proved under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2211.12895».IsSchrodingerEigenfunction`,
  `Papers.«arxiv-2211.12895».whp_isSchrodingerEigenfunction_of_isReducedLinearODE`: stationary
  one-dimensional Schrödinger eigenvalue equation $\psi_{tt} - 2 u \psi = E \psi$.
* `Papers.«arxiv-2211.12895».twoGapPsi`, `Papers.«arxiv-2211.12895».twoGapPsiReal`,
  `Papers.«arxiv-2211.12895».twoGapConstC3`, `Papers.«arxiv-2211.12895».twoGapConstC4`,
  `Papers.«arxiv-2211.12895».twoGapSpectralPoly`: trace polynomial $\Psi(E, t)$, spectral
  invariants $C_3, C_4$, and degree-five hyperelliptic polynomial $\nu^2(E)$.
* `Papers.«arxiv-2211.12895».contDiff_infty_of_isTwoGapODE`,
  `Papers.«arxiv-2211.12895».twoGap_ermakov_polynomial_identity`,
  `Papers.«arxiv-2211.12895».twoGapConst_const_of_isTwoGapODE`: $C^\infty$ regularity bootstrap,
  exact Ermakov–Pinney polynomial identity, and constancy of $C_3$ and $C_4$ along solutions of
  `IsTwoGapODE`.
* `Papers.«arxiv-2211.12895».bakerAkhiezerPlus`, `Papers.«arxiv-2211.12895».bakerAkhiezerMinus`,
  `Papers.«arxiv-2211.12895».bakerAkhiezer_mul_and_wronskian`,
  `Papers.«arxiv-2211.12895».bakerAkhiezer_linearIndependent`,
  `Papers.«arxiv-2211.12895».isSchrodingerEigenfunction_bakerAkhiezer`,
  `Papers.«arxiv-2211.12895».isReducedLinearODE_of_twoGapBakerAkhiezer`,
  `Papers.«arxiv-2211.12895».isBounded_bakerAkhiezer_of_re_eq_zero`: Baker–Akhiezer solutions,
  Wronskian linear independence, reconstruction of `IsReducedLinearODE` at $E_{1,2} =
  -(A \pm 2B)/4$, and boundedness on $\mathbb{R}$ when $\mathrm{Re}(\nu) = 0$.

## Source correspondence

* `manres.tex` (`arXiv:2211.12895v1`), Section 3.3
  (`\label{op.Sch}`–`\label{eq.whp.g2}`, lines 772–845):
  * `\eqref{op.Sch}`: `IsSchrodingerEigenfunction`.
  * `\eqref{sol.Sch}` and $\Psi, \gamma_1, \gamma_2$: `twoGapPsi`, `twoGapPsiReal`,
    `bakerAkhiezerPlus`, `bakerAkhiezerMinus`, `isSchrodingerEigenfunction_bakerAkhiezer`,
    `bakerAkhiezer_linearIndependent`.
  * `\eqref{eq.curve.g2}` and $C_3, C_4$: `twoGapConstC3`, `twoGapConstC4`, `twoGapSpectralPoly`,
    `twoGap_ermakov_polynomial_identity`, `twoGapConst_const_of_isTwoGapODE`.
  * `\eqref{eq.uj.g2}`, `\eqref{eq.whp.g2}`, and stationary component formulas at $E_1, E_2$:
    `twoGapPsi_at_spectral_points`, `whp_isSchrodingerEigenfunction_of_isReducedLinearODE`,
    `isReducedLinearODE_of_twoGapBakerAkhiezer`, `norm_bakerAkhiezer_of_re_eq_zero`,
    `isBounded_bakerAkhiezer_of_re_eq_zero`.
-/

public section

namespace Papers.arxiv_2211_12895

open Complex Matrix
open scoped ContDiff

/-! ### Private calculus helpers -/

private theorem contDiff_succ_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {n : ℕ} (hf : ContDiff ℝ (n + 1) f) :
    ContDiff ℝ n (deriv f) :=
  (contDiff_succ_iff_deriv.mp hf).2.2

private theorem contDiff_of_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {n : ℕ} (hf : Differentiable ℝ f) (hdf : ContDiff ℝ n (deriv f)) :
    ContDiff ℝ (n + 1) f :=
  contDiff_succ_iff_deriv.mpr ⟨hf, fun h ↦ absurd h WithTop.coe_ne_top, hdf⟩

private theorem ofReal_deriv_eq {u : ℝ → ℝ} (hu : Differentiable ℝ u) (t : ℝ) :
    deriv (fun τ ↦ (u τ : ℂ)) t = ↑(deriv u t) := by
  have hd : HasDerivAt (fun τ ↦ (u τ : ℂ)) ↑(deriv u t) t := by
    simpa [Function.comp_def] using
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hu t).hasDerivAt
  exact hd.deriv

private theorem ofReal_second_deriv_eq {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) (t : ℝ) :
    deriv (deriv (fun τ ↦ (u τ : ℂ))) t = ↑(deriv (deriv u) t) := by
  have hu1 : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hdu1 : Differentiable ℝ (deriv u) :=
    (contDiff_succ_deriv hu).differentiable (by norm_num)
  have hd1 : deriv (fun τ ↦ (u τ : ℂ)) = fun τ ↦ ↑(deriv u τ) :=
    funext fun τ ↦ ofReal_deriv_eq hu1 τ
  rw [hd1]
  exact ofReal_deriv_eq hdu1 t

/-! ### Stationary Schrödinger operator and two-gap trace polynomial -/

/-- A $C^2$ complex-valued function `ψ : ℝ → ℂ` is an eigenfunction of the one-dimensional
Schrödinger operator `∂_t² - 2 u(t)` at spectral parameter `E : ℂ` if
`ψ''(t) - 2 u(t) ψ(t) = E ψ(t)` for all `t : ℝ`. -/
def IsSchrodingerEigenfunction (u : ℝ → ℂ) (E : ℂ) (ψ : ℝ → ℂ) : Prop :=
  ContDiff ℝ 2 ψ ∧ ∀ t, deriv (deriv ψ) t - 2 * u t * ψ t = E * ψ t

theorem isSchrodingerEigenfunction_def (u : ℝ → ℂ) (E : ℂ) (ψ : ℝ → ℂ) :
    IsSchrodingerEigenfunction u E ψ =
      (ContDiff ℝ 2 ψ ∧ ∀ t, deriv (deriv ψ) t - 2 * u t * ψ t = E * ψ t) := by rfl

@[simp, grind =]
theorem isSchrodingerEigenfunction_iff (u : ℝ → ℂ) (E : ℂ) (ψ : ℝ → ℂ) :
    IsSchrodingerEigenfunction u E ψ ↔
      ContDiff ℝ 2 ψ ∧ ∀ t, deriv (deriv ψ) t - 2 * u t * ψ t = E * ψ t := Iff.rfl

/-- Any solution `(hp₁, hp₂, hq₁, hq₂)` of `IsReducedLinearODE c₁ c₂ c₃` consists of Schrödinger
eigenfunctions for potential `2 u = 2 (hp₁ hq₁ + hp₂ hq₂)` at spectral parameters
`E₁ = -(A + 2 B) / 4` and `E₂ = -(A - 2 B) / 4`, where `A = c₁² - 6 (c₃ + c₂)` and
`B = c₃ - c₂`. -/
theorem whp_isSchrodingerEigenfunction_of_isReducedLinearODE
    (c₁ c₂ c₃ : ℂ) (hp₁ hp₂ hq₁ hq₂ : ℝ → ℂ)
    (h : IsReducedLinearODE c₁ c₂ c₃ hp₁ hp₂ hq₁ hq₂) :
    let u : ℝ → ℂ := fun t ↦ hp₁ t * hq₁ t + hp₂ t * hq₂ t
    let A := c₁ ^ 2 - 6 * (c₃ + c₂)
    let B := c₃ - c₂
    IsSchrodingerEigenfunction u (-((A + 2 * B) / 4)) hp₁ ∧
    IsSchrodingerEigenfunction u (-((A - 2 * B) / 4)) hp₂ ∧
    IsSchrodingerEigenfunction u (-((A + 2 * B) / 4)) hq₁ ∧
    IsSchrodingerEigenfunction u (-((A - 2 * B) / 4)) hq₂ := by
  have heq := whp_twoGap_equations c₁ c₂ c₃ hp₁ hp₂ hq₁ hq₂ h
  rw [isReducedLinearODE_def] at h
  rcases h with ⟨hp1_cd, hp2_cd, hq1_cd, hq2_cd, _⟩
  exact ⟨⟨hp1_cd, fun t ↦ (heq t).1⟩, ⟨hp2_cd, fun t ↦ (heq t).2.1⟩,
    ⟨hq1_cd, fun t ↦ (heq t).2.2.1⟩, ⟨hq2_cd, fun t ↦ (heq t).2.2.2⟩⟩

/-- Quadratic spectral trace polynomial
`Ψ(E, t) = E² + (A/2 - u(t)) E + (A² - 4 B² + 8 C₁ B)/16 - (A/2) u(t) - (u''(t) - 6 u(t)²)/4`
associated with a two-gap potential `2 u`. -/
noncomputable def twoGapPsi (A B C₁ : ℂ) (u : ℝ → ℂ) (E : ℂ) (t : ℝ) : ℂ :=
  E ^ 2 + (A / 2 - u t) * E + (A ^ 2 - 4 * B ^ 2 + 8 * C₁ * B) / 16 -
    (A / 2) * u t - (deriv (deriv u) t - 6 * u t ^ 2) / 4

theorem twoGapPsi_def (A B C₁ : ℂ) (u : ℝ → ℂ) (E : ℂ) :
    twoGapPsi A B C₁ u E = fun t ↦
      E ^ 2 + (A / 2 - u t) * E + (A ^ 2 - 4 * B ^ 2 + 8 * C₁ * B) / 16 -
        (A / 2) * u t - (deriv (deriv u) t - 6 * u t ^ 2) / 4 := by rfl

@[simp, grind =]
theorem twoGapPsi_apply (A B C₁ : ℂ) (u : ℝ → ℂ) (E : ℂ) (t : ℝ) :
    twoGapPsi A B C₁ u E t =
      E ^ 2 + (A / 2 - u t) * E + (A ^ 2 - 4 * B ^ 2 + 8 * C₁ * B) / 16 -
        (A / 2) * u t - (deriv (deriv u) t - 6 * u t ^ 2) / 4 := by rfl

/-- Real-valued quadratic spectral trace polynomial `Ψ(E, t)` for real parameters `A, B, C₁, E`
and real potential `u : ℝ → ℝ`. -/
noncomputable def twoGapPsiReal (A B C₁ : ℝ) (u : ℝ → ℝ) (E t : ℝ) : ℝ :=
  E ^ 2 + (A / 2 - u t) * E + (A ^ 2 - 4 * B ^ 2 + 8 * C₁ * B) / 16 -
    (A / 2) * u t - (deriv (deriv u) t - 6 * u t ^ 2) / 4

theorem twoGapPsiReal_def (A B C₁ : ℝ) (u : ℝ → ℝ) (E : ℝ) :
    twoGapPsiReal A B C₁ u E = fun t ↦
      E ^ 2 + (A / 2 - u t) * E + (A ^ 2 - 4 * B ^ 2 + 8 * C₁ * B) / 16 -
        (A / 2) * u t - (deriv (deriv u) t - 6 * u t ^ 2) / 4 := by rfl

@[simp, grind =]
theorem twoGapPsiReal_apply (A B C₁ : ℝ) (u : ℝ → ℝ) (E t : ℝ) :
    twoGapPsiReal A B C₁ u E t =
      E ^ 2 + (A / 2 - u t) * E + (A ^ 2 - 4 * B ^ 2 + 8 * C₁ * B) / 16 -
        (A / 2) * u t - (deriv (deriv u) t - 6 * u t ^ 2) / 4 := by rfl

/-- Compatibility between `twoGapPsiReal` and `twoGapPsi` under complexification for $C^2$ real
potentials `u : ℝ → ℝ`. -/
theorem ofReal_twoGapPsiReal (A B C₁ : ℝ) (u : ℝ → ℝ) (hu : ContDiff ℝ 2 u) (E t : ℝ) :
    (twoGapPsiReal A B C₁ u E t : ℂ) =
      twoGapPsi (A : ℂ) (B : ℂ) (C₁ : ℂ) (fun τ ↦ (u τ : ℂ)) (E : ℂ) t := by
  rw [twoGapPsiReal_apply, twoGapPsi_apply, ofReal_second_deriv_eq hu t]
  push_cast
  ring

/-- Linear spectral-curve coefficient `C₃` expressed in terms of `u, u', u'', u'''` and
`(γ₁, γ₂, C₂)`. -/
noncomputable def twoGapConstC3 (γ₁ γ₂ C₂ : ℂ) (u : ℝ → ℂ) (t : ℝ) : ℂ :=
  let ut := deriv u t
  let utt := deriv (deriv u) t
  let uttt := deriv (deriv (deriv u)) t
  (1 / 8) * ut * uttt - (1 / 16) * utt ^ 2 + (1 / 4) * (γ₁ - 5 * u t) * ut ^ 2 +
    (5 / 4) * u t ^ 4 - γ₁ * u t ^ 3 + γ₂ * u t ^ 2 + (1 / 8) * C₂ * u t +
    γ₂ ^ 2 - (1 / 8) * γ₁ * C₂

theorem twoGapConstC3_def (γ₁ γ₂ C₂ : ℂ) (u : ℝ → ℂ) :
    twoGapConstC3 γ₁ γ₂ C₂ u = fun t ↦
      let ut := deriv u t
      let utt := deriv (deriv u) t
      let uttt := deriv (deriv (deriv u)) t
      (1 / 8) * ut * uttt - (1 / 16) * utt ^ 2 + (1 / 4) * (γ₁ - 5 * u t) * ut ^ 2 +
        (5 / 4) * u t ^ 4 - γ₁ * u t ^ 3 + γ₂ * u t ^ 2 + (1 / 8) * C₂ * u t +
        γ₂ ^ 2 - (1 / 8) * γ₁ * C₂ := by rfl

@[simp, grind =]
theorem twoGapConstC3_apply (γ₁ γ₂ C₂ : ℂ) (u : ℝ → ℂ) (t : ℝ) :
    twoGapConstC3 γ₁ γ₂ C₂ u t =
      (1 / 8) * deriv u t * deriv (deriv (deriv u)) t -
        (1 / 16) * deriv (deriv u) t ^ 2 +
        (1 / 4) * (γ₁ - 5 * u t) * deriv u t ^ 2 +
        (5 / 4) * u t ^ 4 - γ₁ * u t ^ 3 + γ₂ * u t ^ 2 + (1 / 8) * C₂ * u t +
        γ₂ ^ 2 - (1 / 8) * γ₁ * C₂ := by rfl

/-- Constant spectral-curve coefficient `C₄` expressed in terms of `u, u', u'', u'''` and
`(γ₁, γ₂, C₂)`. -/
noncomputable def twoGapConstC4 (γ₁ γ₂ C₂ : ℂ) (u : ℝ → ℂ) (t : ℝ) : ℂ :=
  let ut := deriv u t
  let utt := deriv (deriv u) t
  let uttt := deriv (deriv (deriv u)) t
  (1 / 64) * uttt ^ 2 + (1 / 8) * (γ₁ - 3 * u t) * ut * uttt - (1 / 8) * u t * utt ^ 2 +
    (1 / 32) * (C₂ + 16 * γ₂ * u t - 24 * γ₁ * u t ^ 2 + 40 * u t ^ 3 + 2 * ut ^ 2) * utt +
    (1 / 8) * (2 * γ₁ ^ 2 - 2 * γ₂ - 10 * γ₁ * u t + 15 * u t ^ 2) * ut ^ 2 -
    3 * u t ^ 5 + (7 / 2) * γ₁ * u t ^ 4 - (γ₁ ^ 2 + 2 * γ₂) * u t ^ 3 +
    (1 / 16) * (16 * γ₁ * γ₂ - 3 * C₂) * u t ^ 2 + (1 / 8) * γ₁ * C₂ * u t -
    (1 / 8) * γ₂ * C₂

theorem twoGapConstC4_def (γ₁ γ₂ C₂ : ℂ) (u : ℝ → ℂ) :
    twoGapConstC4 γ₁ γ₂ C₂ u = fun t ↦
      let ut := deriv u t
      let utt := deriv (deriv u) t
      let uttt := deriv (deriv (deriv u)) t
      (1 / 64) * uttt ^ 2 + (1 / 8) * (γ₁ - 3 * u t) * ut * uttt - (1 / 8) * u t * utt ^ 2 +
        (1 / 32) * (C₂ + 16 * γ₂ * u t - 24 * γ₁ * u t ^ 2 + 40 * u t ^ 3 + 2 * ut ^ 2) * utt +
        (1 / 8) * (2 * γ₁ ^ 2 - 2 * γ₂ - 10 * γ₁ * u t + 15 * u t ^ 2) * ut ^ 2 -
        3 * u t ^ 5 + (7 / 2) * γ₁ * u t ^ 4 - (γ₁ ^ 2 + 2 * γ₂) * u t ^ 3 +
        (1 / 16) * (16 * γ₁ * γ₂ - 3 * C₂) * u t ^ 2 + (1 / 8) * γ₁ * C₂ * u t -
        (1 / 8) * γ₂ * C₂ := by rfl

@[simp, grind =]
theorem twoGapConstC4_apply (γ₁ γ₂ C₂ : ℂ) (u : ℝ → ℂ) (t : ℝ) :
    twoGapConstC4 γ₁ γ₂ C₂ u t =
      (1 / 64) * deriv (deriv (deriv u)) t ^ 2 +
        (1 / 8) * (γ₁ - 3 * u t) * deriv u t * deriv (deriv (deriv u)) t -
        (1 / 8) * u t * deriv (deriv u) t ^ 2 +
        (1 / 32) * (C₂ + 16 * γ₂ * u t - 24 * γ₁ * u t ^ 2 + 40 * u t ^ 3 +
          2 * deriv u t ^ 2) * deriv (deriv u) t +
        (1 / 8) * (2 * γ₁ ^ 2 - 2 * γ₂ - 10 * γ₁ * u t + 15 * u t ^ 2) * deriv u t ^ 2 -
        3 * u t ^ 5 + (7 / 2) * γ₁ * u t ^ 4 - (γ₁ ^ 2 + 2 * γ₂) * u t ^ 3 +
        (1 / 16) * (16 * γ₁ * γ₂ - 3 * C₂) * u t ^ 2 + (1 / 8) * γ₁ * C₂ * u t -
        (1 / 8) * γ₂ * C₂ := by rfl

/-- Degree-five hyperelliptic polynomial
`E⁵ + 2 γ₁ E⁴ + (γ₁² + 2 γ₂) E³ + (2 γ₁ γ₂ - C₂ / 8) E² + C₃ E + C₄` defining the genus-two
spectral curve `ν² = P₅(E)` of a two-gap potential. -/
noncomputable def twoGapSpectralPoly (γ₁ γ₂ C₂ C₃ C₄ E : ℂ) : ℂ :=
  E ^ 5 + 2 * γ₁ * E ^ 4 + (γ₁ ^ 2 + 2 * γ₂) * E ^ 3 +
    (2 * γ₁ * γ₂ - C₂ / 8) * E ^ 2 + C₃ * E + C₄

theorem twoGapSpectralPoly_def (γ₁ γ₂ C₂ C₃ C₄ : ℂ) :
    twoGapSpectralPoly γ₁ γ₂ C₂ C₃ C₄ = fun E ↦
      E ^ 5 + 2 * γ₁ * E ^ 4 + (γ₁ ^ 2 + 2 * γ₂) * E ^ 3 +
        (2 * γ₁ * γ₂ - C₂ / 8) * E ^ 2 + C₃ * E + C₄ := by rfl

@[simp, grind =]
theorem twoGapSpectralPoly_apply (γ₁ γ₂ C₂ C₃ C₄ E : ℂ) :
    twoGapSpectralPoly γ₁ γ₂ C₂ C₃ C₄ E =
      E ^ 5 + 2 * γ₁ * E ^ 4 + (γ₁ ^ 2 + 2 * γ₂) * E ^ 3 +
        (2 * γ₁ * γ₂ - C₂ / 8) * E ^ 2 + C₃ * E + C₄ := by rfl

/-! ### Smoothness bootstrap, Ermakov polynomial identity, and constancy of `C₃, C₄` -/

/-- Every solution `u` of the fourth-order stationary two-gap ODE `IsTwoGapODE A B C₁ C₂ u`
bootstraps from $C^4$ regularity to $C^\infty$ smoothness on `ℝ`. -/
theorem contDiff_infty_of_isTwoGapODE (A B C₁ C₂ : ℂ) (u : ℝ → ℂ)
    (h : IsTwoGapODE A B C₁ C₂ u) :
    ContDiff ℝ ∞ u := by
  rw [isTwoGapODE_def] at h
  rcases h with ⟨hu4, hode⟩
  have h4eq : deriv (deriv (deriv (deriv u))) =
      fun t ↦ 20 * u t * deriv (deriv u) t + 10 * deriv u t ^ 2 - 40 * u t ^ 3 -
        2 * A * (deriv (deriv u) t - 6 * u t ^ 2) -
        (A ^ 2 - 4 * B ^ 2 + 8 * C₁ * B) * u t - C₂ := by
    ext t
    have ht := hode t
    dsimp only at ht
    linear_combination ht
  have hboot : ∀ k : ℕ, ContDiff ℝ (k + 4) u := by
    intro k
    induction k with
    | zero => exact hu4
    | succ k ih =>
      have hu_diff : Differentiable ℝ u := ih.differentiable (by simp)
      have hdu : ContDiff ℝ (k + 3) (deriv u) := contDiff_succ_deriv ih
      have hdu_diff : Differentiable ℝ (deriv u) := hdu.differentiable (by simp)
      have hddu : ContDiff ℝ (k + 2) (deriv (deriv u)) := contDiff_succ_deriv hdu
      have hddu_diff : Differentiable ℝ (deriv (deriv u)) := hddu.differentiable (by simp)
      have hdddu : ContDiff ℝ (k + 1) (deriv (deriv (deriv u))) := contDiff_succ_deriv hddu
      have hdddu_diff : Differentiable ℝ (deriv (deriv (deriv u))) :=
        hdddu.differentiable (by simp)
      have hu_k1 : ContDiff ℝ (k + 1) u :=
        ih.of_le (by exact_mod_cast Nat.add_le_add_left (by decide : 1 ≤ 4) k)
      have hdu_k1 : ContDiff ℝ (k + 1) (deriv u) :=
        hdu.of_le (by exact_mod_cast Nat.add_le_add_left (by decide : 1 ≤ 3) k)
      have hddu_k1 : ContDiff ℝ (k + 1) (deriv (deriv u)) :=
        hddu.of_le (by exact_mod_cast Nat.add_le_add_left (by decide : 1 ≤ 2) k)
      have h4_cd : ContDiff ℝ (k + 1) (deriv (deriv (deriv (deriv u)))) := by
        rw [h4eq]
        exact ((((((contDiff_const.mul hu_k1).mul hddu_k1).add
          (contDiff_const.mul (hdu_k1.pow 2))).sub
          (contDiff_const.mul (hu_k1.pow 3))).sub
          (contDiff_const.mul (hddu_k1.sub (contDiff_const.mul (hu_k1.pow 2))))).sub
          (contDiff_const.mul hu_k1)).sub contDiff_const
      exact contDiff_of_deriv hu_diff
        (contDiff_of_deriv hdu_diff
          (contDiff_of_deriv hddu_diff
            (contDiff_of_deriv hdddu_diff h4_cd)))
  exact contDiff_infty.mpr fun n ↦
    (hboot n).of_le (by exact_mod_cast Nat.le_add_right n 4)

private theorem twoGapPsi_derivs (A B C₁ : ℂ) (u : ℝ → ℂ) (hu5 : ContDiff ℝ 5 u) (E : ℂ) :
    let Ψ := twoGapPsi A B C₁ u E
    let γ₁ := A / 2
    ContDiff ℝ 3 Ψ ∧
    (∀ t,
      deriv Ψ t =
        -deriv u t * E - γ₁ * deriv u t -
          (deriv (deriv (deriv u)) t - 12 * u t * deriv u t) / 4) ∧
    (∀ t,
      deriv (deriv Ψ) t =
        -deriv (deriv u) t * E - γ₁ * deriv (deriv u) t -
          (deriv (deriv (deriv (deriv u))) t - 12 * deriv u t ^ 2 -
            12 * u t * deriv (deriv u) t) / 4) ∧
    (∀ t,
      deriv (deriv (deriv Ψ)) t =
        -deriv (deriv (deriv u)) t * E - γ₁ * deriv (deriv (deriv u)) t -
          (deriv (deriv (deriv (deriv (deriv u)))) t -
            36 * deriv u t * deriv (deriv u) t -
            12 * u t * deriv (deriv (deriv u)) t) / 4) := by
  intro Ψ γ₁
  have hdu4 : ContDiff ℝ 4 (deriv u) := contDiff_succ_deriv hu5
  have hddu3 : ContDiff ℝ 3 (deriv (deriv u)) := contDiff_succ_deriv hdu4
  have hdddu2 : ContDiff ℝ 2 (deriv (deriv (deriv u))) := contDiff_succ_deriv hddu3
  have hddddu1 : ContDiff ℝ 1 (deriv (deriv (deriv (deriv u)))) := contDiff_succ_deriv hdddu2
  have hu3 : ContDiff ℝ 3 u := hu5.of_le (by norm_num)
  have hu_d : Differentiable ℝ u := hu5.differentiable (by norm_num)
  have hdu_d : Differentiable ℝ (deriv u) := hdu4.differentiable (by norm_num)
  have hddu_d : Differentiable ℝ (deriv (deriv u)) := hddu3.differentiable (by norm_num)
  have hdddu_d : Differentiable ℝ (deriv (deriv (deriv u))) :=
    hdddu2.differentiable (by norm_num)
  have hddddu_d : Differentiable ℝ (deriv (deriv (deriv (deriv u)))) :=
    hddddu1.differentiable (by norm_num)
  have hΨ_cd : ContDiff ℝ 3 Ψ := by
    dsimp only [Ψ]
    rw [twoGapPsi_def]
    exact ((((contDiff_const.add ((contDiff_const.sub hu3).mul contDiff_const)).add
      contDiff_const).sub (contDiff_const.mul hu3)).sub
      ((hddu3.sub (contDiff_const.mul (hu3.pow 2))).div_const 4))
  have hd1 : ∀ t, HasDerivAt Ψ
      (-deriv u t * E - γ₁ * deriv u t -
        (deriv (deriv (deriv u)) t - 12 * u t * deriv u t) / 4) t := fun t ↦ by
    dsimp only [Ψ]
    rw [twoGapPsi_def]
    have hI1 : HasDerivAt (fun τ ↦ (deriv (deriv u) τ - 6 * u τ ^ 2) / 4)
        ((deriv (deriv (deriv u)) t - 12 * u t * deriv u t) / 4) t := by
      convert ((hddu_d t).hasDerivAt.sub
        (((hu_d t).hasDerivAt.pow 2).const_mul 6)).div_const 4 using 1
      ring
    have hlin : HasDerivAt
        (fun τ ↦ E ^ 2 + (A / 2 - u τ) * E + (A ^ 2 - 4 * B ^ 2 + 8 * C₁ * B) / 16 -
          (A / 2) * u τ)
        (-deriv u t * E - γ₁ * deriv u t) t := by
      convert ((((hu_d t).hasDerivAt.const_sub (A / 2)).mul_const E).const_add (E ^ 2)
        |>.add_const ((A ^ 2 - 4 * B ^ 2 + 8 * C₁ * B) / 16)).sub
        ((hu_d t).hasDerivAt.const_mul (A / 2)) using 1
    exact hlin.sub hI1
  have hd1_eq : deriv Ψ = fun t ↦
      -deriv u t * E - γ₁ * deriv u t -
        (deriv (deriv (deriv u)) t - 12 * u t * deriv u t) / 4 :=
    funext fun t ↦ (hd1 t).deriv
  have hd2 : ∀ t, HasDerivAt (deriv Ψ)
      (-deriv (deriv u) t * E - γ₁ * deriv (deriv u) t -
        (deriv (deriv (deriv (deriv u))) t - 12 * deriv u t ^ 2 -
          12 * u t * deriv (deriv u) t) / 4) t := fun t ↦ by
    rw [hd1_eq]
    have hterm : HasDerivAt
        (fun τ ↦ (deriv (deriv (deriv u)) τ - 12 * u τ * deriv u τ) / 4)
        ((deriv (deriv (deriv (deriv u))) t - 12 * deriv u t ^ 2 -
          12 * u t * deriv (deriv u) t) / 4) t := by
      have hm : HasDerivAt (fun τ ↦ 12 * u τ * deriv u τ)
          (12 * deriv u t ^ 2 + 12 * u t * deriv (deriv u) t) t := by
        convert (((hu_d t).hasDerivAt.const_mul 12).mul (hdu_d t).hasDerivAt) using 1
        ring
      convert ((hdddu_d t).hasDerivAt.sub hm).div_const 4 using 1
      ring
    have hlin : HasDerivAt (fun τ ↦ -deriv u τ * E - γ₁ * deriv u τ)
        (-deriv (deriv u) t * E - γ₁ * deriv (deriv u) t) t := by
      convert (((hdu_d t).hasDerivAt.neg.mul_const E).sub
        ((hdu_d t).hasDerivAt.const_mul γ₁)) using 1
    exact hlin.sub hterm
  have hd2_eq : deriv (deriv Ψ) = fun t ↦
      -deriv (deriv u) t * E - γ₁ * deriv (deriv u) t -
        (deriv (deriv (deriv (deriv u))) t - 12 * deriv u t ^ 2 -
          12 * u t * deriv (deriv u) t) / 4 :=
    funext fun t ↦ (hd2 t).deriv
  have hd3 : ∀ t, HasDerivAt (deriv (deriv Ψ))
      (-deriv (deriv (deriv u)) t * E - γ₁ * deriv (deriv (deriv u)) t -
        (deriv (deriv (deriv (deriv (deriv u)))) t -
          36 * deriv u t * deriv (deriv u) t -
          12 * u t * deriv (deriv (deriv u)) t) / 4) t := fun t ↦ by
    rw [hd2_eq]
    have hterm : HasDerivAt
        (fun τ ↦ (deriv (deriv (deriv (deriv u))) τ - 12 * deriv u τ ^ 2 -
          12 * u τ * deriv (deriv u) τ) / 4)
        ((deriv (deriv (deriv (deriv (deriv u)))) t -
          36 * deriv u t * deriv (deriv u) t -
          12 * u t * deriv (deriv (deriv u)) t) / 4) t := by
      have hm1 : HasDerivAt (fun τ ↦ 12 * deriv u τ ^ 2)
          (24 * deriv u t * deriv (deriv u) t) t := by
        convert (((hdu_d t).hasDerivAt.pow 2).const_mul 12) using 1
        ring
      have hm2 : HasDerivAt (fun τ ↦ 12 * u τ * deriv (deriv u) τ)
          (12 * deriv u t * deriv (deriv u) t +
            12 * u t * deriv (deriv (deriv u)) t) t := by
        convert (((hu_d t).hasDerivAt.const_mul 12).mul (hddu_d t).hasDerivAt) using 1
      convert (((hddddu_d t).hasDerivAt.sub hm1).sub hm2).div_const 4 using 1
      ring
    have hlin : HasDerivAt (fun τ ↦ -deriv (deriv u) τ * E - γ₁ * deriv (deriv u) τ)
        (-deriv (deriv (deriv u)) t * E - γ₁ * deriv (deriv (deriv u)) t) t := by
      convert (((hddu_d t).hasDerivAt.neg.mul_const E).sub
        ((hddu_d t).hasDerivAt.const_mul γ₁)) using 1
    exact hlin.sub hterm
  exact ⟨hΨ_cd, fun t ↦ congrFun hd1_eq t, fun t ↦ congrFun hd2_eq t,
    fun t ↦ (hd3 t).deriv⟩

/-- Exact Ermakov–Pinney spectral-curve polynomial identity: along any solution `u` of
`IsTwoGapODE A B C₁ C₂ u`, the differential expression
`(2 u + E) Ψ² - (1 / 2) Ψ Ψ'' + (1 / 4) (Ψ')²` equals
`twoGapSpectralPoly γ₁ γ₂ C₂ (twoGapConstC3 γ₁ γ₂ C₂ u t) (twoGapConstC4 γ₁ γ₂ C₂ u t) E`
for all `E : ℂ` and `t : ℝ`. -/
theorem twoGap_ermakov_polynomial_identity
    (A B C₁ C₂ : ℂ) (u : ℝ → ℂ) (h : IsTwoGapODE A B C₁ C₂ u) (E : ℂ) (t : ℝ) :
    let γ₁ := A / 2
    let γ₂ := (A ^ 2 - 4 * B ^ 2 + 8 * C₁ * B) / 16
    let Ψ := twoGapPsi A B C₁ u E
    (2 * u t + E) * Ψ t ^ 2 - (1 / 2) * Ψ t * deriv (deriv Ψ) t +
      (1 / 4) * deriv Ψ t ^ 2 =
      twoGapSpectralPoly γ₁ γ₂ C₂
        (twoGapConstC3 γ₁ γ₂ C₂ u t) (twoGapConstC4 γ₁ γ₂ C₂ u t) E := by
  have hu5 : ContDiff ℝ 5 u :=
    (contDiff_infty_of_isTwoGapODE A B C₁ C₂ u h).of_le (by simp)
  obtain ⟨_, hd1, hd2, _⟩ := twoGapPsi_derivs A B C₁ u hu5 E
  rw [isTwoGapODE_def] at h
  have hode := h.2 t
  intro γ₁ γ₂ Ψ
  change (2 * u t + E) * twoGapPsi A B C₁ u E t ^ 2 -
      (1 / 2) * twoGapPsi A B C₁ u E t * deriv (deriv (twoGapPsi A B C₁ u E)) t +
      (1 / 4) * deriv (twoGapPsi A B C₁ u E) t ^ 2 =
    twoGapSpectralPoly γ₁ γ₂ C₂
      (twoGapConstC3 γ₁ γ₂ C₂ u t) (twoGapConstC4 γ₁ γ₂ C₂ u t) E
  rw [hd1 t, hd2 t, twoGapPsi_apply, twoGapSpectralPoly_apply,
    twoGapConstC3_apply, twoGapConstC4_apply]
  have hu4_eq :
      deriv (deriv (deriv (deriv u))) t =
        20 * u t * deriv (deriv u) t + 10 * deriv u t ^ 2 - 40 * u t ^ 3 -
          2 * A * (deriv (deriv u) t - 6 * u t ^ 2) -
          (A ^ 2 - 4 * B ^ 2 + 8 * C₁ * B) * u t - C₂ := by
    dsimp only at hode
    linear_combination hode
  rw [hu4_eq]
  dsimp only [γ₁, γ₂]
  ring

/-- Along any solution `u` of `IsTwoGapODE A B C₁ C₂ u`, both `twoGapConstC3 γ₁ γ₂ C₂ u` and
`twoGapConstC4 γ₁ γ₂ C₂ u` have identically zero derivative and are therefore first integrals
(independent of `t : ℝ`). -/
theorem twoGapConst_const_of_isTwoGapODE
    (A B C₁ C₂ : ℂ) (u : ℝ → ℂ) (h : IsTwoGapODE A B C₁ C₂ u) (t : ℝ) :
    let γ₁ := A / 2
    let γ₂ := (A ^ 2 - 4 * B ^ 2 + 8 * C₁ * B) / 16
    twoGapConstC3 γ₁ γ₂ C₂ u t = twoGapConstC3 γ₁ γ₂ C₂ u 0 ∧
    twoGapConstC4 γ₁ γ₂ C₂ u t = twoGapConstC4 γ₁ γ₂ C₂ u 0 := by
  have hu_inf := contDiff_infty_of_isTwoGapODE A B C₁ C₂ u h
  have hu5 : ContDiff ℝ 5 u := hu_inf.of_le (by simp)
  have hu_d : Differentiable ℝ u := hu5.differentiable (by norm_num)
  have hdu_d : Differentiable ℝ (deriv u) :=
    (contDiff_succ_deriv hu5).differentiable (by norm_num)
  have hddu_d : Differentiable ℝ (deriv (deriv u)) :=
    (contDiff_succ_deriv (contDiff_succ_deriv hu5)).differentiable (by norm_num)
  have hode5 : ∀ τ,
      deriv (deriv (deriv (deriv (deriv u)))) τ =
        40 * deriv u τ * deriv (deriv u) τ +
          20 * u τ * deriv (deriv (deriv u)) τ -
          120 * u τ ^ 2 * deriv u τ -
          2 * A * (deriv (deriv (deriv u)) τ - 12 * u τ * deriv u τ) -
          (A ^ 2 - 4 * B ^ 2 + 8 * C₁ * B) * deriv u τ := by
    intro τ
    have h4eq : deriv (deriv (deriv (deriv u))) =
        fun s ↦ 20 * u s * deriv (deriv u) s + 10 * deriv u s ^ 2 - 40 * u s ^ 3 -
          2 * A * (deriv (deriv u) s - 6 * u s ^ 2) -
          (A ^ 2 - 4 * B ^ 2 + 8 * C₁ * B) * u s - C₂ := by
      ext s
      have hs := (isTwoGapODE_def A B C₁ C₂ u ▸ h).2 s
      dsimp only at hs
      linear_combination hs
    have hd_rhs : HasDerivAt
        (fun s ↦ 20 * u s * deriv (deriv u) s + 10 * deriv u s ^ 2 - 40 * u s ^ 3 -
          2 * A * (deriv (deriv u) s - 6 * u s ^ 2) -
          (A ^ 2 - 4 * B ^ 2 + 8 * C₁ * B) * u s - C₂)
        (40 * deriv u τ * deriv (deriv u) τ +
          20 * u τ * deriv (deriv (deriv u)) τ -
          120 * u τ ^ 2 * deriv u τ -
          2 * A * (deriv (deriv (deriv u)) τ - 12 * u τ * deriv u τ) -
          (A ^ 2 - 4 * B ^ 2 + 8 * C₁ * B) * deriv u τ) τ := by
      have hp1 : HasDerivAt (fun s ↦ 20 * u s * deriv (deriv u) s)
          (20 * deriv u τ * deriv (deriv u) τ +
            20 * u τ * deriv (deriv (deriv u)) τ) τ := by
        convert (((hu_d τ).hasDerivAt.const_mul 20).mul (hddu_d τ).hasDerivAt) using 1
      have hp2 : HasDerivAt (fun s ↦ 10 * deriv u s ^ 2 - 40 * u s ^ 3)
          (20 * deriv u τ * deriv (deriv u) τ - 120 * u τ ^ 2 * deriv u τ) τ := by
        convert (((hdu_d τ).hasDerivAt.pow 2).const_mul 10).sub
          (((hu_d τ).hasDerivAt.pow 3).const_mul 40) using 1
        ring
      have hp3 : HasDerivAt (fun s ↦ 2 * A * (deriv (deriv u) s - 6 * u s ^ 2))
          (2 * A * (deriv (deriv (deriv u)) τ - 12 * u τ * deriv u τ)) τ := by
        convert ((hddu_d τ).hasDerivAt.sub
          (((hu_d τ).hasDerivAt.pow 2).const_mul 6)).const_mul (2 * A) using 1
        ring
      convert (((hp1.add hp2).sub hp3).sub
        ((hu_d τ).hasDerivAt.const_mul (A ^ 2 - 4 * B ^ 2 + 8 * C₁ * B))).sub_const C₂ using 1
      · ext s
        simp only [Pi.add_apply, Pi.sub_apply]
        ring
      · ring
    have h4_eq_d := congrArg (fun g ↦ deriv g τ) h4eq
    rw [h4_eq_d, hd_rhs.deriv]
  have hF_const : ∀ (E : ℂ) (s : ℝ),
      let Ψ := twoGapPsi A B C₁ u E
      (2 * u s + E) * Ψ s ^ 2 - (1 / 2) * Ψ s * deriv (deriv Ψ) s +
        (1 / 4) * deriv Ψ s ^ 2 =
      (2 * u 0 + E) * Ψ 0 ^ 2 - (1 / 2) * Ψ 0 * deriv (deriv Ψ) 0 +
        (1 / 4) * deriv Ψ 0 ^ 2 := by
    intro E s
    obtain ⟨hΨ_cd, hd1, _, hd3⟩ := twoGapPsi_derivs A B C₁ u hu5 E
    let Ψ := twoGapPsi A B C₁ u E
    have hΨ_d : Differentiable ℝ Ψ := hΨ_cd.differentiable (by norm_num)
    have hdΨ_d : Differentiable ℝ (deriv Ψ) :=
      (contDiff_succ_deriv hΨ_cd).differentiable (by norm_num)
    have hddΨ_d : Differentiable ℝ (deriv (deriv Ψ)) :=
      (contDiff_succ_deriv (contDiff_succ_deriv hΨ_cd)).differentiable (by norm_num)
    let F : ℝ → ℂ := fun τ ↦
      (2 * u τ + E) * Ψ τ ^ 2 - (1 / 2) * Ψ τ * deriv (deriv Ψ) τ +
        (1 / 4) * deriv Ψ τ ^ 2
    have hF_deriv : ∀ τ, HasDerivAt F 0 τ := fun τ ↦ by
      have ht1 : HasDerivAt (fun x ↦ (2 * u x + E) * Ψ x ^ 2)
          (2 * deriv u τ * Ψ τ ^ 2 + (2 * u τ + E) * (2 * Ψ τ * deriv Ψ τ)) τ := by
        convert (((hu_d τ).hasDerivAt.const_mul 2).add_const E).mul
          ((hΨ_d τ).hasDerivAt.pow 2) using 1
        simp only [Pi.pow_apply]
        ring
      have ht2 : HasDerivAt (fun x ↦ (1 / 2) * Ψ x * deriv (deriv Ψ) x)
          ((1 / 2) * deriv Ψ τ * deriv (deriv Ψ) τ +
            (1 / 2) * Ψ τ * deriv (deriv (deriv Ψ)) τ) τ := by
        convert (((hΨ_d τ).hasDerivAt.const_mul (1 / 2)).mul (hddΨ_d τ).hasDerivAt) using 1
      have ht3 : HasDerivAt (fun x ↦ (1 / 4) * deriv Ψ x ^ 2)
          ((1 / 2) * deriv Ψ τ * deriv (deriv Ψ) τ) τ := by
        convert (((hdΨ_d τ).hasDerivAt.pow 2).const_mul (1 / 4)) using 1
        ring
      have hcomb := (ht1.sub ht2).add ht3
      have hzero :
          2 * deriv u τ * Ψ τ ^ 2 + (2 * u τ + E) * (2 * Ψ τ * deriv Ψ τ) -
            ((1 / 2) * deriv Ψ τ * deriv (deriv Ψ) τ +
              (1 / 2) * Ψ τ * deriv (deriv (deriv Ψ)) τ) +
            (1 / 2) * deriv Ψ τ * deriv (deriv Ψ) τ = 0 := by
        have hLax : 2 * deriv u τ * Ψ τ + 2 * (2 * u τ + E) * deriv Ψ τ -
            (1 / 2) * deriv (deriv (deriv Ψ)) τ = 0 := by
          dsimp only [Ψ]
          rw [hd1 τ, hd3 τ, twoGapPsi_apply, hode5 τ]
          ring
        linear_combination Ψ τ * hLax
      exact hzero ▸ hcomb
    exact is_const_of_deriv_eq_zero (fun τ ↦ (hF_deriv τ).differentiableAt)
      (fun τ ↦ (hF_deriv τ).deriv) s 0
  intro γ₁ γ₂
  have hE0_t := twoGap_ermakov_polynomial_identity A B C₁ C₂ u h 0 t
  have hE0_0 := twoGap_ermakov_polynomial_identity A B C₁ C₂ u h 0 0
  have hE1_t := twoGap_ermakov_polynomial_identity A B C₁ C₂ u h 1 t
  have hE1_0 := twoGap_ermakov_polynomial_identity A B C₁ C₂ u h 1 0
  have hc0 := hF_const 0 t
  have hc1 := hF_const 1 t
  dsimp only at hE0_t hE0_0 hE1_t hE1_0 hc0 hc1
  rw [hE0_t, hE0_0] at hc0
  rw [hE1_t, hE1_0] at hc1
  simp only [twoGapSpectralPoly_apply] at hc0 hc1
  have hC4 : twoGapConstC4 γ₁ γ₂ C₂ u t = twoGapConstC4 γ₁ γ₂ C₂ u 0 := by
    linear_combination hc0
  have hC3 : twoGapConstC3 γ₁ γ₂ C₂ u t = twoGapConstC3 γ₁ γ₂ C₂ u 0 := by
    linear_combination hc1 - hC4
  exact ⟨hC3, hC4⟩

/-! ### Baker–Akhiezer eigenfunctions, stationary reconstruction, and boundedness -/

/-- Positive-branch Baker–Akhiezer function `ε √Ψ(t) exp(ν ∫₀ᵗ dτ / Ψ(τ))`. -/
noncomputable def bakerAkhiezerPlus (Ψ : ℝ → ℝ) (ε ν : ℂ) (t : ℝ) : ℂ :=
  ε * (Real.sqrt (Ψ t) : ℂ) *
    Complex.exp (ν * ∫ τ in (0 : ℝ)..t, (1 / (Ψ τ : ℂ)))

/-- Negative-branch Baker–Akhiezer function `ε √Ψ(t) exp(-ν ∫₀ᵗ dτ / Ψ(τ))`. -/
noncomputable def bakerAkhiezerMinus (Ψ : ℝ → ℝ) (ε ν : ℂ) (t : ℝ) : ℂ :=
  ε * (Real.sqrt (Ψ t) : ℂ) *
    Complex.exp (-ν * ∫ τ in (0 : ℝ)..t, (1 / (Ψ τ : ℂ)))

theorem bakerAkhiezerPlus_def (Ψ : ℝ → ℝ) (ε ν : ℂ) :
    bakerAkhiezerPlus Ψ ε ν = fun t ↦
      ε * (Real.sqrt (Ψ t) : ℂ) *
        Complex.exp (ν * ∫ τ in (0 : ℝ)..t, (1 / (Ψ τ : ℂ))) := by rfl

@[simp, grind =]
theorem bakerAkhiezerPlus_apply (Ψ : ℝ → ℝ) (ε ν : ℂ) (t : ℝ) :
    bakerAkhiezerPlus Ψ ε ν t =
      ε * (Real.sqrt (Ψ t) : ℂ) *
        Complex.exp (ν * ∫ τ in (0 : ℝ)..t, (1 / (Ψ τ : ℂ))) := by rfl

theorem bakerAkhiezerMinus_def (Ψ : ℝ → ℝ) (ε ν : ℂ) :
    bakerAkhiezerMinus Ψ ε ν = fun t ↦
      ε * (Real.sqrt (Ψ t) : ℂ) *
        Complex.exp (-ν * ∫ τ in (0 : ℝ)..t, (1 / (Ψ τ : ℂ))) := by rfl

@[simp, grind =]
theorem bakerAkhiezerMinus_apply (Ψ : ℝ → ℝ) (ε ν : ℂ) (t : ℝ) :
    bakerAkhiezerMinus Ψ ε ν t =
      ε * (Real.sqrt (Ψ t) : ℂ) *
        Complex.exp (-ν * ∫ τ in (0 : ℝ)..t, (1 / (Ψ τ : ℂ))) := by rfl

private theorem bakerAkhiezer_eq_phaseAmplitude (Ψ : ℝ → ℝ) (ε ν : ℂ) :
    bakerAkhiezerPlus Ψ ε ν = (fun t ↦ ε * phaseAmplitudeQ Ψ (-Complex.I * ν) t) ∧
    bakerAkhiezerMinus Ψ ε ν = (fun t ↦ ε * phaseAmplitudeP Ψ (-Complex.I * ν) t) := by
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  constructor
  · ext t
    rw [bakerAkhiezerPlus_apply, phaseAmplitudeQ_apply]
    have harg : Complex.I * (-Complex.I * ν) * (∫ τ in (0 : ℝ)..t, (1 / (Ψ τ : ℂ))) =
        ν * (∫ τ in (0 : ℝ)..t, (1 / (Ψ τ : ℂ))) := by
      linear_combination -ν * (∫ τ in (0 : ℝ)..t, (1 / (Ψ τ : ℂ))) * hI2
    rw [harg, mul_assoc]
  · ext t
    rw [bakerAkhiezerMinus_apply, phaseAmplitudeP_apply]
    have harg : -Complex.I * (-Complex.I * ν) * (∫ τ in (0 : ℝ)..t, (1 / (Ψ τ : ℂ))) =
        -ν * (∫ τ in (0 : ℝ)..t, (1 / (Ψ τ : ℂ))) := by
      linear_combination ν * (∫ τ in (0 : ℝ)..t, (1 / (Ψ τ : ℂ))) * hI2
    rw [harg, mul_assoc]

/-- Pointwise product `ψ₁(t) ψ₂(t) = ε₁ ε₂ Ψ(t)` and constant Wronskian
`W[ψ₁, ψ₂](t) = -2 ε₁ ε₂ ν` of the Baker–Akhiezer pair `(bakerAkhiezerPlus, bakerAkhiezerMinus)`. -/
theorem bakerAkhiezer_mul_and_wronskian
    (Ψ : ℝ → ℝ) (ε₁ ε₂ ν : ℂ) (hΨ_pos : ∀ t, 0 < Ψ t) (hΨ_cd : ContDiff ℝ 2 Ψ) :
    (∀ t, bakerAkhiezerPlus Ψ ε₁ ν t * bakerAkhiezerMinus Ψ ε₂ ν t = ε₁ * ε₂ * (Ψ t : ℂ)) ∧
    (∀ t, wronskian (bakerAkhiezerPlus Ψ ε₁ ν) (bakerAkhiezerMinus Ψ ε₂ ν) t =
      -2 * ε₁ * ε₂ * ν) := by
  obtain ⟨hplus, _⟩ := bakerAkhiezer_eq_phaseAmplitude Ψ ε₁ ν
  obtain ⟨_, hminus⟩ := bakerAkhiezer_eq_phaseAmplitude Ψ ε₂ ν
  obtain ⟨hp_cd, hq_cd⟩ := contDiff_two_phaseAmplitude Ψ (-Complex.I * ν) hΨ_pos hΨ_cd
  obtain ⟨hmul, hW⟩ := phaseAmplitude_mul_and_wronskian Ψ (-Complex.I * ν) hΨ_pos hΨ_cd
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · rw [hplus, hminus]
    calc
      (ε₁ * phaseAmplitudeQ Ψ (-Complex.I * ν) t) *
          (ε₂ * phaseAmplitudeP Ψ (-Complex.I * ν) t)
          = ε₁ * ε₂ *
              (phaseAmplitudeP Ψ (-Complex.I * ν) t *
                phaseAmplitudeQ Ψ (-Complex.I * ν) t) := by ring
      _ = ε₁ * ε₂ * (Ψ t : ℂ) := by rw [hmul t]
  · rw [wronskian_apply, hplus, hminus]
    have hp_d : DifferentiableAt ℝ (phaseAmplitudeP Ψ (-Complex.I * ν)) t :=
      hp_cd.differentiable (by norm_num) t
    have hq_d : DifferentiableAt ℝ (phaseAmplitudeQ Ψ (-Complex.I * ν)) t :=
      hq_cd.differentiable (by norm_num) t
    have hd1 : deriv (fun τ ↦ ε₂ * phaseAmplitudeP Ψ (-Complex.I * ν) τ) t =
        ε₂ * deriv (phaseAmplitudeP Ψ (-Complex.I * ν)) t :=
      (hp_d.hasDerivAt.const_mul ε₂).deriv
    have hd2 : deriv (fun τ ↦ ε₁ * phaseAmplitudeQ Ψ (-Complex.I * ν) τ) t =
        ε₁ * deriv (phaseAmplitudeQ Ψ (-Complex.I * ν)) t :=
      (hq_d.hasDerivAt.const_mul ε₁).deriv
    rw [hd1, hd2]
    have hWt := hW t
    rw [wronskian_apply] at hWt
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination -ε₁ * ε₂ * hWt + 2 * ε₁ * ε₂ * ν * hI2

/-- When `ε₁ ≠ 0`, `ε₂ ≠ 0`, and `ν ≠ 0`, the two Baker–Akhiezer branches
`bakerAkhiezerPlus Ψ ε₁ ν` and `bakerAkhiezerMinus Ψ ε₂ ν` are `ℂ`-linearly independent on `ℝ`. -/
theorem bakerAkhiezer_linearIndependent
    (Ψ : ℝ → ℝ) (ε₁ ε₂ ν : ℂ) (hΨ_pos : ∀ t, 0 < Ψ t) (hΨ_cd : ContDiff ℝ 2 Ψ)
    (hε₁ : ε₁ ≠ 0) (hε₂ : ε₂ ≠ 0) (hν : ν ≠ 0) :
    LinearIndependent ℂ ![bakerAkhiezerPlus Ψ ε₁ ν, bakerAkhiezerMinus Ψ ε₂ ν] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hsum : ∀ t, g 0 * bakerAkhiezerPlus Ψ ε₁ ν t +
      g 1 * bakerAkhiezerMinus Ψ ε₂ ν t = 0 := fun t ↦ by
    have ht := congrFun hg t
    simpa [Fin.sum_univ_two] using ht
  obtain ⟨hplus, _⟩ := bakerAkhiezer_eq_phaseAmplitude Ψ ε₁ ν
  obtain ⟨_, hminus⟩ := bakerAkhiezer_eq_phaseAmplitude Ψ ε₂ ν
  obtain ⟨hp_cd, hq_cd⟩ := contDiff_two_phaseAmplitude Ψ (-Complex.I * ν) hΨ_pos hΨ_cd
  have hf1_d : DifferentiableAt ℝ (bakerAkhiezerPlus Ψ ε₁ ν) 0 := by
    rw [hplus]
    exact (hq_cd.differentiable (by norm_num) 0).const_mul ε₁
  have hf2_d : DifferentiableAt ℝ (bakerAkhiezerMinus Ψ ε₂ ν) 0 := by
    rw [hminus]
    exact (hp_cd.differentiable (by norm_num) 0).const_mul ε₂
  have hd0 : g 0 * deriv (bakerAkhiezerPlus Ψ ε₁ ν) 0 +
      g 1 * deriv (bakerAkhiezerMinus Ψ ε₂ ν) 0 = 0 := by
    have hd : HasDerivAt
        (fun t ↦ g 0 * bakerAkhiezerPlus Ψ ε₁ ν t + g 1 * bakerAkhiezerMinus Ψ ε₂ ν t)
        (g 0 * deriv (bakerAkhiezerPlus Ψ ε₁ ν) 0 +
          g 1 * deriv (bakerAkhiezerMinus Ψ ε₂ ν) 0) 0 := by
      convert (hf1_d.hasDerivAt.const_mul (g 0)).add (hf2_d.hasDerivAt.const_mul (g 1)) using 1
    have hzero_fn : (fun t ↦ g 0 * bakerAkhiezerPlus Ψ ε₁ ν t +
        g 1 * bakerAkhiezerMinus Ψ ε₂ ν t) = fun _ ↦ 0 := funext hsum
    rw [hzero_fn] at hd
    exact hd.unique (hasDerivAt_const 0 0)
  have hv0 := hsum 0
  have hW0 := (bakerAkhiezer_mul_and_wronskian Ψ ε₁ ε₂ ν hΨ_pos hΨ_cd).2 0
  rw [wronskian_apply] at hW0
  have hW_ne : -2 * ε₁ * ε₂ * ν ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hε₁) hε₂) hν
  have hg1 : g 1 * (-2 * ε₁ * ε₂ * ν) = 0 := by
    linear_combination
      bakerAkhiezerPlus Ψ ε₁ ν 0 * hd0 -
        deriv (bakerAkhiezerPlus Ψ ε₁ ν) 0 * hv0 - g 1 * hW0
  have hg1_zero : g 1 = 0 := (mul_eq_zero.mp hg1).resolve_right hW_ne
  have hg0 : g 0 * (-2 * ε₁ * ε₂ * ν) = 0 := by
    linear_combination
      deriv (bakerAkhiezerMinus Ψ ε₂ ν) 0 * hv0 -
        bakerAkhiezerMinus Ψ ε₂ ν 0 * hd0 - g 0 * hW0
  have hg0_zero : g 0 = 0 := (mul_eq_zero.mp hg0).resolve_right hW_ne
  intro i
  fin_cases i
  · exact hg0_zero
  · exact hg1_zero

/-- For any real solution `u : ℝ → ℝ` of `IsTwoGapODE (A : ℂ) (B : ℂ) (C₁ : ℂ) (C₂ : ℂ)` whose
trace polynomial `Ψ = twoGapPsiReal A B C₁ u E` is strictly positive on `ℝ`, if `ν` satisfies the
spectral curve equation `ν² = P₅(E)`, then both `bakerAkhiezerPlus Ψ ε₁ ν` and
`bakerAkhiezerMinus Ψ ε₂ ν` solve the Schrödinger equation `ψ'' - 2 u ψ = E ψ`. -/
theorem isSchrodingerEigenfunction_bakerAkhiezer
    (A B C₁ C₂ E : ℝ) (u : ℝ → ℝ) (ε₁ ε₂ ν : ℂ)
    (hu_ode : IsTwoGapODE (A : ℂ) (B : ℂ) (C₁ : ℂ) (C₂ : ℂ) (fun τ ↦ (u τ : ℂ)))
    (hΨ_pos : ∀ t, 0 < twoGapPsiReal A B C₁ u E t)
    (hν :
      let γ₁ : ℂ := (A : ℂ) / 2
      let γ₂ : ℂ := ((A : ℂ) ^ 2 - 4 * (B : ℂ) ^ 2 + 8 * (C₁ : ℂ) * (B : ℂ)) / 16
      let uc : ℝ → ℂ := fun τ ↦ (u τ : ℂ)
      ν ^ 2 = twoGapSpectralPoly γ₁ γ₂ (C₂ : ℂ)
        (twoGapConstC3 γ₁ γ₂ (C₂ : ℂ) uc 0)
        (twoGapConstC4 γ₁ γ₂ (C₂ : ℂ) uc 0) (E : ℂ)) :
    let Ψ := twoGapPsiReal A B C₁ u E
    let uc : ℝ → ℂ := fun τ ↦ (u τ : ℂ)
    IsSchrodingerEigenfunction uc (E : ℂ) (bakerAkhiezerPlus Ψ ε₁ ν) ∧
    IsSchrodingerEigenfunction uc (E : ℂ) (bakerAkhiezerMinus Ψ ε₂ ν) := by
  let uc : ℝ → ℂ := fun τ ↦ (u τ : ℂ)
  let Ψ := twoGapPsiReal A B C₁ u E
  have huc_inf := contDiff_infty_of_isTwoGapODE (A : ℂ) (B : ℂ) (C₁ : ℂ) (C₂ : ℂ) uc hu_ode
  have hu_re : u = fun τ ↦ (uc τ).re := by ext τ; simp [uc]
  have hu_inf : ContDiff ℝ ∞ u := by
    rw [hu_re]
    exact Complex.reCLM.contDiff.comp huc_inf
  have hu2 : ContDiff ℝ 2 u := hu_inf.of_le (by simp)
  have hddu2 : ContDiff ℝ 2 (deriv (deriv u)) :=
    contDiff_succ_deriv (contDiff_succ_deriv (hu_inf.of_le (show (4 : WithTop ℕ∞) ≤ ∞ by simp)))
  have hΨ_cd : ContDiff ℝ 2 Ψ := by
    dsimp only [Ψ]
    rw [twoGapPsiReal_def]
    exact ((((contDiff_const.add ((contDiff_const.sub hu2).mul contDiff_const)).add
      contDiff_const).sub (contDiff_const.mul hu2)).sub
      ((hddu2.sub (contDiff_const.mul (hu2.pow 2))).div_const 4))
  have hΨ_eq : (fun τ ↦ (Ψ τ : ℂ)) = twoGapPsi (A : ℂ) (B : ℂ) (C₁ : ℂ) uc (E : ℂ) :=
    funext fun τ ↦ ofReal_twoGapPsiReal A B C₁ u hu2 E τ
  obtain ⟨hplus, _⟩ := bakerAkhiezer_eq_phaseAmplitude Ψ ε₁ ν
  obtain ⟨_, hminus⟩ := bakerAkhiezer_eq_phaseAmplitude Ψ ε₂ ν
  obtain ⟨hp_cd, hq_cd⟩ := contDiff_two_phaseAmplitude Ψ (-Complex.I * ν) hΨ_pos hΨ_cd
  have hcoeff : ∀ t,
      (2 * (Ψ t : ℂ) * ↑(deriv (deriv Ψ) t) - (↑(deriv Ψ t) : ℂ) ^ 2 -
          4 * (-Complex.I * ν) ^ 2) / (4 * (Ψ t : ℂ) ^ 2) =
        2 * uc t + (E : ℂ) := fun t ↦ by
    have herm := twoGap_ermakov_polynomial_identity (A : ℂ) (B : ℂ) (C₁ : ℂ) (C₂ : ℂ)
      uc hu_ode (E : ℂ) t
    obtain ⟨hC3, hC4⟩ := twoGapConst_const_of_isTwoGapODE (A : ℂ) (B : ℂ) (C₁ : ℂ) (C₂ : ℂ)
      uc hu_ode t
    dsimp only at herm hC3 hC4 hν
    rw [hC3, hC4, ← hν] at herm
    have hd1 : ↑(deriv Ψ t) = deriv (twoGapPsi (A : ℂ) (B : ℂ) (C₁ : ℂ) uc (E : ℂ)) t := by
      rw [← hΨ_eq, ofReal_deriv_eq (hΨ_cd.differentiable (by norm_num)) t]
    have hd2 : ↑(deriv (deriv Ψ) t) =
        deriv (deriv (twoGapPsi (A : ℂ) (B : ℂ) (C₁ : ℂ) uc (E : ℂ))) t := by
      rw [← hΨ_eq, ofReal_second_deriv_eq hΨ_cd t]
    have hΨt : (Ψ t : ℂ) = twoGapPsi (A : ℂ) (B : ℂ) (C₁ : ℂ) uc (E : ℂ) t :=
      congrFun hΨ_eq t
    rw [← hd1, ← hd2, ← hΨt] at herm
    have hΨ_ne : (Ψ t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hΨ_pos t).ne'
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    field_simp
    linear_combination -4 * herm - 4 * ν ^ 2 * hI2
  have hdd_pq := fun t ↦ phaseAmplitude_second_deriv Ψ (-Complex.I * ν) hΨ_pos hΨ_cd t
  refine ⟨⟨contDiff_const.mul hq_cd |> fun h ↦ hplus ▸ h, fun t ↦ ?_⟩,
    ⟨contDiff_const.mul hp_cd |> fun h ↦ hminus ▸ h, fun t ↦ ?_⟩⟩
  · have hq2 : deriv (deriv (bakerAkhiezerPlus Ψ ε₁ ν)) t =
        ε₁ * deriv (deriv (phaseAmplitudeQ Ψ (-Complex.I * ν))) t := by
      rw [hplus]
      have hd1 : deriv (fun τ ↦ ε₁ * phaseAmplitudeQ Ψ (-Complex.I * ν) τ) =
          fun τ ↦ ε₁ * deriv (phaseAmplitudeQ Ψ (-Complex.I * ν)) τ :=
        funext fun τ ↦ ((hq_cd.differentiable (by norm_num) τ).hasDerivAt.const_mul ε₁).deriv
      rw [hd1]
      exact (((contDiff_succ_deriv hq_cd).differentiable (by norm_num) t).hasDerivAt.const_mul
        ε₁).deriv
    rw [hq2, (hdd_pq t).2, hcoeff t, hplus]
    ring
  · have hp2 : deriv (deriv (bakerAkhiezerMinus Ψ ε₂ ν)) t =
        ε₂ * deriv (deriv (phaseAmplitudeP Ψ (-Complex.I * ν))) t := by
      rw [hminus]
      have hd1 : deriv (fun τ ↦ ε₂ * phaseAmplitudeP Ψ (-Complex.I * ν) τ) =
          fun τ ↦ ε₂ * deriv (phaseAmplitudeP Ψ (-Complex.I * ν)) τ :=
        funext fun τ ↦ ((hp_cd.differentiable (by norm_num) τ).hasDerivAt.const_mul ε₂).deriv
      rw [hd1]
      exact (((contDiff_succ_deriv hp_cd).differentiable (by norm_num) t).hasDerivAt.const_mul
        ε₂).deriv
    rw [hp2, (hdd_pq t).1, hcoeff t, hminus]
    ring

/-- Evaluation of `twoGapPsi` at `E₁ = -(A + 2 B) / 4` and `E₂ = -(A - 2 B) / 4` recovers
`B * u₁` and `-B * u₂` when `B ≠ 0`. -/
theorem twoGapPsi_at_spectral_points
    (A B C₁ : ℂ) (u : ℝ → ℂ) (hB : B ≠ 0) (t : ℝ) :
    let I₁ := deriv (deriv u) t - 6 * u t ^ 2
    let E₁ := -(A + 2 * B) / 4
    let E₂ := -(A - 2 * B) / 4
    twoGapPsi A B C₁ u E₁ t =
      B * (-(1 / (4 * B)) * I₁ + (1 / 2 - A / (4 * B)) * u t + (1 / 2) * C₁) ∧
    twoGapPsi A B C₁ u E₂ t =
      -B * ((1 / (4 * B)) * I₁ + (1 / 2 + A / (4 * B)) * u t - (1 / 2) * C₁) := by
  intro I₁ E₁ E₂
  rw [twoGapPsi_apply, twoGapPsi_apply]
  dsimp only [I₁, E₁, E₂]
  constructor <;> · field_simp; ring

/-- Reconstruction of a stationary reduced linear ODE solution `(hp₁, hp₂, hq₁, hq₂)` from a real
two-gap potential `u` via Baker–Akhiezer functions evaluated at `E₁ = -(A + 2 B) / 4` and
`E₂ = -(A - 2 B) / 4` with `ε₁₁ ε₁₂ = 1 / B` and `ε₂₁ ε₂₂ = -1 / B`. -/
theorem isReducedLinearODE_of_twoGapBakerAkhiezer
    (c₁ c₂ c₃ C₁ C₂ : ℝ) (u : ℝ → ℝ) (ε₁₁ ε₁₂ ε₂₁ ε₂₂ ν₁ ν₂ : ℂ)
    (hc : c₃ ≠ c₂)
    (hu_ode :
      let A : ℂ := (c₁ : ℂ) ^ 2 - 6 * ((c₃ : ℂ) + (c₂ : ℂ))
      let B : ℂ := (c₃ : ℂ) - (c₂ : ℂ)
      IsTwoGapODE A B (C₁ : ℂ) (C₂ : ℂ) (fun τ ↦ (u τ : ℂ)))
    (hΨ₁_pos :
      let A := c₁ ^ 2 - 6 * (c₃ + c₂)
      let B := c₃ - c₂
      ∀ t, 0 < twoGapPsiReal A B C₁ u (-(A + 2 * B) / 4) t)
    (hΨ₂_pos :
      let A := c₁ ^ 2 - 6 * (c₃ + c₂)
      let B := c₃ - c₂
      ∀ t, 0 < twoGapPsiReal A B C₁ u (-(A - 2 * B) / 4) t)
    (hε₁ : ε₁₁ * ε₁₂ = 1 / ((c₃ : ℂ) - (c₂ : ℂ)))
    (hε₂ : ε₂₁ * ε₂₂ = -1 / ((c₃ : ℂ) - (c₂ : ℂ)))
    (hν₁ :
      let A : ℂ := (c₁ : ℂ) ^ 2 - 6 * ((c₃ : ℂ) + (c₂ : ℂ))
      let B : ℂ := (c₃ : ℂ) - (c₂ : ℂ)
      let γ₁ : ℂ := A / 2
      let γ₂ : ℂ := (A ^ 2 - 4 * B ^ 2 + 8 * (C₁ : ℂ) * B) / 16
      let uc : ℝ → ℂ := fun τ ↦ (u τ : ℂ)
      ν₁ ^ 2 = twoGapSpectralPoly γ₁ γ₂ (C₂ : ℂ)
        (twoGapConstC3 γ₁ γ₂ (C₂ : ℂ) uc 0)
        (twoGapConstC4 γ₁ γ₂ (C₂ : ℂ) uc 0) (-(A + 2 * B) / 4))
    (hν₂ :
      let A : ℂ := (c₁ : ℂ) ^ 2 - 6 * ((c₃ : ℂ) + (c₂ : ℂ))
      let B : ℂ := (c₃ : ℂ) - (c₂ : ℂ)
      let γ₁ : ℂ := A / 2
      let γ₂ : ℂ := (A ^ 2 - 4 * B ^ 2 + 8 * (C₁ : ℂ) * B) / 16
      let uc : ℝ → ℂ := fun τ ↦ (u τ : ℂ)
      ν₂ ^ 2 = twoGapSpectralPoly γ₁ γ₂ (C₂ : ℂ)
        (twoGapConstC3 γ₁ γ₂ (C₂ : ℂ) uc 0)
        (twoGapConstC4 γ₁ γ₂ (C₂ : ℂ) uc 0) (-(A - 2 * B) / 4)) :
    let A := c₁ ^ 2 - 6 * (c₃ + c₂)
    let B := c₃ - c₂
    let Ψ₁ := twoGapPsiReal A B C₁ u (-(A + 2 * B) / 4)
    let Ψ₂ := twoGapPsiReal A B C₁ u (-(A - 2 * B) / 4)
    let hp₁ := bakerAkhiezerPlus Ψ₁ ε₁₁ ν₁
    let hq₁ := bakerAkhiezerMinus Ψ₁ ε₁₂ ν₁
    let hp₂ := bakerAkhiezerPlus Ψ₂ ε₂₁ ν₂
    let hq₂ := bakerAkhiezerMinus Ψ₂ ε₂₂ ν₂
    IsReducedLinearODE (c₁ : ℂ) (c₂ : ℂ) (c₃ : ℂ) hp₁ hp₂ hq₁ hq₂ := by
  let A := c₁ ^ 2 - 6 * (c₃ + c₂)
  let B := c₃ - c₂
  let E₁ := -(A + 2 * B) / 4
  let E₂ := -(A - 2 * B) / 4
  let uc : ℝ → ℂ := fun τ ↦ (u τ : ℂ)
  have hAc : (A : ℂ) = (c₁ : ℂ) ^ 2 - 6 * ((c₃ : ℂ) + (c₂ : ℂ)) := by
    dsimp only [A]; push_cast; ring
  have hBc : (B : ℂ) = (c₃ : ℂ) - (c₂ : ℂ) := by
    dsimp only [B]; push_cast; ring
  have hE1c : (E₁ : ℂ) = -((A : ℂ) + 2 * (B : ℂ)) / 4 := by
    dsimp only [E₁]; push_cast; ring
  have hE2c : (E₂ : ℂ) = -((A : ℂ) - 2 * (B : ℂ)) / 4 := by
    dsimp only [E₂]; push_cast; ring
  have hu_ode' : IsTwoGapODE (A : ℂ) (B : ℂ) (C₁ : ℂ) (C₂ : ℂ) uc := by
    dsimp only at hu_ode
    rwa [hAc, hBc]
  have hν₁' :
      let γ₁ : ℂ := (A : ℂ) / 2
      let γ₂ : ℂ := ((A : ℂ) ^ 2 - 4 * (B : ℂ) ^ 2 + 8 * (C₁ : ℂ) * (B : ℂ)) / 16
      ν₁ ^ 2 = twoGapSpectralPoly γ₁ γ₂ (C₂ : ℂ)
        (twoGapConstC3 γ₁ γ₂ (C₂ : ℂ) uc 0)
        (twoGapConstC4 γ₁ γ₂ (C₂ : ℂ) uc 0) (E₁ : ℂ) := by
    dsimp only at hν₁ ⊢
    rw [hE1c, hAc, hBc]
    exact hν₁
  have hν₂' :
      let γ₁ : ℂ := (A : ℂ) / 2
      let γ₂ : ℂ := ((A : ℂ) ^ 2 - 4 * (B : ℂ) ^ 2 + 8 * (C₁ : ℂ) * (B : ℂ)) / 16
      ν₂ ^ 2 = twoGapSpectralPoly γ₁ γ₂ (C₂ : ℂ)
        (twoGapConstC3 γ₁ γ₂ (C₂ : ℂ) uc 0)
        (twoGapConstC4 γ₁ γ₂ (C₂ : ℂ) uc 0) (E₂ : ℂ) := by
    dsimp only at hν₂ ⊢
    rw [hE2c, hAc, hBc]
    exact hν₂
  obtain ⟨hsch_p1, hsch_q1⟩ :=
    isSchrodingerEigenfunction_bakerAkhiezer A B C₁ C₂ E₁ u ε₁₁ ε₁₂ ν₁ hu_ode' hΨ₁_pos hν₁'
  obtain ⟨hsch_p2, hsch_q2⟩ :=
    isSchrodingerEigenfunction_bakerAkhiezer A B C₁ C₂ E₂ u ε₂₁ ε₂₂ ν₂ hu_ode' hΨ₂_pos hν₂'
  rw [isSchrodingerEigenfunction_iff] at hsch_p1 hsch_q1 hsch_p2 hsch_q2
  have huc_inf := contDiff_infty_of_isTwoGapODE (A : ℂ) (B : ℂ) (C₁ : ℂ) (C₂ : ℂ) uc hu_ode'
  have hu_re : u = fun τ ↦ (uc τ).re := by ext τ; simp [uc]
  have hu_inf : ContDiff ℝ ∞ u := by
    rw [hu_re]
    exact Complex.reCLM.contDiff.comp huc_inf
  have hu2 : ContDiff ℝ 2 u := hu_inf.of_le (by simp)
  have hddu2 : ContDiff ℝ 2 (deriv (deriv u)) :=
    contDiff_succ_deriv (contDiff_succ_deriv (hu_inf.of_le (show (4 : WithTop ℕ∞) ≤ ∞ by simp)))
  let Ψ₁ := twoGapPsiReal A B C₁ u E₁
  let Ψ₂ := twoGapPsiReal A B C₁ u E₂
  have hΨ₁_cd : ContDiff ℝ 2 Ψ₁ := by
    dsimp only [Ψ₁]
    rw [twoGapPsiReal_def]
    exact ((((contDiff_const.add ((contDiff_const.sub hu2).mul contDiff_const)).add
      contDiff_const).sub (contDiff_const.mul hu2)).sub
      ((hddu2.sub (contDiff_const.mul (hu2.pow 2))).div_const 4))
  have hΨ₂_cd : ContDiff ℝ 2 Ψ₂ := by
    dsimp only [Ψ₂]
    rw [twoGapPsiReal_def]
    exact ((((contDiff_const.add ((contDiff_const.sub hu2).mul contDiff_const)).add
      contDiff_const).sub (contDiff_const.mul hu2)).sub
      ((hddu2.sub (contDiff_const.mul (hu2.pow 2))).div_const 4))
  have hmul1 := (bakerAkhiezer_mul_and_wronskian Ψ₁ ε₁₁ ε₁₂ ν₁ hΨ₁_pos hΨ₁_cd).1
  have hmul2 := (bakerAkhiezer_mul_and_wronskian Ψ₂ ε₂₁ ε₂₂ ν₂ hΨ₂_pos hΨ₂_cd).1
  have hB_ne : (B : ℂ) ≠ 0 := by
    dsimp only [B]
    exact_mod_cast sub_ne_zero.mpr hc
  have hS : ∀ t,
      bakerAkhiezerPlus Ψ₁ ε₁₁ ν₁ t * bakerAkhiezerMinus Ψ₁ ε₁₂ ν₁ t +
        bakerAkhiezerPlus Ψ₂ ε₂₁ ν₂ t * bakerAkhiezerMinus Ψ₂ ε₂₂ ν₂ t = uc t := fun t ↦ by
    rw [hmul1 t, hmul2 t, hε₁, hε₂]
    have hΨ1c := ofReal_twoGapPsiReal A B C₁ u hu2 E₁ t
    have hΨ2c := ofReal_twoGapPsiReal A B C₁ u hu2 E₂ t
    obtain ⟨h1, h2⟩ := twoGapPsi_at_spectral_points (A : ℂ) (B : ℂ) (C₁ : ℂ) uc hB_ne t
    change (1 / ((c₃ : ℂ) - (c₂ : ℂ))) * (Ψ₁ t : ℂ) +
        (-1 / ((c₃ : ℂ) - (c₂ : ℂ))) * (Ψ₂ t : ℂ) = uc t
    rw [← hBc, hΨ1c, hΨ2c, hE1c, hE2c, h1, h2]
    field_simp
    ring
  rw [isReducedLinearODE_def]
  refine ⟨hsch_p1.1, hsch_p2.1, hsch_q1.1, hsch_q2.1, fun t ↦ ?_⟩
  dsimp only
  rw [hS t]
  have hp1_t := hsch_p1.2 t
  have hp2_t := hsch_p2.2 t
  have hq1_t := hsch_q1.2 t
  have hq2_t := hsch_q2.2 t
  have hE1_val : (E₁ : ℂ) = 2 * (c₂ : ℂ) + (c₃ : ℂ) - (c₁ : ℂ) ^ 2 / 4 := by
    dsimp only [E₁, A, B]; push_cast; ring
  have hE2_val : (E₂ : ℂ) = (c₂ : ℂ) + 2 * (c₃ : ℂ) - (c₁ : ℂ) ^ 2 / 4 := by
    dsimp only [E₂, A, B]; push_cast; ring
  rw [hE1_val] at hp1_t hq1_t
  rw [hE2_val] at hp2_t hq2_t
  exact ⟨by linear_combination hp1_t, by linear_combination hp2_t,
    by linear_combination hq1_t, by linear_combination hq2_t⟩

/-- When `Ψ(t) ≥ 0` on `ℝ` and `ν.re = 0`, the exponential factor in `bakerAkhiezerPlus` and
`bakerAkhiezerMinus` is unimodular, so `‖ψ_±(t)‖ = ‖ε‖ * √(Ψ(t))` and
`‖ψ_±(t)‖² = ‖ε‖² * Ψ(t)` for all `t : ℝ`. -/
theorem norm_bakerAkhiezer_of_re_eq_zero
    (Ψ : ℝ → ℝ) (ε ν : ℂ) (hΨ_nonneg : ∀ t, 0 ≤ Ψ t) (hν_re : ν.re = 0) (t : ℝ) :
    ‖bakerAkhiezerPlus Ψ ε ν t‖ = ‖ε‖ * Real.sqrt (Ψ t) ∧
    ‖bakerAkhiezerMinus Ψ ε ν t‖ = ‖ε‖ * Real.sqrt (Ψ t) ∧
    ‖bakerAkhiezerPlus Ψ ε ν t‖ ^ 2 = ‖ε‖ ^ 2 * Ψ t ∧
    ‖bakerAkhiezerMinus Ψ ε ν t‖ ^ 2 = ‖ε‖ ^ 2 * Ψ t := by
  let It : ℝ := ∫ τ in (0 : ℝ)..t, (1 / Ψ τ)
  have hint : (∫ τ in (0 : ℝ)..t, (1 / (Ψ τ : ℂ))) = (It : ℂ) := by
    have hfn : (fun τ : ℝ ↦ (1 / (Ψ τ : ℂ))) = fun τ ↦ ((1 / Ψ τ : ℝ) : ℂ) := by
      ext τ; push_cast; rfl
    rw [hfn, intervalIntegral.integral_ofReal]
  have hre_plus : (ν * (It : ℂ)).re = 0 := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hν_re]
    ring
  have hre_minus : (-ν * (It : ℂ)).re = 0 := by
    rw [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im, hν_re]
    ring
  have hsqrt_norm : ‖(Real.sqrt (Ψ t) : ℂ)‖ = Real.sqrt (Ψ t) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg (Ψ t))]
  have hp : ‖bakerAkhiezerPlus Ψ ε ν t‖ = ‖ε‖ * Real.sqrt (Ψ t) := by
    rw [bakerAkhiezerPlus_apply, hint, norm_mul, norm_mul, hsqrt_norm, Complex.norm_exp,
      hre_plus, Real.exp_zero, mul_one]
  have hm : ‖bakerAkhiezerMinus Ψ ε ν t‖ = ‖ε‖ * Real.sqrt (Ψ t) := by
    rw [bakerAkhiezerMinus_apply, hint, norm_mul, norm_mul, hsqrt_norm, Complex.norm_exp,
      hre_minus, Real.exp_zero, mul_one]
  have hsq : (‖ε‖ * Real.sqrt (Ψ t)) ^ 2 = ‖ε‖ ^ 2 * Ψ t := by
    rw [mul_pow, Real.sq_sqrt (hΨ_nonneg t)]
  exact ⟨hp, hm, by rw [hp, hsq], by rw [hm, hsq]⟩

/-- When `0 ≤ Ψ(t) ≤ M` on `ℝ` and `ν.re = 0`, both `bakerAkhiezerPlus Ψ ε ν` and
`bakerAkhiezerMinus Ψ ε ν` satisfy `‖ψ_±(t)‖ ≤ ‖ε‖ * √M` everywhere on `ℝ` and have bounded
ranges in `ℂ`. -/
theorem isBounded_bakerAkhiezer_of_re_eq_zero
    (Ψ : ℝ → ℝ) (M : ℝ) (ε ν : ℂ)
    (hΨ_nonneg : ∀ t, 0 ≤ Ψ t) (hΨ_le : ∀ t, Ψ t ≤ M) (hν_re : ν.re = 0) :
    (∀ t, ‖bakerAkhiezerPlus Ψ ε ν t‖ ≤ ‖ε‖ * Real.sqrt M) ∧
    (∀ t, ‖bakerAkhiezerMinus Ψ ε ν t‖ ≤ ‖ε‖ * Real.sqrt M) ∧
    Bornology.IsBounded (Set.range (bakerAkhiezerPlus Ψ ε ν)) ∧
    Bornology.IsBounded (Set.range (bakerAkhiezerMinus Ψ ε ν)) := by
  have hbound : ∀ t, ‖ε‖ * Real.sqrt (Ψ t) ≤ ‖ε‖ * Real.sqrt M := fun t ↦
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hΨ_le t)) (norm_nonneg ε)
  have hp : ∀ t, ‖bakerAkhiezerPlus Ψ ε ν t‖ ≤ ‖ε‖ * Real.sqrt M := fun t ↦ by
    rw [(norm_bakerAkhiezer_of_re_eq_zero Ψ ε ν hΨ_nonneg hν_re t).1]
    exact hbound t
  have hm : ∀ t, ‖bakerAkhiezerMinus Ψ ε ν t‖ ≤ ‖ε‖ * Real.sqrt M := fun t ↦ by
    rw [(norm_bakerAkhiezer_of_re_eq_zero Ψ ε ν hΨ_nonneg hν_re t).2.1]
    exact hbound t
  refine ⟨hp, hm, ?_, ?_⟩
  · rw [isBounded_iff_forall_norm_le]
    refine ⟨‖ε‖ * Real.sqrt M, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact hp t
  · rw [isBounded_iff_forall_norm_le]
    refine ⟨‖ε‖ * Real.sqrt M, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact hm t

end Papers.arxiv_2211_12895

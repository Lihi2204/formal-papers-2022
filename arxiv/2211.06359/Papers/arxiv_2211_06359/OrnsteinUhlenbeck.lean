module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillermo Flores, Gustavo Garrigós,
   Teresa Signes, Beatriz Viviani, "Pointwise convergence of fractional powers of Hermite type
   operators", arXiv:2211.06359 (v1), https://arxiv.org/abs/2211.06359. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_06359.Defs
public import Papers.arxiv_2211_06359.HermiteBasic

import Papers.arxiv_2211_06359.General
import Papers.arxiv_2211_06359.LocalAdmissibility
import Papers.arxiv_2211_06359.HermiteKernels
import Papers.arxiv_2211_06359.HermitePoisson
import Papers.arxiv_2211_06359.HermiteTheorem
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Pointwise Convergence for the Ornstein–Uhlenbeck Operator

This file formalizes Section 4 (`\label{S_OU}`) and Theorem 1.2 (`\label{th2}`) of
`arXiv:2211.06359v1` for the Ornstein–Uhlenbeck operator `𝒪 = -Δ + 2 x · ∇` on `ℝ^d`
(`EuclideanSpace ℝ (Fin d)`), via the unitary transference principle relating `𝒪` to the Hermite
operator `L = -Δ + ‖x‖² - d` (`m = -d`) together with direct local kernel estimates:

* the optimal Ornstein–Uhlenbeck integrability weight
  `Φ^𝒪_σ(y) = exp(-‖y‖²) / (log (e + ‖y‖))^σ` (`ouWeight`),
* the Ornstein–Uhlenbeck Mehler heat kernel `h^𝒪_t(x, y) = exp(‖x‖² / 2) h^L_t(x, y) exp(-‖y‖² / 2)`
  and its explicit classical Mehler formula (`ouHeatKernel_eq_mehler`),
* the transference map `f̃(x) = exp(-‖x‖² / 2) f(x)` (`ouToHermiteFn`) and its exact equivalence
  for `L¹(Φ^𝒪_σ)` integrability, subordinated Poisson semigroups, global `L^σ`-admissibility,
  pointwise fractional powers `𝒪^σ f(x) = exp(‖x‖² / 2) L^σ f̃(x)`, and local Dini smoothness
  at the origin (`isAlphaSmoothAt_ouToHermiteFn_zero_iff`,
  `isStrictlyAlphaSmoothAt_ouToHermiteFn_zero_iff`),
* Theorem 1.2 (`isFractionalAdmissible_ou`, `ou_fractionalPower_eq_stingaTorrea`) for all
  `x₀ ∈ ℝ^d` and its origin refinement (`isFractionalAdmissible_ou_zero`,
  `ou_fractionalPower_eq_stingaTorrea_zero`).

## Main declarations

* `Papers.«arxiv-2211.06359».ouWeight`, `Papers.«arxiv-2211.06359».ouHeatKernel`,
  `Papers.«arxiv-2211.06359».ouToHermiteFn`: Ornstein–Uhlenbeck weight, Mehler heat kernel, and
  transference map.
* `Papers.«arxiv-2211.06359».ouHeatKernel_eq_mehler`: explicit Mehler representation of the
  Ornstein–Uhlenbeck heat kernel.
* `Papers.«arxiv-2211.06359».weightedL1_ouWeight_iff`,
  `Papers.«arxiv-2211.06359».ouHeatSemigroup_eq`,
  `Papers.«arxiv-2211.06359».ouPoissonSemigroup_eq`,
  `Papers.«arxiv-2211.06359».isFractionalAdmissible_ou_iff`,
  `Papers.«arxiv-2211.06359».ou_fractionalPower_eq`: transference identities (i)–(iii).
* `Papers.«arxiv-2211.06359».isAlphaSmoothAt_ouToHermiteFn_zero_iff`,
  `Papers.«arxiv-2211.06359».isStrictlyAlphaSmoothAt_ouToHermiteFn_zero_iff`: invariance of
  local Dini smoothness at `x₀ = 0` under Gaussian weight multiplication.
* `Papers.«arxiv-2211.06359».IsOUStrictlyAlphaSmoothAt`,
  `Papers.«arxiv-2211.06359».isFractionalAdmissible_ou`,
  `Papers.«arxiv-2211.06359».ou_fractionalPower_eq_stingaTorrea`,
  `Papers.«arxiv-2211.06359».isFractionalAdmissible_ou_zero`,
  `Papers.«arxiv-2211.06359».ou_fractionalPower_eq_stingaTorrea_zero`: main pointwise
  convergence theorem for fractional powers of the Ornstein–Uhlenbeck operator (`Theorem 1.2`).

## Source correspondence

* `main.tex` (`arXiv:2211.06359v1`):
  * Theorem 1.2 / `\label{th2}` & Section `\ref{S_OU}` —
    `Papers.«arxiv-2211.06359».ouWeight`, `Papers.«arxiv-2211.06359».ouHeatKernel`,
    `Papers.«arxiv-2211.06359».ouToHermiteFn`,
    `Papers.«arxiv-2211.06359».weightedL1_ouWeight_iff`,
    `Papers.«arxiv-2211.06359».isFractionalAdmissible_ou_iff`,
    `Papers.«arxiv-2211.06359».ou_fractionalPower_eq`,
    `Papers.«arxiv-2211.06359».isAlphaSmoothAt_ouToHermiteFn_zero_iff`,
    `Papers.«arxiv-2211.06359».IsOUStrictlyAlphaSmoothAt`,
    `Papers.«arxiv-2211.06359».isFractionalAdmissible_ou`,
    `Papers.«arxiv-2211.06359».ou_fractionalPower_eq_stingaTorrea`.

## Implementation notes

* Section 4.1 (`\label{S_OU}`, p. 16 of `arXiv:2211.06359v1`) claims that
  `f ∈ 𝒟_st^{2σ}(x)` iff `f̃ ∈ 𝒟_st^{2σ}(x)` for `f̃(x) = exp(-‖x‖² / 2) f(x)`, and deduces
  Theorem 1.2 (`\label{th2}`, p. 3) under `f ∈ L¹(Φ^𝒪_σ) ∩ 𝒟_st^{2σ}(x)`. Both hold at `x = 0`
  (`isStrictlyAlphaSmoothAt_ouToHermiteFn_zero_iff`, `ou_fractionalPower_eq_stingaTorrea_zero`),
  but fail at `x ≠ 0` when `d + 2 σ > 3`: the first-order Taylor term `-2 ⟨x, h⟩` of
  `exp(-‖x‖² / 2)` couples to `Δ^1_h f(x)` with singularity `‖h‖^{-(d + 2 σ - 1)}` rather than
  `‖h‖^{-max (d + 2 σ - 3) 0}` (see `ouToHermiteFn_not_isStrictlyAlphaSmoothAt_counterexample` in
  `OrnsteinUhlenbeckCounterexample.lean`). `IsOUStrictlyAlphaSmoothAt` supplies the exact sharp
  condition `h ↦ Δ^1_h f(x₀) / ‖h‖^{d + 2 σ - 1} ∈ L¹_loc` for `x₀ ≠ 0` (reducing to `𝒟^{2σ}(0)`
  at `x₀ = 0`), under which `isFractionalAdmissible_ou` and `ou_fractionalPower_eq_stingaTorrea`
  hold for every `x₀ ∈ ℝ^d`.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_06359

open MeasureTheory Real Set Filter Topology
open scoped RealInnerProductSpace

/-! ### Part 1: Ornstein–Uhlenbeck weight, heat kernel, and transference identities -/

section Transference

/-- Optimal integrability weight `Φ^𝒪_σ(y) = exp(-‖y‖²) / (log (e + ‖y‖))^σ` for the
Ornstein–Uhlenbeck operator `𝒪 = -Δ + 2 x · ∇`. -/
def ouWeight (d : ℕ) (σ : ℝ) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (-‖y‖ ^ 2) / (Real.log (Real.exp 1 + ‖y‖)) ^ σ

/-- Defining formula for `ouWeight`. -/
theorem ouWeight_def (d : ℕ) (σ : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    ouWeight d σ y = Real.exp (-‖y‖ ^ 2) / (Real.log (Real.exp 1 + ‖y‖)) ^ σ := by
  rfl

/-- `ouWeight` is strictly positive everywhere. -/
theorem ouWeight_pos (d : ℕ) (σ : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    0 < ouWeight d σ y := by
  rw [ouWeight_def]
  have hlog : 0 < Real.log (Real.exp 1 + ‖y‖) :=
    lt_of_lt_of_le zero_lt_one (one_le_log_exp_add_norm y)
  positivity

/-- `ouWeight` is nonnegative everywhere. -/
theorem ouWeight_nonneg (d : ℕ) (σ : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    0 ≤ ouWeight d σ y :=
  (ouWeight_pos d σ y).le

/-- Heat kernel of the Ornstein–Uhlenbeck semigroup `e^{-t 𝒪}`, obtained by ground-state
conjugation of the Hermite heat kernel with `m = -d`. -/
def ouHeatKernel (d : ℕ) (t : ℝ) (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (‖x‖ ^ 2 / 2) * hermiteHeatKernel d (-(d : ℝ)) t x y * Real.exp (-(‖y‖ ^ 2 / 2))

/-- Defining formula for `ouHeatKernel`. -/
theorem ouHeatKernel_def (d : ℕ) (t : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    ouHeatKernel d t x y =
      Real.exp (‖x‖ ^ 2 / 2) * hermiteHeatKernel d (-(d : ℝ)) t x y *
        Real.exp (-(‖y‖ ^ 2 / 2)) := by
  rfl

/-- Strict positivity of `ouHeatKernel` for `t > 0`. -/
theorem ouHeatKernel_pos {d : ℕ} {t : ℝ} (ht : 0 < t) (x y : EuclideanSpace ℝ (Fin d)) :
    0 < ouHeatKernel d t x y := by
  rw [ouHeatKernel_def]
  exact mul_pos (mul_pos (Real.exp_pos _) (hermiteHeatKernel_pos ht x y)) (Real.exp_pos _)

/-- Nonnegativity of `ouHeatKernel` for `t > 0`. -/
theorem ouHeatKernel_nonneg {d : ℕ} {t : ℝ} (ht : 0 < t) (x y : EuclideanSpace ℝ (Fin d)) :
    0 ≤ ouHeatKernel d t x y :=
  (ouHeatKernel_pos ht x y).le

/-- Reflection symmetry of `ouHeatKernel` at `x = 0`. -/
theorem ouHeatKernel_zero_neg (d : ℕ) (t : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    ouHeatKernel d t 0 (-y) = ouHeatKernel d t 0 y := by
  rw [ouHeatKernel_def, ouHeatKernel_def, hermiteHeatKernel_zero_neg, norm_neg]

/-- Classical Mehler formula for the Ornstein–Uhlenbeck heat kernel (`t > 0`):
`h^𝒪_t(x, y) = (π (1 - exp(-4 t)))^{-d/2} exp(-‖y - exp(-2 t) x‖² / (1 - exp(-4 t)))`. -/
theorem ouHeatKernel_eq_mehler {d : ℕ} {t : ℝ} (ht : 0 < t)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ouHeatKernel d t x y =
      (Real.pi * (1 - Real.exp (-4 * t))) ^ (-(d : ℝ) / 2) *
        Real.exp (-(‖y - Real.exp (-2 * t) • x‖ ^ 2 / (1 - Real.exp (-4 * t)))) := by
  rw [ouHeatKernel_def, hermiteHeatKernel_eq_tanh_form ht x y]
  set r : ℝ := Real.exp (-2 * t)
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1mr : 0 < 1 - r := sub_pos.mpr hr1
  have h1pr : 0 < 1 + r := by linarith
  have h1mr2 : 0 < 1 - r ^ 2 := by nlinarith
  have hr2_eq : r ^ 2 = Real.exp (-4 * t) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hs_eq : Real.tanh t = (1 - r) / (1 + r) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have h2 : Real.exp (2 * t) = r⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    have hexp_t : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
    have hprod : Real.exp t * Real.exp (-t) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hmul : (Real.exp t - Real.exp (-t)) / (Real.exp t + Real.exp (-t)) =
        (Real.exp (2 * t) - 1) / (Real.exp (2 * t) + 1) := by
      have h2t : Real.exp (2 * t) = Real.exp t * Real.exp t := by rw [← Real.exp_add]; ring_nf
      rw [h2t]
      have hden1 : Real.exp t + Real.exp (-t) ≠ 0 := by positivity
      have hden2 : Real.exp t * Real.exp t + 1 ≠ 0 := by positivity
      rw [div_eq_div_iff hden1 hden2]
      have h1 : (Real.exp t - Real.exp (-t)) * (Real.exp t * Real.exp t + 1) =
          Real.exp t * Real.exp t * Real.exp t - Real.exp (-t) := by
        calc (Real.exp t - Real.exp (-t)) * (Real.exp t * Real.exp t + 1)
            = Real.exp t * Real.exp t * Real.exp t + Real.exp t -
                Real.exp t * (Real.exp t * Real.exp (-t)) - Real.exp (-t) := by ring
          _ = Real.exp t * Real.exp t * Real.exp t - Real.exp (-t) := by rw [hprod]; ring
      have h2' : (Real.exp t * Real.exp t - 1) * (Real.exp t + Real.exp (-t)) =
          Real.exp t * Real.exp t * Real.exp t - Real.exp (-t) := by
        calc (Real.exp t * Real.exp t - 1) * (Real.exp t + Real.exp (-t))
            = Real.exp t * Real.exp t * Real.exp t +
                Real.exp t * (Real.exp t * Real.exp (-t)) - Real.exp t - Real.exp (-t) := by ring
          _ = Real.exp t * Real.exp t * Real.exp t - Real.exp (-t) := by rw [hprod]; ring
      rw [h1, h2']
    rw [div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0), hmul, h2]
    field_simp
  set s : ℝ := Real.tanh t
  have hs0 : 0 < s := hermiteTanh_pos ht
  have h1ps : 0 < 1 + s := by linarith
  have h1ps_r : 1 + s = 2 / (1 + r) := by
    rw [hs_eq]; field_simp; ring
  have hpref : (1 - s) ^ ((-(d : ℝ) + (d : ℝ)) / 2) /
      (1 + s) ^ ((-(d : ℝ) - (d : ℝ)) / 2) / (4 * Real.pi * s) ^ ((d : ℝ) / 2) =
      (Real.pi * (1 - Real.exp (-4 * t))) ^ (-(d : ℝ) / 2) := by
    rw [show (-(d : ℝ) + (d : ℝ)) / 2 = 0 by ring, Real.rpow_zero,
      show (-(d : ℝ) - (d : ℝ)) / 2 = -(d : ℝ) by ring, Real.rpow_neg h1ps.le,
      div_inv_eq_mul, one_mul]
    have hsq : (1 + s) ^ (d : ℝ) = ((1 + s) ^ 2) ^ ((d : ℝ) / 2) := by
      rw [← Real.rpow_natCast (1 + s) 2, ← Real.rpow_mul h1ps.le]; congr 1; push_cast; ring
    rw [hsq, ← Real.div_rpow (sq_nonneg _) (by positivity)]
    have hrat : (1 + s) ^ 2 / (4 * Real.pi * s) = (Real.pi * (1 - Real.exp (-4 * t)))⁻¹ := by
      rw [h1ps_r, hs_eq, ← hr2_eq]
      field_simp; ring
    have h1mr4 : 0 < Real.pi * (1 - Real.exp (-4 * t)) := by rw [← hr2_eq]; positivity
    rw [hrat, Real.inv_rpow h1mr4.le, neg_div, Real.rpow_neg h1mr4.le]
  have hexp : ‖x‖ ^ 2 / 2 + -(1 / 4) * (‖x - y‖ ^ 2 / s + s * ‖x + y‖ ^ 2) + -(‖y‖ ^ 2 / 2) =
      -(‖y - r • x‖ ^ 2 / (1 - Real.exp (-4 * t))) := by
    have h3 : ‖y - r • x‖ ^ 2 = ‖y‖ ^ 2 - 2 * r * ⟪x, y⟫ + r ^ 2 * ‖x‖ ^ 2 := by
      rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm y x, norm_smul, Real.norm_eq_abs,
        mul_pow, sq_abs]; ring
    rw [norm_sub_sq_real, norm_add_sq_real, h3, hs_eq, ← hr2_eq]
    field_simp; ring
  calc Real.exp (‖x‖ ^ 2 / 2) *
          ((1 - s) ^ ((-(d : ℝ) + (d : ℝ)) / 2) / (1 + s) ^ ((-(d : ℝ) - (d : ℝ)) / 2) *
            Real.exp (-(1 / 4) * (‖x - y‖ ^ 2 / s + s * ‖x + y‖ ^ 2)) /
            (4 * Real.pi * s) ^ ((d : ℝ) / 2)) *
          Real.exp (-(‖y‖ ^ 2 / 2))
      = ((1 - s) ^ ((-(d : ℝ) + (d : ℝ)) / 2) / (1 + s) ^ ((-(d : ℝ) - (d : ℝ)) / 2) /
          (4 * Real.pi * s) ^ ((d : ℝ) / 2)) *
          (Real.exp (‖x‖ ^ 2 / 2) *
            Real.exp (-(1 / 4) * (‖x - y‖ ^ 2 / s + s * ‖x + y‖ ^ 2)) *
            Real.exp (-(‖y‖ ^ 2 / 2))) := by ring
    _ = (Real.pi * (1 - Real.exp (-4 * t))) ^ (-(d : ℝ) / 2) *
          Real.exp (-(‖y - r • x‖ ^ 2 / (1 - Real.exp (-4 * t)))) := by
        rw [hpref, ← Real.exp_add, ← Real.exp_add, hexp]

/-- Transference map `f̃(x) = exp(-‖x‖² / 2) f(x)` sending functions in `L¹(Φ^𝒪_σ)` to
functions in `L¹(Φ^L_σ)` for `L = -Δ + ‖x‖² - d`. -/
def ouToHermiteFn (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (-(‖x‖ ^ 2 / 2)) * f x

/-- Defining formula for `ouToHermiteFn`. -/
theorem ouToHermiteFn_def (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ouToHermiteFn d f x = Real.exp (-(‖x‖ ^ 2 / 2)) * f x := by
  rfl

/-- Transference property (i): `f ∈ L¹(Φ^𝒪_σ)` if and only if `f̃ ∈ L¹(Φ^L_σ)` for `m = -d`. -/
theorem weightedL1_ouWeight_iff (d : ℕ) (σ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    weightedL1 (ouWeight d σ) f ↔
      weightedL1 (hermiteWeight d (-(d : ℝ)) σ) (ouToHermiteFn d f) := by
  rw [weightedL1_def, weightedL1_def]
  have hfun : (fun y ↦ f y * ouWeight d σ y) =
      fun y ↦ ouToHermiteFn d f y * hermiteWeight d (-(d : ℝ)) σ y := by
    funext y
    simp only [ouWeight_def, ouToHermiteFn_def, hermiteWeight_def, ↓reduceIte]
    have hexp : Real.exp (-‖y‖ ^ 2) =
        Real.exp (-(‖y‖ ^ 2 / 2)) * Real.exp (-(‖y‖ ^ 2 / 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp]; ring
  rw [hfun]

/-- Transference identity for the heat semigroup:
`e^{-t 𝒪} f(x) = exp(‖x‖² / 2) e^{-t L} f̃(x)` with `m = -d`. -/
theorem ouHeatSemigroup_eq (d : ℕ) (t : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    heatSemigroup (ouHeatKernel d) t f x =
      Real.exp (‖x‖ ^ 2 / 2) *
        heatSemigroup (hermiteHeatKernel d (-(d : ℝ))) t (ouToHermiteFn d f) x := by
  rw [heatSemigroup_def, heatSemigroup_def, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [ouHeatKernel_def, ouToHermiteFn_def]; ring

/-- Transference identity for the subordinated Poisson kernel:
`p^{σ, 𝒪}_t(x, y) = exp(‖x‖² / 2) p^{σ, L}_t(x, y) exp(-‖y‖² / 2)`. -/
theorem ouPoissonKernel_eq (d : ℕ) (σ t : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    poissonKernel (ouHeatKernel d) σ t x y =
      Real.exp (‖x‖ ^ 2 / 2) *
        poissonKernel (hermiteHeatKernel d (-(d : ℝ))) σ t x y *
        Real.exp (-(‖y‖ ^ 2 / 2)) := by
  rw [poissonKernel_def, poissonKernel_def]
  have hfun : (fun s : ℝ ↦ Real.exp (-(t ^ 2 / (4 * s))) * ouHeatKernel d s x y / s ^ (1 + σ)) =
      fun s ↦ (Real.exp (‖x‖ ^ 2 / 2) * Real.exp (-(‖y‖ ^ 2 / 2))) *
        (Real.exp (-(t ^ 2 / (4 * s))) * hermiteHeatKernel d (-(d : ℝ)) s x y / s ^ (1 + σ)) := by
    funext s
    rw [ouHeatKernel_def]; ring
  rw [hfun, integral_const_mul]; ring

/-- Transference identity for the subordinated Poisson semigroup:
`P^{σ, 𝒪}_t f(x) = exp(‖x‖² / 2) P^{σ, L}_t f̃(x)`. -/
theorem ouPoissonSemigroup_eq (d : ℕ) (σ t : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    poissonSemigroup (ouHeatKernel d) σ t f x =
      Real.exp (‖x‖ ^ 2 / 2) *
        poissonSemigroup (hermiteHeatKernel d (-(d : ℝ))) σ t (ouToHermiteFn d f) x := by
  rw [poissonSemigroup_def, poissonSemigroup_def, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [ouPoissonKernel_eq, ouToHermiteFn_def]; ring

/-- Transference equivalence for global `L^σ`-admissibility:
`x ∈ 𝒜_f(𝒪^σ)` if and only if `x ∈ 𝒜_{f̃}(L^σ)`. -/
theorem isFractionalAdmissible_ou_iff (d : ℕ) (σ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    IsFractionalAdmissible (ouHeatKernel d) σ f x ↔
      IsFractionalAdmissible (hermiteHeatKernel d (-(d : ℝ))) σ (ouToHermiteFn d f) x := by
  rw [isFractionalAdmissible_def, isFractionalAdmissible_def]
  have hfun : (fun s : ℝ ↦ (heatSemigroup (ouHeatKernel d) s f x - f x) / s ^ (1 + σ)) =
      fun s ↦ Real.exp (‖x‖ ^ 2 / 2) *
        ((heatSemigroup (hermiteHeatKernel d (-(d : ℝ))) s (ouToHermiteFn d f) x -
          ouToHermiteFn d f x) / s ^ (1 + σ)) := by
    funext s
    rw [ouHeatSemigroup_eq, ouToHermiteFn_def]
    have hexp : Real.exp (‖x‖ ^ 2 / 2) * Real.exp (-(‖x‖ ^ 2 / 2)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc (Real.exp (‖x‖ ^ 2 / 2) *
            heatSemigroup (hermiteHeatKernel d (-(d : ℝ))) s (ouToHermiteFn d f) x - f x) /
            s ^ (1 + σ)
        = (Real.exp (‖x‖ ^ 2 / 2) *
            heatSemigroup (hermiteHeatKernel d (-(d : ℝ))) s (ouToHermiteFn d f) x -
            (Real.exp (‖x‖ ^ 2 / 2) * Real.exp (-(‖x‖ ^ 2 / 2))) * f x) / s ^ (1 + σ) := by
          rw [hexp, one_mul]
      _ = _ := by ring
  rw [hfun]
  constructor
  · intro h
    refine (h.const_mul (Real.exp (-(‖x‖ ^ 2 / 2)))).congr (Filter.Eventually.of_forall fun s ↦ ?_)
    dsimp only
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  · intro h
    exact h.const_mul (Real.exp (‖x‖ ^ 2 / 2))

/-- Transference property (ii):
`𝒪^σ f(x) = exp(‖x‖² / 2) L^σ f̃(x)` with `m = -d`. -/
theorem ou_fractionalPower_eq (d : ℕ) (σ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    fractionalPower (ouHeatKernel d) σ f x =
      Real.exp (‖x‖ ^ 2 / 2) *
        fractionalPower (hermiteHeatKernel d (-(d : ℝ))) σ (ouToHermiteFn d f) x := by
  rw [fractionalPower_def, fractionalPower_def]
  have hfun : (fun s : ℝ ↦ (heatSemigroup (ouHeatKernel d) s f x - f x) / s ^ (1 + σ)) =
      fun s ↦ Real.exp (‖x‖ ^ 2 / 2) *
        ((heatSemigroup (hermiteHeatKernel d (-(d : ℝ))) s (ouToHermiteFn d f) x -
          ouToHermiteFn d f x) / s ^ (1 + σ)) := by
    funext s
    rw [ouHeatSemigroup_eq, ouToHermiteFn_def]
    have hexp : Real.exp (‖x‖ ^ 2 / 2) * Real.exp (-(‖x‖ ^ 2 / 2)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc (Real.exp (‖x‖ ^ 2 / 2) *
            heatSemigroup (hermiteHeatKernel d (-(d : ℝ))) s (ouToHermiteFn d f) x - f x) /
            s ^ (1 + σ)
        = (Real.exp (‖x‖ ^ 2 / 2) *
            heatSemigroup (hermiteHeatKernel d (-(d : ℝ))) s (ouToHermiteFn d f) x -
            (Real.exp (‖x‖ ^ 2 / 2) * Real.exp (-(‖x‖ ^ 2 / 2))) * f x) / s ^ (1 + σ) := by
          rw [hexp, one_mul]
      _ = _ := by ring
  rw [hfun, integral_const_mul]; ring

end Transference

/-! ### Part 2: Smoothness invariance under Gaussian weights and Theorem 1.2 (`th2`) -/

section SmoothnessAndMainTheorem

private lemma locallyIntegrable_mul_continuous {d : ℕ}
    {η f : EuclideanSpace ℝ (Fin d) → ℝ} (hη : Continuous η)
    (hf : LocallyIntegrable f volume) :
    LocallyIntegrable (fun x ↦ η x * f x) volume := by
  intro x
  refine ⟨Metric.closedBall x 1, Metric.closedBall_mem_nhds x zero_lt_one, ?_⟩
  have hK : IsCompact (Metric.closedBall x 1) := isCompact_closedBall x 1
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hη.continuousOn
  refine ((hf.integrableOn_isCompact hK).norm.const_mul C).mono'
    (hη.aestronglyMeasurable.mul (hf.integrableOn_isCompact hK).aestronglyMeasurable)
    ((ae_restrict_iff' hK.measurableSet).mpr (Filter.Eventually.of_forall fun y hy ↦ ?_))
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hC y hy) (abs_nonneg _)

private lemma gaussian_weight_local_bounds {d : ℕ} (c : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∃ M₀ > 0, ∃ M₁ > 0, ∃ M₂ > 0, ∀ h ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1,
      Real.exp (c * ‖x₀ + h‖ ^ 2) ≤ M₀ ∧
      |Real.exp (c * ‖x₀ + h‖ ^ 2) - Real.exp (c * ‖x₀ - h‖ ^ 2)| ≤ M₁ * ‖h‖ ∧
      |secondSymmDiff (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.exp (c * ‖y‖ ^ 2)) x₀ h| ≤
        M₂ * ‖h‖ ^ 2 := by
  set R : ℝ := ‖x₀‖ + 1
  have hR : 0 < R := by positivity
  set B : ℝ := |c| * R ^ 2
  set M₀ : ℝ := Real.exp B
  set M₁ : ℝ := (4 * |c| * R + 1) * Real.exp B
  set M₂ : ℝ := (4 * |c| + 8 * c ^ 2 * R ^ 2 + 1) * Real.exp B
  refine ⟨M₀, Real.exp_pos _, M₁, by positivity, M₂, by positivity, fun h hh ↦ ?_⟩
  have hh1 : ‖h‖ ≤ 1 := by
    rw [Metric.mem_ball, dist_zero_right] at hh; exact hh.le
  have hnorm_in : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ‖x₀ + t • h‖ ≤ R := by
    intro t ht
    calc ‖x₀ + t • h‖ ≤ ‖x₀‖ + ‖t • h‖ := norm_add_le _ _
      _ = ‖x₀‖ + |t| * ‖h‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ‖x₀‖ + 1 * 1 := by
          gcongr
          rw [abs_le]; exact ht
      _ = R := by dsimp only [R]; ring
  have hexp_in : ∀ t ∈ Set.Icc (-1 : ℝ) 1, Real.exp (c * ‖x₀ + t • h‖ ^ 2) ≤ Real.exp B := by
    intro t ht
    refine Real.exp_le_exp.mpr ?_
    have hn := hnorm_in t ht
    calc c * ‖x₀ + t • h‖ ^ 2 ≤ |c * ‖x₀ + t • h‖ ^ 2| := le_abs_self _
      _ = |c| * ‖x₀ + t • h‖ ^ 2 := by rw [abs_mul, abs_of_nonneg (sq_nonneg ‖x₀ + t • h‖)]
      _ ≤ |c| * R ^ 2 := by gcongr
  refine ⟨by dsimp only [M₀]; simpa using hexp_in 1 ⟨by norm_num, le_rfl⟩, ?_, ?_⟩
  · set φ : ℝ → ℝ := fun t ↦ Real.exp (c * ‖x₀ + t • h‖ ^ 2)
    have hφ_deriv : ∀ t : ℝ,
        HasDerivAt φ ((2 * c * (⟪x₀, h⟫ + t * ‖h‖ ^ 2)) * φ t) t := by
      intro t
      have hsq_eq : ∀ s : ℝ, ‖x₀ + s • h‖ ^ 2 = ‖x₀‖ ^ 2 + 2 * s * ⟪x₀, h⟫ + s ^ 2 * ‖h‖ ^ 2 := by
        intro s
        rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        ring
      have hpoly : HasDerivAt (fun s : ℝ ↦ c * (‖x₀‖ ^ 2 + 2 * s * ⟪x₀, h⟫ + s ^ 2 * ‖h‖ ^ 2))
          (2 * c * (⟪x₀, h⟫ + t * ‖h‖ ^ 2)) t := by
        have h1 : HasDerivAt (fun s : ℝ ↦ 2 * s * ⟪x₀, h⟫) (2 * 1 * ⟪x₀, h⟫) t :=
          ((hasDerivAt_id t).const_mul 2).mul_const ⟪x₀, h⟫
        have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 * ‖h‖ ^ 2) ((2 * t ^ 1) * ‖h‖ ^ 2) t :=
          (hasDerivAt_pow 2 t).mul_const (‖h‖ ^ 2)
        have h3 := ((h1.const_add (‖x₀‖ ^ 2)).fun_add h2).const_mul c
        convert h3 using 1; ring
      have hexp := (Real.hasDerivAt_exp (c * (‖x₀‖ ^ 2 + 2 * t * ⟪x₀, h⟫ + t ^ 2 * ‖h‖ ^ 2))).comp
        t hpoly
      have hexp' : HasDerivAt (fun s : ℝ ↦
          Real.exp (c * (‖x₀‖ ^ 2 + 2 * s * ⟪x₀, h⟫ + s ^ 2 * ‖h‖ ^ 2)))
          ((2 * c * (⟪x₀, h⟫ + t * ‖h‖ ^ 2)) *
            Real.exp (c * (‖x₀‖ ^ 2 + 2 * t * ⟪x₀, h⟫ + t ^ 2 * ‖h‖ ^ 2))) t :=
        hexp.congr_deriv (by ring)
      have hφ_eq : φ = fun s : ℝ ↦
          Real.exp (c * (‖x₀‖ ^ 2 + 2 * s * ⟪x₀, h⟫ + s ^ 2 * ‖h‖ ^ 2)) := by
        funext s; dsimp only [φ]; rw [hsq_eq]
      rw [hφ_eq]
      simpa only [hsq_eq] using hexp'
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := φ) (f' := fun t ↦ (2 * c * (⟪x₀, h⟫ + t * ‖h‖ ^ 2)) * φ t)
      (C := (2 * |c| * R) * Real.exp B * ‖h‖)
      (fun t _ ↦ (hφ_deriv t).hasDerivWithinAt)
      (fun t ht ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
          abs_of_pos (Real.exp_pos _)]
        have hip : |⟪x₀, h⟫ + t * ‖h‖ ^ 2| ≤ R * ‖h‖ := by
          have h1 : |⟪x₀, h⟫| ≤ ‖x₀‖ * ‖h‖ := abs_real_inner_le_norm x₀ h
          have h2 : |t * ‖h‖ ^ 2| ≤ 1 * ‖h‖ := by
            rw [abs_mul, abs_of_nonneg (sq_nonneg ‖h‖), sq]
            have ht1 : |t| ≤ 1 := by rw [abs_le]; exact ht
            calc |t| * (‖h‖ * ‖h‖) ≤ 1 * (1 * ‖h‖) := by gcongr
              _ = 1 * ‖h‖ := by ring
          calc |⟪x₀, h⟫ + t * ‖h‖ ^ 2| ≤ |⟪x₀, h⟫| + |t * ‖h‖ ^ 2| := abs_add_le _ _
            _ ≤ ‖x₀‖ * ‖h‖ + 1 * ‖h‖ := add_le_add h1 h2
            _ = R * ‖h‖ := by dsimp only [R]; ring
        have hφ_le := hexp_in t ht
        calc 2 * |c| * |⟪x₀, h⟫ + t * ‖h‖ ^ 2| * φ t
            ≤ 2 * |c| * (R * ‖h‖) * Real.exp B := by gcongr
          _ = (2 * |c| * R) * Real.exp B * ‖h‖ := by ring)
      (convex_Icc (-1 : ℝ) 1) ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩
    have hφ1 : φ 1 = Real.exp (c * ‖x₀ + h‖ ^ 2) := by simp [φ]
    have hφm1 : φ (-1) = Real.exp (c * ‖x₀ - h‖ ^ 2) := by simp [φ, sub_eq_add_neg]
    rw [hφ1, hφm1, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
    have hdist : |(1 : ℝ) - (-1)| = 2 := by norm_num
    rw [hdist] at hmvt
    calc |Real.exp (c * ‖x₀ + h‖ ^ 2) - Real.exp (c * ‖x₀ - h‖ ^ 2)|
        ≤ (2 * |c| * R) * Real.exp B * ‖h‖ * 2 := hmvt
      _ = (4 * |c| * R * Real.exp B) * ‖h‖ := by ring
      _ ≤ M₁ * ‖h‖ := by
          have hnn : 0 ≤ Real.exp B * ‖h‖ := by positivity
          dsimp only [M₁]; nlinarith
  · set ψ : ℝ → ℝ := fun t ↦
      Real.exp (c * ‖x₀ + t • h‖ ^ 2) + Real.exp (c * ‖x₀ - t • h‖ ^ 2)
    set dψ : ℝ → ℝ := fun t ↦
      (2 * c * (⟪x₀, h⟫ + t * ‖h‖ ^ 2)) * Real.exp (c * ‖x₀ + t • h‖ ^ 2) -
      (2 * c * (⟪x₀, h⟫ - t * ‖h‖ ^ 2)) * Real.exp (c * ‖x₀ - t • h‖ ^ 2)
    have hdψ_bdd : ∀ t ∈ Set.Icc (0 : ℝ) 1, |dψ t| ≤ M₂ * ‖h‖ ^ 2 := by
      intro t ht
      set a₁ : ℝ := 2 * c * (⟪x₀, h⟫ + t * ‖h‖ ^ 2)
      set a₂ : ℝ := 2 * c * (⟪x₀, h⟫ - t * ‖h‖ ^ 2)
      set e₁ : ℝ := Real.exp (c * ‖x₀ + t • h‖ ^ 2)
      set e₂ : ℝ := Real.exp (c * ‖x₀ - t • h‖ ^ 2)
      have hdecomp : dψ t = (a₁ - a₂) * e₁ + a₂ * (e₁ - e₂) := by
        dsimp only [dψ]; ring
      have ha12 : |a₁ - a₂| ≤ 4 * |c| * ‖h‖ ^ 2 := by
        have hsub : a₁ - a₂ = 4 * c * t * ‖h‖ ^ 2 := by dsimp only [a₁, a₂]; ring
        rw [hsub, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4),
          abs_of_nonneg (sq_nonneg ‖h‖), abs_of_nonneg ht.1]
        calc 4 * |c| * t * ‖h‖ ^ 2 ≤ 4 * |c| * 1 * ‖h‖ ^ 2 := by gcongr; exact ht.2
          _ = 4 * |c| * ‖h‖ ^ 2 := by ring
      have ha2 : |a₂| ≤ 2 * |c| * R * ‖h‖ := by
        dsimp only [a₂]
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        have hip : |⟪x₀, h⟫ - t * ‖h‖ ^ 2| ≤ R * ‖h‖ := by
          have h1 : |⟪x₀, h⟫| ≤ ‖x₀‖ * ‖h‖ := abs_real_inner_le_norm x₀ h
          have h2 : |t * ‖h‖ ^ 2| ≤ 1 * ‖h‖ := by
            rw [abs_mul, abs_of_nonneg ht.1, abs_of_nonneg (sq_nonneg ‖h‖), sq]
            calc t * (‖h‖ * ‖h‖) ≤ 1 * (1 * ‖h‖) := by gcongr; exact ht.2
              _ = 1 * ‖h‖ := by ring
          calc |⟪x₀, h⟫ - t * ‖h‖ ^ 2| ≤ |⟪x₀, h⟫| + |t * ‖h‖ ^ 2| := abs_sub _ _
            _ ≤ ‖x₀‖ * ‖h‖ + 1 * ‖h‖ := add_le_add h1 h2
            _ = R * ‖h‖ := by dsimp only [R]; ring
        calc 2 * |c| * |⟪x₀, h⟫ - t * ‖h‖ ^ 2| ≤ 2 * |c| * (R * ‖h‖) := by gcongr
          _ = 2 * |c| * R * ‖h‖ := by ring
      have he12 : |e₁ - e₂| ≤ 4 * |c| * R * Real.exp B * ‖h‖ := by
        set u₁ : ℝ := c * ‖x₀ + t • h‖ ^ 2
        set u₂ : ℝ := c * ‖x₀ - t • h‖ ^ 2
        have hu1 : u₁ ≤ B := by
          calc c * ‖x₀ + t • h‖ ^ 2 ≤ |c * ‖x₀ + t • h‖ ^ 2| := le_abs_self _
            _ = |c| * ‖x₀ + t • h‖ ^ 2 := by
                rw [abs_mul, abs_of_nonneg (sq_nonneg ‖x₀ + t • h‖)]
            _ ≤ |c| * R ^ 2 := by gcongr; exact hnorm_in t ⟨by linarith [ht.1], ht.2⟩
        have hu2 : u₂ ≤ B := by
          have hm := hnorm_in (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
          rw [neg_smul, ← sub_eq_add_neg] at hm
          calc c * ‖x₀ - t • h‖ ^ 2 ≤ |c * ‖x₀ - t • h‖ ^ 2| := le_abs_self _
            _ = |c| * ‖x₀ - t • h‖ ^ 2 := by
                rw [abs_mul, abs_of_nonneg (sq_nonneg ‖x₀ - t • h‖)]
            _ ≤ |c| * R ^ 2 := by gcongr
        have hu_diff : |u₁ - u₂| ≤ 4 * |c| * R * ‖h‖ := by
          have hsub : u₁ - u₂ = 4 * c * t * ⟪x₀, h⟫ := by
            dsimp only [u₁, u₂]
            rw [norm_add_sq_real, norm_sub_sq_real, real_inner_smul_right]; ring
          rw [hsub, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4),
            abs_of_nonneg ht.1]
          have h1 : |⟪x₀, h⟫| ≤ ‖x₀‖ * ‖h‖ := abs_real_inner_le_norm x₀ h
          have hR_ge : ‖x₀‖ ≤ R := by dsimp only [R]; linarith
          calc 4 * |c| * t * |⟪x₀, h⟫| ≤ 4 * |c| * 1 * (‖x₀‖ * ‖h‖) := by gcongr; exact ht.2
            _ ≤ 4 * |c| * 1 * (R * ‖h‖) := by gcongr
            _ = 4 * |c| * R * ‖h‖ := by ring
        have hexp_lip : |Real.exp u₁ - Real.exp u₂| ≤ Real.exp B * |u₁ - u₂| := by
          have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
            (f := Real.exp) (f' := Real.exp) (C := Real.exp B)
            (fun s _ ↦ (Real.hasDerivAt_exp s).hasDerivWithinAt)
            (fun s hs ↦ by
              rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos s)]
              exact Real.exp_le_exp.mpr (hs.2.trans (max_le hu1 hu2)))
            (convex_Icc (min u₁ u₂) (max u₁ u₂))
            ⟨min_le_right _ _, le_max_right _ _⟩ ⟨min_le_left _ _, le_max_left _ _⟩
          simpa [Real.norm_eq_abs] using hmvt
        calc |e₁ - e₂| ≤ Real.exp B * |u₁ - u₂| := hexp_lip
          _ ≤ Real.exp B * (4 * |c| * R * ‖h‖) := by gcongr
          _ = 4 * |c| * R * Real.exp B * ‖h‖ := by ring
      have he1_le : e₁ ≤ Real.exp B := hexp_in t ⟨by linarith [ht.1], ht.2⟩
      rw [hdecomp]
      calc |(a₁ - a₂) * e₁ + a₂ * (e₁ - e₂)|
          ≤ |(a₁ - a₂) * e₁| + |a₂ * (e₁ - e₂)| := abs_add_le _ _
        _ = |a₁ - a₂| * e₁ + |a₂| * |e₁ - e₂| := by
            rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
        _ ≤ (4 * |c| * ‖h‖ ^ 2) * Real.exp B +
              (2 * |c| * R * ‖h‖) * (4 * |c| * R * Real.exp B * ‖h‖) := by gcongr
        _ = (4 * |c| + 8 * |c| ^ 2 * R ^ 2) * Real.exp B * ‖h‖ ^ 2 := by ring
        _ ≤ M₂ * ‖h‖ ^ 2 := by
            rw [sq_abs]
            have hnn : 0 ≤ Real.exp B * ‖h‖ ^ 2 := by positivity
            dsimp only [M₂]; nlinarith
    have hψ_deriv : ∀ t : ℝ, HasDerivAt ψ (dψ t) t := by
      intro t
      have hsq_p : ∀ s : ℝ, ‖x₀ + s • h‖ ^ 2 = ‖x₀‖ ^ 2 + 2 * s * ⟪x₀, h⟫ + s ^ 2 * ‖h‖ ^ 2 := by
        intro s
        rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        ring
      have hsq_m : ∀ s : ℝ, ‖x₀ - s • h‖ ^ 2 = ‖x₀‖ ^ 2 - 2 * s * ⟪x₀, h⟫ + s ^ 2 * ‖h‖ ^ 2 := by
        intro s
        rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        ring
      have hp1 : HasDerivAt (fun s : ℝ ↦ c * (‖x₀‖ ^ 2 + 2 * s * ⟪x₀, h⟫ + s ^ 2 * ‖h‖ ^ 2))
          (2 * c * (⟪x₀, h⟫ + t * ‖h‖ ^ 2)) t := by
        have h1 : HasDerivAt (fun s : ℝ ↦ 2 * s * ⟪x₀, h⟫) (2 * 1 * ⟪x₀, h⟫) t :=
          ((hasDerivAt_id t).const_mul 2).mul_const ⟪x₀, h⟫
        have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 * ‖h‖ ^ 2) ((2 * t ^ 1) * ‖h‖ ^ 2) t :=
          (hasDerivAt_pow 2 t).mul_const (‖h‖ ^ 2)
        convert ((h1.const_add (‖x₀‖ ^ 2)).fun_add h2).const_mul c using 1; ring
      have hm1 : HasDerivAt (fun s : ℝ ↦ c * (‖x₀‖ ^ 2 - 2 * s * ⟪x₀, h⟫ + s ^ 2 * ‖h‖ ^ 2))
          (-2 * c * (⟪x₀, h⟫ - t * ‖h‖ ^ 2)) t := by
        have h1 : HasDerivAt (fun s : ℝ ↦ 2 * s * ⟪x₀, h⟫) (2 * 1 * ⟪x₀, h⟫) t :=
          ((hasDerivAt_id t).const_mul 2).mul_const ⟪x₀, h⟫
        have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 * ‖h‖ ^ 2) ((2 * t ^ 1) * ‖h‖ ^ 2) t :=
          (hasDerivAt_pow 2 t).mul_const (‖h‖ ^ 2)
        convert (((h1.const_sub (‖x₀‖ ^ 2)).fun_add h2).const_mul c) using 1; ring
      have hep := (Real.hasDerivAt_exp (c * (‖x₀‖ ^ 2 + 2 * t * ⟪x₀, h⟫ + t ^ 2 * ‖h‖ ^ 2))).comp
        t hp1
      have hem := (Real.hasDerivAt_exp (c * (‖x₀‖ ^ 2 - 2 * t * ⟪x₀, h⟫ + t ^ 2 * ‖h‖ ^ 2))).comp
        t hm1
      have hep' : HasDerivAt (fun s : ℝ ↦
          Real.exp (c * (‖x₀‖ ^ 2 + 2 * s * ⟪x₀, h⟫ + s ^ 2 * ‖h‖ ^ 2)))
          ((2 * c * (⟪x₀, h⟫ + t * ‖h‖ ^ 2)) *
            Real.exp (c * (‖x₀‖ ^ 2 + 2 * t * ⟪x₀, h⟫ + t ^ 2 * ‖h‖ ^ 2))) t :=
        hep.congr_deriv (by ring)
      have hem' : HasDerivAt (fun s : ℝ ↦
          Real.exp (c * (‖x₀‖ ^ 2 - 2 * s * ⟪x₀, h⟫ + s ^ 2 * ‖h‖ ^ 2)))
          ((-2 * c * (⟪x₀, h⟫ - t * ‖h‖ ^ 2)) *
            Real.exp (c * (‖x₀‖ ^ 2 - 2 * t * ⟪x₀, h⟫ + t ^ 2 * ‖h‖ ^ 2))) t :=
        hem.congr_deriv (by ring)
      have hψ_eq : ψ = fun s : ℝ ↦
          Real.exp (c * (‖x₀‖ ^ 2 + 2 * s * ⟪x₀, h⟫ + s ^ 2 * ‖h‖ ^ 2)) +
          Real.exp (c * (‖x₀‖ ^ 2 - 2 * s * ⟪x₀, h⟫ + s ^ 2 * ‖h‖ ^ 2)) := by
        funext s; dsimp only [ψ]; rw [hsq_p, hsq_m]
      rw [hψ_eq]
      convert hep'.fun_add hem' using 1
      dsimp only [dψ]; rw [hsq_p, hsq_m]; ring
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := ψ) (f' := dψ) (C := M₂ * ‖h‖ ^ 2)
      (fun t _ ↦ (hψ_deriv t).hasDerivWithinAt)
      (fun t ht ↦ by simpa [Real.norm_eq_abs] using hdψ_bdd t ht)
      (convex_Icc (0 : ℝ) 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    have hψ1 : ψ 1 = Real.exp (c * ‖x₀ + h‖ ^ 2) + Real.exp (c * ‖x₀ - h‖ ^ 2) := by simp [ψ]
    have hψ0 : ψ 0 = 2 * Real.exp (c * ‖x₀‖ ^ 2) := by
      simp only [ψ, zero_smul, add_zero, sub_zero]; ring
    rw [secondSymmDiff_def]
    simpa [hψ1, hψ0, Real.norm_eq_abs] using hmvt

private lemma gaussian_weight_ball_lip {d : ℕ} (R : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∃ M₁ > 0, ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R,
      |Real.exp (-(‖x₀ + y‖ ^ 2 / 2)) - Real.exp (-(‖x₀ - y‖ ^ 2 / 2))| ≤ M₁ * ‖y‖ := by
  set B : ℝ := ‖x₀‖ + max R 0
  set M₁ : ℝ := 2 * B + 1
  refine ⟨M₁, by positivity, fun y hy ↦ ?_⟩
  have hyR : ‖y‖ ≤ max R 0 := by
    rw [Metric.mem_ball, dist_zero_right] at hy
    exact hy.le.trans (le_max_left R 0)
  have hnorm_in : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ‖x₀ + t • y‖ ≤ B := by
    intro t ht
    calc ‖x₀ + t • y‖ ≤ ‖x₀‖ + ‖t • y‖ := norm_add_le _ _
      _ = ‖x₀‖ + |t| * ‖y‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ‖x₀‖ + 1 * max R 0 := by
          gcongr
          rw [abs_le]; exact ht
      _ = B := by dsimp only [B]; ring
  set φ : ℝ → ℝ := fun t ↦ Real.exp (-(1 / 2 : ℝ) * ‖x₀ + t • y‖ ^ 2)
  have hφ_deriv : ∀ t : ℝ,
      HasDerivAt φ ((-(⟪x₀, y⟫ + t * ‖y‖ ^ 2)) * φ t) t := by
    intro t
    have hsq_eq : ∀ s : ℝ, ‖x₀ + s • y‖ ^ 2 = ‖x₀‖ ^ 2 + 2 * s * ⟪x₀, y⟫ + s ^ 2 * ‖y‖ ^ 2 := by
      intro s
      rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    have hpoly : HasDerivAt
        (fun s : ℝ ↦ -(1 / 2 : ℝ) * (‖x₀‖ ^ 2 + 2 * s * ⟪x₀, y⟫ + s ^ 2 * ‖y‖ ^ 2))
        (-(⟪x₀, y⟫ + t * ‖y‖ ^ 2)) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ 2 * s * ⟪x₀, y⟫) (2 * 1 * ⟪x₀, y⟫) t :=
        ((hasDerivAt_id t).const_mul 2).mul_const ⟪x₀, y⟫
      have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 * ‖y‖ ^ 2) ((2 * t ^ 1) * ‖y‖ ^ 2) t :=
        (hasDerivAt_pow 2 t).mul_const (‖y‖ ^ 2)
      convert ((h1.const_add (‖x₀‖ ^ 2)).fun_add h2).const_mul (-(1 / 2 : ℝ)) using 1; ring
    have hexp := (Real.hasDerivAt_exp (-(1 / 2 : ℝ) *
      (‖x₀‖ ^ 2 + 2 * t * ⟪x₀, y⟫ + t ^ 2 * ‖y‖ ^ 2))).comp t hpoly
    have hexp' : HasDerivAt (fun s : ℝ ↦
        Real.exp (-(1 / 2 : ℝ) * (‖x₀‖ ^ 2 + 2 * s * ⟪x₀, y⟫ + s ^ 2 * ‖y‖ ^ 2)))
        ((-(⟪x₀, y⟫ + t * ‖y‖ ^ 2)) *
          Real.exp (-(1 / 2 : ℝ) * (‖x₀‖ ^ 2 + 2 * t * ⟪x₀, y⟫ + t ^ 2 * ‖y‖ ^ 2))) t :=
      hexp.congr_deriv (by ring)
    have hφ_eq : φ = fun s : ℝ ↦
        Real.exp (-(1 / 2 : ℝ) * (‖x₀‖ ^ 2 + 2 * s * ⟪x₀, y⟫ + s ^ 2 * ‖y‖ ^ 2)) := by
      funext s; dsimp only [φ]; rw [hsq_eq]
    rw [hφ_eq]
    simpa only [hsq_eq] using hexp'
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := φ) (f' := fun t ↦ (-(⟪x₀, y⟫ + t * ‖y‖ ^ 2)) * φ t)
    (C := B * ‖y‖)
    (fun t _ ↦ (hφ_deriv t).hasDerivWithinAt)
    (fun t ht ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
      have hip : |⟪x₀, y⟫ + t * ‖y‖ ^ 2| ≤ B * ‖y‖ := by
        have h1 : |⟪x₀, y⟫| ≤ ‖x₀‖ * ‖y‖ := abs_real_inner_le_norm x₀ y
        have h2 : |t * ‖y‖ ^ 2| ≤ max R 0 * ‖y‖ := by
          rw [abs_mul, abs_of_nonneg (sq_nonneg ‖y‖), sq]
          have ht1 : |t| ≤ 1 := by rw [abs_le]; exact ht
          calc |t| * (‖y‖ * ‖y‖) ≤ 1 * (max R 0 * ‖y‖) := by gcongr
            _ = max R 0 * ‖y‖ := by ring
        calc |⟪x₀, y⟫ + t * ‖y‖ ^ 2| ≤ |⟪x₀, y⟫| + |t * ‖y‖ ^ 2| := abs_add_le _ _
          _ ≤ ‖x₀‖ * ‖y‖ + max R 0 * ‖y‖ := add_le_add h1 h2
          _ = B * ‖y‖ := by dsimp only [B]; ring
      have hφ_le1 : φ t ≤ 1 := Real.exp_le_one_iff.mpr (by
        have hnn : 0 ≤ ‖x₀ + t • y‖ ^ 2 := sq_nonneg _
        linarith)
      calc |⟪x₀, y⟫ + t * ‖y‖ ^ 2| * φ t ≤ (B * ‖y‖) * 1 := by gcongr
        _ = B * ‖y‖ := mul_one _)
    (convex_Icc (-1 : ℝ) 1) ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩
  have hφ1 : φ 1 = Real.exp (-(‖x₀ + y‖ ^ 2 / 2)) := by simp only [φ, one_smul]; congr 1; ring
  have hφm1 : φ (-1) = Real.exp (-(‖x₀ - y‖ ^ 2 / 2)) := by
    simp only [φ, neg_one_smul, ← sub_eq_add_neg]; congr 1; ring
  rw [hφ1, hφm1, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
  have hdist : |(1 : ℝ) - (-1)| = 2 := by norm_num
  rw [hdist] at hmvt
  calc |Real.exp (-(‖x₀ + y‖ ^ 2 / 2)) - Real.exp (-(‖x₀ - y‖ ^ 2 / 2))|
      ≤ B * ‖y‖ * 2 := hmvt
    _ = 2 * B * ‖y‖ := by ring
    _ ≤ M₁ * ‖y‖ := by
        have hnn : 0 ≤ ‖y‖ := norm_nonneg _
        dsimp only [M₁]; nlinarith

private lemma isAlphaSmoothAt_mul_exp_mul_norm_sq_zero {d : ℕ} {α : ℝ}
    (_hα0 : 0 < α) (hα2 : α < 2) (c : ℝ) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsAlphaSmoothAt α f 0) :
    IsAlphaSmoothAt α (fun x ↦ Real.exp (c * ‖x‖ ^ 2) * f x) 0 := by
  set η : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ Real.exp (c * ‖x‖ ^ 2)
  set g : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ η x * f x
  have hη_cont : Continuous η :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2))
  have hg_loc : LocallyIntegrable g volume :=
    locallyIntegrable_mul_continuous hη_cont hf.locallyIntegrable
  obtain ⟨M₀, hM₀, _, _, M₂, hM₂, hη_bds⟩ := gaussian_weight_local_bounds c 0
  have h_rpow_int : IntegrableOn (fun h : EuclideanSpace ℝ (Fin d) ↦
      (|f 0| * M₂) * ‖h‖ ^ (2 - ((d : ℝ) + α))) (Metric.ball 0 1) volume := by
    refine (TauCeti.integrableOn_norm_rpow_ball (E := EuclideanSpace ℝ (Fin d)) ?_).const_mul _
    rw [finrank_euclideanSpace_fin]; linarith
  rw [isAlphaSmoothAt_iff_ball]
  refine ⟨hg_loc, 1, zero_lt_one, ?_⟩
  have hdom := ((hf.integrableOn_secondSymmDiff_ball zero_lt_one).const_mul M₀).add h_rpow_int
  have hmeas : AEStronglyMeasurable
      (fun h : EuclideanSpace ℝ (Fin d) ↦ secondSymmDiff g 0 h / ‖h‖ ^ ((d : ℝ) + α))
      (volume.restrict (Metric.ball 0 1)) := by
    have hm_s : AEStronglyMeasurable (fun h : EuclideanSpace ℝ (Fin d) ↦ secondSymmDiff g 0 h)
        volume := by
      have hfun : (fun h : EuclideanSpace ℝ (Fin d) ↦ secondSymmDiff g 0 h) =
          fun h ↦ g (0 + h) + g (0 - h) - 2 * g 0 := funext (secondSymmDiff_def g 0)
      rw [hfun]
      have hg_add := hg_loc.aestronglyMeasurable.comp_quasiMeasurePreserving
        (measurePreserving_add_left volume (0 : EuclideanSpace ℝ (Fin d))).quasiMeasurePreserving
      have hg_sub : AEStronglyMeasurable (fun h : EuclideanSpace ℝ (Fin d) ↦ g (0 - h)) volume := by
        have hcomp := hg_add.comp_quasiMeasurePreserving
          (Measure.measurePreserving_neg volume).quasiMeasurePreserving
        simpa only [Function.comp_def, ← sub_eq_add_neg] using hcomp
      exact (hg_add.add hg_sub).sub aestronglyMeasurable_const
    exact ((hm_s.mono_measure Measure.restrict_le_self).mul
      (continuous_norm.measurable.pow_const _).inv.aestronglyMeasurable)
  refine hdom.mono' hmeas ((ae_restrict_iff' measurableSet_ball).mpr
    (Filter.Eventually.of_forall fun h (hh : h ∈ Metric.ball 0 1) ↦ ?_))
  obtain ⟨hb0, _, hb2⟩ := hη_bds h hh
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg h) _)]
  dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hh0 : h = 0
  · subst hh0
    have hz : secondSymmDiff g 0 0 = 0 := by rw [secondSymmDiff_def]; simp; ring
    rw [hz, abs_zero, zero_div]
    have ha : 0 ≤ M₀ * (|secondSymmDiff f 0 0| /
        ‖(0 : EuclideanSpace ℝ (Fin d))‖ ^ ((d : ℝ) + α)) :=
      mul_nonneg hM₀.le (div_nonneg (abs_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))
    have hc : 0 ≤ |f 0| * M₂ * ‖(0 : EuclideanSpace ℝ (Fin d))‖ ^ (2 - ((d : ℝ) + α)) :=
      mul_nonneg (by positivity) (Real.rpow_nonneg (norm_nonneg _) _)
    linarith
  · have hn0 : 0 < ‖h‖ := norm_pos_iff.mpr hh0
    have hid : secondSymmDiff g 0 h =
        η (0 + h) * secondSymmDiff f 0 h + f 0 * secondSymmDiff η 0 h := by
      rw [secondSymmDiff_def, secondSymmDiff_def, secondSymmDiff_def]
      have hη_even : η (0 - h) = η (0 + h) := by simp [η]
      dsimp only [g]
      rw [hη_even]; ring
    have habs : |secondSymmDiff g 0 h| ≤
        M₀ * |secondSymmDiff f 0 h| + (|f 0| * M₂) * ‖h‖ ^ 2 := by
      rw [hid]
      have htri := abs_add_le (η (0 + h) * secondSymmDiff f 0 h) (f 0 * secondSymmDiff η 0 h)
      rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)] at htri
      have h1 : η (0 + h) * |secondSymmDiff f 0 h| ≤ M₀ * |secondSymmDiff f 0 h| :=
        mul_le_mul_of_nonneg_right hb0 (abs_nonneg _)
      have h3 : |f 0| * |secondSymmDiff η 0 h| ≤ (|f 0| * M₂) * ‖h‖ ^ 2 := by
        calc |f 0| * |secondSymmDiff η 0 h| ≤ |f 0| * (M₂ * ‖h‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hb2 (abs_nonneg _)
          _ = (|f 0| * M₂) * ‖h‖ ^ 2 := by ring
      linarith
    have hd_pos : 0 < ‖h‖ ^ ((d : ℝ) + α) := Real.rpow_pos_of_pos hn0 _
    have ht3 : (|f 0| * M₂) * ‖h‖ ^ 2 / ‖h‖ ^ ((d : ℝ) + α) =
        (|f 0| * M₂) * ‖h‖ ^ (2 - ((d : ℝ) + α)) := by
      rw [mul_div_assoc, ← Real.rpow_natCast ‖h‖ 2, ← Real.rpow_sub hn0]; push_cast; ring
    calc |secondSymmDiff g 0 h| / ‖h‖ ^ ((d : ℝ) + α)
        ≤ (M₀ * |secondSymmDiff f 0 h| + (|f 0| * M₂) * ‖h‖ ^ 2) / ‖h‖ ^ ((d : ℝ) + α) :=
          div_le_div_of_nonneg_right habs hd_pos.le
      _ = M₀ * (|secondSymmDiff f 0 h| / ‖h‖ ^ ((d : ℝ) + α)) +
            (|f 0| * M₂) * ‖h‖ ^ 2 / ‖h‖ ^ ((d : ℝ) + α) := by ring
      _ ≤ M₀ * (|secondSymmDiff f 0 h| / ‖h‖ ^ ((d : ℝ) + α)) +
            (|f 0| * M₂) * ‖h‖ ^ (2 - ((d : ℝ) + α)) := by rw [ht3]

private lemma isStrictlyAlphaSmoothAt_mul_exp_mul_norm_sq_zero {d : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) (c : ℝ) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsStrictlyAlphaSmoothAt α f 0) :
    IsStrictlyAlphaSmoothAt α (fun x ↦ Real.exp (c * ‖x‖ ^ 2) * f x) 0 := by
  set η : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ Real.exp (c * ‖x‖ ^ 2)
  set g : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ η x * f x
  have hg_α := isAlphaSmoothAt_mul_exp_mul_norm_sq_zero hα0 hα2 c hf.isAlphaSmoothAt
  obtain ⟨M₀, hM₀, _, _, _, _, hη_bds⟩ := gaussian_weight_local_bounds c 0
  rw [isStrictlyAlphaSmoothAt_iff_ball]
  refine ⟨hg_α, 1, zero_lt_one, ?_⟩
  have hmeas : AEStronglyMeasurable
      (fun h : EuclideanSpace ℝ (Fin d) ↦ firstSymmDiff g 0 h / ‖h‖ ^ ((d : ℝ) + α - 3))
      (volume.restrict (Metric.ball 0 1)) := by
    have hm_s : AEStronglyMeasurable (fun h : EuclideanSpace ℝ (Fin d) ↦ firstSymmDiff g 0 h)
        volume := by
      have hfun : (fun h : EuclideanSpace ℝ (Fin d) ↦ firstSymmDiff g 0 h) =
          fun h ↦ g (0 + h) - g (0 - h) := funext (firstSymmDiff_def g 0)
      rw [hfun]
      have hg_add := hg_α.locallyIntegrable.aestronglyMeasurable.comp_quasiMeasurePreserving
        (measurePreserving_add_left volume (0 : EuclideanSpace ℝ (Fin d))).quasiMeasurePreserving
      have hg_sub : AEStronglyMeasurable (fun h : EuclideanSpace ℝ (Fin d) ↦ g (0 - h)) volume := by
        have hcomp := hg_add.comp_quasiMeasurePreserving
          (Measure.measurePreserving_neg volume).quasiMeasurePreserving
        simpa only [Function.comp_def, ← sub_eq_add_neg] using hcomp
      exact hg_add.sub hg_sub
    exact ((hm_s.mono_measure Measure.restrict_le_self).mul
      (continuous_norm.measurable.pow_const _).inv.aestronglyMeasurable)
  refine ((hf.integrableOn_firstSymmDiff_ball_max zero_lt_one).const_mul M₀).mono' hmeas
    ((ae_restrict_iff' measurableSet_ball).mpr
      (Filter.Eventually.of_forall fun h (hh : h ∈ Metric.ball 0 1) ↦ ?_))
  have hh1 : ‖h‖ ≤ 1 := by
    rw [Metric.mem_ball, dist_zero_right] at hh; exact hh.le
  obtain ⟨hb0, _, _⟩ := hη_bds h hh
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg h) _)]
  by_cases hh0 : h = 0
  · subst hh0; rw [firstSymmDiff_def]
    simp only [add_zero, sub_self, abs_zero, zero_div]; positivity
  · have hn0 : 0 < ‖h‖ := norm_pos_iff.mpr hh0
    have hid : firstSymmDiff g 0 h = η (0 + h) * firstSymmDiff f 0 h := by
      rw [firstSymmDiff_def, firstSymmDiff_def]
      have hη_even : η (0 - h) = η (0 + h) := by simp [η]
      dsimp only [g]; rw [hη_even]; ring
    have hpow : ‖h‖ ^ max ((d : ℝ) + α - 3) 0 ≤ ‖h‖ ^ ((d : ℝ) + α - 3) :=
      Real.rpow_le_rpow_of_exponent_ge hn0 hh1 (le_max_left _ _)
    calc |firstSymmDiff g 0 h| / ‖h‖ ^ ((d : ℝ) + α - 3)
        = (η (0 + h) * |firstSymmDiff f 0 h|) / ‖h‖ ^ ((d : ℝ) + α - 3) := by
            rw [hid, abs_mul, abs_of_pos (Real.exp_pos _)]
      _ ≤ (M₀ * |firstSymmDiff f 0 h|) / ‖h‖ ^ ((d : ℝ) + α - 3) := by gcongr
      _ = M₀ * (|firstSymmDiff f 0 h| / ‖h‖ ^ ((d : ℝ) + α - 3)) := by ring
      _ ≤ M₀ * (|firstSymmDiff f 0 h| / ‖h‖ ^ max ((d : ℝ) + α - 3) 0) := by gcongr

/-- At the origin `x₀ = 0`, `f ∈ 𝒟^α(0)` if and only if `f̃ ∈ 𝒟^α(0)` for `α ∈ (0, 2)`. -/
theorem isAlphaSmoothAt_ouToHermiteFn_zero_iff {d : ℕ} {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsAlphaSmoothAt α f 0 ↔ IsAlphaSmoothAt α (ouToHermiteFn d f) 0 := by
  constructor
  · intro hf
    have h := isAlphaSmoothAt_mul_exp_mul_norm_sq_zero hα0 hα2 (-(1 / 2 : ℝ)) hf
    have hfun : (fun x : EuclideanSpace ℝ (Fin d) ↦
        Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2) * f x) = ouToHermiteFn d f := by
      funext x; rw [ouToHermiteFn_def]; congr 2; ring
    rwa [hfun] at h
  · intro hft
    have h := isAlphaSmoothAt_mul_exp_mul_norm_sq_zero hα0 hα2 (1 / 2 : ℝ) hft
    have hfun : (fun x : EuclideanSpace ℝ (Fin d) ↦
        Real.exp ((1 / 2 : ℝ) * ‖x‖ ^ 2) * ouToHermiteFn d f x) = f := by
      funext x
      rw [ouToHermiteFn_def, ← mul_assoc, ← Real.exp_add]
      have hexp : (1 / 2 : ℝ) * ‖x‖ ^ 2 + -(‖x‖ ^ 2 / 2) = 0 := by ring
      rw [hexp, Real.exp_zero, one_mul]
    rwa [hfun] at h

/-- At the origin `x₀ = 0`, `f ∈ 𝒟_st^α(0)` if and only if `f̃ ∈ 𝒟_st^α(0)` for `α ∈ (0, 2)`. -/
theorem isStrictlyAlphaSmoothAt_ouToHermiteFn_zero_iff {d : ℕ} {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsStrictlyAlphaSmoothAt α f 0 ↔ IsStrictlyAlphaSmoothAt α (ouToHermiteFn d f) 0 := by
  constructor
  · intro hf
    have h := isStrictlyAlphaSmoothAt_mul_exp_mul_norm_sq_zero hα0 hα2 (-(1 / 2 : ℝ)) hf
    have hfun : (fun x : EuclideanSpace ℝ (Fin d) ↦
        Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2) * f x) = ouToHermiteFn d f := by
      funext x; rw [ouToHermiteFn_def]; congr 2; ring
    rwa [hfun] at h
  · intro hft
    have h := isStrictlyAlphaSmoothAt_mul_exp_mul_norm_sq_zero hα0 hα2 (1 / 2 : ℝ) hft
    have hfun : (fun x : EuclideanSpace ℝ (Fin d) ↦
        Real.exp ((1 / 2 : ℝ) * ‖x‖ ^ 2) * ouToHermiteFn d f x) = f := by
      funext x
      rw [ouToHermiteFn_def, ← mul_assoc, ← Real.exp_add]
      have hexp : (1 / 2 : ℝ) * ‖x‖ ^ 2 + -(‖x‖ ^ 2 / 2) = 0 := by ring
      rw [hexp, Real.exp_zero, one_mul]
    rwa [hfun] at h

private lemma measurable_ouHeatKernel_uncurry (d : ℕ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ ouHeatKernel d p.1 x₀ p.2) := by
  have hfun : (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ ouHeatKernel d p.1 x₀ p.2) =
      fun p ↦ Real.exp (‖x₀‖ ^ 2 / 2) * hermiteHeatKernel d (-(d : ℝ)) p.1 x₀ p.2 *
        Real.exp (-(‖p.2‖ ^ 2 / 2)) :=
    funext fun p ↦ ouHeatKernel_def d p.1 x₀ p.2
  rw [hfun]
  have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-(‖y‖ ^ 2 / 2))) :=
    Real.continuous_exp.comp ((continuous_norm.pow 2).div_const 2).neg
  exact ((measurable_const.mul (measurable_hermiteHeatKernel_uncurry d (-(d : ℝ)) x₀)).mul
    (hcont.measurable.comp measurable_snd))

private lemma integral_ouHeatKernel (d : ℕ) {t : ℝ} (ht : 0 < t)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∫ y, ouHeatKernel d t x₀ y = 1 := by
  have hfun : (fun y ↦ ouHeatKernel d t x₀ y) =
      fun y ↦ Real.exp (‖x₀‖ ^ 2 / 2) *
        (hermiteHeatKernel d (-(d : ℝ)) t x₀ y * hermiteGroundState d y) := by
    funext y; rw [ouHeatKernel_def, hermiteGroundState_def]; ring
  rw [hfun, integral_const_mul,
    integral_hermiteHeatKernel_mul_hermiteGroundState (d := d) (m := -(d : ℝ)) ht x₀,
    hermiteGroundState_def]
  calc Real.exp (‖x₀‖ ^ 2 / 2) *
        (Real.exp (-t * (-(d : ℝ) + (d : ℝ))) * Real.exp (-(‖x₀‖ ^ 2 / 2)))
      = Real.exp (‖x₀‖ ^ 2 / 2 + (-t * (-(d : ℝ) + (d : ℝ)) + -(‖x₀‖ ^ 2 / 2))) := by
          rw [Real.exp_add, Real.exp_add]
    _ = 1 := by
          have h0 : ‖x₀‖ ^ 2 / 2 + (-t * (-(d : ℝ) + (d : ℝ)) + -(‖x₀‖ ^ 2 / 2)) = 0 := by ring
          rw [h0, Real.exp_zero]

private lemma ouWeight_eq_exp_mul_hermiteWeight (d : ℕ) (σ : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    ouWeight d σ y = Real.exp (-(‖y‖ ^ 2 / 2)) * hermiteWeight d (-(d : ℝ)) σ y := by
  simp only [ouWeight_def, hermiteWeight_def, ↓reduceIte]
  have hexp : Real.exp (-‖y‖ ^ 2) =
      Real.exp (-(‖y‖ ^ 2 / 2)) * Real.exp (-(‖y‖ ^ 2 / 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp]; ring

private lemma measurable_ouWeight (d : ℕ) (σ : ℝ) :
    Measurable (ouWeight d σ) := by
  have hfun : ouWeight d σ =
      fun y ↦ Real.exp (-(‖y‖ ^ 2 / 2)) * hermiteWeight d (-(d : ℝ)) σ y :=
    funext (ouWeight_eq_exp_mul_hermiteWeight d σ)
  rw [hfun]
  have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-(‖y‖ ^ 2 / 2))) :=
    Real.continuous_exp.comp ((continuous_norm.pow 2).div_const 2).neg
  exact hcont.measurable.mul (measurable_hermiteWeight d (-(d : ℝ)) σ)

private lemma integrable_ouWeight (d : ℕ) (σ : ℝ) :
    Integrable (ouWeight d σ) volume := by
  refine (integrable_hermiteGroundState_mul_hermiteWeight d (-(d : ℝ)) σ).congr
    (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [hermiteGroundState_def, ouWeight_eq_exp_mul_hermiteWeight]

private lemma exists_ouHeatKernel_le_ouWeight {d : ℕ} {t : ℝ} (ht : 0 < t) (σ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∃ C > 0, ∀ y, ouHeatKernel d t x₀ y ≤ C * ouWeight d σ y := by
  obtain ⟨C, hC, hCw⟩ := exists_hermiteHeatKernel_le_hermiteWeight (d := d) le_rfl σ ht x₀
  refine ⟨Real.exp (‖x₀‖ ^ 2 / 2) * C, by positivity, fun y ↦ ?_⟩
  calc ouHeatKernel d t x₀ y
      = Real.exp (‖x₀‖ ^ 2 / 2) * hermiteHeatKernel d (-(d : ℝ)) t x₀ y *
          Real.exp (-(‖y‖ ^ 2 / 2)) := ouHeatKernel_def d t x₀ y
    _ ≤ Real.exp (‖x₀‖ ^ 2 / 2) * (C * hermiteWeight d (-(d : ℝ)) σ y) *
          Real.exp (-(‖y‖ ^ 2 / 2)) := by gcongr; exact hCw y
    _ = (Real.exp (‖x₀‖ ^ 2 / 2) * C) * ouWeight d σ y := by
          rw [ouWeight_eq_exp_mul_hermiteWeight]; ring

private lemma integrableOn_Ioo_far_ouHeatKernel_sub {d : ℕ} {σ : ℝ} (hσ0 : 0 < σ)
    (x₀ : EuclideanSpace ℝ (Fin d)) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_w : weightedL1 (ouWeight d σ) f) :
    IntegrableOn (fun t : ℝ ↦
        (∫ y in (Metric.ball x₀ (11 * max ‖x₀‖ 1))ᶜ,
          ouHeatKernel d t x₀ y * (f y - f x₀)) / t ^ (1 + σ))
      (Set.Ioo 0 hermiteCutoffA) volume := by
  set δ : ℝ := 11 * max ‖x₀‖ 1
  set S_far : Set (EuclideanSpace ℝ (Fin d)) := (Metric.ball x₀ δ)ᶜ
  have hS_far : MeasurableSet S_far := measurableSet_ball.compl
  obtain ⟨c_g, hc_g, γ, hγ, h_gauss⟩ :=
    exists_hermiteTruncKernel_gaussian_decay (d := d) (m := -(d : ℝ)) le_rfl hσ0
  obtain ⟨C_e, hC_e, h_expw⟩ := exists_exp_neg_le_hermiteWeight (d := d) hγ (-(d : ℝ)) σ
  have hf_int : Integrable (fun y ↦ f y * ouWeight d σ y) volume :=
    (weightedL1_def _ _).mp hf_w
  have h_abs_int : Integrable (fun y ↦ (|f y| + |f x₀|) * ouWeight d σ y) volume := by
    have h1 : Integrable (fun y ↦ |f y| * ouWeight d σ y) volume := by
      refine hf_int.norm.congr (Filter.Eventually.of_forall fun y ↦ ?_)
      dsimp only
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ouWeight_nonneg d σ y)]
    have h2 : Integrable (fun y ↦ |f x₀| * ouWeight d σ y) volume :=
      (integrable_ouWeight d σ).const_mul |f x₀|
    exact (h1.add h2).congr (Filter.Eventually.of_forall fun y ↦ by dsimp only [Pi.add_apply]; ring)
  let G : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦
    ouHeatKernel d q.1 x₀ q.2 * (f q.2 - f x₀) / q.1 ^ (1 + σ)
  have hf_meas : AEStronglyMeasurable f volume := by
    have hfun : f = fun y ↦ (f y * ouWeight d σ y) * (ouWeight d σ y)⁻¹ := by
      funext y; field_simp [(ouWeight_pos d σ y).ne']
    rw [hfun]
    exact hf_int.aestronglyMeasurable.mul (measurable_ouWeight d σ).inv.aestronglyMeasurable
  have hG_meas : AEStronglyMeasurable G
      ((volume.restrict (Set.Ioo 0 hermiteCutoffA)).prod (volume.restrict S_far)) := by
    have hk_m : AEStronglyMeasurable
        (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ ouHeatKernel d q.1 x₀ q.2)
        ((volume.restrict (Set.Ioo 0 hermiteCutoffA)).prod (volume.restrict S_far)) :=
      (measurable_ouHeatKernel_uncurry d x₀).aestronglyMeasurable
    have hf_m : AEStronglyMeasurable
        (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ f q.2 - f x₀)
        ((volume.restrict (Set.Ioo 0 hermiteCutoffA)).prod (volume.restrict S_far)) :=
      ((hf_meas.mono_measure Measure.restrict_le_self).sub aestronglyMeasurable_const).comp_snd
    have hp_m : AEStronglyMeasurable
        (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ (q.1 ^ (1 + σ))⁻¹)
        ((volume.restrict (Set.Ioo 0 hermiteCutoffA)).prod (volume.restrict S_far)) :=
      (measurable_fst.pow_const _).inv.aestronglyMeasurable
    exact ((hk_m.mul hf_m).mul hp_m).congr (Filter.Eventually.of_forall fun q ↦ by
      dsimp only [G, Pi.mul_apply, Pi.sub_apply, Function.comp_def]
      rw [div_eq_mul_inv])
  have hfar_norm : ∀ y ∈ S_far, 10 * max ‖x₀‖ 1 ≤ ‖y‖ := by
    intro y hy
    have h1 : δ ≤ dist y x₀ := le_of_not_gt (by simpa [S_far, Metric.mem_ball] using hy)
    rw [dist_eq_norm] at h1
    have htri : ‖y - x₀‖ ≤ ‖y‖ + ‖x₀‖ := by
      simpa [sub_eq_add_neg] using norm_add_le y (-x₀)
    have hx₀_le : ‖x₀‖ ≤ max ‖x₀‖ 1 := le_max_left _ _
    dsimp only [δ] at h1
    linarith
  have hG_int : Integrable G
      ((volume.restrict (Set.Ioo 0 hermiteCutoffA)).prod (volume.restrict S_far)) := by
    rw [integrable_prod_iff' hG_meas]
    refine ⟨(ae_restrict_iff' hS_far).mpr (Filter.Eventually.of_forall fun y hy ↦ ?_), ?_⟩
    · have hk_int := (h_gauss x₀ y (hfar_norm y hy)).1
      exact (hk_int.const_mul
        (Real.exp (‖x₀‖ ^ 2 / 2) * Real.exp (-(‖y‖ ^ 2 / 2)) * (f y - f x₀))).congr
        (Filter.Eventually.of_forall fun t ↦ by
          dsimp only [G]; rw [ouHeatKernel_def]; ring)
    · set C_tot : ℝ := Real.exp (‖x₀‖ ^ 2 / 2) * (c_g * C_e)
      have hdom_far : IntegrableOn
          (fun y ↦ C_tot * ((|f y| + |f x₀|) * ouWeight d σ y)) S_far volume :=
        (h_abs_int.const_mul C_tot).integrableOn.mono_set (Set.subset_univ S_far)
      refine hdom_far.mono' hG_meas.norm.prod_swap.integral_prod_right'
        ((ae_restrict_iff' hS_far).mpr (Filter.Eventually.of_forall fun y hy ↦ ?_))
      have hk := h_gauss x₀ y (hfar_norm y hy)
      have heq : (∫ t in Set.Ioo 0 hermiteCutoffA, ‖G (t, y)‖) =
          Real.exp (‖x₀‖ ^ 2 / 2) * Real.exp (-(‖y‖ ^ 2 / 2)) *
            |f y - f x₀| * hermiteTruncKernel d (-(d : ℝ)) σ x₀ y := by
        rw [hermiteTruncKernel_def, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
        dsimp only [G]
        rw [ouHeatKernel_def, Real.norm_eq_abs, abs_div,
          abs_of_pos (Real.rpow_pos_of_pos ht.1 _), abs_mul, abs_mul, abs_mul,
          abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _),
          abs_of_nonneg (hermiteHeatKernel_nonneg ht.1 x₀ y)]
        ring
      rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ norm_nonneg _), heq]
      have hdiff_le : |f y - f x₀| ≤ |f y| + |f x₀| := by
        simpa [sub_eq_add_neg] using abs_add_le (f y) (-f x₀)
      have htrunc_nn : 0 ≤ hermiteTruncKernel d (-(d : ℝ)) σ x₀ y := by
        rw [hermiteTruncKernel_def]
        exact setIntegral_nonneg measurableSet_Ioo fun t ht ↦
          div_nonneg (hermiteHeatKernel_nonneg ht.1 x₀ y) (Real.rpow_nonneg ht.1.le _)
      have hweight_eq : Real.exp (-(‖y‖ ^ 2 / 2)) * hermiteWeight d (-(d : ℝ)) σ y =
          ouWeight d σ y := by
        simp only [ouWeight_def, hermiteWeight_def, ↓reduceIte]
        have hexp : Real.exp (-‖y‖ ^ 2) =
            Real.exp (-(‖y‖ ^ 2 / 2)) * Real.exp (-(‖y‖ ^ 2 / 2)) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hexp]; ring
      calc Real.exp (‖x₀‖ ^ 2 / 2) * Real.exp (-(‖y‖ ^ 2 / 2)) *
              |f y - f x₀| * hermiteTruncKernel d (-(d : ℝ)) σ x₀ y
          ≤ Real.exp (‖x₀‖ ^ 2 / 2) * Real.exp (-(‖y‖ ^ 2 / 2)) *
              (|f y| + |f x₀|) * (c_g * Real.exp (-(1 / 2 + γ) * ‖y‖ ^ 2)) := by
            gcongr; exact hk.2
        _ ≤ Real.exp (‖x₀‖ ^ 2 / 2) * Real.exp (-(‖y‖ ^ 2 / 2)) *
              (|f y| + |f x₀|) * (c_g * (C_e * hermiteWeight d (-(d : ℝ)) σ y)) := by
            gcongr; exact h_expw y
        _ = C_tot * ((|f y| + |f x₀|) *
              (Real.exp (-(‖y‖ ^ 2 / 2)) * hermiteWeight d (-(d : ℝ)) σ y)) := by
            dsimp only [C_tot]; ring
        _ = C_tot * ((|f y| + |f x₀|) * ouWeight d σ y) := by rw [hweight_eq]
  refine IntegrableOn.congr_fun hG_int.integral_prod_left (fun t _ ↦ ?_) measurableSet_Ioo
  rw [show (fun y ↦ G (t, y)) = fun y ↦
      (t ^ (1 + σ))⁻¹ * (ouHeatKernel d t x₀ y * (f y - f x₀)) by
    ext y; dsimp only [G]; ring, integral_const_mul, div_eq_inv_mul]

/-- Pointwise smoothness class `𝒟_st^{2σ, 𝒪}(x₀)` for the Ornstein–Uhlenbeck operator
`𝒪 = -Δ + 2 x · ∇` (`σ ∈ (0, 1)`):
`f ∈ 𝒟^{2σ}(x₀)` together with local integrability of
`h ↦ (f(x₀ + h) - f(x₀ - h)) / ‖h‖^{d + 2 σ - 1}` near `0` (or `x₀ = 0`).
At `x₀ = 0` this reduces to `IsAlphaSmoothAt (2 * σ) f 0`; at `x₀ ≠ 0` the exponent
`d + 2 σ - 1 = d + (2 σ + 2) - 3` accounts for the first-order Taylor term `-2 ⟨x₀, h⟩` of the
Gaussian weight `exp(-‖x‖² / 2)`. -/
def IsOUStrictlyAlphaSmoothAt {d : ℕ} (σ : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) : Prop :=
  IsAlphaSmoothAt (2 * σ) f x₀ ∧
    (x₀ = 0 ∨ ∃ δ > 0, IntegrableOn
      (fun h : EuclideanSpace ℝ (Fin d) ↦
        firstSymmDiff f x₀ h / ‖h‖ ^ ((d : ℝ) + 2 * σ - 1))
      (Metric.ball 0 δ) volume)

/-- Defining equivalence for `IsOUStrictlyAlphaSmoothAt`. -/
theorem isOUStrictlyAlphaSmoothAt_def {d : ℕ} (σ : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    IsOUStrictlyAlphaSmoothAt σ f x₀ ↔
      IsAlphaSmoothAt (2 * σ) f x₀ ∧
        (x₀ = 0 ∨ ∃ δ > 0, IntegrableOn
          (fun h : EuclideanSpace ℝ (Fin d) ↦
            firstSymmDiff f x₀ h / ‖h‖ ^ ((d : ℝ) + 2 * σ - 1))
          (Metric.ball 0 δ) volume) := Iff.rfl

private lemma integrableOn_Ioo_ouHeatKernel_sub {d : ℕ} {σ : ℝ} (hσ0 : 0 < σ)
    (x₀ : EuclideanSpace ℝ (Fin d)) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_w : weightedL1 (ouWeight d σ) f) (hf_alpha : IsAlphaSmoothAt (2 * σ) f x₀)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (h_first : IntegrableOn (fun h : EuclideanSpace ℝ (Fin d) ↦
      firstSymmDiff f x₀ h / ‖h‖ ^ ((d : ℝ) + 2 * σ - 1)) (Metric.ball 0 δ₀) volume) :
    IntegrableOn (fun t : ℝ ↦
        (heatSemigroup (ouHeatKernel d) t f x₀ - f x₀) / t ^ (1 + σ))
      (Set.Ioo 0 hermiteCutoffA) volume := by
  set δ : ℝ := 11 * max ‖x₀‖ 1
  have hδ : 0 < δ := by positivity [le_max_right ‖x₀‖ 1]
  have hδ1 : 1 ≤ δ := by have : (1 : ℝ) ≤ max ‖x₀‖ 1 := le_max_right _ _; dsimp only [δ]; linarith
  obtain ⟨C_k, hC_k, hCk⟩ := exists_hermiteHeatKernel_le (d := d) (m := -(d : ℝ)) le_rfl
  obtain ⟨c_sz, hc_sz, h_sz⟩ := exists_hermiteTruncKernel_le (d := d) (m := -(d : ℝ)) le_rfl hσ0
  obtain ⟨c_sm, hc_sm, h_sm⟩ :=
    exists_integral_abs_hermiteHeatKernel_sub_le_of_radius (d := d) (m := -(d : ℝ)) le_rfl hσ0 hδ x₀
  obtain ⟨M₁, hM₁, hη_lip⟩ := gaussian_weight_ball_lip (δ + 1) x₀
  set E₀ : ℝ := Real.exp (‖x₀‖ ^ 2 / 2)
  have hE₀ : 0 < E₀ := Real.exp_pos _
  set q : ℝ := max ((d : ℝ) + 2 * σ - 1) 0
  have h_loc := integrableOn_localHeatDiffIntegral_of_isAlphaSmoothAt_firstDiff hδ
    measurableSet_Ioo (fun _ ht ↦ ht.1) (measurable_ouHeatKernel_uncurry d x₀)
    (fun _ ht y ↦ ouHeatKernel_nonneg ht.1 x₀ y)
    (fun t ht ↦ ⟨E₀ * C_k * (1 + t ^ (-(d : ℝ) / 2)), fun y _ ↦ by
      have he1 : Real.exp (-(‖y‖ ^ 2 / 2)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by have := sq_nonneg ‖y‖; linarith)
      calc ouHeatKernel d t x₀ y
          = E₀ * hermiteHeatKernel d (-(d : ℝ)) t x₀ y * Real.exp (-(‖y‖ ^ 2 / 2)) :=
            ouHeatKernel_def d t x₀ y
        _ ≤ E₀ * (C_k * (1 + t ^ (-(d : ℝ) / 2))) * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hCk t ht.1 x₀ y) hE₀.le) he1
              (Real.exp_pos _).le (mul_nonneg hE₀.le
                (mul_nonneg hC_k.le (add_nonneg zero_le_one (Real.rpow_nonneg ht.1.le _))))
        _ = E₀ * C_k * (1 + t ^ (-(d : ℝ) / 2)) := by ring⟩)
    ⟨E₀ * c_sz, by positivity, fun y _ hy0 ↦ by
      have hxp : x₀ ≠ x₀ + y := fun h ↦ hy0 (by simpa using h.symm)
      have hnp : ‖x₀ - (x₀ + y)‖ = ‖y‖ := by rw [show x₀ - (x₀ + y) = -y by abel, norm_neg]
      obtain ⟨hint, hle⟩ := h_sz x₀ (x₀ + y) hxp
      rw [hermiteTruncKernel_def, hnp] at hle
      have hbound : ∀ t ∈ Set.Ioo (0 : ℝ) hermiteCutoffA,
          ouHeatKernel d t x₀ (x₀ + y) / t ^ (1 + σ) ≤
            E₀ * (hermiteHeatKernel d (-(d : ℝ)) t x₀ (x₀ + y) / t ^ (1 + σ)) := by
        intro t ht
        have he1 : Real.exp (-(‖x₀ + y‖ ^ 2 / 2)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by have := sq_nonneg ‖x₀ + y‖; linarith)
        rw [ouHeatKernel_def]
        calc E₀ * hermiteHeatKernel d (-(d : ℝ)) t x₀ (x₀ + y) *
                Real.exp (-(‖x₀ + y‖ ^ 2 / 2)) / t ^ (1 + σ)
            ≤ E₀ * hermiteHeatKernel d (-(d : ℝ)) t x₀ (x₀ + y) * 1 / t ^ (1 + σ) := by
              gcongr
              · exact Real.rpow_nonneg ht.1.le _
              · exact mul_nonneg hE₀.le (hermiteHeatKernel_nonneg ht.1 x₀ _)
          _ = E₀ * (hermiteHeatKernel d (-(d : ℝ)) t x₀ (x₀ + y) / t ^ (1 + σ)) := by ring
      have hmeas_y : AEStronglyMeasurable
          (fun t : ℝ ↦ ouHeatKernel d t x₀ (x₀ + y) / t ^ (1 + σ))
          (volume.restrict (Set.Ioo 0 hermiteCutoffA)) :=
        (((measurable_ouHeatKernel_uncurry d x₀).comp (measurable_id.prodMk measurable_const)).div
          (measurable_id.pow_const _)).aestronglyMeasurable
      have hint_y : IntegrableOn (fun t : ℝ ↦ ouHeatKernel d t x₀ (x₀ + y) / t ^ (1 + σ))
          (Set.Ioo 0 hermiteCutoffA) volume :=
        (hint.const_mul E₀).mono' hmeas_y
          ((ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall fun t ht ↦ by
            rw [Real.norm_of_nonneg (div_nonneg (ouHeatKernel_nonneg ht.1 x₀ _)
              (Real.rpow_nonneg ht.1.le _))]
            exact hbound t ht))
      refine ⟨hint_y, ?_⟩
      calc ∫ t in Set.Ioo 0 hermiteCutoffA, ouHeatKernel d t x₀ (x₀ + y) / t ^ (1 + σ)
          ≤ ∫ t in Set.Ioo 0 hermiteCutoffA,
              E₀ * (hermiteHeatKernel d (-(d : ℝ)) t x₀ (x₀ + y) / t ^ (1 + σ)) :=
            setIntegral_mono_on hint_y (hint.const_mul E₀) measurableSet_Ioo hbound
        _ = E₀ * ∫ t in Set.Ioo 0 hermiteCutoffA,
              hermiteHeatKernel d (-(d : ℝ)) t x₀ (x₀ + y) / t ^ (1 + σ) :=
            integral_const_mul _ _
        _ ≤ E₀ * (c_sz / ‖y‖ ^ ((d : ℝ) + 2 * σ)) := by gcongr
        _ = E₀ * c_sz / ‖y‖ ^ ((d : ℝ) + 2 * σ) := by ring⟩
    ⟨E₀ * (c_sm * δ ^ q + M₁ * c_sz * δ ^ q), by positivity, fun y hyδ hy0 ↦ by
      have hn0 : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      have hy_le : ‖y‖ ≤ δ := by rwa [Metric.mem_closedBall, dist_zero_right] at hyδ
      have hy_ball : y ∈ Metric.ball 0 (δ + 1) := by
        rw [Metric.mem_ball, dist_zero_right]; linarith
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by
        have hd_pos : 0 < d := by
          by_contra hd0
          simp only [not_lt, Nat.le_zero] at hd0
          subst hd0
          exact hy0 (Subsingleton.elim y 0)
        exact_mod_cast hd_pos
      obtain ⟨hint1, hle1⟩ := h_sm y hyδ hy0
      have hxm : x₀ ≠ x₀ - y := fun h ↦ hy0 (sub_eq_zero.mp (by simpa using h.symm))
      have hnm : ‖x₀ - (x₀ - y)‖ = ‖y‖ := by simp
      obtain ⟨hint2, hle2⟩ := h_sz x₀ (x₀ - y) hxm
      rw [hermiteTruncKernel_def, hnm] at hle2
      have hlip := hη_lip y hy_ball
      have hbound : ∀ t ∈ Set.Ioo (0 : ℝ) hermiteCutoffA,
          |ouHeatKernel d t x₀ (x₀ + y) - ouHeatKernel d t x₀ (x₀ - y)| / t ^ (1 + σ) ≤
            E₀ * (|hermiteHeatKernel d (-(d : ℝ)) t x₀ (x₀ + y) -
              hermiteHeatKernel d (-(d : ℝ)) t x₀ (x₀ - y)| / t ^ (1 + σ)) +
            (E₀ * M₁ * ‖y‖) *
              (hermiteHeatKernel d (-(d : ℝ)) t x₀ (x₀ - y) / t ^ (1 + σ)) := by
        intro t ht
        set ηp : ℝ := Real.exp (-(‖x₀ + y‖ ^ 2 / 2))
        set hp : ℝ := hermiteHeatKernel d (-(d : ℝ)) t x₀ (x₀ + y)
        set hm_k : ℝ := hermiteHeatKernel d (-(d : ℝ)) t x₀ (x₀ - y)
        have hdiff_id : ouHeatKernel d t x₀ (x₀ + y) - ouHeatKernel d t x₀ (x₀ - y) =
            E₀ * ((hp - hm_k) * ηp + hm_k * (ηp - Real.exp (-(‖x₀ - y‖ ^ 2 / 2)))) := by
          rw [ouHeatKernel_def, ouHeatKernel_def]; ring
        have hηp_le : ηp ≤ 1 := Real.exp_le_one_iff.mpr (by have := sq_nonneg ‖x₀ + y‖; linarith)
        have habs : |ouHeatKernel d t x₀ (x₀ + y) - ouHeatKernel d t x₀ (x₀ - y)| ≤
            E₀ * (|hp - hm_k| + M₁ * ‖y‖ * hm_k) := by
          rw [hdiff_id, abs_mul, abs_of_pos hE₀]
          have htri := abs_add_le ((hp - hm_k) * ηp)
            (hm_k * (ηp - Real.exp (-(‖x₀ - y‖ ^ 2 / 2))))
          rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
            abs_of_nonneg (hermiteHeatKernel_nonneg ht.1 x₀ (x₀ - y))] at htri
          have h1 : |hp - hm_k| * ηp ≤ |hp - hm_k| * 1 :=
            mul_le_mul_of_nonneg_left hηp_le (abs_nonneg _)
          have h2 : hm_k * |ηp - Real.exp (-(‖x₀ - y‖ ^ 2 / 2))| ≤ hm_k * (M₁ * ‖y‖) :=
            mul_le_mul_of_nonneg_left hlip (hermiteHeatKernel_nonneg ht.1 x₀ (x₀ - y))
          have hsum : |hp - hm_k| * ηp + hm_k * |ηp - Real.exp (-(‖x₀ - y‖ ^ 2 / 2))| ≤
              |hp - hm_k| + M₁ * ‖y‖ * hm_k := by linarith
          exact mul_le_mul_of_nonneg_left (htri.trans hsum) hE₀.le
        calc |ouHeatKernel d t x₀ (x₀ + y) - ouHeatKernel d t x₀ (x₀ - y)| / t ^ (1 + σ)
            ≤ (E₀ * (|hp - hm_k| + M₁ * ‖y‖ * hm_k)) / t ^ (1 + σ) :=
              div_le_div_of_nonneg_right habs (Real.rpow_pos_of_pos ht.1 _).le
          _ = E₀ * (|hp - hm_k| / t ^ (1 + σ)) +
                (E₀ * M₁ * ‖y‖) * (hm_k / t ^ (1 + σ)) := by ring
      have hdom_y := (hint1.const_mul E₀).add (hint2.const_mul (E₀ * M₁ * ‖y‖))
      have hmeas_y : AEStronglyMeasurable
          (fun t : ℝ ↦
            |ouHeatKernel d t x₀ (x₀ + y) - ouHeatKernel d t x₀ (x₀ - y)| / t ^ (1 + σ))
          (volume.restrict (Set.Ioo 0 hermiteCutoffA)) := by
        have hmp : Measurable (fun t : ℝ ↦ ouHeatKernel d t x₀ (x₀ + y)) :=
          (measurable_ouHeatKernel_uncurry d x₀).comp (measurable_id.prodMk measurable_const)
        have hmm : Measurable (fun t : ℝ ↦ ouHeatKernel d t x₀ (x₀ - y)) :=
          (measurable_ouHeatKernel_uncurry d x₀).comp (measurable_id.prodMk measurable_const)
        have hmeas_norm : Measurable
            (fun t : ℝ ↦ ‖ouHeatKernel d t x₀ (x₀ + y) - ouHeatKernel d t x₀ (x₀ - y)‖ /
              t ^ (1 + σ)) :=
          (hmp.sub hmm).norm.div (measurable_id.pow_const _)
        simpa only [Real.norm_eq_abs] using hmeas_norm.aestronglyMeasurable
      have hint_y : IntegrableOn
          (fun t : ℝ ↦
            |ouHeatKernel d t x₀ (x₀ + y) - ouHeatKernel d t x₀ (x₀ - y)| / t ^ (1 + σ))
          (Set.Ioo 0 hermiteCutoffA) volume :=
        hdom_y.mono' hmeas_y ((ae_restrict_iff' measurableSet_Ioo).mpr
          (Filter.Eventually.of_forall fun t ht ↦ by
            rw [Real.norm_of_nonneg (div_nonneg (abs_nonneg _) (Real.rpow_nonneg ht.1.le _))]
            exact hbound t ht))
      refine ⟨hint_y, ?_⟩
      have hq_nn : 0 ≤ q := le_max_right _ _
      have hq_le : (d : ℝ) + 2 * σ - 1 ≤ q := le_max_left _ _
      have hq_ge : max ((d : ℝ) + 2 * σ - 3) 0 ≤ q := max_le_max_right 0 (by linarith)
      have hpow_cmp : ‖y‖ * (c_sz / ‖y‖ ^ ((d : ℝ) + 2 * σ)) ≤ c_sz * δ ^ q / ‖y‖ ^ q := by
        have hpow1 : ‖y‖ / ‖y‖ ^ ((d : ℝ) + 2 * σ) = ‖y‖ ^ (-((d : ℝ) + 2 * σ - 1)) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg hn0.le]
          calc ‖y‖ * ‖y‖ ^ (-((d : ℝ) + 2 * σ))
              = ‖y‖ ^ (1 : ℝ) * ‖y‖ ^ (-((d : ℝ) + 2 * σ)) := by rw [Real.rpow_one]
            _ = ‖y‖ ^ (-((d : ℝ) + 2 * σ - 1)) := by rw [← Real.rpow_add hn0]; congr 1; ring
        have hratio : ‖y‖ ^ (-((d : ℝ) + 2 * σ - 1)) ≤ δ ^ q / ‖y‖ ^ q := by
          rcases le_or_gt ‖y‖ 1 with hy1 | hy1
          · have h1 := Real.rpow_le_rpow_of_exponent_ge hn0 hy1 (neg_le_neg hq_le)
            have h2 : (1 : ℝ) ≤ δ ^ q := Real.one_le_rpow hδ1 hq_nn
            rw [Real.rpow_neg hn0.le, Real.rpow_neg hn0.le, ← one_div, ← one_div] at h1
            rw [Real.rpow_neg hn0.le, ← one_div]
            calc 1 / ‖y‖ ^ ((d : ℝ) + 2 * σ - 1) ≤ 1 / ‖y‖ ^ q := h1
              _ ≤ δ ^ q / ‖y‖ ^ q := by gcongr
          · have h1 : ‖y‖ ^ (-((d : ℝ) + 2 * σ - 1)) ≤ 1 :=
              Real.rpow_le_one_of_one_le_of_nonpos hy1.le (neg_nonpos.mpr (by linarith))
            have h2 : ‖y‖ ^ q ≤ δ ^ q := Real.rpow_le_rpow hn0.le hy_le hq_nn
            calc ‖y‖ ^ (-((d : ℝ) + 2 * σ - 1)) ≤ 1 := h1
              _ = ‖y‖ ^ q / ‖y‖ ^ q := (div_self (Real.rpow_pos_of_pos hn0 _).ne').symm
              _ ≤ δ ^ q / ‖y‖ ^ q := by gcongr
        calc ‖y‖ * (c_sz / ‖y‖ ^ ((d : ℝ) + 2 * σ))
            = c_sz * ‖y‖ ^ (-((d : ℝ) + 2 * σ - 1)) := by rw [← hpow1]; ring
          _ ≤ c_sz * (δ ^ q / ‖y‖ ^ q) := by gcongr
          _ = c_sz * δ ^ q / ‖y‖ ^ q := by ring
      have hsm_cmp : c_sm / ‖y‖ ^ max ((d : ℝ) + 2 * σ - 3) 0 ≤ c_sm * δ ^ q / ‖y‖ ^ q := by
        rcases le_or_gt ‖y‖ 1 with hy1 | hy1
        · have hpow_le := Real.rpow_le_rpow_of_exponent_ge hn0 hy1 hq_ge
          have h2 : (1 : ℝ) ≤ δ ^ q := Real.one_le_rpow hδ1 hq_nn
          calc c_sm / ‖y‖ ^ max ((d : ℝ) + 2 * σ - 3) 0
              ≤ (c_sm * 1) / ‖y‖ ^ q := by
                rw [mul_one]
                exact div_le_div_of_nonneg_left hc_sm.le (Real.rpow_pos_of_pos hn0 _) hpow_le
            _ ≤ c_sm * δ ^ q / ‖y‖ ^ q := by gcongr
        · have h1 := Real.one_le_rpow hy1.le (le_max_right ((d : ℝ) + 2 * σ - 3) 0)
          have h2 : ‖y‖ ^ q ≤ δ ^ q := Real.rpow_le_rpow hn0.le hy_le hq_nn
          calc c_sm / ‖y‖ ^ max ((d : ℝ) + 2 * σ - 3) 0
              ≤ c_sm / 1 := div_le_div_of_nonneg_left hc_sm.le zero_lt_one h1
            _ = c_sm * ‖y‖ ^ q / ‖y‖ ^ q := by
                rw [div_one, mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hn0 _).ne']
            _ ≤ c_sm * δ ^ q / ‖y‖ ^ q := by gcongr
      calc ∫ t in Set.Ioo 0 hermiteCutoffA,
            |ouHeatKernel d t x₀ (x₀ + y) - ouHeatKernel d t x₀ (x₀ - y)| / t ^ (1 + σ)
          ≤ ∫ t in Set.Ioo 0 hermiteCutoffA,
              (E₀ * (|hermiteHeatKernel d (-(d : ℝ)) t x₀ (x₀ + y) -
                hermiteHeatKernel d (-(d : ℝ)) t x₀ (x₀ - y)| / t ^ (1 + σ)) +
              (E₀ * M₁ * ‖y‖) *
                (hermiteHeatKernel d (-(d : ℝ)) t x₀ (x₀ - y) / t ^ (1 + σ))) :=
            setIntegral_mono_on hint_y hdom_y measurableSet_Ioo hbound
        _ = E₀ * (∫ t in Set.Ioo 0 hermiteCutoffA,
              |hermiteHeatKernel d (-(d : ℝ)) t x₀ (x₀ + y) -
                hermiteHeatKernel d (-(d : ℝ)) t x₀ (x₀ - y)| / t ^ (1 + σ)) +
              (E₀ * M₁ * ‖y‖) * (∫ t in Set.Ioo 0 hermiteCutoffA,
                hermiteHeatKernel d (-(d : ℝ)) t x₀ (x₀ - y) / t ^ (1 + σ)) := by
            rw [integral_add (hint1.const_mul E₀) (hint2.const_mul (E₀ * M₁ * ‖y‖)),
              integral_const_mul, integral_const_mul]
        _ ≤ E₀ * (c_sm / ‖y‖ ^ max ((d : ℝ) + 2 * σ - 3) 0) +
              (E₀ * M₁ * ‖y‖) * (c_sz / ‖y‖ ^ ((d : ℝ) + 2 * σ)) := by gcongr
        _ ≤ E₀ * (c_sm * δ ^ q / ‖y‖ ^ q) + E₀ * M₁ * (c_sz * δ ^ q / ‖y‖ ^ q) := by
            have h2 := mul_le_mul_of_nonneg_left hpow_cmp (by positivity : 0 ≤ E₀ * M₁)
            have h3 := mul_le_mul_of_nonneg_left hsm_cmp hE₀.le
            linarith
        _ = E₀ * (c_sm * δ ^ q + M₁ * c_sz * δ ^ q) / ‖y‖ ^ q := by ring⟩
    hf_alpha
    (integrableOn_firstSymmDiff_div_rpow_max_of_local hf_alpha.locallyIntegrable hδ₀ h_first hδ)
  have hfar := integrableOn_Ioo_far_ouHeatKernel_sub hσ0 x₀ hf_w
  refine IntegrableOn.congr_fun (h_loc.add hfar)
    (fun t (ht : t ∈ Set.Ioo 0 hermiteCutoffA) ↦ ?_) measurableSet_Ioo
  obtain ⟨C_w, _, hCw⟩ := exists_ouHeatKernel_le_ouWeight ht.1 σ x₀
  have hf_int := (weightedL1_def _ _).mp hf_w
  have hm_k : Measurable (fun y ↦ ouHeatKernel d t x₀ y) :=
    (measurable_ouHeatKernel_uncurry d x₀).comp (measurable_const.prodMk measurable_id)
  have hf_meas : AEStronglyMeasurable f volume := by
    have hfun : f = fun y ↦ (f y * ouWeight d σ y) * (ouWeight d σ y)⁻¹ := by
      funext y; field_simp [(ouWeight_pos d σ y).ne']
    rw [hfun]
    exact hf_int.aestronglyMeasurable.mul (measurable_ouWeight d σ).inv.aestronglyMeasurable
  have hint1 : Integrable (fun y ↦ ouHeatKernel d t x₀ y * f y) volume := by
    refine ((hf_int.norm.const_mul C_w).mono' (hm_k.aestronglyMeasurable.mul hf_meas)
      (Filter.Eventually.of_forall fun y ↦ ?_))
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (ouHeatKernel_nonneg ht.1 x₀ y),
      abs_of_nonneg (ouWeight_nonneg d σ y)]
    calc ouHeatKernel d t x₀ y * |f y|
        ≤ (C_w * ouWeight d σ y) * |f y| := by gcongr; exact hCw y
      _ = C_w * (|f y| * ouWeight d σ y) := by ring
  have hint2 : Integrable (fun y ↦ ouHeatKernel d t x₀ y * f x₀) volume := by
    refine (((integrable_ouWeight d σ).const_mul (C_w * |f x₀|)).mono'
      (hm_k.aestronglyMeasurable.mul aestronglyMeasurable_const)
      (Filter.Eventually.of_forall fun y ↦ ?_))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ouHeatKernel_nonneg ht.1 x₀ y)]
    calc ouHeatKernel d t x₀ y * |f x₀|
        ≤ (C_w * ouWeight d σ y) * |f x₀| := by gcongr; exact hCw y
      _ = C_w * |f x₀| * ouWeight d σ y := by ring
  have hint_tot : Integrable (fun y ↦ ouHeatKernel d t x₀ y * (f y - f x₀)) volume :=
    (hint1.sub hint2).congr (Filter.Eventually.of_forall fun y ↦ by dsimp only [Pi.sub_apply]; ring)
  have hsplit := integral_add_compl (measurableSet_ball : MeasurableSet (Metric.ball x₀ δ)) hint_tot
  dsimp only [Pi.add_apply]
  rw [localHeatDiffIntegral_def, ← add_div, hsplit,
    show (fun y ↦ ouHeatKernel d t x₀ y * (f y - f x₀)) =
      fun y ↦ ouHeatKernel d t x₀ y * f y - ouHeatKernel d t x₀ y * f x₀ by ext y; ring,
    integral_sub hint1 hint2, heatSemigroup_def, integral_mul_const,
    integral_ouHeatKernel d ht.1 x₀, one_mul]

private lemma ouHeatKernel_le {d : ℕ} :
    ∃ C > 0, ∀ s > 0, ∀ x y : EuclideanSpace ℝ (Fin d),
      ouHeatKernel d s x y ≤ Real.exp (‖x‖ ^ 2 / 2) * C * (1 + s ^ (-(d : ℝ) / 2)) := by
  obtain ⟨C_k, hC_k, hCk⟩ := exists_hermiteHeatKernel_le (d := d) (m := -(d : ℝ)) le_rfl
  refine ⟨C_k, hC_k, fun s hs x y ↦ ?_⟩
  have he1 : Real.exp (-(‖y‖ ^ 2 / 2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by have := sq_nonneg ‖y‖; linarith)
  calc ouHeatKernel d s x y
      = Real.exp (‖x‖ ^ 2 / 2) * hermiteHeatKernel d (-(d : ℝ)) s x y *
          Real.exp (-(‖y‖ ^ 2 / 2)) := ouHeatKernel_def d s x y
    _ ≤ Real.exp (‖x‖ ^ 2 / 2) * (C_k * (1 + s ^ (-(d : ℝ) / 2))) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hCk s hs x y) (Real.exp_pos _).le) he1
          (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le
            (mul_nonneg hC_k.le (add_nonneg zero_le_one (Real.rpow_nonneg hs.le _))))
    _ = Real.exp (‖x‖ ^ 2 / 2) * C_k * (1 + s ^ (-(d : ℝ) / 2)) := by ring

private lemma ouPoissonKernel_le_ouWeight {d : ℕ} {σ τ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (hτ : 0 < τ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∃ c > 0, ∀ y : EuclideanSpace ℝ (Fin d),
      poissonKernel (ouHeatKernel d) σ τ x₀ y ≤ c * ouWeight d σ y := by
  obtain ⟨_, _, c₂, hc₂, hpk⟩ :=
    exists_bounds_hermitePoissonKernel (d := d) (m := -(d : ℝ)) le_rfl hσ0 hσ1 hτ x₀
  set E₀ : ℝ := Real.exp (‖x₀‖ ^ 2 / 2)
  have hE₀ : 0 < E₀ := Real.exp_pos _
  refine ⟨E₀ * c₂, by positivity, fun y ↦ ?_⟩
  calc poissonKernel (ouHeatKernel d) σ τ x₀ y
      = E₀ * poissonKernel (hermiteHeatKernel d (-(d : ℝ))) σ τ x₀ y *
          Real.exp (-(‖y‖ ^ 2 / 2)) := ouPoissonKernel_eq d σ τ x₀ y
    _ ≤ E₀ * (c₂ * hermiteWeight d (-(d : ℝ)) σ y) * Real.exp (-(‖y‖ ^ 2 / 2)) := by
        gcongr; exact (hpk y).2
    _ = (E₀ * c₂) * (Real.exp (-(‖y‖ ^ 2 / 2)) * hermiteWeight d (-(d : ℝ)) σ y) := by ring
    _ = (E₀ * c₂) * ouWeight d σ y := by rw [← ouWeight_eq_exp_mul_hermiteWeight]

/-- Global `𝒪^σ`-admissibility at the origin `x₀ = 0` under `f ∈ L¹(Φ^𝒪_σ) ∩ 𝒟^{2σ}(0)`. -/
theorem isFractionalAdmissible_ou_zero {d : ℕ} {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_w : weightedL1 (ouWeight d σ) f)
    (hf_sm : IsAlphaSmoothAt (2 * σ) f 0) :
    IsFractionalAdmissible (ouHeatKernel d) σ f 0 := by
  rw [isFractionalAdmissible_ou_iff]
  exact isFractionalAdmissible_hermite_zero le_rfl hσ0 hσ1
    ((weightedL1_ouWeight_iff d σ f).mp hf_w)
    ((isAlphaSmoothAt_ouToHermiteFn_zero_iff (by linarith) (by linarith) f).mp hf_sm)

/-- **Pointwise convergence for the Ornstein–Uhlenbeck operator at the origin `x₀ = 0`**:
when `x₀ = 0`, `Theorem 1.2` holds under the weaker smoothness assumption
`f ∈ L¹(Φ^𝒪_σ) ∩ 𝒟^{2σ}(0)`. -/
theorem ou_fractionalPower_eq_stingaTorrea_zero {d : ℕ} {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_w : weightedL1 (ouWeight d σ) f)
    (hf_sm : IsAlphaSmoothAt (2 * σ) f 0) :
    IsFractionalAdmissible (ouHeatKernel d) σ f 0 ∧
      Tendsto (fun t : ℝ ↦ -stingaTorreaConst σ * t ^ (1 - 2 * σ) *
          deriv (fun τ ↦ poissonSemigroup (ouHeatKernel d) σ τ f 0) t)
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (fractionalPower (ouHeatKernel d) σ f 0)) := by
  obtain ⟨hadm_h, hlim_h⟩ := hermite_fractionalPower_eq_stingaTorrea_zero (d := d) (m := -(d : ℝ))
    le_rfl hσ0 hσ1 ((weightedL1_ouWeight_iff d σ f).mp hf_w)
    ((isAlphaSmoothAt_ouToHermiteFn_zero_iff (by linarith) (by linarith) f).mp hf_sm)
  refine ⟨(isFractionalAdmissible_ou_iff d σ f 0).mpr hadm_h, ?_⟩
  rw [ou_fractionalPower_eq]
  have h_scale := hlim_h.const_mul (Real.exp (‖(0 : EuclideanSpace ℝ (Fin d))‖ ^ 2 / 2))
  refine h_scale.congr fun t ↦ ?_
  have hfun_p : (fun τ ↦ poissonSemigroup (ouHeatKernel d) σ τ f 0) =
      fun τ ↦ Real.exp (‖(0 : EuclideanSpace ℝ (Fin d))‖ ^ 2 / 2) *
        poissonSemigroup (hermiteHeatKernel d (-(d : ℝ))) σ τ (ouToHermiteFn d f) 0 :=
    funext fun τ ↦ ouPoissonSemigroup_eq d σ τ f 0
  rw [hfun_p, deriv_const_mul_field]
  ring

/-- Global `L^σ`-admissibility for the Ornstein–Uhlenbeck operator `𝒪 = -Δ + 2 x · ∇`
(`σ ∈ (0, 1)`): every `f ∈ L¹(Φ^𝒪_σ) ∩ 𝒟_st^{2σ, 𝒪}(x₀)` is globally `𝒪^σ`-admissible at `x₀`. -/
theorem isFractionalAdmissible_ou {d : ℕ} {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hf_w : weightedL1 (ouWeight d σ) f)
    (hf_sm : IsOUStrictlyAlphaSmoothAt σ f x₀) :
    IsFractionalAdmissible (ouHeatKernel d) σ f x₀ := by
  rcases hf_sm.2 with rfl | ⟨δ₀, hδ₀, h_first⟩
  · exact isFractionalAdmissible_ou_zero hσ0 hσ1 hf_w hf_sm.1
  obtain ⟨C_k, hC_k, hCk⟩ := ouHeatKernel_le (d := d)
  have hE₀ : 0 < Real.exp (‖x₀‖ ^ 2 / 2) := Real.exp_pos _
  have hIoi := integrableOn_Ioi_heatSemigroup_sub hσ0 hermiteCutoffA_pos
    (measurable_ouHeatKernel_uncurry d x₀)
    (fun s hs y ↦ ouHeatKernel_nonneg hs x₀ y)
    ⟨Real.exp (‖x₀‖ ^ 2 / 2) * C_k, by positivity, fun s hs y ↦ hCk s hs x₀ y⟩
    (measurable_ouWeight d σ) (ouWeight_pos d σ)
    (ouPoissonKernel_le_ouWeight hσ0 hσ1 zero_lt_one x₀)
    hf_w
  exact isFractionalAdmissible_of_integrableOn_Ioo hermiteCutoffA_pos
    (integrableOn_Ioo_ouHeatKernel_sub hσ0 x₀ hf_w hf_sm.1 hδ₀ h_first) hIoi

/-- **Pointwise convergence for fractional powers of the Ornstein–Uhlenbeck operator
(`Theorem 1.2`)**: for `𝒪 = -Δ + 2 x · ∇`, `σ ∈ (0, 1)`, and `f ∈ L¹(Φ^𝒪_σ) ∩ 𝒟_st^{2σ, 𝒪}(x₀)`,
`𝒪^σ f(x₀)` is well-defined as an absolutely convergent Bochner integral (`IsFractionalAdmissible`)
and equals the Stinga–Torrea boundary derivative limit
`-c_σ lim_{t → 0⁺} t^{1 - 2 σ} ∂_t P^{σ, 𝒪}_t f(x₀)`. -/
theorem ou_fractionalPower_eq_stingaTorrea {d : ℕ} {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hf_w : weightedL1 (ouWeight d σ) f)
    (hf_sm : IsOUStrictlyAlphaSmoothAt σ f x₀) :
    IsFractionalAdmissible (ouHeatKernel d) σ f x₀ ∧
      Tendsto (fun t : ℝ ↦ -stingaTorreaConst σ * t ^ (1 - 2 * σ) *
          deriv (fun τ ↦ poissonSemigroup (ouHeatKernel d) σ τ f x₀) t)
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (fractionalPower (ouHeatKernel d) σ f x₀)) := by
  have hadm := isFractionalAdmissible_ou hσ0 hσ1 hf_w hf_sm
  obtain ⟨C_k, hC_k, hCk⟩ := ouHeatKernel_le (d := d)
  have hE₀ : 0 < Real.exp (‖x₀‖ ^ 2 / 2) := Real.exp_pos _
  refine ⟨hadm, tendsto_stingaTorrea_poissonSemigroup hσ0 hσ1
    (measurable_ouHeatKernel_uncurry d x₀)
    (fun s hs y ↦ ouHeatKernel_nonneg hs x₀ y)
    ⟨Real.exp (‖x₀‖ ^ 2 / 2) * C_k, by positivity, fun s hs y ↦ hCk s hs x₀ y⟩
    (measurable_ouWeight d σ) (ouWeight_pos d σ)
    (fun τ hτ ↦ ouPoissonKernel_le_ouWeight hσ0 hσ1 hτ x₀)
    hf_w hadm⟩

end SmoothnessAndMainTheorem

end Papers.arxiv_2211_06359

end

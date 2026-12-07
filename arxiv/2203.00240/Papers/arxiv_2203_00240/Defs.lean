module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akanksha Saxena, J. P. Jaiswal, K. R.
   Pardasani, "Convergence Criteria of a Three Step Scheme under generalized Lipschitz Condition
   in Banach Spaces", arXiv:2203.00240 (v1), https://arxiv.org/abs/2203.00240. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Definitions, Generalized Lipschitz Conditions, and Perturbation Lemmas

This module develops the foundational definitions and analytical lemmas in Lean with standard
axioms for the local convergence analysis of the three-step fifth-order Newton–Traub scheme for
nonlinear equations $G(x) = 0$ between real Banach spaces (`arXiv:2203.00240v1`, Sections 1–2).

## Main declarations

* `Papers.arxiv_2203_00240.radialDist`, `Papers.arxiv_2203_00240.rayPoint`: radial distance
  $\rho(x) = \|x - x^*\|$ to a reference point $x^*$ and radial segment point
  $y^\tau = x^* + \tau (y - x^*)$.
* `Papers.arxiv_2203_00240.newtonStep`, `Papers.arxiv_2203_00240.newtonTraubY`,
  `Papers.arxiv_2203_00240.newtonTraubZ`, `Papers.arxiv_2203_00240.newtonTraubStep`,
  `Papers.arxiv_2203_00240.newtonTraubIter`: classical Newton step and the three-step
  Newton–Traub iteration.
* `Papers.arxiv_2203_00240.IsOpLiteralRadiusLipschitz`,
  `Papers.arxiv_2203_00240.IsOpCenterLipschitz`,
  `Papers.arxiv_2203_00240.IsOpLiteralAverageRadiusLipschitz`,
  `Papers.arxiv_2203_00240.IsOpAverageCenterLipschitz`: unnormalized operator-norm Lipschitz and
  $\kappa$-average conditions on $G'$.
* `Papers.arxiv_2203_00240.IsCenterLipschitz`,
  `Papers.arxiv_2203_00240.IsAverageCenterLipschitz`,
  `Papers.arxiv_2203_00240.IsLiteralAverageRadiusLipschitz`,
  `Papers.arxiv_2203_00240.IsRayAverageLipschitz`,
  `Papers.arxiv_2203_00240.IsCrossRayAverageLipschitz`,
  `Papers.arxiv_2203_00240.IsPairwiseLipschitz`: normalized Lipschitz and $\kappa$-average
  conditions on $[G'(x^*)]^{-1} G'$, together with radius-monotonicity and hierarchy bridges.
* `Papers.arxiv_2203_00240.weakAverageFn`, `Papers.arxiv_2203_00240.varphi`,
  `Papers.arxiv_2203_00240.crossRayIntegral`: weak $\kappa$-average function
  $\kappa_a(P) = P^{1-a} \kappa(P)$, rescaled moment integral $\varphi_{\beta,a}(P)$, and the
  cross-ray double integral $\int_0^1 \int_0^{2(r_x + \tau r_y)} \kappa(u)\,du\,d\tau$.
* `Papers.arxiv_2203_00240.integral_integral_Icc_upper`,
  `Papers.arxiv_2203_00240.integral_integral_Icc_lower`: one-dimensional Fubini identities
  interchanging radial $\tau$-averaging with the inner $u$-integral.
* `Papers.arxiv_2203_00240.lemma_2_1_i_literal`, `Papers.arxiv_2203_00240.lemma_2_1_i_ray`,
  `Papers.arxiv_2203_00240.lemma_2_1_i_crossRay`, `Papers.arxiv_2203_00240.lemma_2_1_ii`:
  integrated remainder bounds under $\kappa$-average and $\kappa_0$-average conditions.
* `Papers.arxiv_2203_00240.lemma_2_2`,
  `Papers.arxiv_2203_00240.crossRayIntegral_le_rpow_mul`: monotonicity of $\varphi_{\beta,a}$
  under monotonicity of $\kappa_a$ and corresponding homogeneity bound for `crossRayIntegral`.
* `Papers.arxiv_2203_00240.isInvertible_and_norm_inverse_comp_le`,
  `Papers.arxiv_2203_00240.sub_inverse_apply_sub_root_eq`,
  `Papers.arxiv_2203_00240.norm_sub_inverse_apply_sub_root_le`: Banach perturbation invertibility
  bound and master Fréchet remainder identity and norm estimate for Newton-type substeps.

## Source correspondence

* Nonlinear equation $G(x) = 0$, classical Newton iteration,
  and three-step Newton–Traub iteration (Eqs. (1.1)–(1.3)) $\leftrightarrow$ `newtonStep`,
  `newtonTraubY`, `newtonTraubZ`, `newtonTraubStep`, `newtonTraubIter`.
* Special and generalized Lipschitz definitions (Definitions 1–4, Eqs. (2.1)–(2.4))
  $\leftrightarrow$ `IsOpLiteralRadiusLipschitz`, `IsOpCenterLipschitz`,
  `IsOpLiteralAverageRadiusLipschitz`, `IsOpAverageCenterLipschitz`, and normalized counterparts
  (`IsCenterLipschitz`, `IsAverageCenterLipschitz`, `IsLiteralAverageRadiusLipschitz`,
  `IsRayAverageLipschitz`, `IsCrossRayAverageLipschitz`, `IsPairwiseLipschitz`).
* Integrated $\kappa$-average bounds (Lemma 2.1, Eqs. (2.5)–(2.8))
  $\leftrightarrow$ `lemma_2_1_i_literal`, `lemma_2_1_i_ray`, `lemma_2_1_i_crossRay`,
  `lemma_2_1_ii`.
* Weak $\kappa$-average monotonicity (Lemma 2.2, Eq. (2.9))
  $\leftrightarrow$ `weakAverageFn`, `varphi`, `lemma_2_2`.

## Formalization Notes

* In `arXiv:2203.00240v1`, equation `(2.3)` and equation `(2.5)` quantify universally over
  independent ball points $x, y \in B(x^*, \delta)$
  and $\tau \in [0, 1]$ with lower integration limit $\tau (\rho(x) + \rho(y))$ and upper limit
  $\rho(x) + \rho(y)$. At $\tau = 1$, that integral vanishes identically for all $x, y$, forcing
  $G'$ to be constant on $B(x^*, \delta)$; moreover, even `(2.1)` with its explicit restriction
  $\tau = 1 \implies x = y$ still forces $G'$ to be constant on $B(x^*, \delta)$ for any $C^1$
  operator by taking $\tau \to 1^-$. Along a single radial ray $y = x$, the natural condition is
  `IsRayAverageLipschitz`; for cross-point substeps comparing $G'(x_t)$ with $G'(y_t^\tau)$ or
  $G'(y_t)$ with $G'(z_t^\tau)$, the triangle inequality $\|x - y^\tau\| \le \rho(x) + \tau
  \rho(y)$ motivates `IsCrossRayAverageLipschitz` and `crossRayIntegral` (automatically satisfied
  by any genuine pairwise Lipschitz operator via
  `IsPairwiseLipschitz.isCrossRayAverageLipschitz`). Both the literal cross-point predicate
  `IsLiteralAverageRadiusLipschitz` and the single-ray / cross-ray predicates
  `IsRayAverageLipschitz` / `IsCrossRayAverageLipschitz` are formalized here so downstream
  modules can prove both repaired convergence theorems and literal implications.
-/

public section

open MeasureTheory Set

namespace Papers.arxiv_2203_00240

/-! ### Radial Geometry & Ray Segments -/

section Geometry

/-- Radial distance $\rho(x) = \|x - x^*\|$ of a point $x$ from a center $x^*$. -/
@[expose] def radialDist {X : Type*} [SeminormedAddCommGroup X] (xStar x : X) : ℝ :=
  ‖x - xStar‖

theorem radialDist_def {X : Type*} [SeminormedAddCommGroup X] (xStar x : X) :
    radialDist xStar x = ‖x - xStar‖ := rfl

theorem radialDist_eq_norm {X : Type*} [SeminormedAddCommGroup X] (xStar x : X) :
    radialDist xStar x = ‖x - xStar‖ := rfl

@[simp, grind =]
theorem radialDist_self {X : Type*} [SeminormedAddCommGroup X] (xStar : X) :
    radialDist xStar xStar = 0 := by simp [radialDist]

theorem radialDist_nonneg {X : Type*} [SeminormedAddCommGroup X] (xStar x : X) :
    0 ≤ radialDist xStar x := norm_nonneg (x - xStar)

theorem radialDist_pos_iff {X : Type*} [NormedAddCommGroup X] {xStar x : X} :
    0 < radialDist xStar x ↔ x ≠ xStar := norm_sub_pos_iff

@[simp, grind =]
theorem radialDist_eq_zero_iff {X : Type*} [NormedAddCommGroup X] {xStar x : X} :
    radialDist xStar x = 0 ↔ x = xStar := norm_sub_eq_zero_iff

theorem mem_ball_iff_radialDist_lt {X : Type*} [SeminormedAddCommGroup X]
    {xStar x : X} {δ : ℝ} :
    x ∈ Metric.ball xStar δ ↔ radialDist xStar x < δ := by
  rw [Metric.mem_ball, dist_eq_norm, radialDist]

/-- Point $y^\tau = x^* + \tau (y - x^*)$ along the radial ray from $x^*$ to $y$. -/
@[expose] def rayPoint {X : Type*} [AddCommGroup X] [Module ℝ X] (xStar y : X) (τ : ℝ) : X :=
  xStar + τ • (y - xStar)

theorem rayPoint_def {X : Type*} [AddCommGroup X] [Module ℝ X] (xStar y : X) (τ : ℝ) :
    rayPoint xStar y τ = xStar + τ • (y - xStar) := rfl

@[simp, grind =]
theorem rayPoint_zero {X : Type*} [AddCommGroup X] [Module ℝ X] (xStar y : X) :
    rayPoint xStar y 0 = xStar := by simp [rayPoint]

@[simp, grind =]
theorem rayPoint_one {X : Type*} [AddCommGroup X] [Module ℝ X] (xStar y : X) :
    rayPoint xStar y 1 = y := by simp [rayPoint]

@[simp, grind =]
theorem rayPoint_self {X : Type*} [AddCommGroup X] [Module ℝ X] (xStar : X) (τ : ℝ) :
    rayPoint xStar xStar τ = xStar := by simp [rayPoint]

theorem rayPoint_sub_center {X : Type*} [AddCommGroup X] [Module ℝ X]
    (xStar y : X) (τ : ℝ) :
    rayPoint xStar y τ - xStar = τ • (y - xStar) :=
  add_sub_cancel_left xStar (τ • (y - xStar))

theorem self_sub_rayPoint {X : Type*} [AddCommGroup X] [Module ℝ X]
    (xStar y : X) (τ : ℝ) :
    y - rayPoint xStar y τ = (1 - τ) • (y - xStar) := by
  rw [rayPoint, sub_add_eq_sub_sub, sub_smul, one_smul]

/-- For $\tau \ge 0$, the radial distance of $y^\tau$ from $x^*$ equals $\tau \rho(y)$. -/
theorem radialDist_rayPoint {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (xStar y : X) {τ : ℝ} (hτ : 0 ≤ τ) :
    radialDist xStar (rayPoint xStar y τ) = τ * radialDist xStar y := by
  rw [radialDist, rayPoint_sub_center, norm_smul, Real.norm_of_nonneg hτ, radialDist]

/-- Triangle-inequality bound $\|x - y^\tau\| \le \rho(x) + \tau \rho(y)$ for $\tau \ge 0$. -/
theorem norm_sub_rayPoint_le {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (xStar x y : X) {τ : ℝ} (hτ : 0 ≤ τ) :
    ‖x - rayPoint xStar y τ‖ ≤ radialDist xStar x + τ * radialDist xStar y := by
  have hsub : x - rayPoint xStar y τ = (x - xStar) - τ • (y - xStar) := by
    rw [rayPoint, sub_add_eq_sub_sub]
  rw [hsub]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg hτ, radialDist, radialDist]

/-- Open balls centered at $x^*$ are star-shaped with respect to $x^*$: for $y \in B(x^*, \delta)$
and $\tau \in [0, 1]$, the ray point $y^\tau$ remains in $B(x^*, \delta)$. -/
theorem rayPoint_mem_ball {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {xStar y : X} {δ τ : ℝ} (hy : y ∈ Metric.ball xStar δ) (hτ₀ : 0 ≤ τ) (hτ₁ : τ ≤ 1) :
    rayPoint xStar y τ ∈ Metric.ball xStar δ := by
  rw [mem_ball_iff_radialDist_lt] at hy ⊢
  rw [radialDist_rayPoint xStar y hτ₀]
  have hry : 0 ≤ radialDist xStar y := radialDist_nonneg xStar y
  nlinarith

end Geometry

/-! ### Classical Newton Step & Three-Step Newton–Traub Iteration -/

section Scheme

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Classical Newton step $x - [G'(x)]^{-1} G(x)$ using `ContinuousLinearMap.inverse` for the
Fréchet derivative $G'(x)$. -/
@[expose] noncomputable def newtonStep (G : X → Y) (x : X) : X :=
  x - (fderiv ℝ G x).inverse (G x)

theorem newtonStep_def (G : X → Y) (x : X) :
    newtonStep G x = x - (fderiv ℝ G x).inverse (G x) := rfl

/-- First substep $y_t = x_t - [G'(x_t)]^{-1} G(x_t)$ of the three-step Newton–Traub method. -/
@[expose] noncomputable def newtonTraubY (G : X → Y) (x : X) : X := newtonStep G x

theorem newtonTraubY_def (G : X → Y) (x : X) :
    newtonTraubY G x = newtonStep G x := rfl

theorem newtonTraubY_eq_sub (G : X → Y) (x : X) :
    newtonTraubY G x = x - (fderiv ℝ G x).inverse (G x) := rfl

/-- Second substep $z_t = y_t - [G'(x_t)]^{-1} G(y_t)$ of the three-step Newton–Traub method,
reusing the inverse Fréchet derivative at $x_t$. -/
@[expose] noncomputable def newtonTraubZ (G : X → Y) (x : X) : X :=
  newtonTraubY G x - (fderiv ℝ G x).inverse (G (newtonTraubY G x))

theorem newtonTraubZ_def (G : X → Y) (x : X) :
    newtonTraubZ G x = newtonTraubY G x - (fderiv ℝ G x).inverse (G (newtonTraubY G x)) := rfl

/-- Complete three-step Newton–Traub map $x_{t+1} = z_t - [G'(y_t)]^{-1} G(z_t)$. -/
@[expose] noncomputable def newtonTraubStep (G : X → Y) (x : X) : X :=
  newtonTraubZ G x - (fderiv ℝ G (newtonTraubY G x)).inverse (G (newtonTraubZ G x))

theorem newtonTraubStep_def (G : X → Y) (x : X) :
    newtonTraubStep G x =
      newtonTraubZ G x - (fderiv ℝ G (newtonTraubY G x)).inverse (G (newtonTraubZ G x)) := rfl

/-- Sequence $x_t$ generated from initial guess $x_0$ by iterating the three-step Newton–Traub
operator $t$ times. -/
@[expose] noncomputable def newtonTraubIter (G : X → Y) (x₀ : X) (t : ℕ) : X :=
  (newtonTraubStep G)^[t] x₀

theorem newtonTraubIter_def (G : X → Y) (x₀ : X) (t : ℕ) :
    newtonTraubIter G x₀ t = (newtonTraubStep G)^[t] x₀ := rfl

@[simp, grind =]
theorem newtonTraubIter_zero (G : X → Y) (x₀ : X) :
    newtonTraubIter G x₀ 0 = x₀ := rfl

@[simp, grind =]
theorem newtonTraubIter_succ (G : X → Y) (x₀ : X) (t : ℕ) :
    newtonTraubIter G x₀ (t + 1) = newtonTraubStep G (newtonTraubIter G x₀ t) :=
  Function.iterate_succ_apply' (newtonTraubStep G) t x₀

/-- Every zero $x^*$ of $G$ is a fixed point of `newtonStep`. -/
theorem newtonStep_of_root {G : X → Y} {xStar : X} (hRoot : G xStar = 0) :
    newtonStep G xStar = xStar := by simp [newtonStep, hRoot]

/-- Every zero $x^*$ of $G$ is a fixed point of `newtonTraubY`. -/
theorem newtonTraubY_of_root {G : X → Y} {xStar : X} (hRoot : G xStar = 0) :
    newtonTraubY G xStar = xStar := by simp [newtonTraubY, newtonStep_of_root hRoot]

/-- Every zero $x^*$ of $G$ is a fixed point of `newtonTraubZ`. -/
theorem newtonTraubZ_of_root {G : X → Y} {xStar : X} (hRoot : G xStar = 0) :
    newtonTraubZ G xStar = xStar := by simp [newtonTraubZ, newtonTraubY_of_root hRoot, hRoot]

/-- Every zero $x^*$ of $G$ is a fixed point of `newtonTraubStep`. -/
theorem newtonTraubStep_of_root {G : X → Y} {xStar : X} (hRoot : G xStar = 0) :
    newtonTraubStep G xStar = xStar := by simp [newtonTraubStep, newtonTraubZ_of_root hRoot, hRoot]

/-- Starting at a zero $x^*$ of $G$ keeps all Newton–Traub iterates at $x^*$. -/
theorem newtonTraubIter_of_root {G : X → Y} {xStar : X} (hRoot : G xStar = 0) (t : ℕ) :
    newtonTraubIter G xStar t = xStar := by
  induction t with
  | zero => rfl
  | succ t ih => rw [newtonTraubIter_succ, ih, newtonTraubStep_of_root hRoot]

/-- If the first substep $y_t$ hits a zero $x^*$ of $G$, then the second substep $z_t$ stays at
$x^*$. -/
theorem newtonTraubZ_eq_of_newtonTraubY_eq_root {G : X → Y} {xStar x : X}
    (hRoot : G xStar = 0) (hY : newtonTraubY G x = xStar) :
    newtonTraubZ G x = xStar := by simp [newtonTraubZ, hY, hRoot]

/-- If the second substep $z_t$ hits a zero $x^*$ of $G$, then the full step $x_{t+1}$ stays at
$x^*$. -/
theorem newtonTraubStep_eq_of_newtonTraubZ_eq_root {G : X → Y} {xStar x : X}
    (hRoot : G xStar = 0) (hZ : newtonTraubZ G x = xStar) :
    newtonTraubStep G x = xStar := by simp [newtonTraubStep, hZ, hRoot]

/-- Once `newtonTraubIter` reaches a zero $x^*$ of $G$ at step $t_0$, all subsequent iterates
$t \ge t_0$ remain equal to $x^*$. -/
theorem newtonTraubIter_eq_root_of_ge {G : X → Y} {xStar x₀ : X} {t₀ t : ℕ}
    (hRoot : G xStar = 0) (ht₀ : newtonTraubIter G x₀ t₀ = xStar) (hle : t₀ ≤ t) :
    newtonTraubIter G x₀ t = xStar := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction k with
  | zero => simpa using ht₀
  | succ k ih =>
    rw [← Nat.add_assoc, newtonTraubIter_succ, ih (Nat.le_add_right t₀ k),
      newtonTraubStep_of_root hRoot]

end Scheme

/-! ### Special & Generalized Lipschitz ($\kappa$-Average) Conditions -/

section LipschitzConditions

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Unnormalized operator-norm radius Lipschitz condition with constant $\kappa$ on
$B(x^*, \delta)$: for all $x, y \in B(x^*, \delta)$ and $\tau \in [0, 1]$ (requiring $x = y$ when
$\tau = 1$), $\|G'(x) - G'(y^\tau)\| \le \kappa (1 - \tau) (\rho(x) + \rho(y))$. -/
@[expose] def IsOpLiteralRadiusLipschitz (G : X → Y) (xStar : X) (δ κ : ℝ) : Prop :=
  ∀ x ∈ Metric.ball xStar δ, ∀ y ∈ Metric.ball xStar δ, ∀ τ ∈ Icc (0 : ℝ) 1,
    (τ = 1 → x = y) →
      ‖fderiv ℝ G x - fderiv ℝ G (rayPoint xStar y τ)‖ ≤
        κ * (1 - τ) * (radialDist xStar x + radialDist xStar y)

theorem isOpLiteralRadiusLipschitz_def (G : X → Y) (xStar : X) (δ κ : ℝ) :
    IsOpLiteralRadiusLipschitz G xStar δ κ =
      ∀ x ∈ Metric.ball xStar δ, ∀ y ∈ Metric.ball xStar δ, ∀ τ ∈ Icc (0 : ℝ) 1,
        (τ = 1 → x = y) →
          ‖fderiv ℝ G x - fderiv ℝ G (rayPoint xStar y τ)‖ ≤
            κ * (1 - τ) * (radialDist xStar x + radialDist xStar y) := rfl

@[simp, grind =]
theorem isOpLiteralRadiusLipschitz_iff {G : X → Y} {xStar : X} {δ κ : ℝ} :
    IsOpLiteralRadiusLipschitz G xStar δ κ ↔
      ∀ x ∈ Metric.ball xStar δ, ∀ y ∈ Metric.ball xStar δ, ∀ τ ∈ Icc (0 : ℝ) 1,
        (τ = 1 → x = y) →
          ‖fderiv ℝ G x - fderiv ℝ G (rayPoint xStar y τ)‖ ≤
            κ * (1 - τ) * (radialDist xStar x + radialDist xStar y) := Iff.rfl

/-- Unnormalized operator-norm center Lipschitz condition with constant $\kappa_0$ on
$B(x^*, \delta)$: $\|G'(x) - G'(x^*)\| \le 2 \kappa_0 \rho(x)$ for all $x \in B(x^*, \delta)$. -/
@[expose] def IsOpCenterLipschitz (G : X → Y) (xStar : X) (δ κ₀ : ℝ) : Prop :=
  ∀ x ∈ Metric.ball xStar δ, ‖fderiv ℝ G x - fderiv ℝ G xStar‖ ≤ 2 * κ₀ * radialDist xStar x

theorem isOpCenterLipschitz_def (G : X → Y) (xStar : X) (δ κ₀ : ℝ) :
    IsOpCenterLipschitz G xStar δ κ₀ =
      ∀ x ∈ Metric.ball xStar δ,
        ‖fderiv ℝ G x - fderiv ℝ G xStar‖ ≤ 2 * κ₀ * radialDist xStar x := rfl

@[simp, grind =]
theorem isOpCenterLipschitz_iff {G : X → Y} {xStar : X} {δ κ₀ : ℝ} :
    IsOpCenterLipschitz G xStar δ κ₀ ↔
      ∀ x ∈ Metric.ball xStar δ,
        ‖fderiv ℝ G x - fderiv ℝ G xStar‖ ≤ 2 * κ₀ * radialDist xStar x := Iff.rfl

/-- Unnormalized operator-norm literal radius $\kappa$-average condition on $B(x^*, \delta)$:
$\|G'(x) - G'(y^\tau)\| \le \int_{\tau(\rho(x)+\rho(y))}^{\rho(x)+\rho(y)} \kappa(u)\,du$ for all
$x, y \in B(x^*, \delta)$ and $\tau \in [0, 1]$. -/
@[expose] def IsOpLiteralAverageRadiusLipschitz (G : X → Y) (xStar : X) (δ : ℝ) (κ : ℝ → ℝ) :
    Prop :=
  ∀ x ∈ Metric.ball xStar δ, ∀ y ∈ Metric.ball xStar δ, ∀ τ ∈ Icc (0 : ℝ) 1,
    ‖fderiv ℝ G x - fderiv ℝ G (rayPoint xStar y τ)‖ ≤
      ∫ u in (τ * (radialDist xStar x + radialDist xStar y))..
        (radialDist xStar x + radialDist xStar y), κ u

theorem isOpLiteralAverageRadiusLipschitz_def (G : X → Y) (xStar : X) (δ : ℝ) (κ : ℝ → ℝ) :
    IsOpLiteralAverageRadiusLipschitz G xStar δ κ =
      ∀ x ∈ Metric.ball xStar δ, ∀ y ∈ Metric.ball xStar δ, ∀ τ ∈ Icc (0 : ℝ) 1,
        ‖fderiv ℝ G x - fderiv ℝ G (rayPoint xStar y τ)‖ ≤
          ∫ u in (τ * (radialDist xStar x + radialDist xStar y))..
            (radialDist xStar x + radialDist xStar y), κ u := rfl

@[simp, grind =]
theorem isOpLiteralAverageRadiusLipschitz_iff {G : X → Y} {xStar : X} {δ : ℝ} {κ : ℝ → ℝ} :
    IsOpLiteralAverageRadiusLipschitz G xStar δ κ ↔
      ∀ x ∈ Metric.ball xStar δ, ∀ y ∈ Metric.ball xStar δ, ∀ τ ∈ Icc (0 : ℝ) 1,
        ‖fderiv ℝ G x - fderiv ℝ G (rayPoint xStar y τ)‖ ≤
          ∫ u in (τ * (radialDist xStar x + radialDist xStar y))..
            (radialDist xStar x + radialDist xStar y), κ u := Iff.rfl

/-- Unnormalized operator-norm center $\kappa_0$-average condition on $B(x^*, \delta)$:
$\|G'(x) - G'(x^*)\| \le \int_0^{2\rho(x)} \kappa_0(u)\,du$ for all $x \in B(x^*, \delta)$. -/
@[expose] def IsOpAverageCenterLipschitz (G : X → Y) (xStar : X) (δ : ℝ) (κ₀ : ℝ → ℝ) : Prop :=
  ∀ x ∈ Metric.ball xStar δ,
    ‖fderiv ℝ G x - fderiv ℝ G xStar‖ ≤ ∫ u in (0 : ℝ)..(2 * radialDist xStar x), κ₀ u

theorem isOpAverageCenterLipschitz_def (G : X → Y) (xStar : X) (δ : ℝ) (κ₀ : ℝ → ℝ) :
    IsOpAverageCenterLipschitz G xStar δ κ₀ =
      ∀ x ∈ Metric.ball xStar δ,
        ‖fderiv ℝ G x - fderiv ℝ G xStar‖ ≤ ∫ u in (0 : ℝ)..(2 * radialDist xStar x), κ₀ u := rfl

@[simp, grind =]
theorem isOpAverageCenterLipschitz_iff {G : X → Y} {xStar : X} {δ : ℝ} {κ₀ : ℝ → ℝ} :
    IsOpAverageCenterLipschitz G xStar δ κ₀ ↔
      ∀ x ∈ Metric.ball xStar δ,
        ‖fderiv ℝ G x - fderiv ℝ G xStar‖ ≤ ∫ u in (0 : ℝ)..(2 * radialDist xStar x), κ₀ u :=
  Iff.rfl

/-- Normalized center Lipschitz condition with constant $\kappa_0$ on $B(x^*, \delta)$:
$\|[G'(x^*)]^{-1} (G'(x) - G'(x^*))\| \le 2 \kappa_0 \rho(x)$ for all $x \in B(x^*, \delta)$. -/
@[expose] def IsCenterLipschitz (G : X → Y) (xStar : X) (δ κ₀ : ℝ) : Prop :=
  ∀ x ∈ Metric.ball xStar δ,
    ‖(fderiv ℝ G xStar).inverse.comp (fderiv ℝ G x - fderiv ℝ G xStar)‖ ≤
      2 * κ₀ * radialDist xStar x

theorem isCenterLipschitz_def (G : X → Y) (xStar : X) (δ κ₀ : ℝ) :
    IsCenterLipschitz G xStar δ κ₀ =
      ∀ x ∈ Metric.ball xStar δ,
        ‖(fderiv ℝ G xStar).inverse.comp (fderiv ℝ G x - fderiv ℝ G xStar)‖ ≤
          2 * κ₀ * radialDist xStar x := rfl

@[simp, grind =]
theorem isCenterLipschitz_iff {G : X → Y} {xStar : X} {δ κ₀ : ℝ} :
    IsCenterLipschitz G xStar δ κ₀ ↔
      ∀ x ∈ Metric.ball xStar δ,
        ‖(fderiv ℝ G xStar).inverse.comp (fderiv ℝ G x - fderiv ℝ G xStar)‖ ≤
          2 * κ₀ * radialDist xStar x := Iff.rfl

/-- Normalized center $\kappa_0$-average condition on $B(x^*, \delta)$:
$\|[G'(x^*)]^{-1} (G'(x) - G'(x^*))\| \le \int_0^{2\rho(x)} \kappa_0(u)\,du$ for all
$x \in B(x^*, \delta)$. -/
@[expose] def IsAverageCenterLipschitz (G : X → Y) (xStar : X) (δ : ℝ) (κ₀ : ℝ → ℝ) : Prop :=
  ∀ x ∈ Metric.ball xStar δ,
    ‖(fderiv ℝ G xStar).inverse.comp (fderiv ℝ G x - fderiv ℝ G xStar)‖ ≤
      ∫ u in (0 : ℝ)..(2 * radialDist xStar x), κ₀ u

theorem isAverageCenterLipschitz_def (G : X → Y) (xStar : X) (δ : ℝ) (κ₀ : ℝ → ℝ) :
    IsAverageCenterLipschitz G xStar δ κ₀ =
      ∀ x ∈ Metric.ball xStar δ,
        ‖(fderiv ℝ G xStar).inverse.comp (fderiv ℝ G x - fderiv ℝ G xStar)‖ ≤
          ∫ u in (0 : ℝ)..(2 * radialDist xStar x), κ₀ u := rfl

@[simp, grind =]
theorem isAverageCenterLipschitz_iff {G : X → Y} {xStar : X} {δ : ℝ} {κ₀ : ℝ → ℝ} :
    IsAverageCenterLipschitz G xStar δ κ₀ ↔
      ∀ x ∈ Metric.ball xStar δ,
        ‖(fderiv ℝ G xStar).inverse.comp (fderiv ℝ G x - fderiv ℝ G xStar)‖ ≤
          ∫ u in (0 : ℝ)..(2 * radialDist xStar x), κ₀ u := Iff.rfl

/-- Normalized literal cross-point radius $\kappa$-average condition on $B(x^*, \delta)$:
$\|[G'(x^*)]^{-1} (G'(x) - G'(y^\tau))\| \le
\int_{\tau(\rho(x)+\rho(y))}^{\rho(x)+\rho(y)} \kappa(u)\,du$ for all $x, y \in B(x^*, \delta)$
and $\tau \in [0, 1]$. -/
@[expose] def IsLiteralAverageRadiusLipschitz (G : X → Y) (xStar : X) (δ : ℝ) (κ : ℝ → ℝ) :
    Prop :=
  ∀ x ∈ Metric.ball xStar δ, ∀ y ∈ Metric.ball xStar δ, ∀ τ ∈ Icc (0 : ℝ) 1,
    ‖(fderiv ℝ G xStar).inverse.comp (fderiv ℝ G x - fderiv ℝ G (rayPoint xStar y τ))‖ ≤
      ∫ u in (τ * (radialDist xStar x + radialDist xStar y))..
        (radialDist xStar x + radialDist xStar y), κ u

theorem isLiteralAverageRadiusLipschitz_def (G : X → Y) (xStar : X) (δ : ℝ) (κ : ℝ → ℝ) :
    IsLiteralAverageRadiusLipschitz G xStar δ κ =
      ∀ x ∈ Metric.ball xStar δ, ∀ y ∈ Metric.ball xStar δ, ∀ τ ∈ Icc (0 : ℝ) 1,
        ‖(fderiv ℝ G xStar).inverse.comp (fderiv ℝ G x - fderiv ℝ G (rayPoint xStar y τ))‖ ≤
          ∫ u in (τ * (radialDist xStar x + radialDist xStar y))..
            (radialDist xStar x + radialDist xStar y), κ u := rfl

@[simp, grind =]
theorem isLiteralAverageRadiusLipschitz_iff {G : X → Y} {xStar : X} {δ : ℝ} {κ : ℝ → ℝ} :
    IsLiteralAverageRadiusLipschitz G xStar δ κ ↔
      ∀ x ∈ Metric.ball xStar δ, ∀ y ∈ Metric.ball xStar δ, ∀ τ ∈ Icc (0 : ℝ) 1,
        ‖(fderiv ℝ G xStar).inverse.comp (fderiv ℝ G x - fderiv ℝ G (rayPoint xStar y τ))‖ ≤
          ∫ u in (τ * (radialDist xStar x + radialDist xStar y))..
            (radialDist xStar x + radialDist xStar y), κ u := Iff.rfl

/-- Normalized single-ray $\kappa$-average condition on $B(x^*, \delta)$:
$\|[G'(x^*)]^{-1} (G'(x) - G'(x^\tau))\| \le \int_{2\tau\rho(x)}^{2\rho(x)} \kappa(u)\,du$ for all
$x \in B(x^*, \delta)$ and $\tau \in [0, 1]$. -/
@[expose] def IsRayAverageLipschitz (G : X → Y) (xStar : X) (δ : ℝ) (κ : ℝ → ℝ) : Prop :=
  ∀ x ∈ Metric.ball xStar δ, ∀ τ ∈ Icc (0 : ℝ) 1,
    ‖(fderiv ℝ G xStar).inverse.comp (fderiv ℝ G x - fderiv ℝ G (rayPoint xStar x τ))‖ ≤
      ∫ u in (2 * τ * radialDist xStar x)..(2 * radialDist xStar x), κ u

theorem isRayAverageLipschitz_def (G : X → Y) (xStar : X) (δ : ℝ) (κ : ℝ → ℝ) :
    IsRayAverageLipschitz G xStar δ κ =
      ∀ x ∈ Metric.ball xStar δ, ∀ τ ∈ Icc (0 : ℝ) 1,
        ‖(fderiv ℝ G xStar).inverse.comp (fderiv ℝ G x - fderiv ℝ G (rayPoint xStar x τ))‖ ≤
          ∫ u in (2 * τ * radialDist xStar x)..(2 * radialDist xStar x), κ u := rfl

@[simp, grind =]
theorem isRayAverageLipschitz_iff {G : X → Y} {xStar : X} {δ : ℝ} {κ : ℝ → ℝ} :
    IsRayAverageLipschitz G xStar δ κ ↔
      ∀ x ∈ Metric.ball xStar δ, ∀ τ ∈ Icc (0 : ℝ) 1,
        ‖(fderiv ℝ G xStar).inverse.comp (fderiv ℝ G x - fderiv ℝ G (rayPoint xStar x τ))‖ ≤
          ∫ u in (2 * τ * radialDist xStar x)..(2 * radialDist xStar x), κ u := Iff.rfl

/-- Normalized cross-ray $\kappa$-average condition on $B(x^*, \delta)$:
$\|[G'(x^*)]^{-1} (G'(x) - G'(y^\tau))\| \le \int_0^{2(\rho(x) + \tau\rho(y))} \kappa(u)\,du$ for
all $x, y \in B(x^*, \delta)$ and $\tau \in [0, 1]$. -/
@[expose] def IsCrossRayAverageLipschitz (G : X → Y) (xStar : X) (δ : ℝ) (κ : ℝ → ℝ) : Prop :=
  ∀ x ∈ Metric.ball xStar δ, ∀ y ∈ Metric.ball xStar δ, ∀ τ ∈ Icc (0 : ℝ) 1,
    ‖(fderiv ℝ G xStar).inverse.comp (fderiv ℝ G x - fderiv ℝ G (rayPoint xStar y τ))‖ ≤
      ∫ u in (0 : ℝ)..(2 * (radialDist xStar x + τ * radialDist xStar y)), κ u

theorem isCrossRayAverageLipschitz_def (G : X → Y) (xStar : X) (δ : ℝ) (κ : ℝ → ℝ) :
    IsCrossRayAverageLipschitz G xStar δ κ =
      ∀ x ∈ Metric.ball xStar δ, ∀ y ∈ Metric.ball xStar δ, ∀ τ ∈ Icc (0 : ℝ) 1,
        ‖(fderiv ℝ G xStar).inverse.comp (fderiv ℝ G x - fderiv ℝ G (rayPoint xStar y τ))‖ ≤
          ∫ u in (0 : ℝ)..(2 * (radialDist xStar x + τ * radialDist xStar y)), κ u := rfl

@[simp, grind =]
theorem isCrossRayAverageLipschitz_iff {G : X → Y} {xStar : X} {δ : ℝ} {κ : ℝ → ℝ} :
    IsCrossRayAverageLipschitz G xStar δ κ ↔
      ∀ x ∈ Metric.ball xStar δ, ∀ y ∈ Metric.ball xStar δ, ∀ τ ∈ Icc (0 : ℝ) 1,
        ‖(fderiv ℝ G xStar).inverse.comp (fderiv ℝ G x - fderiv ℝ G (rayPoint xStar y τ))‖ ≤
          ∫ u in (0 : ℝ)..(2 * (radialDist xStar x + τ * radialDist xStar y)), κ u := Iff.rfl

/-- Standard normalized pairwise Lipschitz condition on $B(x^*, \delta)$ with constant $2\kappa$:
$\|[G'(x^*)]^{-1} (G'(x) - G'(y))\| \le 2 \kappa \|x - y\|$ for all $x, y \in B(x^*, \delta)$. -/
@[expose] def IsPairwiseLipschitz (G : X → Y) (xStar : X) (δ κ : ℝ) : Prop :=
  ∀ x ∈ Metric.ball xStar δ, ∀ y ∈ Metric.ball xStar δ,
    ‖(fderiv ℝ G xStar).inverse.comp (fderiv ℝ G x - fderiv ℝ G y)‖ ≤ 2 * κ * ‖x - y‖

theorem isPairwiseLipschitz_def (G : X → Y) (xStar : X) (δ κ : ℝ) :
    IsPairwiseLipschitz G xStar δ κ =
      ∀ x ∈ Metric.ball xStar δ, ∀ y ∈ Metric.ball xStar δ,
        ‖(fderiv ℝ G xStar).inverse.comp (fderiv ℝ G x - fderiv ℝ G y)‖ ≤ 2 * κ * ‖x - y‖ := rfl

@[simp, grind =]
theorem isPairwiseLipschitz_iff {G : X → Y} {xStar : X} {δ κ : ℝ} :
    IsPairwiseLipschitz G xStar δ κ ↔
      ∀ x ∈ Metric.ball xStar δ, ∀ y ∈ Metric.ball xStar δ,
        ‖(fderiv ℝ G xStar).inverse.comp (fderiv ℝ G x - fderiv ℝ G y)‖ ≤ 2 * κ * ‖x - y‖ :=
  Iff.rfl

/-! ### Monotonicity in Radius & Hierarchy Bridges -/

/-- Radius monotonicity for `IsCenterLipschitz`. -/
theorem IsCenterLipschitz.mono {G : X → Y} {xStar : X} {δ₁ δ₂ κ₀ : ℝ}
    (h : IsCenterLipschitz G xStar δ₂ κ₀) (hδ : δ₁ ≤ δ₂) :
    IsCenterLipschitz G xStar δ₁ κ₀ :=
  fun x hx ↦ h x (Metric.ball_subset_ball hδ hx)

/-- Constant-$\kappa_0$ center Lipschitz implies center $\kappa_0$-average Lipschitz with constant
integrand `fun _ ↦ κ₀`. -/
theorem IsCenterLipschitz.isAverageCenterLipschitz {G : X → Y} {xStar : X} {δ κ₀ : ℝ}
    (h : IsCenterLipschitz G xStar δ κ₀) :
    IsAverageCenterLipschitz G xStar δ (fun _ ↦ κ₀) := by
  intro x hx
  refine (h x hx).trans_eq ?_
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  ring

/-- Radius monotonicity for `IsAverageCenterLipschitz`. -/
theorem IsAverageCenterLipschitz.mono {G : X → Y} {xStar : X} {δ₁ δ₂ : ℝ} {κ₀ : ℝ → ℝ}
    (h : IsAverageCenterLipschitz G xStar δ₂ κ₀) (hδ : δ₁ ≤ δ₂) :
    IsAverageCenterLipschitz G xStar δ₁ κ₀ :=
  fun x hx ↦ h x (Metric.ball_subset_ball hδ hx)

/-- Evaluating `IsAverageCenterLipschitz` at a radial point $x^\tau$ for $\tau \in [0, 1]$ yields
the upper integration limit $2 \tau \rho(x)$. -/
theorem IsAverageCenterLipschitz.rayPoint_bound {G : X → Y} {xStar x : X} {δ τ : ℝ} {κ₀ : ℝ → ℝ}
    (h : IsAverageCenterLipschitz G xStar δ κ₀) (hx : x ∈ Metric.ball xStar δ)
    (hτ : τ ∈ Icc (0 : ℝ) 1) :
    ‖(fderiv ℝ G xStar).inverse.comp (fderiv ℝ G (rayPoint xStar x τ) - fderiv ℝ G xStar)‖ ≤
      ∫ u in (0 : ℝ)..(2 * τ * radialDist xStar x), κ₀ u := by
  have hbound := h (rayPoint xStar x τ) (rayPoint_mem_ball hx hτ.1 hτ.2)
  rwa [radialDist_rayPoint xStar x hτ.1, ← mul_assoc] at hbound

/-- Radius monotonicity for `IsLiteralAverageRadiusLipschitz`. -/
theorem IsLiteralAverageRadiusLipschitz.mono {G : X → Y} {xStar : X} {δ₁ δ₂ : ℝ} {κ : ℝ → ℝ}
    (h : IsLiteralAverageRadiusLipschitz G xStar δ₂ κ) (hδ : δ₁ ≤ δ₂) :
    IsLiteralAverageRadiusLipschitz G xStar δ₁ κ :=
  fun x hx y hy τ hτ ↦ h x (Metric.ball_subset_ball hδ hx) y (Metric.ball_subset_ball hδ hy) τ hτ

/-- Specializing $y = x$ in `IsLiteralAverageRadiusLipschitz` recovers `IsRayAverageLipschitz`. -/
theorem IsLiteralAverageRadiusLipschitz.isRayAverageLipschitz
    {G : X → Y} {xStar : X} {δ : ℝ} {κ : ℝ → ℝ}
    (h : IsLiteralAverageRadiusLipschitz G xStar δ κ) :
    IsRayAverageLipschitz G xStar δ κ := by
  intro x hx τ hτ
  have hxx := h x hx x hx τ hτ
  have h2 : radialDist xStar x + radialDist xStar x = 2 * radialDist xStar x := (two_mul _).symm
  have h2τ : τ * (2 * radialDist xStar x) = 2 * τ * radialDist xStar x := by ring
  rwa [h2, h2τ] at hxx

/-- Radius monotonicity for `IsRayAverageLipschitz`. -/
theorem IsRayAverageLipschitz.mono {G : X → Y} {xStar : X} {δ₁ δ₂ : ℝ} {κ : ℝ → ℝ}
    (h : IsRayAverageLipschitz G xStar δ₂ κ) (hδ : δ₁ ≤ δ₂) :
    IsRayAverageLipschitz G xStar δ₁ κ :=
  fun x hx τ hτ ↦ h x (Metric.ball_subset_ball hδ hx) τ hτ

/-- Radius monotonicity for `IsCrossRayAverageLipschitz`. -/
theorem IsCrossRayAverageLipschitz.mono {G : X → Y} {xStar : X} {δ₁ δ₂ : ℝ} {κ : ℝ → ℝ}
    (h : IsCrossRayAverageLipschitz G xStar δ₂ κ) (hδ : δ₁ ≤ δ₂) :
    IsCrossRayAverageLipschitz G xStar δ₁ κ :=
  fun x hx y hy τ hτ ↦ h x (Metric.ball_subset_ball hδ hx) y (Metric.ball_subset_ball hδ hy) τ hτ

/-- Radius monotonicity for `IsPairwiseLipschitz`. -/
theorem IsPairwiseLipschitz.mono {G : X → Y} {xStar : X} {δ₁ δ₂ κ : ℝ}
    (h : IsPairwiseLipschitz G xStar δ₂ κ) (hδ : δ₁ ≤ δ₂) :
    IsPairwiseLipschitz G xStar δ₁ κ :=
  fun x hx y hy ↦ h x (Metric.ball_subset_ball hδ hx) y (Metric.ball_subset_ball hδ hy)

/-- Pairwise Lipschitz on $B(x^*, \delta)$ with $\delta > 0$ implies center Lipschitz with the same
constant. -/
theorem IsPairwiseLipschitz.isCenterLipschitz {G : X → Y} {xStar : X} {δ κ : ℝ}
    (h : IsPairwiseLipschitz G xStar δ κ) (hδ : 0 < δ) :
    IsCenterLipschitz G xStar δ κ :=
  fun x hx ↦ h x hx xStar (Metric.mem_ball_self hδ)

/-- Pairwise Lipschitz with constant $2\kappa$ implies single-ray average Lipschitz with constant
function `fun _ ↦ κ`. -/
theorem IsPairwiseLipschitz.isRayAverageLipschitz {G : X → Y} {xStar : X} {δ κ : ℝ}
    (h : IsPairwiseLipschitz G xStar δ κ) :
    IsRayAverageLipschitz G xStar δ (fun _ ↦ κ) := by
  intro x hx τ hτ
  refine (h x hx (rayPoint xStar x τ) (rayPoint_mem_ball hx hτ.1 hτ.2)).trans_eq ?_
  rw [self_sub_rayPoint, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hτ.2), ← radialDist_def,
    intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- Pairwise Lipschitz with constant $2\kappa \ge 0$ implies cross-ray average Lipschitz with
constant function `fun _ ↦ κ`. -/
theorem IsPairwiseLipschitz.isCrossRayAverageLipschitz {G : X → Y} {xStar : X} {δ κ : ℝ}
    (h : IsPairwiseLipschitz G xStar δ κ) (hκ : 0 ≤ κ) :
    IsCrossRayAverageLipschitz G xStar δ (fun _ ↦ κ) := by
  intro x hx y hy τ hτ
  calc
    ‖(fderiv ℝ G xStar).inverse.comp (fderiv ℝ G x - fderiv ℝ G (rayPoint xStar y τ))‖
      ≤ 2 * κ * ‖x - rayPoint xStar y τ‖ := h x hx _ (rayPoint_mem_ball hy hτ.1 hτ.2)
    _ ≤ 2 * κ * (radialDist xStar x + τ * radialDist xStar y) :=
      mul_le_mul_of_nonneg_left (norm_sub_rayPoint_le xStar x y hτ.1) (by positivity)
    _ = ∫ u in (0 : ℝ)..(2 * (radialDist xStar x + τ * radialDist xStar y)), κ := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring

end LipschitzConditions

/-! ### Weak-Average Functions, Moment Rescaling & Cross-Ray Integrals -/

section WeakAverageDefs

/-- Weak $\kappa$-average auxiliary function $\kappa_a(P) = P^{1-a} \kappa(P)$. -/
@[expose] noncomputable def weakAverageFn (a : ℝ) (κ : ℝ → ℝ) (P : ℝ) : ℝ :=
  P ^ (1 - a) * κ P

theorem weakAverageFn_def (a : ℝ) (κ : ℝ → ℝ) (P : ℝ) :
    weakAverageFn a κ P = P ^ (1 - a) * κ P := rfl

/-- Rescaled moment integral $\varphi_{\beta,a}(P) = P^{-(a+\beta)} \int_0^P u^\beta \kappa(u)\,du$
associated with a $\kappa$-average function. -/
@[expose] noncomputable def varphi (β a : ℝ) (κ : ℝ → ℝ) (P : ℝ) : ℝ :=
  (1 / P ^ (a + β)) * ∫ u in (0 : ℝ)..P, u ^ β * κ u

theorem varphi_def (β a : ℝ) (κ : ℝ → ℝ) (P : ℝ) :
    varphi β a κ P = (1 / P ^ (a + β)) * ∫ u in (0 : ℝ)..P, u ^ β * κ u := rfl

/-- Clearing the prefactor $P^{a+\beta}$ in `varphi` for $P > 0$. -/
theorem varphi_mul_rpow (β a : ℝ) (κ : ℝ → ℝ) {P : ℝ} (hP : 0 < P) :
    P ^ (a + β) * varphi β a κ P = ∫ u in (0 : ℝ)..P, u ^ β * κ u := by
  rw [varphi_def, ← mul_assoc, mul_one_div_cancel (Real.rpow_pos_of_pos hP (a + β)).ne', one_mul]

/-- Averaged cross-ray double integral $\int_0^1 \int_0^{2(r_x + \tau r_y)} \kappa(u)\,du\,d\tau$
appearing in the substep remainder bounds under `IsCrossRayAverageLipschitz`. -/
@[expose] noncomputable def crossRayIntegral (κ : ℝ → ℝ) (rx ry : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..1, ∫ u in (0 : ℝ)..(2 * (rx + τ * ry)), κ u

theorem crossRayIntegral_def (κ : ℝ → ℝ) (rx ry : ℝ) :
    crossRayIntegral κ rx ry = ∫ τ in (0 : ℝ)..1, ∫ u in (0 : ℝ)..(2 * (rx + τ * ry)), κ u := rfl

@[simp, grind =]
theorem crossRayIntegral_zero_zero (κ : ℝ → ℝ) :
    crossRayIntegral κ 0 0 = 0 := by simp [crossRayIntegral]

/-- Closed form of `crossRayIntegral` for a constant integrand $\kappa(u) = c$:
$\int_0^1 \int_0^{2(r_x + \tau r_y)} c\,du\,d\tau = c (2 r_x + r_y)$. -/
@[simp]
theorem crossRayIntegral_const (c rx ry : ℝ) :
    crossRayIntegral (fun _ ↦ c) rx ry = c * (2 * rx + ry) := by
  rw [crossRayIntegral_def]
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  let F : ℝ → ℝ := fun τ ↦ 2 * rx * c * τ + ry * c * τ ^ 2
  have hderiv : ∀ τ ∈ uIcc (0 : ℝ) 1, HasDerivAt F ((2 * (rx + τ * ry)) * c) τ := by
    intro τ _
    have h1 := (hasDerivAt_id τ).const_mul (2 * rx * c)
    have h2 := (hasDerivAt_pow 2 τ).const_mul (ry * c)
    convert h1.add h2 using 1
    · ext y; simp [F]
    · push_cast; ring
  have hint : IntervalIntegrable (fun τ ↦ (2 * (rx + τ * ry)) * c) volume 0 1 :=
    (by fun_prop : Continuous fun τ : ℝ ↦ (2 * (rx + τ * ry)) * c).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [F]; ring

/-- Nonnegativity of `crossRayIntegral` when $r_x, r_y \ge 0$ and $\kappa \ge 0$ on
$[0, 2(r_x + r_y)]$. -/
theorem crossRayIntegral_nonneg {κ : ℝ → ℝ} {rx ry : ℝ}
    (hrx : 0 ≤ rx) (hry : 0 ≤ ry)
    (hNonneg : ∀ u ∈ Icc 0 (2 * (rx + ry)), 0 ≤ κ u) :
    0 ≤ crossRayIntegral κ rx ry := by
  rw [crossRayIntegral_def]
  refine intervalIntegral.integral_nonneg zero_le_one fun τ hτ ↦ ?_
  have h0 : 0 ≤ 2 * (rx + τ * ry) := by have := mul_nonneg hτ.1 hry; linarith
  have hle : 2 * (rx + τ * ry) ≤ 2 * (rx + ry) := by nlinarith [hτ.2]
  exact intervalIntegral.integral_nonneg h0 fun u hu ↦ hNonneg u ⟨hu.1, hu.2.trans hle⟩

private lemma intervalIntegrable_primitive_linear {κ : ℝ → ℝ} {R a b : ℝ}
    (hR : 0 ≤ R) (hInt : IntervalIntegrable κ volume 0 R)
    (ha₀ : 0 ≤ a) (hab₀ : 0 ≤ a + b) (haR : a ≤ R) (habR : a + b ≤ R) :
    IntervalIntegrable (fun τ : ℝ ↦ ∫ u in (0 : ℝ)..(a + b * τ), κ u) volume 0 1 := by
  have hprim : ContinuousOn (fun x ↦ ∫ u in (0 : ℝ)..x, κ u) (Icc 0 R) := by
    simpa [uIcc_of_le hR] using
      intervalIntegral.continuousOn_primitive_interval' hInt left_mem_uIcc
  have hlin : ContinuousOn (fun τ : ℝ ↦ a + b * τ) (Icc 0 1) :=
    (by fun_prop : Continuous fun τ : ℝ ↦ a + b * τ).continuousOn
  have hmaps : MapsTo (fun τ : ℝ ↦ a + b * τ) (Icc 0 1) (Icc 0 R) :=
    fun τ hτ ↦ ⟨by nlinarith [hτ.1, hτ.2], by nlinarith [hτ.1, hτ.2]⟩
  exact (hprim.comp hlin hmaps).intervalIntegrable_of_Icc zero_le_one

private lemma intervalIntegrable_crossRay_inner {κ : ℝ → ℝ} {R rx ry : ℝ}
    (hInt : IntervalIntegrable κ volume 0 R)
    (hrx : 0 ≤ rx) (hry : 0 ≤ ry) (hBound : 2 * (rx + ry) ≤ R) :
    IntervalIntegrable (fun τ : ℝ ↦ ∫ u in (0 : ℝ)..(2 * (rx + τ * ry)), κ u) volume 0 1 := by
  have heq : (fun τ : ℝ ↦ ∫ u in (0 : ℝ)..(2 * (rx + τ * ry)), κ u) =
      fun τ : ℝ ↦ ∫ u in (0 : ℝ)..(2 * rx + (2 * ry) * τ), κ u := by ext τ; congr 1; ring
  rw [heq]
  exact intervalIntegrable_primitive_linear (by linarith) hInt (by linarith) (by linarith)
    (by linarith) (by linarith)

private lemma intervalIntegrable_primitive_upper {κ : ℝ → ℝ} {S : ℝ}
    (hS : 0 ≤ S) (hInt : IntervalIntegrable κ volume 0 S) :
    IntervalIntegrable (fun τ : ℝ ↦ ∫ u in (τ * S)..S, κ u) volume 0 1 := by
  have hprim : ContinuousOn (fun t ↦ ∫ u in S..t, κ u) (Icc 0 S) := by
    simpa [uIcc_of_le hS] using
      intervalIntegral.continuousOn_primitive_interval' hInt right_mem_uIcc
  have hlin : ContinuousOn (fun τ : ℝ ↦ τ * S) (Icc 0 1) :=
    (by fun_prop : Continuous fun τ : ℝ ↦ τ * S).continuousOn
  have hmaps : MapsTo (fun τ : ℝ ↦ τ * S) (Icc 0 1) (Icc 0 S) :=
    fun τ hτ ↦ ⟨by nlinarith [hτ.1], by nlinarith [hτ.2]⟩
  have hneg : IntervalIntegrable (fun τ : ℝ ↦ -∫ u in S..(τ * S), κ u) volume 0 1 :=
    (hprim.comp hlin hmaps).neg.intervalIntegrable_of_Icc zero_le_one
  exact hneg.congr fun τ _ ↦ by rw [intervalIntegral.integral_symm, neg_neg]

/-- Monotonicity of `crossRayIntegral` in both radial arguments when $\kappa \ge 0$ is interval
integrable on $[0, R]$. -/
theorem crossRayIntegral_mono {κ : ℝ → ℝ} {rx₁ rx₂ ry₁ ry₂ R : ℝ}
    (hrx₀ : 0 ≤ rx₁) (hrx : rx₁ ≤ rx₂) (hry₀ : 0 ≤ ry₁) (hry : ry₁ ≤ ry₂)
    (hR : 2 * (rx₂ + ry₂) ≤ R) (hNonneg : ∀ u ∈ Icc 0 R, 0 ≤ κ u)
    (hInt : IntervalIntegrable κ volume 0 R) :
    crossRayIntegral κ rx₁ ry₁ ≤ crossRayIntegral κ rx₂ ry₂ := by
  have hR₀ : 0 ≤ R := by linarith
  have hInt₁ := intervalIntegrable_crossRay_inner hInt hrx₀ hry₀ (by linarith)
  have hInt₂ := intervalIntegrable_crossRay_inner hInt (hrx₀.trans hrx) (hry₀.trans hry) hR
  rw [crossRayIntegral_def, crossRayIntegral_def]
  refine intervalIntegral.integral_mono_on zero_le_one hInt₁ hInt₂ fun τ hτ ↦ ?_
  have h₁ : 0 ≤ 2 * (rx₁ + τ * ry₁) := by nlinarith [hτ.1]
  have h₁₂ : 2 * (rx₁ + τ * ry₁) ≤ 2 * (rx₂ + τ * ry₂) := by nlinarith [hτ.1]
  have h₂R : 2 * (rx₂ + τ * ry₂) ≤ R := by nlinarith [hτ.2]
  have hIntSub : IntervalIntegrable κ volume 0 (2 * (rx₂ + τ * ry₂)) :=
    hInt.mono_set (by
      rw [uIcc_of_le (h₁.trans h₁₂), uIcc_of_le hR₀]
      exact Icc_subset_Icc_right h₂R)
  have hae : 0 ≤ᵐ[volume.restrict (Ioc 0 (2 * (rx₂ + τ * ry₂)))] κ := by
    change ∀ᵐ u ∂volume.restrict (Ioc 0 (2 * (rx₂ + τ * ry₂))), 0 ≤ κ u
    rw [ae_restrict_iff' measurableSet_Ioc]
    exact Filter.Eventually.of_forall fun u hu ↦ hNonneg u ⟨hu.1.le, hu.2.trans h₂R⟩
  exact intervalIntegral.integral_mono_interval le_rfl h₁ h₁₂ hae hIntSub

end WeakAverageDefs

/-! ### One-Dimensional Fubini Helpers & Integrated $\kappa$-Average Lemmas -/

section Lemma21

/-- Fubini identity on the upper triangle $\{(\tau, u) \in (0, 1] \times (0, S] : \tau S < u\}$:
$\int_0^1 \int_{\tau S}^S \kappa(u)\,du\,d\tau = \int_0^S \kappa(u) \frac{u}{S}\,du$ for $S \ge 0$
and $\kappa$ interval integrable on $[0, S]$. -/
theorem integral_integral_Icc_upper {κ : ℝ → ℝ} {S : ℝ}
    (hS : 0 ≤ S) (hInt : IntervalIntegrable κ volume 0 S) :
    (∫ τ in (0 : ℝ)..1, ∫ u in (τ * S)..S, κ u) = ∫ u in (0 : ℝ)..S, κ u * (u / S) := by
  rcases hS.eq_or_lt with rfl | hS_pos
  · simp
  · let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
    let ν : Measure ℝ := volume.restrict (Ioc (0 : ℝ) S)
    let U : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 * S < p.2}
    have hU : MeasurableSet U := (isOpen_lt (by fun_prop) (by fun_prop)).measurableSet
    let f : ℝ → ℝ → ℝ := fun τ u ↦ U.indicator (fun p : ℝ × ℝ ↦ κ p.2) (τ, u)
    have h1 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) μ := by
      change IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioc 0 1) volume; simp
    have hf_int : Integrable (Function.uncurry f) (μ.prod ν) :=
      (by simpa [one_mul] using h1.mul_prod hInt.1 : Integrable _ _).indicator hU
    have hswap := MeasureTheory.integral_integral_swap hf_int
    have hLHS : (∫ τ, ∫ u, f τ u ∂ν ∂μ) = ∫ τ in (0 : ℝ)..1, ∫ u in (τ * S)..S, κ u := by
      rw [intervalIntegral.integral_of_le zero_le_one]
      refine setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ ?_
      have hτS_le : τ * S ≤ S := by nlinarith [hτ.2]
      have hτS_nonneg : 0 ≤ τ * S := mul_nonneg hτ.1.le hS_pos.le
      have hind : (fun u ↦ f τ u) = (Ioi (τ * S)).indicator κ := by
        ext u; simp [f, U, Set.indicator]
      have hinter : Ioc 0 S ∩ Ioi (τ * S) = Ioc (τ * S) S := by
        ext u; simp only [mem_inter_iff, mem_Ioc, mem_Ioi]
        exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨lt_of_le_of_lt hτS_nonneg h.1, h.2⟩, h.1⟩⟩
      rw [hind, setIntegral_indicator measurableSet_Ioi, hinter,
        ← intervalIntegral.integral_of_le hτS_le]
    have hRHS : (∫ u, ∫ τ, f τ u ∂μ ∂ν) = ∫ u in (0 : ℝ)..S, κ u * (u / S) := by
      rw [intervalIntegral.integral_of_le hS]
      refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
      have huS_pos : 0 < u / S := div_pos hu.1 hS_pos
      have huS_le : u / S ≤ 1 := (div_le_one hS_pos).mpr hu.2
      have hind : (fun τ ↦ f τ u) = (Iio (u / S)).indicator (fun _ ↦ κ u) := by
        ext τ; simp [f, U, Set.indicator, lt_div_iff₀ hS_pos]
      have hinter : Ioc (0 : ℝ) 1 ∩ Iio (u / S) = Ioo 0 (u / S) := by
        ext τ; simp only [mem_inter_iff, mem_Ioc, mem_Iio, mem_Ioo]
        exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.le.trans huS_le⟩, h.2⟩⟩
      rw [hind, setIntegral_indicator measurableSet_Iio, hinter, setIntegral_const,
        Real.volume_real_Ioo_of_le huS_pos.le, sub_zero, smul_eq_mul, mul_comm]
    rw [← hLHS, ← hRHS, hswap]

/-- Fubini identity on the lower triangle $\{(\tau, u) \in (0, 1] \times (0, 2R] : u \le 2\tau R\}$:
$\int_0^1 \left(\int_0^{2\tau R} \kappa_0(u)\,du\right) R\,d\tau =
\int_0^{2R} \kappa_0(u) \left(R - \frac{u}{2}\right)\,du$ for $R \ge 0$ and $\kappa_0$ interval
integrable on $[0, 2R]$. -/
theorem integral_integral_Icc_lower {κ₀ : ℝ → ℝ} {R : ℝ}
    (hR : 0 ≤ R) (hInt : IntervalIntegrable κ₀ volume 0 (2 * R)) :
    (∫ τ in (0 : ℝ)..1, (∫ u in (0 : ℝ)..(2 * τ * R), κ₀ u) * R) =
      ∫ u in (0 : ℝ)..(2 * R), κ₀ u * (R - u / 2) := by
  rcases hR.eq_or_lt with rfl | hR_pos
  · simp
  · have h2R_pos : 0 < 2 * R := by positivity
    let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
    let ν : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (2 * R))
    let U : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ≤ 2 * p.1 * R}
    have hU : MeasurableSet U := (isClosed_le (by fun_prop) (by fun_prop)).measurableSet
    let f : ℝ → ℝ → ℝ := fun τ u ↦ U.indicator (fun p : ℝ × ℝ ↦ κ₀ p.2 * R) (τ, u)
    have h1 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) μ := by
      change IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioc 0 1) volume; simp
    have hf_int : Integrable (Function.uncurry f) (μ.prod ν) :=
      (by simpa [one_mul] using h1.mul_prod (hInt.1.mul_const R) : Integrable _ _).indicator hU
    have hswap := MeasureTheory.integral_integral_swap hf_int
    have hLHS : (∫ τ, ∫ u, f τ u ∂ν ∂μ) =
        ∫ τ in (0 : ℝ)..1, (∫ u in (0 : ℝ)..(2 * τ * R), κ₀ u) * R := by
      rw [intervalIntegral.integral_of_le zero_le_one]
      refine setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ ?_
      have hτR_nonneg : 0 ≤ 2 * τ * R := by nlinarith [hτ.1]
      have hτR_le : 2 * τ * R ≤ 2 * R := by nlinarith [hτ.2]
      have hind : (fun u ↦ f τ u) = (Iic (2 * τ * R)).indicator (fun u ↦ κ₀ u * R) := by
        ext u; simp [f, U, Set.indicator]
      have hinter : Ioc 0 (2 * R) ∩ Iic (2 * τ * R) = Ioc 0 (2 * τ * R) := by
        ext u; simp only [mem_inter_iff, mem_Ioc, mem_Iic]
        exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.trans hτR_le⟩, h.2⟩⟩
      rw [hind, setIntegral_indicator measurableSet_Iic, hinter,
        ← intervalIntegral.integral_of_le hτR_nonneg, intervalIntegral.integral_mul_const]
    have hRHS : (∫ u, ∫ τ, f τ u ∂μ ∂ν) =
        ∫ u in (0 : ℝ)..(2 * R), κ₀ u * (R - u / 2) := by
      rw [intervalIntegral.integral_of_le h2R_pos.le]
      refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
      have huR_pos : 0 < u / (2 * R) := div_pos hu.1 h2R_pos
      have huR_le : u / (2 * R) ≤ 1 := (div_le_one h2R_pos).mpr hu.2
      have hiff : ∀ τ : ℝ, u ≤ 2 * τ * R ↔ u / (2 * R) ≤ τ := fun τ ↦ by
        rw [div_le_iff₀ h2R_pos]; constructor <;> intro h <;> linarith
      have hind : (fun τ ↦ f τ u) = (Ici (u / (2 * R))).indicator (fun _ ↦ κ₀ u * R) := by
        ext τ; simp [f, U, Set.indicator, hiff]
      have hinter : Ioc (0 : ℝ) 1 ∩ Ici (u / (2 * R)) = Icc (u / (2 * R)) 1 := by
        ext τ; simp only [mem_inter_iff, mem_Ioc, mem_Ici, mem_Icc]
        exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨lt_of_lt_of_le huR_pos h.1, h.2⟩, h.1⟩⟩
      rw [hind, setIntegral_indicator measurableSet_Ici, hinter, setIntegral_const,
        Real.volume_real_Icc_of_le huR_le, smul_eq_mul]
      field_simp [hR_pos.ne']
    rw [← hLHS, ← hRHS, hswap]

/-- Comparison between the single-ray average $\frac{1}{2r} \int_0^{2r} \kappa(u) u\,du$ and
`crossRayIntegral κ r r` for $r > 0$ and $\kappa \ge 0$ interval integrable on $[0, 4r]$. -/
theorem single_ray_le_crossRayIntegral {κ : ℝ → ℝ} {r : ℝ}
    (hr : 0 < r) (hNonneg : ∀ u ∈ Icc 0 (4 * r), 0 ≤ κ u)
    (hInt : IntervalIntegrable κ volume 0 (4 * r)) :
    (∫ u in (0 : ℝ)..(2 * r), κ u * u) / (2 * r) ≤ crossRayIntegral κ r r := by
  have h2r_pos : 0 < 2 * r := by positivity
  have h4r_nonneg : 0 ≤ 4 * r := by positivity
  have hInt2r : IntervalIntegrable κ volume 0 (2 * r) :=
    hInt.mono_set (by
      rw [uIcc_of_le h2r_pos.le, uIcc_of_le h4r_nonneg]; exact Icc_subset_Icc_right (by linarith))
  have hLHS_eq : (∫ u in (0 : ℝ)..(2 * r), κ u * u) / (2 * r) =
      ∫ τ in (0 : ℝ)..1, ∫ u in (τ * (2 * r))..(2 * r), κ u := by
    rw [integral_integral_Icc_upper h2r_pos.le hInt2r, ← intervalIntegral.integral_div]
    exact intervalIntegral.integral_congr fun u _ ↦ by ring
  rw [hLHS_eq, crossRayIntegral_def]
  have hIntL := intervalIntegrable_primitive_upper h2r_pos.le hInt2r
  have hIntR := intervalIntegrable_crossRay_inner hInt hr.le hr.le (by linarith)
  refine intervalIntegral.integral_mono_on zero_le_one hIntL hIntR fun τ hτ ↦ ?_
  have hc : 0 ≤ τ * (2 * r) := by nlinarith [hτ.1]
  have hab : τ * (2 * r) ≤ 2 * r := by nlinarith [hτ.2]
  have hbd : 2 * r ≤ 2 * (r + τ * r) := by nlinarith [hτ.1]
  have hd4 : 2 * (r + τ * r) ≤ 4 * r := by nlinarith [hτ.2]
  have hIntSub : IntervalIntegrable κ volume 0 (2 * (r + τ * r)) :=
    hInt.mono_set (by
      rw [uIcc_of_le (h2r_pos.le.trans hbd), uIcc_of_le h4r_nonneg]
      exact Icc_subset_Icc_right hd4)
  have hae : 0 ≤ᵐ[volume.restrict (Ioc 0 (2 * (r + τ * r)))] κ := by
    change ∀ᵐ u ∂volume.restrict (Ioc 0 (2 * (r + τ * r))), 0 ≤ κ u
    rw [ae_restrict_iff' measurableSet_Ioc]
    exact Filter.Eventually.of_forall fun u hu ↦ hNonneg u ⟨hu.1.le, hu.2.trans hd4⟩
  exact intervalIntegral.integral_mono_interval hc hab hbd hae hIntSub

private lemma continuousOn_comp_sub_ray {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {G : X → Y} {xStar y : X} {δ : ℝ} (x : X)
    (hCont : ContinuousOn (fderiv ℝ G) (Metric.ball xStar δ))
    (hy : y ∈ Metric.ball xStar δ) :
    ContinuousOn
      (fun τ : ℝ ↦
        (fderiv ℝ G xStar).inverse.comp (fderiv ℝ G x - fderiv ℝ G (rayPoint xStar y τ)))
      (Icc 0 1) := by
  have hray : ContinuousOn (fun τ : ℝ ↦ rayPoint xStar y τ) (Icc 0 1) :=
    (by fun_prop : Continuous fun τ : ℝ ↦ xStar + τ • (y - xStar)).continuousOn
  have hmaps : MapsTo (fun τ : ℝ ↦ rayPoint xStar y τ) (Icc 0 1) (Metric.ball xStar δ) :=
    fun τ hτ ↦ rayPoint_mem_ball hy hτ.1 hτ.2
  exact continuousOn_const.clm_comp (continuousOn_const.sub (hCont.comp hray hmaps))

private lemma intervalIntegrable_norm_comp_sub_ray {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {G : X → Y} {xStar y : X} {δ : ℝ} (x : X)
    (hCont : ContinuousOn (fderiv ℝ G) (Metric.ball xStar δ))
    (hy : y ∈ Metric.ball xStar δ) (c : ℝ) :
    IntervalIntegrable
      (fun τ : ℝ ↦
        ‖(fderiv ℝ G xStar).inverse.comp
          (fderiv ℝ G x - fderiv ℝ G (rayPoint xStar y τ))‖ * c) volume 0 1 :=
  ((continuousOn_comp_sub_ray x hCont hy).norm.mul continuousOn_const).intervalIntegrable_of_Icc
    zero_le_one

/-- Integrated remainder bound under the literal cross-point $\kappa$-average condition:
for $x, y \in B(x^*, \delta)$ and $\kappa$ interval integrable on $[0, \rho(x) + \rho(y)]$,
$\int_0^1 \|[G'(x^*)]^{-1}(G'(x) - G'(y^\tau))\| \rho(y)\,d\tau \le
\int_0^{\rho(x)+\rho(y)} \kappa(u) \frac{u}{\rho(x)+\rho(y)} \rho(y)\,du$. -/
theorem lemma_2_1_i_literal {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {G : X → Y} {xStar x y : X} {δ : ℝ} {κ : ℝ → ℝ}
    (hCont : ContinuousOn (fderiv ℝ G) (Metric.ball xStar δ))
    (hLip : IsLiteralAverageRadiusLipschitz G xStar δ κ)
    (hx : x ∈ Metric.ball xStar δ) (hy : y ∈ Metric.ball xStar δ)
    (hInt : IntervalIntegrable κ volume 0 (radialDist xStar x + radialDist xStar y)) :
    (∫ τ in (0 : ℝ)..1,
      ‖(fderiv ℝ G xStar).inverse.comp
        (fderiv ℝ G x - fderiv ℝ G (rayPoint xStar y τ))‖ * radialDist xStar y) ≤
      ∫ u in (0 : ℝ)..(radialDist xStar x + radialDist xStar y),
        κ u * (u / (radialDist xStar x + radialDist xStar y)) * radialDist xStar y := by
  let S := radialDist xStar x + radialDist xStar y
  have hS : 0 ≤ S := add_nonneg (radialDist_nonneg xStar x) (radialDist_nonneg xStar y)
  have hIntL := intervalIntegrable_norm_comp_sub_ray x hCont hy (radialDist xStar y)
  have hIntR := (intervalIntegrable_primitive_upper hS hInt).mul_const (radialDist xStar y)
  calc
    (∫ τ in (0 : ℝ)..1,
        ‖(fderiv ℝ G xStar).inverse.comp
          (fderiv ℝ G x - fderiv ℝ G (rayPoint xStar y τ))‖ * radialDist xStar y)
      ≤ ∫ τ in (0 : ℝ)..1, (∫ u in (τ * S)..S, κ u) * radialDist xStar y :=
      intervalIntegral.integral_mono_on zero_le_one hIntL hIntR fun τ hτ ↦
        mul_le_mul_of_nonneg_right (hLip x hx y hy τ hτ) (radialDist_nonneg xStar y)
    _ = (∫ τ in (0 : ℝ)..1, ∫ u in (τ * S)..S, κ u) * radialDist xStar y :=
      intervalIntegral.integral_mul_const _ _
    _ = (∫ u in (0 : ℝ)..S, κ u * (u / S)) * radialDist xStar y := by
      rw [integral_integral_Icc_upper hS hInt]
    _ = ∫ u in (0 : ℝ)..S, κ u * (u / S) * radialDist xStar y :=
      (intervalIntegral.integral_mul_const _ _).symm

/-- Corollary of `lemma_2_1_i_literal` when $\kappa$ is non-decreasing on
$[0, \rho(x) + \rho(y)]$. -/
theorem lemma_2_1_i_literal_of_monotoneOn {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {G : X → Y} {xStar x y : X} {δ : ℝ} {κ : ℝ → ℝ}
    (hCont : ContinuousOn (fderiv ℝ G) (Metric.ball xStar δ))
    (hLip : IsLiteralAverageRadiusLipschitz G xStar δ κ)
    (hx : x ∈ Metric.ball xStar δ) (hy : y ∈ Metric.ball xStar δ)
    (hMono : MonotoneOn κ (Icc 0 (radialDist xStar x + radialDist xStar y))) :
    (∫ τ in (0 : ℝ)..1,
      ‖(fderiv ℝ G xStar).inverse.comp
        (fderiv ℝ G x - fderiv ℝ G (rayPoint xStar y τ))‖ * radialDist xStar y) ≤
      ∫ u in (0 : ℝ)..(radialDist xStar x + radialDist xStar y),
        κ u * (u / (radialDist xStar x + radialDist xStar y)) * radialDist xStar y := by
  have hS : 0 ≤ radialDist xStar x + radialDist xStar y :=
    add_nonneg (radialDist_nonneg xStar x) (radialDist_nonneg xStar y)
  exact lemma_2_1_i_literal hCont hLip hx hy (uIcc_of_le hS ▸ hMono).intervalIntegrable

/-- Integrated single-ray remainder bound under `IsRayAverageLipschitz`:
$\int_0^1 \|[G'(x^*)]^{-1}(G'(x) - G'(x^\tau))\| \rho(x)\,d\tau \le
\frac{1}{2} \int_0^{2\rho(x)} \kappa(u) u\,du$. -/
theorem lemma_2_1_i_ray {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {G : X → Y} {xStar x : X} {δ : ℝ} {κ : ℝ → ℝ}
    (hCont : ContinuousOn (fderiv ℝ G) (Metric.ball xStar δ))
    (hLip : IsRayAverageLipschitz G xStar δ κ)
    (hx : x ∈ Metric.ball xStar δ)
    (hInt : IntervalIntegrable κ volume 0 (2 * radialDist xStar x)) :
    (∫ τ in (0 : ℝ)..1,
      ‖(fderiv ℝ G xStar).inverse.comp
        (fderiv ℝ G x - fderiv ℝ G (rayPoint xStar x τ))‖ * radialDist xStar x) ≤
      (∫ u in (0 : ℝ)..(2 * radialDist xStar x), κ u * u) / 2 := by
  have hr_nonneg : 0 ≤ radialDist xStar x := radialDist_nonneg xStar x
  set r := radialDist xStar x
  rcases hr_nonneg.eq_or_lt with hr0 | hr_pos
  · rw [← hr0]; simp
  · have h2r : 0 ≤ 2 * r := by positivity
    have hIntL := intervalIntegrable_norm_comp_sub_ray x hCont hx r
    have hIntR := (intervalIntegrable_primitive_upper h2r hInt).mul_const r
    calc
      (∫ τ in (0 : ℝ)..1,
          ‖(fderiv ℝ G xStar).inverse.comp
            (fderiv ℝ G x - fderiv ℝ G (rayPoint xStar x τ))‖ * r)
        ≤ ∫ τ in (0 : ℝ)..1, (∫ u in (τ * (2 * r))..(2 * r), κ u) * r := by
        refine intervalIntegral.integral_mono_on zero_le_one hIntL hIntR fun τ hτ ↦ ?_
        have hτ2 : τ * (2 * r) = 2 * τ * r := by ring
        rw [hτ2]
        exact mul_le_mul_of_nonneg_right (hLip x hx τ hτ) hr_pos.le
      _ = (∫ τ in (0 : ℝ)..1, ∫ u in (τ * (2 * r))..(2 * r), κ u) * r :=
        intervalIntegral.integral_mul_const _ _
      _ = (∫ u in (0 : ℝ)..(2 * r), κ u * (u / (2 * r))) * r := by
        rw [integral_integral_Icc_upper h2r hInt]
      _ = ∫ u in (0 : ℝ)..(2 * r), (κ u * (u / (2 * r))) * r :=
        (intervalIntegral.integral_mul_const _ _).symm
      _ = ∫ u in (0 : ℝ)..(2 * r), (κ u * u) / 2 := by
        refine intervalIntegral.integral_congr fun u _ ↦ ?_
        calc
          (κ u * (u / (2 * r))) * r = ((κ u * u) / 2) * (r / r) := by ring
          _ = (κ u * u) / 2 := by rw [div_self hr_pos.ne', mul_one]
      _ = (∫ u in (0 : ℝ)..(2 * r), κ u * u) / 2 :=
        intervalIntegral.integral_div 2 _

/-- Corollary of `lemma_2_1_i_ray` when $\kappa$ is non-decreasing on $[0, 2\rho(x)]$. -/
theorem lemma_2_1_i_ray_of_monotoneOn {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {G : X → Y} {xStar x : X} {δ : ℝ} {κ : ℝ → ℝ}
    (hCont : ContinuousOn (fderiv ℝ G) (Metric.ball xStar δ))
    (hLip : IsRayAverageLipschitz G xStar δ κ)
    (hx : x ∈ Metric.ball xStar δ)
    (hMono : MonotoneOn κ (Icc 0 (2 * radialDist xStar x))) :
    (∫ τ in (0 : ℝ)..1,
      ‖(fderiv ℝ G xStar).inverse.comp
        (fderiv ℝ G x - fderiv ℝ G (rayPoint xStar x τ))‖ * radialDist xStar x) ≤
      (∫ u in (0 : ℝ)..(2 * radialDist xStar x), κ u * u) / 2 := by
  have h2r : 0 ≤ 2 * radialDist xStar x := mul_nonneg zero_le_two (radialDist_nonneg xStar x)
  exact lemma_2_1_i_ray hCont hLip hx (uIcc_of_le h2r ▸ hMono).intervalIntegrable

/-- Integrated cross-ray remainder bound under `IsCrossRayAverageLipschitz`:
$\int_0^1 \|[G'(x^*)]^{-1}(G'(x) - G'(y^\tau))\| \rho(y)\,d\tau \le
\mathrm{crossRayIntegral}(\kappa, \rho(x), \rho(y)) \, \rho(y)$. -/
theorem lemma_2_1_i_crossRay {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {G : X → Y} {xStar x y : X} {δ : ℝ} {κ : ℝ → ℝ}
    (hCont : ContinuousOn (fderiv ℝ G) (Metric.ball xStar δ))
    (hLip : IsCrossRayAverageLipschitz G xStar δ κ)
    (hx : x ∈ Metric.ball xStar δ) (hy : y ∈ Metric.ball xStar δ)
    (hInt : IntervalIntegrable κ volume 0 (2 * (radialDist xStar x + radialDist xStar y))) :
    (∫ τ in (0 : ℝ)..1,
      ‖(fderiv ℝ G xStar).inverse.comp
        (fderiv ℝ G x - fderiv ℝ G (rayPoint xStar y τ))‖ * radialDist xStar y) ≤
      crossRayIntegral κ (radialDist xStar x) (radialDist xStar y) * radialDist xStar y := by
  have hrx : 0 ≤ radialDist xStar x := radialDist_nonneg xStar x
  have hry : 0 ≤ radialDist xStar y := radialDist_nonneg xStar y
  have hIntL := intervalIntegrable_norm_comp_sub_ray x hCont hy (radialDist xStar y)
  have hIntInner := intervalIntegrable_crossRay_inner hInt hrx hry le_rfl
  calc
    (∫ τ in (0 : ℝ)..1,
        ‖(fderiv ℝ G xStar).inverse.comp
          (fderiv ℝ G x - fderiv ℝ G (rayPoint xStar y τ))‖ * radialDist xStar y)
      ≤ ∫ τ in (0 : ℝ)..1,
          (∫ u in (0 : ℝ)..(2 * (radialDist xStar x + τ * radialDist xStar y)), κ u) *
            radialDist xStar y :=
      intervalIntegral.integral_mono_on zero_le_one hIntL
        (hIntInner.mul_const (radialDist xStar y)) fun τ hτ ↦
          mul_le_mul_of_nonneg_right (hLip x hx y hy τ hτ) hry
    _ = crossRayIntegral κ (radialDist xStar x) (radialDist xStar y) * radialDist xStar y :=
      intervalIntegral.integral_mul_const _ _

/-- Corollary of `lemma_2_1_i_crossRay` when $\kappa$ is non-decreasing on
$[0, 2(\rho(x) + \rho(y))]$. -/
theorem lemma_2_1_i_crossRay_of_monotoneOn {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {G : X → Y} {xStar x y : X} {δ : ℝ} {κ : ℝ → ℝ}
    (hCont : ContinuousOn (fderiv ℝ G) (Metric.ball xStar δ))
    (hLip : IsCrossRayAverageLipschitz G xStar δ κ)
    (hx : x ∈ Metric.ball xStar δ) (hy : y ∈ Metric.ball xStar δ)
    (hMono : MonotoneOn κ (Icc 0 (2 * (radialDist xStar x + radialDist xStar y)))) :
    (∫ τ in (0 : ℝ)..1,
      ‖(fderiv ℝ G xStar).inverse.comp
        (fderiv ℝ G x - fderiv ℝ G (rayPoint xStar y τ))‖ * radialDist xStar y) ≤
      crossRayIntegral κ (radialDist xStar x) (radialDist xStar y) * radialDist xStar y := by
  have hR : 0 ≤ 2 * (radialDist xStar x + radialDist xStar y) :=
    mul_nonneg zero_le_two (add_nonneg (radialDist_nonneg xStar x) (radialDist_nonneg xStar y))
  exact lemma_2_1_i_crossRay hCont hLip hx hy (uIcc_of_le hR ▸ hMono).intervalIntegrable

/-- Integrated center remainder bound under `IsAverageCenterLipschitz`:
$\int_0^1 \|[G'(x^*)]^{-1}(G'(x^\tau) - G'(x^*))\| \rho(x)\,d\tau \le
\int_0^{2\rho(x)} \kappa_0(u) \left(\rho(x) - \frac{u}{2}\right)\,du$. -/
theorem lemma_2_1_ii {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {G : X → Y} {xStar x : X} {δ : ℝ} {κ₀ : ℝ → ℝ}
    (hCont : ContinuousOn (fderiv ℝ G) (Metric.ball xStar δ))
    (hLip : IsAverageCenterLipschitz G xStar δ κ₀)
    (hx : x ∈ Metric.ball xStar δ)
    (hInt : IntervalIntegrable κ₀ volume 0 (2 * radialDist xStar x)) :
    (∫ τ in (0 : ℝ)..1,
      ‖(fderiv ℝ G xStar).inverse.comp
        (fderiv ℝ G (rayPoint xStar x τ) - fderiv ℝ G xStar)‖ * radialDist xStar x) ≤
      ∫ u in (0 : ℝ)..(2 * radialDist xStar x),
        κ₀ u * (radialDist xStar x - u / 2) := by
  let R := radialDist xStar x
  have hR : 0 ≤ R := radialDist_nonneg xStar x
  have hIntL : IntervalIntegrable
      (fun τ : ℝ ↦
        ‖(fderiv ℝ G xStar).inverse.comp
          (fderiv ℝ G (rayPoint xStar x τ) - fderiv ℝ G xStar)‖ * R) volume 0 1 := by
    refine (intervalIntegrable_norm_comp_sub_ray xStar hCont hx R).congr fun τ _ ↦ ?_
    rw [← norm_neg ((fderiv ℝ G xStar).inverse.comp _), ← ContinuousLinearMap.comp_neg, neg_sub]
  have hIntInner : IntervalIntegrable
      (fun τ : ℝ ↦ ∫ u in (0 : ℝ)..(2 * τ * R), κ₀ u) volume 0 1 := by
    have heq : (fun τ : ℝ ↦ ∫ u in (0 : ℝ)..(2 * τ * R), κ₀ u) =
        fun τ : ℝ ↦ ∫ u in (0 : ℝ)..(2 * (0 + τ * R)), κ₀ u := by ext τ; congr 1; ring
    rw [heq]
    exact intervalIntegrable_crossRay_inner hInt le_rfl hR (by linarith)
  calc
    (∫ τ in (0 : ℝ)..1,
        ‖(fderiv ℝ G xStar).inverse.comp
          (fderiv ℝ G (rayPoint xStar x τ) - fderiv ℝ G xStar)‖ * R)
      ≤ ∫ τ in (0 : ℝ)..1, (∫ u in (0 : ℝ)..(2 * τ * R), κ₀ u) * R :=
      intervalIntegral.integral_mono_on zero_le_one hIntL (hIntInner.mul_const R) fun τ hτ ↦
        mul_le_mul_of_nonneg_right (hLip.rayPoint_bound hx hτ) hR
    _ = ∫ u in (0 : ℝ)..(2 * R), κ₀ u * (R - u / 2) :=
      integral_integral_Icc_lower hR hInt

/-- Corollary of `lemma_2_1_ii` when $\kappa_0$ is non-decreasing on $[0, 2\rho(x)]$. -/
theorem lemma_2_1_ii_of_monotoneOn {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {G : X → Y} {xStar x : X} {δ : ℝ} {κ₀ : ℝ → ℝ}
    (hCont : ContinuousOn (fderiv ℝ G) (Metric.ball xStar δ))
    (hLip : IsAverageCenterLipschitz G xStar δ κ₀)
    (hx : x ∈ Metric.ball xStar δ)
    (hMono : MonotoneOn κ₀ (Icc 0 (2 * radialDist xStar x))) :
    (∫ τ in (0 : ℝ)..1,
      ‖(fderiv ℝ G xStar).inverse.comp
        (fderiv ℝ G (rayPoint xStar x τ) - fderiv ℝ G xStar)‖ * radialDist xStar x) ≤
      ∫ u in (0 : ℝ)..(2 * radialDist xStar x),
        κ₀ u * (radialDist xStar x - u / 2) := by
  have h2R : 0 ≤ 2 * radialDist xStar x := mul_nonneg zero_le_two (radialDist_nonneg xStar x)
  exact lemma_2_1_ii hCont hLip hx (uIcc_of_le h2R ▸ hMono).intervalIntegrable

end Lemma21

/-! ### Monotonicity of $\varphi_{\beta,a}$ & Homogeneity of `crossRayIntegral` -/

section Lemma22

private lemma rescaled_integrand_eq {a β P t : ℝ} (κ : ℝ → ℝ) (hP : 0 < P) (ht : 0 < t) :
    P ^ (1 - a - β) * ((P * t) ^ β * κ (P * t)) =
      t ^ (β + a - 1) * weakAverageFn a κ (P * t) := by
  have hexpP : 1 - a - β + β = 1 - a := by ring
  have hexpt : β + a - 1 + (1 - a) = β := by ring
  rw [weakAverageFn_def, Real.mul_rpow hP.le ht.le, Real.mul_rpow hP.le ht.le]
  calc
    P ^ (1 - a - β) * (P ^ β * t ^ β * κ (P * t))
      = (P ^ (1 - a - β) * P ^ β) * t ^ β * κ (P * t) := by ring
    _ = P ^ (1 - a) * (t ^ (β + a - 1) * t ^ (1 - a)) * κ (P * t) := by
      rw [← Real.rpow_add hP, hexpP, ← Real.rpow_add ht, hexpt]
    _ = t ^ (β + a - 1) * (P ^ (1 - a) * t ^ (1 - a) * κ (P * t)) := by ring

private lemma varphi_eq_unit_integral {a β P : ℝ} {κ : ℝ → ℝ} (hP : 0 < P) :
    varphi β a κ P =
      ∫ t in (0 : ℝ)..1, t ^ (β + a - 1) * weakAverageFn a κ (P * t) := by
  have hcomp :=
    intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 1)
      (f := fun u : ℝ ↦ u ^ β * κ u) hP.ne'
  rw [mul_zero, mul_one, smul_eq_mul] at hcomp
  have hPpow : 1 / P ^ (a + β) = P ^ (1 - a - β) * P⁻¹ := by
    rw [one_div, ← Real.rpow_neg hP.le, ← Real.rpow_neg_one P, ← Real.rpow_add hP]
    congr 1; ring
  rw [varphi_def, hPpow, mul_assoc, ← hcomp, ← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ rescaled_integrand_eq κ hP ht.1

private lemma intervalIntegrable_unit_weakAverageFn {a β R P : ℝ} {κ : ℝ → ℝ}
    (hβ : 0 ≤ β) (hP : 0 < P) (hPR : P ≤ R)
    (hInt : IntervalIntegrable κ volume 0 R) :
    IntervalIntegrable
      (fun t : ℝ ↦ t ^ (β + a - 1) * weakAverageFn a κ (P * t)) volume 0 1 := by
  have hR : 0 ≤ R := hP.le.trans hPR
  have hIntP : IntervalIntegrable κ volume 0 P :=
    hInt.mono_set (by rw [uIcc_of_le hP.le, uIcc_of_le hR]; exact Icc_subset_Icc_right hPR)
  have hIntPow : IntervalIntegrable (fun u : ℝ ↦ u ^ β * κ u) volume 0 P :=
    hIntP.continuousOn_mul (Real.continuous_rpow_const hβ).continuousOn
  have hRescaled : IntervalIntegrable
      (fun t : ℝ ↦ P ^ (1 - a - β) * ((P * t) ^ β * κ (P * t))) volume 0 1 := by
    have hc := hIntPow.comp_mul_left (c := P)
    rw [zero_div, div_self hP.ne'] at hc
    exact hc.const_mul (P ^ (1 - a - β))
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hRescaled ⊢
  exact hRescaled.congr_fun (fun t ht ↦ rescaled_integrand_eq κ hP ht.1) measurableSet_Ioo

/-- If $\beta \ge 0$, $\kappa$ is interval integrable on $[0, R]$, and
$\kappa_a(P) = P^{1-a} \kappa(P)$ is non-decreasing on $(0, R]$, then $\varphi_{\beta,a}$ is
non-decreasing on $(0, R]$. -/
theorem lemma_2_2 {a β R : ℝ} {κ : ℝ → ℝ}
    (hβ : 0 ≤ β) (hInt : IntervalIntegrable κ volume 0 R)
    (hMono : MonotoneOn (weakAverageFn a κ) (Ioc 0 R)) :
    MonotoneOn (varphi β a κ) (Ioc 0 R) := by
  intro P₁ hP₁ P₂ hP₂ hP
  rw [varphi_eq_unit_integral hP₁.1, varphi_eq_unit_integral hP₂.1]
  have hInt₁ := intervalIntegrable_unit_weakAverageFn (a := a) hβ hP₁.1 hP₁.2 hInt
  have hInt₂ := intervalIntegrable_unit_weakAverageFn (a := a) hβ hP₂.1 hP₂.2 hInt
  refine intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one hInt₁ hInt₂ fun t ht ↦ ?_
  have hP₁t : P₁ * t ∈ Ioc 0 R :=
    ⟨mul_pos hP₁.1 ht.1, (mul_le_of_le_one_right hP₁.1.le ht.2.le).trans hP₁.2⟩
  have hP₂t : P₂ * t ∈ Ioc 0 R :=
    ⟨mul_pos hP₂.1 ht.1, (mul_le_of_le_one_right hP₂.1.le ht.2.le).trans hP₂.2⟩
  exact mul_le_mul_of_nonneg_left
    (hMono hP₁t hP₂t (mul_le_mul_of_nonneg_right hP ht.1.le)) (Real.rpow_nonneg ht.1.le _)

/-- Global-ray corollary of `lemma_2_2` when $\kappa_a$ is non-decreasing on $(0, \infty)$. -/
theorem lemma_2_2_Ioi {a β R : ℝ} {κ : ℝ → ℝ}
    (hβ : 0 ≤ β) (hInt : IntervalIntegrable κ volume 0 R)
    (hMono : MonotoneOn (weakAverageFn a κ) (Ioi 0)) :
    MonotoneOn (varphi β a κ) (Ioc 0 R) :=
  lemma_2_2 hβ hInt (hMono.mono Ioc_subset_Ioi_self)

/-- Homogeneity bound for `crossRayIntegral` under monotonicity of $\kappa_a$: for $a \ge 0$,
$\kappa \ge 0$ interval integrable on $[0, R]$ with $\kappa_a$ non-decreasing on $(0, R]$, and
radial bounds $0 \le r_x \le r_{x,0}$, $0 \le r_y \le r_{y,0}$, $r_y \le r_x$, and
$0 < r_{y,0} \le r_{x,0}$ with $2(r_{x,0} + r_{y,0}) \le R$, we have
$\mathrm{crossRayIntegral}(\kappa, r_x, r_y) \le
(r_x / r_{y,0})^a \, \mathrm{crossRayIntegral}(\kappa, r_{x,0}, r_{y,0})$. -/
theorem crossRayIntegral_le_rpow_mul {a R rx rx₀ ry ry₀ : ℝ} {κ : ℝ → ℝ}
    (ha : 0 ≤ a) (hInt : IntervalIntegrable κ volume 0 R)
    (hNonneg : ∀ u ∈ Icc 0 R, 0 ≤ κ u)
    (hMono : MonotoneOn (weakAverageFn a κ) (Ioc 0 R))
    (hrx₀ : 0 ≤ rx) (hrx : rx ≤ rx₀)
    (hry₀ : 0 ≤ ry) (hry : ry ≤ ry₀)
    (hry_rx : ry ≤ rx) (hry₀_pos : 0 < ry₀) (hry₀_rx₀ : ry₀ ≤ rx₀)
    (hBound : 2 * (rx₀ + ry₀) ≤ R) :
    crossRayIntegral κ rx ry ≤ (rx / ry₀) ^ a * crossRayIntegral κ rx₀ ry₀ := by
  rcases hrx₀.eq_or_lt with rfl | hrx_pos
  · rw [le_antisymm hry_rx hry₀, crossRayIntegral_zero_zero]
    exact mul_nonneg (Real.rpow_nonneg (by positivity) a)
      (crossRayIntegral_nonneg (by linarith) hry₀_pos.le
        fun u hu ↦ hNonneg u ⟨hu.1, hu.2.trans hBound⟩)
  · have hφ_mono := lemma_2_2 (le_rfl : (0 : ℝ) ≤ 0) hInt hMono
    have hIntL := intervalIntegrable_crossRay_inner hInt hrx₀ hry₀ (by linarith)
    have hIntR₀ := intervalIntegrable_crossRay_inner hInt (hrx₀.trans hrx) hry₀_pos.le hBound
    rw [crossRayIntegral_def, crossRayIntegral_def, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on zero_le_one hIntL
      (hIntR₀.const_mul ((rx / ry₀) ^ a)) fun τ hτ ↦ ?_
    let P := 2 * (rx + τ * ry)
    let P₀ := 2 * (rx₀ + τ * ry₀)
    have hP_pos : 0 < P := by have := mul_nonneg hτ.1 hry₀; linarith
    have hP₀_pos : 0 < P₀ := by have := mul_nonneg hτ.1 hry₀_pos.le; linarith
    have hPP₀ : P ≤ P₀ := by nlinarith [hτ.1]
    have hP₀R : P₀ ≤ R := by nlinarith [hτ.2]
    have hφ_le : varphi 0 a κ P ≤ varphi 0 a κ P₀ :=
      hφ_mono ⟨hP_pos, hPP₀.trans hP₀R⟩ ⟨hP₀_pos, hP₀R⟩ hPP₀
    have hφ₀_nonneg : 0 ≤ varphi 0 a κ P₀ := by
      rw [varphi_def]
      refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hP₀_pos.le fun u hu ↦ ?_)
      exact mul_nonneg (by positivity) (hNonneg u ⟨hu.1, hu.2.trans hP₀R⟩)
    have hIntP_eq : ∫ u in (0 : ℝ)..P, κ u = P ^ a * varphi 0 a κ P := by
      simpa using (varphi_mul_rpow 0 a κ hP_pos).symm
    have hIntP₀_eq : ∫ u in (0 : ℝ)..P₀, κ u = P₀ ^ a * varphi 0 a κ P₀ := by
      simpa using (varphi_mul_rpow 0 a κ hP₀_pos).symm
    have hratio : P / P₀ ≤ rx / ry₀ := by
      rw [div_le_div_iff₀ hP₀_pos hry₀_pos]
      have h1 : ry₀ * rx ≤ rx₀ * rx := mul_le_mul_of_nonneg_right hry₀_rx₀ hrx_pos.le
      have h2 : (τ * ry₀) * ry ≤ (τ * ry₀) * rx :=
        mul_le_mul_of_nonneg_left hry_rx (mul_nonneg hτ.1 hry₀_pos.le)
      dsimp only [P, P₀]; linarith
    have hrpow : (P / P₀) ^ a ≤ (rx / ry₀) ^ a := Real.rpow_le_rpow (by positivity) hratio ha
    have hP_rpow : P ^ a = (P / P₀) ^ a * P₀ ^ a := by
      rw [← Real.mul_rpow (by positivity) hP₀_pos.le, div_mul_cancel₀ _ hP₀_pos.ne']
    calc
      ∫ u in (0 : ℝ)..P, κ u = P ^ a * varphi 0 a κ P := hIntP_eq
      _ ≤ P ^ a * varphi 0 a κ P₀ := mul_le_mul_of_nonneg_left hφ_le (by positivity)
      _ = (P / P₀) ^ a * (P₀ ^ a * varphi 0 a κ P₀) := by rw [hP_rpow, mul_assoc]
      _ ≤ (rx / ry₀) ^ a * (P₀ ^ a * varphi 0 a κ P₀) :=
        mul_le_mul_of_nonneg_right hrpow (mul_nonneg (by positivity) hφ₀_nonneg)
      _ = (rx / ry₀) ^ a * ∫ u in (0 : ℝ)..P₀, κ u := by rw [← hIntP₀_eq]

end Lemma22

/-! ### Banach Perturbation Lemma & Master Substep Remainder Inequality -/

section Perturbation

/-- Banach perturbation lemma for Fréchet derivatives: if $X$ is a Banach space, $G'(x^*)$ is
invertible, and $\|[G'(x^*)]^{-1} (G'(x) - G'(x^*))\| \le q < 1$, then $G'(x)$ is invertible and
$\|[G'(x)]^{-1} G'(x^*)\| \le \frac{1}{1 - q}$. -/
theorem isInvertible_and_norm_inverse_comp_le {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {G : X → Y} {xStar x : X} {q : ℝ}
    (hInv : (fderiv ℝ G xStar).IsInvertible)
    (hBound : ‖(fderiv ℝ G xStar).inverse.comp (fderiv ℝ G x - fderiv ℝ G xStar)‖ ≤ q)
    (hq : q < 1) :
    (fderiv ℝ G x).IsInvertible ∧
      ‖(fderiv ℝ G x).inverse.comp (fderiv ℝ G xStar)‖ ≤ 1 / (1 - q) := by
  let L₀ : X →L[ℝ] Y := fderiv ℝ G xStar
  let L : X →L[ℝ] Y := fderiv ℝ G x
  let A : X →L[ℝ] X := -L₀.inverse.comp (L - L₀)
  have hA_norm : ‖A‖ ≤ q := (norm_neg _).trans_le hBound
  have hA_lt : ‖A‖ < 1 := hA_norm.trans_lt hq
  let u : (X →L[ℝ] X)ˣ := Units.oneSub A hA_lt
  let B : X →L[ℝ] X := ↑u⁻¹
  have h1A_B : ((1 - A : X →L[ℝ] X)).comp B = .id ℝ X := by
    simpa [B, u, Units.val_oneSub, ContinuousLinearMap.mul_def, ContinuousLinearMap.one_def] using
      Units.mul_inv u
  have hB_1A : B.comp (1 - A : X →L[ℝ] X) = .id ℝ X := by
    simpa [B, u, Units.val_oneSub, ContinuousLinearMap.mul_def, ContinuousLinearMap.one_def] using
      Units.inv_mul u
  have h1A_eq : (1 - A : X →L[ℝ] X) = L₀.inverse.comp L := by
    change .id ℝ X - (-L₀.inverse.comp (L - L₀)) = L₀.inverse.comp L
    rw [sub_neg_eq_add, ContinuousLinearMap.comp_sub, hInv.inverse_comp_self, add_sub_cancel]
  have hL_eq : L₀.comp (1 - A : X →L[ℝ] X) = L := by
    rw [h1A_eq, ← ContinuousLinearMap.comp_assoc, hInv.self_comp_inverse,
      ContinuousLinearMap.id_comp]
  have hRight : L.comp (B.comp L₀.inverse) = .id ℝ Y := by
    calc
      L.comp (B.comp L₀.inverse)
        = (L₀.comp (1 - A : X →L[ℝ] X)).comp (B.comp L₀.inverse) := by rw [hL_eq]
      _ = L₀.comp (((1 - A : X →L[ℝ] X).comp B).comp L₀.inverse) := by
        simp only [ContinuousLinearMap.comp_assoc]
      _ = L₀.comp L₀.inverse := by rw [h1A_B, ContinuousLinearMap.id_comp]
      _ = .id ℝ Y := hInv.self_comp_inverse
  have hLeft : (B.comp L₀.inverse).comp L = .id ℝ X := by
    rw [ContinuousLinearMap.comp_assoc, ← h1A_eq, hB_1A]
  have hInvL : L.IsInvertible := ContinuousLinearMap.IsInvertible.of_inverse hRight hLeft
  have hInvEq : L.inverse = B.comp L₀.inverse := ContinuousLinearMap.inverse_eq hRight hLeft
  have hCompEq : L.inverse.comp L₀ = B := by
    rw [hInvEq, ContinuousLinearMap.comp_assoc, hInv.inverse_comp_self,
      ContinuousLinearMap.comp_id]
  refine ⟨hInvL, ?_⟩
  change ‖L.inverse.comp L₀‖ ≤ 1 / (1 - q)
  rw [hCompEq]
  have hgeom : ‖(∑' i : ℕ, A ^ i : X →L[ℝ] X)‖ ≤
      ‖(1 : X →L[ℝ] X)‖ - 1 + (1 - ‖A‖)⁻¹ :=
    tsum_geometric_le_of_norm_lt_one A hA_lt
  have hid_le : ‖(1 : X →L[ℝ] X)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have htsum : ‖B‖ ≤ (1 - ‖A‖)⁻¹ := by
    change ‖(∑' i : ℕ, A ^ i : X →L[ℝ] X)‖ ≤ (1 - ‖A‖)⁻¹
    linarith
  have hq_pos : 0 < 1 - q := sub_pos.mpr hq
  have hAq_le : 1 - q ≤ 1 - ‖A‖ := sub_le_sub_left hA_norm 1
  have hinv_le : (1 - ‖A‖)⁻¹ ≤ 1 / (1 - q) := by
    rw [← one_div]
    exact one_div_le_one_div_of_le hq_pos hAq_le
  exact htsum.trans hinv_le

/-- Exact integral remainder identity for a generalized Newton-type substep
$z - [G'(w)]^{-1} G(z)$ relative to a zero $x^*$ of $G$. -/
theorem sub_inverse_apply_sub_root_eq {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {G : X → Y} {xStar w z : X} {δ : ℝ}
    (hRoot : G xStar = 0)
    (hDiff : ∀ u ∈ Metric.ball xStar δ, DifferentiableAt ℝ G u)
    (hCont : ContinuousOn (fderiv ℝ G) (Metric.ball xStar δ))
    (hInvStar : (fderiv ℝ G xStar).IsInvertible)
    (hz : z ∈ Metric.ball xStar δ)
    (hInvW : (fderiv ℝ G w).IsInvertible) :
    (z - (fderiv ℝ G w).inverse (G z)) - xStar =
      ((fderiv ℝ G w).inverse.comp (fderiv ℝ G xStar))
        (∫ τ in (0 : ℝ)..1,
          ((fderiv ℝ G xStar).inverse.comp
            (fderiv ℝ G w - fderiv ℝ G (rayPoint xStar z τ))) (z - xStar)) := by
  obtain ⟨eStar, heStar⟩ := hInvStar
  have hInvStar' : (fderiv ℝ G xStar).IsInvertible := ⟨eStar, heStar⟩
  have : CompleteSpace X :=
    (completeSpace_congr (e := eStar.toEquiv) eStar.isUniformEmbedding).mpr ‹CompleteSpace Y›
  have hray_cont : ContinuousOn (fun τ : ℝ ↦ rayPoint xStar z τ) (Icc 0 1) :=
    (by fun_prop : Continuous fun τ : ℝ ↦ xStar + τ • (z - xStar)).continuousOn
  have hray_maps : MapsTo (fun τ : ℝ ↦ rayPoint xStar z τ) (Icc 0 1) (Metric.ball xStar δ) :=
    fun τ hτ ↦ rayPoint_mem_ball hz hτ.1 hτ.2
  have hfderiv_cont : ContinuousOn (fun τ : ℝ ↦ fderiv ℝ G (rayPoint xStar z τ)) (Icc 0 1) :=
    hCont.comp hray_cont hray_maps
  have hIntRay : IntervalIntegrable
      (fun τ : ℝ ↦ (fderiv ℝ G (rayPoint xStar z τ)) (z - xStar)) volume 0 1 :=
    (hfderiv_cont.clm_apply continuousOn_const).intervalIntegrable_of_Icc zero_le_one
  have hFTC :
      (∫ τ in (0 : ℝ)..1, (fderiv ℝ G (rayPoint xStar z τ)) (z - xStar)) = G z := by
    have hderiv : ∀ τ ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ G (rayPoint xStar z t))
          ((fderiv ℝ G (rayPoint xStar z τ)) (z - xStar)) τ := by
      intro τ hτ
      rw [uIcc_of_le zero_le_one] at hτ
      have hγ : HasDerivAt (fun t : ℝ ↦ rayPoint xStar z t) (z - xStar) τ := by
        simpa [rayPoint, one_smul] using
          ((hasDerivAt_id τ).smul_const (z - xStar)).const_add xStar
      exact (hDiff _ (rayPoint_mem_ball hz hτ.1 hτ.2)).hasFDerivAt.comp_hasDerivAt τ hγ
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hIntRay,
      rayPoint_one, rayPoint_zero, hRoot, sub_zero]
  have hIntW : IntervalIntegrable (fun _ : ℝ ↦ (fderiv ℝ G w) (z - xStar)) volume 0 1 :=
    intervalIntegrable_const
  have hDiffY :
      (fderiv ℝ G w) (z - xStar) - G z =
        ∫ τ in (0 : ℝ)..1, (fderiv ℝ G w - fderiv ℝ G (rayPoint xStar z τ)) (z - xStar) := by
    have hW_int : (∫ _ in (0 : ℝ)..1, (fderiv ℝ G w) (z - xStar)) =
        (fderiv ℝ G w) (z - xStar) := by simp
    rw [← hW_int, ← hFTC, ← intervalIntegral.integral_sub hIntW hIntRay]
    rfl
  have hIntSubY : IntervalIntegrable
      (fun τ : ℝ ↦ (fderiv ℝ G w - fderiv ℝ G (rayPoint xStar z τ)) (z - xStar)) volume 0 1 :=
    hIntW.sub hIntRay
  have hComm :
      (∫ τ in (0 : ℝ)..1,
        ((fderiv ℝ G xStar).inverse.comp
          (fderiv ℝ G w - fderiv ℝ G (rayPoint xStar z τ))) (z - xStar)) =
        (fderiv ℝ G xStar).inverse ((fderiv ℝ G w) (z - xStar) - G z) := by
    change (∫ τ in (0 : ℝ)..1,
        (fderiv ℝ G xStar).inverse
          ((fderiv ℝ G w - fderiv ℝ G (rayPoint xStar z τ)) (z - xStar))) = _
    rw [ContinuousLinearMap.intervalIntegral_comp_comm _ hIntSubY, hDiffY]
  rw [hComm, ContinuousLinearMap.comp_apply, hInvStar'.self_apply_inverse, map_sub,
    hInvW.inverse_apply_self, sub_right_comm]

/-- Master norm estimate for any Newton-type substep $z - [G'(w)]^{-1} G(z)$ relative to a zero
$x^*$ of $G$:
$\rho(z - [G'(w)]^{-1} G(z)) \le \|[G'(w)]^{-1} G'(x^*)\|
\int_0^1 \|[G'(x^*)]^{-1} (G'(w) - G'(z^\tau))\| \rho(z)\,d\tau$. -/
theorem norm_sub_inverse_apply_sub_root_le {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {G : X → Y} {xStar w z : X} {δ : ℝ}
    (hRoot : G xStar = 0)
    (hDiff : ∀ u ∈ Metric.ball xStar δ, DifferentiableAt ℝ G u)
    (hCont : ContinuousOn (fderiv ℝ G) (Metric.ball xStar δ))
    (hInvStar : (fderiv ℝ G xStar).IsInvertible)
    (hz : z ∈ Metric.ball xStar δ)
    (hInvW : (fderiv ℝ G w).IsInvertible) :
    radialDist xStar (z - (fderiv ℝ G w).inverse (G z)) ≤
      ‖(fderiv ℝ G w).inverse.comp (fderiv ℝ G xStar)‖ *
        ∫ τ in (0 : ℝ)..1,
          ‖(fderiv ℝ G xStar).inverse.comp
            (fderiv ℝ G w - fderiv ℝ G (rayPoint xStar z τ))‖ * radialDist xStar z := by
  rw [radialDist_def, sub_inverse_apply_sub_root_eq hRoot hDiff hCont hInvStar hz hInvW]
  have hcomp_cont := continuousOn_comp_sub_ray w hCont hz
  have hIntNormφ : IntervalIntegrable
      (fun τ : ℝ ↦
        ‖((fderiv ℝ G xStar).inverse.comp
          (fderiv ℝ G w - fderiv ℝ G (rayPoint xStar z τ))) (z - xStar)‖) volume 0 1 :=
    (hcomp_cont.clm_apply continuousOn_const).norm.intervalIntegrable_of_Icc zero_le_one
  have hIntRHS := intervalIntegrable_norm_comp_sub_ray w hCont hz (radialDist xStar z)
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
  refine intervalIntegral.integral_mono_on zero_le_one hIntNormφ hIntRHS fun τ _ ↦ ?_
  simpa [radialDist_def] using
    ContinuousLinearMap.le_opNorm
      ((fderiv ℝ G xStar).inverse.comp
        (fderiv ℝ G w - fderiv ℝ G (rayPoint xStar z τ))) (z - xStar)

end Perturbation

end Papers.arxiv_2203_00240

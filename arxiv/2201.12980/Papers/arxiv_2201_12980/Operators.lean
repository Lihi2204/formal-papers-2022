module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahnuma Islam and Akif Ibraguimov
   (Akif Ibragimov), "Einstein's Brownian motion model for chemotactic system and traveling band",
   arXiv:2201.12980, https://arxiv.org/abs/2201.12980. Original paper copyright (c) 2022 the
   authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Chemotactic PDE Operators and Traveling-Band Reduction

Formalizes the chemotactic drift velocity, crowd-effect stimulation coefficient, differential
operators, smooth positive field regularity, classical PDE systems for unlimited and limited
substrate availability, and the traveling-band coordinate reduction from Sections 4 and 5 of
Rahnuma Islam and Akif Ibraguimov, *Einstein's Brownian motion model for chemotactic system and
traveling band* (`arXiv:2201.12980`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2201_12980.Chemotaxis`:

- **Chemotactic drift and crowd coefficient**:
  - `chemotacticDrift`, `chemotacticDrift_def`,
    `chemotacticDrift_apply`, `chemotacticDrift_eq_neg_div`.
  - `crowdCoeff`, `crowdCoeff_def`, `crowdCoeff_apply`.
- **PDE operators and classical solution systems**:
  - `chemotaxisCellOp`, `chemotaxisNoCrowdCellOp`,
    `unlimitedSubstrateOp`, `limitedSubstrateOp` (with `_def` and `_apply`
    APIs).
  - `IsSmoothPositiveField` (with `_def`, `_iff`, `.pos`, `.contDiff_space`,
    `.differentiable_time`, `.differentiable_space`, and `.contDiff_log_space` APIs).
  - `IsClassicalUnlimitedChemotaxis`, `IsClassicalUnlimitedNoCrowd`,
    `IsClassicalLimitedChemotaxis`, `IsClassicalLimitedNoCrowd` (with
    `_def` and `_iff` APIs).
  - Quorum-sensing reductions: `chemotaxisCellOp_eq_noCrowd_add_crowd`,
    `chemotaxisCellOp_eq_noCrowd_of_quorum`,
    `isClassicalUnlimitedChemotaxis_iff_noCrowd_of_quorum`,
    `isClassicalLimitedChemotaxis_iff_noCrowd_of_quorum`.
- **Traveling-wave ansatz, derivative bridges, and ODE equivalences**:
  - `travelingWave`, `IsTravelingBand` (with `_def` and `_apply`/`_iff`
    APIs), `isSmoothPositiveField_travelingWave_of_contDiff`.
  - `deriv_time_travelingWave`, `deriv_space_travelingWave`,
    `deriv_deriv_space_travelingWave`, `deriv_space_log_travelingWave`,
    `deriv_deriv_space_log_travelingWave`.
  - `chemotaxisCellOp_travelingWave`, `chemotaxisNoCrowdCellOp_travelingWave`,
    `chemotaxisNoCrowdCellOp_travelingWave_of_pos`,
    `unlimitedSubstrateOp_travelingWave`, `limitedSubstrateOp_travelingWave`.
  - `isClassicalUnlimitedNoCrowd_travelingWave_iff`,
    `isClassicalUnlimitedChemotaxis_travelingWave_iff`,
    `isClassicalLimitedChemotaxis_travelingWave_iff`,
    `isClassicalLimitedNoCrowd_travelingWave_iff`.
- **Sanity witnesses**:
  - `isSmoothPositiveField_const`,
    `not_isClassicalUnlimitedNoCrowd_const_of_pos`,
    `not_isClassicalLimitedNoCrowd_const_of_pos`.

## Source correspondence

- `chemotaxis.tex` (Sections 4–5):
  - Eq. `\label{Delab-def-A}`: `chemotacticDrift`, `chemotacticDrift_eq_neg_div`.
  - Line 234 ($\gamma = \beta \gamma_0$): `crowdCoeff`.
  - System `\label{mod2}` (`\label{red b_sys}`, `\label{red s_sys}`):
    `chemotaxisCellOp`, `unlimitedSubstrateOp`, `IsClassicalUnlimitedChemotaxis`.
  - Definition `\label{travel_band}` (`\label{chng var}`): `travelingWave`, `IsTravelingBand`.
  - System `\label{mod1}` (`\label{red b_sys_eq}`, `\label{red s_sys_eq}`) and Eqs.
    `\label{ch red b_sys}`–`\label{ch red s_sys}`: `chemotaxisNoCrowdCellOp`,
    `IsClassicalUnlimitedNoCrowd`, `isClassicalUnlimitedChemotaxis_iff_noCrowd_of_quorum`,
    `isClassicalUnlimitedNoCrowd_travelingWave_iff`.
  - Section 4.2 (`\label{mod1:not_zero_b}`): `chemotaxisCellOp_eq_noCrowd_add_crowd`,
    `isClassicalUnlimitedChemotaxis_travelingWave_iff`.
  - System `\label{mod3}` (`\label{ks1_b_sys}`, `\label{ks1_s_sys}`) and Eqs.
    `\label{ks_red_b_sys}`–`\label{ks_red_s_sys}`: `limitedSubstrateOp`,
    `IsClassicalLimitedChemotaxis`, `isClassicalLimitedChemotaxis_travelingWave_iff`.
  - System `\label{mod4}` (`\label{ks1_ b_sys_eq}`, `\label{ks1_ s_sys_eq}`) and Eqs.
    `\label{ks1_red_b_sys}`–`\label{ks1_red_s_sys}`: `IsClassicalLimitedNoCrowd`,
    `isClassicalLimitedChemotaxis_iff_noCrowd_of_quorum`,
    `isClassicalLimitedNoCrowd_travelingWave_iff`.
-/

@[expose] public section

namespace Papers.arxiv_2201_12980.Chemotaxis

/-! ### 1. Chemotactic Drift and Crowd Coefficient -/

/-- Expected length of free jump (chemotactic drift velocity) $\Delta_{e,u}(v)$ induced by the
spatial logarithmic gradient of substrate concentration $v(x, t)$ with chemotactic factor $\beta$:
$-\beta \frac{\partial \ln v}{\partial x}$. Totalized via `Real.log` and `deriv` when $v \le 0$ or
$v(\cdot, t)$ is not differentiable at $x$. -/
noncomputable def chemotacticDrift (β : ℝ) (v : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  -β * deriv (fun y ↦ Real.log (v y t)) x

/-- Definitional unfolding of `Chemotaxis.chemotacticDrift`. -/
theorem chemotacticDrift_def (β : ℝ) (v : ℝ → ℝ → ℝ) (x t : ℝ) :
    chemotacticDrift β v x t = -β * deriv (fun y ↦ Real.log (v y t)) x :=
  rfl

/-- Evaluation formula for `Chemotaxis.chemotacticDrift`. -/
@[simp, grind =]
theorem chemotacticDrift_apply (β : ℝ) (v : ℝ → ℝ → ℝ) (x t : ℝ) :
    chemotacticDrift β v x t = -β * deriv (fun y ↦ Real.log (v y t)) x :=
  rfl

/-- Equivalence between the logarithmic-gradient form $-\beta \frac{\partial \ln v}{\partial x}$
and the relative-gradient form $-\beta v^{-1} \frac{\partial v}{\partial x}$ when $v(x, t) > 0$
and $y \mapsto v(y, t)$ is differentiable at $x$. -/
theorem chemotacticDrift_eq_neg_div {β : ℝ} {v : ℝ → ℝ → ℝ} {x t : ℝ}
    (hv_pos : 0 < v x t) (hv_diff : DifferentiableAt ℝ (fun y ↦ v y t) x) :
    chemotacticDrift β v x t = -β * (v x t)⁻¹ * deriv (fun y ↦ v y t) x := by
  rw [chemotacticDrift_def, deriv.log hv_diff hv_pos.ne', div_eq_inv_mul]
  ring

/-- Crowd-effect stimulation coefficient $\gamma = \beta \gamma_0$ formed from the chemotactic
factor $\beta$ and the quorum rate $\gamma_0$. -/
def crowdCoeff (β γ₀ : ℝ) : ℝ :=
  β * γ₀

/-- Definitional unfolding of `Chemotaxis.crowdCoeff`. -/
theorem crowdCoeff_def (β γ₀ : ℝ) : crowdCoeff β γ₀ = β * γ₀ :=
  rfl

/-- Evaluation formula for `Chemotaxis.crowdCoeff`. -/
@[simp, grind =]
theorem crowdCoeff_apply (β γ₀ : ℝ) : crowdCoeff β γ₀ = β * γ₀ :=
  rfl

/-! ### 2. Chemotactic and Substrate Differential Operators -/

/-- Cell-density PDE operator $L_1$ (and $L_{\alpha,3}$) acting on organism density $u$ and
substrate concentration $v$:
$\tau \frac{\partial u}{\partial t} + \beta \frac{\partial \ln v}{\partial x}
\frac{\partial u}{\partial x} - \frac{\mu}{2}\frac{\partial^2 u}{\partial x^2} +
\tau \gamma u \frac{\partial^2 \ln v}{\partial x^2}$. -/
noncomputable def chemotaxisCellOp (τ β μ γ : ℝ) (u v : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  τ * deriv (fun s ↦ u x s) t +
    β * deriv (fun y ↦ Real.log (v y t)) x * deriv (fun y ↦ u y t) x -
    (μ / 2) * deriv (deriv (fun y ↦ u y t)) x +
    τ * γ * u x t * deriv (deriv (fun y ↦ Real.log (v y t))) x

/-- Definitional unfolding of `Chemotaxis.chemotaxisCellOp`. -/
theorem chemotaxisCellOp_def (τ β μ γ : ℝ) (u v : ℝ → ℝ → ℝ) (x t : ℝ) :
    chemotaxisCellOp τ β μ γ u v x t =
      τ * deriv (fun s ↦ u x s) t +
        β * deriv (fun y ↦ Real.log (v y t)) x * deriv (fun y ↦ u y t) x -
        (μ / 2) * deriv (deriv (fun y ↦ u y t)) x +
        τ * γ * u x t * deriv (deriv (fun y ↦ Real.log (v y t))) x :=
  rfl

/-- Evaluation formula for `Chemotaxis.chemotaxisCellOp`. -/
@[simp, grind =]
theorem chemotaxisCellOp_apply (τ β μ γ : ℝ) (u v : ℝ → ℝ → ℝ) (x t : ℝ) :
    chemotaxisCellOp τ β μ γ u v x t =
      τ * deriv (fun s ↦ u x s) t +
        β * deriv (fun y ↦ Real.log (v y t)) x * deriv (fun y ↦ u y t) x -
        (μ / 2) * deriv (deriv (fun y ↦ u y t)) x +
        τ * γ * u x t * deriv (deriv (fun y ↦ Real.log (v y t))) x :=
  rfl

/-- Divergence-form cell-density PDE operator $L_{1,0}$ (and $L_3$) without crowd perturbation:
$\tau \frac{\partial u}{\partial t} + \beta \frac{\partial}{\partial x}\left(
u \frac{\partial \ln v}{\partial x}\right) - \frac{\mu}{2}\frac{\partial^2 u}{\partial x^2}$. -/
noncomputable def chemotaxisNoCrowdCellOp (τ β μ : ℝ) (u v : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  τ * deriv (fun s ↦ u x s) t +
    β * deriv (fun y ↦ u y t * deriv (fun z ↦ Real.log (v z t)) y) x -
    (μ / 2) * deriv (deriv (fun y ↦ u y t)) x

/-- Definitional unfolding of `Chemotaxis.chemotaxisNoCrowdCellOp`. -/
theorem chemotaxisNoCrowdCellOp_def (τ β μ : ℝ) (u v : ℝ → ℝ → ℝ) (x t : ℝ) :
    chemotaxisNoCrowdCellOp τ β μ u v x t =
      τ * deriv (fun s ↦ u x s) t +
        β * deriv (fun y ↦ u y t * deriv (fun z ↦ Real.log (v z t)) y) x -
        (μ / 2) * deriv (deriv (fun y ↦ u y t)) x :=
  rfl

/-- Evaluation formula for `Chemotaxis.chemotaxisNoCrowdCellOp`. -/
@[simp, grind =]
theorem chemotaxisNoCrowdCellOp_apply (τ β μ : ℝ) (u v : ℝ → ℝ → ℝ) (x t : ℝ) :
    chemotaxisNoCrowdCellOp τ β μ u v x t =
      τ * deriv (fun s ↦ u x s) t +
        β * deriv (fun y ↦ u y t * deriv (fun z ↦ Real.log (v z t)) y) x -
        (μ / 2) * deriv (deriv (fun y ↦ u y t)) x :=
  rfl

/-- Substrate PDE operator $L_2$ (and $L_{2,0}$) for unlimited substrate availability:
$\frac{\partial v}{\partial t} + k u$. -/
noncomputable def unlimitedSubstrateOp (k : ℝ) (u v : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun s ↦ v x s) t + k * u x t

/-- Definitional unfolding of `Chemotaxis.unlimitedSubstrateOp`. -/
theorem unlimitedSubstrateOp_def (k : ℝ) (u v : ℝ → ℝ → ℝ) (x t : ℝ) :
    unlimitedSubstrateOp k u v x t = deriv (fun s ↦ v x s) t + k * u x t :=
  rfl

/-- Evaluation formula for `Chemotaxis.unlimitedSubstrateOp`. -/
@[simp, grind =]
theorem unlimitedSubstrateOp_apply (k : ℝ) (u v : ℝ → ℝ → ℝ) (x t : ℝ) :
    unlimitedSubstrateOp k u v x t = deriv (fun s ↦ v x s) t + k * u x t :=
  rfl

/-- Substrate PDE operator $L_{\alpha,4}$ (and $L_4$) for limited substrate availability:
$\frac{\partial v}{\partial t} + k u v$. -/
noncomputable def limitedSubstrateOp (k : ℝ) (u v : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun s ↦ v x s) t + k * u x t * v x t

/-- Definitional unfolding of `Chemotaxis.limitedSubstrateOp`. -/
theorem limitedSubstrateOp_def (k : ℝ) (u v : ℝ → ℝ → ℝ) (x t : ℝ) :
    limitedSubstrateOp k u v x t = deriv (fun s ↦ v x s) t + k * u x t * v x t :=
  rfl

/-- Evaluation formula for `Chemotaxis.limitedSubstrateOp`. -/
@[simp, grind =]
theorem limitedSubstrateOp_apply (k : ℝ) (u v : ℝ → ℝ → ℝ) (x t : ℝ) :
    limitedSubstrateOp k u v x t = deriv (fun s ↦ v x s) t + k * u x t * v x t :=
  rfl

/-! ### 3. Regularity and Classical PDE Systems -/

/-- A space-time concentration field $f : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ is classically
smooth and positive if $f(x, t) > 0$ everywhere, each spatial slice $y \mapsto f(y, t)$ is $C^2$,
and each temporal slice $s \mapsto f(x, s)$ is differentiable. -/
def IsSmoothPositiveField (f : ℝ → ℝ → ℝ) : Prop :=
  (∀ x t, 0 < f x t) ∧
    (∀ t, ContDiff ℝ 2 (fun y ↦ f y t)) ∧
    (∀ x, Differentiable ℝ (fun s ↦ f x s))

/-- Definitional characterization of `Chemotaxis.IsSmoothPositiveField`. -/
theorem isSmoothPositiveField_def (f : ℝ → ℝ → ℝ) :
    IsSmoothPositiveField f ↔
      (∀ x t, 0 < f x t) ∧
        (∀ t, ContDiff ℝ 2 (fun y ↦ f y t)) ∧
        (∀ x, Differentiable ℝ (fun s ↦ f x s)) :=
  Iff.rfl

/-- Equivalence characterization of `Chemotaxis.IsSmoothPositiveField`. -/
@[simp, grind =]
theorem isSmoothPositiveField_iff (f : ℝ → ℝ → ℝ) :
    IsSmoothPositiveField f ↔
      (∀ x t, 0 < f x t) ∧
        (∀ t, ContDiff ℝ 2 (fun y ↦ f y t)) ∧
        (∀ x, Differentiable ℝ (fun s ↦ f x s)) :=
  Iff.rfl

/-- Strict positivity of a smooth positive field at every space-time point. -/
theorem IsSmoothPositiveField.pos {f : ℝ → ℝ → ℝ} (hf : IsSmoothPositiveField f)
    (x t : ℝ) : 0 < f x t :=
  hf.1 x t

/-- Second-order spatial smoothness of a smooth positive field at every time $t$. -/
theorem IsSmoothPositiveField.contDiff_space {f : ℝ → ℝ → ℝ} (hf : IsSmoothPositiveField f)
    (t : ℝ) : ContDiff ℝ 2 (fun y ↦ f y t) :=
  hf.2.1 t

/-- Temporal differentiability of a smooth positive field at every position $x$. -/
theorem IsSmoothPositiveField.differentiable_time {f : ℝ → ℝ → ℝ} (hf : IsSmoothPositiveField f)
    (x : ℝ) : Differentiable ℝ (fun s ↦ f x s) :=
  hf.2.2 x

/-- Spatial differentiability of a smooth positive field at every time $t$. -/
theorem IsSmoothPositiveField.differentiable_space {f : ℝ → ℝ → ℝ} (hf : IsSmoothPositiveField f)
    (t : ℝ) : Differentiable ℝ (fun y ↦ f y t) :=
  (hf.contDiff_space t).differentiable (by norm_num)

/-- Second-order spatial smoothness of $\ln f(\cdot, t)$ for a smooth positive field $f$. -/
theorem IsSmoothPositiveField.contDiff_log_space {f : ℝ → ℝ → ℝ} (hf : IsSmoothPositiveField f)
    (t : ℝ) : ContDiff ℝ 2 (fun y ↦ Real.log (f y t)) :=
  (hf.contDiff_space t).log fun y ↦ (hf.pos y t).ne'

/-- Classical solution predicate for the unlimited-substrate chemotactic system with crowd effect
($L_1 u = 0$, $L_2 v = 0$). -/
def IsClassicalUnlimitedChemotaxis (τ β μ γ k : ℝ) (u v : ℝ → ℝ → ℝ) : Prop :=
  IsSmoothPositiveField u ∧ IsSmoothPositiveField v ∧
    (∀ x t, chemotaxisCellOp τ β μ γ u v x t = 0) ∧
    (∀ x t, unlimitedSubstrateOp k u v x t = 0)

/-- Definitional characterization of `Chemotaxis.IsClassicalUnlimitedChemotaxis`. -/
theorem isClassicalUnlimitedChemotaxis_def (τ β μ γ k : ℝ) (u v : ℝ → ℝ → ℝ) :
    IsClassicalUnlimitedChemotaxis τ β μ γ k u v ↔
      IsSmoothPositiveField u ∧ IsSmoothPositiveField v ∧
        (∀ x t, chemotaxisCellOp τ β μ γ u v x t = 0) ∧
        (∀ x t, unlimitedSubstrateOp k u v x t = 0) :=
  Iff.rfl

/-- Equivalence characterization of `Chemotaxis.IsClassicalUnlimitedChemotaxis`. -/
@[simp, grind =]
theorem isClassicalUnlimitedChemotaxis_iff (τ β μ γ k : ℝ) (u v : ℝ → ℝ → ℝ) :
    IsClassicalUnlimitedChemotaxis τ β μ γ k u v ↔
      IsSmoothPositiveField u ∧ IsSmoothPositiveField v ∧
        (∀ x t, chemotaxisCellOp τ β μ γ u v x t = 0) ∧
        (∀ x t, unlimitedSubstrateOp k u v x t = 0) :=
  Iff.rfl

/-- Classical solution predicate for the unlimited-substrate chemotactic system without crowd
effect ($L_{1,0} u = 0$, $L_{2,0} v = 0$). -/
def IsClassicalUnlimitedNoCrowd (τ β μ k : ℝ) (u v : ℝ → ℝ → ℝ) : Prop :=
  IsSmoothPositiveField u ∧ IsSmoothPositiveField v ∧
    (∀ x t, chemotaxisNoCrowdCellOp τ β μ u v x t = 0) ∧
    (∀ x t, unlimitedSubstrateOp k u v x t = 0)

/-- Definitional characterization of `Chemotaxis.IsClassicalUnlimitedNoCrowd`. -/
theorem isClassicalUnlimitedNoCrowd_def (τ β μ k : ℝ) (u v : ℝ → ℝ → ℝ) :
    IsClassicalUnlimitedNoCrowd τ β μ k u v ↔
      IsSmoothPositiveField u ∧ IsSmoothPositiveField v ∧
        (∀ x t, chemotaxisNoCrowdCellOp τ β μ u v x t = 0) ∧
        (∀ x t, unlimitedSubstrateOp k u v x t = 0) :=
  Iff.rfl

/-- Equivalence characterization of `Chemotaxis.IsClassicalUnlimitedNoCrowd`. -/
@[simp, grind =]
theorem isClassicalUnlimitedNoCrowd_iff (τ β μ k : ℝ) (u v : ℝ → ℝ → ℝ) :
    IsClassicalUnlimitedNoCrowd τ β μ k u v ↔
      IsSmoothPositiveField u ∧ IsSmoothPositiveField v ∧
        (∀ x t, chemotaxisNoCrowdCellOp τ β μ u v x t = 0) ∧
        (∀ x t, unlimitedSubstrateOp k u v x t = 0) :=
  Iff.rfl

/-- Classical solution predicate for the limited-substrate chemotactic system with crowd effect
($L_{\alpha,3} u = 0$, $L_{\alpha,4} v = 0$). -/
def IsClassicalLimitedChemotaxis (τ β μ γ k : ℝ) (u v : ℝ → ℝ → ℝ) : Prop :=
  IsSmoothPositiveField u ∧ IsSmoothPositiveField v ∧
    (∀ x t, chemotaxisCellOp τ β μ γ u v x t = 0) ∧
    (∀ x t, limitedSubstrateOp k u v x t = 0)

/-- Definitional characterization of `Chemotaxis.IsClassicalLimitedChemotaxis`. -/
theorem isClassicalLimitedChemotaxis_def (τ β μ γ k : ℝ) (u v : ℝ → ℝ → ℝ) :
    IsClassicalLimitedChemotaxis τ β μ γ k u v ↔
      IsSmoothPositiveField u ∧ IsSmoothPositiveField v ∧
        (∀ x t, chemotaxisCellOp τ β μ γ u v x t = 0) ∧
        (∀ x t, limitedSubstrateOp k u v x t = 0) :=
  Iff.rfl

/-- Equivalence characterization of `Chemotaxis.IsClassicalLimitedChemotaxis`. -/
@[simp, grind =]
theorem isClassicalLimitedChemotaxis_iff (τ β μ γ k : ℝ) (u v : ℝ → ℝ → ℝ) :
    IsClassicalLimitedChemotaxis τ β μ γ k u v ↔
      IsSmoothPositiveField u ∧ IsSmoothPositiveField v ∧
        (∀ x t, chemotaxisCellOp τ β μ γ u v x t = 0) ∧
        (∀ x t, limitedSubstrateOp k u v x t = 0) :=
  Iff.rfl

/-- Classical solution predicate for the limited-substrate chemotactic system without crowd effect
($L_3 u = 0$, $L_4 v = 0$). -/
def IsClassicalLimitedNoCrowd (τ β μ k : ℝ) (u v : ℝ → ℝ → ℝ) : Prop :=
  IsSmoothPositiveField u ∧ IsSmoothPositiveField v ∧
    (∀ x t, chemotaxisNoCrowdCellOp τ β μ u v x t = 0) ∧
    (∀ x t, limitedSubstrateOp k u v x t = 0)

/-- Definitional characterization of `Chemotaxis.IsClassicalLimitedNoCrowd`. -/
theorem isClassicalLimitedNoCrowd_def (τ β μ k : ℝ) (u v : ℝ → ℝ → ℝ) :
    IsClassicalLimitedNoCrowd τ β μ k u v ↔
      IsSmoothPositiveField u ∧ IsSmoothPositiveField v ∧
        (∀ x t, chemotaxisNoCrowdCellOp τ β μ u v x t = 0) ∧
        (∀ x t, limitedSubstrateOp k u v x t = 0) :=
  Iff.rfl

/-- Equivalence characterization of `Chemotaxis.IsClassicalLimitedNoCrowd`. -/
@[simp, grind =]
theorem isClassicalLimitedNoCrowd_iff (τ β μ k : ℝ) (u v : ℝ → ℝ → ℝ) :
    IsClassicalLimitedNoCrowd τ β μ k u v ↔
      IsSmoothPositiveField u ∧ IsSmoothPositiveField v ∧
        (∀ x t, chemotaxisNoCrowdCellOp τ β μ u v x t = 0) ∧
        (∀ x t, limitedSubstrateOp k u v x t = 0) :=
  Iff.rfl

/-! ### 4. Decomposition into Divergence Form and Crowd Perturbation -/

/-- Decomposition of the cell-density operator $L_1$ into the divergence-form operator $L_{1,0}$
plus the crowd perturbation $(\gamma \tau - \beta) u \frac{\partial^2 \ln v}{\partial x^2}$ for
smooth positive fields $u$ and $v$. -/
theorem chemotaxisCellOp_eq_noCrowd_add_crowd {τ β μ γ : ℝ} {u v : ℝ → ℝ → ℝ}
    (hu : IsSmoothPositiveField u) (hv : IsSmoothPositiveField v) (x t : ℝ) :
    chemotaxisCellOp τ β μ γ u v x t =
      chemotaxisNoCrowdCellOp τ β μ u v x t +
        (γ * τ - β) * u x t * deriv (deriv (fun y ↦ Real.log (v y t))) x := by
  have hu_diff : DifferentiableAt ℝ (fun y ↦ u y t) x :=
    hu.differentiable_space t x
  have hv_log_diff : DifferentiableAt ℝ (deriv (fun z ↦ Real.log (v z t))) x :=
    (hv.contDiff_log_space t).differentiable_deriv_two x
  have hmul :
      deriv (fun y ↦ u y t * deriv (fun z ↦ Real.log (v z t)) y) x =
        deriv (fun y ↦ u y t) x * deriv (fun z ↦ Real.log (v z t)) x +
          u x t * deriv (deriv (fun z ↦ Real.log (v z t))) x :=
    (hu_diff.hasDerivAt.mul hv_log_diff.hasDerivAt).deriv
  rw [chemotaxisCellOp_def, chemotaxisNoCrowdCellOp_def, hmul]
  ring

/-- At the quorum-sensing balance $\gamma_0 = \tau^{-1}$ (so $\gamma = \beta \tau^{-1}$ and
$\gamma \tau - \beta = 0$ for $\tau \ne 0$), the crowd-effect operator $L_1$ coincides with the
divergence-form operator $L_{1,0}$ on smooth positive fields $u$ and $v$. -/
theorem chemotaxisCellOp_eq_noCrowd_of_quorum {τ β μ γ : ℝ} {u v : ℝ → ℝ → ℝ}
    (hτ : τ ≠ 0) (hγ : γ = crowdCoeff β τ⁻¹)
    (hu : IsSmoothPositiveField u) (hv : IsSmoothPositiveField v) (x t : ℝ) :
    chemotaxisCellOp τ β μ γ u v x t = chemotaxisNoCrowdCellOp τ β μ u v x t := by
  rw [chemotaxisCellOp_eq_noCrowd_add_crowd hu hv x t, hγ, crowdCoeff_def]
  have hzero : β * τ⁻¹ * τ - β = 0 := by
    rw [mul_assoc, inv_mul_cancel₀ hτ, mul_one, sub_self]
  rw [hzero, zero_mul, zero_mul, add_zero]

/-- Equivalence between the unlimited-substrate chemotaxis system with crowd effect and the
no-crowd divergence-form system at the quorum balance $\gamma = \beta \tau^{-1}$ ($\tau \ne 0$). -/
theorem isClassicalUnlimitedChemotaxis_iff_noCrowd_of_quorum {τ β μ γ k : ℝ}
    {u v : ℝ → ℝ → ℝ} (hτ : τ ≠ 0) (hγ : γ = crowdCoeff β τ⁻¹) :
    IsClassicalUnlimitedChemotaxis τ β μ γ k u v ↔
      IsClassicalUnlimitedNoCrowd τ β μ k u v := by
  constructor
  · rintro ⟨hu, hv, hcell, hsub⟩
    refine ⟨hu, hv, fun x t ↦ ?_, hsub⟩
    rw [← chemotaxisCellOp_eq_noCrowd_of_quorum hτ hγ hu hv x t]
    exact hcell x t
  · rintro ⟨hu, hv, hcell, hsub⟩
    refine ⟨hu, hv, fun x t ↦ ?_, hsub⟩
    rw [chemotaxisCellOp_eq_noCrowd_of_quorum hτ hγ hu hv x t]
    exact hcell x t

/-- Equivalence between the limited-substrate chemotaxis system with crowd effect and the
no-crowd divergence-form system at the quorum balance $\gamma = \beta \tau^{-1}$ ($\tau \ne 0$). -/
theorem isClassicalLimitedChemotaxis_iff_noCrowd_of_quorum {τ β μ γ k : ℝ}
    {u v : ℝ → ℝ → ℝ} (hτ : τ ≠ 0) (hγ : γ = crowdCoeff β τ⁻¹) :
    IsClassicalLimitedChemotaxis τ β μ γ k u v ↔
      IsClassicalLimitedNoCrowd τ β μ k u v := by
  constructor
  · rintro ⟨hu, hv, hcell, hsub⟩
    refine ⟨hu, hv, fun x t ↦ ?_, hsub⟩
    rw [← chemotaxisCellOp_eq_noCrowd_of_quorum hτ hγ hu hv x t]
    exact hcell x t
  · rintro ⟨hu, hv, hcell, hsub⟩
    refine ⟨hu, hv, fun x t ↦ ?_, hsub⟩
    rw [chemotaxisCellOp_eq_noCrowd_of_quorum hτ hγ hu hv x t]
    exact hcell x t

/-! ### 5. Traveling-Wave Ansatz and Derivative Bridges -/

/-- Traveling-wave space-time field generated by a one-variable profile $\varphi : \mathbb{R} \to
\mathbb{R}$ and wave speed $c \in \mathbb{R}$ via $(x, t) \mapsto \varphi(x - c t)$. -/
def travelingWave (φ : ℝ → ℝ) (c : ℝ) (x t : ℝ) : ℝ :=
  φ (x - c * t)

/-- Definitional unfolding of `Chemotaxis.travelingWave`. -/
theorem travelingWave_def (φ : ℝ → ℝ) (c x t : ℝ) :
    travelingWave φ c x t = φ (x - c * t) :=
  rfl

/-- Evaluation formula for `Chemotaxis.travelingWave`. -/
@[simp, grind =]
theorem travelingWave_apply (φ : ℝ → ℝ) (c x t : ℝ) :
    travelingWave φ c x t = φ (x - c * t) :=
  rfl

/-- Traveling-band solution predicate: positive band speed $c > 0$ together with traveling-wave
representations $u(x, t) = u_{\mathrm{prof}}(x - c t)$ and
$v(x, t) = v_{\mathrm{prof}}(x - c t)$. -/
def IsTravelingBand (c : ℝ) (u v : ℝ → ℝ → ℝ) (uProf vProf : ℝ → ℝ) : Prop :=
  0 < c ∧ u = travelingWave uProf c ∧ v = travelingWave vProf c

/-- Definitional characterization of `Chemotaxis.IsTravelingBand`. -/
theorem isTravelingBand_def (c : ℝ) (u v : ℝ → ℝ → ℝ) (uProf vProf : ℝ → ℝ) :
    IsTravelingBand c u v uProf vProf ↔
      0 < c ∧ u = travelingWave uProf c ∧ v = travelingWave vProf c :=
  Iff.rfl

/-- Equivalence characterization of `Chemotaxis.IsTravelingBand`. -/
@[simp, grind =]
theorem isTravelingBand_iff (c : ℝ) (u v : ℝ → ℝ → ℝ) (uProf vProf : ℝ → ℝ) :
    IsTravelingBand c u v uProf vProf ↔
      0 < c ∧ u = travelingWave uProf c ∧ v = travelingWave vProf c :=
  Iff.rfl

/-- A strictly positive $C^2$ profile $\varphi : \mathbb{R} \to \mathbb{R}$ induces a smooth
positive traveling-wave field for every wave speed $c \in \mathbb{R}$. -/
theorem isSmoothPositiveField_travelingWave_of_contDiff {φ : ℝ → ℝ} (c : ℝ)
    (hφ : ContDiff ℝ 2 φ) (hpos : ∀ ζ, 0 < φ ζ) :
    IsSmoothPositiveField (travelingWave φ c) := by
  refine ⟨fun x t ↦ hpos (x - c * t), fun t ↦ ?_, fun x ↦ ?_⟩
  · exact hφ.comp (contDiff_id.sub contDiff_const)
  · have hφ_diff : Differentiable ℝ φ := hφ.differentiable (by norm_num)
    exact hφ_diff.comp
      ((differentiable_const x).sub ((differentiable_const c).mul differentiable_id))

/-- Time derivative of a traveling wave: $\partial_t [\varphi(x - c t)] = -c \varphi'(x - c t)$. -/
theorem deriv_time_travelingWave (φ : ℝ → ℝ) (c x t : ℝ) :
    deriv (fun s ↦ travelingWave φ c x s) t = -c * deriv φ (x - c * t) := by
  have h1 : (fun s ↦ travelingWave φ c x s) = fun s ↦ (fun y ↦ φ (x - y)) (c * s) := rfl
  rw [h1, deriv_comp_mul_left c (fun y ↦ φ (x - y)) t, deriv_comp_const_sub]
  simp [smul_eq_mul]

/-- First spatial derivative of a traveling wave:
$\partial_x [\varphi(x - c t)] = \varphi'(x - c t)$. -/
theorem deriv_space_travelingWave (φ : ℝ → ℝ) (c x t : ℝ) :
    deriv (fun y ↦ travelingWave φ c y t) x = deriv φ (x - c * t) := by
  simpa [travelingWave_def] using deriv_comp_sub_const φ (c * t) x

/-- Second spatial derivative of a traveling wave:
$\partial_{xx} [\varphi(x - c t)] = \varphi''(x - c t)$. -/
theorem deriv_deriv_space_travelingWave (φ : ℝ → ℝ) (c x t : ℝ) :
    deriv (deriv (fun y ↦ travelingWave φ c y t)) x = deriv (deriv φ) (x - c * t) := by
  have hfun : (deriv fun y ↦ travelingWave φ c y t) = fun y ↦ deriv φ (y - c * t) := by
    ext y
    exact deriv_space_travelingWave φ c y t
  rw [hfun]
  exact deriv_comp_sub_const (deriv φ) (c * t) x

/-- First spatial derivative of the logarithm of a traveling wave:
$\partial_x [\ln(\varphi(x - c t))] = (\ln \circ \varphi)'(x - c t)$. -/
theorem deriv_space_log_travelingWave (φ : ℝ → ℝ) (c x t : ℝ) :
    deriv (fun y ↦ Real.log (travelingWave φ c y t)) x =
      deriv (fun z ↦ Real.log (φ z)) (x - c * t) := by
  simpa [travelingWave_def] using deriv_comp_sub_const (fun z ↦ Real.log (φ z)) (c * t) x

/-- Second spatial derivative of the logarithm of a traveling wave:
$\partial_{xx} [\ln(\varphi(x - c t))] = (\ln \circ \varphi)''(x - c t)$. -/
theorem deriv_deriv_space_log_travelingWave (φ : ℝ → ℝ) (c x t : ℝ) :
    deriv (deriv (fun y ↦ Real.log (travelingWave φ c y t))) x =
      deriv (deriv (fun z ↦ Real.log (φ z))) (x - c * t) := by
  have hfun : (deriv fun y ↦ Real.log (travelingWave φ c y t)) =
      fun y ↦ deriv (fun z ↦ Real.log (φ z)) (y - c * t) := by
    ext y
    exact deriv_space_log_travelingWave φ c y t
  rw [hfun]
  exact deriv_comp_sub_const (deriv fun z ↦ Real.log (φ z)) (c * t) x

/-! ### 6. Traveling-Wave Operator Reductions and PDE-to-ODE Equivalences -/

/-- Reduction of `Chemotaxis.chemotaxisCellOp` along the traveling-wave ansatz, matching the
negated left-hand side of the reduced ODE for $L_1$ and $L_{\alpha,3}$. -/
theorem chemotaxisCellOp_travelingWave (τ β μ γ c : ℝ) (uProf vProf : ℝ → ℝ) (x t : ℝ) :
    chemotaxisCellOp τ β μ γ (travelingWave uProf c) (travelingWave vProf c) x t =
      -(τ * c * deriv uProf (x - c * t) -
        β * deriv (fun z ↦ Real.log (vProf z)) (x - c * t) * deriv uProf (x - c * t) +
        (μ / 2) * deriv (deriv uProf) (x - c * t) -
        τ * γ * uProf (x - c * t) * deriv (deriv (fun z ↦ Real.log (vProf z))) (x - c * t)) := by
  rw [chemotaxisCellOp_def, deriv_time_travelingWave, deriv_space_log_travelingWave,
    deriv_space_travelingWave, deriv_deriv_space_travelingWave,
    deriv_deriv_space_log_travelingWave, travelingWave_def]
  ring

/-- Reduction of `Chemotaxis.chemotaxisNoCrowdCellOp` along the traveling-wave ansatz in
logarithmic-derivative divergence form, matching the negated left-hand side of $L_3$. -/
theorem chemotaxisNoCrowdCellOp_travelingWave (τ β μ c : ℝ) (uProf vProf : ℝ → ℝ) (x t : ℝ) :
    chemotaxisNoCrowdCellOp τ β μ (travelingWave uProf c) (travelingWave vProf c) x t =
      -(τ * c * deriv uProf (x - c * t) -
        β * deriv (fun z ↦ uProf z * deriv (fun w ↦ Real.log (vProf w)) z) (x - c * t) +
        (μ / 2) * deriv (deriv uProf) (x - c * t)) := by
  have hprod :
      (fun y ↦ travelingWave uProf c y t *
          deriv (fun z ↦ Real.log (travelingWave vProf c z t)) y) =
        fun y ↦ (fun z ↦ uProf z * deriv (fun w ↦ Real.log (vProf w)) z) (y - c * t) := by
    ext y
    rw [travelingWave_def, deriv_space_log_travelingWave]
  have hderiv :
      deriv (fun y ↦ (fun z ↦ uProf z * deriv (fun w ↦ Real.log (vProf w)) z) (y - c * t)) x =
        deriv (fun z ↦ uProf z * deriv (fun w ↦ Real.log (vProf w)) z) (x - c * t) :=
    deriv_comp_sub_const (fun z ↦ uProf z * deriv (fun w ↦ Real.log (vProf w)) z) (c * t) x
  rw [chemotaxisNoCrowdCellOp_def, deriv_time_travelingWave, hprod, hderiv,
    deriv_deriv_space_travelingWave]
  ring

/-- Reduction of `Chemotaxis.chemotaxisNoCrowdCellOp` along the traveling-wave ansatz in
reciprocal-derivative divergence form $(u v^{-1} v')'$ when $v_{\mathrm{prof}}$ is positive and
differentiable everywhere, matching the negated left-hand side of $L_{1,0}$. -/
theorem chemotaxisNoCrowdCellOp_travelingWave_of_pos {vProf : ℝ → ℝ}
    (hv_pos : ∀ z, 0 < vProf z) (hv_diff : Differentiable ℝ vProf)
    (τ β μ c : ℝ) (uProf : ℝ → ℝ) (x t : ℝ) :
    chemotaxisNoCrowdCellOp τ β μ (travelingWave uProf c) (travelingWave vProf c) x t =
      -(τ * c * deriv uProf (x - c * t) -
        β * deriv (fun z ↦ uProf z * (vProf z)⁻¹ * deriv vProf z) (x - c * t) +
        (μ / 2) * deriv (deriv uProf) (x - c * t)) := by
  have hlog :
      (fun z ↦ uProf z * deriv (fun w ↦ Real.log (vProf w)) z) =
        fun z ↦ uProf z * (vProf z)⁻¹ * deriv vProf z := by
    ext z
    rw [deriv.log (hv_diff z) (hv_pos z).ne', div_eq_inv_mul, mul_assoc]
  rw [chemotaxisNoCrowdCellOp_travelingWave, hlog]

/-- Reduction of `Chemotaxis.unlimitedSubstrateOp` along the traveling-wave ansatz, matching the
negated left-hand side of $L_2$ and $L_{2,0}$. -/
theorem unlimitedSubstrateOp_travelingWave (k c : ℝ) (uProf vProf : ℝ → ℝ) (x t : ℝ) :
    unlimitedSubstrateOp k (travelingWave uProf c) (travelingWave vProf c) x t =
      -(c * deriv vProf (x - c * t) - k * uProf (x - c * t)) := by
  rw [unlimitedSubstrateOp_def, deriv_time_travelingWave, travelingWave_def]
  ring

/-- Reduction of `Chemotaxis.limitedSubstrateOp` along the traveling-wave ansatz, matching the
negated left-hand side of $L_{\alpha,4}$ and $L_4$. -/
theorem limitedSubstrateOp_travelingWave (k c : ℝ) (uProf vProf : ℝ → ℝ) (x t : ℝ) :
    limitedSubstrateOp k (travelingWave uProf c) (travelingWave vProf c) x t =
      -(c * deriv vProf (x - c * t) - k * uProf (x - c * t) * vProf (x - c * t)) := by
  rw [limitedSubstrateOp_def, deriv_time_travelingWave, travelingWave_def, travelingWave_def]
  ring

private lemma forall_sub_mul_eq_zero_iff (f : ℝ → ℝ) {c : ℝ} (hc : c ≠ 0) :
    (∀ x t, f (x - c * t) = 0) ↔ ∀ ζ, f ζ = 0 := by
  refine ⟨fun h ζ ↦ ?_, fun h x t ↦ h _⟩
  have hz := h 0 (-ζ / c)
  rwa [zero_sub, neg_div, mul_neg, neg_neg, mul_div_cancel₀ _ hc] at hz

private lemma travelingWave_system_iff
    {cellOp subOp : (ℝ → ℝ → ℝ) → (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ}
    (cellOde subOde : ℝ → ℝ) {c : ℝ} {uProf vProf : ℝ → ℝ}
    (hc : 0 < c) (hu : ContDiff ℝ 2 uProf) (hv : ContDiff ℝ 2 vProf)
    (hu_pos : ∀ ζ, 0 < uProf ζ) (hv_pos : ∀ ζ, 0 < vProf ζ)
    (hcell : ∀ x t,
      cellOp (travelingWave uProf c) (travelingWave vProf c) x t = -cellOde (x - c * t))
    (hsub : ∀ x t,
      subOp (travelingWave uProf c) (travelingWave vProf c) x t = -subOde (x - c * t)) :
    (IsSmoothPositiveField (travelingWave uProf c) ∧
        IsSmoothPositiveField (travelingWave vProf c) ∧
        (∀ x t, cellOp (travelingWave uProf c) (travelingWave vProf c) x t = 0) ∧
        (∀ x t, subOp (travelingWave uProf c) (travelingWave vProf c) x t = 0)) ↔
      (∀ ζ, cellOde ζ = 0) ∧ (∀ ζ, subOde ζ = 0) := by
  have hcell_iff :
      (∀ x t, cellOp (travelingWave uProf c) (travelingWave vProf c) x t = 0) ↔
        ∀ ζ, cellOde ζ = 0 := by
    simp only [hcell, neg_eq_zero]
    exact forall_sub_mul_eq_zero_iff cellOde hc.ne'
  have hsub_iff :
      (∀ x t, subOp (travelingWave uProf c) (travelingWave vProf c) x t = 0) ↔
        ∀ ζ, subOde ζ = 0 := by
    simp only [hsub, neg_eq_zero]
    exact forall_sub_mul_eq_zero_iff subOde hc.ne'
  constructor
  · rintro ⟨_, _, h1, h2⟩
    exact ⟨hcell_iff.mp h1, hsub_iff.mp h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨isSmoothPositiveField_travelingWave_of_contDiff c hu hu_pos,
      isSmoothPositiveField_travelingWave_of_contDiff c hv hv_pos,
      hcell_iff.mpr h1, hsub_iff.mpr h2⟩

/-- Full equivalence between the unlimited-substrate no-crowd PDE system and its reduced
traveling-wave ODE system for positive $C^2$ profiles and speed $c > 0$. -/
theorem isClassicalUnlimitedNoCrowd_travelingWave_iff {τ β μ k c : ℝ} {uProf vProf : ℝ → ℝ}
    (hc : 0 < c) (hu : ContDiff ℝ 2 uProf) (hv : ContDiff ℝ 2 vProf)
    (hu_pos : ∀ ζ, 0 < uProf ζ) (hv_pos : ∀ ζ, 0 < vProf ζ) :
    IsClassicalUnlimitedNoCrowd τ β μ k (travelingWave uProf c) (travelingWave vProf c) ↔
      (∀ ζ, τ * c * deriv uProf ζ -
        β * deriv (fun z ↦ uProf z * (vProf z)⁻¹ * deriv vProf z) ζ +
        (μ / 2) * deriv (deriv uProf) ζ = 0) ∧
      (∀ ζ, c * deriv vProf ζ - k * uProf ζ = 0) := by
  rw [isClassicalUnlimitedNoCrowd_def]
  have hv_diff : Differentiable ℝ vProf := hv.differentiable (by norm_num)
  exact travelingWave_system_iff
    (cellOde := fun ζ ↦ τ * c * deriv uProf ζ -
      β * deriv (fun z ↦ uProf z * (vProf z)⁻¹ * deriv vProf z) ζ +
      (μ / 2) * deriv (deriv uProf) ζ)
    (subOde := fun ζ ↦ c * deriv vProf ζ - k * uProf ζ)
    hc hu hv hu_pos hv_pos
    (chemotaxisNoCrowdCellOp_travelingWave_of_pos hv_pos hv_diff τ β μ c uProf)
    (unlimitedSubstrateOp_travelingWave k c uProf vProf)

/-- Full equivalence between the unlimited-substrate chemotaxis PDE system with crowd effect and
its reduced traveling-wave ODE system for positive $C^2$ profiles and speed $c > 0$. -/
theorem isClassicalUnlimitedChemotaxis_travelingWave_iff {τ β μ γ k c : ℝ}
    {uProf vProf : ℝ → ℝ} (hc : 0 < c) (hu : ContDiff ℝ 2 uProf) (hv : ContDiff ℝ 2 vProf)
    (hu_pos : ∀ ζ, 0 < uProf ζ) (hv_pos : ∀ ζ, 0 < vProf ζ) :
    IsClassicalUnlimitedChemotaxis τ β μ γ k
        (travelingWave uProf c) (travelingWave vProf c) ↔
      (∀ ζ, τ * c * deriv uProf ζ -
        β * deriv (fun z ↦ Real.log (vProf z)) ζ * deriv uProf ζ +
        (μ / 2) * deriv (deriv uProf) ζ -
        τ * γ * uProf ζ * deriv (deriv (fun z ↦ Real.log (vProf z))) ζ = 0) ∧
      (∀ ζ, c * deriv vProf ζ - k * uProf ζ = 0) := by
  rw [isClassicalUnlimitedChemotaxis_def]
  exact travelingWave_system_iff
    (cellOde := fun ζ ↦ τ * c * deriv uProf ζ -
      β * deriv (fun z ↦ Real.log (vProf z)) ζ * deriv uProf ζ +
      (μ / 2) * deriv (deriv uProf) ζ -
      τ * γ * uProf ζ * deriv (deriv (fun z ↦ Real.log (vProf z))) ζ)
    (subOde := fun ζ ↦ c * deriv vProf ζ - k * uProf ζ)
    hc hu hv hu_pos hv_pos
    (chemotaxisCellOp_travelingWave τ β μ γ c uProf vProf)
    (unlimitedSubstrateOp_travelingWave k c uProf vProf)

/-- Full equivalence between the limited-substrate chemotaxis PDE system with crowd effect and its
reduced traveling-wave ODE system for positive $C^2$ profiles and speed $c > 0$. -/
theorem isClassicalLimitedChemotaxis_travelingWave_iff {τ β μ γ k c : ℝ}
    {uProf vProf : ℝ → ℝ} (hc : 0 < c) (hu : ContDiff ℝ 2 uProf) (hv : ContDiff ℝ 2 vProf)
    (hu_pos : ∀ ζ, 0 < uProf ζ) (hv_pos : ∀ ζ, 0 < vProf ζ) :
    IsClassicalLimitedChemotaxis τ β μ γ k
        (travelingWave uProf c) (travelingWave vProf c) ↔
      (∀ ζ, τ * c * deriv uProf ζ -
        β * deriv (fun z ↦ Real.log (vProf z)) ζ * deriv uProf ζ +
        (μ / 2) * deriv (deriv uProf) ζ -
        τ * γ * uProf ζ * deriv (deriv (fun z ↦ Real.log (vProf z))) ζ = 0) ∧
      (∀ ζ, c * deriv vProf ζ - k * uProf ζ * vProf ζ = 0) := by
  rw [isClassicalLimitedChemotaxis_def]
  exact travelingWave_system_iff
    (cellOde := fun ζ ↦ τ * c * deriv uProf ζ -
      β * deriv (fun z ↦ Real.log (vProf z)) ζ * deriv uProf ζ +
      (μ / 2) * deriv (deriv uProf) ζ -
      τ * γ * uProf ζ * deriv (deriv (fun z ↦ Real.log (vProf z))) ζ)
    (subOde := fun ζ ↦ c * deriv vProf ζ - k * uProf ζ * vProf ζ)
    hc hu hv hu_pos hv_pos
    (chemotaxisCellOp_travelingWave τ β μ γ c uProf vProf)
    (limitedSubstrateOp_travelingWave k c uProf vProf)

/-- Full equivalence between the limited-substrate no-crowd PDE system and its reduced
traveling-wave ODE system for positive $C^2$ profiles and speed $c > 0$. -/
theorem isClassicalLimitedNoCrowd_travelingWave_iff {τ β μ k c : ℝ} {uProf vProf : ℝ → ℝ}
    (hc : 0 < c) (hu : ContDiff ℝ 2 uProf) (hv : ContDiff ℝ 2 vProf)
    (hu_pos : ∀ ζ, 0 < uProf ζ) (hv_pos : ∀ ζ, 0 < vProf ζ) :
    IsClassicalLimitedNoCrowd τ β μ k (travelingWave uProf c) (travelingWave vProf c) ↔
      (∀ ζ, τ * c * deriv uProf ζ -
        β * deriv (fun z ↦ uProf z * deriv (fun w ↦ Real.log (vProf w)) z) ζ +
        (μ / 2) * deriv (deriv uProf) ζ = 0) ∧
      (∀ ζ, c * deriv vProf ζ - k * uProf ζ * vProf ζ = 0) := by
  rw [isClassicalLimitedNoCrowd_def]
  exact travelingWave_system_iff
    (cellOde := fun ζ ↦ τ * c * deriv uProf ζ -
      β * deriv (fun z ↦ uProf z * deriv (fun w ↦ Real.log (vProf w)) z) ζ +
      (μ / 2) * deriv (deriv uProf) ζ)
    (subOde := fun ζ ↦ c * deriv vProf ζ - k * uProf ζ * vProf ζ)
    hc hu hv hu_pos hv_pos
    (chemotaxisNoCrowdCellOp_travelingWave τ β μ c uProf vProf)
    (limitedSubstrateOp_travelingWave k c uProf vProf)

/-! ### 7. Sanity Witnesses -/

/-- Any positive constant space-time field is smooth and positive. -/
theorem isSmoothPositiveField_const {a : ℝ} (ha : 0 < a) :
    IsSmoothPositiveField (fun _ _ ↦ a) :=
  ⟨fun _ _ ↦ ha, fun _ ↦ contDiff_const, fun _ ↦ differentiable_const _⟩

/-- Non-triviality sanity check: positive constant concentrations cannot solve the unlimited
chemotaxis system without crowd effect when the consumption rate $k$ is positive. -/
theorem not_isClassicalUnlimitedNoCrowd_const_of_pos {τ β μ k u₀ v₀ : ℝ}
    (hk : 0 < k) (hu₀ : 0 < u₀) :
    ¬ IsClassicalUnlimitedNoCrowd τ β μ k (fun _ _ ↦ u₀) (fun _ _ ↦ v₀) := by
  rintro ⟨_, _, _, hsub⟩
  have h0 := hsub 0 0
  rw [unlimitedSubstrateOp_def, deriv_const, zero_add] at h0
  have hpos : 0 < k * u₀ := mul_pos hk hu₀
  linarith

/-- Non-triviality sanity check: positive constant concentrations cannot solve the limited
chemotaxis system without crowd effect when $k > 0$, $u_0 > 0$, and $v_0 > 0$. -/
theorem not_isClassicalLimitedNoCrowd_const_of_pos {τ β μ k u₀ v₀ : ℝ}
    (hk : 0 < k) (hu₀ : 0 < u₀) (hv₀ : 0 < v₀) :
    ¬ IsClassicalLimitedNoCrowd τ β μ k (fun _ _ ↦ u₀) (fun _ _ ↦ v₀) := by
  rintro ⟨_, _, _, hsub⟩
  have h0 := hsub 0 0
  rw [limitedSubstrateOp_def, deriv_const, zero_add] at h0
  have hpos : 0 < k * u₀ * v₀ := mul_pos (mul_pos hk hu₀) hv₀
  linarith

end Papers.arxiv_2201_12980.Chemotaxis

end

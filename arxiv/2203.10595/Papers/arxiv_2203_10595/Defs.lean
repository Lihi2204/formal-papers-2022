/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuhki Hosoya, "On the Fragility of the
   Basis on the Hamilton-Jacobi-Bellman Equation in Economic Dynamics", arXiv:2203.10595 (v4),
   https://arxiv.org/abs/2203.10595, DOI: https://doi.org/10.1016/j.jmateco.2024.102940.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Caratheodory
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Topology.Semicontinuity.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# Core Definitions for the Ramsey--Cass--Koopmans Model and HJB Equation

Model primitives, extended discounted utility functional, admissible accumulation-consumption
pairs, optimal solutions, value function, and classical and viscosity solution concepts for the
stationary Hamilton--Jacobi--Bellman (HJB) equation in continuous-time optimal growth.

## Main declarations

* `Papers.arxiv_2203_10595.AssumptionR`, `AssumptionU`, `AssumptionF`:
  standing assumptions on the discount rate $\rho$, instantaneous utility $u$, and production
  function $f$.
* `Papers.arxiv_2203_10595.posDiscountedIntegral`, `negDiscountedIntegral`,
  `IntegralDefined`, `discountedUtility`:
  extended Lebesgue integral $\int_0^\infty e^{-\rho t} u(c(t))\,dt \in [-\infty, +\infty]$.
* `Papers.arxiv_2203_10595.IsAdmissible`, `valueFunction`, `valueFunctionReal`,
  `IsOptimalSolution`:
  admissible set $A_k$, value function $\bar{V}(k)$, and optimal trajectories.
* `Papers.arxiv_2203_10595.hjbHamiltonian`, `IsClassicalHJBSolution`,
  `IsViscosityHJBSubsolution`, `IsViscosityHJBSupersolution`, `IsViscosityHJBSolution`,
  `IsViscosityHJBSolution.hjbHamiltonian_deriv_eq_of_differentiableAt`:
  HJB Hamiltonian, classical/viscosity solution concepts, and differentiability identity.

## Source correspondence

* `main.tex` (`arXiv:2203.10595v4`):
  , , `Assumption R`, `Assumption U`, `Assumption F`,
  Appendix Subsection A.1.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2203_10595

section ModelAssumptions

/-- **Assumption R.** The discount rate $\rho$ is strictly positive. -/
@[expose] def AssumptionR (ρ : ℝ) : Prop := 0 < ρ

theorem assumptionR_def (ρ : ℝ) : AssumptionR ρ = (0 < ρ) := rfl

theorem assumptionR_iff {ρ : ℝ} : AssumptionR ρ ↔ 0 < ρ := Iff.rfl

/-- **Assumption U.** The instantaneous utility $u : \mathbb{R}_+ \to \mathbb{R} \cup \{-\infty\}$
is finite on $\mathbb{R}_{++}$, continuous, concave, and nondecreasing on $\mathbb{R}_+$, and
continuously differentiable on $\mathbb{R}_{++}$. -/
@[expose] def AssumptionU (u : ℝ → EReal) : Prop :=
  (∀ c ≥ 0, u c < ⊤) ∧
  (∀ c > 0, ⊥ < u c) ∧
  ContinuousOn u (Ici 0) ∧
  ConcaveOn ℝ (Ioi 0) (fun c ↦ (u c).toReal) ∧
  (∀ (c₁ c₂ a b : ℝ), 0 ≤ c₁ → 0 ≤ c₂ → 0 ≤ a → 0 ≤ b → a + b = 1 →
    (a : EReal) * u c₁ + (b : EReal) * u c₂ ≤ u (a * c₁ + b * c₂)) ∧
  MonotoneOn u (Ici 0) ∧
  ContDiffOn ℝ 1 (fun c ↦ (u c).toReal) (Ioi 0)

theorem assumptionU_iff {u : ℝ → EReal} :
    AssumptionU u ↔
      (∀ c ≥ 0, u c < ⊤) ∧
      (∀ c > 0, ⊥ < u c) ∧
      ContinuousOn u (Ici 0) ∧
      ConcaveOn ℝ (Ioi 0) (fun c ↦ (u c).toReal) ∧
      (∀ (c₁ c₂ a b : ℝ), 0 ≤ c₁ → 0 ≤ c₂ → 0 ≤ a → 0 ≤ b → a + b = 1 →
        (a : EReal) * u c₁ + (b : EReal) * u c₂ ≤ u (a * c₁ + b * c₂)) ∧
      MonotoneOn u (Ici 0) ∧
      ContDiffOn ℝ 1 (fun c ↦ (u c).toReal) (Ioi 0) := Iff.rfl

theorem AssumptionU.lt_top {u : ℝ → EReal} (hu : AssumptionU u) {c : ℝ} (hc : 0 ≤ c) :
    u c < ⊤ := hu.1 c hc

theorem AssumptionU.bot_lt {u : ℝ → EReal} (hu : AssumptionU u) {c : ℝ} (hc : 0 < c) :
    ⊥ < u c := hu.2.1 c hc

theorem AssumptionU.coe_toReal {u : ℝ → EReal} (hu : AssumptionU u) {c : ℝ} (hc : 0 < c) :
    ((u c).toReal : EReal) = u c :=
  EReal.coe_toReal (hu.lt_top hc.le).ne (hu.bot_lt hc).ne'

theorem AssumptionU.continuousOn {u : ℝ → EReal} (hu : AssumptionU u) :
    ContinuousOn u (Ici 0) := hu.2.2.1

theorem AssumptionU.concaveOn_toReal {u : ℝ → EReal} (hu : AssumptionU u) :
    ConcaveOn ℝ (Ioi 0) (fun c ↦ (u c).toReal) := hu.2.2.2.1

theorem AssumptionU.ereal_concave {u : ℝ → EReal} (hu : AssumptionU u)
    {c₁ c₂ a b : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) :
    (a : EReal) * u c₁ + (b : EReal) * u c₂ ≤ u (a * c₁ + b * c₂) :=
  hu.2.2.2.2.1 c₁ c₂ a b hc₁ hc₂ ha hb hab

theorem AssumptionU.monotoneOn {u : ℝ → EReal} (hu : AssumptionU u) :
    MonotoneOn u (Ici 0) := hu.2.2.2.2.2.1

theorem AssumptionU.contDiffOn_toReal {u : ℝ → EReal} (hu : AssumptionU u) :
    ContDiffOn ℝ 1 (fun c ↦ (u c).toReal) (Ioi 0) := hu.2.2.2.2.2.2

/-- **Assumption F.** The production function $f : \mathbb{R}_+ \to \mathbb{R}$ is continuous and
concave on $\mathbb{R}_+$ with $f(0) = 0$. -/
@[expose] def AssumptionF (f : ℝ → ℝ) : Prop :=
  ContinuousOn f (Ici 0) ∧ ConcaveOn ℝ (Ici 0) f ∧ f 0 = 0

theorem assumptionF_iff {f : ℝ → ℝ} :
    AssumptionF f ↔ ContinuousOn f (Ici 0) ∧ ConcaveOn ℝ (Ici 0) f ∧ f 0 = 0 := Iff.rfl

theorem AssumptionF.continuousOn {f : ℝ → ℝ} (hf : AssumptionF f) : ContinuousOn f (Ici 0) :=
  hf.1

theorem AssumptionF.concaveOn {f : ℝ → ℝ} (hf : AssumptionF f) : ConcaveOn ℝ (Ici 0) f :=
  hf.2.1

theorem AssumptionF.apply_zero {f : ℝ → ℝ} (hf : AssumptionF f) : f 0 = 0 := hf.2.2

end ModelAssumptions

section DiscountedUtility

/-- Positive part $\int_0^\infty e^{-\rho t} u(c(t))^+\,dt \in [0, +\infty]$ of the discounted
utility integral. -/
@[expose] noncomputable def posDiscountedIntegral (ρ : ℝ) (u : ℝ → EReal) (c : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-ρ * t)) * (u (c t)).toENNReal

theorem posDiscountedIntegral_def (ρ : ℝ) (u : ℝ → EReal) (c : ℝ → ℝ) :
    posDiscountedIntegral ρ u c =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-ρ * t)) * (u (c t)).toENNReal := rfl

/-- Negative part $\int_0^\infty e^{-\rho t} u(c(t))^-\,dt \in [0, +\infty]$ of the discounted
utility integral. -/
@[expose] noncomputable def negDiscountedIntegral (ρ : ℝ) (u : ℝ → EReal) (c : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-ρ * t)) * (-u (c t)).toENNReal

theorem negDiscountedIntegral_def (ρ : ℝ) (u : ℝ → EReal) (c : ℝ → ℝ) :
    negDiscountedIntegral ρ u c =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-ρ * t)) * (-u (c t)).toENNReal := rfl

/-- The extended Lebesgue integral $\int_0^\infty e^{-\rho t} u(c(t))\,dt$ is defined in
$[-\infty, +\infty]$: $t \mapsto u(c(t))$ is measurable and the positive and negative discounted
parts are not both $+\infty$. -/
@[expose] def IntegralDefined (ρ : ℝ) (u : ℝ → EReal) (c : ℝ → ℝ) : Prop :=
  Measurable (fun t ↦ u (c t)) ∧
    (posDiscountedIntegral ρ u c < ⊤ ∨ negDiscountedIntegral ρ u c < ⊤)

theorem integralDefined_iff {ρ : ℝ} {u : ℝ → EReal} {c : ℝ → ℝ} :
    IntegralDefined ρ u c ↔
      Measurable (fun t ↦ u (c t)) ∧
        (posDiscountedIntegral ρ u c < ⊤ ∨ negDiscountedIntegral ρ u c < ⊤) := Iff.rfl

theorem IntegralDefined.measurable {ρ : ℝ} {u : ℝ → EReal} {c : ℝ → ℝ}
    (h : IntegralDefined ρ u c) : Measurable (fun t ↦ u (c t)) := h.1

theorem IntegralDefined.pos_or_neg_lt_top {ρ : ℝ} {u : ℝ → EReal} {c : ℝ → ℝ}
    (h : IntegralDefined ρ u c) :
    posDiscountedIntegral ρ u c < ⊤ ∨ negDiscountedIntegral ρ u c < ⊤ := h.2

/-- Value $\int_0^\infty e^{-\rho t} u(c(t))\,dt \in [-\infty, +\infty]$ of the discounted utility
integral as the difference of its positive and negative parts in `EReal`. -/
@[expose] noncomputable def discountedUtility (ρ : ℝ) (u : ℝ → EReal) (c : ℝ → ℝ) : EReal :=
  (posDiscountedIntegral ρ u c : EReal) - (negDiscountedIntegral ρ u c : EReal)

/-- Definitional unfolding of `discountedUtility`. -/
theorem discountedUtility_def (ρ : ℝ) (u : ℝ → EReal) (c : ℝ → ℝ) :
    discountedUtility ρ u c =
      (posDiscountedIntegral ρ u c : EReal) - (negDiscountedIntegral ρ u c : EReal) := rfl

private lemma toENNReal_neg_eq_zero_of_nonneg {x : EReal} (hx : 0 ≤ x) :
    (-x).toENNReal = 0 := by
  cases x with
  | bot => simp at hx
  | top => simp
  | coe r =>
    have hr : 0 ≤ r := EReal.coe_nonneg.mp hx
    change ENNReal.ofReal (-r) = 0
    exact ENNReal.ofReal_of_nonpos (neg_nonpos.mpr hr)

private lemma toENNReal_mono_ereal {x y : EReal} (hxy : x ≤ y) :
    x.toENNReal ≤ y.toENNReal := by
  cases x with
  | bot => simp
  | top =>
    have hy : y = ⊤ := top_le_iff.mp hxy
    subst hy; simp
  | coe a =>
    cases y with
    | bot => simp at hxy
    | top => simp
    | coe b =>
      exact ENNReal.ofReal_le_ofReal (EReal.coe_le_coe_iff.mp hxy)

private lemma toENNReal_neg_anti_ereal {x y : EReal} (hxy : x ≤ y) :
    (-y).toENNReal ≤ (-x).toENNReal := by
  cases x with
  | bot => simp
  | top =>
    have hy : y = ⊤ := top_le_iff.mp hxy
    subst hy; simp
  | coe a =>
    cases y with
    | bot => simp at hxy
    | top => simp
    | coe b =>
      exact ENNReal.ofReal_le_ofReal (neg_le_neg (EReal.coe_le_coe_iff.mp hxy))

/-- When $u(c(t)) \ge 0$ for all $t \ge 0$ and $t \mapsto u(c(t))$ is measurable,
`IntegralDefined` holds automatically and `discountedUtility` equals `posDiscountedIntegral`. -/
theorem integralDefined_of_nonneg {ρ : ℝ} {u : ℝ → EReal} {c : ℝ → ℝ}
    (hmeas : Measurable (fun t ↦ u (c t))) (hnn : ∀ t > 0, 0 ≤ u (c t)) :
    IntegralDefined ρ u c := by
  refine ⟨hmeas, Or.inr ?_⟩
  have hzero : negDiscountedIntegral ρ u c = 0 := by
    dsimp [negDiscountedIntegral]
    have hae : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
        ENNReal.ofReal (Real.exp (-ρ * t)) * (-u (c t)).toENNReal = 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [toENNReal_neg_eq_zero_of_nonneg (hnn t ht), mul_zero]
    rw [lintegral_congr_ae hae, lintegral_zero]
  simp [hzero]

theorem discountedUtility_eq_pos_of_nonneg {ρ : ℝ} {u : ℝ → EReal} {c : ℝ → ℝ}
    (hnn : ∀ t > 0, 0 ≤ u (c t)) :
    discountedUtility ρ u c = (posDiscountedIntegral ρ u c : EReal) := by
  have hzero : negDiscountedIntegral ρ u c = 0 := by
    dsimp [negDiscountedIntegral]
    have hae : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
        ENNReal.ofReal (Real.exp (-ρ * t)) * (-u (c t)).toENNReal = 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [toENNReal_neg_eq_zero_of_nonneg (hnn t ht), mul_zero]
    rw [lintegral_congr_ae hae, lintegral_zero]
  simp [discountedUtility, hzero]

/-- Monotonicity of `discountedUtility` in the consumption path when `u` is monotone on `Ici 0`. -/
theorem discountedUtility_mono {ρ : ℝ} {u : ℝ → EReal} {c₁ c₂ : ℝ → ℝ}
    (hu : MonotoneOn u (Ici 0)) (hc₁ : ∀ t > 0, 0 ≤ c₁ t) (hc₂ : ∀ t > 0, 0 ≤ c₂ t)
    (hle : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), c₁ t ≤ c₂ t) :
    discountedUtility ρ u c₁ ≤ discountedUtility ρ u c₂ := by
  have hpos_le : posDiscountedIntegral ρ u c₁ ≤ posDiscountedIntegral ρ u c₂ := by
    refine lintegral_mono_ae ?_
    filter_upwards [hle, ae_restrict_mem measurableSet_Ioi] with t ht_le ht0
    gcongr
    exact toENNReal_mono_ereal (hu (hc₁ t ht0) (hc₂ t ht0) ht_le)
  have hneg_ge : negDiscountedIntegral ρ u c₂ ≤ negDiscountedIntegral ρ u c₁ := by
    refine lintegral_mono_ae ?_
    filter_upwards [hle, ae_restrict_mem measurableSet_Ioi] with t ht_le ht0
    gcongr
    exact toENNReal_neg_anti_ereal (hu (hc₁ t ht0) (hc₂ t ht0) ht_le)
  exact EReal.sub_le_sub (by exact_mod_cast hpos_le) (by exact_mod_cast hneg_ge)

end DiscountedUtility

section AdmissibleAndValue

/-- **Admissible accumulation-consumption pairs $A_{k_0}$.**
A pair $(k, c)$ on $\mathbb{R}_+$ belongs to $A_{k_0}$ if $k(t) \ge 0$ and $c(t) \ge 0$ for all
$t \ge 0$, $k$ is absolutely continuous on every compact interval $[0, T]$, $c$ is locally
integrable on $\mathbb{R}_+$, $\int_0^\infty e^{-\rho t} u(c(t))\,dt$ is defined,
$\dot{k}(t) = f(k(t)) - c(t)$ for almost every $t > 0$, and $k(0) = k_0$. -/
@[expose] def IsAdmissible (ρ : ℝ) (u : ℝ → EReal) (f : ℝ → ℝ) (k₀ : ℝ) (k c : ℝ → ℝ) : Prop :=
  (∀ t ≥ 0, 0 ≤ k t) ∧
  (∀ t ≥ 0, 0 ≤ c t) ∧
  (∀ T > 0, AbsolutelyContinuousOnInterval k 0 T) ∧
  LocallyIntegrableOn c (Ici 0) ∧
  IntegralDefined ρ u c ∧
  (∀ᵐ t ∂volume.restrict (Ioi 0), HasDerivAt k (f (k t) - c t) t) ∧
  k 0 = k₀

theorem isAdmissible_iff {ρ : ℝ} {u : ℝ → EReal} {f : ℝ → ℝ} {k₀ : ℝ} {k c : ℝ → ℝ} :
    IsAdmissible ρ u f k₀ k c ↔
      (∀ t ≥ 0, 0 ≤ k t) ∧
      (∀ t ≥ 0, 0 ≤ c t) ∧
      (∀ T > 0, AbsolutelyContinuousOnInterval k 0 T) ∧
      LocallyIntegrableOn c (Ici 0) ∧
      IntegralDefined ρ u c ∧
      (∀ᵐ t ∂volume.restrict (Ioi 0), HasDerivAt k (f (k t) - c t) t) ∧
      k 0 = k₀ := Iff.rfl

theorem IsAdmissible.k_nonneg {ρ : ℝ} {u : ℝ → EReal} {f : ℝ → ℝ} {k₀ : ℝ} {k c : ℝ → ℝ}
    (h : IsAdmissible ρ u f k₀ k c) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ k t := h.1 t ht

theorem IsAdmissible.c_nonneg {ρ : ℝ} {u : ℝ → EReal} {f : ℝ → ℝ} {k₀ : ℝ} {k c : ℝ → ℝ}
    (h : IsAdmissible ρ u f k₀ k c) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ c t := h.2.1 t ht

theorem IsAdmissible.k_ac {ρ : ℝ} {u : ℝ → EReal} {f : ℝ → ℝ} {k₀ : ℝ} {k c : ℝ → ℝ}
    (h : IsAdmissible ρ u f k₀ k c) {T : ℝ} (hT : 0 < T) :
    AbsolutelyContinuousOnInterval k 0 T := h.2.2.1 T hT

theorem IsAdmissible.c_locallyIntegrableOn {ρ : ℝ} {u : ℝ → EReal} {f : ℝ → ℝ} {k₀ : ℝ}
    {k c : ℝ → ℝ} (h : IsAdmissible ρ u f k₀ k c) :
    LocallyIntegrableOn c (Ici 0) := h.2.2.2.1

theorem IsAdmissible.integralDefined {ρ : ℝ} {u : ℝ → EReal} {f : ℝ → ℝ} {k₀ : ℝ} {k c : ℝ → ℝ}
    (h : IsAdmissible ρ u f k₀ k c) : IntegralDefined ρ u c := h.2.2.2.2.1

theorem IsAdmissible.ae_hasDerivAt {ρ : ℝ} {u : ℝ → EReal} {f : ℝ → ℝ} {k₀ : ℝ} {k c : ℝ → ℝ}
    (h : IsAdmissible ρ u f k₀ k c) :
    ∀ᵐ t ∂volume.restrict (Ioi 0), HasDerivAt k (f (k t) - c t) t := h.2.2.2.2.2.1

theorem IsAdmissible.apply_zero {ρ : ℝ} {u : ℝ → EReal} {f : ℝ → ℝ} {k₀ : ℝ} {k c : ℝ → ℝ}
    (h : IsAdmissible ρ u f k₀ k c) : k 0 = k₀ := h.2.2.2.2.2.2

/-- Integral representation $k(t) = k_0 + \int_0^t (f(k(s)) - c(s))\,ds$ for any admissible pair
under Assumption F. -/
theorem IsAdmissible.eq_add_intervalIntegral {ρ : ℝ} {u : ℝ → EReal} {f : ℝ → ℝ}
    {k₀ : ℝ} {k c : ℝ → ℝ} (hf : AssumptionF f) (hadm : IsAdmissible ρ u f k₀ k c)
    {t : ℝ} (ht : 0 ≤ t) :
    k t = k₀ + ∫ s in (0 : ℝ)..t, (f (k s) - c s) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [hadm.2.2.2.2.2.2]
  have hk_ac := hadm.2.2.1 t ht_pos
  have hk_cont : ContinuousOn k (Icc 0 t) := by
    simpa only [uIcc_of_le ht_pos.le] using hk_ac.continuousOn
  have hfk_cont : ContinuousOn (fun s ↦ f (k s)) (Icc 0 t) :=
    hf.1.comp hk_cont (fun s hs ↦ hadm.1 s hs.1)
  have hc_int : IntegrableOn c (Icc 0 t) :=
    (hadm.2.2.2.1.mono_set Icc_subset_Ici_self).integrableOn_isCompact isCompact_Icc
  have hdiff_int : IntegrableOn (fun s ↦ f (k s) - c s) (Icc 0 t) :=
    (hfk_cont.integrableOn_Icc).sub hc_int
  have hae : ∀ᵐ s ∂volume.restrict (Icc 0 t), HasDerivAt k (f (k s) - c s) s := by
    rw [ae_restrict_iff' measurableSet_Icc]
    have hne0 : ∀ᵐ s : ℝ, s ≠ 0 := by simp [ae_iff, measure_singleton]
    filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp hadm.2.2.2.2.2.1, hne0] with
      s hs hs0 hst
    exact hs (lt_of_le_of_ne hst.1 hs0.symm)
  have heq := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    ht_pos.le hdiff_int).mp ⟨hk_ac, hae⟩ t (right_mem_Icc.mpr ht_pos.le)
  rwa [hadm.2.2.2.2.2.2] at heq

/-- **Value function $\bar{V}(k_0) \in [-\infty, +\infty]$.**
The supremum of $\int_0^\infty e^{-\rho t} u(c(t))\,dt$ over all $(k, c) \in A_{k_0}$. -/
@[expose] noncomputable def valueFunction (ρ : ℝ) (u : ℝ → EReal) (f : ℝ → ℝ) (k₀ : ℝ) : EReal :=
  sSup {v : EReal | ∃ k c : ℝ → ℝ, IsAdmissible ρ u f k₀ k c ∧ v = discountedUtility ρ u c}

theorem valueFunction_def (ρ : ℝ) (u : ℝ → EReal) (f : ℝ → ℝ) (k₀ : ℝ) :
    valueFunction ρ u f k₀ =
      sSup {v : EReal | ∃ k c : ℝ → ℝ, IsAdmissible ρ u f k₀ k c ∧ v = discountedUtility ρ u c} :=
  rfl

theorem le_valueFunction_of_isAdmissible {ρ : ℝ} {u : ℝ → EReal} {f : ℝ → ℝ} {k₀ : ℝ}
    {k c : ℝ → ℝ} (h : IsAdmissible ρ u f k₀ k c) :
    discountedUtility ρ u c ≤ valueFunction ρ u f k₀ :=
  le_sSup ⟨k, c, h, rfl⟩

theorem valueFunction_le_iff {ρ : ℝ} {u : ℝ → EReal} {f : ℝ → ℝ} {k₀ : ℝ} {b : EReal} :
    valueFunction ρ u f k₀ ≤ b ↔
      ∀ k c : ℝ → ℝ, IsAdmissible ρ u f k₀ k c → discountedUtility ρ u c ≤ b := by
  rw [valueFunction_def, sSup_le_iff]
  exact ⟨fun h k c hadm ↦ h _ ⟨k, c, hadm, rfl⟩, by rintro h _ ⟨k, c, hadm, rfl⟩; exact h k c hadm⟩

theorem exists_isAdmissible_gt_of_lt_valueFunction {ρ : ℝ} {u : ℝ → EReal} {f : ℝ → ℝ}
    {k₀ : ℝ} {a : EReal} (ha : a < valueFunction ρ u f k₀) :
    ∃ k c : ℝ → ℝ, IsAdmissible ρ u f k₀ k c ∧ a < discountedUtility ρ u c := by
  rw [valueFunction_def, lt_sSup_iff] at ha
  obtain ⟨_, ⟨k, c, hadm, rfl⟩, hlt⟩ := ha
  exact ⟨k, c, hadm, hlt⟩

/-- Real-valued projection of the value function $\bar{V}(k_0)$ when finite. -/
@[expose] noncomputable def valueFunctionReal (ρ : ℝ) (u : ℝ → EReal) (f : ℝ → ℝ) (k₀ : ℝ) : ℝ :=
  (valueFunction ρ u f k₀).toReal

theorem valueFunctionReal_def (ρ : ℝ) (u : ℝ → EReal) (f : ℝ → ℝ) (k₀ : ℝ) :
    valueFunctionReal ρ u f k₀ = (valueFunction ρ u f k₀).toReal := rfl

theorem coe_valueFunctionReal_of_finite {ρ : ℝ} {u : ℝ → EReal} {f : ℝ → ℝ} {k₀ : ℝ}
    (hfin : ∃ v : ℝ, valueFunction ρ u f k₀ = (v : EReal)) :
    ((valueFunctionReal ρ u f k₀ : ℝ) : EReal) = valueFunction ρ u f k₀ := by
  obtain ⟨v, hv⟩ := hfin
  simp [valueFunctionReal, hv]

/-- **Optimal solution to the growth problem.**
An admissible pair $(k^*(t), c^*(t)) \in A_{k_0}$ is a solution if its discounted utility is finite
and attains $\bar{V}(k_0)$. -/
@[expose] def IsOptimalSolution (ρ : ℝ) (u : ℝ → EReal) (f : ℝ → ℝ) (k₀ : ℝ) (k c : ℝ → ℝ) : Prop :=
  IsAdmissible ρ u f k₀ k c ∧
    (∃ v : ℝ, discountedUtility ρ u c = (v : EReal)) ∧
    ∀ k' c' : ℝ → ℝ, IsAdmissible ρ u f k₀ k' c' →
      discountedUtility ρ u c' ≤ discountedUtility ρ u c

theorem isOptimalSolution_iff {ρ : ℝ} {u : ℝ → EReal} {f : ℝ → ℝ} {k₀ : ℝ} {k c : ℝ → ℝ} :
    IsOptimalSolution ρ u f k₀ k c ↔
      IsAdmissible ρ u f k₀ k c ∧
        (∃ v : ℝ, discountedUtility ρ u c = (v : EReal)) ∧
        ∀ k' c' : ℝ → ℝ, IsAdmissible ρ u f k₀ k' c' →
          discountedUtility ρ u c' ≤ discountedUtility ρ u c := Iff.rfl

theorem IsOptimalSolution.isAdmissible {ρ : ℝ} {u : ℝ → EReal} {f : ℝ → ℝ} {k₀ : ℝ}
    {k c : ℝ → ℝ} (h : IsOptimalSolution ρ u f k₀ k c) :
    IsAdmissible ρ u f k₀ k c := h.1

theorem IsOptimalSolution.finite {ρ : ℝ} {u : ℝ → EReal} {f : ℝ → ℝ} {k₀ : ℝ} {k c : ℝ → ℝ}
    (h : IsOptimalSolution ρ u f k₀ k c) :
    ∃ v : ℝ, discountedUtility ρ u c = (v : EReal) := h.2.1

theorem IsOptimalSolution.le {ρ : ℝ} {u : ℝ → EReal} {f : ℝ → ℝ} {k₀ : ℝ} {k c : ℝ → ℝ}
    (h : IsOptimalSolution ρ u f k₀ k c) {k' c' : ℝ → ℝ}
    (hadm' : IsAdmissible ρ u f k₀ k' c') :
    discountedUtility ρ u c' ≤ discountedUtility ρ u c := h.2.2 k' c' hadm'

/-- If $(k^*, c^*) \in A_{k_0}$ is a solution with finite value $v \in \mathbb{R}$, then
$\bar{V}(k_0) = v$ and `valueFunctionReal ρ u f k₀ = v`. -/
theorem IsOptimalSolution.valueFunction_eq {ρ : ℝ} {u : ℝ → EReal} {f : ℝ → ℝ}
    {k₀ : ℝ} {k c : ℝ → ℝ} (hopt : IsOptimalSolution ρ u f k₀ k c) :
    valueFunction ρ u f k₀ = discountedUtility ρ u c ∧
      ∃ v : ℝ, valueFunction ρ u f k₀ = (v : EReal) ∧ valueFunctionReal ρ u f k₀ = v := by
  have heq : valueFunction ρ u f k₀ = discountedUtility ρ u c := by
    apply le_antisymm
    · refine sSup_le ?_
      rintro _ ⟨k', c', hadm', rfl⟩
      exact hopt.2.2 k' c' hadm'
    · exact le_sSup ⟨k, c, hopt.1, rfl⟩
  obtain ⟨v, hv⟩ := hopt.2.1
  refine ⟨heq, v, heq.trans hv, ?_⟩
  simp [valueFunctionReal, heq, hv]

end AdmissibleAndValue

section HJBEquation

/-- **Hamiltonian of the stationary HJB equation.**
For $k > 0$ and slope $p \in \mathbb{R}$,
$H(k, p) := \sup_{c \ge 0} \{(f(k) - c) p + u(c)\} \in [-\infty, +\infty]$. -/
@[expose] noncomputable def hjbHamiltonian (u : ℝ → EReal) (f : ℝ → ℝ) (k p : ℝ) : EReal :=
  ⨆ (c : ℝ) (_ : 0 ≤ c), (((f k - c) * p : ℝ) : EReal) + u c

theorem hjbHamiltonian_def (u : ℝ → EReal) (f : ℝ → ℝ) (k p : ℝ) :
    hjbHamiltonian u f k p =
      ⨆ (c : ℝ) (_ : 0 ≤ c), (((f k - c) * p : ℝ) : EReal) + u c := rfl

theorem le_hjbHamiltonian_of_nonneg {u : ℝ → EReal} {f : ℝ → ℝ} {k p c : ℝ} (hc : 0 ≤ c) :
    (((f k - c) * p : ℝ) : EReal) + u c ≤ hjbHamiltonian u f k p :=
  le_iSup₂ (f := fun c (_ : 0 ≤ c) ↦ (((f k - c) * p : ℝ) : EReal) + u c) c hc

theorem hjbHamiltonian_le_iff {u : ℝ → EReal} {f : ℝ → ℝ} {k p : ℝ} {b : EReal} :
    hjbHamiltonian u f k p ≤ b ↔
      ∀ c ≥ 0, (((f k - c) * p : ℝ) : EReal) + u c ≤ b := by
  rw [hjbHamiltonian_def, iSup₂_le_iff]

/-- **Classical solution to the HJB equation.**
A function $V : \mathbb{R} \to \mathbb{R}$ is a classical solution on $\mathbb{R}_{++}$ if it is
continuously differentiable on $(0, \infty)$ and satisfies $H(k, V'(k)) = \rho V(k)$ for every
$k > 0$. -/
@[expose] def IsClassicalHJBSolution (ρ : ℝ) (u : ℝ → EReal) (f : ℝ → ℝ) (V : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 V (Ioi 0) ∧ ∀ k > 0, hjbHamiltonian u f k (deriv V k) = ((ρ * V k : ℝ) : EReal)

theorem isClassicalHJBSolution_iff {ρ : ℝ} {u : ℝ → EReal} {f V : ℝ → ℝ} :
    IsClassicalHJBSolution ρ u f V ↔
      ContDiffOn ℝ 1 V (Ioi 0) ∧
        ∀ k > 0, hjbHamiltonian u f k (deriv V k) = ((ρ * V k : ℝ) : EReal) := Iff.rfl

theorem IsClassicalHJBSolution.contDiffOn {ρ : ℝ} {u : ℝ → EReal} {f V : ℝ → ℝ}
    (h : IsClassicalHJBSolution ρ u f V) : ContDiffOn ℝ 1 V (Ioi 0) := h.1

theorem IsClassicalHJBSolution.hjb_eq {ρ : ℝ} {u : ℝ → EReal} {f V : ℝ → ℝ}
    (h : IsClassicalHJBSolution ρ u f V) {k : ℝ} (hk : 0 < k) :
    hjbHamiltonian u f k (deriv V k) = ((ρ * V k : ℝ) : EReal) := h.2 k hk

/-- **Viscosity subsolution to the HJB equation.**
An upper semicontinuous function $V : \mathbb{R}_{++} \to \mathbb{R}$ such that whenever a
continuously differentiable test function $\varphi$ on an open neighborhood
$U \subseteq (0, \infty)$ of $k > 0$ touches $V$ from below ($\varphi(k) = V(k)$ and
$\varphi \le V$ on $U$), we have $H(k, \varphi'(k)) \le \rho V(k)$. -/
@[expose] def IsViscosityHJBSubsolution (ρ : ℝ) (u : ℝ → EReal) (f : ℝ → ℝ) (V : ℝ → ℝ) : Prop :=
  UpperSemicontinuousOn V (Ioi 0) ∧
    ∀ k > 0, ∀ (U : Set ℝ) (φ : ℝ → ℝ), IsOpen U → U ⊆ Ioi 0 → k ∈ U →
      ContDiffOn ℝ 1 φ U → φ k = V k → (∀ k' ∈ U, φ k' ≤ V k') →
      hjbHamiltonian u f k (deriv φ k) ≤ ((ρ * V k : ℝ) : EReal)

theorem isViscosityHJBSubsolution_iff {ρ : ℝ} {u : ℝ → EReal} {f V : ℝ → ℝ} :
    IsViscosityHJBSubsolution ρ u f V ↔
      UpperSemicontinuousOn V (Ioi 0) ∧
        ∀ k > 0, ∀ (U : Set ℝ) (φ : ℝ → ℝ), IsOpen U → U ⊆ Ioi 0 → k ∈ U →
          ContDiffOn ℝ 1 φ U → φ k = V k → (∀ k' ∈ U, φ k' ≤ V k') →
          hjbHamiltonian u f k (deriv φ k) ≤ ((ρ * V k : ℝ) : EReal) := Iff.rfl

/-- **Viscosity supersolution to the HJB equation.**
A lower semicontinuous function $V : \mathbb{R}_{++} \to \mathbb{R}$ such that whenever a
continuously differentiable test function $\varphi$ on an open neighborhood
$U \subseteq (0, \infty)$ of $k > 0$ touches $V$ from above ($\varphi(k) = V(k)$ and
$\varphi \ge V$ on $U$), we have $H(k, \varphi'(k)) \ge \rho V(k)$. -/
@[expose] def IsViscosityHJBSupersolution (ρ : ℝ) (u : ℝ → EReal) (f : ℝ → ℝ) (V : ℝ → ℝ) : Prop :=
  LowerSemicontinuousOn V (Ioi 0) ∧
    ∀ k > 0, ∀ (U : Set ℝ) (φ : ℝ → ℝ), IsOpen U → U ⊆ Ioi 0 → k ∈ U →
      ContDiffOn ℝ 1 φ U → φ k = V k → (∀ k' ∈ U, V k' ≤ φ k') →
      ((ρ * V k : ℝ) : EReal) ≤ hjbHamiltonian u f k (deriv φ k)

theorem isViscosityHJBSupersolution_iff {ρ : ℝ} {u : ℝ → EReal} {f V : ℝ → ℝ} :
    IsViscosityHJBSupersolution ρ u f V ↔
      LowerSemicontinuousOn V (Ioi 0) ∧
        ∀ k > 0, ∀ (U : Set ℝ) (φ : ℝ → ℝ), IsOpen U → U ⊆ Ioi 0 → k ∈ U →
          ContDiffOn ℝ 1 φ U → φ k = V k → (∀ k' ∈ U, V k' ≤ φ k') →
          ((ρ * V k : ℝ) : EReal) ≤ hjbHamiltonian u f k (deriv φ k) := Iff.rfl

/-- **Viscosity solution to the HJB equation.**
A continuous function $V : \mathbb{R}_{++} \to \mathbb{R}$ that is both a viscosity subsolution
and a viscosity supersolution to the HJB equation. -/
@[expose] def IsViscosityHJBSolution (ρ : ℝ) (u : ℝ → EReal) (f : ℝ → ℝ) (V : ℝ → ℝ) : Prop :=
  ContinuousOn V (Ioi 0) ∧
    IsViscosityHJBSubsolution ρ u f V ∧
    IsViscosityHJBSupersolution ρ u f V

theorem isViscosityHJBSolution_iff {ρ : ℝ} {u : ℝ → EReal} {f V : ℝ → ℝ} :
    IsViscosityHJBSolution ρ u f V ↔
      ContinuousOn V (Ioi 0) ∧
        IsViscosityHJBSubsolution ρ u f V ∧
        IsViscosityHJBSupersolution ρ u f V := Iff.rfl

theorem IsViscosityHJBSolution.continuousOn {ρ : ℝ} {u : ℝ → EReal} {f V : ℝ → ℝ}
    (h : IsViscosityHJBSolution ρ u f V) : ContinuousOn V (Ioi 0) := h.1

theorem IsViscosityHJBSolution.subsolution {ρ : ℝ} {u : ℝ → EReal} {f V : ℝ → ℝ}
    (h : IsViscosityHJBSolution ρ u f V) : IsViscosityHJBSubsolution ρ u f V := h.2.1

theorem IsViscosityHJBSolution.supersolution {ρ : ℝ} {u : ℝ → EReal} {f V : ℝ → ℝ}
    (h : IsViscosityHJBSolution ρ u f V) : IsViscosityHJBSupersolution ρ u f V := h.2.2

/-- A continuously differentiable radial envelope below a differentiable function at `k > 0`:
given `V` differentiable at `k` with `p = deriv V k`, constructs an open ball
`U = ball k r ⊆ (0, ∞)` and a `C^1` function `φ` on `U` with `φ k = V k`, `deriv φ k = p`, and
`φ x ≤ V x` on `U`. -/
private lemma exists_contDiffOn_touch_below {V : ℝ → ℝ} {k : ℝ} (hk : 0 < k)
    (hdiff : DifferentiableAt ℝ V k) :
    ∃ (U : Set ℝ) (φ : ℝ → ℝ), IsOpen U ∧ U ⊆ Ioi 0 ∧ k ∈ U ∧ ContDiffOn ℝ 1 φ U ∧
      φ k = V k ∧ deriv φ k = deriv V k ∧ ∀ x ∈ U, φ x ≤ V x := by
  set p : ℝ := deriv V k
  have hrad : ∀ n : ℕ, ∃ r : ℝ, 0 < r ∧ ∀ y : ℝ, |y - k| < r →
      |V y - V k - p * (y - k)| ≤ ((1 : ℝ) / 2 ^ (n + 1)) * |y - k| := by
    intro n
    have hl := hdiff.hasDerivAt.isLittleO
    rw [Asymptotics.isLittleO_iff] at hl
    have hev := hl (show (0 : ℝ) < (1 : ℝ) / 2 ^ (n + 1) by positivity)
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hev
    refine ⟨r, hr, fun y hy ↦ ?_⟩
    simpa [p, Real.norm_eq_abs, smul_eq_mul, mul_comm, Real.dist_eq] using hball hy
  let rseq : ℕ → ℝ := Nat.rec (min (k / 2) (Classical.choose (hrad 0))) fun n prev ↦
    min (prev / 2) (Classical.choose (hrad (n + 1)))
  have hrseq_pos : ∀ n, 0 < rseq n := by
    intro n
    induction n with
    | zero => exact lt_min (half_pos hk) (Classical.choose_spec (hrad 0)).1
    | succ n ih => exact lt_min (half_pos ih) (Classical.choose_spec (hrad (n + 1))).1
  have hrseq_step : ∀ n, rseq (n + 1) ≤ rseq n / 2 := fun n ↦ min_le_left _ _
  have hrseq_anti : Antitone rseq := by
    refine antitone_nat_of_succ_le fun n ↦ ?_
    exact (hrseq_step n).trans (half_le_self (hrseq_pos n).le)
  have hrseq_tend : Tendsto rseq atTop (𝓝 0) := by
    have hpow : ∀ n : ℕ, rseq n ≤ rseq 0 * ((1 / 2 : ℝ) ^ n) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        calc rseq (n + 1) ≤ rseq n / 2 := hrseq_step n
          _ ≤ (rseq 0 * (1 / 2 : ℝ) ^ n) / 2 := by linarith
          _ = rseq 0 * (1 / 2 : ℝ) ^ (n + 1) := by ring
    refine squeeze_zero (fun n ↦ (hrseq_pos n).le) hpow ?_
    simpa using tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1))
  have hrseq_approx : ∀ (n : ℕ) (y : ℝ), |y - k| < rseq n →
      |V y - V k - p * (y - k)| ≤ ((1 : ℝ) / 2 ^ (n + 1)) * |y - k| := by
    intro n y hy
    cases n with
    | zero =>
      exact (Classical.choose_spec (hrad 0)).2 y (hy.trans_le (min_le_right _ _))
    | succ n =>
      exact (Classical.choose_spec (hrad (n + 1))).2 y (hy.trans_le (min_le_right _ _))
  let ψ (n : ℕ) (t : ℝ) : ℝ :=
    max 0 (min 1 ((t - rseq (n + 2) / 2) / (rseq (n + 1) / 2 - rseq (n + 2) / 2)))
  have hdenom_pos : ∀ n : ℕ, 0 < rseq (n + 1) / 2 - rseq (n + 2) / 2 := by
    intro n
    linarith [hrseq_step (n + 1), hrseq_pos (n + 1)]
  have hψ_cont : ∀ n, Continuous (ψ n) := fun n ↦
    continuous_const.max (continuous_const.min
      (((continuous_id.sub continuous_const).div_const _)))
  have hψ_nonneg : ∀ n t, 0 ≤ ψ n t := fun _ _ ↦ le_max_left _ _
  have hψ_le_one : ∀ n t, ψ n t ≤ 1 := fun _ _ ↦ max_le zero_le_one (min_le_left _ _)
  have hψ_mono : ∀ n, Monotone (ψ n) := by
    intro n a b hab
    refine max_le_max le_rfl (min_le_min le_rfl ?_)
    exact div_le_div_of_nonneg_right (sub_le_sub_right hab _) (hdenom_pos n).le
  have hψ_nonpos : ∀ n t, t ≤ 0 → ψ n t = 0 := by
    intro n t ht
    have hlt : t - rseq (n + 2) / 2 ≤ 0 := by linarith [hrseq_pos (n + 2)]
    have hdiv : (t - rseq (n + 2) / 2) / (rseq (n + 1) / 2 - rseq (n + 2) / 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hlt (hdenom_pos n).le
    simp only [ψ, max_eq_left_iff]
    exact (min_le_right _ _).trans hdiv
  have hψ_ge : ∀ n t, rseq (n + 1) / 2 ≤ t → ψ n t = 1 := by
    intro n t ht
    have hge : 1 ≤ (t - rseq (n + 2) / 2) / (rseq (n + 1) / 2 - rseq (n + 2) / 2) :=
      (one_le_div (hdenom_pos n)).mpr (by linarith)
    simp only [ψ, min_eq_left hge, max_eq_right zero_le_one]
  let term (n : ℕ) (t : ℝ) : ℝ := ((1 : ℝ) / 2 ^ (n + 1)) * ψ n t
  have hsumm : Summable (fun n : ℕ ↦ (1 : ℝ) / 2 ^ (n + 1)) := by
    have h : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n * (1 / 2)) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right (1 / 2)
    refine h.congr fun n ↦ ?_
    rw [one_div_pow, pow_succ]
    simp [div_eq_mul_inv, mul_comm]
  have hterm_bound : ∀ n t, ‖term n t‖ ≤ (1 : ℝ) / 2 ^ (n + 1) := by
    intro n t
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg (hψ_nonneg n t)]
    exact mul_le_of_le_one_right (by positivity) (hψ_le_one n t)
  have hterm_summ : ∀ t, Summable (fun n ↦ term n t) := fun t ↦
    hsumm.of_norm_bounded (fun n ↦ hterm_bound n t)
  let g : ℝ → ℝ := fun t ↦ ∑' n : ℕ, term n t
  have hg_cont : Continuous g :=
    continuous_tsum (fun n ↦ continuous_const.mul (hψ_cont n)) hsumm hterm_bound
  have hg_nonneg : ∀ t, 0 ≤ g t := fun t ↦
    tsum_nonneg fun n ↦ mul_nonneg (by positivity) (hψ_nonneg n t)
  have hg_mono : Monotone g := by
    intro a b hab
    exact (hterm_summ a).tsum_le_tsum (fun n ↦ mul_le_mul_of_nonneg_left (hψ_mono n hab)
      (by positivity)) (hterm_summ b)
  have hg_nonpos : ∀ t ≤ 0, g t = 0 := by
    intro t ht
    simp [g, term, hψ_nonpos _ t ht]
  have hg_ge : ∀ n t, rseq (n + 1) / 2 ≤ t → (1 : ℝ) / 2 ^ (n + 1) ≤ g t := by
    intro n t ht
    have h1 : term n t ≤ g t := (hterm_summ t).le_tsum n (fun m _ ↦ mul_nonneg (by positivity)
      (hψ_nonneg m t))
    simpa [term, hψ_ge n t ht] using h1
  let H : ℝ → ℝ := fun s ↦ if k ≤ s then 2 * g (s - k) else -(2 * g (k - s))
  have hH_cont : Continuous H := by
    have heq : H = fun s ↦ 2 * g (s - k) - 2 * g (k - s) := by
      ext s
      by_cases hs : k ≤ s
      · have hs' : k - s ≤ 0 := by linarith
        simp [H, hs, hg_nonpos _ hs']
      · push Not at hs
        have hs' : s - k ≤ 0 := by linarith
        simp [H, not_le.mpr hs, hg_nonpos _ hs']
    rw [heq]
    exact (continuous_const.mul (hg_cont.comp (continuous_id.sub continuous_const))).sub
      (continuous_const.mul (hg_cont.comp (continuous_const.sub continuous_id)))
  have hHk : H k = 0 := by simp [H, hg_nonpos 0 le_rfl]
  let φ : ℝ → ℝ := fun x ↦ V k + p * (x - k) - ∫ s in k..x, H s
  have hφ_deriv : ∀ x : ℝ, HasDerivAt φ (p - H x) x := by
    intro x
    have hInt : HasDerivAt (fun t ↦ ∫ s in k..t, H s) (H x) x :=
      intervalIntegral.integral_hasDerivAt_right (hH_cont.intervalIntegrable k x)
        (hH_cont.stronglyMeasurableAtFilter _ _) hH_cont.continuousAt
    have hLin : HasDerivAt (fun t : ℝ ↦ V k + p * (t - k)) p x := by
      have hid : HasDerivAt (fun t : ℝ ↦ t - k) 1 x := by
        simpa using (hasDerivAt_id x).sub_const k
      have hmul : HasDerivAt (fun t : ℝ ↦ p * (t - k)) p x := by
        simpa using hid.const_mul p
      exact hmul.const_add (V k)
    exact hLin.sub hInt
  have hφ_contDiff : ContDiff ℝ 1 φ := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun x ↦ (hφ_deriv x).differentiableAt, ?_⟩
    have hdeq : deriv φ = fun x ↦ p - H x := funext fun x ↦ (hφ_deriv x).deriv
    rw [hdeq]
    exact continuous_const.sub hH_cont
  let U : Set ℝ := Metric.ball k (rseq 0)
  have hU_open : IsOpen U := Metric.isOpen_ball
  have hU_pos : U ⊆ Ioi 0 := by
    intro x hx
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff] at hx
    have hr0 : rseq 0 ≤ k / 2 := min_le_left _ _
    rw [mem_Ioi]
    linarith [hx.2, hr0, hk]
  refine ⟨U, φ, hU_open, hU_pos, Metric.mem_ball_self (hrseq_pos 0), hφ_contDiff.contDiffOn,
    by simp [φ], ?_, ?_⟩
  · rw [(hφ_deriv k).deriv, hHk, sub_zero]
  · intro x hx
    rw [Metric.mem_ball, Real.dist_eq] at hx
    rcases eq_or_ne x k with rfl | hne
    · simp [φ]
    have hpos_dist : 0 < |x - k| := abs_sub_pos.mpr hne
    have hex_n : ∃ n : ℕ, rseq (n + 1) ≤ |x - k| ∧ |x - k| < rseq n := by
      have hex : ∃ N : ℕ, rseq N ≤ |x - k| :=
        (hrseq_tend.eventually (Iio_mem_nhds hpos_dist)).exists.imp fun _ h ↦ h.le
      obtain ⟨N, hN⟩ := hex
      induction N with
      | zero => exact absurd hN (not_le_of_gt hx)
      | succ n ih =>
        rcases le_or_gt (rseq n) |x - k| with hn | hn
        · exact ih hn
        · exact ⟨n, hN, hn⟩
    obtain ⟨n, hlo_r, hhi_r⟩ := hex_n
    have herr := hrseq_approx n x hhi_r
    have hg_half : (1 : ℝ) / 2 ^ (n + 1) ≤ g (|x - k| / 2) :=
      hg_ge n (|x - k| / 2) (by linarith)
    have hint_ge : ((1 : ℝ) / 2 ^ (n + 1)) * |x - k| ≤ ∫ s in k..x, H s := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have habs : |x - k| = k - x := by rw [abs_of_neg (sub_neg.mpr hlt)]; ring
        rw [habs, intervalIntegral.integral_symm x k, ← intervalIntegral.integral_neg]
        let mid : ℝ := (x + k) / 2
        have h1 : x ≤ mid := by dsimp [mid]; linarith
        have h2 : mid ≤ k := by dsimp [mid]; linarith
        have hi1 : IntervalIntegrable (fun s ↦ -H s) volume x mid :=
          (hH_cont.neg.intervalIntegrable x mid)
        have hi2 : IntervalIntegrable (fun s ↦ -H s) volume mid k :=
          (hH_cont.neg.intervalIntegrable mid k)
        rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
        have hneg_H_nn : ∀ s ∈ uIcc mid k, 0 ≤ -H s := by
          intro s hs
          rw [uIcc_of_le h2] at hs
          rcases eq_or_lt_of_le hs.2 with rfl | hsk
          · simp [hHk]
          · have hnot : ¬ k ≤ s := not_le.mpr hsk
            simp only [H, hnot, ↓reduceIte, neg_neg]
            exact mul_nonneg (by norm_num) (hg_nonneg _)
        have hi2_nn : 0 ≤ ∫ s in mid..k, -H s :=
          intervalIntegral.integral_nonneg h2 fun s hs ↦ hneg_H_nn s (uIcc_of_le h2 ▸ hs)
        have hi1_ge : ((1 : ℝ) / 2 ^ (n + 1)) * (k - x) ≤ ∫ s in x..mid, -H s := by
          have hconst : ∫ s in x..mid, (2 : ℝ) * g ((k - x) / 2) =
              (mid - x) * (2 * g ((k - x) / 2)) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]
          have hmono_int : ∫ s in x..mid, (2 : ℝ) * g ((k - x) / 2) ≤ ∫ s in x..mid, -H s := by
            refine intervalIntegral.integral_mono_on h1 intervalIntegrable_const hi1 fun s hs ↦ ?_
            have hsk : s < k := by dsimp [mid] at hs; linarith [hs.2, hlt]
            have hnot : ¬ k ≤ s := not_le.mpr hsk
            simp only [H, hnot, ↓reduceIte, neg_neg]
            refine mul_le_mul_of_nonneg_left (hg_mono ?_) (by norm_num)
            dsimp [mid] at hs
            linarith [hs.2]
          have hg_kx : (1 : ℝ) / 2 ^ (n + 1) ≤ g ((k - x) / 2) := by
            rwa [← habs]
          calc ((1 : ℝ) / 2 ^ (n + 1)) * (k - x)
              ≤ g ((k - x) / 2) * (k - x) :=
                mul_le_mul_of_nonneg_right hg_kx (sub_nonneg.mpr hlt.le)
            _ = (mid - x) * (2 * g ((k - x) / 2)) := by dsimp [mid]; ring
            _ = ∫ s in x..mid, (2 : ℝ) * g ((k - x) / 2) := hconst.symm
            _ ≤ ∫ s in x..mid, -H s := hmono_int
        linarith
      · have habs : |x - k| = x - k := abs_of_pos (sub_pos.mpr hgt)
        rw [habs]
        let mid : ℝ := (k + x) / 2
        have h1 : k ≤ mid := by dsimp [mid]; linarith
        have h2 : mid ≤ x := by dsimp [mid]; linarith
        have hi1 : IntervalIntegrable H volume k mid := hH_cont.intervalIntegrable k mid
        have hi2 : IntervalIntegrable H volume mid x := hH_cont.intervalIntegrable mid x
        rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
        have hi1_nn : 0 ≤ ∫ s in k..mid, H s := by
          refine intervalIntegral.integral_nonneg h1 fun s hs ↦ ?_
          simp only [H, hs.1, ↓reduceIte]
          exact mul_nonneg (by norm_num) (hg_nonneg _)
        have hi2_ge : ((1 : ℝ) / 2 ^ (n + 1)) * (x - k) ≤ ∫ s in mid..x, H s := by
          have hconst : ∫ s in mid..x, (2 : ℝ) * g ((x - k) / 2) =
              (x - mid) * (2 * g ((x - k) / 2)) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]
          have hmono_int : ∫ s in mid..x, (2 : ℝ) * g ((x - k) / 2) ≤ ∫ s in mid..x, H s := by
            refine intervalIntegral.integral_mono_on h2 intervalIntegrable_const hi2 fun s hs ↦ ?_
            have hks : k ≤ s := by dsimp [mid] at hs; linarith [hs.1, hgt]
            simp only [H, hks, ↓reduceIte]
            refine mul_le_mul_of_nonneg_left (hg_mono ?_) (by norm_num)
            dsimp [mid] at hs
            linarith [hs.1]
          have hg_xk : (1 : ℝ) / 2 ^ (n + 1) ≤ g ((x - k) / 2) := by
            rwa [← habs]
          calc ((1 : ℝ) / 2 ^ (n + 1)) * (x - k)
              ≤ g ((x - k) / 2) * (x - k) :=
                mul_le_mul_of_nonneg_right hg_xk (sub_nonneg.mpr hgt.le)
            _ = (x - mid) * (2 * g ((x - k) / 2)) := by dsimp [mid]; ring
            _ = ∫ s in mid..x, (2 : ℝ) * g ((x - k) / 2) := hconst.symm
            _ ≤ ∫ s in mid..x, H s := hmono_int
        linarith
    have hV_low := (abs_le.mp herr).1
    have hV_ge : V k + p * (x - k) - ((1 : ℝ) / 2 ^ (n + 1)) * |x - k| ≤ V x := by linarith
    have hφ_le_bnd : φ x ≤ V k + p * (x - k) - ((1 : ℝ) / 2 ^ (n + 1)) * |x - k| := by
      dsimp [φ]
      linarith [hint_ge]
    exact hφ_le_bnd.trans hV_ge

/-- **Viscosity solution at a point of differentiability (Appendix Subsection A.1).**
If $V$ is a viscosity solution to the HJB equation and is differentiable at $k > 0$, then
$H(k, V'(k)) = \rho V(k)$. -/
theorem IsViscosityHJBSolution.hjbHamiltonian_deriv_eq_of_differentiableAt
    {ρ : ℝ} {u : ℝ → EReal} {f V : ℝ → ℝ}
    (hvisc : IsViscosityHJBSolution ρ u f V) {k : ℝ} (hk : 0 < k)
    (hdiff : DifferentiableAt ℝ V k) :
    hjbHamiltonian u f k (deriv V k) = ((ρ * V k : ℝ) : EReal) := by
  obtain ⟨U₁, φ₁, hU₁_open, hU₁_pos, hk₁, hφ₁_cd, hφ₁_k, hφ₁_d, hφ₁_le⟩ :=
    exists_contDiffOn_touch_below hk hdiff
  have hsub := hvisc.2.1.2 k hk U₁ φ₁ hU₁_open hU₁_pos hk₁ hφ₁_cd hφ₁_k hφ₁_le
  rw [hφ₁_d] at hsub
  obtain ⟨U₂, φ₂, hU₂_open, hU₂_pos, hk₂, hφ₂_cd, hφ₂_k, hφ₂_d, hφ₂_le⟩ :=
    exists_contDiffOn_touch_below hk hdiff.neg
  let φ_sup : ℝ → ℝ := fun x ↦ -φ₂ x
  have hφ_sup_cd : ContDiffOn ℝ 1 φ_sup U₂ := hφ₂_cd.neg
  have hφ_sup_k : φ_sup k = V k := by
    have : φ₂ k = -V k := hφ₂_k
    dsimp [φ_sup]; linarith
  have hφ_sup_d : deriv φ_sup k = deriv V k := by
    have hd : HasDerivAt φ₂ (deriv (-V) k) k := by
      have hd0 := (hφ₂_cd.differentiableOn (by decide) k hk₂).differentiableAt
        (hU₂_open.mem_nhds hk₂) |>.hasDerivAt
      rwa [hφ₂_d] at hd0
    have hdV : deriv (-V) k = -deriv V k := hdiff.hasDerivAt.neg.deriv
    have hsup : HasDerivAt φ_sup (-(deriv (-V) k)) k := hd.neg
    rw [hdV, neg_neg] at hsup
    exact hsup.deriv
  have hφ_sup_ge : ∀ x ∈ U₂, V x ≤ φ_sup x := fun x hx ↦ by
    have hle : φ₂ x ≤ -V x := hφ₂_le x hx
    dsimp [φ_sup]; linarith
  have hsup := hvisc.2.2.2 k hk U₂ φ_sup hU₂_open hU₂_pos hk₂ hφ_sup_cd hφ_sup_k hφ_sup_ge
  rw [hφ_sup_d] at hsup
  exact le_antisymm hsub hsup

end HJBEquation

end Papers.arxiv_2203_10595

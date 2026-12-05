module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Bobrowski, "Concatenation of dishonest
   Feller processes, exit laws, and limit theorems on graphs", arXiv:2204.09354,
   https://arxiv.org/abs/2204.09354. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovProcess.FellerSemigroup
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.ContinuousMap.Polynomial

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Topology.Order.Compact

/-!
# Example A Generator: Compactified Half-Line, Sticky-Elastic-Exit Operator, Density, and PMP

Defines the compactified half-line state space `HalfLineComp := OnePoint ℝ≥0` (`[0, ∞]`), its
homeomorphism `halfLineEquivUnitI` onto `[0, 1]`, and the sticky-elastic-exit Brownian motion
generator `exaAGenerator a b c` (`A f = (1 / 2) f''`) with boundary condition `\eqref{bc}`
(`a f''(0) - b f'(0) + c f(0) = 0`), and proves domain density (`dense_exaADomain`) and the
positive maximum principle (`positiveMaximumPrinciple_exaAGenerator`) for Section 6.1 (`\ref{exa1}`,
`konkusarchiv.tex`, ll. 847–852).
-/

@[expose] public section

noncomputable section

open Filter Set ProbabilityTheory
open scoped NNReal OnePoint Polynomial Topology

namespace Papers.arxiv_2204_09354

/-! ### 1. Compactified half-line `[0, ∞]` and homeomorphism with `[0, 1]` -/

section StateSpace

/-- The one-point compactification `[0, ∞]` of `ℝ≥0`. -/
abbrev HalfLineComp : Type := OnePoint ℝ≥0

/-- Canonical embedding of `ℝ≥0` into `HalfLineComp`. -/
def halfLineCoe (x : ℝ≥0) : HalfLineComp := (x : OnePoint ℝ≥0)

theorem halfLineCoe_def (x : ℝ≥0) : halfLineCoe x = (x : OnePoint ℝ≥0) := rfl
theorem halfLineCoe_injective : Function.Injective halfLineCoe := OnePoint.coe_injective
@[simp] theorem halfLineCoe_ne_infty (x : ℝ≥0) : halfLineCoe x ≠ ∞ := OnePoint.coe_ne_infty x
@[continuity, fun_prop] theorem continuous_halfLineCoe : Continuous halfLineCoe :=
  OnePoint.continuous_coe

/-- Continuous extension of `f : C(HalfLineComp, ℝ)` to `ℝ` clamping negatives to `0`. -/
def halfLineExtend (f : C(HalfLineComp, ℝ)) (y : ℝ) : ℝ := f (y.toNNReal : HalfLineComp)

theorem halfLineExtend_def (f : C(HalfLineComp, ℝ)) (y : ℝ) :
    halfLineExtend f y = f (y.toNNReal : HalfLineComp) := rfl
@[simp] theorem halfLineExtend_coe (f : C(HalfLineComp, ℝ)) (x : ℝ≥0) :
    halfLineExtend f (x : ℝ) = f (x : HalfLineComp) := by rw [halfLineExtend_def, Real.toNNReal_coe]
theorem halfLineExtend_of_nonneg (f : C(HalfLineComp, ℝ)) {y : ℝ} (hy : 0 ≤ y) :
    halfLineExtend f y = f (NNReal.mk y hy : HalfLineComp) := by
  rw [halfLineExtend_def, Real.toNNReal_of_nonneg hy]
@[continuity, fun_prop] theorem continuous_halfLineExtend (f : C(HalfLineComp, ℝ)) :
    Continuous (halfLineExtend f) :=
  f.continuous.comp (OnePoint.continuous_coe.comp continuous_real_toNNReal)
@[simp] theorem halfLineExtend_zero (y : ℝ) : halfLineExtend 0 y = 0 := rfl
@[simp] theorem halfLineExtend_one (y : ℝ) : halfLineExtend 1 y = 1 := rfl
@[simp] theorem halfLineExtend_add (f g : C(HalfLineComp, ℝ)) (y : ℝ) :
    halfLineExtend (f + g) y = halfLineExtend f y + halfLineExtend g y := rfl
@[simp] theorem halfLineExtend_sub (f g : C(HalfLineComp, ℝ)) (y : ℝ) :
    halfLineExtend (f - g) y = halfLineExtend f y - halfLineExtend g y := rfl
@[simp] theorem halfLineExtend_neg (f : C(HalfLineComp, ℝ)) (y : ℝ) :
    halfLineExtend (-f) y = -halfLineExtend f y := rfl
@[simp] theorem halfLineExtend_smul (c : ℝ) (f : C(HalfLineComp, ℝ)) (y : ℝ) :
    halfLineExtend (c • f) y = c * halfLineExtend f y := rfl

theorem abs_halfLineExtend_le (f : C(HalfLineComp, ℝ)) (y : ℝ) : |halfLineExtend f y| ≤ ‖f‖ := by
  simpa [Real.norm_eq_abs, halfLineExtend_def] using f.norm_coe_le_norm (y.toNNReal : HalfLineComp)

private lemma coclosedCompact_nnreal_eq_atTop : Filter.coclosedCompact ℝ≥0 = atTop := by
  rw [coclosedCompact_eq_cocompact, cocompact_eq_atTop]

theorem tendsto_halfLineExtend_atTop (f : C(HalfLineComp, ℝ)) :
    Tendsto (halfLineExtend f) atTop (𝓝 (f ∞)) := by
  have h1 : Tendsto (fun x : ℝ≥0 ↦ f (x : HalfLineComp)) atTop (𝓝 (f ∞)) := by
    rw [← coclosedCompact_nnreal_eq_atTop]
    exact ((OnePoint.continuous_iff (f : HalfLineComp → ℝ)).mp f.continuous).1
  exact h1.comp (tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr ⟨(b : ℝ), fun y hy ↦ by
    exact_mod_cast le_trans hy (Real.le_coe_toNNReal y)⟩)

/-- Constructor for continuous functions on `HalfLineComp` from `[0, ∞)` and a limit at `+∞`. -/
def halfLineCMapMk (g : ℝ → ℝ) (yInf : ℝ) (hg : ContinuousOn g (Set.Ici (0 : ℝ)))
    (hlim : Tendsto g atTop (𝓝 yInf)) : C(HalfLineComp, ℝ) :=
  OnePoint.continuousMapMk
    ⟨fun x : ℝ≥0 ↦ g (x : ℝ), hg.comp_continuous continuous_subtype_val fun x ↦ x.coe_nonneg⟩
    yInf (by
      rw [coclosedCompact_nnreal_eq_atTop]
      exact hlim.comp (tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr
        ⟨b.toNNReal, fun x hx ↦ le_trans (Real.le_coe_toNNReal b) hx⟩))

@[simp] theorem halfLineCMapMk_coe (g : ℝ → ℝ) (yInf : ℝ) (hg : ContinuousOn g (Set.Ici (0 : ℝ)))
    (hlim : Tendsto g atTop (𝓝 yInf)) (x : ℝ≥0) :
    halfLineCMapMk g yInf hg hlim (x : HalfLineComp) = g (x : ℝ) := rfl
@[simp] theorem halfLineCMapMk_infty (g : ℝ → ℝ) (yInf : ℝ) (hg : ContinuousOn g (Set.Ici (0 : ℝ)))
    (hlim : Tendsto g atTop (𝓝 yInf)) : halfLineCMapMk g yInf hg hlim ∞ = yInf := rfl

/-- Canonical homeomorphism `HalfLineComp ≃ₜ Set.Icc (0 : ℝ) 1` sending `x ↦ (1 + x)⁻¹`, `∞ ↦ 0`. -/
def halfLineEquivUnitI : HalfLineComp ≃ₜ Set.Icc (0 : ℝ) 1 :=
  let hpos : ∀ x : ℝ≥0, 0 < 1 + (x : ℝ) := fun x ↦ by linarith [x.coe_nonneg]
  let hmem : ∀ x : ℝ≥0, (1 + (x : ℝ))⁻¹ ∈ Set.Icc (0 : ℝ) 1 := fun x ↦
    ⟨inv_nonneg.mpr (hpos x).le, inv_le_one_of_one_le₀ (by linarith [x.coe_nonneg])⟩
  let e : HalfLineComp ≃ Set.Icc (0 : ℝ) 1 :=
    { toFun := fun z ↦ OnePoint.elim z ⟨0, left_mem_Icc.mpr zero_le_one⟩
        fun x ↦ ⟨(1 + (x : ℝ))⁻¹, hmem x⟩
      invFun := fun y ↦ if y.1 = 0 then ∞ else ((y.1⁻¹ - 1).toNNReal : HalfLineComp)
      left_inv := fun z ↦ by
        induction z using OnePoint.rec with
        | infty =>
          change (if (0 : ℝ) = 0 then ∞ else _) = ∞
          exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h
        | coe x =>
          have hne : (1 + (x : ℝ))⁻¹ ≠ 0 := inv_ne_zero (hpos x).ne'
          change (if (1 + (x : ℝ))⁻¹ = 0 then ∞ else
            ((((1 + (x : ℝ))⁻¹)⁻¹ - 1).toNNReal : HalfLineComp)) = (x : HalfLineComp)
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, inv_inv, add_sub_cancel_left,
            Real.toNNReal_coe]
      right_inv := fun y ↦ by
        by_cases hy : y.1 = 0
        · ext; simp [hy]
        · have hsub : 0 ≤ y.1⁻¹ - 1 :=
            sub_nonneg.mpr (one_le_inv₀ (lt_of_le_of_ne y.2.1 (Ne.symm hy)) |>.mpr y.2.2)
          change (if y.1 = 0 then ∞ else ((y.1⁻¹ - 1).toNNReal : HalfLineComp)).elim
            ⟨0, left_mem_Icc.mpr zero_le_one⟩ (fun x ↦ ⟨(1 + (x : ℝ))⁻¹, hmem x⟩) = y
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hy]
          ext; dsimp; rw [max_eq_left hsub, add_sub_cancel, inv_inv] }
  have hcont : Continuous e := by
    rw [OnePoint.continuous_iff]
    refine ⟨?_, Continuous.subtype_mk
      ((continuous_const.add continuous_subtype_val).inv₀ fun x ↦ (hpos x).ne') _⟩
    rw [coclosedCompact_nnreal_eq_atTop, tendsto_subtype_rng]
    exact tendsto_inv_atTop_zero.comp (tendsto_const_nhds.add_atTop (tendsto_atTop.mpr fun b ↦
      eventually_atTop.mpr ⟨b.toNNReal, fun x hx ↦ le_trans (Real.le_coe_toNNReal b) hx⟩))
  { toEquiv := e, continuous_toFun := hcont
    continuous_invFun := (Continuous.homeoOfEquivCompactToT2 (f := e) hcont).continuous_invFun }

@[simp] theorem halfLineEquivUnitI_coe (x : ℝ≥0) :
    (halfLineEquivUnitI (x : HalfLineComp) : ℝ) = (1 + (x : ℝ))⁻¹ := rfl
@[simp] theorem halfLineEquivUnitI_infty : (halfLineEquivUnitI ∞ : ℝ) = 0 := rfl

end StateSpace

/-! ### 2. Generator `exaAGenerator a b c` with boundary condition `\eqref{bc}` -/

section Generator

/-- Domain of `exaAGenerator a b c`: twice continuously differentiable on `[0, ∞)` with
`f'' ∈ C(HalfLineComp, ℝ)` and `a * f''(0) - b * f'(0) + c * f(0) = 0`. -/
def exaADomain (a b c : ℝ) : Submodule ℝ C(HalfLineComp, ℝ) where
  carrier := { f : C(HalfLineComp, ℝ) | ∃ (f' : ℝ → ℝ) (f'' : C(HalfLineComp, ℝ)),
    ContinuousOn f' (Set.Ici (0 : ℝ)) ∧
      (∀ x : ℝ, 0 ≤ x →
        HasDerivWithinAt (halfLineExtend f) (f' x) (Set.Ici 0) x ∧
          HasDerivWithinAt f' (f'' (x.toNNReal : HalfLineComp)) (Set.Ici 0) x) ∧
      a * f'' (0 : ℝ≥0) - b * f' 0 + c * f (0 : ℝ≥0) = 0 }
  add_mem' := by
    rintro f₁ f₂ ⟨f'₁, f''₁, hc₁, hd₁, hbc₁⟩ ⟨f'₂, f''₂, hc₂, hd₂, hbc₂⟩
    refine ⟨f'₁ + f'₂, f''₁ + f''₂, hc₁.add hc₂,
      fun x hx ↦ ⟨(hd₁ x hx).1.add (hd₂ x hx).1, (hd₁ x hx).2.add (hd₂ x hx).2⟩, ?_⟩
    simp only [Pi.add_apply, ContinuousMap.add_apply]; linarith
  zero_mem' := ⟨0, 0, continuousOn_const, fun x _ ↦
    ⟨hasDerivWithinAt_const x (Set.Ici 0) (0 : ℝ),
      hasDerivWithinAt_const x (Set.Ici 0) (0 : ℝ)⟩, by simp⟩
  smul_mem' := by
    rintro r f ⟨f', f'', hc, hd, hbc⟩
    refine ⟨r • f', r • f'', hc.const_smul r,
      fun x hx ↦ ⟨(hd x hx).1.const_smul r, (hd x hx).2.const_smul r⟩, ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, ContinuousMap.smul_apply]; linear_combination r * hbc

theorem exaADomain_def (a b c : ℝ) :
    (exaADomain a b c : Set C(HalfLineComp, ℝ)) =
      { f : C(HalfLineComp, ℝ) | ∃ (f' : ℝ → ℝ) (f'' : C(HalfLineComp, ℝ)),
        ContinuousOn f' (Set.Ici (0 : ℝ)) ∧
          (∀ x : ℝ, 0 ≤ x →
            HasDerivWithinAt (halfLineExtend f) (f' x) (Set.Ici 0) x ∧
              HasDerivWithinAt f' (f'' (x.toNNReal : HalfLineComp)) (Set.Ici 0) x) ∧
          a * f'' (0 : ℝ≥0) - b * f' 0 + c * f (0 : ℝ≥0) = 0 } := rfl

@[simp, grind =]
theorem mem_exaADomain_iff {a b c : ℝ} {f : C(HalfLineComp, ℝ)} :
    f ∈ exaADomain a b c ↔
      ∃ (f' : ℝ → ℝ) (f'' : C(HalfLineComp, ℝ)),
        ContinuousOn f' (Set.Ici (0 : ℝ)) ∧
          (∀ x : ℝ, 0 ≤ x →
            HasDerivWithinAt (halfLineExtend f) (f' x) (Set.Ici 0) x ∧
              HasDerivWithinAt f' (f'' (x.toNNReal : HalfLineComp)) (Set.Ici 0) x) ∧
          a * f'' (0 : ℝ≥0) - b * f' 0 + c * f (0 : ℝ≥0) = 0 := Iff.rfl

private lemma exaADomain_infty_deriv2_pos {f f'' : C(HalfLineComp, ℝ)} {f' : ℝ → ℝ}
    (hderiv : ∀ x : ℝ, 0 ≤ x →
      HasDerivWithinAt (halfLineExtend f) (f' x) (Set.Ici 0) x ∧
        HasDerivWithinAt f' (f'' (x.toNNReal : HalfLineComp)) (Set.Ici 0) x)
    (hpos : 0 < f'' ∞) : False := by
  let δ : ℝ := f'' ∞ / 2
  have hδ : 0 < δ := half_pos hpos
  have hlt : δ < f'' ∞ := by dsimp [δ]; linarith
  obtain ⟨M, hM⟩ := eventually_atTop.mp ((tendsto_halfLineExtend_atTop f'').eventually
    (Ici_mem_nhds hlt))
  let M₀ : ℝ := max 0 M
  have hM₀ : 0 ≤ M₀ := le_max_left 0 M
  have hf'_cont : ContinuousOn f' (Set.Ici M₀) := fun x hx ↦
    ((hderiv x (hM₀.trans hx)).2.continuousWithinAt).mono (Set.Ici_subset_Ici.mpr hM₀)
  have hmono1 : MonotoneOn (fun t : ℝ ↦ f' t - δ * t) (Set.Ici M₀) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici M₀)
      (hf'_cont.sub (continuous_const.mul continuous_id).continuousOn)
      (fun x hx ↦ ((hderiv x (hM₀.trans (interior_subset hx))).2.mono
        (interior_subset.trans (Set.Ici_subset_Ici.mpr hM₀))).sub
        (((hasDerivAt_id x).const_mul δ).congr_deriv (by simp)).hasDerivWithinAt)
      (fun x hx ↦ sub_nonneg.mpr (hM x ((le_max_right 0 M).trans (interior_subset hx))))
  let M₁ : ℝ := max M₀ ((1 - f' M₀ + δ * M₀) / δ)
  have hM₀M₁ : M₀ ≤ M₁ := le_max_left _ _
  have hf'_ge_one : ∀ x : ℝ, M₁ ≤ x → 1 ≤ f' x := fun x hx ↦ by
    have hstep := hmono1 (mem_Ici.mpr le_rfl) (mem_Ici.mpr (hM₀M₁.trans hx)) (hM₀M₁.trans hx)
    have hmul : 1 - f' M₀ + δ * M₀ ≤ δ * x := (div_le_iff₀' hδ).mp ((le_max_right _ _).trans hx)
    linarith
  have hmono2 : MonotoneOn (fun t : ℝ ↦ halfLineExtend f t - t) (Set.Ici M₁) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici M₁)
      ((continuous_halfLineExtend f).continuousOn.sub continuousOn_id)
      (fun x hx ↦ ((hderiv x (hM₀.trans (hM₀M₁.trans (interior_subset hx)))).1.mono
        (interior_subset.trans (Set.Ici_subset_Ici.mpr (hM₀.trans hM₀M₁)))).sub
        (hasDerivAt_id x).hasDerivWithinAt)
      (fun x hx ↦ sub_nonneg.mpr (hf'_ge_one x (interior_subset hx)))
  let x : ℝ := max M₁ (M₁ + (‖f‖ + 1 - halfLineExtend f M₁))
  have hxM₁ : M₁ ≤ x := le_max_left _ _
  have hstep2 := hmono2 (mem_Ici.mpr le_rfl) (mem_Ici.mpr hxM₁) hxM₁
  have hxbd : M₁ + (‖f‖ + 1 - halfLineExtend f M₁) ≤ x := le_max_right _ _
  linarith [le_trans (le_abs_self (halfLineExtend f x)) (abs_halfLineExtend_le f x)]

/-- Every `f` admitting continuous `f'` on `[0, ∞)` and `f'' ∈ C(HalfLineComp, ℝ)` satisfies
`f'' ∞ = 0`. -/
theorem exaADomain_infty_deriv2_eq_zero {f f'' : C(HalfLineComp, ℝ)} {f' : ℝ → ℝ}
    (hderiv : ∀ x : ℝ, 0 ≤ x →
      HasDerivWithinAt (halfLineExtend f) (f' x) (Set.Ici 0) x ∧
        HasDerivWithinAt f' (f'' (x.toNNReal : HalfLineComp)) (Set.Ici 0) x) :
    f'' (∞ : HalfLineComp) = 0 := by
  rcases lt_trichotomy (f'' (∞ : HalfLineComp)) 0 with hneg | hzero | hpos
  · exfalso
    exact exaADomain_infty_deriv2_pos (f := -f) (f'' := -f'') (f' := fun t ↦ -f' t)
      (fun x hx ↦ ⟨(hderiv x hx).1.neg, (hderiv x hx).2.neg⟩)
      (by rw [ContinuousMap.neg_apply]; exact neg_pos.mpr hneg)
  · exact hzero
  · exact absurd hpos (exaADomain_infty_deriv2_pos hderiv)

/-- First right-hand derivative of `halfLineExtend f` within `[0, ∞)`. -/
def halfLineDeriv (f : C(HalfLineComp, ℝ)) (x : ℝ) : ℝ :=
  derivWithin (halfLineExtend f) (Set.Ici 0) x

/-- Second derivative of `f` within `[0, ∞)`, extended by `0` at `∞`. -/
def halfLineDeriv2 (f : C(HalfLineComp, ℝ)) : HalfLineComp → ℝ :=
  fun z ↦ OnePoint.elim z 0 fun x : ℝ≥0 ↦ derivWithin (halfLineDeriv f) (Set.Ici 0) (x : ℝ)

theorem halfLineDeriv2_eq_of_hasDerivWithinAt {f f'' : C(HalfLineComp, ℝ)} {f' : ℝ → ℝ}
    (hderiv : ∀ x : ℝ, 0 ≤ x →
      HasDerivWithinAt (halfLineExtend f) (f' x) (Set.Ici 0) x ∧
        HasDerivWithinAt f' (f'' (x.toNNReal : HalfLineComp)) (Set.Ici 0) x) :
    halfLineDeriv2 f = f'' := by
  ext z
  induction z using OnePoint.rec with
  | infty => exact (exaADomain_infty_deriv2_eq_zero hderiv).symm
  | coe x =>
    have heqOn : Set.EqOn (halfLineDeriv f) f' (Set.Ici 0) := fun y hy ↦
      (hderiv y hy).1.derivWithin (uniqueDiffOn_Ici 0 y hy)
    have hx' := (hderiv (x : ℝ) x.coe_nonneg).2; rw [Real.toNNReal_coe] at hx'
    exact (hx'.congr heqOn (heqOn x.coe_nonneg)).derivWithin
      (uniqueDiffOn_Ici 0 (x : ℝ) x.coe_nonneg)

/-- Sticky-elastic-exit Brownian motion generator `A f = (1 / 2) • f''` on `C(HalfLineComp, ℝ)`. -/
def exaAGenerator (a b c : ℝ) : C(HalfLineComp, ℝ) →ₗ.[ℝ] C(HalfLineComp, ℝ) where
  domain := exaADomain a b c
  toFun :=
    { toFun := fun f ↦ (1 / 2 : ℝ) • ⟨halfLineDeriv2 (f : C(HalfLineComp, ℝ)), by
        obtain ⟨_, f'', _, hderiv, _⟩ := f.2
        rw [halfLineDeriv2_eq_of_hasDerivWithinAt hderiv]; exact f''.continuous⟩
      map_add' := fun f₁ f₂ ↦ by
        obtain ⟨f'₁, f''₁, _, hd₁, _⟩ := f₁.2; obtain ⟨f'₂, f''₂, _, hd₂, _⟩ := f₂.2
        ext z
        change (1 / 2 : ℝ) * halfLineDeriv2 ((f₁ : C(HalfLineComp, ℝ)) + f₂) z =
          (1 / 2 : ℝ) * halfLineDeriv2 (f₁ : C(HalfLineComp, ℝ)) z +
            (1 / 2 : ℝ) * halfLineDeriv2 (f₂ : C(HalfLineComp, ℝ)) z
        rw [halfLineDeriv2_eq_of_hasDerivWithinAt (f := (f₁ : C(HalfLineComp, ℝ)) + f₂)
            (f' := f'₁ + f'₂) (f'' := f''₁ + f''₂)
            fun x hx ↦ ⟨(hd₁ x hx).1.add (hd₂ x hx).1, (hd₁ x hx).2.add (hd₂ x hx).2⟩,
          halfLineDeriv2_eq_of_hasDerivWithinAt hd₁, halfLineDeriv2_eq_of_hasDerivWithinAt hd₂]
        simp only [ContinuousMap.add_apply]; ring
      map_smul' := fun r f ↦ by
        obtain ⟨f', f'', _, hd, _⟩ := f.2
        ext z
        change (1 / 2 : ℝ) * halfLineDeriv2 (r • (f : C(HalfLineComp, ℝ))) z =
          r * ((1 / 2 : ℝ) * halfLineDeriv2 (f : C(HalfLineComp, ℝ)) z)
        rw [halfLineDeriv2_eq_of_hasDerivWithinAt (f := r • (f : C(HalfLineComp, ℝ)))
            (f' := r • f') (f'' := r • f'')
            fun x hx ↦ ⟨(hd x hx).1.const_smul r, (hd x hx).2.const_smul r⟩,
          halfLineDeriv2_eq_of_hasDerivWithinAt hd]
        simp only [ContinuousMap.smul_apply, smul_eq_mul]; ring }

@[simp] theorem exaAGenerator_domain (a b c : ℝ) :
    (exaAGenerator a b c).domain = exaADomain a b c := rfl

theorem exaAGenerator_apply_eq_of_hasDerivWithinAt {a b c : ℝ} (f : (exaAGenerator a b c).domain)
    {f' : ℝ → ℝ} {f'' : C(HalfLineComp, ℝ)}
    (hderiv : ∀ x : ℝ, 0 ≤ x →
      HasDerivWithinAt (halfLineExtend (f : C(HalfLineComp, ℝ))) (f' x) (Set.Ici 0) x ∧
        HasDerivWithinAt f' (f'' (x.toNNReal : HalfLineComp)) (Set.Ici 0) x) :
    exaAGenerator a b c f = (1 / 2 : ℝ) • f'' := by
  ext z
  change (1 / 2 : ℝ) * halfLineDeriv2 (f : C(HalfLineComp, ℝ)) z = (1 / 2 : ℝ) * f'' z
  rw [halfLineDeriv2_eq_of_hasDerivWithinAt hderiv]

@[simp] theorem exaAGenerator_apply_infty {a b c : ℝ} (f : (exaAGenerator a b c).domain) :
    exaAGenerator a b c f (∞ : HalfLineComp) = 0 := by
  obtain ⟨_, _, _, hd, _⟩ := f.2
  rw [exaAGenerator_apply_eq_of_hasDerivWithinAt f hd, ContinuousMap.smul_apply, smul_eq_mul,
    exaADomain_infty_deriv2_eq_zero hd, mul_zero]

end Generator

/-! ### 3. Domain density and positive maximum principle -/

section DensityAndPMP

/-- Polynomial on `[0, 1]` pulled back to `C(HalfLineComp, ℝ)` via `halfLineEquivUnitI`. -/
def polyLift (p : ℝ[X]) : C(HalfLineComp, ℝ) :=
  (p.toContinuousMapOn (Set.Icc (0 : ℝ) 1)).comp
    ⟨halfLineEquivUnitI, halfLineEquivUnitI.continuous⟩

@[simp] theorem polyLift_apply (p : ℝ[X]) (z : HalfLineComp) :
    polyLift p z = p.eval (halfLineEquivUnitI z : ℝ) := by
  simp [polyLift]

theorem polyLift_coe (p : ℝ[X]) (x : ℝ≥0) :
    polyLift p (x : HalfLineComp) = p.eval ((1 + (x : ℝ))⁻¹) := by simp

/-- First derivative on `[0, ∞)` of `polyLift p`. -/
def polyLiftDeriv (p : ℝ[X]) (x : ℝ) : ℝ :=
  -p.derivative.eval ((1 + x)⁻¹) * ((1 + x)⁻¹) ^ 2

/-- Second derivative of `polyLift p` as an element of `C(HalfLineComp, ℝ)`. -/
def polyLiftDeriv2 (p : ℝ[X]) : C(HalfLineComp, ℝ) :=
  polyLift (p.derivative.derivative * Polynomial.X ^ 4 + 2 * p.derivative * Polynomial.X ^ 3)

theorem polyLift_hasDerivWithinAt (p : ℝ[X]) :
    ∀ x : ℝ, 0 ≤ x →
      HasDerivWithinAt (halfLineExtend (polyLift p)) (polyLiftDeriv p x) (Set.Ici 0) x ∧
        HasDerivWithinAt (polyLiftDeriv p) (polyLiftDeriv2 p (x.toNNReal : HalfLineComp))
          (Set.Ici 0) x := by
  intro x hx
  have h1x : 1 + x ≠ 0 := by linarith
  have hinv : HasDerivAt (fun y : ℝ ↦ (1 + y)⁻¹) (-((1 + x)⁻¹ ^ 2)) x :=
    (((hasDerivAt_id x).const_add 1).inv h1x).congr_deriv (by rw [id_eq, neg_div, one_div, inv_pow])
  have hd1 : HasDerivAt (fun y : ℝ ↦ p.eval ((1 + y)⁻¹)) (polyLiftDeriv p x) x := by
    refine ((p.hasDerivAt ((1 + x)⁻¹)).comp x hinv).congr_deriv ?_
    simp only [polyLiftDeriv]; ring
  have heqOn : Set.EqOn (fun y : ℝ ↦ p.eval ((1 + y)⁻¹)) (halfLineExtend (polyLift p))
      (Set.Ici 0) := fun y hy ↦ by rw [halfLineExtend_of_nonneg _ hy, polyLift_coe]; rfl
  have hd2_p' : HasDerivAt (fun y : ℝ ↦ p.derivative.eval ((1 + y)⁻¹))
      (-p.derivative.derivative.eval ((1 + x)⁻¹) * ((1 + x)⁻¹ ^ 2)) x := by
    refine ((p.derivative.hasDerivAt ((1 + x)⁻¹)).comp x hinv).congr_deriv ?_; ring
  have hd2_sq : HasDerivAt (fun y : ℝ ↦ ((1 + y)⁻¹) ^ 2) (-2 * ((1 + x)⁻¹) ^ 3) x :=
    (hinv.pow 2).congr_deriv (by ring)
  have hd2 : HasDerivAt (polyLiftDeriv p) ((polyLiftDeriv2 p) (x.toNNReal : HalfLineComp)) x := by
    refine ((hd2_p'.neg).mul hd2_sq).congr_deriv ?_
    change -(-p.derivative.derivative.eval (1 + x)⁻¹ * (1 + x)⁻¹ ^ 2) * (1 + x)⁻¹ ^ 2 +
        -p.derivative.eval (1 + x)⁻¹ * (-2 * (1 + x)⁻¹ ^ 3) =
      polyLiftDeriv2 p (x.toNNReal : HalfLineComp)
    rw [polyLiftDeriv2, polyLift_coe, Real.coe_toNNReal x hx]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_ofNat]; ring
  exact ⟨hd1.hasDerivWithinAt.congr heqOn.symm (heqOn hx).symm, hd2.hasDerivWithinAt⟩

theorem continuousOn_polyLiftDeriv (p : ℝ[X]) :
    ContinuousOn (polyLiftDeriv p) (Set.Ici 0) := by
  have hinvCont : ContinuousOn (fun y : ℝ ↦ (1 + y)⁻¹) (Set.Ici 0) :=
    ContinuousOn.inv₀ (by fun_prop : Continuous fun y : ℝ ↦ 1 + y).continuousOn
      fun y hy ↦ by linarith [mem_Ici.mp hy]
  exact ((p.derivative.continuous.continuousOn.comp hinvCont
    (Set.mapsTo_univ _ _)).neg).mul (hinvCont.pow 2)

/-- Cubic boundary collar cutoff `(max 0 (1 - y / δ)) ^ 3`. -/
def collarFun (δ y : ℝ) : ℝ := (max 0 (1 - y / δ)) ^ 3

/-- First derivative `-(3 / δ) * (max 0 (1 - y / δ)) ^ 2` of `collarFun δ`. -/
def collarDerivFun (δ y : ℝ) : ℝ := -(3 / δ) * (max 0 (1 - y / δ)) ^ 2

/-- Second derivative `(6 / δ ^ 2) * max 0 (1 - y / δ)` of `collarFun δ`. -/
def collarDeriv2Fun (δ y : ℝ) : ℝ := (6 / δ ^ 2) * max 0 (1 - y / δ)

@[simp] theorem collarFun_apply (δ y : ℝ) : collarFun δ y = (max 0 (1 - y / δ)) ^ 3 := rfl

@[simp] theorem collarDerivFun_apply (δ y : ℝ) :
    collarDerivFun δ y = -(3 / δ) * (max 0 (1 - y / δ)) ^ 2 := rfl

@[simp] theorem collarDeriv2Fun_apply (δ y : ℝ) :
    collarDeriv2Fun δ y = (6 / δ ^ 2) * max 0 (1 - y / δ) := rfl

@[continuity, fun_prop] theorem continuous_collarFun (δ : ℝ) : Continuous (collarFun δ) := by
  unfold collarFun; fun_prop

@[continuity, fun_prop] theorem continuous_collarDerivFun (δ : ℝ) :
    Continuous (collarDerivFun δ) := by
  unfold collarDerivFun; fun_prop

@[continuity, fun_prop] theorem continuous_collarDeriv2Fun (δ : ℝ) :
    Continuous (collarDeriv2Fun δ) := by
  unfold collarDeriv2Fun; fun_prop

private lemma hasDerivAt_max_pow {k : ℕ} (hk : 2 ≤ k) (u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (max 0 t) ^ k) ((k : ℝ) * (max 0 u) ^ (k - 1)) u := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · have hev : (fun t : ℝ ↦ (max 0 t) ^ k) =ᶠ[𝓝 u] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (Iio_mem_nhds hu) fun t (ht : t < 0) ↦ by
        dsimp only; rw [max_eq_left ht.le, zero_pow (by omega)]
    rw [max_eq_left hu.le, zero_pow (by omega), mul_zero]
    exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [max_self, zero_pow (by omega), mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have hbd : ∀ t : ℝ, ‖t⁻¹ • ((max 0 (0 + t)) ^ k - (max 0 0) ^ k)‖ ≤ |t| ^ (k - 1) := by
      intro t
      by_cases ht : t = 0
      · subst ht; simp
      · rw [zero_add, max_self, zero_pow (by omega), sub_zero, smul_eq_mul, Real.norm_eq_abs,
          abs_mul, abs_inv, abs_of_nonneg (pow_nonneg (le_max_left 0 t) k)]
        calc |t|⁻¹ * (max 0 t) ^ k
            ≤ |t|⁻¹ * |t| ^ k := mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (le_max_left 0 t) (max_le (abs_nonneg t) (le_abs_self t)) k)
              (inv_nonneg.mpr (abs_nonneg t))
          _ = |t| ^ (k - 1) := by
              rw [show |t| ^ k = |t| * |t| ^ (k - 1) by
                  rw [← pow_succ', Nat.sub_add_cancel (by omega)],
                ← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr ht), one_mul]
    have h0 : Tendsto (fun t : ℝ ↦ |t| ^ (k - 1)) (𝓝[≠] 0) (𝓝 0) := by
      have hc : Tendsto (fun t : ℝ ↦ |t| ^ (k - 1)) (𝓝 0) (𝓝 (|0| ^ (k - 1))) :=
        (by fun_prop : Continuous fun t : ℝ ↦ |t| ^ (k - 1)).continuousAt.tendsto
      rw [abs_zero, zero_pow (by omega)] at hc; exact hc.mono_left nhdsWithin_le_nhds
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) hbd h0)
  · have hev : (fun t : ℝ ↦ (max 0 t) ^ k) =ᶠ[𝓝 u] fun t ↦ t ^ k :=
      Filter.eventually_of_mem (Ioi_mem_nhds hu) fun t (ht : 0 < t) ↦ by
        dsimp only; rw [max_eq_right ht.le]
    rw [max_eq_right hu.le]
    exact (((hasDerivAt_id u).pow k).congr_deriv (by simp)).congr_of_eventuallyEq hev

theorem hasDerivAt_collarFun (δ y : ℝ) : HasDerivAt (collarFun δ) (collarDerivFun δ y) y := by
  have hlin : HasDerivAt (fun z : ℝ ↦ 1 - z / δ) (-δ⁻¹) y := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id y).div_const δ).const_sub 1
  refine ((hasDerivAt_max_pow (by omega : 2 ≤ 3) (1 - y / δ)).comp y hlin).congr_deriv ?_
  simp only [collarDerivFun_apply, div_eq_mul_inv]; norm_num; ring

theorem hasDerivAt_collarDerivFun (δ y : ℝ) :
    HasDerivAt (collarDerivFun δ) (collarDeriv2Fun δ y) y := by
  have hlin : HasDerivAt (fun z : ℝ ↦ 1 - z / δ) (-δ⁻¹) y := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id y).div_const δ).const_sub 1
  have hcomp := (((hasDerivAt_max_pow (by omega : 2 ≤ 2) (1 - y / δ)).comp y hlin).const_mul
    (-(3 / δ)))
  refine (hcomp.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  simp only [collarDeriv2Fun_apply, div_eq_mul_inv, sq]; norm_num; ring

private def collarBump (δ : ℝ) (hδ : 0 < δ) : C(HalfLineComp, ℝ) :=
  halfLineCMapMk (collarFun δ) 0 (continuous_collarFun δ).continuousOn
    (tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨δ, fun y hy ↦ by
      simp [max_eq_left (sub_nonpos.mpr ((one_le_div hδ).mpr hy))]⟩))

private def collarBumpDeriv2 (δ : ℝ) (hδ : 0 < δ) : C(HalfLineComp, ℝ) :=
  halfLineCMapMk (collarDeriv2Fun δ) 0 (continuous_collarDeriv2Fun δ).continuousOn
    (tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨δ, fun y hy ↦ by
      simp [max_eq_left (sub_nonpos.mpr ((one_le_div hδ).mpr hy))]⟩))

private lemma norm_collarBump_le_one (δ : ℝ) (hδ : 0 < δ) : ‖collarBump δ hδ‖ ≤ 1 := by
  rw [ContinuousMap.norm_le _ zero_le_one]
  intro z; induction z using OnePoint.rec with
  | infty => rw [collarBump, halfLineCMapMk_infty, norm_zero]; exact zero_le_one
  | coe x =>
    rw [collarBump, halfLineCMapMk_coe, Real.norm_eq_abs, collarFun_apply]
    have h0 : 0 ≤ max (0 : ℝ) (1 - (x : ℝ) / δ) := le_max_left 0 _
    rw [abs_of_nonneg (pow_nonneg h0 3)]
    exact pow_le_one₀ h0 (max_le zero_le_one (sub_le_self 1 (div_nonneg x.coe_nonneg hδ.le)))

private lemma collarBump_hasDerivWithinAt (δ : ℝ) (hδ : 0 < δ) :
    ∀ x : ℝ, 0 ≤ x →
      HasDerivWithinAt (halfLineExtend (collarBump δ hδ)) (collarDerivFun δ x) (Set.Ici 0) x ∧
        HasDerivWithinAt (collarDerivFun δ)
          ((collarBumpDeriv2 δ hδ) (x.toNNReal : HalfLineComp)) (Set.Ici 0) x := by
  intro x hx
  have heqOn : Set.EqOn (collarFun δ) (halfLineExtend (collarBump δ hδ)) (Set.Ici 0) :=
    fun y hy ↦ by rw [halfLineExtend_of_nonneg _ hy, collarBump, halfLineCMapMk_coe]; rfl
  refine ⟨(hasDerivAt_collarFun δ x).hasDerivWithinAt.congr heqOn.symm (heqOn hx).symm, ?_⟩
  rw [collarBumpDeriv2, halfLineCMapMk_coe, Real.coe_toNNReal x hx]
  exact (hasDerivAt_collarDerivFun δ x).hasDerivWithinAt

/-- The domain `exaADomain a b c` is dense in `C(HalfLineComp, ℝ)` for `a, c ≥ 0`, `a + b > 0`. -/
theorem dense_exaADomain {a b c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hab : 0 < a + b) :
    Dense (exaADomain a b c : Set C(HalfLineComp, ℝ)) := by
  rw [Metric.dense_iff]
  intro f ε hε
  let f₀ : C(Set.Icc (0 : ℝ) 1, ℝ) :=
    f.comp ⟨halfLineEquivUnitI.symm, halfLineEquivUnitI.symm.continuous⟩
  obtain ⟨p, hp⟩ := exists_polynomial_near_continuousMap 0 1 f₀ (ε / 2) (half_pos hε)
  let q : C(HalfLineComp, ℝ) := polyLift p
  have hqf : ‖q - f‖ < ε / 2 := by
    have hnorm : ‖q - f‖ ≤ ‖p.toContinuousMapOn (Set.Icc (0 : ℝ) 1) - f₀‖ := by
      rw [ContinuousMap.norm_le _ (norm_nonneg _)]; intro z
      have hval : (q - f) z = (p.toContinuousMapOn (Set.Icc (0 : ℝ) 1) - f₀)
          (halfLineEquivUnitI z) := by simp [q, f₀]
      rw [hval]; exact ContinuousMap.norm_coe_le_norm _ _
    exact hnorm.trans_lt hp
  let R₀ : ℝ := a * polyLiftDeriv2 p (0 : ℝ≥0) - b * polyLiftDeriv p 0 + c * q (0 : ℝ≥0)
  let δ : ℝ := min 1 (ε * (a + b) / (2 * (|R₀| + 1)))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos (mul_pos hε hab) (by positivity))
  let Lψ : ℝ := a * (6 / δ ^ 2) + b * (3 / δ) + c
  have hLψ_lower : 3 * (a + b) / δ ≤ Lψ := by
    have ha_ineq : 3 * a / δ ≤ 6 * a / δ ^ 2 := by
      have h1 : 3 * a * δ ≤ 6 * a := by nlinarith [min_le_left 1 (ε * (a + b) / (2 * (|R₀| + 1)))]
      calc 3 * a / δ = (3 * a * δ) / δ ^ 2 := by field_simp [hδ_pos.ne']
        _ ≤ (6 * a) / δ ^ 2 := div_le_div_of_nonneg_right h1 (by positivity)
    dsimp only [Lψ]
    linarith [show a * (6 / δ ^ 2) = 6 * a / δ ^ 2 by ring,
      show b * (3 / δ) = 3 * b / δ by ring, show 3 * (a + b) / δ = 3 * a / δ + 3 * b / δ by ring]
  have hLψ_pos : 0 < Lψ := lt_of_lt_of_le (div_pos (mul_pos (by norm_num) hab) hδ_pos) hLψ_lower
  let s : ℝ := -R₀ / Lψ
  let ψ := collarBump δ hδ_pos; let ψ'' := collarBumpDeriv2 δ hδ_pos
  let g : C(HalfLineComp, ℝ) := q + s • ψ
  have hg_mem : g ∈ exaADomain a b c := by
    refine ⟨polyLiftDeriv p + s • collarDerivFun δ, polyLiftDeriv2 p + s • ψ'',
      (continuousOn_polyLiftDeriv p).add
        ((continuous_const.mul (continuous_collarDerivFun δ)).continuousOn),
      fun x hx ↦ ⟨(polyLift_hasDerivWithinAt p x hx).1.add
        ((collarBump_hasDerivWithinAt δ hδ_pos x hx).1.const_smul s),
        (polyLift_hasDerivWithinAt p x hx).2.add
          ((collarBump_hasDerivWithinAt δ hδ_pos x hx).2.const_smul s)⟩, ?_⟩
    have hψ0 : ψ (0 : ℝ≥0) = 1 := by simp [ψ, collarBump]
    have hψ'0 : collarDerivFun δ 0 = -(3 / δ) := by simp
    have hψ''0 : ψ'' (0 : ℝ≥0) = 6 / δ ^ 2 := by simp [ψ'', collarBumpDeriv2]
    simp only [g, ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul, Pi.add_apply,
      Pi.smul_apply, hψ0, hψ'0, hψ''0]
    rw [show a * (polyLiftDeriv2 p (0 : ℝ≥0) + s * (6 / δ ^ 2)) -
        b * (polyLiftDeriv p 0 + s * -(3 / δ)) + c * (q (0 : ℝ≥0) + s * 1) = R₀ + s * Lψ by
      dsimp only [R₀, Lψ]; ring]
    dsimp only [s]; field_simp [hLψ_pos.ne']; ring
  have hsψ_lt : ‖s • ψ‖ < ε / 2 := by
    rw [norm_smul, Real.norm_eq_abs]
    have hs_le : |s| ≤ |R₀| * δ / (3 * (a + b)) := by
      dsimp only [s]
      rw [abs_div, abs_neg, abs_of_pos hLψ_pos, div_le_div_iff₀ hLψ_pos (by positivity)]
      calc |R₀| * (3 * (a + b)) = |R₀| * (3 * (a + b) / δ) * δ := by field_simp [hδ_pos.ne']
        _ ≤ |R₀| * Lψ * δ := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hLψ_lower (abs_nonneg _)) hδ_pos.le
        _ = |R₀| * δ * Lψ := by ring
    have hδ_bd : |R₀| * δ / (3 * (a + b)) ≤ (|R₀| / (|R₀| + 1)) * (ε / 6) := by
      have h1 : δ ≤ ε * (a + b) / (2 * (|R₀| + 1)) := min_le_right _ _
      calc |R₀| * δ / (3 * (a + b))
          ≤ |R₀| * (ε * (a + b) / (2 * (|R₀| + 1))) / (3 * (a + b)) := by gcongr
        _ = (|R₀| / (|R₀| + 1)) * (ε / 6) := by
            field_simp [hab.ne', (by positivity : |R₀| + 1 ≠ 0)]; ring
    calc |s| * ‖ψ‖ ≤ |s| * 1 :=
          mul_le_mul_of_nonneg_left (norm_collarBump_le_one δ hδ_pos) (abs_nonneg _)
      _ = |s| := mul_one _
      _ ≤ (|R₀| / (|R₀| + 1)) * (ε / 6) := hs_le.trans hδ_bd
      _ < 1 * (ε / 6) :=
          mul_lt_mul_of_pos_right ((div_lt_one (by positivity)).mpr (by linarith)) (by positivity)
      _ < ε / 2 := by linarith
  refine ⟨g, ?_, hg_mem⟩
  rw [Metric.mem_ball, dist_eq_norm]
  calc ‖g - f‖ = ‖(q - f) + s • ψ‖ := by
        congr 1; ext z; simp only [g, ContinuousMap.sub_apply, ContinuousMap.add_apply]; ring
    _ ≤ ‖q - f‖ + ‖s • ψ‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hqf hsψ_lt
    _ = ε := add_halves ε

theorem second_deriv_nonpos_of_isMaxOn_Ici {f : C(HalfLineComp, ℝ)} {f' : ℝ → ℝ}
    {f'' : C(HalfLineComp, ℝ)}
    (hderiv : ∀ x : ℝ, 0 ≤ x →
      HasDerivWithinAt (halfLineExtend f) (f' x) (Set.Ici 0) x ∧
        HasDerivWithinAt f' (f'' (x.toNNReal : HalfLineComp)) (Set.Ici 0) x)
    {x₀ : ℝ≥0} (hmax : ∀ z : HalfLineComp, f z ≤ f (x₀ : HalfLineComp))
    (hf'0 : f' (x₀ : ℝ) = 0) : f'' (x₀ : HalfLineComp) ≤ 0 := by
  by_contra hpos; push Not at hpos
  have hlim : Tendsto (fun y : ℝ ↦ (f' y - f' (x₀ : ℝ)) / (y - (x₀ : ℝ)))
      (𝓝[>] (x₀ : ℝ)) (𝓝 (f'' (x₀ : HalfLineComp))) := by
    have hd := (hderiv (x₀ : ℝ) x₀.coe_nonneg).2; rw [Real.toNNReal_coe] at hd
    exact ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp
      (hd.mono fun _ hy ↦ x₀.coe_nonneg.trans (le_of_lt hy))).congr' (by
      filter_upwards [self_mem_nhdsWithin] with y _; simp [slope_def_field])
  obtain ⟨δ, _, hball⟩ := Metric.mem_nhdsWithin_iff.mp (hlim.eventually (Ioi_mem_nhds hpos))
  let b : ℝ := (x₀ : ℝ) + δ / 2
  have hxb : (x₀ : ℝ) < b := by dsimp [b]; linarith
  obtain ⟨ξ, hξmem, hξslope⟩ := exists_hasDerivAt_eq_slope (halfLineExtend f) f' hxb
    (continuous_halfLineExtend f).continuousOn fun y hy ↦
      ((hderiv y (x₀.coe_nonneg.trans hy.1.le)).1).hasDerivAt
        (Ici_mem_nhds (lt_of_le_of_lt x₀.coe_nonneg hy.1))
  have hξ_in : ξ ∈ Metric.ball (x₀ : ℝ) δ ∩ Set.Ioi (x₀ : ℝ) :=
    ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hξmem.1)]
        have := hξmem.2; dsimp [b] at this; linarith, hξmem.1⟩
  have hf'ξ_pos : 0 < f' ξ := by
    have h1 := mul_pos (hball hξ_in) (sub_pos.mpr hξmem.1)
    rwa [div_mul_cancel₀ _ (sub_ne_zero.mpr hξmem.1.ne'), hf'0, sub_zero] at h1
  have hfb_gt : halfLineExtend f (x₀ : ℝ) < halfLineExtend f b := by
    have h1 := mul_pos hf'ξ_pos (sub_pos.mpr hxb)
    rw [hξslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hxb.ne')] at h1; linarith
  have hfb_le : halfLineExtend f b ≤ halfLineExtend f (x₀ : ℝ) := by
    rw [halfLineExtend_of_nonneg f (x₀.coe_nonneg.trans hxb.le), halfLineExtend_coe]; exact hmax _
  linarith

private lemma deriv_nonpos_at_zero_of_isMaxOn {f : C(HalfLineComp, ℝ)} {f' : ℝ → ℝ}
    {f'' : C(HalfLineComp, ℝ)}
    (hderiv : ∀ x : ℝ, 0 ≤ x →
      HasDerivWithinAt (halfLineExtend f) (f' x) (Set.Ici 0) x ∧
        HasDerivWithinAt f' (f'' (x.toNNReal : HalfLineComp)) (Set.Ici 0) x)
    (hmax : ∀ z : HalfLineComp, f z ≤ f ((0 : ℝ≥0) : HalfLineComp)) : f' 0 ≤ 0 := by
  have hlim : Tendsto (fun y : ℝ ↦ (halfLineExtend f y - halfLineExtend f 0) / (y - 0))
      (𝓝[>] (0 : ℝ)) (𝓝 (f' 0)) :=
    ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp
      ((hderiv 0 le_rfl).1.mono Ioi_subset_Ici_self)).congr' (by
      filter_upwards [self_mem_nhdsWithin] with y _; simp [slope_def_field])
  refine le_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
  refine div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ?_) (sub_nonneg.mpr hy.le)
  rw [halfLineExtend_of_nonneg f hy.le, halfLineExtend_def, Real.toNNReal_zero]; exact hmax _

/-- `exaAGenerator a b c` satisfies the positive maximum principle (`a, b, c ≥ 0`, `a + b > 0`). -/
theorem positiveMaximumPrinciple_exaAGenerator {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hab : 0 < a + b) : PositiveMaximumPrinciple (exaAGenerator a b c) := by
  intro f x₀ hx₀ hmax
  obtain ⟨f', f'', _, hderiv, hbc⟩ := f.2
  rw [exaAGenerator_apply_eq_of_hasDerivWithinAt f hderiv, ContinuousMap.smul_apply, smul_eq_mul]
  refine mul_nonpos_of_nonneg_of_nonpos (by norm_num) ?_
  induction x₀ using OnePoint.rec with
  | infty => exact (exaADomain_infty_deriv2_eq_zero hderiv).le
  | coe x =>
    by_cases hx_pos : 0 < (x : ℝ)
    · have hloc : IsLocalMax (halfLineExtend (f : C(HalfLineComp, ℝ))) (x : ℝ) :=
        Filter.Eventually.of_forall fun y ↦ by
          rw [halfLineExtend_def, halfLineExtend_coe]; exact hmax _
      exact second_deriv_nonpos_of_isMaxOn_Ici hderiv hmax
        (hloc.hasDerivAt_eq_zero
          (((hderiv (x : ℝ) x.coe_nonneg).1).hasDerivAt (Ici_mem_nhds hx_pos)))
    · have hx0 : x = 0 := NNReal.eq (le_antisymm (not_lt.mp hx_pos) x.coe_nonneg)
      subst hx0
      have hf'0 : f' 0 ≤ 0 := deriv_nonpos_at_zero_of_isMaxOn hderiv hmax
      have haf'' : a * f'' (0 : ℝ≥0) ≤ 0 := by
        have h1 : b * f' 0 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb hf'0
        have h2 : 0 ≤ c * (f : C(HalfLineComp, ℝ)) (0 : ℝ≥0) := mul_nonneg hc hx₀
        linarith
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb_pos : 0 < b := by linarith
        have hbf' : b * f' 0 = c * (f : C(HalfLineComp, ℝ)) (0 : ℝ≥0) := by linarith
        have hf'0_eq : f' 0 = 0 :=
          (mul_eq_zero.mp (le_antisymm (mul_nonpos_of_nonneg_of_nonpos hb hf'0)
            (hbf' ▸ mul_nonneg hc hx₀))).resolve_left hb_pos.ne'
        exact second_deriv_nonpos_of_isMaxOn_Ici hderiv hmax hf'0_eq
      · exact nonpos_of_mul_nonpos_right haf'' ha_pos

end DensityAndPMP

end Papers.arxiv_2204_09354
end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonid Berezansky, Elena Braverman,
   "Exponential stability for a system of second and first order delay differential equations",
   arXiv:2206.05792, https://arxiv.org/abs/2206.05792, DOI:
   https://doi.org/10.1016/j.aml.2022.108127. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.DelayDifferential.Basic
public import PaperLib.LinearAlgebra.Matrix.SmallGain
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/-!
# Core Definitions for Berezansky–Braverman (arXiv:2206.05792)

Core definitions, API lemmas, stability predicates, stability matrix `(3.0)`, Theorem 3.1
coefficient bounds, and a non-vacuity witness for the coupled second-order and first-order
delay differential system of Berezansky and Braverman (`arXiv:2206.05792`):
$$
\ddot{x}(t) + a_1(t)\dot{x}(h_1(t)) + a_2(t)x(h_2(t)) + a_3(t)u(h_3(t)) = f_1(t),
$$
$$
\dot{u}(t) + b_1(t)u(g_1(t)) + b_2(t)x(g_2(t)) = f_2(t).
$$

## Main declarations

* `essSupOn`: essential supremum norm `‖f‖_S` on `S ⊆ ℝ` via `eLpNorm`.
* `CoupledDelayEq`, `CoupledDelayEq.maxDelay`, `CoupledDelayEq.IsAdmissible`: system data and
  standing assumption `(a1)`.
* `IsAdmissibleInitial`, `initSupNorm`, `initSupNormStrictLt`, `IsAdmissibleForcing`: standing
  assumptions `(a2)` and initial-history supremum norms (repaired `t ≤ t₀` and literal `t < t₀`).
* `vel`, `IsCoupledDelaySol`: velocity extension and Carathéodory solution predicate for
  `(2.3)–(2.5)` (with `u` locally absolutely continuous on `[t₀, ∞)`).
* `IsUniformlyExpStable`, `IsUniformlyExpStableStrictLt`: uniform exponential stability
  (repaired `t ≤ t₀` and literal `t < t₀`).
* `stabilityMatrix`, `Theorem31Bounds`, and `exists_admissible_theorem31Bounds_perronRoot_lt_one`.
-/

public section

namespace Papers.arxiv_2206_05792

open Filter MeasureTheory Set
open scoped ENNReal Matrix Pointwise Topology

/-! ### 1. Essential Supremum Norm on Subsets of `ℝ` -/

section EssSupOn

/-- Essential supremum of `|f|` on a subset `S ⊆ ℝ` with respect to Lebesgue measure. -/
noncomputable def essSupOn (S : Set ℝ) (f : ℝ → ℝ) : ℝ :=
  (eLpNorm f ∞ (volume.restrict S)).toReal

/-- Definitional unfolding of `essSupOn`. -/
theorem essSupOn_def (S : Set ℝ) (f : ℝ → ℝ) :
    essSupOn S f = (eLpNorm f ∞ (volume.restrict S)).toReal := by rfl

/-- `essSupOn S f` is always nonnegative. -/
theorem essSupOn_nonneg (S : Set ℝ) (f : ℝ → ℝ) : 0 ≤ essSupOn S f :=
  ENNReal.toReal_nonneg

/-- An a.e. bound `|f t| ≤ C` on `S` with `0 ≤ C` implies `essSupOn S f ≤ C`. -/
theorem essSupOn_le_of_ae_le {S : Set ℝ} {f : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ᵐ t ∂volume.restrict S, |f t| ≤ C) : essSupOn S f ≤ C := by
  by_cases hm : AEStronglyMeasurable f (volume.restrict S)
  · rw [essSupOn_def, eLpNorm_exponent_top hm]
    exact ENNReal.toReal_le_of_le_ofReal hC
      (eLpNormEssSup_le_of_ae_bound (by simpa only [Real.norm_eq_abs] using hf))
  · rw [essSupOn_def, eLpNorm_of_not_aestronglyMeasurable hm, ENNReal.toReal_top]
    exact hC

/-- A pointwise bound `|f t| ≤ C` on a measurable set `S` with `0 ≤ C` implies
`essSupOn S f ≤ C`. -/
theorem essSupOn_le_of_forall {S : Set ℝ} (hS : MeasurableSet S) {f : ℝ → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hf : ∀ t ∈ S, |f t| ≤ C) : essSupOn S f ≤ C :=
  essSupOn_le_of_ae_le hC ((ae_restrict_iff' hS).mpr (Eventually.of_forall hf))

/-- When `eLpNorm f ∞ (volume.restrict S) ≠ ⊤`, `|f t| ≤ essSupOn S f` holds a.e. on `S`. -/
theorem ae_abs_le_essSupOn {S : Set ℝ} {f : ℝ → ℝ}
    (hf : eLpNorm f ∞ (volume.restrict S) ≠ ⊤) :
    ∀ᵐ t ∂volume.restrict S, |f t| ≤ essSupOn S f := by
  have hm := aestronglyMeasurable_of_eLpNorm_ne_top hf
  have hle := ae_le_eLpNormEssSup (f := f) (μ := volume.restrict S)
  rw [← eLpNorm_exponent_top hm] at hle
  filter_upwards [hle] with t ht
  rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_toReal hf] at ht
  exact (ENNReal.ofReal_le_ofReal_iff (essSupOn_nonneg S f)).mp ht

/-- When `MemLp f ∞ (volume.restrict S)`, `|f t| ≤ essSupOn S f` holds a.e. on `S`. -/
theorem ae_abs_le_essSupOn_of_memLp {S : Set ℝ} {f : ℝ → ℝ}
    (hf : MemLp f ∞ (volume.restrict S)) :
    ∀ᵐ t ∂volume.restrict S, |f t| ≤ essSupOn S f :=
  ae_abs_le_essSupOn hf.eLpNorm_ne_top

/-- `essSupOn S` respects a.e. equality on `S`. -/
theorem essSupOn_congr_ae {S : Set ℝ} {f g : ℝ → ℝ}
    (h : f =ᵐ[volume.restrict S] g) : essSupOn S f = essSupOn S g := by
  simp only [essSupOn_def, eLpNorm_congr_ae h]

/-- Monotonicity of `essSupOn S` under a.e. domination `|f t| ≤ |g t|` when `g` has finite
`L^∞` seminorm on `S`. -/
theorem essSupOn_mono_ae {S : Set ℝ} {f g : ℝ → ℝ}
    (hg : eLpNorm g ∞ (volume.restrict S) ≠ ⊤)
    (h : ∀ᵐ t ∂volume.restrict S, |f t| ≤ |g t|) : essSupOn S f ≤ essSupOn S g := by
  refine essSupOn_le_of_ae_le (essSupOn_nonneg S g) ?_
  filter_upwards [h, ae_abs_le_essSupOn hg] with t hfg hgb
  exact hfg.trans hgb

/-- Monotonicity of `essSupOn` under set inclusion when `eLpNorm f ∞ (volume.restrict T) ≠ ⊤`. -/
theorem essSupOn_mono_set {S T : Set ℝ} (hST : S ⊆ T) {f : ℝ → ℝ}
    (hf : eLpNorm f ∞ (volume.restrict T) ≠ ⊤) : essSupOn S f ≤ essSupOn T f := by
  rw [essSupOn_def, essSupOn_def]
  exact ENNReal.toReal_mono hf (eLpNorm_mono_measure f (Measure.restrict_mono hST le_rfl))

/-- Monotonicity of `essSupOn` under set inclusion when `MemLp f ∞ (volume.restrict T)`. -/
theorem essSupOn_mono_set_of_memLp {S T : Set ℝ} (hST : S ⊆ T) {f : ℝ → ℝ}
    (hf : MemLp f ∞ (volume.restrict T)) : essSupOn S f ≤ essSupOn T f :=
  essSupOn_mono_set hST hf.eLpNorm_ne_top

@[simp]
theorem essSupOn_zero (S : Set ℝ) : essSupOn S (0 : ℝ → ℝ) = 0 := by simp [essSupOn_def]

@[simp]
theorem essSupOn_fun_zero (S : Set ℝ) : essSupOn S (fun _ ↦ (0 : ℝ)) = 0 := essSupOn_zero S

@[simp]
theorem essSupOn_neg (S : Set ℝ) (f : ℝ → ℝ) : essSupOn S (-f) = essSupOn S f := by
  simp [essSupOn_def]

/-- `essSupOn` of `|f|` equals `essSupOn` of `f` when `f` is a.e. strongly measurable on `S`. -/
theorem essSupOn_abs {S : Set ℝ} {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict S)) :
    essSupOn S (fun t ↦ |f t|) = essSupOn S f := by
  simp only [essSupOn_def]
  congr 1
  simpa only [Real.norm_eq_abs] using eLpNorm_norm f hf

/-- Triangle inequality for `essSupOn` when both functions have finite `L^∞` seminorms on `S`. -/
theorem essSupOn_add_le {S : Set ℝ} {f g : ℝ → ℝ}
    (hf : eLpNorm f ∞ (volume.restrict S) ≠ ⊤)
    (hg : eLpNorm g ∞ (volume.restrict S) ≠ ⊤) :
    essSupOn S (f + g) ≤ essSupOn S f + essSupOn S g := by
  rw [essSupOn_def, essSupOn_def, essSupOn_def, ← ENNReal.toReal_add hf hg]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf, hg⟩) (eLpNorm_add_le le_top)

/-- Triangle inequality for `essSupOn` under `MemLp`. -/
theorem essSupOn_add_le_of_memLp {S : Set ℝ} {f g : ℝ → ℝ}
    (hf : MemLp f ∞ (volume.restrict S)) (hg : MemLp g ∞ (volume.restrict S)) :
    essSupOn S (f + g) ≤ essSupOn S f + essSupOn S g :=
  essSupOn_add_le hf.eLpNorm_ne_top hg.eLpNorm_ne_top

/-- Triangle inequality for `essSupOn` on differences. -/
theorem essSupOn_sub_le {S : Set ℝ} {f g : ℝ → ℝ}
    (hf : eLpNorm f ∞ (volume.restrict S) ≠ ⊤)
    (hg : eLpNorm g ∞ (volume.restrict S) ≠ ⊤) :
    essSupOn S (f - g) ≤ essSupOn S f + essSupOn S g := by
  rw [sub_eq_add_neg]
  refine (essSupOn_add_le hf ?_).trans_eq (by rw [essSupOn_neg])
  simpa only [eLpNorm_neg] using hg

@[simp]
theorem essSupOn_const_smul (S : Set ℝ) (c : ℝ) (f : ℝ → ℝ) :
    essSupOn S (c • f) = |c| * essSupOn S f := by
  rw [essSupOn_def, essSupOn_def, eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg c)]

/-- Scalar-multiplication homogeneity of `essSupOn` in pointwise multiplication form. -/
theorem essSupOn_const_mul (S : Set ℝ) (c : ℝ) (f : ℝ → ℝ) :
    essSupOn S (fun t ↦ c * f t) = |c| * essSupOn S f :=
  essSupOn_const_smul S c f

/-- Constant function bound for `essSupOn` on any subset `S ⊆ ℝ`. -/
theorem essSupOn_const_le (S : Set ℝ) {c : ℝ} (hc : 0 ≤ c) :
    essSupOn S (fun _ ↦ c) ≤ c :=
  essSupOn_le_of_ae_le hc (Eventually.of_forall fun _ ↦ (abs_of_nonneg hc).le)

/-- Exact `essSupOn` evaluation for a constant function on a ray `[t₀, ∞)`. -/
@[simp]
theorem essSupOn_const_Ici (t₀ c : ℝ) : essSupOn (Ici t₀) (fun _ ↦ c) = |c| := by
  have hne : (volume.restrict (Ici t₀)) ≠ 0 := by
    intro h0
    have hvol : volume (Ici t₀) = 0 := by
      simpa using congrArg (fun μ : Measure ℝ ↦ μ univ) h0
    rw [Real.volume_Ici] at hvol
    exact ENNReal.top_ne_zero hvol
  rw [essSupOn_def, eLpNorm_exponent_top aestronglyMeasurable_const, eLpNormEssSup_const c hne,
    Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg c)]

/-- Bound on `essSupOn S (f / g)` when `0 < α ≤ g t` a.e. on `S` and `f` has finite `L^∞`
seminorm on `S`. -/
theorem essSupOn_div_le_of_ae_ge {S : Set ℝ} {f g : ℝ → ℝ} {α : ℝ} (hα : 0 < α)
    (hf : eLpNorm f ∞ (volume.restrict S) ≠ ⊤)
    (hge : ∀ᵐ t ∂volume.restrict S, α ≤ g t) : essSupOn S (f / g) ≤ essSupOn S f / α := by
  refine essSupOn_le_of_ae_le (div_nonneg (essSupOn_nonneg S f) hα.le) ?_
  filter_upwards [ae_abs_le_essSupOn hf, hge] with t hft hgt
  have hgt_pos : 0 < g t := lt_of_lt_of_le hα hgt
  rw [Pi.div_apply, abs_div, abs_of_pos hgt_pos]
  exact div_le_div₀ (essSupOn_nonneg S f) hft hα hgt

/-- `MemLp` version of `essSupOn_div_le_of_ae_ge`. -/
theorem essSupOn_div_le_of_ae_ge_of_memLp {S : Set ℝ} {f g : ℝ → ℝ} {α : ℝ} (hα : 0 < α)
    (hf : MemLp f ∞ (volume.restrict S))
    (hge : ∀ᵐ t ∂volume.restrict S, α ≤ g t) : essSupOn S (f / g) ≤ essSupOn S f / α :=
  essSupOn_div_le_of_ae_ge hα hf.eLpNorm_ne_top hge

end EssSupOn

/-! ### 2. Coupled Delay Differential System `(2.1)–(2.2)` and Assumption `(a1)` -/

section CoupledDelayEqSection

/-- Data specifying a coupled linear second-order and first-order delay differential system
`\ddot{x}(t) + a₁(t) \dot{x}(h₁(t)) + a₂(t) x(h₂(t)) + a₃(t) u(h₃(t)) = 0` and
`\dot{u}(t) + b₁(t) u(g₁(t)) + b₂(t) x(g₂(t)) = 0` on `[0, ∞)` with delay bounds
`τ₁, τ₂, τ₃, σ₁, σ₂`. -/
@[ext]
structure CoupledDelayEq : Type where
  /-- Coefficient `a₁` multiplying `\dot{x}(h₁(t))` in the second-order equation. -/
  a₁ : ℝ → ℝ
  /-- Coefficient `a₂` multiplying `x(h₂(t))` in the second-order equation. -/
  a₂ : ℝ → ℝ
  /-- Coupling coefficient `a₃` multiplying `u(h₃(t))` in the second-order equation. -/
  a₃ : ℝ → ℝ
  /-- Coefficient `b₁` multiplying `u(g₁(t))` in the first-order equation. -/
  b₁ : ℝ → ℝ
  /-- Coupling coefficient `b₂` multiplying `x(g₂(t))` in the first-order equation. -/
  b₂ : ℝ → ℝ
  /-- Delayed argument `h₁` for `\dot{x}` in the second-order equation. -/
  h₁ : ℝ → ℝ
  /-- Delayed argument `h₂` for `x` in the second-order equation. -/
  h₂ : ℝ → ℝ
  /-- Delayed argument `h₃` for `u` in the second-order equation. -/
  h₃ : ℝ → ℝ
  /-- Delayed argument `g₁` for `u` in the first-order equation. -/
  g₁ : ℝ → ℝ
  /-- Delayed argument `g₂` for `x` in the first-order equation. -/
  g₂ : ℝ → ℝ
  /-- Upper bound `τ₁` on the delay `t - h₁(t)`. -/
  τ₁ : ℝ
  /-- Upper bound `τ₂` on the delay `t - h₂(t)`. -/
  τ₂ : ℝ
  /-- Upper bound `τ₃` on the delay `t - h₃(t)`. -/
  τ₃ : ℝ
  /-- Upper bound `σ₁` on the delay `t - g₁(t)`. -/
  σ₁ : ℝ
  /-- Upper bound `σ₂` on the delay `t - g₂(t)`. -/
  σ₂ : ℝ

namespace CoupledDelayEq

/-- Maximum delay bound `max {τ₁, τ₂, τ₃, σ₁, σ₂}`. -/
def maxDelay (eq : CoupledDelayEq) : ℝ :=
  max (max eq.τ₁ (max eq.τ₂ eq.τ₃)) (max eq.σ₁ eq.σ₂)

/-- Definitional unfolding of `CoupledDelayEq.maxDelay`. -/
theorem maxDelay_def (eq : CoupledDelayEq) :
    eq.maxDelay = max (max eq.τ₁ (max eq.τ₂ eq.τ₃)) (max eq.σ₁ eq.σ₂) := by rfl

theorem τ₁_le_maxDelay (eq : CoupledDelayEq) : eq.τ₁ ≤ eq.maxDelay := by
  rw [maxDelay_def]; exact (le_max_left _ _).trans (le_max_left _ _)
theorem τ₂_le_maxDelay (eq : CoupledDelayEq) : eq.τ₂ ≤ eq.maxDelay := by
  rw [maxDelay_def]; exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
theorem τ₃_le_maxDelay (eq : CoupledDelayEq) : eq.τ₃ ≤ eq.maxDelay := by
  rw [maxDelay_def]; exact (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
theorem σ₁_le_maxDelay (eq : CoupledDelayEq) : eq.σ₁ ≤ eq.maxDelay := by
  rw [maxDelay_def]; exact (le_max_left _ _).trans (le_max_right _ _)
theorem σ₂_le_maxDelay (eq : CoupledDelayEq) : eq.σ₂ ≤ eq.maxDelay := by
  rw [maxDelay_def]; exact (le_max_right _ _).trans (le_max_right _ _)

/-- Standing admissibility assumption: coefficients `a₁, a₂, a₃, b₁, b₂` lie in `L^∞[0, ∞)`,
and delays `h₁, h₂, h₃, g₁, g₂` are a.e. measurable on `[0, ∞)` with `0 ≤ t - hᵢ(t) ≤ τᵢ` and
`0 ≤ t - gᵢ(t) ≤ σᵢ` for all `t ≥ 0`. -/
def IsAdmissible (eq : CoupledDelayEq) : Prop :=
  MemLp eq.a₁ ∞ (volume.restrict (Ici 0)) ∧ MemLp eq.a₂ ∞ (volume.restrict (Ici 0)) ∧
  MemLp eq.a₃ ∞ (volume.restrict (Ici 0)) ∧ MemLp eq.b₁ ∞ (volume.restrict (Ici 0)) ∧
  MemLp eq.b₂ ∞ (volume.restrict (Ici 0)) ∧
  AEMeasurable eq.h₁ (volume.restrict (Ici 0)) ∧ AEMeasurable eq.h₂ (volume.restrict (Ici 0)) ∧
  AEMeasurable eq.h₃ (volume.restrict (Ici 0)) ∧ AEMeasurable eq.g₁ (volume.restrict (Ici 0)) ∧
  AEMeasurable eq.g₂ (volume.restrict (Ici 0)) ∧
  (∀ t ≥ (0 : ℝ), 0 ≤ t - eq.h₁ t ∧ t - eq.h₁ t ≤ eq.τ₁) ∧
  (∀ t ≥ (0 : ℝ), 0 ≤ t - eq.h₂ t ∧ t - eq.h₂ t ≤ eq.τ₂) ∧
  (∀ t ≥ (0 : ℝ), 0 ≤ t - eq.h₃ t ∧ t - eq.h₃ t ≤ eq.τ₃) ∧
  (∀ t ≥ (0 : ℝ), 0 ≤ t - eq.g₁ t ∧ t - eq.g₁ t ≤ eq.σ₁) ∧
  (∀ t ≥ (0 : ℝ), 0 ≤ t - eq.g₂ t ∧ t - eq.g₂ t ≤ eq.σ₂)

/-- Definitional unfolding of `CoupledDelayEq.IsAdmissible`. -/
theorem isAdmissible_def (eq : CoupledDelayEq) :
    eq.IsAdmissible =
      (MemLp eq.a₁ ∞ (volume.restrict (Ici 0)) ∧ MemLp eq.a₂ ∞ (volume.restrict (Ici 0)) ∧
      MemLp eq.a₃ ∞ (volume.restrict (Ici 0)) ∧ MemLp eq.b₁ ∞ (volume.restrict (Ici 0)) ∧
      MemLp eq.b₂ ∞ (volume.restrict (Ici 0)) ∧
      AEMeasurable eq.h₁ (volume.restrict (Ici 0)) ∧ AEMeasurable eq.h₂ (volume.restrict (Ici 0)) ∧
      AEMeasurable eq.h₃ (volume.restrict (Ici 0)) ∧ AEMeasurable eq.g₁ (volume.restrict (Ici 0)) ∧
      AEMeasurable eq.g₂ (volume.restrict (Ici 0)) ∧
      (∀ t ≥ (0 : ℝ), 0 ≤ t - eq.h₁ t ∧ t - eq.h₁ t ≤ eq.τ₁) ∧
      (∀ t ≥ (0 : ℝ), 0 ≤ t - eq.h₂ t ∧ t - eq.h₂ t ≤ eq.τ₂) ∧
      (∀ t ≥ (0 : ℝ), 0 ≤ t - eq.h₃ t ∧ t - eq.h₃ t ≤ eq.τ₃) ∧
      (∀ t ≥ (0 : ℝ), 0 ≤ t - eq.g₁ t ∧ t - eq.g₁ t ≤ eq.σ₁) ∧
      (∀ t ≥ (0 : ℝ), 0 ≤ t - eq.g₂ t ∧ t - eq.g₂ t ≤ eq.σ₂)) := by rfl

/-- Equivalence characterization of `CoupledDelayEq.IsAdmissible`. -/
@[simp, grind =]
theorem isAdmissible_iff (eq : CoupledDelayEq) :
    eq.IsAdmissible ↔
      MemLp eq.a₁ ∞ (volume.restrict (Ici 0)) ∧ MemLp eq.a₂ ∞ (volume.restrict (Ici 0)) ∧
      MemLp eq.a₃ ∞ (volume.restrict (Ici 0)) ∧ MemLp eq.b₁ ∞ (volume.restrict (Ici 0)) ∧
      MemLp eq.b₂ ∞ (volume.restrict (Ici 0)) ∧
      AEMeasurable eq.h₁ (volume.restrict (Ici 0)) ∧ AEMeasurable eq.h₂ (volume.restrict (Ici 0)) ∧
      AEMeasurable eq.h₃ (volume.restrict (Ici 0)) ∧ AEMeasurable eq.g₁ (volume.restrict (Ici 0)) ∧
      AEMeasurable eq.g₂ (volume.restrict (Ici 0)) ∧
      (∀ t ≥ (0 : ℝ), 0 ≤ t - eq.h₁ t ∧ t - eq.h₁ t ≤ eq.τ₁) ∧
      (∀ t ≥ (0 : ℝ), 0 ≤ t - eq.h₂ t ∧ t - eq.h₂ t ≤ eq.τ₂) ∧
      (∀ t ≥ (0 : ℝ), 0 ≤ t - eq.h₃ t ∧ t - eq.h₃ t ≤ eq.τ₃) ∧
      (∀ t ≥ (0 : ℝ), 0 ≤ t - eq.g₁ t ∧ t - eq.g₁ t ≤ eq.σ₁) ∧
      (∀ t ≥ (0 : ℝ), 0 ≤ t - eq.g₂ t ∧ t - eq.g₂ t ≤ eq.σ₂) := by
  rw [isAdmissible_def]

section IsAdmissibleAPI

theorem IsAdmissible.memLp_a₁ {eq : CoupledDelayEq} (h : eq.IsAdmissible) :
    MemLp eq.a₁ ∞ (volume.restrict (Ici 0)) := (eq.isAdmissible_iff.mp h).1
theorem IsAdmissible.memLp_a₂ {eq : CoupledDelayEq} (h : eq.IsAdmissible) :
    MemLp eq.a₂ ∞ (volume.restrict (Ici 0)) := (eq.isAdmissible_iff.mp h).2.1
theorem IsAdmissible.memLp_a₃ {eq : CoupledDelayEq} (h : eq.IsAdmissible) :
    MemLp eq.a₃ ∞ (volume.restrict (Ici 0)) := (eq.isAdmissible_iff.mp h).2.2.1
theorem IsAdmissible.memLp_b₁ {eq : CoupledDelayEq} (h : eq.IsAdmissible) :
    MemLp eq.b₁ ∞ (volume.restrict (Ici 0)) := (eq.isAdmissible_iff.mp h).2.2.2.1
theorem IsAdmissible.memLp_b₂ {eq : CoupledDelayEq} (h : eq.IsAdmissible) :
    MemLp eq.b₂ ∞ (volume.restrict (Ici 0)) := (eq.isAdmissible_iff.mp h).2.2.2.2.1

theorem IsAdmissible.memLp_a₁_Ici {eq : CoupledDelayEq} (h : eq.IsAdmissible) {t₀ : ℝ}
    (ht₀ : 0 ≤ t₀) : MemLp eq.a₁ ∞ (volume.restrict (Ici t₀)) :=
  h.memLp_a₁.mono_measure (Measure.restrict_mono (Ici_subset_Ici.mpr ht₀) le_rfl)
theorem IsAdmissible.memLp_a₂_Ici {eq : CoupledDelayEq} (h : eq.IsAdmissible) {t₀ : ℝ}
    (ht₀ : 0 ≤ t₀) : MemLp eq.a₂ ∞ (volume.restrict (Ici t₀)) :=
  h.memLp_a₂.mono_measure (Measure.restrict_mono (Ici_subset_Ici.mpr ht₀) le_rfl)
theorem IsAdmissible.memLp_a₃_Ici {eq : CoupledDelayEq} (h : eq.IsAdmissible) {t₀ : ℝ}
    (ht₀ : 0 ≤ t₀) : MemLp eq.a₃ ∞ (volume.restrict (Ici t₀)) :=
  h.memLp_a₃.mono_measure (Measure.restrict_mono (Ici_subset_Ici.mpr ht₀) le_rfl)
theorem IsAdmissible.memLp_b₁_Ici {eq : CoupledDelayEq} (h : eq.IsAdmissible) {t₀ : ℝ}
    (ht₀ : 0 ≤ t₀) : MemLp eq.b₁ ∞ (volume.restrict (Ici t₀)) :=
  h.memLp_b₁.mono_measure (Measure.restrict_mono (Ici_subset_Ici.mpr ht₀) le_rfl)
theorem IsAdmissible.memLp_b₂_Ici {eq : CoupledDelayEq} (h : eq.IsAdmissible) {t₀ : ℝ}
    (ht₀ : 0 ≤ t₀) : MemLp eq.b₂ ∞ (volume.restrict (Ici t₀)) :=
  h.memLp_b₂.mono_measure (Measure.restrict_mono (Ici_subset_Ici.mpr ht₀) le_rfl)

theorem IsAdmissible.aemeasurable_h₁ {eq : CoupledDelayEq} (h : eq.IsAdmissible) :
    AEMeasurable eq.h₁ (volume.restrict (Ici 0)) := (eq.isAdmissible_iff.mp h).2.2.2.2.2.1
theorem IsAdmissible.aemeasurable_h₂ {eq : CoupledDelayEq} (h : eq.IsAdmissible) :
    AEMeasurable eq.h₂ (volume.restrict (Ici 0)) := (eq.isAdmissible_iff.mp h).2.2.2.2.2.2.1
theorem IsAdmissible.aemeasurable_h₃ {eq : CoupledDelayEq} (h : eq.IsAdmissible) :
    AEMeasurable eq.h₃ (volume.restrict (Ici 0)) := (eq.isAdmissible_iff.mp h).2.2.2.2.2.2.2.1
theorem IsAdmissible.aemeasurable_g₁ {eq : CoupledDelayEq} (h : eq.IsAdmissible) :
    AEMeasurable eq.g₁ (volume.restrict (Ici 0)) := (eq.isAdmissible_iff.mp h).2.2.2.2.2.2.2.2.1
theorem IsAdmissible.aemeasurable_g₂ {eq : CoupledDelayEq} (h : eq.IsAdmissible) :
    AEMeasurable eq.g₂ (volume.restrict (Ici 0)) :=
  (eq.isAdmissible_iff.mp h).2.2.2.2.2.2.2.2.2.1

theorem IsAdmissible.delay_h₁ {eq : CoupledDelayEq} (h : eq.IsAdmissible) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ t - eq.h₁ t ∧ t - eq.h₁ t ≤ eq.τ₁ :=
  (eq.isAdmissible_iff.mp h).2.2.2.2.2.2.2.2.2.2.1 t ht
theorem IsAdmissible.delay_h₂ {eq : CoupledDelayEq} (h : eq.IsAdmissible) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ t - eq.h₂ t ∧ t - eq.h₂ t ≤ eq.τ₂ :=
  (eq.isAdmissible_iff.mp h).2.2.2.2.2.2.2.2.2.2.2.1 t ht
theorem IsAdmissible.delay_h₃ {eq : CoupledDelayEq} (h : eq.IsAdmissible) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ t - eq.h₃ t ∧ t - eq.h₃ t ≤ eq.τ₃ :=
  (eq.isAdmissible_iff.mp h).2.2.2.2.2.2.2.2.2.2.2.2.1 t ht
theorem IsAdmissible.delay_g₁ {eq : CoupledDelayEq} (h : eq.IsAdmissible) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ t - eq.g₁ t ∧ t - eq.g₁ t ≤ eq.σ₁ :=
  (eq.isAdmissible_iff.mp h).2.2.2.2.2.2.2.2.2.2.2.2.2.1 t ht
theorem IsAdmissible.delay_g₂ {eq : CoupledDelayEq} (h : eq.IsAdmissible) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ t - eq.g₂ t ∧ t - eq.g₂ t ≤ eq.σ₂ :=
  (eq.isAdmissible_iff.mp h).2.2.2.2.2.2.2.2.2.2.2.2.2.2 t ht

theorem IsAdmissible.h₁_le_self {eq : CoupledDelayEq} (h : eq.IsAdmissible) {t : ℝ} (ht : 0 ≤ t) :
    eq.h₁ t ≤ t := by linarith [(h.delay_h₁ ht).1]
theorem IsAdmissible.h₂_le_self {eq : CoupledDelayEq} (h : eq.IsAdmissible) {t : ℝ} (ht : 0 ≤ t) :
    eq.h₂ t ≤ t := by linarith [(h.delay_h₂ ht).1]
theorem IsAdmissible.h₃_le_self {eq : CoupledDelayEq} (h : eq.IsAdmissible) {t : ℝ} (ht : 0 ≤ t) :
    eq.h₃ t ≤ t := by linarith [(h.delay_h₃ ht).1]
theorem IsAdmissible.g₁_le_self {eq : CoupledDelayEq} (h : eq.IsAdmissible) {t : ℝ} (ht : 0 ≤ t) :
    eq.g₁ t ≤ t := by linarith [(h.delay_g₁ ht).1]
theorem IsAdmissible.g₂_le_self {eq : CoupledDelayEq} (h : eq.IsAdmissible) {t : ℝ} (ht : 0 ≤ t) :
    eq.g₂ t ≤ t := by linarith [(h.delay_g₂ ht).1]

theorem IsAdmissible.sub_τ₁_le_h₁ {eq : CoupledDelayEq} (h : eq.IsAdmissible) {t : ℝ} (ht : 0 ≤ t) :
    t - eq.τ₁ ≤ eq.h₁ t := by linarith [(h.delay_h₁ ht).2]
theorem IsAdmissible.sub_τ₂_le_h₂ {eq : CoupledDelayEq} (h : eq.IsAdmissible) {t : ℝ} (ht : 0 ≤ t) :
    t - eq.τ₂ ≤ eq.h₂ t := by linarith [(h.delay_h₂ ht).2]
theorem IsAdmissible.sub_τ₃_le_h₃ {eq : CoupledDelayEq} (h : eq.IsAdmissible) {t : ℝ} (ht : 0 ≤ t) :
    t - eq.τ₃ ≤ eq.h₃ t := by linarith [(h.delay_h₃ ht).2]
theorem IsAdmissible.sub_σ₁_le_g₁ {eq : CoupledDelayEq} (h : eq.IsAdmissible) {t : ℝ} (ht : 0 ≤ t) :
    t - eq.σ₁ ≤ eq.g₁ t := by linarith [(h.delay_g₁ ht).2]
theorem IsAdmissible.sub_σ₂_le_g₂ {eq : CoupledDelayEq} (h : eq.IsAdmissible) {t : ℝ} (ht : 0 ≤ t) :
    t - eq.σ₂ ≤ eq.g₂ t := by linarith [(h.delay_g₂ ht).2]

theorem IsAdmissible.τ₁_nonneg {eq : CoupledDelayEq} (h : eq.IsAdmissible) : 0 ≤ eq.τ₁ :=
  (h.delay_h₁ le_rfl).1.trans (h.delay_h₁ le_rfl).2
theorem IsAdmissible.τ₂_nonneg {eq : CoupledDelayEq} (h : eq.IsAdmissible) : 0 ≤ eq.τ₂ :=
  (h.delay_h₂ le_rfl).1.trans (h.delay_h₂ le_rfl).2
theorem IsAdmissible.τ₃_nonneg {eq : CoupledDelayEq} (h : eq.IsAdmissible) : 0 ≤ eq.τ₃ :=
  (h.delay_h₃ le_rfl).1.trans (h.delay_h₃ le_rfl).2
theorem IsAdmissible.σ₁_nonneg {eq : CoupledDelayEq} (h : eq.IsAdmissible) : 0 ≤ eq.σ₁ :=
  (h.delay_g₁ le_rfl).1.trans (h.delay_g₁ le_rfl).2
theorem IsAdmissible.σ₂_nonneg {eq : CoupledDelayEq} (h : eq.IsAdmissible) : 0 ≤ eq.σ₂ :=
  (h.delay_g₂ le_rfl).1.trans (h.delay_g₂ le_rfl).2
theorem IsAdmissible.maxDelay_nonneg {eq : CoupledDelayEq} (h : eq.IsAdmissible) :
    0 ≤ eq.maxDelay :=
  h.τ₁_nonneg.trans eq.τ₁_le_maxDelay

private lemma isAdmissibleDelay_of_bounds {f : ℝ → ℝ} {τ : ℝ}
    (hm : AEMeasurable f (volume.restrict (Ici 0)))
    (hb : ∀ t ≥ (0 : ℝ), 0 ≤ t - f t ∧ t - f t ≤ τ) : ODE.IsAdmissibleDelay f 0 := by
  refine (ODE.isAdmissibleDelay_iff f 0).mpr ⟨hm, fun t ht ↦ ?_, ?_⟩
  · linarith [(hb t ht).1]
  · refine tendsto_atTop_atTop.mpr fun b ↦ ⟨max 0 (b + τ), fun t ht ↦ ?_⟩
    have h0 : 0 ≤ t := (le_max_left 0 (b + τ)).trans ht
    have hbt : b + τ ≤ t := (le_max_right 0 (b + τ)).trans ht
    linarith [(hb t h0).2]

theorem IsAdmissible.isAdmissibleDelay_h₁ {eq : CoupledDelayEq} (h : eq.IsAdmissible) :
    ODE.IsAdmissibleDelay eq.h₁ 0 :=
  isAdmissibleDelay_of_bounds h.aemeasurable_h₁ (fun _ ht ↦ h.delay_h₁ ht)
theorem IsAdmissible.isAdmissibleDelay_h₂ {eq : CoupledDelayEq} (h : eq.IsAdmissible) :
    ODE.IsAdmissibleDelay eq.h₂ 0 :=
  isAdmissibleDelay_of_bounds h.aemeasurable_h₂ (fun _ ht ↦ h.delay_h₂ ht)
theorem IsAdmissible.isAdmissibleDelay_h₃ {eq : CoupledDelayEq} (h : eq.IsAdmissible) :
    ODE.IsAdmissibleDelay eq.h₃ 0 :=
  isAdmissibleDelay_of_bounds h.aemeasurable_h₃ (fun _ ht ↦ h.delay_h₃ ht)
theorem IsAdmissible.isAdmissibleDelay_g₁ {eq : CoupledDelayEq} (h : eq.IsAdmissible) :
    ODE.IsAdmissibleDelay eq.g₁ 0 :=
  isAdmissibleDelay_of_bounds h.aemeasurable_g₁ (fun _ ht ↦ h.delay_g₁ ht)
theorem IsAdmissible.isAdmissibleDelay_g₂ {eq : CoupledDelayEq} (h : eq.IsAdmissible) :
    ODE.IsAdmissibleDelay eq.g₂ 0 :=
  isAdmissibleDelay_of_bounds h.aemeasurable_g₂ (fun _ ht ↦ h.delay_g₂ ht)

theorem IsAdmissible.isAdmissibleDelay_h₁_of_nonneg {eq : CoupledDelayEq} (h : eq.IsAdmissible)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) : ODE.IsAdmissibleDelay eq.h₁ t₀ :=
  h.isAdmissibleDelay_h₁.mono_basepoint ht₀
theorem IsAdmissible.isAdmissibleDelay_h₂_of_nonneg {eq : CoupledDelayEq} (h : eq.IsAdmissible)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) : ODE.IsAdmissibleDelay eq.h₂ t₀ :=
  h.isAdmissibleDelay_h₂.mono_basepoint ht₀
theorem IsAdmissible.isAdmissibleDelay_h₃_of_nonneg {eq : CoupledDelayEq} (h : eq.IsAdmissible)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) : ODE.IsAdmissibleDelay eq.h₃ t₀ :=
  h.isAdmissibleDelay_h₃.mono_basepoint ht₀
theorem IsAdmissible.isAdmissibleDelay_g₁_of_nonneg {eq : CoupledDelayEq} (h : eq.IsAdmissible)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) : ODE.IsAdmissibleDelay eq.g₁ t₀ :=
  h.isAdmissibleDelay_g₁.mono_basepoint ht₀
theorem IsAdmissible.isAdmissibleDelay_g₂_of_nonneg {eq : CoupledDelayEq} (h : eq.IsAdmissible)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) : ODE.IsAdmissibleDelay eq.g₂ t₀ :=
  h.isAdmissibleDelay_g₂.mono_basepoint ht₀

theorem IsAdmissible.t₀_sub_maxDelay_le_h₁ {eq : CoupledDelayEq} (h : eq.IsAdmissible)
    {t₀ t : ℝ} (ht₀ : 0 ≤ t₀) (ht : t₀ ≤ t) : t₀ - eq.maxDelay ≤ eq.h₁ t := by
  linarith [h.sub_τ₁_le_h₁ (ht₀.trans ht), eq.τ₁_le_maxDelay]
theorem IsAdmissible.t₀_sub_maxDelay_le_h₂ {eq : CoupledDelayEq} (h : eq.IsAdmissible)
    {t₀ t : ℝ} (ht₀ : 0 ≤ t₀) (ht : t₀ ≤ t) : t₀ - eq.maxDelay ≤ eq.h₂ t := by
  linarith [h.sub_τ₂_le_h₂ (ht₀.trans ht), eq.τ₂_le_maxDelay]
theorem IsAdmissible.t₀_sub_maxDelay_le_h₃ {eq : CoupledDelayEq} (h : eq.IsAdmissible)
    {t₀ t : ℝ} (ht₀ : 0 ≤ t₀) (ht : t₀ ≤ t) : t₀ - eq.maxDelay ≤ eq.h₃ t := by
  linarith [h.sub_τ₃_le_h₃ (ht₀.trans ht), eq.τ₃_le_maxDelay]
theorem IsAdmissible.t₀_sub_maxDelay_le_g₁ {eq : CoupledDelayEq} (h : eq.IsAdmissible)
    {t₀ t : ℝ} (ht₀ : 0 ≤ t₀) (ht : t₀ ≤ t) : t₀ - eq.maxDelay ≤ eq.g₁ t := by
  linarith [h.sub_σ₁_le_g₁ (ht₀.trans ht), eq.σ₁_le_maxDelay]
theorem IsAdmissible.t₀_sub_maxDelay_le_g₂ {eq : CoupledDelayEq} (h : eq.IsAdmissible)
    {t₀ t : ℝ} (ht₀ : 0 ≤ t₀) (ht : t₀ ≤ t) : t₀ - eq.maxDelay ≤ eq.g₂ t := by
  linarith [h.sub_σ₂_le_g₂ (ht₀.trans ht), eq.σ₂_le_maxDelay]

end IsAdmissibleAPI

end CoupledDelayEq

end CoupledDelayEqSection

/-! ### 3. Initial Data, Forcing Terms, and Assumption `(a2)` -/

section InitialAndForcing

/-- Admissibility of initial functions: `φ₁, φ₂, ψ` are Borel measurable and bounded on
`[t₀ - Δ, t₀]`. -/
def IsAdmissibleInitial (t₀ Δ : ℝ) (φ₁ φ₂ ψ : ℝ → ℝ) : Prop :=
  Measurable (Set.domRestrict (Icc (t₀ - Δ) t₀) φ₁) ∧
  Measurable (Set.domRestrict (Icc (t₀ - Δ) t₀) φ₂) ∧
  Measurable (Set.domRestrict (Icc (t₀ - Δ) t₀) ψ) ∧
  (∃ C₁ : ℝ, ∀ t ∈ Icc (t₀ - Δ) t₀, |φ₁ t| ≤ C₁) ∧
  (∃ C₂ : ℝ, ∀ t ∈ Icc (t₀ - Δ) t₀, |φ₂ t| ≤ C₂) ∧
  (∃ C₃ : ℝ, ∀ t ∈ Icc (t₀ - Δ) t₀, |ψ t| ≤ C₃)

/-- Definitional unfolding of `IsAdmissibleInitial`. -/
theorem isAdmissibleInitial_def (t₀ Δ : ℝ) (φ₁ φ₂ ψ : ℝ → ℝ) :
    IsAdmissibleInitial t₀ Δ φ₁ φ₂ ψ =
      (Measurable (Set.domRestrict (Icc (t₀ - Δ) t₀) φ₁) ∧
      Measurable (Set.domRestrict (Icc (t₀ - Δ) t₀) φ₂) ∧
      Measurable (Set.domRestrict (Icc (t₀ - Δ) t₀) ψ) ∧
      (∃ C₁ : ℝ, ∀ t ∈ Icc (t₀ - Δ) t₀, |φ₁ t| ≤ C₁) ∧
      (∃ C₂ : ℝ, ∀ t ∈ Icc (t₀ - Δ) t₀, |φ₂ t| ≤ C₂) ∧
      (∃ C₃ : ℝ, ∀ t ∈ Icc (t₀ - Δ) t₀, |ψ t| ≤ C₃)) := by rfl

/-- Equivalence characterization of `IsAdmissibleInitial`. -/
@[simp, grind =]
theorem isAdmissibleInitial_iff (t₀ Δ : ℝ) (φ₁ φ₂ ψ : ℝ → ℝ) :
    IsAdmissibleInitial t₀ Δ φ₁ φ₂ ψ ↔
      Measurable (Set.domRestrict (Icc (t₀ - Δ) t₀) φ₁) ∧
      Measurable (Set.domRestrict (Icc (t₀ - Δ) t₀) φ₂) ∧
      Measurable (Set.domRestrict (Icc (t₀ - Δ) t₀) ψ) ∧
      (∃ C₁ : ℝ, ∀ t ∈ Icc (t₀ - Δ) t₀, |φ₁ t| ≤ C₁) ∧
      (∃ C₂ : ℝ, ∀ t ∈ Icc (t₀ - Δ) t₀, |φ₂ t| ≤ C₂) ∧
      (∃ C₃ : ℝ, ∀ t ∈ Icc (t₀ - Δ) t₀, |ψ t| ≤ C₃) := by
  rw [isAdmissibleInitial_def]

section IsAdmissibleInitialAPI

variable {t₀ Δ : ℝ} {φ₁ φ₂ ψ φ₁' φ₂' ψ' : ℝ → ℝ}

theorem IsAdmissibleInitial.measurable_φ₁ (h : IsAdmissibleInitial t₀ Δ φ₁ φ₂ ψ) :
    Measurable (Set.domRestrict (Icc (t₀ - Δ) t₀) φ₁) :=
  (isAdmissibleInitial_iff _ _ _ _ _ |>.mp h).1
theorem IsAdmissibleInitial.measurable_φ₂ (h : IsAdmissibleInitial t₀ Δ φ₁ φ₂ ψ) :
    Measurable (Set.domRestrict (Icc (t₀ - Δ) t₀) φ₂) :=
  (isAdmissibleInitial_iff _ _ _ _ _ |>.mp h).2.1
theorem IsAdmissibleInitial.measurable_ψ (h : IsAdmissibleInitial t₀ Δ φ₁ φ₂ ψ) :
    Measurable (Set.domRestrict (Icc (t₀ - Δ) t₀) ψ) :=
  (isAdmissibleInitial_iff _ _ _ _ _ |>.mp h).2.2.1
theorem IsAdmissibleInitial.bdd_φ₁ (h : IsAdmissibleInitial t₀ Δ φ₁ φ₂ ψ) :
    ∃ C₁ : ℝ, ∀ t ∈ Icc (t₀ - Δ) t₀, |φ₁ t| ≤ C₁ :=
  (isAdmissibleInitial_iff _ _ _ _ _ |>.mp h).2.2.2.1
theorem IsAdmissibleInitial.bdd_φ₂ (h : IsAdmissibleInitial t₀ Δ φ₁ φ₂ ψ) :
    ∃ C₂ : ℝ, ∀ t ∈ Icc (t₀ - Δ) t₀, |φ₂ t| ≤ C₂ :=
  (isAdmissibleInitial_iff _ _ _ _ _ |>.mp h).2.2.2.2.1
theorem IsAdmissibleInitial.bdd_ψ (h : IsAdmissibleInitial t₀ Δ φ₁ φ₂ ψ) :
    ∃ C₃ : ℝ, ∀ t ∈ Icc (t₀ - Δ) t₀, |ψ t| ≤ C₃ :=
  (isAdmissibleInitial_iff _ _ _ _ _ |>.mp h).2.2.2.2.2

theorem isAdmissibleInitial_zero (t₀ Δ : ℝ) : IsAdmissibleInitial t₀ Δ 0 0 0 :=
  (isAdmissibleInitial_iff _ _ _ _ _).mpr ⟨measurable_const, measurable_const, measurable_const,
    ⟨0, fun _ _ ↦ by simp⟩, ⟨0, fun _ _ ↦ by simp⟩, ⟨0, fun _ _ ↦ by simp⟩⟩

theorem IsAdmissibleInitial.neg (h : IsAdmissibleInitial t₀ Δ φ₁ φ₂ ψ) :
    IsAdmissibleInitial t₀ Δ (-φ₁) (-φ₂) (-ψ) := by
  obtain ⟨C₁, hC₁⟩ := h.bdd_φ₁
  obtain ⟨C₂, hC₂⟩ := h.bdd_φ₂
  obtain ⟨C₃, hC₃⟩ := h.bdd_ψ
  exact (isAdmissibleInitial_iff _ _ _ _ _).mpr
    ⟨h.measurable_φ₁.neg, h.measurable_φ₂.neg, h.measurable_ψ.neg,
      ⟨C₁, fun t ht ↦ by simpa only [Pi.neg_apply, abs_neg] using hC₁ t ht⟩,
      ⟨C₂, fun t ht ↦ by simpa only [Pi.neg_apply, abs_neg] using hC₂ t ht⟩,
      ⟨C₃, fun t ht ↦ by simpa only [Pi.neg_apply, abs_neg] using hC₃ t ht⟩⟩

theorem IsAdmissibleInitial.smul (c : ℝ) (h : IsAdmissibleInitial t₀ Δ φ₁ φ₂ ψ) :
    IsAdmissibleInitial t₀ Δ (c • φ₁) (c • φ₂) (c • ψ) := by
  obtain ⟨C₁, hC₁⟩ := h.bdd_φ₁
  obtain ⟨C₂, hC₂⟩ := h.bdd_φ₂
  obtain ⟨C₃, hC₃⟩ := h.bdd_ψ
  refine (isAdmissibleInitial_iff _ _ _ _ _).mpr
    ⟨h.measurable_φ₁.const_smul c, h.measurable_φ₂.const_smul c, h.measurable_ψ.const_smul c,
      ?_, ?_, ?_⟩
  · exact ⟨|c| * C₁, fun t ht ↦ by
      simpa only [Pi.smul_apply, smul_eq_mul, abs_mul] using
        mul_le_mul_of_nonneg_left (hC₁ t ht) (abs_nonneg c)⟩
  · exact ⟨|c| * C₂, fun t ht ↦ by
      simpa only [Pi.smul_apply, smul_eq_mul, abs_mul] using
        mul_le_mul_of_nonneg_left (hC₂ t ht) (abs_nonneg c)⟩
  · exact ⟨|c| * C₃, fun t ht ↦ by
      simpa only [Pi.smul_apply, smul_eq_mul, abs_mul] using
        mul_le_mul_of_nonneg_left (hC₃ t ht) (abs_nonneg c)⟩

theorem IsAdmissibleInitial.add (h : IsAdmissibleInitial t₀ Δ φ₁ φ₂ ψ)
    (h' : IsAdmissibleInitial t₀ Δ φ₁' φ₂' ψ') :
    IsAdmissibleInitial t₀ Δ (φ₁ + φ₁') (φ₂ + φ₂') (ψ + ψ') := by
  obtain ⟨C₁, hC₁⟩ := h.bdd_φ₁; obtain ⟨C₂, hC₂⟩ := h.bdd_φ₂; obtain ⟨C₃, hC₃⟩ := h.bdd_ψ
  obtain ⟨C₁', hC₁'⟩ := h'.bdd_φ₁; obtain ⟨C₂', hC₂'⟩ := h'.bdd_φ₂; obtain ⟨C₃', hC₃'⟩ := h'.bdd_ψ
  exact (isAdmissibleInitial_iff _ _ _ _ _).mpr
    ⟨h.measurable_φ₁.add h'.measurable_φ₁, h.measurable_φ₂.add h'.measurable_φ₂,
      h.measurable_ψ.add h'.measurable_ψ,
      ⟨C₁ + C₁', fun t ht ↦ (abs_add_le _ _).trans (add_le_add (hC₁ t ht) (hC₁' t ht))⟩,
      ⟨C₂ + C₂', fun t ht ↦ (abs_add_le _ _).trans (add_le_add (hC₂ t ht) (hC₂' t ht))⟩,
      ⟨C₃ + C₃', fun t ht ↦ (abs_add_le _ _).trans (add_le_add (hC₃ t ht) (hC₃' t ht))⟩⟩

theorem IsAdmissibleInitial.sub (h : IsAdmissibleInitial t₀ Δ φ₁ φ₂ ψ)
    (h' : IsAdmissibleInitial t₀ Δ φ₁' φ₂' ψ') :
    IsAdmissibleInitial t₀ Δ (φ₁ - φ₁') (φ₂ - φ₂') (ψ - ψ') := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

theorem IsAdmissibleInitial.bddAbove_sum (h : IsAdmissibleInitial t₀ Δ φ₁ φ₂ ψ) :
    BddAbove ((fun t ↦ |φ₁ t| + |φ₂ t| + |ψ t|) '' Icc (t₀ - Δ) t₀) := by
  obtain ⟨C₁, hC₁⟩ := h.bdd_φ₁; obtain ⟨C₂, hC₂⟩ := h.bdd_φ₂; obtain ⟨C₃, hC₃⟩ := h.bdd_ψ
  refine ⟨C₁ + C₂ + C₃, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  exact add_le_add (add_le_add (hC₁ t ht) (hC₂ t ht)) (hC₃ t ht)

theorem IsAdmissibleInitial.bddAbove_sum_Ico (h : IsAdmissibleInitial t₀ Δ φ₁ φ₂ ψ) :
    BddAbove ((fun t ↦ |φ₁ t| + |φ₂ t| + |ψ t|) '' Ico (t₀ - Δ) t₀) :=
  h.bddAbove_sum.mono (image_mono Ico_subset_Icc_self)

end IsAdmissibleInitialAPI

/-- Closed-interval initial-history supremum norm
`sup_{t ∈ [t₀ - Δ, t₀]} (|φ₁ t| + |φ₂ t| + |ψ t|)` (`t ≤ t₀`). -/
noncomputable def initSupNorm (t₀ Δ : ℝ) (φ₁ φ₂ ψ : ℝ → ℝ) : ℝ :=
  sSup ((fun t ↦ |φ₁ t| + |φ₂ t| + |ψ t|) '' Icc (t₀ - Δ) t₀)

/-- Strict-inequality initial-history supremum norm
`sup_{t ∈ [t₀ - Δ, t₀)} (|φ₁ t| + |φ₂ t| + |ψ t|)` over `t < t₀`. -/
noncomputable def initSupNormStrictLt (t₀ Δ : ℝ) (φ₁ φ₂ ψ : ℝ → ℝ) : ℝ :=
  sSup ((fun t ↦ |φ₁ t| + |φ₂ t| + |ψ t|) '' Ico (t₀ - Δ) t₀)

/-- Definitional unfolding of `initSupNorm`. -/
theorem initSupNorm_def (t₀ Δ : ℝ) (φ₁ φ₂ ψ : ℝ → ℝ) :
    initSupNorm t₀ Δ φ₁ φ₂ ψ =
      sSup ((fun t ↦ |φ₁ t| + |φ₂ t| + |ψ t|) '' Icc (t₀ - Δ) t₀) := by rfl

/-- Definitional unfolding of `initSupNormStrictLt`. -/
theorem initSupNormStrictLt_def (t₀ Δ : ℝ) (φ₁ φ₂ ψ : ℝ → ℝ) :
    initSupNormStrictLt t₀ Δ φ₁ φ₂ ψ =
      sSup ((fun t ↦ |φ₁ t| + |φ₂ t| + |ψ t|) '' Ico (t₀ - Δ) t₀) := by rfl

theorem initSupNorm_nonneg (t₀ Δ : ℝ) (φ₁ φ₂ ψ : ℝ → ℝ) : 0 ≤ initSupNorm t₀ Δ φ₁ φ₂ ψ := by
  rw [initSupNorm_def]; refine Real.sSup_nonneg ?_; rintro _ ⟨t, _, rfl⟩; positivity

theorem initSupNormStrictLt_nonneg (t₀ Δ : ℝ) (φ₁ φ₂ ψ : ℝ → ℝ) :
    0 ≤ initSupNormStrictLt t₀ Δ φ₁ φ₂ ψ := by
  rw [initSupNormStrictLt_def]; refine Real.sSup_nonneg ?_; rintro _ ⟨t, _, rfl⟩; positivity

@[simp]
theorem initSupNorm_zero (t₀ Δ : ℝ) : initSupNorm t₀ Δ 0 0 0 = 0 := by
  refine le_antisymm ?_ (initSupNorm_nonneg t₀ Δ 0 0 0)
  rw [initSupNorm_def]; refine Real.sSup_le ?_ le_rfl; rintro _ ⟨t, _, rfl⟩; simp

@[simp]
theorem initSupNormStrictLt_zero (t₀ Δ : ℝ) : initSupNormStrictLt t₀ Δ 0 0 0 = 0 := by
  refine le_antisymm ?_ (initSupNormStrictLt_nonneg t₀ Δ 0 0 0)
  rw [initSupNormStrictLt_def]; refine Real.sSup_le ?_ le_rfl; rintro _ ⟨t, _, rfl⟩; simp

@[simp]
theorem initSupNorm_neg (t₀ Δ : ℝ) (φ₁ φ₂ ψ : ℝ → ℝ) :
    initSupNorm t₀ Δ (-φ₁) (-φ₂) (-ψ) = initSupNorm t₀ Δ φ₁ φ₂ ψ := by
  simp only [initSupNorm_def, Pi.neg_apply, abs_neg]

@[simp]
theorem initSupNormStrictLt_neg (t₀ Δ : ℝ) (φ₁ φ₂ ψ : ℝ → ℝ) :
    initSupNormStrictLt t₀ Δ (-φ₁) (-φ₂) (-ψ) = initSupNormStrictLt t₀ Δ φ₁ φ₂ ψ := by
  simp only [initSupNormStrictLt_def, Pi.neg_apply, abs_neg]

theorem IsAdmissibleInitial.abs_add_le_initSupNorm {t₀ Δ t : ℝ} {φ₁ φ₂ ψ : ℝ → ℝ}
    (h : IsAdmissibleInitial t₀ Δ φ₁ φ₂ ψ) (ht : t ∈ Icc (t₀ - Δ) t₀) :
    |φ₁ t| + |φ₂ t| + |ψ t| ≤ initSupNorm t₀ Δ φ₁ φ₂ ψ := by
  rw [initSupNorm_def]; exact le_csSup h.bddAbove_sum ⟨t, ht, rfl⟩

theorem IsAdmissibleInitial.abs_φ₁_le_initSupNorm {t₀ Δ t : ℝ} {φ₁ φ₂ ψ : ℝ → ℝ}
    (h : IsAdmissibleInitial t₀ Δ φ₁ φ₂ ψ) (ht : t ∈ Icc (t₀ - Δ) t₀) :
    |φ₁ t| ≤ initSupNorm t₀ Δ φ₁ φ₂ ψ := by
  linarith [h.abs_add_le_initSupNorm ht, abs_nonneg (φ₂ t), abs_nonneg (ψ t)]

theorem IsAdmissibleInitial.abs_φ₂_le_initSupNorm {t₀ Δ t : ℝ} {φ₁ φ₂ ψ : ℝ → ℝ}
    (h : IsAdmissibleInitial t₀ Δ φ₁ φ₂ ψ) (ht : t ∈ Icc (t₀ - Δ) t₀) :
    |φ₂ t| ≤ initSupNorm t₀ Δ φ₁ φ₂ ψ := by
  linarith [h.abs_add_le_initSupNorm ht, abs_nonneg (φ₁ t), abs_nonneg (ψ t)]

theorem IsAdmissibleInitial.abs_ψ_le_initSupNorm {t₀ Δ t : ℝ} {φ₁ φ₂ ψ : ℝ → ℝ}
    (h : IsAdmissibleInitial t₀ Δ φ₁ φ₂ ψ) (ht : t ∈ Icc (t₀ - Δ) t₀) :
    |ψ t| ≤ initSupNorm t₀ Δ φ₁ φ₂ ψ := by
  linarith [h.abs_add_le_initSupNorm ht, abs_nonneg (φ₁ t), abs_nonneg (φ₂ t)]

theorem IsAdmissibleInitial.initSupNormStrictLt_le_initSupNorm {t₀ Δ : ℝ} {φ₁ φ₂ ψ : ℝ → ℝ}
    (h : IsAdmissibleInitial t₀ Δ φ₁ φ₂ ψ) :
    initSupNormStrictLt t₀ Δ φ₁ φ₂ ψ ≤ initSupNorm t₀ Δ φ₁ φ₂ ψ := by
  rw [initSupNormStrictLt_def, initSupNorm_def]
  refine Real.sSup_le ?_ (by refine Real.sSup_nonneg ?_; rintro _ ⟨t, _, rfl⟩; positivity)
  rintro _ ⟨t, ht, rfl⟩
  exact le_csSup h.bddAbove_sum ⟨t, Ico_subset_Icc_self ht, rfl⟩

theorem initSupNorm_add_le {t₀ Δ : ℝ} {φ₁ φ₂ ψ φ₁' φ₂' ψ' : ℝ → ℝ}
    (h : IsAdmissibleInitial t₀ Δ φ₁ φ₂ ψ) (h' : IsAdmissibleInitial t₀ Δ φ₁' φ₂' ψ') :
    initSupNorm t₀ Δ (φ₁ + φ₁') (φ₂ + φ₂') (ψ + ψ') ≤
      initSupNorm t₀ Δ φ₁ φ₂ ψ + initSupNorm t₀ Δ φ₁' φ₂' ψ' := by
  rw [initSupNorm_def]
  refine Real.sSup_le ?_ (add_nonneg (initSupNorm_nonneg _ _ _ _ _) (initSupNorm_nonneg _ _ _ _ _))
  rintro _ ⟨t, ht, rfl⟩
  simp only [Pi.add_apply]
  linarith [h.abs_add_le_initSupNorm ht, h'.abs_add_le_initSupNorm ht,
    abs_add_le (φ₁ t) (φ₁' t), abs_add_le (φ₂ t) (φ₂' t), abs_add_le (ψ t) (ψ' t)]

theorem initSupNorm_sub_le {t₀ Δ : ℝ} {φ₁ φ₂ ψ φ₁' φ₂' ψ' : ℝ → ℝ}
    (h : IsAdmissibleInitial t₀ Δ φ₁ φ₂ ψ) (h' : IsAdmissibleInitial t₀ Δ φ₁' φ₂' ψ') :
    initSupNorm t₀ Δ (φ₁ - φ₁') (φ₂ - φ₂') (ψ - ψ') ≤
      initSupNorm t₀ Δ φ₁ φ₂ ψ + initSupNorm t₀ Δ φ₁' φ₂' ψ' := by
  simp only [sub_eq_add_neg]
  exact (initSupNorm_add_le h h'.neg).trans_eq (by simp only [initSupNorm_neg])

theorem initSupNorm_smul {t₀ Δ : ℝ} (c : ℝ) (φ₁ φ₂ ψ : ℝ → ℝ) :
    initSupNorm t₀ Δ (c • φ₁) (c • φ₂) (c • ψ) = |c| * initSupNorm t₀ Δ φ₁ φ₂ ψ := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · rw [initSupNorm_def, initSupNorm_def]
    have himg : ((fun t ↦ |(c • φ₁) t| + |(c • φ₂) t| + |(c • ψ) t|) '' Icc (t₀ - Δ) t₀) =
        |c| • ((fun t ↦ |φ₁ t| + |φ₂ t| + |ψ t|) '' Icc (t₀ - Δ) t₀) := by
      ext y
      simp only [mem_image, Set.mem_smul_set, Pi.smul_apply, smul_eq_mul, abs_mul]
      constructor
      · rintro ⟨t, ht, rfl⟩; exact ⟨|φ₁ t| + |φ₂ t| + |ψ t|, ⟨t, ht, rfl⟩, by ring⟩
      · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; exact ⟨t, ht, by ring⟩
    rw [himg, Real.sSup_smul_of_nonneg (abs_nonneg c), smul_eq_mul]

/-- Admissibility of forcing terms: `f₁, f₂ ∈ L^∞[t₀, ∞)`. -/
def IsAdmissibleForcing (t₀ : ℝ) (f₁ f₂ : ℝ → ℝ) : Prop :=
  MemLp f₁ ∞ (volume.restrict (Ici t₀)) ∧ MemLp f₂ ∞ (volume.restrict (Ici t₀))

/-- Definitional unfolding of `IsAdmissibleForcing`. -/
theorem isAdmissibleForcing_def (t₀ : ℝ) (f₁ f₂ : ℝ → ℝ) :
    IsAdmissibleForcing t₀ f₁ f₂ =
      (MemLp f₁ ∞ (volume.restrict (Ici t₀)) ∧ MemLp f₂ ∞ (volume.restrict (Ici t₀))) := by rfl

/-- Equivalence characterization of `IsAdmissibleForcing`. -/
@[simp, grind =]
theorem isAdmissibleForcing_iff (t₀ : ℝ) (f₁ f₂ : ℝ → ℝ) :
    IsAdmissibleForcing t₀ f₁ f₂ ↔
      MemLp f₁ ∞ (volume.restrict (Ici t₀)) ∧ MemLp f₂ ∞ (volume.restrict (Ici t₀)) := by
  rw [isAdmissibleForcing_def]

theorem IsAdmissibleForcing.memLp_f₁ {t₀ : ℝ} {f₁ f₂ : ℝ → ℝ}
    (h : IsAdmissibleForcing t₀ f₁ f₂) : MemLp f₁ ∞ (volume.restrict (Ici t₀)) :=
  (isAdmissibleForcing_iff _ _ _ |>.mp h).1
theorem IsAdmissibleForcing.memLp_f₂ {t₀ : ℝ} {f₁ f₂ : ℝ → ℝ}
    (h : IsAdmissibleForcing t₀ f₁ f₂) : MemLp f₂ ∞ (volume.restrict (Ici t₀)) :=
  (isAdmissibleForcing_iff _ _ _ |>.mp h).2

theorem isAdmissibleForcing_zero (t₀ : ℝ) : IsAdmissibleForcing t₀ 0 0 :=
  (isAdmissibleForcing_iff _ _ _).mpr ⟨MemLp.zero, MemLp.zero⟩

theorem IsAdmissibleForcing.neg {t₀ : ℝ} {f₁ f₂ : ℝ → ℝ}
    (h : IsAdmissibleForcing t₀ f₁ f₂) : IsAdmissibleForcing t₀ (-f₁) (-f₂) :=
  (isAdmissibleForcing_iff _ _ _).mpr ⟨h.memLp_f₁.neg, h.memLp_f₂.neg⟩

theorem IsAdmissibleForcing.smul {t₀ : ℝ} (c : ℝ) {f₁ f₂ : ℝ → ℝ}
    (h : IsAdmissibleForcing t₀ f₁ f₂) : IsAdmissibleForcing t₀ (c • f₁) (c • f₂) :=
  (isAdmissibleForcing_iff _ _ _).mpr ⟨h.memLp_f₁.const_smul c, h.memLp_f₂.const_smul c⟩

theorem IsAdmissibleForcing.add {t₀ : ℝ} {f₁ f₂ f₁' f₂' : ℝ → ℝ}
    (h : IsAdmissibleForcing t₀ f₁ f₂) (h' : IsAdmissibleForcing t₀ f₁' f₂') :
    IsAdmissibleForcing t₀ (f₁ + f₁') (f₂ + f₂') :=
  (isAdmissibleForcing_iff _ _ _).mpr ⟨h.memLp_f₁.add h'.memLp_f₁, h.memLp_f₂.add h'.memLp_f₂⟩

theorem IsAdmissibleForcing.sub {t₀ : ℝ} {f₁ f₂ f₁' f₂' : ℝ → ℝ}
    (h : IsAdmissibleForcing t₀ f₁ f₂) (h' : IsAdmissibleForcing t₀ f₁' f₂') :
    IsAdmissibleForcing t₀ (f₁ - f₁') (f₂ - f₂') :=
  (isAdmissibleForcing_iff _ _ _).mpr ⟨h.memLp_f₁.sub h'.memLp_f₁, h.memLp_f₂.sub h'.memLp_f₂⟩

theorem IsAdmissibleForcing.mono_t₀ {t₀ t₀' : ℝ} (hle : t₀ ≤ t₀') {f₁ f₂ : ℝ → ℝ}
    (h : IsAdmissibleForcing t₀ f₁ f₂) : IsAdmissibleForcing t₀' f₁ f₂ :=
  (isAdmissibleForcing_iff _ _ _).mpr
    ⟨h.memLp_f₁.mono_measure (Measure.restrict_mono (Ici_subset_Ici.mpr hle) le_rfl),
     h.memLp_f₂.mono_measure (Measure.restrict_mono (Ici_subset_Ici.mpr hle) le_rfl)⟩

end InitialAndForcing

/-! ### 4. Velocity Extension and Solution Concept `(2.3)–(2.5)` -/

section SolutionConcept

/-- Extended velocity function equal to `φ₂ t` for `t ≤ t₀` and `derivWithin x (Ici t₀) t` for
`t > t₀`. -/
noncomputable def vel (φ₂ : ℝ → ℝ) (t₀ : ℝ) (x : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t ≤ t₀ then φ₂ t else derivWithin x (Ici t₀) t

/-- Definitional unfolding of `vel` as a function. -/
theorem vel_def (φ₂ : ℝ → ℝ) (t₀ : ℝ) (x : ℝ → ℝ) :
    vel φ₂ t₀ x = fun t ↦ if t ≤ t₀ then φ₂ t else derivWithin x (Ici t₀) t := by rfl

/-- Pointwise evaluation of `vel`. -/
theorem vel_apply (φ₂ : ℝ → ℝ) (t₀ : ℝ) (x : ℝ → ℝ) (t : ℝ) :
    vel φ₂ t₀ x t = if t ≤ t₀ then φ₂ t else derivWithin x (Ici t₀) t := by rfl

@[simp]
theorem vel_apply_of_le (φ₂ : ℝ → ℝ) {t₀ t : ℝ} (x : ℝ → ℝ) (ht : t ≤ t₀) :
    vel φ₂ t₀ x t = φ₂ t := by
  rw [vel_apply]; exact ite_eq_left_iff.mpr fun h ↦ absurd ht h

@[simp]
theorem vel_apply_of_gt (φ₂ : ℝ → ℝ) {t₀ t : ℝ} (x : ℝ → ℝ) (ht : t₀ < t) :
    vel φ₂ t₀ x t = derivWithin x (Ici t₀) t := by
  rw [vel_apply]; exact ite_eq_right_iff.mpr fun h ↦ absurd ht (not_lt_of_ge h)

/-- For `t > t₀`, `Ici t₀` is a neighborhood of `t`, so `vel φ₂ t₀ x t = deriv x t`. -/
theorem vel_eq_deriv_of_gt (φ₂ : ℝ → ℝ) {t₀ t : ℝ} (x : ℝ → ℝ) (ht : t₀ < t) :
    vel φ₂ t₀ x t = deriv x t := by
  rw [vel_apply_of_gt φ₂ x ht]
  exact derivWithin_of_mem_nhds (Ici_mem_nhds ht)

@[simp]
theorem vel_zero (t₀ : ℝ) : vel (0 : ℝ → ℝ) t₀ 0 = 0 := by
  ext t
  by_cases ht : t ≤ t₀
  · simp [ht]
  · simp [vel_eq_deriv_of_gt _ _ (lt_of_not_ge ht)]

@[simp]
theorem vel_neg (φ₂ : ℝ → ℝ) (t₀ : ℝ) (x : ℝ → ℝ) :
    vel (-φ₂) t₀ (-x) = -vel φ₂ t₀ x := by
  ext t
  by_cases ht : t ≤ t₀
  · simp [ht]
  · simp [vel_eq_deriv_of_gt _ _ (lt_of_not_ge ht)]

theorem vel_smul (c : ℝ) (φ₂ : ℝ → ℝ) (t₀ : ℝ) (x : ℝ → ℝ) :
    vel (c • φ₂) t₀ (c • x) = c • vel φ₂ t₀ x := by
  ext t
  by_cases ht : t ≤ t₀
  · simp [ht]
  · have hgt : t₀ < t := lt_of_not_ge ht
    rw [vel_eq_deriv_of_gt _ _ hgt, Pi.smul_apply, vel_eq_deriv_of_gt _ _ hgt,
      smul_eq_mul, show (c • x) = fun s ↦ c * x s from rfl]
    exact deriv_const_mul_field c

theorem vel_add_of_differentiableAt {φ₂ φ₂' : ℝ → ℝ} {t₀ : ℝ} {x y : ℝ → ℝ}
    (hx : ∀ t > t₀, DifferentiableAt ℝ x t) (hy : ∀ t > t₀, DifferentiableAt ℝ y t) :
    vel (φ₂ + φ₂') t₀ (x + y) = vel φ₂ t₀ x + vel φ₂' t₀ y := by
  ext t
  by_cases ht : t ≤ t₀
  · simp [ht]
  · have hgt : t₀ < t := lt_of_not_ge ht
    rw [vel_eq_deriv_of_gt _ _ hgt, Pi.add_apply, vel_eq_deriv_of_gt _ _ hgt,
      vel_eq_deriv_of_gt _ _ hgt]
    exact deriv_add (hx t hgt) (hy t hgt)

theorem vel_sub_of_differentiableAt {φ₂ φ₂' : ℝ → ℝ} {t₀ : ℝ} {x y : ℝ → ℝ}
    (hx : ∀ t > t₀, DifferentiableAt ℝ x t) (hy : ∀ t > t₀, DifferentiableAt ℝ y t) :
    vel (φ₂ - φ₂') t₀ (x - y) = vel φ₂ t₀ x - vel φ₂' t₀ y := by
  ext t
  by_cases ht : t ≤ t₀
  · simp [ht]
  · have hgt : t₀ < t := lt_of_not_ge ht
    rw [vel_eq_deriv_of_gt _ _ hgt, Pi.sub_apply, vel_eq_deriv_of_gt _ _ hgt,
      vel_eq_deriv_of_gt _ _ hgt]
    exact deriv_sub (hx t hgt) (hy t hgt)

/-- Solution predicate for the non-homogeneous coupled delay initial-value problem starting at `t₀`:
`x` and `u` match `φ₁` and `ψ` on `(-∞, t₀]`, `x`, `vel φ₂ t₀ x`, and `u` are locally
absolutely continuous on `[t₀, ∞)`, `x` has right-hand derivative `vel φ₂ t₀ x` on `[t₀, ∞)`,
and both delay differential equations hold almost everywhere on `(t₀, ∞)`. -/
def IsCoupledDelaySol (eq : CoupledDelayEq) (t₀ : ℝ)
    (φ₁ φ₂ ψ f₁ f₂ x u : ℝ → ℝ) : Prop :=
  (∀ t ≤ t₀, x t = φ₁ t) ∧
  (∀ t ≤ t₀, u t = ψ t) ∧
  ODE.IsLocallyACOnIci x t₀ ∧
  ODE.IsLocallyACOnIci (vel φ₂ t₀ x) t₀ ∧
  ODE.IsLocallyACOnIci u t₀ ∧
  (∀ t ≥ t₀, HasDerivWithinAt x (vel φ₂ t₀ x t) (Ici t₀) t) ∧
  (∀ᵐ t ∂volume.restrict (Ioi t₀),
    HasDerivAt (vel φ₂ t₀ x)
      (-eq.a₁ t * vel φ₂ t₀ x (eq.h₁ t) - eq.a₂ t * x (eq.h₂ t) -
        eq.a₃ t * u (eq.h₃ t) + f₁ t) t) ∧
  (∀ᵐ t ∂volume.restrict (Ioi t₀),
    HasDerivAt u (-eq.b₁ t * u (eq.g₁ t) - eq.b₂ t * x (eq.g₂ t) + f₂ t) t)

/-- Definitional unfolding of `IsCoupledDelaySol`. -/
theorem isCoupledDelaySol_def (eq : CoupledDelayEq) (t₀ : ℝ)
    (φ₁ φ₂ ψ f₁ f₂ x u : ℝ → ℝ) :
    IsCoupledDelaySol eq t₀ φ₁ φ₂ ψ f₁ f₂ x u =
      ((∀ t ≤ t₀, x t = φ₁ t) ∧
      (∀ t ≤ t₀, u t = ψ t) ∧
      ODE.IsLocallyACOnIci x t₀ ∧
      ODE.IsLocallyACOnIci (vel φ₂ t₀ x) t₀ ∧
      ODE.IsLocallyACOnIci u t₀ ∧
      (∀ t ≥ t₀, HasDerivWithinAt x (vel φ₂ t₀ x t) (Ici t₀) t) ∧
      (∀ᵐ t ∂volume.restrict (Ioi t₀),
        HasDerivAt (vel φ₂ t₀ x)
          (-eq.a₁ t * vel φ₂ t₀ x (eq.h₁ t) - eq.a₂ t * x (eq.h₂ t) -
            eq.a₃ t * u (eq.h₃ t) + f₁ t) t) ∧
      (∀ᵐ t ∂volume.restrict (Ioi t₀),
        HasDerivAt u (-eq.b₁ t * u (eq.g₁ t) - eq.b₂ t * x (eq.g₂ t) + f₂ t) t)) := by rfl

/-- Equivalence characterization of `IsCoupledDelaySol`. -/
@[simp, grind =]
theorem isCoupledDelaySol_iff (eq : CoupledDelayEq) (t₀ : ℝ)
    (φ₁ φ₂ ψ f₁ f₂ x u : ℝ → ℝ) :
    IsCoupledDelaySol eq t₀ φ₁ φ₂ ψ f₁ f₂ x u ↔
      (∀ t ≤ t₀, x t = φ₁ t) ∧
      (∀ t ≤ t₀, u t = ψ t) ∧
      ODE.IsLocallyACOnIci x t₀ ∧
      ODE.IsLocallyACOnIci (vel φ₂ t₀ x) t₀ ∧
      ODE.IsLocallyACOnIci u t₀ ∧
      (∀ t ≥ t₀, HasDerivWithinAt x (vel φ₂ t₀ x t) (Ici t₀) t) ∧
      (∀ᵐ t ∂volume.restrict (Ioi t₀),
        HasDerivAt (vel φ₂ t₀ x)
          (-eq.a₁ t * vel φ₂ t₀ x (eq.h₁ t) - eq.a₂ t * x (eq.h₂ t) -
            eq.a₃ t * u (eq.h₃ t) + f₁ t) t) ∧
      (∀ᵐ t ∂volume.restrict (Ioi t₀),
        HasDerivAt u (-eq.b₁ t * u (eq.g₁ t) - eq.b₂ t * x (eq.g₂ t) + f₂ t) t) := by
  rw [isCoupledDelaySol_def]

section IsCoupledDelaySolAPI

variable {eq : CoupledDelayEq} {t₀ : ℝ} {φ₁ φ₂ ψ f₁ f₂ x u : ℝ → ℝ}
  {φ₁' φ₂' ψ' f₁' f₂' y v : ℝ → ℝ}

theorem IsCoupledDelaySol.x_eq_initial (h : IsCoupledDelaySol eq t₀ φ₁ φ₂ ψ f₁ f₂ x u)
    {t : ℝ} (ht : t ≤ t₀) : x t = φ₁ t := (isCoupledDelaySol_iff .. |>.mp h).1 t ht
theorem IsCoupledDelaySol.u_eq_initial (h : IsCoupledDelaySol eq t₀ φ₁ φ₂ ψ f₁ f₂ x u)
    {t : ℝ} (ht : t ≤ t₀) : u t = ψ t := (isCoupledDelaySol_iff .. |>.mp h).2.1 t ht
theorem IsCoupledDelaySol.x_t₀ (h : IsCoupledDelaySol eq t₀ φ₁ φ₂ ψ f₁ f₂ x u) :
    x t₀ = φ₁ t₀ := h.x_eq_initial le_rfl
theorem IsCoupledDelaySol.u_t₀ (h : IsCoupledDelaySol eq t₀ φ₁ φ₂ ψ f₁ f₂ x u) :
    u t₀ = ψ t₀ := h.u_eq_initial le_rfl
theorem IsCoupledDelaySol.vel_t₀ (φ₂ : ℝ → ℝ) (t₀ : ℝ) (x : ℝ → ℝ) :
    vel φ₂ t₀ x t₀ = φ₂ t₀ := vel_apply_of_le φ₂ x le_rfl
theorem IsCoupledDelaySol.locallyAC_x (h : IsCoupledDelaySol eq t₀ φ₁ φ₂ ψ f₁ f₂ x u) :
    ODE.IsLocallyACOnIci x t₀ := (isCoupledDelaySol_iff .. |>.mp h).2.2.1
theorem IsCoupledDelaySol.locallyAC_vel (h : IsCoupledDelaySol eq t₀ φ₁ φ₂ ψ f₁ f₂ x u) :
    ODE.IsLocallyACOnIci (vel φ₂ t₀ x) t₀ := (isCoupledDelaySol_iff .. |>.mp h).2.2.2.1
theorem IsCoupledDelaySol.locallyAC_u (h : IsCoupledDelaySol eq t₀ φ₁ φ₂ ψ f₁ f₂ x u) :
    ODE.IsLocallyACOnIci u t₀ := (isCoupledDelaySol_iff .. |>.mp h).2.2.2.2.1
theorem IsCoupledDelaySol.continuousOn_x (h : IsCoupledDelaySol eq t₀ φ₁ φ₂ ψ f₁ f₂ x u) :
    ContinuousOn x (Ici t₀) := h.locallyAC_x.continuousOn
theorem IsCoupledDelaySol.continuousOn_vel (h : IsCoupledDelaySol eq t₀ φ₁ φ₂ ψ f₁ f₂ x u) :
    ContinuousOn (vel φ₂ t₀ x) (Ici t₀) := h.locallyAC_vel.continuousOn
theorem IsCoupledDelaySol.continuousOn_u (h : IsCoupledDelaySol eq t₀ φ₁ φ₂ ψ f₁ f₂ x u) :
    ContinuousOn u (Ici t₀) := h.locallyAC_u.continuousOn
theorem IsCoupledDelaySol.hasDerivWithinAt_x
    (h : IsCoupledDelaySol eq t₀ φ₁ φ₂ ψ f₁ f₂ x u) {t : ℝ} (ht : t₀ ≤ t) :
    HasDerivWithinAt x (vel φ₂ t₀ x t) (Ici t₀) t :=
  (isCoupledDelaySol_iff .. |>.mp h).2.2.2.2.2.1 t ht
theorem IsCoupledDelaySol.hasDerivAt_x_of_gt
    (h : IsCoupledDelaySol eq t₀ φ₁ φ₂ ψ f₁ f₂ x u) {t : ℝ} (ht : t₀ < t) :
    HasDerivAt x (vel φ₂ t₀ x t) t := (h.hasDerivWithinAt_x ht.le).hasDerivAt (Ici_mem_nhds ht)
theorem IsCoupledDelaySol.differentiableAt_x_of_gt
    (h : IsCoupledDelaySol eq t₀ φ₁ φ₂ ψ f₁ f₂ x u) {t : ℝ} (ht : t₀ < t) :
    DifferentiableAt ℝ x t := (h.hasDerivAt_x_of_gt ht).differentiableAt

theorem IsCoupledDelaySol.ae_hasDerivAt_vel
    (h : IsCoupledDelaySol eq t₀ φ₁ φ₂ ψ f₁ f₂ x u) :
    ∀ᵐ t ∂volume.restrict (Ioi t₀),
      HasDerivAt (vel φ₂ t₀ x)
        (-eq.a₁ t * vel φ₂ t₀ x (eq.h₁ t) - eq.a₂ t * x (eq.h₂ t) -
          eq.a₃ t * u (eq.h₃ t) + f₁ t) t :=
  (isCoupledDelaySol_iff .. |>.mp h).2.2.2.2.2.2.1

theorem IsCoupledDelaySol.ae_hasDerivAt_u
    (h : IsCoupledDelaySol eq t₀ φ₁ φ₂ ψ f₁ f₂ x u) :
    ∀ᵐ t ∂volume.restrict (Ioi t₀),
      HasDerivAt u (-eq.b₁ t * u (eq.g₁ t) - eq.b₂ t * x (eq.g₂ t) + f₂ t) t :=
  (isCoupledDelaySol_iff .. |>.mp h).2.2.2.2.2.2.2

theorem IsCoupledDelaySol.ae_hasDerivAt_vel_Ici
    (h : IsCoupledDelaySol eq t₀ φ₁ φ₂ ψ f₁ f₂ x u) :
    ∀ᵐ t ∂volume.restrict (Ici t₀),
      HasDerivAt (vel φ₂ t₀ x)
        (-eq.a₁ t * vel φ₂ t₀ x (eq.h₁ t) - eq.a₂ t * x (eq.h₂ t) -
          eq.a₃ t * u (eq.h₃ t) + f₁ t) t := by
  rw [← Measure.restrict_congr_set Ioi_ae_eq_Ici]
  exact h.ae_hasDerivAt_vel

theorem IsCoupledDelaySol.ae_hasDerivAt_u_Ici
    (h : IsCoupledDelaySol eq t₀ φ₁ φ₂ ψ f₁ f₂ x u) :
    ∀ᵐ t ∂volume.restrict (Ici t₀),
      HasDerivAt u (-eq.b₁ t * u (eq.g₁ t) - eq.b₂ t * x (eq.g₂ t) + f₂ t) t := by
  rw [← Measure.restrict_congr_set Ioi_ae_eq_Ici]
  exact h.ae_hasDerivAt_u

theorem IsCoupledDelaySol.vel_add (hx : IsCoupledDelaySol eq t₀ φ₁ φ₂ ψ f₁ f₂ x u)
    (hy : IsCoupledDelaySol eq t₀ φ₁' φ₂' ψ' f₁' f₂' y v) :
    vel (φ₂ + φ₂') t₀ (x + y) = vel φ₂ t₀ x + vel φ₂' t₀ y :=
  vel_add_of_differentiableAt (fun _ ht ↦ hx.differentiableAt_x_of_gt ht)
    (fun _ ht ↦ hy.differentiableAt_x_of_gt ht)

theorem IsCoupledDelaySol.vel_sub (hx : IsCoupledDelaySol eq t₀ φ₁ φ₂ ψ f₁ f₂ x u)
    (hy : IsCoupledDelaySol eq t₀ φ₁' φ₂' ψ' f₁' f₂' y v) :
    vel (φ₂ - φ₂') t₀ (x - y) = vel φ₂ t₀ x - vel φ₂' t₀ y :=
  vel_sub_of_differentiableAt (fun _ ht ↦ hx.differentiableAt_x_of_gt ht)
    (fun _ ht ↦ hy.differentiableAt_x_of_gt ht)

theorem isCoupledDelaySol_zero (eq : CoupledDelayEq) (t₀ : ℝ) :
    IsCoupledDelaySol eq t₀ 0 0 0 0 0 0 0 := by
  refine (isCoupledDelaySol_iff ..).mpr ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl,
    ODE.isLocallyACOnIci_zero t₀, ?_, ODE.isLocallyACOnIci_zero t₀, ?_, ?_, ?_⟩
  · rw [vel_zero]; exact ODE.isLocallyACOnIci_zero t₀
  · intro t _; rw [vel_zero]; exact hasDerivWithinAt_const t (Ici t₀) (0 : ℝ)
  · rw [vel_zero]
    exact Eventually.of_forall fun t ↦ (hasDerivAt_const t (0 : ℝ)).congr_deriv (by simp)
  · exact Eventually.of_forall fun t ↦ (hasDerivAt_const t (0 : ℝ)).congr_deriv (by simp)

theorem IsCoupledDelaySol.neg (h : IsCoupledDelaySol eq t₀ φ₁ φ₂ ψ f₁ f₂ x u) :
    IsCoupledDelaySol eq t₀ (-φ₁) (-φ₂) (-ψ) (-f₁) (-f₂) (-x) (-u) := by
  refine (isCoupledDelaySol_iff ..).mpr ⟨fun t ht ↦ by simp [h.x_eq_initial ht],
    fun t ht ↦ by simp [h.u_eq_initial ht], h.locallyAC_x.neg, ?_, h.locallyAC_u.neg, ?_, ?_, ?_⟩
  · rw [vel_neg]; exact h.locallyAC_vel.neg
  · intro t ht; rw [vel_neg]; exact (h.hasDerivWithinAt_x ht).neg
  · rw [vel_neg]
    filter_upwards [h.ae_hasDerivAt_vel] with t ht
    exact ht.neg.congr_deriv (by simp; ring)
  · filter_upwards [h.ae_hasDerivAt_u] with t ht
    exact ht.neg.congr_deriv (by simp; ring)

theorem IsCoupledDelaySol.smul (c : ℝ) (h : IsCoupledDelaySol eq t₀ φ₁ φ₂ ψ f₁ f₂ x u) :
    IsCoupledDelaySol eq t₀ (c • φ₁) (c • φ₂) (c • ψ) (c • f₁) (c • f₂) (c • x) (c • u) := by
  refine (isCoupledDelaySol_iff ..).mpr ⟨fun t ht ↦ by simp [h.x_eq_initial ht],
    fun t ht ↦ by simp [h.u_eq_initial ht], h.locallyAC_x.smul c, ?_, h.locallyAC_u.smul c,
    ?_, ?_, ?_⟩
  · rw [vel_smul]; exact h.locallyAC_vel.smul c
  · intro t ht; rw [vel_smul]; exact (h.hasDerivWithinAt_x ht).const_smul c
  · rw [vel_smul]
    filter_upwards [h.ae_hasDerivAt_vel] with t ht
    exact (ht.const_smul c).congr_deriv (by simp [smul_eq_mul]; ring)
  · filter_upwards [h.ae_hasDerivAt_u] with t ht
    exact (ht.const_smul c).congr_deriv (by simp [smul_eq_mul]; ring)

theorem IsCoupledDelaySol.add (hx : IsCoupledDelaySol eq t₀ φ₁ φ₂ ψ f₁ f₂ x u)
    (hy : IsCoupledDelaySol eq t₀ φ₁' φ₂' ψ' f₁' f₂' y v) :
    IsCoupledDelaySol eq t₀ (φ₁ + φ₁') (φ₂ + φ₂') (ψ + ψ')
      (f₁ + f₁') (f₂ + f₂') (x + y) (u + v) := by
  have hvel := hx.vel_add hy
  refine (isCoupledDelaySol_iff ..).mpr
    ⟨fun t ht ↦ by simp [hx.x_eq_initial ht, hy.x_eq_initial ht],
     fun t ht ↦ by simp [hx.u_eq_initial ht, hy.u_eq_initial ht],
     hx.locallyAC_x.add hy.locallyAC_x, ?_, hx.locallyAC_u.add hy.locallyAC_u, ?_, ?_, ?_⟩
  · rw [hvel]; exact hx.locallyAC_vel.add hy.locallyAC_vel
  · intro t ht; rw [hvel]; exact (hx.hasDerivWithinAt_x ht).add (hy.hasDerivWithinAt_x ht)
  · rw [hvel]
    filter_upwards [hx.ae_hasDerivAt_vel, hy.ae_hasDerivAt_vel] with t htx hty
    exact (htx.add hty).congr_deriv (by simp; ring)
  · filter_upwards [hx.ae_hasDerivAt_u, hy.ae_hasDerivAt_u] with t htx hty
    exact (htx.add hty).congr_deriv (by simp; ring)

theorem IsCoupledDelaySol.sub (hx : IsCoupledDelaySol eq t₀ φ₁ φ₂ ψ f₁ f₂ x u)
    (hy : IsCoupledDelaySol eq t₀ φ₁' φ₂' ψ' f₁' f₂' y v) :
    IsCoupledDelaySol eq t₀ (φ₁ - φ₁') (φ₂ - φ₂') (ψ - ψ')
      (f₁ - f₁') (f₂ - f₂') (x - y) (u - v) := by
  simpa only [sub_eq_add_neg] using hx.add hy.neg

end IsCoupledDelaySolAPI

end SolutionConcept

/-! ### 5. Uniform Exponential Stability -/

section UniformExponentialStability

/-- Uniform exponential stability of the homogeneous coupled delay system using the
initial-history supremum norm over `Icc (t₀ - eq.maxDelay) t₀` (`t ≤ t₀`). -/
def IsUniformlyExpStable (eq : CoupledDelayEq) : Prop :=
  ∃ M > (0 : ℝ), ∃ μ > (0 : ℝ),
    ∀ t₀ ≥ (0 : ℝ), ∀ φ₁ φ₂ ψ : ℝ → ℝ,
      IsAdmissibleInitial t₀ eq.maxDelay φ₁ φ₂ ψ →
      ∀ x u : ℝ → ℝ, IsCoupledDelaySol eq t₀ φ₁ φ₂ ψ 0 0 x u →
      ∀ t ≥ t₀,
        max |x t| |u t| ≤ M * Real.exp (-μ * (t - t₀)) * initSupNorm t₀ eq.maxDelay φ₁ φ₂ ψ

/-- Definitional unfolding of `IsUniformlyExpStable`. -/
theorem isUniformlyExpStable_def (eq : CoupledDelayEq) :
    IsUniformlyExpStable eq =
      (∃ M > (0 : ℝ), ∃ μ > (0 : ℝ),
        ∀ t₀ ≥ (0 : ℝ), ∀ φ₁ φ₂ ψ : ℝ → ℝ,
          IsAdmissibleInitial t₀ eq.maxDelay φ₁ φ₂ ψ →
          ∀ x u : ℝ → ℝ, IsCoupledDelaySol eq t₀ φ₁ φ₂ ψ 0 0 x u →
          ∀ t ≥ t₀,
            max |x t| |u t| ≤
              M * Real.exp (-μ * (t - t₀)) * initSupNorm t₀ eq.maxDelay φ₁ φ₂ ψ) := by rfl

/-- Equivalence characterization of `IsUniformlyExpStable`. -/
theorem isUniformlyExpStable_iff (eq : CoupledDelayEq) :
    IsUniformlyExpStable eq ↔
      ∃ M > (0 : ℝ), ∃ μ > (0 : ℝ),
        ∀ t₀ ≥ (0 : ℝ), ∀ φ₁ φ₂ ψ : ℝ → ℝ,
          IsAdmissibleInitial t₀ eq.maxDelay φ₁ φ₂ ψ →
          ∀ x u : ℝ → ℝ, IsCoupledDelaySol eq t₀ φ₁ φ₂ ψ 0 0 x u →
          ∀ t ≥ t₀,
            max |x t| |u t| ≤
              M * Real.exp (-μ * (t - t₀)) * initSupNorm t₀ eq.maxDelay φ₁ φ₂ ψ := by
  rw [isUniformlyExpStable_def]

/-- Uniform exponential stability predicate using the strict-inequality initial-history supremum
norm over `Ico (t₀ - eq.maxDelay) t₀` (`t < t₀`). -/
def IsUniformlyExpStableStrictLt (eq : CoupledDelayEq) : Prop :=
  ∃ M > (0 : ℝ), ∃ μ > (0 : ℝ),
    ∀ t₀ ≥ (0 : ℝ), ∀ φ₁ φ₂ ψ : ℝ → ℝ,
      IsAdmissibleInitial t₀ eq.maxDelay φ₁ φ₂ ψ →
      ∀ x u : ℝ → ℝ, IsCoupledDelaySol eq t₀ φ₁ φ₂ ψ 0 0 x u →
      ∀ t ≥ t₀,
        max |x t| |u t| ≤
          M * Real.exp (-μ * (t - t₀)) * initSupNormStrictLt t₀ eq.maxDelay φ₁ φ₂ ψ

/-- Definitional unfolding of `IsUniformlyExpStableStrictLt`. -/
theorem isUniformlyExpStableStrictLt_def (eq : CoupledDelayEq) :
    IsUniformlyExpStableStrictLt eq =
      (∃ M > (0 : ℝ), ∃ μ > (0 : ℝ),
        ∀ t₀ ≥ (0 : ℝ), ∀ φ₁ φ₂ ψ : ℝ → ℝ,
          IsAdmissibleInitial t₀ eq.maxDelay φ₁ φ₂ ψ →
          ∀ x u : ℝ → ℝ, IsCoupledDelaySol eq t₀ φ₁ φ₂ ψ 0 0 x u →
          ∀ t ≥ t₀,
            max |x t| |u t| ≤
              M * Real.exp (-μ * (t - t₀)) * initSupNormStrictLt t₀ eq.maxDelay φ₁ φ₂ ψ) := by rfl

/-- Equivalence characterization of `IsUniformlyExpStableStrictLt`. -/
theorem isUniformlyExpStableStrictLt_iff (eq : CoupledDelayEq) :
    IsUniformlyExpStableStrictLt eq ↔
      ∃ M > (0 : ℝ), ∃ μ > (0 : ℝ),
        ∀ t₀ ≥ (0 : ℝ), ∀ φ₁ φ₂ ψ : ℝ → ℝ,
          IsAdmissibleInitial t₀ eq.maxDelay φ₁ φ₂ ψ →
          ∀ x u : ℝ → ℝ, IsCoupledDelaySol eq t₀ φ₁ φ₂ ψ 0 0 x u →
          ∀ t ≥ t₀,
            max |x t| |u t| ≤
              M * Real.exp (-μ * (t - t₀)) * initSupNormStrictLt t₀ eq.maxDelay φ₁ φ₂ ψ := by
  rw [isUniformlyExpStableStrictLt_def]

/-- Strict-`t < t₀` uniform exponential stability implies the repaired `t ≤ t₀` version. -/
theorem isUniformlyExpStable_of_strictLt {eq : CoupledDelayEq}
    (h : IsUniformlyExpStableStrictLt eq) : IsUniformlyExpStable eq := by
  obtain ⟨M, hM, μ, hμ, hbound⟩ := (isUniformlyExpStableStrictLt_iff eq).mp h
  refine (isUniformlyExpStable_iff eq).mpr
    ⟨M, hM, μ, hμ, fun t₀ ht₀ φ₁ φ₂ ψ hinit x u hsol t ht ↦ ?_⟩
  exact (hbound t₀ ht₀ φ₁ φ₂ ψ hinit x u hsol t ht).trans
    (mul_le_mul_of_nonneg_left hinit.initSupNormStrictLt_le_initSupNorm (by positivity))

end UniformExponentialStability

/-! ### 6. Stability Matrix `(3.0)` -/

section StabilityMatrix

/-- The `5 × 5` nonnegative small-gain stability matrix `A` associated with the coupled delay
system on `[t₀, ∞)`. -/
noncomputable def stabilityMatrix (t₀ : ℝ) (eq : CoupledDelayEq) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of
    ![![0, eq.τ₂, eq.τ₁ * essSupOn (Ici t₀) (eq.a₁ / eq.a₂),
        essSupOn (Ici t₀) (eq.a₃ / eq.a₂), 0],
      ![essSupOn (Ici t₀) (eq.a₂ / eq.a₁), 0, eq.τ₁,
        essSupOn (Ici t₀) (eq.a₃ / eq.a₁), 0],
      ![essSupOn (Ici t₀) eq.a₂, essSupOn (Ici t₀) eq.a₁, 0,
        essSupOn (Ici t₀) eq.a₃, 0],
      ![essSupOn (Ici t₀) (eq.b₂ / eq.b₁), 0, 0, 0, eq.σ₁],
      ![essSupOn (Ici t₀) eq.b₂, 0, 0, essSupOn (Ici t₀) eq.b₁, 0]]

/-- Definitional unfolding of `stabilityMatrix`. -/
theorem stabilityMatrix_def (t₀ : ℝ) (eq : CoupledDelayEq) :
    stabilityMatrix t₀ eq =
      Matrix.of
        ![![0, eq.τ₂, eq.τ₁ * essSupOn (Ici t₀) (eq.a₁ / eq.a₂),
            essSupOn (Ici t₀) (eq.a₃ / eq.a₂), 0],
          ![essSupOn (Ici t₀) (eq.a₂ / eq.a₁), 0, eq.τ₁,
            essSupOn (Ici t₀) (eq.a₃ / eq.a₁), 0],
          ![essSupOn (Ici t₀) eq.a₂, essSupOn (Ici t₀) eq.a₁, 0,
            essSupOn (Ici t₀) eq.a₃, 0],
          ![essSupOn (Ici t₀) (eq.b₂ / eq.b₁), 0, 0, 0, eq.σ₁],
          ![essSupOn (Ici t₀) eq.b₂, 0, 0, essSupOn (Ici t₀) eq.b₁, 0]] := by rfl

/-- Pointwise evaluation of `stabilityMatrix`. -/
theorem stabilityMatrix_apply (t₀ : ℝ) (eq : CoupledDelayEq) (i j : Fin 5) :
    stabilityMatrix t₀ eq i j =
      ![![0, eq.τ₂, eq.τ₁ * essSupOn (Ici t₀) (eq.a₁ / eq.a₂),
          essSupOn (Ici t₀) (eq.a₃ / eq.a₂), 0],
        ![essSupOn (Ici t₀) (eq.a₂ / eq.a₁), 0, eq.τ₁,
          essSupOn (Ici t₀) (eq.a₃ / eq.a₁), 0],
        ![essSupOn (Ici t₀) eq.a₂, essSupOn (Ici t₀) eq.a₁, 0,
          essSupOn (Ici t₀) eq.a₃, 0],
        ![essSupOn (Ici t₀) (eq.b₂ / eq.b₁), 0, 0, 0, eq.σ₁],
        ![essSupOn (Ici t₀) eq.b₂, 0, 0, essSupOn (Ici t₀) eq.b₁, 0]] i j := by rfl

@[simp] theorem stabilityMatrix_0_0 (t₀ : ℝ) (eq : CoupledDelayEq) :
    stabilityMatrix t₀ eq 0 0 = 0 := by rfl
@[simp] theorem stabilityMatrix_0_1 (t₀ : ℝ) (eq : CoupledDelayEq) :
    stabilityMatrix t₀ eq 0 1 = eq.τ₂ := by rfl
@[simp] theorem stabilityMatrix_0_2 (t₀ : ℝ) (eq : CoupledDelayEq) :
    stabilityMatrix t₀ eq 0 2 = eq.τ₁ * essSupOn (Ici t₀) (eq.a₁ / eq.a₂) := by rfl
@[simp] theorem stabilityMatrix_0_3 (t₀ : ℝ) (eq : CoupledDelayEq) :
    stabilityMatrix t₀ eq 0 3 = essSupOn (Ici t₀) (eq.a₃ / eq.a₂) := by rfl
@[simp] theorem stabilityMatrix_0_4 (t₀ : ℝ) (eq : CoupledDelayEq) :
    stabilityMatrix t₀ eq 0 4 = 0 := by rfl

@[simp] theorem stabilityMatrix_1_0 (t₀ : ℝ) (eq : CoupledDelayEq) :
    stabilityMatrix t₀ eq 1 0 = essSupOn (Ici t₀) (eq.a₂ / eq.a₁) := by rfl
@[simp] theorem stabilityMatrix_1_1 (t₀ : ℝ) (eq : CoupledDelayEq) :
    stabilityMatrix t₀ eq 1 1 = 0 := by rfl
@[simp] theorem stabilityMatrix_1_2 (t₀ : ℝ) (eq : CoupledDelayEq) :
    stabilityMatrix t₀ eq 1 2 = eq.τ₁ := by rfl
@[simp] theorem stabilityMatrix_1_3 (t₀ : ℝ) (eq : CoupledDelayEq) :
    stabilityMatrix t₀ eq 1 3 = essSupOn (Ici t₀) (eq.a₃ / eq.a₁) := by rfl
@[simp] theorem stabilityMatrix_1_4 (t₀ : ℝ) (eq : CoupledDelayEq) :
    stabilityMatrix t₀ eq 1 4 = 0 := by rfl

@[simp] theorem stabilityMatrix_2_0 (t₀ : ℝ) (eq : CoupledDelayEq) :
    stabilityMatrix t₀ eq 2 0 = essSupOn (Ici t₀) eq.a₂ := by rfl
@[simp] theorem stabilityMatrix_2_1 (t₀ : ℝ) (eq : CoupledDelayEq) :
    stabilityMatrix t₀ eq 2 1 = essSupOn (Ici t₀) eq.a₁ := by rfl
@[simp] theorem stabilityMatrix_2_2 (t₀ : ℝ) (eq : CoupledDelayEq) :
    stabilityMatrix t₀ eq 2 2 = 0 := by rfl
@[simp] theorem stabilityMatrix_2_3 (t₀ : ℝ) (eq : CoupledDelayEq) :
    stabilityMatrix t₀ eq 2 3 = essSupOn (Ici t₀) eq.a₃ := by rfl
@[simp] theorem stabilityMatrix_2_4 (t₀ : ℝ) (eq : CoupledDelayEq) :
    stabilityMatrix t₀ eq 2 4 = 0 := by rfl

@[simp] theorem stabilityMatrix_3_0 (t₀ : ℝ) (eq : CoupledDelayEq) :
    stabilityMatrix t₀ eq 3 0 = essSupOn (Ici t₀) (eq.b₂ / eq.b₁) := by rfl
@[simp] theorem stabilityMatrix_3_1 (t₀ : ℝ) (eq : CoupledDelayEq) :
    stabilityMatrix t₀ eq 3 1 = 0 := by rfl
@[simp] theorem stabilityMatrix_3_2 (t₀ : ℝ) (eq : CoupledDelayEq) :
    stabilityMatrix t₀ eq 3 2 = 0 := by rfl
@[simp] theorem stabilityMatrix_3_3 (t₀ : ℝ) (eq : CoupledDelayEq) :
    stabilityMatrix t₀ eq 3 3 = 0 := by rfl
@[simp] theorem stabilityMatrix_3_4 (t₀ : ℝ) (eq : CoupledDelayEq) :
    stabilityMatrix t₀ eq 3 4 = eq.σ₁ := by rfl

@[simp] theorem stabilityMatrix_4_0 (t₀ : ℝ) (eq : CoupledDelayEq) :
    stabilityMatrix t₀ eq 4 0 = essSupOn (Ici t₀) eq.b₂ := by rfl
@[simp] theorem stabilityMatrix_4_1 (t₀ : ℝ) (eq : CoupledDelayEq) :
    stabilityMatrix t₀ eq 4 1 = 0 := by rfl
@[simp] theorem stabilityMatrix_4_2 (t₀ : ℝ) (eq : CoupledDelayEq) :
    stabilityMatrix t₀ eq 4 2 = 0 := by rfl
@[simp] theorem stabilityMatrix_4_3 (t₀ : ℝ) (eq : CoupledDelayEq) :
    stabilityMatrix t₀ eq 4 3 = essSupOn (Ici t₀) eq.b₁ := by rfl
@[simp] theorem stabilityMatrix_4_4 (t₀ : ℝ) (eq : CoupledDelayEq) :
    stabilityMatrix t₀ eq 4 4 = 0 := by rfl

/-- When `τ₁, τ₂, σ₁ ≥ 0`, `stabilityMatrix t₀ eq` is entrywise nonnegative. -/
theorem stabilityMatrix_isEntrywiseNonneg {t₀ : ℝ} {eq : CoupledDelayEq}
    (hτ₁ : 0 ≤ eq.τ₁) (hτ₂ : 0 ≤ eq.τ₂) (hσ₁ : 0 ≤ eq.σ₁) :
    (stabilityMatrix t₀ eq).IsEntrywiseNonneg := by
  intro i j
  rw [stabilityMatrix_apply]
  fin_cases i <;> fin_cases j <;> dsimp
  all_goals first
    | exact le_rfl
    | exact hτ₁
    | exact hτ₂
    | exact hσ₁
    | exact essSupOn_nonneg _ _
    | exact mul_nonneg hτ₁ (essSupOn_nonneg _ _)

/-- For any admissible system, `stabilityMatrix t₀ eq` is entrywise nonnegative. -/
theorem CoupledDelayEq.IsAdmissible.stabilityMatrix_isEntrywiseNonneg
    {eq : CoupledDelayEq} (h : eq.IsAdmissible) (t₀ : ℝ) :
    (stabilityMatrix t₀ eq).IsEntrywiseNonneg :=
  _root_.Papers.arxiv_2206_05792.stabilityMatrix_isEntrywiseNonneg
    h.τ₁_nonneg h.τ₂_nonneg h.σ₁_nonneg

end StabilityMatrix

/-! ### 7. Theorem 3.1 Coefficient Bounds -/

section Theorem31BoundsSection

/-- Uniform lower and upper coefficient bounds on `[t₀, ∞)` ensuring non-oscillatory positivity
of the second-order fundamental function and strict positivity of `a₁, a₂, b₁`. -/
def Theorem31Bounds (eq : CoupledDelayEq) (t₀ α₁ A₁ α₂ A₂ A₃ β₁ B₁ B₂ : ℝ) : Prop :=
  0 < α₁ ∧ 0 < α₂ ∧ 0 < β₁ ∧ 4 * A₂ ≤ α₁ ^ 2 ∧
  ∀ t ≥ t₀,
    (α₁ ≤ eq.a₁ t ∧ eq.a₁ t ≤ A₁) ∧ (α₂ ≤ eq.a₂ t ∧ eq.a₂ t ≤ A₂) ∧
    |eq.a₃ t| ≤ A₃ ∧ (β₁ ≤ eq.b₁ t ∧ eq.b₁ t ≤ B₁) ∧ |eq.b₂ t| ≤ B₂

/-- Definitional unfolding of `Theorem31Bounds`. -/
theorem theorem31Bounds_def (eq : CoupledDelayEq) (t₀ α₁ A₁ α₂ A₂ A₃ β₁ B₁ B₂ : ℝ) :
    Theorem31Bounds eq t₀ α₁ A₁ α₂ A₂ A₃ β₁ B₁ B₂ =
      (0 < α₁ ∧ 0 < α₂ ∧ 0 < β₁ ∧ 4 * A₂ ≤ α₁ ^ 2 ∧
      ∀ t ≥ t₀,
        (α₁ ≤ eq.a₁ t ∧ eq.a₁ t ≤ A₁) ∧ (α₂ ≤ eq.a₂ t ∧ eq.a₂ t ≤ A₂) ∧
        |eq.a₃ t| ≤ A₃ ∧ (β₁ ≤ eq.b₁ t ∧ eq.b₁ t ≤ B₁) ∧ |eq.b₂ t| ≤ B₂) := by rfl

/-- Equivalence characterization of `Theorem31Bounds`. -/
@[simp, grind =]
theorem theorem31Bounds_iff (eq : CoupledDelayEq) (t₀ α₁ A₁ α₂ A₂ A₃ β₁ B₁ B₂ : ℝ) :
    Theorem31Bounds eq t₀ α₁ A₁ α₂ A₂ A₃ β₁ B₁ B₂ ↔
      0 < α₁ ∧ 0 < α₂ ∧ 0 < β₁ ∧ 4 * A₂ ≤ α₁ ^ 2 ∧
      ∀ t ≥ t₀,
        (α₁ ≤ eq.a₁ t ∧ eq.a₁ t ≤ A₁) ∧ (α₂ ≤ eq.a₂ t ∧ eq.a₂ t ≤ A₂) ∧
        |eq.a₃ t| ≤ A₃ ∧ (β₁ ≤ eq.b₁ t ∧ eq.b₁ t ≤ B₁) ∧ |eq.b₂ t| ≤ B₂ := by
  rw [theorem31Bounds_def]

section Theorem31BoundsAPI

theorem Theorem31Bounds.α₁_pos {eq : CoupledDelayEq} {t₀ α₁ A₁ α₂ A₂ A₃ β₁ B₁ B₂ : ℝ}
    (hb : Theorem31Bounds eq t₀ α₁ A₁ α₂ A₂ A₃ β₁ B₁ B₂) : 0 < α₁ :=
  (theorem31Bounds_iff .. |>.mp hb).1
theorem Theorem31Bounds.α₂_pos {eq : CoupledDelayEq} {t₀ α₁ A₁ α₂ A₂ A₃ β₁ B₁ B₂ : ℝ}
    (hb : Theorem31Bounds eq t₀ α₁ A₁ α₂ A₂ A₃ β₁ B₁ B₂) : 0 < α₂ :=
  (theorem31Bounds_iff .. |>.mp hb).2.1
theorem Theorem31Bounds.β₁_pos {eq : CoupledDelayEq} {t₀ α₁ A₁ α₂ A₂ A₃ β₁ B₁ B₂ : ℝ}
    (hb : Theorem31Bounds eq t₀ α₁ A₁ α₂ A₂ A₃ β₁ B₁ B₂) : 0 < β₁ :=
  (theorem31Bounds_iff .. |>.mp hb).2.2.1
theorem Theorem31Bounds.four_mul_A₂_le {eq : CoupledDelayEq} {t₀ α₁ A₁ α₂ A₂ A₃ β₁ B₁ B₂ : ℝ}
    (hb : Theorem31Bounds eq t₀ α₁ A₁ α₂ A₂ A₃ β₁ B₁ B₂) : 4 * A₂ ≤ α₁ ^ 2 :=
  (theorem31Bounds_iff .. |>.mp hb).2.2.2.1

theorem Theorem31Bounds.a₁_ge {eq : CoupledDelayEq} {t₀ α₁ A₁ α₂ A₂ A₃ β₁ B₁ B₂ : ℝ}
    (hb : Theorem31Bounds eq t₀ α₁ A₁ α₂ A₂ A₃ β₁ B₁ B₂) {t : ℝ} (ht : t₀ ≤ t) : α₁ ≤ eq.a₁ t :=
  ((theorem31Bounds_iff .. |>.mp hb).2.2.2.2 t ht).1.1
theorem Theorem31Bounds.a₁_le {eq : CoupledDelayEq} {t₀ α₁ A₁ α₂ A₂ A₃ β₁ B₁ B₂ : ℝ}
    (hb : Theorem31Bounds eq t₀ α₁ A₁ α₂ A₂ A₃ β₁ B₁ B₂) {t : ℝ} (ht : t₀ ≤ t) : eq.a₁ t ≤ A₁ :=
  ((theorem31Bounds_iff .. |>.mp hb).2.2.2.2 t ht).1.2
theorem Theorem31Bounds.a₂_ge {eq : CoupledDelayEq} {t₀ α₁ A₁ α₂ A₂ A₃ β₁ B₁ B₂ : ℝ}
    (hb : Theorem31Bounds eq t₀ α₁ A₁ α₂ A₂ A₃ β₁ B₁ B₂) {t : ℝ} (ht : t₀ ≤ t) : α₂ ≤ eq.a₂ t :=
  ((theorem31Bounds_iff .. |>.mp hb).2.2.2.2 t ht).2.1.1
theorem Theorem31Bounds.a₂_le {eq : CoupledDelayEq} {t₀ α₁ A₁ α₂ A₂ A₃ β₁ B₁ B₂ : ℝ}
    (hb : Theorem31Bounds eq t₀ α₁ A₁ α₂ A₂ A₃ β₁ B₁ B₂) {t : ℝ} (ht : t₀ ≤ t) : eq.a₂ t ≤ A₂ :=
  ((theorem31Bounds_iff .. |>.mp hb).2.2.2.2 t ht).2.1.2
theorem Theorem31Bounds.a₃_abs_le {eq : CoupledDelayEq} {t₀ α₁ A₁ α₂ A₂ A₃ β₁ B₁ B₂ : ℝ}
    (hb : Theorem31Bounds eq t₀ α₁ A₁ α₂ A₂ A₃ β₁ B₁ B₂) {t : ℝ} (ht : t₀ ≤ t) : |eq.a₃ t| ≤ A₃ :=
  ((theorem31Bounds_iff .. |>.mp hb).2.2.2.2 t ht).2.2.1
theorem Theorem31Bounds.b₁_ge {eq : CoupledDelayEq} {t₀ α₁ A₁ α₂ A₂ A₃ β₁ B₁ B₂ : ℝ}
    (hb : Theorem31Bounds eq t₀ α₁ A₁ α₂ A₂ A₃ β₁ B₁ B₂) {t : ℝ} (ht : t₀ ≤ t) : β₁ ≤ eq.b₁ t :=
  ((theorem31Bounds_iff .. |>.mp hb).2.2.2.2 t ht).2.2.2.1.1
theorem Theorem31Bounds.b₁_le {eq : CoupledDelayEq} {t₀ α₁ A₁ α₂ A₂ A₃ β₁ B₁ B₂ : ℝ}
    (hb : Theorem31Bounds eq t₀ α₁ A₁ α₂ A₂ A₃ β₁ B₁ B₂) {t : ℝ} (ht : t₀ ≤ t) : eq.b₁ t ≤ B₁ :=
  ((theorem31Bounds_iff .. |>.mp hb).2.2.2.2 t ht).2.2.2.1.2
theorem Theorem31Bounds.b₂_abs_le {eq : CoupledDelayEq} {t₀ α₁ A₁ α₂ A₂ A₃ β₁ B₁ B₂ : ℝ}
    (hb : Theorem31Bounds eq t₀ α₁ A₁ α₂ A₂ A₃ β₁ B₁ B₂) {t : ℝ} (ht : t₀ ≤ t) : |eq.b₂ t| ≤ B₂ :=
  ((theorem31Bounds_iff .. |>.mp hb).2.2.2.2 t ht).2.2.2.2

theorem Theorem31Bounds.A₁_pos {eq : CoupledDelayEq} {t₀ α₁ A₁ α₂ A₂ A₃ β₁ B₁ B₂ : ℝ}
    (hb : Theorem31Bounds eq t₀ α₁ A₁ α₂ A₂ A₃ β₁ B₁ B₂) : 0 < A₁ :=
  hb.α₁_pos.trans_le ((hb.a₁_ge le_rfl).trans (hb.a₁_le le_rfl))
theorem Theorem31Bounds.A₂_pos {eq : CoupledDelayEq} {t₀ α₁ A₁ α₂ A₂ A₃ β₁ B₁ B₂ : ℝ}
    (hb : Theorem31Bounds eq t₀ α₁ A₁ α₂ A₂ A₃ β₁ B₁ B₂) : 0 < A₂ :=
  hb.α₂_pos.trans_le ((hb.a₂_ge le_rfl).trans (hb.a₂_le le_rfl))
theorem Theorem31Bounds.B₁_pos {eq : CoupledDelayEq} {t₀ α₁ A₁ α₂ A₂ A₃ β₁ B₁ B₂ : ℝ}
    (hb : Theorem31Bounds eq t₀ α₁ A₁ α₂ A₂ A₃ β₁ B₁ B₂) : 0 < B₁ :=
  hb.β₁_pos.trans_le ((hb.b₁_ge le_rfl).trans (hb.b₁_le le_rfl))
theorem Theorem31Bounds.A₃_nonneg {eq : CoupledDelayEq} {t₀ α₁ A₁ α₂ A₂ A₃ β₁ B₁ B₂ : ℝ}
    (hb : Theorem31Bounds eq t₀ α₁ A₁ α₂ A₂ A₃ β₁ B₁ B₂) : 0 ≤ A₃ :=
  (abs_nonneg _).trans (hb.a₃_abs_le le_rfl)
theorem Theorem31Bounds.B₂_nonneg {eq : CoupledDelayEq} {t₀ α₁ A₁ α₂ A₂ A₃ β₁ B₁ B₂ : ℝ}
    (hb : Theorem31Bounds eq t₀ α₁ A₁ α₂ A₂ A₃ β₁ B₁ B₂) : 0 ≤ B₂ :=
  (abs_nonneg _).trans (hb.b₂_abs_le le_rfl)

theorem Theorem31Bounds.essSupOn_a₁_le {eq : CoupledDelayEq} {t₀ α₁ A₁ α₂ A₂ A₃ β₁ B₁ B₂ : ℝ}
    (hb : Theorem31Bounds eq t₀ α₁ A₁ α₂ A₂ A₃ β₁ B₁ B₂) : essSupOn (Ici t₀) eq.a₁ ≤ A₁ := by
  refine essSupOn_le_of_forall measurableSet_Ici hb.A₁_pos.le fun t ht ↦ ?_
  rw [abs_of_nonneg (hb.α₁_pos.le.trans (hb.a₁_ge ht))]
  exact hb.a₁_le ht

theorem Theorem31Bounds.essSupOn_a₂_le {eq : CoupledDelayEq} {t₀ α₁ A₁ α₂ A₂ A₃ β₁ B₁ B₂ : ℝ}
    (hb : Theorem31Bounds eq t₀ α₁ A₁ α₂ A₂ A₃ β₁ B₁ B₂) : essSupOn (Ici t₀) eq.a₂ ≤ A₂ := by
  refine essSupOn_le_of_forall measurableSet_Ici hb.A₂_pos.le fun t ht ↦ ?_
  rw [abs_of_nonneg (hb.α₂_pos.le.trans (hb.a₂_ge ht))]
  exact hb.a₂_le ht

theorem Theorem31Bounds.essSupOn_a₃_le {eq : CoupledDelayEq} {t₀ α₁ A₁ α₂ A₂ A₃ β₁ B₁ B₂ : ℝ}
    (hb : Theorem31Bounds eq t₀ α₁ A₁ α₂ A₂ A₃ β₁ B₁ B₂) : essSupOn (Ici t₀) eq.a₃ ≤ A₃ :=
  essSupOn_le_of_forall measurableSet_Ici hb.A₃_nonneg fun _ ht ↦ hb.a₃_abs_le ht

theorem Theorem31Bounds.essSupOn_b₁_le {eq : CoupledDelayEq} {t₀ α₁ A₁ α₂ A₂ A₃ β₁ B₁ B₂ : ℝ}
    (hb : Theorem31Bounds eq t₀ α₁ A₁ α₂ A₂ A₃ β₁ B₁ B₂) : essSupOn (Ici t₀) eq.b₁ ≤ B₁ := by
  refine essSupOn_le_of_forall measurableSet_Ici hb.B₁_pos.le fun t ht ↦ ?_
  rw [abs_of_nonneg (hb.β₁_pos.le.trans (hb.b₁_ge ht))]
  exact hb.b₁_le ht

theorem Theorem31Bounds.essSupOn_b₂_le {eq : CoupledDelayEq} {t₀ α₁ A₁ α₂ A₂ A₃ β₁ B₁ B₂ : ℝ}
    (hb : Theorem31Bounds eq t₀ α₁ A₁ α₂ A₂ A₃ β₁ B₁ B₂) : essSupOn (Ici t₀) eq.b₂ ≤ B₂ :=
  essSupOn_le_of_forall measurableSet_Ici hb.B₂_nonneg fun _ ht ↦ hb.b₂_abs_le ht

theorem Theorem31Bounds.essSupOn_a₁_div_a₂_le {eq : CoupledDelayEq}
    {t₀ α₁ A₁ α₂ A₂ A₃ β₁ B₁ B₂ : ℝ} (hb : Theorem31Bounds eq t₀ α₁ A₁ α₂ A₂ A₃ β₁ B₁ B₂)
    (hadm : eq.IsAdmissible) (ht₀ : 0 ≤ t₀) : essSupOn (Ici t₀) (eq.a₁ / eq.a₂) ≤ A₁ / α₂ :=
  (essSupOn_div_le_of_ae_ge_of_memLp hb.α₂_pos (hadm.memLp_a₁_Ici ht₀)
    ((ae_restrict_iff' measurableSet_Ici).mpr (Eventually.of_forall fun _ ht ↦ hb.a₂_ge ht))).trans
      (div_le_div_of_nonneg_right hb.essSupOn_a₁_le hb.α₂_pos.le)

theorem Theorem31Bounds.essSupOn_a₂_div_a₁_le {eq : CoupledDelayEq}
    {t₀ α₁ A₁ α₂ A₂ A₃ β₁ B₁ B₂ : ℝ} (hb : Theorem31Bounds eq t₀ α₁ A₁ α₂ A₂ A₃ β₁ B₁ B₂)
    (hadm : eq.IsAdmissible) (ht₀ : 0 ≤ t₀) : essSupOn (Ici t₀) (eq.a₂ / eq.a₁) ≤ A₂ / α₁ :=
  (essSupOn_div_le_of_ae_ge_of_memLp hb.α₁_pos (hadm.memLp_a₂_Ici ht₀)
    ((ae_restrict_iff' measurableSet_Ici).mpr (Eventually.of_forall fun _ ht ↦ hb.a₁_ge ht))).trans
      (div_le_div_of_nonneg_right hb.essSupOn_a₂_le hb.α₁_pos.le)

theorem Theorem31Bounds.essSupOn_a₃_div_a₁_le {eq : CoupledDelayEq}
    {t₀ α₁ A₁ α₂ A₂ A₃ β₁ B₁ B₂ : ℝ} (hb : Theorem31Bounds eq t₀ α₁ A₁ α₂ A₂ A₃ β₁ B₁ B₂)
    (hadm : eq.IsAdmissible) (ht₀ : 0 ≤ t₀) : essSupOn (Ici t₀) (eq.a₃ / eq.a₁) ≤ A₃ / α₁ :=
  (essSupOn_div_le_of_ae_ge_of_memLp hb.α₁_pos (hadm.memLp_a₃_Ici ht₀)
    ((ae_restrict_iff' measurableSet_Ici).mpr (Eventually.of_forall fun _ ht ↦ hb.a₁_ge ht))).trans
      (div_le_div_of_nonneg_right hb.essSupOn_a₃_le hb.α₁_pos.le)

theorem Theorem31Bounds.essSupOn_a₃_div_a₂_le {eq : CoupledDelayEq}
    {t₀ α₁ A₁ α₂ A₂ A₃ β₁ B₁ B₂ : ℝ} (hb : Theorem31Bounds eq t₀ α₁ A₁ α₂ A₂ A₃ β₁ B₁ B₂)
    (hadm : eq.IsAdmissible) (ht₀ : 0 ≤ t₀) : essSupOn (Ici t₀) (eq.a₃ / eq.a₂) ≤ A₃ / α₂ :=
  (essSupOn_div_le_of_ae_ge_of_memLp hb.α₂_pos (hadm.memLp_a₃_Ici ht₀)
    ((ae_restrict_iff' measurableSet_Ici).mpr (Eventually.of_forall fun _ ht ↦ hb.a₂_ge ht))).trans
      (div_le_div_of_nonneg_right hb.essSupOn_a₃_le hb.α₂_pos.le)

theorem Theorem31Bounds.essSupOn_b₂_div_b₁_le {eq : CoupledDelayEq}
    {t₀ α₁ A₁ α₂ A₂ A₃ β₁ B₁ B₂ : ℝ} (hb : Theorem31Bounds eq t₀ α₁ A₁ α₂ A₂ A₃ β₁ B₁ B₂)
    (hadm : eq.IsAdmissible) (ht₀ : 0 ≤ t₀) : essSupOn (Ici t₀) (eq.b₂ / eq.b₁) ≤ B₂ / β₁ :=
  (essSupOn_div_le_of_ae_ge_of_memLp hb.β₁_pos (hadm.memLp_b₂_Ici ht₀)
    ((ae_restrict_iff' measurableSet_Ici).mpr (Eventually.of_forall fun _ ht ↦ hb.b₁_ge ht))).trans
      (div_le_div_of_nonneg_right hb.essSupOn_b₂_le hb.β₁_pos.le)

end Theorem31BoundsAPI

end Theorem31BoundsSection

/-! ### 8. Non-Vacuity Witness -/

section NonVacuity

private noncomputable def nonvacuousCoupledDelayEq : CoupledDelayEq where
  a₁ := fun _ ↦ 2; a₂ := fun _ ↦ 1; a₃ := fun _ ↦ 1 / 4
  b₁ := fun _ ↦ 1; b₂ := fun _ ↦ 1 / 4
  h₁ := fun t ↦ t - 1 / 10; h₂ := fun t ↦ t - 1 / 10; h₃ := fun t ↦ t - 1 / 10
  g₁ := fun t ↦ t - 1 / 10; g₂ := fun t ↦ t - 1 / 10
  τ₁ := 1 / 10; τ₂ := 1 / 10; τ₃ := 1 / 10; σ₁ := 1 / 10; σ₂ := 1 / 10

/-- Joint non-vacuity witness showing that `CoupledDelayEq.IsAdmissible`, `Theorem31Bounds`, and
`Matrix.perronRoot (stabilityMatrix 0 eq) < 1` are simultaneously satisfied by a non-degenerate,
genuinely coupled delay system (`a₃ ≠ 0`, `b₂ ≠ 0`, and positive delays `τ₁, τ₂, σ₁ > 0`). -/
theorem exists_admissible_theorem31Bounds_perronRoot_lt_one :
    ∃ (eq : CoupledDelayEq) (α₁ A₁ α₂ A₂ A₃ β₁ B₁ B₂ : ℝ),
      eq.IsAdmissible ∧
      Theorem31Bounds eq 0 α₁ A₁ α₂ A₂ A₃ β₁ B₁ B₂ ∧
      Matrix.perronRoot (stabilityMatrix 0 eq) < 1 ∧
      0 < eq.τ₁ ∧ 0 < eq.τ₂ ∧ 0 < eq.σ₁ ∧
      (∀ t : ℝ, eq.a₃ t ≠ 0) ∧ (∀ t : ℝ, eq.b₂ t ≠ 0) := by
  let eq := nonvacuousCoupledDelayEq
  refine ⟨eq, 2, 2, 1, 1, 1 / 4, 1, 1, 1 / 4, ?_, ?_, ?_, ?_⟩
  · have hm : AEMeasurable (fun t : ℝ ↦ t - (1 / 10 : ℝ)) (volume.restrict (Ici 0)) :=
      (measurable_id.sub_const (1 / 10 : ℝ)).aemeasurable
    have hb : ∀ t ≥ (0 : ℝ), 0 ≤ t - (t - (1 / 10 : ℝ)) ∧ t - (t - (1 / 10 : ℝ)) ≤ 1 / 10 :=
      fun t _ ↦ ⟨by norm_num, by norm_num⟩
    exact (eq.isAdmissible_iff).mpr ⟨memLp_top_const _, memLp_top_const _, memLp_top_const _,
      memLp_top_const _, memLp_top_const _, hm, hm, hm, hm, hm, hb, hb, hb, hb, hb⟩
  · refine (theorem31Bounds_iff ..).mpr ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
    intro t _
    dsimp [eq, nonvacuousCoupledDelayEq]
    norm_num
  · have hnn : (stabilityMatrix 0 eq).IsEntrywiseNonneg :=
      stabilityMatrix_isEntrywiseNonneg (by norm_num [eq, nonvacuousCoupledDelayEq])
        (by norm_num [eq, nonvacuousCoupledDelayEq]) (by norm_num [eq, nonvacuousCoupledDelayEq])
    let w : Fin 5 → ℝ := ![1, 1, 7 / 2, 1 / 2, 1]
    refine Matrix.perronRoot_lt_of_exists_pos_mulVec_lt hnn zero_lt_one (w := w) ?_ ?_
    · intro i; fin_cases i <;> norm_num [w]
    · intro i
      have hconst_div : ∀ (p q : ℝ), ((fun _ : ℝ ↦ p) / (fun _ : ℝ ↦ q)) = fun _ ↦ p / q :=
        fun _ _ ↦ rfl
      fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, w, eq, nonvacuousCoupledDelayEq,
          hconst_div] <;>
        norm_num
  · exact ⟨by norm_num [eq, nonvacuousCoupledDelayEq],
      by norm_num [eq, nonvacuousCoupledDelayEq],
      by norm_num [eq, nonvacuousCoupledDelayEq],
      fun _ ↦ by norm_num [eq, nonvacuousCoupledDelayEq],
      fun _ ↦ by norm_num [eq, nonvacuousCoupledDelayEq]⟩

end NonVacuity

end Papers.arxiv_2206_05792

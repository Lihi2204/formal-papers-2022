module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. D. Mireles James, Francis Motta, Vincent
   Naudot, "State dependent delay maps: numerical algorithms and dynamics of projections",
   arXiv:2211.09914, https://arxiv.org/abs/2211.09914, DOI:
   https://doi.org/10.1080/10586458.2024.2337910. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Interval.Set.ProjIcc
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2211_09914.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Contraction Operators, Half-Stroboscopic Maps, and Inductive Orbits

This module formalizes Section 2's $C^n$ piece regularity remark and all of Section 3.1 of
Mireles James, Motta, and Naudot (*State dependent delay maps: numerical algorithms and dynamics
of projections*, `arXiv:2211.09914`); Section 3.2 (adding friction) is formalized in
`Papers.arxiv_2211_09914.FrictionContraction`:
1. Method-of-steps piece regularity (`methodOfStepsPiece_contDiffOn`): for smooth $F$, $\tau > 0$,
   and continuous $y_0$ on $[-\tau, 0]$, the $n$-th piece $y_n$ is $C^n$ on $[(n - 1)\tau, n\tau]$.
2. Section 3.1 (friction-free state-dependent delay contraction):
   local and global solution predicates `IsLocalStateDepDelaySol` and `IsGlobalStateDepDelaySol`
   for Eq. `\eqref{1bis}`, the integral operator $\mathbb{O}_z$ (`\eqref{oo}`, `opOFun`, `opO`),
   Proposition 1 (`\label{p1}`, `proposition_1_contraction` and explicit threshold
   `proposition_1_contraction_explicit`), the Half-Stroboscopic fixed-point map
   `halfStroboscopicO`, $C^{r+1}$ bootstrapping (`halfStroboscopicO_contDiffOn`), the inductive
   half-step history sequence `halfStepHistoryO` (`halfStepHistoryO_continuousOn`,
   `halfStepHistoryO_lipschitz`, `halfStepHistoryO_solves`), and global solutions
   `globalStateDepSol` under uniform a priori bounds (`isGlobalStateDepDelaySol_of_bounded`,
   Remark, lines 837–846).

## Source correspondence

`vn_fm_jmj_arch.tex`:
* Section `\label{sec:setup}` (line 337): `methodOfStepsPiece_contDiffOn`.
* Section `\label{sec:stateDependentCase}` (lines 674–980, Eq. `\eqref{1bis}`, `\eqref{oo}`,
  Proposition `\ref{p1}`, Half-Stroboscopic map $\Psi_\varepsilon$, inductive orbit $x_{m/2}$,
  Remark): `IsLocalStateDepDelaySol`, `IsGlobalStateDepDelaySol`, `opOFun`, `opO`,
  `proposition_1_contraction`, `proposition_1_contraction_explicit`, `halfStroboscopicO`,
  `halfStroboscopicO_contDiffOn`, `halfStepHistoryO`, `halfStepHistoryO_continuousOn`,
  `halfStepHistoryO_lipschitz`, `halfStepHistoryO_solves`, `globalStateDepSol`,
  `isGlobalStateDepDelaySol_of_bounded`.

## Formalization Notes

None for the definitions and results in this module.
-/

public section

open Filter Set Topology
open scoped NNReal

namespace Papers.arxiv_2211_09914

/-! ### Section 2: C^n regularity of method-of-steps pieces -/

private lemma contDiffOn_integral_of_contDiffOn {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) {n : ℕ}
    (hfn : ContDiffOn ℝ n f (Set.Icc a b)) :
    ContDiffOn ℝ (n + 1 : ℕ) (fun u ↦ ∫ s in a..u, f s) (Set.Icc a b) := by
  have hf : ContinuousOn f (Set.Icc a b) := hfn.continuousOn
  have hd : ∀ t ∈ Set.Icc a b,
      HasDerivWithinAt (fun u ↦ ∫ s in a..u, f s) (f t) (Set.Icc a b) t := by
    intro t ht
    let g : ℝ → ℝ := fun s ↦ f (Set.projIcc a b hab.le s)
    have hg : Continuous g := hf.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      (fun s ↦ (Set.projIcc a b hab.le s).2)
    have hhd : HasDerivAt (fun u ↦ ∫ s in a..u, g s) (g t) t :=
      (hg.integral_hasStrictDerivAt a t).hasDerivAt
    have hgt : g t = f t := by dsimp [g]; rw [Set.projIcc_of_mem hab.le ht]
    have heq : Set.EqOn (fun u ↦ ∫ s in a..u, f s) (fun u ↦ ∫ s in a..u, g s) (Set.Icc a b) := by
      intro u hu
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le hu.1] at hs
      dsimp [g]
      rw [Set.projIcc_of_mem hab.le ⟨hs.1, hs.2.trans hu.2⟩]
    exact (hgt ▸ hhd.hasDerivWithinAt).congr heq (heq ht)
  change ContDiffOn ℝ ((n : WithTop ℕ∞) + 1) _ _
  rw [contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hab)]
  refine ⟨fun t ht ↦ (hd t ht).differentiableWithinAt, fun htop ↦ ?_, ?_⟩
  · simp at htop
  · refine hfn.congr fun t ht ↦ ?_
    exact (hd t ht).derivWithin ((uniqueDiffOn_Icc hab) t ht)

/-- **Method-of-steps $C^n$ piece regularity** (Section 2, line 337): if `F : ℝ → ℝ` is smooth
(`ContDiff ℝ (⊤ : ℕ∞) F`), `τ > 0`, and `y₀` is continuous on `[-τ, 0]`, then the `n`-th piece
`methodOfStepsPiece F τ y₀ n` is `C^n` on `[(n - 1)τ, nτ]` for every `n : ℕ`. -/
theorem methodOfStepsPiece_contDiffOn (F : ℝ → ℝ) {τ : ℝ} (hτ : 0 < τ) (y₀ : ℝ → ℝ)
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hy₀ : ContinuousOn y₀ (Set.Icc (-τ) 0)) :
    ∀ n : ℕ, ContDiffOn ℝ n (methodOfStepsPiece F τ y₀ n)
      (Set.Icc (((n : ℝ) - 1) * τ) ((n : ℝ) * τ))
  | 0 => by
      simpa [methodOfStepsPiece_zero, sub_mul, contDiffOn_zero] using hy₀
  | n + 1 => by
      have ih := methodOfStepsPiece_contDiffOn F hτ y₀ hF hy₀ n
      have heq_sub : (((n + 1 : ℕ) : ℝ) - 1) * τ = (n : ℝ) * τ := by push_cast; ring
      have hstep : ((n + 1 : ℕ) : ℝ) * τ = (n : ℝ) * τ + τ := by push_cast; ring
      have hab : (n : ℝ) * τ < ((n + 1 : ℕ) : ℝ) * τ := by linarith
      have hsub : ContDiffOn ℝ n (fun s ↦ F (methodOfStepsPiece F τ y₀ n (s - τ)))
          (Set.Icc ((n : ℝ) * τ) (((n + 1 : ℕ) : ℝ) * τ)) := by
        have hFn : ContDiff ℝ n F := hF.of_le (by simp)
        have hshift : ContDiffOn ℝ n (fun s : ℝ ↦ s - τ)
            (Set.Icc ((n : ℝ) * τ) (((n + 1 : ℕ) : ℝ) * τ)) :=
          contDiffOn_id.sub contDiffOn_const
        have hmaps : Set.MapsTo (fun s : ℝ ↦ s - τ)
            (Set.Icc ((n : ℝ) * τ) (((n + 1 : ℕ) : ℝ) * τ))
            (Set.Icc (((n : ℝ) - 1) * τ) ((n : ℝ) * τ)) := by
          intro s hs
          rw [Set.mem_Icc] at hs ⊢
          rw [hstep] at hs
          exact ⟨by linarith, by linarith⟩
        exact hFn.comp_contDiffOn (ih.comp hshift hmaps)
      have hint : ContDiffOn ℝ (n + 1 : ℕ)
          (fun t ↦ methodOfStepsPiece F τ y₀ n (n * τ) +
            ∫ s in (n * τ)..t, F (methodOfStepsPiece F τ y₀ n (s - τ)))
          (Set.Icc ((n : ℝ) * τ) (((n + 1 : ℕ) : ℝ) * τ)) :=
        contDiffOn_const.add (contDiffOn_integral_of_contDiffOn hab hsub)
      rw [heq_sub]
      refine hint.congr fun t _ ↦ ?_
      exact methodOfStepsPiece_succ F τ y₀ n t

/-! ### Section 3.1: State-dependent delay solutions, operator `O_z`, and Proposition 1 -/

/-- A function `x : ℝ → ℝ` is a local solution on `[-3/2, T]` of the state-dependent delay
problem `\eqref{1bis}` (`x'(t) = τ F(x(t - 1 + ε x(t)))` on `[0, T]` with initial history `x₀` on
`[-3/2, 0]`). -/
def IsLocalStateDepDelaySol (F : ℝ → ℝ) (τ ε : ℝ) (x₀ : ℝ → ℝ) (T : ℝ)
    (x : ℝ → ℝ) : Prop :=
  ContinuousOn x (Set.Icc (-3 / 2) T) ∧
    Set.EqOn x x₀ (Set.Icc (-3 / 2) 0) ∧
    (0 < T → HasDerivWithinAt x (τ * F (x₀ (-1 + ε * x₀ 0))) (Set.Ici 0) 0) ∧
    ∀ t ∈ Set.Icc 0 T, 0 < T →
      HasDerivWithinAt x (τ * F (x (t - 1 + ε * x t))) (Set.Icc 0 T) t

/-- Unfolding of `IsLocalStateDepDelaySol`. -/
theorem isLocalStateDepDelaySol_def (F : ℝ → ℝ) (τ ε : ℝ) (x₀ : ℝ → ℝ) (T : ℝ)
    (x : ℝ → ℝ) :
    IsLocalStateDepDelaySol F τ ε x₀ T x ↔
      ContinuousOn x (Set.Icc (-3 / 2) T) ∧
        Set.EqOn x x₀ (Set.Icc (-3 / 2) 0) ∧
        (0 < T → HasDerivWithinAt x (τ * F (x₀ (-1 + ε * x₀ 0))) (Set.Ici 0) 0) ∧
        ∀ t ∈ Set.Icc 0 T, 0 < T →
          HasDerivWithinAt x (τ * F (x (t - 1 + ε * x t))) (Set.Icc 0 T) t :=
  Iff.rfl

/-- At interior times `t ∈ (0, T)`, a local solution `IsLocalStateDepDelaySol` has a full
two-sided derivative `HasDerivAt x (τ * F (x (t - 1 + ε * x t))) t`. -/
theorem hasDerivAt_of_isLocalStateDepDelaySol {F : ℝ → ℝ} {τ ε : ℝ} {x₀ : ℝ → ℝ} {T : ℝ}
    {x : ℝ → ℝ} (hx : IsLocalStateDepDelaySol F τ ε x₀ T x) {t : ℝ}
    (ht : t ∈ Set.Ioo 0 T) :
    HasDerivAt x (τ * F (x (t - 1 + ε * x t))) t :=
  ((hx.2.2.2 t ⟨ht.1.le, ht.2.le⟩ (lt_trans ht.1 ht.2))).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

/-- A function `x : ℝ → ℝ` is a global solution on `[-3/2, ∞)` of the state-dependent delay
Cauchy problem `\eqref{1bis}`. -/
def IsGlobalStateDepDelaySol (F : ℝ → ℝ) (τ ε : ℝ) (x₀ : ℝ → ℝ) (x : ℝ → ℝ) : Prop :=
  ContinuousOn x (Set.Ici (-3 / 2)) ∧
    Set.EqOn x x₀ (Set.Icc (-3 / 2) 0) ∧
    HasDerivWithinAt x (τ * F (x₀ (-1 + ε * x₀ 0))) (Set.Ici 0) 0 ∧
    ∀ t : ℝ, 0 < t → HasDerivAt x (τ * F (x (t - 1 + ε * x t))) t

/-- Unfolding of `IsGlobalStateDepDelaySol`. -/
theorem isGlobalStateDepDelaySol_def (F : ℝ → ℝ) (τ ε : ℝ) (x₀ x : ℝ → ℝ) :
    IsGlobalStateDepDelaySol F τ ε x₀ x ↔
      ContinuousOn x (Set.Ici (-3 / 2)) ∧
        Set.EqOn x x₀ (Set.Icc (-3 / 2) 0) ∧
        HasDerivWithinAt x (τ * F (x₀ (-1 + ε * x₀ 0))) (Set.Ici 0) 0 ∧
        ∀ t : ℝ, 0 < t → HasDerivAt x (τ * F (x (t - 1 + ε * x t))) t :=
  Iff.rfl

private lemma delayArg_mem_Icc {K₂ ε a b s val : ℝ} (hK₂ : 0 < K₂) (hε : |ε| ≤ 1 / (2 * K₂))
    (hs : s ∈ Set.Icc a b) (hval : |val| ≤ K₂) :
    s - 1 + ε * val ∈ Set.Icc (a - 3 / 2) (b - 1 / 2) := by
  have hprod : |ε * val| ≤ 1 / 2 := by
    rw [abs_mul]
    calc |ε| * |val| ≤ (1 / (2 * K₂)) * K₂ :=
          mul_le_mul hε hval (abs_nonneg val) (by positivity)
      _ = 1 / 2 := by field_simp [hK₂.ne']
  have habs := abs_le.mp hprod
  exact ⟨by linarith [hs.1], by linarith [hs.2]⟩

private lemma delayArg_mem_hist {K₂ ε : ℝ} (hK₂ : 0 < K₂) (hε : |ε| ≤ 1 / (2 * K₂))
    {s val : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) (1 / 2)) (hval : |val| ≤ K₂) :
    s - 1 + ε * val ∈ Set.Icc (-3 / 2 : ℝ) 0 := by
  have h := delayArg_mem_Icc hK₂ hε hs hval
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

private lemma opOFun_integrand_continuous {F : ℝ → ℝ} (hF : Continuous F) (ε : ℝ)
    (zIcc : C(Set.Icc (-3 / 2 : ℝ) 0, ℝ)) (w : C(Set.Icc (0 : ℝ) (1 / 2), ℝ)) :
    Continuous (fun s : ℝ ↦
      F (zIcc (Set.projIcc (-3 / 2) 0 (by norm_num)
        (s - 1 + ε * w (Set.projIcc 0 (1 / 2) (by norm_num) s))))) :=
  hF.comp (zIcc.continuous.comp (continuous_projIcc.comp
    ((continuous_id.sub continuous_const).add
      (continuous_const.mul (w.continuous.comp continuous_projIcc)))))

/-- The integral operator $\mathbb{O}_z$ from Eq. `\eqref{oo}` acting on `C([0, 1/2], ℝ)`:
`opOFun F hF τ ε zIcc w t = z(0) + τ * ∫_{0}^{t} F(z(s - 1 + ε w(s))) ds`, clamped to `[-3/2, 0]`
for the history evaluation and `[0, 1/2]` for `w`. -/
noncomputable def opOFun (F : ℝ → ℝ) (hF : Continuous F) (τ ε : ℝ)
    (zIcc : C(Set.Icc (-3 / 2 : ℝ) 0, ℝ)) (w : C(Set.Icc (0 : ℝ) (1 / 2), ℝ)) :
    C(Set.Icc (0 : ℝ) (1 / 2), ℝ) where
  toFun t := zIcc ⟨0, by norm_num⟩ + τ * ∫ s in (0 : ℝ)..t.1,
    F (zIcc (Set.projIcc (-3 / 2) 0 (by norm_num)
      (s - 1 + ε * w (Set.projIcc 0 (1 / 2) (by norm_num) s))))
  continuous_toFun := by
    have hg := opOFun_integrand_continuous hF ε zIcc w
    refine continuous_const.add (continuous_const.mul ?_)
    exact continuous_iff_continuousAt.mpr fun t ↦
      ((hg.integral_hasStrictDerivAt 0 t.1).hasDerivAt.continuousAt).comp
        continuous_subtype_val.continuousAt

/-- Pointwise evaluation of `opOFun`. -/
@[simp, grind =]
theorem opOFun_apply (F : ℝ → ℝ) (hF : Continuous F) (τ ε : ℝ)
    (zIcc : C(Set.Icc (-3 / 2 : ℝ) 0, ℝ)) (w : C(Set.Icc (0 : ℝ) (1 / 2), ℝ))
    (t : Set.Icc (0 : ℝ) (1 / 2)) :
    opOFun F hF τ ε zIcc w t =
      zIcc ⟨0, by norm_num⟩ + τ * ∫ s in (0 : ℝ)..t.1,
        F (zIcc (Set.projIcc (-3 / 2) 0 (by norm_num)
          (s - 1 + ε * w (Set.projIcc 0 (1 / 2) (by norm_num) s)))) := by
  rfl

/-- Unclamped derivative formula for `opOFun` on `ℝ`: the extended map
`s ↦ opOFun ... (projIcc s)` has strict derivative `τ * F(z(projIcc(t - 1 + ε w(projIcc t))))`.
-/
theorem opOFun_hasDerivAt (F : ℝ → ℝ) (hF : Continuous F) (τ ε : ℝ)
    (zIcc : C(Set.Icc (-3 / 2 : ℝ) 0, ℝ)) (w : C(Set.Icc (0 : ℝ) (1 / 2), ℝ)) (t : ℝ) :
    HasDerivAt
      (fun u : ℝ ↦ zIcc ⟨0, by norm_num⟩ + τ * ∫ s in (0 : ℝ)..u,
        F (zIcc (Set.projIcc (-3 / 2) 0 (by norm_num)
          (s - 1 + ε * w (Set.projIcc 0 (1 / 2) (by norm_num) s)))))
      (τ * F (zIcc (Set.projIcc (-3 / 2) 0 (by norm_num)
        (t - 1 + ε * w (Set.projIcc 0 (1 / 2) (by norm_num) t))))) t :=
  ((opOFun_integrand_continuous hF ε zIcc w).integral_hasStrictDerivAt 0 t).hasDerivAt.const_mul
    τ |>.const_add (zIcc ⟨0, by norm_num⟩)

private lemma opOFun_proj_hasDerivAt (F : ℝ → ℝ) (hF : Continuous F) (τ ε : ℝ)
    (zIcc : C(Set.Icc (-3 / 2 : ℝ) 0, ℝ)) (w : C(Set.Icc (0 : ℝ) (1 / 2), ℝ))
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    HasDerivAt (fun u ↦ opOFun F hF τ ε zIcc w (Set.projIcc 0 (1 / 2) (by norm_num) u))
      (τ * F (zIcc (Set.projIcc (-3 / 2) 0 (by norm_num) (t - 1 + ε * w ⟨t, ht.1.le, ht.2.le⟩))))
      t := by
  have hraw := opOFun_hasDerivAt F hF τ ε zIcc w t
  have hev : (fun u ↦ opOFun F hF τ ε zIcc w (Set.projIcc 0 (1 / 2) (by norm_num) u)) =ᶠ[𝓝 t]
      (fun u : ℝ ↦ zIcc ⟨0, by norm_num⟩ + τ * ∫ s in (0 : ℝ)..u,
        F (zIcc (Set.projIcc (-3 / 2) 0 (by norm_num)
          (s - 1 + ε * w (Set.projIcc 0 (1 / 2) (by norm_num) s))))) := by
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with u hu
    rw [opOFun_apply, Set.projIcc_of_mem (by norm_num) hu]
  have hwt : Set.projIcc 0 (1 / 2) (by norm_num) t = ⟨t, ht.1.le, ht.2.le⟩ :=
    Set.projIcc_of_mem (by norm_num) ⟨ht.1.le, ht.2.le⟩
  simpa [hwt] using hraw.congr_of_eventuallyEq hev

private lemma opOFun_mem_C0LSet {F : ℝ → ℝ} (hF : Continuous F) {τ ε M ℓ : ℝ} (hτ : 0 < τ)
    (hℓ : τ * supAbsOn M F ≤ ℓ) (zIcc : C(Set.Icc (-3 / 2 : ℝ) 0, ℝ))
    (hzM : ∀ t : Set.Icc (-3 / 2 : ℝ) 0, |zIcc t| ≤ M) (w : C(Set.Icc (0 : ℝ) (1 / 2), ℝ)) :
    opOFun F hF τ ε zIcc w ∈ C0LSet 0 (1 / 2) (by norm_num) ℓ := by
  rw [mem_C0LSet_iff]
  intro t ht
  have hd := opOFun_proj_hasDerivAt F hF τ ε zIcc w ht
  refine ⟨hd.differentiableAt, ?_⟩
  rw [hd.deriv, abs_mul, abs_of_pos hτ]
  have hbd : |F (zIcc (Set.projIcc (-3 / 2) 0 (by norm_num)
      (t - 1 + ε * w ⟨t, ht.1.le, ht.2.le⟩)))| ≤ supAbsOn M F :=
    abs_le_supAbsOn hF (hzM _)
  calc τ * |F (zIcc (Set.projIcc (-3 / 2) 0 (by norm_num)
        (t - 1 + ε * w ⟨t, ht.1.le, ht.2.le⟩)))| ≤ τ * supAbsOn M F :=
        mul_le_mul_of_nonneg_left hbd hτ.le
    _ ≤ ℓ := hℓ

private lemma opOFun_abs_le {F : ℝ → ℝ} (hF : Continuous F) {τ ε M : ℝ} (hτ : 0 < τ)
    (hM : 0 ≤ M) (zIcc : C(Set.Icc (-3 / 2 : ℝ) 0, ℝ))
    (hzM : ∀ t : Set.Icc (-3 / 2 : ℝ) 0, |zIcc t| ≤ M) (w : C(Set.Icc (0 : ℝ) (1 / 2), ℝ))
    (t : Set.Icc (0 : ℝ) (1 / 2)) :
    |opOFun F hF τ ε zIcc w t| ≤ M + τ * supAbsOn M F / 2 := by
  let g : ℝ → ℝ := fun s ↦ F (zIcc (Set.projIcc (-3 / 2) 0 (by norm_num)
    (s - 1 + ε * w (Set.projIcc 0 (1 / 2) (by norm_num) s))))
  have hcont : IntervalIntegrable (fun s ↦ |g s|) MeasureTheory.volume 0 t.1 :=
    (opOFun_integrand_continuous hF ε zIcc w).abs.intervalIntegrable 0 t.1
  have hint_bd : |∫ s in (0 : ℝ)..t.1, g s| ≤ supAbsOn M F * t.1 := by
    refine (intervalIntegral.abs_integral_le_integral_abs t.2.1).trans ?_
    have hmono := intervalIntegral.integral_mono_on t.2.1 hcont
      (intervalIntegrable_const (μ := MeasureTheory.volume)) fun s _ ↦ abs_le_supAbsOn hF (hzM _)
    simpa [smul_eq_mul, mul_comm] using hmono
  have hK0_nn : 0 ≤ supAbsOn M F := supAbsOn_nonneg hM F
  have ht_le : τ * (supAbsOn M F * t.1) ≤ τ * supAbsOn M F / 2 := by
    calc τ * (supAbsOn M F * t.1) ≤ τ * (supAbsOn M F * (1 / 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left t.2.2 hK0_nn) hτ.le
      _ = τ * supAbsOn M F / 2 := by ring
  rw [opOFun_apply]
  calc |zIcc ⟨0, by norm_num⟩ + τ * ∫ s in (0 : ℝ)..t.1, g s|
      ≤ |zIcc ⟨0, by norm_num⟩| + |τ * ∫ s in (0 : ℝ)..t.1, g s| := abs_add_le _ _
    _ ≤ M + τ * (supAbsOn M F * t.1) := by
        rw [abs_mul, abs_of_pos hτ]
        exact add_le_add (hzM _) (mul_le_mul_of_nonneg_left hint_bd hτ.le)
    _ ≤ M + τ * supAbsOn M F / 2 := add_le_add le_rfl ht_le

/-- The contraction operator $\mathbb{O}_z$ from Eq. `\eqref{oo}` acting on
$\mathbf{C}^{0,\ell}_0([0, 1/2])$ (`z(0) + τ ∫_0^t F(z(s - 1 + ε w(s))) ds`), mapping
`C0LZeroFun z₀ K₂ ℓ` into itself under `τ * supAbsOn M F ≤ ℓ`, `∀ t, |zIcc t| ≤ M`, and
`0 ≤ M` (and `|ε| ≤ 1 / (2 * K₂)` guarantees `s - 1 + ε w(s) ∈ [-3/2, 0]`). -/
noncomputable def opO (F : ℝ → ℝ) (hF : Continuous F) (τ ε : ℝ) {M ℓ : ℝ} (hτ : 0 < τ)
    (hM : 0 ≤ M) (hℓ : τ * supAbsOn M F ≤ ℓ) (zIcc : C(Set.Icc (-3 / 2 : ℝ) 0, ℝ))
    (hzM : ∀ t : Set.Icc (-3 / 2 : ℝ) 0, |zIcc t| ≤ M) :
    C0LZeroFun (zIcc ⟨0, by norm_num⟩) (M + τ * supAbsOn M F / 2) ℓ →
      C0LZeroFun (zIcc ⟨0, by norm_num⟩) (M + τ * supAbsOn M F / 2) ℓ :=
  fun w ↦
    { toContinuousMap := opOFun F hF τ ε zIcc w.toContinuousMap
      mem_C0L := opOFun_mem_C0LSet hF hτ hℓ zIcc hzM w.toContinuousMap
      map_zero' := by simp [opOFun_apply]
      abs_le' := opOFun_abs_le hF hτ hM zIcc hzM w.toContinuousMap }

/-- Pointwise evaluation of `opO`. -/
@[simp, grind =]
theorem opO_apply (F : ℝ → ℝ) (hF : Continuous F) (τ ε : ℝ) {M ℓ : ℝ} (hτ : 0 < τ)
    (hM : 0 ≤ M) (hℓ : τ * supAbsOn M F ≤ ℓ) (zIcc : C(Set.Icc (-3 / 2 : ℝ) 0, ℝ))
    (hzM : ∀ t : Set.Icc (-3 / 2 : ℝ) 0, |zIcc t| ≤ M)
    (w : C0LZeroFun (zIcc ⟨0, by norm_num⟩) (M + τ * supAbsOn M F / 2) ℓ)
    (t : Set.Icc (0 : ℝ) (1 / 2)) :
    opO F hF τ ε hτ hM hℓ zIcc hzM w t =
      zIcc ⟨0, by norm_num⟩ + τ * ∫ s in (0 : ℝ)..t.1,
        F (zIcc (Set.projIcc (-3 / 2) 0 (by norm_num)
          (s - 1 + ε * w (Set.projIcc 0 (1 / 2) (by norm_num) s)))) := by
  rfl

/-- Integral representation of `opO` without clamping on `[0, 1/2]` and `[-3/2, 0]` when
`|ε| ≤ 1 / (2 * (M + τ * supAbsOn M F / 2))`. -/
theorem opO_apply_eq_integral (F : ℝ → ℝ) (hF : Continuous F) (τ ε : ℝ) {M ℓ : ℝ} (hτ : 0 < τ)
    (hM : 0 < M) (hℓ : τ * supAbsOn M F ≤ ℓ) (zIcc : C(Set.Icc (-3 / 2 : ℝ) 0, ℝ))
    (hzM : ∀ t : Set.Icc (-3 / 2 : ℝ) 0, |zIcc t| ≤ M) {z : ℝ → ℝ}
    (hz_eq : ∀ t : Set.Icc (-3 / 2 : ℝ) 0, zIcc t = z t.1)
    (hε : |ε| ≤ 1 / (2 * (M + τ * supAbsOn M F / 2)))
    (w : C0LZeroFun (zIcc ⟨0, by norm_num⟩) (M + τ * supAbsOn M F / 2) ℓ)
    (t : Set.Icc (0 : ℝ) (1 / 2)) :
    opO F hF τ ε hτ hM.le hℓ zIcc hzM w t =
      z 0 + τ * ∫ s in (0 : ℝ)..t.1,
        F (z (s - 1 + ε * w (Set.projIcc 0 (1 / 2) (by norm_num) s))) := by
  have hK₀_nn := supAbsOn_nonneg hM.le F
  have hK₂ : 0 < M + τ * supAbsOn M F / 2 := by positivity
  rw [opO_apply, ← hz_eq ⟨0, by norm_num⟩]
  congr 2
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [Set.uIcc_of_le t.2.1] at hs
  have hs0 : s ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨hs.1, hs.2.trans t.2.2⟩
  have hproj_s : Set.projIcc 0 (1 / 2) (by norm_num) s = ⟨s, hs0⟩ :=
    Set.projIcc_of_mem (by norm_num) hs0
  have hmem : s - 1 + ε * w ⟨s, hs0⟩ ∈ Set.Icc (-3 / 2 : ℝ) 0 :=
    delayArg_mem_hist hK₂ hε hs0 (w.abs_le ⟨s, hs0⟩)
  have hproj_z :
      Set.projIcc (-3 / 2) 0 (by norm_num) (s - 1 + ε * w (Set.projIcc 0 (1 / 2) (by norm_num) s)) =
        ⟨s - 1 + ε * w ⟨s, hs0⟩, hmem⟩ := by
    rw [hproj_s, Set.projIcc_of_mem (by norm_num) hmem]
  rw [hproj_z, hz_eq, hproj_s]

/-- Interior derivative of `opO ... w` on `(0, 1/2)` (extended by projection outside `[0, 1/2]`). -/
theorem hasDerivAt_opO (F : ℝ → ℝ) (hF : Continuous F) (τ ε : ℝ) {M ℓ : ℝ} (hτ : 0 < τ)
    (hM : 0 ≤ M) (hℓ : τ * supAbsOn M F ≤ ℓ) (zIcc : C(Set.Icc (-3 / 2 : ℝ) 0, ℝ))
    (hzM : ∀ t : Set.Icc (-3 / 2 : ℝ) 0, |zIcc t| ≤ M)
    (w : C0LZeroFun (zIcc ⟨0, by norm_num⟩) (M + τ * supAbsOn M F / 2) ℓ)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    HasDerivAt
      (fun u ↦ opO F hF τ ε hτ hM hℓ zIcc hzM w (Set.projIcc 0 (1 / 2) (by norm_num) u))
      (τ * F (zIcc (Set.projIcc (-3 / 2) 0 (by norm_num) (t - 1 + ε * w ⟨t, ht.1.le, ht.2.le⟩))))
      t :=
  opOFun_proj_hasDerivAt F hF τ ε zIcc w.toContinuousMap ht

private lemma abs_F_sub_F_le {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F) {M : ℝ}
    {ξ₁ ξ₂ : ℝ} (hξ₁ : |ξ₁| ≤ M) (hξ₂ : |ξ₂| ≤ M) :
    |F ξ₁ - F ξ₂| ≤ supAbsOn M (deriv F) * |ξ₁ - ξ₂| := by
  have hdiff : ∀ ξ ∈ Set.Icc (-M) M, DifferentiableAt ℝ F ξ := fun ξ _ ↦
    (hF.differentiable (by norm_num)) ξ
  have hbd : ∀ ξ ∈ Set.Icc (-M) M, ‖deriv F ξ‖ ≤ supAbsOn M (deriv F) := fun ξ hξ ↦ by
    rw [Real.norm_eq_abs]
    exact abs_le_supAbsOn hF.continuous_deriv_one (abs_le.mpr hξ)
  have hmv := (convex_Icc (-M) M).norm_image_sub_le_of_norm_deriv_le hdiff hbd
    (abs_le.mp hξ₂) (abs_le.mp hξ₁)
  simpa [Real.norm_eq_abs] using hmv

private lemma eps_le_inv_two_K2 {F : ℝ → ℝ} {τ ε M ℓ : ℝ}
    (hε : |ε| ≤ if τ * ℓ * supAbsOn M (deriv F) = 0 then
        1 / (2 * (M + τ * supAbsOn M F / 2))
      else min (1 / (2 * (M + τ * supAbsOn M F / 2)))
        (1 / (τ * ℓ * supAbsOn M (deriv F)))) :
    |ε| ≤ 1 / (2 * (M + τ * supAbsOn M F / 2)) := by
  split_ifs at hε
  · exact hε
  · exact hε.trans (min_le_left _ _)

private lemma opO_dist_le_of_lipschitz (F : ℝ → ℝ) (hF : ContDiff ℝ 1 F) (τ ε : ℝ) {M ℓ : ℝ}
    (hτ : 0 < τ) (hM : 0 < M) (hℓ : τ * supAbsOn M F ≤ ℓ)
    (zIcc : C(Set.Icc (-3 / 2 : ℝ) 0, ℝ))
    (hzLip : ∀ u v : Set.Icc (-3 / 2 : ℝ) 0, |zIcc u - zIcc v| ≤ ℓ * |u.1 - v.1|)
    (hzM : ∀ t : Set.Icc (-3 / 2 : ℝ) 0, |zIcc t| ≤ M)
    (hε₁ : |ε| ≤ 1 / (2 * (M + τ * supAbsOn M F / 2)))
    (w₁ w₂ : C0LZeroFun (zIcc ⟨0, by norm_num⟩) (M + τ * supAbsOn M F / 2) ℓ) :
    dist (opO F hF.continuous τ ε hτ hM.le hℓ zIcc hzM w₁)
        (opO F hF.continuous τ ε hτ hM.le hℓ zIcc hzM w₂) ≤
      (|ε| * τ * ℓ * supAbsOn M (deriv F) / 2) * dist w₁ w₂ := by
  have hK₀_nn : 0 ≤ supAbsOn M F := supAbsOn_nonneg hM.le F
  have hK₂ : 0 < M + τ * supAbsOn M F / 2 := by positivity
  have hK₁_nn : 0 ≤ supAbsOn M (deriv F) := supAbsOn_nonneg hM.le (deriv F)
  have hℓ_nn : 0 ≤ ℓ := le_trans (mul_nonneg hτ.le hK₀_nn) hℓ
  refine (C0LZeroFun.dist_le_iff _ _).mpr fun t ht ↦ ?_
  rw [C0LZeroFun.deriv_sub _ _ ht]
  have hd₁ := hasDerivAt_opO F hF.continuous τ ε hτ hM.le hℓ zIcc hzM w₁ ht
  have hd₂ := hasDerivAt_opO F hF.continuous τ ε hτ hM.le hℓ zIcc hzM w₂ ht
  rw [hd₁.deriv, hd₂.deriv, ← mul_sub, abs_mul, abs_of_pos hτ]
  let tIcc : Set.Icc (0 : ℝ) (1 / 2) := ⟨t, ht.1.le, ht.2.le⟩
  have hm₁ : t - 1 + ε * w₁ tIcc ∈ Set.Icc (-3 / 2 : ℝ) 0 :=
    delayArg_mem_hist hK₂ hε₁ tIcc.2 (w₁.abs_le tIcc)
  have hm₂ : t - 1 + ε * w₂ tIcc ∈ Set.Icc (-3 / 2 : ℝ) 0 :=
    delayArg_mem_hist hK₂ hε₁ tIcc.2 (w₂.abs_le tIcc)
  let p₁ : Set.Icc (-3 / 2 : ℝ) 0 := ⟨t - 1 + ε * w₁ tIcc, hm₁⟩
  let p₂ : Set.Icc (-3 / 2 : ℝ) 0 := ⟨t - 1 + ε * w₂ tIcc, hm₂⟩
  have hp₁ : Set.projIcc (-3 / 2) 0 (by norm_num) (t - 1 + ε * w₁ tIcc) = p₁ :=
    Set.projIcc_of_mem (by norm_num) hm₁
  have hp₂ : Set.projIcc (-3 / 2) 0 (by norm_num) (t - 1 + ε * w₂ tIcc) = p₂ :=
    Set.projIcc_of_mem (by norm_num) hm₂
  rw [hp₁, hp₂]
  have hF_lip := abs_F_sub_F_le hF (hzM p₁) (hzM p₂)
  have hz_lip := hzLip p₁ p₂
  have hp_diff : |p₁.1 - p₂.1| = |ε| * |w₁ tIcc - w₂ tIcc| := by
    have hsub : p₁.1 - p₂.1 = ε * (w₁ tIcc - w₂ tIcc) := by dsimp [p₁, p₂]; ring
    rw [hsub, abs_mul]
  have hw_diff : |w₁ tIcc - w₂ tIcc| ≤ (1 / 2 : ℝ) * dist w₁ w₂ :=
    C0LZeroFun.abs_sub_le_half_dist w₁ w₂ tIcc
  calc τ * |F (zIcc p₁) - F (zIcc p₂)|
      ≤ τ * (supAbsOn M (deriv F) * |zIcc p₁ - zIcc p₂|) :=
        mul_le_mul_of_nonneg_left hF_lip hτ.le
    _ ≤ τ * (supAbsOn M (deriv F) * (ℓ * |p₁.1 - p₂.1|)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz_lip hK₁_nn) hτ.le
    _ = τ * supAbsOn M (deriv F) * ℓ * (|ε| * |w₁ tIcc - w₂ tIcc|) := by rw [hp_diff]; ring
    _ ≤ τ * supAbsOn M (deriv F) * ℓ * (|ε| * ((1 / 2 : ℝ) * dist w₁ w₂)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw_diff (abs_nonneg _)) ?_
        positivity
    _ = (|ε| * τ * ℓ * supAbsOn M (deriv F) / 2) * dist w₁ w₂ := by ring

private lemma opO_contracting_of_lipschitz (F : ℝ → ℝ) (hF : ContDiff ℝ 1 F) {τ ε M ℓ : ℝ}
    (hτ : 0 < τ) (hM : 1 < M) (hℓ : τ * supAbsOn M F ≤ ℓ)
    (zIcc : C(Set.Icc (-3 / 2 : ℝ) 0, ℝ))
    (hzLip : ∀ u v : Set.Icc (-3 / 2 : ℝ) 0, |zIcc u - zIcc v| ≤ ℓ * |u.1 - v.1|)
    (hzM : ∀ t : Set.Icc (-3 / 2 : ℝ) 0, |zIcc t| ≤ M)
    (hε : |ε| ≤ if τ * ℓ * supAbsOn M (deriv F) = 0 then
        1 / (2 * (M + τ * supAbsOn M F / 2))
      else min (1 / (2 * (M + τ * supAbsOn M F / 2))) (1 / (τ * ℓ * supAbsOn M (deriv F)))) :
    ContractingWith (1 / 2 : ℝ≥0) (opO F hF.continuous τ ε hτ (by linarith) hℓ zIcc hzM) := by
  set K₀ := supAbsOn M F
  set K₁ := supAbsOn M (deriv F)
  set K₂ := M + τ * K₀ / 2
  have hM0 : 0 < M := by linarith
  have hK₀_nn : 0 ≤ K₀ := supAbsOn_nonneg hM0.le F
  have hK₁_nn : 0 ≤ K₁ := supAbsOn_nonneg hM0.le (deriv F)
  have hℓ_nn : 0 ≤ ℓ := le_trans (mul_nonneg hτ.le hK₀_nn) hℓ
  have hε₁ : |ε| ≤ 1 / (2 * K₂) := eps_le_inv_two_K2 hε
  have hfac : |ε| * τ * ℓ * K₁ / 2 ≤ 1 / 2 := by
    split_ifs at hε with hzero
    · calc |ε| * τ * ℓ * K₁ / 2 = |ε| * (τ * ℓ * K₁) / 2 := by ring
        _ = 0 := by rw [hzero]; ring
        _ ≤ 1 / 2 := by norm_num
    · have hprod_pos : 0 < τ * ℓ * K₁ := lt_of_le_of_ne (by positivity) (Ne.symm hzero)
      have hε₂ : |ε| ≤ 1 / (τ * ℓ * K₁) := hε.trans (min_le_right _ _)
      calc |ε| * τ * ℓ * K₁ / 2 = (|ε| * (τ * ℓ * K₁)) / 2 := by ring
        _ ≤ ((1 / (τ * ℓ * K₁)) * (τ * ℓ * K₁)) / 2 := by
            have := mul_le_mul_of_nonneg_right hε₂ hprod_pos.le
            linarith
        _ = 1 / 2 := by rw [one_div_mul_cancel hprod_pos.ne']
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_⟩
  have hdist := opO_dist_le_of_lipschitz F hF τ ε hτ hM0 hℓ zIcc hzLip hzM hε₁ w₁ w₂
  have hle : (|ε| * τ * ℓ * K₁ / 2) * dist w₁ w₂ ≤ ((1 / 2 : ℝ≥0) : ℝ) * dist w₁ w₂ := by
    simpa using mul_le_mul_of_nonneg_right hfac dist_nonneg
  exact hdist.trans hle

/-- Explicit threshold version of **Proposition 1**: for `F` of class `C^1`, `τ > 0`,
`M > 1`, `ℓ ≥ τ K₀`, and `zIcc ∈ C0LSet (-3/2) 0 _ ℓ` with `|zIcc| ≤ M`, whenever `|ε| ≤ ε₀` with
`ε₀ = if τ * ℓ * K₁ = 0 then 1 / (2 * K₂) else min (1 / (2 * K₂)) (1 / (τ * ℓ * K₁))`,
the operator `opO` is a `1 / 2`-contraction on `C0LZeroFun (zIcc ⟨0, _⟩) K₂ ℓ`. -/
theorem proposition_1_contraction_explicit (F : ℝ → ℝ) (hF : ContDiff ℝ 1 F) {τ M ℓ : ℝ}
    (hτ : 0 < τ) (hM : 1 < M) (hℓ : τ * supAbsOn M F ≤ ℓ)
    (zIcc : C(Set.Icc (-3 / 2 : ℝ) 0, ℝ))
    (hzL : zIcc ∈ C0LSet (-3 / 2) 0 (by norm_num) ℓ)
    (hzM : ∀ t : Set.Icc (-3 / 2 : ℝ) 0, |zIcc t| ≤ M) :
    let K₀ := supAbsOn M F
    let K₁ := supAbsOn M (deriv F)
    let K₂ := M + τ * K₀ / 2
    let ε₀ := if τ * ℓ * K₁ = 0 then 1 / (2 * K₂) else min (1 / (2 * K₂)) (1 / (τ * ℓ * K₁))
    0 < ε₀ ∧ ∀ (ε : ℝ), |ε| ≤ ε₀ →
      ContractingWith (1 / 2 : ℝ≥0) (opO F hF.continuous τ ε hτ (by linarith) hℓ zIcc hzM) := by
  intro K₀ K₁ K₂ ε₀
  have hM0 : 0 < M := by linarith
  have hK₀_nn : 0 ≤ K₀ := supAbsOn_nonneg hM0.le F
  have hK₁_nn : 0 ≤ K₁ := supAbsOn_nonneg hM0.le (deriv F)
  have hℓ_nn : 0 ≤ ℓ := le_trans (mul_nonneg hτ.le hK₀_nn) hℓ
  have hK₂_pos : 0 < K₂ := by dsimp [K₂]; positivity
  have hε₀_pos : 0 < ε₀ := by
    dsimp [ε₀]
    split_ifs with hzero
    · positivity
    · have hprod_pos : 0 < τ * ℓ * K₁ := lt_of_le_of_ne (by positivity) (Ne.symm hzero)
      exact lt_min (by positivity) (by positivity)
  exact ⟨hε₀_pos, fun ε hε ↦
    opO_contracting_of_lipschitz F hF hτ hM hℓ zIcc (lipschitz_of_mem_C0LSet hzL) hzM hε⟩

/-- **Proposition 1**: there exists `ε₀ > 0` such that for every `|ε| ≤ ε₀`,
`opO` is a contraction with constant `1 / 2` on
`C0LZeroFun (zIcc ⟨0, _⟩) (M + τ * supAbsOn M F / 2) ℓ`. -/
theorem proposition_1_contraction (F : ℝ → ℝ) (hF : ContDiff ℝ 1 F) {τ M ℓ : ℝ}
    (hτ : 0 < τ) (hM : 1 < M) (hℓ : τ * supAbsOn M F ≤ ℓ)
    (zIcc : C(Set.Icc (-3 / 2 : ℝ) 0, ℝ))
    (hzL : zIcc ∈ C0LSet (-3 / 2) 0 (by norm_num) ℓ)
    (hzM : ∀ t : Set.Icc (-3 / 2 : ℝ) 0, |zIcc t| ≤ M) :
    ∃ ε₀ > 0, ∀ ε : ℝ, |ε| ≤ ε₀ →
      ContractingWith (1 / 2 : ℝ≥0)
        (opO F hF.continuous τ ε hτ (by linarith) hℓ zIcc hzM) ∧
      ∀ w₁ w₂ : C0LZeroFun (zIcc ⟨0, by norm_num⟩) (M + τ * supAbsOn M F / 2) ℓ,
        dist (opO F hF.continuous τ ε hτ (by linarith) hℓ zIcc hzM w₁)
          (opO F hF.continuous τ ε hτ (by linarith) hℓ zIcc hzM w₂) ≤
            (1 / 2 : ℝ) * dist w₁ w₂ := by
  have hprop := proposition_1_contraction_explicit F hF hτ hM hℓ zIcc hzL hzM
  refine ⟨_, hprop.1, fun ε hε ↦ ⟨hprop.2 ε hε, fun w₁ w₂ ↦ ?_⟩⟩
  simpa using (hprop.2 ε hε).dist_le_mul w₁ w₂

private noncomputable def constC0LZeroFun {τ M ℓ : ℝ} (hτ : 0 < τ) (hM : 0 ≤ M)
    (hℓ : 0 ≤ ℓ) (F : ℝ → ℝ) (zIcc : C(Set.Icc (-3 / 2 : ℝ) 0, ℝ))
    (hzM : ∀ t : Set.Icc (-3 / 2 : ℝ) 0, |zIcc t| ≤ M) :
    C0LZeroFun (zIcc ⟨0, by norm_num⟩) (M + τ * supAbsOn M F / 2) ℓ :=
  { toContinuousMap := ContinuousMap.const (Set.Icc (0 : ℝ) (1 / 2)) (zIcc ⟨0, by norm_num⟩)
    mem_C0L := const_mem_C0LSet (by norm_num) hℓ _
    map_zero' := rfl
    abs_le' := fun _ ↦ by
      simp only [ContinuousMap.const_apply]
      have hK₀ := supAbsOn_nonneg hM F
      have h0 := hzM ⟨0, by norm_num⟩
      nlinarith }

/-- The **Half-Stroboscopic map** $\Psi_\varepsilon(z) \in \mathbf{C}^{0,\ell}_0([0, 1/2])$ obtained
as the unique Banach fixed point of `opO` under `ContractingWith`. -/
noncomputable def halfStroboscopicO (F : ℝ → ℝ) (hF : ContDiff ℝ 1 F) {τ ε M ℓ : ℝ}
    (hτ : 0 < τ) (hM : 1 < M) (hℓ : τ * supAbsOn M F ≤ ℓ)
    (zIcc : C(Set.Icc (-3 / 2 : ℝ) 0, ℝ))
    (hzM : ∀ t : Set.Icc (-3 / 2 : ℝ) 0, |zIcc t| ≤ M)
    (hc : ContractingWith (1 / 2 : ℝ≥0)
      (opO F hF.continuous τ ε hτ (by linarith) hℓ zIcc hzM)) :
    C0LZeroFun (zIcc ⟨0, by norm_num⟩) (M + τ * supAbsOn M F / 2) ℓ :=
  let : Nonempty (C0LZeroFun (zIcc ⟨0, by norm_num⟩) (M + τ * supAbsOn M F / 2) ℓ) :=
    ⟨constC0LZeroFun hτ (by linarith)
      (le_trans (mul_nonneg hτ.le (supAbsOn_nonneg (by linarith) F)) hℓ) F zIcc hzM⟩
  hc.fixedPoint _

/-- Fixed-point equation `opO ... (halfStroboscopicO ...) = halfStroboscopicO ...`. -/
@[simp]
theorem halfStroboscopicO_fixed (F : ℝ → ℝ) (hF : ContDiff ℝ 1 F) {τ ε M ℓ : ℝ}
    (hτ : 0 < τ) (hM : 1 < M) (hℓ : τ * supAbsOn M F ≤ ℓ)
    (zIcc : C(Set.Icc (-3 / 2 : ℝ) 0, ℝ))
    (hzM : ∀ t : Set.Icc (-3 / 2 : ℝ) 0, |zIcc t| ≤ M)
    (hc : ContractingWith (1 / 2 : ℝ≥0)
      (opO F hF.continuous τ ε hτ (by linarith) hℓ zIcc hzM)) :
    opO F hF.continuous τ ε hτ (by linarith) hℓ zIcc hzM
        (halfStroboscopicO F hF hτ hM hℓ zIcc hzM hc) =
      halfStroboscopicO F hF hτ hM hℓ zIcc hzM hc :=
  let : Nonempty (C0LZeroFun (zIcc ⟨0, by norm_num⟩) (M + τ * supAbsOn M F / 2) ℓ) :=
    ⟨constC0LZeroFun hτ (by linarith)
      (le_trans (mul_nonneg hτ.le (supAbsOn_nonneg (by linarith) F)) hℓ) F zIcc hzM⟩
  hc.fixedPoint_isFixedPt

/-- Pointwise fixed-point integral equation satisfied by `halfStroboscopicO`. -/
theorem halfStroboscopicO_apply (F : ℝ → ℝ) (hF : ContDiff ℝ 1 F) {τ ε M ℓ : ℝ}
    (hτ : 0 < τ) (hM : 1 < M) (hℓ : τ * supAbsOn M F ≤ ℓ)
    (zIcc : C(Set.Icc (-3 / 2 : ℝ) 0, ℝ))
    (hzM : ∀ t : Set.Icc (-3 / 2 : ℝ) 0, |zIcc t| ≤ M)
    (hc : ContractingWith (1 / 2 : ℝ≥0)
      (opO F hF.continuous τ ε hτ (by linarith) hℓ zIcc hzM))
    (t : Set.Icc (0 : ℝ) (1 / 2)) :
    halfStroboscopicO F hF hτ hM hℓ zIcc hzM hc t =
      zIcc ⟨0, by norm_num⟩ + τ * ∫ s in (0 : ℝ)..t.1,
        F (zIcc (Set.projIcc (-3 / 2) 0 (by norm_num)
          (s - 1 + ε * halfStroboscopicO F hF hτ hM hℓ zIcc hzM hc
            (Set.projIcc 0 (1 / 2) (by norm_num) s)))) := by
  have hfx := congrArg (fun f ↦ f t) (halfStroboscopicO_fixed F hF hτ hM hℓ zIcc hzM hc)
  exact hfx.symm

/-- Uniqueness of the fixed point `halfStroboscopicO`. -/
theorem halfStroboscopicO_unique (F : ℝ → ℝ) (hF : ContDiff ℝ 1 F) {τ ε M ℓ : ℝ}
    (hτ : 0 < τ) (hM : 1 < M) (hℓ : τ * supAbsOn M F ≤ ℓ)
    (zIcc : C(Set.Icc (-3 / 2 : ℝ) 0, ℝ))
    (hzM : ∀ t : Set.Icc (-3 / 2 : ℝ) 0, |zIcc t| ≤ M)
    (hc : ContractingWith (1 / 2 : ℝ≥0)
      (opO F hF.continuous τ ε hτ (by linarith) hℓ zIcc hzM))
    {w : C0LZeroFun (zIcc ⟨0, by norm_num⟩) (M + τ * supAbsOn M F / 2) ℓ}
    (hw : opO F hF.continuous τ ε hτ (by linarith) hℓ zIcc hzM w = w) :
    w = halfStroboscopicO F hF hτ hM hℓ zIcc hzM hc :=
  let : Nonempty (C0LZeroFun (zIcc ⟨0, by norm_num⟩) (M + τ * supAbsOn M F / 2) ℓ) :=
    ⟨constC0LZeroFun hτ (by linarith)
      (le_trans (mul_nonneg hτ.le (supAbsOn_nonneg (by linarith) F)) hℓ) F zIcc hzM⟩
  hc.fixedPoint_unique hw

/-- Differential equation satisfied by `halfStroboscopicO` on `(0, 1/2)`. -/
theorem halfStroboscopicO_hasDerivAt (F : ℝ → ℝ) (hF : ContDiff ℝ 1 F) {τ ε M ℓ : ℝ}
    (hτ : 0 < τ) (hM : 1 < M) (hℓ : τ * supAbsOn M F ≤ ℓ)
    (zIcc : C(Set.Icc (-3 / 2 : ℝ) 0, ℝ))
    (hzM : ∀ t : Set.Icc (-3 / 2 : ℝ) 0, |zIcc t| ≤ M)
    (hc : ContractingWith (1 / 2 : ℝ≥0)
      (opO F hF.continuous τ ε hτ (by linarith) hℓ zIcc hzM))
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    HasDerivAt
      (fun u ↦ halfStroboscopicO F hF hτ hM hℓ zIcc hzM hc
        (Set.projIcc 0 (1 / 2) (by norm_num) u))
      (τ * F (zIcc (Set.projIcc (-3 / 2) 0 (by norm_num)
        (t - 1 + ε * halfStroboscopicO F hF hτ hM hℓ zIcc hzM hc ⟨t, ht.1.le, ht.2.le⟩))))
      t := by
  have hd := hasDerivAt_opO F hF.continuous τ ε hτ (by linarith) hℓ zIcc hzM
    (halfStroboscopicO F hF hτ hM hℓ zIcc hzM hc) ht
  have hfn :
      (fun u ↦ opO F hF.continuous τ ε hτ (by linarith) hℓ zIcc hzM
        (halfStroboscopicO F hF hτ hM hℓ zIcc hzM hc) (Set.projIcc 0 (1 / 2) (by norm_num) u)) =
      (fun u ↦ halfStroboscopicO F hF hτ hM hℓ zIcc hzM hc
        (Set.projIcc 0 (1 / 2) (by norm_num) u)) := by
    ext u
    exact congrArg (fun f ↦ f (Set.projIcc 0 (1 / 2) (by norm_num) u))
      (halfStroboscopicO_fixed F hF hτ hM hℓ zIcc hzM hc)
  rwa [hfn] at hd

/-- Boundary-inclusive `HasDerivWithinAt` on `[0, 1/2]` for `halfStroboscopicO`. -/
theorem halfStroboscopicO_hasDerivWithinAt (F : ℝ → ℝ) (hF : ContDiff ℝ 1 F) {τ ε M ℓ : ℝ}
    (hτ : 0 < τ) (hM : 1 < M) (hℓ : τ * supAbsOn M F ≤ ℓ)
    (zIcc : C(Set.Icc (-3 / 2 : ℝ) 0, ℝ))
    (hzM : ∀ t : Set.Icc (-3 / 2 : ℝ) 0, |zIcc t| ≤ M)
    (hc : ContractingWith (1 / 2 : ℝ≥0)
      (opO F hF.continuous τ ε hτ (by linarith) hℓ zIcc hzM))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    HasDerivWithinAt
      (fun u ↦ halfStroboscopicO F hF hτ hM hℓ zIcc hzM hc
        (Set.projIcc 0 (1 / 2) (by norm_num) u))
      (τ * F (zIcc (Set.projIcc (-3 / 2) 0 (by norm_num)
        (t - 1 + ε * halfStroboscopicO F hF hτ hM hℓ zIcc hzM hc ⟨t, ht⟩))))
      (Set.Icc (0 : ℝ) (1 / 2)) t := by
  let ψ := halfStroboscopicO F hF hτ hM hℓ zIcc hzM hc
  have hraw := opOFun_hasDerivAt F hF.continuous τ ε zIcc ψ.toContinuousMap t
  have heq : Set.EqOn (fun u ↦ ψ (Set.projIcc 0 (1 / 2) (by norm_num) u))
      (fun u : ℝ ↦ zIcc ⟨0, by norm_num⟩ + τ * ∫ s in (0 : ℝ)..u,
        F (zIcc (Set.projIcc (-3 / 2) 0 (by norm_num)
          (s - 1 + ε * ψ.toContinuousMap (Set.projIcc 0 (1 / 2) (by norm_num) s)))))
      (Set.Icc (0 : ℝ) (1 / 2)) := by
    intro u hu
    have h1 := halfStroboscopicO_apply F hF hτ hM hℓ zIcc hzM hc ⟨u, hu⟩
    have hproj : Set.projIcc 0 (1 / 2) (by norm_num) u = ⟨u, hu⟩ :=
      Set.projIcc_of_mem (by norm_num) hu
    change ψ (Set.projIcc 0 (1 / 2) (by norm_num) u) = _
    rw [hproj]
    exact h1
  have hwt : Set.projIcc 0 (1 / 2) (by norm_num) t = ⟨t, ht⟩ :=
    Set.projIcc_of_mem (by norm_num) ht
  simpa [ψ, hwt] using (hraw.hasDerivWithinAt (s := Set.Icc (0 : ℝ) (1 / 2))).congr heq (heq ht)

/-- **$C^{r+1}$ regularity of the Half-Stroboscopic map** (Section 3.1, lines 762–767): if `F` is
`C^r` (with `1 ≤ r`), `zIcc` is `C^r` on `(-3/2, 0)` (or on `[-3/2, 0]`), and `|ε| ≤ 1 / (2 * K₂)`
keeps `s - 1 + ε Ψ_ε(z)(s)` inside `(-3/2, 0)` (for instance when `|ε| < 1 / (2 * K₂)` or for
`s ∈ (0, 1/2)` whenever `|ε| ≤ 1 / (2 * K₂)`), then `Ψ_ε(z)` is `C^{r+1}` on `(0, 1/2)`.
Note: at `s ∈ (0, 1/2)` with `|ε| ≤ 1 / (2 * K₂)`, `s - 1 + ε Ψ_ε(z)(s) ∈ (-3/2, 0)` strictly! -/
theorem halfStroboscopicO_contDiffOn (F : ℝ → ℝ) (r : ℕ) (hr : 1 ≤ r) (hFr : ContDiff ℝ r F)
    {τ ε M ℓ : ℝ} (hτ : 0 < τ) (hM : 1 < M) (hℓ : τ * supAbsOn M F ≤ ℓ)
    (zIcc : C(Set.Icc (-3 / 2 : ℝ) 0, ℝ))
    (hzM : ∀ t : Set.Icc (-3 / 2 : ℝ) 0, |zIcc t| ≤ M)
    (hzr : ContDiffOn ℝ r (fun s ↦ zIcc (Set.projIcc (-3 / 2) 0 (by norm_num) s))
      (Set.Ioo (-3 / 2) 0))
    (hc : ContractingWith (1 / 2 : ℝ≥0)
      (opO F (hFr.of_le (by exact_mod_cast hr) : ContDiff ℝ 1 F).continuous
        τ ε hτ (by linarith) hℓ zIcc hzM))
    (hε : |ε| ≤ 1 / (2 * (M + τ * supAbsOn M F / 2))) :
    ContDiffOn ℝ (r + 1 : ℕ)
      (fun t ↦ halfStroboscopicO F (hFr.of_le (by exact_mod_cast hr)) hτ hM hℓ zIcc hzM hc
        (Set.projIcc 0 (1 / 2) (by norm_num) t))
      (Set.Ioo (0 : ℝ) (1 / 2)) := by
  have hF1 : ContDiff ℝ 1 F := hFr.of_le (by exact_mod_cast hr)
  let ψ : ℝ → ℝ := fun t ↦ halfStroboscopicO F hF1 hτ hM hℓ zIcc hzM hc
    (Set.projIcc 0 (1 / 2) (by norm_num) t)
  have hK₀_nn := supAbsOn_nonneg (by linarith : 0 ≤ M) F
  have hK₂ : 0 < M + τ * supAbsOn M F / 2 := by positivity
  have harg_maps : Set.MapsTo
      (fun t : ℝ ↦ t - 1 + ε * ψ t) (Set.Ioo (0 : ℝ) (1 / 2)) (Set.Ioo (-3 / 2) 0) := by
    intro t ht
    have htIcc : t ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨ht.1.le, ht.2.le⟩
    have hproj : Set.projIcc 0 (1 / 2) (by norm_num) t = ⟨t, htIcc⟩ :=
      Set.projIcc_of_mem (by norm_num) htIcc
    have hbd : |ψ t| ≤ M + τ * supAbsOn M F / 2 := by
      dsimp [ψ]; rw [hproj]
      exact (halfStroboscopicO F hF1 hτ hM hℓ zIcc hzM hc).abs_le ⟨t, htIcc⟩
    have hprod : |ε * ψ t| ≤ 1 / 2 := by
      rw [abs_mul]
      calc |ε| * |ψ t| ≤ (1 / (2 * (M + τ * supAbsOn M F / 2))) * (M + τ * supAbsOn M F / 2) :=
            mul_le_mul hε hbd (abs_nonneg _) (by positivity)
        _ = 1 / 2 := by field_simp [hK₂.ne']
    have habs := abs_le.mp hprod
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hderiv_eq : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2),
      deriv ψ t = τ * F (zIcc (Set.projIcc (-3 / 2) 0 (by norm_num) (t - 1 + ε * ψ t))) := by
    intro t ht
    have hproj : Set.projIcc 0 (1 / 2) (by norm_num) t = ⟨t, ht.1.le, ht.2.le⟩ :=
      Set.projIcc_of_mem (by norm_num) ⟨ht.1.le, ht.2.le⟩
    have hd := halfStroboscopicO_hasDerivAt F hF1 hτ hM hℓ zIcc hzM hc ht
    simpa [ψ, hproj] using hd.deriv
  have hdiff_ψ : DifferentiableOn ℝ ψ (Set.Ioo (0 : ℝ) (1 / 2)) := fun t ht ↦
    (halfStroboscopicO_hasDerivAt F hF1 hτ hM hℓ zIcc hzM
      hc ht).differentiableAt.differentiableWithinAt
  have hcont_ψ : ContDiffOn ℝ 0 ψ (Set.Ioo (0 : ℝ) (1 / 2)) := by
    rw [contDiffOn_zero]
    exact ((halfStroboscopicO F hF1 hτ hM hℓ zIcc hzM hc).toContinuousMap.continuous.comp
      continuous_projIcc).continuousOn
  have hboot : ∀ k : ℕ, k ≤ r + 1 → ContDiffOn ℝ k ψ (Set.Ioo (0 : ℝ) (1 / 2)) := by
    intro k hk
    induction k with
    | zero => exact hcont_ψ
    | succ k ih =>
        have hkr : k ≤ r := Nat.le_of_succ_le_succ hk
        have ihk := ih (Nat.le_succ_of_le hkr)
        have hFk : ContDiff ℝ k F := hFr.of_le (by exact_mod_cast hkr)
        have hzk : ContDiffOn ℝ k (fun s ↦ zIcc (Set.projIcc (-3 / 2) 0 (by norm_num) s))
            (Set.Ioo (-3 / 2) 0) :=
          hzr.of_le (by exact_mod_cast hkr)
        have harg_cd : ContDiffOn ℝ k (fun t : ℝ ↦ t - 1 + ε * ψ t) (Set.Ioo (0 : ℝ) (1 / 2)) :=
          (contDiffOn_id.sub contDiffOn_const).add (contDiffOn_const.mul ihk)
        have hcomp_cd : ContDiffOn ℝ k
            (fun t : ℝ ↦ τ * F (zIcc (Set.projIcc (-3 / 2) 0 (by norm_num) (t - 1 + ε * ψ t))))
            (Set.Ioo (0 : ℝ) (1 / 2)) :=
          contDiffOn_const.mul (hFk.comp_contDiffOn (hzk.comp harg_cd harg_maps))
        change ContDiffOn ℝ ((k : WithTop ℕ∞) + 1) ψ (Set.Ioo (0 : ℝ) (1 / 2))
        rw [contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
        exact ⟨hdiff_ψ, fun htop ↦ by simp at htop, hcomp_cd.congr hderiv_eq⟩
  exact hboot (r + 1) le_rfl

/-! ### Inductive half-step orbit `x_{m/2}` and local/global solutions of Eq. `\eqref{1bis}` -/

/-- Restrict a function `z : ℝ → ℝ` that is continuous on `[-3/2, 0]` to a continuous map on
`Set.Icc (-3 / 2 : ℝ) 0`. -/
noncomputable def windowAtZero (z : ℝ → ℝ) (hz : ContinuousOn z (Set.Icc (-3 / 2 : ℝ) 0)) :
    C(Set.Icc (-3 / 2 : ℝ) 0, ℝ) where
  toFun t := z t.1
  continuous_toFun := continuousOn_iff_continuous_domRestrict.mp hz

/-- Pointwise evaluation of `windowAtZero`. -/
@[simp, grind =]
theorem windowAtZero_apply (z : ℝ → ℝ) (hz : ContinuousOn z (Set.Icc (-3 / 2 : ℝ) 0))
    (t : Set.Icc (-3 / 2 : ℝ) 0) :
    windowAtZero z hz t = z t.1 := by
  rfl

private lemma stepGlue_continuousOn {prev : ℝ → ℝ} {ψ : C(Set.Icc (0 : ℝ) (1 / 2), ℝ)}
    {a : ℝ} (hprev : ContinuousOn prev (Set.Icc (a + 1 / 2) 0))
    (hmatch : ψ ⟨0, by norm_num⟩ = prev 0) :
    ContinuousOn
      (fun t : ℝ ↦ if t ≤ -(1 / 2 : ℝ) then prev (t + 1 / 2) else
        ψ (Set.projIcc 0 (1 / 2) (by norm_num) (t + 1 / 2)))
      (Set.Icc a 0) := by
  have h1 : ContinuousOn (fun t : ℝ ↦ prev (t + 1 / 2))
      (Set.Icc a 0 ∩ closure {t : ℝ | t ≤ -(1 / 2 : ℝ)}) := by
    refine hprev.comp (continuous_id.add continuous_const).continuousOn fun t ht ↦ ?_
    have hcl : closure {s : ℝ | s ≤ -(1 / 2 : ℝ)} = Set.Iic (-(1 / 2 : ℝ)) := by
      change closure (Set.Iic (-(1 / 2 : ℝ))) = Set.Iic (-(1 / 2 : ℝ))
      exact isClosed_Iic.closure_eq
    rw [hcl] at ht
    have hic : t ≤ -(1 / 2 : ℝ) := ht.2
    exact ⟨by linarith [ht.1.1], by linarith⟩
  have h2 : ContinuousOn
      (fun t : ℝ ↦ ψ (Set.projIcc 0 (1 / 2) (by norm_num) (t + 1 / 2)))
      (Set.Icc a 0 ∩ closure {t : ℝ | ¬ t ≤ -(1 / 2 : ℝ)}) :=
    (ψ.continuous.comp
      (continuous_projIcc.comp (continuous_id.add continuous_const))).continuousOn
  refine ContinuousOn.if (fun t ht ↦ ?_) h1 h2
  have hfr : frontier {u : ℝ | u ≤ -(1 / 2 : ℝ)} = {-(1 / 2 : ℝ)} := by
    change frontier (Set.Iic (-(1 / 2 : ℝ))) = {-(1 / 2 : ℝ)}
    exact frontier_Iic
  rw [hfr] at ht
  rcases ht with ⟨_, ht_eq⟩
  rw [Set.mem_singleton_iff] at ht_eq
  subst ht_eq
  rw [show -(1 / 2 : ℝ) + 1 / 2 = 0 by norm_num,
    Set.projIcc_of_mem (by norm_num) (by norm_num : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 2))]
  exact hmatch.symm

private lemma stepGlue_lipschitz {prev : ℝ → ℝ} {ψ : C(Set.Icc (0 : ℝ) (1 / 2), ℝ)}
    {a ℓ : ℝ} (ha : a ≤ -(1 / 2 : ℝ))
    (hprev : ∀ u ∈ Set.Icc (a + 1 / 2) 0, ∀ v ∈ Set.Icc (a + 1 / 2) 0,
      |prev u - prev v| ≤ ℓ * |u - v|)
    (hψ : ψ ∈ C0LSet 0 (1 / 2) (by norm_num) ℓ)
    (hmatch : ψ ⟨0, by norm_num⟩ = prev 0) :
    let f : ℝ → ℝ := fun t ↦ if t ≤ -(1 / 2 : ℝ) then prev (t + 1 / 2) else
      ψ (Set.projIcc 0 (1 / 2) (by norm_num) (t + 1 / 2))
    ∀ u ∈ Set.Icc a 0, ∀ v ∈ Set.Icc a 0, |f u - f v| ≤ ℓ * |u - v| := by
  intro f u hu v hv
  have hψ_lip : ∀ s₁ ∈ Set.Icc (-(1 / 2 : ℝ)) 0, ∀ s₂ ∈ Set.Icc (-(1 / 2 : ℝ)) 0,
      |ψ (Set.projIcc 0 (1 / 2) (by norm_num) (s₁ + 1 / 2)) -
        ψ (Set.projIcc 0 (1 / 2) (by norm_num) (s₂ + 1 / 2))| ≤ ℓ * |s₁ - s₂| := by
    intro s₁ hs₁ s₂ hs₂
    have hs₁' : s₁ + 1 / 2 ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨by linarith [hs₁.1], by linarith [hs₁.2]⟩
    have hs₂' : s₂ + 1 / 2 ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨by linarith [hs₂.1], by linarith [hs₂.2]⟩
    rw [Set.projIcc_of_mem (by norm_num) hs₁', Set.projIcc_of_mem (by norm_num) hs₂']
    simpa [show (s₁ + 1 / 2) - (s₂ + 1 / 2) = s₁ - s₂ by ring] using
      lipschitz_of_mem_C0LSet hψ ⟨s₁ + 1 / 2, hs₁'⟩ ⟨s₂ + 1 / 2, hs₂'⟩
  have hprev_lip : ∀ s₁ ∈ Set.Icc a (-(1 / 2 : ℝ)), ∀ s₂ ∈ Set.Icc a (-(1 / 2 : ℝ)),
      |prev (s₁ + 1 / 2) - prev (s₂ + 1 / 2)| ≤ ℓ * |s₁ - s₂| := fun s₁ hs₁ s₂ hs₂ ↦ by
    simpa [show (s₁ + 1 / 2) - (s₂ + 1 / 2) = s₁ - s₂ by ring] using
      hprev (s₁ + 1 / 2) ⟨by linarith [hs₁.1], by linarith [hs₁.2]⟩
        (s₂ + 1 / 2) ⟨by linarith [hs₂.1], by linarith [hs₂.2]⟩
  have hcross : ∀ x ∈ Set.Icc a 0, ∀ y ∈ Set.Icc a 0,
      x ≤ -(1 / 2 : ℝ) → -(1 / 2 : ℝ) < y → |f x - f y| ≤ ℓ * |x - y| := by
    intro x hx y hy hx1 hy2
    have h_x : |f x - f (-(1 / 2 : ℝ))| ≤ ℓ * (-(1 / 2 : ℝ) - x) := by
      dsimp [f]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hx1 h,
        ite_eq_left_iff.mpr fun h ↦ absurd (le_rfl : -(1 / 2 : ℝ) ≤ -(1 / 2)) h]
      have h1 := hprev_lip x ⟨hx.1, hx1⟩ (-(1 / 2)) ⟨ha, le_rfl⟩
      rwa [abs_of_nonpos (by linarith : x - -(1 / 2) ≤ 0), neg_sub] at h1
    have h_y : |f (-(1 / 2 : ℝ)) - f y| ≤ ℓ * (y - -(1 / 2 : ℝ)) := by
      dsimp [f]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (le_rfl : -(1 / 2 : ℝ) ≤ -(1 / 2)) h,
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hy2)]
      have h1 := hψ_lip (-(1 / 2)) ⟨le_rfl, by norm_num⟩ y ⟨hy2.le, hy.2⟩
      rw [show -(1 / 2 : ℝ) + 1 / 2 = 0 by norm_num,
        Set.projIcc_of_mem (by norm_num) (by norm_num : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 2)),
        hmatch] at h1
      rw [show -(1 / 2 : ℝ) + 1 / 2 = 0 by norm_num]
      rwa [abs_of_nonpos (by linarith : -(1 / 2 : ℝ) - y ≤ 0), neg_sub] at h1
    have htri := (abs_sub_le (f x) (f (-(1 / 2 : ℝ))) (f y)).trans (add_le_add h_x h_y)
    have hrhs : ℓ * (-(1 / 2 : ℝ) - x) + ℓ * (y - -(1 / 2 : ℝ)) = ℓ * |x - y| := by
      rw [abs_of_neg (by linarith : x - y < 0), neg_sub]; ring
    linarith
  rcases le_or_gt u (-(1 / 2 : ℝ)) with hu1 | hu2 <;>
  rcases le_or_gt v (-(1 / 2 : ℝ)) with hv1 | hv2
  · dsimp [f]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hu1 h, ite_eq_left_iff.mpr fun h ↦ absurd hv1 h]
    exact hprev_lip u ⟨hu.1, hu1⟩ v ⟨hv.1, hv1⟩
  · exact hcross u hu v hv hu1 hv2
  · rw [abs_sub_comm (f u), abs_sub_comm u]
    exact hcross v hv u hu hv1 hu2
  · dsimp [f]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hu2),
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hv2)]
    exact hψ_lip u ⟨hu2.le, hu.2⟩ v ⟨hv2.le, hv.2⟩

section StepPsi

variable (F : ℝ → ℝ) (hF : ContDiff ℝ 1 F) {τ ε M ℓ : ℝ}
  (hτ : 0 < τ) (hM : 1 < M) (hℓ : τ * supAbsOn M F ≤ ℓ)
  (hε : |ε| ≤ if τ * ℓ * supAbsOn M (deriv F) = 0 then
      1 / (2 * (M + τ * supAbsOn M F / 2))
    else min (1 / (2 * (M + τ * supAbsOn M F / 2)))
      (1 / (τ * ℓ * supAbsOn M (deriv F))))

private noncomputable def stepPsiO (prev : ℝ → ℝ) : C(Set.Icc (0 : ℝ) (1 / 2), ℝ) := by
  classical
  exact if hprev : ContinuousOn prev (Set.Icc (-3 / 2 : ℝ) 0) ∧
      (∀ u v : Set.Icc (-3 / 2 : ℝ) 0, |prev u.1 - prev v.1| ≤ ℓ * |u.1 - v.1|) ∧
      (∀ s : Set.Icc (-3 / 2 : ℝ) 0, |prev s.1| ≤ M) then
    let zIcc := windowAtZero prev hprev.1
    let hc := opO_contracting_of_lipschitz F hF hτ hM hℓ zIcc hprev.2.1 hprev.2.2 hε
    (halfStroboscopicO F hF hτ hM hℓ zIcc hprev.2.2 hc).toContinuousMap
  else
    ContinuousMap.const (Set.Icc (0 : ℝ) (1 / 2)) (prev 0)

private lemma stepPsiO_zero (prev : ℝ → ℝ) :
    stepPsiO F hF hτ hM hℓ hε prev ⟨0, by norm_num⟩ = prev 0 := by
  classical
  dsimp only [stepPsiO]
  split_ifs with hprev
  · exact (halfStroboscopicO F hF hτ hM hℓ (windowAtZero prev hprev.1) hprev.2.2
      (opO_contracting_of_lipschitz F hF hτ hM hℓ (windowAtZero prev hprev.1)
        hprev.2.1 hprev.2.2 hε)).map_zero'
  · rfl

private lemma stepPsiO_mem_C0LSet (prev : ℝ → ℝ) :
    stepPsiO F hF hτ hM hℓ hε prev ∈ C0LSet 0 (1 / 2) (by norm_num) ℓ := by
  classical
  dsimp only [stepPsiO]
  split_ifs with hprev
  · exact (halfStroboscopicO F hF hτ hM hℓ (windowAtZero prev hprev.1) hprev.2.2
      (opO_contracting_of_lipschitz F hF hτ hM hℓ (windowAtZero prev hprev.1)
        hprev.2.1 hprev.2.2 hε)).mem_C0L
  · have hℓ_nn : 0 ≤ ℓ := le_trans (mul_nonneg hτ.le (supAbsOn_nonneg (by linarith) F)) hℓ
    exact const_mem_C0LSet (by norm_num) hℓ_nn (prev 0)

private lemma stepPsiO_eq_halfStroboscopicO {prev : ℝ → ℝ}
    (hc0 : ContinuousOn prev (Set.Icc (-3 / 2 : ℝ) 0))
    (hlip : ∀ u v : Set.Icc (-3 / 2 : ℝ) 0, |prev u.1 - prev v.1| ≤ ℓ * |u.1 - v.1|)
    (hbd : ∀ s : Set.Icc (-3 / 2 : ℝ) 0, |prev s.1| ≤ M) :
    stepPsiO F hF hτ hM hℓ hε prev =
      (halfStroboscopicO F hF hτ hM hℓ (windowAtZero prev hc0) hbd
        (opO_contracting_of_lipschitz F hF hτ hM hℓ (windowAtZero prev hc0)
          hlip hbd hε)).toContinuousMap := by
  classical
  dsimp only [stepPsiO]
  split_ifs with h
  · rfl
  · exact absurd ⟨hc0, hlip, hbd⟩ h

end StepPsi

/-- Inductive half-step history sequence $x_{m/2} : [-3/2 - m/2, 0] \to \mathbb{R}$ (Section 3.1,
lines 768–829): starting from `x₀`, each step extends by `halfStroboscopicO` on `[-1/2, 0]`
whenever the current `[-3/2, 0]` slice stays bounded by `M` (and maintains `ℓ`-Lipschitz continuity
by `τ * K₀ ≤ ℓ`). -/
noncomputable def halfStepHistoryO (F : ℝ → ℝ) (hF : ContDiff ℝ 1 F) (τ ε M ℓ : ℝ)
    (hτ : 0 < τ) (hM : 1 < M) (hℓ : τ * supAbsOn M F ≤ ℓ) (x₀ : ℝ → ℝ)
    (hx₀_cont : ContinuousOn x₀ (Set.Icc (-3 / 2 : ℝ) 0))
    (hx₀_lip : windowAtZero x₀ hx₀_cont ∈ C0LSet (-3 / 2) 0 (by norm_num) ℓ)
    (hx₀_bd : ∀ t ∈ Set.Icc (-3 / 2 : ℝ) 0, |x₀ t| ≤ M)
    (hε : |ε| ≤ if τ * ℓ * supAbsOn M (deriv F) = 0 then
        1 / (2 * (M + τ * supAbsOn M F / 2))
      else min (1 / (2 * (M + τ * supAbsOn M F / 2)))
        (1 / (τ * ℓ * supAbsOn M (deriv F)))) :
    ℕ → ℝ → ℝ
  | 0 => x₀
  | m + 1 => fun t ↦
      let prev := halfStepHistoryO F hF τ ε M ℓ hτ hM hℓ x₀ hx₀_cont hx₀_lip hx₀_bd hε m
      if t ≤ -(1 / 2 : ℝ) then prev (t + 1 / 2)
      else stepPsiO F hF hτ hM hℓ hε prev
        (Set.projIcc 0 (1 / 2) (by norm_num) (t + 1 / 2))

/-- Global candidate solution $x : [-3/2, \infty) \to \mathbb{R}$ glued from `x₀` on `[-3/2, 0]`
and the half-step orbit `halfStepHistoryO` on `(0, ∞)` using `m = Nat.floor (2 * t) + 1`. -/
noncomputable def globalStateDepSol (F : ℝ → ℝ) (hF : ContDiff ℝ 1 F) (τ ε M ℓ : ℝ)
    (hτ : 0 < τ) (hM : 1 < M) (hℓ : τ * supAbsOn M F ≤ ℓ) (x₀ : ℝ → ℝ)
    (hx₀_cont : ContinuousOn x₀ (Set.Icc (-3 / 2 : ℝ) 0))
    (hx₀_lip : windowAtZero x₀ hx₀_cont ∈ C0LSet (-3 / 2) 0 (by norm_num) ℓ)
    (hx₀_bd : ∀ t ∈ Set.Icc (-3 / 2 : ℝ) 0, |x₀ t| ≤ M)
    (hε : |ε| ≤ if τ * ℓ * supAbsOn M (deriv F) = 0 then
        1 / (2 * (M + τ * supAbsOn M F / 2))
      else min (1 / (2 * (M + τ * supAbsOn M F / 2)))
        (1 / (τ * ℓ * supAbsOn M (deriv F))))
    (t : ℝ) : ℝ :=
  if t ≤ 0 then x₀ t
  else
    let m : ℕ := Nat.floor (2 * t) + 1
    halfStepHistoryO F hF τ ε M ℓ hτ hM hℓ x₀ hx₀_cont hx₀_lip hx₀_bd hε m
      (t - (m : ℝ) / 2)

section OrbitTheorems

variable (F : ℝ → ℝ) (hF : ContDiff ℝ 1 F) {τ ε M ℓ : ℝ}
  (hτ : 0 < τ) (hM : 1 < M) (hℓ : τ * supAbsOn M F ≤ ℓ) (x₀ : ℝ → ℝ)
  (hx₀_cont : ContinuousOn x₀ (Set.Icc (-3 / 2 : ℝ) 0))
  (hx₀_lip : windowAtZero x₀ hx₀_cont ∈ C0LSet (-3 / 2) 0 (by norm_num) ℓ)
  (hx₀_bd : ∀ t ∈ Set.Icc (-3 / 2 : ℝ) 0, |x₀ t| ≤ M)
  (hε : |ε| ≤ if τ * ℓ * supAbsOn M (deriv F) = 0 then
      1 / (2 * (M + τ * supAbsOn M F / 2))
    else min (1 / (2 * (M + τ * supAbsOn M F / 2)))
      (1 / (τ * ℓ * supAbsOn M (deriv F))))

/-- Base case `m = 0` of `halfStepHistoryO`. -/
@[simp, grind =]
theorem halfStepHistoryO_zero (t : ℝ) :
    halfStepHistoryO F hF τ ε M ℓ hτ hM hℓ x₀ hx₀_cont hx₀_lip hx₀_bd hε 0 t = x₀ t := by
  rfl

/-- Unconditional continuity of `halfStepHistoryO ... m` on `[-3/2 - m/2, 0]`. -/
theorem halfStepHistoryO_continuousOn :
    ∀ m : ℕ, ContinuousOn
      (halfStepHistoryO F hF τ ε M ℓ hτ hM hℓ x₀ hx₀_cont hx₀_lip hx₀_bd hε m)
      (Set.Icc (-3 / 2 - (m : ℝ) / 2) 0)
  | 0 => by
      rw [show (-3 / 2 - ((0 : ℕ) : ℝ) / 2 : ℝ) = -3 / 2 by norm_num]
      exact hx₀_cont.congr fun t _ ↦
        halfStepHistoryO_zero F hF hτ hM hℓ x₀ hx₀_cont hx₀_lip hx₀_bd hε t
  | m + 1 => by
      have ih := halfStepHistoryO_continuousOn m
      have ih' : ContinuousOn
          (halfStepHistoryO F hF τ ε M ℓ hτ hM hℓ x₀ hx₀_cont hx₀_lip hx₀_bd hε m)
          (Set.Icc ((-3 / 2 - ((m + 1 : ℕ) : ℝ) / 2) + 1 / 2) 0) := by
        rwa [show (-3 / 2 - ((m + 1 : ℕ) : ℝ) / 2) + 1 / 2 = -3 / 2 - (m : ℝ) / 2 by
          push_cast; ring]
      exact stepGlue_continuousOn ih' (stepPsiO_zero F hF hτ hM hℓ hε _)

/-- Unconditional `ℓ`-Lipschitz continuity of `halfStepHistoryO ... m` on `[-3/2 - m/2, 0]`. -/
theorem halfStepHistoryO_lipschitz :
    ∀ m : ℕ,
      ∀ u ∈ Set.Icc (-3 / 2 - (m : ℝ) / 2) 0, ∀ v ∈ Set.Icc (-3 / 2 - (m : ℝ) / 2) 0,
        |halfStepHistoryO F hF τ ε M ℓ hτ hM hℓ x₀ hx₀_cont hx₀_lip hx₀_bd hε m u -
          halfStepHistoryO F hF τ ε M ℓ hτ hM hℓ x₀ hx₀_cont hx₀_lip hx₀_bd hε m v| ≤
          ℓ * |u - v|
  | 0 => by
      intro u hu v hv
      simp only [Nat.cast_zero, zero_div, sub_zero] at hu hv
      simpa [halfStepHistoryO_zero] using lipschitz_of_mem_C0LSet hx₀_lip ⟨u, hu⟩ ⟨v, hv⟩
  | m + 1 => by
      have ih := halfStepHistoryO_lipschitz m
      have ha : (-3 / 2 - ((m + 1 : ℕ) : ℝ) / 2) ≤ -(1 / 2 : ℝ) := by
        have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        push_cast; linarith
      have ih' : ∀ u ∈ Set.Icc ((-3 / 2 - ((m + 1 : ℕ) : ℝ) / 2) + 1 / 2) 0,
          ∀ v ∈ Set.Icc ((-3 / 2 - ((m + 1 : ℕ) : ℝ) / 2) + 1 / 2) 0,
            |halfStepHistoryO F hF τ ε M ℓ hτ hM hℓ x₀ hx₀_cont hx₀_lip hx₀_bd hε m u -
              halfStepHistoryO F hF τ ε M ℓ hτ hM hℓ x₀ hx₀_cont hx₀_lip hx₀_bd hε m v| ≤
              ℓ * |u - v| := by
        rwa [show (-3 / 2 - ((m + 1 : ℕ) : ℝ) / 2) + 1 / 2 = -3 / 2 - (m : ℝ) / 2 by
          push_cast; ring]
      exact stepGlue_lipschitz ha ih' (stepPsiO_mem_C0LSet F hF hτ hM hℓ hε _)
        (stepPsiO_zero F hF hτ hM hℓ hε _)

/-- One-step shift consistency: for `t ∈ [-3/2 - m/2, 0]`, `halfStepHistoryO ... (m + 1)` at
`t - 1/2` agrees with `halfStepHistoryO ... m` at `t`. -/
theorem halfStepHistoryO_shift_eq {m : ℕ} {t : ℝ}
    (ht : t ∈ Set.Icc (-3 / 2 - (m : ℝ) / 2) 0) :
    halfStepHistoryO F hF τ ε M ℓ hτ hM hℓ x₀ hx₀_cont hx₀_lip hx₀_bd hε (m + 1) (t - 1 / 2) =
      halfStepHistoryO F hF τ ε M ℓ hτ hM hℓ x₀ hx₀_cont hx₀_lip hx₀_bd hε m t := by
  have hle : t - 1 / 2 ≤ -(1 / 2 : ℝ) := by linarith [ht.2]
  change (if t - 1 / 2 ≤ -(1 / 2 : ℝ) then
      halfStepHistoryO F hF τ ε M ℓ hτ hM hℓ x₀ hx₀_cont hx₀_lip hx₀_bd hε m
        ((t - 1 / 2) + 1 / 2)
    else _) = _
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h, sub_add_cancel]

/-- Prefix consistency across half-steps: if `k ≤ m` and `t ∈ [-3/2, k/2]`, then the shifted
`m`-th orbit agrees with the shifted `k`-th orbit at `t`. -/
theorem halfStepHistoryO_eq_on_prefix {k m : ℕ} (hkm : k ≤ m) {t : ℝ}
    (ht : t ∈ Set.Icc (-3 / 2 : ℝ) ((k : ℝ) / 2)) :
    halfStepHistoryO F hF τ ε M ℓ hτ hM hℓ x₀ hx₀_cont hx₀_lip hx₀_bd hε m
        (t - (m : ℝ) / 2) =
      halfStepHistoryO F hF τ ε M ℓ hτ hM hℓ x₀ hx₀_cont hx₀_lip hx₀_bd hε k
        (t - (k : ℝ) / 2) := by
  induction m with
  | zero =>
      have hk : k = 0 := Nat.le_zero.mp hkm
      subst hk; rfl
  | succ n ih =>
      rcases eq_or_lt_of_le hkm with rfl | hlt
      · rfl
      · have hkn : k ≤ n := Nat.lt_succ_iff.mp hlt
        have hn_ge : (k : ℝ) ≤ n := Nat.cast_le.mpr hkn
        have hmem : t - (n : ℝ) / 2 ∈ Set.Icc (-3 / 2 - (n : ℝ) / 2) 0 :=
          ⟨by linarith [ht.1], by linarith [ht.2, hn_ge]⟩
        have hstep : t - ((n + 1 : ℕ) : ℝ) / 2 = (t - (n : ℝ) / 2) - 1 / 2 := by
          push_cast; ring
        rw [hstep, halfStepHistoryO_shift_eq F hF hτ hM hℓ x₀ hx₀_cont hx₀_lip hx₀_bd hε hmem,
          ih hkn]

private lemma halfStepHistoryO_abs_le_of_bounded (m : ℕ)
    (hbound : ∀ k ≤ m, ∀ s ∈ Set.Icc (-3 / 2 : ℝ) 0,
      |halfStepHistoryO F hF τ ε M ℓ hτ hM hℓ x₀ hx₀_cont hx₀_lip hx₀_bd hε k s| ≤ M)
    {t : ℝ} (ht : t ∈ Set.Icc (-3 / 2 : ℝ) ((m : ℝ) / 2)) :
    |halfStepHistoryO F hF τ ε M ℓ hτ hM hℓ x₀ hx₀_cont hx₀_lip hx₀_bd hε m
      (t - (m : ℝ) / 2)| ≤ M := by
  induction m with
  | zero =>
      simp only [Nat.cast_zero, zero_div, sub_zero] at ht ⊢
      rw [halfStepHistoryO_zero]
      exact hx₀_bd t ht
  | succ n ih =>
      by_cases htn : t ≤ (n : ℝ) / 2
      · rw [halfStepHistoryO_eq_on_prefix F hF hτ hM hℓ x₀ hx₀_cont hx₀_lip hx₀_bd hε
          (Nat.le_succ n) ⟨ht.1, htn⟩]
        exact ih (fun k hk ↦ hbound k (Nat.le_trans hk (Nat.le_succ n))) ⟨ht.1, htn⟩
      · have hgt : (n : ℝ) / 2 < t := lt_of_not_ge htn
        have hmem : t - ((n + 1 : ℕ) : ℝ) / 2 ∈ Set.Icc (-3 / 2 : ℝ) 0 := by
          have : ((n + 1 : ℕ) : ℝ) / 2 = (n : ℝ) / 2 + 1 / 2 := by push_cast; ring
          exact ⟨by linarith, by linarith [ht.2]⟩
        exact hbound (n + 1) le_rfl _ hmem

/-- **Inductive local solution** (Section 3.1, lines 784–830): assuming the `[-3/2, 0]` slices
`halfStepHistoryO ... k` remain bounded by `M` for all `k < m`, the shifted orbit
`t ↦ halfStepHistoryO ... m (t - m/2)` solves Eq. `\eqref{1bis}` on `[-3/2, m/2]`. -/
theorem halfStepHistoryO_solves (m : ℕ)
    (hbound : ∀ k < m, ∀ s ∈ Set.Icc (-3 / 2 : ℝ) 0,
      |halfStepHistoryO F hF τ ε M ℓ hτ hM hℓ x₀ hx₀_cont hx₀_lip hx₀_bd hε k s| ≤ M) :
    IsLocalStateDepDelaySol F τ ε x₀ ((m : ℝ) / 2)
      (fun t ↦ halfStepHistoryO F hF τ ε M ℓ hτ hM hℓ x₀ hx₀_cont hx₀_lip hx₀_bd hε m
        (t - (m : ℝ) / 2)) := by
  let x : ℕ → ℝ → ℝ := fun k t ↦
    halfStepHistoryO F hF τ ε M ℓ hτ hM hℓ x₀ hx₀_cont hx₀_lip hx₀_bd hε k (t - (k : ℝ) / 2)
  have hK₀_nn : 0 ≤ supAbsOn M F := supAbsOn_nonneg (by linarith) F
  have hK₂ : 0 < M + τ * supAbsOn M F / 2 := by positivity
  have hM_le_K₂ : M ≤ M + τ * supAbsOn M F / 2 := by
    have : 0 ≤ τ * supAbsOn M F / 2 := by positivity
    linarith
  have hε₁ : |ε| ≤ 1 / (2 * (M + τ * supAbsOn M F / 2)) := eps_le_inv_two_K2 hε
  induction m with
  | zero =>
      have hx_cont : ContinuousOn (x 0) (Set.Icc (-3 / 2 : ℝ) ((0 : ℕ) / 2)) := by
        rw [Nat.cast_zero, zero_div]
        exact hx₀_cont.congr fun t _ ↦ by simp [x, halfStepHistoryO_zero]
      have hx_eq0 : Set.EqOn (x 0) x₀ (Set.Icc (-3 / 2 : ℝ) 0) :=
        fun t _ ↦ by simp [x, halfStepHistoryO_zero]
      refine ⟨hx_cont, hx_eq0, fun h ↦ by norm_num at h, fun t _ h ↦ by norm_num at h⟩
  | succ n ih =>
      have hbound_n : ∀ k < n, ∀ s ∈ Set.Icc (-3 / 2 : ℝ) 0,
          |halfStepHistoryO F hF τ ε M ℓ hτ hM hℓ x₀ hx₀_cont hx₀_lip hx₀_bd hε k s| ≤ M :=
        fun k hk ↦ hbound k (Nat.lt_succ_of_lt hk)
      have hbound_le : ∀ k ≤ n, ∀ s ∈ Set.Icc (-3 / 2 : ℝ) 0,
          |halfStepHistoryO F hF τ ε M ℓ hτ hM hℓ x₀ hx₀_cont hx₀_lip hx₀_bd hε k s| ≤ M :=
        fun k hk ↦ hbound k (Nat.lt_succ_of_le hk)
      have ihn := ih hbound_n
      have hx_cont : ContinuousOn (x (n + 1)) (Set.Icc (-3 / 2 : ℝ) (((n + 1 : ℕ) : ℝ) / 2)) :=
        (halfStepHistoryO_continuousOn F hF hτ hM hℓ x₀ hx₀_cont hx₀_lip hx₀_bd hε (n + 1)).comp
          (continuousOn_id.sub continuousOn_const) fun t ht ↦
            ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hx_eq0 : Set.EqOn (x (n + 1)) x₀ (Set.Icc (-3 / 2 : ℝ) 0) := by
        intro t ht
        have hpref := halfStepHistoryO_eq_on_prefix F hF hτ hM hℓ x₀ hx₀_cont hx₀_lip hx₀_bd hε
          (Nat.zero_le (n + 1)) (by simpa using ht)
        simpa [x] using hpref
      have hx_left_eq : Set.EqOn (x (n + 1)) (x n) (Set.Icc (-3 / 2 : ℝ) ((n : ℝ) / 2)) :=
        fun t ht ↦ halfStepHistoryO_eq_on_prefix F hF hτ hM hℓ x₀ hx₀_cont hx₀_lip hx₀_bd hε
          (Nat.le_succ n) ht
      let prev := halfStepHistoryO F hF τ ε M ℓ hτ hM hℓ x₀ hx₀_cont hx₀_lip hx₀_bd hε n
      have hprev_cont : ContinuousOn prev (Set.Icc (-3 / 2 : ℝ) 0) :=
        (halfStepHistoryO_continuousOn F hF hτ hM hℓ x₀ hx₀_cont hx₀_lip hx₀_bd hε n).mono
          fun t ht ↦ ⟨by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith [ht.1], ht.2⟩
      have hprev_lip :
          ∀ u v : Set.Icc (-3 / 2 : ℝ) 0, |prev u.1 - prev v.1| ≤ ℓ * |u.1 - v.1| :=
        fun u v ↦ halfStepHistoryO_lipschitz F hF hτ hM hℓ x₀ hx₀_cont hx₀_lip hx₀_bd hε n u.1
          ⟨by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith [u.2.1], u.2.2⟩ v.1
          ⟨by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith [v.2.1], v.2.2⟩
      have hprev_bd : ∀ s : Set.Icc (-3 / 2 : ℝ) 0, |prev s.1| ≤ M :=
        fun s ↦ hbound n (Nat.lt_succ_self n) s.1 s.2
      let zIcc := windowAtZero prev hprev_cont
      let hc := opO_contracting_of_lipschitz F hF hτ hM hℓ zIcc hprev_lip hprev_bd hε
      let ψ := halfStroboscopicO F hF hτ hM hℓ zIcc hprev_bd hc
      have hx_step_eq : Set.EqOn (x (n + 1))
          (fun t ↦ ψ (Set.projIcc 0 (1 / 2) (by norm_num) (t - (n : ℝ) / 2)))
          (Set.Icc ((n : ℝ) / 2) (((n + 1 : ℕ) : ℝ) / 2)) := by
        intro t ht
        have hstep_sub : t - ((n + 1 : ℕ) : ℝ) / 2 + 1 / 2 = t - (n : ℝ) / 2 := by
          push_cast; ring
        rcases eq_or_lt_of_le ht.1 with rfl | hlt
        · have hle : (n : ℝ) / 2 - ((n + 1 : ℕ) : ℝ) / 2 = -(1 / 2 : ℝ) := by
            push_cast; ring
          have hL : x (n + 1) ((n : ℝ) / 2) = prev 0 := by
            dsimp [x, prev]
            rw [hle]
            change (if -(1 / 2 : ℝ) ≤ -(1 / 2 : ℝ) then prev (-(1 / 2 : ℝ) + 1 / 2) else _) = _
            rw [ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h, neg_add_cancel]
          have hR : ψ (Set.projIcc 0 (1 / 2) (by norm_num) ((n : ℝ) / 2 - (n : ℝ) / 2)) =
              prev 0 := by
            rw [sub_self, Set.projIcc_of_mem (by norm_num)
              (by norm_num : (0 : ℝ) ∈ Set.Icc 0 (1 / 2))]
            exact ψ.map_zero'
          exact hL.trans hR.symm
        · have hnot : ¬ t - ((n + 1 : ℕ) : ℝ) / 2 ≤ -(1 / 2 : ℝ) := by
            have : ((n + 1 : ℕ) : ℝ) / 2 = (n : ℝ) / 2 + 1 / 2 := by push_cast; ring
            linarith
          dsimp [x]
          change (if t - ((n + 1 : ℕ) : ℝ) / 2 ≤ -(1 / 2 : ℝ) then _ else
              stepPsiO F hF hτ hM hℓ hε prev
                (Set.projIcc 0 (1 / 2) (by norm_num) (t - ((n + 1 : ℕ) : ℝ) / 2 + 1 / 2))) = _
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, hstep_sub,
            stepPsiO_eq_halfStroboscopicO F hF hτ hM hℓ hε hprev_cont hprev_lip hprev_bd]
      have hx_deriv_step : ∀ t ∈ Set.Icc ((n : ℝ) / 2) (((n + 1 : ℕ) : ℝ) / 2),
          HasDerivWithinAt (x (n + 1)) (τ * F (x (n + 1) (t - 1 + ε * x (n + 1) t)))
            (Set.Icc ((n : ℝ) / 2) (((n + 1 : ℕ) : ℝ) / 2)) t := by
        intro t ht
        let s : ℝ := t - (n : ℝ) / 2
        have hhalf : ((n + 1 : ℕ) : ℝ) / 2 = (n : ℝ) / 2 + 1 / 2 := by push_cast; ring
        have hs : s ∈ Set.Icc (0 : ℝ) (1 / 2) :=
          ⟨by dsimp [s]; linarith [ht.1], by dsimp [s]; linarith [ht.2, hhalf]⟩
        have hd_ψ := halfStroboscopicO_hasDerivWithinAt F hF hτ hM hℓ zIcc hprev_bd hc hs
        have hd_sub : HasDerivWithinAt (fun u : ℝ ↦ u - (n : ℝ) / 2) 1
            (Set.Icc ((n : ℝ) / 2) (((n + 1 : ℕ) : ℝ) / 2)) t :=
          ((hasDerivAt_id t).sub_const ((n : ℝ) / 2)).hasDerivWithinAt
        have hmaps : Set.MapsTo (fun u : ℝ ↦ u - (n : ℝ) / 2)
            (Set.Icc ((n : ℝ) / 2) (((n + 1 : ℕ) : ℝ) / 2)) (Set.Icc (0 : ℝ) (1 / 2)) :=
          fun u hu ↦ ⟨by linarith [hu.1], by linarith [hu.2, hhalf]⟩
        have hd_comp := ((hd_ψ.comp t hd_sub hmaps).congr_deriv (mul_one _)).congr
          (fun u hu ↦ hx_step_eq hu) (hx_step_eq ht)
        have hx_t : ψ ⟨s, hs⟩ = x (n + 1) t := by
          rw [← Set.projIcc_of_mem (by norm_num) hs]
          exact (hx_step_eq ht).symm
        have hm : s - 1 + ε * ψ ⟨s, hs⟩ ∈ Set.Icc (-3 / 2 : ℝ) 0 :=
          delayArg_mem_hist hK₂ hε₁ hs (ψ.abs_le ⟨s, hs⟩)
        have hproj : Set.projIcc (-3 / 2) 0 (by norm_num) (s - 1 + ε * ψ ⟨s, hs⟩) =
            ⟨s - 1 + ε * ψ ⟨s, hs⟩, hm⟩ :=
          Set.projIcc_of_mem (by norm_num) hm
        have harg_mem : t - 1 + ε * x (n + 1) t ∈ Set.Icc (-3 / 2 : ℝ) ((n : ℝ) / 2) := by
          rw [← hx_t]
          have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          exact ⟨by dsimp [s] at hm; linarith [hm.1], by dsimp [s] at hm; linarith [hm.2]⟩
        have hz_val : zIcc (Set.projIcc (-3 / 2) 0 (by norm_num) (s - 1 + ε * ψ ⟨s, hs⟩)) =
            x (n + 1) (t - 1 + ε * x (n + 1) t) := by
          have harg_eq : s - 1 + ε * ψ ⟨s, hs⟩ = (t - 1 + ε * x (n + 1) t) - (n : ℝ) / 2 := by
            rw [hx_t]; dsimp [s]; ring
          rw [hproj, windowAtZero_apply]
          change prev (s - 1 + ε * ψ ⟨s, hs⟩) = _
          rw [harg_eq]
          exact (hx_left_eq harg_mem).symm
        rwa [hz_val] at hd_comp
      refine ⟨hx_cont, hx_eq0, ?_, ?_⟩
      · intro _
        cases n with
        | zero =>
            have hx0_mem : -1 + ε * x₀ 0 ∈ Set.Icc (-3 / 2 : ℝ) 0 := by
              simpa using delayArg_mem_hist hK₂ hε₁ (by norm_num : (0 : ℝ) ∈ Set.Icc 0 (1 / 2))
                ((hx₀_bd 0 (by norm_num)).trans hM_le_K₂)
            have hx_val : x 1 (0 - 1 + ε * x 1 0) = x₀ (-1 + ε * x₀ 0) := by
              rw [hx_eq0 (by norm_num : (0 : ℝ) ∈ Set.Icc (-3 / 2) 0), zero_sub]
              exact hx_eq0 hx0_mem
            have hd0 := hx_deriv_step 0 (by simp)
            rw [hx_val] at hd0
            exact hd0.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ⟨by norm_num, by norm_num⟩)
        | succ k =>
            have hn_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) / 2 := by positivity
            have hd0 := ihn.2.2.1 hn_pos
            have hmem : Set.Icc (0 : ℝ) (((k + 1 : ℕ) : ℝ) / 2) ∈ 𝓝[Set.Ici 0] 0 :=
              Icc_mem_nhdsGE_of_mem ⟨le_rfl, hn_pos⟩
            have hev : x (k + 2) =ᶠ[𝓝[Set.Ici 0] 0] x (k + 1) :=
              Filter.eventually_of_mem hmem fun s hs ↦
                hx_left_eq ⟨by linarith [hs.1], hs.2⟩
            exact hd0.congr_of_eventuallyEq hev (hx_left_eq ⟨by norm_num, hn_pos.le⟩)
      · intro t ht _
        cases n with
        | zero =>
            have ht' : t ∈ Set.Icc ((0 : ℕ) / 2 : ℝ) (((0 + 1 : ℕ) : ℝ) / 2) := by
              simpa using ht
            have h := hx_deriv_step t ht'
            rw [Nat.cast_zero, zero_div] at h
            exact h
        | succ k =>
            let n' : ℕ := k + 1
            have hn_pos : (0 : ℝ) < (n' : ℝ) / 2 := by positivity
            have hx_deriv_left : ∀ s ∈ Set.Icc (0 : ℝ) ((n' : ℝ) / 2),
                HasDerivWithinAt (x (n' + 1)) (τ * F (x (n' + 1) (s - 1 + ε * x (n' + 1) s)))
                  (Set.Icc (0 : ℝ) ((n' : ℝ) / 2)) s := by
              intro s hs
              have hds : HasDerivWithinAt (x n')
                  (τ * F (x n' (s - 1 + ε * x n' s))) (Set.Icc 0 ((n' : ℝ) / 2)) s :=
                ihn.2.2.2 s hs hn_pos
              have hs_mem : s ∈ Set.Icc (-3 / 2 : ℝ) ((n' : ℝ) / 2) :=
                ⟨by linarith [hs.1], hs.2⟩
              have hbd_s : |x n' s| ≤ M + τ * supAbsOn M F / 2 :=
                (halfStepHistoryO_abs_le_of_bounded F hF hτ hM hℓ x₀ hx₀_cont hx₀_lip hx₀_bd hε
                  n' hbound_le hs_mem).trans hM_le_K₂
              have harg_raw := delayArg_mem_Icc hK₂ hε₁ hs hbd_s
              have harg_mem : s - 1 + ε * x n' s ∈ Set.Icc (-3 / 2 : ℝ) ((n' : ℝ) / 2) :=
                ⟨by linarith [harg_raw.1], by linarith [harg_raw.2]⟩
              have hval : x n' (s - 1 + ε * x n' s) = x (n' + 1) (s - 1 + ε * x (n' + 1) s) := by
                rw [hx_left_eq hs_mem, hx_left_eq harg_mem]
              rw [hval] at hds
              exact hds.congr (fun u hu ↦ hx_left_eq ⟨by linarith [hu.1], hu.2⟩)
                (hx_left_eq hs_mem)
            have hn_step : ((n' : ℝ) / 2) ≤ (((n' + 1 : ℕ) : ℝ) / 2) := by push_cast; linarith
            rcases lt_trichotomy t ((n' : ℝ) / 2) with hlt | rfl | hgt
            · have hnhd : Set.Icc (0 : ℝ) ((n' : ℝ) / 2) ∈
                  𝓝[Set.Icc (0 : ℝ) (((n' + 1 : ℕ) : ℝ) / 2)] t :=
                mem_nhdsWithin.mpr ⟨Set.Iio ((n' : ℝ) / 2), isOpen_Iio, hlt,
                  fun s ⟨hs1, hs2⟩ ↦ ⟨hs2.1, hs1.le⟩⟩
              exact (hx_deriv_left t ⟨ht.1, hlt.le⟩).mono_of_mem_nhdsWithin hnhd
            · have hL := hx_deriv_left ((n' : ℝ) / 2) ⟨hn_pos.le, le_rfl⟩
              have hR := hx_deriv_step ((n' : ℝ) / 2) ⟨le_rfl, hn_step⟩
              have hU := hL.union hR
              rwa [Set.Icc_union_Icc_eq_Icc hn_pos.le hn_step] at hU
            · have hnhd : Set.Icc ((n' : ℝ) / 2) (((n' + 1 : ℕ) : ℝ) / 2) ∈
                  𝓝[Set.Icc (0 : ℝ) (((n' + 1 : ℕ) : ℝ) / 2)] t :=
                mem_nhdsWithin.mpr ⟨Set.Ioi ((n' : ℝ) / 2), isOpen_Ioi, hgt,
                  fun s ⟨hs1, hs2⟩ ↦ ⟨hs1.le, hs2.2⟩⟩
              exact (hx_deriv_step t ⟨hgt.le, ht.2⟩).mono_of_mem_nhdsWithin hnhd

/-- Unfolding of `globalStateDepSol`. -/
theorem globalStateDepSol_def (t : ℝ) :
    globalStateDepSol F hF τ ε M ℓ hτ hM hℓ x₀ hx₀_cont hx₀_lip hx₀_bd hε t =
      if t ≤ 0 then x₀ t
      else
        let m : ℕ := Nat.floor (2 * t) + 1
        halfStepHistoryO F hF τ ε M ℓ hτ hM hℓ x₀ hx₀_cont hx₀_lip hx₀_bd hε m
          (t - (m : ℝ) / 2) := by
  rfl

/-- Evaluation of `globalStateDepSol` on `(-∞, 0]`. -/
@[simp, grind =]
theorem globalStateDepSol_of_nonpos {t : ℝ} (ht : t ≤ 0) :
    globalStateDepSol F hF τ ε M ℓ hτ hM hℓ x₀ hx₀_cont hx₀_lip hx₀_bd hε t = x₀ t := by
  rw [globalStateDepSol_def, ite_eq_left_iff.mpr fun h ↦ absurd ht h]

/-- Evaluation of `globalStateDepSol` on `(0, ∞)`. -/
theorem globalStateDepSol_of_pos {t : ℝ} (ht : 0 < t) :
    globalStateDepSol F hF τ ε M ℓ hτ hM hℓ x₀ hx₀_cont hx₀_lip hx₀_bd hε t =
      halfStepHistoryO F hF τ ε M ℓ hτ hM hℓ x₀ hx₀_cont hx₀_lip hx₀_bd hε
        (Nat.floor (2 * t) + 1) (t - ((Nat.floor (2 * t) + 1 : ℕ) : ℝ) / 2) := by
  rw [globalStateDepSol_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht)]

/-- On any finite prefix `[-3/2, n/2]`, `globalStateDepSol` agrees with the `n`-th shifted
half-step orbit `t ↦ halfStepHistoryO ... n (t - n/2)`. -/
theorem globalStateDepSol_eqOn_prefix (n : ℕ) :
    Set.EqOn (globalStateDepSol F hF τ ε M ℓ hτ hM hℓ x₀ hx₀_cont hx₀_lip hx₀_bd hε)
      (fun t ↦ halfStepHistoryO F hF τ ε M ℓ hτ hM hℓ x₀ hx₀_cont hx₀_lip hx₀_bd hε n
        (t - (n : ℝ) / 2))
      (Set.Icc (-3 / 2 : ℝ) ((n : ℝ) / 2)) := by
  intro t ht
  by_cases ht0 : t ≤ 0
  · rw [globalStateDepSol_of_nonpos F hF hτ hM hℓ x₀ hx₀_cont hx₀_lip hx₀_bd hε ht0]
    have hpref := halfStepHistoryO_eq_on_prefix F hF hτ hM hℓ x₀ hx₀_cont hx₀_lip hx₀_bd hε
      (Nat.zero_le n) ⟨ht.1, by simpa using ht0⟩
    simpa [halfStepHistoryO_zero] using hpref.symm
  · have hpos : 0 < t := lt_of_not_ge ht0
    rw [globalStateDepSol_of_pos F hF hτ hM hℓ x₀ hx₀_cont hx₀_lip hx₀_bd hε hpos]
    let m : ℕ := Nat.floor (2 * t) + 1
    have hlt_m : 2 * t < (m : ℝ) := by
      simpa [m, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (2 * t)
    have htm : t ∈ Set.Icc (-3 / 2 : ℝ) ((m : ℝ) / 2) := ⟨ht.1, by linarith⟩
    have hmN := halfStepHistoryO_eq_on_prefix F hF hτ hM hℓ x₀ hx₀_cont hx₀_lip hx₀_bd hε
      (le_max_left m n) htm
    have hnN := halfStepHistoryO_eq_on_prefix F hF hτ hM hℓ x₀ hx₀_cont hx₀_lip hx₀_bd hε
      (le_max_right m n) ht
    exact hmN.symm.trans hnN

/-- **Global state-dependent delay solution under uniform a priori bounds** (Section 3.1 Remark,
lines 837–846): if every `halfStepHistoryO ... m` remains bounded by `M` on `[-3/2, 0]`, then
`globalStateDepSol` defines a global solution on `[-3/2, ∞)` bounded by `M`. -/
theorem isGlobalStateDepDelaySol_of_bounded
    (hbound : ∀ m : ℕ, ∀ s ∈ Set.Icc (-3 / 2 : ℝ) 0,
      |halfStepHistoryO F hF τ ε M ℓ hτ hM hℓ x₀ hx₀_cont hx₀_lip hx₀_bd hε m s| ≤ M) :
    IsGlobalStateDepDelaySol F τ ε x₀
        (globalStateDepSol F hF τ ε M ℓ hτ hM hℓ x₀ hx₀_cont hx₀_lip hx₀_bd hε) ∧
      ∀ t ≥ -3 / 2,
        |globalStateDepSol F hF τ ε M ℓ hτ hM hℓ x₀ hx₀_cont hx₀_lip hx₀_bd hε t| ≤ M := by
  let g := globalStateDepSol F hF τ ε M ℓ hτ hM hℓ x₀ hx₀_cont hx₀_lip hx₀_bd hε
  have hg_bd : ∀ t ≥ -3 / 2, |g t| ≤ M := by
    intro t ht
    by_cases ht0 : t ≤ 0
    · dsimp only [g]
      rw [globalStateDepSol_of_nonpos F hF hτ hM hℓ x₀ hx₀_cont hx₀_lip hx₀_bd hε ht0]
      exact hx₀_bd t ⟨ht, ht0⟩
    · have hpos : 0 < t := lt_of_not_ge ht0
      dsimp only [g]
      rw [globalStateDepSol_of_pos F hF hτ hM hℓ x₀ hx₀_cont hx₀_lip hx₀_bd hε hpos]
      let m : ℕ := Nat.floor (2 * t) + 1
      have hfl : (Nat.floor (2 * t) : ℝ) ≤ 2 * t := Nat.floor_le (by positivity)
      have hlt : 2 * t < (m : ℝ) := by
        simpa [m, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (2 * t)
      have hmem : t - (m : ℝ) / 2 ∈ Set.Icc (-3 / 2 : ℝ) 0 := by
        have hm_eq : (m : ℝ) = (Nat.floor (2 * t) : ℝ) + 1 := by push_cast [m]; ring
        exact ⟨by linarith, by linarith⟩
      exact hbound m _ hmem
  have hK₀_nn : 0 ≤ supAbsOn M F := supAbsOn_nonneg (by linarith) F
  have hK₂ : 0 < M + τ * supAbsOn M F / 2 := by positivity
  have hM_le_K₂ : M ≤ M + τ * supAbsOn M F / 2 := by
    have : 0 ≤ τ * supAbsOn M F / 2 := by positivity
    linarith
  have hε₁ : |ε| ≤ 1 / (2 * (M + τ * supAbsOn M F / 2)) := eps_le_inv_two_K2 hε
  refine ⟨⟨?_, ?_, ?_, ?_⟩, hg_bd⟩
  · intro t ht
    let n : ℕ := Nat.floor (2 * max t 0) + 1
    have hlt_n : 2 * max t 0 < (n : ℝ) := by
      simpa [n, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (2 * max t 0)
    have ht_lt : t < (n : ℝ) / 2 := by
      have : t ≤ max t 0 := le_max_left t 0
      linarith
    have hsol := halfStepHistoryO_solves F hF hτ hM hℓ x₀ hx₀_cont hx₀_lip hx₀_bd hε n
      (fun k _ ↦ hbound k)
    have hc_n := hsol.1 t ⟨ht, ht_lt.le⟩
    have hnhd : Set.Icc (-3 / 2 : ℝ) ((n : ℝ) / 2) ∈ 𝓝[Set.Ici (-3 / 2)] t :=
      mem_nhdsWithin.mpr ⟨Set.Iio ((n : ℝ) / 2), isOpen_Iio, ht_lt,
        fun s ⟨hs1, hs2⟩ ↦ ⟨hs2, hs1.le⟩⟩
    have heq := globalStateDepSol_eqOn_prefix F hF hτ hM hℓ x₀ hx₀_cont hx₀_lip hx₀_bd hε n
    have hev : g =ᶠ[𝓝[Set.Ici (-3 / 2)] t]
        (fun s ↦ halfStepHistoryO F hF τ ε M ℓ hτ hM hℓ x₀ hx₀_cont hx₀_lip hx₀_bd hε n
          (s - (n : ℝ) / 2)) :=
      Filter.eventually_of_mem hnhd fun s hs ↦ heq hs
    exact (hc_n.mono_of_mem_nhdsWithin hnhd).congr_of_eventuallyEq hev (heq ⟨ht, ht_lt.le⟩)
  · intro t ht
    exact globalStateDepSol_of_nonpos F hF hτ hM hℓ x₀ hx₀_cont hx₀_lip hx₀_bd hε ht.2
  · have hsol1 := halfStepHistoryO_solves F hF hτ hM hℓ x₀ hx₀_cont hx₀_lip hx₀_bd hε 1
      (fun k _ ↦ hbound k)
    have hd0 := hsol1.2.2.1 (by norm_num)
    have hnhd : Set.Icc (0 : ℝ) ((1 : ℕ) / 2 : ℝ) ∈ 𝓝[Set.Ici 0] 0 :=
      Icc_mem_nhdsGE_of_mem ⟨le_rfl, by norm_num⟩
    have heq := globalStateDepSol_eqOn_prefix F hF hτ hM hℓ x₀ hx₀_cont hx₀_lip hx₀_bd hε 1
    have hev : g =ᶠ[𝓝[Set.Ici 0] 0]
        (fun s ↦ halfStepHistoryO F hF τ ε M ℓ hτ hM hℓ x₀ hx₀_cont hx₀_lip hx₀_bd hε 1
          (s - (1 : ℕ) / 2 : ℝ)) :=
      Filter.eventually_of_mem hnhd fun s hs ↦ heq ⟨by linarith [hs.1], hs.2⟩
    exact hd0.congr_of_eventuallyEq hev (heq ⟨by norm_num, by norm_num⟩)
  · intro t ht
    let n : ℕ := Nat.floor (2 * t) + 1
    have hlt_n : 2 * t < (n : ℝ) := by
      simpa [n, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (2 * t)
    have ht_lt : t < (n : ℝ) / 2 := by linarith
    have hsol := halfStepHistoryO_solves F hF hτ hM hℓ x₀ hx₀_cont hx₀_lip hx₀_bd hε n
      (fun k _ ↦ hbound k)
    have hd_n := hasDerivAt_of_isLocalStateDepDelaySol hsol ⟨ht, ht_lt⟩
    have heq := globalStateDepSol_eqOn_prefix F hF hτ hM hℓ x₀ hx₀_cont hx₀_lip hx₀_bd hε n
    have hnhd : Set.Icc (-3 / 2 : ℝ) ((n : ℝ) / 2) ∈ 𝓝 t := Icc_mem_nhds (by linarith) ht_lt
    have hev : g =ᶠ[𝓝 t]
        (fun s ↦ halfStepHistoryO F hF τ ε M ℓ hτ hM hℓ x₀ hx₀_cont hx₀_lip hx₀_bd hε n
          (s - (n : ℝ) / 2)) :=
      Filter.eventually_of_mem hnhd fun s hs ↦ heq hs
    have hgt_eq : g t =
        halfStepHistoryO F hF τ ε M ℓ hτ hM hℓ x₀ hx₀_cont hx₀_lip hx₀_bd hε n
          (t - (n : ℝ) / 2) :=
      heq ⟨by linarith, ht_lt.le⟩
    have hbd_t : |g t| ≤ M + τ * supAbsOn M F / 2 :=
      (hg_bd t (by linarith)).trans hM_le_K₂
    have harg_raw := delayArg_mem_Icc hK₂ hε₁ ⟨ht.le, ht_lt.le⟩ hbd_t
    have harg_mem : t - 1 + ε * g t ∈ Set.Icc (-3 / 2 : ℝ) ((n : ℝ) / 2) :=
      ⟨by linarith [harg_raw.1], by linarith [harg_raw.2]⟩
    have harg_eq :
        halfStepHistoryO F hF τ ε M ℓ hτ hM hℓ x₀ hx₀_cont hx₀_lip hx₀_bd hε n
            (t - 1 + ε *
              halfStepHistoryO F hF τ ε M ℓ hτ hM hℓ x₀ hx₀_cont hx₀_lip hx₀_bd hε n
                (t - (n : ℝ) / 2) - (n : ℝ) / 2) =
          g (t - 1 + ε * g t) := by
      rw [← hgt_eq]
      exact (heq harg_mem).symm
    have hd_g := hd_n.congr_of_eventuallyEq hev
    rw [harg_eq] at hd_g
    exact hd_g

end OrbitTheorems

end Papers.arxiv_2211_09914

end

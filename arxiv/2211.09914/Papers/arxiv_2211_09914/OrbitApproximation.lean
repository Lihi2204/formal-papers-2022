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
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2211_09914.Basic
public import Papers.arxiv_2211_09914.ChebyshevInterp
public import Papers.arxiv_2211_09914.Contraction
public import Papers.arxiv_2211_09914.FrictionContraction
public import Papers.arxiv_2211_09914.ReducedOperator

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Orbit Approximation and Glued Approximate Half-Step Solutions

Formalization of Section 4.3 (`\subsection{Constructing the orbit}`) of Mireles James, Motta,
and Naudot (*State dependent delay maps: numerical algorithms and dynamics of projections*,
`arXiv:2211.09914`), together with a joint non-vacuity theorem on `cubicIkedaF` ($F(u) = u - u^3$),
under standard Lean axioms:
1. Isometric widening embedding `widenC0LZeroFun` from `K₂ = M + τ K₀ / 2` to `K₂' = M + τ K₀`,
   and the widened operator `opOWide` on `C0LZeroFun (zIcc 0) (M + τ K₀) ℓ` preserving
   `halfStroboscopicO` (`opOWide_widen_halfStroboscopicO`) and contracting with factor `1 / 2`
   (`dist_opOWide_le`, Eq. `\eqref{neee}`).
2. Uniform Chebyshev interpolation error bound on `reducedIntegrand`
   (`exists_chebyshev_error_le_quarter_div_tau`, Eq. `\eqref{l-e1}`) and operator closeness
   `dist (opOWide ... w) (opOqOnFull ... w).1 ≤ ν / 4` (`dist_opOWide_opOqOnFull_le`, Eqs.
   `\eqref{l-e2}` and `\eqref{recalll}`).
3. Picard iteration convergence (`exists_iterate_opOq_dist_le`, Eq. `\eqref{f-e3}`) and full
   step orbit approximation `dist (widenC0LZeroFun hK ψ) yTilde.1 ≤ ν` and uniform bound
   `‖ψ.toContinuousMap - yTilde.1.toContinuousMap‖ ≤ ν / 2` (`step_orbit_approximation`, Eq.
   `\eqref{final}`).
4. Glued approximate step `approxStepSol` and half-step `approxHalfStep`, their continuity,
   `ℓ`-Lipschitz continuity, and exact half-step comparison `approxHalfStep_dist_exact_le`
   against `halfStepHistoryO ... 1`.
5. Joint non-vacuity `cubicIkeda_joint_nonvacuity` instantiating Proposition 1, repaired
   Proposition 2, `comp_deriv_bounds_of_contDiff`, repaired Lemma 2, repaired Proposition 3, and
   step approximation simultaneously on `cubicIkedaF` with non-constant `x₀(u) = u / 2`, `τ = 1`,
   `M = 2`, `a = 1`, `ℓ = 14`, and strictly positive `ε > 0`.

## Main declarations

* `Papers.arxiv_2211_09914.widenC0LZeroFun`, `Papers.arxiv_2211_09914.opOWide`,
  `Papers.arxiv_2211_09914.opOWide_widen_halfStroboscopicO`,
  `Papers.arxiv_2211_09914.dist_opOWide_le`: widened operator $\mathbb{O}_z^{\mathrm{wide}}$
  and Eq. `\eqref{neee}`.
* `Papers.arxiv_2211_09914.exists_chebyshev_error_le_quarter_div_tau`,
  `Papers.arxiv_2211_09914.dist_opOWide_opOqOnFull_le`,
  `Papers.arxiv_2211_09914.dist_opOWide_opOq_le`: Eqs. `\eqref{l-e1}`, `\eqref{l-e2}`, and
  `\eqref{recalll}`.
* `Papers.arxiv_2211_09914.exists_iterate_opOq_dist_le`,
  `Papers.arxiv_2211_09914.step_orbit_approximation`,
  `Papers.arxiv_2211_09914.step_orbit_approximation_from_C0LZeroFun`: Picard bound `\eqref{f-e3}`
  and step error bound `\eqref{final}`.
* `Papers.arxiv_2211_09914.approxStepSol`, `Papers.arxiv_2211_09914.approxHalfStep`,
  `Papers.arxiv_2211_09914.approxStepSol_continuousOn`,
  `Papers.arxiv_2211_09914.approxHalfStep_continuousOn`,
  `Papers.arxiv_2211_09914.approxStepSol_lipschitz`,
  `Papers.arxiv_2211_09914.approxHalfStep_lipschitz`,
  `Papers.arxiv_2211_09914.isLocalStateDepDelaySol_eq_halfStroboscopicO`,
  `Papers.arxiv_2211_09914.approxHalfStep_dist_exact_le`: glued approximate step $x_{1/2}$
  and exact orbit comparison.
* `Papers.arxiv_2211_09914.cubicIkeda_joint_nonvacuity`: joint non-vacuity witness on
  `cubicIkedaF`.

## Source correspondence

`vn_fm_jmj_arch.tex`, Section 4.3 (`\subsection{Constructing the
orbit}`, lines 2126–2266):
* Eq. `\eqref{l-e1}` (lines 2147–2157): `exists_chebyshev_error_le_quarter_div_tau`.
* Eqs. `\eqref{l-e2}` and `\eqref{recalll}` (lines 2164–2167, 2211–2217):
  `dist_opOWide_opOqOnFull_le`, `dist_opOWide_opOq_le`.
* Eq. `\eqref{f-e3}` (lines 2169–2184): `exists_iterate_opOq_dist_le`.
* Eqs. `\eqref{f2}`, `\eqref{neee}`, `\eqref{final}` (lines 2127–2251): `dist_opOWide_le`,
  `step_orbit_approximation`, `step_orbit_approximation_from_C0LZeroFun`.
* Glued approximate step $x_{1/2}$ (lines 2252–2266): `approxStepSol`, `approxHalfStep`,
  `approxStepSol_continuousOn`, `approxHalfStep_continuousOn`, `approxStepSol_lipschitz`,
  `approxHalfStep_lipschitz`, `approxHalfStep_dist_exact_le`.

## Formalization Notes

None beyond the Section 4.1–4.2 repairs documented in `ChebyshevInterp.lean` and
`ReducedOperator.lean` (propagated here via `exists_chebyshevInterpOp_error_le` and
`proposition_3_reduced_contraction`).
-/

public section

open Filter Set Topology
open scoped NNReal

namespace Papers.arxiv_2211_09914

/-! ### Isometric widening embedding and widened operator `opOWide` -/

/-- Isometric embedding `C0LZeroFun z₀ K₂ ℓ → C0LZeroFun z₀ K₂' ℓ` whenever `K₂ ≤ K₂'`,
used to compare `halfStroboscopicO` (bounded by `M + τ K₀ / 2`) with reduced polynomial
iterates in `C0LZeroFun (z₀) (M + τ K₀) ℓ`. -/
def widenC0LZeroFun {z₀ K₂ K₂' ℓ : ℝ} (hK : K₂ ≤ K₂') (w : C0LZeroFun z₀ K₂ ℓ) :
    C0LZeroFun z₀ K₂' ℓ where
  toContinuousMap := w.toContinuousMap
  mem_C0L := w.mem_C0L
  map_zero' := w.map_zero'
  abs_le' t := (w.abs_le t).trans hK

/-- Pointwise evaluation of `widenC0LZeroFun`. -/
@[grind =]
theorem widenC0LZeroFun_apply {z₀ K₂ K₂' ℓ : ℝ} (hK : K₂ ≤ K₂')
    (w : C0LZeroFun z₀ K₂ ℓ) (t : Set.Icc (0 : ℝ) (1 / 2)) :
    widenC0LZeroFun hK w t = w t := by
  rfl

/-- Underlying continuous map of `widenC0LZeroFun`. -/
@[simp, grind =]
theorem widenC0LZeroFun_toContinuousMap {z₀ K₂ K₂' ℓ : ℝ} (hK : K₂ ≤ K₂')
    (w : C0LZeroFun z₀ K₂ ℓ) :
    (widenC0LZeroFun hK w).toContinuousMap = w.toContinuousMap := by
  rfl

/-- `widenC0LZeroFun` is an isometric embedding with respect to the derivative supremum metric. -/
@[simp, grind =]
theorem dist_widenC0LZeroFun {z₀ K₂ K₂' ℓ : ℝ} (hK : K₂ ≤ K₂')
    (w₁ w₂ : C0LZeroFun z₀ K₂ ℓ) :
    dist (widenC0LZeroFun hK w₁) (widenC0LZeroFun hK w₂) = dist w₁ w₂ := by
  simp [C0LZeroFun.dist_def]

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

private lemma opOFun_mem_C0LSet_wide {F : ℝ → ℝ} (hF : Continuous F) {τ ε M ℓ : ℝ} (hτ : 0 < τ)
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
  exact (mul_le_mul_of_nonneg_left hbd hτ.le).trans hℓ

private lemma opOFun_abs_le_wide {F : ℝ → ℝ} (hF : Continuous F) {τ ε M : ℝ} (hτ : 0 < τ)
    (hM : 0 ≤ M) (zIcc : C(Set.Icc (-3 / 2 : ℝ) 0, ℝ))
    (hzM : ∀ t : Set.Icc (-3 / 2 : ℝ) 0, |zIcc t| ≤ M) (w : C(Set.Icc (0 : ℝ) (1 / 2), ℝ))
    (t : Set.Icc (0 : ℝ) (1 / 2)) :
    |opOFun F hF τ ε zIcc w t| ≤ M + τ * supAbsOn M F := by
  let g : ℝ → ℝ := fun s ↦ F (zIcc (Set.projIcc (-3 / 2) 0 (by norm_num)
    (s - 1 + ε * w (Set.projIcc 0 (1 / 2) (by norm_num) s))))
  have hg_cont : Continuous g :=
    hF.comp (zIcc.continuous.comp (continuous_projIcc.comp
      ((continuous_id.sub continuous_const).add
        (continuous_const.mul (w.continuous.comp continuous_projIcc)))))
  have hint_bd : |∫ s in (0 : ℝ)..t.1, g s| ≤ supAbsOn M F * t.1 := by
    refine (intervalIntegral.abs_integral_le_integral_abs t.2.1).trans ?_
    have hmono := intervalIntegral.integral_mono_on t.2.1
      (hg_cont.abs.intervalIntegrable 0 t.1)
      (intervalIntegrable_const (μ := MeasureTheory.volume))
      fun s _ ↦ abs_le_supAbsOn hF (hzM _)
    simpa [smul_eq_mul, mul_comm] using hmono
  have hK₀_nn : 0 ≤ supAbsOn M F := supAbsOn_nonneg hM F
  have ht_le : τ * (supAbsOn M F * t.1) ≤ τ * supAbsOn M F := by
    have ht1 : t.1 ≤ 1 := by linarith [t.2.2]
    calc τ * (supAbsOn M F * t.1) ≤ τ * (supAbsOn M F * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht1 hK₀_nn) hτ.le
      _ = τ * supAbsOn M F := by ring
  rw [opOFun_apply]
  calc |zIcc ⟨0, by norm_num⟩ + τ * ∫ s in (0 : ℝ)..t.1, g s|
      ≤ |zIcc ⟨0, by norm_num⟩| + |τ * ∫ s in (0 : ℝ)..t.1, g s| := abs_add_le _ _
    _ ≤ M + τ * (supAbsOn M F * t.1) := by
        rw [abs_mul, abs_of_pos hτ]
        exact add_le_add (hzM _) (mul_le_mul_of_nonneg_left hint_bd hτ.le)
    _ ≤ M + τ * supAbsOn M F := add_le_add le_rfl ht_le

/-- Widened operator $\mathbb{O}_z^{\mathrm{wide}}$ acting on the enlarged space
`C0LZeroFun (zIcc ⟨0, _⟩) (M + τ * supAbsOn M F) ℓ` shared with `opOqOnFull`. -/
noncomputable def opOWide (F : ℝ → ℝ) (hF : Continuous F) (τ ε : ℝ) {M ℓ : ℝ} (hτ : 0 < τ)
    (hM : 0 ≤ M) (hℓ : τ * supAbsOn M F ≤ ℓ) (zIcc : C(Set.Icc (-3 / 2 : ℝ) 0, ℝ))
    (hzM : ∀ t : Set.Icc (-3 / 2 : ℝ) 0, |zIcc t| ≤ M)
    (w : C0LZeroFun (zIcc ⟨0, by norm_num⟩) (M + τ * supAbsOn M F) ℓ) :
    C0LZeroFun (zIcc ⟨0, by norm_num⟩) (M + τ * supAbsOn M F) ℓ where
  toContinuousMap := opOFun F hF τ ε zIcc w.toContinuousMap
  mem_C0L := opOFun_mem_C0LSet_wide hF hτ hℓ zIcc hzM w.toContinuousMap
  map_zero' := by simp [opOFun_apply]
  abs_le' := opOFun_abs_le_wide hF hτ hM zIcc hzM w.toContinuousMap

/-- Pointwise evaluation of `opOWide`. -/
@[simp, grind =]
theorem opOWide_apply (F : ℝ → ℝ) (hF : Continuous F) (τ ε : ℝ) {M ℓ : ℝ} (hτ : 0 < τ)
    (hM : 0 ≤ M) (hℓ : τ * supAbsOn M F ≤ ℓ) (zIcc : C(Set.Icc (-3 / 2 : ℝ) 0, ℝ))
    (hzM : ∀ t : Set.Icc (-3 / 2 : ℝ) 0, |zIcc t| ≤ M)
    (w : C0LZeroFun (zIcc ⟨0, by norm_num⟩) (M + τ * supAbsOn M F) ℓ)
    (t : Set.Icc (0 : ℝ) (1 / 2)) :
    opOWide F hF τ ε hτ hM hℓ zIcc hzM w t =
      zIcc ⟨0, by norm_num⟩ + τ * ∫ s in (0 : ℝ)..t.1,
        F (zIcc (Set.projIcc (-3 / 2) 0 (by norm_num)
          (s - 1 + ε * w (Set.projIcc 0 (1 / 2) (by norm_num) s)))) :=
  opOFun_apply F hF τ ε zIcc w.toContinuousMap t

/-- Interior derivative formula for `opOWide ... w` on `(0, 1/2)`. -/
theorem hasDerivAt_opOWide (F : ℝ → ℝ) (hF : Continuous F) (τ ε : ℝ) {M ℓ : ℝ} (hτ : 0 < τ)
    (hM : 0 ≤ M) (hℓ : τ * supAbsOn M F ≤ ℓ) (zIcc : C(Set.Icc (-3 / 2 : ℝ) 0, ℝ))
    (hzM : ∀ t : Set.Icc (-3 / 2 : ℝ) 0, |zIcc t| ≤ M)
    (w : C0LZeroFun (zIcc ⟨0, by norm_num⟩) (M + τ * supAbsOn M F) ℓ)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    HasDerivAt
      (fun u ↦ opOWide F hF τ ε hτ hM hℓ zIcc hzM w (Set.projIcc 0 (1 / 2) (by norm_num) u))
      (τ * F (zIcc (Set.projIcc (-3 / 2) 0 (by norm_num)
        (t - 1 + ε * w ⟨t, ht.1.le, ht.2.le⟩))))
      t :=
  opOFun_proj_hasDerivAt F hF τ ε zIcc w.toContinuousMap ht

/-- The widened fixed point `widenC0LZeroFun hK ψ` of `opO` is a fixed point of `opOWide`. -/
theorem opOWide_widen_halfStroboscopicO (F : ℝ → ℝ) (hF : ContDiff ℝ 1 F) {τ ε M ℓ : ℝ}
    (hτ : 0 < τ) (hM : 1 < M) (hℓ : τ * supAbsOn M F ≤ ℓ)
    (zIcc : C(Set.Icc (-3 / 2 : ℝ) 0, ℝ))
    (hzM : ∀ t : Set.Icc (-3 / 2 : ℝ) 0, |zIcc t| ≤ M)
    (hc : ContractingWith (1 / 2 : ℝ≥0)
      (opO F hF.continuous τ ε hτ (by linarith) hℓ zIcc hzM))
    (hK : M + τ * supAbsOn M F / 2 ≤ M + τ * supAbsOn M F) :
    let ψ := halfStroboscopicO F hF hτ hM hℓ zIcc hzM hc
    opOWide F hF.continuous τ ε hτ (by linarith) hℓ zIcc hzM (widenC0LZeroFun hK ψ) =
      widenC0LZeroFun hK ψ := by
  intro ψ
  ext t
  change opOWide F hF.continuous τ ε hτ (by linarith) hℓ zIcc hzM (widenC0LZeroFun hK ψ) t =
    widenC0LZeroFun hK ψ t
  rw [opOWide_apply, widenC0LZeroFun_apply]
  exact (halfStroboscopicO_apply F hF hτ hM hℓ zIcc hzM hc t).symm

private lemma abs_F_sub_F_le {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F) {M : ℝ}
    {ξ₁ ξ₂ : ℝ} (hξ₁ : |ξ₁| ≤ M) (hξ₂ : |ξ₂| ≤ M) :
    |F ξ₁ - F ξ₂| ≤ supAbsOn M (deriv F) * |ξ₁ - ξ₂| := by
  have hdiff : ∀ ξ ∈ Set.Icc (-M) M, DifferentiableAt ℝ F ξ := fun ξ _ ↦
    (hF.differentiable (by norm_num)) ξ
  have hbd : ∀ ξ ∈ Set.Icc (-M) M, ‖deriv F ξ‖ ≤ supAbsOn M (deriv F) := fun ξ hξ ↦ by
    rw [Real.norm_eq_abs]
    exact abs_le_supAbsOn (hF.continuous_deriv (by norm_num)) (abs_le.mpr hξ)
  simpa [Real.norm_eq_abs] using (convex_Icc (-M) M).norm_image_sub_le_of_norm_deriv_le hdiff hbd
    (abs_le.mp hξ₂) (abs_le.mp hξ₁)

private lemma delayArg_mem_Icc_wide {K₂ ε : ℝ} (hK₂ : 0 < K₂) (hε : |ε| ≤ 1 / (2 * K₂))
    {s val : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) (1 / 2)) (hval : |val| ≤ K₂) :
    s - 1 + ε * val ∈ Set.Icc (-3 / 2 : ℝ) 0 := by
  have hprod : |ε * val| ≤ 1 / 2 := by
    rw [abs_mul]
    calc |ε| * |val| ≤ (1 / (2 * K₂)) * K₂ :=
          mul_le_mul hε hval (abs_nonneg val) (by positivity)
      _ = 1 / 2 := by field_simp [hK₂.ne']
  have habs := abs_le.mp hprod
  exact ⟨by linarith [hs.1], by linarith [hs.2]⟩

/-- Contraction estimate `\eqref{neee}` for `opOWide` on the enlarged space
`C0LZeroFun (zIcc ⟨0, _⟩) (M + τ * supAbsOn M F) ℓ`:
`dist (opOWide ... w₁) (opOWide ... w₂) ≤ (1 / 2) * dist w₁ w₂`. -/
theorem dist_opOWide_le (F : ℝ → ℝ) (hF : ContDiff ℝ 1 F) (τ ε : ℝ) {M ℓ : ℝ} (hτ : 0 < τ)
    (hM : 0 < M) (hℓ : τ * supAbsOn M F ≤ ℓ) (zIcc : C(Set.Icc (-3 / 2 : ℝ) 0, ℝ))
    (hzL : zIcc ∈ C0LSet (-3 / 2) 0 (by norm_num) ℓ)
    (hzM : ∀ t : Set.Icc (-3 / 2 : ℝ) 0, |zIcc t| ≤ M)
    (hε₁ : |ε| ≤ 1 / (2 * (M + τ * supAbsOn M F)))
    (hε₂ : |ε| * τ * ℓ * supAbsOn M (deriv F) ≤ 1)
    (w₁ w₂ : C0LZeroFun (zIcc ⟨0, by norm_num⟩) (M + τ * supAbsOn M F) ℓ) :
    dist (opOWide F hF.continuous τ ε hτ hM.le hℓ zIcc hzM w₁)
        (opOWide F hF.continuous τ ε hτ hM.le hℓ zIcc hzM w₂) ≤
      (1 / 2 : ℝ) * dist w₁ w₂ := by
  have hK₀_nn : 0 ≤ supAbsOn M F := supAbsOn_nonneg hM.le F
  have hK₂ : 0 < M + τ * supAbsOn M F := by positivity
  have hK₁_nn : 0 ≤ supAbsOn M (deriv F) := supAbsOn_nonneg hM.le (deriv F)
  have hℓ_nn : 0 ≤ ℓ := le_trans (mul_nonneg hτ.le hK₀_nn) hℓ
  have h_fac :
      dist (opOWide F hF.continuous τ ε hτ hM.le hℓ zIcc hzM w₁)
          (opOWide F hF.continuous τ ε hτ hM.le hℓ zIcc hzM w₂) ≤
        (|ε| * τ * ℓ * supAbsOn M (deriv F) / 2) * dist w₁ w₂ := by
    refine (C0LZeroFun.dist_le_iff _ _).mpr fun t ht ↦ ?_
    rw [C0LZeroFun.deriv_sub _ _ ht]
    have hd₁ := hasDerivAt_opOWide F hF.continuous τ ε hτ hM.le hℓ zIcc hzM w₁ ht
    have hd₂ := hasDerivAt_opOWide F hF.continuous τ ε hτ hM.le hℓ zIcc hzM w₂ ht
    rw [hd₁.deriv, hd₂.deriv, ← mul_sub, abs_mul, abs_of_pos hτ]
    let tIcc : Set.Icc (0 : ℝ) (1 / 2) := ⟨t, ht.1.le, ht.2.le⟩
    have hm₁ := delayArg_mem_Icc_wide hK₂ hε₁ tIcc.2 (w₁.abs_le tIcc)
    have hm₂ := delayArg_mem_Icc_wide hK₂ hε₁ tIcc.2 (w₂.abs_le tIcc)
    let p₁ : Set.Icc (-3 / 2 : ℝ) 0 := ⟨t - 1 + ε * w₁ tIcc, hm₁⟩
    let p₂ : Set.Icc (-3 / 2 : ℝ) 0 := ⟨t - 1 + ε * w₂ tIcc, hm₂⟩
    have hp₁ : Set.projIcc (-3 / 2) 0 (by norm_num) (t - 1 + ε * w₁ tIcc) = p₁ :=
      Set.projIcc_of_mem (by norm_num) hm₁
    have hp₂ : Set.projIcc (-3 / 2) 0 (by norm_num) (t - 1 + ε * w₂ tIcc) = p₂ :=
      Set.projIcc_of_mem (by norm_num) hm₂
    rw [hp₁, hp₂]
    have hF_lip := abs_F_sub_F_le hF (hzM p₁) (hzM p₂)
    have hz_lip := lipschitz_of_mem_C0LSet hzL p₁ p₂
    have hp_diff : |p₁.1 - p₂.1| = |ε| * |w₁ tIcc - w₂ tIcc| := by
      have hsub : p₁.1 - p₂.1 = ε * (w₁ tIcc - w₂ tIcc) := by dsimp [p₁, p₂]; ring
      rw [hsub, abs_mul]
    have hw_diff := C0LZeroFun.abs_sub_le_half_dist w₁ w₂ tIcc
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
  refine h_fac.trans (mul_le_mul_of_nonneg_right ?_ dist_nonneg)
  linarith

/-! ### Uniform Chebyshev bound `\eqref{l-e1}` and operator closeness `\eqref{l-e2}` -/

private lemma delayArg_mem_Ioo_wide {K₂ ε : ℝ} (hK₂ : 0 < K₂) (hε : |ε| ≤ 1 / (2 * K₂))
    {t val : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hval : |val| ≤ K₂) :
    t - 1 + ε * val ∈ Set.Ioo (-3 / 2 : ℝ) 0 := by
  have hprod : |ε * val| ≤ 1 / 2 := by
    rw [abs_mul]
    calc |ε| * |val| ≤ (1 / (2 * K₂)) * K₂ :=
          mul_le_mul hε hval (abs_nonneg val) (by positivity)
      _ = 1 / 2 := by field_simp [hK₂.ne']
  have habs := abs_le.mp hprod
  exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

private lemma reducedIntegrand_mem_C0LSet_uniform {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F)
    {τ ε M ℓ : ℝ} (hτ : 0 < τ) (hM : 0 < M) (hℓ : 2 * τ * supAbsOn M F ≤ ℓ)
    (zIcc : C(Set.Icc (-3 / 2 : ℝ) 0, ℝ))
    (hzL : zIcc ∈ C0LSet (-3 / 2 : ℝ) 0 (by norm_num) ℓ)
    (hzM : ∀ t : Set.Icc (-3 / 2 : ℝ) 0, |zIcc t| ≤ M)
    (hε : |ε| ≤ 1 / (2 * (M + τ * supAbsOn M F)))
    (w : C0LZeroFun (zIcc ⟨0, by norm_num⟩) (M + τ * supAbsOn M F) ℓ) :
    reducedIntegrand F hF.continuous ε zIcc w.toContinuousMap ∈
      C0LSet 0 (1 / 2) (by norm_num)
        (supAbsOn M (deriv F) * ℓ * (1 + ℓ / (2 * (M + τ * supAbsOn M F)))) := by
  have hK₀_nn : 0 ≤ supAbsOn M F := supAbsOn_nonneg hM.le F
  have hK₂ : 0 < M + τ * supAbsOn M F := by positivity
  have hℓ_nn : 0 ≤ ℓ := le_trans (by positivity) hℓ
  have hK₁_nn : 0 ≤ supAbsOn M (deriv F) := supAbsOn_nonneg hM.le (deriv F)
  have hF_diff : Differentiable ℝ F := hF.differentiable (by norm_num)
  have hF₁_cont : Continuous (deriv F) := hF.continuous_deriv (by norm_num)
  rw [mem_C0LSet_iff]
  intro t ht
  let pIcc0 : ℝ → Set.Icc (0 : ℝ) (1 / 2) := Set.projIcc 0 (1 / 2) (by norm_num)
  let pIccZ : ℝ → Set.Icc (-3 / 2 : ℝ) 0 := Set.projIcc (-3 / 2 : ℝ) 0 (by norm_num)
  let wExt : ℝ → ℝ := fun s ↦ w.toContinuousMap (pIcc0 s)
  let W : ℝ → ℝ := fun s ↦ s - 1 + ε * wExt s
  let zExt : ℝ → ℝ := fun u ↦ zIcc (pIccZ u)
  have hw_mem := (mem_C0LSet_iff.mp w.mem_C0L) t ht
  have hW_deriv : HasDerivAt W (1 + ε * deriv wExt t) t := by
    simpa [W, wExt] using ((hasDerivAt_id t).sub_const 1).fun_add (hw_mem.1.hasDerivAt.const_mul ε)
  let tIcc : Set.Icc (0 : ℝ) (1 / 2) := ⟨t, ht.1.le, ht.2.le⟩
  have htIcc : pIcc0 t = tIcc := Set.projIcc_of_mem (by norm_num) ⟨ht.1.le, ht.2.le⟩
  have hW_mem : W t ∈ Set.Ioo (-3 / 2 : ℝ) 0 := by
    dsimp [W, wExt]
    rw [htIcc]
    exact delayArg_mem_Ioo_wide hK₂ hε ht (w.abs_le tIcc)
  have hz_mem := (mem_C0LSet_iff.mp hzL) (W t) hW_mem
  have hcomp := (hF_diff (zExt (W t))).hasDerivAt.comp t (hz_mem.1.hasDerivAt.comp t hW_deriv)
  have hev : (fun s ↦ reducedIntegrand F hF.continuous ε zIcc w.toContinuousMap (pIcc0 s)) =ᶠ[𝓝 t]
      fun s ↦ F (zExt (W s)) := by
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
    have hps : (pIcc0 s).1 = s := by dsimp [pIcc0]; rw [Set.projIcc_of_mem (by norm_num) hs]
    rw [reducedIntegrand_apply, hps]
  have hfinal := hcomp.congr_of_eventuallyEq hev
  refine ⟨hfinal.differentiableAt, ?_⟩
  rw [hfinal.deriv, abs_mul, abs_mul]
  have hF1_bd : |deriv F (zExt (W t))| ≤ supAbsOn M (deriv F) :=
    abs_le_supAbsOn hF₁_cont (hzM (pIccZ (W t)))
  have hW'_bd : |1 + ε * deriv wExt t| ≤ 1 + ℓ / (2 * (M + τ * supAbsOn M F)) := by
    have hm : |ε * deriv wExt t| ≤ ℓ / (2 * (M + τ * supAbsOn M F)) := by
      rw [abs_mul]
      calc |ε| * |deriv wExt t| ≤ (1 / (2 * (M + τ * supAbsOn M F))) * ℓ :=
            mul_le_mul hε hw_mem.2 (abs_nonneg _) (by positivity)
        _ = ℓ / (2 * (M + τ * supAbsOn M F)) := by ring
    exact (abs_add_le _ _).trans (by rw [abs_one]; linarith)
  calc |deriv F (zExt (W t))| * (|deriv zExt (W t)| * |1 + ε * deriv wExt t|)
      ≤ supAbsOn M (deriv F) * (ℓ * (1 + ℓ / (2 * (M + τ * supAbsOn M F)))) :=
        mul_le_mul hF1_bd (mul_le_mul hz_mem.2 hW'_bd (abs_nonneg _) hℓ_nn) (by positivity) hK₁_nn
    _ = supAbsOn M (deriv F) * ℓ * (1 + ℓ / (2 * (M + τ * supAbsOn M F))) := by ring

/-- **Uniform Chebyshev error bound** `\eqref{l-e1}`: for any tolerance `ν > 0`, there exists a
polynomial order `q₀ ≥ 2` independent of `ε` and `w` such that for all `q ≥ q₀`,
`|ε| ≤ 1 / (2 * (M + τ * supAbsOn M F))`, and `w ∈ C0LZeroFun (zIcc ⟨0, _⟩) (M + τ K₀) ℓ`,
`‖chebyshevInterpOp (q - 1) (reducedIntegrand ...) - reducedIntegrand ...‖ ≤ ν / (4 * τ)`. -/
theorem exists_chebyshev_error_le_quarter_div_tau (F : ℝ → ℝ) (hF : ContDiff ℝ 1 F)
    {τ M ℓ ν : ℝ} (hτ : 0 < τ) (hM : 0 < M) (hℓ : 2 * τ * supAbsOn M F ≤ ℓ)
    (zIcc : C(Set.Icc (-3 / 2 : ℝ) 0, ℝ))
    (hzL : zIcc ∈ C0LSet (-3 / 2 : ℝ) 0 (by norm_num) ℓ)
    (hzM : ∀ t : Set.Icc (-3 / 2 : ℝ) 0, |zIcc t| ≤ M) (hν : 0 < ν) :
    ∃ q₀ : ℕ, 2 ≤ q₀ ∧ ∀ q : ℕ, q₀ ≤ q → ∀ ε : ℝ,
      |ε| ≤ 1 / (2 * (M + τ * supAbsOn M F)) →
      ∀ w : C0LZeroFun (zIcc ⟨0, by norm_num⟩) (M + τ * supAbsOn M F) ℓ,
        ‖chebyshevInterpOp (q - 1) (reducedIntegrand F hF.continuous ε zIcc w.toContinuousMap) -
          reducedIntegrand F hF.continuous ε zIcc w.toContinuousMap‖ ≤ ν / (4 * τ) := by
  have hK₀_nn : 0 ≤ supAbsOn M F := supAbsOn_nonneg hM.le F
  have hK₂ : 0 < M + τ * supAbsOn M F := by positivity
  have hℓ_nn : 0 ≤ ℓ := le_trans (by positivity) hℓ
  have hK₁_nn : 0 ≤ supAbsOn M (deriv F) := supAbsOn_nonneg hM.le (deriv F)
  let L_G : ℝ := supAbsOn M (deriv F) * ℓ * (1 + ℓ / (2 * (M + τ * supAbsOn M F)))
  have hL_G_nn : 0 ≤ L_G := by dsimp [L_G]; positivity
  obtain ⟨q'₀, hq'₀, hbd⟩ :=
    exists_chebyshevInterpOp_error_le hL_G_nn (div_pos hν (by positivity : 0 < 4 * τ))
  refine ⟨q'₀ + 1, by omega, fun q hq ε hε w ↦ ?_⟩
  have hG_mem := reducedIntegrand_mem_C0LSet_uniform hF hτ hM hℓ zIcc hzL hzM hε w
  exact hbd (q - 1) (by omega) _ hG_mem

/-- **Operator closeness** (`\eqref{l-e2}`, `\eqref{recalll}`): if the Chebyshev interpolation
error on `reducedIntegrand ... w` is at most `ν / (4 * τ)`, then
`dist (opOWide ... w) (opOqOnFull ... w).1 ≤ ν / 4`. -/
theorem dist_opOWide_opOqOnFull_le (F : ℝ → ℝ) (hF : Continuous F) (q : ℕ) (τ ε : ℝ)
    {M ℓ ν : ℝ} (hq : 2 ≤ q) (hτ : 0 < τ) (hM : 0 ≤ M) (hℓ : τ * supAbsOn M F ≤ ℓ)
    (zIcc : C(Set.Icc (-3 / 2 : ℝ) 0, ℝ))
    (hzM : ∀ t : Set.Icc (-3 / 2 : ℝ) 0, |zIcc t| ≤ M)
    (hinv : ∀ w : C0LZeroFun (zIcc ⟨0, by norm_num⟩) (M + τ * supAbsOn M F) ℓ,
      opOqFun F hF q τ ε zIcc w.toContinuousMap ∈
        C0LZeroSet (zIcc ⟨0, by norm_num⟩) (M + τ * supAbsOn M F) ℓ)
    (w : C0LZeroFun (zIcc ⟨0, by norm_num⟩) (M + τ * supAbsOn M F) ℓ)
    (herr : ‖chebyshevInterpOp (q - 1) (reducedIntegrand F hF ε zIcc w.toContinuousMap) -
      reducedIntegrand F hF ε zIcc w.toContinuousMap‖ ≤ ν / (4 * τ)) :
    dist (opOWide F hF τ ε hτ hM hℓ zIcc hzM w)
        (opOqOnFull F hF q τ ε hq zIcc hinv w).1 ≤ ν / 4 := by
  refine (C0LZeroFun.dist_le_iff _ _).mpr fun t ht ↦ ?_
  rw [C0LZeroFun.deriv_sub _ _ ht]
  have hd_wide := hasDerivAt_opOWide F hF τ ε hτ hM hℓ zIcc hzM w ht
  have hd_oqfun := hasDerivAt_opOqFun F hF q τ ε zIcc w.toContinuousMap ht
  have heq_on : (fun u ↦ (opOqOnFull F hF q τ ε hq zIcc hinv w).1.toContinuousMap
      (Set.projIcc 0 (1 / 2) (by norm_num) u)) =
      (fun u ↦ opOqFun F hF q τ ε zIcc w.toContinuousMap
        (Set.projIcc 0 (1 / 2) (by norm_num) u)) := by
    ext u
    have h1 := opOqOnFull_apply F hF q τ ε hq zIcc hinv w (Set.projIcc 0 (1 / 2) (by norm_num) u)
    have h2 := opOqFun_apply F hF q τ ε zIcc w.toContinuousMap
      (Set.projIcc 0 (1 / 2) (by norm_num) u)
    rw [C0LZeroFun.map_zero] at h2
    exact h1.trans h2.symm
  have hd_oq : HasDerivAt
      (fun u ↦ (opOqOnFull F hF q τ ε hq zIcc hinv w).1.toContinuousMap
        (Set.projIcc 0 (1 / 2) (by norm_num) u))
      (τ * chebyshevInterpOp (q - 1) (reducedIntegrand F hF ε zIcc w.toContinuousMap)
        ⟨t, ht.1.le, ht.2.le⟩) t := by
    rwa [heq_on]
  rw [hd_wide.deriv, hd_oq.deriv, ← mul_sub, abs_mul, abs_of_pos hτ]
  let tIcc : Set.Icc (0 : ℝ) (1 / 2) := ⟨t, ht.1.le, ht.2.le⟩
  have hG_eq : F (zIcc (Set.projIcc (-3 / 2) 0 (by norm_num) (t - 1 + ε * w tIcc))) =
      reducedIntegrand F hF ε zIcc w.toContinuousMap tIcc := by
    rw [reducedIntegrand_apply]
  rw [hG_eq]
  have hpt : |reducedIntegrand F hF ε zIcc w.toContinuousMap tIcc -
      chebyshevInterpOp (q - 1) (reducedIntegrand F hF ε zIcc w.toContinuousMap) tIcc| ≤
      ‖chebyshevInterpOp (q - 1) (reducedIntegrand F hF ε zIcc w.toContinuousMap) -
        reducedIntegrand F hF ε zIcc w.toContinuousMap‖ := by
    rw [abs_sub_comm]
    simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm
      (chebyshevInterpOp (q - 1) (reducedIntegrand F hF ε zIcc w.toContinuousMap) -
        reducedIntegrand F hF ε zIcc w.toContinuousMap) tIcc
  calc τ * |reducedIntegrand F hF ε zIcc w.toContinuousMap tIcc -
        chebyshevInterpOp (q - 1) (reducedIntegrand F hF ε zIcc w.toContinuousMap) tIcc|
      ≤ τ * (ν / (4 * τ)) := mul_le_mul_of_nonneg_left (hpt.trans herr) hτ.le
    _ = ν / 4 := by field_simp [hτ.ne']

/-- Specialization of `dist_opOWide_opOqOnFull_le` to elements `f : ReducedC0LZeroFun ... q`
and the reduced operator `opOq`. -/
theorem dist_opOWide_opOq_le (F : ℝ → ℝ) (hF : Continuous F) (q : ℕ) (τ ε : ℝ)
    {M ℓ ν : ℝ} (hq : 2 ≤ q) (hτ : 0 < τ) (hM : 0 ≤ M) (hℓ : τ * supAbsOn M F ≤ ℓ)
    (zIcc : C(Set.Icc (-3 / 2 : ℝ) 0, ℝ))
    (hzM : ∀ t : Set.Icc (-3 / 2 : ℝ) 0, |zIcc t| ≤ M)
    (hinv : ∀ w : C0LZeroFun (zIcc ⟨0, by norm_num⟩) (M + τ * supAbsOn M F) ℓ,
      opOqFun F hF q τ ε zIcc w.toContinuousMap ∈
        C0LZeroSet (zIcc ⟨0, by norm_num⟩) (M + τ * supAbsOn M F) ℓ)
    (f : ReducedC0LZeroFun (zIcc ⟨0, by norm_num⟩) (M + τ * supAbsOn M F) ℓ q)
    (herr : ‖chebyshevInterpOp (q - 1) (reducedIntegrand F hF ε zIcc f.1.toContinuousMap) -
      reducedIntegrand F hF ε zIcc f.1.toContinuousMap‖ ≤ ν / (4 * τ)) :
    dist (opOWide F hF τ ε hτ hM hℓ zIcc hzM f.1)
        (opOq F hF q τ ε hq zIcc hinv f).1 ≤ ν / 4 := by
  have heq : opOq F hF q τ ε hq zIcc hinv f = opOqOnFull F hF q τ ε hq zIcc hinv f.1 := by
    ext t
    exact (opOq_apply F hF q τ ε hq zIcc hinv f t).trans
      (opOqOnFull_apply F hF q τ ε hq zIcc hinv f.1 t).symm
  rw [heq]
  exact dist_opOWide_opOqOnFull_le F hF q τ ε hq hτ hM hℓ zIcc hzM hinv f.1 herr

/-! ### Picard iteration `\eqref{f-e3}` and step approximation `\eqref{final}` -/

/-- **Picard iteration Cauchy step bound** (`\eqref{f-e3}`): for any `1 / 2`-contraction `T` on
a metric space `α`, any initial guess `f₀ : α`, and any `ν > 0`, there exists `m ≥ 1` such that
`dist (T (T^[n] f₀)) (T^[n] f₀) ≤ ν / 4` (and `dist (T^[n + 1] f₀) (T^[n] f₀) ≤ ν / 4`) for
all `n ≥ m`. -/
theorem exists_iterate_opOq_dist_le {α : Type*} [MetricSpace α] {T : α → α}
    (hc : ContractingWith (1 / 2 : ℝ≥0) T) (f₀ : α) {ν : ℝ} (hν : 0 < ν) :
    ∃ m : ℕ, 1 ≤ m ∧ ∀ n : ℕ, m ≤ n →
      dist (T (T^[n] f₀)) (T^[n] f₀) ≤ ν / 4 ∧ dist (T^[n + 1] f₀) (T^[n] f₀) ≤ ν / 4 := by
  have hpow : ∀ n : ℕ, dist (T (T^[n] f₀)) (T^[n] f₀) ≤ (1 / 2 : ℝ) ^ n * dist (T f₀) f₀ := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
        rw [Function.iterate_succ_apply']
        have hstep : dist (T (T (T^[k] f₀))) (T (T^[k] f₀)) ≤
            (1 / 2 : ℝ) * dist (T (T^[k] f₀)) (T^[k] f₀) := by
          simpa using hc.dist_le_mul (T (T^[k] f₀)) (T^[k] f₀)
        calc dist (T (T (T^[k] f₀))) (T (T^[k] f₀))
            ≤ (1 / 2 : ℝ) * dist (T (T^[k] f₀)) (T^[k] f₀) := hstep
          _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ k * dist (T f₀) f₀) :=
              mul_le_mul_of_nonneg_left ih (by norm_num)
          _ = (1 / 2 : ℝ) ^ (k + 1) * dist (T f₀) f₀ := by rw [pow_succ']; ring
  have hlim : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n * dist (T f₀) f₀) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
      (by norm_num) (by norm_num)).mul_const (dist (T f₀) f₀)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually (Iic_mem_nhds (by positivity : 0 < ν / 4)))
  refine ⟨max N 1, le_max_right N 1, fun n hn ↦ ?_⟩
  have hbd : dist (T (T^[n] f₀)) (T^[n] f₀) ≤ ν / 4 :=
    (hpow n).trans (hN n ((le_max_left N 1).trans hn))
  refine ⟨hbd, ?_⟩
  simpa [Function.iterate_succ_apply'] using hbd

/-- **Step orbit approximation** (`\eqref{f2}`, `\eqref{neee}`, `\eqref{recalll}`,
`\eqref{final}`): under the hypotheses of Proposition 3 and any tolerance `ν > 0`, there exists
`q₁ ≥ 2` such that for all `q ≥ q₁`, `|ε| ≤ ε₀`, and initial polynomial guess `f₀`, the
Picard iterates `yTilde = (opOq ...)^[n] f₀` approximate `ψ = halfStroboscopicO ...` within
`ν` in `dist` and `ν / 2` in uniform norm `‖·‖` for all sufficiently large `n ≥ m`. -/
theorem step_orbit_approximation (F : ℝ → ℝ) (hF : ContDiff ℝ 2 F) {τ M ℓ : ℝ}
    (hτ : 0 < τ) (hM : 1 < M) (hℓ : 2 * τ * supAbsOn M F ≤ ℓ)
    (zIcc : C(Set.Icc (-3 / 2 : ℝ) 0, ℝ))
    (hzL : zIcc ∈ C0LSet (-3 / 2) 0 (by norm_num) ℓ)
    (hzM : ∀ t : Set.Icc (-3 / 2 : ℝ) 0, |zIcc t| ≤ M)
    (hH_diff₁ : ∀ u ∈ Set.Ioo (-3 / 2 : ℝ) 0,
      DifferentiableAt ℝ (fun s ↦ F (zIcc (Set.projIcc (-3 / 2 : ℝ) 0 (by norm_num) s))) u)
    (hH_diff₂ : ∀ u ∈ Set.Ioo (-3 / 2 : ℝ) 0,
      DifferentiableAt ℝ
        (deriv (fun s ↦ F (zIcc (Set.projIcc (-3 / 2 : ℝ) 0 (by norm_num) s)))) u)
    {l₁ l₂ : ℝ}
    (hl₁ : ∀ u ∈ Set.Ioo (-3 / 2 : ℝ) 0,
      |deriv (fun s ↦ F (zIcc (Set.projIcc (-3 / 2 : ℝ) 0 (by norm_num) s))) u| ≤ l₁)
    (hl₂ : ∀ u ∈ Set.Ioo (-3 / 2 : ℝ) 0,
      |deriv (deriv (fun s ↦ F (zIcc (Set.projIcc (-3 / 2 : ℝ) 0 (by norm_num) s)))) u| ≤ l₂)
    {ε₀ ν : ℝ} (hε₀_pos : 0 < ε₀) (hε₀_dom : ε₀ ≤ 1 / (2 * (M + τ * supAbsOn M F)))
    (hε₀_contr : ε₀ * τ * ℓ * supAbsOn M (deriv F) < 1) (hν : 0 < ν) :
    let hℓO : τ * supAbsOn M F ≤ ℓ := by
      have hk := supAbsOn_nonneg (by linarith : 0 ≤ M) F
      have htp : 0 ≤ τ * supAbsOn M F := mul_nonneg hτ.le hk
      linarith [show 2 * τ * supAbsOn M F = 2 * (τ * supAbsOn M F) by ring]
    let hK : M + τ * supAbsOn M F / 2 ≤ M + τ * supAbsOn M F := by
      have hk := supAbsOn_nonneg (by linarith : 0 ≤ M) F
      have htp : 0 ≤ τ * supAbsOn M F := mul_nonneg hτ.le hk
      linarith
    ∃ q₁ : ℕ, 2 ≤ q₁ ∧ ∀ q : ℕ, q₁ ≤ q → ∀ ε : ℝ, |ε| ≤ ε₀ →
      ∃ (hq : 2 ≤ q)
        (hcO : ContractingWith (1 / 2 : ℝ≥0)
          (opO F hF.continuous τ ε hτ (by linarith) hℓO zIcc hzM))
        (hinv : ∀ w : C0LZeroFun (zIcc ⟨0, by norm_num⟩) (M + τ * supAbsOn M F) ℓ,
          opOqFun F hF.continuous q τ ε zIcc w.toContinuousMap ∈
            C0LZeroSet (zIcc ⟨0, by norm_num⟩) (M + τ * supAbsOn M F) ℓ),
        ContractingWith (1 / 2 : ℝ≥0) (opOq F hF.continuous q τ ε hq zIcc hinv) ∧
        let ψ := halfStroboscopicO F (hF.of_le (by norm_num)) hτ hM hℓO zIcc hzM hcO
        ∀ f₀ : ReducedC0LZeroFun (zIcc ⟨0, by norm_num⟩) (M + τ * supAbsOn M F) ℓ q,
          ∃ m : ℕ, 1 ≤ m ∧ ∀ n : ℕ, m ≤ n →
            let yTilde := (opOq F hF.continuous q τ ε hq zIcc hinv)^[n] f₀
            dist (widenC0LZeroFun hK ψ) yTilde.1 ≤ ν ∧
              ‖ψ.toContinuousMap - yTilde.1.toContinuousMap‖ ≤ ν / 2 := by
  intro hℓO hK
  have hF₁ : ContDiff ℝ 1 F := hF.of_le (by norm_num)
  have hK₀_nn : 0 ≤ supAbsOn M F := supAbsOn_nonneg (by linarith) F
  have hK₁_nn : 0 ≤ supAbsOn M (deriv F) := supAbsOn_nonneg (by linarith) (deriv F)
  have hℓ_nn : 0 ≤ ℓ := le_trans (by positivity) hℓ
  obtain ⟨_, q_p3, hq_p3_ge, hp3⟩ := proposition_3_reduced_contraction F hF hτ hM hℓ zIcc hzL hzM
    hH_diff₁ hH_diff₂ hl₁ hl₂ hε₀_pos hε₀_dom hε₀_contr
  obtain ⟨q₀, hq₀_ge, hcheb⟩ := exists_chebyshev_error_le_quarter_div_tau F hF₁ hτ (by linarith)
    hℓ zIcc hzL hzM hν
  have hp1 := proposition_1_contraction_explicit F hF₁ hτ hM hℓO zIcc hzL hzM
  refine ⟨max q_p3 q₀, le_trans hq_p3_ge (le_max_left _ _), fun q hq ε hε ↦ ?_⟩
  have hq2 : 2 ≤ q := le_trans hq_p3_ge ((le_max_left q_p3 q₀).trans hq)
  have hε_dom : |ε| ≤ 1 / (2 * (M + τ * supAbsOn M F)) := hε.trans hε₀_dom
  have hε_contr : |ε| * τ * ℓ * supAbsOn M (deriv F) ≤ 1 := by
    have hmul : |ε| * (τ * ℓ * supAbsOn M (deriv F)) ≤ ε₀ * (τ * ℓ * supAbsOn M (deriv F)) :=
      mul_le_mul_of_nonneg_right hε (by positivity)
    linarith [hε₀_contr]
  have hε_p1 : |ε| ≤ if τ * ℓ * supAbsOn M (deriv F) = 0 then
      1 / (2 * (M + τ * supAbsOn M F / 2))
    else min (1 / (2 * (M + τ * supAbsOn M F / 2)))
      (1 / (τ * ℓ * supAbsOn M (deriv F))) := by
    have hdom_le : 1 / (2 * (M + τ * supAbsOn M F)) ≤ 1 / (2 * (M + τ * supAbsOn M F / 2)) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    split_ifs with hzero
    · exact hε_dom.trans hdom_le
    · have hprod_pos : 0 < τ * ℓ * supAbsOn M (deriv F) :=
        lt_of_le_of_ne (by positivity) (Ne.symm hzero)
      refine le_min (hε_dom.trans hdom_le) ?_
      exact (le_div_iff₀ hprod_pos).mpr (by simpa [mul_assoc] using hε_contr)
  have hcO : ContractingWith (1 / 2 : ℝ≥0)
      (opO F hF.continuous τ ε hτ (by linarith) hℓO zIcc hzM) := hp1.2 ε hε_p1
  have hp3q := hp3 q ((le_max_left q_p3 q₀).trans hq) ε hε
  have hinv := hp3q.1
  have hcOq := hp3q.2 hq2 hinv
  refine ⟨hq2, hcO, hinv, hcOq, fun f₀ ↦ ?_⟩
  obtain ⟨m, hm_ge, hm_dist⟩ := exists_iterate_opOq_dist_le hcOq f₀ hν
  refine ⟨m, hm_ge, fun n hn ↦ ?_⟩
  let ψ := halfStroboscopicO F hF₁ hτ hM hℓO zIcc hzM hcO
  let yTilde := (opOq F hF.continuous q τ ε hq2 zIcc hinv)^[n] f₀
  let O := opOWide F hF₁.continuous τ ε hτ (by linarith) hℓO zIcc hzM
  have hfix : O (widenC0LZeroFun hK ψ) = widenC0LZeroFun hK ψ :=
    opOWide_widen_halfStroboscopicO F hF₁ hτ hM hℓO zIcc hzM hcO hK
  have hneee : dist (O (widenC0LZeroFun hK ψ)) (O yTilde.1) ≤
      (1 / 2 : ℝ) * dist (widenC0LZeroFun hK ψ) yTilde.1 :=
    dist_opOWide_le F hF₁ τ ε hτ (by linarith) hℓO zIcc hzL hzM hε_dom hε_contr
      (widenC0LZeroFun hK ψ) yTilde.1
  have herr := hcheb q ((le_max_right q_p3 q₀).trans hq) ε hε_dom yTilde.1
  have hrecall : dist (O yTilde.1) (opOq F hF.continuous q τ ε hq2 zIcc hinv yTilde).1 ≤ ν / 4 :=
    dist_opOWide_opOq_le F hF.continuous q τ ε hq2 hτ (by linarith) hℓO zIcc hzM hinv yTilde herr
  have hiter : dist (opOq F hF.continuous q τ ε hq2 zIcc hinv yTilde).1 yTilde.1 ≤ ν / 4 := by
    rw [← ReducedC0LZeroFun.dist_def]; exact (hm_dist n hn).1
  have htri₁ : dist (widenC0LZeroFun hK ψ) yTilde.1 ≤
      dist (O (widenC0LZeroFun hK ψ)) (O yTilde.1) + dist (O yTilde.1) yTilde.1 := by
    conv_lhs => rw [← hfix]
    exact dist_triangle _ _ _
  have htri₂ : dist (O yTilde.1) yTilde.1 ≤
      dist (O yTilde.1) (opOq F hF.continuous q τ ε hq2 zIcc hinv yTilde).1 +
      dist (opOq F hF.continuous q τ ε hq2 zIcc hinv yTilde).1 yTilde.1 := dist_triangle _ _ _
  have hdist_le : dist (widenC0LZeroFun hK ψ) yTilde.1 ≤ ν := by linarith
  refine ⟨hdist_le, ?_⟩
  have hnorm : ‖ψ.toContinuousMap - yTilde.1.toContinuousMap‖ ≤
      (1 / 2 : ℝ) * dist (widenC0LZeroFun hK ψ) yTilde.1 := by
    simpa [widenC0LZeroFun_toContinuousMap] using
      C0LZeroFun.norm_sub_le_half_dist (widenC0LZeroFun hK ψ) yTilde.1
  linarith

/-- Corollary of `step_orbit_approximation` starting from any initial function
`w₀ : C0LZeroFun (zIcc ⟨0, _⟩) (M + τ * supAbsOn M F) ℓ` by taking the first polynomial iterate
`f₀ := opOqOnFull ... w₀`. -/
theorem step_orbit_approximation_from_C0LZeroFun (F : ℝ → ℝ) (hF : ContDiff ℝ 2 F) {τ M ℓ : ℝ}
    (hτ : 0 < τ) (hM : 1 < M) (hℓ : 2 * τ * supAbsOn M F ≤ ℓ)
    (zIcc : C(Set.Icc (-3 / 2 : ℝ) 0, ℝ))
    (hzL : zIcc ∈ C0LSet (-3 / 2) 0 (by norm_num) ℓ)
    (hzM : ∀ t : Set.Icc (-3 / 2 : ℝ) 0, |zIcc t| ≤ M)
    (hH_diff₁ : ∀ u ∈ Set.Ioo (-3 / 2 : ℝ) 0,
      DifferentiableAt ℝ (fun s ↦ F (zIcc (Set.projIcc (-3 / 2 : ℝ) 0 (by norm_num) s))) u)
    (hH_diff₂ : ∀ u ∈ Set.Ioo (-3 / 2 : ℝ) 0,
      DifferentiableAt ℝ
        (deriv (fun s ↦ F (zIcc (Set.projIcc (-3 / 2 : ℝ) 0 (by norm_num) s)))) u)
    {l₁ l₂ : ℝ}
    (hl₁ : ∀ u ∈ Set.Ioo (-3 / 2 : ℝ) 0,
      |deriv (fun s ↦ F (zIcc (Set.projIcc (-3 / 2 : ℝ) 0 (by norm_num) s))) u| ≤ l₁)
    (hl₂ : ∀ u ∈ Set.Ioo (-3 / 2 : ℝ) 0,
      |deriv (deriv (fun s ↦ F (zIcc (Set.projIcc (-3 / 2 : ℝ) 0 (by norm_num) s)))) u| ≤ l₂)
    {ε₀ ν : ℝ} (hε₀_pos : 0 < ε₀) (hε₀_dom : ε₀ ≤ 1 / (2 * (M + τ * supAbsOn M F)))
    (hε₀_contr : ε₀ * τ * ℓ * supAbsOn M (deriv F) < 1) (hν : 0 < ν) :
    let hℓO : τ * supAbsOn M F ≤ ℓ := by
      have hk := supAbsOn_nonneg (by linarith : 0 ≤ M) F
      have htp : 0 ≤ τ * supAbsOn M F := mul_nonneg hτ.le hk
      linarith [show 2 * τ * supAbsOn M F = 2 * (τ * supAbsOn M F) by ring]
    let hK : M + τ * supAbsOn M F / 2 ≤ M + τ * supAbsOn M F := by
      have hk := supAbsOn_nonneg (by linarith : 0 ≤ M) F
      have htp : 0 ≤ τ * supAbsOn M F := mul_nonneg hτ.le hk
      linarith
    ∃ q₁ : ℕ, 2 ≤ q₁ ∧ ∀ q : ℕ, q₁ ≤ q → ∀ ε : ℝ, |ε| ≤ ε₀ →
      ∃ (hq : 2 ≤ q)
        (hcO : ContractingWith (1 / 2 : ℝ≥0)
          (opO F hF.continuous τ ε hτ (by linarith) hℓO zIcc hzM))
        (hinv : ∀ w : C0LZeroFun (zIcc ⟨0, by norm_num⟩) (M + τ * supAbsOn M F) ℓ,
          opOqFun F hF.continuous q τ ε zIcc w.toContinuousMap ∈
            C0LZeroSet (zIcc ⟨0, by norm_num⟩) (M + τ * supAbsOn M F) ℓ),
        ContractingWith (1 / 2 : ℝ≥0) (opOq F hF.continuous q τ ε hq zIcc hinv) ∧
        let ψ := halfStroboscopicO F (hF.of_le (by norm_num)) hτ hM hℓO zIcc hzM hcO
        ∀ w₀ : C0LZeroFun (zIcc ⟨0, by norm_num⟩) (M + τ * supAbsOn M F) ℓ,
          let f₀ := opOqOnFull F hF.continuous q τ ε hq zIcc hinv w₀
          ∃ m : ℕ, 1 ≤ m ∧ ∀ n : ℕ, m ≤ n →
            let yTilde := (opOq F hF.continuous q τ ε hq zIcc hinv)^[n] f₀
            dist (widenC0LZeroFun hK ψ) yTilde.1 ≤ ν ∧
              ‖ψ.toContinuousMap - yTilde.1.toContinuousMap‖ ≤ ν / 2 := by
  obtain ⟨q₁, hq₁, hstep⟩ := step_orbit_approximation F hF hτ hM hℓ zIcc hzL hzM hH_diff₁ hH_diff₂
    hl₁ hl₂ hε₀_pos hε₀_dom hε₀_contr hν
  refine ⟨q₁, hq₁, fun q hq ε hε ↦ ?_⟩
  obtain ⟨hq2, hcO, hinv, hcOq, hfor⟩ := hstep q hq ε hε
  exact ⟨hq2, hcO, hinv, hcOq, fun w₀ ↦ hfor (opOqOnFull F hF.continuous q τ ε hq2 zIcc hinv w₀)⟩

/-! ### Glued approximate step `approxStepSol` and half-step `approxHalfStep` -/

/-- Glued approximate step function on `[-3/2, 1/2]`: equals `x₀ t` for `t ≤ 0` and
`yTilde (projIcc 0 (1/2) t)` for `t > 0`. -/
noncomputable def approxStepSol (x₀ : ℝ → ℝ) (yTilde : C(Set.Icc (0 : ℝ) (1 / 2), ℝ))
    (t : ℝ) : ℝ :=
  if t ≤ 0 then x₀ t else yTilde (Set.projIcc 0 (1 / 2) (by norm_num) t)

/-- Unfolding of `approxStepSol`. -/
theorem approxStepSol_def (x₀ : ℝ → ℝ) (yTilde : C(Set.Icc (0 : ℝ) (1 / 2), ℝ)) (t : ℝ) :
    approxStepSol x₀ yTilde t =
      if t ≤ 0 then x₀ t else yTilde (Set.projIcc 0 (1 / 2) (by norm_num) t) := by
  rfl

/-- Evaluation of `approxStepSol` on `(-∞, 0]`. -/
@[simp, grind =]
theorem approxStepSol_of_le_zero (x₀ : ℝ → ℝ) (yTilde : C(Set.Icc (0 : ℝ) (1 / 2), ℝ)) {t : ℝ}
    (ht : t ≤ 0) :
    approxStepSol x₀ yTilde t = x₀ t := by
  rw [approxStepSol_def, ite_eq_left_iff.mpr fun h ↦ absurd ht h]

/-- Evaluation of `approxStepSol` on `[0, 1/2]` when `yTilde ⟨0, _⟩ = x₀ 0`. -/
theorem approxStepSol_of_mem_Icc (x₀ : ℝ → ℝ) {yTilde : C(Set.Icc (0 : ℝ) (1 / 2), ℝ)}
    (hmatch : yTilde ⟨0, by norm_num⟩ = x₀ 0) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    approxStepSol x₀ yTilde t = yTilde ⟨t, ht⟩ := by
  rw [approxStepSol_def]
  split_ifs with hle
  · have ht0 : t = 0 := le_antisymm hle ht.1
    subst ht0
    exact hmatch.symm
  · rw [Set.projIcc_of_mem (by norm_num) ht]

/-- Shifted glued approximate half-step $x_{1/2}(t) = x(t + 1/2)$ on `[-2, 0]` (Section 4.3). -/
noncomputable def approxHalfStep (x₀ : ℝ → ℝ) (yTilde : C(Set.Icc (0 : ℝ) (1 / 2), ℝ))
    (t : ℝ) : ℝ :=
  approxStepSol x₀ yTilde (t + 1 / 2)

/-- Unfolding of `approxHalfStep`. -/
theorem approxHalfStep_def (x₀ : ℝ → ℝ) (yTilde : C(Set.Icc (0 : ℝ) (1 / 2), ℝ)) (t : ℝ) :
    approxHalfStep x₀ yTilde t = approxStepSol x₀ yTilde (t + 1 / 2) := by
  rfl

/-- Evaluation of `approxHalfStep` on `(-∞, -1/2]`. -/
@[grind =]
theorem approxHalfStep_of_le_neg_half (x₀ : ℝ → ℝ) (yTilde : C(Set.Icc (0 : ℝ) (1 / 2), ℝ))
    {t : ℝ} (ht : t ≤ -(1 / 2 : ℝ)) :
    approxHalfStep x₀ yTilde t = x₀ (t + 1 / 2) := by
  rw [approxHalfStep_def, approxStepSol_of_le_zero x₀ yTilde (by linarith)]

/-- Evaluation of `approxHalfStep` on `[-1/2, 0]` when `yTilde ⟨0, _⟩ = x₀ 0`. -/
theorem approxHalfStep_of_mem_Icc (x₀ : ℝ → ℝ) {yTilde : C(Set.Icc (0 : ℝ) (1 / 2), ℝ)}
    (hmatch : yTilde ⟨0, by norm_num⟩ = x₀ 0) {t : ℝ}
    (ht : t ∈ Set.Icc (-(1 / 2 : ℝ)) 0) :
    approxHalfStep x₀ yTilde t = yTilde ⟨t + 1 / 2, by linarith [ht.1], by linarith [ht.2]⟩ := by
  rw [approxHalfStep_def]
  exact approxStepSol_of_mem_Icc x₀ hmatch ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- Continuity of `approxStepSol x₀ yTilde` on `[-3/2, 1/2]` when `x₀` is continuous on
`[-3/2, 0]` and `yTilde ⟨0, _⟩ = x₀ 0`. -/
theorem approxStepSol_continuousOn {x₀ : ℝ → ℝ} {yTilde : C(Set.Icc (0 : ℝ) (1 / 2), ℝ)}
    (hx₀ : ContinuousOn x₀ (Set.Icc (-3 / 2 : ℝ) 0))
    (hmatch : yTilde ⟨0, by norm_num⟩ = x₀ 0) :
    ContinuousOn (approxStepSol x₀ yTilde) (Set.Icc (-3 / 2 : ℝ) (1 / 2)) := by
  have heq : approxStepSol x₀ yTilde =
      fun t : ℝ ↦ if t ≤ 0 then x₀ t else yTilde (Set.projIcc 0 (1 / 2) (by norm_num) t) := by
    funext t; exact approxStepSol_def x₀ yTilde t
  rw [heq]
  refine ContinuousOn.if (fun t ht ↦ ?_) (hx₀.mono fun t ht ↦ ?_)
    (yTilde.continuous.comp continuous_projIcc).continuousOn
  · rw [show {u : ℝ | u ≤ (0 : ℝ)} = Set.Iic 0 from rfl, frontier_Iic] at ht
    rcases ht with ⟨_, ht0⟩
    rw [Set.mem_singleton_iff] at ht0
    subst ht0
    rw [Set.projIcc_of_mem (by norm_num) (by norm_num : (0 : ℝ) ∈ Set.Icc 0 (1 / 2))]
    exact hmatch.symm
  · rw [show closure {s : ℝ | s ≤ (0 : ℝ)} = Set.Iic 0 from isClosed_Iic.closure_eq] at ht
    exact ⟨ht.1.1, ht.2⟩

/-- Continuity of `approxHalfStep x₀ yTilde` on `[-2, 0]` when `x₀` is continuous on
`[-3/2, 0]` and `yTilde ⟨0, _⟩ = x₀ 0`. -/
theorem approxHalfStep_continuousOn {x₀ : ℝ → ℝ} {yTilde : C(Set.Icc (0 : ℝ) (1 / 2), ℝ)}
    (hx₀ : ContinuousOn x₀ (Set.Icc (-3 / 2 : ℝ) 0))
    (hmatch : yTilde ⟨0, by norm_num⟩ = x₀ 0) :
    ContinuousOn (approxHalfStep x₀ yTilde) (Set.Icc (-2 : ℝ) 0) :=
  (approxStepSol_continuousOn hx₀ hmatch).comp (continuous_id.add continuous_const).continuousOn
    fun _ ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- `ℓ`-Lipschitz continuity of `approxStepSol x₀ yTilde` on `[-3/2, 1/2]` when
`windowAtZero x₀ hx₀ ∈ C0LSet (-3/2) 0 _ ℓ`, `yTilde ∈ C0LSet 0 (1/2) _ ℓ`, and
`yTilde ⟨0, _⟩ = x₀ 0`. -/
theorem approxStepSol_lipschitz {x₀ : ℝ → ℝ} {yTilde : C(Set.Icc (0 : ℝ) (1 / 2), ℝ)} {ℓ : ℝ}
    (hx₀ : ContinuousOn x₀ (Set.Icc (-3 / 2 : ℝ) 0))
    (hx₀_lip : windowAtZero x₀ hx₀ ∈ C0LSet (-3 / 2 : ℝ) 0 (by norm_num) ℓ)
    (hyTilde : yTilde ∈ C0LSet 0 (1 / 2) (by norm_num) ℓ)
    (hmatch : yTilde ⟨0, by norm_num⟩ = x₀ 0) :
    ∀ u ∈ Set.Icc (-3 / 2 : ℝ) (1 / 2), ∀ v ∈ Set.Icc (-3 / 2 : ℝ) (1 / 2),
      |approxStepSol x₀ yTilde u - approxStepSol x₀ yTilde v| ≤ ℓ * |u - v| := by
  intro u hu v hv
  have hx_lip : ∀ s₁ ∈ Set.Icc (-3 / 2 : ℝ) 0, ∀ s₂ ∈ Set.Icc (-3 / 2 : ℝ) 0,
      |x₀ s₁ - x₀ s₂| ≤ ℓ * |s₁ - s₂| := fun s₁ hs₁ s₂ hs₂ ↦ by
    simpa [windowAtZero_apply] using lipschitz_of_mem_C0LSet hx₀_lip ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩
  have hy_lip : ∀ s₁ ∈ Set.Icc (0 : ℝ) (1 / 2), ∀ s₂ ∈ Set.Icc (0 : ℝ) (1 / 2),
      |approxStepSol x₀ yTilde s₁ - approxStepSol x₀ yTilde s₂| ≤ ℓ * |s₁ - s₂| := by
    intro s₁ hs₁ s₂ hs₂
    rw [approxStepSol_of_mem_Icc x₀ hmatch hs₁, approxStepSol_of_mem_Icc x₀ hmatch hs₂]
    exact lipschitz_of_mem_C0LSet hyTilde ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩
  have hcross : ∀ x ∈ Set.Icc (-3 / 2 : ℝ) (1 / 2), ∀ y ∈ Set.Icc (-3 / 2 : ℝ) (1 / 2),
      x ≤ 0 → 0 < y →
      |approxStepSol x₀ yTilde x - approxStepSol x₀ yTilde y| ≤ ℓ * |x - y| := by
    intro x hx y hy hx0 hy0
    have h1 : |approxStepSol x₀ yTilde x - approxStepSol x₀ yTilde 0| ≤ ℓ * (0 - x) := by
      rw [approxStepSol_of_le_zero x₀ yTilde hx0, approxStepSol_of_le_zero x₀ yTilde le_rfl]
      have h := hx_lip x ⟨hx.1, hx0⟩ 0 (by norm_num)
      rwa [abs_of_nonpos (by linarith : x - 0 ≤ 0), neg_sub] at h
    have h2 : |approxStepSol x₀ yTilde 0 - approxStepSol x₀ yTilde y| ≤ ℓ * (y - 0) := by
      have h := hy_lip 0 (by norm_num) y ⟨hy0.le, hy.2⟩
      rwa [abs_of_nonpos (by linarith : 0 - y ≤ 0), neg_sub] at h
    have htri := (abs_sub_le (approxStepSol x₀ yTilde x) (approxStepSol x₀ yTilde 0)
      (approxStepSol x₀ yTilde y)).trans (add_le_add h1 h2)
    rw [abs_of_neg (by linarith : x - y < 0), neg_sub]
    linarith
  rcases le_or_gt u 0 with hu0 | hu0 <;> rcases le_or_gt v 0 with hv0 | hv0
  · rw [approxStepSol_of_le_zero x₀ yTilde hu0, approxStepSol_of_le_zero x₀ yTilde hv0]
    exact hx_lip u ⟨hu.1, hu0⟩ v ⟨hv.1, hv0⟩
  · exact hcross u hu v hv hu0 hv0
  · rw [abs_sub_comm (approxStepSol x₀ yTilde u), abs_sub_comm u]
    exact hcross v hv u hu hv0 hu0
  · exact hy_lip u ⟨hu0.le, hu.2⟩ v ⟨hv0.le, hv.2⟩

/-- `ℓ`-Lipschitz continuity of `approxHalfStep x₀ yTilde` on `[-2, 0]`. -/
theorem approxHalfStep_lipschitz {x₀ : ℝ → ℝ} {yTilde : C(Set.Icc (0 : ℝ) (1 / 2), ℝ)} {ℓ : ℝ}
    (hx₀ : ContinuousOn x₀ (Set.Icc (-3 / 2 : ℝ) 0))
    (hx₀_lip : windowAtZero x₀ hx₀ ∈ C0LSet (-3 / 2 : ℝ) 0 (by norm_num) ℓ)
    (hyTilde : yTilde ∈ C0LSet 0 (1 / 2) (by norm_num) ℓ)
    (hmatch : yTilde ⟨0, by norm_num⟩ = x₀ 0) :
    ∀ u ∈ Set.Icc (-2 : ℝ) 0, ∀ v ∈ Set.Icc (-2 : ℝ) 0,
      |approxHalfStep x₀ yTilde u - approxHalfStep x₀ yTilde v| ≤ ℓ * |u - v| := by
  intro u hu v hv
  simpa [approxHalfStep_def, show (u + 1 / 2) - (v + 1 / 2) = u - v by ring] using
    approxStepSol_lipschitz hx₀ hx₀_lip hyTilde hmatch (u + 1 / 2)
      ⟨by linarith [hu.1], by linarith [hu.2]⟩ (v + 1 / 2)
      ⟨by linarith [hv.1], by linarith [hv.2]⟩

private lemma eps_le_inv_two_K2_local {F : ℝ → ℝ} {τ ε M ℓ : ℝ}
    (hε : |ε| ≤ if τ * ℓ * supAbsOn M (deriv F) = 0 then
        1 / (2 * (M + τ * supAbsOn M F / 2))
      else min (1 / (2 * (M + τ * supAbsOn M F / 2)))
        (1 / (τ * ℓ * supAbsOn M (deriv F)))) :
    |ε| ≤ 1 / (2 * (M + τ * supAbsOn M F / 2)) := by
  split_ifs at hε
  · exact hε
  · exact hε.trans (min_le_left _ _)

private lemma eps_mul_contr_le_one_local {F : ℝ → ℝ} {τ ε M ℓ : ℝ} (hτ : 0 < τ) (hM : 0 ≤ M)
    (hℓ : 0 ≤ ℓ)
    (hε : |ε| ≤ if τ * ℓ * supAbsOn M (deriv F) = 0 then
        1 / (2 * (M + τ * supAbsOn M F / 2))
      else min (1 / (2 * (M + τ * supAbsOn M F / 2)))
        (1 / (τ * ℓ * supAbsOn M (deriv F)))) :
    |ε| * τ * ℓ * supAbsOn M (deriv F) ≤ 1 := by
  have hK₁_nn : 0 ≤ supAbsOn M (deriv F) := supAbsOn_nonneg hM (deriv F)
  split_ifs at hε with hzero
  · rw [show |ε| * τ * ℓ * supAbsOn M (deriv F) = |ε| * (τ * ℓ * supAbsOn M (deriv F)) by ring,
      hzero, mul_zero]
    exact zero_le_one
  · have hprod : 0 < τ * ℓ * supAbsOn M (deriv F) := lt_of_le_of_ne (by positivity) (Ne.symm hzero)
    have hε₂ := hε.trans (min_le_right _ _)
    calc |ε| * τ * ℓ * supAbsOn M (deriv F) = |ε| * (τ * ℓ * supAbsOn M (deriv F)) := by ring
      _ ≤ (1 / (τ * ℓ * supAbsOn M (deriv F))) * (τ * ℓ * supAbsOn M (deriv F)) :=
          mul_le_mul_of_nonneg_right hε₂ hprod.le
      _ = 1 := one_div_mul_cancel hprod.ne'

/-- **Local uniqueness on `[0, 1/2]`**: any local solution `x` satisfying
`IsLocalStateDepDelaySol F τ ε x₀ (1 / 2) x` agrees on `[0, 1/2]` with the Half-Stroboscopic
fixed point `halfStroboscopicO`. -/
theorem isLocalStateDepDelaySol_eq_halfStroboscopicO (F : ℝ → ℝ) (hF : ContDiff ℝ 1 F)
    {τ ε M ℓ : ℝ} (hτ : 0 < τ) (hM : 1 < M) (hℓ : τ * supAbsOn M F ≤ ℓ) (x₀ : ℝ → ℝ)
    (hx₀_cont : ContinuousOn x₀ (Set.Icc (-3 / 2 : ℝ) 0))
    (hx₀_lip : windowAtZero x₀ hx₀_cont ∈ C0LSet (-3 / 2) 0 (by norm_num) ℓ)
    (hx₀_bd : ∀ t ∈ Set.Icc (-3 / 2 : ℝ) 0, |x₀ t| ≤ M)
    (hε : |ε| ≤ if τ * ℓ * supAbsOn M (deriv F) = 0 then
        1 / (2 * (M + τ * supAbsOn M F / 2))
      else min (1 / (2 * (M + τ * supAbsOn M F / 2)))
        (1 / (τ * ℓ * supAbsOn M (deriv F))))
    (hcO : ContractingWith (1 / 2 : ℝ≥0)
      (opO F hF.continuous τ ε hτ (by linarith) hℓ (windowAtZero x₀ hx₀_cont)
        (fun t ↦ by rw [windowAtZero_apply]; exact hx₀_bd t.1 t.2)))
    {x : ℝ → ℝ} (hx : IsLocalStateDepDelaySol F τ ε x₀ (1 / 2) x)
    (t : Set.Icc (0 : ℝ) (1 / 2)) :
    x t.1 = halfStroboscopicO F hF hτ hM hℓ (windowAtZero x₀ hx₀_cont)
      (fun s ↦ by rw [windowAtZero_apply]; exact hx₀_bd s.1 s.2) hcO t := by
  let zIcc := windowAtZero x₀ hx₀_cont
  let hzM : ∀ s : Set.Icc (-3 / 2 : ℝ) 0, |zIcc s| ≤ M := fun s ↦ by
    dsimp [zIcc]; rw [windowAtZero_apply]; exact hx₀_bd s.1 s.2
  let ψ := halfStroboscopicO F hF hτ hM hℓ zIcc hzM hcO
  let ψExt : ℝ → ℝ := fun s ↦ ψ (Set.projIcc 0 (1 / 2) (by norm_num) s)
  have hK₀_nn : 0 ≤ supAbsOn M F := supAbsOn_nonneg (by linarith) F
  have hK₁_nn : 0 ≤ supAbsOn M (deriv F) := supAbsOn_nonneg (by linarith) (deriv F)
  have hK₂ : 0 < M + τ * supAbsOn M F / 2 := by positivity
  have hℓ_nn : 0 ≤ ℓ := le_trans (by positivity) hℓ
  have hε₁ : |ε| ≤ 1 / (2 * (M + τ * supAbsOn M F / 2)) := eps_le_inv_two_K2_local hε
  have hε₂ : |ε| * τ * ℓ * supAbsOn M (deriv F) ≤ 1 :=
    eps_mul_contr_le_one_local hτ (by linarith) hℓ_nn hε
  have hψ_cont : Continuous ψExt := ψ.toContinuousMap.continuous.comp continuous_projIcc
  have hx_sol := hx
  rw [isLocalStateDepDelaySol_def] at hx_sol
  have hx_cont : ContinuousOn x (Set.Icc (0 : ℝ) (1 / 2)) :=
    hx_sol.1.mono (Set.Icc_subset_Icc_left (by norm_num))
  by_contra hne
  let S : Set ℝ := { s ∈ Set.Icc (0 : ℝ) (1 / 2) | x s ≠ ψExt s }
  have hS_ne : S.Nonempty := ⟨t.1, t.2, by
    simpa [ψExt, Set.projIcc_of_mem (by norm_num) t.2] using hne⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ hs ↦ hs.1.1⟩
  let t₀ : ℝ := sInf S
  have ht₀_ge : 0 ≤ t₀ := le_csInf hS_ne fun _ hs ↦ hs.1.1
  have ht₀_le : t₀ ≤ 1 / 2 := (csInf_le hS_bdd ⟨t.2, by
    simpa [ψExt, Set.projIcc_of_mem (by norm_num) t.2] using hne⟩).trans t.2.2
  have hleft_eq : ∀ s ∈ Set.Ico (0 : ℝ) t₀, x s = ψExt s := fun s hs ↦ by
    by_contra hs_ne
    exact absurd (csInf_le hS_bdd ⟨⟨hs.1, hs.2.le.trans ht₀_le⟩, hs_ne⟩) (not_le.mpr hs.2)
  have ht₀_eq : x t₀ = ψExt t₀ := by
    rcases eq_or_lt_of_le ht₀_ge with ht₀_zero | ht₀_pos
    · rw [← ht₀_zero]
      have hx0 : x 0 = x₀ 0 := hx_sol.2.1 (by norm_num)
      have hψ0 : ψExt 0 = x₀ 0 := by
        dsimp [ψExt]
        rw [Set.projIcc_of_mem (by norm_num) (by norm_num : (0 : ℝ) ∈ Set.Icc 0 (1 / 2)),
          ψ.map_zero, windowAtZero_apply]
      exact hx0.trans hψ0.symm
    · have hmem_Ico : ∀ n : ℕ, t₀ - (t₀ / 2) / ((n : ℝ) + 1) ∈ Set.Ico (0 : ℝ) t₀ := fun n ↦ by
        have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hdiv : (t₀ / 2) / ((n : ℝ) + 1) ≤ t₀ / 2 :=
          div_le_self (by positivity) (by linarith)
        exact ⟨by linarith, by linarith [div_pos (half_pos ht₀_pos) hn]⟩
      have hseq_lim : Tendsto (fun n : ℕ ↦ t₀ - (t₀ / 2) / ((n : ℝ) + 1)) atTop (𝓝 t₀) := by
        have h0 : Tendsto (fun n : ℕ ↦ (t₀ / 2) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using tendsto_const_nhds.sub h0
      have hseq_within : Tendsto (fun n : ℕ ↦ t₀ - (t₀ / 2) / ((n : ℝ) + 1)) atTop
          (𝓝[Set.Icc (0 : ℝ) (1 / 2)] t₀) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_lim
          (Eventually.of_forall fun n ↦ ⟨(hmem_Ico n).1, (hmem_Ico n).2.le.trans ht₀_le⟩)
      have hx_lim : Tendsto (fun n : ℕ ↦ x (t₀ - (t₀ / 2) / ((n : ℝ) + 1))) atTop (𝓝 (x t₀)) :=
        (hx_cont t₀ ⟨ht₀_ge, ht₀_le⟩).tendsto.comp hseq_within
      have hψ_lim : Tendsto (fun n : ℕ ↦ ψExt (t₀ - (t₀ / 2) / ((n : ℝ) + 1))) atTop
          (𝓝 (ψExt t₀)) :=
        hψ_cont.continuousAt.tendsto.comp hseq_lim
      have heq_seq : (fun n : ℕ ↦ x (t₀ - (t₀ / 2) / ((n : ℝ) + 1))) =
          (fun n : ℕ ↦ ψExt (t₀ - (t₀ / 2) / ((n : ℝ) + 1))) := by
        ext n; exact hleft_eq _ (hmem_Ico n)
      rw [heq_seq] at hx_lim
      exact tendsto_nhds_unique hx_lim hψ_lim
  have ht₀_lt : t₀ < 1 / 2 := by
    refine lt_of_le_of_ne ht₀_le fun htop ↦ ?_
    obtain ⟨s, hs_mem, hs_ne⟩ := hS_ne
    rcases eq_or_lt_of_le hs_mem.2 with rfl | hlt
    · exact hs_ne (htop ▸ ht₀_eq)
    · exact hs_ne (hleft_eq s ⟨hs_mem.1, htop ▸ hlt⟩)
  have hwin : ∃ δ₁ > 0, ∀ s ∈ Set.Icc t₀ (t₀ + δ₁),
      s ∈ Set.Icc (0 : ℝ) (1 / 2) ∧ s - 1 + ε * x s ∈ Set.Icc (-3 / 2 : ℝ) 0 := by
    by_cases hsub : 0 < t₀ ∨ 0 < supAbsOn M F
    · have hmem_open : t₀ - 1 + ε * x t₀ ∈ Set.Ioo (-3 / 2 : ℝ) 0 := by
        rw [ht₀_eq]
        have hψ_mem : ψExt t₀ = ψ ⟨t₀, ht₀_ge, ht₀_le⟩ := by
          dsimp [ψExt]; rw [Set.projIcc_of_mem (by norm_num) ⟨ht₀_ge, ht₀_le⟩]
        rw [hψ_mem]
        rcases eq_or_lt_of_le ht₀_ge with ht₀_zero | ht₀_pos
        · have hK₀_pos : 0 < supAbsOn M F := hsub.resolve_left (by linarith)
          have hK₀_gt : 0 < τ * supAbsOn M F / 2 := by positivity
          have hε_strict : |ε| < 1 / (2 * M) :=
            lt_of_le_of_lt hε₁ (one_div_lt_one_div_of_lt (by linarith) (by linarith))
          have hψ0 : ψ ⟨t₀, ht₀_ge, ht₀_le⟩ = x₀ 0 := by
            have hpt : (⟨t₀, ht₀_ge, ht₀_le⟩ : Set.Icc (0 : ℝ) (1 / 2)) = ⟨0, by norm_num⟩ :=
              Subtype.ext ht₀_zero.symm
            rw [hpt, ψ.map_zero, windowAtZero_apply]
          have hprod : |ε * ψ ⟨t₀, ht₀_ge, ht₀_le⟩| < 1 / 2 := by
            rw [hψ0, abs_mul]
            calc |ε| * |x₀ 0| ≤ |ε| * M :=
                  mul_le_mul_of_nonneg_left (hx₀_bd 0 (by norm_num)) (abs_nonneg _)
              _ < (1 / (2 * M)) * M := mul_lt_mul_of_pos_right hε_strict (by linarith)
              _ = 1 / 2 := by field_simp [(by linarith : M ≠ 0)]
          have habs := abs_lt.mp hprod
          exact ⟨by linarith, by linarith⟩
        · have hprod := abs_le.mp (show |ε * ψ ⟨t₀, ht₀_ge, ht₀_le⟩| ≤ 1 / 2 by
            rw [abs_mul]
            calc |ε| * |ψ ⟨t₀, ht₀_ge, ht₀_le⟩| ≤
                  (1 / (2 * (M + τ * supAbsOn M F / 2))) * (M + τ * supAbsOn M F / 2) :=
                mul_le_mul hε₁ (ψ.abs_le _) (abs_nonneg _) (by positivity)
              _ = 1 / 2 := by field_simp [hK₂.ne'])
          exact ⟨by linarith, by linarith⟩
      have harg_cont : ContinuousWithinAt (fun s : ℝ ↦ s - 1 + ε * x s)
          (Set.Icc (0 : ℝ) (1 / 2)) t₀ :=
        ((continuous_id.sub continuous_const).continuousWithinAt.add
          (continuousWithinAt_const.mul (hx_cont t₀ ⟨ht₀_ge, ht₀_le⟩)))
      obtain ⟨δ₀, hδ₀, hδ₀_sub⟩ :=
        Metric.mem_nhdsWithin_iff.mp (harg_cont (isOpen_Ioo.mem_nhds hmem_open))
      let δ₁ : ℝ := min (δ₀ / 2) ((1 / 2 - t₀) / 2)
      refine ⟨δ₁, lt_min (half_pos hδ₀) (half_pos (sub_pos.mpr ht₀_lt)), fun s hs ↦ ?_⟩
      have hsIcc : s ∈ Set.Icc (0 : ℝ) (1 / 2) :=
        ⟨ht₀_ge.trans hs.1, hs.2.trans (by linarith [min_le_right (δ₀ / 2) ((1 / 2 - t₀) / 2)])⟩
      have hdist : dist s t₀ < δ₀ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
        linarith [hs.2, min_le_left (δ₀ / 2) ((1 / 2 - t₀) / 2)]
      have hmem := hδ₀_sub ⟨hdist, hsIcc⟩
      exact ⟨hsIcc, hmem.1.le, hmem.2.le⟩
    · push Not at hsub
      have ht₀_zero : t₀ = 0 := le_antisymm hsub.1 ht₀_ge
      have hK₀_zero : supAbsOn M F = 0 := le_antisymm hsub.2 hK₀_nn
      have hε₁_M : |ε| ≤ 1 / (2 * M) := by simpa [hK₀_zero] using hε₁
      have hεx0 : |ε * x₀ 0| ≤ 1 / 2 := by
        rw [abs_mul]
        calc |ε| * |x₀ 0| ≤ (1 / (2 * M)) * M :=
              mul_le_mul hε₁_M (hx₀_bd 0 (by norm_num)) (abs_nonneg _) (by positivity)
          _ = 1 / 2 := by field_simp [(by linarith : M ≠ 0)]
      have harg0_mem : -1 + ε * x₀ 0 ∈ Set.Icc (-3 / 2 : ℝ) 0 := by
        have habs := abs_le.mp hεx0; exact ⟨by linarith, by linarith⟩
      have hF0 : τ * F (x₀ (-1 + ε * x₀ 0)) = 0 := by
        have hbd : |F (x₀ (-1 + ε * x₀ 0))| ≤ supAbsOn M F :=
          abs_le_supAbsOn hF.continuous (hx₀_bd _ harg0_mem)
        rw [hK₀_zero, abs_nonpos_iff] at hbd; rw [hbd, mul_zero]
      have hd0 := hx_sol.2.2.1 (by norm_num)
      rw [hF0] at hd0
      have hlo := (hasDerivWithinAt_iff_isLittleO.mp hd0).bound
        (by positivity : (0 : ℝ) < 1 / (2 * (|ε| + 1)))
      obtain ⟨δ₀, hδ₀, hδ₀_bd⟩ := Metric.mem_nhdsWithin_iff.mp hlo
      let δ₁ : ℝ := min (δ₀ / 2) (1 / 4)
      refine ⟨δ₁, lt_min (half_pos hδ₀) (by norm_num), fun s hs ↦ ?_⟩
      rw [ht₀_zero, zero_add] at hs
      have hsIcc : s ∈ Set.Icc (0 : ℝ) (1 / 2) :=
        ⟨hs.1, hs.2.trans (by linarith [min_le_right (δ₀ / 2) (1 / 4)])⟩
      have hs_lt : s < δ₀ := by linarith [hs.2, min_le_left (δ₀ / 2) (1 / 4)]
      have hbd_s := hδ₀_bd
        ⟨by simpa [Real.dist_eq, abs_of_nonneg hs.1] using hs_lt, hs.1⟩
      simp only [Set.mem_ofPred_eq, sub_zero, smul_zero, Real.norm_eq_abs,
        abs_of_nonneg hs.1] at hbd_s
      have hx0_eq : x 0 = x₀ 0 := hx_sol.2.1 (by norm_num)
      have hε_diff : |ε * (x s - x 0)| ≤ s / 2 := by
        rw [abs_mul]
        calc |ε| * |x s - x 0| ≤ |ε| * ((1 / (2 * (|ε| + 1))) * s) :=
              mul_le_mul_of_nonneg_left hbd_s (abs_nonneg _)
          _ = (|ε| / (|ε| + 1)) * (s / 2) := by field_simp [(by positivity : |ε| + 1 ≠ 0)]
          _ ≤ 1 * (s / 2) := mul_le_mul_of_nonneg_right
              ((div_le_one (by positivity)).mpr (by linarith)) (by linarith [hs.1])
          _ = s / 2 := one_mul _
      have habs0 := abs_le.mp hεx0
      have habs_diff := abs_le.mp hε_diff
      have hsplit : s - 1 + ε * x s = (-1 + ε * x₀ 0) + s + ε * (x s - x 0) := by rw [hx0_eq]; ring
      refine ⟨hsIcc, ?_, ?_⟩
      · linarith [hsplit, habs0.1, habs_diff.1, hs.1]
      · have hs14 : s ≤ 1 / 4 := hs.2.trans (min_le_right _ _)
        linarith [hsplit, habs0.2, habs_diff.2, hs14]
  obtain ⟨δ₁, hδ₁_pos, hδ₁_prop⟩ := hwin
  let δ : ℝ := min δ₁ (1 / 4)
  have hδ_pos : 0 < δ := lt_min hδ₁_pos (by norm_num)
  have hδ_le_quarter : δ ≤ 1 / 4 := min_le_right _ _
  have hδ_mem : ∀ s ∈ Set.Icc t₀ (t₀ + δ),
      s ∈ Set.Icc (0 : ℝ) (1 / 2) ∧ s - 1 + ε * x s ∈ Set.Icc (-3 / 2 : ℝ) 0 :=
    fun s hs ↦ hδ₁_prop s ⟨hs.1, hs.2.trans (by linarith [min_le_left δ₁ (1 / 4)])⟩
  let g : ℝ → ℝ := fun s ↦ x s - ψExt s
  have hg_cont : ContinuousOn g (Set.Icc t₀ (t₀ + δ)) :=
    (hx_cont.mono fun s hs ↦ (hδ_mem s hs).1).sub hψ_cont.continuousOn
  obtain ⟨s₁, hs₁_mem, hs₁_max⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (by linarith)) hg_cont.norm
  have hg_deriv : ∀ s ∈ Set.Ioo t₀ (t₀ + δ),
      DifferentiableAt ℝ g s ∧ |deriv g s| ≤ |g s₁| := fun s hs ↦ by
    have hs_mem := hδ_mem s ⟨hs.1.le, hs.2.le⟩
    have hs_open : s ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
      ⟨lt_of_le_of_lt ht₀_ge hs.1,
        lt_of_lt_of_le hs.2 (by linarith [(hδ_mem (t₀ + δ) ⟨by linarith, le_rfl⟩).1.2])⟩
    have hdx := hasDerivAt_of_isLocalStateDepDelaySol hx hs_open
    have hdψ := halfStroboscopicO_hasDerivAt F hF hτ hM hℓ zIcc hzM hcO hs_open
    have hdg : HasDerivAt g (τ * F (x (s - 1 + ε * x s)) - τ * F (zIcc (Set.projIcc (-3 / 2) 0
        (by norm_num) (s - 1 + ε * ψ ⟨s, hs_open.1.le, hs_open.2.le⟩)))) s := hdx.fun_sub hdψ
    refine ⟨hdg.differentiableAt, ?_⟩
    rw [hdg.deriv, ← mul_sub, abs_mul, abs_of_pos hτ]
    let p₁ : Set.Icc (-3 / 2 : ℝ) 0 := ⟨s - 1 + ε * x s, hs_mem.2⟩
    have hm₂ : s - 1 + ε * ψ ⟨s, hs_open.1.le, hs_open.2.le⟩ ∈ Set.Icc (-3 / 2 : ℝ) 0 :=
      delayArg_mem_Icc_wide hK₂ hε₁ hs_mem.1 (ψ.abs_le _)
    let p₂ : Set.Icc (-3 / 2 : ℝ) 0 := ⟨s - 1 + ε * ψ ⟨s, hs_open.1.le, hs_open.2.le⟩, hm₂⟩
    have hx_arg : x (s - 1 + ε * x s) = zIcc p₁ := by
      dsimp [zIcc]; rw [windowAtZero_apply]; exact hx_sol.2.1 hs_mem.2
    have hproj₂ : Set.projIcc (-3 / 2) 0 (by norm_num)
        (s - 1 + ε * ψ ⟨s, hs_open.1.le, hs_open.2.le⟩) = p₂ :=
      Set.projIcc_of_mem (by norm_num) hm₂
    rw [hx_arg, hproj₂]
    have hF_lip := abs_F_sub_F_le hF (hzM p₁) (hzM p₂)
    have hz_lip := lipschitz_of_mem_C0LSet hx₀_lip p₁ p₂
    have hψ_s : ψ ⟨s, hs_open.1.le, hs_open.2.le⟩ = ψExt s := by
      dsimp [ψExt]; rw [Set.projIcc_of_mem (by norm_num) hs_mem.1]
    have hp_diff : |p₁.1 - p₂.1| = |ε| * |g s| := by
      have hsub : p₁.1 - p₂.1 = ε * g s := by dsimp [p₁, p₂, g]; rw [hψ_s]; ring
      rw [hsub, abs_mul]
    have hg_le : |g s| ≤ |g s₁| := by
      simpa [Real.norm_eq_abs] using hs₁_max ⟨hs.1.le, hs.2.le⟩
    calc τ * |F (zIcc p₁) - F (zIcc p₂)|
        ≤ τ * (supAbsOn M (deriv F) * |zIcc p₁ - zIcc p₂|) :=
          mul_le_mul_of_nonneg_left hF_lip hτ.le
      _ ≤ τ * (supAbsOn M (deriv F) * (ℓ * |p₁.1 - p₂.1|)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz_lip hK₁_nn) hτ.le
      _ = (|ε| * τ * ℓ * supAbsOn M (deriv F)) * |g s| := by rw [hp_diff]; ring
      _ ≤ 1 * |g s₁| := mul_le_mul hε₂ hg_le (abs_nonneg _) zero_le_one
      _ = |g s₁| := one_mul _
  have hs₁_zero : |g s₁| = 0 := by
    rcases eq_or_lt_of_le hs₁_mem.1 with ht₀_s₁ | hlt_s₁
    · rw [← ht₀_s₁]; dsimp [g]; rw [ht₀_eq, sub_self, abs_zero]
    · have hg_cont_sub : ContinuousOn g (Set.Icc t₀ s₁) :=
        hg_cont.mono (Set.Icc_subset_Icc_right hs₁_mem.2)
      have hg_diff_sub : ∀ s ∈ Set.Ioo t₀ s₁, HasDerivAt g (deriv g s) s := fun s hs ↦
        (hg_deriv s ⟨hs.1, hs.2.trans_le hs₁_mem.2⟩).1.hasDerivAt
      obtain ⟨c, hc_mem, hc_eq⟩ :=
        exists_hasDerivAt_eq_slope g (deriv g) hlt_s₁ hg_cont_sub hg_diff_sub
      have hc_bd : |deriv g c| ≤ |g s₁| :=
        (hg_deriv c ⟨hc_mem.1, hc_mem.2.trans_le hs₁_mem.2⟩).2
      have hgt₀ : g t₀ = 0 := sub_eq_zero.mpr ht₀_eq
      have hgs₁_eq : g s₁ = deriv g c * (s₁ - t₀) := by
        rw [hc_eq, hgt₀, sub_zero, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt_s₁.ne')]
      have hmv : |g s₁| ≤ |g s₁| * (1 / 4) := calc
        |g s₁| = |deriv g c| * (s₁ - t₀) := by
          rw [hgs₁_eq, abs_mul, abs_of_pos (sub_pos.mpr hlt_s₁)]
        _ ≤ |g s₁| * (1 / 4) :=
          mul_le_mul hc_bd (by linarith [hs₁_mem.2, hδ_le_quarter])
            (sub_pos.mpr hlt_s₁).le (abs_nonneg _)
      linarith [abs_nonneg (g s₁)]
  have hg_zero : ∀ s ∈ Set.Icc t₀ (t₀ + δ), x s = ψExt s := fun s hs ↦ by
    have hle : |g s| ≤ |g s₁| := by simpa [Real.norm_eq_abs] using hs₁_max hs
    rw [hs₁_zero, abs_nonpos_iff, sub_eq_zero] at hle; exact hle
  have hdisj : ∀ s ∈ S, t₀ + δ ≤ s := fun s hs ↦ by
    by_contra hlt; push Not at hlt
    rcases lt_or_ge s t₀ with h1 | h2
    · exact hs.2 (hleft_eq s ⟨hs.1.1, h1⟩)
    · exact hs.2 (hg_zero s ⟨h2, hlt.le⟩)
  have hle_inf : t₀ + δ ≤ t₀ := le_csInf hS_ne hdisj
  linarith

/-- On `[-1/2, 0]`, `halfStepHistoryO ... 1 t` equals `halfStroboscopicO ... ⟨t + 1/2, _⟩`. -/
theorem halfStepHistoryO_one_eq_halfStroboscopicO (F : ℝ → ℝ) (hF : ContDiff ℝ 1 F)
    {τ ε M ℓ : ℝ} (hτ : 0 < τ) (hM : 1 < M) (hℓ : τ * supAbsOn M F ≤ ℓ) (x₀ : ℝ → ℝ)
    (hx₀_cont : ContinuousOn x₀ (Set.Icc (-3 / 2 : ℝ) 0))
    (hx₀_lip : windowAtZero x₀ hx₀_cont ∈ C0LSet (-3 / 2) 0 (by norm_num) ℓ)
    (hx₀_bd : ∀ t ∈ Set.Icc (-3 / 2 : ℝ) 0, |x₀ t| ≤ M)
    (hε : |ε| ≤ if τ * ℓ * supAbsOn M (deriv F) = 0 then
        1 / (2 * (M + τ * supAbsOn M F / 2))
      else min (1 / (2 * (M + τ * supAbsOn M F / 2)))
        (1 / (τ * ℓ * supAbsOn M (deriv F))))
    (hcO : ContractingWith (1 / 2 : ℝ≥0)
      (opO F hF.continuous τ ε hτ (by linarith) hℓ (windowAtZero x₀ hx₀_cont)
        (fun t ↦ by rw [windowAtZero_apply]; exact hx₀_bd t.1 t.2)))
    {t : ℝ} (ht : t ∈ Set.Icc (-(1 / 2 : ℝ)) 0) :
    halfStepHistoryO F hF τ ε M ℓ hτ hM hℓ x₀ hx₀_cont hx₀_lip hx₀_bd hε 1 t =
      halfStroboscopicO F hF hτ hM hℓ (windowAtZero x₀ hx₀_cont)
        (fun s ↦ by rw [windowAtZero_apply]; exact hx₀_bd s.1 s.2) hcO
        ⟨t + 1 / 2, by linarith [ht.1], by linarith [ht.2]⟩ := by
  have hsol := halfStepHistoryO_solves F hF hτ hM hℓ x₀ hx₀_cont hx₀_lip hx₀_bd hε 1
    (fun k hk s hs ↦ by
      obtain rfl : k = 0 := Nat.lt_one_iff.mp hk
      simpa [halfStepHistoryO_zero] using hx₀_bd s hs)
  rw [Nat.cast_one] at hsol
  have heq := isLocalStateDepDelaySol_eq_halfStroboscopicO F hF hτ hM hℓ x₀ hx₀_cont hx₀_lip
    hx₀_bd hε hcO hsol ⟨t + 1 / 2, by linarith [ht.1], by linarith [ht.2]⟩
  simpa [sub_add_cancel] using heq

/-- **Comparison of glued approximate half-step `approxHalfStep` with the exact first half-step
`halfStepHistoryO ... 1`**: they agree identically on `[-2, -1/2]`, and differ by at most
`(1 / 2) * dist (widenC0LZeroFun hK ψ) yTilde ≤ ν / 2` on `[-1/2, 0]` (and hence by at most
`ν / 2` on all of `[-2, 0]`). -/
theorem approxHalfStep_dist_exact_le (F : ℝ → ℝ) (hF : ContDiff ℝ 1 F) {τ ε M ℓ : ℝ}
    (hτ : 0 < τ) (hM : 1 < M) (hℓ : τ * supAbsOn M F ≤ ℓ) (x₀ : ℝ → ℝ)
    (hx₀_cont : ContinuousOn x₀ (Set.Icc (-3 / 2 : ℝ) 0))
    (hx₀_lip : windowAtZero x₀ hx₀_cont ∈ C0LSet (-3 / 2) 0 (by norm_num) ℓ)
    (hx₀_bd : ∀ t ∈ Set.Icc (-3 / 2 : ℝ) 0, |x₀ t| ≤ M)
    (hε : |ε| ≤ if τ * ℓ * supAbsOn M (deriv F) = 0 then
        1 / (2 * (M + τ * supAbsOn M F / 2))
      else min (1 / (2 * (M + τ * supAbsOn M F / 2)))
        (1 / (τ * ℓ * supAbsOn M (deriv F))))
    (yTilde : C0LZeroFun ((windowAtZero x₀ hx₀_cont) ⟨0, by norm_num⟩)
      (M + τ * supAbsOn M F) ℓ)
    {ν : ℝ}
    (hcO : ContractingWith (1 / 2 : ℝ≥0)
      (opO F hF.continuous τ ε hτ (by linarith) hℓ (windowAtZero x₀ hx₀_cont)
        (fun t ↦ by rw [windowAtZero_apply]; exact hx₀_bd t.1 t.2)))
    (hK : M + τ * supAbsOn M F / 2 ≤ M + τ * supAbsOn M F)
    (hν : dist (widenC0LZeroFun hK (halfStroboscopicO F hF hτ hM hℓ (windowAtZero x₀ hx₀_cont)
      (fun t ↦ by rw [windowAtZero_apply]; exact hx₀_bd t.1 t.2) hcO)) yTilde ≤ ν) :
    (∀ t ∈ Set.Icc (-2 : ℝ) (-(1 / 2 : ℝ)),
      approxHalfStep x₀ yTilde.toContinuousMap t =
        halfStepHistoryO F hF τ ε M ℓ hτ hM hℓ x₀ hx₀_cont hx₀_lip hx₀_bd hε 1 t) ∧
    (∀ t ∈ Set.Icc (-(1 / 2 : ℝ)) 0,
      |approxHalfStep x₀ yTilde.toContinuousMap t -
        halfStepHistoryO F hF τ ε M ℓ hτ hM hℓ x₀ hx₀_cont hx₀_lip hx₀_bd hε 1 t| ≤
        (1 / 2 : ℝ) * dist (widenC0LZeroFun hK
          (halfStroboscopicO F hF hτ hM hℓ (windowAtZero x₀ hx₀_cont)
            (fun t ↦ by rw [windowAtZero_apply]; exact hx₀_bd t.1 t.2) hcO)) yTilde) ∧
    (∀ t ∈ Set.Icc (-2 : ℝ) 0,
      |approxHalfStep x₀ yTilde.toContinuousMap t -
        halfStepHistoryO F hF τ ε M ℓ hτ hM hℓ x₀ hx₀_cont hx₀_lip hx₀_bd hε 1 t| ≤ ν / 2) := by
  let ψ := halfStroboscopicO F hF hτ hM hℓ (windowAtZero x₀ hx₀_cont)
    (fun t ↦ by rw [windowAtZero_apply]; exact hx₀_bd t.1 t.2) hcO
  have hleft : ∀ t ∈ Set.Icc (-2 : ℝ) (-(1 / 2 : ℝ)),
      approxHalfStep x₀ yTilde.toContinuousMap t =
        halfStepHistoryO F hF τ ε M ℓ hτ hM hℓ x₀ hx₀_cont hx₀_lip hx₀_bd hε 1 t := by
    intro t ht
    rw [approxHalfStep_of_le_neg_half x₀ yTilde.toContinuousMap ht.2]
    have ht' : t + 1 / 2 ∈ Set.Icc (-3 / 2 - ((0 : ℕ) : ℝ) / 2) 0 := by
      simp only [Nat.cast_zero, zero_div, sub_zero]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hshift := halfStepHistoryO_shift_eq F hF hτ hM hℓ x₀ hx₀_cont hx₀_lip hx₀_bd hε ht'
    rw [zero_add, show t + 1 / 2 - 1 / 2 = t by ring, halfStepHistoryO_zero] at hshift
    exact hshift.symm
  have hright : ∀ t ∈ Set.Icc (-(1 / 2 : ℝ)) 0,
      |approxHalfStep x₀ yTilde.toContinuousMap t -
        halfStepHistoryO F hF τ ε M ℓ hτ hM hℓ x₀ hx₀_cont hx₀_lip hx₀_bd hε 1 t| ≤
        (1 / 2 : ℝ) * dist (widenC0LZeroFun hK ψ) yTilde := by
    intro t ht
    have hmatch : yTilde.toContinuousMap ⟨0, by norm_num⟩ = x₀ 0 := by
      rw [yTilde.map_zero, windowAtZero_apply]
    rw [approxHalfStep_of_mem_Icc x₀ hmatch ht,
      halfStepHistoryO_one_eq_halfStroboscopicO F hF hτ hM hℓ x₀ hx₀_cont hx₀_lip hx₀_bd hε hcO ht]
    let s : Set.Icc (0 : ℝ) (1 / 2) := ⟨t + 1 / 2, by linarith [ht.1], by linarith [ht.2]⟩
    rw [abs_sub_comm]
    have hpt := C0LZeroFun.abs_sub_le_half_dist (widenC0LZeroFun hK ψ) yTilde s
    simpa [ψ, s, widenC0LZeroFun_apply, C0LZeroFun.coe_apply] using hpt
  refine ⟨hleft, hright, fun t ht ↦ ?_⟩
  rcases le_or_gt t (-(1 / 2 : ℝ)) with ht1 | ht2
  · rw [hleft t ⟨ht.1, ht1⟩, sub_self, abs_zero]
    linarith [dist_nonneg.trans hν]
  · exact (hright t ⟨ht2.le, ht.2⟩).trans (by linarith)

/-! ### Joint non-vacuity theorem on `cubicIkedaF` -/

/-- Smoothness (`ContDiff ℝ (⊤ : ℕ∞)`) of the Cubic Ikeda nonlinearity
`cubicIkedaF u = u - u ^ 3`. -/
theorem contDiff_cubicIkedaF : ContDiff ℝ (⊤ : ℕ∞) cubicIkedaF := by
  rw [funext cubicIkedaF_apply]
  exact contDiff_id.sub (contDiff_id.pow 3)

private lemma deriv_cubicIkedaF (u : ℝ) : deriv cubicIkedaF u = 1 - 3 * u ^ 2 := by
  rw [funext cubicIkedaF_apply]
  have hd : HasDerivAt (fun v : ℝ ↦ v - v ^ 3) (1 - 3 * u ^ 2) u := by
    simpa using (hasDerivAt_id u).fun_sub ((hasDerivAt_pow 3 u).congr_deriv (by ring))
  exact hd.deriv

private lemma supAbsOn_cubicIkedaF_two : supAbsOn 2 cubicIkedaF = 6 := by
  have hcont : Continuous cubicIkedaF := contDiff_cubicIkedaF.continuous
  refine le_antisymm ?_ ?_
  · rw [supAbsOn_def]
    refine csSup_le ⟨|cubicIkedaF 0|, 0, by norm_num, rfl⟩ ?_
    rintro _ ⟨u, hu, rfl⟩
    dsimp only; rw [cubicIkedaF_apply]
    have hub : |u| ≤ 2 := abs_le.mpr hu
    rcases le_or_gt |u| 1 with hu1 | hu1
    · have hu_ab := abs_le.mp hu1
      have h3 : |u ^ 3| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg u) hu1
      exact (abs_sub _ _).trans (by linarith)
    · have hu_sq_ge : 1 ≤ u ^ 2 := by nlinarith [sq_abs u]
      have hu_sq_le : u ^ 2 ≤ 4 := by nlinarith [sq_abs u]
      have hfac : |u - u ^ 3| = |u| * |1 - u ^ 2| := by
        rw [show u - u ^ 3 = u * (1 - u ^ 2) by ring, abs_mul]
      rw [hfac, abs_of_nonpos (by linarith : 1 - u ^ 2 ≤ 0)]
      nlinarith [abs_nonneg u]
  · have h2 := abs_le_supAbsOn hcont (by norm_num : |(2 : ℝ)| ≤ 2)
    rw [cubicIkedaF_apply] at h2; norm_num at h2; exact h2

private lemma supAbsOn_deriv_cubicIkedaF_two : supAbsOn 2 (deriv cubicIkedaF) = 11 := by
  have hcont : Continuous (deriv cubicIkedaF) :=
    (contDiff_cubicIkedaF.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).continuous_deriv
      (by norm_num)
  refine le_antisymm ?_ ?_
  · rw [supAbsOn_def]
    refine csSup_le ⟨|deriv cubicIkedaF 0|, 0, by norm_num, rfl⟩ ?_
    rintro _ ⟨u, hu, rfl⟩
    dsimp only; rw [deriv_cubicIkedaF, abs_le]
    have hsq : u ^ 2 ≤ 4 := by nlinarith [hu.1, hu.2]
    exact ⟨by linarith, by linarith [sq_nonneg u]⟩
  · have h2 := abs_le_supAbsOn hcont (by norm_num : |(2 : ℝ)| ≤ 2)
    rw [deriv_cubicIkedaF] at h2; norm_num at h2; exact h2

/-- **Joint non-vacuity witness on `cubicIkedaF`** ($F(u) = u - u^3$): with `τ = 1`, `M = 2`,
`a = 1`, `ℓ = 14`, and the non-constant smooth initial history `x₀(u) = u / 2` on `[-3/2, 0]`,
there exist strictly positive `ε > 0` and `q₁ ≥ 2` such that Proposition 1, repaired
Proposition 2 (`a = 1`), `comp_deriv_bounds_of_contDiff`, repaired Lemma 2 (`0 < |ε|`),
repaired Proposition 3, and the orbit step approximation bound (`dist ≤ ν`, `‖·‖ ≤ ν / 2`) all
hold simultaneously for every `q ≥ q₁` and every tolerance `ν > 0`. -/
theorem cubicIkeda_joint_nonvacuity {ν : ℝ} (hν : 0 < ν) :
    let x₀ : ℝ → ℝ := fun u ↦ u / 2
    let hx₀_cont : ContinuousOn x₀ (Set.Icc (-3 / 2 : ℝ) 0) :=
      (continuous_id.div_const 2).continuousOn
    let zIcc : C(Set.Icc (-3 / 2 : ℝ) 0, ℝ) := windowAtZero x₀ hx₀_cont
    let H : ℝ → ℝ := fun u ↦ cubicIkedaF (zIcc (Set.projIcc (-3 / 2 : ℝ) 0 (by norm_num) u))
    x₀ (-1) ≠ x₀ 0 ∧
      ContDiff ℝ (⊤ : ℕ∞) x₀ ∧
      (∀ u ∈ Set.Icc (-3 / 2 : ℝ) 0, |x₀ u| ≤ (2 : ℝ)) ∧
      zIcc ∈ C0LSet (-3 / 2) 0 (by norm_num) 14 ∧
      ∃ (ε : ℝ) (q₁ : ℕ), 0 < ε ∧ 2 ≤ q₁ ∧
        ∃ (hzM : ∀ t : Set.Icc (-3 / 2 : ℝ) 0, |zIcc t| ≤ (2 : ℝ))
          (hℓO : (1 : ℝ) * supAbsOn 2 cubicIkedaF ≤ 14)
          (hℓJ : (1 : ℝ) * supAbsOn 2 cubicIkedaF +
            (1 : ℝ) * 1 * (2 + 1 * supAbsOn 2 cubicIkedaF / 2) ≤ 14)
          (hε_dom : |ε| ≤ 1 / (2 * (2 + 1 * supAbsOn 2 cubicIkedaF)))
          (hcO : ContractingWith (1 / 2 : ℝ≥0)
            (opO cubicIkedaF contDiff_cubicIkedaF.continuous 1 ε
              one_pos (by norm_num) hℓO zIcc hzM))
          (hcJ : ContractingWith (1 / 2 : ℝ≥0)
            (opJ cubicIkedaF contDiff_cubicIkedaF.continuous 1 1 ε
              zero_le_one one_pos (by norm_num) hℓJ zIcc hzM))
          (hH_cont : ContinuousOn H (Set.Icc (-3 / 2 : ℝ) 0)),
          ContDiffOn ℝ 2 H (Set.Ioo (-3 / 2 : ℝ) 0) ∧
            (∀ u ∈ Set.Ioo (-3 / 2 : ℝ) 0,
              DifferentiableAt ℝ H u ∧ DifferentiableAt ℝ (deriv H) u ∧
              |deriv H u| ≤ supAbsOn 2 (deriv cubicIkedaF) * (1 / 2 : ℝ) ∧
              |deriv (deriv H) u| ≤
                supAbsOn 2 (deriv (deriv cubicIkedaF)) * (1 / 2 : ℝ) ^ 2 +
                  supAbsOn 2 (deriv cubicIkedaF) * 0) ∧
            (∀ w₁ w₂ : C0LZeroFun (zIcc ⟨0, by norm_num⟩)
                (2 + 1 * supAbsOn 2 cubicIkedaF) 14,
              derivSupNorm 0 (1 / 2) (by norm_num)
                (compDelayMap H hH_cont
                    (by have := supAbsOn_nonneg (by norm_num : (0 : ℝ) ≤ 2) cubicIkedaF
                        positivity) hε_dom w₁ -
                  compDelayMap H hH_cont
                    (by have := supAbsOn_nonneg (by norm_num : (0 : ℝ) ≤ 2) cubicIkedaF
                        positivity) hε_dom w₂) ≤
                |ε| * ((1 + |ε| * 14) *
                    (supAbsOn 2 (deriv (deriv cubicIkedaF)) * (1 / 2 : ℝ) ^ 2 +
                      supAbsOn 2 (deriv cubicIkedaF) * 0) / 2 +
                    supAbsOn 2 (deriv cubicIkedaF) * (1 / 2 : ℝ)) * dist w₁ w₂) ∧
            ∀ q : ℕ, q₁ ≤ q →
              ∃ (hq : 2 ≤ q)
                (hinv : ∀ w : C0LZeroFun (zIcc ⟨0, by norm_num⟩)
                    (2 + 1 * supAbsOn 2 cubicIkedaF) 14,
                  opOqFun cubicIkedaF contDiff_cubicIkedaF.continuous q 1 ε zIcc
                    w.toContinuousMap ∈
                    C0LZeroSet (zIcc ⟨0, by norm_num⟩)
                      (2 + 1 * supAbsOn 2 cubicIkedaF) 14),
                ContractingWith (1 / 2 : ℝ≥0)
                  (opOq cubicIkedaF contDiff_cubicIkedaF.continuous q 1 ε hq zIcc hinv) ∧
                let ψ := halfStroboscopicO cubicIkedaF
                  (contDiff_cubicIkedaF.of_le (by norm_num)) one_pos (by norm_num) hℓO zIcc hzM hcO
                let hK : 2 + 1 * supAbsOn 2 cubicIkedaF / 2 ≤
                    2 + 1 * supAbsOn 2 cubicIkedaF := by
                  have := supAbsOn_nonneg (by norm_num : (0 : ℝ) ≤ 2) cubicIkedaF; linarith
                ∃ yTilde : ReducedC0LZeroFun (zIcc ⟨0, by norm_num⟩)
                    (2 + 1 * supAbsOn 2 cubicIkedaF) 14 q,
                  dist (widenC0LZeroFun hK ψ) yTilde.1 ≤ ν ∧
                    ‖ψ.toContinuousMap - yTilde.1.toContinuousMap‖ ≤ ν / 2 := by
  intro x₀ hx₀_cont zIcc H
  have hF₁ : ContDiff ℝ 1 cubicIkedaF := contDiff_cubicIkedaF.of_le (by norm_num)
  have hF₂ : ContDiff ℝ 2 cubicIkedaF := contDiff_cubicIkedaF.of_le (by norm_num)
  have hx₀_ne : x₀ (-1) ≠ x₀ 0 := by dsimp [x₀]; norm_num
  have hx₀_cd : ContDiff ℝ (⊤ : ℕ∞) x₀ := contDiff_id.div_const 2
  have hx₀_bd : ∀ u ∈ Set.Icc (-3 / 2 : ℝ) 0, |x₀ u| ≤ (2 : ℝ) := fun u hu ↦ by
    dsimp [x₀]; rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]
    have hub : |u| ≤ 3 / 2 := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩; linarith
  have hzM : ∀ t : Set.Icc (-3 / 2 : ℝ) 0, |zIcc t| ≤ (2 : ℝ) := fun t ↦ by
    dsimp [zIcc]; rw [windowAtZero_apply]; exact hx₀_bd t.1 t.2
  have hzExt_deriv : ∀ u ∈ Set.Ioo (-3 / 2 : ℝ) 0,
      HasDerivAt (fun s ↦ zIcc (Set.projIcc (-3 / 2 : ℝ) 0 (by norm_num) s)) (1 / 2) u := by
    intro u hu
    have hev : (fun s ↦ zIcc (Set.projIcc (-3 / 2 : ℝ) 0 (by norm_num) s)) =ᶠ[𝓝 u] x₀ := by
      filter_upwards [Icc_mem_nhds hu.1 hu.2] with s hs
      rw [Set.projIcc_of_mem (by norm_num) hs, windowAtZero_apply]
    have hdx₀ : HasDerivAt x₀ (1 / 2) u := by
      simpa [x₀] using ((hasDerivAt_id u).div_const 2).congr_deriv (by ring)
    exact hdx₀.congr_of_eventuallyEq hev
  have hzL : zIcc ∈ C0LSet (-3 / 2) 0 (by norm_num) 14 := by
    rw [mem_C0LSet_iff]; intro u hu
    have hd := hzExt_deriv u hu
    exact ⟨hd.differentiableAt, by rw [hd.deriv]; norm_num⟩
  have hz_cd : ContDiffOn ℝ 2 (fun s ↦ zIcc (Set.projIcc (-3 / 2 : ℝ) 0 (by norm_num) s))
      (Set.Ioo (-3 / 2 : ℝ) 0) := by
    have heq : Set.EqOn (fun s ↦ zIcc (Set.projIcc (-3 / 2 : ℝ) 0 (by norm_num) s)) x₀
        (Set.Ioo (-3 / 2 : ℝ) 0) := fun s hs ↦ by
      dsimp only; rw [Set.projIcc_of_mem (by norm_num) ⟨hs.1.le, hs.2.le⟩, windowAtZero_apply]
    exact ((hx₀_cd.of_le (by norm_num)).contDiffOn).congr heq
  have hz₁ : ∀ u ∈ Set.Ioo (-3 / 2 : ℝ) 0,
      |deriv (fun s ↦ zIcc (Set.projIcc (-3 / 2 : ℝ) 0 (by norm_num) s)) u| ≤ (1 / 2 : ℝ) :=
    fun u hu ↦ by rw [(hzExt_deriv u hu).deriv]; norm_num
  have hz₂ : ∀ u ∈ Set.Ioo (-3 / 2 : ℝ) 0,
      |deriv (deriv (fun s ↦ zIcc (Set.projIcc (-3 / 2 : ℝ) 0 (by norm_num) s))) u| ≤ (0 : ℝ) := by
    intro u hu
    have hev : deriv (fun s ↦ zIcc (Set.projIcc (-3 / 2 : ℝ) 0 (by norm_num) s)) =ᶠ[𝓝 u]
        fun _ : ℝ ↦ (1 / 2 : ℝ) := by
      filter_upwards [isOpen_Ioo.mem_nhds hu] with s hs
      exact (hzExt_deriv s hs).deriv
    rw [hev.deriv_eq, deriv_const]; norm_num
  have hcomp := comp_deriv_bounds_of_contDiff hF₂ zIcc hzM hz_cd hz₁ hz₂
  have hH_cont : ContinuousOn H (Set.Icc (-3 / 2 : ℝ) 0) := hcomp.1
  have hH_cd : ContDiffOn ℝ 2 H (Set.Ioo (-3 / 2 : ℝ) 0) := hcomp.2.1
  have hH_diff₁ : ∀ u ∈ Set.Ioo (-3 / 2 : ℝ) 0, DifferentiableAt ℝ H u :=
    fun u hu ↦ (hcomp.2.2.1 u hu).1
  have hH_diff₂ : ∀ u ∈ Set.Ioo (-3 / 2 : ℝ) 0, DifferentiableAt ℝ (deriv H) u :=
    fun u hu ↦ (hcomp.2.2.1 u hu).2
  have hl₁ := hcomp.2.2.2.1
  have hl₂ := hcomp.2.2.2.2
  have hK₀ : supAbsOn 2 cubicIkedaF = 6 := supAbsOn_cubicIkedaF_two
  have hK₁ : supAbsOn 2 (deriv cubicIkedaF) = 11 := supAbsOn_deriv_cubicIkedaF_two
  have hℓO : (1 : ℝ) * supAbsOn 2 cubicIkedaF ≤ 14 := by rw [hK₀]; norm_num
  have hℓJ : (1 : ℝ) * supAbsOn 2 cubicIkedaF +
      (1 : ℝ) * 1 * (2 + 1 * supAbsOn 2 cubicIkedaF / 2) ≤ 14 := by rw [hK₀]; norm_num
  have hℓOq : 2 * (1 : ℝ) * supAbsOn 2 cubicIkedaF ≤ 14 := by rw [hK₀]; norm_num
  let ε : ℝ := 1 / 231
  have hε_pos : 0 < ε := by dsimp [ε]; norm_num
  have hε_dom : |ε| ≤ 1 / (2 * (2 + 1 * supAbsOn 2 cubicIkedaF)) := by
    rw [hK₀, abs_of_pos hε_pos]; dsimp [ε]; norm_num
  have hε_dom' : ε ≤ 1 / (2 * (2 + 1 * supAbsOn 2 cubicIkedaF)) := by
    rw [← abs_of_pos hε_pos]; exact hε_dom
  have hε_contr : ε * 1 * 14 * supAbsOn 2 (deriv cubicIkedaF) < 1 := by
    rw [hK₁]; dsimp [ε]; norm_num
  have hp1 := proposition_1_contraction_explicit cubicIkedaF hF₁ one_pos (by norm_num) hℓO zIcc
    hzL hzM
  have hcO : ContractingWith (1 / 2 : ℝ≥0)
      (opO cubicIkedaF contDiff_cubicIkedaF.continuous 1 ε
        one_pos (by norm_num) hℓO zIcc hzM) := by
    refine hp1.2 ε ?_; rw [hK₀, hK₁, abs_of_pos hε_pos]; dsimp [ε]; norm_num
  have hp2 := proposition_2_friction_contraction_explicit cubicIkedaF hF₁ zero_le_one one_pos
    (by norm_num) hℓJ zIcc hzL hzM
  have hcJ : ContractingWith (1 / 2 : ℝ≥0)
      (opJ cubicIkedaF contDiff_cubicIkedaF.continuous 1 1 ε
        zero_le_one one_pos (by norm_num) hℓJ zIcc hzM) := by
    refine hp2.2 ε ?_; rw [hK₀, hK₁, abs_of_pos hε_pos]; dsimp [ε]; norm_num
  obtain ⟨q₁, hq₁_ge, hstep⟩ := step_orbit_approximation cubicIkedaF hF₂ one_pos (by norm_num)
    hℓOq zIcc hzL hzM hH_diff₁ hH_diff₂ hl₁ hl₂ hε_pos hε_dom' hε_contr hν
  refine ⟨hx₀_ne, hx₀_cd, hx₀_bd, hzL, ε, q₁, hε_pos, hq₁_ge, hzM, hℓO, hℓJ, hε_dom, hcO, hcJ,
    hH_cont, hH_cd, fun u hu ↦ ⟨hH_diff₁ u hu, hH_diff₂ u hu, hl₁ u hu, hl₂ u hu⟩, ?_, ?_⟩
  · intro w₁ w₂
    have hK₂_pos : 0 < 2 + 1 * supAbsOn 2 cubicIkedaF := by rw [hK₀]; norm_num
    exact (lemma_2_comp_deriv_dist_le hK₂_pos hε_dom
      w₁ w₂ H hH_cont hH_diff₁ hH_diff₂ hl₁ hl₂).2
  · intro q hq
    obtain ⟨hq2, _, hinv, hcOq, hfor⟩ := hstep q hq ε (by rw [abs_of_pos hε_pos])
    have hz₀_le : |zIcc ⟨0, by norm_num⟩| ≤ 2 + 1 * supAbsOn 2 cubicIkedaF := by
      have hz0 := hzM ⟨0, by norm_num⟩; rw [hK₀]; linarith
    let f₀ : ReducedC0LZeroFun (zIcc ⟨0, by norm_num⟩) (2 + 1 * supAbsOn 2 cubicIkedaF) 14 q :=
      constReducedC0LZeroFun (by omega) (by norm_num) hz₀_le
    obtain ⟨m, _, hm_for⟩ := hfor f₀
    obtain ⟨hdist, hnorm⟩ := hm_for m le_rfl
    exact ⟨hq2, hinv, hcOq, _, hdist, hnorm⟩

end Papers.arxiv_2211_09914

end

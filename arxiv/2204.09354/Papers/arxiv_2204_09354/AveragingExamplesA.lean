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

public import Papers.arxiv_2204_09354.AsymptoticSplittable
public import Papers.arxiv_2204_09354.AveragingABLV5
public import Papers.arxiv_2204_09354.ExampleB.SpecialCases
public import Papers.arxiv_2204_09354.Preliminaries

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Fin.VecNotation
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Examples of Asymptotically Splittable Feller Processes (Examples 9.2.1, 4, 5, and 6)

Formalizes Section 9.2 (, `konkusarchiv.tex`, ll. 1370–1449) of Adam Bobrowski,
*Concatenation of dishonest Feller processes, exit laws, and limit theorems on graphs*,
`arXiv:2204.09354v1`, under standard Lean axioms:
1. Unlabeled Example 9.2.1 (`ex0Semigroup`, ll. 1374–1387).
2. Example `\ref{ex:4}` (Exponential killing `A - α I`, ll. 1389–1397).
3. Example `\ref{ex:5}` (Example B with `¬(p = 1 ∧ q = 1)`, `c, d > 0`, ll. 1402–1445) and
   the `p = q = 1` counterexample.
4. Example `\ref{ex:6}` (One-exit Example B with `d = 0, q < 1, c > 0`, ll. 1447–1449).

## Formalization Notes

* `konkusarchiv.tex` (l. 1425): In Example `\ref{ex:5}`, $\lambda \sqrt{2\lambda} / \Delta \to
  -1/(4M)$ as $\lambda \to 0^+$ and $\beta_1(1-q) - \beta_2(p-1) = 2M F_g$ where
  $F_g = \mathrm{exa5Functional}(g)$. The source prints $-1/(2M)$ and $-1/M$ on the two LHS
  terms and $1/M$ on the RHS; summing the two printed LHS terms yields $3 F_g \neq F_g$ when
  $F_g \neq 0$ (`exa5_det_formula_and_erratum`, `exa5_det_sum_erratum_ne`).
* `konkusarchiv.tex` (l. 1436, `\eqref{eoas:2}`): prints $\ell_{\lambda,\varepsilon}^1$ in place
  of $\ell_{\lambda,\varepsilon}^2$ on the second limit (`tendsto_exaBEll_scaling`).
-/

public section

noncomputable section

open Filter MeasureTheory OperatorSemigroup ProbabilityTheory Set TauCeti.Semigroups
open scoped BigOperators NNReal Topology

namespace Papers.arxiv_2204_09354

private lemma tendsto_continuous_nhdsGT_zero {E : Type*} [TopologicalSpace E] {f : ℝ → E}
    (y : E) (hf : Continuous f) (hy : f 0 = y) : Tendsto f (𝓝[>] 0) (𝓝 y) :=
  hy ▸ (hf.tendsto 0).mono_left nhdsWithin_le_nhds

private lemma tendsto_mul_pos_nhdsGT {a : ℝ} (ha : 0 < a) :
    Tendsto (fun ε : ℝ ↦ ε * a) (𝓝[>] 0) (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨tendsto_continuous_nhdsGT_zero 0 (by fun_prop) (zero_mul a),
    eventually_of_mem self_mem_nhdsWithin fun _ hε ↦ mul_pos hε ha⟩

private lemma tendsto_const_add_mul_smul {E : Type*} [TopologicalSpace E] [AddCommMonoid E]
    [ContinuousAdd E] [Module ℝ E] [ContinuousSMul ℝ E] (x y : E) (a : ℝ) :
    Tendsto (fun ε : ℝ ↦ x + (ε * a) • y) (𝓝[>] 0) (𝓝 x) := by
  simpa using tendsto_const_nhds.add ((tendsto_continuous_nhdsGT_zero 0
    (f := fun ε : ℝ ↦ ε * a) (by fun_prop) (zero_mul a)).smul (tendsto_const_nhds (x := y)))

/-! ### 1. Unlabeled Example 9.2.1: Transport-Exit Process `ex0Semigroup` -/

section Example921

/-- Rank-one stationary limit projection `f ↦ f(1) • 1` on `C(UnitI, ℝ)`. -/
@[expose]
def ex0LimitProj : C(UnitI, ℝ) →L[ℝ] C(UnitI, ℝ) :=
  (ContinuousMap.evalCLM ℝ unitOne).smulRight (1 : C(UnitI, ℝ))

theorem ex0LimitProj_def :
    ex0LimitProj = (ContinuousMap.evalCLM ℝ unitOne).smulRight (1 : C(UnitI, ℝ)) := rfl

@[simp]
theorem ex0LimitProj_apply (f : C(UnitI, ℝ)) :
    ex0LimitProj f = f unitOne • (1 : C(UnitI, ℝ)) := rfl

/-- The conservative transport semigroup `ex0Semigroup 0 le_rfl` reaches `ex0LimitProj f` at all
times `t ≥ 1` and hence converges as `t → ∞`. -/
theorem tendsto_ex0Semigroup_atTop (f : C(UnitI, ℝ)) :
    Tendsto (fun t : ℝ ↦ (ex0Semigroup 0 le_rfl).realOperator t f)
      atTop (𝓝 (ex0LimitProj f)) := by
  refine tendsto_atTop_of_eventually_const (i₀ := (1 : ℝ)) fun t (ht : 1 ≤ t) ↦ ?_; ext x
  rw [StronglyContinuousSemigroup.realOperator_def,
    ContractionSemigroup.toStronglyContinuousSemigroup_apply, ex0Semigroup_apply,
    ex0Op_apply_eq_projIcc, ex0LimitProj_apply, ContinuousMap.smul_apply, ContinuousMap.one_apply,
    smul_eq_mul, mul_one, Real.coe_toNNReal t (zero_le_one.trans ht),
    Set.projIcc_of_right_le zero_le_one (by linarith [x.2.1])]
  simp only [neg_zero, zero_mul, Real.exp_zero, one_mul]; rfl

/-- Rescaled resolvent formula (`konkusarchiv.tex`, l. 1383) for `ex0Semigroup (ε * α)`. -/
theorem resolventFun_rescale_inv_ex0Semigroup {α ε lam : ℝ} (hα : 0 < α) (hε : 0 < ε)
    (hlam : 0 < lam) (f : C(UnitI, ℝ)) (x : UnitI) :
    ((ex0Semigroup (ε * α) (mul_pos hε hα).le).rescale ε⁻¹.toNNReal).resolventFun lam f x =
      (ε * ∫ y in (x : ℝ)..1, Real.exp (ε * lam * ((x : ℝ) - y)) * unitIExtend f y) +
        Real.exp (ε * lam * ((x : ℝ) - 1)) * (f unitOne / (lam + α)) := by
  rw [resolventFun_rescale_toNNReal_inv _ hε hlam, smul_apply, ContinuousMap.smul_apply,
    smul_eq_mul, resolventFun_ex0Semigroup_apply _ _ (mul_pos hε hα).le (mul_pos hε hlam) f x,
    mul_add]
  congr 1; rw [← mul_assoc, mul_comm ε (Real.exp _), mul_assoc]; congr 1
  rw [show ε * lam + ε * α = ε * (lam + α) by ring]
  field_simp [hε.ne', (add_pos hlam hα).ne']

/-- **Unlabeled Example 9.2.1 (`konkusarchiv.tex`, ll. 1374–1387)**: for `α > 0`, `ex0Semigroup`
with speed parameter `ε ↦ ε * α` is asymptotically splittable with `κ = 1`, `S₀ = ex0Semigroup 0`,
`P = ex0LimitProj`, `γ = α`, and `ρ = ![1]`. -/
theorem isAsymptoticallySplittable_ex0Semigroup {α : ℝ} (hα : 0 < α) :
    IsAsymptoticallySplittable
      (fun ε ↦ ex0Semigroup (max 0 (ε * α)) (le_max_left 0 _))
      (fun _ _ ↦ (1 : C(UnitI, ℝ))) (ex0Semigroup 0 le_rfl) ex0LimitProj α ![1] := by
  refine ⟨?_, ?_, ?_, ?_, hα, ?_⟩
  · intro ε hε; have hεα := mul_pos hε.1 hα; have hmax : max 0 (ε * α) = ε * α :=
      max_eq_right hεα.le
    have hF := isFellerSemigroupC_ex0Semigroup (max 0 (ε * α)) (le_max_left 0 _)
    refine ⟨hF, isFellerBoundaryFamily_iff.mpr
      ⟨?_, fun _ ↦ IsFellerResolvent.isExcessive_one (IsFellerResolvent.of_semigroup hF),
        fun _ ↦ ⟨1, one_pos, fun heq ↦ ?_⟩, by simp⟩⟩
    · rw [(fixedPoint_eq_zero_iff_ker_eq_bot (fun _ _ ↦ rfl)),
        ← ex0Generator_eq_generator_ex0Semigroup]
      exact ker_ex0Generator_eq_bot (lt_of_lt_of_le hεα (le_max_right 0 _))
    · have hval := congrArg (fun g : C(UnitI, ℝ) ↦ g unitOne) heq
      have hlife := lifetimeExitLaw_ex0Semigroup_apply (max 0 (ε * α)) 1 (le_max_left 0 _)
        one_pos unitOne
      simp only [ContinuousMap.smul_apply, smul_eq_mul, one_mul, ContinuousMap.one_apply] at hval
      rw [lifetimeExitLaw_apply, hval, mul_one, sub_self, hmax,
        show (unitOne : ℝ) = 1 from rfl, sub_self, mul_zero, Real.exp_zero, one_mul] at hlife
      linarith [div_pos hεα (by linarith : 0 < 1 + ε * α)]
  · intro j; obtain rfl : j = 0 := Subsingleton.elim j 0
    simpa only [Matrix.cons_val_zero, one_smul] using tendsto_const_nhds
  · intro f lam hlam
    have hc : ContinuousAt (fun ε : ℝ ↦ |f unitOne / (lam + ε * α) - f unitOne / lam|) 0 :=
      ((continuousAt_const.div (by fun_prop) (by linarith)).sub continuousAt_const).abs
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa using hc.tendsto.mono_left nhdsWithin_le_nhds))
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [ContinuousMap.norm_le _ (abs_nonneg _)]; intro x
    rw [Real.norm_eq_abs, ContinuousMap.sub_apply,
      resolventFun_ex0Semigroup_apply (max 0 (ε * α)) lam (le_max_left 0 _) hlam f x,
      resolventFun_ex0Semigroup_apply 0 lam le_rfl hlam f x, add_zero,
      max_eq_right (mul_pos hε hα).le, add_sub_add_left_eq_sub, ← mul_sub, abs_mul,
      abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos hlam.le (by linarith [x.2.2])))
  · exact ⟨isFellerSemigroupC_ex0Semigroup 0 le_rfl,
      (isConservative_ex0Semigroup_iff 0 le_rfl).mpr rfl, tendsto_ex0Semigroup_atTop,
      fun f ↦ ⟨f unitOne, rfl⟩⟩
  · intro f lam hlam
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (tendsto_continuous_nhdsGT_zero 0
        (f := fun ε : ℝ ↦ ε * ‖f‖ + (1 - Real.exp (-(ε * lam))) * (|f unitOne| / (lam + α)))
        (by fun_prop) (by simp)))
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [ContinuousMap.norm_le _ (add_nonneg (mul_nonneg hε.le (norm_nonneg f))
      (mul_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith)))
        (div_nonneg (abs_nonneg _) (add_pos hlam hα).le)))]; intro x
    rw [Real.norm_eq_abs, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
      ContinuousMap.smul_apply, ex0LimitProj_apply, ContinuousMap.smul_apply,
      ContinuousMap.one_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one,
      resolventFun_ex0Semigroup_apply (max 0 (ε * α)) (ε * lam) (le_max_left 0 _)
        (mul_pos hε hlam) f x, max_eq_right (mul_pos hε hα).le,
      show ε * ((∫ y in (x : ℝ)..1, Real.exp (ε * lam * ((x : ℝ) - y)) * unitIExtend f y) +
          Real.exp (ε * lam * ((x : ℝ) - 1)) * (f unitOne / (ε * lam + ε * α))) -
          (lam + α)⁻¹ * f unitOne =
        ε * (∫ y in (x : ℝ)..1, Real.exp (ε * lam * ((x : ℝ) - y)) * unitIExtend f y) +
          (Real.exp (ε * lam * ((x : ℝ) - 1)) - 1) * (f unitOne / (lam + α)) by
        rw [show ε * lam + ε * α = ε * (lam + α) by ring]
        field_simp [hε.ne', (add_pos hlam hα).ne']; ring]
    have hint_le : |∫ y in (x : ℝ)..1,
        Real.exp (ε * lam * ((x : ℝ) - y)) * unitIExtend f y| ≤ ‖f‖ := by
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (x : ℝ)) (b := 1)
        (C := ‖f‖) (f := fun y ↦ Real.exp (ε * lam * ((x : ℝ) - y)) * unitIExtend f y)
        fun y hy ↦ by
          rw [Set.uIoc_of_le x.2.2] at hy; rw [Real.norm_eq_abs, abs_mul,
            abs_of_pos (Real.exp_pos _)]
          exact (mul_le_mul (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos
            (mul_pos hε hlam).le (by linarith [hy.1]))) (abs_unitIExtend_le f y) (abs_nonneg _)
            zero_le_one).trans_eq (one_mul _)
      exact (Real.norm_eq_abs _ ▸ hnorm).trans (mul_le_of_le_one_right (norm_nonneg f)
        (by rw [abs_of_nonneg (sub_nonneg.mpr x.2.2)]; linarith [x.2.1]))
    have hexp_diff : |Real.exp (ε * lam * ((x : ℝ) - 1)) - 1| ≤ 1 - Real.exp (-(ε * lam)) := by
      rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos
        (mul_pos hε hlam).le (by linarith [x.2.2])))), neg_sub]
      linarith [Real.exp_le_exp.mpr (show -(ε * lam) ≤ ε * lam * ((x : ℝ) - 1) by
        nlinarith [x.2.1, mul_pos hε hlam])]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos hε, abs_mul, abs_div, abs_of_pos (add_pos hlam hα)]; gcongr

end Example921

/-! ### 2. Example 4: Exponential Killing `A_α = A - α I` -/

section Example4

private lemma resolventFun_norm_le_inv {S : Type*} [TopologicalSpace S] [CompactSpace S]
    {T : ContractionSemigroup C(S, ℝ)} (hRT : IsFellerResolvent T.resolventFun)
    {mu : ℝ} (hmu : 0 < mu) (f : C(S, ℝ)) : ‖T.resolventFun mu f‖ ≤ mu⁻¹ * ‖f‖ := by
  have h1 := (mu • T.resolventFun mu).le_opNorm f
  rw [smul_apply, norm_smul, Real.norm_of_nonneg hmu.le] at h1
  exact (le_inv_mul_iff₀ hmu).mpr (h1.trans (mul_le_of_le_one_left (norm_nonneg f)
    (hRT.norm_smul_le_one hmu)))

/-- Small-`λ` Abel limit `lam • T.resolventFun lam f → P f` as `lam → 0⁺` when
`T.realOperator t f → P f` as `t → ∞`. -/
theorem tendsto_smul_resolventFun_nhdsGT_zero_of_conservative
    {S : Type*} [TopologicalSpace S] [CompactSpace S]
    {T : ContractionSemigroup C(S, ℝ)} {P : C(S, ℝ) →L[ℝ] C(S, ℝ)}
    (hlim : ∀ f : C(S, ℝ), Tendsto (fun t : ℝ ↦ T.realOperator t f) atTop (𝓝 (P f)))
    (f : C(S, ℝ)) :
    Tendsto (fun lam : ℝ ↦ lam • T.resolventFun lam f) (𝓝[>] 0) (𝓝 (P f)) := by
  simpa only [ContractionSemigroup.resolventFun_eq] using
    tendsto_smul_resolventFun_nhdsGT_zero_of_tendsto_atTop T.hasGrowthBound (hlim f)

/-- Rescaled resolvent identity (`konkusarchiv.tex`, l. 1397) for `killedShiftSemigroup`. -/
theorem resolventFun_rescale_inv_killedShiftSemigroup
    {S : Type*} [TopologicalSpace S] [CompactSpace S]
    (T : ContractionSemigroup C(S, ℝ)) {α ε lam : ℝ} (hα : 0 < α) (hε : 0 < ε)
    (hlam : 0 < lam) (f : C(S, ℝ)) :
    ((killedShiftSemigroup T (ε * α) (mul_pos hε hα).le).rescale
        ε⁻¹.toNNReal).resolventFun lam f =
      ((ε * (lam + α)) / (lam + α)) • T.resolventFun (ε * (lam + α)) f := by
  rw [resolventFun_rescale_toNNReal_inv _ hε hlam, smul_apply,
    resolventFun_killedShiftSemigroup, killedShiftResolvent_apply _ _ (mul_pos hε hlam),
    mul_div_cancel_right₀ _ (add_pos hlam hα).ne', show ε * lam + ε * α = ε * (lam + α) by ring]

/-- **Example `\ref{ex:4}` (`konkusarchiv.tex`, ll. 1389–1397)**: for any conservative Feller
semigroup `T` converging strongly as `t → ∞` to a rank-one projection `P`, exponential killing
`killedShiftSemigroup T (ε * α)` is asymptotically splittable with `κ = 1`, `S₀ = T`, `γ = α`,
and `ρ = ![1]`. -/
theorem isAsymptoticallySplittable_killedShiftSemigroup
    {S : Type*} [TopologicalSpace S] [CompactSpace S] [Nonempty S]
    {T : ContractionSemigroup C(S, ℝ)} (hT : IsFellerSemigroupC T)
    (hcons : IsFellerSemigroupC.isConservative T)
    {P : C(S, ℝ) →L[ℝ] C(S, ℝ)}
    (hlim : ∀ f : C(S, ℝ), Tendsto (fun t : ℝ ↦ T.realOperator t f) atTop (𝓝 (P f)))
    (hconst : ∀ f : C(S, ℝ), ∃ a : ℝ, P f = a • (1 : C(S, ℝ)))
    {α : ℝ} (hα : 0 < α) :
    IsAsymptoticallySplittable
      (fun ε ↦ killedShiftSemigroup T (max 0 (ε * α)) (le_max_left 0 _))
      (fun _ _ ↦ (1 : C(S, ℝ))) T P α ![1] := by
  have hRT := IsFellerResolvent.of_semigroup hT
  have hconsR := (isConservative_iff_isConservative_resolventFun T).mp hcons
  refine ⟨?_, ?_, ?_, ⟨hT, hcons, hlim, hconst⟩, hα, ?_⟩
  · intro ε hε; have hεα := mul_pos hε.1 hα; have hmax : max 0 (ε * α) = ε * α :=
      max_eq_right hεα.le
    have hF := isFellerSemigroupC_killedShiftSemigroup hT (le_max_left 0 (ε * α))
    refine ⟨hF, isFellerBoundaryFamily_iff.mpr
      ⟨fun f ⟨lam, hlam, hfix⟩ ↦ ?_,
        fun _ ↦ IsFellerResolvent.isExcessive_one (IsFellerResolvent.of_semigroup hF),
        fun _ ↦ ⟨1, one_pos, fun hfix ↦ ?_⟩, by simp⟩⟩
    · rw [resolventFun_killedShiftSemigroup, killedShiftResolvent_apply _ _ hlam, hmax] at hfix
      have hnorm_f : ‖f‖ ≤ (lam / (lam + ε * α)) * ‖f‖ := by
        conv_lhs => rw [← hfix]
        rw [norm_smul, Real.norm_of_nonneg hlam.le, div_eq_mul_inv, mul_assoc]
        exact mul_le_mul_of_nonneg_left (resolventFun_norm_le_inv hRT (by linarith) f) hlam.le
      have hlt : lam / (lam + ε * α) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      exact norm_eq_zero.mp (le_antisymm (by nlinarith [norm_nonneg f]) (norm_nonneg f))
    · have hlife := lifetimeExitLaw_killedShiftResolvent_of_isConservative hconsR hεα.le one_pos
      rw [resolventFun_killedShiftSemigroup, hmax] at hfix
      rw [show lifetimeExitLaw (killedShiftResolvent T.resolventFun (ε * α)) 1 = 0 by
        rw [lifetimeExitLaw_def, hfix, sub_self]] at hlife
      have hval := congrArg (fun g : C(S, ℝ) ↦ g (Classical.arbitrary S)) hlife
      simp only [ContinuousMap.zero_apply, ContinuousMap.smul_apply, ContinuousMap.one_apply,
        smul_eq_mul, mul_one] at hval
      linarith [div_pos hεα (by linarith : 0 < 1 + ε * α)]
  · intro j; obtain rfl : j = 0 := Subsingleton.elim j 0
    simpa only [Matrix.cons_val_zero, one_smul] using tendsto_const_nhds
  · intro f lam hlam
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (tendsto_continuous_nhdsGT_zero 0
        (f := fun ε : ℝ ↦ ε * α * lam⁻¹ * lam⁻¹ * ‖f‖) (by fun_prop) (by simp)))
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hεα := mul_pos hε hα
    rw [resolventFun_killedShiftSemigroup, killedShiftResolvent_apply _ _ hlam,
      max_eq_right hεα.le]
    have hid := congrArg (fun op : C(S, ℝ) →L[ℝ] C(S, ℝ) ↦ op f)
      (hRT.pseudoresolvent hlam (by linarith : 0 < lam + ε * α))
    simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
      show lam - (lam + ε * α) = -(ε * α) by ring] at hid
    rw [← hid, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hεα]
    refine (mul_le_mul_of_nonneg_left ((resolventFun_norm_le_inv hRT (by linarith :
      0 < lam + ε * α) (T.resolventFun lam f)).trans (mul_le_mul (inv_anti₀ hlam (by linarith))
      (resolventFun_norm_le_inv hRT hlam f) (norm_nonneg _) (inv_nonneg.mpr hlam.le)))
      hεα.le).trans_eq (by ring)
  · intro f lam hlam
    refine (((tendsto_smul_resolventFun_nhdsGT_zero_of_conservative hlim f).comp
      (tendsto_mul_pos_nhdsGT (add_pos hlam hα))).const_smul (lam + α)⁻¹).congr'
      (Eventually.mono self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦ ?_)
    dsimp only [Function.comp_def]
    rw [resolventFun_killedShiftSemigroup, killedShiftResolvent_apply _ _ (mul_pos hε hlam),
      max_eq_right (mul_pos hε hα).le, smul_smul, mul_left_comm,
      inv_mul_cancel₀ (add_pos hlam hα).ne', mul_one, mul_add]

end Example4

/-! ### 3. Example 5 & Example 6: Diffusion on `[0, r]` with Elastic/Absorbing Boundaries -/

section Example5And6

/-- The unique Feller contraction semigroup generated by `exaBGenerator r hr p c q d`. -/
def exaBSemigroup {r : ℝ} (hr : 0 < r) {p c q d : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    ContractionSemigroup C(IntervalI r, ℝ) :=
  Classical.choose (existsUnique_fellerSemigroupC_exaBGenerator hr hp hq hc hd).2

theorem isFellerSemigroupC_exaBSemigroup {r : ℝ} (hr : 0 < r) {p c q d : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    IsFellerSemigroupC (exaBSemigroup hr hp hq hc hd) :=
  (Classical.choose_spec (existsUnique_fellerSemigroupC_exaBGenerator hr hp hq hc hd).2).1.1

theorem generator_exaBSemigroup {r : ℝ} (hr : 0 < r) {p c q d : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    (exaBSemigroup hr hp hq hc hd).toStronglyContinuousSemigroup.generator =
      exaBGenerator r hr p c q d :=
  (Classical.choose_spec (existsUnique_fellerSemigroupC_exaBGenerator hr hp hq hc hd).2).1.2.1

theorem resolventFun_exaBSemigroup {r : ℝ} (hr : 0 < r) {p c q d : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    (exaBSemigroup hr hp hq hc hd).resolventFun = exaBResolvent r hr p c q d :=
  (Classical.choose_spec (existsUnique_fellerSemigroupC_exaBGenerator hr hp hq hc hd).2).1.2.2

private lemma exaBResolvent_eq_pos {r : ℝ} (hr : 0 < r) (p c q d : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (g : C(IntervalI r, ℝ)) :
    exaBResolvent r hr p c q d lam g =
      (exaB1CLM r hr p c lam g / exaDet p c q d r lam) • exaDet1C r lam q d +
        (exaB2CLM r hr q d lam g / exaDet p c q d r lam) • exaDet2C r lam p c +
        exaBH r hr lam g := by
  have hgen := exaBResolvent_eq_general hr p c q d hlam g
  have hneg := exaB_eq_neg_exaBF hr p c q d hlam g
  rwa [← neg_eq_iff_eq_neg.mpr hneg.1, ← neg_eq_iff_eq_neg.mpr hneg.2, neg_neg, neg_neg] at hgen

private lemma tendsto_sqrt_mul_exaBH_nhdsGT_zero {r : ℝ} (hr : 0 < r) (g : C(IntervalI r, ℝ))
    (x : IntervalI r) :
    Tendsto (fun lam : ℝ ↦ √(2 * lam) * exaBH r hr lam g x) (𝓝[>] 0)
      (𝓝 (∫ y in (0 : ℝ)..r, intervalExtend r hr g y)) := by
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (tendsto_continuous_nhdsGT_zero 0
      (f := fun lam : ℝ ↦ √(2 * lam) * r ^ 2 * ‖g‖) (by fun_prop) (by simp)))
  filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam)
  have hs : 0 < √(2 * lam) := Real.sqrt_pos.mpr (by positivity)
  rw [exaBH_apply, ← mul_assoc, mul_one_div_cancel hs.ne', one_mul, Real.norm_eq_abs]
  have hint1 : IntervalIntegrable
      (fun y ↦ Real.exp (-√(2 * lam) * |(x : ℝ) - y|) * intervalExtend r hr g y) volume 0 r :=
    ((Real.continuous_exp.comp (by fun_prop : Continuous fun y : ℝ ↦
      -√(2 * lam) * |(x : ℝ) - y|)).mul (continuous_intervalExtend r hr g)).intervalIntegrable 0 r
  rw [← intervalIntegral.integral_sub hint1
    ((continuous_intervalExtend r hr g).intervalIntegrable 0 r)]
  have hbound := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := r)
    (C := √(2 * lam) * r * ‖g‖)
    (f := fun y ↦ Real.exp (-√(2 * lam) * |(x : ℝ) - y|) * intervalExtend r hr g y -
      intervalExtend r hr g y) fun y hy ↦ by
      rw [Set.uIoc_of_le hr.le] at hy
      rw [Real.norm_eq_abs, ← sub_one_mul, abs_mul, abs_of_nonpos (sub_nonpos.mpr
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs.le)
          (abs_nonneg _)))), neg_sub]
      have habs_xy : |(x : ℝ) - y| ≤ r := abs_le.mpr
        ⟨by linarith [x.2.1, hy.2], by linarith [x.2.2, hy.1]⟩
      have hlin : 1 - Real.exp (-√(2 * lam) * |(x : ℝ) - y|) ≤ √(2 * lam) * r := by
        nlinarith [Real.add_one_le_exp (-√(2 * lam) * |(x : ℝ) - y|),
          mul_le_mul_of_nonneg_left habs_xy hs.le]
      exact mul_le_mul hlin (abs_intervalExtend_le r hr g y) (abs_nonneg _) (mul_nonneg hs.le hr.le)
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos hr] at hbound; exact hbound.trans_eq (by ring)

private lemma tendsto_exaB_boundary_nhdsGT {r : ℝ} (hr : 0 < r) (p : ℝ) (x : IntervalI r)
    (g : C(IntervalI r, ℝ)) :
    Tendsto (fun lam : ℝ ↦ 2 * p * g x - (2 * lam * p - √(2 * lam) * (1 - p) + 0) *
        exaBH r hr lam g x) (𝓝[>] 0)
      (𝓝 (2 * p * g x + (1 - p) * ∫ y in (0 : ℝ)..r, intervalExtend r hr g y)) := by
  have heq : (fun lam : ℝ ↦ 2 * p * g x - (2 * lam * p - √(2 * lam) * (1 - p) + 0) *
      exaBH r hr lam g x) =ᶠ[𝓝[>] 0] fun lam : ℝ ↦
      2 * p * g x - (√(2 * lam) * p - (1 - p)) * (√(2 * lam) * exaBH r hr lam g x) :=
    Eventually.mono self_mem_nhdsWithin fun lam (hlam : 0 < lam) ↦ by
      dsimp only; linear_combination p * exaBH r hr lam g x *
        Real.mul_self_sqrt (by positivity : 0 ≤ 2 * lam)
  refine Tendsto.congr' heq.symm ?_
  rw [show 2 * p * g x + (1 - p) * ∫ y in (0 : ℝ)..r, intervalExtend r hr g y =
      2 * p * g x - -(1 - p) * ∫ y in (0 : ℝ)..r, intervalExtend r hr g y by ring]
  exact tendsto_const_nhds.sub ((tendsto_continuous_nhdsGT_zero (-(1 - p))
    (f := fun lam : ℝ ↦ √(2 * lam) * p - (1 - p)) (by fun_prop) (by simp)).mul
    (tendsto_sqrt_mul_exaBH_nhdsGT_zero hr g x))

/-- Small-`λ` limit `b_1 → 2 p g(0) + (1 - p) ∫_0^r g` (`konkusarchiv.tex`, l. 1416) at `c = 0`. -/
theorem tendsto_exaB1CLM_nhdsGT_zero {r : ℝ} (hr : 0 < r) (p : ℝ) (g : C(IntervalI r, ℝ)) :
    Tendsto (fun lam : ℝ ↦ exaB1CLM r hr p 0 lam g) (𝓝[>] 0)
      (𝓝 (2 * p * g (intervalZero r hr) +
        (1 - p) * ∫ y in (0 : ℝ)..r, intervalExtend r hr g y)) :=
  (tendsto_exaB_boundary_nhdsGT hr p (intervalZero r hr) g).congr fun lam ↦
    (exaB1CLM_apply r hr p 0 lam g).symm

/-- Small-`λ` limit `b_2 → 2 q g(r) + (1 - q) ∫_0^r g` (`konkusarchiv.tex`, l. 1417) at `d = 0`. -/
theorem tendsto_exaB2CLM_nhdsGT_zero {r : ℝ} (hr : 0 < r) (q : ℝ) (g : C(IntervalI r, ℝ)) :
    Tendsto (fun lam : ℝ ↦ exaB2CLM r hr q 0 lam g) (𝓝[>] 0)
      (𝓝 (2 * q * g (intervalRight r hr) +
        (1 - q) * ∫ y in (0 : ℝ)..r, intervalExtend r hr g y)) :=
  (tendsto_exaB_boundary_nhdsGT hr q (intervalRight r hr) g).congr fun lam ↦
    (exaB2CLM_apply r hr q 0 lam g).symm

/-- Exact algebraic determinant identities for Example 5 (`konkusarchiv.tex`, l. 1425), including
the corrected prefactor `-1 / (4 * M)` and the factor-of-2 discrepancy in the source display. -/
theorem exa5_det_formula_and_erratum {r : ℝ} (hr : 0 < r) {p q : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) (hpq : ¬(p = 1 ∧ q = 1))
    (g : C(IntervalI r, ℝ)) :
    let M : ℝ := exa5Denom r p q
    let β₁ : ℝ := 2 * p * g (intervalZero r hr) +
      (1 - p) * ∫ y in (0 : ℝ)..r, intervalExtend r hr g y
    let β₂ : ℝ := 2 * q * g (intervalRight r hr) +
      (1 - q) * ∫ y in (0 : ℝ)..r, intervalExtend r hr g y
    (-1 / (4 * M)) * (β₁ * (q - 1) - β₂ * (1 - p)) +
        (-1 / (4 * M)) * ((p - 1) * β₂ - (1 - q) * β₁) =
      (1 / (2 * M)) * (β₁ * (1 - q) - β₂ * (p - 1)) ∧
    (1 / (2 * M)) * (β₁ * (1 - q) - β₂ * (p - 1)) = exa5Functional r hr p q g ∧
    (-1 / (2 * M)) * (β₁ * (q - 1) - β₂ * (1 - p)) =
      (1 / (2 * M)) * (β₁ * (1 - q) - β₂ * (p - 1)) ∧
    (-1 / M) * ((p - 1) * β₂ - (1 - q) * β₁) =
      (1 / M) * (β₁ * (1 - q) - β₂ * (p - 1)) ∧
    (1 / M) * (β₁ * (1 - q) - β₂ * (p - 1)) = 2 * exa5Functional r hr p q g := by
  intro M β₁ β₂
  have hM : exa5Denom r p q ≠ 0 := (exa5Denom_pos hr hp hq hpq).ne'
  have hlin : β₁ * (1 - q) - β₂ * (p - 1) = 2 * M * exa5Functional r hr p q g := by
    rw [exa5Functional_apply]; dsimp only [M, β₁, β₂]; field_simp [hM]; ring
  refine ⟨by ring, ?_, by ring, by ring, ?_⟩ <;> · rw [hlin]; dsimp only [M]; field_simp [hM]

/-- Erratum counterexample for `konkusarchiv.tex`, l. 1425: summing the two printed left-hand
determinant terms yields `3 * exa5Functional r hr p q g ≠ exa5Functional r hr p q g`, and the
printed right-hand side equals `2 * exa5Functional r hr p q g ≠ exa5Functional r hr p q g`, whenever
`exa5Functional r hr p q g ≠ 0`. -/
theorem exa5_det_sum_erratum_ne {r : ℝ} (hr : 0 < r) {p q : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) (hpq : ¬(p = 1 ∧ q = 1))
    {g : C(IntervalI r, ℝ)} (hg : exa5Functional r hr p q g ≠ 0) :
    let M : ℝ := exa5Denom r p q
    let β₁ : ℝ := 2 * p * g (intervalZero r hr) +
      (1 - p) * ∫ y in (0 : ℝ)..r, intervalExtend r hr g y
    let β₂ : ℝ := 2 * q * g (intervalRight r hr) +
      (1 - q) * ∫ y in (0 : ℝ)..r, intervalExtend r hr g y
    (-1 / (2 * M)) * (β₁ * (q - 1) - β₂ * (1 - p)) +
        (-1 / M) * ((p - 1) * β₂ - (1 - q) * β₁) = 3 * exa5Functional r hr p q g ∧
    (-1 / (2 * M)) * (β₁ * (q - 1) - β₂ * (1 - p)) +
        (-1 / M) * ((p - 1) * β₂ - (1 - q) * β₁) ≠ exa5Functional r hr p q g ∧
    (1 / M) * (β₁ * (1 - q) - β₂ * (p - 1)) ≠ exa5Functional r hr p q g := by
  intro M β₁ β₂; obtain ⟨_, h2, h3, h4, h5⟩ := exa5_det_formula_and_erratum hr hp hq hpq g
  have hsum : (-1 / (2 * M)) * (β₁ * (q - 1) - β₂ * (1 - p)) +
      (-1 / M) * ((p - 1) * β₂ - (1 - q) * β₁) = 3 * exa5Functional r hr p q g := by
    rw [h3, h2, h4, h5]; ring
  exact ⟨hsum, by rw [hsum]; intro; apply hg; linarith, by rw [h5]; intro; apply hg; linarith⟩

private lemma tendsto_exaB_boundary_div_eps {r : ℝ} (hr : 0 < r) (p c : ℝ) (x : IntervalI r)
    {lam : ℝ} (hlam : 0 < lam) (g : C(IntervalI r, ℝ)) :
    Tendsto (fun ε : ℝ ↦ 2 * p * g x -
        (2 * (ε * lam) * p - √(2 * (ε * lam)) * (1 - p) + ε * c) * exaBH r hr (ε * lam) g x)
      (𝓝[>] 0) (𝓝 (2 * p * g x + (1 - p) * ∫ y in (0 : ℝ)..r, intervalExtend r hr g y)) := by
  have hlim : Tendsto (fun ε : ℝ ↦ 2 * p * g x -
        ((√ε * (2 * lam * p + c)) / √(2 * lam) - (1 - p)) *
          (√(2 * (ε * lam)) * exaBH r hr (ε * lam) g x))
      (𝓝[>] 0) (𝓝 (2 * p * g x + (1 - p) * ∫ y in (0 : ℝ)..r, intervalExtend r hr g y)) := by
    rw [show 2 * p * g x + (1 - p) * ∫ y in (0 : ℝ)..r, intervalExtend r hr g y =
        2 * p * g x - -(1 - p) * ∫ y in (0 : ℝ)..r, intervalExtend r hr g y by ring]
    exact tendsto_const_nhds.sub ((tendsto_continuous_nhdsGT_zero (-(1 - p))
      (f := fun ε : ℝ ↦ (√ε * (2 * lam * p + c)) / √(2 * lam) - (1 - p)) (by fun_prop)
      (by simp)).mul ((tendsto_sqrt_mul_exaBH_nhdsGT_zero hr g x).comp
      (tendsto_mul_pos_nhdsGT hlam)))
  refine hlim.congr' (Eventually.mono self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦ ?_)
  dsimp only; have hs_pos : 0 < √(2 * lam) := Real.sqrt_pos.mpr (by positivity)
  rw [show 2 * (ε * lam) = ε * (2 * lam) by ring, Real.sqrt_mul hε.le, ← mul_assoc]
  congr 2; field_simp [hs_pos.ne']; ring_nf; simp only [Real.sq_sqrt hε.le]; ring

/-- Scaled limit `b_1(ε λ, ε c, ε g) / ε → β_1` (`konkusarchiv.tex`, l. 1431). -/
theorem tendsto_exaB1CLM_div_eps {r : ℝ} (hr : 0 < r) (p c : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (g : C(IntervalI r, ℝ)) :
    Tendsto (fun ε : ℝ ↦ exaB1CLM r hr p (ε * c) (ε * lam) (ε • g) / ε) (𝓝[>] 0)
      (𝓝 (2 * p * g (intervalZero r hr) +
        (1 - p) * ∫ y in (0 : ℝ)..r, intervalExtend r hr g y)) :=
  (tendsto_exaB_boundary_div_eps hr p c (intervalZero r hr) hlam g).congr'
    (Eventually.mono self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦ by
      dsimp only; rw [map_smul, smul_eq_mul, mul_div_cancel_left₀ _ hε.ne', exaB1CLM_apply])

/-- Scaled limit `b_2(ε λ, ε d, ε g) / ε → β_2` (`konkusarchiv.tex`, l. 1432). -/
theorem tendsto_exaB2CLM_div_eps {r : ℝ} (hr : 0 < r) (q d : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (g : C(IntervalI r, ℝ)) :
    Tendsto (fun ε : ℝ ↦ exaB2CLM r hr q (ε * d) (ε * lam) (ε • g) / ε) (𝓝[>] 0)
      (𝓝 (2 * q * g (intervalRight r hr) +
        (1 - q) * ∫ y in (0 : ℝ)..r, intervalExtend r hr g y)) :=
  (tendsto_exaB_boundary_div_eps hr q d (intervalRight r hr) hlam g).congr'
    (Eventually.mono self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦ by
      dsimp only; rw [map_smul, smul_eq_mul, mul_div_cancel_left₀ _ hε.ne', exaB2CLM_apply])

private lemma tendsto_sinh_cosh_uniform {r : ℝ} (hr : 0 < r) {lam : ℝ} (hlam : 0 < lam)
    (A B : ℝ) (f : ℝ → C(IntervalI r, ℝ)) (t : IntervalI r → ℝ)
    (ht : ∀ x : IntervalI r, t x ∈ Set.Icc (0 : ℝ) r)
    (hfeq : ∀ ε > 0, ∀ x : IntervalI r,
      f ε x = -2 * √ε * A * Real.sinh (√ε * √(2 * lam) * t x) -
        2 * √(2 * lam) * B * (Real.cosh (√ε * √(2 * lam) * t x) - 1)) :
    Tendsto f (𝓝[>] 0) (𝓝 0) := by
  let M : ℝ → ℝ := fun ε ↦ 2 * √ε * |A| * Real.sinh (√ε * √(2 * lam) * r) +
    2 * √(2 * lam) * |B| * (Real.cosh (√ε * √(2 * lam) * r) - 1)
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (tendsto_continuous_nhdsGT_zero 0 (f := M) (by dsimp [M]; fun_prop) (by simp [M])))
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hs0 : 0 ≤ √ε * √(2 * lam) := by positivity
  have hM_nn : 0 ≤ M ε := add_nonneg
    (mul_nonneg (by positivity) (Real.sinh_nonneg_iff.mpr (mul_nonneg hs0 hr.le)))
    (mul_nonneg (by positivity) (sub_nonneg.mpr (Real.one_le_cosh _)))
  rw [ContinuousMap.norm_le _ hM_nn]; intro x; rw [Real.norm_eq_abs, hfeq ε hε x]
  have harg_nn : 0 ≤ √ε * √(2 * lam) * t x := mul_nonneg hs0 (ht x).1
  have hsinh_le : |Real.sinh (√ε * √(2 * lam) * t x)| ≤ Real.sinh (√ε * √(2 * lam) * r) := by
    rw [abs_of_nonneg (Real.sinh_nonneg_iff.mpr harg_nn)]
    exact Real.sinh_le_sinh.mpr (mul_le_mul_of_nonneg_left (ht x).2 hs0)
  have hcosh_le : |Real.cosh (√ε * √(2 * lam) * t x) - 1| ≤
      Real.cosh (√ε * √(2 * lam) * r) - 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_cosh _))]
    have hle : Real.cosh (√ε * √(2 * lam) * t x) ≤ Real.cosh (√ε * √(2 * lam) * r) :=
      Real.cosh_le_cosh.mpr (by rw [abs_of_nonneg harg_nn,
        abs_of_nonneg (mul_nonneg hs0 hr.le)]; exact mul_le_mul_of_nonneg_left (ht x).2 hs0)
    linarith
  calc |-2 * √ε * A * Real.sinh (√ε * √(2 * lam) * t x) -
        2 * √(2 * lam) * B * (Real.cosh (√ε * √(2 * lam) * t x) - 1)|
      ≤ 2 * √ε * |A| * |Real.sinh (√ε * √(2 * lam) * t x)| +
          2 * √(2 * lam) * |B| * |Real.cosh (√ε * √(2 * lam) * t x) - 1| := by
        refine (abs_sub _ _).trans_eq ?_
        simp only [abs_mul, abs_neg, abs_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2),
          abs_of_nonneg (Real.sqrt_nonneg _)]
    _ ≤ M ε := by dsimp [M]; gcongr

private lemma det_div_sqrt_alg {ε lam p c t : ℝ} (hε : 0 < ε) :
    (√ε)⁻¹ * (2 * (-(2 * (ε * lam) * p + ε * c) * Real.sinh (√ε * √(2 * lam) * t) -
        √ε * √(2 * lam) * (1 - p) * Real.cosh (√ε * √(2 * lam) * t))) -
      -2 * √(2 * lam) * (1 - p) =
    -2 * √ε * (2 * lam * p + c) * Real.sinh (√ε * √(2 * lam) * t) -
      2 * √(2 * lam) * (1 - p) * (Real.cosh (√ε * √(2 * lam) * t) - 1) := by
  field_simp [(Real.sqrt_pos.mpr hε).ne']; ring_nf; simp only [Real.sq_sqrt hε.le]; ring

private lemma tendsto_exaDetC_div_sqrt_core {r : ℝ} (hr : 0 < r) {lam : ℝ} (hlam : 0 < lam)
    (p c : ℝ) (f : ℝ → C(IntervalI r, ℝ)) (t : IntervalI r → ℝ)
    (ht : ∀ x : IntervalI r, t x ∈ Set.Icc (0 : ℝ) r)
    (hf : ∀ ε > 0, ∀ x : IntervalI r, f ε x =
      2 * (-(2 * (ε * lam) * p + ε * c) * Real.sinh (√(2 * (ε * lam)) * t x) -
        √(2 * (ε * lam)) * (1 - p) * Real.cosh (√(2 * (ε * lam)) * t x))) :
    Tendsto (fun ε : ℝ ↦ (√ε)⁻¹ • f ε) (𝓝[>] 0)
      (𝓝 ((-2 * √(2 * lam) * (1 - p)) • (1 : C(IntervalI r, ℝ)))) := by
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (tendsto_norm_zero.comp (tendsto_sinh_cosh_uniform hr
    hlam (2 * lam * p + c) (1 - p) _ t ht fun ε hε x ↦ ?_))
  have hs_ε : √(2 * (ε * lam)) = √ε * √(2 * lam) := by
    rw [show 2 * (ε * lam) = ε * (2 * lam) by ring, Real.sqrt_mul hε.le]
  rw [ContinuousMap.sub_apply, ContinuousMap.smul_apply, ContinuousMap.smul_apply,
    ContinuousMap.one_apply, smul_eq_mul, smul_eq_mul, mul_one, hf ε hε x, hs_ε]
  exact det_div_sqrt_alg hε

private lemma tendsto_exaDet1C_div_sqrt_eps {r : ℝ} (hr : 0 < r) (q d : ℝ) {lam : ℝ}
    (hlam : 0 < lam) :
    Tendsto (fun ε : ℝ ↦ (√ε)⁻¹ • exaDet1C r (ε * lam) q (ε * d)) (𝓝[>] 0)
      (𝓝 ((-2 * √(2 * lam) * (1 - q)) • (1 : C(IntervalI r, ℝ)))) :=
  tendsto_exaDetC_div_sqrt_core hr hlam q d _ (fun x ↦ r - (x : ℝ))
    (fun x ↦ ⟨sub_nonneg.mpr x.2.2, by linarith [x.2.1]⟩) fun ε _ x ↦ by
      rw [exaDet1C_apply, show exaDet1 q (ε * d) r (ε * lam) (x : ℝ) =
        2 * (1 / 2 * exaDet1 q (ε * d) r (ε * lam) (x : ℝ)) by ring, half_exaDet1_eq]

private lemma tendsto_exaDet2C_div_sqrt_eps {r : ℝ} (hr : 0 < r) (p c : ℝ) {lam : ℝ}
    (hlam : 0 < lam) :
    Tendsto (fun ε : ℝ ↦ (√ε)⁻¹ • exaDet2C r (ε * lam) p (ε * c)) (𝓝[>] 0)
      (𝓝 ((-2 * √(2 * lam) * (1 - p)) • (1 : C(IntervalI r, ℝ)))) :=
  tendsto_exaDetC_div_sqrt_core hr hlam p c _ (fun x ↦ (x : ℝ)) (fun x ↦ x.2) fun ε _ x ↦ by
    rw [exaDet2C_apply, show exaDet2 p (ε * c) (ε * lam) (x : ℝ) =
      2 * (1 / 2 * exaDet2 p (ε * c) (ε * lam) (x : ℝ)) by ring, half_exaDet2_eq]

private lemma rpow_three_halves {ε : ℝ} (hε : 0 < ε) : ε ^ (3 / 2 : ℝ) = ε * √ε := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hε, Real.rpow_one,
    Real.sqrt_eq_rpow]

private lemma exaBEll_scaling_alg (a b d : ℝ) {ε : ℝ} (hε : 0 < ε) :
    a * (d / ε ^ (3 / 2 : ℝ))⁻¹ * ((√ε)⁻¹ * b) = ε * a / d * b := by
  rw [rpow_three_halves hε, inv_div]; field_simp [(Real.sqrt_pos.mpr hε).ne']

private lemma tendsto_exaDet_inv_rpow {r : ℝ} (hr : 0 < r) {p q : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) (hpq : ¬(p = 1 ∧ q = 1))
    {c d lam : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (hlam : 0 < lam) :
    let D := 2 * lam * exa5Denom r p q + c * (1 - q) + d * (1 - p)
    0 < D ∧ Tendsto (fun ε : ℝ ↦ (exaDet p (ε * c) q (ε * d) r (ε * lam) / ε ^ (3 / 2 : ℝ))⁻¹)
      (𝓝[>] 0) (𝓝 (-2 * √(2 * lam) * D)⁻¹) := by
  intro D
  have hD : 0 < D := by
    dsimp [D]; linarith [mul_pos (mul_pos two_pos hlam) (exa5Denom_pos hr hp hq hpq),
      mul_nonneg hc (sub_nonneg.mpr hq.2), mul_nonneg hd (sub_nonneg.mpr hp.2)]
  have hlim_det : Tendsto (fun ε : ℝ ↦ exaDet p (ε * c) q (ε * d) r (ε * lam) / ε ^ (3 / 2 : ℝ))
      (𝓝[>] 0) (𝓝 (-2 * √(2 * lam) * D)) := by
    simpa [D, exaMassB_def, exa5Denom_def] using tendsto_exaDet_scaling_div_rpow p c q d r hlam.le
  exact ⟨hD, hlim_det.inv₀ (mul_ne_zero (mul_ne_zero (by norm_num)
    (Real.sqrt_pos.mpr (by positivity)).ne') hD.ne')⟩

private lemma tendsto_eval_of_smul {r : ℝ} (x : IntervalI r) {f : ℝ → C(IntervalI r, ℝ)}
    {a : ℝ} (hf : Tendsto f (𝓝[>] 0) (𝓝 (a • (1 : C(IntervalI r, ℝ))))) :
    Tendsto (fun ε ↦ f ε x) (𝓝[>] 0) (𝓝 a) := by
  simpa [Function.comp_def, ContinuousMap.evalCLM_apply] using
    ((ContinuousMap.evalCLM ℝ x).continuous.tendsto _).comp hf

/-- Scaled exit-law convergence `\eqref{eoas:2}` (`konkusarchiv.tex`, ll. 1435–1436, noting that
l. 1436 prints `\ell^1` in place of `\ell^2`). -/
theorem tendsto_exaBEll_scaling {r : ℝ} (hr : 0 < r) {p q : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) (hpq : ¬(p = 1 ∧ q = 1))
    {c d lam : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (hlam : 0 < lam) (x : IntervalI r) :
    let denom := 2 * lam * exa5Denom r p q + c * (1 - q) + d * (1 - p)
    Tendsto (fun ε : ℝ ↦ exaBEll1 r hr p (ε * c) q (ε * d) (ε * lam) x) (𝓝[>] 0)
        (𝓝 (c * (1 - q) / denom)) ∧
      Tendsto (fun ε : ℝ ↦ exaBEll2 r hr p (ε * c) q (ε * d) (ε * lam) x) (𝓝[>] 0)
        (𝓝 (d * (1 - p) / denom)) := by
  intro denom; obtain ⟨hD_pos, hlim_inv⟩ := tendsto_exaDet_inv_rpow hr hp hq hpq hc hd hlam
  have hs : 0 < √(2 * lam) := Real.sqrt_pos.mpr (by positivity)
  have hbr : ∀ (c' b' : ℝ) (detC : ℝ → C(IntervalI r, ℝ)) (ell : ℝ → ℝ),
      Tendsto (fun ε : ℝ ↦ (√ε)⁻¹ • detC ε) (𝓝[>] 0)
        (𝓝 ((-2 * √(2 * lam) * b') • (1 : C(IntervalI r, ℝ)))) →
      (∀ ε > 0, ell ε = c' * (exaDet p (ε * c) q (ε * d) r (ε * lam) / ε ^ (3 / 2 : ℝ))⁻¹ *
        ((√ε)⁻¹ * detC ε x)) → Tendsto ell (𝓝[>] 0) (𝓝 (c' * b' / denom)) := by
    intro c' b' detC ell hdetC hell
    have ht := ((tendsto_const_nhds (x := c')).mul hlim_inv).mul (tendsto_eval_of_smul x hdetC)
    rw [show (c' * (-2 * √(2 * lam) * denom)⁻¹) * (-2 * √(2 * lam) * b') =
      c' * b' / denom by field_simp [hs.ne', hD_pos.ne']] at ht
    exact ht.congr' (Eventually.mono self_mem_nhdsWithin fun ε hε ↦ (hell ε hε).symm)
  exact ⟨hbr c (1 - q) (fun ε ↦ exaDet1C r (ε * lam) q (ε * d)) _
      (tendsto_exaDet1C_div_sqrt_eps hr q d hlam) fun ε hε ↦ by
        rw [exaBEll1_apply, ← exaDet1C_apply]; exact (exaBEll_scaling_alg c _ _ hε).symm,
    hbr d (1 - p) (fun ε ↦ exaDet2C r (ε * lam) p (ε * c)) _
      (tendsto_exaDet2C_div_sqrt_eps hr p c hlam) fun ε hε ↦ by
        rw [exaBEll2_apply, ← exaDet2C_apply]; exact (exaBEll_scaling_alg d _ _ hε).symm⟩

private lemma tendsto_eps_smul_exaBH {r : ℝ} (hr : 0 < r) {lam : ℝ} (hlam : 0 < lam)
    (g : C(IntervalI r, ℝ)) :
    Tendsto (fun ε : ℝ ↦ ε • exaBH r hr (ε * lam) g) (𝓝[>] 0) (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (tendsto_continuous_nhdsGT_zero 0
      (f := fun ε : ℝ ↦ √ε * (r / √(2 * lam)) * ‖g‖) (by fun_prop) (by simp)))
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hnorm_op : ‖exaBH r hr (ε * lam)‖ ≤ r / √(2 * (ε * lam)) :=
    LinearMap.mkContinuous_norm_le _ (div_nonneg hr.le (Real.sqrt_nonneg _)) _
  rw [norm_smul, Real.norm_of_nonneg hε.le]
  refine (mul_le_mul_of_nonneg_left ((exaBH r hr (ε * lam)).le_opNorm g |>.trans
    (mul_le_mul_of_nonneg_right hnorm_op (norm_nonneg g))) hε.le).trans_eq ?_
  rw [show 2 * (ε * lam) = ε * (2 * lam) by ring, Real.sqrt_mul hε.le]
  field_simp [(Real.sqrt_pos.mpr hε).ne', (Real.sqrt_pos.mpr (by positivity : 0 < 2 * lam)).ne']
  ring_nf; simp only [Real.sq_sqrt hε.le]; ring

/-- Scaled resolvent convergence (`konkusarchiv.tex`, l. 1438) for `c ≥ 0, d ≥ 0`:
`ε • exaBResolvent r hr p (ε * c) q (ε * d) (ε * lam) g → (lam + γ)⁻¹ • exa5Projection r hr p q g`
in `C(IntervalI r, ℝ)`. -/
theorem tendsto_exaBResolvent_scaling {r : ℝ} (hr : 0 < r) {p q : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) (hpq : ¬(p = 1 ∧ q = 1))
    {c d lam : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (hlam : 0 < lam) (g : C(IntervalI r, ℝ)) :
    let γ : ℝ := (c * (1 - q) + d * (1 - p)) / (2 * exa5Denom r p q)
    Tendsto (fun ε : ℝ ↦ ε • exaBResolvent r hr p (ε * c) q (ε * d) (ε * lam) g) (𝓝[>] 0)
      (𝓝 ((lam + γ)⁻¹ • exa5Projection r hr p q g)) := by
  intro γ; let M := exa5Denom r p q; let D := 2 * lam * M + c * (1 - q) + d * (1 - p)
  have hM := exa5Denom_pos hr hp hq hpq
  have hs : 0 < √(2 * lam) := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨_, hlim_inv⟩ := tendsto_exaDet_inv_rpow hr hp hq hpq hc hd hlam
  let β₁ := 2 * p * g (intervalZero r hr) + (1 - p) * ∫ y in (0 : ℝ)..r, intervalExtend r hr g y
  let β₂ := 2 * q * g (intervalRight r hr) + (1 - q) * ∫ y in (0 : ℝ)..r, intervalExtend r hr g y
  have hb : ∀ {x c' : ℝ} {clm : ℝ → ℝ → C(IntervalI r, ℝ) →L[ℝ] ℝ},
      Tendsto (fun ε : ℝ ↦ clm (ε * c') (ε * lam) (ε • g) / ε) (𝓝[>] 0) (𝓝 x) →
      Tendsto (fun ε : ℝ ↦ clm (ε * c') (ε * lam) g) (𝓝[>] 0) (𝓝 x) := fun ht ↦
    ht.congr' (Eventually.mono self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦ by
      dsimp only; rw [map_smul, smul_eq_mul, mul_div_cancel_left₀ _ hε.ne'])
  have hsum := (((hb (tendsto_exaB1CLM_div_eps hr p c hlam g)).mul hlim_inv).smul
    (tendsto_exaDet1C_div_sqrt_eps hr q d hlam)).add (((hb (tendsto_exaB2CLM_div_eps hr q d hlam
    g)).mul hlim_inv).smul (tendsto_exaDet2C_div_sqrt_eps hr p c hlam)) |>.add
    (tendsto_eps_smul_exaBH hr hlam g)
  have hlim_eq : (β₁ * (-2 * √(2 * lam) * D)⁻¹) •
        ((-2 * √(2 * lam) * (1 - q)) • (1 : C(IntervalI r, ℝ))) +
      (β₂ * (-2 * √(2 * lam) * D)⁻¹) •
        ((-2 * √(2 * lam) * (1 - p)) • (1 : C(IntervalI r, ℝ))) + 0 =
      (lam + γ)⁻¹ • exa5Projection r hr p q g := by
    rw [add_zero, smul_smul, smul_smul, ← add_smul, exa5Projection_apply, smul_smul]; congr 1
    rw [exa5Functional_apply]
    have hD_eq : 2 * exa5Denom r p q * (lam + γ) = D := by
      dsimp only [γ, D, M]; field_simp [hM.ne']; ring
    have hlamγ : lam + γ ≠ 0 := by
      have hγ : 0 ≤ γ := div_nonneg (add_nonneg (mul_nonneg hc (sub_nonneg.mpr hq.2))
        (mul_nonneg hd (sub_nonneg.mpr hp.2))) (mul_pos two_pos hM).le
      linarith
    rw [← hD_eq]; field_simp [hs.ne', hM.ne', hlamγ]; dsimp only [β₁, β₂]; ring
  refine (hlim_eq ▸ hsum).congr' (Eventually.mono self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦ ?_)
  dsimp only; rw [exaBResolvent_eq_pos hr p (ε * c) q (ε * d) (mul_pos hε hlam) g,
    smul_add, smul_add, smul_smul, smul_smul]
  have hfac : ∀ A : ℝ, (A * (exaDet p (ε * c) q (ε * d) r (ε * lam) / ε ^ (3 / 2 : ℝ))⁻¹) *
      (√ε)⁻¹ = ε * (A / exaDet p (ε * c) q (ε * d) r (ε * lam)) := fun A ↦ by
    rw [rpow_three_halves hε, inv_div]; field_simp [(Real.sqrt_pos.mpr hε).ne']
  congr 2 <;> rw [smul_smul, hfac]

private lemma tendsto_exaBResolvent_nhdsGT_zero {r : ℝ} (hr : 0 < r) {p q : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) (c d : ℝ)
    {lam : ℝ} (hlam : 0 < lam) (g : C(IntervalI r, ℝ)) :
    Tendsto (fun ε : ℝ ↦ exaBResolvent r hr p (ε * c) q (ε * d) lam g) (𝓝[>] 0)
      (𝓝 (exaBResolvent r hr p 0 q 0 lam g)) := by
  have h1 : Tendsto (fun ε : ℝ ↦ exaB1CLM r hr p (ε * c) lam g) (𝓝[>] 0)
      (𝓝 (exaB1CLM r hr p 0 lam g)) := by
    simp_rw [exaB1CLM_apply]; exact tendsto_continuous_nhdsGT_zero _ (by fun_prop) (by simp)
  have h2 : Tendsto (fun ε : ℝ ↦ exaB2CLM r hr q (ε * d) lam g) (𝓝[>] 0)
      (𝓝 (exaB2CLM r hr q 0 lam g)) := by
    simp_rw [exaB2CLM_apply]; exact tendsto_continuous_nhdsGT_zero _ (by fun_prop) (by simp)
  have hdet := tendsto_continuous_nhdsGT_zero (exaDet p 0 q 0 r lam) (f := fun ε : ℝ ↦
    exaDet p (ε * c) q (ε * d) r lam) (by
    simp_rw [exaDet_def, exaCoefA11_def, exaCoefA12_def, exaCoefA21_def, exaCoefA22_def]; fun_prop)
    (by simp)
  have hc_diff : ∀ (f : ℝ → C(IntervalI r, ℝ)) (f₀ d₀ : C(IntervalI r, ℝ)) (a : ℝ),
      (∀ ε x, f ε x = f₀ x + ε * a * d₀ x) → Tendsto f (𝓝[>] 0) (𝓝 f₀) := fun f f₀ d₀ a h ↦
    (tendsto_const_add_mul_smul f₀ d₀ a).congr fun ε ↦ by ext x; simp [h]
  have hd1 := hc_diff (fun ε ↦ exaDet1C r lam q (ε * d)) (exaDet1C r lam q 0)
    ⟨fun x ↦ Real.exp (√(2 * lam) * (x : ℝ)) * Real.exp (-√(2 * lam) * r) -
      Real.exp (-√(2 * lam) * (x : ℝ)) * Real.exp (√(2 * lam) * r), by fun_prop⟩ d fun ε x ↦ by
      simp [exaDet1C_apply, exaDet1_def, exaCoefA21_def, exaCoefA22_def]; ring
  have hd2 := hc_diff (fun ε ↦ exaDet2C r lam p (ε * c)) (exaDet2C r lam p 0)
    ⟨fun x ↦ Real.exp (-√(2 * lam) * (x : ℝ)) - Real.exp (√(2 * lam) * (x : ℝ)),
      by fun_prop⟩ c fun ε x ↦ by
      simp [exaDet2C_apply, exaDet2_def, exaCoefA11_def, exaCoefA12_def]; ring
  have hdet_ne : exaDet p 0 q 0 r lam ≠ 0 := (exaDet_lt_zero hp hq le_rfl le_rfl hr hlam).ne
  have hsum := (((h1.div hdet hdet_ne).smul hd1).add ((h2.div hdet hdet_ne).smul hd2)).add
    (tendsto_const_nhds (x := exaBH r hr lam g))
  rw [← exaBResolvent_eq_pos hr p 0 q 0 hlam g] at hsum
  exact hsum.congr' (Eventually.mono self_mem_nhdsWithin fun ε _ ↦
    (exaBResolvent_eq_pos hr p (ε * c) q (ε * d) hlam g).symm)

/-- **Example `\ref{ex:5}` (`konkusarchiv.tex`, ll. 1402–1439)**: for `r > 0`, `p, q ∈ [0, 1]`
with `¬(p = 1 ∧ q = 1)`, and `c, d > 0`, `exaBSemigroup` with boundary exit speeds `(ε c, ε d)`
is asymptotically splittable with `κ = 2`, limit semigroup `T₀ = exaBSemigroup ... 0 ... 0`,
limit projection `exa5Projection r hr p q`, `γ = (c(1 - q) + d(1 - p)) / (2 M)`, and
`ρ = ![c(1 - q) / (c(1 - q) + d(1 - p)), d(1 - p) / (c(1 - q) + d(1 - p))]`. -/
theorem isAsymptoticallySplittable_exaB {r : ℝ} (hr : 0 < r) {p c q d : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) (hpq : ¬(p = 1 ∧ q = 1))
    (hc : 0 < c) (hd : 0 < d) :
    let T_eps : ℝ → ContractionSemigroup C(IntervalI r, ℝ) := fun ε ↦
      exaBSemigroup hr hp hq (le_max_left 0 (ε * c)) (le_max_left 0 (ε * d))
    let T₀ : ContractionSemigroup C(IntervalI r, ℝ) := exaBSemigroup hr hp hq le_rfl le_rfl
    let nad_eps : ℝ → Fin 2 → C(IntervalI r, ℝ) := fun ε ↦
      ![exaBPhi1 r hr p (max 0 (ε * c)) q (max 0 (ε * d)),
        exaBPhi2 r hr p (max 0 (ε * c)) q (max 0 (ε * d))]
    let γ : ℝ := (c * (1 - q) + d * (1 - p)) / (2 * exa5Denom r p q)
    let ρ : Fin 2 → ℝ := ![c * (1 - q) / (c * (1 - q) + d * (1 - p)),
      d * (1 - p) / (c * (1 - q) + d * (1 - p))]
    IsAsymptoticallySplittable T_eps nad_eps T₀ (exa5Projection r hr p q) γ ρ := by
  intro T_eps T₀ nad_eps γ ρ; let D₀ := c * (1 - q) + d * (1 - p)
  have hD₀ : 0 < D₀ := by
    dsimp [D₀]; rcases hp.2.eq_or_lt with rfl | hp1 <;> rcases hq.2.eq_or_lt with rfl | hq1
    · exact absurd ⟨rfl, rfl⟩ hpq
    · linarith [mul_pos hc (sub_pos.mpr hq1)]
    · linarith [mul_pos hd (sub_pos.mpr hp1)]
    · linarith [mul_pos hc (sub_pos.mpr hq1), mul_pos hd (sub_pos.mpr hp1)]
  refine ⟨?_, ?_, ?_, ?_, div_pos hD₀ (mul_pos two_pos (exa5Denom_pos hr hp hq hpq)), ?_⟩
  · intro ε hε; have hεc := mul_pos hε.1 hc; have hεd := mul_pos hε.1 hd
    refine ⟨isFellerSemigroupC_exaBSemigroup hr hp hq _ _, ?_⟩
    dsimp only [T_eps]; rw [resolventFun_exaBSemigroup]
    simpa only [nad_eps, max_eq_right hεc.le, max_eq_right hεd.le] using
      (hasRegularFellerBoundary_exaBResolvent_two hr hp hq hεc hεd).1
  · have ht0 : Tendsto (fun ε : ℝ ↦ nad_eps ε 0) (𝓝[>] 0) (𝓝 (ρ 0 • (1 : C(IntervalI r, ℝ)))) := by
      let B : ℝ → ℝ := fun ε ↦ ε * c * d * r * (2 * c * (1 - q) + d * (1 - p)) / D₀ ^ 2
      refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
        (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
        (tendsto_continuous_nhdsGT_zero 0 (f := B) (by dsimp [B]; fun_prop) (by simp [B])))
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      have hcq_nn := mul_nonneg hc.le (sub_nonneg.mpr hq.2)
      have hK_nn : 0 ≤ 2 * c * (1 - q) + d * (1 - p) := by
        linarith [mul_nonneg hd.le (sub_nonneg.mpr hp.2)]
      rw [ContinuousMap.norm_le _ (div_nonneg (by positivity) (sq_nonneg D₀))]; intro x
      dsimp only [nad_eps, Matrix.cons_val_zero, ρ]
      rw [Real.norm_eq_abs, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
        ContinuousMap.one_apply, smul_eq_mul, mul_one, exaBPhi1_apply,
        max_eq_right (mul_pos hε hc).le, max_eq_right (mul_pos hε hd).le, exaBMassDenom_def]
      have hden_ge : D₀ ≤ ε * c * d * r + D₀ := le_add_of_nonneg_left (by positivity)
      have hden_pos : 0 < ε * c * d * r + D₀ := lt_of_lt_of_le hD₀ hden_ge
      rw [show c * (1 - q) + d * (1 - p) = D₀ from rfl,
        show (ε * c) * (ε * d) * r + (1 - q) * (ε * c) + (1 - p) * (ε * d) =
          ε * (ε * c * d * r + D₀) by dsimp [D₀]; ring,
        show ε * c * (ε * d * (r - (x : ℝ)) + (1 - q)) / (ε * (ε * c * d * r + D₀)) -
          c * (1 - q) / D₀ = ε * c * d * ((r - (x : ℝ)) * D₀ - c * (1 - q) * r) /
            ((ε * c * d * r + D₀) * D₀) by field_simp [hε.ne', hden_pos.ne', hD₀.ne']; ring,
        abs_div, abs_of_pos (mul_pos hden_pos hD₀), abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ ε * c * d)]
      have h1 : |(r - (x : ℝ)) * D₀| ≤ r * D₀ := by
        rw [abs_of_nonneg (mul_nonneg (sub_nonneg.mpr x.2.2) hD₀.le)]
        exact mul_le_mul_of_nonneg_right (by linarith [x.2.1]) hD₀.le
      have hx1 : |(r - (x : ℝ)) * D₀ - c * (1 - q) * r| ≤ r * (2 * c * (1 - q) + d * (1 - p)) :=
        (abs_sub _ _).trans ((add_le_add h1 (abs_of_nonneg (mul_nonneg hcq_nn hr.le)).le).trans_eq
          (by dsimp [D₀]; ring))
      exact div_le_div₀ (by positivity) ((mul_le_mul_of_nonneg_left hx1 (by positivity)).trans_eq
        (by ring)) (sq_pos_of_pos hD₀) (by rw [sq]; exact mul_le_mul_of_nonneg_right hden_ge hD₀.le)
    intro j; fin_cases j
    · exact ht0
    · have hlim_eq : (1 : C(IntervalI r, ℝ)) - ρ 0 • (1 : C(IntervalI r, ℝ)) =
          ρ 1 • (1 : C(IntervalI r, ℝ)) := by
        ext x; simp only [ContinuousMap.sub_apply, ContinuousMap.one_apply,
          ContinuousMap.smul_apply, smul_eq_mul, mul_one, ρ, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        have hD₀' : c * (1 - q) + d * (1 - p) ≠ 0 := hD₀.ne'; field_simp [hD₀']; ring
      refine (hlim_eq ▸ (tendsto_const_nhds (x := (1 : C(IntervalI r, ℝ)))).sub ht0).congr'
        (Eventually.mono self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦ ?_)
      have hM_ε : exaBMassDenom p (max 0 (ε * c)) q (max 0 (ε * d)) r ≠ 0 := by
        rw [max_eq_right (mul_pos hε hc).le, max_eq_right (mul_pos hε hd).le]
        exact ((exaBMassDenom_pos_iff hr hp hq (mul_pos hε hc).le (mul_pos hε hd).le).mpr
          (Or.inl ⟨mul_pos hε hc, mul_pos hε hd⟩)).ne'
      exact sub_eq_iff_eq_add.mpr ((exaBPhi1_add_exaBPhi2 hr hM_ε).symm.trans (add_comm _ _))
  · intro g lam hlam; dsimp only [T_eps, T₀]; simp_rw [resolventFun_exaBSemigroup]
    exact (tendsto_exaBResolvent_nhdsGT_zero hr hp hq c d hlam g).congr'
      (Eventually.mono self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦ by
        dsimp only; rw [max_eq_right (mul_pos hε hc).le, max_eq_right (mul_pos hε hd).le])
  · exact ⟨isFellerSemigroupC_exaBSemigroup hr hp hq le_rfl le_rfl,
      exa5_semigroup_conservative hr p q (generator_exaBSemigroup hr hp hq le_rfl le_rfl),
      tendsto_exaB_zero_semigroup hr hp hq hpq (generator_exaBSemigroup hr hp hq le_rfl le_rfl),
      fun g ↦ ⟨exa5Functional r hr p q g, exa5Projection_apply r hr p q g⟩⟩
  · intro g lam hlam; dsimp only [T_eps]; simp_rw [resolventFun_exaBSemigroup]
    exact (tendsto_exaBResolvent_scaling hr hp hq hpq hc.le hd.le hlam g).congr'
      (Eventually.mono self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦ by
        dsimp only; rw [max_eq_right (mul_pos hε hc).le, max_eq_right (mul_pos hε hd).le])

/-- Exit-loss remark (`konkusarchiv.tex`, ll. 1441–1442): when `p = 1`, the second exit weight
`ρ 1` vanishes, and when `q = 1`, the first exit weight `ρ 0` vanishes. -/
theorem exa5_rho_eq_zero_of_endpoint_absorbing (p c q d : ℝ) :
    let ρ : Fin 2 → ℝ := ![c * (1 - q) / (c * (1 - q) + d * (1 - p)),
      d * (1 - p) / (c * (1 - q) + d * (1 - p))]
    (p = 1 → ρ 1 = 0) ∧ (q = 1 → ρ 0 = 0) :=
  ⟨fun hp1 ↦ by simp [hp1], fun hq1 ↦ by simp [hq1]⟩

/-- Counterexample for `p = q = 1` (`konkusarchiv.tex`, l. 1444): for `c, d > 0`, `exaBPhi1` and
`exaBPhi2` are independent of `ε > 0` yet depend on `x`, so no `(S₀, P, γ, ρ)` satisfies
`IsAsymptoticallySplittable`. -/
theorem not_isAsymptoticallySplittable_exaB_one_one {r : ℝ} (hr : 0 < r) {c d : ℝ}
    (hc : 0 < c) (hd : 0 < d) :
    let T_eps : ℝ → ContractionSemigroup C(IntervalI r, ℝ) := fun ε ↦
      exaBSemigroup hr (right_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
        (le_max_left 0 (ε * c)) (le_max_left 0 (ε * d))
    let nad_eps : ℝ → Fin 2 → C(IntervalI r, ℝ) := fun ε ↦
      ![exaBPhi1 r hr 1 (max 0 (ε * c)) 1 (max 0 (ε * d)),
        exaBPhi2 r hr 1 (max 0 (ε * c)) 1 (max 0 (ε * d))]
    (∀ ε > 0, ∀ x : IntervalI r,
      nad_eps ε 0 x = (r - (x : ℝ)) / r ∧ nad_eps ε 1 x = (x : ℝ) / r) ∧
      ∀ (S₀ : ContractionSemigroup C(IntervalI r, ℝ))
        (P : C(IntervalI r, ℝ) →L[ℝ] C(IntervalI r, ℝ)) (γ : ℝ) (ρ : Fin 2 → ℝ),
        ¬ IsAsymptoticallySplittable T_eps nad_eps S₀ P γ ρ := by
  intro T_eps nad_eps
  have hvals : ∀ ε > 0, ∀ x : IntervalI r,
      nad_eps ε 0 x = (r - (x : ℝ)) / r ∧ nad_eps ε 1 x = (x : ℝ) / r := fun ε hε x ↦ by
    dsimp only [nad_eps, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    rw [max_eq_right (mul_pos hε hc).le, max_eq_right (mul_pos hε hd).le]
    exact ⟨(exaBEll_one_one hr (mul_pos hε hc) (mul_pos hε hd) one_pos x).2.2.1,
      (exaBEll_one_one hr (mul_pos hε hc) (mul_pos hε hd) one_pos x).2.2.2⟩
  refine ⟨hvals, fun S₀ P γ ρ has ↦ ?_⟩
  have hpt (y : IntervalI r) : Tendsto (fun ε : ℝ ↦ nad_eps ε 0 y) (𝓝[>] 0) (𝓝 (ρ 0)) :=
    tendsto_eval_of_smul y (has.tendsto_nad 0)
  have hlim (y : IntervalI r) (v : ℝ) (hy : ∀ ε > 0, nad_eps ε 0 y = v) :
      Tendsto (fun ε : ℝ ↦ nad_eps ε 0 y) (𝓝[>] 0) (𝓝 v) :=
    tendsto_const_nhds.congr' (Eventually.mono self_mem_nhdsWithin fun ε hε ↦ (hy ε hε).symm)
  linarith [tendsto_nhds_unique (hpt (intervalZero r hr)) (hlim _ 1 fun ε hε ↦ by
      rw [(hvals ε hε _).1, intervalZero_coe, sub_zero, div_self hr.ne']),
    tendsto_nhds_unique (hpt (intervalRight r hr)) (hlim _ 0 fun ε hε ↦ by
      rw [(hvals ε hε _).1, intervalRight_coe, sub_self, zero_div])]

/-- **Example `\ref{ex:6}` (`konkusarchiv.tex`, ll. 1447–1449)**: for `r > 0`, `p ∈ [0, 1]`,
`q ∈ [0, 1)`, `c > 0`, and `d = 0`, the one-exit diffusion process `exaBSemigroup` with boundary
exit speed `ε c` is asymptotically splittable with `κ = 1`, `nad_eps = fun _ _ ↦ 1`, limit
semigroup `T₀`, projection `exa5Projection r hr p q`, `γ = c (1 - q) / (2 M)`, and `ρ = ![1]`. -/
theorem isAsymptoticallySplittable_exaB_one_exit {r : ℝ} (hr : 0 < r) {p q c : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Ico (0 : ℝ) 1) (hc : 0 < c) :
    let hq' : q ∈ Set.Icc (0 : ℝ) 1 := ⟨hq.1, hq.2.le⟩
    let T_eps : ℝ → ContractionSemigroup C(IntervalI r, ℝ) := fun ε ↦
      exaBSemigroup hr hp hq' (le_max_left 0 (ε * c)) le_rfl
    let T₀ : ContractionSemigroup C(IntervalI r, ℝ) := exaBSemigroup hr hp hq' le_rfl le_rfl
    IsAsymptoticallySplittable T_eps (fun _ _ ↦ (1 : C(IntervalI r, ℝ))) T₀
      (exa5Projection r hr p q) (c * (1 - q) / (2 * exa5Denom r p q)) ![1] := by
  intro hq' T_eps T₀; have hpq : ¬(p = 1 ∧ q = 1) := fun h ↦ hq.2.ne h.2
  refine ⟨?_, ?_, ?_, ?_, div_pos (mul_pos hc (sub_pos.mpr hq.2))
    (mul_pos two_pos (exa5Denom_pos hr hp hq' hpq)), ?_⟩
  · intro ε hε; have hεc := mul_pos hε.1 hc
    refine ⟨isFellerSemigroupC_exaBSemigroup hr hp hq' _ le_rfl, ?_⟩
    dsimp only [T_eps]; rw [resolventFun_exaBSemigroup, max_eq_right hεc.le]
    exact (hasRegularFellerBoundary_exaBResolvent_one_left hr hp hq' hεc hq.2).1
  · intro j; obtain rfl : j = 0 := Subsingleton.elim j 0
    simpa only [Matrix.cons_val_zero, one_smul] using tendsto_const_nhds
  · intro g lam hlam; dsimp only [T_eps, T₀]; simp_rw [resolventFun_exaBSemigroup]
    exact (tendsto_exaBResolvent_nhdsGT_zero hr hp hq' c 0 hlam g).congr'
      (Eventually.mono self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦ by
        dsimp only; rw [max_eq_right (mul_pos hε hc).le, mul_zero])
  · exact ⟨isFellerSemigroupC_exaBSemigroup hr hp hq' le_rfl le_rfl,
      exa5_semigroup_conservative hr p q (generator_exaBSemigroup hr hp hq' le_rfl le_rfl),
      tendsto_exaB_zero_semigroup hr hp hq' hpq (generator_exaBSemigroup hr hp hq' le_rfl le_rfl),
      fun g ↦ ⟨exa5Functional r hr p q g, exa5Projection_apply r hr p q g⟩⟩
  · intro g lam hlam; dsimp only [T_eps]; simp_rw [resolventFun_exaBSemigroup]
    have ht := tendsto_exaBResolvent_scaling hr hp hq' hpq hc.le le_rfl hlam g
    simp only [zero_mul, add_zero] at ht
    exact ht.congr' (Eventually.mono self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦ by
      dsimp only; rw [max_eq_right (mul_pos hε hc).le, mul_zero])

end Example5And6

end Papers.arxiv_2204_09354

end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto De Marchi, "Proximal gradient
   methods beyond monotony", arXiv:2211.04827, https://arxiv.org/abs/2211.04827, DOI:
   https://doi.org/10.46298/jnsao-2023-10290. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_04827.Algorithm
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.Analysis.Calculus.Gradient

/-!
# Formalization Notes Counterexamples for Adaptive Nonmonotone Proximal Gradient

Constructs concrete counterexamples on `ℝ`, each satisfying every standing assumption `(A1)-(A3)`
of De Marchi's adaptive nonmonotone proximal gradient (`NMPG`) paper (`arXiv:2211.04827`),
documenting three hypotheses/conclusions that require tightening in the source statements:

1. **Missing prox-boundedness threshold upper bound on `γMax`**: even when `(A1)-(A3)`,
   `x0 ∈ effDom g`, `¬ IsMStationary (f + g) x0`, `LocallyLipschitz (gradient f)`, and `0 < ε`
   all hold simultaneously, choosing `γ0 = params.γMax` above `highOrderProxThreshold g 2` yields
   an empty proximal set `highOrderProxOp g 2 params.γMax (x0 - params.γMax • gradient f x0) = ∅`.
2. **Line-search non-acceptance at an M-stationary point when `0 < ε`**: when `xPrev` is already
   M-stationary and `∇f` is `C¹` without local Lipschitzness, the inner loop exits via the
   residual stopping check while the nonmonotone line-search inequality strictly fails for every
   stepsize `γ > 0` and every `α ∈ (0, 1)`.
3. **Vanishing stepsizes when the accumulation set `ω` is empty**: if `ω` is only assumed bounded
   or compact without `ω.Nonempty`, an `NMPGTrace` with `C²` objective `f` (`LocallyLipschitz ∇f`)
   and `g = 0` can diverge (`x_k → +∞`, so `ω = ∅` is bounded and compact) while accepted stepsizes
   satisfy `inf_k γ_k = 0`.

## Main declarations

* `Papers.arxiv_2211_04827.erratum_wellDefinedness_missing_proxThreshold_counterexample`:
  concrete `C¹` / `Lipschitz` / proper lsc prox-bounded counterexample with empty proximal
  evaluation at `γMax` exceeding `highOrderProxThreshold g 2 = ENNReal.ofReal (1 / 2)`.
* `Papers.arxiv_2211_04827.erratum_pos_eps_ls_never_passes_counterexample`:
  concrete `C¹` counterexample at an M-stationary global minimizer `0` where `highOrderProxOp` is
  always nonempty yet the line-search check strictly fails for every `γ > 0` and `α ∈ (0, 1)`.
* `Papers.arxiv_2211_04827.erratum_compact_accumulation_without_nonempty_counterexample`:
  concrete `C²` counterexample with `g = 0` generating a valid `NMPGTrace` whose accumulation set
  `ω` is empty (hence bounded and compact) while `∀ γBar > 0, ∃ k, trace.γ k < γBar`.

## Source correspondence

Read against `TeX/Text/NmConvergence.tex` and
`TeX/Text/NmLocalConvergence.tex`:

* Lemma `thm:finite:LS`: `erratum_wellDefinedness_missing_proxThreshold_counterexample`.
* Lemma `thm:finite:LS` part `thm:finite:LS:epsnonzero` (`state:NMPG:ls`):
  `erratum_pos_eps_ls_never_passes_counterexample`.
* Lemma `thm:localLipschitzAccumulationCompactBoundedGamma` and Corollary
  `thm:localLipschitzAccumulationCompactSublinearRate`:
  `erratum_compact_accumulation_without_nonempty_counterexample`.

## Formalization Notes

1. `NmConvergence.tex` (`thm:finite:LS`) assumes only `IsHighOrderProxBounded g 2` (equivalently
   `0 < highOrderProxThreshold g 2`), omitting `ENNReal.ofReal params.γMax < highOrderProxThreshold`
   needed for `highOrderProxOp g 2 γ0` to be nonempty at `γ0 = params.γMax`.
2. `NmConvergence.tex` (`thm:finite:LS:epsnonzero`) concludes that `state:NMPG:ls` is passed in
   finitely many backtrackings even when `0 < ε` holds at an M-stationary point without local
   Lipschitzness of `∇f`, whereas only finite termination (possibly via `state:NMPG:termination`)
   is guaranteed.
3. `NmLocalConvergence.tex` (`thm:localLipschitzAccumulationCompactBoundedGamma` and
   `thm:localLipschitzAccumulationCompactSublinearRate`) omit `ω.Nonempty` (e.g., coercivity or
   boundedness of iterates); when `trace.x` diverges to `∞`, `ω = ∅` is vacuously bounded and
   compact while `inf_k trace.γ k = 0`.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2211_04827

/-! ### Erratum 1: Missing Upper Bound on `γMax` Relative to `highOrderProxThreshold` -/

section Erratum1

private noncomputable def erratum1F (x : ℝ) : ℝ := x ^ 2 + Real.sin x

private noncomputable def erratum1G (x : ℝ) : EReal := ((-x ^ 2 : ℝ) : EReal)

private noncomputable def erratum1Params : NMPGParams := {
  γMin := 1 / 2
  γMax := 1
  αMin := 1 / 4
  αMax := 1 / 2
  βMin := 1 / 2
  βMax := 1 / 2
  pMin := 1
  γMin_pos := by norm_num
  γMin_le_γMax := by norm_num
  αMin_pos := by norm_num
  αMin_le_αMax := by norm_num
  αMax_lt_one := by norm_num
  βMin_pos := by norm_num
  βMin_le_βMax := by norm_num
  βMax_lt_one := by norm_num
  pMin_pos := by norm_num
  pMin_le_one := by norm_num
}

private lemma erratum1F_hasDerivAt (x : ℝ) :
    HasDerivAt erratum1F (2 * x + Real.cos x) x := by
  change HasDerivAt (fun t : ℝ ↦ t ^ 2 + Real.sin t) (2 * x + Real.cos x) x
  convert (hasDerivAt_pow 2 x).fun_add (Real.hasDerivAt_sin x) using 1
  norm_num

private lemma erratum1F_gradient_eq (x : ℝ) :
    gradient erratum1F x = 2 * x + Real.cos x :=
  (erratum1F_hasDerivAt x).hasGradientAt.gradient

private lemma erratum1F_locallyLipschitz_grad : LocallyLipschitz (gradient erratum1F) := by
  have hgrad : gradient erratum1F = fun x : ℝ ↦ 2 * x + Real.cos x :=
    funext erratum1F_gradient_eq
  rw [hgrad]
  have hd : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ 2 * t + Real.cos t) (2 - Real.sin x) x := fun x ↦ by
    simpa [sub_eq_add_neg] using ((hasDerivAt_id x).const_mul 2).fun_add (Real.hasDerivAt_cos x)
  have hdiff : Differentiable ℝ (fun t : ℝ ↦ 2 * t + Real.cos t) := fun x ↦
    (hd x).differentiableAt
  refine (lipschitzWith_of_nnNorm_deriv_le (C := (3 : ℝ≥0)) hdiff fun x ↦ ?_).locallyLipschitz
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, (hd x).deriv]
  have hsin := Real.abs_sin_le_one x
  have htri : |2 - Real.sin x| ≤ |2| + |Real.sin x| := abs_sub (2 : ℝ) (Real.sin x)
  norm_num at htri ⊢
  linarith

private lemma erratum1G_threshold :
    VariationalAnalysis.highOrderProxThreshold erratum1G 2 = ENNReal.ofReal (1 / 2) := by
  rw [highOrderProxThreshold_two_eq_sSup_zero]
  refine le_antisymm ?_ ?_
  · refine sSup_le ?_
    rintro t ⟨γ, hγ, rfl, b, hb⟩
    refine ENNReal.ofReal_le_ofReal ?_
    by_contra hlt
    push Not at hlt
    let c : ℝ := 1 - 1 / (2 * γ)
    have hc : 0 < c := by
      dsimp only [c]
      rw [sub_pos, div_lt_one (by positivity)]
      linarith
    let y : ℝ := Real.sqrt ((|b| + 1) / c)
    have hy_sq : y ^ 2 = (|b| + 1) / c :=
      Real.sq_sqrt (div_nonneg (by positivity) hc.le)
    have hby := hb y
    simp only [erratum1G, Real.norm_eq_abs, sq_abs, ← EReal.coe_add, EReal.coe_le_coe_iff] at hby
    have heq : -y ^ 2 + y ^ 2 / (2 * γ) = -(c * y ^ 2) := by
      dsimp only [c]
      ring
    rw [heq, hy_sq, mul_div_cancel₀ _ hc.ne'] at hby
    linarith [neg_abs_le b]
  · refine le_sSup ⟨1 / 2, by norm_num, rfl, 0, fun y ↦ ?_⟩
    simp only [erratum1G, Real.norm_eq_abs, sq_abs, ← EReal.coe_add, EReal.coe_le_coe_iff]
    have heq : -y ^ 2 + y ^ 2 / (2 * (1 / 2)) = (0 : ℝ) := by ring
    linarith

private lemma erratum1_not_isMStationary_zero :
    ¬ IsMStationary (TauCeti.erealCompositeObj erratum1F erratum1G) 0 := by
  have hcomp :
      TauCeti.erealCompositeObj erratum1F erratum1G = fun x : ℝ ↦ (Real.sin x : EReal) := by
    ext x
    rw [TauCeti.erealCompositeObj_def]
    simp only [erratum1F, erratum1G, ← EReal.coe_add]
    congr 1
    ring
  rw [isMStationary_iff, hcomp, VariationalAnalysis.mem_innerLimitingSubdiff_iff,
    VariationalAnalysis.limitingSubdiff_coe_eq_singleton_of_contDiffAt
      Real.contDiff_sin.contDiffAt, Set.mem_singleton_iff]
  intro heq
  have h1 := congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) heq
  simp only [innerSL_apply_apply, fderiv_eq_smul_deriv, smul_eq_mul, one_mul,
    Real.deriv_sin, Real.cos_zero] at h1
  norm_num at h1

private lemma erratum1_proxOp_empty :
    VariationalAnalysis.highOrderProxOp erratum1G 2 erratum1Params.γMax
      (0 - erratum1Params.γMax • gradient erratum1F 0) = ∅ := by
  have hgrad0 : gradient erratum1F 0 = 1 := by
    rw [erratum1F_gradient_eq, mul_zero, zero_add, Real.cos_zero]
  have hpt : (0 : ℝ) - erratum1Params.γMax • gradient erratum1F 0 = -1 := by
    simp only [erratum1Params, hgrad0, smul_eq_mul, mul_one, zero_sub]
  have hγ : erratum1Params.γMax = 1 := rfl
  rw [hpt, hγ]
  refine Set.eq_empty_of_forall_notMem fun y hy ↦ ?_
  have hg1_prop : VariationalAnalysis.IsProperPotential erratum1G :=
    ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩
  have hbot := VariationalAnalysis.highOrderMoreauEnv_ne_bot_of_mem_highOrderProxOp hy
  have htop := VariationalAnalysis.highOrderMoreauEnv_ne_top hg1_prop 2 (1 : ℝ) (-1 : ℝ)
  set ℓ : ℝ := (VariationalAnalysis.highOrderMoreauEnv erratum1G 2 (1 : ℝ) (-1 : ℝ)).toReal
  have hℓ : (ℓ : EReal) = VariationalAnalysis.highOrderMoreauEnv erratum1G 2 (1 : ℝ) (-1 : ℝ) :=
    EReal.coe_toReal htop hbot
  let z : ℝ := 2 * |ℓ| + 3
  have hle := VariationalAnalysis.highOrderMoreauEnv_le erratum1G 2 (1 : ℝ) (-1 : ℝ) z
  rw [← hℓ, VariationalAnalysis.highOrderProxObj_apply, Real.rpow_two, Real.norm_eq_abs, sq_abs,
    erratum1G, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
  have hcalc : -z ^ 2 + (-1 - z) ^ 2 / (2 * 1) = 1 - (z - 1) ^ 2 / 2 := by ring
  have hz1 : 2 * |ℓ| + 2 ≤ z - 1 := by dsimp only [z]; linarith
  have hsq : 2 * |ℓ| + 2 ≤ (z - 1) ^ 2 / 2 := by
    nlinarith [abs_nonneg ℓ]
  rw [hcalc] at hle
  linarith [neg_abs_le ℓ, abs_nonneg ℓ]

/-- **Erratum 1 counterexample (`NmConvergence.tex`, `thm:finite:LS`)**: even when all blanket
assumptions `(A1)-(A3)` hold, `x0 ∈ effDom g`, and all three disjunction branches hold
simultaneously (`¬ IsMStationary (f + g) x0`, `LocallyLipschitz (gradient f)`, and `0 < ε`),
omitting `ENNReal.ofReal params.γMax < highOrderProxThreshold g 2` allows the proximal operator
at `γ0 = params.γMax` to be empty (`highOrderMoreauEnv = ⊥`). -/
theorem erratum_wellDefinedness_missing_proxThreshold_counterexample :
    ∃ (params : NMPGParams) (f : ℝ → ℝ) (g : ℝ → EReal) (x0 ε : ℝ),
      ContDiff ℝ 1 f ∧
      LocallyLipschitz (gradient f) ∧
      VariationalAnalysis.IsProperPotential g ∧
      LowerSemicontinuous g ∧
      VariationalAnalysis.IsHighOrderProxBounded g 2 ∧
      VariationalAnalysis.highOrderProxThreshold g 2 = ENNReal.ofReal (1 / 2) ∧
      VariationalAnalysis.highOrderProxThreshold g 2 < ENNReal.ofReal params.γMax ∧
      (⊥ : EReal) < ⨅ x : ℝ, TauCeti.erealCompositeObj f g x ∧
      x0 ∈ effDom g ∧
      ¬ IsMStationary (TauCeti.erealCompositeObj f g) x0 ∧
      0 < ε ∧
      VariationalAnalysis.highOrderProxOp g 2 params.γMax (x0 - params.γMax • gradient f x0) =
        ∅ := by
  refine ⟨erratum1Params, erratum1F, erratum1G, 0, 1 / 2, ?_, erratum1F_locallyLipschitz_grad,
    ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩, ?_, ?_, erratum1G_threshold, ?_, ?_,
    ?_, erratum1_not_isMStationary_zero, by norm_num, erratum1_proxOp_empty⟩
  · exact (contDiff_id.pow 2).add Real.contDiff_sin
  · exact (continuous_coe_real_ereal.comp (continuous_id.pow 2).neg).lowerSemicontinuous
  · exact VariationalAnalysis.isHighOrderProxBounded_iff_pos_threshold.2
      (erratum1G_threshold ▸ ENNReal.ofReal_pos.2 (by norm_num))
  · rw [erratum1G_threshold]
    exact (ENNReal.ofReal_lt_ofReal_iff erratum1Params.γMax_pos).2 (by norm_num [erratum1Params])
  · refine (EReal.bot_lt_coe (-1)).trans_le (le_iInf fun x ↦ ?_)
    rw [TauCeti.erealCompositeObj_def]
    simp only [erratum1F, erratum1G, ← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith [Real.neg_one_le_sin x]
  · exact EReal.coe_ne_top _

end Erratum1

/-! ### Erratum 2: Non-Acceptance of Line Search at an M-Stationary Point for `ε > 0` -/

section Erratum2

private noncomputable def erratum2F (x : ℝ) : ℝ := 2 * |x| ^ ((4 : ℝ) / 3)

private noncomputable def erratum2Deriv (x : ℝ) : ℝ :=
  (8 / 3 : ℝ) * ((max x 0) ^ ((1 : ℝ) / 3) - (max (-x) 0) ^ ((1 : ℝ) / 3))

private noncomputable def erratum2G (x : ℝ) : EReal :=
  ((-|x| ^ ((3 : ℝ) / 2) + x ^ 2 : ℝ) : EReal)

private lemma erratum2F_hasDerivAt (x : ℝ) : HasDerivAt erratum2F (erratum2Deriv x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hneg : HasDerivAt (fun t : ℝ ↦ 2 * (-t) ^ ((4 : ℝ) / 3))
        (2 * (((4 : ℝ) / 3 * (-x) ^ ((4 : ℝ) / 3 - 1)) * (-1))) x :=
      ((Real.hasDerivAt_rpow_const (Or.inl (neg_pos.2 hx).ne')).comp x
        (hasDerivAt_id x).neg).const_mul 2
    refine (hneg.congr_of_eventuallyEq (Filter.eventually_of_mem (Iio_mem_nhds hx) fun t ht ↦ ?_))
      |>.congr_deriv ?_
    · simp only [erratum2F, abs_of_neg ht]
    · simp only [erratum2Deriv, max_eq_right hx.le, max_eq_left (neg_pos.2 hx).le,
        Real.zero_rpow (by norm_num : (1 : ℝ) / 3 ≠ 0)]
      norm_num
      ring
  · have h0 : erratum2Deriv 0 = 0 := by simp [erratum2Deriv]
    rw [h0, hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    have hcont : Continuous (fun h : ℝ ↦ 2 * |h| ^ ((1 : ℝ) / 3)) :=
      continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr (by norm_num))
    have htend : Tendsto (fun h : ℝ ↦ 2 * |h| ^ ((1 : ℝ) / 3)) (𝓝 0) (𝓝 0) := by
      simpa [Real.zero_rpow (by norm_num : (1 : ℝ) / 3 ≠ 0)] using hcont.tendsto 0
    filter_upwards [(tendsto_order.1 htend).2 c hc] with h hh
    simp only [erratum2F, zero_add, abs_zero, Real.zero_rpow (by norm_num : (4 : ℝ) / 3 ≠ 0),
      mul_zero, sub_zero, smul_eq_mul, Real.norm_eq_abs]
    rw [abs_of_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg (abs_nonneg h) _))]
    by_cases h0h : h = 0
    · simp [h0h, Real.zero_rpow (by norm_num : (4 : ℝ) / 3 ≠ 0)]
    · have hpow : |h| ^ ((4 : ℝ) / 3) = |h| ^ ((1 : ℝ) / 3) * |h| := by
        rw [show (4 : ℝ) / 3 = (1 : ℝ) / 3 + 1 by norm_num, Real.rpow_add (abs_pos.2 h0h),
          Real.rpow_one]
      rw [hpow, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hh.le (abs_nonneg h)
  · have hpos : HasDerivAt (fun t : ℝ ↦ 2 * t ^ ((4 : ℝ) / 3))
        (2 * ((4 : ℝ) / 3 * x ^ ((4 : ℝ) / 3 - 1))) x :=
      (Real.hasDerivAt_rpow_const (Or.inl hx.ne')).const_mul 2
    refine (hpos.congr_of_eventuallyEq (Filter.eventually_of_mem (Ioi_mem_nhds hx) fun t ht ↦ ?_))
      |>.congr_deriv ?_
    · simp only [erratum2F, abs_of_pos ht]
    · simp only [erratum2Deriv, max_eq_left hx.le,
        max_eq_right (neg_nonpos.2 hx.le), Real.zero_rpow (by norm_num : (1 : ℝ) / 3 ≠ 0)]
      norm_num
      ring

private lemma erratum2F_contDiff : ContDiff ℝ 1 erratum2F := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x ↦ (erratum2F_hasDerivAt x).differentiableAt, ?_⟩
  have heq : deriv erratum2F = erratum2Deriv := funext fun x ↦ (erratum2F_hasDerivAt x).deriv
  rw [heq]
  have h1 : Continuous (fun x : ℝ ↦ (max x 0) ^ ((1 : ℝ) / 3)) :=
    (continuous_id.max continuous_const).rpow_const fun _ ↦ Or.inr (by norm_num)
  have h2 : Continuous (fun x : ℝ ↦ (max (-x) 0) ^ ((1 : ℝ) / 3)) :=
    (continuous_neg.max continuous_const).rpow_const fun _ ↦ Or.inr (by norm_num)
  exact continuous_const.mul (h1.sub h2)

private lemma abs_rpow_three_halves_le_sq {x : ℝ} (hx : 1 ≤ |x|) :
    |x| ^ ((3 : ℝ) / 2) ≤ x ^ 2 := by
  calc |x| ^ ((3 : ℝ) / 2)
      ≤ |x| ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
    _ = |x| ^ 2 := Real.rpow_two |x|
    _ = x ^ 2 := sq_abs x

private lemma abs_rpow_three_halves_le_four_thirds {x : ℝ} (hx : |x| ≤ 1) :
    |x| ^ ((3 : ℝ) / 2) ≤ |x| ^ ((4 : ℝ) / 3) := by
  by_cases h0 : x = 0
  · simp [h0]
  · exact Real.rpow_le_rpow_of_exponent_ge (abs_pos.2 h0) hx (by norm_num)

private lemma erratum2_compositeObj_nonneg (x : ℝ) :
    0 ≤ TauCeti.compositeObj erratum2F erratum2G x := by
  rw [TauCeti.compositeObj_def]
  simp only [erratum2F, erratum2G, EReal.toReal_coe]
  by_cases hx : |x| ≤ 1
  · have hle := abs_rpow_three_halves_le_four_thirds hx
    nlinarith [Real.rpow_nonneg (abs_nonneg x) ((4 : ℝ) / 3), sq_nonneg x]
  · push Not at hx
    have hle := abs_rpow_three_halves_le_sq hx.le
    nlinarith [Real.rpow_nonneg (abs_nonneg x) ((4 : ℝ) / 3)]

private lemma erratum2_compositeObj_pos_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    0 < TauCeti.compositeObj erratum2F erratum2G x := by
  rw [TauCeti.compositeObj_def]
  simp only [erratum2F, erratum2G, EReal.toReal_coe]
  have hpow : 0 < |x| ^ ((4 : ℝ) / 3) := Real.rpow_pos_of_pos (abs_pos.2 hx) _
  by_cases hle1 : |x| ≤ 1
  · have hle := abs_rpow_three_halves_le_four_thirds hle1
    nlinarith [sq_nonneg x]
  · push Not at hle1
    have hle := abs_rpow_three_halves_le_sq hle1.le
    linarith

private lemma erratum2_proxOp_properties {γ : ℝ} (hγ : 0 < γ) {z : ℝ}
    (hz : z ∈ VariationalAnalysis.highOrderProxOp erratum2G 2 γ
      (0 - γ • gradient erratum2F 0)) :
    z ≠ 0 ∧ |z| < 1 := by
  have hgrad0 : gradient erratum2F 0 = 0 := by
    rw [(erratum2F_hasDerivAt 0).hasGradientAt.gradient]
    simp [erratum2Deriv]
  rw [hgrad0, smul_zero, sub_zero] at hz
  let c : ℝ := 1 + 1 / (2 * γ)
  have hc : 1 < c := by dsimp only [c]; linarith [one_div_pos.2 (mul_pos two_pos hγ)]
  let u : ℝ := 1 / (2 * c)
  have hu : 0 < u := by dsimp only [u]; positivity
  let z0 : ℝ := u ^ 2
  have hz0_pos : 0 < z0 := sq_pos_of_pos hu
  have hmin := isMinOn_univ_iff.1
    (VariationalAnalysis.isMinOn_highOrderProxObj_of_mem_highOrderProxOp hz) z0
  simp only [VariationalAnalysis.highOrderProxObj_apply, zero_sub, norm_neg, Real.norm_eq_abs,
    Real.rpow_two, sq_abs, erratum2G, ← EReal.coe_add, EReal.coe_le_coe_iff] at hmin
  have hval_z0 : -|z0| ^ ((3 : ℝ) / 2) + z0 ^ 2 + z0 ^ 2 / (2 * γ) = -(1 / 2) * u ^ 3 := by
    have habs : |z0| = u ^ 2 := abs_of_pos hz0_pos
    have h32 : |z0| ^ ((3 : ℝ) / 2) = u ^ 3 := by
      rw [habs, ← Real.rpow_natCast u 2, ← Real.rpow_mul hu.le,
        show ((2 : ℕ) : ℝ) * ((3 : ℝ) / 2) = (3 : ℕ) by norm_num, Real.rpow_natCast]
    have hcu : c * u = 1 / 2 := by
      dsimp only [u]
      field_simp [(zero_lt_one.trans hc).ne']
    rw [h32]
    dsimp only [z0]
    have hrew : -(u ^ 3) + (u ^ 2) ^ 2 + (u ^ 2) ^ 2 / (2 * γ) =
        -(u ^ 3) + c * u * u ^ 3 := by
      dsimp only [c]
      ring
    rw [hrew, hcu]
    ring
  have hneg : -|z| ^ ((3 : ℝ) / 2) + c * z ^ 2 < 0 := by
    have hrew : -|z| ^ ((3 : ℝ) / 2) + c * z ^ 2 =
        -|z| ^ ((3 : ℝ) / 2) + z ^ 2 + z ^ 2 / (2 * γ) := by
      dsimp only [c]; ring
    rw [hrew]
    linarith [hmin, hval_z0, pow_pos hu 3]
  refine ⟨?_, ?_⟩
  · intro h0
    rw [h0, abs_zero, Real.zero_rpow (by norm_num : (3 : ℝ) / 2 ≠ 0)] at hneg
    norm_num at hneg
  · by_contra hge
    push Not at hge
    have hle := abs_rpow_three_halves_le_sq hge
    have hz_pos : 0 < z ^ 2 := by
      have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hge; norm_num at hge
      exact sq_pos_of_ne_zero hz0
    have hpos : 0 < -|z| ^ ((3 : ℝ) / 2) + c * z ^ 2 := by
      have h1 : (c - 1) * z ^ 2 ≤ -|z| ^ ((3 : ℝ) / 2) + c * z ^ 2 := by linarith
      exact lt_of_lt_of_le (mul_pos (sub_pos.2 hc) hz_pos) h1
    linarith

/-- **Erratum 2 counterexample (`NmConvergence.tex`, `thm:finite:LS:epsnonzero`)**: when `xPrev = 0`
is already an M-stationary point and `∇f` is `C¹` without local Lipschitzness, all standing
assumptions `(A1)-(A3)` hold and `highOrderProxOp` is nonempty for every `γ > 0`, yet the
line-search acceptance check `state:NMPG:ls` strictly fails for every stepsize `γ > 0` and every
`α ∈ (0, 1)`. Thus finite termination occurs via `state:NMPG:termination` rather than
`state:NMPG:ls`. -/
theorem erratum_pos_eps_ls_never_passes_counterexample :
    ∃ (f : ℝ → ℝ) (g : ℝ → EReal),
      ContDiff ℝ 1 f ∧
      gradient f 0 = 0 ∧
      VariationalAnalysis.IsProperPotential g ∧
      LowerSemicontinuous g ∧
      VariationalAnalysis.highOrderProxThreshold g 2 = ⊤ ∧
      VariationalAnalysis.IsHighOrderProxBounded g 2 ∧
      (⊥ : EReal) < ⨅ x : ℝ, TauCeti.erealCompositeObj f g x ∧
      (0 : ℝ) ∈ effDom g ∧
      IsMStationary (TauCeti.erealCompositeObj f g) 0 ∧
      (∀ x : ℝ, TauCeti.compositeObj f g 0 ≤ TauCeti.compositeObj f g x) ∧
      (∀ γ > (0 : ℝ),
        (VariationalAnalysis.highOrderProxOp g 2 γ (0 - γ • gradient f 0)).Nonempty) ∧
      (∀ γ > (0 : ℝ), ∀ α ∈ Set.Ioo (0 : ℝ) 1,
        ∀ z ∈ VariationalAnalysis.highOrderProxOp g 2 γ (0 - γ • gradient f 0),
          z ≠ 0 ∧ |z| < 1 ∧
            TauCeti.compositeObj f g 0 - nmpgDelta α γ 0 z < TauCeti.compositeObj f g z) := by
  have hg_prop : VariationalAnalysis.IsProperPotential erratum2G :=
    ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩
  have hg_lsc : LowerSemicontinuous erratum2G := by
    refine (continuous_coe_real_ereal.comp ?_).lowerSemicontinuous
    exact ((continuous_abs.rpow_const fun _ ↦ Or.inr (by norm_num)).neg).add (continuous_id.pow 2)
  have hg_lb : ∀ y : ℝ, ((-1 : ℝ) : EReal) ≤ erratum2G y := fun y ↦ by
    rw [erratum2G, EReal.coe_le_coe_iff]
    by_cases hy : |y| ≤ 1
    · have h1 : |y| ^ ((3 : ℝ) / 2) ≤ (1 : ℝ) ^ ((3 : ℝ) / 2) :=
        Real.rpow_le_rpow (abs_nonneg y) hy (by norm_num)
      rw [Real.one_rpow] at h1
      linarith [sq_nonneg y]
    · push Not at hy
      linarith [abs_rpow_three_halves_le_sq hy.le]
  have hg_thresh : VariationalAnalysis.highOrderProxThreshold erratum2G 2 = ⊤ :=
    VariationalAnalysis.highOrderProxThreshold_eq_top_of_bddBelow two_pos hg_lb
  have hg_prox : VariationalAnalysis.IsHighOrderProxBounded erratum2G 2 :=
    VariationalAnalysis.isHighOrderProxBounded_iff_pos_threshold.2
      (hg_thresh ▸ ENNReal.zero_lt_top)
  have hgrad0 : gradient erratum2F 0 = 0 := by
    rw [(erratum2F_hasDerivAt 0).hasGradientAt.gradient]
    simp [erratum2Deriv]
  have hcomp0 : TauCeti.compositeObj erratum2F erratum2G 0 = 0 := by
    simp [TauCeti.compositeObj_def, erratum2F, erratum2G]
  have hcoe_eq (y : ℝ) :
      TauCeti.erealCompositeObj erratum2F erratum2G y =
        ((TauCeti.compositeObj erratum2F erratum2G y : ℝ) : EReal) :=
    erealCompositeObj_eq_coe_of_mem_effDom hg_prop.ne_bot (EReal.coe_ne_top _)
  have hmstat : IsMStationary (TauCeti.erealCompositeObj erratum2F erratum2G) 0 := by
    refine isMStationary_of_isLocalMin ?_ ?_ ?_
    · rw [hcoe_eq 0]; exact EReal.coe_ne_bot _
    · rw [hcoe_eq 0]; exact EReal.coe_ne_top _
    · refine IsMinOn.isLocalMin (isMinOn_univ_iff.2 fun x ↦ ?_) univ_mem
      rw [hcoe_eq 0, hcoe_eq x, EReal.coe_le_coe_iff, hcomp0]
      exact erratum2_compositeObj_nonneg x
  refine ⟨erratum2F, erratum2G, erratum2F_contDiff, hgrad0, hg_prop, hg_lsc, hg_thresh,
    hg_prox, ?_, ?_, hmstat, fun x ↦ by rw [hcomp0]; exact erratum2_compositeObj_nonneg x,
    fun γ hγ ↦ VariationalAnalysis.nonempty_highOrderProxOp hg_prop hg_lsc one_lt_two hγ
      (hg_thresh ▸ ENNReal.ofReal_lt_top) _,
    fun γ hγ α hα z hz ↦ ?_⟩
  · refine (EReal.bot_lt_coe (-1)).trans_le (le_iInf fun x ↦ ?_)
    rw [TauCeti.erealCompositeObj_def]
    refine le_trans ?_ (add_le_add (le_refl (erratum2F x : EReal)) (hg_lb x))
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]
    have hf_nn : 0 ≤ erratum2F x := mul_nonneg zero_le_two (Real.rpow_nonneg (abs_nonneg x) _)
    linarith
  · exact EReal.coe_ne_top _
  · obtain ⟨hz0, hz1⟩ := erratum2_proxOp_properties hγ hz
    refine ⟨hz0, hz1, ?_⟩
    have hδ : 0 ≤ nmpgDelta α γ 0 z := nmpgDelta_nonneg hα.2.le hγ 0 z
    have hpos := erratum2_compositeObj_pos_of_ne_zero hz0
    linarith

end Erratum2

/-! ### Erratum 3: Vanishing Stepsizes When the Accumulation Set `ω` Is Empty -/

section Erratum3

private noncomputable def erratum3Params : NMPGParams := {
  γMin := 1 / 4
  γMax := 1 / 2
  αMin := 1 / 2
  αMax := 1 / 2
  βMin := 1 / 2
  βMax := 1 / 2
  pMin := 1
  γMin_pos := by norm_num
  γMin_le_γMax := by norm_num
  αMin_pos := by norm_num
  αMin_le_αMax := by norm_num
  αMax_lt_one := by norm_num
  βMin_pos := by norm_num
  βMin_le_βMax := by norm_num
  βMax_lt_one := by norm_num
  pMin_pos := by norm_num
  pMin_le_one := by norm_num
}

private noncomputable def erratum3F0 (x : ℝ) : ℝ := 1 / 3 + (2 / 3) / Real.sqrt (1 + x ^ 2)

private noncomputable def erratum3DF0 (x : ℝ) : ℝ :=
  -(2 / 3) * x / ((1 + x ^ 2) * Real.sqrt (1 + x ^ 2))

private lemma one_add_sq_pos (x : ℝ) : 0 < 1 + x ^ 2 := by positivity

private lemma sqrt_one_add_sq_ge_one (x : ℝ) : 1 ≤ Real.sqrt (1 + x ^ 2) :=
  Real.one_le_sqrt.2 (by linarith [sq_nonneg x])

private lemma erratum3F0_gt_third (x : ℝ) : 1 / 3 < erratum3F0 x := by
  have hs : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.2 (one_add_sq_pos x)
  dsimp only [erratum3F0]
  linarith [div_pos (by norm_num : (0 : ℝ) < 2 / 3) hs]

private lemma erratum3F0_le_one (x : ℝ) : erratum3F0 x ≤ 1 := by
  have hs : 1 ≤ Real.sqrt (1 + x ^ 2) := sqrt_one_add_sq_ge_one x
  dsimp only [erratum3F0]
  have hdiv : (2 / 3 : ℝ) / Real.sqrt (1 + x ^ 2) ≤ 2 / 3 :=
    div_le_self (by norm_num) hs
  linarith

private lemma erratum3DF0_neg_of_one_le {x : ℝ} (hx : 1 ≤ x) : erratum3DF0 x < 0 := by
  have hs : 0 < (1 + x ^ 2) * Real.sqrt (1 + x ^ 2) :=
    mul_pos (one_add_sq_pos x) (Real.sqrt_pos.2 (one_add_sq_pos x))
  dsimp only [erratum3DF0]
  exact div_neg_of_neg_of_pos (by linarith) hs

private lemma erratum3DF0_lower_bound {M x : ℝ} (hx1 : 1 ≤ x) (hxM : x ≤ M) :
    (2 / 3 : ℝ) / ((1 + M ^ 2) * Real.sqrt (1 + M ^ 2)) ≤ -erratum3DF0 x := by
  have hx0 : 0 ≤ x := by linarith
  have hden_x : 0 < (1 + x ^ 2) * Real.sqrt (1 + x ^ 2) :=
    mul_pos (one_add_sq_pos x) (Real.sqrt_pos.2 (one_add_sq_pos x))
  have hsq : 1 + x ^ 2 ≤ 1 + M ^ 2 := by nlinarith
  have hden_le : (1 + x ^ 2) * Real.sqrt (1 + x ^ 2) ≤ (1 + M ^ 2) * Real.sqrt (1 + M ^ 2) :=
    mul_le_mul hsq (Real.sqrt_le_sqrt hsq) (Real.sqrt_nonneg _) (one_add_sq_pos M).le
  have h1 : (2 / 3 : ℝ) / ((1 + M ^ 2) * Real.sqrt (1 + M ^ 2)) ≤
      (2 / 3 : ℝ) / ((1 + x ^ 2) * Real.sqrt (1 + x ^ 2)) :=
    div_le_div_of_nonneg_left (by norm_num) hden_x hden_le
  have h2 : (2 / 3 : ℝ) / ((1 + x ^ 2) * Real.sqrt (1 + x ^ 2)) ≤ -erratum3DF0 x := by
    dsimp only [erratum3DF0]
    rw [neg_mul, neg_div, neg_neg]
    refine div_le_div_of_nonneg_right ?_ hden_x.le
    linarith
  exact h1.trans h2

private lemma erratum3F0_contDiff : ContDiff ℝ 2 erratum3F0 := by
  have heq : erratum3F0 = fun x : ℝ ↦ 1 / 3 + (2 / 3) * (1 + x ^ 2) ^ (-(1 / 2 : ℝ)) := by
    ext x
    rw [erratum3F0, Real.sqrt_eq_rpow, Real.rpow_neg (one_add_sq_pos x).le]
    ring
  rw [heq]
  have hbase : ContDiff ℝ 2 (fun x : ℝ ↦ 1 + x ^ 2) := contDiff_const.add (contDiff_id.pow 2)
  exact contDiff_const.add
    (contDiff_const.mul (hbase.rpow_const_of_ne fun x ↦ (one_add_sq_pos x).ne'))

private lemma erratum3F0_hasDerivAt (x : ℝ) :
    HasDerivAt erratum3F0 (erratum3DF0 x) x := by
  have hpoly : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).const_add 1
  have hsqrt : HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 + t ^ 2)) (x / Real.sqrt (1 + x ^ 2)) x := by
    convert hpoly.sqrt (one_add_sq_pos x).ne' using 1
    ring
  have hinv := hsqrt.inv (Real.sqrt_pos.2 (one_add_sq_pos x)).ne'
  have hmul := (hinv.const_mul (2 / 3 : ℝ)).const_add (1 / 3 : ℝ)
  refine hmul.congr_deriv ?_
  have hsq : Real.sqrt (1 + x ^ 2) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (one_add_sq_pos x).le
  have hs_ne : Real.sqrt (1 + x ^ 2) ≠ 0 := (Real.sqrt_pos.2 (one_add_sq_pos x)).ne'
  have hp_ne : 1 + x ^ 2 ≠ 0 := (one_add_sq_pos x).ne'
  dsimp only [erratum3DF0]
  rw [hsq]
  field_simp [hs_ne, hp_ne]

private lemma erratum3DF0_lipschitz : LipschitzWith (4 / 3 : ℝ≥0) erratum3DF0 := by
  have hpoly : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * x) x := fun x ↦ by
    simpa using (hasDerivAt_pow 2 x).const_add 1
  have hsqrt : ∀ x : ℝ,
      HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 + t ^ 2)) (x / Real.sqrt (1 + x ^ 2)) x := fun x ↦ by
    convert (hpoly x).sqrt (one_add_sq_pos x).ne' using 1
    ring
  have hden : ∀ x : ℝ,
      HasDerivAt (fun t : ℝ ↦ (1 + t ^ 2) * Real.sqrt (1 + t ^ 2)) (3 * x * Real.sqrt (1 + x ^ 2))
        x := fun x ↦ by
    have hmul := (hpoly x).mul (hsqrt x)
    refine hmul.congr_deriv ?_
    have hs_ne : Real.sqrt (1 + x ^ 2) ≠ 0 := (Real.sqrt_pos.2 (one_add_sq_pos x)).ne'
    have hsq : Real.sqrt (1 + x ^ 2) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (one_add_sq_pos x).le
    field_simp [hs_ne]
    rw [hsq]
    ring
  have hd : ∀ x : ℝ,
      HasDerivAt erratum3DF0
        ((2 / 3 : ℝ) * (2 * x ^ 2 - 1) / ((1 + x ^ 2) ^ 2 * Real.sqrt (1 + x ^ 2))) x := fun x ↦ by
    have hnum : HasDerivAt (fun t : ℝ ↦ -(2 / 3 : ℝ) * t) (-(2 / 3 : ℝ)) x := by
      simpa using (hasDerivAt_id x).const_mul (-(2 / 3 : ℝ))
    have hden_ne : (1 + x ^ 2) * Real.sqrt (1 + x ^ 2) ≠ 0 :=
      (mul_pos (one_add_sq_pos x) (Real.sqrt_pos.2 (one_add_sq_pos x))).ne'
    have hq := hnum.div (hden x) hden_ne
    refine hq.congr_deriv ?_
    have hsq : Real.sqrt (1 + x ^ 2) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (one_add_sq_pos x).le
    have hs_ne : Real.sqrt (1 + x ^ 2) ≠ 0 := (Real.sqrt_pos.2 (one_add_sq_pos x)).ne'
    have h1 : 1 + x ^ 2 = Real.sqrt (1 + x ^ 2) * Real.sqrt (1 + x ^ 2) := by rw [← sq, hsq]
    calc (-(2 / 3 : ℝ) * ((1 + x ^ 2) * Real.sqrt (1 + x ^ 2)) -
            -(2 / 3 : ℝ) * x * (3 * x * Real.sqrt (1 + x ^ 2))) /
          ((1 + x ^ 2) * Real.sqrt (1 + x ^ 2)) ^ 2
        = ((2 / 3 : ℝ) * (2 * x ^ 2 - 1) * Real.sqrt (1 + x ^ 2)) /
            ((1 + x ^ 2) ^ 2 * Real.sqrt (1 + x ^ 2) ^ 2) := by ring
      _ = ((2 / 3 : ℝ) * (2 * x ^ 2 - 1) * Real.sqrt (1 + x ^ 2)) /
            ((1 + x ^ 2) ^ 2 * (1 + x ^ 2)) := by rw [hsq]
      _ = ((2 / 3 : ℝ) * (2 * x ^ 2 - 1) * Real.sqrt (1 + x ^ 2)) /
            (((1 + x ^ 2) ^ 2 * Real.sqrt (1 + x ^ 2)) * Real.sqrt (1 + x ^ 2)) := by
            have hden_eq : (1 + x ^ 2) ^ 2 * (1 + x ^ 2) =
                ((1 + x ^ 2) ^ 2 * Real.sqrt (1 + x ^ 2)) * Real.sqrt (1 + x ^ 2) := by
              rw [mul_assoc, ← h1]
            rw [hden_eq]
      _ = ((2 / 3 : ℝ) * (2 * x ^ 2 - 1)) / ((1 + x ^ 2) ^ 2 * Real.sqrt (1 + x ^ 2)) := by
            exact mul_div_mul_right _ _ hs_ne
  refine lipschitzWith_of_nnNorm_deriv_le (fun x ↦ (hd x).differentiableAt) fun x ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, (hd x).deriv]
  have hs1 : 1 ≤ Real.sqrt (1 + x ^ 2) := sqrt_one_add_sq_ge_one x
  have hden_pos : 0 < (1 + x ^ 2) ^ 2 * Real.sqrt (1 + x ^ 2) :=
    mul_pos (pow_pos (one_add_sq_pos x) 2) (Real.sqrt_pos.2 (one_add_sq_pos x))
  have hden_ge : 1 + x ^ 2 ≤ (1 + x ^ 2) ^ 2 * Real.sqrt (1 + x ^ 2) := by
    have hp1 : 1 ≤ 1 + x ^ 2 := by linarith [sq_nonneg x]
    nlinarith [one_add_sq_pos x]
  have hnum_le : |(2 / 3 : ℝ) * (2 * x ^ 2 - 1)| ≤ (4 / 3 : ℝ) * (1 + x ^ 2) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 3)]
    have htri : |2 * x ^ 2 - 1| ≤ 2 * x ^ 2 + 1 := by
      have h := abs_sub_le (2 * x ^ 2) 0 1
      rw [sub_zero, zero_sub, abs_neg, abs_one,
        abs_of_nonneg (mul_nonneg zero_le_two (sq_nonneg x))] at h
      exact h
    linarith
  rw [abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
  calc |(2 / 3 : ℝ) * (2 * x ^ 2 - 1)| ≤ (4 / 3 : ℝ) * (1 + x ^ 2) := hnum_le
    _ ≤ (4 / 3 : ℝ) * ((1 + x ^ 2) ^ 2 * Real.sqrt (1 + x ^ 2)) :=
        mul_le_mul_of_nonneg_left hden_ge (by norm_num)

private lemma erratum3F0_descent_step {x γ : ℝ} (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1 / 2) :
    let y : ℝ := x - γ * erratum3DF0 x
    erratum3F0 y ≤ erratum3F0 x - nmpgDelta (1 / 2) γ x y := by
  intro y
  have hquad := TauCeti.apply_le_add_inner_add_div_norm_sq (g := erratum3DF0) (L := (4 / 3 : ℝ≥0))
    (fun t ↦ (erratum3F0_hasDerivAt t).hasFDerivAt.congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp))
    (fun u v ↦ by
      simpa only [Real.norm_eq_abs, ← Real.dist_eq] using
        erratum3DF0_lipschitz.dist_le_mul u v)
    x y
  simp only [RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs] at hquad
  have hyx : y - x = -(γ * erratum3DF0 x) := by dsimp only [y]; ring
  have hlin : (y - x) * erratum3DF0 x = -(1 / γ) * (y - x) ^ 2 := by
    rw [hyx]
    field_simp [hγ_pos.ne']
  have hcoe : ((4 / 3 : ℝ≥0) : ℝ) = 4 / 3 := by norm_num
  rw [hlin, hcoe] at hquad
  have hcoeff : ((4 / 3 : ℝ) / 2 - 1 / γ) ≤ -(1 - 1 / 2) / (2 * γ) := by
    rw [← sub_nonneg]
    have hcalc : -(1 - 1 / 2) / (2 * γ) - ((4 / 3 : ℝ) / 2 - 1 / γ) =
        (9 - 8 * γ) / (12 * γ) := by
      field_simp [hγ_pos.ne']
      ring
    rw [hcalc]
    exact div_nonneg (by linarith) (by positivity)
  rw [nmpgDelta_def, Real.norm_eq_abs, sq_abs]
  have hsq : 0 ≤ (y - x) ^ 2 := sq_nonneg _
  have hprod := mul_le_mul_of_nonneg_right hcoeff hsq
  have hfac : -(1 / γ) * (y - x) ^ 2 + (4 / 3 : ℝ) / 2 * (y - x) ^ 2 =
      ((4 / 3 : ℝ) / 2 - 1 / γ) * (y - x) ^ 2 := by ring
  have hneg_fac : -(1 - 1 / 2) / (2 * γ) * (y - x) ^ 2 =
      -((1 - 1 / 2) / (2 * γ) * (y - x) ^ 2) := by ring
  rw [add_assoc, hfac] at hquad
  rw [hneg_fac] at hprod
  linarith

private noncomputable def candGamma (bumps : Finset ℝ) (i : ℕ) : ℝ :=
  1 / 4 + (i : ℝ) / (4 * ((bumps.card : ℝ) + 1))

private lemma candGamma_mem_Icc {bumps : Finset ℝ} {i : ℕ} (hi : i < bumps.card + 1) :
    1 / 4 ≤ candGamma bumps i ∧ candGamma bumps i ≤ 1 / 2 := by
  have hden : (0 : ℝ) < 4 * ((bumps.card : ℝ) + 1) := by positivity
  have hi_le : (i : ℝ) ≤ (bumps.card : ℝ) + 1 := by
    have : i ≤ bumps.card + 1 := hi.le
    exact_mod_cast this
  refine ⟨?_, ?_⟩
  · dsimp only [candGamma]
    linarith [div_nonneg (Nat.cast_nonneg i) hden.le]
  · dsimp only [candGamma]
    have hdiv : (i : ℝ) / (4 * ((bumps.card : ℝ) + 1)) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 4)]
      linarith
    linarith

private lemma exists_candGamma_notMem {x : ℝ} (hx : erratum3DF0 x ≠ 0) (bumps : Finset ℝ) :
    ∃ i : ℕ, i < bumps.card + 1 ∧ x - candGamma bumps i * erratum3DF0 x ∉ bumps := by
  classical
  let g : ℕ → ℝ := fun i ↦ x - candGamma bumps i * erratum3DF0 x
  have hinj : Function.Injective g := by
    intro i j hij
    have h1 : candGamma bumps i * erratum3DF0 x = candGamma bumps j * erratum3DF0 x := by
      dsimp only [g] at hij
      linarith
    have h2 : candGamma bumps i = candGamma bumps j := mul_right_cancel₀ hx h1
    have hden : (4 * ((bumps.card : ℝ) + 1)) ≠ 0 := by positivity
    dsimp only [candGamma] at h2
    have h3 : (i : ℝ) = (j : ℝ) := by
      have : (i : ℝ) / (4 * ((bumps.card : ℝ) + 1)) = (j : ℝ) / (4 * ((bumps.card : ℝ) + 1)) := by
        linarith
      exact (div_left_inj₀ hden).1 this
    exact Nat.cast_injective h3
  have hcard : bumps.card < ((Finset.range (bumps.card + 1)).image g).card := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
    exact Nat.lt_succ_self _
  obtain ⟨y, hy_img, hy_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hy_img
  exact ⟨i, Finset.mem_range.1 hi, hy_not⟩

private noncomputable def chooseNonTriggerIdx (x : ℝ) (bumps : Finset ℝ) : ℕ := by
  classical
  exact if h : ∃ i : ℕ, i < bumps.card + 1 ∧ x - candGamma bumps i * erratum3DF0 x ∉ bumps
    then Nat.find h else 0

private def schedTrigState (s : ℝ × Finset ℝ × ℕ) : Prop := ∀ t ∈ s.2.1, t < s.1

private noncomputable def schedNext (s : ℝ × Finset ℝ × ℕ) : ℝ × Finset ℝ × ℕ := by
  classical
  let x := s.1
  let bumps := s.2.1
  let b := s.2.2
  exact if schedTrigState s then
    let xNext := x - ((1 / 2 : ℝ) ^ (b + 1)) * erratum3DF0 x
    let newBumps := (Finset.range b).image (fun j ↦ x - ((1 / 2 : ℝ) ^ (j + 1)) * erratum3DF0 x)
    (xNext, bumps ∪ newBumps, b + 1)
  else
    let γ := candGamma bumps (chooseNonTriggerIdx x bumps)
    (x - γ * erratum3DF0 x, bumps, b)

private noncomputable def sched : ℕ → ℝ × Finset ℝ × ℕ
  | 0 => (1, ∅, 1)
  | k + 1 => schedNext (sched k)

private noncomputable def schedX (k : ℕ) : ℝ := (sched k).1

private noncomputable def schedBumps (k : ℕ) : Finset ℝ := (sched k).2.1

private noncomputable def schedB (k : ℕ) : ℕ := (sched k).2.2

private def schedTrig (k : ℕ) : Prop := schedTrigState (sched k)

private noncomputable def schedGamma0 (k : ℕ) : ℝ := by
  classical
  exact if schedTrig k then 1 / 2
    else candGamma (schedBumps k) (chooseNonTriggerIdx (schedX k) (schedBumps k))

private noncomputable def schedBacktrackCount (k : ℕ) : ℕ := by
  classical
  exact if schedTrig k then schedB k else 0

private noncomputable def schedNewBumps (k : ℕ) : Finset ℝ := by
  classical
  exact if schedTrig k then
    (Finset.range (schedB k)).image
      (fun j ↦ schedX k - ((1 / 2 : ℝ) ^ (j + 1)) * erratum3DF0 (schedX k))
  else ∅

private lemma sched_one_le (k : ℕ) : 1 ≤ schedX k ∧ 1 ≤ schedB k := by
  classical
  induction k with
  | zero => exact ⟨le_rfl, le_rfl⟩
  | succ k ih =>
    have hdf : erratum3DF0 (schedX k) < 0 := erratum3DF0_neg_of_one_le ih.1
    change 1 ≤ (schedNext (sched k)).1 ∧ 1 ≤ (schedNext (sched k)).2.2
    dsimp only [schedNext]
    by_cases h : schedTrig k
    · rw [ite_eq_left (by exact h : schedTrigState (sched k))]
      refine ⟨?_, Nat.succ_pos _⟩
      have hpos : 0 < ((1 / 2 : ℝ) ^ (schedB k + 1)) * (-erratum3DF0 (schedX k)) :=
        mul_pos (pow_pos (by norm_num) _) (neg_pos.2 hdf)
      change 1 ≤ schedX k - ((1 / 2 : ℝ) ^ (schedB k + 1)) * erratum3DF0 (schedX k)
      linarith [ih.1]
    · rw [ite_eq_right (by exact h : ¬ schedTrigState (sched k))]
      refine ⟨?_, ih.2⟩
      have hγ_pos :
          0 < candGamma (schedBumps k) (chooseNonTriggerIdx (schedX k) (schedBumps k)) := by
        have hex := exists_candGamma_notMem hdf.ne (schedBumps k)
        dsimp only [chooseNonTriggerIdx]
        rw [dite_eq_left hex]
        exact lt_of_lt_of_le (by norm_num) (candGamma_mem_Icc (Nat.find_spec hex).1).1
      change 1 ≤ schedX k -
        candGamma (schedBumps k) (chooseNonTriggerIdx (schedX k) (schedBumps k)) *
          erratum3DF0 (schedX k)
      nlinarith [ih.1]

private lemma schedX_lt_succ (k : ℕ) : schedX k < schedX (k + 1) := by
  classical
  have hdf : erratum3DF0 (schedX k) < 0 := erratum3DF0_neg_of_one_le (sched_one_le k).1
  change schedX k < (schedNext (sched k)).1
  dsimp only [schedNext]
  by_cases h : schedTrig k
  · rw [ite_eq_left (by exact h : schedTrigState (sched k))]
    have hpos : 0 < ((1 / 2 : ℝ) ^ (schedB k + 1)) * (-erratum3DF0 (schedX k)) :=
      mul_pos (pow_pos (by norm_num) _) (neg_pos.2 hdf)
    change schedX k < schedX k - ((1 / 2 : ℝ) ^ (schedB k + 1)) * erratum3DF0 (schedX k)
    linarith
  · rw [ite_eq_right (by exact h : ¬ schedTrigState (sched k))]
    have hex := exists_candGamma_notMem hdf.ne (schedBumps k)
    have hγ_pos :
        0 < candGamma (schedBumps k) (chooseNonTriggerIdx (schedX k) (schedBumps k)) := by
      dsimp only [chooseNonTriggerIdx]
      rw [dite_eq_left hex]
      exact lt_of_lt_of_le (by norm_num) (candGamma_mem_Icc (Nat.find_spec hex).1).1
    change schedX k < schedX k -
      candGamma (schedBumps k) (chooseNonTriggerIdx (schedX k) (schedBumps k)) *
        erratum3DF0 (schedX k)
    nlinarith

private lemma schedX_strictMono : StrictMono schedX :=
  strictMono_nat_of_lt_succ schedX_lt_succ

private lemma schedB_mono {m n : ℕ} (h : m ≤ n) : schedB m ≤ schedB n := by
  classical
  induction h with
  | refl => exact le_rfl
  | @step n _ ih =>
    refine ih.trans ?_
    change (sched n).2.2 ≤ (schedNext (sched n)).2.2
    dsimp only [schedNext]
    by_cases hn : schedTrig n
    · rw [ite_eq_left (by exact hn : schedTrigState (sched n))]; exact Nat.le_succ _
    · rw [ite_eq_right (by exact hn : ¬ schedTrigState (sched n))]

private lemma schedBumps_subset_succ (k : ℕ) : schedBumps k ⊆ schedBumps (k + 1) := by
  classical
  change (sched k).2.1 ⊆ (schedNext (sched k)).2.1
  dsimp only [schedNext]
  by_cases h : schedTrig k
  · rw [ite_eq_left (by exact h : schedTrigState (sched k))]; exact Finset.subset_union_left
  · rw [ite_eq_right (by exact h : ¬ schedTrigState (sched k))]

private lemma schedBumps_mono {m n : ℕ} (h : m ≤ n) : schedBumps m ⊆ schedBumps n := by
  induction h with
  | refl => exact Subset.rfl
  | @step n _ ih => exact ih.trans (schedBumps_subset_succ n)

private lemma schedNewBumps_subset_succ (k : ℕ) : schedNewBumps k ⊆ schedBumps (k + 1) := by
  classical
  change schedNewBumps k ⊆ (schedNext (sched k)).2.1
  dsimp only [schedNewBumps, schedNext]
  by_cases h : schedTrig k
  · rw [ite_eq_left h, ite_eq_left (by exact h : schedTrigState (sched k))]
    exact Finset.subset_union_right
  · rw [ite_eq_right h, ite_eq_right (by exact h : ¬ schedTrigState (sched k))]
    exact Finset.empty_subset _

private lemma nmpgBacktrackGamma_half (m : ℕ) :
    nmpgBacktrackGamma (1 / 2 : ℝ) (fun _ ↦ 1 / 2) m = (1 / 2 : ℝ) ^ (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [nmpgBacktrackGamma_succ, ih, pow_succ']; ring

private lemma sched_step_eq (k : ℕ) :
    schedX (k + 1) = schedX k -
      nmpgBacktrackGamma (schedGamma0 k) (fun _ ↦ 1 / 2) (schedBacktrackCount k) *
        erratum3DF0 (schedX k) := by
  classical
  change (schedNext (sched k)).1 = _
  dsimp only [schedNext, schedGamma0, schedBacktrackCount]
  by_cases h : schedTrig k
  · rw [ite_eq_left (by exact h : schedTrigState (sched k)), ite_eq_left h, ite_eq_left h,
      nmpgBacktrackGamma_half]
    rfl
  · rw [ite_eq_right (by exact h : ¬ schedTrigState (sched k)), ite_eq_right h, ite_eq_right h,
      nmpgBacktrackGamma_zero]
    rfl

private lemma schedGamma0_mem_Icc (k : ℕ) :
    erratum3Params.γMin ≤ schedGamma0 k ∧ schedGamma0 k ≤ erratum3Params.γMax := by
  classical
  have hdf : erratum3DF0 (schedX k) < 0 := erratum3DF0_neg_of_one_le (sched_one_le k).1
  dsimp only [schedGamma0, erratum3Params]
  by_cases h : schedTrig k
  · rw [ite_eq_left h]; constructor <;> norm_num
  · rw [ite_eq_right h]
    have hex := exists_candGamma_notMem hdf.ne (schedBumps k)
    dsimp only [chooseNonTriggerIdx]
    rw [dite_eq_left hex]
    exact candGamma_mem_Icc (Nat.find_spec hex).1

private lemma schedX_succ_lt_mem_schedNewBumps {k : ℕ} {t : ℝ} (ht : t ∈ schedNewBumps k) :
    schedX (k + 1) < t := by
  classical
  have hdf : erratum3DF0 (schedX k) < 0 := erratum3DF0_neg_of_one_le (sched_one_le k).1
  dsimp only [schedNewBumps] at ht
  by_cases h : schedTrig k
  · rw [ite_eq_left h] at ht
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 ht
    have hj_lt : j < schedB k := Finset.mem_range.1 hj
    have hpow : ((1 / 2 : ℝ) ^ (schedB k + 1)) < ((1 / 2 : ℝ) ^ (j + 1)) :=
      pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (by omega)
    have hstep : schedX (k + 1) =
        schedX k - ((1 / 2 : ℝ) ^ (schedB k + 1)) * erratum3DF0 (schedX k) := by
      change (schedNext (sched k)).1 = _
      dsimp only [schedNext]
      rw [ite_eq_left (by exact h : schedTrigState (sched k))]
      rfl
    rw [hstep]
    nlinarith
  · rw [ite_eq_right h] at ht
    simp at ht

private lemma schedX_ne_mem_schedNewBumps (n k : ℕ) {t : ℝ} (ht : t ∈ schedNewBumps k) :
    schedX n ≠ t := by
  classical
  have hlt := schedX_succ_lt_mem_schedNewBumps ht
  rcases le_or_gt n (k + 1) with hn | hn
  · exact ((schedX_strictMono.monotone hn).trans_lt hlt).ne
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
    have hm : k + 1 ≤ m := by omega
    have ht_mem : t ∈ schedBumps m := schedBumps_mono hm (schedNewBumps_subset_succ k ht)
    by_cases htrig : schedTrig m
    · exact ((htrig t ht_mem).trans (schedX_lt_succ m)).ne'
    · have hdf : erratum3DF0 (schedX m) < 0 := erratum3DF0_neg_of_one_le (sched_one_le m).1
      have hex := exists_candGamma_notMem hdf.ne (schedBumps m)
      have hspec := (Nat.find_spec hex).2
      have hnext : schedX (m + 1) =
          schedX m - candGamma (schedBumps m)
            (chooseNonTriggerIdx (schedX m) (schedBumps m)) * erratum3DF0 (schedX m) := by
        change (schedNext (sched m)).1 = _
        dsimp only [schedNext]
        rw [ite_eq_right (by exact htrig : ¬ schedTrigState (sched m))]
        rfl
      have hnot : schedX (m + 1) ∉ schedBumps m := by
        rw [hnext]
        dsimp only [chooseNonTriggerIdx]
        rw [dite_eq_left hex]
        exact hspec
      exact fun heq ↦ hnot (heq ▸ ht_mem)

private lemma schedX_tendsto_atTop : Tendsto schedX atTop atTop := by
  classical
  by_contra hnot
  rw [tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨M, hM⟩ := hnot
  have hleM : ∀ k : ℕ, schedX k ≤ M := fun k ↦ by
    obtain ⟨j, hkj, hj⟩ := Filter.frequently_atTop.1 hM k
    exact (schedX_strictMono.monotone hkj).trans hj.le
  have hM1 : 1 ≤ M := (sched_one_le 0).1.trans (hleM 0)
  let c : ℝ := (2 / 3 : ℝ) / ((1 + M ^ 2) * Real.sqrt (1 + M ^ 2))
  have hc_pos : 0 < c := by positivity
  have hdf_lb : ∀ k : ℕ, c ≤ -erratum3DF0 (schedX k) := fun k ↦
    erratum3DF0_lower_bound (sched_one_le k).1 (hleM k)
  by_cases hinf : ∀ N : ℕ, ∃ k ≥ N, schedTrig k
  · have hex_seq : ∀ n : ℕ, ∃ k : ℕ, schedTrig k ∧ 1 + (n : ℝ) * (c / 2) ≤ schedX k := by
      intro n
      induction n with
      | zero =>
        obtain ⟨k0, _, hk0⟩ := hinf 0
        exact ⟨k0, hk0, by simpa using (sched_one_le k0).1⟩
      | succ n ih =>
        obtain ⟨k, hk_trig, hk_lb⟩ := ih
        have hb_pos : 0 < schedB k := (sched_one_le k).2
        let t0 : ℝ := schedX k - (1 / 2 : ℝ) * erratum3DF0 (schedX k)
        have ht0_mem : t0 ∈ schedNewBumps k := by
          dsimp only [schedNewBumps]
          rw [ite_eq_left hk_trig]
          refine Finset.mem_image.2 ⟨0, Finset.mem_range.2 hb_pos, by norm_num [t0]⟩
        obtain ⟨k', hk', hk'_trig⟩ := hinf (k + 1)
        have ht0_bum : t0 ∈ schedBumps k' :=
          schedBumps_mono hk' (schedNewBumps_subset_succ k ht0_mem)
        have hlt := hk'_trig t0 ht0_bum
        change t0 < schedX k' at hlt
        have hc_step := hdf_lb k
        refine ⟨k', hk'_trig, ?_⟩
        push_cast
        dsimp only [t0] at hlt
        linarith
    obtain ⟨n, hn⟩ := exists_nat_gt ((M - 1) / (c / 2))
    obtain ⟨k, _, hk_lb⟩ := hex_seq n
    have h1 : M < 1 + (n : ℝ) * (c / 2) := by
      have hmul := (div_lt_iff₀ (half_pos hc_pos)).1 hn
      linarith
    linarith [hleM k]
  · push Not at hinf
    obtain ⟨K, hK⟩ := hinf
    have hstep : ∀ k ≥ K, schedX k + c / 4 ≤ schedX (k + 1) := fun k hk ↦ by
      have hnt := hK k hk
      have hγ : 1 / 4 ≤ schedGamma0 k := (schedGamma0_mem_Icc k).1
      have heq := sched_step_eq k
      dsimp only [schedBacktrackCount] at heq
      rw [ite_eq_right hnt, nmpgBacktrackGamma_zero] at heq
      rw [heq]
      have hpos : 0 < -erratum3DF0 (schedX k) := hc_pos.trans_le (hdf_lb k)
      nlinarith [hdf_lb k]
    have hgrow : ∀ n : ℕ, schedX K + (n : ℝ) * (c / 4) ≤ schedX (K + n) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [← add_assoc, Nat.cast_add, Nat.cast_one]
        have h1 := hstep (K + n) (Nat.le_add_right K n)
        linarith
    obtain ⟨n, hn⟩ := exists_nat_gt ((M - schedX K) / (c / 4))
    have h1 : M < schedX K + (n : ℝ) * (c / 4) := by
      have hmul := (div_lt_iff₀ (by positivity : (0 : ℝ) < c / 4)).1 hn
      linarith
    linarith [hgrow n, hleM (K + n)]

private lemma schedTrig_frequently : ∀ N : ℕ, ∃ k ≥ N, schedTrig k := by
  classical
  by_contra hnot
  push Not at hnot
  obtain ⟨K, hK⟩ := hnot
  have hconst : ∀ m : ℕ, schedBumps (K + m) = schedBumps K := fun m ↦ by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [← add_assoc]
      change (schedNext (sched (K + m))).2.1 = _
      dsimp only [schedNext]
      rw [ite_eq_right (by exact hK (K + m) (Nat.le_add_right K m) :
        ¬ schedTrigState (sched (K + m)))]
      exact ih
  by_cases hne : (schedBumps K).Nonempty
  · let M := (schedBumps K).sup' hne id
    obtain ⟨m, hm⟩ := (eventually_atTop.1 (tendsto_atTop.1 schedX_tendsto_atTop (M + 1)))
    have hgt : schedTrig (K + max K m) := by
      intro t ht
      change t ∈ schedBumps (K + max K m) at ht
      rw [hconst] at ht
      have ht_le : t ≤ M := Finset.le_sup' id ht
      have hxm : M + 1 ≤ schedX (K + max K m) :=
        hm _ (le_trans (le_max_right K m) (Nat.le_add_left _ K))
      change t < schedX (K + max K m)
      linarith
    exact hK _ (Nat.le_add_right K _) hgt
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have htrigK : schedTrig K := fun t ht ↦ by
      change t ∈ schedBumps K at ht
      simp [hne] at ht
    exact hK K le_rfl htrigK

private lemma schedB_unbounded (b : ℕ) : ∃ k : ℕ, schedTrig k ∧ b ≤ schedB k := by
  classical
  have hreach : ∀ m : ℕ, ∃ k : ℕ, m ≤ schedB k := fun m ↦ by
    induction m with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ m ih =>
      obtain ⟨k0, hk0⟩ := ih
      obtain ⟨k, hkk0, htrig⟩ := schedTrig_frequently k0
      refine ⟨k + 1, ?_⟩
      have hbk : m ≤ schedB k := hk0.trans (schedB_mono hkk0)
      have hsucc : schedB (k + 1) = schedB k + 1 := by
        change (schedNext (sched k)).2.2 = (sched k).2.2 + 1
        dsimp only [schedNext]
        rw [ite_eq_left (by exact htrig : schedTrigState (sched k))]
      omega
  obtain ⟨k0, hk0⟩ := hreach b
  obtain ⟨k, hkk0, htrig⟩ := schedTrig_frequently k0
  exact ⟨k, htrig, hk0.trans (schedB_mono hkk0)⟩

private noncomputable def bumpCutoff (k : ℕ) : ℕ := by
  classical
  exact if h : (schedNewBumps k).Nonempty then
    Nat.find (eventually_atTop.1
      (tendsto_atTop.1 schedX_tendsto_atTop ((schedNewBumps k).sup' h id + 1)))
  else 0

private noncomputable def bumpRadius (k : ℕ) : ℝ := by
  classical
  exact if h : (schedNewBumps k).Nonempty then
    let P := schedNewBumps k ×ˢ Finset.range (bumpCutoff k + 1)
    have hP : P.Nonempty := h.product ⟨0, Finset.mem_range.2 (Nat.succ_pos _)⟩
    min (1 / 2) ((P.inf' hP (fun p ↦ |schedX p.2 - p.1|)) / 2)
  else 1 / 2

private lemma bumpRadius_pos_and_le (k : ℕ) : 0 < bumpRadius k ∧ bumpRadius k ≤ 1 / 2 := by
  classical
  dsimp only [bumpRadius]
  split_ifs with h
  · refine ⟨lt_min (by norm_num) (half_pos ?_), min_le_left _ _⟩
    rw [Finset.lt_inf'_iff]
    rintro ⟨t, n⟩ htn
    rw [Finset.mem_product] at htn
    exact abs_pos.2 (sub_ne_zero.2 (schedX_ne_mem_schedNewBumps n k htn.1))
  · constructor <;> norm_num

private lemma bumpRadius_lt_dist (k n : ℕ) {t : ℝ} (ht : t ∈ schedNewBumps k) :
    bumpRadius k < |schedX n - t| := by
  classical
  have hne : (schedNewBumps k).Nonempty := ⟨t, ht⟩
  dsimp only [bumpRadius]
  rw [dite_eq_left hne]
  by_cases hn : n < bumpCutoff k + 1
  · let P := schedNewBumps k ×ˢ Finset.range (bumpCutoff k + 1)
    have hP : P.Nonempty := hne.product ⟨0, Finset.mem_range.2 (Nat.succ_pos _)⟩
    have hmem : (t, n) ∈ P := Finset.mem_product.2 ⟨ht, Finset.mem_range.2 hn⟩
    have hinf_pos : 0 < P.inf' hP (fun p ↦ |schedX p.2 - p.1|) := by
      rw [Finset.lt_inf'_iff]
      rintro ⟨s, m⟩ hsm
      rw [Finset.mem_product] at hsm
      exact abs_pos.2 (sub_ne_zero.2 (schedX_ne_mem_schedNewBumps m k hsm.1))
    have hle : P.inf' hP (fun p ↦ |schedX p.2 - p.1|) ≤ |schedX n - t| :=
      Finset.inf'_le (fun p : ℝ × ℕ ↦ |schedX p.2 - p.1|) hmem
    exact (min_le_right _ _).trans_lt ((half_lt_self hinf_pos).trans_le hle)
  · push Not at hn
    have hcut_spec : (schedNewBumps k).sup' hne id + 1 ≤ schedX n := by
      have hex := eventually_atTop.1
        (tendsto_atTop.1 schedX_tendsto_atTop ((schedNewBumps k).sup' hne id + 1))
      have hspec := Nat.find_spec hex
      have heq : bumpCutoff k = Nat.find hex := by
        dsimp only [bumpCutoff]; rw [dite_eq_left hne]
      exact hspec n (heq ▸ by omega)
    have ht_le : t ≤ (schedNewBumps k).sup' hne id := Finset.le_sup' id ht
    have h1 : (1 : ℝ) ≤ |schedX n - t| :=
      (by linarith : (1 : ℝ) ≤ schedX n - t).trans (le_abs_self _)
    exact (min_le_left _ _).trans_lt (by linarith)

private noncomputable def bumpTerm (k : ℕ) (y : ℝ) : ℝ :=
  ∑ t ∈ schedNewBumps k, 2 * Real.smoothTransition (1 - ((y - t) / bumpRadius k) ^ 2)

private noncomputable def erratum3F (y : ℝ) : ℝ :=
  erratum3F0 y + ∑' k : ℕ, bumpTerm k y

private lemma bumpTerm_nonneg (k : ℕ) (y : ℝ) : 0 ≤ bumpTerm k y :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg zero_le_two (Real.smoothTransition.nonneg _)

private lemma bumpTerm_contDiff (k : ℕ) : ContDiff ℝ 2 (bumpTerm k) := by
  refine ContDiff.sum fun t _ ↦ ?_
  have harg : ContDiff ℝ 2 (fun y : ℝ ↦ 1 - ((y - t) / bumpRadius k) ^ 2) :=
    contDiff_const.sub (((contDiff_id.sub contDiff_const).div_const (bumpRadius k)).pow 2)
  exact contDiff_const.mul (Real.smoothTransition.contDiff.comp harg)

private lemma bumpTerm_eq_zero_of_ball {z R : ℝ} :
    ∃ K : ℕ, ∀ k ≥ K, ∀ y ∈ Metric.ball z R, bumpTerm k y = 0 := by
  obtain ⟨K, hK⟩ := eventually_atTop.1 (tendsto_atTop.1 schedX_tendsto_atTop (z + R + 1))
  refine ⟨K, fun k hk y hy ↦ ?_⟩
  refine Finset.sum_eq_zero fun t ht ↦ ?_
  have hy_lt : y < z + R := by
    have hdist : |y - z| < R := by simpa [Metric.mem_ball, Real.dist_eq] using hy
    linarith [(abs_lt.1 hdist).2]
  have hxk_lt : schedX k < t := (schedX_lt_succ k).trans (schedX_succ_lt_mem_schedNewBumps ht)
  have hxk_ge : z + R + 1 ≤ schedX k := hK k hk
  have hr_pos := (bumpRadius_pos_and_le k).1
  have hr_le := (bumpRadius_pos_and_le k).2
  have hgt1 : (1 : ℝ) < (t - y) / bumpRadius k :=
    (one_lt_div hr_pos).2 (by linarith)
  have hsq : (1 : ℝ) < ((y - t) / bumpRadius k) ^ 2 := by
    have hneg : ((y - t) / bumpRadius k) ^ 2 = ((t - y) / bumpRadius k) ^ 2 := by ring
    rw [hneg]
    nlinarith
  rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]

private lemma bumpTerm_summable (y : ℝ) : Summable (fun k : ℕ ↦ bumpTerm k y) := by
  obtain ⟨K, hK⟩ := bumpTerm_eq_zero_of_ball (z := y) (R := 1)
  refine summable_of_ne_finset_zero (s := Finset.range K) fun k hk ↦ ?_
  rw [Finset.mem_range, not_lt] at hk
  exact hK k hk y (Metric.mem_ball_self zero_lt_one)

private lemma erratum3F_contDiff : ContDiff ℝ 2 erratum3F := by
  rw [contDiff_iff_contDiffAt]
  intro y0
  obtain ⟨K, hK⟩ := bumpTerm_eq_zero_of_ball (z := y0) (R := 1)
  have hev : erratum3F =ᶠ[𝓝 y0] fun y : ℝ ↦ erratum3F0 y + ∑ k ∈ Finset.range K, bumpTerm k y := by
    filter_upwards [Metric.ball_mem_nhds y0 zero_lt_one] with y hy
    dsimp only [erratum3F]
    congr 1
    exact tsum_eq_sum fun k hk ↦ hK k (not_lt.1 (Finset.mem_range.not.1 hk)) y hy
  have hs : ContDiff ℝ 2 (fun y : ℝ ↦ erratum3F0 y + ∑ k ∈ Finset.range K, bumpTerm k y) :=
    erratum3F0_contDiff.add (ContDiff.sum fun k _ ↦ bumpTerm_contDiff k)
  exact hs.contDiffAt.congr_of_eventuallyEq hev

private lemma erratum3F_gt_third (y : ℝ) : 1 / 3 < erratum3F y := by
  have hts : 0 ≤ ∑' k : ℕ, bumpTerm k y := tsum_nonneg fun k ↦ bumpTerm_nonneg k y
  dsimp only [erratum3F]
  linarith [erratum3F0_gt_third y]

private lemma erratum3F_at_bump_gt {k : ℕ} {t : ℝ} (ht : t ∈ schedNewBumps k) :
    7 / 3 < erratum3F t := by
  have hterm : 2 ≤ bumpTerm k t := by
    have hsingle := Finset.single_le_sum (fun s _ ↦
      mul_nonneg zero_le_two (Real.smoothTransition.nonneg (1 - ((t - s) / bumpRadius k) ^ 2))) ht
    dsimp only [bumpTerm]
    simpa [sub_self, zero_div, zero_pow two_ne_zero, Real.smoothTransition.one] using hsingle
  have hts : bumpTerm k t ≤ ∑' m : ℕ, bumpTerm m t :=
    (bumpTerm_summable t).le_tsum k fun m _ ↦ bumpTerm_nonneg m t
  dsimp only [erratum3F]
  linarith [erratum3F0_gt_third t]

private lemma erratum3F_eq_eventually_at_schedX (n : ℕ) :
    erratum3F =ᶠ[𝓝 (schedX n)] erratum3F0 := by
  classical
  obtain ⟨K, hK⟩ := bumpTerm_eq_zero_of_ball (z := schedX n) (R := 1)
  let pairs : Finset (ℕ × ℝ) := (Finset.range K).biUnion fun k ↦ (schedNewBumps k).map
    ⟨fun t ↦ (k, t), fun t₁ t₂ h ↦ (Prod.ext_iff.1 h).2⟩
  let δ : ℝ := if h : pairs.Nonempty then
    min 1 (pairs.inf' h (fun p ↦ |schedX n - p.2| - bumpRadius p.1)) else 1
  have hδ : 0 < δ := by
    dsimp only [δ]
    split_ifs with h
    · refine lt_min zero_lt_one ?_
      rw [Finset.lt_inf'_iff]
      rintro ⟨k₁, t₁⟩ hkt
      obtain ⟨k', _, hmem⟩ := Finset.mem_biUnion.1 hkt
      obtain ⟨t', ht', heq⟩ := Finset.mem_map.1 hmem
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 heq
      exact sub_pos.2 (bumpRadius_lt_dist k' n ht')
    · exact zero_lt_one
  filter_upwards [Metric.ball_mem_nhds (schedX n) hδ] with y hy
  have hy1 : y ∈ Metric.ball (schedX n) 1 :=
    Metric.ball_subset_ball (by
      dsimp only [δ]; split_ifs
      · exact min_le_left _ _
      · exact le_rfl) hy
  have hzero : ∀ k : ℕ, bumpTerm k y = 0 := fun k ↦ by
    by_cases hk : k < K
    · refine Finset.sum_eq_zero fun t ht ↦ ?_
      have hp_mem : (k, t) ∈ pairs :=
        Finset.mem_biUnion.2 ⟨k, Finset.mem_range.2 hk, Finset.mem_map.2 ⟨t, ht, rfl⟩⟩
      have hne_p : pairs.Nonempty := ⟨(k, t), hp_mem⟩
      have hδ_le : δ ≤ |schedX n - t| - bumpRadius k := by
        dsimp only [δ]
        rw [dite_eq_left hne_p]
        exact (min_le_right _ _).trans (Finset.inf'_le _ hp_mem)
      have hdist : |y - schedX n| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hy
      have htri : |schedX n - t| ≤ |y - schedX n| + |y - t| := by
        have := abs_sub_le (schedX n) y t
        rw [abs_sub_comm y (schedX n)]
        exact this
      have hr_lt : bumpRadius k < |y - t| := by linarith
      have hr_pos := (bumpRadius_pos_and_le k).1
      have hgt1 : (1 : ℝ) < |y - t| / bumpRadius k := (one_lt_div hr_pos).2 hr_lt
      have hsq : (1 : ℝ) < ((y - t) / bumpRadius k) ^ 2 := by
        have heq : ((y - t) / bumpRadius k) ^ 2 = (|y - t| / bumpRadius k) ^ 2 := by
          rw [div_pow, ← sq_abs (y - t), ← div_pow]
        rw [heq]
        nlinarith
      rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]
    · exact hK k (not_lt.1 hk) y hy1
  simp [erratum3F, hzero]

private lemma erratum3F_at_schedX (n : ℕ) :
    erratum3F (schedX n) = erratum3F0 (schedX n) ∧
      gradient erratum3F (schedX n) = erratum3DF0 (schedX n) := by
  have hev := erratum3F_eq_eventually_at_schedX n
  refine ⟨hev.eq_of_nhds, ?_⟩
  have hd : HasDerivAt erratum3F (erratum3DF0 (schedX n)) (schedX n) :=
    (erratum3F0_hasDerivAt (schedX n)).congr_of_eventuallyEq hev
  exact hd.hasGradientAt.gradient

private lemma mem_highOrderProxOp_zero_iff {γ : ℝ} (hγ : 0 < γ) (y z : ℝ) :
    z ∈ VariationalAnalysis.highOrderProxOp (0 : ℝ → EReal) 2 γ y ↔ z = y := by
  refine ⟨fun hz ↦ ?_, ?_⟩
  · have hmin := isMinOn_univ_iff.1
      (VariationalAnalysis.isMinOn_highOrderProxObj_of_mem_highOrderProxOp hz) y
    simp only [VariationalAnalysis.highOrderProxObj_apply, Pi.zero_apply, sub_self, norm_zero,
      Real.rpow_two, zero_pow two_ne_zero, zero_div, EReal.coe_zero, add_zero, zero_add] at hmin
    rw [← EReal.coe_zero, EReal.coe_le_coe_iff] at hmin
    have hdiv : ‖y - z‖ ^ 2 / (2 * γ) = 0 :=
      le_antisymm hmin (div_nonneg (sq_nonneg _) (by positivity))
    have hsq : ‖y - z‖ ^ 2 = 0 := (div_eq_zero_iff.1 hdiv).resolve_right (by positivity)
    exact (sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hsq))).symm
  · rintro rfl
    refine VariationalAnalysis.mem_highOrderProxOp_of_isMinOn ?_ ?_ (isMinOn_univ_iff.2 fun w ↦ ?_)
    · simp [VariationalAnalysis.highOrderProxObj_apply]
    · simp [VariationalAnalysis.highOrderProxObj_apply]
    · simp only [VariationalAnalysis.highOrderProxObj_apply, Pi.zero_apply, sub_self, norm_zero,
        Real.rpow_two, zero_pow two_ne_zero, zero_div, EReal.coe_zero, add_zero, zero_add]
      rw [← EReal.coe_zero, EReal.coe_le_coe_iff]
      exact div_nonneg (sq_nonneg _) (by positivity)

private noncomputable def schedStep (k : ℕ) :
    NMPGBacktrackAccept erratum3Params erratum3F (0 : ℝ → EReal)
      (schedX k) (erratum3F (schedX k)) :=
  let γSeq : ℕ → ℝ := nmpgBacktrackGamma (schedGamma0 k) (fun _ ↦ 1 / 2)
  let xTrial : ℕ → ℝ := fun j ↦ schedX k - γSeq j * erratum3DF0 (schedX k)
  have hγSeq_pos : ∀ j : ℕ, 0 < γSeq j := fun j ↦
    nmpgBacktrackGamma_pos (erratum3Params.γMin_pos.trans_le (schedGamma0_mem_Icc k).1)
      (fun _ ↦ by norm_num) j
  have hγSeq_le : ∀ j : ℕ, γSeq j ≤ 1 / 2 := fun j ↦
    (nmpgBacktrackGamma_le_init (erratum3Params.γMin_pos.trans_le (schedGamma0_mem_Icc k).1).le
      (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) j).trans (schedGamma0_mem_Icc k).2
  { backtrackCount := schedBacktrackCount k
    γ0 := schedGamma0 k
    γ0_ge := (schedGamma0_mem_Icc k).1
    γ0_le := (schedGamma0_mem_Icc k).2
    αTrial := fun _ ↦ 1 / 2
    αTrial_ge := fun _ ↦ by norm_num [erratum3Params]
    αTrial_le := fun _ ↦ by norm_num [erratum3Params]
    βTrial := fun _ ↦ 1 / 2
    βTrial_ge := fun _ ↦ by norm_num [erratum3Params]
    βTrial_le := fun _ ↦ by norm_num [erratum3Params]
    xTrial := xTrial
    xTrial_mem := fun j _ ↦ by
      rw [mem_highOrderProxOp_zero_iff (hγSeq_pos j), (erratum3F_at_schedX k).2]
      rfl
    ls_rejected := fun j hj ↦ by
      classical
      have htrig : schedTrig k := by
        by_contra hnt
        have hm0 : schedBacktrackCount k = 0 := by
          dsimp only [schedBacktrackCount]
          exact ite_eq_right hnt
        omega
      have hj_lt : j < schedB k := by
        have hmm : schedBacktrackCount k = schedB k := by
          dsimp only [schedBacktrackCount]
          exact ite_eq_left htrig
        linarith
      have hpow : γSeq j = (1 / 2 : ℝ) ^ (j + 1) := by
        dsimp only [γSeq, schedGamma0]
        rw [ite_eq_left htrig]
        exact nmpgBacktrackGamma_half j
      have ht_mem : xTrial j ∈ schedNewBumps k := by
        dsimp only [schedNewBumps, xTrial]
        rw [ite_eq_left htrig, hpow]
        exact Finset.mem_image.2 ⟨j, Finset.mem_range.2 hj_lt, rfl⟩
      have hft : 7 / 3 < erratum3F (xTrial j) := erratum3F_at_bump_gt ht_mem
      have hfx : erratum3F (schedX k) ≤ 1 := by
        rw [(erratum3F_at_schedX k).1]
        exact erratum3F0_le_one _
      have hδ : 0 ≤ nmpgDelta (1 / 2) (γSeq j) (schedX k) (xTrial j) :=
        nmpgDelta_nonneg (by norm_num) (hγSeq_pos j) _ _
      rw [TauCeti.compositeObj_zero_right]
      linarith
    ls_accepted := by
      have hnext : schedX k - γSeq (schedBacktrackCount k) * erratum3DF0 (schedX k) =
          schedX (k + 1) := (sched_step_eq k).symm
      rw [TauCeti.compositeObj_zero_right]
      change erratum3F (xTrial (schedBacktrackCount k)) ≤
        erratum3F (schedX k) - nmpgDelta (1 / 2) (γSeq (schedBacktrackCount k))
          (schedX k) (xTrial (schedBacktrackCount k))
      have hxt : xTrial (schedBacktrackCount k) = schedX (k + 1) := hnext
      rw [hxt, (erratum3F_at_schedX (k + 1)).1, (erratum3F_at_schedX k).1]
      have hdesc := erratum3F0_descent_step (x := schedX k)
        (hγSeq_pos (schedBacktrackCount k)) (hγSeq_le (schedBacktrackCount k))
      dsimp only at hdesc
      rwa [hnext] at hdesc
    p := 1
    p_ge := by norm_num [erratum3Params]
    p_le := by norm_num [erratum3Params] }

private lemma schedStep_xNext (k : ℕ) : (schedStep k).xNext = schedX (k + 1) := by
  change schedX k - nmpgBacktrackGamma (schedGamma0 k) (fun _ ↦ 1 / 2)
    (schedBacktrackCount k) * erratum3DF0 (schedX k) = schedX (k + 1)
  exact (sched_step_eq k).symm

private lemma schedStep_ΦNext (k : ℕ) : (schedStep k).ΦNext = erratum3F (schedX (k + 1)) := by
  change (1 - (1 : ℝ)) * erratum3F (schedX k) +
    (1 : ℝ) * TauCeti.compositeObj erratum3F (0 : ℝ → EReal) (schedStep k).xNext =
      erratum3F (schedX (k + 1))
  rw [schedStep_xNext k, TauCeti.compositeObj_zero_right]
  ring

private noncomputable def erratum3Trace : NMPGTrace erratum3Params erratum3F (0 : ℝ → EReal) 1 :=
  { x := schedX
    Φ := fun k ↦ erratum3F (schedX k)
    step := schedStep
    x0_mem := EReal.coe_ne_top 0
    x_zero := rfl
    Φ_zero := by rw [TauCeti.compositeObj_zero_right]; rfl
    x_succ := fun k ↦ (schedStep_xNext k).symm
    Φ_succ := fun k ↦ (schedStep_ΦNext k).symm }

/-- **Erratum 3 counterexample (`NmLocalConvergence.tex`,
`thm:localLipschitzAccumulationCompactBoundedGamma` and
`thm:localLipschitzAccumulationCompactSublinearRate`)**: under all standing assumptions
`(A1)-(A3)`, `ContDiff ℝ 1 f`, `LocallyLipschitz (gradient f)`, `g = 0` (`threshold = ⊤`), and
`x0 ∈ effDom g`, if the accumulation point set `ω` is bounded and compact solely because `ω = ∅`,
the accepted stepsizes `trace.γ` need not be bounded away from zero. -/
theorem erratum_compact_accumulation_without_nonempty_counterexample :
    ∃ (params : NMPGParams) (f : ℝ → ℝ) (g : ℝ → EReal) (x0 : ℝ),
      g = 0 ∧
      ContDiff ℝ 1 f ∧
      LocallyLipschitz (gradient f) ∧
      VariationalAnalysis.IsProperPotential g ∧
      LowerSemicontinuous g ∧
      VariationalAnalysis.IsHighOrderProxBounded g 2 ∧
      VariationalAnalysis.highOrderProxThreshold g 2 = ⊤ ∧
      (⊥ : EReal) < ⨅ x : ℝ, TauCeti.erealCompositeObj f g x ∧
      x0 ∈ effDom g ∧
      ∃ trace : NMPGTrace params f g x0,
        {xStar : ℝ | MapClusterPt xStar atTop trace.x} = ∅ ∧
        Bornology.IsBounded {xStar : ℝ | MapClusterPt xStar atTop trace.x} ∧
        IsCompact {xStar : ℝ | MapClusterPt xStar atTop trace.x} ∧
        ¬ ∃ γBar > (0 : ℝ), ∀ k : ℕ, γBar ≤ trace.γ k := by
  have hf_c1 : ContDiff ℝ 1 erratum3F := erratum3F_contDiff.of_le one_le_two
  have hf_lip : LocallyLipschitz (gradient erratum3F) :=
    (erratum3F_contDiff.gradient_right (m := 1) (by norm_num)).locallyLipschitz
  have hg_prop : VariationalAnalysis.IsProperPotential (0 : ℝ → EReal) :=
    ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩
  have hg_lsc : LowerSemicontinuous (0 : ℝ → EReal) := lowerSemicontinuous_const
  have hg_thresh : VariationalAnalysis.highOrderProxThreshold (0 : ℝ → EReal) 2 = ⊤ :=
    VariationalAnalysis.highOrderProxThreshold_eq_top_of_bddBelow two_pos fun _ ↦ le_rfl
  have hg_prox : VariationalAnalysis.IsHighOrderProxBounded (0 : ℝ → EReal) 2 :=
    VariationalAnalysis.isHighOrderProxBounded_iff_pos_threshold.2
      (hg_thresh ▸ ENNReal.zero_lt_top)
  have hω_empty : {xStar : ℝ | MapClusterPt xStar atTop erratum3Trace.x} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun xStar hxStar ↦ ?_
    rw [Set.mem_ofPred_eq, mapClusterPt_iff_frequently] at hxStar
    have hfreq := hxStar (Set.Iio (xStar + 1)) (Iio_mem_nhds (by linarith))
    have hev : ∀ᶠ k in atTop, xStar + 1 ≤ erratum3Trace.x k :=
      tendsto_atTop.1 schedX_tendsto_atTop (xStar + 1)
    obtain ⟨k, hlt, hge⟩ := (hfreq.and_eventually hev).exists
    rw [Set.mem_Iio] at hlt
    change xStar + 1 ≤ schedX k at hge
    change schedX k < xStar + 1 at hlt
    linarith
  refine ⟨erratum3Params, erratum3F, 0, 1, rfl, hf_c1, hf_lip, hg_prop, hg_lsc, hg_prox,
    hg_thresh, ?_, EReal.coe_ne_top 0, erratum3Trace, hω_empty,
    hω_empty ▸ Bornology.isBounded_empty, hω_empty ▸ isCompact_empty, ?_⟩
  · refine (EReal.bot_lt_coe (1 / 3)).trans_le (le_iInf fun x ↦ ?_)
    rw [TauCeti.erealCompositeObj_zero_right, EReal.coe_le_coe_iff]
    exact (erratum3F_gt_third x).le
  · rintro ⟨γBar, hγBar, hle⟩
    obtain ⟨b, hb⟩ := exists_pow_lt_of_lt_one hγBar (by norm_num : (1 / 2 : ℝ) < 1)
    obtain ⟨k, htrig, hk_b⟩ := schedB_unbounded b
    have hγ_eq : erratum3Trace.γ (k + 1) = (1 / 2 : ℝ) ^ (schedB k + 1) := by
      classical
      change nmpgBacktrackGamma (schedGamma0 k) (fun _ ↦ 1 / 2) (schedBacktrackCount k) = _
      dsimp only [schedGamma0, schedBacktrackCount]
      rw [ite_eq_left htrig, ite_eq_left htrig]
      exact nmpgBacktrackGamma_half (schedB k)
    have hpow_le : (1 / 2 : ℝ) ^ (schedB k + 1) ≤ (1 / 2 : ℝ) ^ b :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    linarith [hle (k + 1)]

end Erratum3

end Papers.arxiv_2211_04827
end

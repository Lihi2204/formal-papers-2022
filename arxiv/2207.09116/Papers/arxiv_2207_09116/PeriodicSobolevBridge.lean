module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huimin Yu, Xiaomin Zhang, Jiawei Sun,
   "Time-periodic solution to nonhomogeneous isentropic compressible Euler equations with
   time-periodic boundary conditions", arXiv:2207.09116, https://arxiv.org/abs/2207.09116.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.Sobolev.IntervalEmbedding
public import PaperLib.Analysis.Sobolev.OneDimensionalHigher
public import Papers.arxiv_2207_09116.CornerCompatibility
public import Papers.arxiv_2207_09116.PeriodicEnergyNorms
public import TauCeti.Analysis.Sobolev.Wkp.Restriction

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.Analysis.Fourier.FourierCoeffOn
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Sobolev.W1p.Interval.AbsolutelyContinuous
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Isometry Bridge Between `CircleSobolev 1/2 ℂ` and Interval `TauCeti.W1p` / `Wkp`

Isometric identification between `TauCeti.CircleSobolev 1 ℂ` / `CircleSobolev 2 ℂ` and
`TauCeti.W1p` / `TauCeti.Wkp` on period intervals `(c, c + P)` and subintervals `(a, b)` of length
`b - a ≤ P`, together with the smooth Fourier truncation lift `projN3` and the exact integral
formula for `periodicH2EnergySq` on $C^2$ periodic functions (`arXiv:2207.09116v1`).

## Main declarations

- `Papers.arxiv_2207_09116.projN3`, `Papers.arxiv_2207_09116.realToContinuousMap_projN3`,
  `Papers.arxiv_2207_09116.contDiff_two_of_three`: $H^3$ Fourier truncation lift and $C^2$
  differentiation identities.
- `Papers.arxiv_2207_09116.circleToW1pL`, `Papers.arxiv_2207_09116.circleToWkp2L`,
  `Papers.arxiv_2207_09116.periodicH2EnergySq_eq_integral`,
  `Papers.arxiv_2207_09116.wkp2_rep_and_grad_ae`,
  `Papers.arxiv_2207_09116.wkp2_to_circleSobolevTwo`: forward and backward Sobolev isometries
  between `CircleSobolev 1/2 ℂ` and `TauCeti.W1p`/`Wkp` on `(c, c + P)`.
- `Papers.arxiv_2207_09116.circleToWkp2OnL`, `Papers.arxiv_2207_09116.circleToW1pOnL`:
  continuous linear restrictions to subintervals `(a, b)` with `b - a ≤ P`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2207_09116

open Complex Filter MeasureTheory Set TauCeti
open scoped ContDiff Real Topology

/-! ### Isometry Bridge Between `CircleSobolev 1/2 ℂ` and `TauCeti.W1p`/`Wkp` on `(c, c + P)` -/

section SobolevIsometryBridge

private theorem circleIntegral_norm_sq_eq (P : ℝ) [hP : Fact (0 < P)] (c : ℝ)
    (F : C(AddCircle P, ℂ)) :
    ∫ t in c..c + P, ‖F (t : AddCircle P)‖ ^ 2 =
      P * ‖CircleSobolev.ofContinuousMap P F‖ ^ 2 := by
  have htoLp : CircleSobolev.toLpₗᵢ P (CircleSobolev.ofContinuousMap P F) =
      ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ F :=
    (CircleSobolev.toLpₗᵢ P).symm.injective (CircleSobolev.ext (funext fun n ↦ by
      rw [LinearIsometryEquiv.symm_apply_apply, CircleSobolev.coeff_toLpₗᵢ_symm,
        CircleSobolev.coeff_ofContinuousMap, fourierCoeff_toLp]))
  have hcoe := ContinuousMap.coeFn_toLp (p := 2) (μ := AddCircle.haarAddCircle) (𝕜 := ℂ) F
  have hL2 : ‖CircleSobolev.ofContinuousMap P F‖ ^ 2 =
      ∫ x : AddCircle P, ‖F x‖ ^ 2 ∂AddCircle.haarAddCircle := by
    rw [← (CircleSobolev.toLpₗᵢ P).norm_map, htoLp, ← Lp.integral_norm_sq_eq_norm_sq]
    exact integral_congr_ae (by filter_upwards [hcoe] with x hx; rw [hx])
  rw [hL2, AddCircle.integral_haarAddCircle, ← AddCircle.intervalIntegral_preimage P c,
    smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hP.out.ne', one_mul]

private theorem integral_re_sq_le (P : ℝ) [hP : Fact (0 < P)] (c : ℝ) {s : ℝ} (hs : 1 / 2 < s)
    (a : CircleSobolev s ℂ) :
    (∫ t in c..c + P, realToContinuousMap P hs a t ^ 2 ≤
        P * ‖CircleSobolev.inclusion (by linarith : (0 : ℝ) ≤ s) a‖ ^ 2) ∧
      (IsRealValued a → ∫ t in c..c + P, realToContinuousMap P hs a t ^ 2 =
        P * ‖CircleSobolev.inclusion (by linarith : (0 : ℝ) ≤ s) a‖ ^ 2) := by
  let F := CircleSobolev.toContinuousMap P hs a
  have heq := circleIntegral_norm_sq_eq P c F
  rw [CircleSobolev.ofContinuousMap_toContinuousMap P hs a] at heq
  have hcont : Continuous fun t : ℝ ↦ F (t : AddCircle P) :=
    F.continuous.comp (AddCircle.continuous_mk' P)
  refine ⟨?_, fun ha ↦ ?_⟩
  · rw [← heq]
    refine intervalIntegral.integral_mono_on (le_add_of_nonneg_right hP.out.le)
      (((Complex.continuous_re.comp hcont).pow 2).intervalIntegrable c (c + P))
      ((hcont.norm.pow 2).intervalIntegrable c (c + P)) fun t _ ↦ ?_
    simpa [realToContinuousMap_def, F, sq_abs] using
      pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm (F (t : AddCircle P))) 2
  · rw [← heq]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [show F (t : AddCircle P) = (realToContinuousMap P hs a t : ℂ) from
      toContinuousMap_eq_ofReal_realToContinuousMap P hs ha t,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Lift of the mode-`N` Fourier truncation `projN` into `CircleSobolev 3 ℂ`. -/
def projN3 {s : ℝ} (N : ℕ) (a : CircleSobolev s ℂ) : CircleSobolev 3 ℂ :=
  ⟨fun n ↦ if |n| ≤ (N : ℤ) then a.coeff n else 0,
    (CircleSobolev.memℓp_weight_smul_iff _).2 <|
      summable_of_ne_finset_zero (s := Finset.Icc (-(N : ℤ)) N) fun n hn ↦ by
        have hnot : ¬ |n| ≤ (N : ℤ) := fun h ↦ hn (Finset.mem_Icc.mpr (abs_le.mp h))
        simp [hnot]⟩

theorem realToContinuousMap_projN3 (P : ℝ) [Fact (0 < P)] {s : ℝ} (hs : 1 / 2 < s)
    (N : ℕ) (a : CircleSobolev s ℂ) :
    realToContinuousMap P hs (projN s N a) =
      realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 3) (projN3 N a) := funext fun t ↦ by
  have h1 := (CircleSobolev.hasSum_toContinuousMap P hs (projN s N a)).mapL
    (ContinuousMap.evalCLM ℂ (t : AddCircle P))
  have h2 := (CircleSobolev.hasSum_toContinuousMap P (by norm_num) (projN3 N a)).mapL
    (ContinuousMap.evalCLM ℂ (t : AddCircle P))
  rw [realToContinuousMap_def, realToContinuousMap_def]
  exact congrArg Complex.re (h1.unique (h2.congr_fun fun n ↦ by simp only [projN3, coeff_projN]))

/-- Every `CircleSobolev 3 ℂ` element yields a $C^2$ real function whose first and second classical
derivatives match `CircleSobolev.derivative`. -/
theorem contDiff_two_of_three (P : ℝ) [Fact (0 < P)] (p : CircleSobolev 3 ℂ) :
    ContDiff ℝ 2 (realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 3) p) ∧
      deriv (realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 3) p) =
        realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 2)
          (CircleSobolev.derivative P (s := 2) (by norm_num) p) ∧
      iteratedDeriv 2 (realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 3) p) =
        realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 1)
          (CircleSobolev.derivative P (s := 1) (by norm_num)
            (CircleSobolev.derivative P (s := 2) (by norm_num) p)) := by
  have hd1 : deriv (realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 3) p) =
      realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 2)
        (CircleSobolev.derivative P (s := 2) (by norm_num) p) := funext fun t ↦
    (hasDerivAt_realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 2)
      (by norm_num : (2 : ℝ) + 1 ≤ 3) p t).deriv
  have hcd : ContDiff ℝ 2 (realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 3) p) := by
    rw [show (2 : ℕ∞ω) = (1 : ℕ) + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun t ↦ (hasDerivAt_realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 2)
        (by norm_num : (2 : ℝ) + 1 ≤ 3) p t).differentiableAt, by simp, ?_⟩
    rw [hd1]; exact contDiff_one_realToContinuousMap P _
  refine ⟨hcd, hd1, funext fun t ↦ ?_⟩
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
  exact (hasDerivAt_realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 1)
    (by norm_num : (1 : ℝ) + 1 ≤ 2) _ t).deriv

private theorem integral_three_energy_bounds (P : ℝ) [Fact (0 < P)] (c : ℝ)
    (p : CircleSobolev 3 ℂ) :
    let f := realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 3) p
    (∫ t in c..c + P, (f t ^ 2 + deriv f t ^ 2) ≤
        periodicH1EnergySq P (CircleSobolev.inclusion (by norm_num) p) ∧
      (IsRealValued p → ∫ t in c..c + P, (f t ^ 2 + deriv f t ^ 2) =
        periodicH1EnergySq P (CircleSobolev.inclusion (by norm_num) p))) ∧
    (∫ t in c..c + P, (f t ^ 2 + deriv f t ^ 2 + iteratedDeriv 2 f t ^ 2) ≤
        periodicH2EnergySq P (CircleSobolev.inclusion (by norm_num) p) ∧
      (IsRealValued p → ∫ t in c..c + P, (f t ^ 2 + deriv f t ^ 2 + iteratedDeriv 2 f t ^ 2) =
        periodicH2EnergySq P (CircleSobolev.inclusion (by norm_num) p))) := by
  dsimp only
  let f := realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 3) p
  obtain ⟨hcd, hd1, hd2⟩ := contDiff_two_of_three P p
  have hI0 := integral_re_sq_le P c (by norm_num : (1 : ℝ) / 2 < 3) p
  have hI1 := integral_re_sq_le P c (by norm_num : (1 : ℝ) / 2 < 2)
    (CircleSobolev.derivative P (s := 2) (by norm_num) p)
  have hI2 := integral_re_sq_le P c (by norm_num : (1 : ℝ) / 2 < 1)
    (CircleSobolev.derivative P (s := 1) (by norm_num)
      (CircleSobolev.derivative P (s := 2) (by norm_num) p))
  have hi0 : IntervalIntegrable (fun t ↦ f t ^ 2) volume c (c + P) :=
    (hcd.continuous.pow 2).intervalIntegrable (μ := volume) c (c + P)
  have hi1 : IntervalIntegrable (fun t ↦ deriv f t ^ 2) volume c (c + P) :=
    ((hcd.continuous_deriv one_le_two).pow 2).intervalIntegrable (μ := volume) c (c + P)
  have hi2 : IntervalIntegrable (fun t ↦ iteratedDeriv 2 f t ^ 2) volume c (c + P) :=
    ((hcd.continuous_iteratedDeriv 2 le_rfl).pow 2).intervalIntegrable (μ := volume) c (c + P)
  constructor
  · rw [intervalIntegral.integral_add hi0 hi1, hd1, periodicH1EnergySq_def, mul_add,
      show CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
          (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 3) p) =
        CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 3) p from CircleSobolev.ext (by simp),
      show CircleSobolev.derivative P (s := 0) (by norm_num)
          (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 3) p) =
        CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2)
          (CircleSobolev.derivative P (s := 2) (by norm_num) p) from
        CircleSobolev.ext (funext fun _ ↦ by simp)]
    exact ⟨add_le_add hI0.1 hI1.1,
      fun hp ↦ by rw [hI0.2 hp, hI1.2 (isRealValued_derivative P (s := 2) (by norm_num) hp)]⟩
  · rw [intervalIntegral.integral_add (hi0.add hi1) hi2, intervalIntegral.integral_add hi0 hi1,
      hd1, hd2, periodicH2EnergySq_def, mul_add, mul_add,
      show CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2)
          (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 3) p) =
        CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 3) p from CircleSobolev.ext (by simp),
      show CircleSobolev.derivative P (s := 0) (by norm_num)
          (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2)
            (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 3) p)) =
        CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2)
          (CircleSobolev.derivative P (s := 2) (by norm_num) p) from
        CircleSobolev.ext (funext fun _ ↦ by simp),
      show CircleSobolev.derivative P (s := 0) (by norm_num)
          (CircleSobolev.derivative P (s := 1) (by norm_num)
            (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 3) p)) =
        CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
          (CircleSobolev.derivative P (s := 1) (by norm_num)
            (CircleSobolev.derivative P (s := 2) (by norm_num) p)) from
        CircleSobolev.ext (funext fun _ ↦ by simp)]
    refine ⟨add_le_add (add_le_add hI0.1 hI1.1) hI2.1, fun hp ↦ ?_⟩
    have hr1 := isRealValued_derivative P (s := 2) (by norm_num) hp
    rw [hI0.2 hp, hI1.2 hr1, hI2.2 (isRealValued_derivative P (s := 1) (by norm_num) hr1)]

private theorem projN_max_sub {s : ℝ} (M N : ℕ) (a : CircleSobolev s ℂ) :
    projN s (max M N) (projN s M a - projN s N a) = projN s M a - projN s N a := by
  apply CircleSobolev.ext; funext k; simp only [coeff_projN, CircleSobolev.coeff_sub, Pi.sub_apply]
  by_cases hM : |k| ≤ (M : ℤ)
  · simp [hM, hM.trans (by exact_mod_cast le_max_left M N : (M : ℤ) ≤ (max M N : ℤ))]
  · by_cases hN : |k| ≤ (N : ℤ)
    · simp [hM, hN, hN.trans (by exact_mod_cast le_max_right M N : (N : ℤ) ≤ (max M N : ℤ))]
    · simp [hM, hN]

private theorem cauchySeq_of_projN_norm_sq_le {E : Type*} [NormedAddCommGroup E] {s C : ℝ}
    (hC : 0 < C) (a : CircleSobolev s ℂ) {u : ℕ → E}
    (hdiff : ∀ M N, ‖u M - u N‖ ^ 2 ≤ C * ‖projN s M a - projN s N a‖ ^ 2) : CauchySeq u := by
  have hCp : CauchySeq (fun N ↦ projN s N a) := (tendsto_projN s a).cauchySeq
  rw [Metric.cauchySeq_iff] at hCp ⊢; intro ε hε
  obtain ⟨N₀, hN₀⟩ := hCp (ε / Real.sqrt C) (div_pos hε (Real.sqrt_pos.mpr hC))
  refine ⟨N₀, fun M hM N hN ↦ ?_⟩; rw [dist_eq_norm]
  have hle : ‖u M - u N‖ ≤ Real.sqrt C * ‖projN s M a - projN s N a‖ :=
    (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1
      (by rw [mul_pow, Real.sq_sqrt hC.le]; exact hdiff M N)
  calc ‖u M - u N‖ ≤ Real.sqrt C * ‖projN s M a - projN s N a‖ := hle
    _ < Real.sqrt C * (ε / Real.sqrt C) := mul_lt_mul_of_pos_left
        (by simpa [dist_eq_norm] using hN₀ M hM N hN) (Real.sqrt_pos.mpr hC)
    _ = ε := mul_div_cancel₀ ε (Real.sqrt_pos.mpr hC).ne'

private theorem lp_ae_limit_of_uniform_projN (P : ℝ) [Fact (0 < P)] (c : ℝ) {s : ℝ}
    (hs : 1 / 2 < s) (a : CircleSobolev s ℂ)
    {v : ℕ → Lp ℝ 2 (volume.restrict (intervalOpens c (c + P) : Set ℝ))}
    {vLim : Lp ℝ 2 (volume.restrict (intervalOpens c (c + P) : Set ℝ))}
    (hv_tend : Tendsto v atTop (𝓝 vLim))
    (hv_ae : ∀ N, (v N : ℝ → ℝ) =ᵐ[volume.restrict (Ioo c (c + P))]
      realToContinuousMap P hs (projN s N a)) :
    (vLim : ℝ → ℝ) =ᵐ[volume.restrict (Ioo c (c + P))] realToContinuousMap P hs a := by
  have hmem : MemLp (realToContinuousMap P hs a) 2
      (volume.restrict (intervalOpens c (c + P) : Set ℝ)) :=
    ContinuousOn.memLp_restrict_of_subset_isCompact
      (continuous_realToContinuousMap P hs a).continuousOn isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self 2
  have : IsFiniteMeasure (volume.restrict (intervalOpens c (c + P) : Set ℝ)) :=
    Real.isFiniteMeasure_restrict_Ioo c (c + P)
  have hsub : Tendsto (fun N ↦ v N - hmem.toLp (realToContinuousMap P hs a)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbd : ∀ N, ‖v N - hmem.toLp (realToContinuousMap P hs a)‖ ≤
        (measureUnivNNReal (volume.restrict (intervalOpens c (c + P) : Set ℝ)) : ℝ) ^
          (2 : ENNReal).toReal⁻¹ * (circleEmbedConst s * ‖projN s N a - a‖) := fun N ↦ by
      refine Lp.norm_le_of_ae_bound (by positivity [circleEmbedConst_nonneg s]) ?_
      filter_upwards [Lp.coeFn_sub (v N) (hmem.toLp _), hv_ae N, hmem.coeFn_toLp] with t ht h1 h2
      rw [ht, Pi.sub_apply, h1, h2, ← realToContinuousMap_sub, Real.norm_eq_abs]
      exact abs_realToContinuousMap_le P hs (projN s N a - a) t
    have hlim := ((tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_projN s a)).const_mul
      (circleEmbedConst s)).const_mul
      ((measureUnivNNReal (volume.restrict (intervalOpens c (c + P) : Set ℝ)) : ℝ) ^
        (2 : ENNReal).toReal⁻¹)
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hbd (by simpa using hlim)
  rw [tendsto_nhds_unique hv_tend (by simpa using hsub.add_const (hmem.toLp _))]
  exact hmem.coeFn_toLp

/-- Existence of the interval `TauCeti.W1p` image of `CircleSobolev 1 ℂ` on `(c, c + P)`. -/
theorem exists_circleToW1p (P : ℝ) [hP : Fact (0 < P)] (c : ℝ) (a : CircleSobolev 1 ℂ) :
    ∃ u : TauCeti.W1p volume (intervalOpens c (c + P)) 2,
      TauCeti.W1p.value u =ᵐ[volume.restrict (Ioo c (c + P))]
        realToContinuousMap P (by norm_num) a ∧
      ‖u‖ ^ 2 ≤ periodicH1EnergySq P a ∧
      (IsRealValued a → ‖u‖ ^ 2 = periodicH1EnergySq P a) := by
  have hex (b : CircleSobolev 1 ℂ) (N : ℕ) := exists_wkp_two_of_contDiffOn_Icc
    (lt_add_of_pos_right c hP.out)
    ((realToContinuousMap_projN3 P (by norm_num : (1 : ℝ) / 2 < 1) N b).symm ▸
      (contDiff_two_of_three P (projN3 N b)).1).contDiffOn
  have hnorm_bd : ∀ (b : CircleSobolev 1 ℂ) (N : ℕ)
      (u : TauCeti.W1p volume (intervalOpens c (c + P)) 2),
      W1p.value u =ᵐ[volume.restrict (Ioo c (c + P))]
        realToContinuousMap P (by norm_num) (projN 1 N b) →
      W1p.gradient u =ᵐ[volume.restrict (Ioo c (c + P))]
        deriv (realToContinuousMap P (by norm_num) (projN 1 N b)) →
      ‖u‖ ^ 2 ≤ periodicH1EnergySq P (projN 1 N b) ∧
        (IsRealValued b → ‖u‖ ^ 2 = periodicH1EnergySq P (projN 1 N b)) := fun b N u h0 h1 ↦ by
    let p := projN3 N b; let f := realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 3) p
    have hf_eq := realToContinuousMap_projN3 P (by norm_num : (1 : ℝ) / 2 < 1) N b
    let u' : W1p volume ⟨Ioo c (c + P), isOpen_Ioo⟩ 2 := u
    have hae : (fun t ↦ W1p.value u' t ^ 2 + W1p.gradient u' t ^ 2) =ᵐ[volume.restrict
        (Ioo c (c + P))] fun t ↦ f t ^ 2 + deriv f t ^ 2 := by
      filter_upwards [h0, h1] with t ht0 ht1
      change W1p.value u t ^ 2 + W1p.gradient u t ^ 2 = _; rw [ht0, ht1, hf_eq]
    have hns : ‖u‖ ^ 2 = ∫ t in c..c + P, (f t ^ 2 + deriv f t ^ 2) := by
      change ‖u'‖ ^ 2 = _
      rw [W1p.norm_sq_eq_setIntegral_Ioo u', integral_congr_ae hae,
        ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (le_add_of_nonneg_right hP.out.le)]
    have hinc : CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 3) p = projN 1 N b :=
      CircleSobolev.ext (funext fun n ↦ by simp [p, projN3])
    have hbnd := (integral_three_energy_bounds P c p).1
    rw [hinc] at hbnd; rw [hns]
    refine ⟨hbnd.1, fun hb ↦ hbnd.2 fun n ↦ by
      simp only [p, projN3, abs_neg]; split_ifs <;> first | exact hb n | simp⟩
  let uN (N : ℕ) : TauCeti.W1p volume (intervalOpens c (c + P)) 2 :=
    Wkp.lowerOrder 1 (hex a N).choose
  have hu0 (N : ℕ) : W1p.value (uN N) =ᵐ[volume.restrict (Ioo c (c + P))]
      realToContinuousMap P (by norm_num) (projN 1 N a) := by
    rw [Wkp.value_lowerOrder_one]; exact (hex a N).choose_spec.1
  obtain ⟨_, C, _, hC, hequiv⟩ := exists_periodicH1EnergySq_equiv P
  have hCauchy : CauchySeq uN := cauchySeq_of_projN_norm_sq_le hC a fun M N ↦ by
    let wD := (hex (projN 1 M a - projN 1 N a) (max M N)).choose
    have hwD := (hex (projN 1 M a - projN 1 N a) (max M N)).choose_spec
    have hMN : uN M - uN N = Wkp.lowerOrder 1 wD := by
      apply W1p.ext_value; apply Lp.ext; rw [Wkp.value_lowerOrder_one]
      filter_upwards [W1p.value_sub_ae (uN M) (uN N), hu0 M, hu0 N, hwD.1] with t ht h1 h2 h3
      rw [ht, Pi.sub_apply, h1, h2, h3, projN_max_sub, realToContinuousMap_sub]
    rw [hMN]
    exact (hnorm_bd _ _ _ (by rw [Wkp.value_lowerOrder_one]; exact hwD.1) hwD.2.1).1.trans
      (by rw [projN_max_sub]; exact (hequiv _).2)
  obtain ⟨u, hu_tend⟩ := cauchySeq_tendsto_of_complete hCauchy
  have hlim_en : Tendsto (fun N ↦ periodicH1EnergySq P (projN 1 N a)) atTop
      (𝓝 (periodicH1EnergySq P a)) := by
    have htr := tendsto_projN 1 a
    have h0 := (((CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)).continuous.tendsto _).comp
      htr).norm.pow 2
    have h1 := (((CircleSobolev.derivative P (s := 0) (by norm_num)).continuous.tendsto _).comp
      htr).norm.pow 2
    simpa only [periodicH1EnergySq_def, Function.comp_apply] using (h0.add h1).const_mul P
  refine ⟨u, lp_ae_limit_of_uniform_projN P c (by norm_num) a
      (by simpa only [Function.comp_def, W1p.valueL_apply] using
        (W1p.valueL.continuous.tendsto u).comp hu_tend) hu0,
    le_of_tendsto_of_tendsto (hu_tend.norm.pow 2) hlim_en
      (Eventually.of_forall fun N ↦ (hnorm_bd a N (uN N) (hu0 N) (hex a N).choose_spec.2.1).1),
    fun ha ↦ tendsto_nhds_unique (hu_tend.norm.pow 2)
      (hlim_en.congr fun N ↦ ((hnorm_bd a N (uN N) (hu0 N) (hex a N).choose_spec.2.1).2 ha).symm)⟩

/-- Continuous `ℝ`-linear map embedding `CircleSobolev 1 ℂ` into `TauCeti.W1p` on `(c, c + P)`,
isometric on real-valued elements with respect to `periodicH1EnergySq`. -/
def circleToW1pL (P : ℝ) [hP : Fact (0 < P)] (c : ℝ) :
    CircleSobolev 1 ℂ →L[ℝ] TauCeti.W1p volume (intervalOpens c (c + P)) 2 :=
  LinearMap.mkContinuous
    { toFun a := (exists_circleToW1p P c a).choose
      map_add' a b := by
        apply W1p.ext_value; apply Lp.ext
        filter_upwards [(exists_circleToW1p P c (a + b)).choose_spec.1,
          W1p.value_add_ae (exists_circleToW1p P c a).choose (exists_circleToW1p P c b).choose,
          (exists_circleToW1p P c a).choose_spec.1, (exists_circleToW1p P c b).choose_spec.1]
          with t hab hadd ha hb
        rw [hab, hadd, Pi.add_apply, ha, hb, realToContinuousMap_add]
      map_smul' r a := by
        apply W1p.ext_value; apply Lp.ext
        filter_upwards [(exists_circleToW1p P c (r • a)).choose_spec.1,
          W1p.value_smul_ae r (exists_circleToW1p P c a).choose,
          (exists_circleToW1p P c a).choose_spec.1] with t hra hsmul ha
        rw [hra, RingHom.id_apply, hsmul, Pi.smul_apply, smul_eq_mul, ha,
          realToContinuousMap_smul] }
    (Real.sqrt (P * (1 + (2 * π / P) ^ 2)))
    fun a ↦ by
      have hP0 := hP.out
      have hsq : ‖(exists_circleToW1p P c a).choose‖ ^ 2 ≤
          (Real.sqrt (P * (1 + (2 * π / P) ^ 2)) * ‖a‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        refine (exists_circleToW1p P c a).choose_spec.2.1.trans ?_
        have h0 := pow_le_pow_left₀ (norm_nonneg _)
          (CircleSobolev.norm_inclusion_le (by norm_num : (0 : ℝ) ≤ 1) a) 2
        have h1 := pow_le_pow_left₀ (norm_nonneg _)
          (CircleSobolev.norm_derivative_le P (show (0 : ℝ) + 1 ≤ 1 by norm_num) a) 2
        rw [mul_pow] at h1; rw [periodicH1EnergySq_def]; nlinarith
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq

theorem value_circleToW1pL_ae (P : ℝ) [Fact (0 < P)] (c : ℝ) (a : CircleSobolev 1 ℂ) :
    TauCeti.W1p.value (circleToW1pL P c a) =ᵐ[volume.restrict (Ioo c (c + P))]
      realToContinuousMap P (by norm_num) a :=
  (exists_circleToW1p P c a).choose_spec.1

theorem norm_sq_circleToW1pL_of_isRealValued (P : ℝ) [Fact (0 < P)] (c : ℝ)
    {a : CircleSobolev 1 ℂ} (ha : IsRealValued a) :
    ‖circleToW1pL P c a‖ ^ 2 = periodicH1EnergySq P a :=
  (exists_circleToW1p P c a).choose_spec.2.2 ha

/-- Existence of the interval `TauCeti.Wkp` order-2 image of `CircleSobolev 2 ℂ` on `(c, c + P)`. -/
theorem exists_circleToWkp2 (P : ℝ) [hP : Fact (0 < P)] (c : ℝ) (a : CircleSobolev 2 ℂ) :
    ∃ w : TauCeti.Wkp volume (intervalOpens c (c + P)) 2 2,
      TauCeti.Wkp.value 2 w =ᵐ[volume.restrict (Ioo c (c + P))]
        realToContinuousMap P (by norm_num) a ∧
      (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 w) : ℝ → ℝ) =ᵐ[volume.restrict
          (Ioo c (c + P))]
        realToContinuousMap P (by norm_num)
          (CircleSobolev.derivative P (s := 1) (by norm_num) a) ∧
      ‖w‖ ^ 2 ≤ periodicH2EnergySq P a ∧
      (IsRealValued a → ‖w‖ ^ 2 = periodicH2EnergySq P a) := by
  have hex (b : CircleSobolev 2 ℂ) (N : ℕ) := exists_wkp_two_of_contDiffOn_Icc
    (lt_add_of_pos_right c hP.out)
    ((realToContinuousMap_projN3 P (by norm_num : (1 : ℝ) / 2 < 2) N b).symm ▸
      (contDiff_two_of_three P (projN3 N b)).1).contDiffOn
  have hnorm_bd : ∀ (b : CircleSobolev 2 ℂ) (N : ℕ)
      (w : TauCeti.Wkp volume (intervalOpens c (c + P)) 2 2),
      Wkp.value 2 w =ᵐ[volume.restrict (Ioo c (c + P))]
        realToContinuousMap P (by norm_num) (projN 2 N b) →
      (W1p.gradient (Wkp.lowerOrder 1 w) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo c (c + P))]
        deriv (realToContinuousMap P (by norm_num) (projN 2 N b)) →
      (fun x ↦ Wkp.iteratedGradient 1 w x 1) =ᵐ[volume.restrict (Ioo c (c + P))]
        iteratedDeriv 2 (realToContinuousMap P (by norm_num) (projN 2 N b)) →
      ‖w‖ ^ 2 ≤ periodicH2EnergySq P (projN 2 N b) ∧
        (IsRealValued b → ‖w‖ ^ 2 = periodicH2EnergySq P (projN 2 N b)) := fun b N w h0 h1 h2 ↦ by
    let p := projN3 N b; let f := realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 3) p
    have hf_eq := realToContinuousMap_projN3 P (by norm_num : (1 : ℝ) / 2 < 2) N b
    have hae : (fun x ↦ Wkp.value 2 w x ^ 2 + W1p.gradient (Wkp.lowerOrder 1 w) x ^ 2 +
        Wkp.iteratedGradient 1 w x 1 ^ 2) =ᵐ[volume.restrict (Ioo c (c + P))]
        fun x ↦ f x ^ 2 + deriv f x ^ 2 + iteratedDeriv 2 f x ^ 2 := by
      filter_upwards [h0, h1, h2] with x hx0 hx1 hx2; rw [hx0, hx1, hx2, hf_eq]
    have hns : ‖w‖ ^ 2 = ∫ t in c..c + P, (f t ^ 2 + deriv f t ^ 2 + iteratedDeriv 2 f t ^ 2) := by
      rw [norm_sq_wkp_two_eq_setIntegral_Ioo w, integral_congr_ae hae,
        ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (le_add_of_nonneg_right hP.out.le)]
    have hinc : CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 3) p = projN 2 N b :=
      CircleSobolev.ext (funext fun n ↦ by simp [p, projN3])
    have hbnd := (integral_three_energy_bounds P c p).2
    rw [hinc] at hbnd; rw [hns]
    refine ⟨hbnd.1, fun hb ↦ hbnd.2 fun n ↦ by
      simp only [p, projN3, abs_neg]; split_ifs <;> first | exact hb n | simp⟩
  let wN (N : ℕ) := (hex a N).choose
  have hw0 (N : ℕ) := (hex a N).choose_spec.1
  obtain ⟨_, C, _, hC, hequiv⟩ := exists_periodicH2EnergySq_equiv P
  have hCauchy : CauchySeq wN := cauchySeq_of_projN_norm_sq_le hC a fun M N ↦ by
    let wD := (hex (projN 2 M a - projN 2 N a) (max M N)).choose
    have hwD := (hex (projN 2 M a - projN 2 N a) (max M N)).choose_spec
    have hMN : wN M - wN N = wD := by
      apply Wkp.ext 2; apply Lp.ext
      have hsub_v : Wkp.value 2 (wN M - wN N) = Wkp.value 2 (wN M) - Wkp.value 2 (wN N) := by
        rw [← Wkp.valueL_apply 2, map_sub, Wkp.valueL_apply, Wkp.valueL_apply]
      rw [hsub_v]
      filter_upwards [Lp.coeFn_sub (Wkp.value 2 (wN M)) (Wkp.value 2 (wN N)), hw0 M, hw0 N,
        hwD.1] with t ht h1 h2 h3
      rw [ht, Pi.sub_apply, h1, h2, h3, projN_max_sub, realToContinuousMap_sub]
    rw [hMN]
    exact (hnorm_bd _ _ _ hwD.1 hwD.2.1 hwD.2.2).1.trans (by rw [projN_max_sub]; exact (hequiv _).2)
  obtain ⟨w, hw_tend⟩ := cauchySeq_tendsto_of_complete hCauchy
  have hgrad_ae : ∀ N, (W1p.gradient (Wkp.lowerOrder 1 (wN N)) : ℝ → ℝ) =ᵐ[volume.restrict
      (Ioo c (c + P))] realToContinuousMap P (by norm_num)
        (projN 1 N (CircleSobolev.derivative P (s := 1) (by norm_num) a)) := fun N ↦ by
    filter_upwards [(hex a N).choose_spec.2.1] with t ht
    rw [ht, ← derivative_projN P (by norm_num) N a]
    exact (hasDerivAt_realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 1)
      (show (1 : ℝ) + 1 ≤ 2 by norm_num) (projN 2 N a) t).deriv
  have hlim_en : Tendsto (fun N ↦ periodicH2EnergySq P (projN 2 N a)) atTop
      (𝓝 (periodicH2EnergySq P a)) := by
    have htr := tendsto_projN 2 a
    have h0 := (((CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2)).continuous.tendsto _).comp
      htr).norm.pow 2
    have h1 := ((((CircleSobolev.derivative P (s := 0) (by norm_num)).comp
      (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2))).continuous.tendsto _).comp
      htr).norm.pow 2
    have h2 := ((((CircleSobolev.derivative P (s := 0) (by norm_num)).comp
      (CircleSobolev.derivative P (s := 1) (by norm_num))).continuous.tendsto _).comp
      htr).norm.pow 2
    simpa only [periodicH2EnergySq_def, Function.comp_apply, ContinuousLinearMap.comp_apply] using
      ((h0.add h1).add h2).const_mul P
  have hv_tend : Tendsto (fun N ↦ Wkp.value 2 (wN N)) atTop (𝓝 (Wkp.value 2 w)) := by
    have h := ((Wkp.valueL 2).continuous.tendsto w).comp hw_tend
    rw [Wkp.valueL_apply] at h; exact h.congr fun N ↦ Wkp.valueL_apply 2 (wN N)
  let u0 : W1p volume (intervalOpens c (c + P)) 2 := Wkp.lowerOrder 1 w
  let uN : ℕ → W1p volume (intervalOpens c (c + P)) 2 := fun N ↦ Wkp.lowerOrder 1 (wN N)
  have hlow_tend : Tendsto uN atTop (𝓝 u0) := by
    have h := ((Wkp.lowerOrderL 1).continuous.tendsto w).comp hw_tend
    rw [Wkp.lowerOrderL_apply] at h; exact h.congr fun N ↦ Wkp.lowerOrderL_apply 1 (wN N)
  have hg_tend : Tendsto (fun N ↦ W1p.gradient (Wkp.lowerOrder 1 (wN N))) atTop
      (𝓝 (W1p.gradient (Wkp.lowerOrder 1 w))) := by
    have h := (W1p.gradientL.continuous.tendsto u0).comp hlow_tend
    rw [W1p.gradientL_apply u0] at h
    exact h.congr fun N ↦ W1p.gradientL_apply (uN N)
  refine ⟨w, lp_ae_limit_of_uniform_projN P c (by norm_num) a hv_tend hw0,
    lp_ae_limit_of_uniform_projN P c (by norm_num) _ hg_tend hgrad_ae,
    le_of_tendsto_of_tendsto (hw_tend.norm.pow 2) hlim_en (Eventually.of_forall fun N ↦
      (hnorm_bd a N (wN N) (hw0 N) (hex a N).choose_spec.2.1 (hex a N).choose_spec.2.2).1),
    fun ha ↦ tendsto_nhds_unique (hw_tend.norm.pow 2) (hlim_en.congr fun N ↦
      ((hnorm_bd a N (wN N) (hw0 N) (hex a N).choose_spec.2.1
        (hex a N).choose_spec.2.2).2 ha).symm)⟩

/-- Continuous `ℝ`-linear map embedding `CircleSobolev 2 ℂ` into `TauCeti.Wkp` of order 2 on
`(c, c + P)`, isometric on real-valued elements with respect to `periodicH2EnergySq`. -/
def circleToWkp2L (P : ℝ) [hP : Fact (0 < P)] (c : ℝ) :
    CircleSobolev 2 ℂ →L[ℝ] TauCeti.Wkp volume (intervalOpens c (c + P)) 2 2 :=
  LinearMap.mkContinuous
    { toFun a := (exists_circleToWkp2 P c a).choose
      map_add' a b := by
        let w₁ := (exists_circleToWkp2 P c a).choose; let w₂ := (exists_circleToWkp2 P c b).choose
        have hadd_v : Wkp.value 2 (w₁ + w₂) = Wkp.value 2 w₁ + Wkp.value 2 w₂ := by
          rw [← Wkp.valueL_apply 2, map_add, Wkp.valueL_apply, Wkp.valueL_apply]
        apply Wkp.ext 2; apply Lp.ext; rw [hadd_v]
        filter_upwards [(exists_circleToWkp2 P c (a + b)).choose_spec.1,
          Lp.coeFn_add (Wkp.value 2 w₁) (Wkp.value 2 w₂),
          (exists_circleToWkp2 P c a).choose_spec.1, (exists_circleToWkp2 P c b).choose_spec.1]
          with t hab hadd ha hb
        rw [hab, hadd, Pi.add_apply, ha, hb, realToContinuousMap_add]
      map_smul' r a := by
        let w₁ := (exists_circleToWkp2 P c a).choose
        have hsmul_v : Wkp.value 2 (r • w₁) = r • Wkp.value 2 w₁ := by
          rw [← Wkp.valueL_apply 2, map_smul, Wkp.valueL_apply]
        apply Wkp.ext 2; apply Lp.ext; rw [RingHom.id_apply, hsmul_v]
        filter_upwards [(exists_circleToWkp2 P c (r • a)).choose_spec.1,
          Lp.coeFn_smul r (Wkp.value 2 w₁), (exists_circleToWkp2 P c a).choose_spec.1]
          with t hra hsmul ha
        rw [hra, hsmul, Pi.smul_apply, smul_eq_mul, ha, realToContinuousMap_smul] }
    (Real.sqrt (P * (1 + (2 * π / P) ^ 2 + (2 * π / P) ^ 4)))
    fun a ↦ by
      have hP0 := hP.out; set C := P * (1 + (2 * π / P) ^ 2 + (2 * π / P) ^ 4)
      have hsq : ‖(exists_circleToWkp2 P c a).choose‖ ^ 2 ≤ (Real.sqrt C * ‖a‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by dsimp only [C]; positivity)]
        exact (exists_circleToWkp2 P c a).choose_spec.2.2.1.trans (periodicH2EnergySq_le P a)
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq

theorem value_circleToWkp2L_ae (P : ℝ) [Fact (0 < P)] (c : ℝ) (a : CircleSobolev 2 ℂ) :
    TauCeti.Wkp.value 2 (circleToWkp2L P c a) =ᵐ[volume.restrict (Ioo c (c + P))]
      realToContinuousMap P (by norm_num) a :=
  (exists_circleToWkp2 P c a).choose_spec.1

theorem gradient_circleToWkp2L_ae (P : ℝ) [Fact (0 < P)] (c : ℝ) (a : CircleSobolev 2 ℂ) :
    (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (circleToWkp2L P c a)) : ℝ → ℝ) =ᵐ[
      volume.restrict (Ioo c (c + P))]
      realToContinuousMap P (by norm_num)
        (CircleSobolev.derivative P (s := 1) (by norm_num) a) :=
  (exists_circleToWkp2 P c a).choose_spec.2.1

theorem norm_sq_circleToWkp2L_of_isRealValued (P : ℝ) [Fact (0 < P)] (c : ℝ)
    {a : CircleSobolev 2 ℂ} (ha : IsRealValued a) :
    ‖circleToWkp2L P c a‖ ^ 2 = periodicH2EnergySq P a :=
  (exists_circleToWkp2 P c a).choose_spec.2.2.2 ha

theorem lowerOrder_circleToWkp2L (P : ℝ) [Fact (0 < P)] (c : ℝ) (a : CircleSobolev 2 ℂ) :
    TauCeti.Wkp.lowerOrder 1 (circleToWkp2L P c a) =
      circleToW1pL P c (CircleSobolev.inclusion (by norm_num) a) := by
  apply W1p.ext_value; apply Lp.ext; rw [Wkp.value_lowerOrder_one]
  filter_upwards [value_circleToWkp2L_ae P c a,
    value_circleToW1pL_ae P c (CircleSobolev.inclusion (by norm_num) a)] with t h1 h2
  rw [h1, h2, realToContinuousMap_inclusion]

/-- Exact integral formula for `periodicH2EnergySq` on $C^2$ real-valued periodic elements. -/
theorem periodicH2EnergySq_eq_integral (P : ℝ) [hP : Fact (0 < P)] (c : ℝ) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) {a : CircleSobolev 2 ℂ} (ha_real : IsRealValued a)
    (ha : ∀ t : ℝ, realToContinuousMap P (by norm_num) a t = f t) :
    periodicH2EnergySq P a =
      ∫ t in c..c + P, (f t ^ 2 + deriv f t ^ 2 + iteratedDeriv 2 f t ^ 2) := by
  obtain ⟨w, hw0, hw1, hw2⟩ :=
    exists_wkp_two_of_contDiffOn_Icc (lt_add_of_pos_right c hP.out) hf.contDiffOn
  have heq : circleToWkp2L P c a = w := by
    apply Wkp.ext 2; apply Lp.ext
    filter_upwards [value_circleToWkp2L_ae P c a, hw0] with t h1 h2; rw [h1, h2, ha t]
  rw [← norm_sq_circleToWkp2L_of_isRealValued P c ha_real, heq,
    norm_sq_wkp_two_eq_setIntegral_Ioo w,
    integral_congr_ae (by filter_upwards [hw0, hw1, hw2] with t h0 h1 h2; rw [h0, h1, h2]),
    ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (le_add_of_nonneg_right hP.out.le)]

/-- Continuous representative and weak-gradient identification for a `W^{2,2}(a, b)` function
represented a.e. by `f ∈ C^1([a, b])`. -/
theorem wkp2_rep_and_grad_ae {a b : ℝ} (hab : a < b)
    (w : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc a b))
    (hw : TauCeti.Wkp.value 2 w =ᵐ[volume.restrict (Ioo a b)] f) :
    W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 w : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) =
        ⟨fun t : Icc a b ↦ f t, hf.continuousOn.domRestrict⟩ ∧
      (W1p.gradient (Wkp.lowerOrder 1 w : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) : ℝ → ℝ) =ᵐ[
        volume.restrict (Ioo a b)] derivWithin f (Icc a b) := by
  let u1 : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 := Wkp.lowerOrder 1 w
  have hrep : W1p.intervalRepresentativeL hab u1 =
      ⟨fun t : Icc a b ↦ f t, hf.continuousOn.domRestrict⟩ := by
    rw [W1p.intervalRepresentativeL_eq_iff,
      show W1p.value u1 = Wkp.value 2 w from Wkp.value_lowerOrder_one w]
    filter_upwards [hw, ae_restrict_mem measurableSet_Ioo] with t ht htI
    rw [ht, projIcc_of_mem hab.le (Ioo_subset_Icc_self htI)]; rfl
  refine ⟨hrep, ?_⟩
  filter_upwards [Wkp.gradient_lowerOrder_ae_eq_derivIntervalRepresentativeL hab w,
    ae_restrict_mem measurableSet_Ioo] with t ht htI
  rw [ht, projIcc_of_mem hab.le (Ioo_subset_Icc_self htI)]
  have hder := (Wkp.hasDerivAt_intervalRepresentativeL hab w htI).deriv
  have hloc : (fun s ↦ W1p.intervalRepresentativeL hab u1 (projIcc a b hab.le s)) =ᶠ[𝓝 t] f := by
    filter_upwards [Ioo_mem_nhds htI.1 htI.2] with s hs
    rw [hrep]; change f (projIcc a b hab.le s) = f s
    rw [projIcc_of_mem hab.le (Ioo_subset_Icc_self hs)]
  rw [hloc.deriv_eq] at hder
  rw [← hder, derivWithin_of_mem_nhds (Icc_mem_nhds htI.1 htI.2)]

/-- **Backward isometry bridge**: any `W^{2,2}(c, c + P)` element represented a.e. by a
$P$-periodic $C^1$ function `f` defines an `IsRealValued` element of `CircleSobolev 2 ℂ` matching
`f` and `deriv f` pointwise with identical squared $H^2$ energy norm. -/
theorem wkp2_to_circleSobolevTwo (P : ℝ) [hP : Fact (0 < P)] (c : ℝ)
    (w : TauCeti.Wkp volume (intervalOpens c (c + P)) 2 2) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hper : Function.Periodic f P)
    (hw : TauCeti.Wkp.value 2 w =ᵐ[volume.restrict (Ioo c (c + P))] f) :
    ∃ a : CircleSobolev 2 ℂ, IsRealValued a ∧
      (∀ t : ℝ, realToContinuousMap P (by norm_num) a t = f t) ∧
      (∀ t : ℝ, realToContinuousMap P (by norm_num)
        (CircleSobolev.derivative P (s := 1) (by norm_num) a) t = deriv f t) ∧
      periodicH2EnergySq P a = ‖w‖ ^ 2 := by
  have hlt : c < c + P := lt_add_of_pos_right c hP.out
  have hf0 := hf.continuous; have hf1 := hf.continuous_deriv le_rfl
  let F0 := periodicRealToCircleC hf0 hper; let F1 := periodicRealToCircleC hf1 hper.deriv
  have hF01 : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ F0 (y : AddCircle P))
      (F1 (x : AddCircle P)) x := fun x ↦ by
    simpa [F0, F1, Function.comp_def] using
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hf.differentiable one_ne_zero x).hasDerivAt
  obtain ⟨a1, ha1_C, ha1_d⟩ :=
    CircleSobolev.exists_toContinuousMap_eq_and_derivative_eq P F0 F1 hF01
  have ha1_real : IsRealValued a1 := fun n ↦ by
    rw [← CircleSobolev.fourierCoeff_toContinuousMap P (by norm_num) a1 (-n),
      ← CircleSobolev.fourierCoeff_toContinuousMap P (by norm_num) a1 n, ha1_C]
    have hFr := isRealValued_ofContinuousMap P F0 fun x ↦ by
      obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x; simp [F0]
    simpa only [CircleSobolev.coeff_ofContinuousMap] using hFr n
  let w' : TauCeti.Wkp volume ⟨Ioo c (c + P), isOpen_Ioo⟩ 2 2 := w
  have hgrad_eq : (W1p.gradient (Wkp.lowerOrder 1 w') : ℝ → ℝ) =ᵐ[volume.restrict (Ioo c (c + P))]
      deriv f := by
    filter_upwards [(wkp2_rep_and_grad_ae hlt w' hf.contDiffOn hw).2,
      ae_restrict_mem measurableSet_Ioo] with t ht htI
    rwa [derivWithin_of_mem_nhds (Icc_mem_nhds htI.1 htI.2)] at ht
  let h : ℝ → ℝ := fun x ↦ Wkp.iteratedGradient 1 w' x 1
  have hh_memLp : MemLp h 2 (volume.restrict (Ioo c (c + P))) :=
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).comp_memLp' (Lp.memLp (Wkp.iteratedGradient 1 w'))
  have hhC_memLp : MemLp (fun x ↦ (h x : ℂ)) 2 (volume.restrict (Ioc c (c + P))) := by
    rw [← restrict_Ioo_eq_restrict_Ioc]; exact Complex.ofRealCLM.comp_memLp' hh_memLp
  have hG0 : MemLp (AddCircle.liftIoc P c (fun x ↦ (h x : ℂ))) 2 AddCircle.haarAddCircle :=
    hhC_memLp.memLp_liftIoc.haarAddCircle
  let c2 : CircleSobolev 0 ℂ := (CircleSobolev.toLpₗᵢ P).symm (hG0.toLp _)
  have hh_int : IntegrableOn h (Ioo c (c + P)) volume := by
    have : IsFiniteMeasure (volume.restrict (Ioo c (c + P))) :=
      Real.isFiniteMeasure_restrict_Ioo c (c + P)
    exact hh_memLp.integrable one_le_two
  have hc2_deriv : ∀ n : ℤ, c2.coeff n =
      (2 * π * I * n / P : ℂ) • (CircleSobolev.ofContinuousMap P F1).coeff n := fun n ↦ by
    set freq : ℝ := 2 * π * (n : ℝ) / P
    let φ₁ : ℝ → ℝ := fun t ↦ Real.cos (freq * t)
    let φ₂ : ℝ → ℝ := fun t ↦ -Real.sin (freq * t)
    have hφ₁_cd : ContDiff ℝ 1 φ₁ :=
      (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).of_le le_top
    have hφ₂_cd : ContDiff ℝ 1 φ₂ :=
      (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).neg.of_le le_top
    have hshift : freq * (c + P) = freq * c + (n : ℤ) * (2 * π) := by
      dsimp only [freq]; field_simp [hP.out.ne']
    have hdφ₁ : deriv φ₁ = fun t ↦ freq * φ₂ t := funext fun t ↦ by
      have h1 : HasDerivAt φ₁ (-Real.sin (freq * t) * freq) t := by
        simpa [φ₁, Function.comp_def] using
          (Real.hasDerivAt_cos (freq * t)).comp t ((hasDerivAt_id t).const_mul freq)
      rw [h1.deriv]; dsimp only [φ₂]; ring
    have hdφ₂ : deriv φ₂ = fun t ↦ -(freq * φ₁ t) := funext fun t ↦ by
      have h2 : HasDerivAt φ₂ (-(Real.cos (freq * t) * freq)) t :=
        (((Real.hasDerivAt_sin (freq * t)).comp t
          ((hasDerivAt_id t).const_mul freq)).neg.congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
      rw [h2.deriv]; dsimp only [φ₁]; ring
    have hibp1 := (Wkp.hasWeakLineDerivOn_gradient_lowerOrder w').integral_deriv_smul_eq_sub hh_int
      hf1.continuousOn hgrad_eq hlt.le hφ₁_cd
    have hibp2 := (Wkp.hasWeakLineDerivOn_gradient_lowerOrder w').integral_deriv_smul_eq_sub hh_int
      hf1.continuousOn hgrad_eq hlt.le hφ₂_cd
    rw [show φ₁ (c + P) = φ₁ c by simp only [φ₁, hshift, Real.cos_add_int_mul_two_pi],
      hper.deriv c, sub_self, zero_sub, hdφ₁] at hibp1
    rw [show φ₂ (c + P) = φ₂ c by simp only [φ₂, hshift, Real.sin_add_int_mul_two_pi],
      hper.deriv c, sub_self, zero_sub, hdφ₂] at hibp2
    simp only [smul_eq_mul, mul_assoc, intervalIntegral.integral_const_mul, neg_mul,
      intervalIntegral.integral_neg] at hibp1 hibp2
    have hfour : ∀ t : ℝ, fourier (-n) (t : AddCircle (c + P - c)) =
        (φ₁ t : ℂ) + I * (φ₂ t : ℂ) := fun t ↦ by
      rw [fourier_coe_apply, add_sub_cancel_left,
        show 2 * (π : ℂ) * I * ((-n : ℤ) : ℂ) * (t : ℂ) / (P : ℂ) = (-(freq * t) : ℝ) * I by
          simp only [freq, Int.cast_neg]; push_cast; ring, Complex.exp_mul_I]
      simp only [φ₁, φ₂, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos,
        Complex.ofReal_sin]; ring
    have hdec : ∀ g : ℝ → ℝ, IntervalIntegrable g volume c (c + P) →
        ∫ t in c..c + P, fourier (-n) (t : AddCircle (c + P - c)) • (g t : ℂ) =
          ((∫ t in c..c + P, φ₁ t * g t : ℝ) : ℂ) +
            I * ((∫ t in c..c + P, φ₂ t * g t : ℝ) : ℂ) := fun g hg ↦ by
      have hm1 := hg.continuousOn_mul hφ₁_cd.continuous.continuousOn
      have hm2 := hg.continuousOn_mul hφ₂_cd.continuous.continuousOn
      have hi1 : IntervalIntegrable (fun t ↦ ((φ₁ t * g t : ℝ) : ℂ)) volume c (c + P) :=
        ⟨Complex.ofRealCLM.integrable_comp hm1.1, Complex.ofRealCLM.integrable_comp hm1.2⟩
      have hi2 : IntervalIntegrable (fun t ↦ I * ((φ₂ t * g t : ℝ) : ℂ)) volume c (c + P) :=
        IntervalIntegrable.const_mul
          ⟨Complex.ofRealCLM.integrable_comp hm2.1, Complex.ofRealCLM.integrable_comp hm2.2⟩ I
      have hcg : ∫ t in c..c + P, fourier (-n) (t : AddCircle (c + P - c)) • (g t : ℂ) =
          ∫ t in c..c + P, (((φ₁ t * g t : ℝ) : ℂ) + I * ((φ₂ t * g t : ℝ) : ℂ)) :=
        intervalIntegral.integral_congr fun t _ ↦ by
          rw [smul_eq_mul, hfour t]; push_cast; ring
      rw [hcg, intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]
    rw [show c2.coeff n = fourierCoeffOn hlt (fun x ↦ (h x : ℂ)) n by
        simp only [c2, CircleSobolev.coeff_toLpₗᵢ_symm]
        rw [fourierCoeff_congr_ae hG0.coeFn_toLp, fourierCoeff_liftIoc_eq],
      CircleSobolev.coeff_ofContinuousMap, fourierCoeff_eq_fourierCoeffOn c F1 n,
      fourierCoeffOn_eq_integral, fourierCoeffOn_eq_integral]
    simp only [F1, periodicRealToCircleC_coe]
    rw [hdec h ((intervalIntegrable_iff_integrableOn_Ioo_of_le hlt.le).2 hh_int),
      hdec (deriv f) (hf1.intervalIntegrable c (c + P)), add_sub_cancel_left,
      show ∫ t in c..c + P, φ₁ t * h t = -(freq * ∫ t in c..c + P, φ₂ t * deriv f t) by linarith,
      show ∫ t in c..c + P, φ₂ t * h t = freq * ∫ t in c..c + P, φ₁ t * deriv f t by linarith]
    simp only [smul_eq_mul, Complex.real_smul, Complex.ofReal_neg, Complex.ofReal_mul, freq,
      Complex.ofReal_div, Complex.ofReal_intCast, Complex.ofReal_ofNat]
    field_simp [Complex.ofReal_ne_zero.mpr hP.out.ne']; ring_nf; simp [Complex.I_sq]
  obtain ⟨b1, hb1_inc, -⟩ :=
    CircleSobolev.exists_inclusion_eq_and_derivative_eq P (CircleSobolev.ofContinuousMap P F1) c2
      hc2_deriv
  let b1' : CircleSobolev 1 ℂ :=
    ⟨b1.coeff, by simpa only [zero_add] using b1.memℓp_weight_smul_coeff⟩
  obtain ⟨a2_raw, ha2_inc, ha2_d⟩ :=
    CircleSobolev.exists_inclusion_eq_and_derivative_eq P a1 b1' fun n ↦ by
      have h1 := congrArg (fun z : CircleSobolev 0 ℂ ↦ z.coeff n) hb1_inc
      have h2 := congrArg (fun z : CircleSobolev 0 ℂ ↦ z.coeff n) ha1_d
      simp only [CircleSobolev.coeff_inclusion, CircleSobolev.coeff_derivative] at h1 h2
      simpa [b1'] using h1.trans h2.symm
  let a : CircleSobolev 2 ℂ :=
    ⟨a2_raw.coeff, by simpa only [show (1 : ℝ) + 1 = 2 by norm_num] using
      a2_raw.memℓp_weight_smul_coeff⟩
  have ha_inc1 : CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) a = a1 :=
    CircleSobolev.ext (by simpa [a] using congrArg CircleSobolev.coeff ha2_inc)
  have ha_d1 : CircleSobolev.derivative P (s := 1) (by norm_num) a = b1' :=
    CircleSobolev.ext (funext fun n ↦ by
      simpa [a] using congrArg (fun z : CircleSobolev 1 ℂ ↦ z.coeff n) ha2_d)
  have hb1'_C : CircleSobolev.toContinuousMap P (by norm_num) b1' = F1 :=
    (CircleSobolev.toContinuousMap_eq_iff P _ _ _).2 fun n ↦ by
      simpa [b1'] using (congrArg (fun z : CircleSobolev 0 ℂ ↦ z.coeff n) hb1_inc).symm
  have ha_real : IsRealValued a := fun n ↦ by simpa [← ha_inc1] using ha1_real n
  have ha_eq : ∀ t : ℝ, realToContinuousMap P (by norm_num) a t = f t := fun t ↦ by
    rw [← realToContinuousMap_inclusion P (by norm_num) (by norm_num : (1 : ℝ) ≤ 2), ha_inc1,
      realToContinuousMap_def, ha1_C]; simp [F0]
  have hwa : circleToWkp2L P c a = w := by
    apply Wkp.ext 2; apply Lp.ext
    filter_upwards [value_circleToWkp2L_ae P c a, hw] with t h1 h2; rw [h1, h2, ha_eq t]
  exact ⟨a, ha_real, ha_eq, fun t ↦ by rw [ha_d1, realToContinuousMap_def, hb1'_C]; simp [F1],
    by rw [← norm_sq_circleToWkp2L_of_isRealValued P c ha_real, hwa]⟩

/-- Continuous `ℝ`-linear restriction from `CircleSobolev 2 ℂ` to `TauCeti.Wkp` of order 2 on any
subinterval `(a, b)` of length `b - a ≤ P`. -/
def circleToWkp2OnL (P : ℝ) [Fact (0 < P)] {a b : ℝ} (hba : b - a ≤ P) :
    CircleSobolev 2 ℂ →L[ℝ] TauCeti.Wkp volume (intervalOpens a b) 2 2 :=
  (TauCeti.Wkp.restrictL (show intervalOpens a b ≤ intervalOpens a (a + P) from
    Ioo_subset_Ioo_right (by linarith)) 2).comp (circleToWkp2L P a)

/-- Continuous `ℝ`-linear restriction from `CircleSobolev 1 ℂ` to `TauCeti.W1p` on any subinterval
`(a, b)` of length `b - a ≤ P`. -/
def circleToW1pOnL (P : ℝ) [Fact (0 < P)] {a b : ℝ} (hba : b - a ≤ P) :
    CircleSobolev 1 ℂ →L[ℝ] TauCeti.W1p volume (intervalOpens a b) 2 :=
  (TauCeti.W1p.restrictL (show intervalOpens a b ≤ intervalOpens a (a + P) from
    Ioo_subset_Ioo_right (by linarith))).comp (circleToW1pL P a)

theorem norm_sq_circleToWkp2OnL_le (P : ℝ) [Fact (0 < P)] {a b : ℝ} (hba : b - a ≤ P)
    (u : CircleSobolev 2 ℂ) : ‖circleToWkp2OnL P hba u‖ ^ 2 ≤ periodicH2EnergySq P u :=
  (pow_le_pow_left₀ (norm_nonneg _) (Wkp.norm_restrictL_le
    (Ioo_subset_Ioo_right (by linarith)) 2 (circleToWkp2L P a u)) 2).trans
    (exists_circleToWkp2 P a u).choose_spec.2.2.1

theorem norm_sq_circleToW1pOnL_le (P : ℝ) [Fact (0 < P)] {a b : ℝ} (hba : b - a ≤ P)
    (u : CircleSobolev 1 ℂ) : ‖circleToW1pOnL P hba u‖ ^ 2 ≤ periodicH1EnergySq P u :=
  (pow_le_pow_left₀ (norm_nonneg _) (W1p.norm_restrictL_le
    (Ioo_subset_Ioo_right (by linarith)) (circleToW1pL P a u)) 2).trans
    (exists_circleToW1p P a u).choose_spec.2.1

theorem value_circleToWkp2OnL_ae (P : ℝ) [Fact (0 < P)] {a b : ℝ} (hba : b - a ≤ P)
    (u : CircleSobolev 2 ℂ) :
    TauCeti.Wkp.value 2 (circleToWkp2OnL P hba u) =ᵐ[volume.restrict (Ioo a b)]
      realToContinuousMap P (by norm_num) u :=
  (Wkp.value_restrictL_ae (Ioo_subset_Ioo_right (by linarith)) 2 (circleToWkp2L P a u)).trans
    (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right (by linarith : b ≤ a + P))
      (value_circleToWkp2L_ae P a u))

theorem value_circleToW1pOnL_ae (P : ℝ) [Fact (0 < P)] {a b : ℝ} (hba : b - a ≤ P)
    (u : CircleSobolev 1 ℂ) :
    TauCeti.W1p.value (circleToW1pOnL P hba u) =ᵐ[volume.restrict (Ioo a b)]
      realToContinuousMap P (by norm_num) u :=
  (W1p.value_restrictL_ae (Ioo_subset_Ioo_right (by linarith)) (circleToW1pL P a u)).trans
    (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right (by linarith : b ≤ a + P))
      (value_circleToW1pL_ae P a u))

end SobolevIsometryBridge

end Papers.arxiv_2207_09116

end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kamran Pentland, Massimiliano Tamborrino,
   T. J. Sullivan, "Error bound analysis of the stochastic parareal algorithm",
   arXiv:2211.05496, https://arxiv.org/abs/2211.05496. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.InfinitePi
public import Papers.arxiv_2211_05496.Schemes

import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Sampling Noise Laws, Sup-Norm Second Moments, and Step-Independence for SParareal

Probabilistic and moment theory for the state-dependent SParareal sampling rules of Pentland,
Tamborrino, and Sullivan (arXiv:2211.05496, Sections 3.2 and 4.2): unified Gaussian/uniform noise
vectors and Hadamard sup-norm bounds, product-measure pushforwards, closed-form and asymptotic
evaluation of $\kappa_{\mathrm{rule}, d}$ (`samplingMomentFactor`), and canonical draw spaces,
step-independence, and factored $L^2$ bounds for `spararealSamplingIter`.

## Main declarations

- `Papers.arxiv_2211_05496.samplingNoiseVec`,
  `Papers.arxiv_2211_05496.sampledAlpha_eq_add_samplingNoiseVec_of_rule24`,
  `Papers.arxiv_2211_05496.sampledAlpha_eq_add_samplingNoiseVec_of_rule13`,
  `Papers.arxiv_2211_05496.sampledAlpha_sub_of_rule24`,
  `Papers.arxiv_2211_05496.sampledAlpha_sub_of_rule13`,
  `Papers.arxiv_2211_05496.norm_mul_pi_le`, `Papers.arxiv_2211_05496.norm_samplingStd_mul_le`.
- `Papers.arxiv_2211_05496.HasSamplingNoiseLaw`,
  `Papers.arxiv_2211_05496.IsStdGaussianVec.map_eq_stdGaussianPiMeasure`,
  `Papers.arxiv_2211_05496.IsUnitUniformVec.map_eq_unitUniformPiMeasure`,
  `Papers.arxiv_2211_05496.exists_hasSamplingNoiseLaw`,
  `Papers.arxiv_2211_05496.exists_not_hasSamplingNoiseLaw`.
- `Papers.arxiv_2211_05496.samplingMomentFactor`,
  `Papers.arxiv_2211_05496.samplingMomentFactor_one`,
  `Papers.arxiv_2211_05496.HasSamplingNoiseLaw.integrable_norm_samplingNoiseVec_sq`,
  `Papers.arxiv_2211_05496.HasSamplingNoiseLaw.integral_norm_samplingNoiseVec_sq`,
  `Papers.arxiv_2211_05496.samplingMomentFactor_uniform_eq`,
  `Papers.arxiv_2211_05496.one_lt_samplingMomentFactor_of_two_le`,
  `Papers.arxiv_2211_05496.exists_gt_samplingMomentFactor_rule1`,
  `Papers.arxiv_2211_05496.exists_gt_integral_norm_sub_one_sq_stdGaussianPiMeasure`.
- `Papers.arxiv_2211_05496.HasIndependentSamplingDraws`,
  `Papers.arxiv_2211_05496.samplingDrawMeasure`,
  `Papers.arxiv_2211_05496.hasIndependentSamplingDraws_eval`,
  `Papers.arxiv_2211_05496.measurable_spararealSamplingIter`,
  `Papers.arxiv_2211_05496.HasCoarseDefectBound.hasPropagatorLipschitz_fine`,
  `Papers.arxiv_2211_05496.indepFun_spararealSamplingIter_raw`,
  `Papers.arxiv_2211_05496.integrable_norm_sq_spararealSamplingIter`,
  `Papers.arxiv_2211_05496.integrable_norm_sub_sq_spararealSamplingIter`,
  `Papers.arxiv_2211_05496.integrable_norm_iter_sub_sq_spararealSamplingIter`,
  `Papers.arxiv_2211_05496.integrable_norm_samplingStd_mul_samplingNoiseVec_sq`,
  `Papers.arxiv_2211_05496.integral_norm_samplingStd_mul_samplingNoiseVec_sq_le`.

## Source correspondence

- Section 3.2 and Table 3.1 (`3_SParareal.tex:56–84`):
  `Papers.arxiv_2211_05496.samplingNoiseVec`, `Papers.arxiv_2211_05496.HasSamplingNoiseLaw`,
  `Papers.arxiv_2211_05496.HasIndependentSamplingDraws`,
  `Papers.arxiv_2211_05496.samplingDrawMeasure`.
- Corollaries 4.13 and 4.14 (`4_Convergence.tex:220–227, 248–250, 263–278,
  300–302`): `Papers.arxiv_2211_05496.norm_mul_pi_le`,
  `Papers.arxiv_2211_05496.norm_samplingStd_mul_le`,
  `Papers.arxiv_2211_05496.samplingMomentFactor`,
  `Papers.arxiv_2211_05496.samplingMomentFactor_one`,
  `Papers.arxiv_2211_05496.indepFun_spararealSamplingIter_raw`,
  `Papers.arxiv_2211_05496.integral_norm_samplingStd_mul_samplingNoiseVec_sq_le`.

## Formalization notes

- **Multi-dimensional $L^\infty$ moment factor (Corollaries 4.13 and 4.14,
  `4_Convergence.tex:223–227, 249, 275, 301`)**: in $\mathbb{R}^d$ under the $L^\infty$ norm
  (`Fin d → ℝ`), the paper states $\mathbb{E}[\|\bm{z}^k_n\|^2] = 1$ and
  $\mathbb{E}[\|\sqrt{3}(2\bm{w}^k_n - \bm{1})\|^2] = 1$ for all $d$. We prove
  $\kappa_{\mathrm{rule}, 1} = 1$ (`Papers.arxiv_2211_05496.samplingMomentFactor_one`), whereas
  $\kappa_{\mathrm{rule}, d} > 1$ for all $d \ge 2$ and all four rules
  (`Papers.arxiv_2211_05496.one_lt_samplingMomentFactor_of_two_le`),
  $\kappa_{\mathrm{rule}, d} = 3d/(d+2)$ for rules 3 and 4
  (`Papers.arxiv_2211_05496.samplingMomentFactor_uniform_eq`), and
  $\sup_d \kappa_{\mathrm{rule1}, d} = +\infty$
  (`Papers.arxiv_2211_05496.exists_gt_samplingMomentFactor_rule1`); see `README.md`.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

namespace Papers.arxiv_2211_05496

/-! ### 1. Unified Noise Vector and Hadamard Sup-Norm Submultiplicativity -/

section SamplingNoiseVec
variable {d : ℕ}

/-- Unified centered unit-marginal-variance noise vector produced from `raw` on $\mathbb{R}^d$:
`raw` for `rule1`, `rule2` and `uniformRescale raw` for `rule3`, `rule4`. -/
noncomputable def samplingNoiseVec (rule : SamplingRule) (raw : Fin d → ℝ) : Fin d → ℝ :=
  match rule with | .rule1 | .rule2 => raw | .rule3 | .rule4 => uniformRescale raw

lemma samplingNoiseVec_def (rule : SamplingRule) (raw : Fin d → ℝ) : samplingNoiseVec rule raw =
    match rule with | .rule1 | .rule2 => raw | .rule3 | .rule4 => uniformRescale raw := by
  cases rule <;> rfl

@[simp, grind =] lemma samplingNoiseVec_rule1 (z : Fin d → ℝ) : samplingNoiseVec .rule1 z = z :=
  by rfl
@[simp, grind =] lemma samplingNoiseVec_rule2 (z : Fin d → ℝ) : samplingNoiseVec .rule2 z = z :=
  by rfl
@[simp, grind =] lemma samplingNoiseVec_rule3 (w : Fin d → ℝ) :
    samplingNoiseVec .rule3 w = uniformRescale w := by rfl
@[simp, grind =] lemma samplingNoiseVec_rule4 (w : Fin d → ℝ) :
    samplingNoiseVec .rule4 w = uniformRescale w := by rfl

/-- For rules `2` and `4`, `sampledAlpha` perturbs $u_{\mathrm{curr}}$ by
`samplingStd G uCurrSlice uPrevSlice * samplingNoiseVec rule raw`. -/
theorem sampledAlpha_eq_add_samplingNoiseVec_of_rule24 {rule : SamplingRule}
    (hr : rule = .rule2 ∨ rule = .rule4) (G F : (Fin d → ℝ) → (Fin d → ℝ))
    (uPrevSlice uCurrSlice uCurr raw : Fin d → ℝ) :
    sampledAlpha rule G F uPrevSlice uCurrSlice uCurr raw =
      uCurr + samplingStd G uCurrSlice uPrevSlice * samplingNoiseVec rule raw := by
  rcases hr with rfl | rfl <;> simp

/-- For rules `1` and `3`, `sampledAlpha` perturbs $F(u_{\mathrm{prevSlice}})$ by
`samplingStd G uCurrSlice uPrevSlice * samplingNoiseVec rule raw`. -/
theorem sampledAlpha_eq_add_samplingNoiseVec_of_rule13 {rule : SamplingRule}
    (hr : rule = .rule1 ∨ rule = .rule3) (G F : (Fin d → ℝ) → (Fin d → ℝ))
    (uPrevSlice uCurrSlice uCurr raw : Fin d → ℝ) :
    sampledAlpha rule G F uPrevSlice uCurrSlice uCurr raw =
      F uPrevSlice + samplingStd G uCurrSlice uPrevSlice * samplingNoiseVec rule raw := by
  rcases hr with rfl | rfl <;> simp

/-- Difference $\alpha - u_{\mathrm{curr}}$ for sampling rules `2` and `4`. -/
theorem sampledAlpha_sub_of_rule24 {rule : SamplingRule} (hr : rule = .rule2 ∨ rule = .rule4)
    (G F : (Fin d → ℝ) → (Fin d → ℝ)) (uPrevSlice uCurrSlice uCurr raw : Fin d → ℝ) :
    sampledAlpha rule G F uPrevSlice uCurrSlice uCurr raw - uCurr =
      samplingStd G uCurrSlice uPrevSlice * samplingNoiseVec rule raw := by
  rw [sampledAlpha_eq_add_samplingNoiseVec_of_rule24 hr, add_sub_cancel_left]

/-- Difference $\alpha - u_{\mathrm{curr}}$ for sampling rules `1` and `3`. -/
theorem sampledAlpha_sub_of_rule13 {rule : SamplingRule} (hr : rule = .rule1 ∨ rule = .rule3)
    (G F : (Fin d → ℝ) → (Fin d → ℝ)) (uPrevSlice uCurrSlice uCurr raw : Fin d → ℝ) :
    sampledAlpha rule G F uPrevSlice uCurrSlice uCurr raw - uCurr =
      (F uPrevSlice - uCurr) + samplingStd G uCurrSlice uPrevSlice * samplingNoiseVec rule raw := by
  rw [sampledAlpha_eq_add_samplingNoiseVec_of_rule13 hr]; abel

/-- Sup-norm submultiplicativity $\|u \circ v\|_\infty \le \|u\|_\infty \|v\|_\infty$ on `Fin d → ℝ`
for all $d \in \mathbb{N}$ (including $d = 0$). -/
theorem norm_mul_pi_le (u v : Fin d → ℝ) : ‖u * v‖ ≤ ‖u‖ * ‖v‖ := by
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg u) (norm_nonneg v))]
  intro i; rw [Pi.mul_apply, norm_mul]
  exact mul_le_mul (norm_le_pi_norm u i) (norm_le_pi_norm v i) (norm_nonneg _) (norm_nonneg u)

/-- Sup-norm bound $\|\sigma(u_{\mathrm{curr}}, u_{\mathrm{prev}}) \circ v\|_\infty \le
\|G(u_{\mathrm{curr}}) - G(u_{\mathrm{prev}})\|_\infty \|v\|_\infty$ for all $d \in \mathbb{N}$. -/
theorem norm_samplingStd_mul_le (G : (Fin d → ℝ) → (Fin d → ℝ)) (uCurr uPrev v : Fin d → ℝ) :
    ‖samplingStd G uCurr uPrev * v‖ ≤ ‖G uCurr - G uPrev‖ * ‖v‖ := by
  rw [← norm_samplingStd_eq_norm_sub]; exact norm_mul_pi_le (samplingStd G uCurr uPrev) v

end SamplingNoiseVec

/-! ### 2. Unified Noise-Law Predicate and Product Pushforward Characterizations -/

section HasSamplingNoiseLaw
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

private lemma continuous_uniformRescale : Continuous (uniformRescale (d := d)) :=
  continuous_pi fun i ↦ by simp only [uniformRescale_apply]; fun_prop

private lemma continuous_samplingNoiseVec (rule : SamplingRule) :
    Continuous (samplingNoiseVec (d := d) rule) := by
  cases rule <;> [exact continuous_id; exact continuous_id;
    exact continuous_uniformRescale; exact continuous_uniformRescale]

/-- `Papers.arxiv_2211_05496.samplingNoiseVec rule` is Borel measurable on `Fin d → ℝ` for all
`rule` and $d$. -/
theorem measurable_samplingNoiseVec (rule : SamplingRule) :
    Measurable (samplingNoiseVec (d := d) rule) := (continuous_samplingNoiseVec rule).measurable

/-- Unified raw-noise distribution predicate for `rule : SamplingRule` on $(\Omega, P)$:
`IsStdGaussianVec P X` for `rule1`, `rule2` and `IsUnitUniformVec P X` for `rule3`, `rule4`. -/
def HasSamplingNoiseLaw (P : Measure Ω) (rule : SamplingRule) (X : Ω → Fin d → ℝ) : Prop :=
  match rule with
  | .rule1 | .rule2 => IsStdGaussianVec P X | .rule3 | .rule4 => IsUnitUniformVec P X

lemma hasSamplingNoiseLaw_def (P : Measure Ω) (rule : SamplingRule) (X : Ω → Fin d → ℝ) :
    HasSamplingNoiseLaw P rule X = match rule with
      | .rule1 | .rule2 => IsStdGaussianVec P X | .rule3 | .rule4 => IsUnitUniformVec P X := by
  cases rule <;> rfl

@[simp, grind =] lemma hasSamplingNoiseLaw_rule1 (P : Measure Ω) (X : Ω → Fin d → ℝ) :
    HasSamplingNoiseLaw P .rule1 X ↔ IsStdGaussianVec P X := by exact Iff.rfl
@[simp, grind =] lemma hasSamplingNoiseLaw_rule2 (P : Measure Ω) (X : Ω → Fin d → ℝ) :
    HasSamplingNoiseLaw P .rule2 X ↔ IsStdGaussianVec P X := by exact Iff.rfl
@[simp, grind =] lemma hasSamplingNoiseLaw_rule3 (P : Measure Ω) (X : Ω → Fin d → ℝ) :
    HasSamplingNoiseLaw P .rule3 X ↔ IsUnitUniformVec P X := by exact Iff.rfl
@[simp, grind =] lemma hasSamplingNoiseLaw_rule4 (P : Measure Ω) (X : Ω → Fin d → ℝ) :
    HasSamplingNoiseLaw P .rule4 X ↔ IsUnitUniformVec P X := by exact Iff.rfl

/-- Every random vector satisfying `HasSamplingNoiseLaw P rule X` is measurable. -/
theorem HasSamplingNoiseLaw.measurable {P : Measure Ω} {rule : SamplingRule}
    {X : Ω → Fin d → ℝ} (hX : HasSamplingNoiseLaw P rule X) : Measurable X := by
  cases rule <;> [exact (hasSamplingNoiseLaw_rule1 P X |>.mp hX).measurable;
    exact (hasSamplingNoiseLaw_rule2 P X |>.mp hX).measurable;
    exact (hasSamplingNoiseLaw_rule3 P X |>.mp hX).measurable;
    exact (hasSamplingNoiseLaw_rule4 P X |>.mp hX).measurable]

/-- Under `[IsProbabilityMeasure P]`, `IsStdGaussianVec P Z` implies
`P.map Z = stdGaussianPiMeasure d`. -/
theorem IsStdGaussianVec.map_eq_stdGaussianPiMeasure {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → Fin d → ℝ} (hZ : IsStdGaussianVec P Z) : P.map Z = stdGaussianPiMeasure d := by
  rw [stdGaussianPiMeasure_def]
  exact ((iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (hZ.measurable_coord i).aemeasurable)).mp
    hZ.iIndepFun).trans (congrArg Measure.pi (funext hZ.map_coord))

/-- Under `[IsProbabilityMeasure P]`, `IsUnitUniformVec P W` implies
`P.map W = unitUniformPiMeasure d`. -/
theorem IsUnitUniformVec.map_eq_unitUniformPiMeasure {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Ω → Fin d → ℝ} (hW : IsUnitUniformVec P W) : P.map W = unitUniformPiMeasure d := by
  rw [unitUniformPiMeasure_def]
  exact ((iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (hW.measurable_coord i).aemeasurable)).mp
    hW.iIndepFun).trans (congrArg Measure.pi (funext hW.map_coord))

private noncomputable def singleDrawMeasure (rule : SamplingRule) (d : ℕ) : Measure (Fin d → ℝ) :=
  match rule with
  | .rule1 | .rule2 => stdGaussianPiMeasure d | .rule3 | .rule4 => unitUniformPiMeasure d

private instance isProbabilityMeasure_singleDrawMeasure (rule : SamplingRule) (d : ℕ) :
    IsProbabilityMeasure (singleDrawMeasure rule d) := by
  cases rule <;> dsimp [singleDrawMeasure] <;> infer_instance

private lemma HasSamplingNoiseLaw.map_eq_singleDrawMeasure {P : Measure Ω} [IsProbabilityMeasure P]
    {rule : SamplingRule} {X : Ω → Fin d → ℝ} (hX : HasSamplingNoiseLaw P rule X) :
    P.map X = singleDrawMeasure rule d := by
  cases rule <;> [exact (hasSamplingNoiseLaw_rule1 P X |>.mp hX).map_eq_stdGaussianPiMeasure;
    exact (hasSamplingNoiseLaw_rule2 P X |>.mp hX).map_eq_stdGaussianPiMeasure;
    exact (hasSamplingNoiseLaw_rule3 P X |>.mp hX).map_eq_unitUniformPiMeasure;
    exact (hasSamplingNoiseLaw_rule4 P X |>.mp hX).map_eq_unitUniformPiMeasure]

private lemma isStdGaussianVec_of_map_eq {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → Fin d → ℝ} (hZ : Measurable Z) (hmap : P.map Z = stdGaussianPiMeasure d) :
    IsStdGaussianVec P Z := by
  have hcoord (i : Fin d) : Measure.map (fun ω ↦ Z ω i) P = gaussianReal 0 1 := by
    change Measure.map (Function.eval i ∘ Z) P = _
    rw [← Measure.map_map (measurable_pi_apply i) hZ, hmap]
    exact (isStdGaussianVec_id_stdGaussianPiMeasure d).map_coord i
  exact (isStdGaussianVec_iff _ _).mpr ⟨hZ, (iIndepFun_iff_map_fun_eq_pi_map
    (fun i ↦ Measurable.aemeasurable (by fun_prop))).mpr (hmap.trans ((stdGaussianPiMeasure_def
      d).trans (congrArg Measure.pi (funext fun i ↦ (hcoord i).symm)))), hcoord⟩

private lemma isUnitUniformVec_of_map_eq {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Ω → Fin d → ℝ} (hW : Measurable W) (hmap : P.map W = unitUniformPiMeasure d) :
    IsUnitUniformVec P W := by
  have hcoord (i : Fin d) :
      Measure.map (fun ω ↦ W ω i) P = TauCeti.Probability.uniformMeasure 0 1 := by
    change Measure.map (Function.eval i ∘ W) P = _
    rw [← Measure.map_map (measurable_pi_apply i) hW, hmap]
    exact (isUnitUniformVec_id_unitUniformPiMeasure d).map_coord i
  exact (isUnitUniformVec_iff _ _).mpr ⟨hW, (iIndepFun_iff_map_fun_eq_pi_map
    (fun i ↦ Measurable.aemeasurable (by fun_prop))).mpr (hmap.trans ((unitUniformPiMeasure_def
      d).trans (congrArg Measure.pi (funext fun i ↦ (hcoord i).symm)))), hcoord⟩

/-- Positive existence witness for `Papers.arxiv_2211_05496.HasSamplingNoiseLaw` in every
dimension $d$. -/
theorem exists_hasSamplingNoiseLaw (rule : SamplingRule) (d : ℕ) :
    ∃ (P : Measure (Fin d → ℝ)) (X : (Fin d → ℝ) → Fin d → ℝ),
      IsProbabilityMeasure P ∧ HasSamplingNoiseLaw P rule X := by
  cases rule <;> [
    exact ⟨stdGaussianPiMeasure d, id, inferInstance, isStdGaussianVec_id_stdGaussianPiMeasure d⟩;
    exact ⟨stdGaussianPiMeasure d, id, inferInstance, isStdGaussianVec_id_stdGaussianPiMeasure d⟩;
    exact ⟨unitUniformPiMeasure d, id, inferInstance, isUnitUniformVec_id_unitUniformPiMeasure d⟩;
    exact ⟨unitUniformPiMeasure d, id, inferInstance, isUnitUniformVec_id_unitUniformPiMeasure d⟩]

private lemma not_hasSamplingNoiseLaw_const_zero {P : Measure Ω} [IsProbabilityMeasure P]
    (rule : SamplingRule) {d : ℕ} (hd : 1 ≤ d) :
    ¬ HasSamplingNoiseLaw P rule (fun _ : Ω ↦ (0 : Fin d → ℝ)) := by
  cases rule <;> simp only [hasSamplingNoiseLaw_rule1, hasSamplingNoiseLaw_rule2,
    hasSamplingNoiseLaw_rule3, hasSamplingNoiseLaw_rule4] <;> [
    exact not_isStdGaussianVec_const_zero hd; exact not_isStdGaussianVec_const_zero hd;
    exact not_isUnitUniformVec_const_zero hd; exact not_isUnitUniformVec_const_zero hd]

/-- Negative existence witness for `Papers.arxiv_2211_05496.HasSamplingNoiseLaw` on `Fin d → ℝ`
($d \ge 1$). -/
theorem exists_not_hasSamplingNoiseLaw (P : Measure Ω) [IsProbabilityMeasure P]
    (rule : SamplingRule) {d : ℕ} (hd : 1 ≤ d) :
    ∃ X : Ω → Fin d → ℝ, Measurable X ∧ ¬ HasSamplingNoiseLaw P rule X :=
  ⟨fun _ ↦ 0, measurable_const, not_hasSamplingNoiseLaw_const_zero rule hd⟩

end HasSamplingNoiseLaw

/-! ### 3. Sup-Norm Second-Moment Factor `samplingMomentFactor` and Multi-Dimensional Growth -/

section SamplingMomentFactor

private lemma norm_add_sq_le_two_mul_sq {E : Type*} [SeminormedAddCommGroup E] (x y : E) :
    ‖x + y‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2).trans
    (by nlinarith [sq_nonneg (‖x‖ - ‖y‖)])

private lemma integrable_norm_sq_add_pair {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [SeminormedAddCommGroup E] {X Y : Ω → E} (hXm : AEStronglyMeasurable X P)
    (hYm : AEStronglyMeasurable Y P) (hX : Integrable (fun ω ↦ ‖X ω‖ ^ 2) P)
    (hY : Integrable (fun ω ↦ ‖Y ω‖ ^ 2) P) : Integrable (fun ω ↦ ‖X ω + Y ω‖ ^ 2) P := by
  refine Integrable.mono' ((hX.add hY).const_mul 2) ((hXm.add hYm).norm.pow 2)
    (ae_of_all P fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]; exact norm_add_sq_le_two_mul_sq (X ω) (Y ω)

private lemma integrable_norm_sq_sub_pair {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [SeminormedAddCommGroup E] {X Y : Ω → E} (hXm : AEStronglyMeasurable X P)
    (hYm : AEStronglyMeasurable Y P) (hX : Integrable (fun ω ↦ ‖X ω‖ ^ 2) P)
    (hY : Integrable (fun ω ↦ ‖Y ω‖ ^ 2) P) : Integrable (fun ω ↦ ‖X ω - Y ω‖ ^ 2) P := by
  have hneg : Integrable (fun ω ↦ ‖(-Y) ω‖ ^ 2) P := by simpa only [Pi.neg_apply, norm_neg] using hY
  refine (integrable_norm_sq_add_pair hXm hYm.neg hX hneg).congr (ae_of_all P fun ω ↦ ?_)
  dsimp only [Pi.neg_apply]; rw [← sub_eq_add_neg]

/-- Dimension-dependent sup-norm second-moment factor $\kappa_{\mathrm{rule}, d} =
\mathbb{E}[\|\zeta_{\mathrm{rule}}\|_\infty^2]$ on $\mathbb{R}^d$. -/
noncomputable def samplingMomentFactor (rule : SamplingRule) (d : ℕ) : ℝ :=
  match rule with
  | .rule1 | .rule2 => ∫ x, ‖x‖ ^ 2 ∂stdGaussianPiMeasure d
  | .rule3 | .rule4 => ∫ x, ‖uniformRescale x‖ ^ 2 ∂unitUniformPiMeasure d

lemma samplingMomentFactor_def (rule : SamplingRule) (d : ℕ) :
    samplingMomentFactor rule d = match rule with
      | .rule1 | .rule2 => ∫ x, ‖x‖ ^ 2 ∂stdGaussianPiMeasure d
      | .rule3 | .rule4 => ∫ x, ‖uniformRescale x‖ ^ 2 ∂unitUniformPiMeasure d := by
  cases rule <;> rfl

@[simp, grind =] lemma samplingMomentFactor_rule1 (d : ℕ) :
    samplingMomentFactor .rule1 d = ∫ x, ‖x‖ ^ 2 ∂stdGaussianPiMeasure d := by rfl
@[simp, grind =] lemma samplingMomentFactor_rule2 (d : ℕ) :
    samplingMomentFactor .rule2 d = ∫ x, ‖x‖ ^ 2 ∂stdGaussianPiMeasure d := by rfl
@[simp, grind =] lemma samplingMomentFactor_rule3 (d : ℕ) :
    samplingMomentFactor .rule3 d = ∫ x, ‖uniformRescale x‖ ^ 2 ∂unitUniformPiMeasure d := by rfl
@[simp, grind =] lemma samplingMomentFactor_rule4 (d : ℕ) :
    samplingMomentFactor .rule4 d = ∫ x, ‖uniformRescale x‖ ^ 2 ∂unitUniformPiMeasure d := by rfl

private lemma norm_sq_le_sum_sq {d : ℕ} (x : Fin d → ℝ) : ‖x‖ ^ 2 ≤ ∑ i : Fin d, (x i) ^ 2 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [Subsingleton.elim x 0]
  · have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
    have hsup : ‖x‖ = (Finset.univ : Finset (Fin d)).sup' hne (fun i ↦ ‖x i‖) :=
      le_antisymm ((pi_norm_le_iff_of_nonneg ((norm_nonneg (x ⟨0, hd⟩)).trans
          (Finset.le_sup' (fun j ↦ ‖x j‖) (Finset.mem_univ ⟨0, hd⟩)))).mpr
          fun i ↦ Finset.le_sup' (fun j ↦ ‖x j‖) (Finset.mem_univ i))
        (Finset.sup'_le hne _ fun i _ ↦ norm_le_pi_norm x i)
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' hne (fun i : Fin d ↦ ‖x i‖)
    rw [hsup, hi₀, Real.norm_eq_abs, sq_abs]
    exact Finset.single_le_sum (fun i _ ↦ sq_nonneg (x i)) (Finset.mem_univ i₀)

private lemma map_eval_stdGaussianPiMeasure {d : ℕ} (i : Fin d) :
    Measure.map (fun x : Fin d → ℝ ↦ x i) (stdGaussianPiMeasure d) = gaussianReal 0 1 :=
  (isStdGaussianVec_id_stdGaussianPiMeasure d).map_coord i
private lemma map_eval_unitUniformPiMeasure {d : ℕ} (i : Fin d) :
    Measure.map (fun x : Fin d → ℝ ↦ x i) (unitUniformPiMeasure d) =
      TauCeti.Probability.uniformMeasure 0 1 :=
  (isUnitUniformVec_id_unitUniformPiMeasure d).map_coord i

private lemma integrable_coord_sq_stdGaussianPiMeasure {d : ℕ} (i : Fin d) :
    Integrable (fun x : Fin d → ℝ ↦ (x i) ^ 2) (stdGaussianPiMeasure d) := by
  have hid : Integrable (fun y : ℝ ↦ y ^ 2) (gaussianReal 0 1) := by
    simpa only [Real.norm_eq_abs, sq_abs, id_eq] using
      (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 ENNReal.ofNat_ne_top).integrable_norm_pow
        (by norm_num)
  have hf : Continuous (fun y : ℝ ↦ y ^ 2) := continuous_pow 2
  have hg : Measurable (fun x : Fin d → ℝ ↦ x i) := measurable_pi_apply i
  change Integrable ((fun y : ℝ ↦ y ^ 2) ∘ (fun x : Fin d → ℝ ↦ x i)) (stdGaussianPiMeasure d)
  rwa [← integrable_map_measure hf.aestronglyMeasurable hg.aemeasurable,
    map_eval_stdGaussianPiMeasure i]

/-- `x ↦ ‖x‖ ^ 2` is integrable under `stdGaussianPiMeasure d` for all $d \in \mathbb{N}$. -/
theorem integrable_norm_sq_stdGaussianPiMeasure (d : ℕ) :
    Integrable (fun x : Fin d → ℝ ↦ ‖x‖ ^ 2) (stdGaussianPiMeasure d) := by
  have hsum (s : Finset (Fin d)) :
      Integrable (fun x : Fin d → ℝ ↦ ∑ i ∈ s, (x i) ^ 2) (stdGaussianPiMeasure d) := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact integrable_const 0
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]; exact (integrable_coord_sq_stdGaussianPiMeasure a).add ih
  refine Integrable.mono' (hsum Finset.univ) (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]; exact norm_sq_le_sum_sq x

private lemma integrable_norm_sub_const_sq_stdGaussianPiMeasure (c : ℝ) (d : ℕ) :
    Integrable (fun z : Fin d → ℝ ↦ ‖z - Function.const (Fin d) c‖ ^ 2) (stdGaussianPiMeasure d) :=
  integrable_norm_sq_sub_pair measurable_id.aestronglyMeasurable aestronglyMeasurable_const
    (integrable_norm_sq_stdGaussianPiMeasure d) (integrable_const _)

/-- `z ↦ ‖z - 1‖ ^ 2` is integrable under `stdGaussianPiMeasure d` for all $d \in \mathbb{N}$. -/
theorem integrable_norm_sub_one_sq_stdGaussianPiMeasure (d : ℕ) :
    Integrable (fun z : Fin d → ℝ ↦ ‖z - 1‖ ^ 2) (stdGaussianPiMeasure d) :=
  integrable_norm_sub_const_sq_stdGaussianPiMeasure 1 d

private lemma ae_forall_mem_Ioc_unitUniformPiMeasure (d : ℕ) :
    ∀ᵐ w ∂unitUniformPiMeasure d, ∀ i : Fin d, w i ∈ Set.Ioc (0 : ℝ) 1 :=
  ae_all_iff.mpr fun i ↦ ae_of_ae_map (measurable_pi_apply i).aemeasurable
    (by rw [map_eval_unitUniformPiMeasure i]; exact TauCeti.Probability.ae_mem_Ioc_uniformMeasure)

/-- `x ↦ ‖uniformRescale x‖ ^ 2` is integrable under `unitUniformPiMeasure d` for all $d$. -/
theorem integrable_norm_uniformRescale_sq_unitUniformPiMeasure (d : ℕ) :
    Integrable (fun x : Fin d → ℝ ↦ ‖uniformRescale x‖ ^ 2) (unitUniformPiMeasure d) := by
  refine Integrable.mono' (integrable_const (3 : ℝ))
    ((continuous_uniformRescale.norm).pow 2).aestronglyMeasurable ?_
  filter_upwards [ae_forall_mem_Ioc_unitUniformPiMeasure d] with w hw
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hle : ‖uniformRescale w‖ ≤ Real.sqrt 3 :=
    (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg 3)).mpr fun i ↦ by
      rw [uniformRescale_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 3)]
      exact mul_le_of_le_one_right (Real.sqrt_nonneg 3)
        (abs_le.mpr ⟨by linarith [(hw i).1], by linarith [(hw i).2]⟩)
  exact (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans_eq (Real.sq_sqrt (by norm_num))

/-- Under `[IsProbabilityMeasure P]` and `HasSamplingNoiseLaw P rule X`,
`ω ↦ ‖samplingNoiseVec rule (X ω)‖ ^ 2` is $P$-integrable. -/
theorem HasSamplingNoiseLaw.integrable_norm_samplingNoiseVec_sq {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {rule : SamplingRule}
    {X : Ω → Fin d → ℝ} (hX : HasSamplingNoiseLaw P rule X) :
    Integrable (fun ω ↦ ‖samplingNoiseVec rule (X ω)‖ ^ 2) P := by
  have hcont : Continuous (fun x : Fin d → ℝ ↦ ‖samplingNoiseVec rule x‖ ^ 2) :=
    ((continuous_samplingNoiseVec rule).norm).pow 2
  change Integrable ((fun x : Fin d → ℝ ↦ ‖samplingNoiseVec rule x‖ ^ 2) ∘ X) P
  rw [← integrable_map_measure hcont.aestronglyMeasurable hX.measurable.aemeasurable,
    hX.map_eq_singleDrawMeasure]
  cases rule <;> [exact integrable_norm_sq_stdGaussianPiMeasure d;
    exact integrable_norm_sq_stdGaussianPiMeasure d;
    exact integrable_norm_uniformRescale_sq_unitUniformPiMeasure d;
    exact integrable_norm_uniformRescale_sq_unitUniformPiMeasure d]

/-- Under `[IsProbabilityMeasure P]` and `HasSamplingNoiseLaw P rule X`,
`∫ ω, ‖samplingNoiseVec rule (X ω)‖ ^ 2 ∂P = samplingMomentFactor rule d`. -/
theorem HasSamplingNoiseLaw.integral_norm_samplingNoiseVec_sq {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {rule : SamplingRule}
    {X : Ω → Fin d → ℝ} (hX : HasSamplingNoiseLaw P rule X) :
    (∫ ω, ‖samplingNoiseVec rule (X ω)‖ ^ 2 ∂P) = samplingMomentFactor rule d := by
  have hcont : Continuous (fun x : Fin d → ℝ ↦ ‖samplingNoiseVec rule x‖ ^ 2) :=
    ((continuous_samplingNoiseVec rule).norm).pow 2
  rw [← integral_map (μ := P) (φ := X) hX.measurable.aemeasurable hcont.aestronglyMeasurable,
    hX.map_eq_singleDrawMeasure]
  cases rule <;> rfl

/-- `Papers.arxiv_2211_05496.samplingMomentFactor` is nonnegative for all `rule` and
$d \in \mathbb{N}$. -/
theorem samplingMomentFactor_nonneg (rule : SamplingRule) (d : ℕ) :
    0 ≤ samplingMomentFactor rule d := by
  cases rule <;> simp only [samplingMomentFactor_rule1, samplingMomentFactor_rule2,
    samplingMomentFactor_rule3, samplingMomentFactor_rule4] <;>
    exact integral_nonneg fun _ ↦ sq_nonneg _

/-- In dimension $d = 0$, `Papers.arxiv_2211_05496.samplingMomentFactor rule 0 = 0` for all four
rules. -/
@[simp] theorem samplingMomentFactor_zero (rule : SamplingRule) :
    samplingMomentFactor rule 0 = 0 := by
  have h0 (v : Fin 0 → ℝ) : ‖v‖ ^ 2 = 0 := by rw [Subsingleton.elim v 0, norm_zero]; norm_num
  cases rule <;> simp only [samplingMomentFactor_rule1, samplingMomentFactor_rule2,
    samplingMomentFactor_rule3, samplingMomentFactor_rule4, h0, integral_zero]

private lemma uniformMeasure_zero_one_abs_two_mul_sub_one_le {t : ℝ} (ht1 : t ≤ 1) :
    TauCeti.Probability.uniformMeasure 0 1 {x : ℝ | |2 * x - 1| ≤ t} = ENNReal.ofReal t := by
  rw [TauCeti.Probability.uniformMeasure_apply, sub_zero, ENNReal.ofReal_one, inv_one, one_mul]
  have hvol : ((1 + t) / 2) - ((1 - t) / 2) = t := by ring
  refine le_antisymm ((measure_mono ?_).trans_eq (by rw [Real.volume_Icc, hvol]))
    ((by rw [Real.volume_Ioo, hvol] :
      ENNReal.ofReal t = volume (Set.Ioo ((1 - t) / 2) ((1 + t) / 2))).trans_le (measure_mono ?_))
  · rintro x ⟨hx, -⟩; rw [Set.mem_ofPred_eq, abs_le] at hx; exact ⟨by linarith, by linarith⟩
  · rintro x ⟨hx1, hx2⟩
    exact ⟨by rw [Set.mem_ofPred_eq, abs_le]; exact ⟨by linarith, by linarith⟩,
      ⟨by linarith, by linarith⟩⟩

private lemma integral_norm_two_mul_sub_one_sq_unitUniformPiMeasure (d : ℕ) :
    (∫ w, ‖fun i : Fin d ↦ 2 * w i - 1‖ ^ 2 ∂unitUniformPiMeasure d) = (d : ℝ) / ((d : ℝ) + 2) := by
  let μ := unitUniformPiMeasure d
  let M (w : Fin d → ℝ) : ℝ := ‖fun i : Fin d ↦ 2 * w i - 1‖
  have hM_meas : Measurable M := by fun_prop
  have hM_le_one : ∀ᵐ w ∂μ, M w ≤ 1 := by
    filter_upwards [ae_forall_mem_Ioc_unitUniformPiMeasure d] with w hw
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by
      rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith [(hw i).1], by linarith [(hw i).2]⟩
  have hM_sq_int : Integrable (fun w ↦ M w ^ 2) μ := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) (hM_meas.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [hM_le_one] with w hw; rw [Real.norm_of_nonneg (sq_nonneg _)]
    simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) hw 2
  have hlayer := lintegral_comp_eq_lintegral_meas_lt_mul μ
    (Eventually.of_forall fun _ ↦ norm_nonneg _) hM_meas.aemeasurable (g := fun t : ℝ ↦ 2 * t)
    (fun _ _ ↦ (continuous_const.mul continuous_id).intervalIntegrable _ _)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t); linarith)
  have hlhs : (∫⁻ w, ENNReal.ofReal (∫ t in 0..M w, 2 * t) ∂μ) =
      ENNReal.ofReal (∫ w, M w ^ 2 ∂μ) := by
    simp_rw [show ∀ w, ∫ t in 0..M w, (2 : ℝ) * t = M w ^ 2 from fun w ↦ by
      rw [intervalIntegral.integral_const_mul, integral_id]; ring]
    exact (ofReal_integral_eq_lintegral_ofReal hM_sq_int
      (Eventually.of_forall fun w ↦ sq_nonneg (M w))).symm
  have htail_zero : ∫⁻ t in Set.Ioi (1 : ℝ), μ {w | t < M w} * ENNReal.ofReal (2 * t) = 0 := by
    have h1_zero : μ {w | 1 < M w} = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]; filter_upwards [hM_le_one] with _ hw using not_lt.mpr hw
    rw [setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
      rw [measure_mono_null (fun _ hw ↦ lt_trans (Set.mem_Ioi.mp ht) hw) h1_zero, zero_mul],
      lintegral_zero]
  have htail_Ioc : ∫⁻ t in Set.Ioc (0 : ℝ) 1, μ {w | t < M w} * ENNReal.ofReal (2 * t) =
      ENNReal.ofReal ((d : ℝ) / ((d : ℝ) + 2)) := by
    have hcongr : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
        μ {w | t < M w} * ENNReal.ofReal (2 * t) = ENNReal.ofReal (2 * t - 2 * t ^ (d + 1)) := by
      rintro t ⟨ht0, ht1⟩
      have hset : {w : Fin d → ℝ | M w ≤ t} =
          Set.univ.pi fun _ : Fin d ↦ {x : ℝ | |2 * x - 1| ≤ t} := by
        ext w; simp only [M, pi_norm_le_iff_of_nonneg ht0.le, Real.norm_eq_abs, Set.mem_ofPred_eq,
          Set.mem_pi, Set.mem_univ, forall_true_left]
      have hmeas_le : MeasurableSet {w : Fin d → ℝ | M w ≤ t} := by
        rw [hset]; exact MeasurableSet.univ_pi fun _ ↦ measurableSet_le (by fun_prop)
          measurable_const
      have hmu_le : μ {w | M w ≤ t} = ENNReal.ofReal (t ^ d) := by
        rw [hset, show μ = unitUniformPiMeasure d from rfl, unitUniformPiMeasure_def, Measure.pi_pi]
        simp_rw [uniformMeasure_zero_one_abs_two_mul_sub_one_le ht1]
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow ht0.le d]
      rw [show {w : Fin d → ℝ | t < M w} = {w | M w ≤ t}ᶜ by ext; simp,
        prob_compl_eq_one_sub hmeas_le, hmu_le, ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_sub _ (pow_nonneg ht0.le d),
        ← ENNReal.ofReal_mul (sub_nonneg.mpr (pow_le_one₀ ht0.le ht1))]
      congr 1; rw [pow_succ]; ring
    rw [setLIntegral_congr_fun measurableSet_Ioc hcongr]
    have hpoly_int : IntegrableOn (fun t : ℝ ↦ 2 * t - 2 * t ^ (d + 1)) (Set.Ioc 0 1) :=
      (by fun_prop : Continuous _).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hpoly_nn : 0 ≤ᵐ[volume.restrict (Set.Ioc (0 : ℝ) 1)] fun t ↦ 2 * t - 2 * t ^ (d + 1) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ⟨ht0, ht1⟩
      have hpow : t ^ (d + 1) ≤ t := by
        rw [pow_succ']; exact mul_le_of_le_one_right ht0.le (pow_le_one₀ ht0.le ht1)
      change (0 : ℝ) ≤ 2 * t - 2 * t ^ (d + 1); linarith
    rw [← ofReal_integral_eq_lintegral_ofReal hpoly_int hpoly_nn,
      ← intervalIntegral.integral_of_le zero_le_one]; congr 1
    rw [intervalIntegral.integral_sub
        ((by fun_prop : Continuous (fun x : ℝ ↦ 2 * x)).intervalIntegrable 0 1)
        ((by fun_prop : Continuous (fun x : ℝ ↦ 2 * x ^ (d + 1))).intervalIntegrable 0 1),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_id, integral_pow]
    simp only [one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero, Nat.cast_add, Nat.cast_one]
    field_simp [show ((d : ℝ) + 1 + 1) ≠ 0 by positivity, show (d : ℝ) + 2 ≠ 0 by positivity]; ring
  rw [hlhs, (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm,
    lintegral_union measurableSet_Ioi (Set.Ioc_disjoint_Ioi le_rfl),
    htail_Ioc, htail_zero, add_zero] at hlayer
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun w ↦ sq_nonneg (M w))
    (by positivity)).mp hlayer

/-- Exact closed-form evaluation $\kappa_{\mathrm{rule}, d} = 3d / (d + 2)$ for uniform rules
(`rule3`, `rule4`) in every dimension $d \in \mathbb{N}$. -/
theorem samplingMomentFactor_uniform_eq {rule : SamplingRule} (hr : rule = .rule3 ∨ rule = .rule4)
    (d : ℕ) : samplingMomentFactor rule d = 3 * (d : ℝ) / ((d : ℝ) + 2) := by
  have hfun : (fun w : Fin d → ℝ ↦ ‖uniformRescale w‖ ^ 2) =
      fun w ↦ 3 * ‖fun i : Fin d ↦ 2 * w i - 1‖ ^ 2 := by
    ext w; rw [show uniformRescale w = Real.sqrt 3 • (fun i : Fin d ↦ 2 * w i - 1) by
        ext i; simp [Pi.smul_apply],
      norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg 3), mul_pow, Real.sq_sqrt (by norm_num)]
  rcases hr with rfl | rfl <;>
    simp only [samplingMomentFactor_rule3, samplingMomentFactor_rule4, hfun, integral_const_mul,
      integral_norm_two_mul_sub_one_sq_unitUniformPiMeasure, mul_div_assoc]

/-- Uniform upper bound $\kappa_{\mathrm{rule}, d} \le 3$ for uniform rules (`rule3`, `rule4`). -/
theorem samplingMomentFactor_le_three_of_uniform {rule : SamplingRule}
    (hr : rule = .rule3 ∨ rule = .rule4) (d : ℕ) : samplingMomentFactor rule d ≤ 3 := by
  rw [samplingMomentFactor_uniform_eq hr d, div_le_iff₀ (by positivity)]; linarith

private lemma integral_coord_sq_stdGaussianPiMeasure {d : ℕ} (i : Fin d) :
    ∫ x : Fin d → ℝ, (x i) ^ 2 ∂stdGaussianPiMeasure d = 1 := by
  have hm := integral_map (μ := stdGaussianPiMeasure d) (φ := fun x : Fin d → ℝ ↦ x i)
    (f := fun y : ℝ ↦ y ^ 2) (measurable_pi_apply i).aemeasurable (by fun_prop)
  rw [← hm, map_eval_stdGaussianPiMeasure i, TauCeti.Probability.integral_sq_gaussianReal 0 1]
  norm_num

/-- In scalar dimension $d = 1$, `Papers.arxiv_2211_05496.samplingMomentFactor rule 1 = 1` for all
four rules. -/
theorem samplingMomentFactor_one (rule : SamplingRule) : samplingMomentFactor rule 1 = 1 := by
  have hgauss : ∫ x : Fin 1 → ℝ, ‖x‖ ^ 2 ∂stdGaussianPiMeasure 1 = 1 := by
    have hnorm : (fun x : Fin 1 → ℝ ↦ ‖x‖ ^ 2) = fun x ↦ (x 0) ^ 2 := by
      ext x; rw [le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun i ↦ by
        rw [Subsingleton.elim i 0, Real.norm_eq_abs])
        (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x 0), sq_abs]
    rw [hnorm, integral_coord_sq_stdGaussianPiMeasure 0]
  cases rule <;> [exact hgauss; exact hgauss;
    (rw [samplingMomentFactor_uniform_eq (Or.inl rfl) 1]; norm_num);
    (rw [samplingMomentFactor_uniform_eq (Or.inr rfl) 1]; norm_num)]

private lemma gaussianReal_std_Ioo_ne_zero {a b : ℝ} (hab : a < b) :
    gaussianReal 0 1 (Set.Ioo a b) ≠ 0 := fun hzero ↦
  (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' <| by
    rw [← Real.volume_Ioo]; exact gaussianReal_absolutelyContinuous' 0 one_ne_zero hzero

/-- Multi-dimensional sup-norm excess: for every $d \ge 2$ and every `rule`,
`1 < samplingMomentFactor rule d`. -/
theorem one_lt_samplingMomentFactor_of_two_le {d : ℕ} (hd : 2 ≤ d) (rule : SamplingRule) :
    1 < samplingMomentFactor rule d := by
  have hgauss : 1 < ∫ z : Fin d → ℝ, ‖z‖ ^ 2 ∂stdGaussianPiMeasure d := by
    let μ := stdGaussianPiMeasure d
    let i₀ : Fin d := ⟨0, by omega⟩; let i₁ : Fin d := ⟨1, by omega⟩
    have hi₁₀ : i₁ ≠ i₀ := fun h ↦ Nat.one_ne_zero (congrArg Fin.val h)
    let δ (z : Fin d → ℝ) : ℝ := max 0 ((z i₁) ^ 2 - (z i₀) ^ 2)
    have hδ_int : Integrable δ μ := by
      refine Integrable.mono' (integrable_coord_sq_stdGaussianPiMeasure i₁) (by fun_prop)
        (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_of_nonneg (le_max_left 0 _)]
      exact max_le (sq_nonneg _) (sub_le_self _ (sq_nonneg _))
    have hpw (z : Fin d → ℝ) : (z i₀) ^ 2 + δ z ≤ ‖z‖ ^ 2 := by
      have hc (j : Fin d) : (z j) ^ 2 ≤ ‖z‖ ^ 2 := by
        simpa only [Real.norm_eq_abs, sq_abs] using
          pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm z j) 2
      rcases le_total 0 ((z i₁) ^ 2 - (z i₀) ^ 2) with hle | hle
      · simp only [δ, max_eq_right hle]; linarith [hc i₁]
      · simp only [δ, max_eq_left hle, add_zero]; exact hc i₀
    let S : Set (Fin d → ℝ) := Set.univ.pi fun i : Fin d ↦
      if i = i₀ then Set.Ioo (-1 : ℝ) 1 else Set.Ioo (2 : ℝ) 3
    have hS_meas : MeasurableSet S := MeasurableSet.univ_pi fun _ ↦ by
      split_ifs <;> exact measurableSet_Ioo
    have hS_ne : μ S ≠ 0 := by
      rw [show μ = stdGaussianPiMeasure d from rfl, stdGaussianPiMeasure_def, Measure.pi_pi]
      exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦ by
        split_ifs <;> exact gaussianReal_std_Ioo_ne_zero (by norm_num)
    have hS_pos : 0 < μ.real S := ENNReal.toReal_pos hS_ne (measure_ne_top μ S)
    have hind_le (z : Fin d → ℝ) : S.indicator (fun _ ↦ (3 : ℝ)) z ≤ δ z := by
      by_cases hz : z ∈ S
      · rw [Set.indicator_of_mem hz]
        have hz0 : z i₀ ∈ Set.Ioo (-1 : ℝ) 1 := by
          simpa only [S, Set.mem_pi, Set.mem_univ, ↓reduceIte, true_implies] using hz i₀
        have hz1 : z i₁ ∈ Set.Ioo (2 : ℝ) 3 := by
          simpa only [S, hi₁₀, ↓reduceIte] using hz i₁ (Set.mem_univ i₁)
        exact le_trans (by nlinarith [hz0.1, hz0.2, hz1.1]) (le_max_right 0 _)
      · rw [Set.indicator_of_notMem hz]; exact le_max_left 0 _
    have hmono := integral_mono ((integrable_const (3 : ℝ)).indicator hS_meas) hδ_int hind_le
    rw [integral_indicator_const _ hS_meas, smul_eq_mul] at hmono
    have hsum_le := integral_mono (f := fun z ↦ (z i₀) ^ 2 + δ z)
      ((integrable_coord_sq_stdGaussianPiMeasure i₀).add hδ_int)
      (integrable_norm_sq_stdGaussianPiMeasure d) hpw
    rw [integral_add (integrable_coord_sq_stdGaussianPiMeasure i₀) hδ_int,
      integral_coord_sq_stdGaussianPiMeasure i₀] at hsum_le
    linarith
  cases rule <;> [exact hgauss; exact hgauss;
    (rw [samplingMomentFactor_uniform_eq (Or.inl rfl) d, lt_div_iff₀ (by positivity)];
      linarith [show (2 : ℝ) ≤ (d : ℝ) from Nat.ofNat_le_cast.mpr hd]);
    (rw [samplingMomentFactor_uniform_eq (Or.inr rfl) d, lt_div_iff₀ (by positivity)];
      linarith [show (2 : ℝ) ≤ (d : ℝ) from Nat.ofNat_le_cast.mpr hd])]

private lemma exists_gt_integral_norm_sub_const_sq_stdGaussianPiMeasure (c C : ℝ) :
    ∃ d ≥ 2, C < ∫ z, ‖z - Function.const (Fin d) c‖ ^ 2 ∂stdGaussianPiMeasure d := by
  let R : ℝ := |C| + 2
  have hR_pos : 0 < R := by positivity
  let a : ℝ := R + c; let q : ℝ := (gaussianReal 0 1).real (Set.Iic a)
  have hq_nn : 0 ≤ q := measureReal_nonneg
  have hq_lt_one : q < 1 := by
    have hsum := measureReal_union (Set.Iic_disjoint_Ioi (a := a) le_rfl) measurableSet_Ioi
      (μ := gaussianReal 0 1)
    rw [Set.Iic_union_Ioi, probReal_univ] at hsum
    have hIoi_ne : gaussianReal 0 1 (Set.Ioi a) ≠ 0 :=
      ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.mpr (gaussianReal_std_Ioo_ne_zero (lt_add_one a)))
        (measure_mono (Set.Ioo_subset_Ioi_self : Set.Ioo a (a + 1) ⊆ Set.Ioi a)))
    have hIoi_pos : 0 < (gaussianReal 0 1).real (Set.Ioi a) :=
      ENNReal.toReal_pos hIoi_ne (measure_ne_top _ _)
    linarith
  obtain ⟨d₀, hd₀⟩ := Metric.tendsto_atTop.mp
    (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt_one) ((1 : ℝ) / 2) (by norm_num)
  let d : ℕ := max 2 d₀
  refine ⟨d, le_max_left 2 d₀, ?_⟩
  have hqd_lt : q ^ d < 1 / 2 := by
    have hdist := hd₀ d (le_max_right 2 d₀)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hq_nn d)] at hdist
  let A : Set (Fin d → ℝ) := Set.univ.pi fun _ : Fin d ↦ Set.Iic a
  have hA_meas : MeasurableSet A := MeasurableSet.univ_pi fun _ ↦ measurableSet_Iic
  have hA_real : (stdGaussianPiMeasure d).real A = q ^ d := by
    rw [Measure.real, stdGaussianPiMeasure_def, Measure.pi_pi, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow]; rfl
  have hprob : (1 : ℝ) / 2 < (stdGaussianPiMeasure d).real Aᶜ := by
    rw [probReal_compl_eq_one_sub hA_meas, hA_real]; linarith
  have hind_le (z : Fin d → ℝ) :
      Aᶜ.indicator (fun _ ↦ R ^ 2) z ≤ ‖z - Function.const (Fin d) c‖ ^ 2 := by
    by_cases hz : z ∈ Aᶜ
    · rw [Set.indicator_of_mem hz]
      simp only [A, Set.mem_compl_iff, Set.mem_pi, Set.mem_univ, Set.mem_Iic,
        forall_true_left, not_forall, not_le] at hz
      obtain ⟨i, hi⟩ := hz
      have hc_le : R ≤ ‖(z - Function.const (Fin d) c) i‖ := by
        rw [Pi.sub_apply, Function.const_apply, Real.norm_eq_abs]
        exact (by linarith : R ≤ z i - c).trans (le_abs_self _)
      exact pow_le_pow_left₀ hR_pos.le (hc_le.trans (norm_le_pi_norm _ i)) 2
    · rw [Set.indicator_of_notMem hz]; exact sq_nonneg _
  have hmono := integral_mono ((integrable_const (R ^ 2)).indicator hA_meas.compl)
    (integrable_norm_sub_const_sq_stdGaussianPiMeasure c d) hind_le
  rw [integral_indicator_const _ hA_meas.compl, smul_eq_mul] at hmono
  have hR_sq : 2 * (C + 1) ≤ R ^ 2 := by dsimp only [R]; nlinarith [le_abs_self C, abs_nonneg C]
  nlinarith

/-- Unbounded dimension growth of the Gaussian sup-norm second moment: for every $C \in \mathbb{R}$,
there exists $d \ge 2$ with $C < \mathrm{samplingMomentFactor}\;\mathrm{.rule1}\;d$. -/
theorem exists_gt_samplingMomentFactor_rule1 (C : ℝ) :
    ∃ d ≥ 2, C < samplingMomentFactor .rule1 d := by
  obtain ⟨d, hd, hC⟩ := exists_gt_integral_norm_sub_const_sq_stdGaussianPiMeasure 0 C
  exact ⟨d, hd, by simpa only [samplingMomentFactor_rule1, Function.const_zero, sub_zero] using hC⟩

/-- Unbounded dimension growth of $\int \|z - \mathbf{1}\|_\infty^2 \, d\mathcal{N}(0, 1)^{\otimes
d}$: for every $C \in \mathbb{R}$, there exists $d \ge 2$ with
$C < \int \|z - 1\|^2 \, d(\mathrm{stdGaussianPiMeasure}\;d)$. -/
theorem exists_gt_integral_norm_sub_one_sq_stdGaussianPiMeasure (C : ℝ) :
    ∃ d ≥ 2, C < ∫ z, ‖z - 1‖ ^ 2 ∂stdGaussianPiMeasure d :=
  exists_gt_integral_norm_sub_const_sq_stdGaussianPiMeasure 1 C

end SamplingMomentFactor

/-! ### 4. Mutually Independent Sampling Draws and Step-Independence of `spararealSamplingIter` -/

section IndependentSamplingDrawsDefs
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {rule : SamplingRule}
  {raw : ℕ → ℕ → Ω → Fin d → ℝ}

/-- Mutually independent raw-noise draw hypothesis across all $(k, n) \in \mathbb{N} \times
\mathbb{N}$ under $P$: `Function.uncurry raw` is mutually independent and each `raw k n` satisfies
`HasSamplingNoiseLaw P rule (raw k n)`. -/
@[expose] def HasIndependentSamplingDraws (P : Measure Ω) (rule : SamplingRule)
    (raw : ℕ → ℕ → Ω → Fin d → ℝ) : Prop :=
  ProbabilityTheory.iIndepFun (Function.uncurry raw) P ∧ ∀ k n, HasSamplingNoiseLaw P rule (raw k n)

lemma hasIndependentSamplingDraws_def (P : Measure Ω) (rule : SamplingRule)
    (raw : ℕ → ℕ → Ω → Fin d → ℝ) : HasIndependentSamplingDraws P rule raw =
      (ProbabilityTheory.iIndepFun (Function.uncurry raw) P ∧
        ∀ k n, HasSamplingNoiseLaw P rule (raw k n)) := by rfl

@[grind =] lemma hasIndependentSamplingDraws_iff (P : Measure Ω) (rule : SamplingRule)
    (raw : ℕ → ℕ → Ω → Fin d → ℝ) : HasIndependentSamplingDraws P rule raw ↔
      ProbabilityTheory.iIndepFun (Function.uncurry raw) P ∧
        ∀ k n, HasSamplingNoiseLaw P rule (raw k n) := by exact Iff.rfl

lemma HasIndependentSamplingDraws.iIndepFun (h : HasIndependentSamplingDraws P rule raw) :
    ProbabilityTheory.iIndepFun (Function.uncurry raw) P := h.1
lemma HasIndependentSamplingDraws.hasSamplingNoiseLaw (h : HasIndependentSamplingDraws P rule raw)
    (k n : ℕ) : HasSamplingNoiseLaw P rule (raw k n) := h.2 k n
lemma HasIndependentSamplingDraws.measurable (h : HasIndependentSamplingDraws P rule raw)
    (k n : ℕ) : Measurable (raw k n) := (h.hasSamplingNoiseLaw k n).measurable
lemma HasIndependentSamplingDraws.measurable_uncurry (h : HasIndependentSamplingDraws P rule raw)
    (p : ℕ × ℕ) : Measurable (Function.uncurry raw p) := h.measurable p.1 p.2

end IndependentSamplingDrawsDefs
end Papers.arxiv_2211_05496
end

public section
open MeasureTheory ProbabilityTheory
namespace Papers.arxiv_2211_05496

section CanonicalSamplingSpace

/-- Canonical infinite-product probability measure on `ℕ × ℕ → Fin d → ℝ` modeling mutually
independent raw sampling draws across all sweeps and time slices. -/
noncomputable def samplingDrawMeasure (rule : SamplingRule) (d : ℕ) :
    Measure (ℕ × ℕ → Fin d → ℝ) :=
  Measure.infinitePi fun _ : ℕ × ℕ ↦ singleDrawMeasure rule d

lemma samplingDrawMeasure_def (rule : SamplingRule) (d : ℕ) :
    samplingDrawMeasure rule d = Measure.infinitePi fun _ : ℕ × ℕ ↦ match rule with
      | .rule1 | .rule2 => stdGaussianPiMeasure d | .rule3 | .rule4 => unitUniformPiMeasure d := by
  cases rule <;> rfl

@[simp, grind =] lemma samplingDrawMeasure_rule1 (d : ℕ) :
    samplingDrawMeasure .rule1 d = Measure.infinitePi fun _ : ℕ × ℕ ↦ stdGaussianPiMeasure d := by
  rw [samplingDrawMeasure_def]

@[simp, grind =] lemma samplingDrawMeasure_rule2 (d : ℕ) :
    samplingDrawMeasure .rule2 d = Measure.infinitePi fun _ : ℕ × ℕ ↦ stdGaussianPiMeasure d := by
  rw [samplingDrawMeasure_def]

@[simp, grind =] lemma samplingDrawMeasure_rule3 (d : ℕ) :
    samplingDrawMeasure .rule3 d = Measure.infinitePi fun _ : ℕ × ℕ ↦ unitUniformPiMeasure d := by
  rw [samplingDrawMeasure_def]

@[simp, grind =] lemma samplingDrawMeasure_rule4 (d : ℕ) :
    samplingDrawMeasure .rule4 d = Measure.infinitePi fun _ : ℕ × ℕ ↦ unitUniformPiMeasure d := by
  rw [samplingDrawMeasure_def]

/-- `Papers.arxiv_2211_05496.samplingDrawMeasure rule d` is a probability measure for all `rule`
and $d$. -/
instance isProbabilityMeasure_samplingDrawMeasure (rule : SamplingRule) (d : ℕ) :
    IsProbabilityMeasure (samplingDrawMeasure rule d) := by
  dsimp [samplingDrawMeasure]; infer_instance

/-- Coordinate evaluations `(k, n) ↦ (ω ↦ ω (k, n))` on `samplingDrawMeasure rule d` satisfy
`Papers.arxiv_2211_05496.HasIndependentSamplingDraws`. -/
theorem hasIndependentSamplingDraws_eval (rule : SamplingRule) (d : ℕ) :
    HasIndependentSamplingDraws (samplingDrawMeasure rule d) rule (fun k n ω ↦ ω (k, n)) := by
  refine ⟨?_, fun k n ↦ ?_⟩
  · rw [show Function.uncurry (fun k n (ω : ℕ × ℕ → Fin d → ℝ) ↦ ω (k, n)) =
        fun (p : ℕ × ℕ) (ω : ℕ × ℕ → Fin d → ℝ) ↦ ω p by ext p ω; cases p; rfl]
    exact ProbabilityTheory.iIndepFun_infinitePi
      (P := fun _ : ℕ × ℕ ↦ singleDrawMeasure rule d) (X := fun _ x ↦ x) (fun _ ↦ measurable_id)
  · have hmap := (_root_.measurePreserving_eval_infinitePi
      (fun _ : ℕ × ℕ ↦ singleDrawMeasure rule d) (k, n)).map_eq
    have hmeas : Measurable (fun ω : ℕ × ℕ → Fin d → ℝ ↦ ω (k, n)) := measurable_pi_apply (k, n)
    cases rule <;> [exact isStdGaussianVec_of_map_eq hmeas hmap;
      exact isStdGaussianVec_of_map_eq hmeas hmap;
      exact isUnitUniformVec_of_map_eq hmeas hmap;
      exact isUnitUniformVec_of_map_eq hmeas hmap]

/-- Positive existence witness for `Papers.arxiv_2211_05496.HasIndependentSamplingDraws` in
dimension $d$. -/
theorem exists_hasIndependentSamplingDraws (rule : SamplingRule) (d : ℕ) :
    ∃ (P : Measure (ℕ × ℕ → Fin d → ℝ)) (raw : ℕ → ℕ → (ℕ × ℕ → Fin d → ℝ) → Fin d → ℝ),
      IsProbabilityMeasure P ∧ HasIndependentSamplingDraws P rule raw :=
  ⟨samplingDrawMeasure rule d, fun k n ω ↦ ω (k, n),
    inferInstance, hasIndependentSamplingDraws_eval rule d⟩

/-- Negative existence witness for `Papers.arxiv_2211_05496.HasIndependentSamplingDraws` on
`Fin d → ℝ` ($d \ge 1$). -/
theorem exists_not_hasIndependentSamplingDraws {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (rule : SamplingRule) {d : ℕ} (hd : 1 ≤ d) :
    ∃ raw : ℕ → ℕ → Ω → Fin d → ℝ,
      (∀ k n, Measurable (raw k n)) ∧ ¬ HasIndependentSamplingDraws P rule raw :=
  ⟨fun _ _ _ ↦ 0, fun _ _ ↦ measurable_const,
    fun h ↦ not_hasSamplingNoiseLaw_const_zero rule hd (h.hasSamplingNoiseLaw 0 0)⟩

end CanonicalSamplingSpace

section StepIndependence

/-- Any fine propagator `F` satisfying `HasCoarseDefectBound G F C₁ ΔT p` relative to an
`L_G`-Lipschitz coarse propagator `G` is automatically `(C₁ * ΔT ^ (p + 1) + L_G)`-Lipschitz. -/
theorem HasCoarseDefectBound.hasPropagatorLipschitz_fine {E : Type*} [SeminormedAddCommGroup E]
    {G F : E → E} {C₁ L_G ΔT : ℝ} {p : ℕ}
    (hDefect : HasCoarseDefectBound G F C₁ ΔT p) (hLipG : HasPropagatorLipschitz G L_G) :
    HasPropagatorLipschitz F (C₁ * ΔT ^ (p + 1) + L_G) := by
  rw [hasPropagatorLipschitz_iff]
  refine ⟨add_pos (mul_pos hDefect.c₁_pos (pow_pos hDefect.step_pos _)) hLipG.pos, fun u v ↦ ?_⟩
  rw [show F u - F v = ((F u - G u) - (F v - G v)) + (G u - G v) by abel]
  exact (norm_add_le _ _).trans
    ((add_le_add (hDefect.norm_defect_sub_le u v) (hLipG.norm_sub_le u v)).trans_eq (by ring))

private lemma continuous_of_lip {E : Type*} [SeminormedAddCommGroup E] {G : E → E} {L : ℝ}
    (hLip : HasPropagatorLipschitz G L) : Continuous G :=
  ((hasPropagatorLipschitz_iff_lipschitzWith G hLip.pos).mp hLip).continuous

private lemma continuous_samplingStd {d : ℕ} {G : (Fin d → ℝ) → (Fin d → ℝ)} (hG : Continuous G) :
    Continuous (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ samplingStd G p.1 p.2) :=
  continuous_pi fun i ↦ by
    simp only [samplingStd_apply]
    exact (((continuous_apply i).comp (hG.comp continuous_fst)).sub
      ((continuous_apply i).comp (hG.comp continuous_snd))).abs

private lemma spararealSamplingIter_congr_draws {d : ℕ} {Ω₁ Ω₂ : Type*} (rule : SamplingRule)
    (G F : (Fin d → ℝ) → (Fin d → ℝ)) (u₀ : Fin d → ℝ)
    (raw₁ : ℕ → ℕ → Ω₁ → Fin d → ℝ) (raw₂ : ℕ → ℕ → Ω₂ → Fin d → ℝ) (ω₁ : Ω₁) (ω₂ : Ω₂) :
    ∀ k n : ℕ, (∀ q ∈ Finset.range k ×ˢ Finset.range n, raw₁ q.1 q.2 ω₁ = raw₂ q.1 q.2 ω₂) →
      spararealSamplingIter rule G F u₀ raw₁ k n ω₁ =
        spararealSamplingIter rule G F u₀ raw₂ k n ω₂ := by
  intro k; induction k using Nat.twoStepInduction with
  | zero => intro _ _; simp
  | one => intro _ _; simp
  | more m ih0 ih1 =>
    intro n hf; induction n with
    | zero => simp
    | succ r ihr =>
      rw [spararealSamplingIter_succ_iter_succ_slice rule G F u₀ raw₁ (Nat.le_add_left 1 m) r ω₁,
        spararealSamplingIter_succ_iter_succ_slice rule G F u₀ raw₂ (Nat.le_add_left 1 m) r ω₂,
        Nat.add_sub_cancel]
      have sub_eq {j s : ℕ} (hj : j ≤ m + 2) (hs : s ≤ r + 1) :
          ∀ q ∈ Finset.range j ×ˢ Finset.range s, raw₁ q.1 q.2 ω₁ = raw₂ q.1 q.2 ω₂ :=
        fun q hq ↦ hf q (by
          simp only [Finset.mem_product, Finset.mem_range] at hq ⊢; exact ⟨by omega, by omega⟩)
      rw [ihr (sub_eq le_rfl (Nat.le_succ r)), ih1 r (sub_eq (Nat.le_succ _) (Nat.le_succ r)),
        ih0 (r - 1) (sub_eq (by omega) (by omega)), ih1 (r - 1) (sub_eq (by omega) (by omega))]
      split_ifs with hlt
      · rw [hf (m + 1, r) (by simp)]
      · rfl

private lemma measurable_spararealSamplingIter_of_measurable {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] (rule : SamplingRule) {G F : (Fin d → ℝ) → (Fin d → ℝ)} (u₀ : Fin d → ℝ)
    {raw : ℕ → ℕ → Ω → Fin d → ℝ} (hG : Continuous G) (hF : Continuous F)
    (hraw : ∀ j m, Measurable (raw j m)) :
    ∀ k n : ℕ, Measurable (spararealSamplingIter rule G F u₀ raw k n) := by
  have hStd := continuous_samplingStd hG; have hNoise := continuous_samplingNoiseVec (d := d) rule
  have hconst_of {g : Ω → Fin d → ℝ} (c : Fin d → ℝ) (hc : ∀ ω, g ω = c) : Measurable g := by
    rw [show g = fun _ ↦ c from funext hc]; exact measurable_const
  intro k; induction k using Nat.twoStepInduction with
  | zero => intro n; exact hconst_of _ (spararealSamplingIter_zero_iter rule G F u₀ raw n)
  | one => intro n; exact hconst_of _ (spararealSamplingIter_one_iter rule G F u₀ raw n)
  | more m ih0 ih1 =>
    intro n; induction n with
    | zero => exact hconst_of _ (spararealSamplingIter_zero_slice rule G F u₀ raw (m + 2))
    | succ r ihr =>
      let U := spararealSamplingIter rule G F u₀ raw
      let α (ω : Ω) := sampledAlpha rule G F (U m (r - 1) ω) (U (m + 1) (r - 1) ω)
        (U (m + 1) r ω) (raw (m + 1) r ω)
      have hstep : U (m + 2) (r + 1) = fun ω ↦ G (U (m + 2) r ω) +
          (F (U (m + 1) r ω) - G (U (m + 1) r ω)) +
          if m + 1 < r then sampledPerturbation G F (U (m + 1) r ω) (α ω) else 0 := by
        ext1 ω; simpa only [U, α, Nat.add_sub_cancel] using
          spararealSamplingIter_succ_iter_succ_slice rule G F u₀ raw (Nat.le_add_left 1 m) r ω
      change Measurable (U (m + 2) (r + 1)); rw [hstep]
      have hm_def := (hF.measurable.comp (ih1 r)).sub (hG.measurable.comp (ih1 r))
      refine ((hG.measurable.comp ihr).add hm_def).add ?_
      by_cases hlt : m + 1 < r
      · simp only [hlt, ↓reduceIte, sampledPerturbation_def]
        have hm_scaled := (hStd.measurable.comp ((ih1 (r - 1)).prodMk (ih0 (r - 1)))).mul
          (hNoise.measurable.comp (hraw (m + 1) r))
        have hm_alpha : Measurable α := by
          cases rule <;> simp only [α, sampledAlpha_rule1, sampledAlpha_rule2,
            sampledAlpha_rule3, sampledAlpha_rule4] <;> [
            exact (hF.measurable.comp (ih0 (r - 1))).add hm_scaled;
            exact (ih1 r).add hm_scaled;
            exact (hF.measurable.comp (ih0 (r - 1))).add hm_scaled;
            exact (ih1 r).add hm_scaled]
        exact ((hF.measurable.comp hm_alpha).sub (hG.measurable.comp hm_alpha)).sub hm_def
      · simp only [hlt, ↓reduceIte]; exact measurable_const

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {rule : SamplingRule}
  {G F : (Fin d → ℝ) → (Fin d → ℝ)} (u₀ : Fin d → ℝ) {raw : ℕ → ℕ → Ω → Fin d → ℝ}
  {C₁ L_G ΔT : ℝ} {p : ℕ}

/-- Under `HasCoarseDefectBound G F C₁ ΔT p`, `HasPropagatorLipschitz G L_G`, and
`HasIndependentSamplingDraws P rule raw` (without assuming an independent Lipschitz bound on `F`),
every state-dependent SParareal iterate `spararealSamplingIter rule G F u₀ raw k n` is
measurable. -/
theorem measurable_spararealSamplingIter (hDefect : HasCoarseDefectBound G F C₁ ΔT p)
    (hLipG : HasPropagatorLipschitz G L_G) (hDraws : HasIndependentSamplingDraws P rule raw)
    (k n : ℕ) : Measurable (spararealSamplingIter rule G F u₀ raw k n) :=
  measurable_spararealSamplingIter_of_measurable rule u₀ (continuous_of_lip hLipG)
    (continuous_of_lip (hDefect.hasPropagatorLipschitz_fine hLipG)) hDraws.measurable k n

/-- Step-independence for state-dependent SParareal: for all $k, n \in \mathbb{N}$ (in particular
for $k \ge 1$), the triple $(U^{k-1}_{n-1}, U^k_{n-1}, U^k_n)$ is independent of `raw k n`. -/
theorem indepFun_spararealSamplingIter_raw (hDefect : HasCoarseDefectBound G F C₁ ΔT p)
    (hLipG : HasPropagatorLipschitz G L_G) (hDraws : HasIndependentSamplingDraws P rule raw)
    (k n : ℕ) : IndepFun (fun ω ↦ (spararealSamplingIter rule G F u₀ raw (k - 1) (n - 1) ω,
      spararealSamplingIter rule G F u₀ raw k (n - 1) ω,
      spararealSamplingIter rule G F u₀ raw k n ω)) (raw k n) P := by
  classical
  let S : Finset (ℕ × ℕ) := Finset.range k ×ˢ Finset.range n; let T : Finset (ℕ × ℕ) := {(k, n)}
  have hdisj : Disjoint S T := Finset.disjoint_singleton_right.mpr fun hmem ↦ by
    simp only [S, Finset.mem_product, Finset.mem_range] at hmem; exact Nat.lt_irrefl k hmem.1
  have hST := iIndepFun.indepFun_finset S T hdisj hDraws.iIndepFun hDraws.measurable_uncurry
  let rawS (j m : ℕ) (x : (q : S) → Fin d → ℝ) : Fin d → ℝ :=
    if hq : (j, m) ∈ S then x ⟨(j, m), hq⟩ else 0
  have hrawS_m (j m : ℕ) : Measurable (rawS j m) := by
    dsimp only [rawS]; by_cases hq : (j, m) ∈ S <;> simp only [hq, ↓reduceDIte]
    · exact measurable_pi_apply (⟨(j, m), hq⟩ : S)
    · exact measurable_const
  have hmS := measurable_spararealSamplingIter_of_measurable rule u₀ (continuous_of_lip hLipG)
    (continuous_of_lip (hDefect.hasPropagatorLipschitz_fine hLipG)) hrawS_m
  let ψ (x : (q : S) → Fin d → ℝ) := (spararealSamplingIter rule G F u₀ rawS (k - 1) (n - 1) x,
    spararealSamplingIter rule G F u₀ rawS k (n - 1) x,
    spararealSamplingIter rule G F u₀ rawS k n x)
  have hψ_m : Measurable ψ := (hmS (k - 1) (n - 1)).prodMk ((hmS k (n - 1)).prodMk (hmS k n))
  have hcomp_left : ψ ∘ (fun ω (i : S) ↦ Function.uncurry raw i.1 ω) =
      fun ω ↦ (spararealSamplingIter rule G F u₀ raw (k - 1) (n - 1) ω,
        spararealSamplingIter rule G F u₀ raw k (n - 1) ω,
        spararealSamplingIter rule G F u₀ raw k n ω) := by
    ext1 ω
    have hext {j m : ℕ} (hj : j ≤ k) (hm : m ≤ n) :
        spararealSamplingIter rule G F u₀ rawS j m (fun i : S ↦ Function.uncurry raw i.1 ω) =
          spararealSamplingIter rule G F u₀ raw j m ω :=
      spararealSamplingIter_congr_draws rule G F u₀ rawS raw _ ω j m fun q hq ↦ by
        have hqS : q ∈ S := by
          simp only [S, Finset.mem_product, Finset.mem_range] at hq ⊢
          exact ⟨lt_of_lt_of_le hq.1 hj, lt_of_lt_of_le hq.2 hm⟩
        simp only [rawS, hqS, ↓reduceDIte, Function.uncurry_def]
    simp only [ψ, Function.comp_apply, hext (Nat.sub_le k 1) (Nat.sub_le n 1),
      hext le_rfl (Nat.sub_le n 1), hext le_rfl le_rfl]
  let ptT : T := ⟨(k, n), Finset.mem_singleton_self _⟩
  simpa only [hcomp_left, ptT, Function.comp_def, Function.uncurry_apply_pair] using
    hST.comp hψ_m (measurable_pi_apply ptT)

end StepIndependence

section SamplingMomentsAndIntegrability
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {rule : SamplingRule} {G F : (Fin d → ℝ) → (Fin d → ℝ)} {u₀ : Fin d → ℝ}
  {raw : ℕ → ℕ → Ω → Fin d → ℝ} {C₁ L_G ΔT : ℝ} {p : ℕ}

private lemma had_int_and_le (hDefect : HasCoarseDefectBound G F C₁ ΔT p)
    (hLipG : HasPropagatorLipschitz G L_G) (hDraws : HasIndependentSamplingDraws P rule raw)
    (k n : ℕ)
    (hInt_c : Integrable (fun ω ↦ ‖spararealSamplingIter rule G F u₀ raw k (n - 1) ω‖ ^ 2) P)
    (hInt_p : Integrable
      (fun ω ↦ ‖spararealSamplingIter rule G F u₀ raw (k - 1) (n - 1) ω‖ ^ 2) P) :
    let U := spararealSamplingIter rule G F u₀ raw
    Integrable (fun ω ↦ ‖samplingStd G (U k (n - 1) ω) (U (k - 1) (n - 1) ω) *
        samplingNoiseVec rule (raw k n ω)‖ ^ 2) P ∧
      (∫ ω, ‖samplingStd G (U k (n - 1) ω) (U (k - 1) (n - 1) ω) *
          samplingNoiseVec rule (raw k n ω)‖ ^ 2 ∂P) ≤
        samplingMomentFactor rule d * L_G ^ 2 *
          ∫ ω, ‖U k (n - 1) ω - U (k - 1) (n - 1) ω‖ ^ 2 ∂P := by
  intro U; let A := U k (n - 1); let B := U (k - 1) (n - 1)
  have hA_m : Measurable A := measurable_spararealSamplingIter u₀ hDefect hLipG hDraws k (n - 1)
  have hB_m : Measurable B :=
    measurable_spararealSamplingIter u₀ hDefect hLipG hDraws (k - 1) (n - 1)
  have hsub_int := integrable_norm_sq_sub_pair hA_m.aestronglyMeasurable hB_m.aestronglyMeasurable
    hInt_c hInt_p
  let X (ω : Ω) : ℝ := L_G ^ 2 * ‖A ω - B ω‖ ^ 2
  let Y (ω : Ω) : ℝ := ‖samplingNoiseVec rule (raw k n ω)‖ ^ 2
  have hX_int : Integrable X P := hsub_int.const_mul (L_G ^ 2)
  have hY_int : Integrable Y P :=
    (hDraws.hasSamplingNoiseLaw k n).integrable_norm_samplingNoiseVec_sq
  have hφ : Measurable (fun q : (Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ) ↦
      L_G ^ 2 * ‖q.2.1 - q.1‖ ^ 2) :=
    (continuous_const.mul (((continuous_snd.fst.sub continuous_fst).norm).pow 2)).measurable
  have hind_XY : IndepFun X Y P :=
    (indepFun_spararealSamplingIter_raw u₀ hDefect hLipG hDraws k n).comp hφ
      (((continuous_samplingNoiseVec rule).norm.pow 2).measurable)
  have hXY_int : Integrable (fun ω ↦ X ω * Y ω) P := hind_XY.integrable_mul hX_int hY_int
  have hH_meas : Measurable (fun ω ↦
      ‖samplingStd G (A ω) (B ω) * samplingNoiseVec rule (raw k n ω)‖ ^ 2) :=
    ((((continuous_samplingStd (continuous_of_lip hLipG)).measurable.comp
      (hA_m.prodMk hB_m)).mul
      ((measurable_samplingNoiseVec rule).comp (hDraws.measurable k n))).norm).pow_const 2
  have hpw (ω : Ω) :
      ‖samplingStd G (A ω) (B ω) * samplingNoiseVec rule (raw k n ω)‖ ^ 2 ≤ X ω * Y ω := by
    have hle := (norm_samplingStd_mul_le G (A ω) (B ω) (samplingNoiseVec rule (raw k n ω))).trans
      (mul_le_mul_of_nonneg_right (hLipG.norm_sub_le (A ω) (B ω)) (norm_nonneg _))
    exact (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans_eq (by dsimp only [X, Y]; ring)
  have hH_int : Integrable
      (fun ω ↦ ‖samplingStd G (A ω) (B ω) * samplingNoiseVec rule (raw k n ω)‖ ^ 2) P := by
    refine Integrable.mono' hXY_int hH_meas.aestronglyMeasurable (ae_of_all P fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpw ω
  refine ⟨hH_int, ?_⟩
  calc
    (∫ ω, ‖samplingStd G (A ω) (B ω) * samplingNoiseVec rule (raw k n ω)‖ ^ 2 ∂P) ≤
        ∫ ω, X ω * Y ω ∂P := integral_mono hH_int hXY_int hpw
    _ = (∫ ω, X ω ∂P) * (∫ ω, Y ω ∂P) :=
        hind_XY.integral_mul_eq_mul_integral hX_int.aestronglyMeasurable hY_int.aestronglyMeasurable
    _ = (L_G ^ 2 * ∫ ω, ‖A ω - B ω‖ ^ 2 ∂P) * samplingMomentFactor rule d := by
        rw [show (∫ ω, X ω ∂P) = L_G ^ 2 * ∫ ω, ‖A ω - B ω‖ ^ 2 ∂P from integral_const_mul _ _,
          (hDraws.hasSamplingNoiseLaw k n).integral_norm_samplingNoiseVec_sq]
    _ = samplingMomentFactor rule d * L_G ^ 2 * ∫ ω, ‖A ω - B ω‖ ^ 2 ∂P := by ring

private lemma sq_sum_five_le (a₁ a₂ a₃ a₄ a₅ : ℝ) :
    (a₁ + a₂ + a₃ + a₄ + a₅) ^ 2 ≤ 5 * (a₁ ^ 2 + (a₂ ^ 2 + (a₃ ^ 2 + (a₄ ^ 2 + a₅ ^ 2)))) := by
  nlinarith [sq_nonneg (a₁ - a₂), sq_nonneg (a₁ - a₃), sq_nonneg (a₁ - a₄), sq_nonneg (a₁ - a₅),
    sq_nonneg (a₂ - a₃), sq_nonneg (a₂ - a₄), sq_nonneg (a₂ - a₅), sq_nonneg (a₃ - a₄),
    sq_nonneg (a₃ - a₅), sq_nonneg (a₄ - a₅)]

private lemma norm_lip_le_zero {E : Type*} [SeminormedAddCommGroup E] {Φ : E → E} {L : ℝ}
    (h : ∀ x y, ‖Φ x - Φ y‖ ≤ L * ‖x - y‖) (x : E) : ‖Φ x‖ ≤ ‖Φ 0‖ + L * ‖x‖ := by
  have h0 := h x 0; rw [sub_zero] at h0; linarith [norm_le_norm_sub_add (Φ x) (Φ 0)]

/-- Under `[IsProbabilityMeasure P]`, `HasCoarseDefectBound G F C₁ ΔT p`,
`HasPropagatorLipschitz G L_G`, and `HasIndependentSamplingDraws P rule raw`,
`ω ↦ ‖spararealSamplingIter rule G F u₀ raw k n ω‖ ^ 2` is $P$-integrable for all $k, n$. -/
theorem integrable_norm_sq_spararealSamplingIter (u₀ : Fin d → ℝ)
    (hDefect : HasCoarseDefectBound G F C₁ ΔT p) (hLipG : HasPropagatorLipschitz G L_G)
    (hDraws : HasIndependentSamplingDraws P rule raw) (k n : ℕ) :
    Integrable (fun ω ↦ ‖spararealSamplingIter rule G F u₀ raw k n ω‖ ^ 2) P := by
  have hLipF := hDefect.hasPropagatorLipschitz_fine hLipG
  let cD : ℝ := C₁ * ΔT ^ (p + 1)
  have hcD : 0 ≤ cD := mul_nonneg hDefect.c₁_pos.le (pow_nonneg hDefect.step_pos.le _)
  let L_F : ℝ := cD + L_G; let C₀ : ℝ := ‖G 0‖ + ‖F 0 - G 0‖ + cD * ‖F 0‖
  let U := spararealSamplingIter rule G F u₀ raw
  have hconst_int {g : Ω → Fin d → ℝ} (c : Fin d → ℝ) (hc : ∀ ω, g ω = c) :
      Integrable (fun ω ↦ ‖g ω‖ ^ 2) P := by
    rw [show (fun ω ↦ ‖g ω‖ ^ 2) = fun _ ↦ ‖c‖ ^ 2 by ext ω; rw [hc]]; exact integrable_const _
  change Integrable (fun ω ↦ ‖U k n ω‖ ^ 2) P
  induction k using Nat.twoStepInduction generalizing n with
  | zero => exact hconst_int _ (spararealSamplingIter_zero_iter rule G F u₀ raw n)
  | one => exact hconst_int _ (spararealSamplingIter_one_iter rule G F u₀ raw n)
  | more k ih0 ih1 =>
    induction n with
    | zero => exact hconst_int _ (spararealSamplingIter_zero_slice rule G F u₀ raw (k + 2))
    | succ m ihm =>
      let had (ω : Ω) : Fin d → ℝ := samplingStd G (U (k + 1) (m - 1) ω) (U k (m - 1) ω) *
        samplingNoiseVec rule (raw (k + 1) m ω)
      have hhad_int : Integrable (fun ω ↦ ‖had ω‖ ^ 2) P := by
        simpa only [had, U, Nat.add_sub_cancel] using
          (had_int_and_le (u₀ := u₀) hDefect hLipG hDraws (k + 1) m (ih1 (m - 1))
            (by simpa only [Nat.add_sub_cancel] using ih0 (m - 1))).1
      have hdom : Integrable (fun ω ↦ 5 * (C₀ ^ 2 + (L_G ^ 2 * ‖U (k + 2) m ω‖ ^ 2 +
          ((2 * cD) ^ 2 * ‖U (k + 1) m ω‖ ^ 2 + ((cD * L_F) ^ 2 * ‖U k (m - 1) ω‖ ^ 2 +
            cD ^ 2 * ‖had ω‖ ^ 2))))) P :=
        ((integrable_const (C₀ ^ 2)).add ((ihm.const_mul (L_G ^ 2)).add
          (((ih1 m).const_mul ((2 * cD) ^ 2)).add (((ih0 (m - 1)).const_mul ((cD * L_F) ^ 2)).add
            (hhad_int.const_mul (cD ^ 2)))))).const_mul 5
      refine Integrable.mono' hdom
        (((measurable_spararealSamplingIter u₀ hDefect hLipG hDraws (k + 2) (m + 1)).norm).pow_const
          2).aestronglyMeasurable (ae_of_all P fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hG_le := norm_lip_le_zero hLipG.norm_sub_le (U (k + 2) m ω)
      have hD_le := norm_lip_le_zero (Φ := fun x ↦ F x - G x) hDefect.norm_defect_sub_le
        (U (k + 1) m ω)
      let α := sampledAlpha rule G F (U k (m - 1) ω) (U (k + 1) (m - 1) ω) (U (k + 1) m ω)
        (raw (k + 1) m ω)
      have hN_le : ‖if k + 1 < m then sampledPerturbation G F (U (k + 1) m ω) α else 0‖ ≤
          cD * ‖F 0‖ + cD * ‖U (k + 1) m ω‖ + (cD * L_F) * ‖U k (m - 1) ω‖ + cD * ‖had ω‖ := by
        have hL_F_nn : 0 ≤ L_F := add_nonneg hcD hLipG.pos.le
        split_ifs with hlt
        · have hb := hDefect.norm_sampledPerturbation_le (U (k + 1) m ω) α
          have had_le : ‖α - U (k + 1) m ω‖ ≤
              ‖F 0‖ + ‖U (k + 1) m ω‖ + L_F * ‖U k (m - 1) ω‖ + ‖had ω‖ := by
            by_cases hr24 : rule = .rule2 ∨ rule = .rule4
            · dsimp only [α]; rw [sampledAlpha_sub_of_rule24 hr24]
              have hextra : 0 ≤ ‖F 0‖ + ‖U (k + 1) m ω‖ + L_F * ‖U k (m - 1) ω‖ := by positivity
              linarith
            · have hr13 : rule = .rule1 ∨ rule = .rule3 := by cases rule <;> simp at hr24 ⊢
              dsimp only [α]; rw [sampledAlpha_sub_of_rule13 hr13]
              linarith [norm_lip_le_zero hLipF.norm_sub_le (U k (m - 1) ω),
                norm_sub_le (F (U k (m - 1) ω)) (U (k + 1) m ω),
                norm_add_le (F (U k (m - 1) ω) - U (k + 1) m ω) (had ω)]
          linarith [hb.trans (mul_le_mul_of_nonneg_left had_le hcD)]
        · rw [norm_zero]; positivity
      have htot : ‖U (k + 2) (m + 1) ω‖ ≤ C₀ + L_G * ‖U (k + 2) m ω‖ +
          (2 * cD) * ‖U (k + 1) m ω‖ + (cD * L_F) * ‖U k (m - 1) ω‖ + cD * ‖had ω‖ := by
        have hstep := spararealSamplingIter_succ_iter_succ_slice rule G F u₀ raw
          (Nat.le_add_left 1 k) m ω
        simp only [Nat.add_sub_cancel] at hstep
        change ‖spararealSamplingIter rule G F u₀ raw (k + 2) (m + 1) ω‖ ≤ _; rw [hstep]
        dsimp only [C₀]
        linarith [norm_add_le (G (U (k + 2) m ω) + (F (U (k + 1) m ω) - G (U (k + 1) m ω)))
            (if k + 1 < m then sampledPerturbation G F (U (k + 1) m ω) α else 0),
          norm_add_le (G (U (k + 2) m ω)) (F (U (k + 1) m ω) - G (U (k + 1) m ω))]
      exact (pow_le_pow_left₀ (norm_nonneg _) htot 2).trans
        ((sq_sum_five_le _ _ _ _ _).trans_eq (by simp only [mul_pow]))

/-- Pointwise squared error `ω ↦ ‖u n - spararealSamplingIter rule G F u₀ raw k n ω‖ ^ 2` is
$P$-integrable for every trajectory $u : \mathbb{N} \to \mathrm{Fin}\;d \to \mathbb{R}$ and $k,
n$. -/
theorem integrable_norm_sub_sq_spararealSamplingIter {u : ℕ → Fin d → ℝ}
    (hDefect : HasCoarseDefectBound G F C₁ ΔT p) (hLipG : HasPropagatorLipschitz G L_G)
    (hDraws : HasIndependentSamplingDraws P rule raw) (k n : ℕ) :
    Integrable (fun ω ↦ ‖u n - spararealSamplingIter rule G F u₀ raw k n ω‖ ^ 2) P :=
  integrable_norm_sq_sub_pair aestronglyMeasurable_const
    (measurable_spararealSamplingIter u₀ hDefect hLipG hDraws k n).aestronglyMeasurable
    (integrable_const (‖u n‖ ^ 2))
    (integrable_norm_sq_spararealSamplingIter u₀ hDefect hLipG hDraws k n)

/-- Squared norm difference `ω ↦ ‖U^{k₁}_{n₁}(ω) - U^{k₂}_{n₂}(ω)‖ ^ 2` between any two
`spararealSamplingIter` states is $P$-integrable. -/
theorem integrable_norm_iter_sub_sq_spararealSamplingIter
    (hDefect : HasCoarseDefectBound G F C₁ ΔT p) (hLipG : HasPropagatorLipschitz G L_G)
    (hDraws : HasIndependentSamplingDraws P rule raw) (k₁ n₁ k₂ n₂ : ℕ) :
    Integrable (fun ω ↦ ‖spararealSamplingIter rule G F u₀ raw k₁ n₁ ω -
      spararealSamplingIter rule G F u₀ raw k₂ n₂ ω‖ ^ 2) P :=
  integrable_norm_sq_sub_pair
    (measurable_spararealSamplingIter u₀ hDefect hLipG hDraws k₁ n₁).aestronglyMeasurable
    (measurable_spararealSamplingIter u₀ hDefect hLipG hDraws k₂ n₂).aestronglyMeasurable
    (integrable_norm_sq_spararealSamplingIter u₀ hDefect hLipG hDraws k₁ n₁)
    (integrable_norm_sq_spararealSamplingIter u₀ hDefect hLipG hDraws k₂ n₂)

/-- Square-integrability of the Hadamard noise perturbation
$\|\sigma(U^k_{n-1}, U^{k-1}_{n-1}) \circ \zeta_{\mathrm{rule}}(\mathrm{raw}^k_n)\|_\infty^2$. -/
theorem integrable_norm_samplingStd_mul_samplingNoiseVec_sq
    (hDefect : HasCoarseDefectBound G F C₁ ΔT p) (hLipG : HasPropagatorLipschitz G L_G)
    (hDraws : HasIndependentSamplingDraws P rule raw) (k n : ℕ) :
    Integrable (fun ω ↦ ‖samplingStd G (spararealSamplingIter rule G F u₀ raw k (n - 1) ω)
      (spararealSamplingIter rule G F u₀ raw (k - 1) (n - 1) ω) *
      samplingNoiseVec rule (raw k n ω)‖ ^ 2) P :=
  (had_int_and_le hDefect hLipG hDraws k n
    (integrable_norm_sq_spararealSamplingIter u₀ hDefect hLipG hDraws k (n - 1))
    (integrable_norm_sq_spararealSamplingIter u₀ hDefect hLipG hDraws (k - 1) (n - 1))).1

/-- Factored mean-square bound on the state-dependent Hadamard perturbation:
$\mathbb{E}[\|\sigma^k_n \circ \zeta^k_n\|_\infty^2] \le \kappa_{\mathrm{rule}, d} L_G^2 \,
\mathbb{E}[\|U^k_{n-1} - U^{k-1}_{n-1}\|_\infty^2]$. -/
theorem integral_norm_samplingStd_mul_samplingNoiseVec_sq_le
    (hDefect : HasCoarseDefectBound G F C₁ ΔT p) (hLipG : HasPropagatorLipschitz G L_G)
    (hDraws : HasIndependentSamplingDraws P rule raw) (k n : ℕ) :
    (∫ ω, ‖samplingStd G (spararealSamplingIter rule G F u₀ raw k (n - 1) ω)
          (spararealSamplingIter rule G F u₀ raw (k - 1) (n - 1) ω) *
        samplingNoiseVec rule (raw k n ω)‖ ^ 2 ∂P) ≤
      samplingMomentFactor rule d * L_G ^ 2 *
        ∫ ω, ‖spararealSamplingIter rule G F u₀ raw k (n - 1) ω -
            spararealSamplingIter rule G F u₀ raw (k - 1) (n - 1) ω‖ ^ 2 ∂P :=
  (had_int_and_le hDefect hLipG hDraws k n
    (integrable_norm_sq_spararealSamplingIter u₀ hDefect hLipG hDraws k (n - 1))
    (integrable_norm_sq_spararealSamplingIter u₀ hDefect hLipG hDraws (k - 1) (n - 1))).2

end SamplingMomentsAndIntegrability
end Papers.arxiv_2211_05496

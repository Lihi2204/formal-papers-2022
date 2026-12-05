module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Mishchenko, Francis Bach,
   Mathieu Even, Blake Woodworth, "Asynchronous SGD Beats Minibatch SGD Under Arbitrary Delays",
   arXiv:2206.07638, https://arxiv.org/abs/2206.07638. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_07638.AsyncModel
public import PaperLib.Optimization.FirstOrder.Smoothness

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import Mathlib.Tactic.Positivity

/-!
# Non-Degenerate Quadratic Asynchronous SGD Witness

Constructs a concrete, non-degenerate intended-domain Asynchronous SGD instance on the 2D
Euclidean space `EuclideanSpace ℝ (Fin 2)` equipped with an infinite product of Rademacher
probability measures (`MeasureTheory.Measure.infinitePi` and
`ProbabilityTheory.iIndepFun_infinitePi`), simultaneously inhabiting:

- `M = 2` workers with a non-uniform schedule having delays strictly larger than `1`,
- `F(x) = ‖x‖^2 / 2` (`1`-smooth and `1`-strongly convex, unique minimizer `x^* = 0`),
- local objectives `F_0(x) = ‖x - e_0‖^2 / 2` and `F_1(x) = ‖x + e_0‖^2 / 2` with genuine
  positive gradient dissimilarity `ζ = 1 > 0` (`HasBoundedHeterogeneity`),
- Rademacher stochastic gradient noise with positive variance `σ = 1 > 0`, and
- full delay-independence (`IsDelayIndependent`, Assumption 1) for both `HeteroAsyncSGDModel` and
  `AsyncSGDModel`.
-/

public section

open MeasureTheory ProbabilityTheory Finset BigOperators
open scoped RealInnerProductSpace NNReal ENNReal

namespace Papers.arxiv_2206_07638

private abbrev QuadSampleSpace : Type := Option (ℕ × Fin 2) → Bool

private noncomputable def bernoulliHalf : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

private instance instIsProbabilityMeasureBernoulliHalf :
    IsProbabilityMeasure bernoulliHalf := by
  constructor
  change ((1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false) Set.univ = 1
  simp only [add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one, one_div]
  exact ENNReal.inv_two_add_inv_two

private lemma integral_bernoulliHalf {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (f : Bool → F) :
    ∫ b, f b ∂bernoulliHalf = (1 / 2 : ℝ) • f true + (1 / 2 : ℝ) • f false := by
  have ht : Integrable f (Measure.dirac true) := integrable_dirac (by simp)
  have hf : Integrable f (Measure.dirac false) := integrable_dirac (by simp)
  have hhalf_ne : (1 / 2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  unfold bernoulliHalf
  rw [integral_add_measure (ht.smul_measure hhalf_ne) (hf.smul_measure hhalf_ne),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  have htoReal : ((1 / 2 : ℝ≥0∞).toReal) = (1 / 2 : ℝ) := by norm_num
  rw [htoReal]

private noncomputable def quadProb : Measure QuadSampleSpace :=
  Measure.infinitePi (fun _ : Option (ℕ × Fin 2) ↦ bernoulliHalf)

private instance instIsProbabilityMeasureQuadProb : IsProbabilityMeasure quadProb := by
  unfold quadProb; infer_instance

private noncomputable local instance instMeasurableSpaceQuad :
    MeasurableSpace (EuclideanSpace ℝ (Fin 2)) :=
  borel (EuclideanSpace ℝ (Fin 2))

private local instance instBorelSpaceQuad :
    BorelSpace (EuclideanSpace ℝ (Fin 2)) := ⟨rfl⟩

private noncomputable def e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
private noncomputable def e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)

private lemma norm_e0 : ‖e0‖ = 1 := by simp [e0]

private lemma norm_e1 : ‖e1‖ = 1 := by simp [e1]

private noncomputable def radSign (b : Bool) : ℝ :=
  if b then 1 else -1

private lemma radSign_sq (b : Bool) : (radSign b) ^ 2 = 1 := by
  cases b <;> norm_num [radSign]

private noncomputable def quadWorkerSchedule (k : ℕ) : Fin 2 :=
  if k % 3 = 0 then ⟨1, by decide⟩ else ⟨0, by decide⟩

private noncomputable def quadShift (m : Fin 2) : EuclideanSpace ℝ (Fin 2) :=
  if m.val = 0 then -e0 else e0

private lemma norm_quadShift (m : Fin 2) : ‖quadShift m‖ = 1 := by
  unfold quadShift
  split_ifs
  · rw [norm_neg, norm_e0]
  · exact norm_e0

/-- Canonical isotropic quadratic objective `F(x) = ‖x‖^2 / 2` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def quadObj (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ‖x‖ ^ 2 / 2

/-- Defining formula for `quadObj`. -/
@[simp]
theorem quadObj_def (x : EuclideanSpace ℝ (Fin 2)) : quadObj x = ‖x‖ ^ 2 / 2 := by
  unfold quadObj; rfl

private noncomputable def quadGradF (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) := x

private noncomputable def quadGradFm (m : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  x + quadShift m

private noncomputable def quadHeteroSample (m : Fin 2) (pz : EuclideanSpace ℝ (Fin 2) × Bool) :
    EuclideanSpace ℝ (Fin 2) :=
  pz.1 + quadShift m + radSign pz.2 • e1

private noncomputable def quadHomoSample (pz : EuclideanSpace ℝ (Fin 2) × Bool) :
    EuclideanSpace ℝ (Fin 2) :=
  pz.1 + radSign pz.2 • e1

/-- Concrete non-degenerate intended-domain Asynchronous SGD witness on `EuclideanSpace ℝ (Fin 2)`
satisfying smooth strong convexity (`L = μ = 1`), non-trivial worker schedule (`M = 2` with delay
`> 1`), genuine data heterogeneity (`ζ = 1 > 0`), positive Rademacher gradient variance
(`σ = 1 > 0`), and Assumption 1 (`IsDelayIndependent`) simultaneously for both
`HeteroAsyncSGDModel` and `AsyncSGDModel`. -/
theorem exists_quadratic_asyncSGD_witness
    (stepRule : (ℕ → Fin 2) → ℕ → ℝ) (stepBound : ℝ)
    (hstep_m : ∀ k, Measurable (fun w : ℕ → Fin 2 ↦ stepRule w k))
    (hstep_nn : ∀ w k, 0 ≤ stepRule w k)
    (hstep_le : ∀ w k, stepRule w k ≤ stepBound) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (mE : MeasurableSpace (EuclideanSpace ℝ (Fin 2)))
      (_ : @BorelSpace (EuclideanSpace ℝ (Fin 2)) _ mE)
      (S_homo :
        @AsyncSGDModel Ω Bool (EuclideanSpace ℝ (Fin 2)) mΩ _ _ _ _ mE _ P _ 2 _)
      (S_het :
        @HeteroAsyncSGDModel Ω Bool (EuclideanSpace ℝ (Fin 2)) mΩ _ _ _ _ mE _ P _ 2 _),
      TauCeti.HasLipschitzGrad 1 quadObj S_homo.gradF ∧
      StrongConvexOn Set.univ 1 quadObj ∧
      ConvexOn ℝ Set.univ quadObj ∧
      IsMinOn quadObj Set.univ (0 : EuclideanSpace ℝ (Fin 2)) ∧
      HasBoundedHeterogeneity S_het.gradFm S_homo.gradF 1 ∧
      S_homo.stepRule = stepRule ∧
      S_het.stepRule = stepRule ∧
      S_homo.σ = 1 ∧
      S_het.σ = 1 ∧
      (∀ ω, ‖S_homo.x₀ ω‖ = 1) ∧
      (∀ ω, ‖S_het.x₀ ω‖ = 1) ∧
      (∀ ω, 2 ≤ iterDelay (S_homo.worker ω) 3) := by
  let xInit : EuclideanSpace ℝ (Fin 2) := e0
  have hxInit_norm : ‖xInit‖ = 1 := norm_e0
  have hindep_coord :
      iIndepFun (fun idx : Option (ℕ × Fin 2) ↦ fun ω : QuadSampleSpace ↦ ω idx) quadProb := by
    simpa [quadProb] using
      (ProbabilityTheory.iIndepFun_infinitePi
        (P := fun _ : Option (ℕ × Fin 2) ↦ bernoulliHalf)
        (X := fun _ (b : Bool) ↦ b) (fun _ ↦ measurable_id))
  have hdelay_indep :
      IsDelayIndependent quadProb (fun _ : QuadSampleSpace ↦ quadWorkerSchedule)
        (fun _ : QuadSampleSpace ↦ xInit)
        (fun j m (ω : QuadSampleSpace) ↦ ω (some (j, m))) := by
    rw [isDelayIndependent_iff]
    refine iIndep_of_iIndep_of_le hindep_coord fun idx ↦ ?_
    cases idx with
    | none =>
      intro s hs
      rcases hs with ⟨t, _, rfl⟩
      by_cases hmem : (xInit, quadWorkerSchedule) ∈ t
      · refine ⟨Set.univ, MeasurableSet.univ, ?_⟩
        ext ω; simp [hmem]
      · refine ⟨∅, MeasurableSet.empty, ?_⟩
        ext ω; simp [hmem]
    | some _ => exact le_rfl
  have hmap_xi : ∀ (j : ℕ) (m : Fin 2),
      quadProb.map (fun ω : QuadSampleSpace ↦ ω (some (j, m))) = bernoulliHalf :=
    fun j m ↦
      Measure.infinitePi_map_eval (fun _ : Option (ℕ × Fin 2) ↦ bernoulliHalf) (some (j, m))
  have hrad_cont : Continuous (fun pz : EuclideanSpace ℝ (Fin 2) × Bool ↦ radSign pz.2) :=
    (continuous_of_discreteTopology (f := radSign)).comp continuous_snd
  have h_homo_sm : StronglyMeasurable quadHomoSample := by
    have hcont : Continuous quadHomoSample :=
      continuous_fst.add (hrad_cont.smul continuous_const)
    exact hcont.stronglyMeasurable
  have h_het_sm : ∀ m : Fin 2, StronglyMeasurable (quadHeteroSample m) := fun m ↦ by
    have hcont : Continuous (quadHeteroSample m) :=
      (continuous_fst.add continuous_const).add (hrad_cont.smul continuous_const)
    exact hcont.stronglyMeasurable
  let S_homo : AsyncSGDModel QuadSampleSpace Bool (EuclideanSpace ℝ (Fin 2)) quadProb 2 :=
    { worker := fun _ ↦ quadWorkerSchedule
      stepRule := stepRule
      stepBound := stepBound
      x₀ := fun _ ↦ xInit
      ξ := fun j m ω ↦ ω (some (j, m))
      gradSample := quadHomoSample
      gradF := quadGradF
      σ := 1
      lipBound := 2
      worker_measurable := measurable_const
      stepRule_measurable := hstep_m
      stepRule_nonneg := hstep_nn
      stepRule_le := hstep_le
      x₀_stronglyMeasurable := stronglyMeasurable_const
      x₀_memLp := memLp_const xInit
      ξ_measurable := fun j m ↦ measurable_pi_apply (some (j, m))
      delay_indep := hdelay_indep
      gradSample_stronglyMeasurable := h_homo_sm
      gradF_stronglyMeasurable := continuous_id.stronglyMeasurable
      σ_nonneg := zero_le_one
      lipBound_nonneg := by norm_num
      gradF_norm_le := fun x ↦ by
        change ‖x‖ ≤ 2 * (1 + ‖x‖)
        linarith [norm_nonneg x]
      gradSample_slice_integrable := fun j m x ↦ by
        rw [hmap_xi j m]
        exact Integrable.of_finite
      gradSample_unbiased := fun j m x ↦ by
        rw [hmap_xi j m, integral_bernoulliHalf]
        simp only [quadHomoSample, radSign, ↓reduceIte, Bool.false_eq_true, one_smul, neg_one_smul]
        ext i; simp [quadGradF]; ring
      gradSample_variance_le := fun j m x ↦ by
        rw [hmap_xi j m]
        refine ⟨Integrable.of_finite, ?_⟩
        rw [integral_bernoulliHalf]
        have hdiff : ∀ b : Bool, ‖quadHomoSample (x, b) - quadGradF x‖ ^ 2 = 1 := fun b ↦ by
          have hsub : quadHomoSample (x, b) - quadGradF x = radSign b • e1 := by
            simp [quadHomoSample, quadGradF]
          rw [hsub, norm_smul, norm_e1, mul_one, Real.norm_eq_abs, sq_abs, radSign_sq]
        rw [hdiff true, hdiff false]
        norm_num }
  let S_het : HeteroAsyncSGDModel QuadSampleSpace Bool (EuclideanSpace ℝ (Fin 2)) quadProb 2 :=
    { worker := fun _ ↦ quadWorkerSchedule
      stepRule := stepRule
      stepBound := stepBound
      x₀ := fun _ ↦ xInit
      ξ := fun j m ω ↦ ω (some (j, m))
      gradSample := quadHeteroSample
      gradFm := quadGradFm
      σ := 1
      lipBound := 2
      worker_measurable := measurable_const
      stepRule_measurable := hstep_m
      stepRule_nonneg := hstep_nn
      stepRule_le := hstep_le
      x₀_stronglyMeasurable := stronglyMeasurable_const
      x₀_memLp := memLp_const xInit
      ξ_measurable := fun j m ↦ measurable_pi_apply (some (j, m))
      delay_indep := hdelay_indep
      gradSample_stronglyMeasurable := h_het_sm
      gradFm_stronglyMeasurable := fun m ↦ (continuous_id.add continuous_const).stronglyMeasurable
      σ_nonneg := zero_le_one
      lipBound_nonneg := by norm_num
      gradFm_norm_le := fun m x ↦ by
        calc ‖quadGradFm m x‖ = ‖x + quadShift m‖ := rfl
          _ ≤ ‖x‖ + ‖quadShift m‖ := norm_add_le _ _
          _ = ‖x‖ + 1 := by rw [norm_quadShift]
          _ ≤ 2 * (1 + ‖x‖) := by linarith [norm_nonneg x]
      gradSample_slice_integrable := fun j m x ↦ by
        rw [hmap_xi j m]
        exact Integrable.of_finite
      gradSample_unbiased := fun j m x ↦ by
        rw [hmap_xi j m, integral_bernoulliHalf]
        simp only [quadHeteroSample, radSign, ↓reduceIte, Bool.false_eq_true, one_smul,
          neg_one_smul]
        ext i; simp [quadGradFm]; ring
      gradSample_variance_le := fun j m x ↦ by
        rw [hmap_xi j m]
        refine ⟨Integrable.of_finite, ?_⟩
        rw [integral_bernoulliHalf]
        have hdiff : ∀ b : Bool, ‖quadHeteroSample m (x, b) - quadGradFm m x‖ ^ 2 = 1 := fun b ↦ by
          have hsub : quadHeteroSample m (x, b) - quadGradFm m x = radSign b • e1 := by
            simp [quadHeteroSample, quadGradFm]
          rw [hsub, norm_smul, norm_e1, mul_one, Real.norm_eq_abs, sq_abs, radSign_sq]
        rw [hdiff true, hdiff false]
        norm_num }
  have hsmooth : TauCeti.HasLipschitzGrad 1 quadObj quadGradF :=
    TauCeti.hasLipschitzGrad_half_norm_sq
  have hstrong : StrongConvexOn Set.univ 1 quadObj := by
    rw [StrongConvexOn]
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    dsimp [quadObj]
    have hpar : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - ‖a • x + b • y‖ ^ 2 = a * b * ‖x - y‖ ^ 2 := by
      have hx : ‖a • x + b • y‖ ^ 2 =
          a ^ 2 * ‖x‖ ^ 2 + 2 * a * b * ⟪x, y⟫ + b ^ 2 * ‖y‖ ^ 2 := by
        rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
          Real.norm_of_nonneg ha, Real.norm_of_nonneg hb, RCLike.conj_to_real]
        ring
      have hxy : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, y⟫ + ‖y‖ ^ 2 := norm_sub_sq_real x y
      have hb_eq : b = 1 - a := by linarith
      rw [hx, hxy, hb_eq]
      ring
    linarith [hpar]
  have hconv : ConvexOn ℝ Set.univ quadObj :=
    hstrong.convexOn fun r ↦ by positivity
  have hmin : IsMinOn quadObj Set.univ (0 : EuclideanSpace ℝ (Fin 2)) := by
    intro x _
    dsimp [quadObj]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div]
    positivity
  have hhet : HasBoundedHeterogeneity quadGradFm quadGradF 1 := by
    rw [hasBoundedHeterogeneity_iff]
    refine ⟨zero_le_one, fun x ↦ ?_, fun m x ↦ ?_⟩
    · rw [Fin.sum_univ_two]
      ext i
      simp only [quadGradFm, quadGradF, quadShift, Fin.val_zero, ↓reduceIte, Fin.val_one,
        one_ne_zero, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]
      ring
    · have hsub : quadGradFm m x - quadGradF x = quadShift m := by
        simp [quadGradFm, quadGradF]
      rw [hsub, norm_quadShift]
  have hdelay3 : 2 ≤ iterDelay quadWorkerSchedule 3 := by
    have hw3 : quadWorkerSchedule 3 = ⟨1, by decide⟩ := by decide
    have hp3 : prevIter quadWorkerSchedule 3 ⟨1, by decide⟩ = 0 := by
      rw [prevIter_eq_zero_iff]
      intro j hj1 hj3
      have hj_cases : j = 1 ∨ j = 2 := by omega
      rcases hj_cases with rfl | rfl <;> decide
    rw [iterDelay_def, hw3, workerDelay_def, hp3]
    omega
  exact ⟨QuadSampleSpace, inferInstance, quadProb, inferInstance,
    instMeasurableSpaceQuad, instBorelSpaceQuad, S_homo, S_het,
    hsmooth, hstrong, hconv, hmin, hhet, rfl, rfl, rfl, rfl,
    fun _ ↦ hxInit_norm, fun _ ↦ hxInit_norm, fun _ ↦ hdelay3⟩

end Papers.arxiv_2206_07638

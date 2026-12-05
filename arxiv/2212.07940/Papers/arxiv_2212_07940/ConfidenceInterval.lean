module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Beenu Thomas, V. M. Chacko, "A
   Stress-Strength Reliability Model using Exponential-Gamma(3,$\lambda$) Distribution",
   arXiv:2212.07940 (v1), https://arxiv.org/abs/2212.07940. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_07940.AsymptoticNormality

import Mathlib.Probability.Independence.InfinitePi
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Delta-Method Asymptotic Normality, Confidence Intervals, and Real-Data MLEs

This file completes the formalization of Beenu Thomas and V. M. Chacko (2022), *A Stress-Strength
Reliability Model using Exponential-Gamma$(3,\lambda)$ Distribution* (`arXiv:2212.07940v1`),
covering:
- The asymptotic variance $\sigma^2(p, \lambda_1, \lambda_2) = d^\top \bar{I}_p(\lambda_1,
  \lambda_2)^{-1} d$ and finite-sample plug-in variance $AV(\hat{R}_{ML}) = d^\top
  I_{n,m}(\lambda_1, \lambda_2)^{-1} d$ from Section 3 (lines 166–172), together with strict
  positivity and joint continuity on $(0, 1) \times (0, \infty)^2$.
- Delta-method asymptotic normality of $\sqrt{n_k + m_k}(\hat{R}_{ML} - R)$ and Slutsky
  studentization $(\hat{R}_{ML} - R) / \sqrt{\widehat{AV}(\hat{R}_{ML})} \xrightarrow{d}
  \mathcal{N}(0, 1)$.
- Asymptotic coverage probability of the $100(1 - \omega)\%$ confidence interval
  $\hat{R}_{ML} \pm Z_{\omega/2} \sqrt{\widehat{AV}(\hat{R}_{ML})}$ from Section 3
  (lines 173–177).
- A formal counterexample demonstrating the scaling and index typos in the printed asymptotic
  variance display of Section 3 (lines 166, 170–171).
- Exact representation of the two Section 5 jute fiber breaking-strength datasets (10 mm and
  20 mm gauge lengths, Xia et al. 2009) and existence/uniqueness of their positive MLEs.
- An active joint non-vacuity witness on an infinite product probability space
  `Measure.infinitePi` realizing all hypotheses of the stress-strength model simultaneously.

## Main declarations

- `Papers.«arxiv-2212.07940».egdAsympVar`,
  `Papers.«arxiv-2212.07940».egdFiniteSampleAsympVar`,
  `Papers.«arxiv-2212.07940».egdAsympVar_pos`,
  `Papers.«arxiv-2212.07940».continuousOn_egdAsympVar`: asymptotic variance formulas, strict
  positivity, and continuity.
- `Papers.«arxiv-2212.07940».tendstoInDistribution_stressStrengthMLE`,
  `Papers.«arxiv-2212.07940».tendstoInDistribution_studentized_stressStrengthMLE`: delta-method
  and studentized asymptotic normality of $\hat{R}_{ML}$.
- `Papers.«arxiv-2212.07940».stressStrengthCI`,
  `Papers.«arxiv-2212.07940».tendsto_prob_mem_stressStrengthCI`,
  `Papers.«arxiv-2212.07940».tendsto_prob_mem_stressStrengthCI_of_quantile`: asymptotic
  $100(1 - \omega)\%$ confidence interval and coverage theorem.
- `Papers.«arxiv-2212.07940».errata_asympVar_counterexample`: disproof of the unscaled
  $1/(n+m)$ factor and index typos in Section 3 (lines 170–171).
- `Papers.«arxiv-2212.07940».jute10mmSample`, `Papers.«arxiv-2212.07940».jute20mmSample`,
  `Papers.«arxiv-2212.07940».jute_fiber_mle_wellDefined`: Section 5 real-data samples and
  existence/uniqueness of positive MLEs.
- `Papers.«arxiv-2212.07940».exists_egd_stressStrength_model_witness`: active joint witness on
  `Measure.infinitePi`.

## Source correspondence

- `main.tex` (`arXiv:2212.07940v1`):
  - Section 3 (lines 164–177): `egdAsympVar`, `egdFiniteSampleAsympVar`,
    `tendstoInDistribution_stressStrengthMLE`,
    `tendstoInDistribution_studentized_stressStrengthMLE`, `stressStrengthCI`,
    `tendsto_prob_mem_stressStrengthCI_of_quantile`, `errata_asympVar_counterexample`.
  - Section 5 (lines 266–285): `jute10mmSample`, `jute20mmSample`,
    `jute_fiber_mle_wellDefined`.
-/

namespace Papers.arxiv_2212_07940

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal Matrix InnerProductSpace

public section

/-- Asymptotic variance $\sigma^2(p, \lambda_1, \lambda_2) = d^\top \bar{I}_p(\lambda_1,
\lambda_2)^{-1} d = \frac{d_1^2}{p I_1(\lambda_1)} + \frac{d_2^2}{(1 - p) I_1(\lambda_2)}$
of $\sqrt{n + m}(\hat{R}_{ML} - R)$ under limiting sample proportion $p \in (0, 1)$. -/
noncomputable def egdAsympVar (p l1 l2 : ℝ) : ℝ :=
  (stressStrengthPartial1 l1 l2) ^ 2 / (p * egdFisherInfo l1) +
    (stressStrengthPartial2 l1 l2) ^ 2 / ((1 - p) * egdFisherInfo l2)

lemma egdAsympVar_def (p l1 l2 : ℝ) :
    egdAsympVar p l1 l2 =
      (stressStrengthPartial1 l1 l2) ^ 2 / (p * egdFisherInfo l1) +
        (stressStrengthPartial2 l1 l2) ^ 2 / ((1 - p) * egdFisherInfo l2) := by
  rfl

/-- Quadratic-form representation $\sigma^2(p, \lambda_1, \lambda_2) = d^\top \bar{I}_p(\lambda_1,
\lambda_2)^{-1} d$ using `stressStrengthGrad` and `egdAsympCovMatrix`. -/
theorem egdAsympVar_eq_quadForm (p l1 l2 : ℝ) :
    egdAsympVar p l1 l2 =
      (stressStrengthGrad l1 l2).ofLp ⬝ᵥ
        (egdAsympCovMatrix p l1 l2).mulVec (stressStrengthGrad l1 l2).ofLp := by
  rw [egdAsympVar_def, stressStrengthGrad_def, egdAsympCovMatrix_def]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul,
    add_zero, zero_add, div_eq_mul_inv]
  ring

/-- Finite-sample asymptotic variance $AV(\hat{R}_{ML}) = d^\top I_{n,m}(\lambda_1,
\lambda_2)^{-1} d = \frac{d_1^2}{n I_1(\lambda_1)} + \frac{d_2^2}{m I_1(\lambda_2)}$. -/
noncomputable def egdFiniteSampleAsympVar (n m : ℕ) (l1 l2 : ℝ) : ℝ :=
  (stressStrengthPartial1 l1 l2) ^ 2 / ((n : ℝ) * egdFisherInfo l1) +
    (stressStrengthPartial2 l1 l2) ^ 2 / ((m : ℝ) * egdFisherInfo l2)

lemma egdFiniteSampleAsympVar_def (n m : ℕ) (l1 l2 : ℝ) :
    egdFiniteSampleAsympVar n m l1 l2 =
      (stressStrengthPartial1 l1 l2) ^ 2 / ((n : ℝ) * egdFisherInfo l1) +
        (stressStrengthPartial2 l1 l2) ^ 2 / ((m : ℝ) * egdFisherInfo l2) := by
  rfl

/-- Scaling identity $(n + m) \, AV(\hat{R}_{ML}) = \sigma^2(n/(n+m), \lambda_1, \lambda_2)$ for
positive sample sizes `n, m ≥ 1`. -/
theorem egdFiniteSampleAsympVar_eq {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (l1 l2 : ℝ) :
    ((n : ℝ) + (m : ℝ)) * egdFiniteSampleAsympVar n m l1 l2 =
      egdAsympVar ((n : ℝ) / ((n : ℝ) + (m : ℝ))) l1 l2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hN_pos : (0 : ℝ) < (n : ℝ) + (m : ℝ) := by positivity
  have h1m : 1 - (n : ℝ) / ((n : ℝ) + (m : ℝ)) = (m : ℝ) / ((n : ℝ) + (m : ℝ)) := by
    field_simp [hN_pos.ne']
    ring
  rw [egdFiniteSampleAsympVar_def, egdAsympVar_def, h1m]
  field_simp [hn_pos.ne', hm_pos.ne', hN_pos.ne']

/-- Strict positivity $0 < \sigma^2(p, \lambda_1, \lambda_2)$ for $p \in (0, 1)$ and
$\lambda_1, \lambda_2 > 0$. -/
theorem egdAsympVar_pos {p l1 l2 : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hl1 : 0 < l1) (hl2 : 0 < l2) :
    0 < egdAsympVar p l1 l2 := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hf1 : 0 < egdFisherInfo l1 := egdFisherInfo_pos hl1
  have hf2 : 0 < egdFisherInfo l2 := egdFisherInfo_pos hl2
  have hd1_ne : stressStrengthPartial1 l1 l2 ≠ 0 := by
    rw [stressStrengthPartial1_def]
    have hnum_neg :
        -l1 * l2 ^ 2 *
          (l1 ^ 5 + (4 * l2 + 6) * l1 ^ 4 + (6 * l2 ^ 2 + 20 * l2 + 3) * l1 ^ 3 +
            (4 * l2 ^ 3 + 24 * l2 ^ 2 + 48 * l2) * l1 ^ 2 +
            (l2 ^ 4 + 12 * l2 ^ 3 + 21 * l2 ^ 2 + 30 * l2) * l1 +
            2 * l2 ^ 4 + 6 * l2 ^ 3) < 0 := by
      have hpos_part : 0 < l1 * l2 ^ 2 *
          (l1 ^ 5 + (4 * l2 + 6) * l1 ^ 4 + (6 * l2 ^ 2 + 20 * l2 + 3) * l1 ^ 3 +
            (4 * l2 ^ 3 + 24 * l2 ^ 2 + 48 * l2) * l1 ^ 2 +
            (l2 ^ 4 + 12 * l2 ^ 3 + 21 * l2 ^ 2 + 30 * l2) * l1 +
            2 * l2 ^ 4 + 6 * l2 ^ 3) := by positivity
      linarith
    have hden_pos : 0 < (1 + l1) ^ 2 * (1 + l2) * (l1 + l2) ^ 6 := by positivity
    exact div_ne_zero hnum_neg.ne hden_pos.ne'
  have ht1 : 0 < (stressStrengthPartial1 l1 l2) ^ 2 / (p * egdFisherInfo l1) :=
    div_pos (sq_pos_of_ne_zero hd1_ne) (mul_pos hp0 hf1)
  have ht2 : 0 ≤ (stressStrengthPartial2 l1 l2) ^ 2 / ((1 - p) * egdFisherInfo l2) :=
    div_nonneg (sq_nonneg _) (mul_pos h1p hf2).le
  rw [egdAsympVar_def]
  linarith

/-- Strict positivity $0 < AV(\hat{R}_{ML})$ for $n, m \ge 1$ and $\lambda_1, \lambda_2 > 0$. -/
theorem egdFiniteSampleAsympVar_pos {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {l1 l2 : ℝ}
    (hl1 : 0 < l1) (hl2 : 0 < l2) :
    0 < egdFiniteSampleAsympVar n m l1 l2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hN_pos : (0 : ℝ) < (n : ℝ) + (m : ℝ) := by positivity
  have hp0 : 0 < (n : ℝ) / ((n : ℝ) + (m : ℝ)) := div_pos hn_pos hN_pos
  have hp1 : (n : ℝ) / ((n : ℝ) + (m : ℝ)) < 1 := by
    rw [div_lt_one hN_pos]; linarith
  have hvar := egdAsympVar_pos hp0 hp1 hl1 hl2
  rw [← egdFiniteSampleAsympVar_eq hn hm l1 l2] at hvar
  exact (mul_pos_iff_of_pos_left hN_pos).mp hvar

/-- Joint continuity of $(p, \lambda_1, \lambda_2) \mapsto \sigma^2(p, \lambda_1, \lambda_2)$ on
$(0, 1) \times (0, \infty)^2$. -/
theorem continuousOn_egdAsympVar :
    ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ egdAsympVar q.1 q.2.1 q.2.2)
      {q : ℝ × ℝ × ℝ | 0 < q.1 ∧ q.1 < 1 ∧ 0 < q.2.1 ∧ 0 < q.2.2} := by
  let S : Set (ℝ × ℝ × ℝ) := {q | 0 < q.1 ∧ q.1 < 1 ∧ 0 < q.2.1 ∧ 0 < q.2.2}
  let emb : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun q ↦ WithLp.toLp 2 ![q.2.1, q.2.2]
  have hemb_cont : Continuous emb := by
    let e : (Fin 2 → ℝ) ≃ₜ EuclideanSpace ℝ (Fin 2) :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toHomeomorph
    have hpi : Continuous (fun q : ℝ × ℝ × ℝ ↦ (![q.2.1, q.2.2] : Fin 2 → ℝ)) := by
      rw [continuous_pi_iff]
      intro i
      fin_cases i <;> fun_prop
    exact e.continuous.comp hpi
  have hemb_maps : Set.MapsTo emb S {θ : EuclideanSpace ℝ (Fin 2) | 0 < θ 0 ∧ 0 < θ 1} := by
    intro q hq
    refine ⟨?_, ?_⟩
    · simpa [emb] using hq.2.2.1
    · simpa [emb] using hq.2.2.2
  have hd1_cont : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ stressStrengthPartial1 q.2.1 q.2.2) S := by
    have hcomp := continuousOn_stressStrengthPartial1.comp hemb_cont.continuousOn hemb_maps
    refine hcomp.congr fun q _ ↦ ?_
    simp [emb]
  have hd2_cont : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ stressStrengthPartial2 q.2.1 q.2.2) S := by
    have hcomp := continuousOn_stressStrengthPartial2.comp hemb_cont.continuousOn hemb_maps
    refine hcomp.congr fun q _ ↦ ?_
    simp [emb]
  have hf1_cont : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ egdFisherInfo q.2.1) S :=
    continuous_egdFisherInfo_on_Ioi.comp (continuous_fst.comp continuous_snd).continuousOn
      fun _ hq ↦ hq.2.2.1
  have hf2_cont : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ egdFisherInfo q.2.2) S :=
    continuous_egdFisherInfo_on_Ioi.comp (continuous_snd.comp continuous_snd).continuousOn
      fun _ hq ↦ hq.2.2.2
  simp_rw [egdAsympVar_def]
  refine ContinuousOn.add ?_ ?_
  · refine (hd1_cont.pow 2).div (continuous_fst.continuousOn.mul hf1_cont) fun q hq ↦ ?_
    exact (mul_pos hq.1 (egdFisherInfo_pos hq.2.2.1)).ne'
  · refine (hd2_cont.pow 2).div
      ((continuous_const.sub continuous_fst).continuousOn.mul hf2_cont) fun q hq ↦ ?_
    exact (mul_pos (sub_pos.mpr hq.2.1) (egdFisherInfo_pos hq.2.2.2)).ne'

private lemma measurable_egdFisherInfo_of_pos {α : Type*} [MeasurableSpace α] {f : α → ℝ}
    (hf_meas : Measurable f) (hf_pos : ∀ a, 0 < f a) :
    Measurable (fun a ↦ egdFisherInfo (f a)) := by
  let g : ℝ → ℝ := (Set.Ioi (0 : ℝ)).piecewise egdFisherInfo (fun _ ↦ 0)
  have hg : Measurable g :=
    continuous_egdFisherInfo_on_Ioi.measurable_piecewise continuousOn_const measurableSet_Ioi
  have heq : (fun a ↦ egdFisherInfo (f a)) = g ∘ f := by
    ext a
    simp only [Function.comp_apply, g,
      Set.piecewise_eq_of_mem (Set.Ioi (0 : ℝ)) egdFisherInfo (fun _ ↦ 0) (hf_pos a)]
  rw [heq]
  exact hg.comp hf_meas

private lemma measurable_stressStrengthPartial1_eval :
    Measurable (fun q : ℝ × ℝ ↦ stressStrengthPartial1 q.1 q.2) := by
  have heq : (fun q : ℝ × ℝ ↦ stressStrengthPartial1 q.1 q.2) =
      fun q ↦
        -q.1 * q.2 ^ 2 *
            (q.1 ^ 5 + (4 * q.2 + 6) * q.1 ^ 4 + (6 * q.2 ^ 2 + 20 * q.2 + 3) * q.1 ^ 3 +
              (4 * q.2 ^ 3 + 24 * q.2 ^ 2 + 48 * q.2) * q.1 ^ 2 +
              (q.2 ^ 4 + 12 * q.2 ^ 3 + 21 * q.2 ^ 2 + 30 * q.2) * q.1 +
              2 * q.2 ^ 4 + 6 * q.2 ^ 3) /
          ((1 + q.1) ^ 2 * (1 + q.2) * (q.1 + q.2) ^ 6) := by
    ext q
    exact stressStrengthPartial1_def q.1 q.2
  rw [heq]
  fun_prop

private lemma measurable_stressStrengthPartial2_eval :
    Measurable (fun q : ℝ × ℝ ↦ stressStrengthPartial2 q.1 q.2) := by
  have heq : (fun q : ℝ × ℝ ↦ stressStrengthPartial2 q.1 q.2) =
      fun q ↦
        (q.1 ^ 2 * q.2 *
            (q.2 ^ 5 + 2 * (2 * q.1 + 3) * q.2 ^ 4 + (6 * q.1 ^ 2 + 20 * q.1 + 3) * q.2 ^ 3 +
              4 * q.1 * (q.1 ^ 2 + 6 * q.1 + 12) * q.2 ^ 2 +
              q.1 * (q.1 ^ 3 + 12 * q.1 ^ 2 + 21 * q.1 + 30) * q.2 +
              2 * q.1 ^ 4 + 6 * q.1 ^ 3)) /
          ((1 + q.1) * (1 + q.2) ^ 2 * (q.1 + q.2) ^ 6) := by
    ext q
    exact stressStrengthPartial2_def q.1 q.2
  rw [heq]
  fun_prop

private lemma tendstoInDistribution_congr_eventually_eq {ι Ω' E : Type*}
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : (i : ι) → Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (P i)] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {l : Filter ι} {X Y : (i : ι) → Ω i → E} {Z : Ω' → E}
    (hXY : ∀ᶠ i in l, X i = Y i) (hY : ∀ i, AEMeasurable (Y i) (P i))
    (h : TendstoInDistribution X l Z P P') :
    TendstoInDistribution Y l Z P P' := by
  refine ⟨hY, h.aemeasurable_limit, h.tendsto.congr' ?_⟩
  filter_upwards [hXY] with i hi
  rw [hi]

/-- **Asymptotic normality of $\hat{R}_{ML}$ (Delta method, Section 3 line 166)**: under
independent samples $X_0, \dots, X_{n_k - 1} \stackrel{\text{i.i.d.}}{\sim} EGD(3, \lambda_1)$
and $Y_0, \dots, Y_{m_k - 1} \stackrel{\text{i.i.d.}}{\sim} EGD(3, \lambda_2)$ with
$n_k + m_k \to \infty$ and $n_k / (n_k + m_k) \to p \in (0, 1)$,
$\sqrt{n_k + m_k}(\hat{R}_{ML} - R) \xrightarrow{d} \mathcal{N}(0, \sigma^2(p, \lambda_1,
\lambda_2))$. -/
theorem tendstoInDistribution_stressStrengthMLE {Ω Ω' : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {X Y : ℕ → Ω → ℝ} {n m : ℕ → ℕ} {W : Ω' → ℝ} {p l1 l2 : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hl1 : 0 < l1) (hl2 : 0 < l2)
    (hN_top : Tendsto (fun k : ℕ ↦ (n k : ℝ) + (m k : ℝ)) atTop atTop)
    (hp_lim : Tendsto (fun k : ℕ ↦ (n k : ℝ) / ((n k : ℝ) + (m k : ℝ))) atTop (𝓝 p))
    (hindep : iIndepFun (Sum.elim X Y) P)
    (hX : ∀ i, HasLaw (X i) (egdMeasure l1) P)
    (hY : ∀ j, HasLaw (Y j) (egdMeasure l2) P)
    (hW : HasLaw W (gaussianReal 0 ⟨egdAsympVar p l1 l2,
      (egdAsympVar_pos hp0 hp1 hl1 hl2).le⟩) P') :
    TendstoInDistribution
      (fun (k : ℕ) ω ↦
        √((n k : ℝ) + (m k : ℝ)) *
          (stressStrengthMLE (fun i : Fin (n k) ↦ X i.1 ω) (fun j : Fin (m k) ↦ Y j.1 ω) -
            stressStrengthFormula l1 l2))
      atTop W (fun _ ↦ P) P' := by
  have hS_psd : (egdAsympCovMatrix p l1 l2).PosSemidef :=
    (posDef_egdAsympCovMatrix hp0 hp1 hl1 hl2).posSemidef
  have hZ : HasLaw (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (multivariateGaussian 0 (egdAsympCovMatrix p l1 l2))
      (multivariateGaussian 0 (egdAsympCovMatrix p l1 l2)) := HasLaw.id
  have h2d := tendstoInDistribution_egdMLE_2d hp0 hp1 hl1 hl2 hN_top hp_lim hindep hX hY hZ
  let Yvec : ℕ → Ω → EuclideanSpace ℝ (Fin 2) := fun k ω ↦
    WithLp.toLp 2 ![egdMLE (fun i : Fin (n k) ↦ X i.1 ω),
      egdMLE (fun j : Fin (m k) ↦ Y j.1 ω)]
  let θ0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![l1, l2]
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun θ ↦ stressStrengthFormula (θ 0) (θ 1)
  have hgY_meas : ∀ k, AEMeasurable (fun ω ↦ g (Yvec k ω)) P := by
    intro k
    have hX_vec : AEMeasurable (fun ω (i : Fin (n k)) ↦ X i.1 ω) P :=
      AEMeasurable.of_eval fun i ↦ (hX i.1).aemeasurable
    have hY_vec : AEMeasurable (fun ω (j : Fin (m k)) ↦ Y j.1 ω) P :=
      AEMeasurable.of_eval fun j ↦ (hY j.1).aemeasurable
    have heq : (fun ω ↦ g (Yvec k ω)) =
        fun ω ↦ stressStrengthMLE (fun i : Fin (n k) ↦ X i.1 ω)
          (fun j : Fin (m k) ↦ Y j.1 ω) := by
      ext ω
      simp [g, Yvec, stressStrengthMLE_def]
    rw [heq]
    exact (measurable_stressStrengthMLE (n k) (m k)).comp_aemeasurable (hX_vec.prodMk hY_vec)
  have hg_fderiv : HasFDerivAt g (innerSL ℝ (stressStrengthGrad l1 l2)) θ0 := by
    have h := hasFDerivAt_stressStrengthFormula hl1 hl2
    have hθ_eq : WithLp.toLp 2 ![l1, l2] = θ0 := rfl
    simpa only [g, hθ_eq] using h
  have hv_eq : (⟨(stressStrengthGrad l1 l2).ofLp ⬝ᵥ
      (egdAsympCovMatrix p l1 l2).mulVec (stressStrengthGrad l1 l2).ofLp,
      hS_psd.dotProduct_mulVec_nonneg (stressStrengthGrad l1 l2).ofLp⟩ : ℝ≥0) =
      ⟨egdAsympVar p l1 l2, (egdAsympVar_pos hp0 hp1 hl1 hl2).le⟩ := by
    apply NNReal.coe_injective
    exact (egdAsympVar_eq_quadForm p l1 l2).symm
  have hW' : HasLaw W (gaussianReal 0 ⟨(stressStrengthGrad l1 l2).ofLp ⬝ᵥ
      (egdAsympCovMatrix p l1 l2).mulVec (stressStrengthGrad l1 l2).ofLp,
      hS_psd.dotProduct_mulVec_nonneg (stressStrengthGrad l1 l2).ofLp⟩) P' :=
    hv_eq ▸ hW
  have hdelta := tendstoInDistribution_smul_sub_gaussianReal_of_hasFDerivAt
    (P := fun _ ↦ P) (P' := multivariateGaussian 0 (egdAsympCovMatrix p l1 l2))
    (P'' := P') (Y := Yvec) (W := W)
    hS_psd (Real.tendsto_sqrt_atTop.comp hN_top) h2d HasLaw.id hgY_meas hg_fderiv hW'
  simpa only [g, Yvec, θ0, Matrix.cons_val_zero, Matrix.cons_val_one,
    stressStrengthMLE_def, Function.comp_apply] using hdelta

/-- **Studentized asymptotic normality of $\hat{R}_{ML}$ (Slutsky's theorem)**: replacing
$\sigma^2(p, \lambda_1, \lambda_2)$ by the plug-in finite-sample variance
$\widehat{AV}(\hat{R}_{ML}) = AV(\hat{\lambda}_{1,k}, \hat{\lambda}_{2,k})$, the studentized
statistic $(\hat{R}_{ML} - R) / \sqrt{\widehat{AV}(\hat{R}_{ML})}$ converges in distribution
to $\mathcal{N}(0, 1)$. -/
theorem tendstoInDistribution_studentized_stressStrengthMLE {Ω Ω' : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {X Y : ℕ → Ω → ℝ} {n m : ℕ → ℕ} {Z : Ω' → ℝ} {p l1 l2 : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hl1 : 0 < l1) (hl2 : 0 < l2)
    (hN_top : Tendsto (fun k : ℕ ↦ (n k : ℝ) + (m k : ℝ)) atTop atTop)
    (hp_lim : Tendsto (fun k : ℕ ↦ (n k : ℝ) / ((n k : ℝ) + (m k : ℝ))) atTop (𝓝 p))
    (hindep : iIndepFun (Sum.elim X Y) P)
    (hX : ∀ i, HasLaw (X i) (egdMeasure l1) P)
    (hY : ∀ j, HasLaw (Y j) (egdMeasure l2) P)
    (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun (k : ℕ) ω ↦
        (stressStrengthMLE (fun i : Fin (n k) ↦ X i.1 ω) (fun j : Fin (m k) ↦ Y j.1 ω) -
            stressStrengthFormula l1 l2) /
          √(egdFiniteSampleAsympVar (n k) (m k)
            (egdMLE (fun i : Fin (n k) ↦ X i.1 ω))
            (egdMLE (fun j : Fin (m k) ↦ Y j.1 ω))))
      atTop Z (fun _ ↦ P) P' := by
  have hX_indep : iIndepFun X P :=
    hindep.precomp (g := Sum.inl) fun _ _ h ↦ Sum.inl.inj h
  have hY_indep : iIndepFun Y P :=
    hindep.precomp (g := Sum.inr) fun _ _ h ↦ Sum.inr.inj h
  have hq_lim : Tendsto (fun k : ℕ ↦ (m k : ℝ) / ((n k : ℝ) + (m k : ℝ))) atTop (𝓝 (1 - p)) := by
    have h1 : Tendsto (fun k : ℕ ↦ 1 - (n k : ℝ) / ((n k : ℝ) + (m k : ℝ))) atTop (𝓝 (1 - p)) :=
      tendsto_const_nhds.sub hp_lim
    refine h1.congr' ?_
    filter_upwards [hN_top.eventually (Filter.eventually_gt_atTop 0)] with k hNk
    field_simp [hNk.ne']
    ring
  have hn_top : Tendsto n atTop atTop := by
    have hprod : Tendsto (fun k : ℕ ↦
        ((n k : ℝ) / ((n k : ℝ) + (m k : ℝ))) * ((n k : ℝ) + (m k : ℝ)))
        atTop atTop :=
      hp_lim.pos_mul_atTop hp0 hN_top
    have hn_real : Tendsto (fun k : ℕ ↦ (n k : ℝ)) atTop atTop := by
      refine hprod.congr' ?_
      filter_upwards [hN_top.eventually (Filter.eventually_gt_atTop 0)] with k hNk
      exact div_mul_cancel₀ _ hNk.ne'
    exact tendsto_natCast_atTop_iff.mp hn_real
  have hm_top : Tendsto m atTop atTop := by
    have hprod : Tendsto (fun k : ℕ ↦
        ((m k : ℝ) / ((n k : ℝ) + (m k : ℝ))) * ((n k : ℝ) + (m k : ℝ)))
        atTop atTop :=
      hq_lim.pos_mul_atTop (sub_pos.mpr hp1) hN_top
    have hm_real : Tendsto (fun k : ℕ ↦ (m k : ℝ)) atTop atTop := by
      refine hprod.congr' ?_
      filter_upwards [hN_top.eventually (Filter.eventually_gt_atTop 0)] with k hNk
      exact div_mul_cancel₀ _ hNk.ne'
    exact tendsto_natCast_atTop_iff.mp hm_real
  let vR : ℝ≥0 := ⟨egdAsympVar p l1 l2, (egdAsympVar_pos hp0 hp1 hl1 hl2).le⟩
  have hdelta := tendstoInDistribution_stressStrengthMLE (P' := gaussianReal 0 vR) (W := id)
    hp0 hp1 hl1 hl2 hN_top hp_lim hindep hX hY HasLaw.id
  let c : ℝ := √(egdAsympVar p l1 l2)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (egdAsympVar_pos hp0 hp1 hl1 hl2)
  have hvR_eq : vR = ⟨c ^ 2, sq_nonneg c⟩ := by
    apply NNReal.coe_injective
    simp only [vR, c, Real.sq_sqrt (egdAsympVar_pos hp0 hp1 hl1 hl2).le]
  let pk : ℕ → ℝ := fun k ↦ (n k : ℝ) / ((n k : ℝ) + (m k : ℝ))
  let s : ℕ → Ω → ℝ := fun k ω ↦
    √(egdAsympVar (pk k)
      (egdMLE (fun i : Fin (n k) ↦ X i.1 ω))
      (egdMLE (fun j : Fin (m k) ↦ Y j.1 ω)))
  have hs_aemeas : ∀ k, AEMeasurable (s k) P := by
    intro k
    have h1 : AEMeasurable (fun ω ↦ egdMLE (fun i : Fin (n k) ↦ X i.1 ω)) P :=
      (measurable_egdMLE (n k)).comp_aemeasurable
        (AEMeasurable.of_eval fun i ↦ (hX i.1).aemeasurable)
    have h2 : AEMeasurable (fun ω ↦ egdMLE (fun j : Fin (m k) ↦ Y j.1 ω)) P :=
      (measurable_egdMLE (m k)).comp_aemeasurable
        (AEMeasurable.of_eval fun j ↦ (hY j.1).aemeasurable)
    have hd1 : AEMeasurable (fun ω ↦
        stressStrengthPartial1
          (egdMLE (fun i : Fin (n k) ↦ X i.1 ω))
          (egdMLE (fun j : Fin (m k) ↦ Y j.1 ω))) P :=
      measurable_stressStrengthPartial1_eval.comp_aemeasurable (h1.prodMk h2)
    have hd2 : AEMeasurable (fun ω ↦
        stressStrengthPartial2
          (egdMLE (fun i : Fin (n k) ↦ X i.1 ω))
          (egdMLE (fun j : Fin (m k) ↦ Y j.1 ω))) P :=
      measurable_stressStrengthPartial2_eval.comp_aemeasurable (h1.prodMk h2)
    have hf1 : AEMeasurable (fun ω ↦
        egdFisherInfo (egdMLE (fun i : Fin (n k) ↦ X i.1 ω))) P :=
      (measurable_egdFisherInfo_of_pos (measurable_egdMLE (n k)) egdMLE_pos).comp_aemeasurable
        (AEMeasurable.of_eval fun i ↦ (hX i.1).aemeasurable)
    have hf2 : AEMeasurable (fun ω ↦
        egdFisherInfo (egdMLE (fun j : Fin (m k) ↦ Y j.1 ω))) P :=
      (measurable_egdFisherInfo_of_pos (measurable_egdMLE (m k)) egdMLE_pos).comp_aemeasurable
        (AEMeasurable.of_eval fun j ↦ (hY j.1).aemeasurable)
    have hvar : AEMeasurable (fun ω ↦
        egdAsympVar (pk k)
          (egdMLE (fun i : Fin (n k) ↦ X i.1 ω))
          (egdMLE (fun j : Fin (m k) ↦ Y j.1 ω))) P := by
      simp_rw [egdAsympVar_def]
      exact ((hd1.pow_const 2).div (aemeasurable_const.mul hf1)).add
        ((hd2.pow_const 2).div (aemeasurable_const.mul hf2))
    exact Real.continuous_sqrt.measurable.comp_aemeasurable hvar
  have hsc : ∀ ε : ℝ, 0 < ε → Tendsto (fun k ↦ P.real {ω | ε ≤ |s k ω - c|}) atTop (𝓝 0) := by
    intro ε hε
    let S : Set (ℝ × ℝ × ℝ) := {q | 0 < q.1 ∧ q.1 < 1 ∧ 0 < q.2.1 ∧ 0 < q.2.2}
    have hS_open : IsOpen S :=
      (isOpen_lt continuous_const continuous_fst).inter
        ((isOpen_lt continuous_fst continuous_const).inter
          ((isOpen_lt continuous_const (continuous_fst.comp continuous_snd)).inter
            (isOpen_lt continuous_const (continuous_snd.comp continuous_snd))))
    have hsqrt_cont : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ √(egdAsympVar q.1 q.2.1 q.2.2)) S :=
      Real.continuous_sqrt.comp_continuousOn continuousOn_egdAsympVar
    have hcat : ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ √(egdAsympVar q.1 q.2.1 q.2.2)) (p, l1, l2) :=
      hsqrt_cont.continuousAt (hS_open.mem_nhds ⟨hp0, hp1, hl1, hl2⟩)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcat ε hε
    have hp_ev : ∀ᶠ k in atTop, |pk k - p| < δ / 2 := by
      have h := (Metric.tendsto_nhds.mp hp_lim) (δ / 2) (half_pos hδ_pos)
      simpa only [Real.dist_eq] using h
    have h1_lim : Tendsto (fun k : ℕ ↦ P.real {ω | δ / 2 ≤
        |egdMLE (fun i : Fin (n k) ↦ X i.1 ω) - l1|}) atTop (𝓝 0) :=
      (egdMLE_tendsto_measure_abs_sub_ge hl1 hX_indep hX (half_pos hδ_pos)).comp hn_top
    have h2_lim : Tendsto (fun k : ℕ ↦ P.real {ω | δ / 2 ≤
        |egdMLE (fun j : Fin (m k) ↦ Y j.1 ω) - l2|}) atTop (𝓝 0) :=
      (egdMLE_tendsto_measure_abs_sub_ge hl2 hY_indep hY (half_pos hδ_pos)).comp hm_top
    have hsum_lim : Tendsto (fun k : ℕ ↦
        P.real {ω | δ / 2 ≤ |egdMLE (fun i : Fin (n k) ↦ X i.1 ω) - l1|} +
          P.real {ω | δ / 2 ≤ |egdMLE (fun j : Fin (m k) ↦ Y j.1 ω) - l2|}) atTop (𝓝 0) := by
      simpa only [add_zero] using h1_lim.add h2_lim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_lim
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [hp_ev] with k hpk
    have hsub : {ω | ε ≤ |s k ω - c|} ⊆
        {ω | δ / 2 ≤ |egdMLE (fun i : Fin (n k) ↦ X i.1 ω) - l1|} ∪
          {ω | δ / 2 ≤ |egdMLE (fun j : Fin (m k) ↦ Y j.1 ω) - l2|} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
      by_contra! hlt
      have hdist : dist (pk k, egdMLE (fun i : Fin (n k) ↦ X i.1 ω),
          egdMLE (fun j : Fin (m k) ↦ Y j.1 ω)) (p, l1, l2) < δ := by
        rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq]
        exact max_lt (lt_trans hpk (half_lt_self hδ_pos))
          (max_lt (lt_trans hlt.1 (half_lt_self hδ_pos)) (lt_trans hlt.2 (half_lt_self hδ_pos)))
      have hval := hδ hdist
      rw [Real.dist_eq] at hval
      exact not_lt_of_ge hω hval
    exact (measureReal_mono hsub).trans (measureReal_union_le _ _)
  have hslutsky := tendstoInDistribution_div_gaussianReal_std hc_pos hdelta (hvR_eq ▸ HasLaw.id)
    hZ hs_aemeas hsc
  have htarget_aemeas : ∀ k, AEMeasurable (fun ω ↦
      (stressStrengthMLE (fun i : Fin (n k) ↦ X i.1 ω) (fun j : Fin (m k) ↦ Y j.1 ω) -
          stressStrengthFormula l1 l2) /
        √(egdFiniteSampleAsympVar (n k) (m k)
          (egdMLE (fun i : Fin (n k) ↦ X i.1 ω))
          (egdMLE (fun j : Fin (m k) ↦ Y j.1 ω)))) P := by
    intro k
    have hX_vec : AEMeasurable (fun ω (i : Fin (n k)) ↦ X i.1 ω) P :=
      AEMeasurable.of_eval fun i ↦ (hX i.1).aemeasurable
    have hY_vec : AEMeasurable (fun ω (j : Fin (m k)) ↦ Y j.1 ω) P :=
      AEMeasurable.of_eval fun j ↦ (hY j.1).aemeasurable
    have hnum : AEMeasurable (fun ω ↦
        stressStrengthMLE (fun i : Fin (n k) ↦ X i.1 ω) (fun j : Fin (m k) ↦ Y j.1 ω) -
          stressStrengthFormula l1 l2) P :=
      ((measurable_stressStrengthMLE (n k) (m k)).comp_aemeasurable
        (hX_vec.prodMk hY_vec)).sub_const _
    have h1 : AEMeasurable (fun ω ↦ egdMLE (fun i : Fin (n k) ↦ X i.1 ω)) P :=
      (measurable_egdMLE (n k)).comp_aemeasurable hX_vec
    have h2 : AEMeasurable (fun ω ↦ egdMLE (fun j : Fin (m k) ↦ Y j.1 ω)) P :=
      (measurable_egdMLE (m k)).comp_aemeasurable hY_vec
    have hd1 : AEMeasurable (fun ω ↦
        stressStrengthPartial1
          (egdMLE (fun i : Fin (n k) ↦ X i.1 ω))
          (egdMLE (fun j : Fin (m k) ↦ Y j.1 ω))) P :=
      measurable_stressStrengthPartial1_eval.comp_aemeasurable (h1.prodMk h2)
    have hd2 : AEMeasurable (fun ω ↦
        stressStrengthPartial2
          (egdMLE (fun i : Fin (n k) ↦ X i.1 ω))
          (egdMLE (fun j : Fin (m k) ↦ Y j.1 ω))) P :=
      measurable_stressStrengthPartial2_eval.comp_aemeasurable (h1.prodMk h2)
    have hf1 : AEMeasurable (fun ω ↦
        egdFisherInfo (egdMLE (fun i : Fin (n k) ↦ X i.1 ω))) P :=
      (measurable_egdFisherInfo_of_pos (measurable_egdMLE (n k)) egdMLE_pos).comp_aemeasurable
        hX_vec
    have hf2 : AEMeasurable (fun ω ↦
        egdFisherInfo (egdMLE (fun j : Fin (m k) ↦ Y j.1 ω))) P :=
      (measurable_egdFisherInfo_of_pos (measurable_egdMLE (m k)) egdMLE_pos).comp_aemeasurable
        hY_vec
    have hden : AEMeasurable (fun ω ↦
        √(egdFiniteSampleAsympVar (n k) (m k)
          (egdMLE (fun i : Fin (n k) ↦ X i.1 ω))
          (egdMLE (fun j : Fin (m k) ↦ Y j.1 ω)))) P := by
      simp_rw [egdFiniteSampleAsympVar_def]
      exact Real.continuous_sqrt.measurable.comp_aemeasurable
        (((hd1.pow_const 2).div (aemeasurable_const.mul hf1)).add
          ((hd2.pow_const 2).div (aemeasurable_const.mul hf2)))
    exact hnum.div hden
  refine tendstoInDistribution_congr_eventually_eq ?_ htarget_aemeas hslutsky
  filter_upwards [hn_top.eventually (Filter.eventually_ge_atTop 1),
    hm_top.eventually (Filter.eventually_ge_atTop 1)] with k hnk hmk
  ext ω
  have hnk_pos : 0 < n k := lt_of_lt_of_le zero_lt_one hnk
  have hmk_pos : 0 < m k := lt_of_lt_of_le zero_lt_one hmk
  have hN_nn : (0 : ℝ) ≤ (n k : ℝ) + (m k : ℝ) := by positivity
  have hN_ne : √((n k : ℝ) + (m k : ℝ)) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity)).ne'
  let l1_hat := egdMLE (fun i : Fin (n k) ↦ X i.1 ω)
  let l2_hat := egdMLE (fun j : Fin (m k) ↦ Y j.1 ω)
  have hs_eq : s k ω =
      √((n k : ℝ) + (m k : ℝ)) * √(egdFiniteSampleAsympVar (n k) (m k) l1_hat l2_hat) := by
    dsimp [s, pk, l1_hat, l2_hat]
    rw [← egdFiniteSampleAsympVar_eq hnk_pos hmk_pos, Real.sqrt_mul hN_nn]
  rw [hs_eq]
  field_simp [hN_ne]
  rfl

/-- Asymptotic $100(1 - \omega)\%$ confidence interval $\hat{R}_{ML} \pm z \sqrt{\widehat{AV}(
\hat{R}_{ML})}$ for the stress-strength reliability $R$ (Section 3, lines 173–177), where
$z = Z_{\omega/2}$ is the upper $\omega/2$ standard normal quantile. -/
noncomputable def stressStrengthCI {n m : ℕ} (x : Fin n → ℝ) (y : Fin m → ℝ) (z : ℝ) : Set ℝ :=
  Set.Icc
    (stressStrengthMLE x y - z * √(egdFiniteSampleAsympVar n m (egdMLE x) (egdMLE y)))
    (stressStrengthMLE x y + z * √(egdFiniteSampleAsympVar n m (egdMLE x) (egdMLE y)))

/-- **Asymptotic coverage probability of `stressStrengthCI`**: for every $z > 0$, the coverage
probability $\mathbb{P}(R \in \text{stressStrengthCI}(X_{1:n_k}, Y_{1:m_k}, z))$ converges to
$2 \Phi(z) - 1$ as $n_k + m_k \to \infty$ with $n_k / (n_k + m_k) \to p \in (0, 1)$. -/
theorem tendsto_prob_mem_stressStrengthCI {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : ℕ → Ω → ℝ} {n m : ℕ → ℕ} {p l1 l2 z : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hl1 : 0 < l1) (hl2 : 0 < l2) (hz : 0 < z)
    (hN_top : Tendsto (fun k : ℕ ↦ (n k : ℝ) + (m k : ℝ)) atTop atTop)
    (hp_lim : Tendsto (fun k : ℕ ↦ (n k : ℝ) / ((n k : ℝ) + (m k : ℝ))) atTop (𝓝 p))
    (hindep : iIndepFun (Sum.elim X Y) P)
    (hX : ∀ i, HasLaw (X i) (egdMeasure l1) P)
    (hY : ∀ j, HasLaw (Y j) (egdMeasure l2) P) :
    Tendsto (fun k : ℕ ↦
        P.real {ω | stressStrengthFormula l1 l2 ∈
          stressStrengthCI (fun i : Fin (n k) ↦ X i.1 ω) (fun j : Fin (m k) ↦ Y j.1 ω) z})
      atTop (𝓝 (2 * cdf (gaussianReal 0 1) z - 1)) := by
  have hq_lim : Tendsto (fun k : ℕ ↦ (m k : ℝ) / ((n k : ℝ) + (m k : ℝ))) atTop (𝓝 (1 - p)) := by
    have h1 : Tendsto (fun k : ℕ ↦ 1 - (n k : ℝ) / ((n k : ℝ) + (m k : ℝ))) atTop (𝓝 (1 - p)) :=
      tendsto_const_nhds.sub hp_lim
    refine h1.congr' ?_
    filter_upwards [hN_top.eventually (Filter.eventually_gt_atTop 0)] with k hNk
    field_simp [hNk.ne']
    ring
  have hn_top : Tendsto n atTop atTop := by
    have hprod : Tendsto (fun k : ℕ ↦
        ((n k : ℝ) / ((n k : ℝ) + (m k : ℝ))) * ((n k : ℝ) + (m k : ℝ)))
        atTop atTop :=
      hp_lim.pos_mul_atTop hp0 hN_top
    have hn_real : Tendsto (fun k : ℕ ↦ (n k : ℝ)) atTop atTop := by
      refine hprod.congr' ?_
      filter_upwards [hN_top.eventually (Filter.eventually_gt_atTop 0)] with k hNk
      exact div_mul_cancel₀ _ hNk.ne'
    exact tendsto_natCast_atTop_iff.mp hn_real
  have hm_top : Tendsto m atTop atTop := by
    have hprod : Tendsto (fun k : ℕ ↦
        ((m k : ℝ) / ((n k : ℝ) + (m k : ℝ))) * ((n k : ℝ) + (m k : ℝ)))
        atTop atTop :=
      hq_lim.pos_mul_atTop (sub_pos.mpr hp1) hN_top
    have hm_real : Tendsto (fun k : ℕ ↦ (m k : ℝ)) atTop atTop := by
      refine hprod.congr' ?_
      filter_upwards [hN_top.eventually (Filter.eventually_gt_atTop 0)] with k hNk
      exact div_mul_cancel₀ _ hNk.ne'
    exact tendsto_natCast_atTop_iff.mp hm_real
  let T : ℕ → Ω → ℝ := fun k ω ↦
    (stressStrengthMLE (fun i : Fin (n k) ↦ X i.1 ω) (fun j : Fin (m k) ↦ Y j.1 ω) -
        stressStrengthFormula l1 l2) /
      √(egdFiniteSampleAsympVar (n k) (m k)
        (egdMLE (fun i : Fin (n k) ↦ X i.1 ω))
        (egdMLE (fun j : Fin (m k) ↦ Y j.1 ω)))
  have hT : TendstoInDistribution T atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 1) :=
    tendstoInDistribution_studentized_stressStrengthMLE hp0 hp1 hl1 hl2 hN_top hp_lim hindep
      hX hY HasLaw.id
  have hnoatom : NullSingletonClass (gaussianReal 0 1) :=
    nullSingletonClass_gaussianReal one_ne_zero
  have hnoatom_map : NullSingletonClass ((gaussianReal 0 1).map (id : ℝ → ℝ)) := by
    simpa only [Measure.map_id] using hnoatom
  have hcdf_z : Tendsto (fun k ↦ cdf (P.map (T k)) z) atTop (𝓝 (cdf (gaussianReal 0 1) z)) := by
    simpa only [Measure.map_id] using hT.tendsto_cdf z
  have hcdf_negz : Tendsto (fun k ↦ cdf (P.map (T k)) (-z)) atTop
      (𝓝 (1 - cdf (gaussianReal 0 1) z)) := by
    have h := hT.tendsto_cdf (-z)
    simpa only [Measure.map_id, TauCeti.Probability.cdf_gaussianReal_zero_one_neg] using h
  have hsingleton_zero : Tendsto (fun k ↦ (P.map (T k)).real {-z}) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hcont_cdf : ContinuousAt (cdf (gaussianReal 0 1)) (-z) :=
      (Measure.continuous_cdf_of_noAtoms (gaussianReal 0 1)).continuousAt
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont_cdf (ε / 2) (half_pos hε)
    have hcdf_shift : Tendsto (fun k ↦ cdf (P.map (T k)) (-z - δ / 2)) atTop
        (𝓝 (cdf (gaussianReal 0 1) (-z - δ / 2))) := by
      simpa only [Measure.map_id] using hT.tendsto_cdf (-z - δ / 2)
    have hcdf_negz0 : Tendsto (fun k ↦ cdf (P.map (T k)) (-z)) atTop
        (𝓝 (cdf (gaussianReal 0 1) (-z))) := by
      simpa only [Measure.map_id] using hT.tendsto_cdf (-z)
    have hdiff_lim : Tendsto (fun k ↦
        cdf (P.map (T k)) (-z) - cdf (P.map (T k)) (-z - δ / 2)) atTop
        (𝓝 (cdf (gaussianReal 0 1) (-z) - cdf (gaussianReal 0 1) (-z - δ / 2))) :=
      hcdf_negz0.sub hcdf_shift
    have hlim_lt : cdf (gaussianReal 0 1) (-z) - cdf (gaussianReal 0 1) (-z - δ / 2) < ε / 2 := by
      have hdist : dist (-z - δ / 2) (-z) < δ := by
        rw [Real.dist_eq]
        have : |-z - δ / 2 - -z| = δ / 2 := by
          rw [show -z - δ / 2 - -z = -(δ / 2) by ring, abs_neg, abs_of_pos (half_pos hδ_pos)]
        linarith
      have hval := hδ hdist
      rw [Real.dist_eq, abs_sub_comm] at hval
      exact lt_of_le_of_lt (le_abs_self _) hval
    filter_upwards [(tendsto_order.mp hdiff_lim).2 (ε / 2) hlim_lt] with k hk
    have : IsProbabilityMeasure (P.map (T k)) :=
      ⟨by rw [Measure.map_apply_of_aemeasurable (hT.forall_aemeasurable k) MeasurableSet.univ,
        Set.preimage_univ, measure_univ]⟩
    have hsub : ({-z} : Set ℝ) ⊆ Set.Ioc (-z - δ / 2) (-z) := by
      intro x hx
      simp only [Set.mem_singleton_iff] at hx
      subst hx
      exact ⟨by linarith, le_rfl⟩
    have hle1 : (P.map (T k)).real {-z} ≤
        cdf (P.map (T k)) (-z) - cdf (P.map (T k)) (-z - δ / 2) := by
      calc (P.map (T k)).real {-z}
          ≤ (P.map (T k)).real (Set.Ioc (-z - δ / 2) (-z)) := measureReal_mono hsub
        _ = cdf (P.map (T k)) (-z) - cdf (P.map (T k)) (-z - δ / 2) :=
            (P.map (T k)).measureReal_Ioc_eq_cdf_sub (by linarith)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
    linarith
  have hlim_comb : Tendsto (fun k ↦
      cdf (P.map (T k)) z - cdf (P.map (T k)) (-z) + (P.map (T k)).real {-z}) atTop
      (𝓝 (2 * cdf (gaussianReal 0 1) z - 1)) := by
    convert (hcdf_z.sub hcdf_negz).add hsingleton_zero using 2
    ring
  refine hlim_comb.congr' ?_
  filter_upwards [hn_top.eventually (Filter.eventually_ge_atTop 1),
    hm_top.eventually (Filter.eventually_ge_atTop 1)] with k hnk hmk
  have hnk_pos : 0 < n k := lt_of_lt_of_le zero_lt_one hnk
  have hmk_pos : 0 < m k := lt_of_lt_of_le zero_lt_one hmk
  have : IsProbabilityMeasure (P.map (T k)) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable (hT.forall_aemeasurable k) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have hset_eq : {ω | stressStrengthFormula l1 l2 ∈
      stressStrengthCI (fun i : Fin (n k) ↦ X i.1 ω) (fun j : Fin (m k) ↦ Y j.1 ω) z} =
      (T k) ⁻¹' (Set.Iic z \ Set.Iio (-z)) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_sdiff, Set.mem_Iic, Set.mem_Iio,
      not_lt, stressStrengthCI, Set.mem_Icc, T]
    have hse_pos : 0 < √(egdFiniteSampleAsympVar (n k) (m k)
        (egdMLE (fun i : Fin (n k) ↦ X i.1 ω))
        (egdMLE (fun j : Fin (m k) ↦ Y j.1 ω))) :=
      Real.sqrt_pos.mpr (egdFiniteSampleAsympVar_pos hnk_pos hmk_pos (egdMLE_pos _) (egdMLE_pos _))
    constructor
    · rintro ⟨hlo, hhi⟩
      refine ⟨?_, ?_⟩
      · rw [div_le_iff₀ hse_pos]; linarith
      · rw [le_div_iff₀ hse_pos]; linarith
    · rintro ⟨hhi, hlo⟩
      rw [div_le_iff₀ hse_pos] at hhi
      rw [le_div_iff₀ hse_pos] at hlo
      exact ⟨by linarith, by linarith⟩
  have hmeas_diff : MeasurableSet (Set.Iic z \ Set.Iio (-z)) :=
    measurableSet_Iic.diff measurableSet_Iio
  have hmap_eq : P.real ((T k) ⁻¹' (Set.Iic z \ Set.Iio (-z))) =
      (P.map (T k)).real (Set.Iic z \ Set.Iio (-z)) := by
    rw [measureReal_def, measureReal_def,
      Measure.map_apply_of_aemeasurable (hT.forall_aemeasurable k) hmeas_diff]
  have hiio_sub : Set.Iio (-z) ⊆ Set.Iic z := fun x hx ↦
    le_trans (le_of_lt hx) (by linarith)
  have hdiff_eq : (P.map (T k)).real (Set.Iic z \ Set.Iio (-z)) =
      (P.map (T k)).real (Set.Iic z) - (P.map (T k)).real (Set.Iio (-z)) :=
    measureReal_sdiff hiio_sub measurableSet_Iio
  have hiic_union : Set.Iic (-z) = Set.Iio (-z) ∪ {-z} := Set.Iio_union_right.symm
  have hiic_meas : (P.map (T k)).real (Set.Iic (-z)) =
      (P.map (T k)).real (Set.Iio (-z)) + (P.map (T k)).real {-z} := by
    rw [hiic_union]
    exact measureReal_union (Set.disjoint_singleton_right.mpr (lt_irrefl (-z)))
      (measurableSet_singleton (-z))
  have hcdf1 : cdf (P.map (T k)) z = (P.map (T k)).real (Set.Iic z) := cdf_eq_real _ _
  have hcdf2 : cdf (P.map (T k)) (-z) = (P.map (T k)).real (Set.Iic (-z)) := cdf_eq_real _ _
  rw [hset_eq, hmap_eq, hdiff_eq, hcdf1, hcdf2, hiic_meas]
  ring

/-- **Asymptotic $100(1 - \omega)\%$ confidence interval coverage (Section 3, lines 173–177)**:
when $z = Z_{\omega/2} > 0$ satisfies $\Phi(z) = 1 - \omega / 2$ for $\omega \in (0, 1)$, the
asymptotic coverage probability of `stressStrengthCI` equals $1 - \omega$. -/
theorem tendsto_prob_mem_stressStrengthCI_of_quantile {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : ℕ → Ω → ℝ} {n m : ℕ → ℕ}
    {p l1 l2 ω z : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hl1 : 0 < l1) (hl2 : 0 < l2)
    (hz : 0 < z) (hquant : cdf (gaussianReal 0 1) z = 1 - ω / 2)
    (hN_top : Tendsto (fun k : ℕ ↦ (n k : ℝ) + (m k : ℝ)) atTop atTop)
    (hp_lim : Tendsto (fun k : ℕ ↦ (n k : ℝ) / ((n k : ℝ) + (m k : ℝ))) atTop (𝓝 p))
    (hindep : iIndepFun (Sum.elim X Y) P)
    (hX : ∀ i, HasLaw (X i) (egdMeasure l1) P)
    (hY : ∀ j, HasLaw (Y j) (egdMeasure l2) P) :
    Tendsto (fun k : ℕ ↦
        P.real {r | stressStrengthFormula l1 l2 ∈
          stressStrengthCI (fun i : Fin (n k) ↦ X i.1 r) (fun j : Fin (m k) ↦ Y j.1 r) z})
      atTop (𝓝 (1 - ω)) := by
  have h := tendsto_prob_mem_stressStrengthCI hp0 hp1 hl1 hl2 hz hN_top hp_lim hindep hX hY
  have hval : 2 * cdf (gaussianReal 0 1) z - 1 = 1 - ω := by
    rw [hquant]
    ring
  rwa [hval] at h

/-- Counterexample to the printed asymptotic variance scaling in Section 3 (line 170 of `main.tex`):
for $(n, m) = (10, 10)$ and $(\lambda_1, \lambda_2) = (1, 1)$, the finite-sample asymptotic
variance $AV(\hat{R}_{ML}) = d^\top I_{10,10}^{-1} d$ is strictly positive and equals
$(47/128)^2 (1/(10 I_1(1)) + 1/(10 I_1(1)))$, whereas multiplying $d^\top I_{10,10}^{-1} d$ by
an extra $1/(n + m) = 1/20$ understates the true variance by a factor of $20$. -/
theorem errata_asympVar_counterexample :
    0 < egdFiniteSampleAsympVar 10 10 1 1 ∧
      egdFiniteSampleAsympVar 10 10 1 1 =
        (47 / 128) ^ 2 * (1 / (10 * egdFisherInfo 1) + 1 / (10 * egdFisherInfo 1)) ∧
      (1 / ((10 : ℝ) + 10)) * egdFiniteSampleAsympVar 10 10 1 1 ≠
        egdFiniteSampleAsympVar 10 10 1 1 := by
  have hpos : 0 < egdFiniteSampleAsympVar 10 10 1 1 :=
    egdFiniteSampleAsympVar_pos (by norm_num) (by norm_num) zero_lt_one zero_lt_one
  have heq : egdFiniteSampleAsympVar 10 10 1 1 =
      (47 / 128) ^ 2 * (1 / (10 * egdFisherInfo 1) + 1 / (10 * egdFisherInfo 1)) := by
    rw [egdFiniteSampleAsympVar_def, errata_partialDeriv_counterexample.2.2.1,
      errata_partialDeriv_counterexample.2.2.2.1]
    norm_num
    ring
  refine ⟨hpos, heq, ?_⟩
  intro hcontra
  linarith

/-- Dataset 1 from Section 5 (`main.tex`, line 269; Xia et al. 2009): breaking strength (MPa)
of $n = 30$ jute fibers at gauge length 10 mm. -/
def jute10mmSample : Fin 30 → ℝ :=
  ![693.73, 704.66, 323.83, 778.17, 123.06, 637.66, 383.43, 151.48, 108.94, 50.16,
    671.49, 183.16, 257.44, 727.23, 291.27, 101.15, 376.42, 163.40, 141.38, 700.74,
    262.90, 353.24, 422.11, 43.93, 590.48, 212.13, 303.90, 506.60, 530.55, 177.25]

/-- Dataset 2 from Section 5 (`main.tex`, line 271; Xia et al. 2009): breaking strength (MPa)
of $m = 30$ jute fibers at gauge length 20 mm. -/
def jute20mmSample : Fin 30 → ℝ :=
  ![71.46, 419.02, 284.64, 585.57, 456.60, 113.85, 187.85, 688.16, 662.66, 45.58,
    578.62, 756.70, 594.29, 166.49, 99.72, 707.36, 765.14, 187.13, 145.96, 350.70,
    547.44, 116.99, 375.81, 581.60, 119.86, 48.01, 200.16, 36.75, 244.53, 83.55]

/-- **Well-definedness of MLEs on the Section 5 jute fiber datasets**: all observations in
`jute10mmSample` and `jute20mmSample` are strictly positive, yielding unique positive MLEs
$(\hat{\lambda}_1, \hat{\lambda}_2)$ solving the score equations, plug-in reliability
$\hat{R}_{ML} \in (0, 1)$, and strictly positive asymptotic variance. -/
theorem jute_fiber_mle_wellDefined :
    (∀ i : Fin 30, 0 < jute10mmSample i) ∧
      (∀ j : Fin 30, 0 < jute20mmSample j) ∧
      (∃! r : ℝ, 0 < r ∧ egdScore1 jute10mmSample r = 0) ∧
      (∃! r : ℝ, 0 < r ∧ egdScore1 jute20mmSample r = 0) ∧
      0 < egdMLE jute10mmSample ∧
      0 < egdMLE jute20mmSample ∧
      egdScore1 jute10mmSample (egdMLE jute10mmSample) = 0 ∧
      egdScore1 jute20mmSample (egdMLE jute20mmSample) = 0 ∧
      0 < stressStrengthMLE jute10mmSample jute20mmSample ∧
      stressStrengthMLE jute10mmSample jute20mmSample < 1 ∧
      0 < egdFiniteSampleAsympVar 30 30 (egdMLE jute10mmSample) (egdMLE jute20mmSample) := by
  have hx1 : ∀ i : Fin 30, 0 < jute10mmSample i := by
    intro i; fin_cases i <;> norm_num [jute10mmSample]
  have hx2 : ∀ j : Fin 30, 0 < jute20mmSample j := by
    intro j; fin_cases j <;> norm_num [jute20mmSample]
  exact ⟨hx1, hx2,
    existsUnique_mle_of_pos (by norm_num) hx1,
    existsUnique_mle_of_pos (by norm_num) hx2,
    egdMLE_pos jute10mmSample,
    egdMLE_pos jute20mmSample,
    egdScore1_egdMLE (by norm_num) hx1,
    egdScore1_egdMLE (by norm_num) hx2,
    stressStrengthMLE_pos jute10mmSample jute20mmSample,
    stressStrengthMLE_lt_one jute10mmSample jute20mmSample,
    egdFiniteSampleAsympVar_pos (by norm_num) (by norm_num)
      (egdMLE_pos jute10mmSample) (egdMLE_pos jute20mmSample)⟩

/-- **Active joint non-vacuity witness on a canonical infinite product probability space**:
realizes independent i.i.d. sequences $X_i \sim EGD(3, 1)$ and $Y_j \sim EGD(3, 3/2)$ on
`Measure.infinitePi` with balanced sample sizes $n_k = k + 1$, $m_k = k + 1$ ($p = 1/2$),
verifying simultaneously that the standing assumptions are jointly satisfiable, the exact
reliability equals $80064 / 125000$, both MLEs are strongly consistent, and $\hat{R}_{ML}$
satisfies both delta-method and studentized asymptotic normality. -/
theorem exists_egd_stressStrength_model_witness :
    ∃ (P : Measure ((ℕ ⊕ ℕ) → ℝ)) (_ : IsProbabilityMeasure P)
      (X Y : ℕ → ((ℕ ⊕ ℕ) → ℝ) → ℝ),
      iIndepFun (Sum.elim X Y) P ∧
      (∀ i, HasLaw (X i) (egdMeasure 1) P) ∧
      (∀ j, HasLaw (Y j) (egdMeasure (3 / 2)) P) ∧
      stressStrengthFormula 1 (3 / 2) = 80064 / 125000 ∧
      (∀ᵐ ω ∂P, Tendsto (fun k ↦ egdMLE (fun i : Fin (k + 1) ↦ X i.1 ω)) atTop (𝓝 1)) ∧
      (∀ᵐ ω ∂P, Tendsto (fun k ↦ egdMLE (fun j : Fin (k + 1) ↦ Y j.1 ω)) atTop (𝓝 (3 / 2))) ∧
      TendstoInDistribution
        (fun k ω ↦ √(((k + 1 : ℕ) : ℝ) + ((k + 1 : ℕ) : ℝ)) *
          (stressStrengthMLE (fun i : Fin (k + 1) ↦ X i.1 ω) (fun j : Fin (k + 1) ↦ Y j.1 ω) -
            stressStrengthFormula 1 (3 / 2)))
        atTop (id : ℝ → ℝ) (fun _ ↦ P)
        (gaussianReal 0 (NNReal.mk (egdAsympVar (1 / 2) 1 (3 / 2))
          (egdAsympVar_pos (by norm_num) (by norm_num) zero_lt_one (by norm_num)).le)) ∧
      TendstoInDistribution
        (fun k ω ↦
          (stressStrengthMLE (fun i : Fin (k + 1) ↦ X i.1 ω) (fun j : Fin (k + 1) ↦ Y j.1 ω) -
              stressStrengthFormula 1 (3 / 2)) /
            √(egdFiniteSampleAsympVar (k + 1) (k + 1)
              (egdMLE (fun i : Fin (k + 1) ↦ X i.1 ω))
              (egdMLE (fun j : Fin (k + 1) ↦ Y j.1 ω))))
        atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 1) := by
  have hl1 : (0 : ℝ) < 1 := zero_lt_one
  have hl2 : (0 : ℝ) < 3 / 2 := by norm_num
  have hp0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) < 1 := by norm_num
  let μ : ℕ ⊕ ℕ → Measure ℝ :=
    Sum.elim (fun _ : ℕ ↦ egdMeasure 1) (fun _ : ℕ ↦ egdMeasure (3 / 2))
  have hμ_prob : ∀ s, IsProbabilityMeasure (μ s) := fun s ↦ by
    rcases s with _ | _
    · exact isProbabilityMeasure_egdMeasure hl1
    · exact isProbabilityMeasure_egdMeasure hl2
  let P : Measure ((ℕ ⊕ ℕ) → ℝ) := Measure.infinitePi μ
  have hP_prob : IsProbabilityMeasure P := inferInstance
  let X : ℕ → ((ℕ ⊕ ℕ) → ℝ) → ℝ := fun i ω ↦ ω (Sum.inl i)
  let Y : ℕ → ((ℕ ⊕ ℕ) → ℝ) → ℝ := fun j ω ↦ ω (Sum.inr j)
  let n : ℕ → ℕ := fun k ↦ k + 1
  let m : ℕ → ℕ := fun k ↦ k + 1
  have hindep : iIndepFun (Sum.elim X Y) P := by
    have heq : Sum.elim X Y = fun (s : ℕ ⊕ ℕ) (ω : (ℕ ⊕ ℕ) → ℝ) ↦ id (ω s) := by
      ext s ω
      rcases s with i | j <;> rfl
    rw [heq]
    exact iIndepFun_infinitePi fun _ ↦ measurable_id
  have hX : ∀ i, HasLaw (X i) (egdMeasure 1) P := fun i ↦
    { aemeasurable := (measurable_pi_apply (Sum.inl i)).aemeasurable
      map_eq := Measure.infinitePi_map_eval μ (Sum.inl i) }
  have hY : ∀ j, HasLaw (Y j) (egdMeasure (3 / 2)) P := fun j ↦
    { aemeasurable := (measurable_pi_apply (Sum.inr j)).aemeasurable
      map_eq := Measure.infinitePi_map_eval μ (Sum.inr j) }
  have hX_indep : iIndepFun X P := hindep.precomp (g := Sum.inl) fun _ _ h ↦ Sum.inl.inj h
  have hY_indep : iIndepFun Y P := hindep.precomp (g := Sum.inr) fun _ _ h ↦ Sum.inr.inj h
  have hN_top : Tendsto (fun k : ℕ ↦ (n k : ℝ) + (m k : ℝ)) atTop atTop := by
    have h1 : Tendsto (fun k : ℕ ↦ (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun k : ℕ ↦ 2 * (k : ℝ) + 2) atTop atTop :=
      (tendsto_const_nhds.pos_mul_atTop zero_lt_two h1).atTop_add tendsto_const_nhds
    refine h2.congr fun k ↦ ?_
    dsimp [n, m]
    push_cast
    ring
  have hp_lim : Tendsto (fun k : ℕ ↦ (n k : ℝ) / ((n k : ℝ) + (m k : ℝ))) atTop (𝓝 (1 / 2)) := by
    refine tendsto_const_nhds.congr fun k ↦ ?_
    dsimp [n, m]
    push_cast
    have hk_ne : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hk_ne]
    ring
  have hn_top : Tendsto n atTop atTop := tendsto_add_atTop_nat 1
  have hm_top : Tendsto m atTop atTop := tendsto_add_atTop_nat 1
  let v12 : ℝ≥0 := NNReal.mk (egdAsympVar (1 / 2) 1 (3 / 2))
    (egdAsympVar_pos hp0 hp1 hl1 hl2).le
  have hdelta : TendstoInDistribution
      (fun k ω ↦ √(((k + 1 : ℕ) : ℝ) + ((k + 1 : ℕ) : ℝ)) *
        (stressStrengthMLE (fun i : Fin (k + 1) ↦ X i.1 ω) (fun j : Fin (k + 1) ↦ Y j.1 ω) -
          stressStrengthFormula 1 (3 / 2)))
      atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 v12) :=
    tendstoInDistribution_stressStrengthMLE hp0 hp1 hl1 hl2 hN_top hp_lim hindep hX hY HasLaw.id
  exact ⟨P, hP_prob, X, Y, hindep, hX, hY, stressStrengthFormula_sim_values.2.1,
    (egdMLE_tendsto_ae hl1 hX_indep hX).mono fun _ h ↦ h.comp hn_top,
    (egdMLE_tendsto_ae hl2 hY_indep hY).mono fun _ h ↦ h.comp hm_top,
    hdelta,
    tendstoInDistribution_studentized_stressStrengthMLE hp0 hp1 hl1 hl2 hN_top hp_lim hindep
      hX hY HasLaw.id⟩

end

end Papers.arxiv_2212_07940

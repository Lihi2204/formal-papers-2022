module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alton Barbehenn, Sihai Dave Zhao, "A
   nonparametric regression alternative to empirical Bayes approaches to simultaneous
   estimation", arXiv:2205.00336, https://arxiv.org/abs/2205.00336. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_00336.ApproximationBounds
public import Papers.arxiv_2205_00336.ConcentrationAndRademacher
public import Papers.arxiv_2205_00336.PwlImplementation
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Papers.arxiv_2205_00336.OracleAndLowerBound

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Convergence Rate of Piecewise Linear SURE Estimator (`thrm-pwl-rate`)

Formalizes Theorem `\ref{thrm-pwl-rate}` of Barbehenn and Zhao (`arXiv:2205.00336`, Section 3
and Appendix B of `supplement.tex`) under standard Lean axioms, covering:
- pointwise oracle-vs-SURE risk decomposition over `classD1`,
- finite-$n$ estimation-error and combined excess-risk upper bounds for `ε`-SURE minimizers
  (`ε ≥ 0`, `pwl_sure_estimation_error_le`, `pwl_sure_excess_risk_le_of_b`,
  `pwl_sure_excess_risk_le`, `pwl_sure_excess_risk_exact_le`), and
- two-sided finite-$n$ and asymptotic (`Asymptotics.IsBigO`) excess-risk bounds
  (`pwl_sure_abs_excess_risk_le`, `pwl_sure_excess_risk_isBigO`).

## Main declarations

- `Papers.arxiv_2205_00336.pwl_sure_estimation_error_le`: finite-$n$ estimation error against any
  integrable comparator in `classD1`.
- `Papers.arxiv_2205_00336.pwl_sure_excess_risk_le_of_b`: finite-$n$ excess risk for arbitrary
  range buffer `b ≥ 0`.
- `Papers.arxiv_2205_00336.pwl_sure_excess_risk_le`,
  `Papers.arxiv_2205_00336.pwl_sure_excess_risk_exact_le`,
  `Papers.arxiv_2205_00336.pwl_sure_abs_excess_risk_le`,
  `Papers.arxiv_2205_00336.pwl_sure_excess_risk_isBigO`: finite-$n$, exact, two-sided, and
  asymptotic forms of Theorem `\ref{thrm-pwl-rate}` with $b_n = \sqrt{3 \sigma^2 \log n}$.

## Source correspondence

Corresponds to Theorem `\ref{thrm-pwl-rate}` in `paper.tex`
(lines 203–209) and its proof in `supplement.tex` (lines 506–625).

## Formalization Notes

None for the upper bound proved here; note that `paper.tex:205` states $\max_i |\theta_i| < C_n$
whereas the proof in `supplement.tex` only needs the non-strict bound $\max_i |\theta_i| \le C_n$,
which our hypotheses take directly.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter Asymptotics
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2205_00336

/-! ### 1. Estimation Error and Excess-Risk Rates for Piecewise Linear SURE (`thrm-pwl-rate`) -/

section PwlRateTheorems

private lemma integrable_sub_abs_gaussian_pwl (θ σ : ℝ) :
    Integrable (fun y : ℝ ↦ |y - θ|) (gaussianReal θ (sigmaSq σ)) :=
  (((memLp_id_gaussianReal (μ := θ) (v := sigmaSq σ) 1).sub
    (memLp_const θ)).integrable le_rfl).abs

private lemma integrable_sub_abs_gaussian_le_pwl (θ : ℝ) {σ : ℝ} (hσ : 0 ≤ σ) :
    ∫ y, |y - θ| ∂gaussianReal θ (sigmaSq σ) ≤ σ := by
  have hmem : MemLp (fun y : ℝ ↦ |y - θ|) 2 (gaussianReal θ (sigmaSq σ)) :=
    ((memLp_id_gaussianReal (μ := θ) (v := sigmaSq σ) 2).sub (memLp_const θ)).abs
  have h1 : MemLp (fun _ : ℝ ↦ (1 : ℝ)) 2 (gaussianReal θ (sigmaSq σ)) := memLp_const 1
  have hcs := integral_mul_le_sqrt_mul_sqrt_pwl (fun _ ↦ abs_nonneg _) (fun _ ↦ zero_le_one)
    hmem h1
  have hsq : ∫ y, (|y - θ| : ℝ) ^ 2 ∂gaussianReal θ (sigmaSq σ) = σ ^ 2 := by
    simp_rw [sq_abs]
    simpa [coe_sigmaSq, Nat.doubleFactorial] using
      TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal θ (sigmaSq σ) 1
  have hone : ∫ _ : ℝ, (1 : ℝ) ^ 2 ∂gaussianReal θ (sigmaSq σ) = 1 := by
    simp [probReal_univ]
  rw [hsq, hone, Real.sqrt_sq hσ, Real.sqrt_one, mul_one] at hcs
  simpa only [mul_one] using hcs

private lemma const_mem_classD1_pwl (σ : ℝ) {n : ℕ} (hn : 0 < n) (b : ℝ) (x : Fin n → ℝ)
    {c : ℝ} (hc : c ∈ Set.Icc (sampleMin hn x - b) (sampleMax hn x + b)) :
    (fun _ : ℝ ↦ c) ∈ classD1 σ hn b x := by
  refine ⟨fun _ ↦ hc, monotone_const, fun _ _ ↦
    (LipschitzWith.const c).lipschitzOnWith.absolutelyContinuousOnInterval, ?_⟩
  have hz : rightDeriv (fun _ : ℝ ↦ c) = 0 := funext fun t ↦
    (hasDerivWithinAt_const t (Set.Ici t) c).derivWithin (uniqueDiffWithinAt_Ici t)
  rw [hz, (eVariationOn.eq_zero_iff _).mpr fun _ _ _ _ ↦ by simp]
  exact bot_le

private lemma memLp_finset_sum_two_pwl {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {s : Finset ι} {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, MemLp (f i) 2 P) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    simp_rw [Finset.sum_insert hat]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma bddAbove_unitMonoClass_weighted_pwl {n : ℕ} (hn : 0 < n) {σ : ℝ} (hσ : 0 ≤ σ)
    (θ x : Fin n → ℝ) :
    BddAbove ((fun u : ℝ → ℝ ↦
      |(n : ℝ)⁻¹ * ∑ i : Fin n, ((x i - θ i) * u (x i) -
        ∫ y, (y - θ i) * u y ∂gaussianReal (θ i) (sigmaSq σ))|) '' unitMonoClass) := by
  let A : ℝ := Finset.univ.sup' (fin_univ_nonempty_pwl hn) (fun i ↦ |x i - θ i|)
  refine ⟨A + σ, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hu_meas : Measurable u := hu.2.measurable
  have hterm : ∀ i : Fin n,
      |(x i - θ i) * u (x i) - ∫ y, (y - θ i) * u y ∂gaussianReal (θ i) (sigmaSq σ)| ≤
        A + σ := fun i ↦ by
    have h1 : |(x i - θ i) * u (x i)| ≤ A := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _)
        (abs_le.mpr ⟨by linarith [(hu.1 (x i)).1], (hu.1 (x i)).2⟩)).trans
        (Finset.le_sup' (fun j ↦ |x j - θ j|) (Finset.mem_univ i))
    have hint : |∫ y, (y - θ i) * u y ∂gaussianReal (θ i) (sigmaSq σ)| ≤ σ := by
      have hint_sub : Integrable (fun y : ℝ ↦ |y - θ i|) (gaussianReal (θ i) (sigmaSq σ)) :=
        integrable_sub_abs_gaussian_pwl (θ i) σ
      have hint_prod : Integrable (fun y : ℝ ↦ (y - θ i) * u y)
          (gaussianReal (θ i) (sigmaSq σ)) :=
        hint_sub.mono' (((measurable_id.sub measurable_const).mul hu_meas).aestronglyMeasurable)
          (ae_of_all _ fun y ↦ by
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_of_le_one_right (abs_nonneg _)
              (abs_le.mpr ⟨by linarith [(hu.1 y).1], (hu.1 y).2⟩))
      refine abs_integral_le_integral_abs.trans ?_
      calc ∫ y, |(y - θ i) * u y| ∂gaussianReal (θ i) (sigmaSq σ)
          ≤ ∫ y, |y - θ i| ∂gaussianReal (θ i) (sigmaSq σ) :=
            integral_mono hint_prod.abs hint_sub fun y ↦ by
              rw [abs_mul]
              exact mul_le_of_le_one_right (abs_nonneg _)
                (abs_le.mpr ⟨by linarith [(hu.1 y).1], (hu.1 y).2⟩)
        _ ≤ σ := integrable_sub_abs_gaussian_le_pwl (θ i) hσ
    exact (abs_sub _ _).trans (add_le_add h1 hint)
  dsimp only
  rw [abs_mul, abs_of_pos (inv_pos.mpr hn_pos)]
  calc (n : ℝ)⁻¹ * |∑ i : Fin n, ((x i - θ i) * u (x i) -
          ∫ y, (y - θ i) * u y ∂gaussianReal (θ i) (sigmaSq σ))|
      ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, |(x i - θ i) * u (x i) -
          ∫ y, (y - θ i) * u y ∂gaussianReal (θ i) (sigmaSq σ)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hn_pos.le)
    _ ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, (A + σ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm i) (inv_nonneg.mpr hn_pos.le)
    _ = A + σ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ hn_pos.ne', one_mul]

private lemma integrable_deriv_of_mem_classD1 {σ : ℝ} (hσ : 0 < σ) {n : ℕ} {hn : 0 < n} {b : ℝ}
    (hb : 0 ≤ b) {x : Fin n → ℝ} {d : ℝ → ℝ} (hd : d ∈ classD1 σ hn b x) (μ : ℝ) :
    Integrable (deriv d) (gaussianReal μ (sigmaSq σ)) := by
  have hmeas : Measurable (rightDeriv d) :=
    measurable_of_boundedVariationOn (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hd.2.2.2)
  have hint_rd : Integrable (rightDeriv d) (gaussianReal μ (sigmaSq σ)) := by
    refine (integrable_const (tauBound σ hn b x)).mono' hmeas.aestronglyMeasurable
      (ae_of_all _ fun z ↦ ?_)
    have hbd := rightDeriv_nonneg_and_le_tauBound_of_mem_classD1 hb hd z
    rw [Real.norm_eq_abs, abs_of_nonneg hbd.1]
    exact hbd.2
  exact hint_rd.congr (rightDeriv_ae_eq_deriv_gaussianReal μ hσ.ne' hd.2.2.1)

private lemma oracleLoss_sub_sureLossRight_le_of_mem_classD1 {σ : ℝ} (hσ : 0 < σ)
    {n : ℕ} (hn : 0 < n) {b C_n : ℝ} (hb : 0 ≤ b) (θ : Fin n → ℝ) (hθ : ∀ i, |θ i| ≤ C_n)
    (x : Fin n → ℝ) {d : ℝ → ℝ} (hd : d ∈ classD1 σ hn b x) :
    let M := Finset.univ.sup' (fin_univ_nonempty_pwl hn) (fun i ↦ |x i - θ i|) + C_n + b
    let W_mono := sSup ((fun u : ℝ → ℝ ↦
      |(n : ℝ)⁻¹ * ∑ i : Fin n, ((x i - θ i) * u (x i) -
        ∫ y, (y - θ i) * u y ∂gaussianReal (θ i) (sigmaSq σ))|) '' unitMonoClass)
    let V_bv := sSup ((fun v : ℝ → ℝ ↦
      |(n : ℝ)⁻¹ * ∑ i : Fin n, (v (x i) -
        ∫ y, v y ∂gaussianReal (θ i) (sigmaSq σ))|) '' unitBVClass)
    |oracleLoss θ d x - sureLossRight σ d x| ≤
      |(n : ℝ)⁻¹ * ∑ i : Fin n, (x i - θ i) ^ 2 - σ ^ 2| +
        2 * |(n : ℝ)⁻¹ * ∑ i : Fin n, (x i - θ i) * θ i| +
        2 * M * |(n : ℝ)⁻¹ * ∑ i : Fin n, (x i - θ i)| +
        4 * M * W_mono +
        8 * M ^ 2 * V_bv := by
  intro M W_mono V_bv
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hM_nn : 0 ≤ M := by
    have hCn : 0 ≤ C_n := (abs_nonneg (θ ⟨0, hn⟩)).trans (hθ ⟨0, hn⟩)
    have hsup : 0 ≤ Finset.univ.sup' (fin_univ_nonempty_pwl hn) (fun i ↦ |x i - θ i|) :=
      (abs_nonneg _).trans (Finset.le_sup' (fun i ↦ |x i - θ i|) (Finset.mem_univ ⟨0, hn⟩))
    dsimp [M]; linarith
  have hstein : ∀ i : Fin n,
      ∫ y, (y - θ i) * d y ∂gaussianReal (θ i) (sigmaSq σ) =
        σ ^ 2 * ∫ y, rightDeriv d y ∂gaussianReal (θ i) (sigmaSq σ) := fun i ↦
    stein_identity_of_absCont_bounded_rightDeriv (θ i) hσ hd.2.2.1
      (abs_apply_le_noiseEnvelope_of_mem_classC0 hn θ hθ
        (classD0_subset_classC0 hn b x (classD1_subset_classD0 σ hn b x hd)))
      (integrable_deriv_of_mem_classD1 hσ hb hd (θ i))
  have hid : oracleLoss θ d x - sureLossRight σ d x =
      (σ ^ 2 - (n : ℝ)⁻¹ * ∑ i : Fin n, (x i - θ i) ^ 2) -
        2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, (x i - θ i) * θ i) +
        2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, ((x i - θ i) * d (x i) -
          ∫ y, (y - θ i) * d y ∂gaussianReal (θ i) (sigmaSq σ))) +
        2 * σ ^ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n,
          (∫ y, rightDeriv d y ∂gaussianReal (θ i) (sigmaSq σ) - rightDeriv d (x i))) := by
    rw [oracleLoss_def, sureLossRight_def]
    have h1 : (n : ℝ)⁻¹ * ∑ _i : Fin n, σ ^ 2 = σ ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ hn_pos.ne', one_mul]
    calc (n : ℝ)⁻¹ * ∑ i : Fin n, (θ i - d (x i)) ^ 2 -
            ((n : ℝ)⁻¹ * ∑ i : Fin n, (x i - d (x i)) ^ 2 +
              2 * σ ^ 2 * (n : ℝ)⁻¹ * ∑ i : Fin n, rightDeriv d (x i) - σ ^ 2)
        = (σ ^ 2 - (n : ℝ)⁻¹ * ∑ i : Fin n, (x i - θ i) ^ 2) -
            2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, (x i - θ i) * θ i) +
            2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, ((x i - θ i) * d (x i) -
              σ ^ 2 * ∫ y, rightDeriv d y ∂gaussianReal (θ i) (sigmaSq σ))) +
            2 * σ ^ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n,
              (∫ y, rightDeriv d y ∂gaussianReal (θ i) (sigmaSq σ) - rightDeriv d (x i))) := by
          have hsq : ∑ i : Fin n, (θ i - d (x i)) ^ 2 - ∑ i : Fin n, (x i - d (x i)) ^ 2 =
              -(∑ i : Fin n, (x i - θ i) ^ 2) - 2 * ∑ i : Fin n, (x i - θ i) * θ i +
                2 * ∑ i : Fin n, (x i - θ i) * d (x i) := by
            rw [← Finset.sum_sub_distrib,
              show (∑ i : Fin n, ((θ i - d (x i)) ^ 2 - (x i - d (x i)) ^ 2)) =
                ∑ i : Fin n, (-(x i - θ i) ^ 2 - 2 * ((x i - θ i) * θ i) +
                  2 * ((x i - θ i) * d (x i))) from Finset.sum_congr rfl fun i _ ↦ by ring,
              Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
              ← Finset.mul_sum, ← Finset.mul_sum]
          have hlin := congrArg ((n : ℝ)⁻¹ * ·) hsq
          rw [mul_sub, mul_add, mul_sub, mul_neg] at hlin
          have hcancel : (n : ℝ)⁻¹ * ∑ i : Fin n,
                (σ ^ 2 * ∫ y, rightDeriv d y ∂gaussianReal (θ i) (sigmaSq σ)) =
              σ ^ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n,
                ∫ y, rightDeriv d y ∂gaussianReal (θ i) (sigmaSq σ)) := by
            rw [← Finset.mul_sum]; ring
          simp_rw [Finset.sum_sub_distrib, mul_sub, hcancel]
          linarith
      _ = (σ ^ 2 - (n : ℝ)⁻¹ * ∑ i : Fin n, (x i - θ i) ^ 2) -
            2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, (x i - θ i) * θ i) +
            2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, ((x i - θ i) * d (x i) -
              ∫ y, (y - θ i) * d y ∂gaussianReal (θ i) (sigmaSq σ))) +
            2 * σ ^ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n,
              (∫ y, rightDeriv d y ∂gaussianReal (θ i) (sigmaSq σ) - rightDeriv d (x i))) := by
          simp_rw [hstein]
  obtain ⟨u, hu, hdu⟩ := exists_unitMonoClass_of_mem_classD0 hn hb
    (classD1_subset_classD0 σ hn b x hd)
  let c₀ : ℝ := sampleMin hn x - b
  let lam : ℝ := lambdaBound hn b x
  have hc₀_abs : |c₀| ≤ M :=
    abs_apply_le_noiseEnvelope_of_mem_classC0 hn θ hθ
      (classD0_subset_classC0 hn b x (classD1_subset_classD0 σ hn b x
        (const_mem_classD1_pwl σ hn b x
          ⟨le_rfl, by linarith [sampleMin_le_sampleMax hn x]⟩))) 0
  have hlam_nn : 0 ≤ lam := by
    dsimp [lam, lambdaBound_def]; linarith [sampleMin_le_sampleMax hn x]
  have hlam_le : lam ≤ 2 * M := by
    have hhi := abs_apply_le_noiseEnvelope_of_mem_classC0 hn θ hθ
      (classD0_subset_classC0 hn b x (classD1_subset_classD0 σ hn b x
        (const_mem_classD1_pwl σ hn b x
          ⟨by linarith [sampleMin_le_sampleMax hn x], le_rfl⟩))) 0
    dsimp [lam, lambdaBound_def]
    linarith [(abs_le.mp hc₀_abs).1, (abs_le.mp hhi).2]
  have hterm3_split : (n : ℝ)⁻¹ * ∑ i : Fin n, ((x i - θ i) * d (x i) -
      ∫ y, (y - θ i) * d y ∂gaussianReal (θ i) (sigmaSq σ)) =
      c₀ * ((n : ℝ)⁻¹ * ∑ i : Fin n, (x i - θ i)) +
        lam * ((n : ℝ)⁻¹ * ∑ i : Fin n, ((x i - θ i) * u (x i) -
          ∫ y, (y - θ i) * u y ∂gaussianReal (θ i) (sigmaSq σ))) := by
    have hu_meas : Measurable u := hu.2.measurable
    have hint_sub : ∀ i : Fin n,
        Integrable (fun y : ℝ ↦ (y - θ i) * u y) (gaussianReal (θ i) (sigmaSq σ)) := fun i ↦ by
      have hint_abs : Integrable (fun y : ℝ ↦ |y - θ i|) (gaussianReal (θ i) (sigmaSq σ)) :=
        integrable_sub_abs_gaussian_pwl (θ i) σ
      exact hint_abs.mono' (((measurable_id.sub measurable_const).mul hu_meas).aestronglyMeasurable)
        (ae_of_all _ fun y ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _)
            (abs_le.mpr ⟨by linarith [(hu.1 y).1], (hu.1 y).2⟩))
    have hint_c₀ : ∀ i : Fin n,
        Integrable (fun y : ℝ ↦ c₀ * (y - θ i)) (gaussianReal (θ i) (sigmaSq σ)) := fun i ↦
      (((memLp_id_gaussianReal 1).integrable le_rfl).sub (integrable_const (θ i))).const_mul c₀
    have hint_y : ∀ i : Fin n,
        ∫ y, (y - θ i) * d y ∂gaussianReal (θ i) (sigmaSq σ) =
          lam * ∫ y, (y - θ i) * u y ∂gaussianReal (θ i) (sigmaSq σ) := fun i ↦ by
      have hrew : (fun y : ℝ ↦ (y - θ i) * d y) =
          fun y ↦ c₀ * (y - θ i) + lam * ((y - θ i) * u y) := funext fun y ↦ by
        rw [hdu y]; dsimp [c₀, lam]; ring
      have hzero_mean : ∫ y, (y - θ i) ∂gaussianReal (θ i) (sigmaSq σ) = 0 := by
        have hid_int : Integrable (fun y : ℝ ↦ y) (gaussianReal (θ i) (sigmaSq σ)) :=
          (memLp_id_gaussianReal 1).integrable le_rfl
        rw [integral_sub hid_int (integrable_const (θ i)), integral_id_gaussianReal,
          integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self]
      rw [hrew, integral_add (hint_c₀ i) ((hint_sub i).const_mul lam), integral_const_mul,
        integral_const_mul, hzero_mean, mul_zero, zero_add]
    have hsum_inner : ∑ i : Fin n, ((x i - θ i) * d (x i) -
          ∫ y, (y - θ i) * d y ∂gaussianReal (θ i) (sigmaSq σ)) =
        c₀ * ∑ i : Fin n, (x i - θ i) +
          lam * ∑ i : Fin n, ((x i - θ i) * u (x i) -
            ∫ y, (y - θ i) * u y ∂gaussianReal (θ i) (sigmaSq σ)) := by
      simp_rw [hint_y, hdu]
      dsimp only [c₀, lam]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum_inner]; ring
  have hW_ge : |(n : ℝ)⁻¹ * ∑ i : Fin n, ((x i - θ i) * u (x i) -
      ∫ y, (y - θ i) * u y ∂gaussianReal (θ i) (sigmaSq σ))| ≤ W_mono :=
    le_csSup (bddAbove_unitMonoClass_weighted_pwl hn hσ.le θ x) ⟨u, hu, rfl⟩
  have hterm3_abs : |2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, ((x i - θ i) * d (x i) -
      ∫ y, (y - θ i) * d y ∂gaussianReal (θ i) (sigmaSq σ)))| ≤
      2 * M * |(n : ℝ)⁻¹ * ∑ i : Fin n, (x i - θ i)| + 4 * M * W_mono := by
    rw [hterm3_split, abs_mul, abs_of_pos two_pos]
    have hc₀_term :
        |c₀ * ((n : ℝ)⁻¹ * ∑ i : Fin n, (x i - θ i))| ≤
          M * |(n : ℝ)⁻¹ * ∑ i : Fin n, (x i - θ i)| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right hc₀_abs (abs_nonneg _)
    have hlam_abs :
        |lam * ((n : ℝ)⁻¹ * ∑ i : Fin n, ((x i - θ i) * u (x i) -
          ∫ y, (y - θ i) * u y ∂gaussianReal (θ i) (sigmaSq σ)))| ≤ 2 * M * W_mono := by
      rw [abs_mul, abs_of_nonneg hlam_nn]
      exact mul_le_mul hlam_le hW_ge (abs_nonneg _) (by positivity)
    linarith [abs_add_le (c₀ * ((n : ℝ)⁻¹ * ∑ i : Fin n, (x i - θ i)))
      (lam * ((n : ℝ)⁻¹ * ∑ i : Fin n, ((x i - θ i) * u (x i) -
        ∫ y, (y - θ i) * u y ∂gaussianReal (θ i) (sigmaSq σ)))), hc₀_term, hlam_abs]
  obtain ⟨v, hv, hdv⟩ := exists_unitBVClass_rightDeriv_of_mem_classD1 hb hd
  let τ : ℝ := tauBound σ hn b x
  have hτ_nn : 0 ≤ τ := tauBound_nonneg σ hn b x
  have h2στ_le : 2 * σ ^ 2 * τ ≤ 8 * M ^ 2 := by
    have hlam_sq : lam ^ 2 ≤ (2 * M) ^ 2 := pow_le_pow_left₀ hlam_nn hlam_le 2
    have hτ_eq : 2 * σ ^ 2 * τ = 2 * lam ^ 2 := by
      dsimp [τ, lam, tauBound_def, lambdaBound_def]
      field_simp [hσ.ne']
    nlinarith
  have hV_ge : |(n : ℝ)⁻¹ * ∑ i : Fin n, (∫ y, v y ∂gaussianReal (θ i) (sigmaSq σ) - v (x i))| ≤
      V_bv := by
    have habs : |(n : ℝ)⁻¹ * ∑ i : Fin n, (∫ y, v y ∂gaussianReal (θ i) (sigmaSq σ) - v (x i))| =
        |(n : ℝ)⁻¹ * ∑ i : Fin n, (v (x i) - ∫ y, v y ∂gaussianReal (θ i) (sigmaSq σ))| := by
      rw [← abs_neg]; congr 1
      have hsum_neg : ∑ i : Fin n, (∫ y, v y ∂gaussianReal (θ i) (sigmaSq σ) - v (x i)) =
          -(∑ i : Fin n, (v (x i) - ∫ y, v y ∂gaussianReal (θ i) (sigmaSq σ))) := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hsum_neg, mul_neg, neg_neg]
    rw [habs]
    refine le_csSup ?_ ⟨v, hv, rfl⟩
    simpa using bddAbove_unitBVClass_emp_pwl hn (fun i ↦ gaussianReal (θ i) (sigmaSq σ))
      (fun _ ↦ 1) x
  have hterm4_abs : |2 * σ ^ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n,
      (∫ y, rightDeriv d y ∂gaussianReal (θ i) (sigmaSq σ) - rightDeriv d (x i)))| ≤
      8 * M ^ 2 * V_bv := by
    have hrew : (n : ℝ)⁻¹ * ∑ i : Fin n,
        (∫ y, rightDeriv d y ∂gaussianReal (θ i) (sigmaSq σ) - rightDeriv d (x i)) =
        τ * ((n : ℝ)⁻¹ * ∑ i : Fin n, (∫ y, v y ∂gaussianReal (θ i) (sigmaSq σ) - v (x i))) := by
      simp_rw [hdv, integral_const_mul]
      have hsum_inner : ∑ i : Fin n,
            (τ * ∫ y, v y ∂gaussianReal (θ i) (sigmaSq σ) - τ * v (x i)) =
          τ * ∑ i : Fin n, (∫ y, v y ∂gaussianReal (θ i) (sigmaSq σ) - v (x i)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hsum_inner]; ring
    rw [hrew, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * σ ^ 2), abs_mul,
      abs_of_nonneg hτ_nn, ← mul_assoc]
    exact mul_le_mul h2στ_le hV_ge (abs_nonneg _) (by positivity)
  rw [hid]
  have h1 : |σ ^ 2 - (n : ℝ)⁻¹ * ∑ i : Fin n, (x i - θ i) ^ 2| =
      |(n : ℝ)⁻¹ * ∑ i : Fin n, (x i - θ i) ^ 2 - σ ^ 2| := abs_sub_comm _ _
  have h2 : |2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, (x i - θ i) * θ i)| =
      2 * |(n : ℝ)⁻¹ * ∑ i : Fin n, (x i - θ i) * θ i| := by
    rw [abs_mul, abs_of_pos two_pos]
  calc |(σ ^ 2 - (n : ℝ)⁻¹ * ∑ i : Fin n, (x i - θ i) ^ 2) -
          2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, (x i - θ i) * θ i) +
          2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, ((x i - θ i) * d (x i) -
            ∫ y, (y - θ i) * d y ∂gaussianReal (θ i) (sigmaSq σ))) +
          2 * σ ^ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n,
            (∫ y, rightDeriv d y ∂gaussianReal (θ i) (sigmaSq σ) - rightDeriv d (x i)))|
      ≤ |σ ^ 2 - (n : ℝ)⁻¹ * ∑ i : Fin n, (x i - θ i) ^ 2| +
          |2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, (x i - θ i) * θ i)| +
          |2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, ((x i - θ i) * d (x i) -
            ∫ y, (y - θ i) * d y ∂gaussianReal (θ i) (sigmaSq σ)))| +
          |2 * σ ^ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n,
            (∫ y, rightDeriv d y ∂gaussianReal (θ i) (sigmaSq σ) - rightDeriv d (x i)))| :=
        (abs_add_le _ _).trans (add_le_add
          ((abs_add_le _ _).trans (add_le_add (abs_sub_le_iff.mpr
            ⟨by linarith [le_abs_self (σ ^ 2 - (n : ℝ)⁻¹ * ∑ i : Fin n, (x i - θ i) ^ 2),
                  neg_le_abs (2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, (x i - θ i) * θ i))],
             by linarith [neg_le_abs (σ ^ 2 - (n : ℝ)⁻¹ * ∑ i : Fin n, (x i - θ i) ^ 2),
                  le_abs_self (2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, (x i - θ i) * θ i))]⟩) le_rfl))
          le_rfl)
    _ ≤ _ := by linarith [h1, h2, hterm3_abs, hterm4_abs]

/-- Estimation-error bound for any `ε`-SURE minimizer over `classD1`:
$$R(\hat{d}; \theta) - \mathbb{E}[R_n(c(X); \theta)] \le
\varepsilon + 21296 \, n^{-1/2} \left(C_n + b_n + \sigma \sqrt{\log(2n) + 1}\right)^2$$
for any integrable comparator $c(X) \in \mathcal{D}_{1,n}(X)$. -/
theorem pwl_sure_estimation_error_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {σ : ℝ} (hσ : 0 < σ) {n : ℕ} (hn : 0 < n) {b C_n ε : ℝ} (hb : 0 ≤ b)
    (θ : Fin n → ℝ) (hθ : ∀ i, |θ i| ≤ C_n) {X : Fin n → Ω → ℝ}
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) (gaussianReal (θ i) (sigmaSq σ)) P)
    {dhat c : Ω → ℝ → ℝ}
    (hdhat : ∀ ω, IsSUREMinimizer σ hn b (fun i ↦ X i ω) (dhat ω) ε)
    (hdhat_meas : AEStronglyMeasurable (fun ω ↦ oracleLoss θ (dhat ω) (fun i ↦ X i ω)) P)
    (hc_mem : ∀ ω, c ω ∈ classD1 σ hn b (fun i ↦ X i ω))
    (hc_meas : AEStronglyMeasurable (fun ω ↦ oracleLoss θ (c ω) (fun i ↦ X i ω)) P) :
    seqRisk P θ X dhat - ∫ ω, oracleLoss θ (c ω) (fun i ↦ X i ω) ∂P ≤
      ε + 21296 * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
        (C_n + b + σ * √(Real.log (2 * (n : ℝ)) + 1)) ^ 2 := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let M : Ω → ℝ := noiseEnvelope hn b C_n θ X
  let T1 : Ω → ℝ := fun ω ↦ |(n : ℝ)⁻¹ * ∑ i : Fin n, (X i ω - θ i) ^ 2 - σ ^ 2|
  let T2 : Ω → ℝ := fun ω ↦ |(n : ℝ)⁻¹ * ∑ i : Fin n, (X i ω - θ i) * θ i|
  let S_avg : Ω → ℝ := fun ω ↦ |(n : ℝ)⁻¹ * ∑ i : Fin n, (X i ω - θ i)|
  let W_mono : Ω → ℝ := fun ω ↦ sSup ((fun u : ℝ → ℝ ↦
    |(n : ℝ)⁻¹ * ∑ i : Fin n, ((X i ω - θ i) * u (X i ω) -
      ∫ y, (y - θ i) * u y ∂gaussianReal (θ i) (sigmaSq σ))|) '' unitMonoClass)
  let V_bv : Ω → ℝ := fun ω ↦ sSup ((fun v : ℝ → ℝ ↦
    |(n : ℝ)⁻¹ * ∑ i : Fin n, (v (X i ω) -
      ∫ y, v y ∂gaussianReal (θ i) (sigmaSq σ))|) '' unitBVClass)
  let B : Ω → ℝ := fun ω ↦ ε + 2 * (T1 ω + 2 * T2 ω + 2 * M ω * S_avg ω +
    4 * M ω * W_mono ω + 8 * (M ω) ^ 2 * V_bv ω)
  have hpt : ∀ ω : Ω,
      oracleLoss θ (dhat ω) (fun i ↦ X i ω) - oracleLoss θ (c ω) (fun i ↦ X i ω) ≤ B ω := by
    intro ω
    have hd_bd := oracleLoss_sub_sureLossRight_le_of_mem_classD1 hσ hn hb θ hθ
      (fun i ↦ X i ω) (hdhat ω).1
    have hc_bd := oracleLoss_sub_sureLossRight_le_of_mem_classD1 hσ hn hb θ hθ
      (fun i ↦ X i ω) (hc_mem ω)
    have hsure := (hdhat ω).2 (c ω) (hc_mem ω)
    dsimp only [B, M, T1, T2, S_avg, W_mono, V_bv]
    rw [noiseEnvelope_def]
    linarith [(abs_le.mp hd_bd).2, (abs_le.mp hc_bd).1, hsure]
  have hT1_int : Integrable T1 P := by
    refine ((integrable_finsetSum _ fun i _ ↦
      (((hlaw i).memLp (memLp_id_gaussianReal 2)).sub (memLp_const (θ i))).integrable_sq).const_mul
      (n : ℝ)⁻¹ |>.sub (integrable_const (σ ^ 2))).abs
  have hT2_int : Integrable T2 P := by
    refine ((integrable_finsetSum _ fun i _ ↦
      ((((hlaw i).memLp (memLp_id_gaussianReal 1)).sub (memLp_const (θ i))).integrable
        le_rfl).mul_const (θ i)).const_mul (n : ℝ)⁻¹).abs
  have hS_mem : MemLp S_avg 2 P := by
    have hsum_mem : MemLp (fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, (X i ω - θ i)) 2 P :=
      (memLp_finset_sum_two_pwl fun i _ ↦
        ((hlaw i).memLp (memLp_id_gaussianReal 2)).sub (memLp_const (θ i))).const_mul _
    exact hsum_mem.norm
  have hW_sq := integrable_sup_unitMonoClass_weighted_sq hn θ hindep hlaw
  have hW_mem : MemLp W_mono 2 P := by
    have hW_eq : W_mono = fun ω ↦ √((W_mono ω) ^ 2) := funext fun ω ↦
      (Real.sqrt_sq (Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact abs_nonneg _))).symm
    have hW_meas : AEStronglyMeasurable W_mono P := by
      rw [hW_eq]
      exact continuous_sqrt.comp_aestronglyMeasurable hW_sq.aestronglyMeasurable
    exact (memLp_two_iff_integrable_sq hW_meas).mpr hW_sq
  have hV_sq := integrable_sup_unitBVClass_sq hn θ hindep hlaw
  have hV_mem : MemLp V_bv 2 P := by
    have hV_eq : V_bv = fun ω ↦ √((V_bv ω) ^ 2) := funext fun ω ↦
      (Real.sqrt_sq (Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact abs_nonneg _))).symm
    have hV_meas : AEStronglyMeasurable V_bv P := by
      rw [hV_eq]
      exact continuous_sqrt.comp_aestronglyMeasurable hV_sq.aestronglyMeasurable
    exact (memLp_two_iff_integrable_sq hV_meas).mpr hV_sq
  have hM2_mem := memLp_noiseEnvelope_two hn (b := b) (C_n := C_n) θ hlaw
  have hM4_mem := memLp_noiseEnvelope_sq_two hσ.le hn (b := b) (C_n := C_n) θ hlaw
  have h12 : Integrable (fun ω ↦ T1 ω + 2 * T2 ω) P := hT1_int.add (hT2_int.const_mul 2)
  have h123 : Integrable (fun ω ↦ T1 ω + 2 * T2 ω + 2 * M ω * S_avg ω) P :=
    h12.add (by
      simpa [mul_assoc] using (hM2_mem.integrable_mul hS_mem).const_mul 2)
  have h1234 : Integrable (fun ω ↦ T1 ω + 2 * T2 ω + 2 * M ω * S_avg ω + 4 * M ω * W_mono ω) P :=
    h123.add (by
      simpa [mul_assoc] using (hM2_mem.integrable_mul hW_mem).const_mul 4)
  have h12345 : Integrable (fun ω ↦ T1 ω + 2 * T2 ω + 2 * M ω * S_avg ω +
      4 * M ω * W_mono ω + 8 * (M ω) ^ 2 * V_bv ω) P :=
    h1234.add (by
      simpa [mul_assoc] using (hM4_mem.integrable_mul hV_mem).const_mul 8)
  have hB_int : Integrable B P := (integrable_const ε).add (h12345.const_mul 2)
  have hd_int := integrable_oracleLoss_of_mem_classC0 hn θ hθ hlaw
    (fun ω ↦ classD0_subset_classC0 hn b _ (classD1_subset_classD0 σ hn b _ (hdhat ω).1))
    hdhat_meas
  have hc_int := integrable_oracleLoss_of_mem_classC0 hn θ hθ hlaw
    (fun ω ↦ classD0_subset_classC0 hn b _ (classD1_subset_classD0 σ hn b _ (hc_mem ω)))
    hc_meas
  have hint_mono : ∫ ω, oracleLoss θ (dhat ω) (fun i ↦ X i ω) ∂P -
      ∫ ω, oracleLoss θ (c ω) (fun i ↦ X i ω) ∂P ≤ ∫ ω, B ω ∂P := by
    rw [← integral_sub hd_int hc_int]
    exact integral_mono (hd_int.sub hc_int) hB_int hpt
  have hCn : 0 ≤ C_n := (abs_nonneg (θ ⟨0, hn⟩)).trans (hθ ⟨0, hn⟩)
  let L := C_n + b + σ * √(Real.log (2 * (n : ℝ)) + 1)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hlog_ge_one : 1 ≤ Real.log (2 * (n : ℝ)) + 1 := by
    have h2n : (1 : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * n)
    linarith [Real.log_nonneg h2n]
  have hsqrt_ge_one : 1 ≤ √(Real.log (2 * (n : ℝ)) + 1) :=
    Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt hlog_ge_one)
  have hσ_le_L : σ ≤ L := by
    dsimp [L]; nlinarith [show 0 ≤ C_n + b by linarith]
  have hCn_le_L : C_n ≤ L := by
    dsimp [L]; linarith [show 0 ≤ σ * √(Real.log (2 * (n : ℝ)) + 1) by positivity]
  have hrpow_pos : 0 ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hinv_sqrt : (√(n : ℝ))⁻¹ = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_neg (Nat.cast_nonneg n)]
  have hT1_bd : ∫ ω, T1 ω ∂P ≤ 2 * (n : ℝ) ^ (-(1 / 2 : ℝ)) * L ^ 2 := by
    have h2 : √(2 : ℝ) ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    refine (integral_abs_inv_mul_sum_sq_sub_le hn θ hindep hlaw).trans ?_
    rw [Real.sqrt_div (by positivity), div_eq_mul_inv, hinv_sqrt]
    calc σ ^ 2 * (√(2 : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)))
        ≤ L ^ 2 * (2 * (n : ℝ) ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul (pow_le_pow_left₀ hσ.le hσ_le_L 2)
            (mul_le_mul_of_nonneg_right h2 hrpow_pos) (by positivity) (sq_nonneg L)
      _ = 2 * (n : ℝ) ^ (-(1 / 2 : ℝ)) * L ^ 2 := by ring
  have hT2_bd : ∫ ω, T2 ω ∂P ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) * L ^ 2 := by
    refine (integral_abs_inv_mul_sum_sub_mul_theta_le hσ.le hn θ hθ hindep hlaw).trans ?_
    rw [div_eq_mul_inv, hinv_sqrt]
    calc σ * C_n * (n : ℝ) ^ (-(1 / 2 : ℝ))
        ≤ L * L * (n : ℝ) ^ (-(1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hσ_le_L hCn_le_L hCn hL) hrpow_pos
      _ = (n : ℝ) ^ (-(1 / 2 : ℝ)) * L ^ 2 := by ring
  obtain ⟨hM2_bd, hM4_bd⟩ := noiseEnvelope_moment_bounds hσ hn hb θ hθ hlaw
  have hS_bd : √(∫ ω, (S_avg ω) ^ 2 ∂P) ≤ L * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have hsq : ∫ ω, (S_avg ω) ^ 2 ∂P = σ ^ 2 / (n : ℝ) := by
      simp_rw [S_avg, sq_abs]
      exact integral_inv_mul_sum_sub_sq_eq hn θ hindep hlaw
    rw [hsq, Real.sqrt_div (sq_nonneg σ), Real.sqrt_sq hσ.le, div_eq_mul_inv, hinv_sqrt]
    exact mul_le_mul_of_nonneg_right hσ_le_L hrpow_pos
  have hW_bd : √(∫ ω, (W_mono ω) ^ 2 ∂P) ≤ 70 * L * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have hsq := (integral_sup_unitMonoClass_weighted_sq_le hn θ hindep hlaw).trans
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by norm_num : (4880 : ℝ) ≤ 70 ^ 2) (sq_nonneg σ))
        (Nat.cast_nonneg n))
    refine (Real.sqrt_le_sqrt hsq).trans ?_
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num),
      Real.sqrt_sq hσ.le, div_eq_mul_inv, hinv_sqrt]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hσ_le_L (by norm_num)) hrpow_pos
  have hV_bd : √(∫ ω, (V_bv ω) ^ 2 ∂P) ≤ 140 * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have hsq := (integral_sup_unitBVClass_sq_le hn θ hindep hlaw).trans
      (div_le_div_of_nonneg_right (by norm_num : (19528 : ℝ) ≤ 140 ^ 2) (Nat.cast_nonneg n))
    refine (Real.sqrt_le_sqrt hsq).trans_eq ?_
    rw [Real.sqrt_div (by positivity), Real.sqrt_sq (by norm_num), div_eq_mul_inv, hinv_sqrt]
  have hcs_MS : ∫ ω, M ω * S_avg ω ∂P ≤ 2 * L * (L * (n : ℝ) ^ (-(1 / 2 : ℝ))) :=
    (integral_mul_le_sqrt_mul_sqrt_pwl (noiseEnvelope_nonneg hn hb θ hθ X)
      (fun _ ↦ abs_nonneg _) hM2_mem hS_mem).trans
      (mul_le_mul hM2_bd hS_bd (Real.sqrt_nonneg _) (by positivity))
  have hcs_MW :=
    (integral_mul_le_sqrt_mul_sqrt_pwl (noiseEnvelope_nonneg hn hb θ hθ X)
      (fun _ ↦ Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact abs_nonneg _)) hM2_mem hW_mem).trans
      (mul_le_mul hM2_bd hW_bd (Real.sqrt_nonneg _) (by positivity))
  have hcs_MV :=
    (integral_mul_le_sqrt_mul_sqrt_pwl (fun _ ↦ sq_nonneg _)
      (fun _ ↦ Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact abs_nonneg _)) hM4_mem hV_mem).trans
      (mul_le_mul hM4_bd hV_bd (Real.sqrt_nonneg _) (by positivity))
  have hm3 : Integrable (fun ω ↦ 2 * M ω * S_avg ω) P := by
    simpa [mul_assoc] using (hM2_mem.integrable_mul hS_mem).const_mul 2
  have hm4 : Integrable (fun ω ↦ 4 * M ω * W_mono ω) P := by
    simpa [mul_assoc] using (hM2_mem.integrable_mul hW_mem).const_mul 4
  have hm5 : Integrable (fun ω ↦ 8 * (M ω) ^ 2 * V_bv ω) P := by
    simpa [mul_assoc] using (hM4_mem.integrable_mul hV_mem).const_mul 8
  have hB_int_eq : ∫ ω, B ω ∂P =
      ε + 2 * (∫ ω, T1 ω ∂P + 2 * ∫ ω, T2 ω ∂P + 2 * ∫ ω, M ω * S_avg ω ∂P +
        4 * ∫ ω, M ω * W_mono ω ∂P + 8 * ∫ ω, (M ω) ^ 2 * V_bv ω ∂P) := by
    dsimp only [B]
    rw [integral_add (integrable_const ε) (h12345.const_mul 2), integral_const, probReal_univ,
      smul_eq_mul, one_mul, integral_const_mul, integral_add h1234 hm5, integral_add h123 hm4,
      integral_add h12 hm3, integral_add hT1_int (hT2_int.const_mul 2), integral_const_mul]
    have h3 : ∫ ω, 2 * M ω * S_avg ω ∂P = 2 * ∫ ω, M ω * S_avg ω ∂P := by
      simp_rw [mul_assoc (2 : ℝ), integral_const_mul]
    have h4 : ∫ ω, 4 * M ω * W_mono ω ∂P = 4 * ∫ ω, M ω * W_mono ω ∂P := by
      simp_rw [mul_assoc (4 : ℝ), integral_const_mul]
    have h5 : ∫ ω, 8 * (M ω) ^ 2 * V_bv ω ∂P = 8 * ∫ ω, (M ω) ^ 2 * V_bv ω ∂P := by
      simp_rw [mul_assoc (8 : ℝ), integral_const_mul]
    rw [h3, h4, h5]
  rw [seqRisk_def]
  rw [hB_int_eq] at hint_mono
  have hcomb : 2 * (2 * (n : ℝ) ^ (-(1 / 2 : ℝ)) * L ^ 2 +
      2 * ((n : ℝ) ^ (-(1 / 2 : ℝ)) * L ^ 2) +
      2 * (2 * L * (L * (n : ℝ) ^ (-(1 / 2 : ℝ)))) +
      4 * (2 * L * (70 * L * (n : ℝ) ^ (-(1 / 2 : ℝ)))) +
      8 * (9 * L ^ 2 * (140 * (n : ℝ) ^ (-(1 / 2 : ℝ))))) =
      21296 * (n : ℝ) ^ (-(1 / 2 : ℝ)) * L ^ 2 := by ring
  dsimp only [L] at hcomb hT1_bd hT2_bd hcs_MS hcs_MW hcs_MV
  linarith

/-- Combined estimation and approximation excess-risk bound for any `b ≥ 0`, `3 ≤ n`, and
`ε`-SURE minimizer (`ε ≥ 0`) over `classD1`. -/
theorem pwl_sure_excess_risk_le_of_b {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {σ : ℝ} (hσ : 0 < σ) {n : ℕ} (hn : 3 ≤ n) {b C_n ε : ℝ} (hb : 0 ≤ b)
    (θ : Fin n → ℝ) (hθ : ∀ i, |θ i| ≤ C_n) {X : Fin n → Ω → ℝ}
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) (gaussianReal (θ i) (sigmaSq σ)) P)
    {dhat : Ω → ℝ → ℝ}
    (hdhat : ∀ ω, IsSUREMinimizer σ (by omega : 0 < n) b (fun i ↦ X i ω) (dhat ω) ε)
    (hdhat_meas : AEStronglyMeasurable (fun ω ↦ oracleLoss θ (dhat ω) (fun i ↦ X i ω)) P) :
    seqRisk P θ X dhat - seqRiskFixed P θ X (oracleEst σ θ) ≤
      ε + (21296 * (n : ℝ) ^ (-(1 / 2 : ℝ)) +
        96 * (n : ℝ) * Real.exp (-b ^ 2 / (2 * σ ^ 2))) *
        (C_n + b + σ * √(Real.log (2 * (n : ℝ)) + 1)) ^ 2 := by
  classical
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hn0 : 0 < n := by omega
  let a : Ω → ℝ := fun ω ↦ sampleMin hn0 (fun i ↦ X i ω) - b
  let B : Ω → ℝ := fun ω ↦ sampleMax hn0 (fun i ↦ X i ω) + b
  let E_good : Set Ω := {ω | oracleEst σ θ ∈ classD1 σ hn0 b (fun i ↦ X i ω)}
  let c : Ω → ℝ → ℝ := fun ω ↦
    if oracleEst σ θ ∈ classD1 σ hn0 b (fun i ↦ X i ω) then oracleEst σ θ
    else if oracleLoss θ (fun _ ↦ a ω) (fun i ↦ X i ω) ≤
        oracleLoss θ (fun _ ↦ B ω) (fun i ↦ X i ω) then
      fun _ ↦ a ω
    else fun _ ↦ B ω
  have hc_mem : ∀ ω, c ω ∈ classD1 σ hn0 b (fun i ↦ X i ω) := fun ω ↦ by
    dsimp only [c]; split_ifs
    · assumption
    · exact const_mem_classD1_pwl σ hn0 b _
        ⟨le_rfl, by dsimp [a, B]; linarith [sampleMin_le_sampleMax hn0 (fun i ↦ X i ω)]⟩
    · exact const_mem_classD1_pwl σ hn0 b _
        ⟨by dsimp [a, B]; linarith [sampleMin_le_sampleMax hn0 (fun i ↦ X i ω)], le_rfl⟩
  have hX_vec : AEMeasurable (fun ω (i : Fin n) ↦ X i ω) P :=
    AEMeasurable.of_eval fun i ↦ (hlaw i).aemeasurable
  have ha_meas : AEMeasurable a P :=
    ((measurable_sampleMin hn0).comp_aemeasurable hX_vec).sub_const b
  have hB_meas : AEMeasurable B P :=
    ((measurable_sampleMax hn0).comp_aemeasurable hX_vec).add_const b
  have hloss_const_meas : ∀ {r : Ω → ℝ}, AEMeasurable r P →
      AEMeasurable (fun ω ↦ oracleLoss θ (fun _ ↦ r ω) (fun i ↦ X i ω)) P := fun {r} hr ↦ by
    rw [funext fun ω ↦ oracleLoss_def θ (fun _ ↦ r ω) (fun i ↦ X i ω)]
    exact (by fun_prop : Continuous fun y : ℝ ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, (θ i - y) ^ 2)
      |>.measurable.comp_aemeasurable hr
  have horacle_int : Integrable (fun ω ↦ oracleLoss θ (oracleEst σ θ) (fun i ↦ X i ω)) P := by
    obtain ⟨Mo, _, hMo⟩ := oracleEst_abs_le_const hσ hn0 θ
    have hterm : ∀ i : Fin n, Integrable (fun ω ↦ (θ i - oracleEst σ θ (X i ω)) ^ 2) P :=
      fun i ↦
        (MemLp.of_bound ((measurable_const.sub
          (continuous_oracleEst_pwl hσ hn0 θ).measurable).comp_aemeasurable
          (hlaw i).aemeasurable).aestronglyMeasurable (|θ i| + Mo) (ae_of_all _ fun ω ↦ by
            dsimp only [Function.comp_def, Pi.sub_apply]; rw [Real.norm_eq_abs]
            linarith [abs_sub (θ i) (oracleEst σ θ (X i ω)), hMo (X i ω)])).integrable_sq
    simp_rw [oracleLoss_def]
    exact (integrable_finsetSum Finset.univ fun i _ ↦ hterm i).const_mul (n : ℝ)⁻¹
  have hE_null : NullMeasurableSet E_good P :=
    nullMeasurableSet_oracleEst_mem_classD1 hσ hn0 b θ fun i ↦ (hlaw i).aemeasurable
  have hc_loss_eq : (fun ω ↦ oracleLoss θ (c ω) (fun i ↦ X i ω)) =
      fun ω ↦ E_good.indicator (fun ω' ↦ oracleLoss θ (oracleEst σ θ) (fun i ↦ X i ω')) ω +
        E_goodᶜ.indicator (fun ω' ↦
          min (oracleLoss θ (fun _ ↦ a ω') (fun i ↦ X i ω'))
              (oracleLoss θ (fun _ ↦ B ω') (fun i ↦ X i ω'))) ω := by
    ext ω
    by_cases hω : ω ∈ E_good
    · have hmem : oracleEst σ θ ∈ classD1 σ hn0 b (fun i ↦ X i ω) := hω
      have hnotc : ω ∉ E_goodᶜ := fun hc ↦ hc hω
      dsimp only [c]
      rw [ite_eq_left_iff.mpr fun hn ↦ absurd hmem hn, indicator_of_mem hω,
        indicator_of_notMem hnotc, add_zero]
    · have hnot : oracleEst σ θ ∉ classD1 σ hn0 b (fun i ↦ X i ω) := hω
      have hmemc : ω ∈ E_goodᶜ := hω
      dsimp only [c]
      rw [ite_eq_right_iff.mpr fun hm ↦ absurd hm hnot, indicator_of_notMem hω,
        indicator_of_mem hmemc, zero_add]
      split_ifs with hle
      · exact (min_eq_left hle).symm
      · exact (min_eq_right (le_of_not_ge hle)).symm
  have hc_meas : AEStronglyMeasurable (fun ω ↦ oracleLoss θ (c ω) (fun i ↦ X i ω)) P := by
    rw [hc_loss_eq]
    exact (horacle_int.aestronglyMeasurable.indicator₀ hE_null).add
      (((hloss_const_meas ha_meas).min
        (hloss_const_meas hB_meas)).aestronglyMeasurable.indicator₀ hE_null.compl)
  have hc_int := integrable_oracleLoss_of_mem_classC0 hn0 θ hθ hlaw
    (fun ω ↦ classD0_subset_classC0 hn0 b _ (classD1_subset_classD0 σ hn0 b _ (hc_mem ω)))
    hc_meas
  have hdiff_eq : (∫ ω, oracleLoss θ (c ω) (fun i ↦ X i ω) ∂P) -
        seqRiskFixed P θ X (oracleEst σ θ) =
      ∫ ω in E_goodᶜ, (oracleLoss θ (c ω) (fun i ↦ X i ω) -
        oracleLoss θ (oracleEst σ θ) (fun i ↦ X i ω)) ∂P := by
    rw [seqRiskFixed_def, ← integral_sub hc_int horacle_int, ← integral_indicator₀ hE_null.compl]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    by_cases hω : ω ∈ E_good
    · have hmem : oracleEst σ θ ∈ classD1 σ hn0 b (fun i ↦ X i ω) := hω
      have hnotc : ω ∉ E_goodᶜ := fun hc ↦ hc hω
      rw [indicator_of_notMem hnotc]
      dsimp only [c]
      rw [ite_eq_left_iff.mpr fun hn ↦ absurd hmem hn, sub_self]
    · have hmemc : ω ∈ E_goodᶜ := hω
      rw [indicator_of_mem hmemc]
  have h_lo : ∀ ω, sampleMin hn0 θ < sampleMin hn0 (fun i ↦ X i ω) - b →
      oracleLoss θ (c ω) (fun i ↦ X i ω) ≤
        oracleLoss θ (fun _ ↦ sampleMin hn0 (fun i ↦ X i ω) - b) (fun i ↦ X i ω) :=
    fun ω hlt ↦ by
      have hnot : oracleEst σ θ ∉ classD1 σ hn0 b (fun i ↦ X i ω) := fun hm ↦
        hlt.not_ge ((oracleEst_mem_classD1_iff hσ hn0).mp hm).1
      dsimp only [c]; rw [ite_eq_right_iff.mpr fun hm ↦ absurd hm hnot]
      split_ifs with hle
      · exact le_rfl
      · exact le_of_not_ge hle
  have h_hi : ∀ ω, sampleMax hn0 (fun i ↦ X i ω) + b < sampleMax hn0 θ →
      oracleLoss θ (c ω) (fun i ↦ X i ω) ≤
        oracleLoss θ (fun _ ↦ sampleMax hn0 (fun i ↦ X i ω) + b) (fun i ↦ X i ω) :=
    fun ω hlt ↦ by
      have hnot : oracleEst σ θ ∉ classD1 σ hn0 b (fun i ↦ X i ω) := fun hm ↦
        hlt.not_ge ((oracleEst_mem_classD1_iff hσ hn0).mp hm).2
      dsimp only [c]; rw [ite_eq_right_iff.mpr fun hm ↦ absurd hm hnot]
      split_ifs with hle
      · exact hle
      · exact le_rfl
  have hclip := setIntegral_oracleLoss_sub_oracleEst_le_of_clip hσ hn hb θ hθ hindep hlaw
    h_lo h_hi
  have hprob := measureReal_oracleEst_notMem_classD1_le hσ hn0 θ hlaw hb
  have hCn : 0 ≤ C_n := (abs_nonneg (θ ⟨0, hn0⟩)).trans (hθ ⟨0, hn0⟩)
  let L := C_n + b + σ * √(Real.log (2 * (n : ℝ)) + 1)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hlogn_sq : Real.log (n : ℝ) ≤ Real.log (2 * (n : ℝ)) + 1 := by
    have hle : (n : ℝ) ≤ 2 * (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    linarith [Real.log_le_log (Nat.cast_pos.mpr hn0) hle]
  have hlogn_le : √(Real.log (n : ℝ)) ≤ √(Real.log (2 * (n : ℝ)) + 1) :=
    Real.sqrt_le_sqrt hlogn_sq
  have hpoly_le : 5 * σ ^ 2 * Real.log (n : ℝ) +
      4 * σ * (4 * C_n + b) * √(Real.log (n : ℝ)) +
      (b ^ 2 + 8 * b * C_n + 12 * C_n ^ 2) ≤ 16 * L ^ 2 := by
    let S := σ * √(Real.log (2 * (n : ℝ)) + 1)
    have hS_nn : 0 ≤ S := by dsimp [S]; positivity
    have hlog2_pos : 0 ≤ Real.log (2 * (n : ℝ)) + 1 := by
      have h2n : (1 : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * n)
      linarith [Real.log_nonneg h2n]
    have h1 : σ ^ 2 * Real.log (n : ℝ) ≤ S ^ 2 := by
      dsimp only [S]
      rw [mul_pow, Real.sq_sqrt hlog2_pos]
      exact mul_le_mul_of_nonneg_left hlogn_sq (sq_nonneg σ)
    have h2 : σ * √(Real.log (n : ℝ)) ≤ S :=
      mul_le_mul_of_nonneg_left hlogn_le hσ.le
    have hmid : 4 * σ * (4 * C_n + b) * √(Real.log (n : ℝ)) ≤ 4 * (4 * C_n + b) * S := by
      calc 4 * σ * (4 * C_n + b) * √(Real.log (n : ℝ))
          = 4 * (4 * C_n + b) * (σ * √(Real.log (n : ℝ))) := by ring
        _ ≤ 4 * (4 * C_n + b) * S := mul_le_mul_of_nonneg_left h2 (by positivity)
    dsimp only [L]
    change _ ≤ 16 * (C_n + b + S) ^ 2
    nlinarith [h1, hmid, mul_nonneg hCn hb, mul_nonneg hCn hS_nn, mul_nonneg hb hS_nn,
      sq_nonneg C_n, sq_nonneg b, sq_nonneg S]
  have happrox : ∫ ω, oracleLoss θ (c ω) (fun i ↦ X i ω) ∂P -
      seqRiskFixed P θ X (oracleEst σ θ) ≤
      96 * (n : ℝ) * Real.exp (-b ^ 2 / (2 * σ ^ 2)) * L ^ 2 := by
    rw [hdiff_eq]
    calc ∫ ω in E_goodᶜ, (oracleLoss θ (c ω) (fun i ↦ X i ω) -
            oracleLoss θ (oracleEst σ θ) (fun i ↦ X i ω)) ∂P
        ≤ (5 * σ ^ 2 * Real.log (n : ℝ) + 4 * σ * (4 * C_n + b) * √(Real.log (n : ℝ)) +
            (b ^ 2 + 8 * b * C_n + 12 * C_n ^ 2)) * P.real E_goodᶜ := hclip
      _ ≤ (16 * L ^ 2) * (6 * (n : ℝ) * Real.exp (-b ^ 2 / (2 * σ ^ 2))) :=
          mul_le_mul hpoly_le hprob measureReal_nonneg (by positivity)
      _ = 96 * (n : ℝ) * Real.exp (-b ^ 2 / (2 * σ ^ 2)) * L ^ 2 := by ring
  have hest := pwl_sure_estimation_error_le hσ hn0 hb θ hθ hindep hlaw hdhat hdhat_meas
    hc_mem hc_meas
  dsimp only [L] at happrox
  linarith

private lemma pwl_scale_L_sq_le {σ C_n : ℝ} (hσ : 0 < σ) (hCn : 0 ≤ C_n) {n : ℕ} (hn : 3 ≤ n) :
    let b : ℝ := √(3 * σ ^ 2 * Real.log (n : ℝ))
    (C_n + b + σ * √(Real.log (2 * (n : ℝ)) + 1)) ^ 2 ≤
      16 * max 1 (σ ^ 2) * (C_n + √(Real.log (n : ℝ))) ^ 2 := by
  intro b
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlog3 : 1 < Real.log (n : ℝ) := by
    have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hexp : Real.exp 1 < (n : ℝ) :=
      lt_of_lt_of_le (Real.exp_one_lt_d9.trans (by norm_num : (2.7182818286 : ℝ) < 3)) hn3
    exact (Real.lt_log_iff_exp_lt hn_pos).mpr hexp
  have hlog2 : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
  have hlog2n : Real.log (2 * (n : ℝ)) + 1 ≤ 4 * Real.log (n : ℝ) := by
    rw [Real.log_mul two_ne_zero hn_pos.ne']
    linarith
  have hsqrt1 : √(Real.log (2 * (n : ℝ)) + 1) ≤ 2 * √(Real.log (n : ℝ)) := by
    refine (Real.sqrt_le_sqrt hlog2n).trans_eq ?_
    rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hb_le : b ≤ 2 * σ * √(Real.log (n : ℝ)) := by
    dsimp only [b]
    have hle : 3 * σ ^ 2 * Real.log (n : ℝ) ≤ (2 * σ * √(Real.log (n : ℝ))) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith : 0 ≤ Real.log (n : ℝ))]
      nlinarith [sq_nonneg σ]
    exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (by positivity))
  have hsig_max : σ ≤ √(max 1 (σ ^ 2)) := by
    have h := Real.sqrt_le_sqrt (le_max_right (1 : ℝ) (σ ^ 2))
    rwa [Real.sqrt_sq hσ.le] at h
  have hone_max : 1 ≤ √(max 1 (σ ^ 2)) := by
    have h := Real.sqrt_le_sqrt (le_max_left (1 : ℝ) (σ ^ 2))
    rwa [Real.sqrt_one] at h
  have hlin : C_n + b + σ * √(Real.log (2 * (n : ℝ)) + 1) ≤
      4 * √(max 1 (σ ^ 2)) * (C_n + √(Real.log (n : ℝ))) := by
    have h1 : C_n ≤ √(max 1 (σ ^ 2)) * C_n := by nlinarith
    have h2 : σ * √(Real.log (n : ℝ)) ≤ √(max 1 (σ ^ 2)) * √(Real.log (n : ℝ)) :=
      mul_le_mul_of_nonneg_right hsig_max (Real.sqrt_nonneg _)
    have h3 : σ * √(Real.log (2 * (n : ℝ)) + 1) ≤ 2 * σ * √(Real.log (n : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hsqrt1 hσ.le; linarith
    linarith
  calc (C_n + b + σ * √(Real.log (2 * (n : ℝ)) + 1)) ^ 2
      ≤ (4 * √(max 1 (σ ^ 2)) * (C_n + √(Real.log (n : ℝ)))) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hlin 2
    _ = 16 * (√(max 1 (σ ^ 2))) ^ 2 * (C_n + √(Real.log (n : ℝ))) ^ 2 := by ring
    _ = 16 * max 1 (σ ^ 2) * (C_n + √(Real.log (n : ℝ))) ^ 2 := by
        rw [Real.sq_sqrt (by positivity)]

/-- **Theorem `\ref{thrm-pwl-rate}` (finite-$n$ form with `ε ≥ 0`)**:
with $b_n = \sqrt{3\sigma^2 \log n}$ and any `ε`-SURE minimizer $\hat{d} \in \mathcal{D}_{1,n}$
($\varepsilon \ge 0$, $n \ge 3$),
$$R(\hat{d}; \theta) - R(d^*; \theta) \le
\varepsilon + 350000 \max(1, \sigma^2) \, n^{-1/2} \left(C_n + \log^{1/2} n\right)^2.$$ -/
theorem pwl_sure_excess_risk_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {σ : ℝ} (hσ : 0 < σ) {n : ℕ} (hn : 3 ≤ n) {C_n ε : ℝ}
    (θ : Fin n → ℝ) (hθ : ∀ i, |θ i| ≤ C_n) {X : Fin n → Ω → ℝ}
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) (gaussianReal (θ i) (sigmaSq σ)) P)
    {dhat : Ω → ℝ → ℝ}
    (hdhat : ∀ ω, IsSUREMinimizer σ (by omega : 0 < n) (√(3 * σ ^ 2 * Real.log n))
      (fun i ↦ X i ω) (dhat ω) ε)
    (hdhat_meas : AEStronglyMeasurable (fun ω ↦ oracleLoss θ (dhat ω) (fun i ↦ X i ω)) P) :
    seqRisk P θ X dhat - seqRiskFixed P θ X (oracleEst σ θ) ≤
      ε + 350000 * max 1 (σ ^ 2) * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
        (C_n + √(Real.log (n : ℝ))) ^ 2 := by
  have hn0 : 0 < n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
  let b : ℝ := √(3 * σ ^ 2 * Real.log (n : ℝ))
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have hrad_nn : 0 ≤ 3 * σ ^ 2 * Real.log (n : ℝ) := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    exact mul_nonneg (by positivity) (Real.log_nonneg hn1)
  have hexp_eq : (n : ℝ) * Real.exp (-b ^ 2 / (2 * σ ^ 2)) = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    dsimp only [b]
    rw [Real.sq_sqrt hrad_nn,
      show -(3 * σ ^ 2 * Real.log (n : ℝ)) / (2 * σ ^ 2) =
        (-(3 / 2 : ℝ)) * Real.log (n : ℝ) by field_simp [hσ.ne'],
      mul_comm (-(3 / 2 : ℝ)) (Real.log (n : ℝ)), Real.exp_mul, Real.exp_log hn_pos]
    conv_lhs => lhs; rw [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_add hn_pos]
    norm_num
  have hCn : 0 ≤ C_n := (abs_nonneg (θ ⟨0, hn0⟩)).trans (hθ ⟨0, hn0⟩)
  have hL_le := pwl_scale_L_sq_le hσ hCn hn
  have hbase := pwl_sure_excess_risk_le_of_b hσ hn hb θ hθ hindep hlaw hdhat hdhat_meas
  rw [show 21296 * (n : ℝ) ^ (-(1 / 2 : ℝ)) + 96 * (n : ℝ) * Real.exp (-b ^ 2 / (2 * σ ^ 2)) =
      21392 * (n : ℝ) ^ (-(1 / 2 : ℝ)) by rw [mul_assoc 96, hexp_eq]; ring] at hbase
  have hrpow_nn : 0 ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hprod : 21392 * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
      (C_n + b + σ * √(Real.log (2 * (n : ℝ)) + 1)) ^ 2 ≤
      350000 * max 1 (σ ^ 2) * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
        (C_n + √(Real.log (n : ℝ))) ^ 2 := by
    calc 21392 * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
            (C_n + b + σ * √(Real.log (2 * (n : ℝ)) + 1)) ^ 2
        ≤ 21392 * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
            (16 * max 1 (σ ^ 2) * (C_n + √(Real.log (n : ℝ))) ^ 2) :=
          mul_le_mul_of_nonneg_left hL_le (by positivity)
      _ ≤ 350000 * max 1 (σ ^ 2) * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
            (C_n + √(Real.log (n : ℝ))) ^ 2 := by
          nlinarith [sq_nonneg (C_n + √(Real.log (n : ℝ))), le_max_left (1 : ℝ) (σ ^ 2)]
  linarith

/-- **Theorem `\ref{thrm-pwl-rate}` (exact SURE minimizer `ε = 0`)**. -/
theorem pwl_sure_excess_risk_exact_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {σ : ℝ} (hσ : 0 < σ) {n : ℕ} (hn : 3 ≤ n) {C_n : ℝ}
    (θ : Fin n → ℝ) (hθ : ∀ i, |θ i| ≤ C_n) {X : Fin n → Ω → ℝ}
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) (gaussianReal (θ i) (sigmaSq σ)) P)
    {dhat : Ω → ℝ → ℝ}
    (hdhat : ∀ ω, IsSUREMinimizer σ (by omega : 0 < n) (√(3 * σ ^ 2 * Real.log n))
      (fun i ↦ X i ω) (dhat ω) 0)
    (hdhat_meas : AEStronglyMeasurable (fun ω ↦ oracleLoss θ (dhat ω) (fun i ↦ X i ω)) P) :
    seqRisk P θ X dhat - seqRiskFixed P θ X (oracleEst σ θ) ≤
      350000 * max 1 (σ ^ 2) * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
        (C_n + √(Real.log (n : ℝ))) ^ 2 := by
  simpa using pwl_sure_excess_risk_le hσ hn θ hθ hindep hlaw hdhat hdhat_meas

/-- Two-sided excess-risk bound $|R(\hat{d}; \theta) - R(d^*; \theta)|$ for Theorem
`\ref{thrm-pwl-rate}`. -/
theorem pwl_sure_abs_excess_risk_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {σ : ℝ} (hσ : 0 < σ) {n : ℕ} (hn : 3 ≤ n) {C_n ε : ℝ} (hε : 0 ≤ ε)
    (θ : Fin n → ℝ) (hθ : ∀ i, |θ i| ≤ C_n) {X : Fin n → Ω → ℝ}
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) (gaussianReal (θ i) (sigmaSq σ)) P)
    {dhat : Ω → ℝ → ℝ}
    (hdhat : ∀ ω, IsSUREMinimizer σ (by omega : 0 < n) (√(3 * σ ^ 2 * Real.log n))
      (fun i ↦ X i ω) (dhat ω) ε)
    (hdhat_meas : AEStronglyMeasurable (fun ω ↦ oracleLoss θ (dhat ω) (fun i ↦ X i ω)) P) :
    |seqRisk P θ X dhat - seqRiskFixed P θ X (oracleEst σ θ)| ≤
      ε + 350000 * max 1 (σ ^ 2) * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
        (C_n + √(Real.log (n : ℝ))) ^ 2 := by
  have hn0 : 0 < n := by omega
  let b : ℝ := √(3 * σ ^ 2 * Real.log (n : ℝ))
  have hup := pwl_sure_excess_risk_le hσ hn θ hθ hindep hlaw hdhat hdhat_meas
  have hlo := seqRisk_sub_oracleEst_lower_bound_of_mem_classC0 hσ hn0 (Real.sqrt_nonneg _) θ hθ
    hindep hlaw
    (fun ω ↦ classD0_subset_classC0 hn0 b _ (classD1_subset_classD0 σ hn0 b _ (hdhat ω).1))
    hdhat_meas
  have hCn : 0 ≤ C_n := (abs_nonneg (θ ⟨0, hn0⟩)).trans (hθ ⟨0, hn0⟩)
  have hL_le := pwl_scale_L_sq_le hσ hCn hn
  have hrpow_nn : 0 ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hlo_bd : 11200 * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
      (C_n + b + σ * √(Real.log (2 * (n : ℝ)) + 1)) ^ 2 ≤
      ε + 350000 * max 1 (σ ^ 2) * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
        (C_n + √(Real.log (n : ℝ))) ^ 2 := by
    calc 11200 * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
            (C_n + b + σ * √(Real.log (2 * (n : ℝ)) + 1)) ^ 2
        ≤ 11200 * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
            (16 * max 1 (σ ^ 2) * (C_n + √(Real.log (n : ℝ))) ^ 2) :=
          mul_le_mul_of_nonneg_left hL_le (by positivity)
      _ ≤ ε + 350000 * max 1 (σ ^ 2) * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
            (C_n + √(Real.log (n : ℝ))) ^ 2 := by
          nlinarith [sq_nonneg (C_n + √(Real.log (n : ℝ))), le_max_left (1 : ℝ) (σ ^ 2)]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Theorem `\ref{thrm-pwl-rate}` (`Asymptotics.IsBigO` form)**:
$$R(\hat{d}; \theta) - R(d^*; \theta) =
  \mathcal{O}\left\{ n^{-1/2} \left(C_n + \log^{1/2} n \right)^2 \right\}$$
as $n \to \infty$ (`paper.tex:207`). -/
theorem pwl_sure_excess_risk_isBigO {σ : ℝ} (hσ : 0 < σ)
    (Ω : ℕ → Type*) [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    (θ : ∀ n, Fin n → ℝ) (C : ℕ → ℝ) (hθ : ∀ n i, |θ n i| ≤ C n)
    (X : ∀ n, Fin n → Ω n → ℝ)
    (hindep : ∀ n, iIndepFun (X n) (P n))
    (hlaw : ∀ n i, HasLaw (X n i) (gaussianReal (θ n i) (sigmaSq σ)) (P n))
    (dhat : ∀ n, Ω n → ℝ → ℝ) (ε : ℕ → ℝ) (hε_nn : ∀ n, 0 ≤ ε n)
    (hε_bigO : ε =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ)) * (C n + √(Real.log (n : ℝ))) ^ 2))
    (hdhat : ∀ (n : ℕ) (hn : 0 < n) (ω : Ω n),
      IsSUREMinimizer σ hn (√(3 * σ ^ 2 * Real.log n)) (fun i ↦ X n i ω) (dhat n ω) (ε n))
    (hdhat_meas : ∀ n, AEStronglyMeasurable (fun ω ↦ oracleLoss (θ n) (dhat n ω)
      (fun i ↦ X n i ω)) (P n)) :
    (fun n : ℕ ↦ seqRisk (P n) (θ n) (X n) (dhat n) -
        seqRiskFixed (P n) (θ n) (X n) (oracleEst σ (θ n))) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ)) * (C n + √(Real.log (n : ℝ))) ^ 2) := by
  obtain ⟨c_ε, hc_ε⟩ := Asymptotics.IsBigO.bound hε_bigO
  refine IsBigO.of_bound (c_ε + 350000 * max 1 (σ ^ 2)) ?_
  filter_upwards [eventually_ge_atTop 3, hc_ε] with n hn hε_bd
  have h0 : 0 < n := by omega
  have hε0 : 0 ≤ ε n := hε_nn n
  have habs := pwl_sure_abs_excess_risk_le hσ hn hε0 (θ n) (hθ n)
    (hindep n) (hlaw n) (hdhat n h0) (hdhat_meas n)
  have hrate_nn : 0 ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) * (C n + √(Real.log (n : ℝ))) ^ 2 :=
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _) (sq_nonneg _)
  have hε_le : ε n ≤ c_ε * ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (C n + √(Real.log (n : ℝ))) ^ 2) := by
    rwa [Real.norm_of_nonneg hε0, Real.norm_of_nonneg hrate_nn] at hε_bd
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hrate_nn]
  calc |seqRisk (P n) (θ n) (X n) (dhat n) -
          seqRiskFixed (P n) (θ n) (X n) (oracleEst σ (θ n))|
      ≤ ε n + 350000 * max 1 (σ ^ 2) * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
          (C n + √(Real.log (n : ℝ))) ^ 2 := habs
    _ ≤ c_ε * ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (C n + √(Real.log (n : ℝ))) ^ 2) +
          350000 * max 1 (σ ^ 2) * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
          (C n + √(Real.log (n : ℝ))) ^ 2 := add_le_add hε_le le_rfl
    _ = (c_ε + 350000 * max 1 (σ ^ 2)) *
          ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (C n + √(Real.log (n : ℝ))) ^ 2) := by ring

end PwlRateTheorems

end Papers.arxiv_2205_00336

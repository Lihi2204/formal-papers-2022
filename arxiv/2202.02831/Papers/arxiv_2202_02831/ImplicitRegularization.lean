module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Orvieto, Hans Kersting, Frank
   Proske, Francis Bach, Aurelien Lucchi, "Anticorrelated Noise Injection for Improved
   Generalization", arXiv:2202.02831 (v1), https://arxiv.org/abs/2202.02831. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_02831.Defs
public import Papers.arxiv_2202_02831.ImplicitRegularizationTaylor
import PaperLib.Optimization.NonlinearProgramming.MeritFunction
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Implicit Regularization of Anti-PGD

This module formalizes Theorem 2.1 (`thm:implicit_reg`), Appendix B (`app:thm_implicit_reg`),
and Section 2.3 (`subsec:Connection_with_label_noise`) of `arXiv:2202.02831v1`, building on the
Taylor expansion and conditional moment bounds in `ImplicitRegularizationTaylor`.

All results are proved under standard Lean axioms.

## Main declarations

* `measurable_antiPgdZIterates`, `indepFun_antiPgdZIterates`: measurability and independence of
  Anti-PGD iterates from fresh noise.
* `antiPgd_one_step_descent`, `antiPgd_regularized_gradient_bound`,
  `antiPgd_regularized_gradient_convergence`: one-step descent, finite-horizon telescoping bound,
  and asymptotic `O(ε) + O(|σ|^3)` convergence of `𝔼[(1/N) ∑ ‖∇ L̃(z_n)‖^2]`.
* `exists_implicit_reg_witness`: concrete non-convex `C^4` witness (`sin (x 0)` on `ℝ^1`).
* `labelNoise_gradient_eq`: exact gradient identity for full-batch squared loss with label noise.
-/

open MeasureTheory ProbabilityTheory Topology Set
open scoped InnerProductSpace RealInnerProductSpace Laplacian Gradient NNReal

namespace Papers.arxiv_2202_02831

public section

/-! ### Part 3: Convergence of Regularized Gradients (Theorem 2.1) -/

private noncomputable abbrev stdBasis {d : ℕ} (i : Fin d) : Euc d :=
  EuclideanSpace.single i (1 : ℝ)

private noncomputable def antiPgdZFromPast {d : ℕ} (L : Euc d → ℝ) (η : ℝ) (z₀ : Euc d) :
    ∀ n : ℕ, (Fin n → Euc d) → Euc d
  | 0, _ => z₀
  | n + 1, v =>
      let z := antiPgdZFromPast L η z₀ n (fun k ↦ v k.castSucc)
      z - η • gradient L (z + v (Fin.last n))

private lemma antiPgdZFromPast_eq_antiPgdZIterates {d : ℕ} (L : Euc d → ℝ) (η : ℝ) (z₀ : Euc d)
    (ξ : ℕ → Euc d) (n : ℕ) :
    antiPgdZFromPast L η z₀ n (fun k : Fin n ↦ ξ k.1) = antiPgdZIterates L η z₀ ξ n := by
  induction n with
  | zero => simp [antiPgdZFromPast, antiPgdZIterates_zero]
  | succ n ih =>
    simp only [antiPgdZFromPast, antiPgdZIterates_succ]
    have hcast : (fun k : Fin n ↦ ξ (k.castSucc : ℕ)) = fun k : Fin n ↦ ξ k.1 := rfl
    rw [hcast, ih]; rfl

private lemma continuous_antiPgdZFromPast {d : ℕ} {L : Euc d → ℝ}
    (hgrad_cont : Continuous (gradient L)) (η : ℝ) (z₀ : Euc d) (n : ℕ) :
    Continuous (antiPgdZFromPast L η z₀ n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    have hz : Continuous (fun v : Fin (n + 1) → Euc d ↦
        antiPgdZFromPast L η z₀ n (fun k ↦ v k.castSucc)) :=
      ih.comp (continuous_pi fun k ↦ continuous_apply k.castSucc)
    exact hz.sub ((hgrad_cont.comp (hz.add (continuous_apply (Fin.last n)))).const_smul η)

/-- Measurability of the `n`-th Anti-PGD iterate `z_n`. -/
theorem measurable_antiPgdZIterates {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : Measure Ω} {σ : ℝ} {ξ : ℕ → Ω → Euc d} {L : Euc d → ℝ}
    (hgrad_cont : Continuous (gradient L)) (hξ : IsSymmetricBernoulliNoise μ σ ξ)
    (η : ℝ) (z₀ : Euc d) (n : ℕ) :
    Measurable (fun ω ↦ antiPgdZIterates L η z₀ (fun k ↦ ξ k ω) n) := by
  have heq : (fun ω ↦ antiPgdZIterates L η z₀ (fun k ↦ ξ k ω) n) =
      antiPgdZFromPast L η z₀ n ∘ (fun ω (k : Fin n) ↦ ξ k.1 ω) :=
    funext fun ω ↦ (antiPgdZFromPast_eq_antiPgdZIterates L η z₀ (fun k ↦ ξ k ω) n).symm
  rw [heq]
  exact (continuous_antiPgdZFromPast hgrad_cont η z₀ n).measurable.comp
    (measurable_pi_iff.mpr fun k ↦ hξ.measurable_vec k.1)

/-- The `n`-th Anti-PGD iterate `z_n` is independent of the step-`n` noise vector `ξ_n`. -/
theorem indepFun_antiPgdZIterates {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : Measure Ω} {σ : ℝ} {ξ : ℕ → Ω → Euc d} {L : Euc d → ℝ}
    (hgrad_cont : Continuous (gradient L)) (hξ : IsSymmetricBernoulliNoise μ σ ξ)
    (η : ℝ) (z₀ : Euc d) (n : ℕ) :
    IndepFun (fun ω ↦ antiPgdZIterates L η z₀ (fun k ↦ ξ k ω) n) (ξ n) μ := by
  have heq : (fun ω ↦ antiPgdZIterates L η z₀ (fun k ↦ ξ k ω) n) =
      antiPgdZFromPast L η z₀ n ∘ (fun ω (k : Fin n) ↦ ξ k.1 ω) :=
    funext fun ω ↦ (antiPgdZFromPast_eq_antiPgdZIterates L η z₀ (fun k ↦ ξ k ω) n).symm
  rw [heq]
  exact (hξ.indepFun_past_vec n).comp
    (continuous_antiPgdZFromPast hgrad_cont η z₀ n).measurable measurable_id

private lemma ae_bounded_antiPgdZIterates {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : Measure Ω} {σ : ℝ} {ξ : ℕ → Ω → Euc d} {L : Euc d → ℝ} {L₁ : ℝ≥0}
    (hL_lipGrad : LipschitzWith L₁ (gradient L)) (hξ : IsSymmetricBernoulliNoise μ σ ξ)
    (η : ℝ) (z₀ : Euc d) (n : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ ω ∂μ, ‖antiPgdZIterates L η z₀ (fun k ↦ ξ k ω) n‖ ≤ M := by
  induction n with
  | zero =>
    exact ⟨‖z₀‖, norm_nonneg z₀, ae_of_all _ fun _ ↦ by simp [antiPgdZIterates_zero]⟩
  | succ n ih =>
    rcases ih with ⟨M, hM0, hM⟩
    let M' := M + |η| * (‖gradient L 0‖ + (L₁ : ℝ) * (M + Real.sqrt d * |σ|))
    refine ⟨M', by positivity, ?_⟩
    filter_upwards [hM, hξ.ae_norm n] with ω hω hnorm
    rw [antiPgdZIterates_succ]
    have hlip : ‖gradient L (antiPgdZIterates L η z₀ (fun k ↦ ξ k ω) n + ξ n ω) - gradient L 0‖ ≤
        (L₁ : ℝ) * ‖antiPgdZIterates L η z₀ (fun k ↦ ξ k ω) n + ξ n ω‖ := by
      simpa only [dist_eq_norm, sub_zero] using
        hL_lipGrad.dist_le_mul (antiPgdZIterates L η z₀ (fun k ↦ ξ k ω) n + ξ n ω) 0
    have harg : ‖antiPgdZIterates L η z₀ (fun k ↦ ξ k ω) n + ξ n ω‖ ≤ M + Real.sqrt d * |σ| :=
      (norm_add_le _ _).trans (by rw [hnorm]; linarith)
    have hgrad_le : ‖gradient L (antiPgdZIterates L η z₀ (fun k ↦ ξ k ω) n + ξ n ω)‖ ≤
        ‖gradient L 0‖ + (L₁ : ℝ) * (M + Real.sqrt d * |σ|) := by
      have htri : ‖gradient L (antiPgdZIterates L η z₀ (fun k ↦ ξ k ω) n + ξ n ω)‖ ≤
          ‖gradient L 0‖ + ‖gradient L (antiPgdZIterates L η z₀ (fun k ↦ ξ k ω) n + ξ n ω) -
            gradient L 0‖ := by
        simpa [add_sub_cancel] using norm_add_le (gradient L 0)
          (gradient L (antiPgdZIterates L η z₀ (fun k ↦ ξ k ω) n + ξ n ω) - gradient L 0)
      linarith [mul_le_mul_of_nonneg_left harg L₁.coe_nonneg]
    calc ‖antiPgdZIterates L η z₀ (fun k ↦ ξ k ω) n -
            η • gradient L (antiPgdZIterates L η z₀ (fun k ↦ ξ k ω) n + ξ n ω)‖
        ≤ ‖antiPgdZIterates L η z₀ (fun k ↦ ξ k ω) n‖ +
            |η| * ‖gradient L (antiPgdZIterates L η z₀ (fun k ↦ ξ k ω) n + ξ n ω)‖ := by
          simpa [norm_smul, Real.norm_eq_abs] using norm_sub_le
            (antiPgdZIterates L η z₀ (fun k ↦ ξ k ω) n)
            (η • gradient L (antiPgdZIterates L η z₀ (fun k ↦ ξ k ω) n + ξ n ω))
      _ ≤ M' := by dsimp only [M']; nlinarith [abs_nonneg η]

private lemma integrable_of_continuous_comp_antiPgdZ {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {σ : ℝ} {ξ : ℕ → Ω → Euc d}
    {L : Euc d → ℝ} {L₁ : ℝ≥0} (hL_lipGrad : LipschitzWith L₁ (gradient L))
    (hξ : IsSymmetricBernoulliNoise μ σ ξ) (η : ℝ) (z₀ : Euc d) (n : ℕ)
    {φ : Euc d → ℝ} (hφ : Continuous φ) :
    Integrable (fun ω ↦ φ (antiPgdZIterates L η z₀ (fun k ↦ ξ k ω) n)) μ := by
  rcases ae_bounded_antiPgdZIterates hL_lipGrad hξ η z₀ n with ⟨M, _, hM⟩
  obtain ⟨C, hC⟩ :=
    ((isCompact_closedBall (0 : Euc d) M).image hφ.norm).isBounded.subset_closedBall (0 : ℝ)
  refine Integrable.of_bound
    ((hφ.measurable.comp
      (measurable_antiPgdZIterates hL_lipGrad.continuous hξ η z₀ n)).aestronglyMeasurable) C ?_
  filter_upwards [hM] with ω hω
  have hb := hC ⟨antiPgdZIterates L η z₀ (fun k ↦ ξ k ω) n,
    by simpa [Metric.mem_closedBall] using hω, rfl⟩
  rwa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _)] at hb

private lemma integral_inner_grad_modifiedLoss_noise_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ] {L : Euc d → ℝ} {L₁ β : ℝ≥0} {σ η : ℝ}
    {ξ : ℕ → Ω → Euc d} (hL_smooth : ContDiff ℝ 4 L) (hL_lipGrad : LipschitzWith L₁ (gradient L))
    (hL_lip3 : LipschitzWith β (iteratedFDeriv ℝ 3 L))
    (hξ : IsSymmetricBernoulliNoise μ σ ξ) (z₀ : Euc d) (n : ℕ) :
    ∫ ω, ⟪gradient (modifiedLoss L σ) (antiPgdZIterates L η z₀ (fun k ↦ ξ k ω) n),
      antiPgdNoiseTerm L (antiPgdZIterates L η z₀ (fun k ↦ ξ k ω) n) (ξ n ω)⟫_ℝ ∂μ = 0 := by
  let z : Ω → Euc d := fun ω ↦ antiPgdZIterates L η z₀ (fun k ↦ ξ k ω) n
  have hz_meas := measurable_antiPgdZIterates hL_lipGrad.continuous hξ η z₀ n
  have hz_indep := indepFun_antiPgdZIterates hL_lipGrad.continuous hξ η z₀ n
  have hgradM_cont :=
    (lipschitzWith_gradient_modifiedLoss hL_smooth hL_lipGrad hL_lip3 σ).continuous
  have h2_cont := cont_iter2_of_contDiff (hL_smooth.of_le (by norm_num))
  have h3_cont := cont_iter3_of_contDiff hL_smooth
  have hexp : ∀ ω, ⟪gradient (modifiedLoss L σ) (z ω), antiPgdNoiseTerm L (z ω) (ξ n ω)⟫_ℝ =
      (∑ i : Fin d, ∑ j : Fin d,
        (gradient (modifiedLoss L σ) (z ω) i *
          iteratedFDeriv ℝ 2 L (z ω) ![stdBasis i, stdBasis j]) * ξ n ω j) +
      (1 / 2) * ∑ i : Fin d, ∑ j : Fin d, ∑ k ∈ Finset.univ.erase j,
        (gradient (modifiedLoss L σ) (z ω) i *
          iteratedFDeriv ℝ 3 L (z ω) ![stdBasis i, stdBasis j, stdBasis k]) *
          (ξ n ω j * ξ n ω k) := fun ω ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, antiPgdNoiseTerm_apply]
    simp_rw [add_mul, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
  change ∫ ω, ⟪gradient (modifiedLoss L σ) (z ω), antiPgdNoiseTerm L (z ω) (ξ n ω)⟫_ℝ ∂μ = 0
  simp_rw [hexp]
  have hint_t1 : ∀ i j : Fin d, Integrable (fun ω ↦
      (gradient (modifiedLoss L σ) (z ω) i *
        iteratedFDeriv ℝ 2 L (z ω) ![stdBasis i, stdBasis j]) * ξ n ω j) μ := fun i j ↦ by
    have hX_cont : Continuous (fun x : Euc d ↦
        gradient (modifiedLoss L σ) x i * iteratedFDeriv ℝ 2 L x ![stdBasis i, stdBasis j]) :=
      ((EuclideanSpace.proj i).continuous.comp hgradM_cont).mul
        ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ Euc d) ℝ
          ![stdBasis i, stdBasis j]).continuous.comp h2_cont)
    refine ((integrable_of_continuous_comp_antiPgdZ hL_lipGrad hξ η z₀ n hX_cont).norm.const_mul
      |σ|).mono' (((hX_cont.measurable.comp hz_meas).mul
        (hξ.measurable_coord n j)).aestronglyMeasurable) ?_
    filter_upwards [hξ.ae_coord_abs n j] with ω hω
    simp [z, Real.norm_eq_abs, hω, mul_comm]
  have hint_t2 : ∀ i j k : Fin d, Integrable (fun ω ↦
      (gradient (modifiedLoss L σ) (z ω) i *
        iteratedFDeriv ℝ 3 L (z ω) ![stdBasis i, stdBasis j, stdBasis k]) *
        (ξ n ω j * ξ n ω k)) μ := fun i j k ↦ by
    have hY_cont : Continuous (fun x : Euc d ↦
        gradient (modifiedLoss L σ) x i *
          iteratedFDeriv ℝ 3 L x ![stdBasis i, stdBasis j, stdBasis k]) :=
      ((EuclideanSpace.proj i).continuous.comp hgradM_cont).mul
        ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 3 ↦ Euc d) ℝ
          ![stdBasis i, stdBasis j, stdBasis k]).continuous.comp h3_cont)
    refine ((integrable_of_continuous_comp_antiPgdZ hL_lipGrad hξ η z₀ n hY_cont).norm.const_mul
      (|σ| * |σ|)).mono' (((hY_cont.measurable.comp hz_meas).mul
        ((hξ.measurable_coord n j).mul (hξ.measurable_coord n k))).aestronglyMeasurable) ?_
    filter_upwards [hξ.ae_coord_abs n j, hξ.ae_coord_abs n k] with ω hj hk
    simp [z, Real.norm_eq_abs, hj, hk, mul_comm]
  rw [integral_add
      (integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_t1 i j)
      ((integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
        integrable_finsetSum _ fun k _ ↦ hint_t2 i j k).const_mul _),
    integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_t1 i j),
    integral_const_mul,
    integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      integrable_finsetSum _ fun k _ ↦ hint_t2 i j k)]
  have hS1 : ∑ i : Fin d, ∫ ω, ∑ j : Fin d,
      (gradient (modifiedLoss L σ) (z ω) i *
        iteratedFDeriv ℝ 2 L (z ω) ![stdBasis i, stdBasis j]) * ξ n ω j ∂μ = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      rw [integral_finsetSum _ (fun j _ ↦ hint_t1 i j)]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      let fX : Euc d → ℝ := fun x ↦
        gradient (modifiedLoss L σ) x i * iteratedFDeriv ℝ 2 L x ![stdBasis i, stdBasis j]
      have hfX : Measurable fX := (((EuclideanSpace.proj i).continuous.comp hgradM_cont).mul
        ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ Euc d) ℝ
          ![stdBasis i, stdBasis j]).continuous.comp h2_cont)).measurable
      have hind := hz_indep.comp hfX (EuclideanSpace.proj j).continuous.measurable
      have hmul := hind.integral_mul_eq_mul_integral
        (hfX.comp hz_meas).aestronglyMeasurable (hξ.measurable_coord n j).aestronglyMeasurable
      dsimp only [Function.comp_apply, Pi.mul_apply] at hmul
      simp only [EuclideanSpace.proj, PiLp.proj_apply] at hmul
      change ∫ ω, fX (z ω) * ξ n ω j ∂μ = 0
      dsimp only [z]
      rw [hmul, hξ.integral_coord_eq_zero n j, mul_zero]
  have hS2 : ∑ i : Fin d, ∫ ω, ∑ j : Fin d, ∑ k ∈ Finset.univ.erase j,
      (gradient (modifiedLoss L σ) (z ω) i *
        iteratedFDeriv ℝ 3 L (z ω) ![stdBasis i, stdBasis j, stdBasis k]) *
        (ξ n ω j * ξ n ω k) ∂μ = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      rw [integral_finsetSum _ (fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hint_t2 i j k)]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [integral_finsetSum _ (fun k _ ↦ hint_t2 i j k)]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      let fY : Euc d → ℝ := fun x ↦
        gradient (modifiedLoss L σ) x i *
          iteratedFDeriv ℝ 3 L x ![stdBasis i, stdBasis j, stdBasis k]
      have hfY : Measurable fY := (((EuclideanSpace.proj i).continuous.comp hgradM_cont).mul
        ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 3 ↦ Euc d) ℝ
          ![stdBasis i, stdBasis j, stdBasis k]).continuous.comp h3_cont)).measurable
      have hpm : Measurable (fun v : Euc d ↦ v j * v k) :=
        (EuclideanSpace.proj j).continuous.measurable.mul
          (EuclideanSpace.proj k).continuous.measurable
      have hmul := (hz_indep.comp hfY hpm).integral_mul_eq_mul_integral
        (hfY.comp hz_meas).aestronglyMeasurable
        ((hξ.measurable_coord n j).mul (hξ.measurable_coord n k)).aestronglyMeasurable
      dsimp only [Function.comp_apply, Pi.mul_apply] at hmul
      change ∫ ω, fY (z ω) * (ξ n ω j * ξ n ω k) ∂μ = 0
      dsimp only [z]
      rw [hmul, hξ.integral_coord_mul_eq_zero (by simp [hkj.symm]), mul_zero]
  rw [hS1, hS2]; ring

private lemma young_descent_algebra {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g B R : E) {η βT : ℝ} (hη : 0 ≤ η) (hβT : 0 ≤ βT) (hstep : η * βT ≤ 1) :
    -η * ⟪g, g + B + R⟫_ℝ + (βT / 2) * η ^ 2 * ‖g + B + R‖ ^ 2 ≤
      -(η / 4) * ‖g‖ ^ 2 + (-η + βT * η ^ 2) * ⟪g, B⟫_ℝ +
        βT * η ^ 2 * ‖B‖ ^ 2 + (η + βT * η ^ 2) * ‖R‖ ^ 2 := by
  have h1 : ⟪g, g + B + R⟫_ℝ = ‖g‖ ^ 2 + ⟪g, B⟫_ℝ + ⟪g, R⟫_ℝ := by
    rw [inner_add_right, inner_add_right, real_inner_self_eq_norm_sq]
  have h2 : ‖g + B + R‖ ^ 2 =
      ‖g‖ ^ 2 + ‖B‖ ^ 2 + ‖R‖ ^ 2 + 2 * ⟪g, B⟫_ℝ + 2 * ⟪g, R⟫_ℝ + 2 * ⟪B, R⟫_ℝ := by
    rw [norm_add_sq_real, norm_add_sq_real, inner_add_left]; ring
  have hgR_abs : |⟪g, R⟫_ℝ| ≤ (1 / 4 : ℝ) * ‖g‖ ^ 2 + ‖R‖ ^ 2 := by
    nlinarith [abs_real_inner_le_norm g R, sq_nonneg (‖g‖ / 2 - ‖R‖)]
  have hBR_hi : 2 * ⟪B, R⟫_ℝ ≤ ‖B‖ ^ 2 + ‖R‖ ^ 2 := by
    nlinarith [(abs_le.mp (abs_real_inner_le_norm B R)).2, sq_nonneg (‖B‖ - ‖R‖)]
  have hc_nonneg : 0 ≤ η - βT * η ^ 2 := by nlinarith
  have hc_le : η - βT * η ^ 2 ≤ η := by
    have hnn : 0 ≤ βT * η ^ 2 := by positivity
    linarith
  have hcross_gR : (-η + βT * η ^ 2) * ⟪g, R⟫_ℝ ≤ η * ((1 / 4 : ℝ) * ‖g‖ ^ 2 + ‖R‖ ^ 2) := by
    have h1' : (-η + βT * η ^ 2) * ⟪g, R⟫_ℝ ≤ (η - βT * η ^ 2) * |⟪g, R⟫_ℝ| := by
      rw [show (-η + βT * η ^ 2) * ⟪g, R⟫_ℝ = -((η - βT * η ^ 2) * ⟪g, R⟫_ℝ) by ring]
      exact (neg_le_abs _).trans (by rw [abs_mul, abs_of_nonneg hc_nonneg])
    have h2' : (η - βT * η ^ 2) * |⟪g, R⟫_ℝ| ≤ η * ((1 / 4 : ℝ) * ‖g‖ ^ 2 + ‖R‖ ^ 2) :=
      mul_le_mul hc_le hgR_abs (abs_nonneg _) hη
    exact h1'.trans h2'
  have hB_coeff : 0 ≤ (βT / 2) * η ^ 2 := by positivity
  have hBR_term : (βT / 2) * η ^ 2 * (2 * ⟪B, R⟫_ℝ) ≤
      (βT / 2) * η ^ 2 * (‖B‖ ^ 2 + ‖R‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hBR_hi hB_coeff
  have hg_quad : (-(η - (βT / 2) * η ^ 2) + η / 4) * ‖g‖ ^ 2 ≤ -(η / 4) * ‖g‖ ^ 2 := by
    have hc : -(η - (βT / 2) * η ^ 2) + η / 4 ≤ -(η / 4) := by nlinarith
    exact mul_le_mul_of_nonneg_right hc (sq_nonneg ‖g‖)
  rw [h1, h2]
  linarith

/-- Explicit remainder constant `C_R = (√d / 6) * β * (√d)^3` so that `‖R‖ ≤ C_R * |σ|^3`. -/
@[nolint defsWithUnderscore]
noncomputable def taylorRemainderConst (d : ℕ) (β : ℝ≥0) : ℝ :=
  (Real.sqrt d / 6) * (β : ℝ) * (Real.sqrt d) ^ 3

theorem taylorRemainderConst_def (d : ℕ) (β : ℝ≥0) :
    taylorRemainderConst d β = (Real.sqrt d / 6) * (β : ℝ) * (Real.sqrt d) ^ 3 := by rfl

/-- **One-step expected descent lemma** for Anti-PGD on `modifiedLoss L σ`
(`appendix.tex:105-127`). -/
theorem antiPgd_one_step_descent {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {L : Euc d → ℝ} {L₁ β : ℝ≥0} {σ η : ℝ}
    {ξ : ℕ → Ω → Euc d} (hL_smooth : ContDiff ℝ 4 L) (hL_lipGrad : LipschitzWith L₁ (gradient L))
    (hL_lip3 : LipschitzWith β (iteratedFDeriv ℝ 3 L))
    (hξ : IsSymmetricBernoulliNoise μ σ ξ) (z₀ : Euc d) (n : ℕ)
    (hη : 0 ≤ η) (hstep : η * (modifiedLossSmoothnessConst d L₁ β σ : ℝ) ≤ 1) :
    ∫ ω, modifiedLoss L σ (antiPgdZIterates L η z₀ (fun k ↦ ξ k ω) (n + 1)) ∂μ ≤
      ∫ ω, modifiedLoss L σ (antiPgdZIterates L η z₀ (fun k ↦ ξ k ω) n) ∂μ -
        (η / 4) * ∫ ω, ‖gradient (modifiedLoss L σ)
            (antiPgdZIterates L η z₀ (fun k ↦ ξ k ω) n)‖ ^ 2 ∂μ +
        (modifiedLossSmoothnessConst d L₁ β σ : ℝ) * η ^ 2 *
            noiseVarianceConst d L₁ β * (σ ^ 2 + σ ^ 4) +
        (η + (modifiedLossSmoothnessConst d L₁ β σ : ℝ) * η ^ 2) *
            (taylorRemainderConst d β) ^ 2 * σ ^ 6 := by
  let z : Ω → Euc d := fun ω ↦ antiPgdZIterates L η z₀ (fun k ↦ ξ k ω) n
  let z1 : Ω → Euc d := fun ω ↦ antiPgdZIterates L η z₀ (fun k ↦ ξ k ω) (n + 1)
  let βT : ℝ≥0 := modifiedLossSmoothnessConst d L₁ β σ
  have hLt_diff : ∀ x : Euc d, DifferentiableAt ℝ (modifiedLoss L σ) x := fun x ↦ by
    rw [modifiedLoss_def]
    exact (hL_smooth.differentiable (by norm_num) x).add
      (((hL_smooth.laplacian (m := 2) (by norm_num)).differentiable (by norm_num) x).const_mul _)
  have hLt_cont : Continuous (modifiedLoss L σ) :=
    continuous_iff_continuousAt.mpr fun x ↦ (hLt_diff x).continuousAt
  have hLt_lip := lipschitzWith_gradient_modifiedLoss hL_smooth hL_lipGrad hL_lip3 σ
  have hz_meas := measurable_antiPgdZIterates hL_lipGrad.continuous hξ η z₀ n
  have hint_Lt0 : Integrable (fun ω ↦ modifiedLoss L σ (z ω)) μ :=
    integrable_of_continuous_comp_antiPgdZ hL_lipGrad hξ η z₀ n hLt_cont
  have hint_Lt1 : Integrable (fun ω ↦ modifiedLoss L σ (z1 ω)) μ :=
    integrable_of_continuous_comp_antiPgdZ hL_lipGrad hξ η z₀ (n + 1) hLt_cont
  have hint_g2 : Integrable (fun ω ↦ ‖gradient (modifiedLoss L σ) (z ω)‖ ^ 2) μ :=
    integrable_of_continuous_comp_antiPgdZ hL_lipGrad hξ η z₀ n (hLt_lip.continuous.norm.pow 2)
  have hB_meas : Measurable (fun ω ↦ antiPgdNoiseTerm L (z ω) (ξ n ω)) := by
    have h2_cont := cont_iter2_of_contDiff (hL_smooth.of_le (by norm_num))
    have h3_cont := cont_iter3_of_contDiff hL_smooth
    have hB_eq : (fun ω ↦ antiPgdNoiseTerm L (z ω) (ξ n ω)) =
        (EuclideanSpace.equiv (Fin d) ℝ).symm ∘ fun ω i ↦
          (∑ j : Fin d, iteratedFDeriv ℝ 2 L (z ω) ![stdBasis i, stdBasis j] * ξ n ω j) +
            (1 / 2) * ∑ j : Fin d, ∑ k ∈ Finset.univ.erase j,
              iteratedFDeriv ℝ 3 L (z ω) ![stdBasis i, stdBasis j, stdBasis k] *
                ξ n ω j * ξ n ω k := by
      ext ω i; simp [antiPgdNoiseTerm_apply]
    rw [hB_eq]
    refine (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.measurable.comp
      (measurable_pi_iff.mpr fun i ↦ Measurable.add ?_ ?_)
    · exact Finset.measurable_sum _ fun j _ ↦
        (((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ Euc d) ℝ
          ![stdBasis i, stdBasis j]).continuous.comp h2_cont).measurable.comp hz_meas).mul
          (hξ.measurable_coord n j)
    · exact measurable_const.mul (Finset.measurable_sum _ fun j _ ↦
        Finset.measurable_sum _ fun k _ ↦
          ((((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 3 ↦ Euc d) ℝ
            ![stdBasis i, stdBasis j, stdBasis k]).continuous.comp h3_cont).measurable.comp
            hz_meas).mul (hξ.measurable_coord n j)).mul (hξ.measurable_coord n k))
  have hint_gB : Integrable (fun ω ↦
      ⟪gradient (modifiedLoss L σ) (z ω), antiPgdNoiseTerm L (z ω) (ξ n ω)⟫_ℝ) μ := by
    have hgnorm := integrable_of_continuous_comp_antiPgdZ hL_lipGrad hξ η z₀ n
      hLt_lip.continuous.norm
    have hinner_meas : Measurable (fun ω ↦
        ⟪gradient (modifiedLoss L σ) (z ω), antiPgdNoiseTerm L (z ω) (ξ n ω)⟫_ℝ) :=
      continuous_inner.measurable.comp ((hLt_lip.continuous.measurable.comp hz_meas).prodMk hB_meas)
    refine (hgnorm.const_mul (Real.sqrt (noiseVarianceConst d L₁ β * (σ ^ 2 + σ ^ 4)))).mono'
      hinner_meas.aestronglyMeasurable ?_
    filter_upwards [ae_all_iff.mpr (fun j ↦ hξ.ae_coord_abs n j)] with ω hω
    have hB_le := Real.le_sqrt_of_sq_le
      (norm_sq_antiPgdNoiseTerm_le hL_smooth hL_lipGrad hL_lip3 (z ω) (ξ n ω) hω)
    rw [Real.norm_eq_abs]
    calc |⟪gradient (modifiedLoss L σ) (z ω), antiPgdNoiseTerm L (z ω) (ξ n ω)⟫_ℝ|
        ≤ ‖gradient (modifiedLoss L σ) (z ω)‖ * ‖antiPgdNoiseTerm L (z ω) (ξ n ω)‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ ‖gradient (modifiedLoss L σ) (z ω)‖ *
          Real.sqrt (noiseVarianceConst d L₁ β * (σ ^ 2 + σ ^ 4)) :=
          mul_le_mul_of_nonneg_left hB_le (norm_nonneg _)
      _ = Real.sqrt (noiseVarianceConst d L₁ β * (σ ^ 2 + σ ^ 4)) *
          ‖gradient (modifiedLoss L σ) (z ω)‖ := mul_comm _ _
  let c1 : ℝ := (βT : ℝ) * η ^ 2 * noiseVarianceConst d L₁ β * (σ ^ 2 + σ ^ 4)
  let c2 : ℝ := (η + (βT : ℝ) * η ^ 2) * (taylorRemainderConst d β) ^ 2 * σ ^ 6
  have hpt : ∀ᵐ ω ∂μ, modifiedLoss L σ (z1 ω) ≤
      ((modifiedLoss L σ (z ω) - (η / 4) * ‖gradient (modifiedLoss L σ) (z ω)‖ ^ 2) +
        (-η + (βT : ℝ) * η ^ 2) *
          ⟪gradient (modifiedLoss L σ) (z ω), antiPgdNoiseTerm L (z ω) (ξ n ω)⟫_ℝ) +
        (c1 + c2) := by
    filter_upwards [ae_all_iff.mpr (fun j ↦ hξ.ae_coord_abs n j),
      ae_all_iff.mpr (fun j ↦ hξ.ae_coord_sq n j), hξ.ae_norm n] with ω hω_abs hω_sq hω_norm
    let g := gradient (modifiedLoss L σ) (z ω)
    let B := antiPgdNoiseTerm L (z ω) (ξ n ω)
    let R := antiPgdTaylorRemainder L σ (z ω) (ξ n ω)
    have hstep_eq : z1 ω = z ω + η • (-(g + B + R)) := by
      simp only [z1, z, antiPgdZIterates_succ]
      rw [gradient_add_eq_modified_add_noise_add_remainder L σ (z ω) (ξ n ω)]; module
    have hdesc := Optimization.descent_lemma_of_lipschitzOnWith_gradient
      (f := modifiedLoss L σ) (S := Set.univ) (x := z ω) (d := -(g + B + R))
      (α := η) (L := βT) convex_univ hη (Set.mem_univ _) (Set.mem_univ _)
      (fun x _ ↦ hLt_diff x) hLt_lip.lipschitzOnWith
    rw [← hstep_eq, inner_neg_right, norm_neg] at hdesc
    have halg := young_descent_algebra g B R hη βT.coe_nonneg hstep
    have hB_sq := norm_sq_antiPgdNoiseTerm_le hL_smooth hL_lipGrad hL_lip3 (z ω) (ξ n ω) hω_abs
    have hR_le : ‖R‖ ≤ taylorRemainderConst d β * |σ| ^ 3 := by
      have h1 := norm_antiPgdTaylorRemainder_le hL_smooth hL_lip3 (z ω) (ξ n ω) hω_sq
      rw [hω_norm, mul_pow] at h1
      rw [taylorRemainderConst_def]; linarith
    have hR_sq : ‖R‖ ^ 2 ≤ (taylorRemainderConst d β) ^ 2 * σ ^ 6 := by
      have hCR_nn : 0 ≤ taylorRemainderConst d β * |σ| ^ 3 := by
        rw [taylorRemainderConst_def]; positivity
      have h := sq_le_sq' (by linarith [norm_nonneg R]) hR_le
      have hσ6 : (|σ| ^ 3) ^ 2 = σ ^ 6 := by
        calc (|σ| ^ 3) ^ 2 = (|σ| ^ 2) ^ 3 := by ring
          _ = (σ ^ 2) ^ 3 := by rw [sq_abs]
          _ = σ ^ 6 := by ring
      rw [mul_pow, hσ6] at h; exact h
    have hc1 : 0 ≤ (βT : ℝ) * η ^ 2 := by positivity
    have hc2 : 0 ≤ η + (βT : ℝ) * η ^ 2 := by positivity
    dsimp only [c1, c2]; nlinarith
  have hi_g2 : Integrable (fun ω ↦ (η / 4) * ‖gradient (modifiedLoss L σ) (z ω)‖ ^ 2) μ :=
    hint_g2.const_mul (η / 4)
  have hi_gB : Integrable (fun ω ↦ (-η + (βT : ℝ) * η ^ 2) *
      ⟪gradient (modifiedLoss L σ) (z ω), antiPgdNoiseTerm L (z ω) (ξ n ω)⟫_ℝ) μ :=
    hint_gB.const_mul (-η + (βT : ℝ) * η ^ 2)
  have hi_sub : Integrable (fun ω ↦
      modifiedLoss L σ (z ω) - (η / 4) * ‖gradient (modifiedLoss L σ) (z ω)‖ ^ 2) μ :=
    hint_Lt0.sub hi_g2
  have hi_lhs : Integrable (fun ω ↦
      (modifiedLoss L σ (z ω) - (η / 4) * ‖gradient (modifiedLoss L σ) (z ω)‖ ^ 2) +
        (-η + (βT : ℝ) * η ^ 2) *
          ⟪gradient (modifiedLoss L σ) (z ω), antiPgdNoiseTerm L (z ω) (ξ n ω)⟫_ℝ) μ :=
    hi_sub.add hi_gB
  have hint_mono := integral_mono_ae hint_Lt1 (hi_lhs.add (integrable_const (c1 + c2))) hpt
  simp only [Pi.add_apply] at hint_mono
  rw [integral_add hi_lhs (integrable_const (c1 + c2)), integral_add hi_sub hi_gB,
    integral_sub hint_Lt0 hi_g2, integral_const_mul, integral_const_mul, integral_const,
    integral_inner_grad_modifiedLoss_noise_eq_zero hL_smooth hL_lipGrad hL_lip3 hξ z₀ n]
    at hint_mono
  simp only [mul_zero, add_zero, smul_eq_mul, probReal_univ, one_mul] at hint_mono
  dsimp only [c1, c2, βT, z, z1] at hint_mono
  linarith

/-- **Finite-horizon telescoping bound for Anti-PGD** (`appendix.tex:149-156`). -/
theorem antiPgd_regularized_gradient_bound {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {L : Euc d → ℝ} {L₁ β : ℝ≥0}
    {L_min σ η : ℝ} {ξ : ℕ → Ω → Euc d} (hL_smooth : ContDiff ℝ 4 L)
    (hL_lipGrad : LipschitzWith L₁ (gradient L))
    (hL_lip3 : LipschitzWith β (iteratedFDeriv ℝ 3 L))
    (hL_bdd : ∀ z, L_min ≤ L z) (hξ : IsSymmetricBernoulliNoise μ σ ξ)
    (z₀ : Euc d) {N : ℕ} (hN : 0 < N) (hη : 0 < η)
    (hstep : η * (modifiedLossSmoothnessConst d L₁ β σ : ℝ) ≤ 1) :
    ∫ ω, ((1 / (N : ℝ)) * ∑ n ∈ Finset.range N,
      ‖gradient (modifiedLoss L σ) (antiPgdZIterates L η z₀ (fun k ↦ ξ k ω) n)‖ ^ 2) ∂μ ≤
      (4 / (η * (N : ℝ))) *
        (modifiedLoss L σ z₀ - (L_min - (σ ^ 2 / 2) * (d : ℝ) * (L₁ : ℝ))) +
      4 * (modifiedLossSmoothnessConst d L₁ β σ : ℝ) * η *
        noiseVarianceConst d L₁ β * (σ ^ 2 + σ ^ 4) +
      (4 + 4 * (modifiedLossSmoothnessConst d L₁ β σ : ℝ) * η) *
        (taylorRemainderConst d β) ^ 2 * σ ^ 6 := by
  let βT : ℝ := (modifiedLossSmoothnessConst d L₁ β σ : ℝ)
  let C_B : ℝ := noiseVarianceConst d L₁ β
  let C_R : ℝ := taylorRemainderConst d β
  let E : ℕ → ℝ := fun n ↦ ∫ ω, modifiedLoss L σ (antiPgdZIterates L η z₀ (fun k ↦ ξ k ω) n) ∂μ
  let G : ℕ → ℝ := fun n ↦
    ∫ ω, ‖gradient (modifiedLoss L σ) (antiPgdZIterates L η z₀ (fun k ↦ ξ k ω) n)‖ ^ 2 ∂μ
  have hLt_cont : Continuous (modifiedLoss L σ) := by
    rw [modifiedLoss_def]
    exact hL_smooth.continuous.add
      (continuous_const.mul (hL_smooth.of_le (by norm_num)).continuous_laplacian)
  have hLt_lip := lipschitzWith_gradient_modifiedLoss hL_smooth hL_lipGrad hL_lip3 σ
  have hG_int : ∀ n, Integrable (fun ω ↦
      ‖gradient (modifiedLoss L σ) (antiPgdZIterates L η z₀ (fun k ↦ ξ k ω) n)‖ ^ 2) μ :=
    fun n ↦ integrable_of_continuous_comp_antiPgdZ hL_lipGrad hξ η z₀ n
      (hLt_lip.continuous.norm.pow 2)
  have hstep_G : ∀ n, G n ≤ (4 / η) * (E n - E (n + 1)) +
      (4 * βT * η * C_B * (σ ^ 2 + σ ^ 4) + (4 + 4 * βT * η) * C_R ^ 2 * σ ^ 6) := fun n ↦ by
    have hd := antiPgd_one_step_descent hL_smooth hL_lipGrad hL_lip3 hξ z₀ n hη.le hstep
    have hη_ne := hη.ne'
    have hmul : (η / 4) * G n ≤ (E n - E (n + 1)) +
        βT * η ^ 2 * C_B * (σ ^ 2 + σ ^ 4) + (η + βT * η ^ 2) * C_R ^ 2 * σ ^ 6 := by
      dsimp only [E, G, βT, C_B, C_R]; linarith
    have h1 := mul_le_mul_of_nonneg_left hmul (by positivity : (0 : ℝ) ≤ 4 / η)
    have hlhs : (4 / η) * ((η / 4) * G n) = G n := by field_simp [hη_ne]
    have hrhs : (4 / η) * ((E n - E (n + 1)) + βT * η ^ 2 * C_B * (σ ^ 2 + σ ^ 4) +
        (η + βT * η ^ 2) * C_R ^ 2 * σ ^ 6) =
        (4 / η) * (E n - E (n + 1)) + 4 * βT * η * C_B * (σ ^ 2 + σ ^ 4) +
        (4 + 4 * βT * η) * C_R ^ 2 * σ ^ 6 := by field_simp [hη_ne]
    linarith
  have hsum_G : ∑ n ∈ Finset.range N, G n ≤
      (4 / η) * (E 0 - E N) +
        (N : ℝ) * (4 * βT * η * C_B * (σ ^ 2 + σ ^ 4) + (4 + 4 * βT * η) * C_R ^ 2 * σ ^ 6) := by
    calc ∑ n ∈ Finset.range N, G n
        ≤ ∑ n ∈ Finset.range N, ((4 / η) * (E n - E (n + 1)) +
            (4 * βT * η * C_B * (σ ^ 2 + σ ^ 4) + (4 + 4 * βT * η) * C_R ^ 2 * σ ^ 6)) :=
          Finset.sum_le_sum fun n _ ↦ hstep_G n
      _ = (4 / η) * (E 0 - E N) +
            (N : ℝ) * (4 * βT * η * C_B * (σ ^ 2 + σ ^ 4) +
              (4 + 4 * βT * η) * C_R ^ 2 * σ ^ 6) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
            nsmul_eq_mul, Finset.sum_range_sub' E N]
  have hE0 : E 0 = modifiedLoss L σ z₀ := by simp [E]
  have hEN : L_min - (σ ^ 2 / 2) * (d : ℝ) * (L₁ : ℝ) ≤ E N := by
    have hint_EN := integrable_of_continuous_comp_antiPgdZ hL_lipGrad hξ η z₀ N hLt_cont
    calc L_min - (σ ^ 2 / 2) * (d : ℝ) * (L₁ : ℝ)
        = ∫ _ω, (L_min - (σ ^ 2 / 2) * (d : ℝ) * (L₁ : ℝ)) ∂μ := by simp
      _ ≤ E N := integral_mono (integrable_const _) hint_EN fun ω ↦
          modifiedLoss_bddBelow (hL_smooth.of_le (by norm_num)) hL_lipGrad hL_bdd _
  have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  have hη_ne := hη.ne'
  rw [integral_const_mul, integral_finsetSum _ (fun n _ ↦ hG_int n)]
  have hdiv := mul_le_mul_of_nonneg_left hsum_G (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ))
  have h2_le : (1 / (N : ℝ)) * ((4 / η) * (E 0 - E N)) ≤
      (4 / (η * (N : ℝ))) *
        (modifiedLoss L σ z₀ - (L_min - (σ ^ 2 / 2) * (d : ℝ) * (L₁ : ℝ))) := by
    have heq : (1 / (N : ℝ)) * ((4 / η) * (E 0 - E N)) = (4 / (η * (N : ℝ))) * (E 0 - E N) := by
      field_simp [hN_ne, hη_ne]
    rw [heq]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hcancel : (1 / (N : ℝ)) * ((N : ℝ) * (4 * βT * η * C_B * (σ ^ 2 + σ ^ 4) +
      (4 + 4 * βT * η) * C_R ^ 2 * σ ^ 6)) =
      4 * βT * η * C_B * (σ ^ 2 + σ ^ 4) + (4 + 4 * βT * η) * C_R ^ 2 * σ ^ 6 := by
    field_simp [hN_ne]
  dsimp only [G] at hdiv; linarith

/-- **Theorem 2.1 (`thm:implicit_reg`, `paper.tex:296-304`, `appendix.tex:95, 121, 152-163`)**:
under `η = Θ(ε / σ^2)` with `η * β̃ ≤ 1` (covering `η < 1 / β̃` and `0 < η ≤ 1 / β̃`),
`|σ| ≤ 1`, `σ ≠ 0`, and `N = Ω(σ^2 / ε^2)`, there exist constants `C_ε, C_σ ≥ 0`
(independent of `ε, σ, η, N`) such that
`𝔼[(1 / N) ∑_{n=0}^{N-1} ‖∇ L̃(z_n)‖^2] ≤ C_ε * ε + C_σ * |σ|^3`. -/
theorem antiPgd_regularized_gradient_convergence {d : ℕ} {L : Euc d → ℝ} {L₁ β : ℝ≥0}
    {L_min c₁ c₂ c₃ : ℝ} (hL_smooth : ContDiff ℝ 4 L)
    (hL_lipGrad : LipschitzWith L₁ (gradient L))
    (hL_lip3 : LipschitzWith β (iteratedFDeriv ℝ 3 L))
    (hL_bdd : ∀ z, L_min ≤ L z) (z₀ : Euc d)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) :
    ∃ C_ε C_σ : ℝ, 0 ≤ C_ε ∧ 0 ≤ C_σ ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        {ε σ η : ℝ} {N : ℕ} {ξ : ℕ → Ω → Euc d},
        IsSymmetricBernoulliNoise μ σ ξ →
        0 < ε → σ ≠ 0 → |σ| ≤ 1 →
        c₁ * (ε / σ ^ 2) ≤ η → η ≤ c₂ * (ε / σ ^ 2) →
        η * (modifiedLossSmoothnessConst d L₁ β σ : ℝ) ≤ 1 →
        c₃ * σ ^ 2 / ε ^ 2 ≤ (N : ℝ) →
        ∫ ω, ((1 / (N : ℝ)) * ∑ n ∈ Finset.range N,
          ‖gradient (modifiedLoss L σ) (antiPgdZIterates L η z₀ (fun k ↦ ξ k ω) n)‖ ^ 2) ∂μ ≤
          C_ε * ε + C_σ * |σ| ^ 3 := by
  let βMax : ℝ := (L₁ : ℝ) + (1 / 2) * (d : ℝ) * Real.sqrt d * (β : ℝ)
  let C_ε : ℝ := (4 / (c₁ * c₃)) * (L z₀ - L_min + (d : ℝ) * (L₁ : ℝ)) +
    8 * βMax * noiseVarianceConst d L₁ β * c₂
  let C_σ : ℝ := 8 * (taylorRemainderConst d β) ^ 2
  have hgap_nn : 0 ≤ L z₀ - L_min + (d : ℝ) * (L₁ : ℝ) := by
    have h1 := hL_bdd z₀
    have h2 : 0 ≤ (d : ℝ) * (L₁ : ℝ) := by positivity
    linarith
  have hCB_nn := noiseVarianceConst_nonneg d L₁ β
  have hβMax_nn : 0 ≤ βMax := by dsimp only [βMax]; positivity
  refine ⟨C_ε, C_σ, by dsimp only [C_ε]; positivity, by dsimp only [C_σ]; positivity, ?_⟩
  intro Ω _ μ _ ε σ η N ξ hξ hε hσ hσ1 hη_lo hη_hi hstep hN_lo
  have hσ2_pos : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  have hσ2_le1 : σ ^ 2 ≤ 1 := by simpa [sq_abs] using sq_le_sq' (by linarith [abs_nonneg σ]) hσ1
  have hη_pos : 0 < η := lt_of_lt_of_le (by positivity) hη_lo
  have hN_pos : 0 < N := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hN_lo)
  have hbound := antiPgd_regularized_gradient_bound hL_smooth hL_lipGrad hL_lip3 hL_bdd hξ z₀
    hN_pos hη_pos hstep
  have hgap : modifiedLoss L σ z₀ - (L_min - (σ ^ 2 / 2) * (d : ℝ) * (L₁ : ℝ)) ≤
      L z₀ - L_min + (d : ℝ) * (L₁ : ℝ) := by
    rw [modifiedLoss_apply]
    have hlap := (abs_le.mp (abs_laplacian_le_of_lipschitzWith_gradient
      (hL_smooth.of_le (by norm_num)) hL_lipGrad z₀)).2
    have hnn : 0 ≤ (d : ℝ) * (L₁ : ℝ) := by positivity
    nlinarith
  have hgap_lb : 0 ≤ modifiedLoss L σ z₀ - (L_min - (σ ^ 2 / 2) * (d : ℝ) * (L₁ : ℝ)) := by
    linarith [modifiedLoss_bddBelow (hL_smooth.of_le (by norm_num)) hL_lipGrad hL_bdd (σ := σ) z₀]
  have hηN_lo : c₁ * c₃ / ε ≤ η * (N : ℝ) := by
    have hmul := mul_le_mul hη_lo hN_lo (by positivity) hη_pos.le
    have hsimp : c₁ * (ε / σ ^ 2) * (c₃ * σ ^ 2 / ε ^ 2) = c₁ * c₃ / ε := by
      field_simp [hσ2_pos.ne', hε.ne']
    linarith
  have hterm1 : (4 / (η * (N : ℝ))) *
      (modifiedLoss L σ z₀ - (L_min - (σ ^ 2 / 2) * (d : ℝ) * (L₁ : ℝ))) ≤
      (4 / (c₁ * c₃)) * (L z₀ - L_min + (d : ℝ) * (L₁ : ℝ)) * ε := by
    have hinv : 4 / (η * (N : ℝ)) ≤ (4 / (c₁ * c₃)) * ε := by
      have h1 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 4) (by positivity) hηN_lo
      have h2 : 4 / (c₁ * c₃ / ε) = (4 / (c₁ * c₃)) * ε := by field_simp [hc₁.ne', hc₃.ne', hε.ne']
      linarith
    have hmul := mul_le_mul hinv hgap hgap_lb (by positivity)
    linarith
  have hβT_le : (modifiedLossSmoothnessConst d L₁ β σ : ℝ) ≤ βMax := by
    rw [modifiedLossSmoothnessConst_coe]
    dsimp only [βMax]
    have hnn : 0 ≤ (d : ℝ) * Real.sqrt d * (β : ℝ) := by positivity
    nlinarith
  have hterm2 : 4 * (modifiedLossSmoothnessConst d L₁ β σ : ℝ) * η *
      noiseVarianceConst d L₁ β * (σ ^ 2 + σ ^ 4) ≤
      8 * βMax * noiseVarianceConst d L₁ β * c₂ * ε := by
    have hσ4 : σ ^ 2 + σ ^ 4 ≤ 2 * σ ^ 2 := by nlinarith
    have hησ2 : η * σ ^ 2 ≤ c₂ * ε := by
      have h := mul_le_mul_of_nonneg_right hη_hi hσ2_pos.le
      have hsimp : c₂ * (ε / σ ^ 2) * σ ^ 2 = c₂ * ε := by field_simp [hσ2_pos.ne']
      linarith
    have h1 : 4 * (modifiedLossSmoothnessConst d L₁ β σ : ℝ) * η *
        noiseVarianceConst d L₁ β * (σ ^ 2 + σ ^ 4) ≤
        4 * βMax * η * noiseVarianceConst d L₁ β * (2 * σ ^ 2) := by
      have ha : 0 ≤ 4 * (modifiedLossSmoothnessConst d L₁ β σ : ℝ) * η *
          noiseVarianceConst d L₁ β := by positivity
      have hb : 0 ≤ 4 * η * noiseVarianceConst d L₁ β * (2 * σ ^ 2) := by positivity
      nlinarith
    have h2 : 8 * βMax * noiseVarianceConst d L₁ β * (η * σ ^ 2) ≤
        8 * βMax * noiseVarianceConst d L₁ β * (c₂ * ε) :=
      mul_le_mul_of_nonneg_left hησ2 (by positivity)
    linarith
  have hterm3 : (4 + 4 * (modifiedLossSmoothnessConst d L₁ β σ : ℝ) * η) *
      (taylorRemainderConst d β) ^ 2 * σ ^ 6 ≤ C_σ * |σ| ^ 3 := by
    have hcoef : 4 + 4 * (modifiedLossSmoothnessConst d L₁ β σ : ℝ) * η ≤ 8 := by linarith
    have hσ6 : σ ^ 6 ≤ |σ| ^ 3 := by
      have h1 : σ ^ 6 = |σ| ^ 3 * |σ| ^ 3 := by
        calc σ ^ 6 = (σ ^ 2) ^ 3 := by ring
          _ = (|σ| ^ 2) ^ 3 := by rw [sq_abs]
          _ = |σ| ^ 3 * |σ| ^ 3 := by ring
      have hcube : |σ| ^ 3 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg σ) hσ1 3
      rw [h1]; nlinarith [pow_nonneg (abs_nonneg σ) 3]
    have hCR2 : 0 ≤ (taylorRemainderConst d β) ^ 2 := sq_nonneg _
    have h1 := mul_le_mul_of_nonneg_right hcoef hCR2
    have h2 := mul_le_mul h1 hσ6 (by positivity) (by positivity)
    dsimp only [C_σ]; linarith
  dsimp only [C_ε]; linarith

/-- **Non-vacuity witness** for Theorem 2.1: the non-convex `C^4` function `L(x) = sin (x 0)` on
`ℝ^1` with `canonicalBernoulliMeasure 1` and `canonicalBernoulliNoise 1 (1 / 2)` satisfies all
hypotheses of `antiPgd_regularized_gradient_bound` with non-zero second and third derivatives. -/
theorem exists_implicit_reg_witness :
    ∃ (L : Euc 1 → ℝ) (L₁ β : ℝ≥0) (L_min σ η : ℝ) (N : ℕ),
      ContDiff ℝ 4 L ∧
      LipschitzWith L₁ (gradient L) ∧
      LipschitzWith β (iteratedFDeriv ℝ 3 L) ∧
      (∀ z, L_min ≤ L z) ∧
      IsSymmetricBernoulliNoise (canonicalBernoulliMeasure 1) σ (canonicalBernoulliNoise 1 σ) ∧
      σ ≠ 0 ∧ |σ| ≤ 1 ∧ 0 < N ∧ 0 < η ∧
      η * (modifiedLossSmoothnessConst 1 L₁ β σ : ℝ) ≤ 1 ∧
      (Δ L (EuclideanSpace.single 0 (Real.pi / 2)) ≠ 0) ∧
      (iteratedFDeriv ℝ 3 L 0 ![EuclideanSpace.single 0 (1 : ℝ),
        EuclideanSpace.single 0 (1 : ℝ), EuclideanSpace.single 0 (1 : ℝ)] ≠ 0) := by
  let L : Euc 1 → ℝ := fun x ↦ Real.sin (x 0)
  let p0 : Euc 1 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  have hp0_fd : ∀ x : Euc 1, HasFDerivAt (fun y : Euc 1 ↦ y 0) p0 x := fun x ↦ by
    have hfun : (fun y : Euc 1 ↦ y 0) = p0 := by ext y; simp [p0]
    rw [hfun]; exact p0.hasFDerivAt
  have hL_smooth : ContDiff ℝ 4 L := Real.contDiff_sin.comp p0.contDiff
  have hgrad_eq : ∀ x : Euc 1, gradient L x = EuclideanSpace.single 0 (Real.cos (x 0)) := fun x ↦ by
    have hf : HasFDerivAt L (Real.cos (x 0) • p0) x := by
      exact HasDerivAt.comp_hasFDerivAt x (Real.hasDerivAt_sin (x 0)) (hp0_fd x)
    have hdual : InnerProductSpace.toDual ℝ (Euc 1) (EuclideanSpace.single 0 (Real.cos (x 0))) =
        Real.cos (x 0) • p0 := by
      ext v; simp [p0, InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]
    exact (hasGradientAt_iff_hasFDerivAt.mpr (hdual.symm ▸ hf)).gradient
  have hcos_lip : ∀ x y : Euc 1, |Real.cos (x 0) - Real.cos (y 0)| ≤ ‖x - y‖ := fun x y ↦
    (by simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul (x 0) (y 0) :
      |Real.cos (x 0) - Real.cos (y 0)| ≤ |x 0 - y 0|).trans <| by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 0
  have hL_lipGrad : LipschitzWith 1 (gradient L) := by
    rw [lipschitzWith_iff_dist_le_mul]; intro x y
    rw [dist_eq_norm, dist_eq_norm, hgrad_eq x, hgrad_eq y, NNReal.coe_one, one_mul]
    have hnorm : ‖EuclideanSpace.single (0 : Fin 1) (Real.cos (x 0)) -
        EuclideanSpace.single (0 : Fin 1) (Real.cos (y 0))‖ =
        |Real.cos (x 0) - Real.cos (y 0)| := by
      rw [EuclideanSpace.norm_eq]
      simp [EuclideanSpace.single, Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
    rw [hnorm]; exact hcos_lip x y
  have hit2 : ∀ x u v : Euc 1,
      iteratedFDeriv ℝ 2 L x ![u, v] = (-Real.sin (x 0)) * (u 0 * v 0) := by
    intro x u v
    rw [iteratedFDeriv_two_eq_inner_fderiv_gradient (hL_smooth.of_le (by norm_num))]
    have hgrad_fd : HasFDerivAt (gradient L)
        (ContinuousLinearMap.smulRight p0 (EuclideanSpace.single (0 : Fin 1) (-Real.sin (x 0))))
        x := by
      have hfun : gradient L = fun y ↦ Real.cos (y 0) • stdBasis (0 : Fin 1) := by
        ext y i; rw [hgrad_eq y]; fin_cases i
        simp [stdBasis, EuclideanSpace.single]
      rw [hfun]
      have hcos : HasFDerivAt (fun y : Euc 1 ↦ Real.cos (y 0)) ((-Real.sin (x 0)) • p0) x := by
        exact HasDerivAt.comp_hasFDerivAt x (Real.hasDerivAt_cos (x 0)) (hp0_fd x)
      convert hcos.smul_const (stdBasis (0 : Fin 1)) using 1
      ext w i; fin_cases i; simp [p0, stdBasis, EuclideanSpace.single, mul_comm]
    rw [hgrad_fd.fderiv]
    simp only [ContinuousLinearMap.smulRight_apply, inner_smul_left, RCLike.conj_to_real,
      EuclideanSpace.inner_single_left]
    change (u 0) * (-Real.sin (x 0) * v 0) = _; ring
  have hit3 : ∀ x : Euc 1, ∀ m : Fin 3 → Euc 1,
      iteratedFDeriv ℝ 3 L x m = (-Real.cos (x 0)) * (m 0 0 * m 1 0 * m 2 0) := by
    intro x m
    have hdiff2 := diff_iter2_of_contDiff (hL_smooth.of_le (by norm_num)) x
    rw [hdiff2.iteratedFDeriv_succ_apply_left']
    have htail : (fun y : Euc 1 ↦ iteratedFDeriv ℝ 2 L y (Fin.tail m)) =
        fun y ↦ (-Real.sin (y 0)) * (m 1 0 * m 2 0) := by
      ext y
      have hmt : Fin.tail m = ![m 1, m 2] := by ext k; fin_cases k <;> rfl
      rw [hmt, hit2 y (m 1) (m 2)]
    rw [htail]
    have hfd : HasFDerivAt (fun y : Euc 1 ↦ (-Real.sin (y 0)) * (m 1 0 * m 2 0))
        (((-Real.cos (x 0)) * (m 1 0 * m 2 0)) • p0) x := by
      exact HasDerivAt.comp_hasFDerivAt x (((Real.hasDerivAt_sin (x 0)).neg).mul_const _)
        (hp0_fd x)
    rw [hfd.fderiv]
    change ((-Real.cos (x 0)) * (m 1 0 * m 2 0)) * (m 0 0) = _; ring
  have hL_lip3 : LipschitzWith 1 (iteratedFDeriv ℝ 3 L) := by
    rw [lipschitzWith_iff_dist_le_mul]; intro x y
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
    refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg (x - y)) fun m ↦ ?_
    simp only [sub_apply, hit3, Real.norm_eq_abs, Fin.prod_univ_three]
    have hfac : (-Real.cos (x 0)) * (m 0 0 * m 1 0 * m 2 0) -
        (-Real.cos (y 0)) * (m 0 0 * m 1 0 * m 2 0) =
        -(Real.cos (x 0) - Real.cos (y 0)) * (m 0 0 * m 1 0 * m 2 0) := by ring
    rw [hfac, abs_mul, abs_neg, abs_mul, abs_mul]
    have hm0 : |m 0 0| ≤ ‖m 0‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (m 0) 0
    have hm1 : |m 1 0| ≤ ‖m 1‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (m 1) 0
    have hm2 : |m 2 0| ≤ ‖m 2‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (m 2) 0
    have hprod : |m 0 0| * |m 1 0| * |m 2 0| ≤ ‖m 0‖ * ‖m 1‖ * ‖m 2‖ := by gcongr
    exact mul_le_mul (hcos_lip x y) hprod (by positivity) (norm_nonneg _)
  have hlap_ne : Δ L (EuclideanSpace.single 0 (Real.pi / 2)) ≠ 0 := by
    have hdiff_fd := diff_fderiv_of_contDiff (hL_smooth.of_le (by norm_num))
      (EuclideanSpace.single 0 (Real.pi / 2))
    rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 1) ℝ) hdiff_fd]
    simp only [Fin.sum_univ_one, EuclideanSpace.basisFun_apply]
    have hf : HasFDerivAt (fun y ↦ fderiv ℝ L y (stdBasis (0 : Fin 1)))
        ((ContinuousLinearMap.apply ℝ ℝ (stdBasis (0 : Fin 1))).comp
          (fderiv ℝ (fderiv ℝ L) (EuclideanSpace.single 0 (Real.pi / 2))))
        (EuclideanSpace.single 0 (Real.pi / 2)) :=
      (ContinuousLinearMap.apply ℝ ℝ (stdBasis (0 : Fin 1))).hasFDerivAt.comp
        (EuclideanSpace.single 0 (Real.pi / 2)) hdiff_fd.hasFDerivAt
    have h1 : fderiv ℝ (fun y ↦ fderiv ℝ L y (stdBasis (0 : Fin 1)))
        (EuclideanSpace.single 0 (Real.pi / 2)) (stdBasis 0) =
        iteratedFDeriv ℝ 2 L (EuclideanSpace.single 0 (Real.pi / 2)) ![stdBasis 0, stdBasis 0] := by
      rw [iteratedFDeriv_two_apply]
      simpa using congrArg (fun T : Euc 1 →L[ℝ] ℝ ↦ T (stdBasis 0)) hf.fderiv
    change fderiv ℝ (fun y ↦ fderiv ℝ L y (stdBasis (0 : Fin 1)))
        (EuclideanSpace.single 0 (Real.pi / 2)) (stdBasis 0) ≠ 0
    rw [h1, hit2]
    simp [stdBasis, EuclideanSpace.single, Real.sin_pi_div_two]
  have hit3_ne : iteratedFDeriv ℝ 3 L 0 ![EuclideanSpace.single 0 (1 : ℝ),
      EuclideanSpace.single 0 (1 : ℝ), EuclideanSpace.single 0 (1 : ℝ)] ≠ 0 := by
    rw [hit3]; simp [EuclideanSpace.single, Real.cos_zero]
  refine ⟨L, 1, 1, -1, 1 / 2, 1 / 6, 1, hL_smooth, hL_lipGrad, hL_lip3,
    fun z ↦ Real.neg_one_le_sin (z 0), isSymmetricBernoulliNoise_canonical 1 (1 / 2),
    by norm_num, by norm_num, Nat.one_pos, by norm_num, ?_, hlap_ne, hit3_ne⟩
  rw [modifiedLossSmoothnessConst_coe]; norm_num

/-! ### Part 4: Comparison with Label Noise (Section 2.3) -/

/-- **Gradient identity for label noise** (`paper.tex:350`, Section 2.3): perturbing every label
by `ξ` shifts the gradient of the full-batch squared loss `(1/2) ∑_i (f_i(w) - y_i)^2` by
`ξ • ∑_i ∇ f_i(w)`. -/
theorem labelNoise_gradient_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {M : ℕ} (f : Fin M → E → ℝ) (y : Fin M → ℝ) (ξ : ℝ) (w : E)
    (hf : ∀ i : Fin M, DifferentiableAt ℝ (f i) w) :
    gradient (fun u ↦ (1 / 2 : ℝ) * ∑ i : Fin M, (f i u - y i + ξ) ^ 2) w =
      gradient (fun u ↦ (1 / 2 : ℝ) * ∑ i : Fin M, (f i u - y i) ^ 2) w +
        ξ • ∑ i : Fin M, gradient (f i) w := by
  have hgrad_shift : ∀ c : ℝ,
      gradient (fun u ↦ (1 / 2 : ℝ) * ∑ i : Fin M, (f i u - y i + c) ^ 2) w =
        ∑ i : Fin M, (f i w - y i + c) • gradient (f i) w := fun c ↦ by
    have hterm : ∀ i : Fin M, HasFDerivAt (fun u ↦ (f i u - y i + c) ^ 2)
        ((2 * (f i w - y i + c)) • InnerProductSpace.toDual ℝ E (gradient (f i) w)) w := fun i ↦ by
      have hsub : HasFDerivAt (fun u ↦ f i u - y i + c)
          (InnerProductSpace.toDual ℝ E (gradient (f i) w)) w := by
        have h1 := ((hf i).hasGradientAt.hasFDerivAt.fun_sub (hasFDerivAt_const (y i) w)).fun_add
          (hasFDerivAt_const c w)
        rwa [sub_zero, add_zero] at h1
      have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * (f i w - y i + c)) (f i w - y i + c) := by
        simpa [pow_one] using hasDerivAt_pow 2 (f i w - y i + c)
      exact hsq.comp_hasFDerivAt w hsub
    have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hterm i
    have hmul := hsum.const_mul (1 / 2 : ℝ)
    have hdual : (1 / 2 : ℝ) • ∑ i : Fin M,
        (2 * (f i w - y i + c)) • InnerProductSpace.toDual ℝ E (gradient (f i) w) =
        InnerProductSpace.toDual ℝ E (∑ i : Fin M, (f i w - y i + c) • gradient (f i) w) := by
      rw [map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, smul_smul]; congr 1; ring
    exact (hasGradientAt_iff_hasFDerivAt.mpr (hdual ▸ hmul)).gradient
  rw [hgrad_shift ξ, show gradient (fun u ↦ (1 / 2 : ℝ) * ∑ i : Fin M, (f i u - y i) ^ 2) w =
      ∑ i : Fin M, (f i w - y i) • gradient (f i) w by simpa using hgrad_shift 0,
    Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ by rw [← add_smul]

end

end Papers.arxiv_2202_02831

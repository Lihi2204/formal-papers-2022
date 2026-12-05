module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Di Persio, Yuri Kondratiev, Viktorya
   Vardanyan, "Diffusion Approximation for Transport Equations with Dissipative Drifts for Time
   Dependent Coefficients", arXiv:2211.03839, https://arxiv.org/abs/2211.03839. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_03839.DissipativeWellPosedness
public import Papers.arxiv_2211_03839.ZerothOrderLipschitz

import PaperLib.Probability.HypoellipticDiffusion.TimeIntegralBounds
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.VectorIto
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import TauCeti.Analysis.Calculus.FDeriv.Norm

/-!
# Section 4.2: Zeroth Order Approximation for Dissipative Drifts (Theorem 4.3)

This module formalizes Section 4.2, Theorem 4.3 (`\label{Theorem 1.2.2}`, `main.tex`, lines
432–591) of Luca Di Persio, Yuri Kondratiev, and Viktorya Vardanyan, *Diffusion Approximation for
Transport Equations with Dissipative Drifts for Time Dependent Coefficients*
(`arXiv:2211.03839v1`):

1. **Literal Theorem 4.3 Part 2** (`theorem_zeroth_order_dissipative_part2_of_le` and
   `theorem_zeroth_order_dissipative_part2`): convergence in probability of the pathwise supremum
   $\sup_{0 \le s \le t} \|X^\varepsilon(s) - x(s)\| \to 0$ as $\varepsilon \to 0$, proved for
   every $\mathcal{F}_0$-measurable random initial condition $x_0$ (requiring neither boundedness,
   nor $L^2$ integrability, nor difference dissipativity).
2. **Unified $L^2$ difference estimate for local dissipative solutions**
   (`integral_norm_sq_sub_ode_local_le`): Itô localization + Grönwall + Fatou yield
   $\mathbb{E}\|X^\varepsilon(s) - x(s)\|^2 \le \varepsilon^2 a(s)$ whenever the drift satisfies a
   pathwise one-sided bound along $(X^\varepsilon, x)$.
3. **Sharp Repair 1A of Theorem 4.3 Part 1** (`theorem_zeroth_order_dissipative_bounded_init` and
   `theorem_zeroth_order_dissipative_det_init`): both Part 1 and Part 2 under exact paper
   hypotheses `(14)`–`(16)` plus linear growth of $\sigma$, for any almost surely bounded or
   deterministic initial condition $x_0$.
4. **Sharp Repair 1B of Theorem 4.3 Part 1** (`theorem_zeroth_order_dissipative_oneSidedLipschitz`):
   both Part 1 and Part 2 for arbitrary square-integrable random initial conditions $x_0$ under
   homogeneous (one-sided Lipschitz) difference dissipativity `HasOneSidedLipschitzDrift`.

All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2211_03839.HasOneSidedLipschitzDrift`,
  `Papers.arxiv_2211_03839.hasOneSidedLipschitzDrift_def`,
  `Papers.arxiv_2211_03839.hasOneSidedLipschitzDrift_iff`,
  `Papers.arxiv_2211_03839.HasOneSidedLipschitzDrift.hasDifferenceDissipativeDrift`
* `Papers.arxiv_2211_03839.zerothOrderDissipativeBound`,
  `Papers.arxiv_2211_03839.zerothOrderDissipativeBound_def`,
  `Papers.arxiv_2211_03839.zerothOrderDissipativeBound_apply`,
  `Papers.arxiv_2211_03839.zerothOrderDissipativeBound_nonneg`,
  `Papers.arxiv_2211_03839.monotone_zerothOrderDissipativeBound`
* `Papers.arxiv_2211_03839.theorem_zeroth_order_dissipative_part2_of_le`,
  `Papers.arxiv_2211_03839.theorem_zeroth_order_dissipative_part2`
* `Papers.arxiv_2211_03839.integral_norm_sq_sub_ode_local_le`
* `Papers.arxiv_2211_03839.theorem_zeroth_order_dissipative_bounded_init`,
  `Papers.arxiv_2211_03839.theorem_zeroth_order_dissipative_det_init`
* `Papers.arxiv_2211_03839.theorem_zeroth_order_dissipative_oneSidedLipschitz`
-/

public section

noncomputable section

namespace Papers.arxiv_2211_03839

open MeasureTheory ProbabilityTheory Filter Set Finset Real TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology InnerProductSpace

/-! ### 1. One-Sided Lipschitz Drift Predicate and Explicit Monotone Bound -/

section PredicatesAndBounds

variable {n : Type*} [Fintype n]

/-- Homogeneous (one-sided Lipschitz) difference dissipativity condition for the drift $b$:
$\langle x - y, b(t, x) - b(t, y) \rangle \le K_T^2 \|x - y\|^2$ for all $t \in [0, T]$ and
$x, y \in \mathbb{R}^r$ (homogeneous strengthening of Equation `(15)`). -/
def HasOneSidedLipschitzDrift (T : ℝ≥0) (K_T : ℝ)
    (b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n) : Prop :=
  0 ≤ K_T ∧ ∀ t ≤ T, ∀ x y : EuclideanSpace ℝ n,
    ⟪x - y, b t x - b t y⟫_ℝ ≤ K_T ^ 2 * ‖x - y‖ ^ 2

/-- Definitional unfolding of `HasOneSidedLipschitzDrift`. -/
theorem hasOneSidedLipschitzDrift_def (T : ℝ≥0) (K_T : ℝ)
    (b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n) :
    HasOneSidedLipschitzDrift T K_T b =
      (0 ≤ K_T ∧ ∀ t ≤ T, ∀ x y : EuclideanSpace ℝ n,
        ⟪x - y, b t x - b t y⟫_ℝ ≤ K_T ^ 2 * ‖x - y‖ ^ 2) := by
  rfl

/-- Definitional `↔` characterization of `HasOneSidedLipschitzDrift`. -/
@[simp, grind =]
theorem hasOneSidedLipschitzDrift_iff {T : ℝ≥0} {K_T : ℝ}
    {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n} :
    HasOneSidedLipschitzDrift T K_T b ↔
      0 ≤ K_T ∧ ∀ t ≤ T, ∀ x y : EuclideanSpace ℝ n,
        ⟪x - y, b t x - b t y⟫_ℝ ≤ K_T ^ 2 * ‖x - y‖ ^ 2 := by
  rfl

/-- Homogeneous one-sided Lipschitz difference dissipativity implies inhomogeneous difference
dissipativity `HasDifferenceDissipativeDrift`. -/
theorem HasOneSidedLipschitzDrift.hasDifferenceDissipativeDrift {T : ℝ≥0} {K_T : ℝ}
    {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    (h : HasOneSidedLipschitzDrift T K_T b) :
    HasDifferenceDissipativeDrift T K_T b := by
  rw [hasOneSidedLipschitzDrift_iff] at h
  rw [hasDifferenceDissipativeDrift_iff]
  refine ⟨h.1, fun t ht x y ↦ (h.2 t ht x y).trans ?_⟩
  have hle : ‖x - y‖ ^ 2 ≤ 1 + ‖x - y‖ ^ 2 := by linarith
  exact mul_le_mul_of_nonneg_left hle (sq_nonneg K_T)

/-- Explicit monotone increasing bound function $a(t)$ for Theorem 4.3 Part 1:
$$a(t) = e^{2 C_{\mathrm{diff}} t} K_T^2 (1 + \mathbb{E}[\|x_0\|^2])
  \int_0^t e^{(2 K_T^2 + K_T^2) s}\,ds.$$ -/
def zerothOrderDissipativeBound (C_diff K_T E_x₀_sq : ℝ) (t : ℝ≥0) : ℝ :=
  Real.exp (2 * C_diff * (t : ℝ)) *
    (K_T ^ 2 * (1 + E_x₀_sq) *
      ∫ s in Set.Ioc 0 t, Real.exp ((2 * K_T ^ 2 + K_T ^ 2) * (s : ℝ)) ∂nnvolume)

/-- Definitional unfolding of `zerothOrderDissipativeBound`. -/
theorem zerothOrderDissipativeBound_def (C_diff K_T E_x₀_sq : ℝ) :
    zerothOrderDissipativeBound C_diff K_T E_x₀_sq = fun t : ℝ≥0 ↦
      Real.exp (2 * C_diff * (t : ℝ)) *
        (K_T ^ 2 * (1 + E_x₀_sq) *
          ∫ s in Set.Ioc 0 t, Real.exp ((2 * K_T ^ 2 + K_T ^ 2) * (s : ℝ)) ∂nnvolume) := by
  rfl

/-- Pointwise evaluation of `zerothOrderDissipativeBound`. -/
@[simp, grind =]
theorem zerothOrderDissipativeBound_apply (C_diff K_T E_x₀_sq : ℝ) (t : ℝ≥0) :
    zerothOrderDissipativeBound C_diff K_T E_x₀_sq t =
      Real.exp (2 * C_diff * (t : ℝ)) *
        (K_T ^ 2 * (1 + E_x₀_sq) *
          ∫ s in Set.Ioc 0 t, Real.exp ((2 * K_T ^ 2 + K_T ^ 2) * (s : ℝ)) ∂nnvolume) := by
  rfl

/-- Nonnegativity of `zerothOrderDissipativeBound` whenever `0 ≤ E_x₀_sq`. -/
theorem zerothOrderDissipativeBound_nonneg {C_diff K_T E_x₀_sq : ℝ} (hE : 0 ≤ E_x₀_sq) (t : ℝ≥0) :
    0 ≤ zerothOrderDissipativeBound C_diff K_T E_x₀_sq t := by
  rw [zerothOrderDissipativeBound_apply]
  refine mul_nonneg (Real.exp_pos _).le (mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) ?_)
  exact setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ (Real.exp_pos _).le

private lemma integrableOn_exp_mul_Ioc (α : ℝ) (T : ℝ≥0) :
    IntegrableOn (fun s : ℝ≥0 ↦ Real.exp (α * (s : ℝ))) (Set.Ioc 0 T) nnvolume := by
  have hcont : Continuous (fun s : ℝ≥0 ↦ Real.exp (α * (s : ℝ))) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val)
  exact (hcont.continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self

/-- Monotonicity of `zerothOrderDissipativeBound` on `ℝ≥0` whenever `0 ≤ C_diff` and
`0 ≤ E_x₀_sq`. -/
theorem monotone_zerothOrderDissipativeBound {C_diff K_T E_x₀_sq : ℝ}
    (hC : 0 ≤ C_diff) (hE : 0 ≤ E_x₀_sq) :
    Monotone (zerothOrderDissipativeBound C_diff K_T E_x₀_sq) := by
  intro t₁ t₂ hle
  rw [zerothOrderDissipativeBound_apply, zerothOrderDissipativeBound_apply]
  have hexp : Real.exp (2 * C_diff * (t₁ : ℝ)) ≤ Real.exp (2 * C_diff * (t₂ : ℝ)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hle) (by linarith))
  have hint_nn : 0 ≤ ∫ s in Set.Ioc 0 t₁,
      Real.exp ((2 * K_T ^ 2 + K_T ^ 2) * (s : ℝ)) ∂nnvolume :=
    setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ (Real.exp_pos _).le
  have hint_le :
      (∫ s in Set.Ioc 0 t₁, Real.exp ((2 * K_T ^ 2 + K_T ^ 2) * (s : ℝ)) ∂nnvolume) ≤
      ∫ s in Set.Ioc 0 t₂, Real.exp ((2 * K_T ^ 2 + K_T ^ 2) * (s : ℝ)) ∂nnvolume :=
    setIntegral_mono_set (integrableOn_exp_mul_Ioc (2 * K_T ^ 2 + K_T ^ 2) t₂)
      (.of_forall fun _ ↦ (Real.exp_pos _).le) (.of_forall (Set.Ioc_subset_Ioc_right hle))
  have hfac_nn : 0 ≤ K_T ^ 2 * (1 + E_x₀_sq) := mul_nonneg (sq_nonneg _) (by linarith)
  exact mul_le_mul hexp (mul_le_mul_of_nonneg_left hint_le hfac_nn)
    (mul_nonneg hfac_nn hint_nn) (Real.exp_pos _).le

end PredicatesAndBounds

/-! ### 2. Private Helpers for Horizon Cutoffs, Truncation, and Localization -/

section PrivateHelpers

variable {Ω n ι : Type*} [Fintype n] [Fintype ι] {mΩ : MeasurableSpace Ω}

private def timeCutDriftD (b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n) (T : ℝ≥0) :
    ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n :=
  fun t x ↦ if t ≤ T then b t x else 0

private def timeCutDiffusionD (σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n) (T : ℝ≥0) :
    ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n :=
  fun k t x ↦ if t ≤ T then σ k t x else 0

omit [Fintype n] in
private lemma measurable_uncurry_timeCutDriftD
    {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    (hb : Measurable (Function.uncurry b)) (T : ℝ≥0) :
    Measurable (Function.uncurry (timeCutDriftD b T)) := by
  have heq : Function.uncurry (timeCutDriftD b T) =
      fun p : ℝ≥0 × EuclideanSpace ℝ n ↦ if p.1 ≤ T then b p.1 p.2 else 0 := rfl
  rw [heq]
  exact Measurable.ite (measurableSet_le measurable_fst measurable_const) hb measurable_const

omit [Fintype n] [Fintype ι] in
private lemma measurable_uncurry_timeCutDiffusionD
    {σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n} {k : ι}
    (hσ : Measurable (Function.uncurry (σ k))) (T : ℝ≥0) :
    Measurable (Function.uncurry (timeCutDiffusionD σ T k)) := by
  have heq : Function.uncurry (timeCutDiffusionD σ T k) =
      fun p : ℝ≥0 × EuclideanSpace ℝ n ↦ if p.1 ≤ T then σ k p.1 p.2 else 0 := rfl
  rw [heq]
  exact Measurable.ite (measurableSet_le measurable_fst measurable_const) hσ measurable_const

private lemma hasDissipativeCoeff_timeCutD {T : ℝ≥0} {K_T : ℝ}
    {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    (hdiss : HasDissipativeCoeff T K_T b σ) (S : ℝ≥0) :
    HasDissipativeCoeff S K_T (timeCutDriftD b T) (timeCutDiffusionD σ T) := by
  rw [hasDissipativeCoeff_iff] at hdiss ⊢
  refine ⟨hdiss.1, fun t _ x ↦ ?_⟩
  by_cases ht : t ≤ T
  · have hb : timeCutDriftD b T t x = b t x := by simp [timeCutDriftD, ht]
    have hσ : diffusionNormSq (timeCutDiffusionD σ T) t x = diffusionNormSq σ t x := by
      simp [diffusionNormSq_apply, timeCutDiffusionD, ht]
    rw [hb, hσ]
    exact hdiss.2 t ht x
  · have hb : timeCutDriftD b T t x = 0 := by simp [timeCutDriftD, ht]
    have hσ : diffusionNormSq (timeCutDiffusionD σ T) t x = 0 := by
      simp [diffusionNormSq_apply, timeCutDiffusionD, ht]
    rw [hb, hσ, inner_zero_right, add_zero]
    positivity

private lemma hasLocalLipschitzCoeff_timeCutD {T : ℝ≥0} {M L_MT : ℝ}
    {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    (hloc : HasLocalLipschitzCoeff T M L_MT b σ) (S : ℝ≥0) :
    HasLocalLipschitzCoeff S M L_MT (timeCutDriftD b T) (timeCutDiffusionD σ T) := by
  rw [hasLocalLipschitzCoeff_iff] at hloc ⊢
  refine ⟨hloc.1, fun t _ x y hx hy ↦ ?_⟩
  by_cases ht : t ≤ T
  · have hb₁ : timeCutDriftD b T t x = b t x := by simp [timeCutDriftD, ht]
    have hb₂ : timeCutDriftD b T t y = b t y := by simp [timeCutDriftD, ht]
    have hσ : diffusionDistSq (timeCutDiffusionD σ T) (timeCutDiffusionD σ T) t x y =
        diffusionDistSq σ σ t x y := by
      simp [diffusionDistSq_apply, timeCutDiffusionD, ht]
    rw [hb₁, hb₂, hσ]
    exact hloc.2 t ht x y hx hy
  · have hb₁ : timeCutDriftD b T t x = 0 := by simp [timeCutDriftD, ht]
    have hb₂ : timeCutDriftD b T t y = 0 := by simp [timeCutDriftD, ht]
    have hσ : diffusionDistSq (timeCutDiffusionD σ T) (timeCutDiffusionD σ T) t x y = 0 := by
      simp [diffusionDistSq_apply, timeCutDiffusionD, ht]
    rw [hb₁, hb₂, hσ, sub_self, norm_zero, Real.sqrt_zero, add_zero]
    exact mul_nonneg hloc.1 (norm_nonneg _)

private lemma nnvolume_restrict_Iic_eq_IocD (t : ℝ≥0) :
    nnvolume.restrict (Set.Iic t) = nnvolume.restrict (Set.Ioc 0 t) := by
  have h0 : nnvolume ({(0 : ℝ≥0)} : Set ℝ≥0) = 0 := by
    rw [nnvolume_def, Measure.comap_apply NNReal.toReal Subtype.val_injective
      (fun s hs ↦ NNReal.isClosedEmbedding_coe.measurableEmbedding.measurableSet_image.mpr hs) _
      (measurableSet_singleton 0), Set.image_singleton, NNReal.coe_zero, Real.volume_singleton]
  have hae : (Set.Iic t : Set ℝ≥0) =ᵐ[nnvolume] Set.Ioc 0 t := by
    rw [ae_eq_set]
    refine ⟨measure_mono_null (fun s hs ↦ ?_) h0,
      measure_mono_null (fun s hs ↦ ?_) measure_empty⟩
    · simp only [Set.mem_sdiff, Set.mem_Iic, Set.mem_Ioc, not_and_or, not_lt, nonpos_iff_eq_zero,
        not_le] at hs
      rcases hs.2 with hzero | hgt
      · exact hzero
      · exact absurd hs.1 (not_le.mpr hgt)
    · simp only [Set.mem_sdiff, Set.mem_Ioc, Set.mem_Iic] at hs
      exact absurd hs.1.2 hs.2
  exact Measure.restrict_congr_set hae

private lemma contDiff_norm_sq :
    ContDiff ℝ 2 (fun x : EuclideanSpace ℝ n ↦ ‖x‖ ^ 2) := by
  have hsq : (fun x : EuclideanSpace ℝ n ↦ ‖x‖ ^ 2) = fun x ↦ ⟪x, x⟫_ℝ := by
    ext x; rw [real_inner_self_eq_norm_sq]
  rw [hsq]
  exact contDiff_id.inner ℝ contDiff_id

private lemma fderiv_norm_sq (x v : EuclideanSpace ℝ n) :
    fderiv ℝ (fun y : EuclideanSpace ℝ n ↦ ‖y‖ ^ 2) x v = 2 * ⟪x, v⟫_ℝ := by
  have hnorm : HasFDerivAt (fun y : EuclideanSpace ℝ n ↦ ‖y‖ ^ 2)
      ((2 : ℕ) • innerSL ℝ x) x := by
    simpa only [sub_zero] using TauCeti.hasFDerivAt_norm_sq_sub (0 : EuclideanSpace ℝ n) x
  rw [hnorm.fderiv]
  simp only [smul_apply, nsmul_eq_mul, Nat.cast_ofNat, innerSL_apply_apply]

private lemma fderiv_fderiv_norm_sq (x v : EuclideanSpace ℝ n) :
    fderiv ℝ (fderiv ℝ (fun y : EuclideanSpace ℝ n ↦ ‖y‖ ^ 2)) x v v = 2 * ‖v‖ ^ 2 := by
  let L : EuclideanSpace ℝ n →L[ℝ] (EuclideanSpace ℝ n →L[ℝ] ℝ) := (2 : ℝ) • innerSL ℝ
  have hfd : fderiv ℝ (fun y : EuclideanSpace ℝ n ↦ ‖y‖ ^ 2) = fun y ↦ L y := by
    ext y w
    rw [fderiv_norm_sq y w]
    rfl
  rw [hfd, L.fderiv]
  change 2 * ⟪v, v⟫_ℝ = 2 * ‖v‖ ^ 2
  rw [real_inner_self_eq_norm_sq]

omit [Fintype n] [Fintype ι] in
private lemma exists_common_localizingSequence
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {τ₀ : ℕ → Ω → WithTop ℝ≥0} (hτ₀ : IsLocalizingSequence ℱ τ₀ P)
    (s : Finset ι) {τ : ι → ℕ → Ω → WithTop ℝ≥0}
    (hτ : ∀ k ∈ s, IsLocalizingSequence ℱ (τ k) P) :
    ∃ σ : ℕ → Ω → WithTop ℝ≥0, IsLocalizingSequence ℱ σ P ∧
      (∀ m ω, σ m ω ≤ τ₀ m ω) ∧ ∀ k ∈ s, ∀ m ω, σ m ω ≤ τ k m ω := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨τ₀, hτ₀, fun _ _ ↦ le_rfl, fun _ hk ↦ absurd hk (Finset.notMem_empty _)⟩
  | insert a s ha ih =>
    obtain ⟨σ, hσ, hσ0, hσs⟩ := ih fun k hk ↦ hτ k (Finset.mem_insert_of_mem hk)
    refine ⟨fun m ω ↦ min (τ a m ω) (σ m ω), (hτ a (Finset.mem_insert_self a s)).min hσ,
      fun m ω ↦ (min_le_right _ _).trans (hσ0 m ω), fun k hk m ω ↦ ?_⟩
    rcases Finset.mem_insert.mp hk with rfl | hks
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (hσs k hks m ω)

omit [Fintype n] [Fintype ι] in
private lemma brownianIntegrable_ite_le_of_le
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {H : ℝ≥0 → Ω → ℝ}
    (hH : LocallyBrownianIntegrable ℱ P H)
    {σ τ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime ℱ σ) (hle : ∀ ω, σ ω ≤ τ ω)
    (hHτ : BrownianIntegrable ℱ P (fun t ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then H t ω else 0)) :
    BrownianIntegrable ℱ P (fun t ω ↦ if (t : WithTop ℝ≥0) ≤ σ ω then H t ω else 0) := by
  have hpred : IsStronglyPredictable ℱ
      (fun t ω ↦ if (t : WithTop ℝ≥0) ≤ σ ω then H t ω else 0) :=
    (hH.ite_le hσ).isStronglyPredictable
  refine ⟨hpred, fun T ↦ ?_⟩
  refine (hHτ.2 T).mono (hpred.mono ℱ.predictable_le_prod).aestronglyMeasurable
    (.of_forall fun p ↦ ?_)
  dsimp only [Function.uncurry]
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (h1.trans (hle p.2)) h2
  · rw [norm_zero]; exact norm_nonneg _
  · exact le_rfl

private lemma untopA_min_le_left (u : ℝ≥0) (a : WithTop ℝ≥0) :
    (min (u : WithTop ℝ≥0) a).untopA ≤ u := by
  cases a with
  | top =>
    rw [min_top_right]
    exact le_rfl
  | coe r =>
    rw [← WithTop.coe_min]
    exact min_le_left u r

private lemma coe_untopA_min_le_right (u : ℝ≥0) (a : WithTop ℝ≥0) :
    ((min (u : WithTop ℝ≥0) a).untopA : WithTop ℝ≥0) ≤ a := by
  cases a with
  | top => exact le_top
  | coe r =>
    rw [← WithTop.coe_min]
    exact WithTop.coe_le_coe.mpr (min_le_right u r)

end PrivateHelpers

/-! ### 3. Literal Theorem 4.3 Part 2 (`\label{Theorem 1.2.2}`, `main.tex:460`) -/

section TheoremPart2

variable {Ω n ι : Type*} [Fintype n] [Fintype ι] {mΩ : MeasurableSpace Ω}

/-- **Theorem 4.3 Part 2 (`\label{Theorem 1.2.2}`, single-horizon form on $[0, T]$,
`main.tex`, line 460)**: under dissipativity (`HasDissipativeCoeff`) and local Lipschitz continuity
(`HasLocalLipschitzCoeff`) on $[0, T]$, for any $\mathcal{F}_0$-measurable random initial condition
$x_0$ (requiring neither boundedness, nor $L^2$ integrability, nor difference dissipativity),
every $t \le T$, and every $\delta > 0$,
$$\lim_{\varepsilon \to 0} \mathbb{P}\!\left(\sup_{0 \le s \le t}
  \|X^\varepsilon(s) - x(s)\| > \delta\right) = 0.$$ -/
theorem theorem_zeroth_order_dissipative_part2_of_le
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ k : ι, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {T : ℝ≥0} {K_T : ℝ}
    {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    (hb_meas : Measurable (Function.uncurry b))
    (hσ_meas : ∀ k : ι, Measurable (Function.uncurry (σ k)))
    (hdiss : HasDissipativeCoeff T K_T b σ)
    (hloc : ∀ M : ℝ, 0 ≤ M → ∃ L_MT : ℝ, HasLocalLipschitzCoeff T M L_MT b σ)
    {x₀ : Ω → EuclideanSpace ℝ n}
    {X : ℝ → ℝ≥0 → Ω → EuclideanSpace ℝ n} {x : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hX : ∀ ε : ℝ, |ε| ≤ 1 →
      IsLocalPerturbedSDESolution ℱ W P hW.coord_isFilteredPreBrownianReal b σ ε x₀ (X ε))
    (hx : IsLocalODESolution ℱ P b x₀ x)
    {t : ℝ≥0} (ht : t ≤ T) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun ε : ℝ ↦
      P.real {ω | δ < sSup ((fun s ↦ ‖X ε s ω - x s ω‖) '' Set.Icc 0 t)}) (𝓝 0) (𝓝 0) := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  let hWc := hW.coord_isFilteredPreBrownianReal
  have hW_orth := isCrossOrthogonalBrownian_of_indep hW hW_cont
  have hx₀_meas : StronglyMeasurable[ℱ 0] x₀ := (isLocalODESolution_iff.mp hx).1
  have hdiss_t : HasDissipativeCoeff t K_T b σ :=
    hasDissipativeCoeff_iff.mpr
      ⟨(hasDissipativeCoeff_iff.mp hdiss).1,
        fun s hs z ↦ (hasDissipativeCoeff_iff.mp hdiss).2 s (hs.trans ht) z⟩
  have hloc_t : ∀ M : ℝ, 0 ≤ M → ∃ L_Mt : ℝ, HasLocalLipschitzCoeff t M L_Mt b σ := fun M hM ↦ by
    obtain ⟨L, hL⟩ := hloc M hM
    exact ⟨L, hasLocalLipschitzCoeff_iff.mpr
      ⟨(hasLocalLipschitzCoeff_iff.mp hL).1,
        fun s hs y z hy hz ↦ (hasLocalLipschitzCoeff_iff.mp hL).2 s (hs.trans ht) y z hy hz⟩⟩
  rw [Metric.tendsto_nhds]
  intro η hη
  -- Step 1: pick δ₀ > 0 so P(ψ(x₀) ≤ δ₀) < η / 6
  let A (k : ℕ) : Set Ω := {ω | psiWeight (x₀ ω) ≤ 1 / ((k : ℝ) + 1)}
  have hA_meas (k : ℕ) : MeasurableSet (A k) :=
    measurableSet_le (measurable_psiWeight.comp (hx₀_meas.mono (ℱ.le 0)).measurable)
      measurable_const
  have hA_anti : Antitone A := by
    intro k₁ k₂ hk ω hω
    simp only [A, Set.mem_ofPred_eq] at hω ⊢
    exact hω.trans (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hk 1))
  have hA_inter : (⋂ k : ℕ, A k) = ∅ := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall, A,
      Set.mem_ofPred_eq, not_le]
    exact exists_nat_one_div_lt (psiWeight_pos (x₀ ω))
  have hA_lim : Tendsto (fun k : ℕ ↦ P.real (A k)) atTop (𝓝 0) := by
    have h1 := tendsto_measure_iInter_atTop (μ := P)
      (fun k ↦ (hA_meas k).nullMeasurableSet) hA_anti ⟨0, measure_ne_top P _⟩
    rw [hA_inter, measure_empty] at h1
    simpa only [Function.comp_def, ENNReal.toReal_zero, Measure.real_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
  obtain ⟨k₀, hk₀⟩ := Metric.tendsto_atTop.mp hA_lim (η / 6) (by positivity)
  have hA_lt : P.real (A k₀) < η / 6 := by
    have h := hk₀ k₀ le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at h
  let δ₀ : ℝ := 1 / ((k₀ : ℝ) + 1)
  have hδ₀ : 0 < δ₀ := by positivity
  -- Step 2: pick N ≥ 1 so the uniform-in-|ε|≤1 escape tail is < η / 3
  let C_esc : ℝ := Real.exp (3 * K_T ^ 2 * (t : ℝ))
  have hdenom : Tendsto (fun m : ℕ ↦ δ₀ * (1 + (m : ℝ) ^ 2)) atTop atTop :=
    Tendsto.const_mul_atTop hδ₀
      (tendsto_atTop_add_const_left atTop 1
        ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop))
  obtain ⟨m₁, hm₁⟩ := Metric.tendsto_atTop.mp (tendsto_const_nhds (x := C_esc).div_atTop hdenom)
    (η / 6) (by positivity)
  let N_nat : ℕ := max m₁ 1
  let N : ℝ := (N_nat : ℝ)
  have hN1 : 1 ≤ N := by
    dsimp only [N, N_nat]
    exact_mod_cast le_max_right m₁ 1
  have hN0 : 0 ≤ N := by linarith
  have hfrac_lt : C_esc / (δ₀ * (1 + N ^ 2)) < η / 6 := by
    have h := hm₁ N_nat (le_max_left m₁ 1)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
  have hX_esc : ∀ ε : ℝ, |ε| ≤ 1 →
      P.real {ω | N < sSup ((fun s ↦ ‖X ε s ω‖) '' Set.Icc 0 t)} < η / 3 := by
    intro ε hε
    have hε_sq1 : ε ^ 2 ≤ 1 := by
      rw [← sq_abs]
      exact (sq_le_one_iff₀ (abs_nonneg ε)).mpr hε
    have hbd := measureReal_sSup_local_gt_le hW hW_cont hN1 (by linarith : ε ^ 2 ≤ 2) hδ₀
      hb_meas hσ_meas hdiss_t hloc_t (hX ε hε)
    have hexp_le : Real.exp ((2 + ε ^ 2) * K_T ^ 2 * (t : ℝ)) ≤ C_esc := by
      refine Real.exp_le_exp.mpr ?_
      have hkt : 0 ≤ K_T ^ 2 * (t : ℝ) := by positivity
      nlinarith
    have hdiv_le : Real.exp ((2 + ε ^ 2) * K_T ^ 2 * (t : ℝ)) / (δ₀ * (1 + N ^ 2)) ≤
        C_esc / (δ₀ * (1 + N ^ 2)) :=
      div_le_div_of_nonneg_right hexp_le (by positivity)
    have hδ_lt : P.real {ω | psiWeight (x₀ ω) ≤ δ₀} < η / 6 := hA_lt
    linarith
  have hx_esc : P.real {ω | N < sSup ((fun s ↦ ‖x s ω‖) '' Set.Icc 0 t)} < η / 3 := by
    have hbd := measureReal_sSup_local_ode_gt_le (hasDissipativeCoeff_iff.mp hdiss_t).1 hN1 hδ₀
      hb_meas (fun s hs z ↦ hdiss_t.inner_drift_le hs z)
      (fun M hM ↦ let ⟨L, hL⟩ := hloc_t M hM
        ⟨L, (hasLocalLipschitzCoeff_iff.mp hL).1,
          fun s hs y z hy hz ↦ hL.norm_drift_sub_le hs hy hz⟩)
      hx
    have hexp_le : Real.exp (2 * K_T ^ 2 * (t : ℝ)) ≤ C_esc := by
      refine Real.exp_le_exp.mpr ?_
      have hkt : 0 ≤ K_T ^ 2 * (t : ℝ) := by positivity
      nlinarith
    have hdiv_le : Real.exp (2 * K_T ^ 2 * (t : ℝ)) / (δ₀ * (1 + N ^ 2)) ≤
        C_esc / (δ₀ * (1 + N ^ 2)) :=
      div_le_div_of_nonneg_right hexp_le (by positivity)
    have hδ_lt : P.real {ω | psiWeight (x₀ ω) ≤ δ₀} < η / 6 := hA_lt
    linarith
  -- Step 3: construct global L² truncated solutions (X_N ε, x_N) on horizon t
  let x₀_N (ω : Ω) : EuclideanSpace ℝ n := radialTrunc (N + 1) (x₀ ω)
  have hx₀_N_sm : StronglyMeasurable[ℱ 0] x₀_N :=
    (continuous_radialTrunc (by linarith : 0 ≤ N + 1)).stronglyMeasurable.comp_measurable
      hx₀_meas.measurable
  have hx₀_N_lp : MemLp x₀_N 2 P :=
    MemLp.of_bound (hx₀_N_sm.mono (ℱ.le 0)).aestronglyMeasurable (N + 1)
      (.of_forall fun ω ↦ norm_radialTrunc_le (by linarith) (x₀ ω))
  let bN := truncDrift (timeCutDriftD b t) N
  let σN := truncDiffusion (timeCutDiffusionD σ t) N
  obtain ⟨L_1, hL1⟩ := hloc_t 1 zero_le_one
  obtain ⟨L_N, hLN⟩ := hloc_t N hN0
  obtain ⟨K_N, hlinN⟩ := (hasDissipativeCoeff_timeCutD hdiss_t t).trunc_hasLinearGrowthCoeff
    (hasLocalLipschitzCoeff_timeCutD hL1 t) (hasLocalLipschitzCoeff_timeCutD hLN t) hN0
  have hsumN (S : ℝ≥0) : HasSumLipschitzCoeff S L_N bN σN :=
    (hasLocalLipschitzCoeff_timeCutD hLN S).trunc_hasSumLipschitzCoeff hN0
  have hgrowN (S : ℝ≥0) : ∃ K_S : ℝ, HasLinearGrowthCoeff S K_S bN σN :=
    (hasDissipativeCoeff_timeCutD hdiss_t S).trunc_hasLinearGrowthCoeff
      (hasLocalLipschitzCoeff_timeCutD hL1 S) (hasLocalLipschitzCoeff_timeCutD hLN S) hN0
  have hex_XN (ε : ℝ) : ∃ X_N : ℝ≥0 → Ω → EuclideanSpace ℝ n,
      IsPerturbedSDESolution ℱ W P hWc bN σN ε x₀_N X_N :=
    exists_isPerturbedSDESolution_of_sumLipschitz_linearGrowth hWc hW_cont
      (measurable_uncurry_truncDrift (measurable_uncurry_timeCutDriftD hb_meas t) N)
      (fun k ↦ measurable_uncurry_truncDiffusion
        (measurable_uncurry_timeCutDiffusionD (hσ_meas k) t) N)
      hgrowN (fun S ↦ ⟨L_N, hsumN S⟩) ε hx₀_N_sm hx₀_N_lp
  choose X_N hX_N using hex_XN
  obtain ⟨x_N, hx_N⟩ := exists_isODESolution_of_sumLipschitz_linearGrowth
    (measurable_uncurry_truncDrift (measurable_uncurry_timeCutDriftD hb_meas t) N)
    (fun S ↦ by
      obtain ⟨K_S, hKS⟩ := hgrowN S
      exact ⟨K_S, (hasLinearGrowthCoeff_iff.mp hKS).1, fun s hs z ↦ hKS.norm_drift_sq_le hs z⟩)
    (fun S ↦ ⟨L_N, (hasSumLipschitzCoeff_iff.mp (hsumN S)).1, fun s hs y z ↦
      le_trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))
        ((hasSumLipschitzCoeff_iff.mp (hsumN S)).2 s hs y z)⟩)
    hx₀_N_sm hx₀_N_lp
  -- Step 4: apply Section 3 Theorem 3.1 to (X_N, x_N)
  have hlim_N := (theorem_zeroth_order_lipschitz_of_le hW_cont hW_orth hlinN
    (hsumN t).hasUniformLipschitzCoeff (fun ε _ ↦ hX_N ε) hx_N le_rfl hδ).2
  have hnbhd_N : ∀ᶠ ε : ℝ in 𝓝 0,
      P.real {ω | δ < sSup ((fun s ↦ ‖X_N ε s ω - x_N s ω‖) '' Set.Icc 0 t)} < η / 3 := by
    filter_upwards [Metric.tendsto_nhds.mp hlim_N (η / 3) (by positivity)] with ε hε
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hε
  have hnbhd_1 : ∀ᶠ ε : ℝ in 𝓝 0, |ε| ≤ 1 := by
    have hmem : Set.Icc (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
    exact Filter.mem_of_superset hmem fun ε hε ↦ abs_le.mpr hε
  -- Step 5: local agreement on {sSup ‖X ε‖ ≤ N} ∩ {sSup ‖x‖ ≤ N} and union bound
  have hinit_agree : ∀ᵐ ω ∂P, ‖x₀ ω‖ ≤ N → x₀ ω = x₀_N ω :=
    .of_forall fun ω hω ↦ (radialTrunc_of_norm_le (by linarith : ‖x₀ ω‖ ≤ N + 1)).symm
  have hcoeff_agree : ∀ s ≤ t, ∀ z : EuclideanSpace ℝ n, ‖z‖ ≤ N →
      b s z = bN s z ∧ ∀ k : ι, σ k s z = σN k s z := fun s hs z hz ↦
    ⟨by dsimp only [bN]; rw [truncDrift_of_norm_le _ s hz]; simp [timeCutDriftD, hs],
      fun k ↦ by
        dsimp only [σN]
        rw [truncDiffusion_of_norm_le _ k s hz]
        simp [timeCutDiffusionD, hs]⟩
  have hlocN : ∀ M : ℝ, 0 ≤ M → ∃ L_Mt : ℝ, HasLocalLipschitzCoeff t M L_Mt bN σN :=
    fun M _ ↦ ⟨L_N, (hsumN t).hasLocalLipschitzCoeff M⟩
  have hagree_x := local_agreement_of_ball_agree hW_cont
    (hx.isLocalPerturbedSDESolution_zero (hW := hWc) hW_cont σ)
    (hx_N.isLocalODESolution.isLocalPerturbedSDESolution_zero (hW := hWc) hW_cont σN)
    hN0 hinit_agree hcoeff_agree hlocN
  filter_upwards [hnbhd_1, hnbhd_N] with ε hε1 hεN
  have hagree_X := local_agreement_of_ball_agree hW_cont
    (hX ε hε1) ((hX_N ε).isLocalPerturbedSDESolution hW_cont)
    hN0 hinit_agree hcoeff_agree hlocN
  let E₁ : Set Ω := {ω | N < sSup ((fun s ↦ ‖X ε s ω‖) '' Set.Icc 0 t)}
  let E₂ : Set Ω := {ω | N < sSup ((fun s ↦ ‖x s ω‖) '' Set.Icc 0 t)}
  let E₃ : Set Ω := {ω | δ < sSup ((fun s ↦ ‖X_N ε s ω - x_N s ω‖) '' Set.Icc 0 t)}
  have hsub_ae : ({ω | δ < sSup ((fun s ↦ ‖X ε s ω - x s ω‖) '' Set.Icc 0 t)} : Set Ω) ≤ᵐ[P]
      (E₁ ∪ E₂) ∪ E₃ := by
    filter_upwards [(isLocalPerturbedSDESolution_iff.mp (hX ε hε1)).2.2.1,
      (isLocalODESolution_iff.mp hx).2.2.1, hagree_X, hagree_x] with ω hcX hcx hagrX hagrx hlt
    by_contra hnot
    simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_lt, E₁, E₂, E₃] at hnot
    obtain ⟨⟨hsupX, hsupx⟩, hsupN⟩ := hnot
    have hbddX : BddAbove ((fun s ↦ ‖X ε s ω‖) '' Set.Icc 0 t) :=
      (isCompact_Icc.image hcX.norm).bddAbove
    have hbddx : BddAbove ((fun s ↦ ‖x s ω‖) '' Set.Icc 0 t) :=
      (isCompact_Icc.image hcx.norm).bddAbove
    have hnormX : ∀ s ≤ t, ‖X ε s ω‖ ≤ N := fun s hs ↦
      (le_csSup hbddX ⟨s, ⟨zero_le, hs⟩, rfl⟩).trans hsupX
    have hnormx : ∀ s ≤ t, ‖x s ω‖ ≤ N := fun s hs ↦
      (le_csSup hbddx ⟨s, ⟨zero_le, hs⟩, rfl⟩).trans hsupx
    have hexitX : ballExitTime (X ε) t N ω = t := ballExitTime_eq_of_forall_norm_le hnormX
    have hexitx : ballExitTime x t N ω = t := ballExitTime_eq_of_forall_norm_le hnormx
    have himg : ((fun s ↦ ‖X ε s ω - x s ω‖) '' Set.Icc 0 t) =
        ((fun s ↦ ‖X_N ε s ω - x_N s ω‖) '' Set.Icc 0 t) := by
      refine Set.image_congr fun s hs ↦ ?_
      rw [hagrX (hnormX 0 zero_le) s (hs.2.trans_eq hexitX.symm),
        hagrx (hnormx 0 zero_le) s (hs.2.trans_eq hexitx.symm)]
    rw [himg] at hlt
    linarith
  have hmono : P.real {ω | δ < sSup ((fun s ↦ ‖X ε s ω - x s ω‖) '' Set.Icc 0 t)} ≤
      P.real ((E₁ ∪ E₂) ∪ E₃) :=
    ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hsub_ae)
  have hunion : P.real ((E₁ ∪ E₂) ∪ E₃) ≤ P.real E₁ + P.real E₂ + P.real E₃ :=
    (measureReal_union_le (E₁ ∪ E₂) E₃).trans
      (add_le_add_left (measureReal_union_le E₁ E₂) _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have hE1 : P.real E₁ < η / 3 := hX_esc ε hε1
  have hE2 : P.real E₂ < η / 3 := hx_esc
  have hE3 : P.real E₃ < η / 3 := hεN
  linarith

/-- **Theorem 4.3 Part 2 (`\label{Theorem 1.2.2}`, all-horizon form, `main.tex`, line 460)**:
under dissipativity and local Lipschitz continuity on every compact horizon $[0, T]$, for any
$\mathcal{F}_0$-measurable random initial condition $x_0$, every $t \in \mathbb{R}_{\ge 0}$, and
every $\delta > 0$,
$$\lim_{\varepsilon \to 0} \mathbb{P}\!\left(\sup_{0 \le s \le t}
  \|X^\varepsilon(s) - x(s)\| > \delta\right) = 0.$$ -/
theorem theorem_zeroth_order_dissipative_part2
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ k : ι, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    (hb_meas : Measurable (Function.uncurry b))
    (hσ_meas : ∀ k : ι, Measurable (Function.uncurry (σ k)))
    (hdiss : ∀ T : ℝ≥0, ∃ K_T : ℝ, HasDissipativeCoeff T K_T b σ)
    (hloc : ∀ T : ℝ≥0, ∀ M : ℝ, 0 ≤ M → ∃ L_MT : ℝ, HasLocalLipschitzCoeff T M L_MT b σ)
    {x₀ : Ω → EuclideanSpace ℝ n}
    {X : ℝ → ℝ≥0 → Ω → EuclideanSpace ℝ n} {x : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hX : ∀ ε : ℝ, |ε| ≤ 1 →
      IsLocalPerturbedSDESolution ℱ W P hW.coord_isFilteredPreBrownianReal b σ ε x₀ (X ε))
    (hx : IsLocalODESolution ℱ P b x₀ x)
    (t : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun ε : ℝ ↦
      P.real {ω | δ < sSup ((fun s ↦ ‖X ε s ω - x s ω‖) '' Set.Icc 0 t)}) (𝓝 0) (𝓝 0) := by
  obtain ⟨K_t, hdiss_t⟩ := hdiss t
  exact theorem_zeroth_order_dissipative_part2_of_le hW hW_cont hb_meas hσ_meas hdiss_t (hloc t)
    hX hx le_rfl hδ

end TheoremPart2

/-! ### 4. Unified $L^2$ Difference Estimate for Local Dissipative Solutions -/

section UnifiedL2Estimate

variable {Ω n ι : Type*} [Fintype n] [Fintype ι] {mΩ : MeasurableSpace Ω}

/-- **Unified $L^2$ difference estimate for local dissipative solutions**:
given a local strong solution `X` of the perturbed dissipative SDE (with $|\varepsilon| \le 1$) and
a local strong solution `x` of the unperturbed ODE with the same square-integrable initial
condition `x₀`, under dissipativity, linear growth of $\sigma$, local Lipschitz continuity, and a
pathwise one-sided drift bound
$\langle X(s) - x(s), b(s, X(s)) - b(s, x(s)) \rangle \le C_{\mathrm{diff}} \|X(s) - x(s)\|^2$
on $[0, T]$, every $s \le T$ satisfies $\|X(s) - x(s)\|^2 \in L^1(P)$ and
$$\mathbb{E}\|X(s) - x(s)\|^2 \le \varepsilon^2 \cdot
  \mathrm{zerothOrderDissipativeBound}(C_{\mathrm{diff}}, K_T, \mathbb{E}\|x_0\|^2, s).$$ -/
theorem integral_norm_sq_sub_ode_local_le
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ k : ι, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {T : ℝ≥0} {K_T C_diff ε : ℝ} (hε : |ε| ≤ 1) (hC_diff : 0 ≤ C_diff)
    {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    (hb_meas : Measurable (Function.uncurry b))
    (hσ_meas : ∀ k : ι, Measurable (Function.uncurry (σ k)))
    (hdiss : HasDissipativeCoeff T K_T b σ)
    (hσ_lin : ∀ t ≤ T, ∀ z : EuclideanSpace ℝ n,
      diffusionNormSq σ t z ≤ K_T ^ 2 * (1 + ‖z‖ ^ 2))
    (hloc : ∀ M : ℝ, 0 ≤ M → ∃ L_MT : ℝ, HasLocalLipschitzCoeff T M L_MT b σ)
    {x₀ : Ω → EuclideanSpace ℝ n} (hx₀_lp : MemLp x₀ 2 P)
    {X x : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hX : IsLocalPerturbedSDESolution ℱ W P hW.coord_isFilteredPreBrownianReal b σ ε x₀ X)
    (hx : IsLocalODESolution ℱ P b x₀ x)
    (hdiff : ∀ᵐ ω ∂P, ∀ s ≤ T,
      ⟪X s ω - x s ω, b s (X s ω) - b s (x s ω)⟫_ℝ ≤ C_diff * ‖X s ω - x s ω‖ ^ 2)
    {s : ℝ≥0} (hs : s ≤ T) :
    Integrable (fun ω ↦ ‖X s ω - x s ω‖ ^ 2) P ∧
      ∫ ω, ‖X s ω - x s ω‖ ^ 2 ∂P ≤
        ε ^ 2 * zerothOrderDissipativeBound C_diff K_T (∫ ω, ‖x₀ ω‖ ^ 2 ∂P) s := by
  classical
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  let hWc := hW.coord_isFilteredPreBrownianReal
  have hε_sq1 : ε ^ 2 ≤ 1 := by
    rw [← sq_abs]
    exact (sq_le_one_iff₀ (abs_nonneg ε)).mpr hε
  have hε_sq2 : ε ^ 2 ≤ 2 := by linarith
  -- Extract structural properties of X and x
  obtain ⟨_, hX_pred, hX_cont, hX_bint, hX_σloc, hX_eq⟩ := isLocalPerturbedSDESolution_iff.mp hX
  obtain ⟨_, hx_pred, hx_cont, hx_bint, hx_eq⟩ := isLocalODESolution_iff.mp hx
  -- Step 1: semimartingale decomposition for Z = X - x and vector C² Itô formula for F(z) = ‖z‖²
  let Z (t : ℝ≥0) (ω : Ω) : EuclideanSpace ℝ n := X t ω - x t ω
  let aZ (t : ℝ≥0) (ω : Ω) : EuclideanSpace ℝ n := b t (X t ω) - b t (x t ω)
  let σZ (k : ι) (t : ℝ≥0) (ω : Ω) : EuclideanSpace ℝ n := ε • σ k t (X t ω)
  have hZ_pred : IsStronglyPredictable ℱ Z := by
    let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact hX_pred.sub hx_pred
  have hZ_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ Z t ω) :=
    (hX_cont.and hx_cont).mono fun _ ⟨h1, h2⟩ ↦ h1.sub h2
  have hZ_zero : Z 0 =ᵐ[P] 0 := by
    have hx_zero : x 0 =ᵐ[P] x₀ := by
      filter_upwards [ae_all_iff.mpr fun j : n ↦ hx_eq j 0] with ω hω
      ext j
      simpa only [Set.Ioc_self, Measure.restrict_empty, integral_zero_measure, add_zero] using hω j
    filter_upwards [hX.zero_ae_eq hW_cont, hx_zero] with ω h1 h2
    dsimp only [Z, Pi.zero_apply]
    rw [h1, h2, sub_self]
  have hσZ_loc (k : ι) (j : n) :
      LocallyBrownianIntegrable ℱ P (fun t ω ↦ (σZ k t ω).ofLp j) := by
    simpa only [σZ, PiLp.smul_apply, smul_eq_mul] using hX_σloc k j
  have haZ_int (j : n) :
      ∀ᵐ ω ∂P, IntegrableOn (fun t ↦ (aZ t ω).ofLp j) (Set.Iic T) nnvolume := by
    filter_upwards [hX_bint j, hx_bint j] with ω h1 h2
    rw [IntegrableOn, nnvolume_restrict_Iic_eq_IocD T]
    exact (h1 T).sub (h2 T)
  have hZ_semimart (j : n) : ∀ᵐ ω ∂P, ∀ t ≤ T, (Z t ω).ofLp j = (Z 0 ω).ofLp j +
      multiLocalItoIntegral hW (fun k r ω' ↦ (σZ k r ω').ofLp j) t ω +
      ∫ r in Set.Iic t, (aZ r ω).ofLp j ∂nnvolume := by
    have hrhs_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦
        (Z 0 ω).ofLp j + multiLocalItoIntegral hW (fun k r ω' ↦ (σZ k r ω').ofLp j) t ω +
          ∫ r in Set.Iic t, (aZ r ω).ofLp j ∂nnvolume) := by
      filter_upwards [hW.ae_continuous_multiLocalItoIntegral hW_cont (fun k ↦ hσZ_loc k j),
        hX_bint j, hx_bint j] with ω hMc hbX hbx
      have hint_cont : Continuous (fun t ↦ ∫ r in Set.Iic t, (aZ r ω).ofLp j ∂nnvolume) := by
        have hrew : (fun t ↦ ∫ r in Set.Iic t, (aZ r ω).ofLp j ∂nnvolume) =
            fun t ↦ ∫ r in Set.Ioc 0 t, (aZ r ω).ofLp j ∂nnvolume := by
          ext t; rw [nnvolume_restrict_Iic_eq_IocD t]
        rw [hrew]
        exact continuous_integral_Ioc_of_forall_integrable fun S ↦ (hbX S).sub (hbx S)
      exact (continuous_const.add hMc).add hint_cont
    have hind : (fun t ω ↦ (Z t ω).ofLp j) ≡ᵐ[P] fun t ω ↦
        (Z 0 ω).ofLp j + multiLocalItoIntegral hW (fun k r ω' ↦ (σZ k r ω').ofLp j) t ω +
          ∫ r in Set.Iic t, (aZ r ω).ofLp j ∂nnvolume := by
      rw [indist_iff_forall_ae_eq ((ae_continuous_euclidean_iff.mp hZ_cont) j) hrhs_cont]
      intro t
      filter_upwards [hX_eq j t, hx_eq j t, hZ_zero, hX_bint j, hx_bint j]
        with ω hXt hxt hZ0 hbX hbx
      have hZ0j : (Z 0 ω).ofLp j = 0 := by rw [hZ0]; simp
      have hsub_int : (∫ r in Set.Iic t, (aZ r ω).ofLp j ∂nnvolume) =
          (∫ r in Set.Ioc 0 t, (b r (X r ω)).ofLp j ∂nnvolume) -
            ∫ r in Set.Ioc 0 t, (b r (x r ω)).ofLp j ∂nnvolume := by
        rw [nnvolume_restrict_Iic_eq_IocD t]
        exact integral_sub (hbX t) (hbx t)
      have hZtj : (Z t ω).ofLp j = (X t ω).ofLp j - (x t ω).ofLp j := rfl
      rw [hZtj, hXt, hxt, hZ0j, zero_add, hsub_int, multiLocalItoIntegral_apply]
      have hsum : (∑ k : ι, (hWc k).localItoIntegral (fun r ω' ↦ (σZ k r ω').ofLp j) t ω) =
          ∑ k : ι, (hWc k).localItoIntegral (fun r ω' ↦ ε * (σ k r (X r ω')).ofLp j) t ω := rfl
      rw [hsum]
      ring
    exact hind.mono fun ω hω t _ ↦ hω t
  let F : EuclideanSpace ℝ n → ℝ := fun z ↦ ‖z‖ ^ 2
  have hito := hW.ito_formula_contDiff_vector_predictable hW_cont contDiff_norm_sq
    hZ_pred hZ_cont hσZ_loc haZ_int hZ_semimart
  let η (k : ι) (r : ℝ≥0) (ω : Ω) : ℝ := fderiv ℝ F (Z r ω) (σZ k r ω)
  let driftZ (r : ℝ≥0) (ω : Ω) : ℝ :=
    fderiv ℝ F (Z r ω) (aZ r ω) +
      (1 / 2) * ∑ k : ι, fderiv ℝ (fderiv ℝ F) (Z r ω) (σZ k r ω) (σZ k r ω)
  have hdriftZ_eval (r : ℝ≥0) (ω : Ω) :
      driftZ r ω = 2 * ⟪Z r ω, aZ r ω⟫_ℝ + ε ^ 2 * diffusionNormSq σ r (X r ω) := by
    dsimp only [driftZ, F]
    rw [fderiv_norm_sq, diffusionNormSq_apply]
    congr 1
    have hsum : (∑ k : ι, fderiv ℝ (fderiv ℝ (fun y : EuclideanSpace ℝ n ↦ ‖y‖ ^ 2))
        (Z r ω) (σZ k r ω) (σZ k r ω)) =
        ∑ k : ι, 2 * (ε ^ 2 * ‖σ k r (X r ω)‖ ^ 2) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [fderiv_fderiv_norm_sq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [hsum, ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  have hdriftZ_int : ∀ᵐ ω ∂P, IntegrableOn (fun r ↦ driftZ r ω) (Set.Iic T) nnvolume := by
    filter_upwards [hZ_cont, ae_all_iff.mpr haZ_int,
      ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun j ↦ (hσZ_loc k j).ae_memLp]
      with ω hcZ haω hσlp
    exact integrableOn_vector_ito_drift contDiff_norm_sq hcZ haω fun k j ↦ by
      simpa only [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def] using hσlp k j T
  -- Step 2: product integrability of 1 + ‖X r ω‖² on (timeMeasure T).prod P
  have hX_mom (r : ℝ≥0) (hr : r ≤ T) :=
    one_add_integral_norm_sq_local_le hW hW_cont hε_sq2 hb_meas hσ_meas hdiss hloc hx₀_lp hX hr
  have hX_prod_int : Integrable (fun p : ℝ≥0 × Ω ↦ 1 + ‖X p.1 p.2‖ ^ 2)
      ((timeMeasure T).prod P) := by
    have hasm : AEStronglyMeasurable (fun p : ℝ≥0 × Ω ↦ 1 + ‖X p.1 p.2‖ ^ 2)
        ((timeMeasure T).prod P) :=
      (continuous_const.add (continuous_norm.pow 2)).comp_aestronglyMeasurable
        (hX_pred.mono ℱ.predictable_le_prod).aestronglyMeasurable
    refine ⟨hasm, (hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ by positivity)).mpr ?_⟩
    have hmeas_ofReal : AEMeasurable (fun p : ℝ≥0 × Ω ↦ ENNReal.ofReal (1 + ‖X p.1 p.2‖ ^ 2))
        ((timeMeasure T).prod P) :=
      ENNReal.measurable_ofReal.comp_aemeasurable hasm.aemeasurable
    rw [lintegral_prod _ hmeas_ofReal]
    let B_X : ℝ := (1 + ∫ ω, ‖x₀ ω‖ ^ 2 ∂P) * Real.exp ((2 * K_T ^ 2 + K_T ^ 2) * (T : ℝ))
    have hE_nn : 0 ≤ ∫ ω, ‖x₀ ω‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    have hBX_nn : 0 ≤ B_X := mul_nonneg (by linarith) (Real.exp_pos _).le
    have hsec : ∀ᵐ r ∂(timeMeasure T),
        ∫⁻ ω, ENNReal.ofReal (1 + ‖X r ω‖ ^ 2) ∂P ≤ ENNReal.ofReal B_X := by
      rw [timeMeasure_eq_nnvolume_restrict]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      have hmr := hX_mom r hr.2
      have h1X_int : Integrable (fun ω ↦ 1 + ‖X r ω‖ ^ 2) P :=
        (integrable_const (1 : ℝ)).add hmr.1
      rw [← ofReal_integral_eq_lintegral_ofReal h1X_int (.of_forall fun _ ↦ by positivity),
        integral_add (integrable_const (1 : ℝ)) hmr.1, integral_const, probReal_univ, one_smul]
      refine ENNReal.ofReal_le_ofReal (hmr.2.trans ?_)
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by linarith)
      have h1 : (2 * K_T ^ 2 + ε ^ 2 * K_T ^ 2) * (r : ℝ) ≤
          (2 * K_T ^ 2 + K_T ^ 2) * (r : ℝ) :=
        mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg K_T]) r.coe_nonneg
      have h2 : (2 * K_T ^ 2 + K_T ^ 2) * (r : ℝ) ≤ (2 * K_T ^ 2 + K_T ^ 2) * (T : ℝ) :=
        mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hr.2) (by positivity)
      exact h1.trans h2
    calc ∫⁻ r, (∫⁻ ω, ENNReal.ofReal (1 + ‖X r ω‖ ^ 2) ∂P) ∂(timeMeasure T)
        ≤ ∫⁻ _r, ENNReal.ofReal B_X ∂(timeMeasure T) := lintegral_mono_ae hsec
      _ = ENNReal.ofReal B_X * (timeMeasure T) Set.univ := lintegral_const _
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  -- Step 3: construct common localizing sequence τ m for ‖Z‖ and every martingale integrand η k
  have hη_loc (k : ι) : LocallyBrownianIntegrable ℱ P (η k) := by
    have hZ_ad : Adapted ℱ Z := fun t ↦ (hZ_pred.stronglyAdapted t).measurable
    have hpred_η : IsStronglyPredictable ℱ (η k) := by
      have heq : η k = fun r ω ↦ ∑ j : n, 2 * (Z r ω).ofLp j * (σZ k r ω).ofLp j := by
        ext r ω
        dsimp only [η, F]
        rw [fderiv_norm_sq, PiLp.inner_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [RCLike.inner_apply, conj_trivial]
        ring
      rw [heq]
      let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
      refine Finset.stronglyMeasurable_fun_sum Finset.univ fun j _ ↦ ?_
      exact (stronglyMeasurable_const.mul ((isStronglyPredictable_euclidean_iff.mp hZ_pred) j)).mul
        (hσZ_loc k j).isStronglyPredictable
    have hbase := locallyBrownianIntegrable_fderiv_comp contDiff_norm_sq hZ_ad hZ_cont
      (fun j ↦ hσZ_loc k j)
    refine ⟨hpred_η, ?_⟩
    filter_upwards [hZ_cont, hbase.ae_memLp] with ω hcZ hlp S
    have hcongr : (fun r ↦ η k r ω) =
        fun r ↦ fderiv ℝ F (predictableLeftSample Z r ω) (σZ k r ω) := by
      ext r; dsimp only [η, F]; rw [predictableLeftSample_eq_of_continuous hcZ r]
    rw [hcongr]
    exact hlp S
  have hZnorm_loc : LocallyBrownianIntegrable ℱ P (fun r ω ↦ ‖Z r ω‖) := by
    have hpred : IsStronglyPredictable ℱ (fun r ω ↦ ‖Z r ω‖) := by
      let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
      exact hZ_pred.norm
    refine ⟨hpred, ?_⟩
    filter_upwards [hZ_cont] with ω hcZ S
    have hfin : IsFiniteMeasure ((volume.restrict (Set.Ioc 0 (S : ℝ))).comap ((↑) : ℝ≥0 → ℝ)) := by
      rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]; infer_instance
    obtain ⟨C, hC⟩ :=
      (isCompact_Icc (a := (0 : ℝ≥0)) (b := S)).exists_bound_of_continuousOn hcZ.norm.continuousOn
    refine MemLp.of_bound hcZ.norm.aestronglyMeasurable C ?_
    rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact hC r ⟨zero_le, hr.2⟩
  obtain ⟨τZ, hτZ_loc, -, -, hτZ_bi⟩ := hZnorm_loc.exists_isLocalizingSequence_brownianIntegrable
  have hτk_ex (k : ι) := (hη_loc k).exists_isLocalizingSequence_brownianIntegrable
  choose τk hτk_loc _ _ hτk_bi using hτk_ex
  obtain ⟨τ, hτ_loc, hτ_le_Z, hτ_le_k⟩ :=
    exists_common_localizingSequence hτZ_loc Finset.univ fun k _ ↦ hτk_loc k
  -- Step 4: for each m, prove g_m(s) ≤ ε² * zerothOrderDissipativeBound via Grönwall
  let B : ℝ := ε ^ 2 * zerothOrderDissipativeBound C_diff K_T (∫ ω, ‖x₀ ω‖ ^ 2 ∂P) s
  have hE_nn : 0 ≤ ∫ ω, ‖x₀ ω‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have hB_nn : 0 ≤ B :=
    mul_nonneg (sq_nonneg ε) (zerothOrderDissipativeBound_nonneg hE_nn s)
  have hstop_bound (m : ℕ) :
      Integrable (fun ω ↦ ‖stoppedProcess Z (τ m) s ω‖ ^ 2) P ∧
        ∫ ω, ‖stoppedProcess Z (τ m) s ω‖ ^ 2 ∂P ≤ B := by
    have hτm : IsStoppingTime ℱ (τ m) := hτ_loc.isStoppingTime m
    have hZ_cut_bi : BrownianIntegrable ℱ P
        (fun r ω ↦ if (r : WithTop ℝ≥0) ≤ τ m ω then ‖Z r ω‖ else 0) :=
      brownianIntegrable_ite_le_of_le hZnorm_loc hτm (hτ_le_Z m) (hτZ_bi m)
    have hη_cut_bi (k : ι) : BrownianIntegrable ℱ P
        (fun r ω ↦ if (r : WithTop ℝ≥0) ≤ τ m ω then η k r ω else 0) :=
      brownianIntegrable_ite_le_of_le (hη_loc k) hτm
        (hτ_le_k k (Finset.mem_univ k) m) (hτk_bi k m)
    let M_m (u : ℝ≥0) (ω : Ω) : ℝ :=
      ∑ k : ι, (hWc k).itoIntegral
        (fun r ω' ↦ if (r : WithTop ℝ≥0) ≤ τ m ω' then η k r ω' else 0) u ω
    have hM_int (u : ℝ≥0) : Integrable (M_m u) P :=
      integrable_finsetSum Finset.univ fun k _ ↦
        ((hWc k).memLp_itoIntegral (hW_cont k) (hη_cut_bi k) u).integrable one_le_two
    have hM_exp (u : ℝ≥0) : ∫ ω, M_m u ω ∂P = 0 := by
      dsimp only [M_m]
      rw [integral_finsetSum Finset.univ fun k _ ↦
        ((hWc k).memLp_itoIntegral (hW_cont k) (hη_cut_bi k) u).integrable one_le_two]
      exact Finset.sum_eq_zero fun k _ ↦
        (hWc k).integral_itoIntegral_eq_zero (hW_cont k) (hη_cut_bi k) u
    have hM_indist : ∀ᵐ ω ∂P, ∀ u : ℝ≥0,
        multiLocalItoIntegral hW η ((min (u : WithTop ℝ≥0) (τ m ω)).untopA) ω = M_m u ω := by
      have hk_eq (k : ι) :=
        (hWc k).stoppedProcess_localItoIntegral_eq_itoIntegral_indist (hW_cont k) (hη_loc k)
          hτm (hη_cut_bi k)
      filter_upwards [ae_all_iff.mpr hk_eq] with ω hω u
      simp only [multiLocalItoIntegral_apply, M_m]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have h := hω k u
      simpa only [stoppedProcess, stoppedValue] using h
    -- Product integrability of the cut norm squared on (timeMeasure s).prod P
    have hZ_cut_sq_prod : Integrable
        (fun p : ℝ≥0 × Ω ↦ if (p.1 : WithTop ℝ≥0) ≤ τ m p.2 then ‖Z p.1 p.2‖ ^ 2 else 0)
        ((timeMeasure s).prod P) := by
      have hsq := (hZ_cut_bi.memLp_timeMeasure s).integrable_sq
      refine hsq.congr (.of_forall fun p ↦ ?_)
      dsimp only [Function.uncurry]
      split_ifs <;> simp
    have hX_prod_s : Integrable (fun p : ℝ≥0 × Ω ↦ 1 + ‖X p.1 p.2‖ ^ 2)
        ((timeMeasure s).prod P) :=
      hX_prod_int.mono_measure (Measure.prod_mono
        (by rw [timeMeasure_eq_nnvolume_restrict, timeMeasure_eq_nnvolume_restrict]
            exact Measure.restrict_mono (Set.Ioc_subset_Ioc_right hs) le_rfl) le_rfl)
    -- Joint measurability of stoppedProcess Z (τ m)
    have hstop_sm :
        StronglyMeasurable (fun p : ℝ≥0 × Ω ↦ ‖stoppedProcess Z (τ m) p.1 p.2‖ ^ 2) := by
      have hmap : Measurable (fun p : ℝ≥0 × Ω ↦
          ((min (p.1 : WithTop ℝ≥0) (τ m p.2)).untopA, p.2)) :=
        (WithTop.measurable_untopA.comp
          ((WithTop.continuous_coe.measurable.comp measurable_fst).min
            (hτm.measurable'.comp measurable_snd))).prodMk measurable_snd
      have hcomp : StronglyMeasurable (fun p : ℝ≥0 × Ω ↦ stoppedProcess Z (τ m) p.1 p.2) :=
        (hZ_pred.mono ℱ.predictable_le_prod).comp_measurable hmap
      exact hcomp.norm.pow 2
    -- Pathwise inequality for ‖stoppedProcess Z (τ m) u ω‖² at every u ≤ s
    have hpath_le : ∀ᵐ ω ∂P, ∀ u ≤ s,
        ‖stoppedProcess Z (τ m) u ω‖ ^ 2 ≤
          M_m u ω +
            2 * C_diff * (∫ r in Set.Ioc 0 u,
              (if (r : WithTop ℝ≥0) ≤ τ m ω then ‖Z r ω‖ ^ 2 else 0) ∂nnvolume) +
            ε ^ 2 * K_T ^ 2 * (∫ r in Set.Ioc 0 u, (1 + ‖X r ω‖ ^ 2) ∂nnvolume) := by
      have hZcut_ae : ∀ᵐ ω ∂P, IntegrableOn
          (fun r : ℝ≥0 ↦ if (r : WithTop ℝ≥0) ≤ τ m ω then ‖Z r ω‖ ^ 2 else 0)
          (Set.Ioc 0 s) nnvolume := by
        filter_upwards [hZ_cut_sq_prod.prod_left_ae] with ω hω
        rwa [IntegrableOn, ← timeMeasure_eq_nnvolume_restrict]
      have hX_ae : ∀ᵐ ω ∂P, IntegrableOn (fun r ↦ 1 + ‖X r ω‖ ^ 2) (Set.Ioc 0 s) nnvolume := by
        filter_upwards [hX_prod_s.prod_left_ae] with ω hω
        rwa [IntegrableOn, ← timeMeasure_eq_nnvolume_restrict]
      filter_upwards [hito, hZ_zero, hM_indist, hdriftZ_int, hdiff, hZcut_ae, hX_ae]
        with ω hitoω hZ0 hMω hdr_int hdiffω hZc_int hX_int u hu
      let u' : ℝ≥0 := (min (u : WithTop ℝ≥0) (τ m ω)).untopA
      have hu'_le_u : u' ≤ u := untopA_min_le_left u (τ m ω)
      have hu'_le_T : u' ≤ T := hu'_le_u.trans (hu.trans hs)
      have hu'_le_τ : (u' : WithTop ℝ≥0) ≤ τ m ω := coe_untopA_min_le_right u (τ m ω)
      have hZ0_sq : ‖Z 0 ω‖ ^ 2 = 0 := by rw [hZ0]; simp
      have hEq : ‖Z u' ω‖ ^ 2 - ‖Z 0 ω‖ ^ 2 =
          multiLocalItoIntegral hW η u' ω + ∫ r in Set.Iic u', driftZ r ω ∂nnvolume :=
        hitoω u' hu'_le_T
      rw [hZ0_sq, sub_zero, hMω u, nnvolume_restrict_Iic_eq_IocD u'] at hEq
      have hdr_int' : IntegrableOn (fun r ↦ driftZ r ω) (Set.Ioc 0 u') nnvolume :=
        hdr_int.mono_set (Set.Ioc_subset_Iic_self.trans (Set.Iic_subset_Iic.mpr hu'_le_T))
      have hZc_u : IntegrableOn
          (fun r : ℝ≥0 ↦ if (r : WithTop ℝ≥0) ≤ τ m ω then ‖Z r ω‖ ^ 2 else 0)
          (Set.Ioc 0 u) nnvolume := hZc_int.mono_set (Set.Ioc_subset_Ioc_right hu)
      have hX_u : IntegrableOn (fun r ↦ 1 + ‖X r ω‖ ^ 2) (Set.Ioc 0 u) nnvolume :=
        hX_int.mono_set (Set.Ioc_subset_Ioc_right hu)
      have hRHS_u : IntegrableOn (fun r : ℝ≥0 ↦
          2 * C_diff * (if (r : WithTop ℝ≥0) ≤ τ m ω then ‖Z r ω‖ ^ 2 else 0) +
            ε ^ 2 * K_T ^ 2 * (1 + ‖X r ω‖ ^ 2)) (Set.Ioc 0 u) nnvolume :=
        (hZc_u.const_mul _).add (hX_u.const_mul _)
      have hint_le1 : (∫ r in Set.Ioc 0 u', driftZ r ω ∂nnvolume) ≤
          ∫ r in Set.Ioc 0 u',
            (2 * C_diff * (if (r : WithTop ℝ≥0) ≤ τ m ω then ‖Z r ω‖ ^ 2 else 0) +
              ε ^ 2 * K_T ^ 2 * (1 + ‖X r ω‖ ^ 2)) ∂nnvolume := by
        refine setIntegral_mono_on hdr_int'
          (hRHS_u.mono_set (Set.Ioc_subset_Ioc_right hu'_le_u)) measurableSet_Ioc fun r hr ↦ ?_
        have hrT : r ≤ T := hr.2.trans hu'_le_T
        have hrτ : (r : WithTop ℝ≥0) ≤ τ m ω := (WithTop.coe_le_coe.mpr hr.2).trans hu'_le_τ
        rw [hdriftZ_eval r ω, ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hrτ)]
        have h1 := hdiffω r hrT
        have h2 := hσ_lin r hrT (X r ω)
        have h3 : ε ^ 2 * diffusionNormSq σ r (X r ω) ≤
            ε ^ 2 * (K_T ^ 2 * (1 + ‖X r ω‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left h2 (sq_nonneg ε)
        linarith
      have hint_le2 :
          (∫ r in Set.Ioc 0 u',
            (2 * C_diff * (if (r : WithTop ℝ≥0) ≤ τ m ω then ‖Z r ω‖ ^ 2 else 0) +
              ε ^ 2 * K_T ^ 2 * (1 + ‖X r ω‖ ^ 2)) ∂nnvolume) ≤
          ∫ r in Set.Ioc 0 u,
            (2 * C_diff * (if (r : WithTop ℝ≥0) ≤ τ m ω then ‖Z r ω‖ ^ 2 else 0) +
              ε ^ 2 * K_T ^ 2 * (1 + ‖X r ω‖ ^ 2)) ∂nnvolume := by
        refine setIntegral_mono_set hRHS_u (.of_forall fun r ↦ ?_)
          (.of_forall (Set.Ioc_subset_Ioc_right hu'_le_u))
        have hif_nn : 0 ≤ if (r : WithTop ℝ≥0) ≤ τ m ω then ‖Z r ω‖ ^ 2 else 0 := by
          split_ifs <;> positivity
        exact add_nonneg (mul_nonneg (by linarith) hif_nn) (by positivity)
      have hsplit :
          (∫ r in Set.Ioc 0 u,
            (2 * C_diff * (if (r : WithTop ℝ≥0) ≤ τ m ω then ‖Z r ω‖ ^ 2 else 0) +
              ε ^ 2 * K_T ^ 2 * (1 + ‖X r ω‖ ^ 2)) ∂nnvolume) =
          2 * C_diff * (∫ r in Set.Ioc 0 u,
            (if (r : WithTop ℝ≥0) ≤ τ m ω then ‖Z r ω‖ ^ 2 else 0) ∂nnvolume) +
          ε ^ 2 * K_T ^ 2 * (∫ r in Set.Ioc 0 u, (1 + ‖X r ω‖ ^ 2) ∂nnvolume) := by
        rw [integral_add (hZc_u.const_mul _) (hX_u.const_mul _),
          integral_const_mul, integral_const_mul]
      change ‖Z u' ω‖ ^ 2 ≤ _
      linarith [hEq, hint_le1, hint_le2, hsplit]
    -- Integrability of ‖stoppedProcess Z (τ m) u ·‖² and Grönwall inequality for g_m(u)
    let g_m (u : ℝ≥0) : ℝ := ∫ ω, ‖stoppedProcess Z (τ m) u ω‖ ^ 2 ∂P
    have hstop_u_int (u : ℝ≥0) (hu : u ≤ s) :
        Integrable (fun ω ↦ ‖stoppedProcess Z (τ m) u ω‖ ^ 2) P := by
      have hZ_u : Integrable
          (fun p : ℝ≥0 × Ω ↦ if (p.1 : WithTop ℝ≥0) ≤ τ m p.2 then ‖Z p.1 p.2‖ ^ 2 else 0)
          ((timeMeasure u).prod P) :=
        hZ_cut_sq_prod.mono_measure (Measure.prod_mono
          (by rw [timeMeasure_eq_nnvolume_restrict, timeMeasure_eq_nnvolume_restrict]
              exact Measure.restrict_mono (Set.Ioc_subset_Ioc_right hu) le_rfl) le_rfl)
      have hX_u : Integrable (fun p : ℝ≥0 × Ω ↦ 1 + ‖X p.1 p.2‖ ^ 2) ((timeMeasure u).prod P) :=
        hX_prod_s.mono_measure (Measure.prod_mono
          (by rw [timeMeasure_eq_nnvolume_restrict, timeMeasure_eq_nnvolume_restrict]
              exact Measure.restrict_mono (Set.Ioc_subset_Ioc_right hu) le_rfl) le_rfl)
      have hT1 : Integrable (fun ω ↦
          ∫ r in Set.Ioc 0 u,
            (if (r : WithTop ℝ≥0) ≤ τ m ω then ‖Z r ω‖ ^ 2 else 0) ∂nnvolume) P := by
        simpa only [timeMeasure_eq_nnvolume_restrict] using hZ_u.integral_prod_right
      have hT2 : Integrable (fun ω ↦ ∫ r in Set.Ioc 0 u, (1 + ‖X r ω‖ ^ 2) ∂nnvolume) P := by
        simpa only [timeMeasure_eq_nnvolume_restrict] using hX_u.integral_prod_right
      have hR_int : Integrable (fun ω ↦ M_m u ω +
          2 * C_diff * (∫ r in Set.Ioc 0 u,
            (if (r : WithTop ℝ≥0) ≤ τ m ω then ‖Z r ω‖ ^ 2 else 0) ∂nnvolume) +
          ε ^ 2 * K_T ^ 2 * (∫ r in Set.Ioc 0 u, (1 + ‖X r ω‖ ^ 2) ∂nnvolume)) P :=
        ((hM_int u).add (hT1.const_mul _)).add (hT2.const_mul _)
      have hasm_u : AEStronglyMeasurable (fun ω ↦ ‖stoppedProcess Z (τ m) u ω‖ ^ 2) P :=
        (hstop_sm.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      refine hR_int.mono' hasm_u ?_
      filter_upwards [hpath_le] with ω hω
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hω u hu
    -- First bound g_m(u) by a uniform finite constant B_m to deduce IntegrableOn g_m (Ioc 0 s)
    let C_s : ℝ := ε ^ 2 * K_T ^ 2 * (1 + ∫ ω, ‖x₀ ω‖ ^ 2 ∂P) *
      ∫ r in Set.Ioc 0 s, Real.exp ((2 * K_T ^ 2 + K_T ^ 2) * (r : ℝ)) ∂nnvolume
    have hX_int_bound (u : ℝ≥0) (hu : u ≤ s) :
        ε ^ 2 * K_T ^ 2 * (∫ ω, (∫ r in Set.Ioc 0 u, (1 + ‖X r ω‖ ^ 2) ∂nnvolume) ∂P) ≤ C_s := by
      have hX_u : Integrable (fun p : ℝ≥0 × Ω ↦ 1 + ‖X p.1 p.2‖ ^ 2) ((timeMeasure u).prod P) :=
        hX_prod_s.mono_measure (Measure.prod_mono
          (by rw [timeMeasure_eq_nnvolume_restrict, timeMeasure_eq_nnvolume_restrict]
              exact Measure.restrict_mono (Set.Ioc_subset_Ioc_right hu) le_rfl) le_rfl)
      have hfub : (∫ ω, (∫ r in Set.Ioc 0 u, (1 + ‖X r ω‖ ^ 2) ∂nnvolume) ∂P) =
          ∫ r in Set.Ioc 0 u, (∫ ω, (1 + ‖X r ω‖ ^ 2) ∂P) ∂nnvolume := by
        simp_rw [← timeMeasure_eq_nnvolume_restrict]
        exact (integral_integral_swap hX_u).symm
      rw [hfub]
      have hL_int : IntegrableOn (fun r ↦ ∫ ω, (1 + ‖X r ω‖ ^ 2) ∂P) (Set.Ioc 0 u) nnvolume := by
        rw [IntegrableOn, ← timeMeasure_eq_nnvolume_restrict]
        exact hX_u.integral_prod_left
      have hR_int : IntegrableOn (fun r : ℝ≥0 ↦
          (1 + ∫ ω, ‖x₀ ω‖ ^ 2 ∂P) * Real.exp ((2 * K_T ^ 2 + K_T ^ 2) * (r : ℝ)))
          (Set.Ioc 0 s) nnvolume :=
        (integrableOn_exp_mul_Ioc (2 * K_T ^ 2 + K_T ^ 2) s).const_mul _
      have h1 : (∫ r in Set.Ioc 0 u, (∫ ω, (1 + ‖X r ω‖ ^ 2) ∂P) ∂nnvolume) ≤
          ∫ r in Set.Ioc 0 u,
            ((1 + ∫ ω, ‖x₀ ω‖ ^ 2 ∂P) * Real.exp ((2 * K_T ^ 2 + K_T ^ 2) * (r : ℝ)))
            ∂nnvolume := by
        refine setIntegral_mono_on hL_int (hR_int.mono_set (Set.Ioc_subset_Ioc_right hu))
          measurableSet_Ioc fun r hr ↦ ?_
        have hmr := hX_mom r (hr.2.trans (hu.trans hs))
        rw [integral_add (integrable_const (1 : ℝ)) hmr.1, integral_const, probReal_univ, one_smul]
        refine hmr.2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by linarith))
        exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg K_T]) r.coe_nonneg
      have h2 : (∫ r in Set.Ioc 0 u,
            ((1 + ∫ ω, ‖x₀ ω‖ ^ 2 ∂P) * Real.exp ((2 * K_T ^ 2 + K_T ^ 2) * (r : ℝ))) ∂nnvolume) ≤
          ∫ r in Set.Ioc 0 s,
            ((1 + ∫ ω, ‖x₀ ω‖ ^ 2 ∂P) * Real.exp ((2 * K_T ^ 2 + K_T ^ 2) * (r : ℝ))) ∂nnvolume :=
        setIntegral_mono_set hR_int
          (.of_forall fun _ ↦ mul_nonneg (by linarith) (Real.exp_pos _).le)
          (.of_forall (Set.Ioc_subset_Ioc_right hu))
      have h3 : (∫ r in Set.Ioc 0 s,
            ((1 + ∫ ω, ‖x₀ ω‖ ^ 2 ∂P) * Real.exp ((2 * K_T ^ 2 + K_T ^ 2) * (r : ℝ))) ∂nnvolume) =
          (1 + ∫ ω, ‖x₀ ω‖ ^ 2 ∂P) *
            ∫ r in Set.Ioc 0 s, Real.exp ((2 * K_T ^ 2 + K_T ^ 2) * (r : ℝ)) ∂nnvolume :=
        integral_const_mul _ _
      calc ε ^ 2 * K_T ^ 2 * (∫ r in Set.Ioc 0 u, (∫ ω, (1 + ‖X r ω‖ ^ 2) ∂P) ∂nnvolume)
          ≤ ε ^ 2 * K_T ^ 2 * ((1 + ∫ ω, ‖x₀ ω‖ ^ 2 ∂P) *
              ∫ r in Set.Ioc 0 s, Real.exp ((2 * K_T ^ 2 + K_T ^ 2) * (r : ℝ)) ∂nnvolume) :=
            mul_le_mul_of_nonneg_left ((h1.trans h2).trans_eq h3) (by positivity)
        _ = C_s := by dsimp only [C_s]; ring
    have hg_raw (u : ℝ≥0) (hu : u ≤ s) :
        g_m u ≤ C_s + 2 * C_diff *
          ∫ r in Set.Ioc 0 u,
            (∫ ω, (if (r : WithTop ℝ≥0) ≤ τ m ω then ‖Z r ω‖ ^ 2 else 0) ∂P) ∂nnvolume := by
      have hZ_u : Integrable
          (fun p : ℝ≥0 × Ω ↦ if (p.1 : WithTop ℝ≥0) ≤ τ m p.2 then ‖Z p.1 p.2‖ ^ 2 else 0)
          ((timeMeasure u).prod P) :=
        hZ_cut_sq_prod.mono_measure (Measure.prod_mono
          (by rw [timeMeasure_eq_nnvolume_restrict, timeMeasure_eq_nnvolume_restrict]
              exact Measure.restrict_mono (Set.Ioc_subset_Ioc_right hu) le_rfl) le_rfl)
      have hX_u : Integrable (fun p : ℝ≥0 × Ω ↦ 1 + ‖X p.1 p.2‖ ^ 2) ((timeMeasure u).prod P) :=
        hX_prod_s.mono_measure (Measure.prod_mono
          (by rw [timeMeasure_eq_nnvolume_restrict, timeMeasure_eq_nnvolume_restrict]
              exact Measure.restrict_mono (Set.Ioc_subset_Ioc_right hu) le_rfl) le_rfl)
      have hT1 : Integrable (fun ω ↦
          ∫ r in Set.Ioc 0 u,
            (if (r : WithTop ℝ≥0) ≤ τ m ω then ‖Z r ω‖ ^ 2 else 0) ∂nnvolume) P := by
        simpa only [timeMeasure_eq_nnvolume_restrict] using hZ_u.integral_prod_right
      have hT2 : Integrable (fun ω ↦ ∫ r in Set.Ioc 0 u, (1 + ‖X r ω‖ ^ 2) ∂nnvolume) P := by
        simpa only [timeMeasure_eq_nnvolume_restrict] using hX_u.integral_prod_right
      have hM_T1 : Integrable (fun ω ↦ M_m u ω +
          2 * C_diff * (∫ r in Set.Ioc 0 u,
            (if (r : WithTop ℝ≥0) ≤ τ m ω then ‖Z r ω‖ ^ 2 else 0) ∂nnvolume)) P :=
        (hM_int u).add (hT1.const_mul _)
      have hmono := integral_mono_ae (hstop_u_int u hu)
        (hM_T1.add (hT2.const_mul _))
        (hpath_le.mono fun _ hω ↦ hω u hu)
      simp only [Pi.add_apply] at hmono
      rw [integral_add hM_T1 (hT2.const_mul _), integral_add (hM_int u) (hT1.const_mul _),
        hM_exp u, zero_add, integral_const_mul, integral_const_mul] at hmono
      have hfubZ : (∫ ω, (∫ r in Set.Ioc 0 u,
            (if (r : WithTop ℝ≥0) ≤ τ m ω then ‖Z r ω‖ ^ 2 else 0) ∂nnvolume) ∂P) =
          ∫ r in Set.Ioc 0 u,
            (∫ ω, (if (r : WithTop ℝ≥0) ≤ τ m ω then ‖Z r ω‖ ^ 2 else 0) ∂P) ∂nnvolume := by
        simp_rw [← timeMeasure_eq_nnvolume_restrict]
        exact (integral_integral_swap hZ_u).symm
      rw [hfubZ] at hmono
      linarith [hX_int_bound u hu]
    -- Deduce IntegrableOn g_m (Ioc 0 s) nnvolume via Tonelli
    have hg_int : IntegrableOn g_m (Set.Ioc 0 s) nnvolume := by
      let B_m : ℝ := C_s + 2 * C_diff *
        ∫ r in Set.Ioc 0 s,
          (∫ ω, (if (r : WithTop ℝ≥0) ≤ τ m ω then ‖Z r ω‖ ^ 2 else 0) ∂P) ∂nnvolume
      have hZ_left : IntegrableOn
          (fun r : ℝ≥0 ↦ ∫ ω, (if (r : WithTop ℝ≥0) ≤ τ m ω then ‖Z r ω‖ ^ 2 else 0) ∂P)
          (Set.Ioc 0 s) nnvolume := by
        rw [IntegrableOn, ← timeMeasure_eq_nnvolume_restrict]
        exact hZ_cut_sq_prod.integral_prod_left
      have hstop_prod : Integrable (fun p : ℝ≥0 × Ω ↦ ‖stoppedProcess Z (τ m) p.1 p.2‖ ^ 2)
          ((timeMeasure s).prod P) := by
        refine ⟨hstop_sm.aestronglyMeasurable,
          (hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ sq_nonneg _)).mpr ?_⟩
        have hmeas_ofReal2 : AEMeasurable
            (fun p : ℝ≥0 × Ω ↦ ENNReal.ofReal (‖stoppedProcess Z (τ m) p.1 p.2‖ ^ 2))
            ((timeMeasure s).prod P) :=
          ENNReal.measurable_ofReal.comp_aemeasurable hstop_sm.aestronglyMeasurable.aemeasurable
        rw [lintegral_prod _ hmeas_ofReal2]
        have hsec : ∀ᵐ u ∂(timeMeasure s),
            ∫⁻ ω, ENNReal.ofReal (‖stoppedProcess Z (τ m) u ω‖ ^ 2) ∂P ≤ ENNReal.ofReal B_m := by
          rw [timeMeasure_eq_nnvolume_restrict]
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
          rw [← ofReal_integral_eq_lintegral_ofReal (hstop_u_int u hu.2)
            (.of_forall fun _ ↦ sq_nonneg _)]
          refine ENNReal.ofReal_le_ofReal ((hg_raw u hu.2).trans ?_)
          have hsub :
              (∫ r in Set.Ioc 0 u,
                (∫ ω, (if (r : WithTop ℝ≥0) ≤ τ m ω then ‖Z r ω‖ ^ 2 else 0) ∂P) ∂nnvolume) ≤
              ∫ r in Set.Ioc 0 s,
                (∫ ω, (if (r : WithTop ℝ≥0) ≤ τ m ω then ‖Z r ω‖ ^ 2 else 0) ∂P) ∂nnvolume :=
            setIntegral_mono_set hZ_left
              (.of_forall fun r ↦ integral_nonneg fun ω ↦ by split_ifs <;> positivity)
              (.of_forall (Set.Ioc_subset_Ioc_right hu.2))
          dsimp only [B_m]
          linarith [mul_le_mul_of_nonneg_left hsub (by linarith : 0 ≤ 2 * C_diff)]
        calc ∫⁻ u, (∫⁻ ω, ENNReal.ofReal (‖stoppedProcess Z (τ m) u ω‖ ^ 2) ∂P) ∂(timeMeasure s)
            ≤ ∫⁻ _u, ENNReal.ofReal B_m ∂(timeMeasure s) := lintegral_mono_ae hsec
          _ = ENNReal.ofReal B_m * (timeMeasure s) Set.univ := lintegral_const _
          _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
      rw [IntegrableOn, ← timeMeasure_eq_nnvolume_restrict]
      exact hstop_prod.integral_prod_left
    -- Apply Grönwall on [0, s]
    have hg_gron_hyp : ∀ u ≤ s,
        g_m u ≤ C_s + (2 * C_diff) * ∫ r in Set.Ioc 0 u, g_m r ∂nnvolume := by
      intro u hu
      have hZ_u : Integrable
          (fun p : ℝ≥0 × Ω ↦ if (p.1 : WithTop ℝ≥0) ≤ τ m p.2 then ‖Z p.1 p.2‖ ^ 2 else 0)
          ((timeMeasure u).prod P) :=
        hZ_cut_sq_prod.mono_measure (Measure.prod_mono
          (by rw [timeMeasure_eq_nnvolume_restrict, timeMeasure_eq_nnvolume_restrict]
              exact Measure.restrict_mono (Set.Ioc_subset_Ioc_right hu) le_rfl) le_rfl)
      have hL_u : IntegrableOn
          (fun r : ℝ≥0 ↦ ∫ ω, (if (r : WithTop ℝ≥0) ≤ τ m ω then ‖Z r ω‖ ^ 2 else 0) ∂P)
          (Set.Ioc 0 u) nnvolume := by
        rw [IntegrableOn, ← timeMeasure_eq_nnvolume_restrict]
        exact hZ_u.integral_prod_left
      have hcut_le_g :
          (∫ r in Set.Ioc 0 u,
            (∫ ω, (if (r : WithTop ℝ≥0) ≤ τ m ω then ‖Z r ω‖ ^ 2 else 0) ∂P) ∂nnvolume) ≤
          ∫ r in Set.Ioc 0 u, g_m r ∂nnvolume := by
        refine integral_mono_ae hL_u (hg_int.mono_set (Set.Ioc_subset_Ioc_right hu)) ?_
        have hae_r : ∀ᵐ r : ℝ≥0 ∂(nnvolume.restrict (Set.Ioc 0 u)),
            Integrable (fun ω ↦ if (r : WithTop ℝ≥0) ≤ τ m ω then ‖Z r ω‖ ^ 2 else 0) P := by
          rw [← timeMeasure_eq_nnvolume_restrict]
          exact hZ_u.prod_right_ae
        filter_upwards [hae_r, ae_restrict_mem measurableSet_Ioc] with r hr_int hr_mem
        refine integral_mono hr_int (hstop_u_int r (hr_mem.2.trans hu)) fun ω ↦ ?_
        split_ifs with hle
        · rw [stoppedProcess_eq_of_le hle]
        · exact sq_nonneg _
      have h1 := hg_raw u hu
      linarith [mul_le_mul_of_nonneg_left hcut_le_g (by linarith : 0 ≤ 2 * C_diff)]
    have hgron := gronwall_lemma_Ioc (by linarith : 0 ≤ 2 * C_diff) hg_int hg_gron_hyp s le_rfl
    refine ⟨hstop_u_int s le_rfl, hgron.trans_eq ?_⟩
    dsimp only [B, C_s]
    rw [zerothOrderDissipativeBound_apply]
    ring
  -- Step 5: pass to the limit m → ∞ via Fatou's lemma
  let f (m : ℕ) (ω : Ω) : ℝ≥0∞ := ENNReal.ofReal (‖stoppedProcess Z (τ m) s ω‖ ^ 2)
  let g (ω : Ω) : ℝ≥0∞ := ENNReal.ofReal (‖Z s ω‖ ^ 2)
  have hf_meas (m : ℕ) : AEMeasurable (f m) P :=
    ENNReal.measurable_ofReal.comp_aemeasurable (hstop_bound m).1.aestronglyMeasurable.aemeasurable
  have hf_lint_le (m : ℕ) : ∫⁻ ω, f m ω ∂P ≤ ENNReal.ofReal B := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hstop_bound m).1 (.of_forall fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hstop_bound m).2
  have hfatou : ∫⁻ ω, g ω ∂P ≤ ENNReal.ofReal B := by
    have hcongr : ∫⁻ ω, g ω ∂P = ∫⁻ ω, liminf (fun m ↦ f m ω) atTop ∂P := by
      refine lintegral_congr_ae ?_
      filter_upwards [hτ_loc.tendsto_top] with ω hω
      have hev : ∀ᶠ m : ℕ in atTop, (s : WithTop ℝ≥0) ≤ τ m ω := by
        filter_upwards [hω.eventually (Ioi_mem_nhds (WithTop.coe_lt_top s))] with m hm
        exact hm.le
      obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp hev
      have htend : Tendsto (fun m ↦ f m ω) atTop (𝓝 (g ω)) :=
        tendsto_atTop_of_eventually_const (i₀ := m₀) fun m hm ↦ by
          dsimp only [f, g]
          rw [stoppedProcess_eq_of_le (hm₀ m hm)]
      exact htend.liminf_eq.symm
    rw [hcongr]
    exact (lintegral_liminf_le' hf_meas).trans
      (liminf_le_of_frequently_le' (Eventually.of_forall hf_lint_le).frequently)
  have hZ_asm : AEStronglyMeasurable (fun ω ↦ ‖Z s ω‖ ^ 2) P :=
    (((hZ_pred.stronglyAdapted s).mono (ℱ.le s)).norm.pow 2).aestronglyMeasurable
  have hZ_int : Integrable (fun ω ↦ ‖Z s ω‖ ^ 2) P :=
    ⟨hZ_asm, (hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ sq_nonneg _)).mpr
      (lt_of_le_of_lt hfatou ENNReal.ofReal_lt_top)⟩
  have hZ_le : ∫ ω, ‖Z s ω‖ ^ 2 ∂P ≤ B := by
    rw [← ofReal_integral_eq_lintegral_ofReal hZ_int (.of_forall fun _ ↦ sq_nonneg _)] at hfatou
    exact (ENNReal.ofReal_le_ofReal_iff hB_nn).mp hfatou
  exact ⟨hZ_int, hZ_le⟩

end UnifiedL2Estimate

/-! ### 5. Theorem 4.3 Sharp Repairs 1A (Bounded / Deterministic $x_0$) and 1B -/

section Theorem43Repairs

variable {Ω n ι : Type*} [Fintype n] [Fintype ι] {mΩ : MeasurableSpace Ω}

/-- **Theorem 4.3 Sharp Repair 1A — almost surely bounded initial condition**
(`\label{Theorem 1.2.2}`, `main.tex`, lines 436–464): under exact paper hypotheses
(`HasDissipativeCoeff`, inhomogeneous `HasDifferenceDissipativeDrift`, linear growth of $\sigma$,
and `HasLocalLipschitzCoeff`) together with $\|x_0(\omega)\| \le R$ almost surely, both conclusions
of Theorem 4.3 hold:
1. There exists a monotone increasing function $a : \mathbb{R}_{\ge 0} \to \mathbb{R}$ (independent
   of $\varepsilon$) such that $\mathbb{E}\|X^\varepsilon(s) - x(s)\|^2 \le \varepsilon^2 a(s)$
   for all $|\varepsilon| \le 1$ and $s \le t$.
2. $\lim_{\varepsilon \to 0} \mathbb{P}(\sup_{0 \le s \le t} \|X^\varepsilon(s) - x(s)\| > \delta)
   = 0$. -/
theorem theorem_zeroth_order_dissipative_bounded_init
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ k : ι, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    (hb_meas : Measurable (Function.uncurry b))
    (hσ_meas : ∀ k : ι, Measurable (Function.uncurry (σ k)))
    (hdiss : ∀ T : ℝ≥0, ∃ K_T : ℝ, HasDissipativeCoeff T K_T b σ)
    (hdiff : ∀ T : ℝ≥0, ∃ K_T : ℝ, HasDifferenceDissipativeDrift T K_T b)
    (hσ_lin : ∀ T : ℝ≥0, ∃ K_T : ℝ, 0 ≤ K_T ∧ ∀ s ≤ T, ∀ z : EuclideanSpace ℝ n,
      diffusionNormSq σ s z ≤ K_T ^ 2 * (1 + ‖z‖ ^ 2))
    (hloc : ∀ T : ℝ≥0, ∀ M : ℝ, 0 ≤ M → ∃ L_MT : ℝ, HasLocalLipschitzCoeff T M L_MT b σ)
    {x₀ : Ω → EuclideanSpace ℝ n} {R : ℝ} (hx₀_bdd : ∀ᵐ ω ∂P, ‖x₀ ω‖ ≤ R)
    {X : ℝ → ℝ≥0 → Ω → EuclideanSpace ℝ n} {x : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hX : ∀ ε : ℝ, |ε| ≤ 1 →
      IsLocalPerturbedSDESolution ℱ W P hW.coord_isFilteredPreBrownianReal b σ ε x₀ (X ε))
    (hx : IsLocalODESolution ℱ P b x₀ x)
    (t : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) :
    (∃ a : ℝ≥0 → ℝ, Monotone a ∧
      ∀ ε : ℝ, |ε| ≤ 1 → ∀ s ≤ t, ∫ ω, ‖X ε s ω - x s ω‖ ^ 2 ∂P ≤ ε ^ 2 * a s) ∧
    Tendsto (fun ε : ℝ ↦
      P.real {ω | δ < sSup ((fun s ↦ ‖X ε s ω - x s ω‖) '' Set.Icc 0 t)}) (𝓝 0) (𝓝 0) := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  obtain ⟨K₁, hK₁⟩ := hdiss t
  obtain ⟨K₂, hK₂⟩ := hdiff t
  obtain ⟨K₃, hK₃_nn, hK₃⟩ := hσ_lin t
  let K_t : ℝ := max (max K₁ K₂) K₃
  have hK₁_le : K₁ ≤ K_t := (le_max_left K₁ K₂).trans (le_max_left _ K₃)
  have hK₂_le : K₂ ≤ K_t := (le_max_right K₁ K₂).trans (le_max_left _ K₃)
  have hK₃_le : K₃ ≤ K_t := le_max_right _ K₃
  have hKt_nn : 0 ≤ K_t := hK₃_nn.trans hK₃_le
  have hdiss_K : HasDissipativeCoeff t K_t b σ := by
    rw [hasDissipativeCoeff_iff] at hK₁ ⊢
    refine ⟨hKt_nn, fun s hs z ↦ (hK₁.2 s hs z).trans ?_⟩
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hK₁.1 hK₁_le 2) (by positivity)
  have hdiff_K : HasDifferenceDissipativeDrift t K_t b := by
    rw [hasDifferenceDissipativeDrift_iff] at hK₂ ⊢
    refine ⟨hKt_nn, fun s hs y z ↦ (hK₂.2 s hs y z).trans ?_⟩
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hK₂.1 hK₂_le 2) (by positivity)
  have hσ_K : ∀ s ≤ t, ∀ z : EuclideanSpace ℝ n,
      diffusionNormSq σ s z ≤ K_t ^ 2 * (1 + ‖z‖ ^ 2) := fun s hs z ↦
    (hK₃ s hs z).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hK₃_nn hK₃_le 2) (by positivity))
  have hx₀_meas : StronglyMeasurable[ℱ 0] x₀ := (isLocalODESolution_iff.mp hx).1
  have hx₀_lp : MemLp x₀ 2 P :=
    MemLp.of_bound (hx₀_meas.mono (ℱ.le 0)).aestronglyMeasurable R hx₀_bdd
  -- Uniform pathwise bound on the unperturbed ODE solution x(s) for s ≤ t
  have hode_bdd := norm_ode_sq_le_of_bounded_init (fun s hs z ↦ hdiss_K.inner_drift_le hs z)
    hx₀_bdd hx
  let R_t : ℝ := Real.sqrt ((1 + R ^ 2) * Real.exp (2 * K_t ^ 2 * (t : ℝ)))
  have hRt_nn : 0 ≤ R_t := Real.sqrt_nonneg _
  let N₀ : ℝ := R_t + 1
  have hN₀_nn : 0 ≤ N₀ := by linarith
  obtain ⟨L₀, hL₀⟩ := hloc t N₀ hN₀_nn
  let C_diff : ℝ := max L₀ (2 * K_t ^ 2)
  have hC_diff : 0 ≤ C_diff := (by positivity : 0 ≤ 2 * K_t ^ 2).trans (le_max_right _ _)
  have hE_nn : 0 ≤ ∫ ω, ‖x₀ ω‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  refine ⟨⟨zerothOrderDissipativeBound C_diff K_t (∫ ω, ‖x₀ ω‖ ^ 2 ∂P),
    monotone_zerothOrderDissipativeBound hC_diff hE_nn, fun ε hε s hs ↦ ?_⟩,
    theorem_zeroth_order_dissipative_part2 hW hW_cont hb_meas hσ_meas hdiss hloc hX hx t hδ⟩
  have hpath_diff : ∀ᵐ ω ∂P, ∀ u ≤ t,
      ⟪X ε u ω - x u ω, b u (X ε u ω) - b u (x u ω)⟫_ℝ ≤ C_diff * ‖X ε u ω - x u ω‖ ^ 2 := by
    filter_upwards [hode_bdd] with ω hω u hu
    have hxu_sq : ‖x u ω‖ ^ 2 ≤ (1 + R ^ 2) * Real.exp (2 * K_t ^ 2 * (t : ℝ)) := by
      have h1 := hω u hu
      have hexp : Real.exp (2 * K_t ^ 2 * (u : ℝ)) ≤ Real.exp (2 * K_t ^ 2 * (t : ℝ)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hu) (by positivity))
      have h2 : (1 + R ^ 2) * Real.exp (2 * K_t ^ 2 * (u : ℝ)) ≤
          (1 + R ^ 2) * Real.exp (2 * K_t ^ 2 * (t : ℝ)) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
      linarith
    have hxu_le : ‖x u ω‖ ≤ R_t := by
      rw [← Real.sqrt_sq (norm_nonneg (x u ω))]
      exact Real.sqrt_le_sqrt hxu_sq
    by_cases hX_le : ‖X ε u ω‖ ≤ N₀
    · have h1 := hL₀.inner_drift_sub_le hu hX_le (by linarith : ‖x u ω‖ ≤ N₀)
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
    · have hX_gt : N₀ < ‖X ε u ω‖ := not_le.mp hX_le
      have hdist_gt : 1 < ‖X ε u ω - x u ω‖ := by
        have htri : ‖X ε u ω‖ - ‖x u ω‖ ≤ ‖X ε u ω - x u ω‖ := norm_sub_norm_le _ _
        linarith
      have hdist_sq : 1 ≤ ‖X ε u ω - x u ω‖ ^ 2 := by nlinarith
      have h1 := (hasDifferenceDissipativeDrift_iff.mp hdiff_K).2 u hu (X ε u ω) (x u ω)
      have h2 : K_t ^ 2 * (1 + ‖X ε u ω - x u ω‖ ^ 2) ≤
          (2 * K_t ^ 2) * ‖X ε u ω - x u ω‖ ^ 2 := by nlinarith [sq_nonneg K_t]
      exact (h1.trans h2).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
  exact (integral_norm_sq_sub_ode_local_le hW hW_cont hε hC_diff hb_meas hσ_meas hdiss_K hσ_K
    (hloc t) hx₀_lp (hX ε hε) hx hpath_diff hs).2

/-- **Theorem 4.3 Sharp Repair 1A — deterministic initial condition**
(`\label{Theorem 1.2.2}`, `main.tex`, lines 436–464): immediate specialization of
`theorem_zeroth_order_dissipative_bounded_init` to a deterministic initial state
$x_0(\omega) \equiv y \in \mathbb{R}^r$ (the setting used in Section 4.3). -/
theorem theorem_zeroth_order_dissipative_det_init
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ k : ι, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    (hb_meas : Measurable (Function.uncurry b))
    (hσ_meas : ∀ k : ι, Measurable (Function.uncurry (σ k)))
    (hdiss : ∀ T : ℝ≥0, ∃ K_T : ℝ, HasDissipativeCoeff T K_T b σ)
    (hdiff : ∀ T : ℝ≥0, ∃ K_T : ℝ, HasDifferenceDissipativeDrift T K_T b)
    (hσ_lin : ∀ T : ℝ≥0, ∃ K_T : ℝ, 0 ≤ K_T ∧ ∀ s ≤ T, ∀ z : EuclideanSpace ℝ n,
      diffusionNormSq σ s z ≤ K_T ^ 2 * (1 + ‖z‖ ^ 2))
    (hloc : ∀ T : ℝ≥0, ∀ M : ℝ, 0 ≤ M → ∃ L_MT : ℝ, HasLocalLipschitzCoeff T M L_MT b σ)
    (y : EuclideanSpace ℝ n)
    {X : ℝ → ℝ≥0 → Ω → EuclideanSpace ℝ n} {x : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hX : ∀ ε : ℝ, |ε| ≤ 1 →
      IsLocalPerturbedSDESolution ℱ W P hW.coord_isFilteredPreBrownianReal b σ ε
        (fun _ ↦ y) (X ε))
    (hx : IsLocalODESolution ℱ P b (fun _ ↦ y) x)
    (t : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) :
    (∃ a : ℝ≥0 → ℝ, Monotone a ∧
      ∀ ε : ℝ, |ε| ≤ 1 → ∀ s ≤ t, ∫ ω, ‖X ε s ω - x s ω‖ ^ 2 ∂P ≤ ε ^ 2 * a s) ∧
    Tendsto (fun ε : ℝ ↦
      P.real {ω | δ < sSup ((fun s ↦ ‖X ε s ω - x s ω‖) '' Set.Icc 0 t)}) (𝓝 0) (𝓝 0) :=
  theorem_zeroth_order_dissipative_bounded_init hW hW_cont hb_meas hσ_meas hdiss hdiff hσ_lin hloc
    (R := ‖y‖) (.of_forall fun _ ↦ le_rfl) hX hx t hδ

/-- **Theorem 4.3 Sharp Repair 1B — homogeneous one-sided Lipschitz drift for arbitrary $L^2$
random initial conditions** (`\label{Theorem 1.2.2}`, `main.tex`, lines 436–464): under
dissipativity (`HasDissipativeCoeff`), homogeneous one-sided Lipschitz difference dissipativity
(`HasOneSidedLipschitzDrift`), linear growth of $\sigma$, local Lipschitz continuity, and any
square-integrable $\mathcal{F}_0$-measurable random initial condition $x_0$, both conclusions of
Theorem 4.3 hold. -/
theorem theorem_zeroth_order_dissipative_oneSidedLipschitz
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ k : ι, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    (hb_meas : Measurable (Function.uncurry b))
    (hσ_meas : ∀ k : ι, Measurable (Function.uncurry (σ k)))
    (hdiss : ∀ T : ℝ≥0, ∃ K_T : ℝ, HasDissipativeCoeff T K_T b σ)
    (hdiff : ∀ T : ℝ≥0, ∃ K_T : ℝ, HasOneSidedLipschitzDrift T K_T b)
    (hσ_lin : ∀ T : ℝ≥0, ∃ K_T : ℝ, 0 ≤ K_T ∧ ∀ s ≤ T, ∀ z : EuclideanSpace ℝ n,
      diffusionNormSq σ s z ≤ K_T ^ 2 * (1 + ‖z‖ ^ 2))
    (hloc : ∀ T : ℝ≥0, ∀ M : ℝ, 0 ≤ M → ∃ L_MT : ℝ, HasLocalLipschitzCoeff T M L_MT b σ)
    {x₀ : Ω → EuclideanSpace ℝ n} (hx₀_lp : MemLp x₀ 2 P)
    {X : ℝ → ℝ≥0 → Ω → EuclideanSpace ℝ n} {x : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hX : ∀ ε : ℝ, |ε| ≤ 1 →
      IsLocalPerturbedSDESolution ℱ W P hW.coord_isFilteredPreBrownianReal b σ ε x₀ (X ε))
    (hx : IsLocalODESolution ℱ P b x₀ x)
    (t : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) :
    (∃ a : ℝ≥0 → ℝ, Monotone a ∧
      ∀ ε : ℝ, |ε| ≤ 1 → ∀ s ≤ t, ∫ ω, ‖X ε s ω - x s ω‖ ^ 2 ∂P ≤ ε ^ 2 * a s) ∧
    Tendsto (fun ε : ℝ ↦
      P.real {ω | δ < sSup ((fun s ↦ ‖X ε s ω - x s ω‖) '' Set.Icc 0 t)}) (𝓝 0) (𝓝 0) := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  obtain ⟨K₁, hK₁⟩ := hdiss t
  obtain ⟨K₂, hK₂⟩ := hdiff t
  obtain ⟨K₃, hK₃_nn, hK₃⟩ := hσ_lin t
  let K_t : ℝ := max (max K₁ K₂) K₃
  have hK₁_le : K₁ ≤ K_t := (le_max_left K₁ K₂).trans (le_max_left _ K₃)
  have hK₂_le : K₂ ≤ K_t := (le_max_right K₁ K₂).trans (le_max_left _ K₃)
  have hK₃_le : K₃ ≤ K_t := le_max_right _ K₃
  have hKt_nn : 0 ≤ K_t := hK₃_nn.trans hK₃_le
  have hdiss_K : HasDissipativeCoeff t K_t b σ := by
    rw [hasDissipativeCoeff_iff] at hK₁ ⊢
    refine ⟨hKt_nn, fun s hs z ↦ (hK₁.2 s hs z).trans ?_⟩
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hK₁.1 hK₁_le 2) (by positivity)
  have hdiff_K : HasOneSidedLipschitzDrift t K_t b := by
    rw [hasOneSidedLipschitzDrift_iff] at hK₂ ⊢
    refine ⟨hKt_nn, fun s hs y z ↦ (hK₂.2 s hs y z).trans ?_⟩
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hK₂.1 hK₂_le 2) (sq_nonneg _)
  have hσ_K : ∀ s ≤ t, ∀ z : EuclideanSpace ℝ n,
      diffusionNormSq σ s z ≤ K_t ^ 2 * (1 + ‖z‖ ^ 2) := fun s hs z ↦
    (hK₃ s hs z).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hK₃_nn hK₃_le 2) (by positivity))
  have hE_nn : 0 ≤ ∫ ω, ‖x₀ ω‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  refine ⟨⟨zerothOrderDissipativeBound (K_t ^ 2) K_t (∫ ω, ‖x₀ ω‖ ^ 2 ∂P),
    monotone_zerothOrderDissipativeBound (sq_nonneg K_t) hE_nn, fun ε hε s hs ↦ ?_⟩,
    theorem_zeroth_order_dissipative_part2 hW hW_cont hb_meas hσ_meas hdiss hloc hX hx t hδ⟩
  have hpath_diff : ∀ᵐ ω ∂P, ∀ u ≤ t,
      ⟪X ε u ω - x u ω, b u (X ε u ω) - b u (x u ω)⟫_ℝ ≤ K_t ^ 2 * ‖X ε u ω - x u ω‖ ^ 2 :=
    .of_forall fun ω u hu ↦ (hasOneSidedLipschitzDrift_iff.mp hdiff_K).2 u hu (X ε u ω) (x u ω)
  exact (integral_norm_sq_sub_ode_local_le hW hW_cont hε (sq_nonneg K_t) hb_meas hσ_meas hdiss_K
    hσ_K (hloc t) hx₀_lp (hX ε hε) hx hpath_diff hs).2

end Theorem43Repairs

end Papers.arxiv_2211_03839

end
end

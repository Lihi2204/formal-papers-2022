module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr B Mucha, Jan Peszek, "A fuzzy
   q-closest alignment model", arXiv:2210.05319, https://arxiv.org/abs/2210.05319, DOI:
   https://doi.org/10.1088/1361-6544/ad5781. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_05319.Characteristics

import TauCeti.Analysis.ODE.Gronwall

/-!
# Trajectory Stability, Wasserstein Stability, Uniqueness, and Counterexample for Fuzzy Alignment

This module establishes the quadratic characteristic trajectory stability estimates, the repaired
$2$-Wasserstein stability estimates (linear, squared, and uniform-in-time `sSup`), uniqueness of
weak solutions, and a compiling counterexample refuting the mismatched $W_2$ vs $W_2^2$ exponent
in the published stability inequality (`arXiv:2210.05319v1`).

## Main declarations

- `characteristicStabConst`, `norm_characteristicFlow_sub_sq_le`,
  `norm_characteristicFlow_perturbation_sq_le`, `characteristicFlow_stability_pair`:
  quadratic Grönwall stability of characteristics in initial state and measure perturbation.
- `isWeakFuzzySolution_dirac_phaseMk_zero`,
  `wasserstein_stability_exponent_mismatch_counterexample`:
  stationary Dirac weak solutions and explicit counterexample refuting the mismatched $W_2$ vs
  $W_2^2$ exponent in the published stability inequality.
- `wasserstein_stability`, `wasserstein_sq_stability`, `sSup_wasserstein_stability`,
  `IsWeakFuzzySolution.eq_of_init_eq`:
  repaired linear, squared, and uniform-in-time $2$-Wasserstein stability bounds and uniqueness
  of weak fuzzy solutions.

## Source correspondence

- `main.tex` (`arXiv:2210.05319v1`):
  - Lemma 3 (`\label{charstab}`, `\eqref{charstab-1}`–`\eqref{charstab-2}`, lines 845–900):
    `characteristicStabConst`, `norm_characteristicFlow_sub_sq_le`,
    `norm_characteristicFlow_perturbation_sq_le`, `characteristicFlow_stability_pair`.
  - Theorem 2 (`\label{stab}`, `\eqref{stab-1}`, lines 294–311, 904–924) & uniqueness (line 928):
    `wasserstein_stability`, `wasserstein_sq_stability`, `sSup_wasserstein_stability`,
    `IsWeakFuzzySolution.eq_of_init_eq`.

## Formalization Notes

- Line 305 (Theorem `\ref{stab}`, `\eqref{stab-1}`) writes `W_2(f_t, \widetilde{f}_t)` on the
  left-hand side against `W_2^2(f_0, \widetilde{f}_0)` on the right-hand side. Taking stationary
  Dirac solutions `δ_0` and `δ_{(x₀, 0)}` with `‖x₀‖ > 0` sufficiently small refutes this
  inequality for every choice of constants `c_1, c_2`
  (`wasserstein_stability_exponent_mismatch_counterexample`). Both repaired homogeneous forms
  (`W_2 ≤ exp(...) W_2` in `wasserstein_stability` / `sSup_wasserstein_stability` and
  `W_2^2 ≤ exp(...) W_2^2` in `wasserstein_sq_stability`) hold unconditionally.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2210_05319

/-! ### Characteristic Stability, Counterexample, $W_2$-Stability, and Uniqueness -/

section WassersteinStability

/-- Explicit positive exponential rate constant `c_2` governing quadratic characteristic growth
and Wasserstein stability of weak solutions. -/
def characteristicStabConst {d : ℕ} {σ : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsFuzzyKernel σ φ) (η D_v D_v' : ℝ) : ℝ :=
  2 + 2 * fuzzyForceLipConst hφ η (max D_v D_v')

/-- Definitional unfolding lemma for `characteristicStabConst`. -/
theorem characteristicStabConst_def {d : ℕ} {σ : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsFuzzyKernel σ φ) (η D_v D_v' : ℝ) :
    characteristicStabConst hφ η D_v D_v' =
      2 + 2 * fuzzyForceLipConst hφ η (max D_v D_v') := rfl

/-- `characteristicStabConst` is always at least `4`. -/
theorem four_le_characteristicStabConst {d : ℕ} {σ : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsFuzzyKernel σ φ) (η D_v D_v' : ℝ) :
    4 ≤ characteristicStabConst hφ η D_v D_v' := by
  rw [characteristicStabConst_def]; linarith [one_le_fuzzyForceLipConst hφ η (max D_v D_v')]

/-- `characteristicStabConst` is strictly positive. -/
theorem characteristicStabConst_pos {d : ℕ} {σ : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsFuzzyKernel σ φ) (η D_v D_v' : ℝ) :
    0 < characteristicStabConst hφ η D_v D_v' :=
  (by norm_num : (0 : ℝ) < 4).trans_le (four_le_characteristicStabConst hφ η D_v D_v')

/-- Symmetry of `characteristicStabConst` in `D_v` and `D_v'`. -/
theorem characteristicStabConst_symm {d : ℕ} {σ : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsFuzzyKernel σ φ) (η D_v D_v' : ℝ) :
    characteristicStabConst hφ η D_v D_v' = characteristicStabConst hφ η D_v' D_v := by
  rw [characteristicStabConst_def, characteristicStabConst_def, max_comm D_v D_v']

private lemma support_and_diam_dirac {d : ℕ} (z₀ : PhaseSpace d) :
    (Measure.dirac z₀).support ⊆ {z₀} ∧ Bornology.IsBounded (Measure.dirac z₀).support ∧
      diamX (Measure.dirac z₀) = 0 ∧ diamV (Measure.dirac z₀) = 0 := by
  have hsub : (Measure.dirac z₀).support ⊆ {z₀} :=
    Measure.support_subset_of_isClosed isClosed_singleton (by simp)
  have hdx : diamX (Measure.dirac z₀) = 0 := le_antisymm
    ((Metric.diam_mono (s := phasePos '' (Measure.dirac z₀).support) (t := {phasePos z₀})
      (by rintro _ ⟨z, hz, rfl⟩; rw [mem_singleton_iff.mp (hsub hz)]; exact mem_singleton _)
      Bornology.isBounded_singleton).trans_eq Metric.diam_singleton) (diamX_nonneg _)
  have hdv : diamV (Measure.dirac z₀) = 0 := le_antisymm
    ((Metric.diam_mono (s := phaseVel '' (Measure.dirac z₀).support) (t := {phaseVel z₀})
      (by rintro _ ⟨z, hz, rfl⟩; rw [mem_singleton_iff.mp (hsub hz)]; exact mem_singleton _)
      Bornology.isBounded_singleton).trans_eq Metric.diam_singleton) (diamV_nonneg _)
  exact ⟨hsub, (Bornology.isBounded_singleton (x := z₀)).subset hsub, hdx, hdv⟩

/-- Any stationary Dirac mass concentrated at `(x₀, 0)` is a weak fuzzy solution on `[0, T]`. -/
theorem isWeakFuzzySolution_dirac_phaseMk_zero {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (η T : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    IsWeakFuzzySolution φ η T (Measure.dirac (phaseMk x₀ 0))
      (fun _ ↦ Measure.dirac (phaseMk x₀ 0)) := by
  set z₀ := phaseMk x₀ 0; obtain ⟨hsub, _, hdx, hdv⟩ := support_and_diam_dirac z₀
  refine ⟨rfl, fun _ _ ↦ inferInstance, fun _ _ ↦ TauCeti.hasFiniteMoment_dirac 2 z₀,
    fun _ _ ↦ by simp [TauCeti.wassersteinEDist_self, tendsto_const_nhds],
    (Bornology.isBounded_singleton (x := z₀)).subset (Set.iUnion₂_subset fun _ _ ↦ hsub),
    fun _ _ ↦ by simp [hdx, hdv], fun _ _ ↦ le_rfl, fun ψ hψ ↦ ?_⟩
  have hvel0 : phaseVelocity φ η (Measure.dirac z₀) z₀ = 0 := by
    rw [phaseVelocity_def, show fuzzyForce φ η (Measure.dirac z₀) z₀ = 0 by simp [fuzzyForce_def]]
    simp [z₀]
  have hderiv : ∀ τ : ℝ, HasDerivAt (fun s ↦ ψ (s, z₀)) (fderiv ℝ ψ (τ, z₀) (1, 0)) τ := fun τ ↦
    (hψ.contDiff.differentiable one_ne_zero (τ, z₀)).hasFDerivAt.comp_hasDerivAt
      τ ((hasDerivAt_id τ).prodMk (hasDerivAt_const τ z₀))
  have hfun : (fun t ↦ ∫ z, fderiv ℝ ψ (t, z) (1, phaseVelocity φ η (Measure.dirac z₀) z)
      ∂(Measure.dirac z₀)) = fun t ↦ fderiv ℝ ψ (t, z₀) (1, 0) := by
    ext t; rw [integral_dirac, hvel0]
  have hcont : Continuous (fun τ ↦ fderiv ℝ ψ (τ, z₀) (1, 0)) :=
    ((hψ.contDiff.continuous_fderiv one_ne_zero).comp
      (continuous_id.prodMk continuous_const)).clm_apply continuous_const
  obtain ⟨T', hT', hvan⟩ := hψ.vanish_near_end
  rw [hfun, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hderiv τ)
    (hcont.intervalIntegrable 0 T), hvan T hT'.le z₀, zero_sub, integral_dirac]

/-- Counterexample refuting the mismatched `W_2` vs `W_2^2` exponent in the published stability
inequality: for every dimension `d ≥ 1`, perception function `φ`, parameter `η`, horizon `T`, and
constants `c₁, c₂`, there exist stationary Dirac weak solutions `f, f'` with bounded supports and
zero spatial and velocity support diameters violating
`exp ((2 * c₂ + c₁ ^ 2 * exp (2 * c₂ * T)) * T) * W_2(f₀, f₀') ^ 2 ≥ W_2(f T, f' T)`. -/
theorem wasserstein_stability_exponent_mismatch_counterexample {d : ℕ} [NeZero d]
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (η T c₁ c₂ : ℝ) :
    ∃ f₀ f₀' : Measure (PhaseSpace d), ∃ f f' : ℝ → Measure (PhaseSpace d),
      IsProbabilityMeasure f₀ ∧ IsProbabilityMeasure f₀' ∧
      Bornology.IsBounded f₀.support ∧ Bornology.IsBounded f₀'.support ∧
      diamX f₀ = 0 ∧ diamV f₀ = 0 ∧ diamX f₀' = 0 ∧ diamV f₀' = 0 ∧
      IsWeakFuzzySolution φ η T f₀ f ∧ IsWeakFuzzySolution φ η T f₀' f' ∧
      Real.exp ((2 * c₂ + c₁ ^ 2 * Real.exp (2 * c₂ * T)) * T) *
          (TauCeti.wassersteinEDist 2 f₀ f₀').toReal ^ 2 <
        (TauCeti.wassersteinEDist 2 (f T) (f' T)).toReal := by
  set K : ℝ := Real.exp ((2 * c₂ + c₁ ^ 2 * Real.exp (2 * c₂ * T)) * T); set r : ℝ := (2 * K)⁻¹
  have hr_pos : 0 < r := inv_pos.mpr (mul_pos zero_lt_two (Real.exp_pos _))
  let x₀ : EuclideanSpace ℝ (Fin d) := r • EuclideanSpace.single ⟨0, NeZero.pos d⟩ (1 : ℝ)
  set z₀ : PhaseSpace d := phaseMk x₀ 0
  have hdist : dist (0 : PhaseSpace d) z₀ = r := (sq_eq_sq₀ dist_nonneg hr_pos.le).mp (by
    rw [dist_phaseSpace_sq, phasePos_zero, phaseVel_zero]
    simp [z₀, x₀, dist_zero_left, norm_smul, abs_of_pos hr_pos])
  let f₀ : Measure (PhaseSpace d) := Measure.dirac 0
  let f₀' : Measure (PhaseSpace d) := Measure.dirac z₀
  obtain ⟨_, hb₀, hdx₀, hdv₀⟩ := support_and_diam_dirac (0 : PhaseSpace d)
  obtain ⟨_, hb₀', hdx₀', hdv₀'⟩ := support_and_diam_dirac z₀
  have hW : (TauCeti.wassersteinEDist 2 f₀ f₀').toReal = r := by
    dsimp only [f₀, f₀']
    rw [TauCeti.wassersteinEDist_dirac_dirac two_ne_zero 0 z₀, edist_dist, hdist,
      ENNReal.toReal_ofReal hr_pos.le]
  refine ⟨f₀, f₀', fun _ ↦ f₀, fun _ ↦ f₀', inferInstance, inferInstance, hb₀, hb₀', hdx₀, hdv₀,
    hdx₀', hdv₀', by simpa [f₀, phaseMk_zero] using isWeakFuzzySolution_dirac_phaseMk_zero φ η T 0,
    isWeakFuzzySolution_dirac_phaseMk_zero φ η T x₀, ?_⟩
  rw [hW]; have heq : K * r ^ 2 = r / 2 := by dsimp only [r]; field_simp
  linarith

private lemma continuousOn_wassersteinTwo_toReal {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {η T : ℝ} {f₀ f₀' : Measure (PhaseSpace d)} {f f' : ℝ → Measure (PhaseSpace d)}
    (hsol : IsWeakFuzzySolution φ η T f₀ f) (hsol' : IsWeakFuzzySolution φ η T f₀' f') :
    ContinuousOn (fun s ↦ (TauCeti.wassersteinEDist 2 (f s) (f' s)).toReal) (Set.Icc 0 T) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  refine (continuous_dist.comp_continuousOn
    (hsol.continuousOn_wassersteinCurve.prodMk hsol'.continuousOn_wassersteinCurve)).congr
    fun s hs ↦ ?_
  dsimp only [Function.comp_def]
  rw [TauCeti.WassersteinSpace.dist_def, hsol.coe_wassersteinCurve_of_mem hs,
    hsol'.coe_wassersteinCurve_of_mem hs]

/-- Quadratic spatial Lipschitz bound on `characteristicFlow` in the initial phase-space state
`(z, z')` for `t ∈ [0, T]`. -/
theorem norm_characteristicFlow_sub_sq_le {d : ℕ} {σ : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsFuzzyKernel σ φ) {η : ℝ} (hη₀ : 0 < η) (hη₁ : η ≤ 1) {T : ℝ} (hT : 0 ≤ T)
    {f₀ : Measure (PhaseSpace d)} {f : ℝ → Measure (PhaseSpace d)}
    (hsol : IsWeakFuzzySolution φ η T f₀ f) (D_v' : ℝ) {t : ℝ} (ht : t ∈ Set.Icc 0 T)
    (z z' : PhaseSpace d) :
    ‖characteristicFlow hφ hη₀ hη₁ hT hsol t z -
        characteristicFlow hφ hη₀ hη₁ hT hsol t z'‖ ^ 2 ≤
      Real.exp (2 * characteristicStabConst hφ η (diamV f₀) D_v' * t) * ‖z - z'‖ ^ 2 := by
  have hlin := ODE.dist_nonautonomousFlow_le (clampedPhaseVelocity φ η T f)
    (continuous_clampedPhaseVelocity hφ hη₀ hη₁ hT hsol)
    (lipschitzWith_clampedPhaseVelocity hφ hη₀ hη₁ hT hsol)
    (exists_norm_clampedPhaseVelocity_zero_le hφ hη₀ hη₁ hT hsol) 0 t z z'
  rw [Real.coe_toNNReal _ (by linarith [fuzzyForceLipConst_pos hφ η (diamV f₀)]),
    sub_zero, abs_of_nonneg ht.1, dist_eq_norm, dist_eq_norm] at hlin
  change ‖characteristicFlow hφ hη₀ hη₁ hT hsol t z -
      characteristicFlow hφ hη₀ hη₁ hT hsol t z'‖ ≤ _ at hlin
  have hlip_mono : 1 + 2 * fuzzyForceLipConst hφ η (diamV f₀) ≤
      characteristicStabConst hφ η (diamV f₀) D_v' := by
    rw [characteristicStabConst_def]
    linarith [fuzzyForceLipConst_mono hφ hη₀ (le_max_left (diamV f₀) D_v')]
  have hle := hlin.trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hlip_mono ht.1)) (norm_nonneg _))
  exact (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans_eq (by
    rw [mul_pow, sq (Real.exp _), ← Real.exp_add]; congr 2; ring)

private lemma hi_clamped {d : ℕ} {σ : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsFuzzyKernel σ φ) {η : ℝ} (hη₀ : 0 < η) (hη₁ : η ≤ 1) {T : ℝ} (hT : 0 ≤ T)
    {f₀ : Measure (PhaseSpace d)} {f : ℝ → Measure (PhaseSpace d)}
    (hsol : IsWeakFuzzySolution φ η T f₀ f) (z : PhaseSpace d) (τ : ℝ) :
    IntervalIntegrable (fun r ↦ clampedPhaseVelocity φ η T f r
      (characteristicFlow hφ hη₀ hη₁ hT hsol r z)) volume 0 τ :=
  ((continuous_clampedPhaseVelocity hφ hη₀ hη₁ hT hsol).comp
    (continuous_id.prodMk (ODE.continuous_nonautonomousFlow_right _ _ _ _ 0 z))).intervalIntegrable
    0 τ

private lemma norm_characteristicFlow_perturbation_le {d : ℕ} {σ : ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsFuzzyKernel σ φ) {η : ℝ}
    (hη₀ : 0 < η) (hη₁ : η ≤ 1) {T : ℝ} (hT : 0 ≤ T) {f₀ f₀' : Measure (PhaseSpace d)}
    {f f' : ℝ → Measure (PhaseSpace d)} (hsol : IsWeakFuzzySolution φ η T f₀ f)
    (hsol' : IsWeakFuzzySolution φ η T f₀' f') {t : ℝ} (ht : t ∈ Set.Icc 0 T)
    (z : PhaseSpace d) :
    ‖characteristicFlow hφ hη₀ hη₁ hT hsol t z -
        characteristicFlow hφ hη₀ hη₁ hT hsol' t z‖ ≤
      fuzzyForceWassersteinConst hφ η (diamV f₀) (diamV f₀') *
        Real.exp ((1 + 2 * fuzzyForceLipConst hφ η (max (diamV f₀) (diamV f₀'))) * t) *
        ∫ s in (0 : ℝ)..t, (TauCeti.wassersteinEDist 2 (f s) (f' s)).toReal := by
  let Z := fun u ↦ characteristicFlow hφ hη₀ hη₁ hT hsol u z
  let Z' := fun u ↦ characteristicFlow hφ hη₀ hη₁ hT hsol' u z
  let W : ℝ → ℝ := fun s ↦ (TauCeti.wassersteinEDist 2 (f s) (f' s)).toReal
  have hW_cont := continuousOn_wassersteinTwo_toReal hsol hsol'
  set L₀ : ℝ := 1 + 2 * fuzzyForceLipConst hφ η (max (diamV f₀) (diamV f₀'))
  have hL₀_nn : 0 ≤ L₀ := by
    dsimp only [L₀]; linarith [fuzzyForceLipConst_pos hφ η (max (diamV f₀) (diamV f₀'))]
  set c₁ : ℝ := fuzzyForceWassersteinConst hφ η (diamV f₀) (diamV f₀')
  have hc₁_nn := (fuzzyForceWassersteinConst_pos hφ η (diamV f₀) (diamV f₀')).le
  let u : ℝ → ℝ := fun s ↦ ‖Z s - Z' s‖
  have hu_cont : Continuous u := ((ODE.continuous_nonautonomousFlow_right _ _ _ _ 0 z).sub
    (ODE.continuous_nonautonomousFlow_right _ _ _ _ 0 z)).norm
  set A : ℝ := c₁ * ∫ s in (0 : ℝ)..t, W s
  have hstep : ∀ τ ∈ Set.Icc 0 t, u τ ≤ A + L₀ * ∫ r in (0 : ℝ)..τ, u r := by
    intro τ hτ; have hτ_T : τ ∈ Set.Icc 0 T := ⟨hτ.1, hτ.2.trans ht.2⟩
    have hdiff : Z τ - Z' τ = ∫ r in (0 : ℝ)..τ,
        (clampedPhaseVelocity φ η T f r (Z r) - clampedPhaseVelocity φ η T f' r (Z' r)) := by
      have hint₁ : Z τ = z + ∫ r in (0 : ℝ)..τ, clampedPhaseVelocity φ η T f r (Z r) :=
        ODE.nonautonomousFlow_eq_integral _ _ _ _ 0 τ z
      have hint₂ : Z' τ = z + ∫ r in (0 : ℝ)..τ, clampedPhaseVelocity φ η T f' r (Z' r) :=
        ODE.nonautonomousFlow_eq_integral _ _ _ _ 0 τ z
      rw [hint₁, hint₂, add_sub_add_left_eq_sub,
        ← intervalIntegral.integral_sub (hi_clamped hφ hη₀ hη₁ hT hsol z τ)
          (hi_clamped hφ hη₀ hη₁ hT hsol' z τ)]
    have hW_int_τ : IntervalIntegrable W volume 0 τ :=
      (hW_cont.mono (Icc_subset_Icc_right hτ_T.2)).intervalIntegrable_of_Icc hτ.1
    have hW_int_t : IntervalIntegrable W volume 0 t :=
      (hW_cont.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
    have hpt : ∀ r ∈ Set.Ioc 0 τ,
        ‖clampedPhaseVelocity φ η T f r (Z r) - clampedPhaseVelocity φ η T f' r (Z' r)‖ ≤
          c₁ * W r + L₀ * u r := by
      intro r hr; have hr_Icc : r ∈ Set.Icc 0 T := ⟨hr.1.le, hr.2.trans hτ_T.2⟩
      rw [clampedPhaseVelocity_of_mem_Icc φ η T f hr_Icc,
        clampedPhaseVelocity_of_mem_Icc φ η T f' hr_Icc]
      have hlip_r : ‖phaseVelocity φ η (f r) (Z r) - phaseVelocity φ η (f r) (Z' r)‖ ≤
          L₀ * u r := by
        have h1 := (hsol.lipschitzWith_phaseVelocity hφ hη₀ hη₁ hr_Icc).norm_sub_le (Z r) (Z' r)
        rw [Real.coe_toNNReal _ (by linarith [fuzzyForceLipConst_pos hφ η (diamV f₀)])] at h1
        have hmono : 1 + 2 * fuzzyForceLipConst hφ η (diamV f₀) ≤ L₀ := by
          dsimp only [L₀]
          linarith [fuzzyForceLipConst_mono hφ hη₀ (le_max_left (diamV f₀) (diamV f₀'))]
        exact h1.trans (mul_le_mul_of_nonneg_right hmono (norm_nonneg _))
      have hW_r : ‖phaseVelocity φ η (f r) (Z' r) - phaseVelocity φ η (f' r) (Z' r)‖ ≤
          c₁ * W r := by
        have hsq := norm_phaseMk_sq (0 : EuclideanSpace ℝ (Fin d))
          (fuzzyForce φ η (f r) (Z' r) - fuzzyForce φ η (f' r) (Z' r))
        rw [norm_zero, zero_pow two_ne_zero, zero_add] at hsq
        rw [show phaseVelocity φ η (f r) (Z' r) - phaseVelocity φ η (f' r) (Z' r) =
            phaseMk 0 (fuzzyForce φ η (f r) (Z' r) - fuzzyForce φ η (f' r) (Z' r)) by
          rw [phaseVelocity_def, phaseVelocity_def, ← phaseMk_sub, sub_self],
          (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq]
        exact hsol.norm_fuzzyForce_sub_le_wassersteinTwo hφ hη₀ hη₁ hsol' hr_Icc (Z' r)
      exact (norm_sub_le_norm_sub_add_norm_sub _ (phaseVelocity φ η (f r) (Z' r)) _).trans
        ((add_le_add hlip_r hW_r).trans_eq (add_comm _ _))
    have hint_le : u τ ≤ ∫ r in (0 : ℝ)..τ, (c₁ * W r + L₀ * u r) := by
      dsimp only [u]; rw [hdiff]
      exact intervalIntegral.norm_integral_le_of_norm_le hτ.1 (ae_of_all _ hpt)
        ((hW_int_τ.const_mul c₁).add ((hu_cont.intervalIntegrable 0 τ).const_mul L₀))
    have hW_mono : ∫ r in (0 : ℝ)..τ, W r ≤ ∫ r in (0 : ℝ)..t, W r :=
      intervalIntegral.integral_mono_interval le_rfl hτ.1 hτ.2
        (ae_of_all _ fun r ↦ show (0 : ℝ) ≤ W r from ENNReal.toReal_nonneg) hW_int_t
    rw [intervalIntegral.integral_add (hW_int_τ.const_mul c₁)
      ((hu_cont.intervalIntegrable 0 τ).const_mul L₀),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hint_le
    exact hint_le.trans (by dsimp only [A]; gcongr)
  have hgron := TauCeti.le_mul_exp_of_le_add_mul_integral hu_cont.continuousOn hL₀_nn hstep
    t ⟨ht.1, le_rfl⟩
  rw [sub_zero] at hgron; exact hgron.trans_eq (by dsimp only [A]; ring)

/-- Quadratic perturbation bound on `characteristicFlow` between two weak fuzzy solutions
`f` and `f'` at any `t ∈ [0, T]`. -/
theorem norm_characteristicFlow_perturbation_sq_le {d : ℕ} {σ : ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsFuzzyKernel σ φ) {η : ℝ}
    (hη₀ : 0 < η) (hη₁ : η ≤ 1) {T : ℝ} (hT : 0 ≤ T) {f₀ f₀' : Measure (PhaseSpace d)}
    {f f' : ℝ → Measure (PhaseSpace d)} (hsol : IsWeakFuzzySolution φ η T f₀ f)
    (hsol' : IsWeakFuzzySolution φ η T f₀' f') {t : ℝ} (ht : t ∈ Set.Icc 0 T)
    (z : PhaseSpace d) :
    ‖characteristicFlow hφ hη₀ hη₁ hT hsol t z -
        characteristicFlow hφ hη₀ hη₁ hT hsol' t z‖ ^ 2 ≤
      fuzzyForceWassersteinConst hφ η (diamV f₀) (diamV f₀') ^ 2 *
        Real.exp (2 * characteristicStabConst hφ η (diamV f₀) (diamV f₀') * t) *
        ∫ s in (0 : ℝ)..t, (TauCeti.wassersteinEDist 2 (f s) (f' s)).toReal ^ 2 := by
  let W : ℝ → ℝ := fun s ↦ (TauCeti.wassersteinEDist 2 (f s) (f' s)).toReal
  have hW_cont := (continuousOn_wassersteinTwo_toReal hsol hsol').mono (Icc_subset_Icc_right ht.2)
  have hW_int : IntervalIntegrable W volume 0 t := hW_cont.intervalIntegrable_of_Icc ht.1
  have hW2_int : IntervalIntegrable (fun s ↦ W s ^ 2) volume 0 t :=
    (hW_cont.pow 2).intervalIntegrable_of_Icc ht.1
  have hcs : (∫ s in (0 : ℝ)..t, W s) ^ 2 ≤ t * ∫ s in (0 : ℝ)..t, W s ^ 2 := by
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simp
    · set m : ℝ := (∫ s in (0 : ℝ)..t, W s) / t
      have hnonneg : 0 ≤ ∫ s in (0 : ℝ)..t, (W s - m) ^ 2 :=
        intervalIntegral.integral_nonneg ht.1 fun s _ ↦ sq_nonneg _
      rw [show (fun s ↦ (W s - m) ^ 2) = fun s ↦ (W s ^ 2 - 2 * m * W s) + m ^ 2 by ext s; ring,
        intervalIntegral.integral_add (hW2_int.sub (hW_int.const_mul _)) intervalIntegrable_const,
        intervalIntegral.integral_sub hW2_int (hW_int.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero,
        smul_eq_mul] at hnonneg
      have hmul := mul_le_mul_of_nonneg_left hnonneg ht_pos.le; rw [mul_zero] at hmul
      have hid : t * ((∫ s in (0 : ℝ)..t, W s ^ 2) - 2 * m * (∫ s in (0 : ℝ)..t, W s) +
          t * m ^ 2) = t * (∫ s in (0 : ℝ)..t, W s ^ 2) - (∫ s in (0 : ℝ)..t, W s) ^ 2 := by
        dsimp only [m]; field_simp; ring
      linarith
  have hlin := norm_characteristicFlow_perturbation_le hφ hη₀ hη₁ hT hsol hsol' ht z
  set L₀ : ℝ := 1 + 2 * fuzzyForceLipConst hφ η (max (diamV f₀) (diamV f₀'))
  set c₁ : ℝ := fuzzyForceWassersteinConst hφ η (diamV f₀) (diamV f₀')
  set c₂ : ℝ := characteristicStabConst hφ η (diamV f₀) (diamV f₀')
  have hc₂_eq : c₂ = L₀ + 1 := by dsimp only [c₂, L₀]; rw [characteristicStabConst_def]; ring
  have hexp_sq : (Real.exp (L₀ * t)) ^ 2 = Real.exp (2 * L₀ * t) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hexp_combine : Real.exp (2 * L₀ * t) * Real.exp (2 * t) = Real.exp (2 * c₂ * t) := by
    rw [← Real.exp_add, hc₂_eq]; congr 1; ring
  have ht_exp : t ≤ Real.exp (2 * t) := by linarith [Real.add_one_le_exp (2 * t), ht.1]
  exact ((pow_le_pow_left₀ (norm_nonneg _) hlin 2).trans_eq
    (by rw [mul_pow, mul_pow, hexp_sq])).trans ((mul_le_mul_of_nonneg_left (hcs.trans
      (mul_le_mul_of_nonneg_right ht_exp
        (intervalIntegral.integral_nonneg ht.1 fun s _ ↦ sq_nonneg _)))
      (by positivity)).trans_eq (by rw [← mul_assoc, mul_assoc (c₁ ^ 2), hexp_combine, mul_assoc]))

/-- Combined quadratic characteristic stability estimates for any pair of weak fuzzy solutions
`f` and `f'` on `[0, T]`, pairing initial-state Lipschitz growth with quadratic $2$-Wasserstein
measure-perturbation stability under shared constants `c₁, c₂` depending only on `φ, d, η` and the
initial velocity diameters `diamV f₀, diamV f₀'`. -/
theorem characteristicFlow_stability_pair {d : ℕ} {σ : ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsFuzzyKernel σ φ) {η : ℝ}
    (hη₀ : 0 < η) (hη₁ : η ≤ 1) {T : ℝ} (hT : 0 ≤ T) {f₀ f₀' : Measure (PhaseSpace d)}
    {f f' : ℝ → Measure (PhaseSpace d)} (hsol : IsWeakFuzzySolution φ η T f₀ f)
    (hsol' : IsWeakFuzzySolution φ η T f₀' f') {t : ℝ} (ht : t ∈ Set.Icc 0 T)
    (z z' : PhaseSpace d) :
    ‖characteristicFlow hφ hη₀ hη₁ hT hsol t z -
        characteristicFlow hφ hη₀ hη₁ hT hsol t z'‖ ^ 2 ≤
      Real.exp (2 * characteristicStabConst hφ η (diamV f₀) (diamV f₀') * t) * ‖z - z'‖ ^ 2 ∧
    ‖characteristicFlow hφ hη₀ hη₁ hT hsol t z -
        characteristicFlow hφ hη₀ hη₁ hT hsol' t z‖ ^ 2 ≤
      fuzzyForceWassersteinConst hφ η (diamV f₀) (diamV f₀') ^ 2 *
        Real.exp (2 * characteristicStabConst hφ η (diamV f₀) (diamV f₀') * t) *
        ∫ s in (0 : ℝ)..t, (TauCeti.wassersteinEDist 2 (f s) (f' s)).toReal ^ 2 :=
  ⟨norm_characteristicFlow_sub_sq_le hφ hη₀ hη₁ hT hsol (diamV f₀') ht z z',
    norm_characteristicFlow_perturbation_sq_le hφ hη₀ hη₁ hT hsol hsol' ht z⟩

private lemma wassersteinTwo_step_le {d : ℕ} {σ : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsFuzzyKernel σ φ) {η : ℝ} (hη₀ : 0 < η) (hη₁ : η ≤ 1) {T : ℝ} (hT : 0 ≤ T)
    {f₀ f₀' : Measure (PhaseSpace d)} {f f' : ℝ → Measure (PhaseSpace d)}
    (hsol : IsWeakFuzzySolution φ η T f₀ f) (hsol' : IsWeakFuzzySolution φ η T f₀' f')
    {π₀ : Measure (PhaseSpace d × PhaseSpace d)} (hπ₀ : TauCeti.IsCoupling π₀ f₀ f₀')
    (hπ₀_eq : eLpNorm (fun p : PhaseSpace d × PhaseSpace d ↦ edist p.1 p.2) 2 π₀ =
      TauCeti.wassersteinEDist 2 f₀ f₀') (hW0_ne_top : TauCeti.wassersteinEDist 2 f₀ f₀' ≠ ⊤)
    {τ : ℝ} (hτ : τ ∈ Set.Icc 0 T) :
    (TauCeti.wassersteinEDist 2 (f τ) (f' τ)).toReal ≤
      Real.exp ((1 + 2 * fuzzyForceLipConst hφ η (max (diamV f₀) (diamV f₀'))) * τ) *
        (TauCeti.wassersteinEDist 2 f₀ f₀').toReal +
      fuzzyForceWassersteinConst hφ η (diamV f₀) (diamV f₀') *
        Real.exp ((1 + 2 * fuzzyForceLipConst hφ η (max (diamV f₀) (diamV f₀'))) * τ) *
        ∫ s in (0 : ℝ)..τ, (TauCeti.wassersteinEDist 2 (f s) (f' s)).toReal := by
  have : IsProbabilityMeasure f₀ := hsol.init_eq ▸ hsol.isProbabilityMeasure 0 ⟨le_rfl, hT⟩
  have : IsProbabilityMeasure π₀ := hπ₀.isProbabilityMeasure
  let Z_τ := characteristicFlow hφ hη₀ hη₁ hT hsol τ
  let Z'_τ := characteristicFlow hφ hη₀ hη₁ hT hsol' τ
  have hZ_meas : Measurable Z_τ :=
    (ODE.lipschitzWith_nonautonomousFlow _ _ _ _ 0 τ).continuous.measurable
  have hZ'_meas : Measurable Z'_τ :=
    (ODE.lipschitzWith_nonautonomousFlow _ _ _ _ 0 τ).continuous.measurable
  set L₀ : ℝ := 1 + 2 * fuzzyForceLipConst hφ η (max (diamV f₀) (diamV f₀'))
  set c₁ : ℝ := fuzzyForceWassersteinConst hφ η (diamV f₀) (diamV f₀')
  set K : ℝ := Real.exp (L₀ * τ); have hK_pos : 0 < K := Real.exp_pos _
  set B : ℝ := c₁ * K * ∫ s in (0 : ℝ)..τ, (TauCeti.wassersteinEDist 2 (f s) (f' s)).toReal
  have hB_nn : 0 ≤ B :=
    mul_nonneg (mul_nonneg (fuzzyForceWassersteinConst_pos hφ η (diamV f₀) (diamV f₀')).le
      hK_pos.le) (intervalIntegral.integral_nonneg hτ.1 fun _ _ ↦ ENNReal.toReal_nonneg)
  have hpt_dist : ∀ p : PhaseSpace d × PhaseSpace d,
      edist (Z_τ p.1) (Z'_τ p.2) ≤ ENNReal.ofReal K * edist p.1 p.2 + ENNReal.ofReal B := by
    intro p
    have hd₁ := ODE.dist_nonautonomousFlow_le (clampedPhaseVelocity φ η T f)
      (continuous_clampedPhaseVelocity hφ hη₀ hη₁ hT hsol)
      (lipschitzWith_clampedPhaseVelocity hφ hη₀ hη₁ hT hsol)
      (exists_norm_clampedPhaseVelocity_zero_le hφ hη₀ hη₁ hT hsol) 0 τ p.1 p.2
    rw [Real.coe_toNNReal _ (by linarith [fuzzyForceLipConst_pos hφ η (diamV f₀)]),
      sub_zero, abs_of_nonneg hτ.1] at hd₁
    change dist (Z_τ p.1) (Z_τ p.2) ≤ _ at hd₁
    have hmono_L : 1 + 2 * fuzzyForceLipConst hφ η (diamV f₀) ≤ L₀ := by
      dsimp only [L₀]
      linarith [fuzzyForceLipConst_mono hφ hη₀ (le_max_left (diamV f₀) (diamV f₀'))]
    have hd₁' := hd₁.trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hmono_L hτ.1)) dist_nonneg)
    have hd₂ : dist (Z_τ p.2) (Z'_τ p.2) ≤ B := by
      simpa only [dist_eq_norm, Z_τ, Z'_τ, c₁, K, B] using
        norm_characteristicFlow_perturbation_le hφ hη₀ hη₁ hT hsol hsol' hτ p.2
    rw [edist_dist, edist_dist, ← ENNReal.ofReal_mul hK_pos.le,
      ← ENNReal.ofReal_add (mul_nonneg hK_pos.le dist_nonneg) hB_nn]
    exact ENNReal.ofReal_le_ofReal
      ((dist_triangle (Z_τ p.1) (Z_τ p.2) (Z'_τ p.2)).trans (add_le_add hd₁' hd₂))
  have hπ_τ : TauCeti.IsCoupling (π₀.map (Prod.map Z_τ Z'_τ)) (f τ) (f' τ) := by
    rw [eq_map_characteristicFlow hφ hη₀ hη₁ hT hsol hτ,
      eq_map_characteristicFlow hφ hη₀ hη₁ hT hsol' hτ]
    exact hπ₀.map hZ_meas hZ'_meas
  have hW_edist : TauCeti.wassersteinEDist 2 (f τ) (f' τ) ≤
      ENNReal.ofReal K * TauCeti.wassersteinEDist 2 f₀ f₀' + ENNReal.ofReal B := by
    calc TauCeti.wassersteinEDist 2 (f τ) (f' τ)
        ≤ eLpNorm (fun p : PhaseSpace d × PhaseSpace d ↦ edist p.1 p.2) 2
            (π₀.map (Prod.map Z_τ Z'_τ)) := TauCeti.wassersteinEDist_le hπ_τ 2
      _ = eLpNorm (fun p : PhaseSpace d × PhaseSpace d ↦ edist (Z_τ p.1) (Z'_τ p.2)) 2 π₀ := by
          rw [eLpNorm_map_measure measurable_edist.aestronglyMeasurable
            (hZ_meas.prodMap hZ'_meas).aemeasurable]; rfl
      _ ≤ eLpNorm ((fun p : PhaseSpace d × PhaseSpace d ↦ ENNReal.ofReal K * edist p.1 p.2) +
            fun _ ↦ ENNReal.ofReal B) 2 π₀ :=
          eLpNorm_mono_eNorm (measurable_edist.comp (hZ_meas.prodMap hZ'_meas)).aestronglyMeasurable
            fun p ↦ by simpa only [Pi.add_apply, eNorm_eq_self] using hpt_dist p
      _ ≤ eLpNorm (fun p : PhaseSpace d × PhaseSpace d ↦ ENNReal.ofReal K * edist p.1 p.2) 2 π₀ +
            eLpNorm (fun _ : PhaseSpace d × PhaseSpace d ↦ ENNReal.ofReal B) 2 π₀ :=
          eLpNorm_add_le (by norm_num)
      _ = ENNReal.ofReal K * TauCeti.wassersteinEDist 2 f₀ f₀' + ENNReal.ofReal B := by
          rw [eLpNorm_const_mul_ennreal measurable_edist.aestronglyMeasurable, hπ₀_eq,
            eLpNorm_const' (ENNReal.ofReal B) two_ne_zero ENNReal.ofNat_ne_top]; simp
  have hne : ENNReal.ofReal K * TauCeti.wassersteinEDist 2 f₀ f₀' + ENNReal.ofReal B ≠ ⊤ :=
    ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hW0_ne_top, ENNReal.ofReal_ne_top⟩
  have hmono := ENNReal.toReal_mono hne hW_edist
  rwa [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hW0_ne_top)
    ENNReal.ofReal_ne_top, ENNReal.toReal_mul, ENNReal.toReal_ofReal hK_pos.le,
    ENNReal.toReal_ofReal hB_nn] at hmono

private lemma wasserstein_stability_tight {d : ℕ} {σ : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsFuzzyKernel σ φ) {η : ℝ} (hη₀ : 0 < η) (hη₁ : η ≤ 1) {T : ℝ} (hT : 0 ≤ T)
    {f₀ f₀' : Measure (PhaseSpace d)} {f f' : ℝ → Measure (PhaseSpace d)}
    (hsol : IsWeakFuzzySolution φ η T f₀ f) (hsol' : IsWeakFuzzySolution φ η T f₀' f')
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    (TauCeti.wassersteinEDist 2 (f t) (f' t)).toReal ≤
      Real.exp (((1 + 2 * fuzzyForceLipConst hφ η (max (diamV f₀) (diamV f₀'))) +
        fuzzyForceWassersteinConst hφ η (diamV f₀) (diamV f₀') *
          Real.exp ((1 + 2 * fuzzyForceLipConst hφ η (max (diamV f₀) (diamV f₀'))) * T)) * t) *
        (TauCeti.wassersteinEDist 2 f₀ f₀').toReal := by
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT⟩
  have : IsProbabilityMeasure f₀ := hsol.init_eq ▸ hsol.isProbabilityMeasure 0 h0_mem
  have : IsProbabilityMeasure f₀' := hsol'.init_eq ▸ hsol'.isProbabilityMeasure 0 h0_mem
  have hW0_ne_top : TauCeti.wassersteinEDist 2 f₀ f₀' ≠ ⊤ :=
    (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment measurable_edist
      (hsol.init_eq ▸ hsol.hasFiniteMoment_two 0 h0_mem)).mp
      (hsol'.init_eq ▸ hsol'.hasFiniteMoment_two 0 h0_mem)
  obtain ⟨π_init, hπ_init⟩ := TauCeti.exists_isCoupling_of_wassersteinEDist_ne_top hW0_ne_top
  obtain ⟨π₀, hπ₀, hπ₀_eq⟩ := TauCeti.exists_isCoupling_eLpNorm_eq_wassersteinEDist
    two_ne_zero ENNReal.ofNat_ne_top f₀ f₀' ⟨π_init, hπ_init⟩
  let W : ℝ → ℝ := fun s ↦ (TauCeti.wassersteinEDist 2 (f s) (f' s)).toReal
  have hW_cont := continuousOn_wassersteinTwo_toReal hsol hsol'
  set L₀ : ℝ := 1 + 2 * fuzzyForceLipConst hφ η (max (diamV f₀) (diamV f₀'))
  have hL₀_nn : 0 ≤ L₀ := by
    dsimp only [L₀]; linarith [fuzzyForceLipConst_pos hφ η (max (diamV f₀) (diamV f₀'))]
  set c₁ : ℝ := fuzzyForceWassersteinConst hφ η (diamV f₀) (diamV f₀')
  have hc₁_nn := (fuzzyForceWassersteinConst_pos hφ η (diamV f₀) (diamV f₀')).le
  set W₀ : ℝ := (TauCeti.wassersteinEDist 2 f₀ f₀').toReal
  let Φ : ℝ → ℝ := fun s ↦ Real.exp (-L₀ * s) * W s
  have hΦ_cont : ContinuousOn Φ (Set.Icc 0 T) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul hW_cont
  have hΦ_int_bound : ∀ τ ∈ Set.Icc 0 T,
      Φ τ ≤ W₀ + (c₁ * Real.exp (L₀ * T)) * ∫ s in (0 : ℝ)..τ, Φ s := by
    intro τ hτ
    have hW_real := wassersteinTwo_step_le hφ hη₀ hη₁ hT hsol hsol' hπ₀ hπ₀_eq hW0_ne_top hτ
    have hmul_exp : Real.exp (-L₀ * τ) * Real.exp (L₀ * τ) = 1 := by rw [← Real.exp_add]; simp
    have hΦ_le_W : Φ τ ≤ W₀ + c₁ * ∫ s in (0 : ℝ)..τ, W s :=
      (mul_le_mul_of_nonneg_left hW_real (Real.exp_pos (-L₀ * τ)).le).trans_eq (by
        calc Real.exp (-L₀ * τ) *
              (Real.exp (L₀ * τ) * W₀ + c₁ * Real.exp (L₀ * τ) * ∫ s in (0 : ℝ)..τ, W s)
            = (Real.exp (-L₀ * τ) * Real.exp (L₀ * τ)) * W₀ +
                c₁ * (Real.exp (-L₀ * τ) * Real.exp (L₀ * τ)) * ∫ s in (0 : ℝ)..τ, W s := by ring
          _ = W₀ + c₁ * ∫ s in (0 : ℝ)..τ, W s := by rw [hmul_exp, one_mul, mul_one])
    have hint_Φ : ∫ s in (0 : ℝ)..τ, W s ≤ Real.exp (L₀ * T) * ∫ s in (0 : ℝ)..τ, Φ s := by
      have hW_int : IntervalIntegrable W volume 0 τ :=
        (hW_cont.mono (Icc_subset_Icc_right hτ.2)).intervalIntegrable_of_Icc hτ.1
      have hΦ_int : IntervalIntegrable Φ volume 0 τ :=
        (hΦ_cont.mono (Icc_subset_Icc_right hτ.2)).intervalIntegrable_of_Icc hτ.1
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hτ.1 hW_int (hΦ_int.const_mul _) fun s hs ↦ ?_
      dsimp only [Φ]
      exact (by rw [← mul_assoc, ← Real.exp_add]; simp :
        W s = Real.exp (L₀ * s) * (Real.exp (-L₀ * s) * W s)).trans_le
        (mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hs.2.trans hτ.2) hL₀_nn))
          (mul_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg))
    have hmul_Φ := mul_le_mul_of_nonneg_left hint_Φ hc₁_nn; linarith
  have hgron := TauCeti.le_mul_exp_of_le_add_mul_integral hΦ_cont
    (mul_nonneg hc₁_nn (Real.exp_pos _).le) hΦ_int_bound t ht
  rw [sub_zero] at hgron
  have hm := mul_le_mul_of_nonneg_left hgron (Real.exp_pos (L₀ * t)).le
  rwa [show Real.exp (L₀ * t) * Φ t = W t by dsimp only [Φ]; rw [← mul_assoc, ← Real.exp_add]; simp,
    show Real.exp (L₀ * t) * (W₀ * Real.exp (c₁ * Real.exp (L₀ * T) * t)) =
      Real.exp ((L₀ + c₁ * Real.exp (L₀ * T)) * t) * W₀ by
      rw [mul_comm W₀, ← mul_assoc, ← Real.exp_add]; congr 2; ring] at hm

private lemma rate_le_stabRate {d : ℕ} {σ : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsFuzzyKernel σ φ) (η : ℝ) {T : ℝ} (hT : 0 ≤ T) (D₁ D₂ : ℝ) :
    2 * ((1 + 2 * fuzzyForceLipConst hφ η (max D₁ D₂)) +
      fuzzyForceWassersteinConst hφ η D₁ D₂ *
        Real.exp ((1 + 2 * fuzzyForceLipConst hφ η (max D₁ D₂)) * T)) ≤
    2 * characteristicStabConst hφ η D₁ D₂ +
      fuzzyForceWassersteinConst hφ η D₁ D₂ ^ 2 *
        Real.exp (2 * characteristicStabConst hφ η D₁ D₂ * T) := by
  set L₀ : ℝ := 1 + 2 * fuzzyForceLipConst hφ η (max D₁ D₂)
  set c₁ : ℝ := fuzzyForceWassersteinConst hφ η D₁ D₂
  set c₂ : ℝ := characteristicStabConst hφ η D₁ D₂
  have hL₀_pos : 0 < L₀ := by dsimp only [L₀]; linarith [fuzzyForceLipConst_pos hφ η (max D₁ D₂)]
  have hc₂_ge : L₀ ≤ c₂ := by dsimp only [L₀, c₂]; rw [characteristicStabConst_def]; linarith
  have hc₁_two := two_le_fuzzyForceWassersteinConst hφ η D₁ D₂
  have hmul : (2 * c₁) * Real.exp (L₀ * T) ≤ c₁ ^ 2 * Real.exp (2 * c₂ * T) :=
    mul_le_mul (by nlinarith) (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_pos _).le
      (by positivity)
  linarith

/-- **Linear $2$-Wasserstein stability** of weak fuzzy solutions on `[0, T]`. -/
theorem wasserstein_stability {d : ℕ} {σ : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsFuzzyKernel σ φ) {η : ℝ} (hη₀ : 0 < η) (hη₁ : η ≤ 1) {T : ℝ} (hT : 0 ≤ T)
    {f₀ f₀' : Measure (PhaseSpace d)} {f f' : ℝ → Measure (PhaseSpace d)}
    (hsol : IsWeakFuzzySolution φ η T f₀ f) (hsol' : IsWeakFuzzySolution φ η T f₀' f')
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    (TauCeti.wassersteinEDist 2 (f t) (f' t)).toReal ≤
      Real.exp ((2 * characteristicStabConst hφ η (diamV f₀) (diamV f₀') +
        fuzzyForceWassersteinConst hφ η (diamV f₀) (diamV f₀') ^ 2 *
          Real.exp (2 * characteristicStabConst hφ η (diamV f₀) (diamV f₀') * T)) * t) *
        (TauCeti.wassersteinEDist 2 f₀ f₀').toReal := by
  have hrate := rate_le_stabRate hφ η hT (diamV f₀) (diamV f₀')
  have hpos : 0 ≤ (1 + 2 * fuzzyForceLipConst hφ η (max (diamV f₀) (diamV f₀'))) +
      fuzzyForceWassersteinConst hφ η (diamV f₀) (diamV f₀') *
        Real.exp ((1 + 2 * fuzzyForceLipConst hφ η (max (diamV f₀) (diamV f₀'))) * T) := by
    have := fuzzyForceLipConst_pos hφ η (max (diamV f₀) (diamV f₀'))
    have := fuzzyForceWassersteinConst_pos hφ η (diamV f₀) (diamV f₀'); positivity
  exact (wasserstein_stability_tight hφ hη₀ hη₁ hT hsol hsol' ht).trans
    (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) ht.1)) ENNReal.toReal_nonneg)

/-- **Squared $2$-Wasserstein stability** of weak fuzzy solutions on `[0, T]`. -/
theorem wasserstein_sq_stability {d : ℕ} {σ : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsFuzzyKernel σ φ) {η : ℝ} (hη₀ : 0 < η) (hη₁ : η ≤ 1) {T : ℝ} (hT : 0 ≤ T)
    {f₀ f₀' : Measure (PhaseSpace d)} {f f' : ℝ → Measure (PhaseSpace d)}
    (hsol : IsWeakFuzzySolution φ η T f₀ f) (hsol' : IsWeakFuzzySolution φ η T f₀' f')
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    (TauCeti.wassersteinEDist 2 (f t) (f' t)).toReal ^ 2 ≤
      Real.exp ((2 * characteristicStabConst hφ η (diamV f₀) (diamV f₀') +
        fuzzyForceWassersteinConst hφ η (diamV f₀) (diamV f₀') ^ 2 *
          Real.exp (2 * characteristicStabConst hφ η (diamV f₀) (diamV f₀') * T)) * t) *
        (TauCeti.wassersteinEDist 2 f₀ f₀').toReal ^ 2 := by
  have htight := wasserstein_stability_tight hφ hη₀ hη₁ hT hsol hsol' ht
  have hrate := rate_le_stabRate hφ η hT (diamV f₀) (diamV f₀')
  set R : ℝ := (1 + 2 * fuzzyForceLipConst hφ η (max (diamV f₀) (diamV f₀'))) +
    fuzzyForceWassersteinConst hφ η (diamV f₀) (diamV f₀') *
      Real.exp ((1 + 2 * fuzzyForceLipConst hφ η (max (diamV f₀) (diamV f₀'))) * T)
  have hexp_sq : (Real.exp (R * t)) ^ 2 = Real.exp ((2 * R) * t) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  exact ((pow_le_pow_left₀ ENNReal.toReal_nonneg htight 2).trans_eq
    (by rw [mul_pow, hexp_sq])).trans
    (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hrate ht.1)) (sq_nonneg _))

/-- **Uniform-in-time `sSup` $2$-Wasserstein stability** on `Set.Icc 0 T`. -/
theorem sSup_wasserstein_stability {d : ℕ} {σ : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsFuzzyKernel σ φ) {η : ℝ} (hη₀ : 0 < η) (hη₁ : η ≤ 1) {T : ℝ} (hT : 0 ≤ T)
    {f₀ f₀' : Measure (PhaseSpace d)} {f f' : ℝ → Measure (PhaseSpace d)}
    (hsol : IsWeakFuzzySolution φ η T f₀ f) (hsol' : IsWeakFuzzySolution φ η T f₀' f') :
    sSup ((fun t ↦ (TauCeti.wassersteinEDist 2 (f t) (f' t)).toReal) '' Set.Icc 0 T) ≤
      Real.exp ((2 * characteristicStabConst hφ η (diamV f₀) (diamV f₀') +
        fuzzyForceWassersteinConst hφ η (diamV f₀) (diamV f₀') ^ 2 *
          Real.exp (2 * characteristicStabConst hφ η (diamV f₀) (diamV f₀') * T)) * T) *
        (TauCeti.wassersteinEDist 2 f₀ f₀').toReal := by
  refine csSup_le ((Set.nonempty_Icc.mpr hT).image _) ?_
  rintro _ ⟨t, ht, rfl⟩
  have hrate_nn : 0 ≤ 2 * characteristicStabConst hφ η (diamV f₀) (diamV f₀') +
      fuzzyForceWassersteinConst hφ η (diamV f₀) (diamV f₀') ^ 2 *
        Real.exp (2 * characteristicStabConst hφ η (diamV f₀) (diamV f₀') * T) := by
    have hc₂ := characteristicStabConst_pos hφ η (diamV f₀) (diamV f₀'); positivity
  exact (wasserstein_stability hφ hη₀ hη₁ hT hsol hsol' ht).trans
    (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hrate_nn)) ENNReal.toReal_nonneg)

/-- **Uniqueness of weak fuzzy solutions**: any two weak solutions sharing the same initial
measure `f₀` agree at every `t ∈ [0, T]`. -/
theorem IsWeakFuzzySolution.eq_of_init_eq {d : ℕ} {σ : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsFuzzyKernel σ φ) {η : ℝ} (hη₀ : 0 < η) (hη₁ : η ≤ 1) {T : ℝ} (hT : 0 ≤ T)
    {f₀ : Measure (PhaseSpace d)} {f f' : ℝ → Measure (PhaseSpace d)}
    (hsol : IsWeakFuzzySolution φ η T f₀ f) (hsol' : IsWeakFuzzySolution φ η T f₀ f')
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) : f t = f' t := by
  have hstab := wasserstein_stability hφ hη₀ hη₁ hT hsol hsol' ht
  rw [TauCeti.wassersteinEDist_self, ENNReal.toReal_zero, mul_zero] at hstab
  have : IsProbabilityMeasure (f t) := hsol.isProbabilityMeasure t ht
  have : IsProbabilityMeasure (f' t) := hsol'.isProbabilityMeasure t ht
  have hne_top : TauCeti.wassersteinEDist 2 (f t) (f' t) ≠ ⊤ :=
    (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment measurable_edist
      (hsol.hasFiniteMoment_two t ht)).mp (hsol'.hasFiniteMoment_two t ht)
  have hW_zero : TauCeti.wassersteinEDist 2 (f t) (f' t) = 0 :=
    (ENNReal.toReal_eq_zero_iff _).mp (le_antisymm hstab ENNReal.toReal_nonneg)
      |>.resolve_right hne_top
  exact TauCeti.eq_of_wassersteinEDist_eq_zero two_ne_zero (f t) (f' t) hW_zero

end WassersteinStability

end Papers.arxiv_2210_05319

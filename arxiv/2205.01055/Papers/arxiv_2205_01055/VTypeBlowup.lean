module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Pierre Eckmann, Farbod Hassani, Hatem
   Zaag, "Instabilities Appearing in Cosmological Effective Field theories: When and How?",
   arXiv:2205.01055, https://arxiv.org/abs/2205.01055 (DOI:
   https://doi.org/10.1088/1361-6544/ace769). Original paper copyright (c) 2022-2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2205_01055.CurvatureODE

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.SecondOrder

/-!
# V-Type Curvature Blowup for the Zero-Dispersion Cosmological Wave Equation

Formalization of Section 2 and Appendix A of Eckmann,
Hassani, and Zaag (`main.tex`) for the $\beta = 0$ nonlinear
cosmological wave equation $\partial_t^2 u = \alpha (\partial_x u)^2$.

## Main declarations

- **Integral representation and spatial translation invariance**:
  `Papers.arxiv_2205_01055.eq_integral_of_isCosmologicalWaveSolBefore_zero_beta`,
  `Papers.arxiv_2205_01055.isCosmologicalWaveSolBefore_zero_beta_iff_integral`,
  `Papers.arxiv_2205_01055.isCosmologicalWaveSolBefore_translate_iff`,
  `Papers.arxiv_2205_01055.isGlobalCosmologicalWaveSol_translate_iff`.
- **Critical-point curvature ODE reduction and energy conservation**:
  `Papers.arxiv_2205_01055.contDiff_initial_data_of_sol`,
  `Papers.arxiv_2205_01055.deriv_space_integral_eq_of_sol`,
  `Papers.arxiv_2205_01055.deriv_deriv_space_integral_eq_of_sol`,
  `Papers.arxiv_2205_01055.critical_point_coupled_odes_of_sol`,
  `Papers.arxiv_2205_01055.deriv_space_zero_of_critical_point`,
  `Papers.arxiv_2205_01055.curvature_ode_and_energy_of_critical_point`.
- **Source-divergence counterexamples**:
  `Papers.arxiv_2205_01055.erratum_turning_time_zero_energy_disproof`,
  `Papers.arxiv_2205_01055.erratum_turning_time_field_velocity_disproof`.
- **V-type curvature blowup dichotomy and scaling bounds**:
  `Papers.arxiv_2205_01055.curvature_blowup_of_pos_vel`,
  `Papers.arxiv_2205_01055.curvature_turning_and_blowup_of_neg_vel_ne_zero`,
  `Papers.arxiv_2205_01055.curvature_decay_of_neg_vel_energy_eq_zero`,
  `Papers.arxiv_2205_01055.curvature_blowup_of_zero_vel`,
  `Papers.arxiv_2205_01055.curvature_eq_zero_of_zero_curvatures`,
  `Papers.arxiv_2205_01055.lifespan_le_scaling_of_zero_disp_curvature`,
  `Papers.arxiv_2205_01055.vTypeBlowupTime_zero_left_le_of_max_critical_point`,
  `Papers.arxiv_2205_01055.lifespan_le_of_max_critical_point`.

## Source correspondence

`main.tex` (`arXiv:2205.01055`):
- `\label{eq:peteralpha}` (lines 387–394):
  `eq_integral_of_isCosmologicalWaveSolBefore_zero_beta`,
  `isCosmologicalWaveSolBefore_zero_beta_iff_integral`.
- Lines 398–402 and Remark 2.3 (lines 445–452):
  `isCosmologicalWaveSolBefore_translate_iff`, `isGlobalCosmologicalWaveSol_translate_iff`,
  `vTypeBlowupTime_zero_left_le_of_max_critical_point`, `lifespan_le_of_max_critical_point`.
- `\label{a:hatem}`,
  `\label{energyalpha}` (lines 616–674):
  `contDiff_initial_data_of_sol`, `deriv_space_integral_eq_of_sol`,
  `deriv_deriv_space_integral_eq_of_sol`, `critical_point_coupled_odes_of_sol`,
  `deriv_space_zero_of_critical_point`, `curvature_ode_and_energy_of_critical_point`.
- `\label{prop:peteralpha}` (lines 405–431, 678–717), `\label{rem2d2}` (lines 437–444), and
  Remark 2.4 (lines 453–459):
  `curvature_blowup_of_pos_vel`, `curvature_turning_and_blowup_of_neg_vel_ne_zero`,
  `curvature_decay_of_neg_vel_energy_eq_zero`, `curvature_blowup_of_zero_vel`,
  `curvature_eq_zero_of_zero_curvatures`, `lifespan_le_scaling_of_zero_disp_curvature`.

## Formalization notes

1. **Zero-energy turning time (`main.tex` lines 418–426, `\label{prop:peteralpha}` (ii))**:
   Line 426 asserts divergence after turning unless $c = 0$, while lines 418–423 assert turning
   in finite time $t_-$ for every $g''(0) < 0$; when $c = 0$ and $g''(0) < 0$, $t_-$ diverges
   and the exact global solution $u(t, x) = \frac{1}{2 (t + 1)^2} x^2$ ($\alpha = 3$) satisfies
   $u_{xx}(t, 0) > 0 = b_*$ for all $t \ge 0$ (`erratum_turning_time_zero_energy_disproof`).
2. **Field velocity at the turning time (`main.tex` line 424, `\label{prop:peteralpha}` (ii))**:
   Line 424 writes $u_t(0, t_-) = 0$ instead of $\dot{b}(t_-) = u_{txx}(0, t_-) = 0$; at
   $\alpha = 1$, $f = 0$, $g(x) = 1 - \frac{1}{2} x^2$, the field satisfies $u_t(t_-, 0) = 1 \ne 0$
   (`erratum_turning_time_field_velocity_disproof`).
-/

public section

noncomputable section

namespace Papers.arxiv_2205_01055

open Filter Function MeasureTheory Set intervalIntegral
open scoped ContDiff Topology

/-! ### 1. Integral Representation and Spatial Translation Invariance -/

section IntegralEquivalence

private lemma uniqueDiffOn_slab {T : ℝ} : UniqueDiffOn ℝ (Ico 0 T ×ˢ (univ : Set ℝ)) :=
  (uniqueDiffOn_Ico 0 T).prod uniqueDiffOn_univ

private lemma hasDerivWithinAt_time_of_contDiffOn {T : ℝ} {u : ℝ → ℝ → ℝ}
    (hc1 : ContDiffOn ℝ 1 (uncurry u) (Ico 0 T ×ˢ univ)) (x : ℝ) {s : ℝ} (hs : s ∈ Ico 0 T) :
    HasDerivWithinAt (fun r ↦ u r x)
      (fderivWithin ℝ (uncurry u) (Ico 0 T ×ˢ univ) (s, x) (1, 0)) (Ico 0 T) s := by
  have hd : HasFDerivWithinAt (uncurry u)
      (fderivWithin ℝ (uncurry u) (Ico 0 T ×ˢ univ) (s, x)) (Ico 0 T ×ˢ univ) (s, x) :=
    (hc1.differentiableOn one_ne_zero (s, x) ⟨hs, trivial⟩).hasFDerivWithinAt
  have hm : HasFDerivWithinAt (fun r : ℝ ↦ (r, x)) (.inl ℝ ℝ ℝ) (Ico 0 T) s :=
    (hasFDerivAt_prodMk_left s x).hasFDerivWithinAt
  have hcomp := hd.comp (f := fun r : ℝ ↦ (r, x)) s hm (fun _ hr ↦ ⟨hr, trivial⟩)
  simpa [Function.comp_def] using hcomp.hasDerivWithinAt

private lemma hasDerivAt_space_of_contDiffOn {T : ℝ} {u : ℝ → ℝ → ℝ}
    (hc1 : ContDiffOn ℝ 1 (uncurry u) (Ico 0 T ×ˢ univ)) {s : ℝ} (hs : s ∈ Ico 0 T) (x : ℝ) :
    HasDerivAt (u s) (fderivWithin ℝ (uncurry u) (Ico 0 T ×ˢ univ) (s, x) (0, 1)) x := by
  have hd : HasFDerivWithinAt (uncurry u)
      (fderivWithin ℝ (uncurry u) (Ico 0 T ×ˢ univ) (s, x)) (Ico 0 T ×ˢ univ) (s, x) :=
    (hc1.differentiableOn one_ne_zero (s, x) ⟨hs, trivial⟩).hasFDerivWithinAt
  have hm : HasFDerivWithinAt (fun y : ℝ ↦ (s, y)) (.inr ℝ ℝ ℝ) univ x :=
    (hasFDerivAt_prodMk_right s x).hasFDerivWithinAt
  have hcomp := hd.comp x hm (fun _ _ ↦ ⟨hs, trivial⟩)
  rw [hasFDerivWithinAt_univ] at hcomp
  simpa [Function.comp_def] using hcomp.hasDerivAt

private lemma continuousOn_deriv_space_of_contDiffOn {T : ℝ} {u : ℝ → ℝ → ℝ}
    (hc1 : ContDiffOn ℝ 1 (uncurry u) (Ico 0 T ×ˢ univ)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (u p.1) p.2) (Ico 0 T ×ˢ univ) := by
  let S : Set (ℝ × ℝ) := Ico 0 T ×ˢ univ
  have hf : ContinuousOn (fun p : ℝ × ℝ ↦ fderivWithin ℝ (uncurry u) S p (0, 1)) S :=
    (hc1.continuousOn_fderivWithin uniqueDiffOn_slab le_rfl).clm_apply continuousOn_const
  exact hf.congr fun p hp ↦ (hasDerivAt_space_of_contDiffOn hc1 hp.1 p.2).deriv

private lemma continuousOn_intervalIntegral_clamp {ψ : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hψ : ContinuousOn ψ (Ico 0 T)) :
    ∀ t ∈ Ico 0 T, HasDerivWithinAt (fun r ↦ ∫ τ in (0 : ℝ)..r, ψ τ) (ψ t) (Ico 0 T) t := by
  intro t ht
  let t₁ : ℝ := (t + T) / 2
  have htt₁ : t < t₁ := by dsimp [t₁]; linarith [ht.2]
  have ht₁T : t₁ < T := by dsimp [t₁]; linarith [ht.2]
  let ψ' : ℝ → ℝ := fun s ↦ ψ (max 0 (min s t₁))
  have hmaps : ∀ s : ℝ, max 0 (min s t₁) ∈ Ico 0 T := fun s ↦
    ⟨le_max_left _ _, max_lt hT ((min_le_right _ _).trans_lt ht₁T)⟩
  have hψ'_cont : Continuous ψ' :=
    hψ.comp_continuous (continuous_const.max (continuous_id.min continuous_const)) hmaps
  have hderiv : HasDerivAt (fun r ↦ ∫ τ in (0 : ℝ)..r, ψ' τ) (ψ' t) t :=
    (hψ'_cont.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hψ't : ψ' t = ψ t := by
    dsimp [ψ']; rw [min_eq_left htt₁.le, max_eq_right ht.1]
  rw [hψ't] at hderiv
  have heq : (fun r ↦ ∫ τ in (0 : ℝ)..r, ψ' τ) =ᶠ[𝓝[Ico 0 T] t]
      fun r ↦ ∫ τ in (0 : ℝ)..r, ψ τ := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds htt₁)] with r hr0 hr1
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [uIcc_of_le hr0.1] at hτ
    dsimp [ψ']
    rw [min_eq_left (hτ.2.trans hr1.le), max_eq_right hτ.1]
  exact hderiv.hasDerivWithinAt.congr_of_eventuallyEq heq.symm (by
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [uIcc_of_le ht.1] at hτ
    dsimp [ψ']; rw [min_eq_left (hτ.2.trans htt₁.le), max_eq_right hτ.1])

/-- **Integral equation of the zero-dispersion cosmological wave equation.** Every classical
solution of $\partial_t^2 u = \alpha (\partial_x u)^2$ on $[0, T) \times \mathbb{R}$ satisfies
$u(t, x) = f(x) + g(x) t + \alpha \int_0^t \int_0^\tau (\partial_x u(\tau', x))^2 \,
\mathrm{d}\tau'\,\mathrm{d}\tau$. -/
theorem eq_integral_of_isCosmologicalWaveSolBefore_zero_beta {α T : ℝ} {f g : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} (hsol : IsCosmologicalWaveSolBefore α 0 T f g u) :
    ∀ t ∈ Ico 0 T, ∀ x : ℝ,
      u t x = f x + g x * t +
        α * ∫ τ in (0 : ℝ)..t, ∫ τ' in (0 : ℝ)..τ, (deriv (u τ') x) ^ 2 := by
  obtain ⟨hT, hc1, hc2, hf0, hg0, hpde⟩ := isCosmologicalWaveSolBefore_iff.1 hsol
  let S : Set (ℝ × ℝ) := Ico 0 T ×ˢ univ
  intro t ht x
  let w : ℝ → ℝ := fun s ↦ fderivWithin ℝ (uncurry u) S (s, x) (1, 0)
  have hw_cont : ContinuousOn w (Ico 0 T) :=
    ((hc1.continuousOn_fderivWithin uniqueDiffOn_slab le_rfl).clm_apply continuousOn_const).comp
      (continuous_id.prodMk continuous_const).continuousOn fun _ hs ↦ ⟨hs, trivial⟩
  have hux_cont : ContinuousOn (fun s ↦ deriv (u s) x) (Ico 0 T) :=
    (continuousOn_deriv_space_of_contDiffOn hc1).comp
      (continuous_id.prodMk continuous_const).continuousOn fun _ hs ↦ ⟨hs, trivial⟩
  have hw0 : w 0 = g x := by
    have h1 := hasDerivWithinAt_time_of_contDiffOn hc1 x ⟨le_rfl, hT⟩
    have h2 := (hg0 x).mono (fun _ h ↦ h.1 : Ico 0 T ⊆ Ici 0)
    exact (uniqueDiffOn_Ico 0 T 0 ⟨le_rfl, hT⟩).eq_deriv (Ico 0 T) h1 h2
  have hw_Ioo : ∀ s ∈ Ioo 0 T, w s = deriv (fun r ↦ u r x) s := fun s hs ↦
    ((hasDerivWithinAt_time_of_contDiffOn hc1 x (Ioo_subset_Ico_self hs)).hasDerivAt
      (Ico_mem_nhds_iff.2 hs)).deriv.symm
  have hw_deriv : ∀ s ∈ Ioo 0 T, HasDerivAt w (α * (deriv (u s) x) ^ 2) s := by
    intro s hs
    have hφ2 : ContDiffOn ℝ 2 (fun r ↦ u r x) (Ioo 0 T) :=
      hc2.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun _ hr ↦ ⟨hr, trivial⟩
    have hφ'1 : ContDiffOn ℝ 1 (deriv (fun r ↦ u r x)) (Ioo 0 T) :=
      hφ2.deriv_of_isOpen isOpen_Ioo (by norm_num)
    have hd : HasDerivAt (deriv (fun r ↦ u r x)) (deriv (deriv (fun r ↦ u r x)) s) s :=
      ((hφ'1.differentiableOn one_ne_zero s hs).differentiableAt
        (isOpen_Ioo.mem_nhds hs)).hasDerivAt
    have hev : deriv (fun r ↦ u r x) =ᶠ[𝓝 s] w := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr using (hw_Ioo r hr).symm
    have hpe := hpde s hs x
    rw [zero_mul, add_zero] at hpe
    rw [hpe] at hd
    exact hd.congr_of_eventuallyEq hev.symm
  have hw_eq : ∀ τ ∈ Ico 0 T, w τ = g x + α * ∫ τ' in (0 : ℝ)..τ, (deriv (u τ') x) ^ 2 := by
    intro τ hτ
    have hint : IntervalIntegrable (fun s ↦ α * (deriv (u s) x) ^ 2) volume 0 τ :=
      (continuousOn_const.mul ((hux_cont.mono (Icc_subset_Ico_right hτ.2)).pow 2)
        ).intervalIntegrable_of_Icc hτ.1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hτ.1
      (hw_cont.mono (Icc_subset_Ico_right hτ.2))
      (fun s hs ↦ hw_deriv s ⟨hs.1, hs.2.trans hτ.2⟩) hint
    rw [hw0, intervalIntegral.integral_const_mul] at hftc
    linarith
  have hu_cont : ContinuousOn (fun r ↦ u r x) (Icc 0 t) :=
    fun r hr ↦ (hasDerivWithinAt_time_of_contDiffOn hc1 x
      ⟨hr.1, hr.2.trans_lt ht.2⟩).continuousWithinAt.mono (Icc_subset_Ico_right ht.2)
  have hu_deriv : ∀ τ ∈ Ioo 0 t, HasDerivAt (fun r ↦ u r x) (w τ) τ := fun τ hτ ↦
    (hasDerivWithinAt_time_of_contDiffOn hc1 x ⟨hτ.1.le, hτ.2.trans ht.2⟩).hasDerivAt
      (Ico_mem_nhds_iff.2 ⟨hτ.1, hτ.2.trans ht.2⟩)
  have hftc2 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hu_cont hu_deriv
    ((hw_cont.mono (Icc_subset_Ico_right ht.2)).intervalIntegrable_of_Icc ht.1)
  have hcongr : ∫ τ in (0 : ℝ)..t, w τ =
      ∫ τ in (0 : ℝ)..t, (g x + α * ∫ τ' in (0 : ℝ)..τ, (deriv (u τ') x) ^ 2) := by
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [uIcc_of_le ht.1] at hτ
    exact hw_eq τ ⟨hτ.1, hτ.2.trans_lt ht.2⟩
  have hprim_Ico : ContinuousOn (fun τ ↦ α * ∫ τ' in (0 : ℝ)..τ, (deriv (u τ') x) ^ 2)
      (Ico 0 T) :=
    continuousOn_const.mul fun τ hτ ↦
      (continuousOn_intervalIntegral_clamp hT (hux_cont.pow 2) τ hτ).continuousWithinAt
  have hprim_cont : ContinuousOn (fun τ ↦ α * ∫ τ' in (0 : ℝ)..τ, (deriv (u τ') x) ^ 2)
      (Icc 0 t) :=
    hprim_Ico.mono (Icc_subset_Ico_right ht.2)
  rw [hftc2, hf0 x] at hcongr
  rw [intervalIntegral.integral_add intervalIntegrable_const
    (hprim_cont.intervalIntegrable_of_Icc ht.1),
    intervalIntegral.integral_const, smul_eq_mul, sub_zero,
    intervalIntegral.integral_const_mul] at hcongr
  linarith

/-- **Integral equation characterization when $\beta = 0$.** Given $T > 0$ and $C^1([0, T) \times
\mathbb{R}) \cap C^2((0, T) \times \mathbb{R})$ regularity, `u` is a classical solution of
$\partial_t^2 u = \alpha (\partial_x u)^2$ with Cauchy data `(f, g)` if and only if it solves
the Volterra double-integral equation. -/
theorem isCosmologicalWaveSolBefore_zero_beta_iff_integral {α T : ℝ} {f g : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} (hT : 0 < T)
    (hc1 : ContDiffOn ℝ 1 (uncurry u) (Ico 0 T ×ˢ univ))
    (hc2 : ContDiffOn ℝ 2 (uncurry u) (Ioo 0 T ×ˢ univ)) :
    IsCosmologicalWaveSolBefore α 0 T f g u ↔
      ∀ t ∈ Ico 0 T, ∀ x : ℝ,
        u t x = f x + g x * t +
          α * ∫ τ in (0 : ℝ)..t, ∫ τ' in (0 : ℝ)..τ, (deriv (u τ') x) ^ 2 := by
  refine ⟨eq_integral_of_isCosmologicalWaveSolBefore_zero_beta, fun hint ↦ ?_⟩
  refine isCosmologicalWaveSolBefore_iff.2 ⟨hT, hc1, hc2, fun x ↦ ?_, fun x ↦ ?_, fun t ht x ↦ ?_⟩
  · simpa using hint 0 ⟨le_rfl, hT⟩ x
  · have hux_cont : ContinuousOn (fun s ↦ (deriv (u s) x) ^ 2) (Ico 0 T) :=
      ((continuousOn_deriv_space_of_contDiffOn hc1).comp
        (continuous_id.prodMk continuous_const).continuousOn fun _ hs ↦ ⟨hs, trivial⟩).pow 2
    let φ : ℝ → ℝ := fun τ ↦ ∫ τ' in (0 : ℝ)..τ, (deriv (u τ') x) ^ 2
    have hφ_cont : ContinuousOn φ (Ico 0 T) := fun τ hτ ↦
      (continuousOn_intervalIntegral_clamp hT hux_cont τ hτ).continuousWithinAt
    have hI := continuousOn_intervalIntegral_clamp hT hφ_cont 0 ⟨le_rfl, hT⟩
    have hI' : HasDerivWithinAt (fun t ↦ f x + g x * t + α * ∫ τ in (0 : ℝ)..t, φ τ)
        (g x) (Ico 0 T) 0 := by
      have hlin : HasDerivWithinAt (fun t : ℝ ↦ f x + g x * t) (g x) (Ico 0 T) 0 := by
        simpa using ((hasDerivWithinAt_id (0 : ℝ) (Ico 0 T)).const_mul (g x)).const_add (f x)
      simpa [φ] using hlin.fun_add (hI.const_mul α)
    have heq : (fun t ↦ f x + g x * t + α * ∫ τ in (0 : ℝ)..t, φ τ) =ᶠ[𝓝[Ico 0 T] 0]
        fun t ↦ u t x := by
      filter_upwards [self_mem_nhdsWithin] with t ht using (hint t ht x).symm
    have h0 := hI'.congr_of_eventuallyEq heq.symm (by simpa using hint 0 ⟨le_rfl, hT⟩ x)
    exact h0.mono_of_mem_nhdsWithin (Ico_mem_nhdsGE hT)
  · have hux_cont : ContinuousOn (fun s ↦ (deriv (u s) x) ^ 2) (Ico 0 T) :=
      ((continuousOn_deriv_space_of_contDiffOn hc1).comp
        (continuous_id.prodMk continuous_const).continuousOn fun _ hs ↦ ⟨hs, trivial⟩).pow 2
    let φ : ℝ → ℝ := fun τ ↦ ∫ τ' in (0 : ℝ)..τ, (deriv (u τ') x) ^ 2
    have hφ_cont : ContinuousOn φ (Ico 0 T) := fun τ hτ ↦
      (continuousOn_intervalIntegral_clamp hT hux_cont τ hτ).continuousWithinAt
    have hφ_d : ∀ s ∈ Ioo 0 T, HasDerivAt φ ((deriv (u s) x) ^ 2) s := fun s hs ↦
      (continuousOn_intervalIntegral_clamp hT hux_cont s (Ioo_subset_Ico_self hs)).hasDerivAt
        (Ico_mem_nhds_iff.2 hs)
    have hI_d : ∀ s ∈ Ioo 0 T,
        HasDerivAt (fun r ↦ f x + g x * r + α * ∫ τ in (0 : ℝ)..r, φ τ)
          (g x + α * φ s) s := by
      intro s hs
      have hJ : HasDerivAt (fun r ↦ ∫ τ in (0 : ℝ)..r, φ τ) (φ s) s :=
        (continuousOn_intervalIntegral_clamp hT hφ_cont s (Ioo_subset_Ico_self hs)).hasDerivAt
          (Ico_mem_nhds_iff.2 hs)
      have hlin : HasDerivAt (fun r : ℝ ↦ f x + g x * r) (g x) s := by
        simpa using ((hasDerivAt_id s).const_mul (g x)).const_add (f x)
      exact hlin.fun_add (hJ.const_mul α)
    have hderiv1 : deriv (fun r ↦ u r x) =ᶠ[𝓝 t] fun s ↦ g x + α * φ s := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      have h1 : (fun r ↦ u r x) =ᶠ[𝓝 s]
          fun r ↦ f x + g x * r + α * ∫ τ in (0 : ℝ)..r, φ τ := by
        filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr
        exact hint r (Ioo_subset_Ico_self hr) x
      exact h1.deriv_eq.trans (hI_d s hs).deriv
    have hderiv2 : HasDerivAt (fun s ↦ g x + α * φ s) (α * (deriv (u t) x) ^ 2) t := by
      simpa using ((hφ_d t ht).const_mul α).const_add (g x)
    rw [hderiv1.deriv_eq, hderiv2.deriv, zero_mul, add_zero]

private lemma contDiffOn_translate_slab_iff {k : WithTop ℕ∞} {I : Set ℝ} {u : ℝ → ℝ → ℝ}
    (x₀ : ℝ) :
    ContDiffOn ℝ k (uncurry fun t x ↦ u t (x + x₀)) (I ×ˢ univ) ↔
      ContDiffOn ℝ k (uncurry u) (I ×ˢ univ) := by
  refine ⟨fun hc ↦ ?_, fun hc ↦ hc.comp
    (contDiff_fst.prodMk (contDiff_snd.add contDiff_const)).contDiffOn
    fun _ hp ↦ ⟨hp.1, trivial⟩⟩
  have heq : uncurry u = fun p : ℝ × ℝ ↦ (uncurry fun t x ↦ u t (x + x₀)) (p.1, p.2 + (-x₀)) := by
    ext ⟨t, y⟩; simp
  rw [heq]
  exact hc.comp (contDiff_fst.prodMk (contDiff_snd.add contDiff_const)).contDiffOn
    fun _ hp ↦ ⟨hp.1, trivial⟩

private lemma pde_translate_pointwise (α β x₀ : ℝ) (u : ℝ → ℝ → ℝ) (t x : ℝ) :
    (deriv (fun s ↦ deriv (fun r ↦ u r (x + x₀)) s) t =
      α * (deriv (fun y ↦ u t (y + x₀)) x) ^ 2 +
        β * deriv (deriv fun y ↦ u t (y + x₀)) x) ↔
      deriv (fun s ↦ deriv (fun r ↦ u r (x + x₀)) s) t =
        α * (deriv (u t) (x + x₀)) ^ 2 + β * deriv (deriv (u t)) (x + x₀) := by
  have hx1 : deriv (fun y ↦ u t (y + x₀)) = fun y ↦ deriv (u t) (y + x₀) :=
    funext fun y ↦ deriv_comp_add_const (u t) x₀ y
  have hx2 : deriv (deriv (fun y ↦ u t (y + x₀))) x = deriv (deriv (u t)) (x + x₀) := by
    rw [hx1, deriv_comp_add_const]
  rw [hx2, hx1]

/-- **Spatial translation invariance on finite slabs.** Translating `x ↦ x + x₀` preserves
`IsCosmologicalWaveSolBefore α β T` for all parameters `α, β, T, x₀`. -/
theorem isCosmologicalWaveSolBefore_translate_iff (α β T x₀ : ℝ) (f g : ℝ → ℝ)
    (u : ℝ → ℝ → ℝ) :
    IsCosmologicalWaveSolBefore α β T (fun x ↦ f (x + x₀)) (fun x ↦ g (x + x₀))
        (fun t x ↦ u t (x + x₀)) ↔
      IsCosmologicalWaveSolBefore α β T f g u := by
  rw [isCosmologicalWaveSolBefore_iff, isCosmologicalWaveSolBefore_iff,
    contDiffOn_translate_slab_iff x₀, contDiffOn_translate_slab_iff x₀]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr ⟨fun h y ↦ by simpa using h (y - x₀), fun h x ↦ h (x + x₀)⟩
      (and_congr ⟨fun h y ↦ by simpa using h (y - x₀), fun h x ↦ h (x + x₀)⟩
        (forall₂_congr fun t _ ↦ ?_))
  refine ⟨fun h y ↦ ?_, fun h x ↦ (pde_translate_pointwise α β x₀ u t x).2 (h (x + x₀))⟩
  simpa using (pde_translate_pointwise α β x₀ u t (y - x₀)).1 (h (y - x₀))

/-- **Global spatial translation invariance.** Translating `x ↦ x + x₀` preserves
`IsGlobalCosmologicalWaveSol α β` for all parameters `α, β, x₀`. -/
theorem isGlobalCosmologicalWaveSol_translate_iff (α β x₀ : ℝ) (f g : ℝ → ℝ)
    (u : ℝ → ℝ → ℝ) :
    IsGlobalCosmologicalWaveSol α β (fun x ↦ f (x + x₀)) (fun x ↦ g (x + x₀))
        (fun t x ↦ u t (x + x₀)) ↔
      IsGlobalCosmologicalWaveSol α β f g u := by
  rw [isGlobalCosmologicalWaveSol_iff, isGlobalCosmologicalWaveSol_iff,
    contDiffOn_translate_slab_iff x₀, contDiffOn_translate_slab_iff x₀]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr ⟨fun h y ↦ by simpa using h (y - x₀), fun h x ↦ h (x + x₀)⟩
      (and_congr ⟨fun h y ↦ by simpa using h (y - x₀), fun h x ↦ h (x + x₀)⟩
        (forall₂_congr fun t _ ↦ ?_))
  refine ⟨fun h y ↦ ?_, fun h x ↦ (pde_translate_pointwise α β x₀ u t x).2 (h (x + x₀))⟩
  simpa using (pde_translate_pointwise α β x₀ u t (y - x₀)).1 (h (y - x₀))

end IntegralEquivalence

/-! ### 2. Critical-Point Curvature ODE Reduction -/

section CriticalPointODE

private lemma continuousOn_intervalIntegral_prod {H : ℝ → ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hH : ContinuousOn (fun p : ℝ × ℝ ↦ H p.1 p.2) (univ ×ˢ Icc 0 t)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ ∫ τ' in (0 : ℝ)..p.2, H p.1 τ') (univ ×ˢ Icc 0 t) := by
  intro ⟨x₀, τ₀⟩ hx₀
  rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  let K : Set ℝ := Metric.closedBall x₀ 1
  have hK_compact : IsCompact (K ×ˢ Icc 0 t) := (isCompact_closedBall x₀ 1).prod isCompact_Icc
  have hH_sub : ContinuousOn (fun p : ℝ × ℝ ↦ H p.1 p.2) (K ×ˢ Icc 0 t) :=
    hH.mono (prod_mono (subset_univ K) Subset.rfl)
  obtain ⟨M₀, hM₀⟩ := hK_compact.exists_bound_of_continuousOn hH_sub
  let M : ℝ := max M₀ 0
  have hM : ∀ p ∈ K ×ˢ Icc 0 t, ‖H p.1 p.2‖ ≤ M := fun p hp ↦ (hM₀ p hp).trans (le_max_left _ _)
  have huc : UniformContinuousOn (fun p : ℝ × ℝ ↦ H p.1 p.2) (K ×ˢ Icc 0 t) :=
    hK_compact.uniformContinuousOn_of_continuous hH_sub
  obtain ⟨δ₂, hδ₂, huc_bound⟩ := Metric.uniformContinuousOn_iff.1 huc
    (ε / (2 * (t + 1))) (by positivity)
  let δ : ℝ := min 1 (min (ε / (2 * (M + 1))) δ₂)
  have hδ : 0 < δ := lt_min one_pos (lt_min (by positivity) hδ₂)
  refine ⟨δ, hδ, fun ⟨x, τ⟩ hx hdist ↦ ?_⟩
  have hxK : x ∈ K := Metric.mem_closedBall.2 ((le_max_left _ _).trans
    (hdist.le.trans (min_le_left _ _)))
  have hx₀K : x₀ ∈ K := Metric.mem_closedBall_self zero_le_one
  have hτ_diff : |τ - τ₀| < ε / (2 * (M + 1)) :=
    ((le_max_right _ _).trans_lt hdist).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hx_diff : dist x x₀ < δ₂ :=
    ((le_max_left _ _).trans_lt hdist).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hi_x : IntervalIntegrable (H x) volume 0 τ :=
    (hH_sub.comp (continuous_const.prodMk continuous_id).continuousOn fun s hs ↦
      ⟨hxK, by rw [uIcc_of_le hx.2.1] at hs; exact ⟨hs.1, hs.2.trans hx.2.2⟩⟩).intervalIntegrable
  have hi_x₀_τ : IntervalIntegrable (H x₀) volume 0 τ :=
    (hH_sub.comp (continuous_const.prodMk continuous_id).continuousOn fun s hs ↦
      ⟨hx₀K, by rw [uIcc_of_le hx.2.1] at hs; exact ⟨hs.1, hs.2.trans hx.2.2⟩⟩).intervalIntegrable
  have hterm1 : ‖(∫ τ' in (0 : ℝ)..τ, H x τ') - ∫ τ' in (0 : ℝ)..τ, H x₀ τ'‖ ≤
      (ε / (2 * (t + 1))) * |τ - 0| := by
    rw [← intervalIntegral.integral_sub hi_x hi_x₀_τ]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
    rw [uIoc_of_le hx.2.1] at hs
    have hs_mem : s ∈ Icc 0 t := ⟨hs.1.le, hs.2.trans hx.2.2⟩
    refine (huc_bound (x, s) ⟨hxK, hs_mem⟩ (x₀, s) ⟨hx₀K, hs_mem⟩ ?_).le
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
    exact hx_diff
  have hterm2 : ‖(∫ τ' in (0 : ℝ)..τ, H x₀ τ') - ∫ τ' in (0 : ℝ)..τ₀, H x₀ τ'‖ ≤
      M * |τ - τ₀| := by
    have hi0 : IntervalIntegrable (H x₀) volume 0 τ₀ :=
      (hH_sub.comp (continuous_const.prodMk continuous_id).continuousOn fun s hs ↦
        ⟨hx₀K, uIcc_subset_Icc (left_mem_Icc.2 ht) hx₀.2 hs⟩).intervalIntegrable
    rw [intervalIntegral.integral_interval_sub_left hi_x₀_τ hi0]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
    have hs_mem : s ∈ Icc 0 t := by
      rcases uIoc_subset_uIcc hs with ⟨h1, h2⟩
      exact ⟨(le_min hx₀.2.1 hx.2.1).trans h1, h2.trans (max_le hx₀.2.2 hx.2.2)⟩
    exact hM (x₀, s) ⟨hx₀K, hs_mem⟩
  rw [Real.dist_eq]
  dsimp only
  have h1 : (ε / (2 * (t + 1))) * |τ - 0| < ε / 2 := by
    rw [sub_zero, abs_of_nonneg hx.2.1]
    calc (ε / (2 * (t + 1))) * τ
        ≤ (ε / (2 * (t + 1))) * t := by gcongr; exact hx.2.2
      _ < (ε / (2 * (t + 1))) * (t + 1) := by gcongr; linarith
      _ = ε / 2 := by field_simp
  have h2 : M * |τ - τ₀| < ε / 2 := by
    have hM_nonneg : 0 ≤ M := le_max_right _ _
    calc M * |τ - τ₀|
        ≤ (M + 1) * |τ - τ₀| := by gcongr; linarith
      _ < (M + 1) * (ε / (2 * (M + 1))) := by gcongr
      _ = ε / 2 := by field_simp
  calc ‖(∫ τ' in (0 : ℝ)..τ, H x τ') - ∫ τ' in (0 : ℝ)..τ₀, H x₀ τ'‖
      ≤ ‖(∫ τ' in (0 : ℝ)..τ, H x τ') - ∫ τ' in (0 : ℝ)..τ, H x₀ τ'‖ +
          ‖(∫ τ' in (0 : ℝ)..τ, H x₀ τ') - ∫ τ' in (0 : ℝ)..τ₀, H x₀ τ'‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (ε / (2 * (t + 1))) * |τ - 0| + M * |τ - τ₀| := add_le_add hterm1 hterm2
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

private lemma hasDerivAt_intervalIntegral_of_continuousOn {F F' : ℝ → ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (x₀ : ℝ)
    (hF_cont : ContinuousOn (fun p : ℝ × ℝ ↦ F p.1 p.2) (Metric.closedBall x₀ 1 ×ˢ Icc 0 t))
    (hF'_cont : ContinuousOn (fun p : ℝ × ℝ ↦ F' p.1 p.2) (Metric.closedBall x₀ 1 ×ˢ Icc 0 t))
    (hdiff : ∀ τ ∈ Icc 0 t, ∀ x ∈ Metric.closedBall x₀ 1,
      HasDerivAt (fun y ↦ F y τ) (F' x τ) x) :
    HasDerivAt (fun x ↦ ∫ τ in (0 : ℝ)..t, F x τ) (∫ τ in (0 : ℝ)..t, F' x₀ τ) x₀ := by
  let K : Set ℝ := Metric.closedBall x₀ 1
  obtain ⟨C, hC⟩ := ((isCompact_closedBall x₀ 1).prod isCompact_Icc).exists_bound_of_continuousOn
    hF'_cont
  have hx₀K : x₀ ∈ K := Metric.mem_closedBall_self zero_le_one
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (F := F) (F' := F') (bound := fun _ ↦ C)
    (Metric.closedBall_mem_nhds x₀ one_pos) ?_ ?_ ?_ ?_ intervalIntegrable_const ?_).2
  · filter_upwards [Metric.closedBall_mem_nhds x₀ one_pos] with x hx
    have hF_Icc := hF_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      fun _ hτ ↦ ⟨hx, hτ⟩
    exact (hF_Icc.mono (by rw [uIoc_of_le ht]; exact Ioc_subset_Icc_self)).aestronglyMeasurable
      measurableSet_uIoc
  · exact (hF_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      fun _ hτ ↦ ⟨hx₀K, by rwa [uIcc_of_le ht] at hτ⟩).intervalIntegrable
  · have hF'_Icc := hF'_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      fun _ hτ ↦ ⟨hx₀K, hτ⟩
    exact (hF'_Icc.mono (by rw [uIoc_of_le ht]; exact Ioc_subset_Icc_self)).aestronglyMeasurable
      measurableSet_uIoc
  · exact Eventually.of_forall fun τ hτ x hx ↦
      hC (x, τ) ⟨hx, by rw [uIoc_of_le ht] at hτ; exact Ioc_subset_Icc_self hτ⟩
  · exact Eventually.of_forall fun τ hτ x hx ↦
      hdiff τ (by rw [uIoc_of_le ht] at hτ; exact Ioc_subset_Icc_self hτ) x hx

private lemma hasDerivAt_double_intervalIntegral_of_continuousOn {F F' : ℝ → ℝ → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (x₀ : ℝ)
    (hF_cont : ContinuousOn (fun p : ℝ × ℝ ↦ F p.1 p.2) (univ ×ˢ Icc 0 t))
    (hF'_cont : ContinuousOn (fun p : ℝ × ℝ ↦ F' p.1 p.2) (univ ×ˢ Icc 0 t))
    (hdiff : ∀ τ' ∈ Icc 0 t, ∀ x : ℝ, HasDerivAt (fun y ↦ F y τ') (F' x τ') x) :
    HasDerivAt (fun x ↦ ∫ τ in (0 : ℝ)..t, ∫ τ' in (0 : ℝ)..τ, F x τ')
      (∫ τ in (0 : ℝ)..t, ∫ τ' in (0 : ℝ)..τ, F' x₀ τ') x₀ := by
  have hinner : ∀ τ ∈ Icc 0 t, ∀ x ∈ Metric.closedBall x₀ 1,
      HasDerivAt (fun y ↦ ∫ τ' in (0 : ℝ)..τ, F y τ')
        (∫ τ' in (0 : ℝ)..τ, F' x τ') x := by
    intro τ hτ x _
    refine hasDerivAt_intervalIntegral_of_continuousOn hτ.1 x
      (hF_cont.mono (prod_mono (subset_univ _) (Icc_subset_Icc_right hτ.2)))
      (hF'_cont.mono (prod_mono (subset_univ _) (Icc_subset_Icc_right hτ.2)))
      fun τ' hτ' y _ ↦ hdiff τ' ⟨hτ'.1, hτ'.2.trans hτ.2⟩ y
  exact hasDerivAt_intervalIntegral_of_continuousOn ht x₀
    ((continuousOn_intervalIntegral_prod ht hF_cont).mono (prod_mono (subset_univ _) Subset.rfl))
    ((continuousOn_intervalIntegral_prod ht hF'_cont).mono (prod_mono (subset_univ _) Subset.rfl))
    hinner

private lemma spatial_deriv_contDiffOn_of_contDiffOn_three {T : ℝ} {u : ℝ → ℝ → ℝ}
    (hu3 : ContDiffOn ℝ 3 (uncurry u) (Ico 0 T ×ˢ univ)) :
    ContDiffOn ℝ 2 (uncurry fun t x ↦ deriv (u t) x) (Ico 0 T ×ˢ univ) ∧
      ContDiffOn ℝ 1 (uncurry fun t x ↦ deriv (deriv (u t)) x) (Ico 0 T ×ˢ univ) ∧
      ContinuousOn (uncurry fun t x ↦ deriv (deriv (deriv (u t))) x) (Ico 0 T ×ˢ univ) := by
  let S : Set (ℝ × ℝ) := Ico 0 T ×ˢ univ
  have hux_eq : EqOn (uncurry fun t x ↦ deriv (u t) x)
      (fun p ↦ fderivWithin ℝ (uncurry u) S p (0, 1)) S := fun p hp ↦
    (hasDerivAt_space_of_contDiffOn (hu3.of_le (by norm_num)) hp.1 p.2).deriv
  have hux2 : ContDiffOn ℝ 2 (uncurry fun t x ↦ deriv (u t) x) S :=
    ((hu3.fderivWithin uniqueDiffOn_slab (by norm_num)).clm_apply
      contDiffOn_const).congr hux_eq
  have huxx_eq : EqOn (uncurry fun t x ↦ deriv (deriv (u t)) x)
      (fun p ↦ fderivWithin ℝ (uncurry fun t x ↦ deriv (u t) x) S p (0, 1)) S :=
    fun p hp ↦ (hasDerivAt_space_of_contDiffOn (hux2.of_le (by norm_num)) hp.1 p.2).deriv
  have huxx1 : ContDiffOn ℝ 1 (uncurry fun t x ↦ deriv (deriv (u t)) x) S :=
    ((hux2.fderivWithin uniqueDiffOn_slab (by norm_num)).clm_apply
      contDiffOn_const).congr huxx_eq
  have huxxx_eq : EqOn (uncurry fun t x ↦ deriv (deriv (deriv (u t))) x)
      (fun p ↦ fderivWithin ℝ (uncurry fun t x ↦ deriv (deriv (u t)) x) S p (0, 1)) S :=
    fun p hp ↦ (hasDerivAt_space_of_contDiffOn huxx1 hp.1 p.2).deriv
  have huxxx0 : ContinuousOn (uncurry fun t x ↦ deriv (deriv (deriv (u t))) x) S :=
    ((huxx1.continuousOn_fderivWithin uniqueDiffOn_slab le_rfl).clm_apply
      continuousOn_const).congr huxxx_eq
  exact ⟨hux2, huxx1, huxxx0⟩

/-- **Regularity of Cauchy data.** For a $C^3$ solution of
$\partial_t^2 u = \alpha (\partial_x u)^2$ on $[0, T) \times \mathbb{R}$, the initial displacement
$f$ is $C^3(\mathbb{R})$, the initial velocity $g$ is $C^2(\mathbb{R})$, and $g(x)$ equals the
right-hand time partial derivative of $u$ at $(0, x)$. -/
theorem contDiff_initial_data_of_sol {α T : ℝ} {f g : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hsol : IsCosmologicalWaveSolBefore α 0 T f g u)
    (hu3 : ContDiffOn ℝ 3 (uncurry u) (Ico 0 T ×ˢ univ)) :
    ContDiff ℝ 3 f ∧ ContDiff ℝ 2 g ∧
      ∀ x : ℝ, g x = fderivWithin ℝ (uncurry u) (Ico 0 T ×ˢ univ) (0, x) (1, 0) := by
  obtain ⟨hT, hc1, _, hf0, hg0, _⟩ := isCosmologicalWaveSolBefore_iff.1 hsol
  have hg_eq : ∀ x : ℝ, g x = fderivWithin ℝ (uncurry u) (Ico 0 T ×ˢ univ) (0, x) (1, 0) := by
    intro x
    have h1 := (hg0 x).mono (fun _ h ↦ h.1 : Ico 0 T ⊆ Ici 0)
    have h2 := hasDerivWithinAt_time_of_contDiffOn hc1 x ⟨le_rfl, hT⟩
    exact (uniqueDiffOn_Ico 0 T 0 ⟨le_rfl, hT⟩).eq_deriv (Ico 0 T) h1 h2
  have hf3 : ContDiff ℝ 3 f := by
    rw [← contDiffOn_univ]
    exact (hu3.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      fun _ _ ↦ ⟨⟨le_rfl, hT⟩, trivial⟩).congr fun x _ ↦ (hf0 x).symm
  have hg2 : ContDiff ℝ 2 g := by
    rw [← contDiffOn_univ]
    exact (((hu3.fderivWithin uniqueDiffOn_slab (by norm_num)).clm_apply
      (contDiffOn_const (c := ((1, 0) : ℝ × ℝ)))).comp
        (contDiff_const.prodMk contDiff_id).contDiffOn
        fun _ _ ↦ ⟨⟨le_rfl, hT⟩, trivial⟩).congr fun x _ ↦ by simpa using hg_eq x
  exact ⟨hf3, hg2, hg_eq⟩

private lemma deriv_u_of_contDiffOn {T : ℝ} {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 3 (uncurry u) (Ico 0 T ×ˢ univ)) {t : ℝ} (ht : t ∈ Ico 0 T) (x : ℝ) :
    HasDerivAt (u t) (deriv (u t) x) x ∧
      HasDerivAt (deriv (u t)) (deriv (deriv (u t)) x) x ∧
      HasDerivAt (deriv (deriv (u t))) (deriv (deriv (deriv (u t))) x) x := by
  have hc := spatial_deriv_contDiffOn_of_contDiffOn_three hu
  refine ⟨?_, ?_, ?_⟩
  · have h := hasDerivAt_space_of_contDiffOn (hu.of_le (by norm_num)) ht x
    rwa [h.deriv]
  · have h := hasDerivAt_space_of_contDiffOn (hc.1.of_le (by norm_num)) ht x
    rwa [h.deriv]
  · have h := hasDerivAt_space_of_contDiffOn hc.2.1 ht x
    rwa [h.deriv]

/-- **Integral representation of the first spatial derivative.** Differentiating the Volterra
integral formula in $x$ yields the integral equation for $\partial_x u(t, x)$. -/
theorem deriv_space_integral_eq_of_sol {α T : ℝ} {f g : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hsol : IsCosmologicalWaveSolBefore α 0 T f g u)
    (hu3 : ContDiffOn ℝ 3 (uncurry u) (Ico 0 T ×ˢ univ)) :
    ∀ t ∈ Ico 0 T, ∀ x : ℝ,
      deriv (u t) x = deriv f x + deriv g x * t +
        2 * α * ∫ τ in (0 : ℝ)..t, ∫ τ' in (0 : ℝ)..τ,
          deriv (u τ') x * deriv (deriv (u τ')) x := by
  obtain ⟨hf3, hg2, _⟩ := contDiff_initial_data_of_sol hsol hu3
  obtain ⟨hux2, huxx1, _⟩ := spatial_deriv_contDiffOn_of_contDiffOn_three hu3
  have hint := eq_integral_of_isCosmologicalWaveSolBefore_zero_beta hsol
  intro t ht x₀
  have hmaps : ∀ p ∈ (univ : Set ℝ) ×ˢ Icc 0 t, (p.2, p.1) ∈ Ico 0 T ×ˢ (univ : Set ℝ) :=
    fun p hp ↦ ⟨⟨hp.2.1, hp.2.2.trans_lt ht.2⟩, trivial⟩
  have hux_c : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (u p.2) p.1) (univ ×ˢ Icc 0 t) :=
    hux2.continuousOn.comp continuous_swap.continuousOn hmaps
  have huxx_c : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (deriv (u p.2)) p.1) (univ ×ˢ Icc 0 t) :=
    huxx1.continuousOn.comp continuous_swap.continuousOn hmaps
  have houter := hasDerivAt_double_intervalIntegral_of_continuousOn ht.1 x₀
    (F := fun x τ' ↦ (deriv (u τ') x) ^ 2)
    (F' := fun x τ' ↦ 2 * deriv (u τ') x * deriv (deriv (u τ')) x)
    (hux_c.pow 2) ((continuousOn_const.mul hux_c).mul huxx_c) fun τ' hτ' y ↦ by
      have hdu := (deriv_u_of_contDiffOn hu3 ⟨hτ'.1, hτ'.2.trans_lt ht.2⟩ y).2.1
      convert hdu.pow 2 using 1; ring
  have hdf : HasDerivAt f (deriv f x₀) x₀ := (hf3.differentiable (by norm_num) x₀).hasDerivAt
  have hdg : HasDerivAt g (deriv g x₀) x₀ := (hg2.differentiable (by norm_num) x₀).hasDerivAt
  have htotal : HasDerivAt
      (fun x ↦ f x + g x * t + α * ∫ τ in (0 : ℝ)..t, ∫ τ' in (0 : ℝ)..τ, (deriv (u τ') x) ^ 2)
      (deriv f x₀ + deriv g x₀ * t +
        α * ∫ τ in (0 : ℝ)..t, ∫ τ' in (0 : ℝ)..τ, 2 * deriv (u τ') x₀ * deriv (deriv (u τ')) x₀)
      x₀ :=
    (hdf.add (hdg.mul_const t)).add (houter.const_mul α)
  have heq : (fun x ↦ f x + g x * t +
      α * ∫ τ in (0 : ℝ)..t, ∫ τ' in (0 : ℝ)..τ, (deriv (u τ') x) ^ 2) = u t := by
    ext x; exact (hint t ht x).symm
  rw [heq] at htotal
  have hmul : α * ∫ τ in (0 : ℝ)..t, ∫ τ' in (0 : ℝ)..τ,
        2 * deriv (u τ') x₀ * deriv (deriv (u τ')) x₀ =
      2 * α * ∫ τ in (0 : ℝ)..t, ∫ τ' in (0 : ℝ)..τ,
        deriv (u τ') x₀ * deriv (deriv (u τ')) x₀ := by
    have heq2 : (fun τ ↦ ∫ τ' in (0 : ℝ)..τ, 2 * deriv (u τ') x₀ * deriv (deriv (u τ')) x₀) =
        fun τ ↦ 2 * ∫ τ' in (0 : ℝ)..τ, deriv (u τ') x₀ * deriv (deriv (u τ')) x₀ := by
      ext τ; simp_rw [mul_assoc, intervalIntegral.integral_const_mul]
    rw [heq2, intervalIntegral.integral_const_mul]; ring
  rw [htotal.deriv, hmul]

/-- **Integral representation of the second spatial derivative.** Differentiating the integral
equation for $\partial_x u(t, x)$ a second time in $x$ yields the integral equation for
$\partial_x^2 u(t, x)$. -/
theorem deriv_deriv_space_integral_eq_of_sol {α T : ℝ} {f g : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hsol : IsCosmologicalWaveSolBefore α 0 T f g u)
    (hu3 : ContDiffOn ℝ 3 (uncurry u) (Ico 0 T ×ˢ univ)) :
    ∀ t ∈ Ico 0 T, ∀ x : ℝ,
      deriv (deriv (u t)) x = deriv (deriv f) x + deriv (deriv g) x * t +
        2 * α * ∫ τ in (0 : ℝ)..t, ∫ τ' in (0 : ℝ)..τ,
          ((deriv (deriv (u τ')) x) ^ 2 +
            deriv (u τ') x * deriv (deriv (deriv (u τ'))) x) := by
  obtain ⟨hf3, hg2, _⟩ := contDiff_initial_data_of_sol hsol hu3
  obtain ⟨hux2, huxx1, huxxx0⟩ := spatial_deriv_contDiffOn_of_contDiffOn_three hu3
  have hint1 := deriv_space_integral_eq_of_sol hsol hu3
  intro t ht x₀
  have hmaps : ∀ p ∈ (univ : Set ℝ) ×ˢ Icc 0 t, (p.2, p.1) ∈ Ico 0 T ×ˢ (univ : Set ℝ) :=
    fun p hp ↦ ⟨⟨hp.2.1, hp.2.2.trans_lt ht.2⟩, trivial⟩
  have hux_c : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (u p.2) p.1) (univ ×ˢ Icc 0 t) :=
    hux2.continuousOn.comp continuous_swap.continuousOn hmaps
  have huxx_c : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (deriv (u p.2)) p.1) (univ ×ˢ Icc 0 t) :=
    huxx1.continuousOn.comp continuous_swap.continuousOn hmaps
  have huxxx_c :
      ContinuousOn (fun p : ℝ × ℝ ↦ deriv (deriv (deriv (u p.2))) p.1) (univ ×ˢ Icc 0 t) :=
    huxxx0.comp continuous_swap.continuousOn hmaps
  have houter := hasDerivAt_double_intervalIntegral_of_continuousOn ht.1 x₀
    (F := fun x τ' ↦ deriv (u τ') x * deriv (deriv (u τ')) x)
    (F' := fun x τ' ↦ (deriv (deriv (u τ')) x) ^ 2 +
      deriv (u τ') x * deriv (deriv (deriv (u τ'))) x)
    (hux_c.mul huxx_c) ((huxx_c.pow 2).add (hux_c.mul huxxx_c)) fun τ' hτ' y ↦ by
      have hdu := deriv_u_of_contDiffOn hu3 ⟨hτ'.1, hτ'.2.trans_lt ht.2⟩ y
      convert hdu.2.1.mul hdu.2.2 using 1; ring
  have hd2f : HasDerivAt (deriv f) (deriv (deriv f) x₀) x₀ := by
    have hdf' : ContDiff ℝ 2 (deriv f) := contDiffOn_univ.1
      (hf3.contDiffOn.deriv_of_isOpen isOpen_univ (by norm_num))
    exact (hdf'.differentiable (by norm_num) x₀).hasDerivAt
  have hd2g : HasDerivAt (deriv g) (deriv (deriv g) x₀) x₀ := by
    have hdg' : ContDiff ℝ 1 (deriv g) := contDiffOn_univ.1
      (hg2.contDiffOn.deriv_of_isOpen isOpen_univ (by norm_num))
    exact (hdg'.differentiable one_ne_zero x₀).hasDerivAt
  have htotal : HasDerivAt
      (fun x ↦ deriv f x + deriv g x * t +
        2 * α * ∫ τ in (0 : ℝ)..t, ∫ τ' in (0 : ℝ)..τ, deriv (u τ') x * deriv (deriv (u τ')) x)
      (deriv (deriv f) x₀ + deriv (deriv g) x₀ * t +
        2 * α * ∫ τ in (0 : ℝ)..t, ∫ τ' in (0 : ℝ)..τ,
          ((deriv (deriv (u τ')) x₀) ^ 2 +
            deriv (u τ') x₀ * deriv (deriv (deriv (u τ'))) x₀)) x₀ :=
    (hd2f.add (hd2g.mul_const t)).add (houter.const_mul (2 * α))
  have heq : (fun x ↦ deriv f x + deriv g x * t +
      2 * α * ∫ τ in (0 : ℝ)..t, ∫ τ' in (0 : ℝ)..τ, deriv (u τ') x * deriv (deriv (u τ')) x) =
      deriv (u t) := by
    ext x; exact (hint1 t ht x).symm
  rw [heq] at htotal
  exact htotal.deriv

private lemma double_integral_deriv_within {T : ℝ} (hT : 0 < T) {c₀ c₁ k : ℝ} {ψ : ℝ → ℝ}
    (hψ : ContinuousOn ψ (Ico 0 T)) :
    let F : ℝ → ℝ := fun t ↦ c₀ + c₁ * t + k * ∫ τ in (0 : ℝ)..t, ∫ τ' in (0 : ℝ)..τ, ψ τ'
    let F' : ℝ → ℝ := fun t ↦ c₁ + k * ∫ τ' in (0 : ℝ)..t, ψ τ'
    ContinuousOn F' (Ico 0 T) ∧
      (∀ t ∈ Ico 0 T, HasDerivWithinAt F (F' t) (Ico 0 T) t) ∧
      (∀ t ∈ Ico 0 T, HasDerivWithinAt F' (k * ψ t) (Ico 0 T) t) := by
  intro F F'
  let Φ : ℝ → ℝ := fun τ ↦ ∫ τ' in (0 : ℝ)..τ, ψ τ'
  have hΦ_deriv : ∀ t ∈ Ico 0 T, HasDerivWithinAt Φ (ψ t) (Ico 0 T) t :=
    continuousOn_intervalIntegral_clamp hT hψ
  have hΦ_cont : ContinuousOn Φ (Ico 0 T) := fun t ht ↦ (hΦ_deriv t ht).continuousWithinAt
  have hF'_cont : ContinuousOn F' (Ico 0 T) :=
    continuousOn_const.add (continuousOn_const.mul hΦ_cont)
  refine ⟨hF'_cont, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hI := continuousOn_intervalIntegral_clamp hT hΦ_cont t ht
    have hlin : HasDerivWithinAt (fun s : ℝ ↦ c₀ + c₁ * s) c₁ (Ico 0 T) t := by
      simpa using ((hasDerivWithinAt_id t (Ico 0 T)).const_mul c₁).const_add c₀
    exact hlin.fun_add (hI.const_mul k)
  · convert ((hΦ_deriv t ht).const_mul k).const_add c₁ using 1

/-- **Coupled ODE system along `x = 0`.** For any $C^3$ solution of
$\partial_t^2 u = \alpha (\partial_x u)^2$ on $[0, T) \times \mathbb{R}$, the trace values
$a(t) = \partial_x u(t, 0)$ and $b(t) = \partial_x^2 u(t, 0)$ have continuous first and second
time derivatives on $[0, T)$ satisfying $\ddot{a}(t) = 2 \alpha a(t) b(t)$ and
$\ddot{b}(t) = 2 \alpha b(t)^2 + 2 \alpha a(t) \partial_x^3 u(t, 0)$. -/
theorem critical_point_coupled_odes_of_sol {α T : ℝ} {f g : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hsol : IsCosmologicalWaveSolBefore α 0 T f g u)
    (hu3 : ContDiffOn ℝ 3 (uncurry u) (Ico 0 T ×ˢ univ)) :
    let a : ℝ → ℝ := fun t ↦ deriv (u t) 0
    let b : ℝ → ℝ := fun t ↦ deriv (deriv (u t)) 0
    let a' : ℝ → ℝ := fun t ↦ deriv g 0 + 2 * α * ∫ τ in (0 : ℝ)..t, a τ * b τ
    let b' : ℝ → ℝ := fun t ↦ deriv (deriv g) 0 +
      2 * α * ∫ τ in (0 : ℝ)..t,
        ((b τ) ^ 2 + a τ * deriv (deriv (deriv (u τ))) 0)
    ContinuousOn a' (Ico 0 T) ∧ ContinuousOn b' (Ico 0 T) ∧
      ContinuousOn (fun t ↦ 2 * α * a t * b t) (Ico 0 T) ∧
      ContinuousOn (fun t ↦ 2 * α * (b t) ^ 2 + 2 * α * a t * deriv (deriv (deriv (u t))) 0)
        (Ico 0 T) ∧
      (∀ t ∈ Ico 0 T, HasDerivWithinAt a (a' t) (Ico 0 T) t) ∧
      (∀ t ∈ Ico 0 T, HasDerivWithinAt a' (2 * α * a t * b t) (Ico 0 T) t) ∧
      (∀ t ∈ Ico 0 T, HasDerivWithinAt b (b' t) (Ico 0 T) t) ∧
      (∀ t ∈ Ico 0 T, HasDerivWithinAt b'
        (2 * α * (b t) ^ 2 + 2 * α * a t * deriv (deriv (deriv (u t))) 0) (Ico 0 T) t) ∧
      (∀ t ∈ Ioo 0 T, deriv (deriv a) t = 2 * α * a t * b t) ∧
      (∀ t ∈ Ioo 0 T, deriv (deriv b) t =
        2 * α * (b t) ^ 2 + 2 * α * a t * deriv (deriv (deriv (u t))) 0) := by
  intro a b a' b'
  obtain ⟨hT, _, _, _, _, _⟩ := isCosmologicalWaveSolBefore_iff.1 hsol
  obtain ⟨hux2, huxx1, huxxx0⟩ := spatial_deriv_contDiffOn_of_contDiffOn_three hu3
  have ha_cont : ContinuousOn a (Ico 0 T) :=
    hux2.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      fun _ ht ↦ ⟨ht, trivial⟩
  have hb_cont : ContinuousOn b (Ico 0 T) :=
    huxx1.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      fun _ ht ↦ ⟨ht, trivial⟩
  have huxxx_cont : ContinuousOn (fun t ↦ deriv (deriv (deriv (u t))) 0) (Ico 0 T) :=
    huxxx0.comp (continuous_id.prodMk continuous_const).continuousOn fun _ ht ↦ ⟨ht, trivial⟩
  have hψa : ContinuousOn (fun τ ↦ a τ * b τ) (Ico 0 T) := ha_cont.mul hb_cont
  have hψb : ContinuousOn (fun τ ↦ (b τ) ^ 2 + a τ * deriv (deriv (deriv (u τ))) 0) (Ico 0 T) :=
    (hb_cont.pow 2).add (ha_cont.mul huxxx_cont)
  have hda := double_integral_deriv_within hT (c₀ := deriv f 0) (c₁ := deriv g 0) (k := 2 * α) hψa
  have hdb := double_integral_deriv_within hT (c₀ := deriv (deriv f) 0)
    (c₁ := deriv (deriv g) 0) (k := 2 * α) hψb
  have ha_eq : EqOn a (fun t ↦ deriv f 0 + deriv g 0 * t +
      2 * α * ∫ τ in (0 : ℝ)..t, ∫ τ' in (0 : ℝ)..τ, a τ' * b τ') (Ico 0 T) :=
    fun t ht ↦ deriv_space_integral_eq_of_sol hsol hu3 t ht 0
  have hb_eq : EqOn b (fun t ↦ deriv (deriv f) 0 + deriv (deriv g) 0 * t +
      2 * α * ∫ τ in (0 : ℝ)..t, ∫ τ' in (0 : ℝ)..τ,
        ((b τ') ^ 2 + a τ' * deriv (deriv (deriv (u τ'))) 0)) (Ico 0 T) :=
    fun t ht ↦ deriv_deriv_space_integral_eq_of_sol hsol hu3 t ht 0
  have ha_d : ∀ t ∈ Ico 0 T, HasDerivWithinAt a (a' t) (Ico 0 T) t := fun t ht ↦
    (hda.2.1 t ht).congr ha_eq (ha_eq ht)
  have ha'_d : ∀ t ∈ Ico 0 T, HasDerivWithinAt a' (2 * α * a t * b t) (Ico 0 T) t :=
    fun t ht ↦ (hda.2.2 t ht).congr_deriv (by ring)
  have hb_d : ∀ t ∈ Ico 0 T, HasDerivWithinAt b (b' t) (Ico 0 T) t := fun t ht ↦
    (hdb.2.1 t ht).congr hb_eq (hb_eq ht)
  have hb'_d : ∀ t ∈ Ico 0 T, HasDerivWithinAt b'
      (2 * α * (b t) ^ 2 + 2 * α * a t * deriv (deriv (deriv (u t))) 0) (Ico 0 T) t :=
    fun t ht ↦ (hdb.2.2 t ht).congr_deriv (by ring)
  refine ⟨hda.1, hdb.1, (continuousOn_const.mul ha_cont).mul hb_cont,
    (continuousOn_const.mul (hb_cont.pow 2)).add
      ((continuousOn_const.mul ha_cont).mul huxxx_cont),
    ha_d, ha'_d, hb_d, hb'_d, ?_, ?_⟩
  · intro t ht
    have hev : deriv a =ᶠ[𝓝 t] a' := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact ((ha_d s (Ioo_subset_Ico_self hs)).hasDerivAt (Ico_mem_nhds_iff.2 hs)).deriv
    rw [hev.deriv_eq]
    exact ((ha'_d t (Ioo_subset_Ico_self ht)).hasDerivAt (Ico_mem_nhds_iff.2 ht)).deriv
  · intro t ht
    have hev : deriv b =ᶠ[𝓝 t] b' := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact ((hb_d s (Ioo_subset_Ico_self hs)).hasDerivAt (Ico_mem_nhds_iff.2 hs)).deriv
    rw [hev.deriv_eq]
    exact ((hb'_d t (Ioo_subset_Ico_self ht)).hasDerivAt (Ico_mem_nhds_iff.2 ht)).deriv

/-- **Preservation of the critical point `x = 0`.** When $f'(0) = g'(0) = 0$, every $C^3$ solution
of $\partial_t^2 u = \alpha (\partial_x u)^2$ on $[0, T) \times \mathbb{R}$ satisfies
$\partial_x u(t, 0) = 0$ and $u(t, 0) = f(0) + g(0) t$ throughout $[0, T)$. -/
theorem deriv_space_zero_of_critical_point {α T : ℝ} {f g : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hsol : IsCosmologicalWaveSolBefore α 0 T f g u)
    (hu3 : ContDiffOn ℝ 3 (uncurry u) (Ico 0 T ×ˢ univ))
    (hf' : deriv f 0 = 0) (hg' : deriv g 0 = 0) :
    (∀ t ∈ Ico 0 T, deriv (u t) 0 = 0) ∧
      (∀ t ∈ Ico 0 T, u t 0 = f 0 + g 0 * t) ∧
      (∀ t ∈ Ioo 0 T, deriv (fun s ↦ u s 0) t = g 0) := by
  obtain ⟨_, _, _, hf0, _, _⟩ := isCosmologicalWaveSolBefore_iff.1 hsol
  obtain ⟨_, _, _, _, ha_d, ha'_d, _, _, _, _⟩ := critical_point_coupled_odes_of_sol hsol hu3
  let a : ℝ → ℝ := fun t ↦ deriv (u t) 0
  let b : ℝ → ℝ := fun t ↦ deriv (deriv (u t)) 0
  let a' : ℝ → ℝ := fun t ↦ deriv g 0 + 2 * α * ∫ τ in (0 : ℝ)..t, a τ * b τ
  have ha0 : a 0 = 0 := by dsimp [a]; rw [show u 0 = f from funext hf0, hf']
  have ha'0 : a' 0 = 0 := by simp [a', hg']
  have hzero : ∀ t ∈ Ico 0 T, deriv (u t) 0 = 0 := by
    intro t ht
    have hsub : Icc 0 t ⊆ Ico 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
    have hb_cont : ContinuousOn b (Icc 0 t) :=
      ((spatial_deriv_contDiffOn_of_contDiffOn_three hu3).2.1.continuousOn.comp
        (continuous_id.prodMk continuous_const).continuousOn
        fun _ hr ↦ ⟨hr, trivial⟩).mono hsub
    obtain ⟨s₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 ht.1)
      ((continuousOn_const.mul hb_cont).abs)
    let C : ℝ := |2 * α * b s₀|
    have hbound : ∀ s ∈ Icc 0 t, ‖2 * α * a s * b s‖ ≤ C * ‖a s‖ := by
      intro s hs
      rw [show 2 * α * a s * b s = (2 * α * b s) * a s by ring, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hmax hs) (abs_nonneg _)
    have hexp := TauCeti.max_norm_le_exp_of_second_order
      (fun s hs ↦ (ha_d s (hsub hs)).mono hsub)
      (fun s hs ↦ (ha'_d s (hsub hs)).mono hsub) hbound ⟨ht.1, le_rfl⟩
    dsimp [a] at ha0; dsimp [a'] at ha'0
    rw [ha0, ha'0, norm_zero, max_self, zero_mul] at hexp
    exact norm_le_zero_iff.1 ((le_max_left _ _).trans hexp)
  have hu0 : ∀ t ∈ Ico 0 T, u t 0 = f 0 + g 0 * t := by
    intro t ht
    have hint := eq_integral_of_isCosmologicalWaveSolBefore_zero_beta hsol t ht 0
    have h0 : ∫ τ in (0 : ℝ)..t, ∫ τ' in (0 : ℝ)..τ, (deriv (u τ') 0) ^ 2 = 0 := by
      have hcongr : ∫ τ in (0 : ℝ)..t, ∫ τ' in (0 : ℝ)..τ, (deriv (u τ') 0) ^ 2 =
          ∫ _ in (0 : ℝ)..t, (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
        rw [uIcc_of_le ht.1] at hτ
        have hcongr2 : ∫ τ' in (0 : ℝ)..τ, (deriv (u τ') 0) ^ 2 =
            ∫ _ in (0 : ℝ)..τ, (0 : ℝ) := by
          refine intervalIntegral.integral_congr fun τ' hτ' ↦ ?_
          rw [uIcc_of_le hτ.1] at hτ'
          rw [hzero τ' ⟨hτ'.1, (hτ'.2.trans hτ.2).trans_lt ht.2⟩, sq, zero_mul]
        rw [hcongr2, intervalIntegral.integral_zero]
      rw [hcongr, intervalIntegral.integral_zero]
    rw [hint, h0, mul_zero, add_zero]
  refine ⟨hzero, hu0, fun t ht ↦ ?_⟩
  have hev : (fun s ↦ u s 0) =ᶠ[𝓝 t] fun s ↦ f 0 + g 0 * s := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs using hu0 s (Ioo_subset_Ico_self hs)
  rw [hev.deriv_eq]
  have hd : HasDerivAt (fun s : ℝ ↦ f 0 + g 0 * s) (g 0) t := by
    simpa using ((hasDerivAt_id t).const_mul (g 0)).const_add (f 0)
  exact hd.deriv

/-- **Critical-point curvature ODE reduction and energy conservation.** When $f'(0) = g'(0) = 0$,
$b(t) = \partial_x^2 u(t, 0)$ satisfies $\ddot{b}(t) = 2 \alpha b(t)^2$ on $[0, T)$ (in
`HasDerivWithinAt` form suitable for `curvature_ode_unique_on_Ico`) with $b(0) = f''(0)$ and
$\dot{b}(0) = g''(0)$, together with conserved energy
$\frac{1}{2} \dot{b}(t)^2 = \frac{2}{3} \alpha b(t)^3 + \mathrm{vTypeEnergy}\,\alpha\,f''(0)\,
g''(0)$. -/
theorem curvature_ode_and_energy_of_critical_point {α T : ℝ} {f g : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hsol : IsCosmologicalWaveSolBefore α 0 T f g u)
    (hu3 : ContDiffOn ℝ 3 (uncurry u) (Ico 0 T ×ˢ univ))
    (hf' : deriv f 0 = 0) (hg' : deriv g 0 = 0) :
    let b : ℝ → ℝ := fun t ↦ deriv (deriv (u t)) 0
    let b' : ℝ → ℝ := fun t ↦ deriv (deriv g) 0 + 2 * α * ∫ τ in (0 : ℝ)..t, (b τ) ^ 2
    b 0 = deriv (deriv f) 0 ∧ b' 0 = deriv (deriv g) 0 ∧
      HasDerivWithinAt b (deriv (deriv g) 0) (Ico 0 T) 0 ∧
      (∀ t ∈ Ico 0 T, HasDerivWithinAt b (b' t) (Ico 0 T) t) ∧
      (∀ t ∈ Ico 0 T, HasDerivWithinAt b' (2 * α * (b t) ^ 2) (Ico 0 T) t) ∧
      (∀ t ∈ Ioo 0 T, deriv (deriv b) t = 2 * α * (b t) ^ 2) ∧
      (∀ t ∈ Ioo 0 T, (1 / 2) * (deriv b t) ^ 2 =
        (2 / 3) * α * (b t) ^ 3 + vTypeEnergy α (deriv (deriv f) 0) (deriv (deriv g) 0)) := by
  intro b b'
  obtain ⟨hT, _, _, hf0, _, _⟩ := isCosmologicalWaveSolBefore_iff.1 hsol
  obtain ⟨_, _, _, _, _, _, hb_d, hb'_d, _, hb_ode⟩ := critical_point_coupled_odes_of_sol hsol hu3
  have ha_zero := (deriv_space_zero_of_critical_point hsol hu3 hf' hg').1
  have hb0 : b 0 = deriv (deriv f) 0 := by
    dsimp [b]; rw [show u 0 = f from funext hf0]
  have hb'0 : b' 0 = deriv (deriv g) 0 := by simp [b']
  have hb'_eq : EqOn b' (fun t ↦ deriv (deriv g) 0 +
      2 * α * ∫ τ in (0 : ℝ)..t, ((b τ) ^ 2 +
        deriv (u τ) 0 * deriv (deriv (deriv (u τ))) 0)) (Ico 0 T) := by
    intro t ht
    dsimp [b']
    congr 2
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [uIcc_of_le ht.1] at hτ
    rw [ha_zero τ ⟨hτ.1, hτ.2.trans_lt ht.2⟩, zero_mul, add_zero]
  have hb_d' : ∀ t ∈ Ico 0 T, HasDerivWithinAt b (b' t) (Ico 0 T) t := fun t ht ↦
    (hb_d t ht).congr_deriv (hb'_eq ht).symm
  have hb'_d' : ∀ t ∈ Ico 0 T, HasDerivWithinAt b' (2 * α * (b t) ^ 2) (Ico 0 T) t := by
    intro t ht
    have hd := (hb'_d t ht).congr hb'_eq (hb'_eq ht)
    dsimp only at hd
    rwa [ha_zero t ht, mul_zero, zero_mul, add_zero] at hd
  have hode : ∀ t ∈ Ioo 0 T, deriv (deriv b) t = 2 * α * (b t) ^ 2 := fun t ht ↦ by
    have h := hb_ode t ht
    dsimp only at h
    rwa [ha_zero t (Ioo_subset_Ico_self ht), mul_zero, zero_mul, add_zero] at h
  have henergy : ∀ t ∈ Ioo 0 T, (1 / 2) * (deriv b t) ^ 2 =
      (2 / 3) * α * (b t) ^ 3 + vTypeEnergy α (deriv (deriv f) 0) (deriv (deriv g) 0) := by
    intro t ht
    let E : ℝ → ℝ := fun s ↦ (1 / 2) * (b' s) ^ 2 - (2 / 3) * α * (b s) ^ 3
    have hb'_cont : ContinuousOn b' (Icc 0 t) := fun s hs ↦
      (hb'_d' s ⟨hs.1, hs.2.trans_lt ht.2⟩).continuousWithinAt.mono (Icc_subset_Ico_right ht.2)
    have hb_cont : ContinuousOn b (Icc 0 t) := fun s hs ↦
      (hb_d' s ⟨hs.1, hs.2.trans_lt ht.2⟩).continuousWithinAt.mono (Icc_subset_Ico_right ht.2)
    have hE_cont : ContinuousOn E (Icc 0 t) :=
      (continuousOn_const.mul (hb'_cont.pow 2)).sub (continuousOn_const.mul (hb_cont.pow 3))
    have hE_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt E 0 s := by
      intro s hs
      have hsT : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans ht.2⟩
      have hds := (hb_d' s (Ioo_subset_Ico_self hsT)).hasDerivAt (Ico_mem_nhds_iff.2 hsT)
      have hds' := (hb'_d' s (Ioo_subset_Ico_self hsT)).hasDerivAt (Ico_mem_nhds_iff.2 hsT)
      convert (((hds'.pow 2).const_mul (1 / 2)).sub ((hds.pow 3).const_mul ((2 / 3) * α))) using 1
      ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1.le hE_cont hE_deriv
      intervalIntegrable_const
    rw [intervalIntegral.integral_zero] at hftc
    have hE_eq : E t = E 0 := by linarith
    have hdt : deriv b t = b' t :=
      ((hb_d' t (Ioo_subset_Ico_self ht)).hasDerivAt (Ico_mem_nhds_iff.2 ht)).deriv
    rw [hdt]
    dsimp [E] at hE_eq
    rw [hb0, hb'0] at hE_eq
    rw [vTypeEnergy_def]
    linarith
  refine ⟨hb0, hb'0, ?_, hb_d', hb'_d', hode, henergy⟩
  simpa [hb'0] using hb_d' 0 ⟨le_rfl, hT⟩

end CriticalPointODE

/-! ### 3. Erratum Counterexamples -/

section ErratumDisproofs

/-- **Counterexample to finite-time turning when `vTypeEnergy = 0`.** For $\alpha = 3$,
$f(x) = \frac{1}{2} x^2$, and $g(x) = -x^2$, the critical-point energy vanishes, the turning
integral diverges, and the exact global smooth solution $u(t, x) = \frac{1}{2 (t + 1)^2} x^2$
satisfies $\partial_x^2 u(t, 0) > 0 = b_*$ for every $t \ge 0$. -/
theorem erratum_turning_time_zero_energy_disproof :
    let f : ℝ → ℝ := fun x ↦ (1 / 2) * x ^ 2
    let g : ℝ → ℝ := fun x ↦ -x ^ 2
    let u : ℝ → ℝ → ℝ := fun t x ↦ (1 / (2 * (t + 1) ^ 2)) * x ^ 2
    deriv f 0 = 0 ∧ deriv g 0 = 0 ∧ deriv (deriv g) 0 < 0 ∧
      vTypeEnergy 3 (deriv (deriv f) 0) (deriv (deriv g) 0) = 0 ∧
      ¬ IntervalIntegrable
          (fun b ↦ 1 / Real.sqrt ((4 / 3) * 3 * b ^ 3 +
            2 * vTypeEnergy 3 (deriv (deriv f) 0) (deriv (deriv g) 0)))
          volume (vTypeTurningCurvature 3 (vTypeEnergy 3 (deriv (deriv f) 0) (deriv (deriv g) 0)))
          (deriv (deriv f) 0) ∧
      ContDiffOn ℝ ∞ (uncurry u) (Ici 0 ×ˢ univ) ∧
      IsGlobalCosmologicalWaveSol 3 0 f g u ∧
      (∀ t ≥ 0, deriv (deriv (u t)) 0 ≠
        vTypeTurningCurvature 3 (vTypeEnergy 3 (deriv (deriv f) 0) (deriv (deriv g) 0)) ∧
        0 < deriv (deriv (u t)) 0) := by
  intro f g u
  have hf' : deriv f = fun x ↦ x := by
    ext x; dsimp [f]
    exact (by simpa using (hasDerivAt_pow 2 x).const_mul (1 / 2 : ℝ) :
      HasDerivAt (fun x ↦ (1 / 2) * x ^ 2) x x).deriv
  have hg' : deriv g = fun x ↦ -2 * x := by
    ext x; dsimp [g]
    exact (by convert (hasDerivAt_pow 2 x).neg using 1; ring :
      HasDerivAt (fun x ↦ -x ^ 2) (-2 * x) x).deriv
  have hf'0 : deriv f 0 = 0 := by rw [hf']
  have hg'0 : deriv g 0 = 0 := by rw [hg']; simp
  have hf''0 : deriv (deriv f) 0 = 1 := by rw [hf']; simp
  have hg''0 : deriv (deriv g) 0 = -2 := by rw [hg']; simp
  have hc : vTypeEnergy 3 1 (-2) = 0 := by rw [vTypeEnergy_def]; norm_num
  have hbStar : vTypeTurningCurvature 3 0 = 0 :=
    (vTypeTurningCurvature_eq_zero_iff (by norm_num)).2 rfl
  have hnot : ¬ IntervalIntegrable (fun b ↦ 1 / Real.sqrt ((4 / 3) * 3 * b ^ 3 + 2 * 0))
      volume 0 1 := by
    have h := not_intervalIntegrable_vTypeTurningTime_of_energy_eq_zero
      (by norm_num : (0 : ℝ) < 3) one_pos hc
    rwa [hc] at h
  have ht₀ : Real.sqrt (3 / (3 * 1)) = 1 := by norm_num
  have hode := smooth_curvature_neg_vel_energy_zero (α := 3) (f₂ := 1) (g₂ := -2)
    (by norm_num) (by norm_num) hc
  obtain ⟨_, ht₀_pos, hB_smooth, hB0, hBd1, hBd0, hB_ode, hB_pos, _⟩ := hode
  have hB_ode' : ∀ t ∈ Ioi (-Real.sqrt (3 / (3 * 1))),
      deriv (deriv (fun s ↦ 3 / (3 * (s + Real.sqrt (3 / (3 * 1))) ^ 2))) t =
        2 * 3 * (3 / (3 * (t + Real.sqrt (3 / (3 * 1))) ^ 2)) ^ 2 := by
    intro t ht
    have hev : deriv (fun s ↦ 3 / (3 * (s + Real.sqrt (3 / (3 * 1))) ^ 2)) =ᶠ[𝓝 t]
        fun s ↦ -6 / (3 * (s + Real.sqrt (3 / (3 * 1))) ^ 3) := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs using (hBd1 s hs).deriv
    rw [hev.deriv_eq]
    exact (hB_ode t ht).deriv
  have hquad := isGlobalCosmologicalWaveSol_quadratic_profile (α := 3) (f₀ := 0) (g₀ := 0)
    (f₂ := 1) (g₂ := -2) ht₀_pos hB_smooth hB0 hBd0 hB_ode'
  have hu_eq : (fun t x ↦ (0 : ℝ) + 0 * t +
      (1 / 2) * (3 / (3 * (t + Real.sqrt (3 / (3 * 1))) ^ 2)) * x ^ 2) = u := by
    ext t x; dsimp [u]; rw [ht₀, zero_mul, zero_add, zero_add]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  have hf_eq : (fun x : ℝ ↦ (0 : ℝ) + (1 / 2) * 1 * x ^ 2) = f := by ext x; dsimp [f]; ring
  have hg_eq : (fun x : ℝ ↦ (0 : ℝ) + (1 / 2) * (-2) * x ^ 2) = g := by ext x; dsimp [g]; ring
  rw [hu_eq, hf_eq, hg_eq] at hquad
  refine ⟨hf'0, hg'0, by linarith, ?_, ?_, hquad.1, hquad.2.1, fun t ht ↦ ?_⟩
  · rw [hf''0, hg''0, hc]
  · rw [hf''0, hg''0, hc, hbStar]; exact hnot
  · have hpos : 0 < deriv (deriv (u t)) 0 := by
      rw [hquad.2.2 t]
      exact hB_pos t ht
    rw [hf''0, hg''0, hc, hbStar]
    exact ⟨hpos.ne', hpos⟩

/-- **Counterexample to vanishing field velocity at the turning time.** At $\alpha = 1$, $f = 0$,
and $g(x) = 1 - \frac{1}{2} x^2$, the critical-point curvature $\partial_x^2 u(t, 0)$ turns at
$t_- > 0$ with $\partial_t \partial_x^2 u(t_-, 0) = 0$, yet the field velocity satisfies
$\partial_t u(t_-, 0) = 1 \ne 0$. -/
theorem erratum_turning_time_field_velocity_disproof :
    let f : ℝ → ℝ := 0
    let g : ℝ → ℝ := fun x ↦ 1 - (1 / 2) * x ^ 2
    let tₘ : ℝ := vTypeTurningTime 1 0 (-1)
    let tₚ : ℝ := vTypeBlowupTime 1 (vTypeTurningCurvature 1 (vTypeEnergy 1 0 (-1))) 0
    0 < tₘ ∧ tₘ < tₘ + tₚ ∧
      ∃ u : ℝ → ℝ → ℝ,
        ContDiffOn ℝ ∞ (uncurry u) (Ico 0 (tₘ + tₚ) ×ˢ univ) ∧
        IsCosmologicalWaveSolBefore 1 0 (tₘ + tₚ) f g u ∧
        deriv (deriv (u tₘ)) 0 = vTypeTurningCurvature 1 (vTypeEnergy 1 0 (-1)) ∧
        HasDerivAt (fun t ↦ deriv (deriv (u t)) 0) 0 tₘ ∧
        deriv (fun s ↦ u s 0) tₘ = 1 ∧
        deriv (fun s ↦ u s 0) tₘ ≠ 0 := by
  intro f g tₘ tₚ
  have hc : vTypeEnergy 1 0 (-1) ≠ 0 := by rw [vTypeEnergy_def]; norm_num
  have htₘ_pos : 0 < tₘ := vTypeTurningTime_pos one_pos (by norm_num) hc
  have hb_ne : vTypeTurningCurvature 1 (vTypeEnergy 1 0 (-1)) ≠ 0 :=
    fun h0 ↦ hc ((vTypeTurningCurvature_eq_zero_iff one_ne_zero).1 h0)
  have htₚ_pos : 0 < tₚ := vTypeBlowupTime_pos one_pos (Or.inr hb_ne)
  obtain ⟨δ, hδ, B, hB_smooth, hB0, hBd0, hB_ode, _, hBtₘ, hBdtₘ, _, _⟩ :=
    exists_smooth_curvature_neg_vel_ne_zero (α := 1) (f₂ := 0) (g₂ := -1)
      one_pos (by norm_num) hc
  have hquad := isCosmologicalWaveSolBefore_quadratic_profile (α := 1) (T := tₘ + tₚ)
    (δ := δ) (f₀ := 0) (g₀ := 1) (f₂ := 0) (g₂ := -1) (by linarith) hδ hB_smooth hB0 hBd0 hB_ode
  let u : ℝ → ℝ → ℝ := fun t x ↦ 0 + 1 * t + (1 / 2) * B t * x ^ 2
  have hf_eq : (fun x : ℝ ↦ (0 : ℝ) + (1 / 2) * 0 * x ^ 2) = f := by ext x; simp [f]
  have hg_eq : (fun x : ℝ ↦ (1 : ℝ) + (1 / 2) * (-1) * x ^ 2) = g := by
    ext x; dsimp [g]; ring
  rw [hf_eq, hg_eq] at hquad
  have hcurv_eq : (fun t ↦ deriv (deriv (u t)) 0) = B := funext hquad.2.2
  have hu0 : (fun s ↦ u s 0) = id := by ext s; simp [u]
  refine ⟨htₘ_pos, by linarith, u, hquad.1, hquad.2.1, ?_, ?_, ?_, ?_⟩
  · rw [hquad.2.2 tₘ]; exact hBtₘ
  · rw [hcurv_eq]; exact hBdtₘ
  · rw [hu0]; simp
  · rw [hu0]; simp

end ErratumDisproofs

/-! ### 4. V-Type Curvature Blowup Dichotomy and Scaling Laws -/

section VTypeBlowupDichotomy

private lemma eqOn_curvature_of_ode {α T δ Tmax : ℝ} {f g : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    {B : ℝ → ℝ} (hsol : IsCosmologicalWaveSolBefore α 0 T f g u)
    (hu3 : ContDiffOn ℝ 3 (uncurry u) (Ico 0 T ×ˢ univ))
    (hf' : deriv f 0 = 0) (hg' : deriv g 0 = 0)
    (hδ : 0 < δ) (hB_smooth : ContDiffOn ℝ ∞ B (Ioo (-δ) Tmax))
    (hB0 : B 0 = deriv (deriv f) 0) (hBd0 : HasDerivAt B (deriv (deriv g) 0) 0)
    (hB_ode : ∀ t ∈ Ioo (-δ) Tmax, deriv (deriv B) t = 2 * α * (B t) ^ 2)
    (hT_le : T ≤ Tmax) :
    EqOn (fun t ↦ deriv (deriv (u t)) 0) B (Ico 0 T) := by
  obtain ⟨hb0, hb'0, _, hb_d, hb'_d, _, _⟩ :=
    curvature_ode_and_energy_of_critical_point hsol hu3 hf' hg'
  have hsub : Ico 0 T ⊆ Ioo (-δ) Tmax := fun t ht ↦ ⟨by linarith [ht.1], ht.2.trans_le hT_le⟩
  have hB2 : ContDiffOn ℝ 2 B (Ioo (-δ) Tmax) := hB_smooth.of_le (by simp)
  have hB'1 : ContDiffOn ℝ 1 (deriv B) (Ioo (-δ) Tmax) :=
    hB2.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hB_d : ∀ t ∈ Ico 0 T, HasDerivWithinAt B (deriv B t) (Ico 0 T) t := fun t ht ↦
    ((hB2.differentiableOn (by norm_num) t (hsub ht)).differentiableAt
      (isOpen_Ioo.mem_nhds (hsub ht))).hasDerivAt.hasDerivWithinAt
  have hB'_d : ∀ t ∈ Ico 0 T, HasDerivWithinAt (deriv B) (2 * α * (B t) ^ 2) (Ico 0 T) t := by
    intro t ht
    have hd := ((hB'1.differentiableOn one_ne_zero t (hsub ht)).differentiableAt
      (isOpen_Ioo.mem_nhds (hsub ht))).hasDerivAt
    rw [hB_ode t (hsub ht)] at hd
    exact hd.hasDerivWithinAt
  exact curvature_ode_unique_on_Ico hb_d hb'_d hB_d hB'_d
    (hb0.trans hB0.symm) (hb'0.trans hBd0.deriv.symm)

private lemma le_blowupTime_of_tendsto_atTop {α T δ Tmax : ℝ} {f g : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    {B : ℝ → ℝ} (hsol : IsCosmologicalWaveSolBefore α 0 T f g u)
    (hu3 : ContDiffOn ℝ 3 (uncurry u) (Ico 0 T ×ˢ univ))
    (hf' : deriv f 0 = 0) (hg' : deriv g 0 = 0)
    (hδ : 0 < δ) (hTmax : 0 < Tmax) (hB_smooth : ContDiffOn ℝ ∞ B (Ioo (-δ) Tmax))
    (hB0 : B 0 = deriv (deriv f) 0) (hBd0 : HasDerivAt B (deriv (deriv g) 0) 0)
    (hB_ode : ∀ t ∈ Ioo (-δ) Tmax, deriv (deriv B) t = 2 * α * (B t) ^ 2)
    (hB_top : Tendsto B (𝓝[<] Tmax) atTop) :
    T ≤ Tmax ∧ EqOn (fun t ↦ deriv (deriv (u t)) 0) B (Ico 0 T) := by
  have hle : T ≤ Tmax := by
    by_contra hlt
    push Not at hlt
    obtain ⟨hb0, hb'0, _, hb_d, hb'_d, _, _⟩ :=
      curvature_ode_and_energy_of_critical_point hsol hu3 hf' hg'
    let b : ℝ → ℝ := fun t ↦ deriv (deriv (u t)) 0
    let b' : ℝ → ℝ := fun t ↦ deriv (deriv g) 0 + 2 * α * ∫ τ in (0 : ℝ)..t, (b τ) ^ 2
    have hsub : Ico 0 Tmax ⊆ Ico 0 T := Ico_subset_Ico_right hlt.le
    have hsub_open : Ico 0 Tmax ⊆ Ioo (-δ) Tmax := fun t ht ↦ ⟨by linarith [ht.1], ht.2⟩
    have hB2 : ContDiffOn ℝ 2 B (Ioo (-δ) Tmax) := hB_smooth.of_le (by simp)
    have hB'1 : ContDiffOn ℝ 1 (deriv B) (Ioo (-δ) Tmax) :=
      hB2.deriv_of_isOpen isOpen_Ioo (by norm_num)
    have hB_d : ∀ t ∈ Ico 0 Tmax, HasDerivWithinAt B (deriv B t) (Ico 0 Tmax) t := fun t ht ↦
      ((hB2.differentiableOn (by norm_num) t (hsub_open ht)).differentiableAt
        (isOpen_Ioo.mem_nhds (hsub_open ht))).hasDerivAt.hasDerivWithinAt
    have hB'_d :
        ∀ t ∈ Ico 0 Tmax, HasDerivWithinAt (deriv B) (2 * α * (B t) ^ 2) (Ico 0 Tmax) t := by
      intro t ht
      have hd := ((hB'1.differentiableOn one_ne_zero t (hsub_open ht)).differentiableAt
        (isOpen_Ioo.mem_nhds (hsub_open ht))).hasDerivAt
      rw [hB_ode t (hsub_open ht)] at hd
      exact hd.hasDerivWithinAt
    have heq : EqOn b B (Ico 0 Tmax) := curvature_ode_unique_on_Ico
      (fun t ht ↦ (hb_d t (hsub ht)).mono hsub) (fun t ht ↦ (hb'_d t (hsub ht)).mono hsub)
      hB_d hB'_d (hb0.trans hB0.symm) (hb'0.trans hBd0.deriv.symm)
    have hb_cont : ContinuousWithinAt b (Ico 0 T) Tmax :=
      (hb_d Tmax ⟨hTmax.le, hlt⟩).continuousWithinAt
    have hmem : Ico 0 T ∈ 𝓝[<] Tmax :=
      mem_of_superset (Ioo_mem_nhdsLT hTmax) fun t ht ↦ ⟨ht.1.le, ht.2.trans hlt⟩
    have hb_lim : Tendsto b (𝓝[<] Tmax) (𝓝 (b Tmax)) :=
      hb_cont.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨nhdsWithin_le_nhds, hmem⟩)
    have hev : B =ᶠ[𝓝[<] Tmax] b := by
      filter_upwards [Ioo_mem_nhdsLT hTmax] with t ht using (heq (Ioo_subset_Ico_self ht)).symm
    have hB_lim : Tendsto B (𝓝[<] Tmax) (𝓝 (b Tmax)) := hb_lim.congr' hev.symm
    exact not_tendsto_nhds_of_tendsto_atTop hB_top (b Tmax) hB_lim
  exact ⟨hle, eqOn_curvature_of_ode hsol hu3 hf' hg' hδ hB_smooth hB0 hBd0 hB_ode hle⟩

private lemma not_global_sol_of_lifespan_bound {α Tmax : ℝ} {f g : ℝ → ℝ}
    (hTmax : 0 < Tmax)
    (hbound : ∀ T u, IsCosmologicalWaveSolBefore α 0 T f g u →
      ContDiffOn ℝ 3 (uncurry u) (Ico 0 T ×ˢ univ) → T ≤ Tmax) :
    ¬ ∃ u : ℝ → ℝ → ℝ,
      IsGlobalCosmologicalWaveSol α 0 f g u ∧ ContDiffOn ℝ 3 (uncurry u) (Ici 0 ×ˢ univ) := by
  rintro ⟨u, hglob, hu3⟩
  have hle := hbound (Tmax + 1) u (hglob.toBefore (by linarith))
    (hu3.mono (prod_mono (fun _ h ↦ h.1) Subset.rfl))
  linarith

private lemma blowup_of_increasing_trajectory {α δ tₚ : ℝ} {f g : ℝ → ℝ} {B : ℝ → ℝ}
    (hf' : deriv f 0 = 0) (hg' : deriv g 0 = 0) (hδ : 0 < δ) (htₚ : 0 < tₚ)
    (hB_smooth : ContDiffOn ℝ ∞ B (Ioo (-δ) tₚ)) (hB0 : B 0 = deriv (deriv f) 0)
    (hBd0 : HasDerivAt B (deriv (deriv g) 0) 0)
    (hB_ode : ∀ t ∈ Ioo (-δ) tₚ, deriv (deriv B) t = 2 * α * (B t) ^ 2)
    (hB_mono : StrictMonoOn B (Ico 0 tₚ)) (hB_top : Tendsto B (𝓝[<] tₚ) atTop) :
    (∀ T u, IsCosmologicalWaveSolBefore α 0 T f g u →
      ContDiffOn ℝ 3 (uncurry u) (Ico 0 T ×ˢ univ) →
      T ≤ tₚ ∧ StrictMonoOn (fun t ↦ deriv (deriv (u t)) 0) (Ico 0 T)) ∧
      (¬ ∃ u : ℝ → ℝ → ℝ,
        IsGlobalCosmologicalWaveSol α 0 f g u ∧ ContDiffOn ℝ 3 (uncurry u) (Ici 0 ×ˢ univ)) ∧
      (∀ u, IsCosmologicalWaveSolBefore α 0 tₚ f g u →
        ContDiffOn ℝ 3 (uncurry u) (Ico 0 tₚ ×ˢ univ) →
        Tendsto (fun t ↦ deriv (deriv (u t)) 0) (𝓝[<] tₚ) atTop) := by
  have hmain : ∀ T u, IsCosmologicalWaveSolBefore α 0 T f g u →
      ContDiffOn ℝ 3 (uncurry u) (Ico 0 T ×ˢ univ) →
      T ≤ tₚ ∧ StrictMonoOn (fun t ↦ deriv (deriv (u t)) 0) (Ico 0 T) := by
    intro T u hsol hu3
    obtain ⟨hT_le, heq⟩ := le_blowupTime_of_tendsto_atTop hsol hu3 hf' hg' hδ htₚ
      hB_smooth hB0 hBd0 hB_ode hB_top
    refine ⟨hT_le, fun s₁ hs₁ s₂ hs₂ h12 ↦ ?_⟩
    rw [heq hs₁, heq hs₂]
    exact hB_mono (Ico_subset_Ico_right hT_le hs₁) (Ico_subset_Ico_right hT_le hs₂) h12
  refine ⟨hmain, not_global_sol_of_lifespan_bound htₚ fun T u hs hu ↦ (hmain T u hs hu).1,
    fun u hsol hu3 ↦ ?_⟩
  have heq := eqOn_curvature_of_ode hsol hu3 hf' hg' hδ hB_smooth hB0 hBd0 hB_ode le_rfl
  refine hB_top.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT htₚ] with t ht using (heq (Ioo_subset_Ico_self ht)).symm

/-- **Finite-time curvature blowup for positive initial curvature velocity.** When $\alpha > 0$,
$f'(0) = g'(0) = 0$, and $g''(0) > 0$, the critical-point curvature $\partial_x^2 u(t, 0)$ of
every $C^3$ solution on $[0, T)$ strictly increases on $[0, T)$ and forces $T \le t_+$; no global
$C^3$ solution exists, and if $T = t_+$ then $\partial_x^2 u(t, 0) \to +\infty$ as $t \to t_+^-$. -/
theorem curvature_blowup_of_pos_vel {α : ℝ} {f g : ℝ → ℝ} (hα : 0 < α)
    (hf' : deriv f 0 = 0) (hg' : deriv g 0 = 0) (hg'' : 0 < deriv (deriv g) 0) :
    (let tₚ := vTypeBlowupTime α (deriv (deriv f) 0) (deriv (deriv g) 0)
    (∀ T u, IsCosmologicalWaveSolBefore α 0 T f g u →
      ContDiffOn ℝ 3 (uncurry u) (Ico 0 T ×ˢ univ) →
      T ≤ tₚ ∧ StrictMonoOn (fun t ↦ deriv (deriv (u t)) 0) (Ico 0 T)) ∧
      (¬ ∃ u : ℝ → ℝ → ℝ,
        IsGlobalCosmologicalWaveSol α 0 f g u ∧ ContDiffOn ℝ 3 (uncurry u) (Ici 0 ×ˢ univ)) ∧
      (∀ u, IsCosmologicalWaveSolBefore α 0 tₚ f g u →
        ContDiffOn ℝ 3 (uncurry u) (Ico 0 tₚ ×ˢ univ) →
        Tendsto (fun t ↦ deriv (deriv (u t)) 0) (𝓝[<] tₚ) atTop)) := by
  dsimp only
  have htₚ_pos : 0 < vTypeBlowupTime α (deriv (deriv f) 0) (deriv (deriv g) 0) :=
    vTypeBlowupTime_pos hα (Or.inl hg''.ne')
  obtain ⟨δ, hδ, B, hB_smooth, hB0, hBd0, hB_ode, hB_mono, hB_top⟩ :=
    exists_smooth_curvature_pos_vel hα hg''
  exact blowup_of_increasing_trajectory hf' hg' hδ htₚ_pos hB_smooth hB0 hBd0 hB_ode hB_mono hB_top

/-- **Turning and finite-time curvature blowup for negative initial curvature velocity and nonzero
energy.** When $\alpha > 0$, $f'(0) = g'(0) = 0$, $g''(0) < 0$, and
$c = \mathrm{vTypeEnergy}\,\alpha\,f''(0)\,g''(0) \ne 0$, every $C^3$ solution on $[0, T)$
satisfies $T \le t_- + t_+$; for $t_- < T$ the curvature $\partial_x^2 u(t, 0)$ strictly decreases
on $[0, t_-]$ to the turning value $b_*$ with zero time derivative at $t_-$, then strictly
increases on $[t_-, T)$; no global $C^3$ solution exists, and if $T = t_- + t_+$ then
$\partial_x^2 u(t, 0) \to +\infty$ as $t \to (t_- + t_+)^-$. -/
theorem curvature_turning_and_blowup_of_neg_vel_ne_zero {α : ℝ} {f g : ℝ → ℝ} (hα : 0 < α)
    (hf' : deriv f 0 = 0) (hg' : deriv g 0 = 0) (hg'' : deriv (deriv g) 0 < 0)
    (hc : vTypeEnergy α (deriv (deriv f) 0) (deriv (deriv g) 0) ≠ 0) :
    (let c := vTypeEnergy α (deriv (deriv f) 0) (deriv (deriv g) 0)
    let bStar := vTypeTurningCurvature α c
    let tₘ := vTypeTurningTime α (deriv (deriv f) 0) (deriv (deriv g) 0)
    let tₚ := vTypeBlowupTime α bStar 0
    0 < tₘ ∧ 0 < tₚ ∧
      (∀ T u, IsCosmologicalWaveSolBefore α 0 T f g u →
        ContDiffOn ℝ 3 (uncurry u) (Ico 0 T ×ˢ univ) →
        T ≤ tₘ + tₚ ∧
          (T ≤ tₘ → StrictAntiOn (fun t ↦ deriv (deriv (u t)) 0) (Ico 0 T)) ∧
          (tₘ < T →
            StrictAntiOn (fun t ↦ deriv (deriv (u t)) 0) (Icc 0 tₘ) ∧
            deriv (deriv (u tₘ)) 0 = bStar ∧
            HasDerivAt (fun t ↦ deriv (deriv (u t)) 0) 0 tₘ ∧
            StrictMonoOn (fun t ↦ deriv (deriv (u t)) 0) (Ico tₘ T))) ∧
      (¬ ∃ u : ℝ → ℝ → ℝ,
        IsGlobalCosmologicalWaveSol α 0 f g u ∧ ContDiffOn ℝ 3 (uncurry u) (Ici 0 ×ˢ univ)) ∧
      (∀ u, IsCosmologicalWaveSolBefore α 0 (tₘ + tₚ) f g u →
        ContDiffOn ℝ 3 (uncurry u) (Ico 0 (tₘ + tₚ) ×ˢ univ) →
        Tendsto (fun t ↦ deriv (deriv (u t)) 0) (𝓝[<] (tₘ + tₚ)) atTop)) := by
  dsimp only
  let c := vTypeEnergy α (deriv (deriv f) 0) (deriv (deriv g) 0)
  let bStar := vTypeTurningCurvature α c
  let tₘ := vTypeTurningTime α (deriv (deriv f) 0) (deriv (deriv g) 0)
  let tₚ := vTypeBlowupTime α bStar 0
  have htₘ_pos : 0 < tₘ := vTypeTurningTime_pos hα hg'' hc
  have hb_ne : bStar ≠ 0 := fun h0 ↦ hc ((vTypeTurningCurvature_eq_zero_iff hα.ne').1 h0)
  have htₚ_pos : 0 < tₚ := vTypeBlowupTime_pos hα (Or.inr hb_ne)
  have hTmax_pos : 0 < tₘ + tₚ := add_pos htₘ_pos htₚ_pos
  obtain ⟨δ, hδ, B, hB_smooth, hB0, hBd0, hB_ode, hB_anti, hBtₘ, hBdtₘ, hB_mono, hB_top⟩ :=
    exists_smooth_curvature_neg_vel_ne_zero hα hg'' hc
  have hmain : ∀ T u, IsCosmologicalWaveSolBefore α 0 T f g u →
      ContDiffOn ℝ 3 (uncurry u) (Ico 0 T ×ˢ univ) →
      T ≤ tₘ + tₚ ∧
        (T ≤ tₘ → StrictAntiOn (fun t ↦ deriv (deriv (u t)) 0) (Ico 0 T)) ∧
        (tₘ < T →
          StrictAntiOn (fun t ↦ deriv (deriv (u t)) 0) (Icc 0 tₘ) ∧
          deriv (deriv (u tₘ)) 0 = bStar ∧
          HasDerivAt (fun t ↦ deriv (deriv (u t)) 0) 0 tₘ ∧
          StrictMonoOn (fun t ↦ deriv (deriv (u t)) 0) (Ico tₘ T)) := by
    intro T u hsol hu3
    obtain ⟨hT_le, heq⟩ := le_blowupTime_of_tendsto_atTop hsol hu3 hf' hg' hδ hTmax_pos
      hB_smooth hB0 hBd0 hB_ode hB_top
    refine ⟨hT_le, fun hTtₘ s₁ hs₁ s₂ hs₂ h12 ↦ ?_, fun htₘT ↦ ?_⟩
    · rw [heq hs₁, heq hs₂]
      exact hB_anti ⟨hs₁.1, hs₁.2.le.trans hTtₘ⟩ ⟨hs₂.1, hs₂.2.le.trans hTtₘ⟩ h12
    · have hIcc_sub : Icc 0 tₘ ⊆ Ico 0 T := Icc_subset_Ico_right htₘT
      refine ⟨fun s₁ hs₁ s₂ hs₂ h12 ↦ ?_, ?_, ?_, fun s₁ hs₁ s₂ hs₂ h12 ↦ ?_⟩
      · rw [heq (hIcc_sub hs₁), heq (hIcc_sub hs₂)]
        exact hB_anti hs₁ hs₂ h12
      · have h := heq ⟨htₘ_pos.le, htₘT⟩; dsimp only at h; rw [h, hBtₘ]
      · refine hBdtₘ.congr_of_eventuallyEq ?_
        filter_upwards [isOpen_Ioo.mem_nhds ⟨htₘ_pos, htₘT⟩] with s hs
        exact heq (Ioo_subset_Ico_self hs)
      · rw [heq ⟨htₘ_pos.le.trans hs₁.1, hs₁.2⟩, heq ⟨htₘ_pos.le.trans hs₂.1, hs₂.2⟩]
        exact hB_mono ⟨hs₁.1, hs₁.2.trans_le hT_le⟩ ⟨hs₂.1, hs₂.2.trans_le hT_le⟩ h12
  refine ⟨htₘ_pos, htₚ_pos, hmain,
    not_global_sol_of_lifespan_bound hTmax_pos fun T u hs hu ↦ (hmain T u hs hu).1,
    fun u hsol hu3 ↦ ?_⟩
  have heq := eqOn_curvature_of_ode hsol hu3 hf' hg' hδ hB_smooth hB0 hBd0 hB_ode le_rfl
  refine hB_top.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT hTmax_pos] with t ht using (heq (Ioo_subset_Ico_self ht)).symm

/-- **Global curvature decay when `g''(0) < 0` and `vTypeEnergy = 0`.** When $\alpha > 0$,
$f'(0) = g'(0) = 0$, $g''(0) < 0$, and $c = \mathrm{vTypeEnergy}\,\alpha\,f''(0)\,g''(0) = 0$,
the critical-point curvature of any $C^3$ solution on $[0, T)$ is given explicitly by
$3 / (\alpha (t + \sqrt{3 / (\alpha f''(0))})^2) > 0$, and every global $C^3$ solution has
$\partial_x^2 u(t, 0) \to 0$ as $t \to +\infty$. -/
theorem curvature_decay_of_neg_vel_energy_eq_zero {α : ℝ} {f g : ℝ → ℝ} (hα : 0 < α)
    (hf' : deriv f 0 = 0) (hg' : deriv g 0 = 0) (hg'' : deriv (deriv g) 0 < 0)
    (hc : vTypeEnergy α (deriv (deriv f) 0) (deriv (deriv g) 0) = 0) :
    (let t₀ := Real.sqrt (3 / (α * deriv (deriv f) 0))
    (∀ T u, IsCosmologicalWaveSolBefore α 0 T f g u →
      ContDiffOn ℝ 3 (uncurry u) (Ico 0 T ×ˢ univ) →
      ∀ t ∈ Ico 0 T, deriv (deriv (u t)) 0 = 3 / (α * (t + t₀) ^ 2) ∧
        0 < deriv (deriv (u t)) 0) ∧
      (∀ u, IsGlobalCosmologicalWaveSol α 0 f g u →
        ContDiffOn ℝ 3 (uncurry u) (Ici 0 ×ˢ univ) →
        Tendsto (fun t ↦ deriv (deriv (u t)) 0) atTop (𝓝 0))) := by
  dsimp only
  let t₀ := Real.sqrt (3 / (α * deriv (deriv f) 0))
  obtain ⟨_, ht₀_pos, hB₀_smooth, hB₀_0, hB₀_d1, hB₀_d0, hB₀_d2, hB₀_pos, hB₀_top⟩ :=
    smooth_curvature_neg_vel_energy_zero hα hg'' hc
  let B₀ : ℝ → ℝ := fun t ↦ 3 / (α * (t + t₀) ^ 2)
  have hB₀_ode : ∀ t ∈ Ioi (-t₀), deriv (deriv B₀) t = 2 * α * (B₀ t) ^ 2 := by
    intro t ht
    have hev : deriv B₀ =ᶠ[𝓝 t] fun s ↦ -6 / (α * (s + t₀) ^ 3) := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs using (hB₀_d1 s hs).deriv
    rw [hev.deriv_eq]
    exact (hB₀_d2 t ht).deriv
  have hloc : ∀ T u, IsCosmologicalWaveSolBefore α 0 T f g u →
      ContDiffOn ℝ 3 (uncurry u) (Ico 0 T ×ˢ univ) →
      ∀ t ∈ Ico 0 T, deriv (deriv (u t)) 0 = B₀ t ∧ 0 < deriv (deriv (u t)) 0 := by
    intro T u hsol hu3
    have heq := eqOn_curvature_of_ode hsol hu3 hf' hg' ht₀_pos
      (hB₀_smooth.mono Ioo_subset_Ioi_self) hB₀_0 hB₀_d0 (fun t ht ↦ hB₀_ode t ht.1) le_rfl
    intro t ht
    have h := heq ht; dsimp only at h
    rw [h]
    exact ⟨rfl, hB₀_pos t ht.1⟩
  refine ⟨hloc, fun u hglob hu3 ↦ ?_⟩
  refine hB₀_top.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact ((hloc (t + 1) u (hglob.toBefore (by linarith))
    (hu3.mono (prod_mono (fun _ h ↦ h.1) Subset.rfl)) t ⟨ht, lt_add_one t⟩).1).symm

/-- **Finite-time curvature blowup when `g''(0) = 0` and `f''(0) ≠ 0`.** When $\alpha > 0$,
$f'(0) = g'(0) = 0$, $g''(0) = 0$, and $f''(0) \ne 0$, the critical-point curvature
$\partial_x^2 u(t, 0)$ of every $C^3$ solution on $[0, T)$ strictly increases on $[0, T)$ and
forces $T \le t_+$; no global $C^3$ solution exists, and if $T = t_+$ then
$\partial_x^2 u(t, 0) \to +\infty$ as $t \to t_+^-$. -/
theorem curvature_blowup_of_zero_vel {α : ℝ} {f g : ℝ → ℝ} (hα : 0 < α)
    (hf' : deriv f 0 = 0) (hg' : deriv g 0 = 0) (hg'' : deriv (deriv g) 0 = 0)
    (hf'' : deriv (deriv f) 0 ≠ 0) :
    (let tₚ := vTypeBlowupTime α (deriv (deriv f) 0) 0
    (∀ T u, IsCosmologicalWaveSolBefore α 0 T f g u →
      ContDiffOn ℝ 3 (uncurry u) (Ico 0 T ×ˢ univ) →
      T ≤ tₚ ∧ StrictMonoOn (fun t ↦ deriv (deriv (u t)) 0) (Ico 0 T)) ∧
      (¬ ∃ u : ℝ → ℝ → ℝ,
        IsGlobalCosmologicalWaveSol α 0 f g u ∧ ContDiffOn ℝ 3 (uncurry u) (Ici 0 ×ˢ univ)) ∧
      (∀ u, IsCosmologicalWaveSolBefore α 0 tₚ f g u →
        ContDiffOn ℝ 3 (uncurry u) (Ico 0 tₚ ×ˢ univ) →
        Tendsto (fun t ↦ deriv (deriv (u t)) 0) (𝓝[<] tₚ) atTop)) := by
  dsimp only
  have htₚ_pos : 0 < vTypeBlowupTime α (deriv (deriv f) 0) 0 :=
    vTypeBlowupTime_pos hα (Or.inr hf'')
  obtain ⟨B, hB_smooth, hB0, hBd0, hB_ode, _, hB_mono, hB_top⟩ :=
    exists_smooth_curvature_zero_vel hα hf''
  have hBd0' : HasDerivAt B (deriv (deriv g) 0) 0 := by rwa [hg'']
  exact blowup_of_increasing_trajectory hf' hg' htₚ_pos htₚ_pos
    hB_smooth hB0 hBd0' hB_ode hB_mono hB_top

/-- **Identically vanishing curvature when `f''(0) = g''(0) = 0`.** When $f'(0) = g'(0) = 0$ and
$f''(0) = g''(0) = 0$, every $C^3$ solution on $[0, T)$ satisfies $\partial_x^2 u(t, 0) = 0$
for all $t \in [0, T)$. -/
theorem curvature_eq_zero_of_zero_curvatures {α T : ℝ} {f g : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hsol : IsCosmologicalWaveSolBefore α 0 T f g u)
    (hu3 : ContDiffOn ℝ 3 (uncurry u) (Ico 0 T ×ˢ univ))
    (hf' : deriv f 0 = 0) (hg' : deriv g 0 = 0)
    (hf'' : deriv (deriv f) 0 = 0) (hg'' : deriv (deriv g) 0 = 0) :
    ∀ t ∈ Ico 0 T, deriv (deriv (u t)) 0 = 0 := by
  have hT : 0 < T := (isCosmologicalWaveSolBefore_iff.1 hsol).1
  have h0_smooth : ContDiffOn ℝ ∞ (fun _ : ℝ ↦ (0 : ℝ)) (Ioo (-1) T) := contDiffOn_const
  have h0_ode : ∀ t ∈ Ioo (-1) T, deriv (deriv (fun _ : ℝ ↦ (0 : ℝ))) t = 2 * α * (0 : ℝ) ^ 2 :=
    fun _ _ ↦ by simp
  exact eqOn_curvature_of_ode hsol hu3 hf' hg' one_pos h0_smooth hf''.symm
    (by simpa [hg''] using hasDerivAt_const (0 : ℝ) (0 : ℝ)) h0_ode le_rfl

/-- **Scaling law for zero initial displacement curvature.** When $\alpha > 0$,
$f'(0) = g'(0) = f''(0) = 0$, and $g''(0) > 0$, every $C^3$ solution on $[0, T)$ has lifespan
bounded by $\mathrm{vTypeScalingConst} / (\alpha^{1/3} (g''(0))^{1/3})$, no global $C^3$
solution exists, and any $C^3$ solution reaching that horizon has $\partial_x^2 u(t, 0) \to +\infty$
as $t$ approaches it from the left. -/
theorem lifespan_le_scaling_of_zero_disp_curvature {α : ℝ} {f g : ℝ → ℝ} (hα : 0 < α)
    (hf' : deriv f 0 = 0) (hg' : deriv g 0 = 0)
    (hf'' : deriv (deriv f) 0 = 0) (hg'' : 0 < deriv (deriv g) 0) :
    (let tₚ := vTypeScalingConst / (α ^ ((1 : ℝ) / 3) * (deriv (deriv g) 0) ^ ((1 : ℝ) / 3))
    (∀ T u, IsCosmologicalWaveSolBefore α 0 T f g u →
      ContDiffOn ℝ 3 (uncurry u) (Ico 0 T ×ˢ univ) → T ≤ tₚ) ∧
      (¬ ∃ u : ℝ → ℝ → ℝ,
        IsGlobalCosmologicalWaveSol α 0 f g u ∧ ContDiffOn ℝ 3 (uncurry u) (Ici 0 ×ˢ univ)) ∧
      (∀ u, IsCosmologicalWaveSolBefore α 0 tₚ f g u →
        ContDiffOn ℝ 3 (uncurry u) (Ico 0 tₚ ×ˢ univ) →
        Tendsto (fun t ↦ deriv (deriv (u t)) 0) (𝓝[<] tₚ) atTop)) := by
  dsimp only
  have htₚ_eq : vTypeBlowupTime α (deriv (deriv f) 0) (deriv (deriv g) 0) =
      vTypeScalingConst / (α ^ ((1 : ℝ) / 3) * (deriv (deriv g) 0) ^ ((1 : ℝ) / 3)) := by
    rw [hf'', vTypeBlowupTime_zero_left_eq_scaling hα hg'']
  obtain ⟨h1, h2, h3⟩ := curvature_blowup_of_pos_vel hα hf' hg' hg''
  rw [htₚ_eq] at h1 h3
  exact ⟨fun T u hs hu ↦ (h1 T u hs hu).1, h2, h3⟩

/-- **Multi-extrema critical-point blowup-time comparison.** When $\alpha > 0$, if
$\alpha g''(x) \le \alpha g''(x_0)$ for all $x \in S$ and $g''(x_0) > 0$, then
$\mathrm{vTypeBlowupTime}\,\alpha\,0\,(g''(x_0)) = \mathrm{vTypeScalingConst} /
(\alpha g''(x_0))^{1/3}$ is the minimum blowup time among all points $x \in S$ with $g''(x) > 0$. -/
theorem vTypeBlowupTime_zero_left_le_of_max_critical_point {S : Set ℝ} {α x₀ : ℝ} {g : ℝ → ℝ}
    (hα : 0 < α) (hg'' : 0 < deriv (deriv g) x₀)
    (hmax : ∀ x ∈ S, α * deriv (deriv g) x ≤ α * deriv (deriv g) x₀) :
    vTypeBlowupTime α 0 (deriv (deriv g) x₀) =
        vTypeScalingConst / (α * deriv (deriv g) x₀) ^ ((1 : ℝ) / 3) ∧
      ∀ x ∈ S, 0 < deriv (deriv g) x →
        vTypeBlowupTime α 0 (deriv (deriv g) x₀) ≤ vTypeBlowupTime α 0 (deriv (deriv g) x) := by
  have heq₀ : vTypeBlowupTime α 0 (deriv (deriv g) x₀) =
      vTypeScalingConst / (α * deriv (deriv g) x₀) ^ ((1 : ℝ) / 3) := by
    rw [vTypeBlowupTime_zero_left_eq_scaling hα hg'', Real.mul_rpow hα.le hg''.le]
  refine ⟨heq₀, fun x hx hxg ↦ ?_⟩
  rw [heq₀, vTypeBlowupTime_zero_left_eq_scaling hα hxg, ← Real.mul_rpow hα.le hxg.le]
  have hpos : 0 < (α * deriv (deriv g) x) ^ ((1 : ℝ) / 3) :=
    Real.rpow_pos_of_pos (mul_pos hα hxg) _
  have hle : (α * deriv (deriv g) x) ^ ((1 : ℝ) / 3) ≤
      (α * deriv (deriv g) x₀) ^ ((1 : ℝ) / 3) :=
    Real.rpow_le_rpow (mul_pos hα hxg).le (hmax x hx) (by norm_num)
  exact div_le_div_of_nonneg_left vTypeScalingConst_pos.le hpos hle

/-- **Lifespan bound from the dominant critical point when `f = 0`.** Under the critical-point
conditions $x_0 \in S$, $\forall x \in S,\, g'(x) = 0$, $g''(x_0) > 0$, and
$\forall x \in S,\, \alpha g''(x) \le \alpha g''(x_0)$, every $C^3$ solution with initial data
$(0, g)$ on $[0, T)$ satisfies
$T \le \mathrm{vTypeScalingConst} / (\alpha g''(x_0))^{1/3}$ (which bounds every local blowup time
on $S$), and no global $C^3$ solution exists. -/
theorem lifespan_le_of_max_critical_point {S : Set ℝ} {α x₀ : ℝ} {g : ℝ → ℝ}
    (hα : 0 < α) (hx₀ : x₀ ∈ S) (hcrit : ∀ x ∈ S, deriv g x = 0)
    (hg'' : 0 < deriv (deriv g) x₀)
    (hmax : ∀ x ∈ S, α * deriv (deriv g) x ≤ α * deriv (deriv g) x₀) :
    (∀ T u, IsCosmologicalWaveSolBefore α 0 T 0 g u →
      ContDiffOn ℝ 3 (uncurry u) (Ico 0 T ×ˢ univ) →
      T ≤ vTypeScalingConst / (α * deriv (deriv g) x₀) ^ ((1 : ℝ) / 3)) ∧
      (∀ x ∈ S, 0 < deriv (deriv g) x →
        vTypeScalingConst / (α * deriv (deriv g) x₀) ^ ((1 : ℝ) / 3) ≤
          vTypeBlowupTime α 0 (deriv (deriv g) x)) ∧
      (¬ ∃ u : ℝ → ℝ → ℝ,
        IsGlobalCosmologicalWaveSol α 0 0 g u ∧ ContDiffOn ℝ 3 (uncurry u) (Ici 0 ×ˢ univ)) := by
  let gShift : ℝ → ℝ := fun x ↦ g (x + x₀)
  have hf' : deriv (0 : ℝ → ℝ) 0 = 0 := by simp
  have hf'' : deriv (deriv (0 : ℝ → ℝ)) 0 = 0 := by simp
  have hg' : deriv gShift 0 = 0 := by
    dsimp [gShift]; rw [deriv_comp_add_const, zero_add, hcrit x₀ hx₀]
  have hg''_shift : deriv (deriv gShift) 0 = deriv (deriv g) x₀ := by
    have hd1 : deriv gShift = fun x ↦ deriv g (x + x₀) :=
      funext fun x ↦ deriv_comp_add_const g x₀ x
    rw [hd1, deriv_comp_add_const, zero_add]
  have hscal := lifespan_le_scaling_of_zero_disp_curvature (f := 0) (g := gShift) hα hf' hg' hf''
    (by rwa [hg''_shift])
  have ht_eq : vTypeScalingConst / (α ^ ((1 : ℝ) / 3) * (deriv (deriv gShift) 0) ^ ((1 : ℝ) / 3)) =
      vTypeScalingConst / (α * deriv (deriv g) x₀) ^ ((1 : ℝ) / 3) := by
    rw [hg''_shift, Real.mul_rpow hα.le hg''.le]
  rw [ht_eq] at hscal
  have hcomp := vTypeBlowupTime_zero_left_le_of_max_critical_point hα hg'' hmax
  refine ⟨fun T u hsol hu3 ↦ ?_, fun x hx hxg ↦ ?_, fun ⟨u, hglob, hu3⟩ ↦ ?_⟩
  · have hsol' : IsCosmologicalWaveSolBefore α 0 T 0 gShift (fun t x ↦ u t (x + x₀)) :=
      (isCosmologicalWaveSolBefore_translate_iff α 0 T x₀ 0 g u).2 hsol
    have hu3' : ContDiffOn ℝ 3 (uncurry fun t x ↦ u t (x + x₀)) (Ico 0 T ×ˢ univ) :=
      (contDiffOn_translate_slab_iff x₀).2 hu3
    exact hscal.1 T (fun t x ↦ u t (x + x₀)) hsol' hu3'
  · rw [← hcomp.1]
    exact hcomp.2 x hx hxg
  · refine hscal.2.1 ⟨fun t x ↦ u t (x + x₀), ?_, ?_⟩
    · exact (isGlobalCosmologicalWaveSol_translate_iff α 0 x₀ 0 g u).2 hglob
    · exact (contDiffOn_translate_slab_iff x₀).2 hu3

end VTypeBlowupDichotomy

end Papers.arxiv_2205_01055

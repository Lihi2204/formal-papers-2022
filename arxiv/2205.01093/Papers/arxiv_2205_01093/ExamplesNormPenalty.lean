module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Fominyh, "The Subdifferential
   Descent Method in a Nonsmooth Variational Problem", arXiv:2205.01093,
   https://arxiv.org/abs/2205.01093. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_01093.Subdifferential

import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Analytical `Example 4`, `Remark 5`, and Non-Vacuity Witnesses

Formalization of `Example 4` and `Remark 5` (Section 6, lines 597–650) of A. V. Fominyh,
*The Subdifferential Descent Method in a Nonsmooth Variational Problem* (`arXiv:2205.01093`),
together with joint intended-domain non-vacuity witnesses for `Theorem 1.1` and repaired
`Theorem 1.2`:

1. **`Example 4` (lines 597–605)**: $\overline{J}(x) = \int_0^5 (\sqrt{(\dot{x}_1 - 1)^2 + x_2^2}
   + (x_1 - x_3 - \sin t)^2)\,dt$, $x(0) = 0$; unique global minimizer over $C_3[0, 5]$ at
   $x^*(t) = (t, 0, t - \sin t)$, $z^*(t) = (1, 0, 1 - \cos t)$ (`example_four_global_min`), and
   initial value $I(x_{(1)}, z_{(1)}) = 265 / 6 - \sin 10 / 4 \approx 44.30267$
   (`example_four_initial_value`).
2. **`Remark 5` (lines 648–650)**: Cauchy–Schwarz relation
   $(\overline{\varphi}(x, z))^2 \le 2 T \varphi(x, z)$ (sharp for constant constraint residual)
   and counterexample to the paper's formula $\lambda_1 = \varepsilon_1 T^2 \lambda_2^2 /
   (2 \varepsilon_2^2)$ (`remark_five_cauchy_schwarz_bound`, `remark_five_lambda_bound`,
   `remark_five_erratum_counterexample`).
3. **Non-vacuity witnesses**: joint satisfiability of `IsIoffeBolzaIntegrand` and
   `IsRockafellarBolzaIntegrand` on the 1D Dirichlet energy functional
   (`nonvacuity_ioffe_and_rockafellar_dirichlet`).

## Main declarations

* `Papers.arxiv_2205_01093.exampleFourIntegrand`,
  `Papers.arxiv_2205_01093.exampleFourIntegrand_def`,
  `Papers.arxiv_2205_01093.example_four_global_min`,
  `Papers.arxiv_2205_01093.example_four_initial_value`.
* `Papers.arxiv_2205_01093.l1ConstraintPenalty`,
  `Papers.arxiv_2205_01093.l1ConstraintPenalty_def`,
  `Papers.arxiv_2205_01093.remark_five_cauchy_schwarz_bound`,
  `Papers.arxiv_2205_01093.remark_five_lambda_bound`,
  `Papers.arxiv_2205_01093.remark_five_erratum_counterexample`.
* `Papers.arxiv_2205_01093.nonvacuity_ioffe_and_rockafellar_dirichlet`.

## Source correspondence

* `nonsmooth_variational_problem.tex` (`arXiv:2205.01093`):
  - Section 6, `Example 4` (lines 597–605): `exampleFourIntegrand`, `example_four_global_min`,
    `example_four_initial_value`.
  - Section 6, `Remark 5` (lines 648–650): `l1ConstraintPenalty`,
    `remark_five_cauchy_schwarz_bound`, `remark_five_lambda_bound`,
    `remark_five_erratum_counterexample`.

## Formalization Notes

* `Remark 5` (`nonsmooth_variational_problem.tex`, line 649): the paper states
  $\lambda_1 = \varepsilon_1 T^2 \lambda_2^2 / (2 \varepsilon_2^2)$ from
  $\lambda_1 \varphi(x, z) = \varepsilon_1$ and
  $\lambda_2 \overline{\varphi}(x, z) = \varepsilon_2$.
  By Cauchy–Schwarz, $(\overline{\varphi}(x, z))^2 \le 2 T \varphi(x, z)$ (with equality when the
  constraint residual norm is constant), yielding $\lambda_1 \le 2 \varepsilon_1 T \lambda_2^2 /
  \varepsilon_2^2$ (with equality when $\|e(t)\|$ is constant). At $T = 1$,
  $\varepsilon_1 = \varepsilon_2 = 10^{-2}$, and $\lambda_2 = \sqrt{2}$,
  and constant residual $\|e(t)\| = 10^{-2}/\sqrt{2}$, we have
  $\lambda_2 \overline{\varphi}(x, z) = 10^{-2} = \varepsilon_2$ whereas
  $\frac{\varepsilon_1 T^2 \lambda_2^2}{2 \varepsilon_2^2} \varphi(x, z) = \frac{1}{4} \cdot 10^{-2}
  \ne \varepsilon_1$ (`remark_five_erratum_counterexample`).
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2205_01093

private noncomputable def eucl1 (a : ℝ) : Eucl 1 :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ a)

@[simp]
private lemma eucl1_apply (a : ℝ) (i : Fin 1) : WithLp.ofLp (eucl1 a) i = a :=
  rfl

private lemma norm_eucl1 (a : ℝ) : ‖eucl1 a‖ = |a| := by
  rw [EuclideanSpace.norm_eq]
  simp [Real.sqrt_sq_eq_abs]

private lemma integral_eq_zero_on_open_sdiff_of_nonneg {T : ℝ} (hT : 0 < T)
    (S : Finset ℝ) {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Set.Ioo 0 T \ (S : Set ℝ)))
    (hg_nn : ∀ t ∈ Set.Ioo 0 T \ (S : Set ℝ), 0 ≤ g t)
    (hint : IntervalIntegrable g volume 0 T)
    (hint_zero : ∫ t in (0 : ℝ)..T, g t = 0) :
    ∀ t ∈ Set.Ioo 0 T \ (S : Set ℝ), g t = 0 := by
  have hg_nn_ae : ∀ᵐ t ∂volume.restrict (Set.Ioc 0 T ∪ Set.Ioc T 0), 0 ≤ g t := by
    rw [← Set.uIoc_eq_union, Set.uIoc_of_le hT.le, ae_restrict_iff' measurableSet_Ioc]
    have hnull : ∀ᵐ t ∂volume, t ∉ ((S ∪ {0, T} : Finset ℝ) : Set ℝ) := by
      rw [ae_iff]
      exact measure_mono_null (fun _ ht ↦ Classical.not_not.mp ht)
        ((S ∪ {0, T} : Finset ℝ).countable_toSet.measure_zero volume)
    filter_upwards [hnull] with t ht ht_Ioc
    simp only [Finset.coe_union, Finset.coe_insert, Finset.coe_singleton, Set.mem_union,
      Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at ht
    exact hg_nn t ⟨⟨ht_Ioc.1, lt_of_le_of_ne ht_Ioc.2 ht.2.2⟩, ht.1⟩
  rw [intervalIntegral.integral_eq_zero_iff_of_nonneg_ae hg_nn_ae hint] at hint_zero
  intro t ht
  by_contra hne
  have hpos : 0 < g t := lt_of_le_of_ne (hg_nn t ht) (Ne.symm hne)
  have hopen : IsOpen (Set.Ioo 0 T \ (S : Set ℝ)) := isOpen_Ioo.sdiff S.finite_toSet.isClosed
  have hnhds : ∀ᶠ s in 𝓝 t, 0 < g s ∧ s ∈ Set.Ioo 0 T \ (S : Set ℝ) :=
    ((hg_cont.continuousAt (hopen.mem_nhds ht)).eventually (lt_mem_nhds hpos)).and
      (hopen.mem_nhds ht)
  obtain ⟨δ, hδ_pos, hδ_spec⟩ := Metric.eventually_nhds_iff.mp hnhds
  have hsub_Ioc : Set.Ioc (t - δ / 2) (t + δ / 2) ⊆ Set.Ioc 0 T ∩ {s | g s ≠ 0} := by
    intro s hs
    have hs_ball : dist s t < δ := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hgs := hδ_spec hs_ball
    exact ⟨Set.Ioo_subset_Ioc_self hgs.2.1, ne_of_gt hgs.1⟩
  have hmeas_pos : 0 < volume (Set.Ioc (t - δ / 2) (t + δ / 2)) := by
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_pos.mpr (by linarith)
  have h_ae_zero : volume (Set.Ioc 0 T ∩ {s | g s ≠ 0}) = 0 := by
    rw [Filter.EventuallyEq, ae_iff] at hint_zero
    simpa [Measure.restrict_apply' measurableSet_Ioc, Set.inter_comm,
      min_eq_left hT.le, max_eq_right hT.le] using hint_zero
  exact not_lt_of_ge ((measure_mono hsub_Ioc).trans_eq h_ae_zero) hmeas_pos

private lemma closure_Ioo_sdiff_finset {T : ℝ} (hT : 0 < T) (S : Finset ℝ) :
    Set.Icc 0 T ⊆ closure (Set.Ioo 0 T \ (S : Set ℝ)) := by
  intro t ht
  rw [Metric.mem_closure_iff]
  intro ε hε
  let a : ℝ := max 0 (t - ε / 2)
  let b : ℝ := min T (t + ε / 2)
  have hab : a < b := by
    dsimp only [a, b]
    exact max_lt (lt_min hT (by linarith [ht.1])) (lt_min (by linarith [ht.2]) (by linarith))
  have hinf : (Set.Ioo a b \ (S : Set ℝ)).Infinite :=
    (Set.Ioo_infinite hab).sdiff S.finite_toSet
  obtain ⟨s, hs⟩ := hinf.nonempty
  refine ⟨s, ⟨⟨(le_max_left 0 _).trans_lt hs.1.1, hs.1.2.trans_le (min_le_left T _)⟩, hs.2⟩, ?_⟩
  rw [Real.dist_eq, abs_lt]
  have hs1 : t - ε / 2 < s := (le_max_right 0 _).trans_lt hs.1.1
  have hs2 : s < t + ε / 2 := hs.1.2.trans_le (min_le_right T _)
  exact ⟨by linarith, by linarith⟩

/-! ### `Example 4` (lines 597–605) -/

/-- Integrand $f_4(x, y, t) = \sqrt{(y_0 - 1)^2 + x_1^2} + (x_0 - x_2 - \sin t)^2$ of
`Example 4` (line 599). -/
noncomputable def exampleFourIntegrand (w : StateDeriv 3) (t : ℝ) : ℝ :=
  Real.sqrt ((WithLp.ofLp (derivPart w) 0 - 1) ^ 2 + (WithLp.ofLp (statePart w) 1) ^ 2) +
    (WithLp.ofLp (statePart w) 0 - WithLp.ofLp (statePart w) 2 - Real.sin t) ^ 2

/-- Definitional characterization of `exampleFourIntegrand`. -/
lemma exampleFourIntegrand_def (w : StateDeriv 3) (t : ℝ) :
    exampleFourIntegrand w t =
      Real.sqrt ((WithLp.ofLp (derivPart w) 0 - 1) ^ 2 + (WithLp.ofLp (statePart w) 1) ^ 2) +
        (WithLp.ofLp (statePart w) 0 - WithLp.ofLp (statePart w) 2 - Real.sin t) ^ 2 := by
  unfold exampleFourIntegrand
  rfl

/-- **`Example 4` unique global minimizer (lines 601–604)**: on $[0, 5]$ with $x(0) = 0$, the
trajectory $x^*(t) = (t, 0, t - \sin t)$ with derivative $z^*(t) = (1, 0, 1 - \cos t)$ satisfies
$x^*(t) = x^*(0) + \int_0^t z^*(\tau)\,d\tau$ and achieves $\overline{J}(x^*) = 0$, and every
$x \in C_3[0, 5]$ with $x(0) = 0$ satisfies $\overline{J}(x) \ge 0$ with equality if and only if
$x(t) = x^*(t)$ for all $t \in [0, 5]$. -/
theorem example_four_global_min :
    let xStar : ℝ → Eucl 3 := fun t ↦ WithLp.toLp 2 ![t, 0, t - Real.sin t]
    let zStar : ℝ → Eucl 3 := fun t ↦ WithLp.toLp 2 ![1, 0, 1 - Real.cos t]
    xStar 0 = 0 ∧
    (∀ t : ℝ, HasDerivAt xStar (zStar t) t) ∧
    bolzaFunctional 5 exampleFourIntegrand xStar zStar = 0 ∧
    (∀ x y : ℝ → Eucl 3, 0 ≤ bolzaFunctional 5 exampleFourIntegrand x y) ∧
    (∀ x : ℝ → Eucl 3,
      TauCeti.IsPiecewiseC1On x 0 5 →
      x 0 = 0 →
      bolzaFunctional 5 exampleFourIntegrand x (deriv x) = 0 →
      ∀ t ∈ Set.Icc (0 : ℝ) 5, x t = xStar t) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext i
    fin_cases i <;> simp
  · intro t
    have to_smulRight : ∀ {f : ℝ → ℝ} {f' : ℝ},
        HasDerivAt f f' t →
        HasFDerivAt f (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) f') t := by
      intro f f' hd
      convert hd.hasFDerivAt using 1
      ext
      simp [mul_comm]
    have hpi : HasDerivAt (fun s : ℝ ↦ (![s, 0, s - Real.sin s] : Fin 3 → ℝ))
        ![1, 0, 1 - Real.cos t] t := by
      have hpi' : HasFDerivAt (fun s : ℝ ↦ (![s, 0, s - Real.sin s] : Fin 3 → ℝ))
          (ContinuousLinearMap.pi fun i : Fin 3 ↦
            ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (![1, 0, 1 - Real.cos t] i)) t := by
        rw [hasFDerivAt_pi]
        intro i
        fin_cases i
        · exact to_smulRight (hasDerivAt_id t)
        · exact to_smulRight (hasDerivAt_const t (0 : ℝ))
        · exact to_smulRight ((hasDerivAt_id t).sub (Real.hasDerivAt_sin t))
      convert hpi'.hasDerivAt using 1
      ext i
      fin_cases i <;> simp
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.hasFDerivAt.comp_hasDerivAt
      t hpi
  · rw [bolzaFunctional_def, intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ))
      (fun t _ ↦ by simp [exampleFourIntegrand_def]), intervalIntegral.integral_zero]
  · intro x y
    rw [bolzaFunctional_def]
    refine intervalIntegral.integral_nonneg (by norm_num) fun t _ ↦ ?_
    simp only [exampleFourIntegrand_def]
    exact add_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)
  · intro x hx hx0 hzero t ht
    have hx_cont : ContinuousOn x (Set.Icc 0 5) := hx.continuousOn.mono Set.Icc_subset_uIcc
    have hdx_pc : IsPiecewiseContinuousOn 5 (deriv x) :=
      isPiecewiseContinuousOn_deriv_of_isPiecewiseC1On hx
    obtain ⟨⟨S, hc_dx⟩, ⟨M_dx, hb_dx⟩⟩ := hdx_pc
    let g : ℝ → ℝ := fun s ↦ exampleFourIntegrand (pairStateDeriv (x s) (deriv x s)) s
    have hx0_c : ContinuousOn (fun s ↦ WithLp.ofLp (x s) 0) (Set.Icc 0 5) :=
      (continuous_apply 0).comp_continuousOn ((PiLp.continuous_ofLp 2 _).comp_continuousOn hx_cont)
    have hx1_c : ContinuousOn (fun s ↦ WithLp.ofLp (x s) 1) (Set.Icc 0 5) :=
      (continuous_apply 1).comp_continuousOn ((PiLp.continuous_ofLp 2 _).comp_continuousOn hx_cont)
    have hx2_c : ContinuousOn (fun s ↦ WithLp.ofLp (x s) 2) (Set.Icc 0 5) :=
      (continuous_apply 2).comp_continuousOn ((PiLp.continuous_ofLp 2 _).comp_continuousOn hx_cont)
    have hdy0_c : ContinuousOn (fun s ↦ WithLp.ofLp (deriv x s) 0) (Set.Icc 0 5 \ (S : Set ℝ)) :=
      (continuous_apply 0).comp_continuousOn ((PiLp.continuous_ofLp 2 _).comp_continuousOn hc_dx)
    have hg_eq : g = fun s ↦
        Real.sqrt ((WithLp.ofLp (deriv x s) 0 - 1) ^ 2 + (WithLp.ofLp (x s) 1) ^ 2) +
          (WithLp.ofLp (x s) 0 - WithLp.ofLp (x s) 2 - Real.sin s) ^ 2 := by
      ext s
      simp [g, exampleFourIntegrand_def]
    have hg_cont_sdiff : ContinuousOn g (Set.Icc 0 5 \ (S : Set ℝ)) := by
      rw [hg_eq]
      exact (((hdy0_c.sub continuousOn_const).pow 2).add
        ((hx1_c.mono Set.sdiff_subset).pow 2)).sqrt.add
        ((((hx0_c.mono Set.sdiff_subset).sub (hx2_c.mono Set.sdiff_subset)).sub
          Real.continuous_sin.continuousOn).pow 2)
    have hg_pc : IsPiecewiseContinuousOn 5 g := by
      obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hx1_c
      obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hx0_c
      obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hx2_c
      refine ⟨⟨S, hg_cont_sdiff⟩,
        ⟨Real.sqrt ((max M_dx 0 + 1) ^ 2 + max M₁ 0 ^ 2) + (max M₀ 0 + max M₂ 0 + 1) ^ 2,
          fun s hs ↦ ?_⟩⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (by simp only [g, exampleFourIntegrand_def]; positivity),
        hg_eq]
      have hd0 : |WithLp.ofLp (deriv x s) 0| ≤ max M_dx 0 := by
        calc
          |WithLp.ofLp (deriv x s) 0| ≤ ‖deriv x s‖ := by
            rw [← Real.norm_eq_abs]
            exact PiLp.norm_apply_le _ 0
          _ ≤ M_dx := hb_dx s hs
          _ ≤ max M_dx 0 := le_max_left _ _
      have h1 : |WithLp.ofLp (x s) 1| ≤ max M₁ 0 :=
        ((Real.norm_eq_abs _).symm ▸ hM₁ s hs).trans (le_max_left _ _)
      have h0 : |WithLp.ofLp (x s) 0| ≤ max M₀ 0 :=
        ((Real.norm_eq_abs _).symm ▸ hM₀ s hs).trans (le_max_left _ _)
      have h2 : |WithLp.ofLp (x s) 2| ≤ max M₂ 0 :=
        ((Real.norm_eq_abs _).symm ▸ hM₂ s hs).trans (le_max_left _ _)
      refine add_le_add (Real.sqrt_le_sqrt (add_le_add ?_ ?_)) ?_
      · rw [← sq_abs (WithLp.ofLp (deriv x s) 0 - 1)]
        have habs : |WithLp.ofLp (deriv x s) 0 - 1| ≤ max M_dx 0 + 1 :=
          (abs_sub _ _).trans (add_le_add hd0 (by norm_num))
        nlinarith [abs_nonneg (WithLp.ofLp (deriv x s) 0 - 1)]
      · rw [← sq_abs (WithLp.ofLp (x s) 1)]
        nlinarith [abs_nonneg (WithLp.ofLp (x s) 1)]
      · rw [← sq_abs (WithLp.ofLp (x s) 0 - WithLp.ofLp (x s) 2 - Real.sin s)]
        have habs : |WithLp.ofLp (x s) 0 - WithLp.ofLp (x s) 2 - Real.sin s| ≤
            max M₀ 0 + max M₂ 0 + 1 :=
          (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add h0 h2))
            (Real.abs_sin_le_one s))
        nlinarith [abs_nonneg (WithLp.ofLp (x s) 0 - WithLp.ofLp (x s) 2 - Real.sin s)]
    have hg_zero_open := integral_eq_zero_on_open_sdiff_of_nonneg (by norm_num) S
      (hg_cont_sdiff.mono (Set.sdiff_subset_sdiff_left Set.Ioo_subset_Icc_self))
      (fun s _ ↦ by simp only [g, exampleFourIntegrand_def]; positivity)
      (hg_pc.intervalIntegrable (by norm_num))
      (by simpa [bolzaFunctional_def, g] using hzero)
    have hdy0_ae : ∀ᵐ s ∂volume, s ∈ Set.uIoc (0 : ℝ) 5 → WithLp.ofLp (deriv x s) 0 = 1 := by
      have hnull : ∀ᵐ s ∂volume, s ∉ ((S ∪ {0, 5} : Finset ℝ) : Set ℝ) := by
        rw [ae_iff]
        exact measure_mono_null (fun _ ht ↦ Classical.not_not.mp ht)
          ((S ∪ {0, 5} : Finset ℝ).countable_toSet.measure_zero volume)
      filter_upwards [hnull] with s hs hmem
      rw [Set.uIoc_of_le (by norm_num)] at hmem
      simp only [Finset.coe_union, Finset.coe_insert, Finset.coe_singleton, Set.mem_union,
        Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hs
      have hgs := hg_zero_open s ⟨⟨hmem.1, lt_of_le_of_ne hmem.2 hs.2.2⟩, hs.1⟩
      simp only [g, exampleFourIntegrand_def, statePart_pairStateDeriv, derivPart_pairStateDeriv]
        at hgs
      have hsq1 : Real.sqrt
          ((WithLp.ofLp (deriv x s) 0 - 1) ^ 2 + (WithLp.ofLp (x s) 1) ^ 2) = 0 := by
        nlinarith [Real.sqrt_nonneg
          ((WithLp.ofLp (deriv x s) 0 - 1) ^ 2 + (WithLp.ofLp (x s) 1) ^ 2),
          sq_nonneg (WithLp.ofLp (x s) 0 - WithLp.ofLp (x s) 2 - Real.sin s)]
      have hsum0 := (Real.sqrt_eq_zero (add_nonneg (sq_nonneg _) (sq_nonneg _))).mp hsq1
      have hsq : (WithLp.ofLp (deriv x s) 0 - 1) ^ 2 = 0 := by
        nlinarith [sq_nonneg (WithLp.ofLp (x s) 1)]
      linarith [sq_eq_zero_iff.mp hsq]
    have hx0_eq : ∀ s ∈ Set.Icc (0 : ℝ) 5, WithLp.ofLp (x s) 0 = s := by
      intro s hs
      let proj0 : Eucl 3 →L[ℝ] ℝ :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0).comp
          (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).toContinuousLinearMap
      have hftc := eq_add_intervalIntegral_of_isPiecewiseC1On (by norm_num) hx hs
      have hint_s : IntervalIntegrable (deriv x) volume 0 s :=
        hx.intervalIntegrable_deriv.mono_set
          (Set.uIcc_subset_uIcc_left (by rw [Set.uIcc_of_le (by norm_num)]; exact hs))
      have hproj := congrArg proj0 hftc
      rw [map_add, ← ContinuousLinearMap.intervalIntegral_comp_comm proj0 hint_s] at hproj
      have hproj_0 : proj0 (x 0) = 0 := by simp [proj0, hx0]
      have hae_s : ∀ᵐ τ ∂volume, τ ∈ Set.uIoc (0 : ℝ) s → proj0 (deriv x τ) = 1 := by
        filter_upwards [hdy0_ae] with τ hτ hmem_s
        rw [Set.uIoc_of_le hs.1] at hmem_s
        exact hτ (by rw [Set.uIoc_of_le (by norm_num)]; exact ⟨hmem_s.1, hmem_s.2.trans hs.2⟩)
      rw [hproj_0, zero_add, intervalIntegral.integral_congr_ae hae_s,
        intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero] at hproj
      exact hproj
    have h_eq_open : Set.EqOn x (fun s ↦ WithLp.toLp 2 ![s, 0, s - Real.sin s])
        (Set.Ioo 0 5 \ (S : Set ℝ)) := by
      intro s hs
      have hgs := hg_zero_open s hs
      simp only [g, exampleFourIntegrand_def, statePart_pairStateDeriv, derivPart_pairStateDeriv]
        at hgs
      have hsq1 : Real.sqrt
          ((WithLp.ofLp (deriv x s) 0 - 1) ^ 2 + (WithLp.ofLp (x s) 1) ^ 2) = 0 := by
        nlinarith [Real.sqrt_nonneg
          ((WithLp.ofLp (deriv x s) 0 - 1) ^ 2 + (WithLp.ofLp (x s) 1) ^ 2),
          sq_nonneg (WithLp.ofLp (x s) 0 - WithLp.ofLp (x s) 2 - Real.sin s)]
      have hsq2 : (WithLp.ofLp (x s) 0 - WithLp.ofLp (x s) 2 - Real.sin s) ^ 2 = 0 := by
        nlinarith [Real.sqrt_nonneg
          ((WithLp.ofLp (deriv x s) 0 - 1) ^ 2 + (WithLp.ofLp (x s) 1) ^ 2),
          sq_nonneg (WithLp.ofLp (x s) 0 - WithLp.ofLp (x s) 2 - Real.sin s)]
      have hsum0 := (Real.sqrt_eq_zero (add_nonneg (sq_nonneg _) (sq_nonneg _))).mp hsq1
      have hx1_s : WithLp.ofLp (x s) 1 = 0 := by
        have : (WithLp.ofLp (x s) 1) ^ 2 = 0 := by
          nlinarith [sq_nonneg (WithLp.ofLp (deriv x s) 0 - 1)]
        exact sq_eq_zero_iff.mp this
      have hx2_s : WithLp.ofLp (x s) 2 = s - Real.sin s := by
        have hsub := sq_eq_zero_iff.mp hsq2
        linarith [hx0_eq s (Set.Ioo_subset_Icc_self hs.1)]
      ext i
      fin_cases i
      · simpa using hx0_eq s (Set.Ioo_subset_Icc_self hs.1)
      · simpa using hx1_s
      · simpa using hx2_s
    let xStar : ℝ → Eucl 3 := fun s ↦ WithLp.toLp 2 ![s, 0, s - Real.sin s]
    have hxStar_cont : Continuous xStar :=
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
        fin_cases i
        · exact continuous_id
        · exact continuous_const
        · exact continuous_id.sub Real.continuous_sin)
    by_contra hne
    have hdist_pos : 0 < dist (x t) (xStar t) := dist_pos.mpr hne
    let ε : ℝ := dist (x t) (xStar t) / 2
    have hε : 0 < ε := half_pos hdist_pos
    have hx_nhds : ∀ᶠ s in 𝓝[Set.Icc 0 5] t, dist (x s) (x t) < ε :=
      (hx_cont t ht).eventually (Metric.ball_mem_nhds (x t) hε)
    have hxs_nhds : ∀ᶠ s in 𝓝[Set.Icc 0 5] t, dist (xStar s) (xStar t) < ε :=
      (hxStar_cont.continuousWithinAt).eventually (Metric.ball_mem_nhds (xStar t) hε)
    obtain ⟨δ, hδ_pos, hδ_spec⟩ := Metric.mem_nhdsWithin_iff.mp (hx_nhds.and hxs_nhds)
    have hcl := closure_Ioo_sdiff_finset (by norm_num) S ht
    obtain ⟨s, hs_mem, hs_dist⟩ := Metric.mem_closure_iff.mp hcl δ hδ_pos
    have hs_dist' : s ∈ Metric.ball t δ := by rwa [Metric.mem_ball, dist_comm]
    have hs_balls := hδ_spec ⟨hs_dist', Set.Ioo_subset_Icc_self hs_mem.1⟩
    have heq_s := h_eq_open hs_mem
    have htri : dist (x t) (xStar t) ≤ dist (x t) (x s) + dist (xStar s) (xStar t) := by
      change x s = xStar s at heq_s
      rw [← heq_s]
      exact dist_triangle (x t) (x s) (xStar t)
    rw [dist_comm (x t) (x s)] at htri
    have hs1 : dist (x s) (x t) < ε := hs_balls.1
    have hs2 : dist (xStar s) (xStar t) < ε := hs_balls.2
    dsimp only [ε] at hs1 hs2
    linarith

/-- **`Example 4` initial value evaluation (line 605)**: at the initial point
$(x_{(1)}, z_{(1)}) = ((0, 0, 0), (1, 0, 0))$ with $\lambda = 2$, the exact functional value is
$I(x_{(1)}, z_{(1)}) = \int_0^5 (\sin^2 t + t^2)\,dt = \frac{265}{6} - \frac{\sin 10}{4}
\approx 44.30267$. -/
theorem example_four_initial_value :
    let x₁ : ℝ → Eucl 3 := fun _ ↦ 0
    let z₁ : ℝ → Eucl 3 := fun _ ↦ WithLp.toLp 2 ![1, 0, 0]
    let initVal : ℝ :=
      bolzaFunctional 5 exampleFourIntegrand x₁ z₁ +
        (2 : ℝ) * ((1 / 2 : ℝ) * ∫ t in (0 : ℝ)..5, ‖x₁ t - 0 - ∫ τ in (0 : ℝ)..t, z₁ τ‖ ^ 2)
    initVal = 265 / 6 - Real.sin 10 / 4 := by
  dsimp only
  have h1 : bolzaFunctional 5 exampleFourIntegrand (fun _ ↦ 0) (fun _ ↦ WithLp.toLp 2 ![1, 0, 0]) =
      ∫ t in (0 : ℝ)..5, Real.sin t ^ 2 := by
    rw [bolzaFunctional_def]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp [exampleFourIntegrand_def]
  have h2 : (2 : ℝ) * ((1 / 2 : ℝ) * ∫ t in (0 : ℝ)..5,
      ‖(0 : Eucl 3) - 0 - ∫ τ in (0 : ℝ)..t, (WithLp.toLp 2 ![1, 0, 0] : Eucl 3)‖ ^ 2) =
      ∫ t in (0 : ℝ)..5, t ^ 2 := by
    have hcongr : (∫ t in (0 : ℝ)..5,
        ‖(0 : Eucl 3) - 0 - ∫ τ in (0 : ℝ)..t, (WithLp.toLp 2 ![1, 0, 0] : Eucl 3)‖ ^ 2) =
        ∫ t in (0 : ℝ)..5, t ^ 2 := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [intervalIntegral.integral_const, sub_zero, zero_sub, norm_neg, norm_smul,
        Real.norm_eq_abs]
      have hnorm : ‖(WithLp.toLp 2 ![1, 0, 0] : Eucl 3)‖ = 1 := by
        rw [EuclideanSpace.norm_eq]
        simp [Fin.sum_univ_three]
      simp [hnorm]
    rw [hcongr]
    ring
  have hsum :
      bolzaFunctional 5 exampleFourIntegrand (fun _ ↦ 0) (fun _ ↦ WithLp.toLp 2 ![1, 0, 0]) +
        (2 : ℝ) * ((1 / 2 : ℝ) * ∫ t in (0 : ℝ)..5,
          ‖(0 : Eucl 3) - 0 - ∫ τ in (0 : ℝ)..t, (WithLp.toLp 2 ![1, 0, 0] : Eucl 3)‖ ^ 2) =
      ∫ t in (0 : ℝ)..5, (Real.sin t ^ 2 + t ^ 2) := by
    have hint_a : IntervalIntegrable (fun t : ℝ ↦ Real.sin t ^ 2) volume 0 5 :=
      Continuous.intervalIntegrable (by fun_prop) 0 5
    have hint_b : IntervalIntegrable (fun t : ℝ ↦ t ^ 2) volume 0 5 :=
      Continuous.intervalIntegrable (by fun_prop) 0 5
    rw [h1, h2, ← intervalIntegral.integral_add hint_a hint_b]
  let G : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * t - Real.sin t * Real.cos t / 2 + t ^ 3 / 3
  have hG_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 5,
      HasDerivAt G (Real.sin t ^ 2 + t ^ 2) t := by
    intro t _
    have hd1 : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * s) (1 / 2) t := by
      simpa using (hasDerivAt_id t).const_mul (1 / 2 : ℝ)
    have hd2 : HasDerivAt (fun s ↦ Real.sin s * Real.cos s / 2)
        ((Real.cos t * Real.cos t + Real.sin t * (-Real.sin t)) / 2) t :=
      ((Real.hasDerivAt_sin t).mul (Real.hasDerivAt_cos t)).div_const 2
    have hd3 : HasDerivAt (fun s ↦ s ^ 3 / 3) (3 * t ^ 2 / 3) t := by
      simpa using ((hasDerivAt_id t).pow 3).div_const (3 : ℝ)
    convert (hd1.sub hd2).add hd3 using 1
    have htrig : Real.sin t ^ 2 + Real.cos t ^ 2 = 1 := Real.sin_sq_add_cos_sq t
    linarith [show Real.cos t * Real.cos t = Real.cos t ^ 2 by ring,
      show Real.sin t * Real.sin t = Real.sin t ^ 2 by ring]
  have hintG : IntervalIntegrable (fun t ↦ Real.sin t ^ 2 + t ^ 2) volume 0 5 :=
    Continuous.intervalIntegrable (by fun_prop) 0 5
  rw [hsum, intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv hintG]
  simp only [G, Real.sin_zero, Real.cos_zero, zero_mul, zero_div, mul_zero, sub_zero, add_zero,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  have hsin10 : Real.sin 10 = 2 * Real.sin 5 * Real.cos 5 := by
    simpa [show (2 : ℝ) * 5 = 10 by norm_num] using Real.sin_two_mul 5
  linarith

/-! ### `Remark 5` (lines 648–650) -/

/-- The $L_1$ constraint penalty functional
$\overline{\varphi}(x, z) = \int_0^T \|x(t) - x_0 - \int_0^t z(\tau)\,d\tau\|\,dt$
introduced in `Remark 5` (line 649). -/
noncomputable def l1ConstraintPenalty {n : ℕ} (T : ℝ) (x₀ : Eucl n)
    (x z : ℝ → Eucl n) : ℝ :=
  ∫ t in (0 : ℝ)..T, ‖x t - x₀ - ∫ τ in (0 : ℝ)..t, z τ‖

/-- Definitional characterization of `l1ConstraintPenalty`. -/
lemma l1ConstraintPenalty_def {n : ℕ} (T : ℝ) (x₀ : Eucl n) (x z : ℝ → Eucl n) :
    l1ConstraintPenalty T x₀ x z =
      ∫ t in (0 : ℝ)..T, ‖x t - x₀ - ∫ τ in (0 : ℝ)..t, z τ‖ := by
  unfold l1ConstraintPenalty
  rfl

/-- **`Remark 5` sharp Cauchy–Schwarz inequality (line 649)**: for $0 \le T$ and any continuous
constraint residual $e(t) = x(t) - x_0 - \int_0^t z(\tau)\,d\tau$,
$$\left(\overline{\varphi}(x, z)\right)^2 \le T \int_0^T \|e(t)\|^2\,dt = 2 T \varphi(x, z),$$
with equality when $\|e(t)\|$ is constant on $[0, T]$. Consequently, if
$\lambda_1 \varphi(x, z) = \varepsilon_1 > 0$ and $\lambda_2 \overline{\varphi}(x, z) =
\varepsilon_2 > 0$, then $\lambda_1 \le \frac{2 \varepsilon_1 T \lambda_2^2}{\varepsilon_2^2}$
(with equality for constant $\|e(t)\|$). -/
theorem remark_five_cauchy_schwarz_bound {n : ℕ} {T : ℝ} (hT : 0 ≤ T) {x₀ : Eucl n}
    {x z : ℝ → Eucl n}
    (he_cont : ContinuousOn (fun t ↦ x t - x₀ - ∫ τ in (0 : ℝ)..t, z τ) (Set.Icc 0 T)) :
    (l1ConstraintPenalty T x₀ x z) ^ 2 ≤
      T * ∫ t in (0 : ℝ)..T, ‖x t - x₀ - ∫ τ in (0 : ℝ)..t, z τ‖ ^ 2 := by
  let e : ℝ → Eucl n := fun t ↦ x t - x₀ - ∫ τ in (0 : ℝ)..t, z τ
  have hnorm_cont : ContinuousOn (fun t ↦ ‖e t‖) (Set.Icc 0 T) := he_cont.norm
  have hint1 : IntervalIntegrable (fun t ↦ ‖e t‖) volume 0 T :=
    (hnorm_cont.mono (by rw [Set.uIcc_of_le hT])).intervalIntegrable
  have hint2 : IntervalIntegrable (fun t ↦ ‖e t‖ ^ 2) volume 0 T :=
    ((hnorm_cont.pow 2).mono (by rw [Set.uIcc_of_le hT])).intervalIntegrable
  have h_quad : ∀ c : ℝ,
      0 ≤ ∫ t in (0 : ℝ)..T, (‖e t‖ - c) ^ 2 := fun c ↦
    intervalIntegral.integral_nonneg hT fun t _ ↦ sq_nonneg _
  have h_expand : ∀ c : ℝ,
      (∫ t in (0 : ℝ)..T, (‖e t‖ - c) ^ 2) =
        (∫ t in (0 : ℝ)..T, ‖e t‖ ^ 2) - 2 * c * (∫ t in (0 : ℝ)..T, ‖e t‖) + c ^ 2 * T := by
    intro c
    have heq : (fun t ↦ (‖e t‖ - c) ^ 2) =
        (fun t ↦ ‖e t‖ ^ 2 - 2 * c * ‖e t‖ + c ^ 2) := by
      ext t
      ring
    rw [heq, intervalIntegral.integral_add ((hint2.sub (hint1.const_mul (2 * c))))
      intervalIntegrable_const, intervalIntegral.integral_sub hint2 (hint1.const_mul (2 * c)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
    simp only [smul_eq_mul, sub_zero]
    ring
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · simp [l1ConstraintPenalty_def]
  · have hq := h_quad ((∫ t in (0 : ℝ)..T, ‖e t‖) / T)
    rw [h_expand] at hq
    rw [l1ConstraintPenalty_def]
    dsimp only [e] at hq ⊢
    set A := ∫ t in (0 : ℝ)..T, ‖x t - x₀ - ∫ τ in (0 : ℝ)..t, z τ‖
    set B := ∫ t in (0 : ℝ)..T, ‖x t - x₀ - ∫ τ in (0 : ℝ)..t, z τ‖ ^ 2
    have h1 : 2 * (A / T) * A = 2 * (A ^ 2 / T) := by ring
    have h2 : (A / T) ^ 2 * T = A ^ 2 / T := by field_simp [hT_pos.ne']
    rw [h1, h2] at hq
    have h3 : A ^ 2 / T ≤ B := by linarith
    rw [mul_comm]
    exact (div_le_iff₀ hT_pos).mp h3

/-- **`Remark 5` penalty-parameter bound (line 649)**: from
$\lambda_1 \varphi(x, z) = \varepsilon_1 > 0$ and $\lambda_2 \overline{\varphi}(x, z) =
\varepsilon_2 > 0$ ($\lambda_2 > 0$), `remark_five_cauchy_schwarz_bound` yields
$\lambda_1 \le \frac{2 \varepsilon_1 T \lambda_2^2}{\varepsilon_2^2}$ (with equality when
$\|e(t)\|$ is constant on $[0, T]$). -/
theorem remark_five_lambda_bound {n : ℕ} {T : ℝ} (hT : 0 ≤ T) {x₀ : Eucl n}
    {x z : ℝ → Eucl n}
    (he_cont : ContinuousOn (fun t ↦ x t - x₀ - ∫ τ in (0 : ℝ)..t, z τ) (Set.Icc 0 T))
    {lam1 lam2 eps1 eps2 : ℝ} (hlam2 : 0 < lam2) (heps1 : 0 < eps1) (heps2 : 0 < eps2)
    (h1 : lam1 * ((1 / 2 : ℝ) * ∫ t in (0 : ℝ)..T, ‖x t - x₀ - ∫ τ in (0 : ℝ)..t, z τ‖ ^ 2) =
      eps1)
    (h2 : lam2 * l1ConstraintPenalty T x₀ x z = eps2) :
    lam1 ≤ 2 * eps1 * T * lam2 ^ 2 / eps2 ^ 2 := by
  have hcs := remark_five_cauchy_schwarz_bound hT he_cont
  set L1 : ℝ := l1ConstraintPenalty T x₀ x z
  set I2 : ℝ := ∫ t in (0 : ℝ)..T, ‖x t - x₀ - ∫ τ in (0 : ℝ)..t, z τ‖ ^ 2
  have hL1_eq : L1 = eps2 / lam2 := by
    rw [eq_div_iff hlam2.ne', mul_comm]
    exact h2
  have hL1_pos : 0 < L1 := by
    rw [hL1_eq]
    exact div_pos heps2 hlam2
  have hI2_nonneg : 0 ≤ I2 := intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _
  have hI2_pos : 0 < I2 := by
    rcases eq_or_lt_of_le hI2_nonneg with hI2_zero | hI2_pos
    · rw [← hI2_zero, mul_zero] at hcs
      have hsq : 0 < L1 ^ 2 := sq_pos_of_pos hL1_pos
      linarith
    · exact hI2_pos
  have hlam1_eq : lam1 = 2 * eps1 / I2 := by
    rw [eq_div_iff hI2_pos.ne']
    linarith
  rw [hlam1_eq, div_le_div_iff₀ hI2_pos (sq_pos_of_pos heps2)]
  have hL1_sq : L1 ^ 2 = eps2 ^ 2 / lam2 ^ 2 := by
    rw [hL1_eq, div_pow]
  have hcs' : eps2 ^ 2 ≤ lam2 ^ 2 * (T * I2) := by
    rw [← div_le_iff₀' (sq_pos_of_pos hlam2), ← hL1_sq]
    exact hcs
  have hmul := mul_le_mul_of_nonneg_left hcs' (mul_nonneg zero_le_two heps1.le)
  linarith

/-- **`Remark 5` erratum counterexample (line 649)**: for $T = 1$, $x_0 = 0$,
$x(t) = (10^{-2}/\sqrt{2})$, $z(t) = 0$, $\varepsilon_1 = \varepsilon_2 = 10^{-2}$, and
$\lambda_2 = \sqrt{2}$, we have $\lambda_2 \overline{\varphi}(x, z) = \varepsilon_2$ and
$\varphi(x, z) = \frac{1}{4} \cdot 10^{-4}$, so $\lambda_1 \varphi(x, z) = \varepsilon_1$
requires $\lambda_1 = \frac{2 \varepsilon_1 T \lambda_2^2}{\varepsilon_2^2} = 400$, whereas the
paper's formula $\frac{\varepsilon_1 T^2 \lambda_2^2}{2 \varepsilon_2^2} = 100$ fails. -/
theorem remark_five_erratum_counterexample :
    let T : ℝ := 1
    let x₀ : Eucl 1 := 0
    let x : ℝ → Eucl 1 := fun _ ↦ WithLp.toLp 2 ![(1 / 100) / Real.sqrt 2]
    let z : ℝ → Eucl 1 := fun _ ↦ 0
    let eps1 : ℝ := 1 / 100
    let eps2 : ℝ := 1 / 100
    let lam2 : ℝ := Real.sqrt 2
    let phiVal : ℝ := (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..T, ‖x t - x₀ - ∫ τ in (0 : ℝ)..t, z τ‖ ^ 2
    lam2 * l1ConstraintPenalty T x₀ x z = eps2 ∧
    (2 * eps1 * T * lam2 ^ 2 / eps2 ^ 2) * phiVal = eps1 ∧
    (100 : ℝ) * phiVal ≠ eps1 ∧
    (eps1 * T ^ 2 * lam2 ^ 2 / (2 * eps2 ^ 2)) * phiVal ≠ eps1 := by
  dsimp only
  have heq_e : (WithLp.toLp 2 ![(1 / 100) / Real.sqrt 2] : Eucl 1) =
      eucl1 ((1 / 100) / Real.sqrt 2) := by
    ext i
    fin_cases i
    rfl
  rw [heq_e]
  have hsqrt_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hphi_l1 :
      l1ConstraintPenalty 1 0 (fun _ ↦ eucl1 ((1 / 100) / Real.sqrt 2)) (fun _ ↦ 0) =
        (1 / 100) / Real.sqrt 2 := by
    simp only [l1ConstraintPenalty_def, intervalIntegral.integral_zero, sub_zero, norm_eucl1,
      intervalIntegral.integral_const, smul_eq_mul, one_mul]
    exact abs_of_pos (by positivity)
  have hphi2 :
      (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..(1 : ℝ),
        ‖eucl1 ((1 / 100) / Real.sqrt 2) - (0 : Eucl 1) - ∫ τ in (0 : ℝ)..t, (0 : Eucl 1)‖ ^ 2 =
        1 / 40000 := by
    simp only [intervalIntegral.integral_zero, sub_zero, norm_eucl1, sq_abs,
      intervalIntegral.integral_const, smul_eq_mul, one_mul, div_pow]
    rw [hsq2]
    norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hphi_l1]
    field_simp [hsqrt_ne]
  · rw [hphi2, hsq2]
    norm_num
  · rw [hphi2]
    norm_num
  · rw [hphi2, hsq2]
    norm_num

/-! ### Non-vacuity witness for `Theorem 1.1` and repaired `Theorem 1.2` -/

/-- **Non-vacuity witness**: the 1D Dirichlet energy $f(x, y, t) = \|y\|^2$ on $[0, 1]$ with
$x_0 = 0, x_T = 1$ satisfies `IsIoffeBolzaIntegrand`, `IsRockafellarBolzaIntegrand`, and
finiteness of `bolzaFunctionalEReal` on the linear trajectory $x_{\mathrm{feas}}(t) = (t)$. -/
theorem nonvacuity_ioffe_and_rockafellar_dirichlet :
    let f : StateDeriv 1 → ℝ → EReal := fun w _ ↦ ((‖derivPart w‖ ^ 2 : ℝ) : EReal)
    let x₀ : Eucl 1 := 0
    let xT : Eucl 1 := WithLp.toLp 2 ![1]
    let xFeas : ℝ → Eucl 1 := fun t ↦ WithLp.toLp 2 ![t]
    IsIoffeBolzaIntegrand 1 x₀ xT f ∧
    IsRockafellarBolzaIntegrand 1 f ∧
    HasBoundaryConditions 1 x₀ xT xFeas ∧
    bolzaFunctionalEReal 1 f xFeas (fun _ ↦ xT) = (1 : EReal) := by
  dsimp only
  have heq_e : ∀ a : ℝ, (WithLp.toLp 2 ![a] : Eucl 1) = eucl1 a := fun a ↦ by
    ext i
    fin_cases i
    rfl
  simp only [heq_e]
  have hderiv_cont : Continuous (derivPart (n := 1)) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp
      (continuous_pi fun i ↦ (continuous_apply (Fin.natAdd 1 i)).comp
        (PiLp.continuous_ofLp 2 _))
  have hf_meas : IsBolzaMeasurable 1
      (fun w : StateDeriv 1 ↦ fun _ : ℝ ↦ ((‖derivPart w‖ ^ 2 : ℝ) : EReal)) := by
    rw [isBolzaMeasurable_def]
    let _ : MeasurableSpace (StateDeriv 1) := borel (StateDeriv 1)
    have : BorelSpace (StateDeriv 1) := ⟨rfl⟩
    have hcont : Continuous (fun w : StateDeriv 1 ↦ ((‖derivPart w‖ ^ 2 : ℝ) : EReal)) :=
      continuous_coe_real_ereal.comp (hderiv_cont.norm.pow 2)
    have hmeas_fst :
        Measurable (fun p : StateDeriv 1 × NullMeasurableSpace ℝ (intervalMeasure 1) ↦
          ((‖derivPart p.1‖ ^ 2 : ℝ) : EReal)) :=
      hcont.measurable.comp measurable_fst
    let sIcc : Set (NullMeasurableSpace ℝ (intervalMeasure 1)) :=
      ((Set.Icc (0 : ℝ) 1 : Set ℝ) : Set (NullMeasurableSpace ℝ (intervalMeasure 1)))
    have hsIcc : MeasurableSet sIcc := measurableSet_Icc.nullMeasurableSet
    have hset : MeasurableSet ((Set.univ : Set (StateDeriv 1)) ×ˢ sIcc) :=
      MeasurableSet.univ.prod hsIcc
    exact hmeas_fst.indicator hset
  have hf_lsc : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      LowerSemicontinuous (fun w : StateDeriv 1 ↦ ((‖derivPart w‖ ^ 2 : ℝ) : EReal)) := by
    intro _ _
    exact (continuous_coe_real_ereal.comp (hderiv_cont.norm.pow 2)).lowerSemicontinuous
  have hf_conv : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x : Eucl 1,
      Convex ℝ {p : Eucl 1 × ℝ |
        ((‖derivPart (pairStateDeriv x p.1)‖ ^ 2 : ℝ) : EReal) ≤ (p.2 : EReal)} := by
    intro _ _ x
    simp only [derivPart_pairStateDeriv, EReal.coe_le_coe_iff]
    have hconv_norm : ConvexOn ℝ Set.univ (fun y : Eucl 1 ↦ ‖y‖ ^ 2) :=
      (convexOn_univ_norm (E := Eucl 1)).pow (fun _ _ ↦ norm_nonneg _) 2
    intro p hp q hq a b ha hb hab
    simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      smul_eq_mul] at hp hq ⊢
    calc
      ‖a • p.1 + b • q.1‖ ^ 2 ≤ a * ‖p.1‖ ^ 2 + b * ‖q.1‖ ^ 2 := by
        simpa [smul_eq_mul] using hconv_norm.2 (Set.mem_univ p.1) (Set.mem_univ q.1) ha hb hab
      _ ≤ a * p.2 + b * q.2 :=
        add_le_add (mul_le_mul_of_nonneg_left hp ha) (mul_le_mul_of_nonneg_left hq hb)
  have hconv_sq : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun ω : ℝ ↦ ω ^ 2) := by
    refine ⟨convex_Ici (0 : ℝ), fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    calc
      (a * x + b * y) ^ 2 ≤ (a * x + b * y) ^ 2 + a * b * (x - y) ^ 2 :=
        le_add_of_nonneg_right (by positivity)
      _ = (a + b) * (a * x ^ 2 + b * y ^ 2) := by ring
      _ = a * x ^ 2 + b * y ^ 2 := by rw [hab, one_mul]
  refine ⟨⟨fun _ _ _ ↦ EReal.coe_ne_bot _, hf_meas, hf_lsc, hf_conv, ?_⟩,
    ⟨fun _ _ _ ↦ EReal.coe_ne_bot _, hf_meas, hf_lsc, hf_conv, ?_⟩, ?_, ?_⟩
  · refine ⟨fun ω ↦ ω ^ 2, fun _ ↦ 0, fun _ ↦ 0,
      fun _ _ ↦ sq_nonneg _, by norm_num, hconv_sq,
      fun _ _ ↦ le_rfl, continuousOn_const, monotoneOn_const, ?_, ?_, intervalIntegrable_const,
      Filter.Eventually.of_forall fun _ x y ↦ by simp [derivPart_pairStateDeriv]⟩
    · have heq : (fun ω : ℝ ↦ ω ^ 2 / ω) =ᶠ[atTop] fun ω ↦ ω := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with ω hω
        field_simp [hω.ne']
      exact tendsto_id.congr' heq.symm
    · have heq : (fun ω : ℝ ↦ (2 * ω / 1) ^ 2 - 0) = fun ω : ℝ ↦ 4 * ω ^ 2 := by
        ext ω
        ring
      rw [heq]
      exact (tendsto_pow_atTop (by norm_num)).const_mul_atTop (by norm_num)
  · refine ⟨fun w _ ↦ ‖w‖ ^ 2 / 4, fun _ ↦ 0, fun _ ↦ 0,
      fun _ _ ↦ ⟨le_rfl, le_rfl⟩, intervalIntegrable_const, intervalIntegrable_const,
      fun _ ↦ intervalIntegrable_const, fun _ _ x w ↦ ?_⟩
    rw [rockafellarConjugate_le_iff]
    intro y
    simp only [derivPart_pairStateDeriv, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    have hcs : ⟪w, y⟫_ℝ ≤ ‖w‖ * ‖y‖ := real_inner_le_norm w y
    have hsq : 0 ≤ (‖y‖ - ‖w‖ / 2) ^ 2 := sq_nonneg _
    nlinarith
  · constructor
    · ext i
      fin_cases i
      simp
    · rfl
  · simp only [bolzaFunctionalEReal_def, derivPart_pairStateDeriv]
    rw [erealIntervalIntegral_coe_eq zero_le_one intervalIntegrable_const]
    simp [norm_eucl1]

end Papers.arxiv_2205_01093

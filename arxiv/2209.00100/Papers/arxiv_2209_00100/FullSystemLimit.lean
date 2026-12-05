module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre-Emmanuel Jabin and Benoît Perthame,
   "Collective motion driven by nutrient consumption", arXiv:2209.00100 (staged 2022-08-31),
   https://arxiv.org/abs/2209.00100. Original paper copyright (c) 2022 the authors, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_00100.FullSystemDistributional

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Singular Limit Theorem for the Full Reaction-Diffusion System (Theorem 2)

Main convergence theorem (`\label{th:diff}`, Section 3, lines 305--312 & 496--532 of
`arXiv:2209.00100`) as $\varepsilon \to 0$ for the full coupled reaction-diffusion-consumption
system `\eqref{eq:full}`:

- Simultaneous extraction of a subsequence $\varepsilon_{\psi(n)} \to 0$ along which
  $v_{\varepsilon} \to v$ and $w_{\varepsilon} = \ln v_{\varepsilon} \to w = \ln v$ strongly in
  $L^p_{\mathrm{loc}}((0, \infty) \times \mathbb{R})$ for all $1 \le p < \infty$,
  $\varphi_{\varepsilon} = \varepsilon \ln u_{\varepsilon} \to \varphi$ locally uniformly on
  $[0, \infty) \times \mathbb{R}$, and $\mathbf{1}_{(0, \infty) \times \mathbb{R}} u_{\varepsilon}
  \rightharpoonup \nu$ locally weakly* to a boundedly finite Borel measure $\nu$.
- Entropy conservation $\widetilde{Q}_\mu(w(t, x)) = \widetilde{Q}_\mu(w^0(x))$ a.e. and
  two-branch dichotomy $w(t, x) \in \{w^0_-(x), w^0_+(x)\}$ a.e.
- Time monotonicity $w(t_2, x) \le w(t_1, x)$ a.e. for $t_1 \le t_2$ and jump-time
  characterization (Theorem 2 (i)): $v(t, x) = v^0(x)$ for $t < \tau(x)$ and
  $v(t, x) = v^0_-(x)$ for $t > \tau(x)$ on $\{x : v^0(x) > \mu\}$.
- Distributional conservation laws $\partial_t w = -\nu$, $u_{\varepsilon} v_{\varepsilon}
  \rightharpoonup \mu\,\nu$, $\partial_t v = -\mu\,\nu$, Dirac representation
  $\nu = (\ln v^0(x) - \ln v^0_-(x))\,\delta(t - \tau(x))\,\mathbf{1}_{x \in \mathcal{S}}$
  (Theorem 2 (ii)), and support localization $\nu(\{(t, x) \in (0, \infty) \times \mathbb{R} :
  \varphi(t, x) < 0\}) = 0$.
- Concrete intended-domain convergence witness (`fullSystemLimitWitness_converges`).

## Main declarations

- `fullSystem_asymptotic_limit`: unconditional Theorem 2, constructing the
  unique global classical solutions $(u_n, v_n)$ from initial data alone.
- `fullSystem_asymptotic_limit_of_isDiffSol`: Theorem 2 for any given
  `IsDiffSol` solution family $(u_n, v_n)$.
- `fullSystemLimitWitness_converges`: concrete convergence witness instantiating
  `fullSystem_asymptotic_limit` on `exists_fullSystemLimitWitness`.

## Source correspondence

Reference: `NutrientConsume_dim1_29_8.tex` (`arXiv:2209.00100`),
Section 3 (`\label{th:diff}`, lines 305--312, and `Convergence as \varepsilon \to 0`, lines
496--532).

## Formalization notes

1. In Theorem 2 (`\label{th:diff}`, lines 308 & 526), the paper writes $v(t, x) = v^0_-(x)$ for
   $t < \tau(x)$ and $v(t, x) = v^0(x)$ for $t > \tau(x)$ (and "non-decreasing" in line 526).
   Since $\partial_t v_\varepsilon = -u_\varepsilon v_\varepsilon \le 0$, $v(t, x)$ is
   non-increasing in $t$: $v(t, x) = v^0(x)$ for $t < \tau(x)$ and $v(t, x) = v^0_-(x)$ for
   $t > \tau(x)$ on $\{x : v^0(x) > \mu\}$.
-/

public section

namespace Papers.arxiv_2209_00100

open Bornology Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal Interval NNReal Topology

noncomputable section

/-! ### Entropy conservation and two-branch dichotomy in the $\varepsilon \to 0$ limit -/

private lemma entropyQTilde_abs_le_of_abs_le {μ M z : ℝ} (hμ : 0 < μ)
    (hz : |z| ≤ M) :
    |entropyQTilde μ z| ≤ Real.exp M + μ * M := by
  rw [entropyQTilde_def]
  calc |Real.exp z - μ * z| ≤ |Real.exp z| + |μ * z| := abs_sub _ _
    _ = Real.exp z + μ * |z| := by rw [abs_of_pos (Real.exp_pos z), abs_mul, abs_of_pos hμ]
    _ ≤ Real.exp M + μ * M :=
      add_le_add (Real.exp_le_exp.mpr (abs_le.mp hz).2)
        (mul_le_mul_of_nonneg_left hz hμ.le)

private lemma entropyQTilde_limit_ae {μ C₀ M₁ : ℝ} (hμ : 0 < μ) (hC₀ : 0 < C₀)
    (hM₁_ge : max C₀ ((Real.exp C₀ + μ * C₀ + 2 * C₀ + 1) / μ) ≤ M₁)
    {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n ∧ ε n ≤ 1) (hε0 : Tendsto ε atTop (𝓝 0))
    {u₀ v₀ : ℕ → ℝ → ℝ} {u v : ℕ → ℝ → ℝ → ℝ}
    (hsol : ∀ n, IsClassicalFullSol (ε n) μ (u₀ n) (v₀ n) (u n) (v n))
    (hAssump : ∀ n, IsFullInitAssump (ε n) μ C₀ (u₀ n) (v₀ n))
    {v₀_lim : ℝ → ℝ} (hv₀_lim_meas : Measurable v₀_lim)
    (hv₀_lim_bd : ∀ x, Real.exp (-C₀) ≤ v₀_lim x ∧ v₀_lim x ≤ Real.exp C₀)
    (hv₀_lim_conv : ∀ R > 0, Tendsto (fun n ↦ ∫ x in (-R)..R, |v₀ n x - v₀_lim x|) atTop (𝓝 0))
    {w_lim : ℝ → ℝ → ℝ} (hw_meas : Measurable (Function.uncurry w_lim))
    (hw_bd : ∀ t x, -M₁ ≤ w_lim t x ∧ w_lim t x ≤ M₁)
    (hw_conv : ∀ T > 0, ∀ R > 0, Tendsto (fun n ↦ ∫ t in (0 : ℝ)..T, ∫ x in (-R)..R,
      |fullLogV (v n) t x - w_lim t x|) atTop (𝓝 0)) :
    ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))),
      entropyQTilde μ (w_lim p.1 p.2) = entropyQTilde μ (Real.log (v₀_lim p.2)) ∧
      w_lim p.1 p.2 ≤ Real.log (v₀_lim p.2) ∧
      (w_lim p.1 p.2 = branchNegOf μ (Real.log (v₀_lim p.2)) ∨
       w_lim p.1 p.2 = Real.log (v₀_lim p.2)) := by
  let M_all : ℝ := max C₀ M₁
  have hQ_lip : ∀ z₁ z₂ : ℝ, |z₁| ≤ M_all → |z₂| ≤ M_all →
      |entropyQTilde μ z₁ - entropyQTilde μ z₂| ≤ (Real.exp M_all + μ) * |z₁ - z₂| :=
    fun z₁ z₂ hz₁ hz₂ ↦ by
      have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (C := Real.exp M_all + μ)
        (fun z _ ↦ (hasDerivAt_entropyQTilde μ z).differentiableAt)
        (fun z hz ↦ by
          rw [Real.norm_eq_abs, (hasDerivAt_entropyQTilde μ z).deriv]
          have hz_le : z ≤ M_all := by
            rw [segment_eq_image] at hz
            obtain ⟨θ, hθ, rfl⟩ := hz
            simp only [smul_eq_mul]
            nlinarith [hθ.1, hθ.2, (abs_le.mp hz₁).2, (abs_le.mp hz₂).2]
          calc |Real.exp z - μ| ≤ |Real.exp z| + |μ| := abs_sub _ _
            _ ≤ Real.exp M_all + μ := by
                rw [abs_of_pos (Real.exp_pos _), abs_of_pos hμ]
                exact add_le_add (Real.exp_le_exp.mpr hz_le) le_rfl)
        (convex_segment z₁ z₂) (left_mem_segment ℝ z₁ z₂) (right_mem_segment ℝ z₁ z₂)
      simpa [Real.norm_eq_abs, dist_eq_norm, abs_sub_comm] using hmvt
  have hlog_lip : ∀ y₁ y₂ : ℝ, Real.exp (-C₀) ≤ y₁ → Real.exp (-C₀) ≤ y₂ →
      |Real.log y₁ - Real.log y₂| ≤ Real.exp C₀ * |y₁ - y₂| := fun y₁ y₂ hy₁ hy₂ ↦ by
    have hpos : ∀ z ∈ segment ℝ y₁ y₂, 0 < z := fun z hz ↦ by
      rw [segment_eq_image] at hz
      obtain ⟨θ, hθ, rfl⟩ := hz
      simp only [smul_eq_mul]
      have hexp_pos : 0 < Real.exp (-C₀) := Real.exp_pos _
      nlinarith [hθ.1, hθ.2]
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (C := Real.exp C₀)
      (fun z hz ↦ (Real.hasDerivAt_log (hpos z hz).ne').differentiableAt)
      (fun z hz ↦ by
        rw [Real.norm_eq_abs, (Real.hasDerivAt_log (hpos z hz).ne').deriv]
        have hz_ge : Real.exp (-C₀) ≤ z := by
          rw [segment_eq_image] at hz
          obtain ⟨θ, hθ, rfl⟩ := hz
          simp only [smul_eq_mul]
          nlinarith [hθ.1, hθ.2]
        rw [abs_inv, abs_of_pos (hpos z hz), inv_le_comm₀ (hpos z hz) (Real.exp_pos C₀),
          ← Real.exp_neg]
        exact hz_ge)
      (convex_segment y₁ y₂) (left_mem_segment ℝ y₁ y₂) (right_mem_segment ℝ y₁ y₂)
    simpa [Real.norm_eq_abs, dist_eq_norm, abs_sub_comm] using hmvt
  have hw₀n_C₀ : ∀ n x, |Real.log (v₀ n x)| ≤ C₀ := fun n x ↦ by
    have := (hAssump n).2.2.2.2.2.2.2.2.2.2.2.2.2 x
    linarith [abs_nonneg (deriv (fun y ↦ Real.log (v₀ n y)) x)]
  have hw₀n_abs : ∀ n x, |Real.log (v₀ n x)| ≤ M_all := fun n x ↦
    (hw₀n_C₀ n x).trans (le_max_left C₀ M₁)
  have hv₀n_bd : ∀ n x, Real.exp (-C₀) ≤ v₀ n x ∧ v₀ n x ≤ Real.exp C₀ := fun n x ↦ by
    have habs_w0 := hw₀n_C₀ n x
    rw [← Real.exp_log ((hAssump n).2.2.2.2.2.2.2.2.1 x)]
    exact ⟨Real.exp_le_exp.mpr (abs_le.mp habs_w0).1, Real.exp_le_exp.mpr (abs_le.mp habs_w0).2⟩
  have hw₀_lim_abs : ∀ x, |Real.log (v₀_lim x)| ≤ M_all := fun x ↦ by
    have hv_pos : 0 < v₀_lim x := (Real.exp_pos _).trans_le (hv₀_lim_bd x).1
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · calc -M_all ≤ -C₀ := neg_le_neg (le_max_left C₀ M₁)
        _ = Real.log (Real.exp (-C₀)) := (Real.log_exp (-C₀)).symm
        _ ≤ Real.log (v₀_lim x) := Real.log_le_log (Real.exp_pos _) (hv₀_lim_bd x).1
    · calc Real.log (v₀_lim x) ≤ Real.log (Real.exp C₀) :=
          Real.log_le_log hv_pos (hv₀_lim_bd x).2
        _ = C₀ := Real.log_exp C₀
        _ ≤ M_all := le_max_left C₀ M₁
  have hw_lim_abs : ∀ t x, |w_lim t x| ≤ M_all := fun t x ↦
    (abs_le.mpr (hw_bd t x)).trans (le_max_right C₀ M₁)
  have hbox_ae : ∀ k : ℕ,
      ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Ioc (0 : ℝ) (k + 1) ×ˢ Ioc (-(k + 1 : ℝ)) (k + 1))),
        entropyQTilde μ (w_lim p.1 p.2) = entropyQTilde μ (Real.log (v₀_lim p.2)) ∧
        w_lim p.1 p.2 ≤ Real.log (v₀_lim p.2) := by
    intro k
    let T : ℝ := (k : ℝ) + 1
    let R : ℝ := (k : ℝ) + 1
    have hT : 0 < T := by positivity
    have hR : 0 < R := by positivity
    let B : Set (ℝ × ℝ) := Ioc 0 T ×ˢ Ioc (-R) R
    have hB_meas : MeasurableSet B := measurableSet_Ioc.prod measurableSet_Ioc
    have hB_lt : volume B < ⊤ := by
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      exact ENNReal.mul_lt_top measure_Ioc_lt_top measure_Ioc_lt_top
    have hw₀n_c : ∀ n, Continuous (fun x ↦ Real.log (v₀ n x)) := fun n ↦
      (hAssump n).2.2.2.2.1.continuous.log fun x ↦ ((hAssump n).2.2.2.2.2.2.2.2.1 x).ne'
    have hwn_cont : ∀ n, ContinuousOn (fun p : ℝ × ℝ ↦ fullLogV (v n) p.1 p.2)
        (Icc 0 T ×ˢ Icc (-R) R) := fun n ↦
      ((hsol n).1.continuousOn_v.mono (Set.prod_mono Icc_subset_Ici_self (subset_univ _))).log
        fun p hp ↦ ((hsol n).1.v_pos (hAssump n).2.2.2.2.2.2.2.2.1 p.1 hp.1.1 p.2).ne'
    have hwn_aesm : ∀ n, AEStronglyMeasurable (fun p : ℝ × ℝ ↦ fullLogV (v n) p.1 p.2)
        (volume.restrict B) := fun n ↦
      ((hwn_cont n).aestronglyMeasurable
        (isCompact_Icc.prod isCompact_Icc).measurableSet).mono_measure
        (Measure.restrict_mono (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self) le_rfl)
    have hwn_bd_B : ∀ n, ∀ p ∈ B, |fullLogV (v n) p.1 p.2| ≤ M_all := fun n p hp ↦ by
      have hlo := ((hsol n).fullLogV_lower_bound (hε n).2 (hAssump n) p.1 hp.1.1.le p.2).1
      have hhi := ((hsol n).1.fullLogV_le_branchPosOf (hε n).1 hμ
        (fun z ↦ ((hAssump n).2.2.2.2.2.1 z).1.le)
        (hAssump n).2.2.2.2.2.2.2.2.1 hp.1.1.le p.2).1
      have hw0_le : Real.log (v₀ n p.2) ≤ C₀ := (abs_le.mp (hw₀n_C₀ n p.2)).2
      have hM1_le : max C₀ ((Real.exp C₀ + μ * C₀ + 2 * C₀ + 1) / μ) ≤ M_all :=
        hM₁_ge.trans (le_max_right C₀ M₁)
      exact abs_le.mpr ⟨by linarith, (hhi.trans hw0_le).trans (le_max_left C₀ M₁)⟩
    -- 1. Show ∫_B |Q(w₀_lim) - Q(w_lim)| = 0
    have hQ_int0 : (∫ p in B,
        |entropyQTilde μ (Real.log (v₀_lim p.2)) - entropyQTilde μ (w_lim p.1 p.2)|) = 0 := by
      have hQ_meas : Measurable (fun p : ℝ × ℝ ↦
          |entropyQTilde μ (Real.log (v₀_lim p.2)) - entropyQTilde μ (w_lim p.1 p.2)|) :=
        (((continuous_entropyQTilde μ).measurable.comp (Real.measurable_log.comp
          (hv₀_lim_meas.comp measurable_snd))).sub
          ((continuous_entropyQTilde μ).measurable.comp hw_meas)).norm
      have hQ_nn : 0 ≤ ∫ p in B,
          |entropyQTilde μ (Real.log (v₀_lim p.2)) - entropyQTilde μ (w_lim p.1 p.2)| :=
        setIntegral_nonneg hB_meas fun _ _ ↦ abs_nonneg _
      have hQ_le_seq : ∀ n : ℕ,
          (∫ p in B,
            |entropyQTilde μ (Real.log (v₀_lim p.2)) - entropyQTilde μ (w_lim p.1 p.2)|) ≤
          T * (Real.exp M_all + μ) * Real.exp C₀ * (∫ x in (-R)..R, |v₀ n x - v₀_lim x|) +
          (∫ t in (0 : ℝ)..T, ∫ x in (-R)..R,
            |entropyQTilde μ (Real.log (v₀ n x)) - entropyQTilde μ (fullLogV (v n) t x)|) +
          (Real.exp M_all + μ) * (∫ t in (0 : ℝ)..T, ∫ x in (-R)..R,
            |fullLogV (v n) t x - w_lim t x|) := by
        intro n
        have h_int_Qlim : IntegrableOn (fun p : ℝ × ℝ ↦
            |entropyQTilde μ (Real.log (v₀_lim p.2)) - entropyQTilde μ (w_lim p.1 p.2)|) B volume :=
          IntegrableOn.of_bound hB_lt hQ_meas.aestronglyMeasurable
            (2 * (Real.exp M_all + μ * M_all))
            (ae_of_all _ fun p ↦ by
              rw [Real.norm_eq_abs, abs_abs]
              have h1 := entropyQTilde_abs_le_of_abs_le hμ (hw₀_lim_abs p.2)
              have h2 := entropyQTilde_abs_le_of_abs_le hμ (hw_lim_abs p.1 p.2)
              linarith [abs_sub (entropyQTilde μ (Real.log (v₀_lim p.2)))
                (entropyQTilde μ (w_lim p.1 p.2))])
        have h_int_t1 : IntegrableOn (fun p : ℝ × ℝ ↦
            |entropyQTilde μ (Real.log (v₀_lim p.2)) - entropyQTilde μ (Real.log (v₀ n p.2))|)
            B volume :=
          IntegrableOn.of_bound hB_lt
            ((((continuous_entropyQTilde μ).measurable.comp (Real.measurable_log.comp
              (hv₀_lim_meas.comp measurable_snd))).sub
              ((continuous_entropyQTilde μ).measurable.comp
                ((hw₀n_c n).measurable.comp measurable_snd))).norm).aestronglyMeasurable
            (2 * (Real.exp M_all + μ * M_all))
            (ae_of_all _ fun p ↦ by
              rw [Real.norm_eq_abs, abs_abs]
              have h1 := entropyQTilde_abs_le_of_abs_le hμ (hw₀_lim_abs p.2)
              have h2 := entropyQTilde_abs_le_of_abs_le hμ (hw₀n_abs n p.2)
              linarith [abs_sub (entropyQTilde μ (Real.log (v₀_lim p.2)))
                (entropyQTilde μ (Real.log (v₀ n p.2)))])
        have h_int_t2 : IntegrableOn (fun p : ℝ × ℝ ↦
            |entropyQTilde μ (Real.log (v₀ n p.2)) - entropyQTilde μ (fullLogV (v n) p.1 p.2)|)
            B volume :=
          (((((continuous_entropyQTilde μ).comp (hw₀n_c n)).comp continuous_snd).continuousOn.sub
            ((continuous_entropyQTilde μ).comp_continuousOn (hwn_cont n))).abs.integrableOn_compact
            (isCompact_Icc.prod isCompact_Icc)).mono_set
            (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
        have h_int_t3 : IntegrableOn (fun p : ℝ × ℝ ↦
            |entropyQTilde μ (fullLogV (v n) p.1 p.2) - entropyQTilde μ (w_lim p.1 p.2)|)
            B volume :=
          IntegrableOn.of_bound hB_lt
            ((((continuous_entropyQTilde μ).measurable.comp_aemeasurable
              (hwn_aesm n).aemeasurable).sub
              ((continuous_entropyQTilde μ).measurable.comp
                hw_meas).aemeasurable).norm).aestronglyMeasurable
            (2 * (Real.exp M_all + μ * M_all))
            (ae_restrict_of_forall_mem hB_meas fun p hp ↦ by
              rw [Real.norm_eq_abs, abs_abs]
              have h1 := entropyQTilde_abs_le_of_abs_le hμ (hw_lim_abs p.1 p.2)
              have h2 := entropyQTilde_abs_le_of_abs_le hμ (hwn_bd_B n p hp)
              linarith [abs_sub (entropyQTilde μ (fullLogV (v n) p.1 p.2))
                (entropyQTilde μ (w_lim p.1 p.2))])
        -- Pointwise triangle inequality on B
        have hpt : ∀ p ∈ B,
            |entropyQTilde μ (Real.log (v₀_lim p.2)) - entropyQTilde μ (w_lim p.1 p.2)| ≤
            |entropyQTilde μ (Real.log (v₀_lim p.2)) - entropyQTilde μ (Real.log (v₀ n p.2))| +
            |entropyQTilde μ (Real.log (v₀ n p.2)) - entropyQTilde μ (fullLogV (v n) p.1 p.2)| +
            |entropyQTilde μ (fullLogV (v n) p.1 p.2) - entropyQTilde μ (w_lim p.1 p.2)| :=
          fun p _ ↦ by
            have h1 := abs_sub_le (entropyQTilde μ (Real.log (v₀_lim p.2)))
              (entropyQTilde μ (Real.log (v₀ n p.2))) (entropyQTilde μ (w_lim p.1 p.2))
            have h2 := abs_sub_le (entropyQTilde μ (Real.log (v₀ n p.2)))
              (entropyQTilde μ (fullLogV (v n) p.1 p.2)) (entropyQTilde μ (w_lim p.1 p.2))
            linarith
        have hmono := setIntegral_mono_on h_int_Qlim ((h_int_t1.add h_int_t2).add h_int_t3)
          hB_meas hpt
        have hmono_eq := (integral_add (h_int_t1.add h_int_t2) h_int_t3).trans
          (congr_arg (· + _) (integral_add h_int_t1 h_int_t2))
        simp only [Pi.add_apply] at hmono hmono_eq
        rw [hmono_eq] at hmono
        -- Evaluate the three integrals via Fubini and Lipschitz bounds
        have ht1_le : (∫ p in B,
            |entropyQTilde μ (Real.log (v₀_lim p.2)) - entropyQTilde μ (Real.log (v₀ n p.2))|) ≤
            T * (Real.exp M_all + μ) * Real.exp C₀ * (∫ x in (-R)..R, |v₀ n x - v₀_lim x|) := by
          have h_prod : Integrable
              (fun p : ℝ × ℝ ↦
                |entropyQTilde μ (Real.log (v₀_lim p.2)) - entropyQTilde μ (Real.log (v₀ n p.2))|)
              ((volume.restrict (Ioc 0 T)).prod (volume.restrict (Ioc (-R) R))) := by
            rwa [Measure.prod_restrict, ← Measure.volume_eq_prod]
          rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at h_int_t1
          rw [Measure.volume_eq_prod, ← Measure.prod_restrict, MeasureTheory.integral_prod _ h_prod]
          dsimp only
          rw [setIntegral_const, Real.volume_real_Ioc_of_le hT.le, sub_zero, smul_eq_mul]
          have hsub_le : (∫ x in Ioc (-R) R,
              |entropyQTilde μ (Real.log (v₀_lim x)) - entropyQTilde μ (Real.log (v₀ n x))|) ≤
              (Real.exp M_all + μ) * Real.exp C₀ * (∫ x in (-R)..R, |v₀ n x - v₀_lim x|) := by
            rw [intervalIntegral.integral_of_le (by linarith : -R ≤ R), ← integral_const_mul]
            refine setIntegral_mono_on
              (IntegrableOn.of_bound measure_Ioc_lt_top
                (((continuous_entropyQTilde μ).measurable.comp
                  (Real.measurable_log.comp hv₀_lim_meas)).sub
                  ((continuous_entropyQTilde μ).measurable.comp
                    (Real.measurable_log.comp
                      (hAssump n).2.2.2.2.1.continuous.measurable))).norm.aestronglyMeasurable
                (2 * (Real.exp M_all + μ * M_all))
                (ae_of_all _ fun x ↦ by
                  rw [Real.norm_eq_abs, abs_abs]
                  linarith [abs_sub (entropyQTilde μ (Real.log (v₀_lim x)))
                    (entropyQTilde μ (Real.log (v₀ n x))),
                    entropyQTilde_abs_le_of_abs_le hμ (hw₀_lim_abs x),
                    entropyQTilde_abs_le_of_abs_le hμ (hw₀n_abs n x)]))
              (IntegrableOn.of_bound measure_Ioc_lt_top
                ((((hAssump n).2.2.2.2.1.continuous.measurable.sub
                  hv₀_lim_meas).norm.const_mul
                  ((Real.exp M_all + μ) * Real.exp C₀)).aestronglyMeasurable.congr
                  (ae_of_all _ fun x ↦ by simp only [Pi.sub_apply, Real.norm_eq_abs]))
                ((Real.exp M_all + μ) * Real.exp C₀ * (Real.exp C₀ + Real.exp C₀))
                (ae_of_all _ fun x ↦ by
                  rw [Real.norm_eq_abs, abs_mul,
                    abs_of_pos (by positivity : 0 < (Real.exp M_all + μ) * Real.exp C₀), abs_abs]
                  have h1 : |v₀_lim x| ≤ Real.exp C₀ :=
                    abs_le.mpr ⟨by linarith [(hv₀_lim_bd x).1, (Real.exp_pos (-C₀)).le,
                      (Real.exp_pos C₀).le], (hv₀_lim_bd x).2⟩
                  have h2 : |v₀ n x| ≤ Real.exp C₀ :=
                    abs_le.mpr ⟨by linarith [(hv₀n_bd n x).1, (Real.exp_pos (-C₀)).le,
                      (Real.exp_pos C₀).le], (hv₀n_bd n x).2⟩
                  exact mul_le_mul_of_nonneg_left
                    (by linarith [abs_sub (v₀ n x) (v₀_lim x)]) (by positivity)))
              measurableSet_Ioc fun x _ ↦ ?_
            have hq := hQ_lip (Real.log (v₀_lim x)) (Real.log (v₀ n x))
              (hw₀_lim_abs x) (hw₀n_abs n x)
            have hl := hlog_lip (v₀_lim x) (v₀ n x) (hv₀_lim_bd x).1 (hv₀n_bd n x).1
            rw [abs_sub_comm (v₀_lim x) (v₀ n x)] at hl
            have hmul := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ Real.exp M_all + μ)
            linarith
          nlinarith [show 0 ≤ T by exact hT.le]
        have ht2_eq : (∫ p in B,
            |entropyQTilde μ (Real.log (v₀ n p.2)) - entropyQTilde μ (fullLogV (v n) p.1 p.2)|) =
            ∫ t in (0 : ℝ)..T, ∫ x in (-R)..R,
              |entropyQTilde μ (Real.log (v₀ n x)) - entropyQTilde μ (fullLogV (v n) t x)| := by
          rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at h_int_t2
          rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
            MeasureTheory.integral_prod _ h_int_t2, intervalIntegral.integral_of_le hT.le]
          exact setIntegral_congr_fun measurableSet_Ioc fun t _ ↦
            (intervalIntegral.integral_of_le (by linarith : -R ≤ R)).symm
        have ht3_le : (∫ p in B,
            |entropyQTilde μ (fullLogV (v n) p.1 p.2) - entropyQTilde μ (w_lim p.1 p.2)|) ≤
            (Real.exp M_all + μ) * (∫ t in (0 : ℝ)..T, ∫ x in (-R)..R,
              |fullLogV (v n) t x - w_lim t x|) := by
          have h_rhs_int : IntegrableOn
              (fun p : ℝ × ℝ ↦ (Real.exp M_all + μ) * |fullLogV (v n) p.1 p.2 - w_lim p.1 p.2|)
              B volume :=
            IntegrableOn.of_bound hB_lt
              (((hwn_aesm n).sub hw_meas.aestronglyMeasurable).norm.const_mul _)
              ((Real.exp M_all + μ) * (2 * M_all))
              (ae_restrict_of_forall_mem hB_meas fun p hp ↦ by
                rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < Real.exp M_all + μ),
                  abs_abs]
                have h1 := abs_sub (fullLogV (v n) p.1 p.2) (w_lim p.1 p.2)
                have h2 := hwn_bd_B n p hp
                have h3 := hw_lim_abs p.1 p.2
                nlinarith [show 0 ≤ Real.exp M_all + μ by positivity])
          have hm := setIntegral_mono_on h_int_t3 h_rhs_int hB_meas fun p hp ↦
            hQ_lip (fullLogV (v n) p.1 p.2) (w_lim p.1 p.2) (hwn_bd_B n p hp) (hw_lim_abs p.1 p.2)
          rw [integral_const_mul] at hm
          rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at h_rhs_int
          have h_rhs_int' : Integrable
              (fun p : ℝ × ℝ ↦ |fullLogV (v n) p.1 p.2 - w_lim p.1 p.2|)
              ((volume.restrict (Ioc 0 T)).prod (volume.restrict (Ioc (-R) R))) := by
            have := h_rhs_int.const_mul ((Real.exp M_all + μ)⁻¹)
            refine this.congr (ae_of_all _ fun p ↦ ?_)
            dsimp only; field_simp [(by positivity : (Real.exp M_all + μ) ≠ 0)]
          rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
            MeasureTheory.integral_prod _ h_rhs_int', ← intervalIntegral.integral_of_le hT.le] at hm
          dsimp only at hm
          have hcongr_t : (∫ t in (0 : ℝ)..T, ∫ x in Ioc (-R) R, |fullLogV (v n) t x - w_lim t x|) =
              ∫ t in (0 : ℝ)..T, ∫ x in (-R)..R, |fullLogV (v n) t x - w_lim t x| :=
            intervalIntegral.integral_congr fun t _ ↦
              (intervalIntegral.integral_of_le (by linarith : -R ≤ R)).symm
          rw [hcongr_t] at hm
          rwa [Measure.volume_eq_prod, ← Measure.prod_restrict]
        linarith
      -- Pass to n → ∞ on RHS
      have hlim_rhs : Tendsto (fun n : ℕ ↦
          T * (Real.exp M_all + μ) * Real.exp C₀ * (∫ x in (-R)..R, |v₀ n x - v₀_lim x|) +
          (∫ t in (0 : ℝ)..T, ∫ x in (-R)..R,
            |entropyQTilde μ (Real.log (v₀ n x)) - entropyQTilde μ (fullLogV (v n) t x)|) +
          (Real.exp M_all + μ) * (∫ t in (0 : ℝ)..T, ∫ x in (-R)..R,
            |fullLogV (v n) t x - w_lim t x|)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n ↦
            T * (Real.exp M_all + μ) * Real.exp C₀ * (∫ x in (-R)..R, |v₀ n x - v₀_lim x|))
            atTop (𝓝 0) := by
          simpa using tendsto_const_nhds.mul (hv₀_lim_conv R hR)
        have h2 : Tendsto (fun n ↦
            ∫ t in (0 : ℝ)..T, ∫ x in (-R)..R,
              |entropyQTilde μ (Real.log (v₀ n x)) - entropyQTilde μ (fullLogV (v n) t x)|)
            atTop (𝓝 0) := by
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
            (fun n ↦ intervalIntegral.integral_nonneg hT.le fun t _ ↦
              intervalIntegral.integral_nonneg (by linarith) fun x _ ↦ abs_nonneg _)
            (fun n ↦ (hsol n).integral_time_space_abs_entropyQTilde_sub_le (hε n).2
              (hAssump n) hT hR)
          let K_c : ℝ :=
            let B₀ := Real.exp C₀ + μ * C₀ + 2 * C₀
            let M₁' := max C₀ ((B₀ + 1) / μ)
            let B_T_unif := C₀ + max C₀ ((Real.exp C₀ + μ * C₀ + 2 * C₀ + 1) / μ)
            let CR := 2 * (3 * C₀ + 24 * (2 * R) * C₀ + 60 / (2 * R) * (M₁' + C₀ + 1) +
              3 * (2 * R) * (Real.exp C₀ + μ)) + 1
            12 * R * B_T_unif + T * (60 * (C₀ + M₁') / R) + 6 * T * CR + 1
          simpa [K_c] using tendsto_const_nhds.mul hε0
        have h3 : Tendsto (fun n ↦
            (Real.exp M_all + μ) * (∫ t in (0 : ℝ)..T, ∫ x in (-R)..R,
              |fullLogV (v n) t x - w_lim t x|)) atTop (𝓝 0) := by
          simpa using tendsto_const_nhds.mul (hw_conv T hT R hR)
        simpa using (h1.add h2).add h3
      exact le_antisymm (ge_of_tendsto' hlim_rhs hQ_le_seq) hQ_nn
    have hQ_ae : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict B),
        entropyQTilde μ (w_lim p.1 p.2) = entropyQTilde μ (Real.log (v₀_lim p.2)) := by
      have hae := (setIntegral_eq_zero_iff_of_nonneg_ae
        (ae_of_all _ fun _ ↦ abs_nonneg _)
        (IntegrableOn.of_bound hB_lt
          ((((continuous_entropyQTilde μ).measurable.comp (Real.measurable_log.comp
            (hv₀_lim_meas.comp measurable_snd))).sub
            ((continuous_entropyQTilde μ).measurable.comp hw_meas)).norm).aestronglyMeasurable
          (2 * (Real.exp M_all + μ * M_all))
          (ae_of_all _ fun p ↦ by
            rw [Real.norm_eq_abs, abs_abs]
            dsimp only [Function.comp_apply, Pi.sub_apply, Function.uncurry_def,
              Function.uncurry_apply_pair]
            have h1 := entropyQTilde_abs_le_of_abs_le hμ (hw₀_lim_abs p.2)
            have h2 := entropyQTilde_abs_le_of_abs_le hμ (hw_lim_abs p.1 p.2)
            linarith [abs_sub (entropyQTilde μ (Real.log (v₀_lim p.2)))
              (entropyQTilde μ (w_lim p.1 p.2))]))).mp hQ_int0
      filter_upwards [hae] with p hp
      exact (sub_eq_zero.mp (abs_eq_zero.mp hp)).symm
    -- 2. Show w_lim ≤ Real.log ∘ v₀_lim a.e. on B
    have hw_le_ae : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict B),
        w_lim p.1 p.2 ≤ Real.log (v₀_lim p.2) := by
      have hpos_int0 : (∫ p in B, max (w_lim p.1 p.2 - Real.log (v₀_lim p.2)) 0) = 0 := by
        have hm_meas : Measurable (fun p : ℝ × ℝ ↦ max (w_lim p.1 p.2 - Real.log (v₀_lim p.2)) 0) :=
          (hw_meas.sub (Real.measurable_log.comp (hv₀_lim_meas.comp measurable_snd))).max
            measurable_const
        have hm_nn : 0 ≤ ∫ p in B, max (w_lim p.1 p.2 - Real.log (v₀_lim p.2)) 0 :=
          setIntegral_nonneg hB_meas fun _ _ ↦ le_max_right _ _
        have hm_le_seq : ∀ n : ℕ,
            (∫ p in B, max (w_lim p.1 p.2 - Real.log (v₀_lim p.2)) 0) ≤
            (∫ t in (0 : ℝ)..T, ∫ x in (-R)..R, |fullLogV (v n) t x - w_lim t x|) +
            T * Real.exp C₀ * (∫ x in (-R)..R, |v₀ n x - v₀_lim x|) := by
          intro n
          have h_int_lhs : IntegrableOn
              (fun p : ℝ × ℝ ↦ max (w_lim p.1 p.2 - Real.log (v₀_lim p.2)) 0) B volume :=
            IntegrableOn.of_bound hB_lt hm_meas.aestronglyMeasurable (2 * M_all)
              (ae_of_all _ fun p ↦ by
                rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
                exact max_le (by linarith [(abs_le.mp (hw_lim_abs p.1 p.2)).2,
                  (abs_le.mp (hw₀_lim_abs p.2)).1]) (by positivity))
          have h_int_a : IntegrableOn
              (fun p : ℝ × ℝ ↦ |fullLogV (v n) p.1 p.2 - w_lim p.1 p.2|) B volume :=
            IntegrableOn.of_bound hB_lt
              (((hwn_aesm n).sub hw_meas.aestronglyMeasurable).norm) (2 * M_all)
              (ae_restrict_of_forall_mem hB_meas fun p hp ↦ by
                rw [Real.norm_eq_abs, abs_abs]
                have h1 := abs_sub (fullLogV (v n) p.1 p.2) (w_lim p.1 p.2)
                have h2 := hwn_bd_B n p hp
                linarith [hw_lim_abs p.1 p.2])
          have h_int_b : IntegrableOn
              (fun p : ℝ × ℝ ↦ |Real.log (v₀ n p.2) - Real.log (v₀_lim p.2)|) B volume :=
            IntegrableOn.of_bound hB_lt
              ((((hw₀n_c n).measurable.comp measurable_snd).sub
                (Real.measurable_log.comp
                  (hv₀_lim_meas.comp measurable_snd))).norm).aestronglyMeasurable
              (2 * M_all)
              (ae_of_all _ fun p ↦ by
                rw [Real.norm_eq_abs, abs_abs]
                have h1 := abs_sub (Real.log (v₀ n p.2)) (Real.log (v₀_lim p.2))
                linarith [hw₀n_abs n p.2, hw₀_lim_abs p.2])
          have hm := setIntegral_mono_on h_int_lhs (h_int_a.add h_int_b) hB_meas fun p hp ↦ by
            simp only [Pi.add_apply]
            have hwn_le_w0 : fullLogV (v n) p.1 p.2 ≤ Real.log (v₀ n p.2) := by
              rw [fullLogV_def]
              exact Real.log_le_log
                ((hsol n).1.v_pos (hAssump n).2.2.2.2.2.2.2.2.1 p.1 hp.1.1.le p.2)
                ((hsol n).1.v_le_v_zero (hε n).1 (fun z ↦ ((hAssump n).2.2.2.2.2.1 z).1.le)
                  (fun z ↦ ((hAssump n).2.2.2.2.2.2.2.2.1 z).le) p.1 hp.1.1.le p.2)
            exact max_le (by linarith [(abs_le.mp (abs_sub_comm (fullLogV (v n) p.1 p.2)
              (w_lim p.1 p.2) ▸ le_rfl : |w_lim p.1 p.2 - fullLogV (v n) p.1 p.2| ≤
              |fullLogV (v n) p.1 p.2 - w_lim p.1 p.2|)).2,
              (abs_le.mp (le_rfl : |Real.log (v₀ n p.2) - Real.log (v₀_lim p.2)| ≤ _)).2])
              (add_nonneg (abs_nonneg _) (abs_nonneg _))
          simp only [Pi.add_apply] at hm
          rw [integral_add h_int_a h_int_b] at hm
          have ha_eq : (∫ p in B, |fullLogV (v n) p.1 p.2 - w_lim p.1 p.2|) =
              ∫ t in (0 : ℝ)..T, ∫ x in (-R)..R, |fullLogV (v n) t x - w_lim t x| := by
            rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at h_int_a
            rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
              MeasureTheory.integral_prod _ h_int_a, intervalIntegral.integral_of_le hT.le]
            exact setIntegral_congr_fun measurableSet_Ioc fun t _ ↦
              (intervalIntegral.integral_of_le (by linarith : -R ≤ R)).symm
          have hb_le : (∫ p in B, |Real.log (v₀ n p.2) - Real.log (v₀_lim p.2)|) ≤
              T * Real.exp C₀ * (∫ x in (-R)..R, |v₀ n x - v₀_lim x|) := by
            have h_prod : Integrable
                (fun p : ℝ × ℝ ↦ |Real.log (v₀ n p.2) - Real.log (v₀_lim p.2)|)
                ((volume.restrict (Ioc 0 T)).prod (volume.restrict (Ioc (-R) R))) := by
              rwa [Measure.prod_restrict, ← Measure.volume_eq_prod]
            rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at h_int_b
            rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
              MeasureTheory.integral_prod _ h_prod]
            have hconst_t : (∫ x in Ioc 0 T, ∫ y in Ioc (-R) R,
                |Real.log (v₀ n (x, y).2) - Real.log (v₀_lim (x, y).2)|) =
                T * ∫ y in Ioc (-R) R, |Real.log (v₀ n y) - Real.log (v₀_lim y)| := by
              dsimp only
              rw [setIntegral_const, Real.volume_real_Ioc_of_le hT.le, sub_zero, smul_eq_mul]
            rw [hconst_t]
            have hsub_le : (∫ x in Ioc (-R) R, |Real.log (v₀ n x) - Real.log (v₀_lim x)|) ≤
                Real.exp C₀ * (∫ x in (-R)..R, |v₀ n x - v₀_lim x|) := by
              rw [intervalIntegral.integral_of_le (by linarith : -R ≤ R), ← integral_const_mul]
              refine setIntegral_mono_on
                (IntegrableOn.of_bound measure_Ioc_lt_top
                  (((Real.measurable_log.comp (hAssump n).2.2.2.2.1.continuous.measurable).sub
                    (Real.measurable_log.comp hv₀_lim_meas)).norm).aestronglyMeasurable
                  (2 * M_all)
                  (ae_of_all _ fun x ↦ by
                    rw [Real.norm_eq_abs, abs_abs]
                    linarith [abs_sub (Real.log (v₀ n x)) (Real.log (v₀_lim x)),
                      hw₀n_abs n x, hw₀_lim_abs x]))
                (IntegrableOn.of_bound measure_Ioc_lt_top
                  ((((hAssump n).2.2.2.2.1.continuous.measurable.sub
                    hv₀_lim_meas).norm.const_mul (Real.exp C₀)).aestronglyMeasurable)
                  (Real.exp C₀ * (Real.exp C₀ + Real.exp C₀))
                  (ae_of_all _ fun x ↦ by
                    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos C₀), abs_abs]
                    have h1 : |v₀ n x| ≤ Real.exp C₀ :=
                      abs_le.mpr ⟨by linarith [(hv₀n_bd n x).1, (Real.exp_pos (-C₀)).le,
                        (Real.exp_pos C₀).le], (hv₀n_bd n x).2⟩
                    have h2 : |v₀_lim x| ≤ Real.exp C₀ :=
                      abs_le.mpr ⟨by linarith [(hv₀_lim_bd x).1, (Real.exp_pos (-C₀)).le,
                        (Real.exp_pos C₀).le], (hv₀_lim_bd x).2⟩
                    exact mul_le_mul_of_nonneg_left
                      (by linarith [abs_sub (v₀ n x) (v₀_lim x)]) (Real.exp_pos C₀).le))
                measurableSet_Ioc fun x _ ↦ hlog_lip (v₀ n x) (v₀_lim x)
                  (hv₀n_bd n x).1 (hv₀_lim_bd x).1
            nlinarith [show 0 ≤ T by exact hT.le]
          linarith
        have hlim_rhs : Tendsto (fun n : ℕ ↦
            (∫ t in (0 : ℝ)..T, ∫ x in (-R)..R, |fullLogV (v n) t x - w_lim t x|) +
            T * Real.exp C₀ * (∫ x in (-R)..R, |v₀ n x - v₀_lim x|)) atTop (𝓝 0) := by
          have h2 : Tendsto (fun n ↦
              T * Real.exp C₀ * (∫ x in (-R)..R, |v₀ n x - v₀_lim x|)) atTop (𝓝 0) := by
            simpa using tendsto_const_nhds.mul (hv₀_lim_conv R hR)
          simpa using (hw_conv T hT R hR).add h2
        exact le_antisymm (ge_of_tendsto' hlim_rhs hm_le_seq) hm_nn
      have hae := (setIntegral_eq_zero_iff_of_nonneg_ae
        (ae_of_all _ fun _ ↦ le_max_right _ _)
        (IntegrableOn.of_bound hB_lt
          ((hw_meas.sub (Real.measurable_log.comp (hv₀_lim_meas.comp measurable_snd))).max
            measurable_const).aestronglyMeasurable
          (2 * M_all)
          (ae_of_all _ fun p ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
            dsimp only [Function.comp_apply, Pi.sub_apply, Function.uncurry_def,
              Function.uncurry_apply_pair]
            exact max_le (by linarith [(abs_le.mp (hw_lim_abs p.1 p.2)).2,
              (abs_le.mp (hw₀_lim_abs p.2)).1]) (by positivity)))).mp hpos_int0
      filter_upwards [hae] with p hp
      have hle0 : w_lim p.1 p.2 - Real.log (v₀_lim p.2) ≤ 0 :=
        (le_max_left _ _).trans hp.le
      linarith
    exact hQ_ae.and hw_le_ae
  -- Union over k : ℕ to cover Ioi 0 ×ˢ univ
  have hunion : Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) =
      ⋃ k : ℕ, Ioc (0 : ℝ) (k + 1) ×ˢ Ioc (-(k + 1 : ℝ)) (k + 1) := by
    ext ⟨t, x⟩
    simp only [mem_prod, mem_Ioi, mem_univ, and_true, mem_iUnion, mem_Ioc]
    refine ⟨fun ht ↦ ?_, fun ⟨k, ⟨ht, _⟩, _⟩ ↦ ht⟩
    obtain ⟨k, hk⟩ := exists_nat_gt (max t |x|)
    refine ⟨k, ⟨ht, ?_⟩, ⟨?_, ?_⟩⟩
    · have : t ≤ max t |x| := le_max_left _ _
      linarith
    · have : |x| ≤ max t |x| := le_max_right _ _
      linarith [(abs_lt.mp (by linarith : |x| < (k : ℝ))).1]
    · have : |x| ≤ max t |x| := le_max_right _ _
      linarith [(abs_lt.mp (by linarith : |x| < (k : ℝ))).2]
  have hall_ae : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))),
      entropyQTilde μ (w_lim p.1 p.2) = entropyQTilde μ (Real.log (v₀_lim p.2)) ∧
      w_lim p.1 p.2 ≤ Real.log (v₀_lim p.2) := by
    rw [hunion, ae_restrict_iUnion_iff]
    exact hbox_ae
  filter_upwards [hall_ae] with p ⟨hQ_eq, hw_le⟩
  refine ⟨hQ_eq, hw_le, ?_⟩
  rcases eq_branchNegOf_or_branchPosOf_of_entropyQTilde_eq hμ hQ_eq with hneg | hpos
  · exact Or.inl hneg
  · refine Or.inr ?_
    rcases le_total (Real.log μ) (Real.log (v₀_lim p.2)) with hge | hle
    · rwa [branchPosOf_eq_self hμ hge] at hpos
    · have hbp_ge : Real.log μ ≤ branchPosOf μ (Real.log (v₀_lim p.2)) :=
        log_le_branchPosOf μ (Real.log (v₀_lim p.2))
      have hw_eq_logμ : w_lim p.1 p.2 = Real.log μ := by linarith
      have hw0_eq_logμ : Real.log (v₀_lim p.2) = Real.log μ := by
        rw [hw_eq_logμ] at hQ_eq
        exact (strictAntiOn_entropyQTilde hμ).injOn hle le_rfl hQ_eq.symm
      rw [hw_eq_logμ, hw0_eq_logμ]

/-! ### Main singular limit theorem (`\label{th:diff}`, Theorem 2) -/

/-- **Singular limit theorem for the full reaction-diffusion system (`arXiv:2209.00100`,
Theorem 2 `\label{th:diff}` and Section 3 `Convergence as \varepsilon \to 0`)**:
given global classical solutions $(u_\varepsilon, v_\varepsilon)$ (`IsDiffSol`) of `\eqref{eq:full}`
for $\varepsilon_n \to 0^+$ satisfying `\eqref{assumption2}`--`\eqref{assumption1}`, there exists a
subsequence $\varepsilon_{\psi(n)} \to 0^+$ along which:
1. $\varphi_{\varepsilon_{\psi(n)}} \to \varphi_{\mathrm{lim}}$ locally uniformly on
   $[0, \infty) \times \mathbb{R}$, with
   $-(\mu + C_0)t - C_0\sqrt{1 + x^2} - C_0 \le \varphi_{\mathrm{lim}}(t, x) \le 0$
   and $|\varphi_{\mathrm{lim}}(t, x) - \varphi_{\mathrm{lim}}(t, y)| \le L_\varphi |x - y|$;
2. $w_{\varepsilon_{\psi(n)}} = \ln v_{\varepsilon_{\psi(n)}} \to w_{\mathrm{lim}}$ and
   $v_{\varepsilon_{\psi(n)}} \to v_{\mathrm{lim}} = e^{w_{\mathrm{lim}}}$ strongly in
   $L^p((0, T) \times (-R, R))$ for all $T > 0$, $R > 0$, and $1 \le p < \infty$;
3. $\mathbf{1}_{(0, \infty) \times \mathbb{R}} u_{\varepsilon_{\psi(n)}} \rightharpoonup \nu$
   locally weakly* to a boundedly finite Borel measure $\nu$ supported on $[0, \infty) \times
   \mathbb{R}$;
4. $\widetilde{Q}_\mu(w_{\mathrm{lim}}(t, x)) = \widetilde{Q}_\mu(\ln v^0_{\mathrm{lim}}(x))$ and
   $w_{\mathrm{lim}}(t, x) \in \{\ln v^0_{\mathrm{lim},-}(x), \ln v^0_{\mathrm{lim}}(x)\}$ a.e.
   on $(0, \infty) \times \mathbb{R}$;
5. *(Theorem 2 (i))* With the measurable jump time
   $\tau(x) = \sup\{t > 0 : \int_0^t |\ln v^0_{\mathrm{lim}}(x) - w_{\mathrm{lim}}(s, x)|\,ds
   = 0\}$,
   for a.e. $x \in \mathbb{R}$ with $v^0_{\mathrm{lim}}(x) \le \mu$ we have
   $v_{\mathrm{lim}}(t, x) = v^0_{\mathrm{lim}}(x)$ a.e. $t > 0$, while for a.e. $x \in \mathbb{R}$
   with $v^0_{\mathrm{lim}}(x) > \mu$ we have $v_{\mathrm{lim}}(t, x) = v^0_{\mathrm{lim}}(x)$ for
   a.e. $t < \tau(x)$ and $v_{\mathrm{lim}}(t, x) = v^0_{\mathrm{lim},-}(x)$ for a.e.
   $t > \tau(x)$;
6. *(Theorem 2 (ii) & Section 3 conservation laws)* For every test function
   $\chi \in C^2_c((0, \infty) \times \mathbb{R})$,
   $\partial_t w_{\mathrm{lim}} = -\nu$, $u_{\varepsilon_{\psi(n)}} v_{\varepsilon_{\psi(n)}}
   \rightharpoonup \mu\,\nu$, $\partial_t v_{\mathrm{lim}} = -\mu\,\nu$, and
   $\nu = (\ln v^0_{\mathrm{lim}}(x) - \ln v^0_{\mathrm{lim},-}(x))\,\delta(t - \tau(x))\,
   \mathbf{1}_{\{v^0_{\mathrm{lim}}(x) > \mu,\, \tau(x) < \infty\}}$;
7. *(Support localization)* $\nu(\{(t, x) \in (0, \infty) \times \mathbb{R} :
   \varphi_{\mathrm{lim}}(t, x) < 0\}) = 0$. -/
theorem fullSystem_asymptotic_limit_of_isDiffSol {μ C₀ : ℝ}
    {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n ∧ ε n ≤ 1) (hε0 : Tendsto ε atTop (𝓝 0))
    {u₀ v₀ : ℕ → ℝ → ℝ} {u v : ℕ → ℝ → ℝ → ℝ}
    (hsol : ∀ n, IsDiffSol (ε n) μ (u₀ n) (v₀ n) (u n) (v n))
    (hAssump : ∀ n, IsFullInitAssump (ε n) μ C₀ (u₀ n) (v₀ n))
    {v₀_lim : ℝ → ℝ} (hv₀_lim_meas : Measurable v₀_lim)
    (hv₀_lim_bd : ∀ x, Real.exp (-C₀) ≤ v₀_lim x ∧ v₀_lim x ≤ Real.exp C₀)
    (hv₀_lim_conv : ∀ R > 0, Tendsto (fun n ↦ ∫ x in (-R)..R, |v₀ n x - v₀_lim x|) atTop (𝓝 0)) :
    let B₀ : ℝ := Real.exp C₀ + μ * C₀ + 2 * C₀
    let M₁ : ℝ := max C₀ ((B₀ + 1) / μ)
    let C₁ : ℝ := C₀ + C₀ ^ 2 + Real.exp C₀
    let L_φ : ℝ := Real.sqrt (C₁ + μ)
    ∃ (ψ : ℕ → ℕ) (φ_lim w_lim v_lim : ℝ → ℝ → ℝ) (ν : Measure (ℝ × ℝ)),
      let τ : ℝ → ℝ≥0∞ := fullLimitJumpTime v₀_lim w_lim
      StrictMono ψ ∧
      ContinuousOn (Function.uncurry φ_lim) (Ici 0 ×ˢ univ) ∧
      (∀ t ≥ 0, ∀ x,
        -(μ + C₀) * t - C₀ * Real.sqrt (1 + x ^ 2) - C₀ ≤ φ_lim t x ∧ φ_lim t x ≤ 0) ∧
      (∀ t ≥ 0, ∀ x y, |φ_lim t x - φ_lim t y| ≤ L_φ * |x - y|) ∧
      (∀ T > 0, ∀ R > 0,
        TendstoUniformlyOn
          (fun n ↦ Function.uncurry (fullHopfCole (ε (ψ n)) (u (ψ n))))
          (Function.uncurry φ_lim) atTop (Icc 0 T ×ˢ Icc (-R) R)) ∧
      Measurable (Function.uncurry w_lim) ∧
      Measurable (Function.uncurry v_lim) ∧
      (∀ t x, -M₁ ≤ w_lim t x ∧ w_lim t x ≤ M₁) ∧
      (∀ t x, v_lim t x = Real.exp (w_lim t x)) ∧
      (∀ T > 0, ∀ R > 0, ∀ p : ℝ, 1 ≤ p →
        Tendsto (fun n ↦ ∫ t in (0 : ℝ)..T, ∫ x in (-R)..R,
          |fullLogV (v (ψ n)) t x - w_lim t x| ^ p) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ ∫ t in (0 : ℝ)..T, ∫ x in (-R)..R,
          |v (ψ n) t x - v_lim t x| ^ p) atTop (𝓝 0)) ∧
      IsBoundedlyFinite ν ∧
      ν {p : ℝ × ℝ | p.1 < 0} = 0 ∧
      TendstoLocalWeak (fun n ↦ spaceTimeDensityMeasure (u (ψ n))) ν ∧
      (∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))),
        entropyQTilde μ (w_lim p.1 p.2) = entropyQTilde μ (Real.log (v₀_lim p.2)) ∧
        (w_lim p.1 p.2 = branchNegOf μ (Real.log (v₀_lim p.2)) ∨
         w_lim p.1 p.2 = Real.log (v₀_lim p.2))) ∧
      Measurable τ ∧
      (∀ᵐ x : ℝ, v₀_lim x ≤ μ →
        ∀ᵐ t : ℝ ∂(volume.restrict (Ioi 0)),
          w_lim t x = Real.log (v₀_lim x) ∧ v_lim t x = v₀_lim x) ∧
      (∀ᵐ x : ℝ, μ < v₀_lim x →
        (∀ t : ℝ, 0 < t → ENNReal.ofReal t < τ x →
          ∀ᵐ s : ℝ ∂(volume.restrict (Ioo 0 t)),
            w_lim s x = Real.log (v₀_lim x) ∧ v_lim s x = v₀_lim x) ∧
        (∀ t : ℝ, τ x < ENNReal.ofReal t →
          ∀ᵐ s : ℝ ∂(volume.restrict (Ioo (τ x).toReal t)),
            w_lim s x = branchNegOf μ (Real.log (v₀_lim x)) ∧
            v_lim s x = vBranchNegOf μ (v₀_lim x))) ∧
      (∀ (χ : ℝ → ℝ → ℝ),
        ContDiff ℝ 2 (Function.uncurry χ) →
        HasCompactSupport (Function.uncurry χ) →
        tsupport (Function.uncurry χ) ⊆ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) →
        (-(∫ p : ℝ × ℝ, w_lim p.1 p.2 * deriv (fun s ↦ χ s p.2) p.1) =
          -(∫ p : ℝ × ℝ, Function.uncurry χ p ∂ν)) ∧
        Tendsto (fun n ↦ ∫ p : ℝ × ℝ, u (ψ n) p.1 p.2 * v (ψ n) p.1 p.2 * χ p.1 p.2)
          atTop (𝓝 (μ * ∫ p : ℝ × ℝ, Function.uncurry χ p ∂ν)) ∧
        (-(∫ p : ℝ × ℝ, v_lim p.1 p.2 * deriv (fun s ↦ χ s p.2) p.1) =
          -(μ * ∫ p : ℝ × ℝ, Function.uncurry χ p ∂ν)) ∧
        (∀ R > 0, tsupport (Function.uncurry χ) ⊆ Ioi (0 : ℝ) ×ˢ Ioo (-R) R →
          ∫ p : ℝ × ℝ, Function.uncurry χ p ∂ν =
            ∫ x in (-R)..R,
              {x : ℝ | μ < v₀_lim x ∧ τ x < ⊤}.indicator
                (fun x ↦ (Real.log (v₀_lim x) - Real.log (vBranchNegOf μ (v₀_lim x))) *
                  χ (τ x).toReal x) x)) ∧
      ν {p : ℝ × ℝ | 0 < p.1 ∧ φ_lim p.1 p.2 < 0} = 0 := by
  intro B₀ M₁ C₁ L_φ
  have hμ : 0 < μ := (hAssump 0).2.1
  have hC₀ : 0 < C₀ := (hAssump 0).2.2.1
  have hM₁_nn : 0 ≤ M₁ := hC₀.le.trans (le_max_left _ _)
  let u_ext : ℕ → ℝ → ℝ → ℝ :=
    fun n ↦ Papers.arxiv_2209_00100.smoothPastExtend (ε n) μ (u₀ n) (v₀ n) (u n)
  have hsol_hc : ∀ n, IsSmoothHopfColeSol (ε n) μ (u₀ n) (v₀ n) (u_ext n) (v n) :=
    fun n ↦ (hsol n).isSmoothHopfColeSol_smoothPastExtend (hAssump n)
  -- Step 1: Extract subsequence for Hopf-Cole phase φ_ε
  obtain ⟨φ_lim, θ₁, hθ₁_mono, hφ_cont, hφ_unif1, hφ_growth, hφ_lip⟩ :=
    exists_subseq_tendsto_uniform_fullHopfCole hε hε0 hμ hC₀ hAssump hsol_hc
  -- Step 2: Extract further subsequence for strong L^p_loc convergence of w_ε and v_ε
  have hε_sub1 : ∀ n, 0 < ε (θ₁ n) ∧ ε (θ₁ n) ≤ 1 := fun n ↦ hε (θ₁ n)
  have hε0_sub1 : Tendsto (ε ∘ θ₁) atTop (𝓝 0) := hε0.comp hθ₁_mono.tendsto_atTop
  have hv₀_conv1 : ∀ R > 0,
      Tendsto (fun n ↦ ∫ x in (-R)..R, |v₀ (θ₁ n) x - v₀_lim x|) atTop (𝓝 0) :=
    fun R hR ↦ (hv₀_lim_conv R hR).comp hθ₁_mono.tendsto_atTop
  obtain ⟨θ₂, w_lim, v_lim, hθ₂_mono, hw_meas, hv_meas, hw_bd, hv_eq_exp, hwv_conv2⟩ :=
    exists_subseq_tendsto_L1_fullLogV hε_sub1
      (fun n ↦ hsol_hc (θ₁ n)) (fun n ↦ hAssump (θ₁ n))
      hv₀_lim_meas hv₀_lim_bd hv₀_conv1
  -- Step 3: Extract final subsequence for local weak* convergence of u_ε to ν
  let ψ₁₂ : ℕ → ℕ := θ₁ ∘ θ₂
  have hψ₁₂_mono : StrictMono ψ₁₂ := hθ₁_mono.comp hθ₂_mono
  obtain ⟨ν, θ₃, hθ₃_mono, hν_bf, hν_supp0, hν_lim3_ext⟩ :=
    exists_subseq_tendstoLocalWeak_u (fun n ↦ hε (ψ₁₂ n)) hμ hC₀
      (fun n ↦ hAssump (ψ₁₂ n)) (fun n ↦ (hsol_hc (ψ₁₂ n)).1)
  let ψ : ℕ → ℕ := ψ₁₂ ∘ θ₃
  have hψ_mono : StrictMono ψ := hψ₁₂_mono.comp hθ₃_mono
  have hψ_tendsto : Tendsto ψ atTop atTop := hψ_mono.tendsto_atTop
  have hθ₂₃_tendsto : Tendsto (θ₂ ∘ θ₃) atTop atTop :=
    (hθ₂_mono.comp hθ₃_mono).tendsto_atTop
  have hθ₃_tendsto : Tendsto θ₃ atTop atTop := hθ₃_mono.tendsto_atTop
  have hφ_unif_ext : ∀ T > 0, ∀ R > 0,
      TendstoUniformlyOn
        (fun n ↦ Function.uncurry (fullHopfCole (ε (ψ n)) (u_ext (ψ n))))
        (Function.uncurry φ_lim) atTop (Icc 0 T ×ˢ Icc (-R) R) :=
    fun T hT R hR u' hu' ↦ hθ₂₃_tendsto.eventually (hφ_unif1 T R hT hR u' hu')
  have hφ_unif : ∀ T > 0, ∀ R > 0,
      TendstoUniformlyOn
        (fun n ↦ Function.uncurry (fullHopfCole (ε (ψ n)) (u (ψ n))))
        (Function.uncurry φ_lim) atTop (Icc 0 T ×ˢ Icc (-R) R) := fun T hT R hR ↦
    (hφ_unif_ext T hT R hR).congr (Eventually.of_forall fun n p hp ↦ by
      dsimp only [Function.uncurry, u_ext]
      rw [fullHopfCole_def, fullHopfCole_def, smoothPastExtend_eq_of_nonneg hp.1.1])
  have hν_lim3 : TendstoLocalWeak (fun n ↦ spaceTimeDensityMeasure (u (ψ n))) ν := by
    have hdens : ∀ n,
        spaceTimeDensityMeasure (u_ext (ψ n)) = spaceTimeDensityMeasure (u (ψ n)) := fun n ↦ by
      rw [spaceTimeDensityMeasure_def, spaceTimeDensityMeasure_def]
      refine withDensity_congr_ae ?_
      filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ)] with p hp
      simp only [u_ext, smoothPastExtend_eq_of_nonneg hp.1.le p.2]
    have hν_lim3_ext' : TendstoLocalWeak (fun n ↦ spaceTimeDensityMeasure (u_ext (ψ n))) ν :=
      hν_lim3_ext
    simpa only [hdens] using hν_lim3_ext'
  have hwv_conv : ∀ T > 0, ∀ R > 0, ∀ p : ℝ, 1 ≤ p →
      Tendsto (fun n ↦ ∫ t in (0 : ℝ)..T, ∫ x in (-R)..R,
        |fullLogV (v (ψ n)) t x - w_lim t x| ^ p) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ∫ t in (0 : ℝ)..T, ∫ x in (-R)..R,
        |v (ψ n) t x - v_lim t x| ^ p) atTop (𝓝 0) :=
    fun T hT R hR p hp ↦
      ⟨(hwv_conv2 T hT R hR p hp).1.comp hθ₃_tendsto,
       (hwv_conv2 T hT R hR p hp).2.comp hθ₃_tendsto⟩
  have hw_L1_conv : ∀ T > 0, ∀ R > 0,
      Tendsto (fun n ↦ ∫ t in (0 : ℝ)..T, ∫ x in (-R)..R,
        |fullLogV (v (ψ n)) t x - w_lim t x|) atTop (𝓝 0) := fun T hT R hR ↦ by
    simpa using (hwv_conv T hT R hR 1 le_rfl).1
  have hv_L1_conv : ∀ T > 0, ∀ R > 0,
      Tendsto (fun n ↦ ∫ t in (0 : ℝ)..T, ∫ x in (-R)..R,
        |v (ψ n) t x - v_lim t x|) atTop (𝓝 0) := fun T hT R hR ↦ by
    simpa using (hwv_conv T hT R hR 1 le_rfl).2
  have hε_ψ : ∀ n, 0 < ε (ψ n) ∧ ε (ψ n) ≤ 1 := fun n ↦ hε (ψ n)
  have hε0_ψ : Tendsto (ε ∘ ψ) atTop (𝓝 0) := hε0.comp hψ_tendsto
  have hv₀_conv_ψ : ∀ R > 0,
      Tendsto (fun n ↦ ∫ x in (-R)..R, |v₀ (ψ n) x - v₀_lim x|) atTop (𝓝 0) :=
    fun R hR ↦ (hv₀_lim_conv R hR).comp hψ_tendsto
  -- Step 4: Entropy conservation & two-branch dichotomy
  have hent_ae := entropyQTilde_limit_ae hμ hC₀ le_rfl hε_ψ hε0_ψ
    (fun n ↦ (hsol_hc (ψ n)).1) (fun n ↦ hAssump (ψ n))
    hv₀_lim_meas hv₀_lim_bd hv₀_conv_ψ hw_meas hw_bd hw_L1_conv
  -- Step 5: Jump-time measurability and two-regime characterization
  let τ : ℝ → ℝ≥0∞ := fullLimitJumpTime v₀_lim w_lim
  have hτ_meas : Measurable τ :=
    measurable_fullLimitJumpTime hv₀_lim_meas hw_meas fun t x ↦ abs_le.mpr (hw_bd t x)
  have hw_mono_int : ∀ (a b h_shift R : ℝ), 0 ≤ a → a ≤ b → 0 ≤ h_shift → 0 < R →
      ∫ t in a..b, ∫ x in (-R)..R, max (w_lim (t + h_shift) x - w_lim t x) 0 = 0 := by
    intro a b h_shift R ha hab hh hR
    let T_hi : ℝ := b + h_shift + 1
    have hT_hi : 0 < T_hi := by dsimp only [T_hi]; linarith
    have hnn : 0 ≤ ∫ t in a..b, ∫ x in (-R)..R, max (w_lim (t + h_shift) x - w_lim t x) 0 :=
      intervalIntegral.integral_nonneg hab fun t _ ↦
        intervalIntegral.integral_nonneg (by linarith) fun x _ ↦ le_max_right _ _
    have hle_seq : ∀ n : ℕ,
        (∫ t in a..b, ∫ x in (-R)..R, max (w_lim (t + h_shift) x - w_lim t x) 0) ≤
        (∫ t in (0 : ℝ)..T_hi, ∫ x in (-R)..R, |fullLogV (v (ψ n)) t x - w_lim t x|) +
        (∫ t in (0 : ℝ)..T_hi, ∫ x in (-R)..R, |fullLogV (v (ψ n)) t x - w_lim t x|) := by
      intro n
      have hwn_cont : ContinuousOn (fun p : ℝ × ℝ ↦ fullLogV (v (ψ n)) p.1 p.2)
          (Icc 0 T_hi ×ˢ Icc (-R) R) :=
        ((hsol_hc (ψ n)).1.1.continuousOn_v.mono
          (Set.prod_mono Icc_subset_Ici_self (subset_univ _))).log fun p hp ↦
            ((hsol_hc (ψ n)).1.1.v_pos (hAssump (ψ n)).2.2.2.2.2.2.2.2.1 p.1 hp.1.1 p.2).ne'
      have hwn_bd : ∀ s ≥ 0, ∀ z, |fullLogV (v (ψ n)) s z| ≤ M₁ := fun s hs z ↦ by
        have hlo := ((hsol_hc (ψ n)).1.fullLogV_lower_bound (hε (ψ n)).2 (hAssump (ψ n)) s hs z).1
        have hhi := ((hsol_hc (ψ n)).1.1.fullLogV_le_branchPosOf (hε (ψ n)).1 hμ
          (fun y ↦ ((hAssump (ψ n)).2.2.2.2.2.1 y).1.le)
          (hAssump (ψ n)).2.2.2.2.2.2.2.2.1 hs z).1
        have hw0_le : Real.log (v₀ (ψ n) z) ≤ M₁ := by
          have := (hAssump (ψ n)).2.2.2.2.2.2.2.2.2.2.2.2.2 z
          have habs : |Real.log (v₀ (ψ n) z)| ≤ C₀ := by
            linarith [abs_nonneg (deriv (fun y ↦ Real.log (v₀ (ψ n) y)) z)]
          exact ((abs_le.mp habs).2).trans (le_max_left C₀ _)
        dsimp only [M₁, B₀] at *; rw [abs_le]
        exact ⟨by linarith [le_max_right C₀ ((B₀ + 1) / μ)], hhi.trans hw0_le⟩
      have hslice_t : ∀ t ∈ Icc a b,
          (∫ x in (-R)..R, max (w_lim (t + h_shift) x - w_lim t x) 0) ≤
          (∫ x in (-R)..R, |fullLogV (v (ψ n)) (t + h_shift) x - w_lim (t + h_shift) x|) +
          (∫ x in (-R)..R, |fullLogV (v (ψ n)) t x - w_lim t x|) := fun t ht ↦ by
        have ht0 : 0 ≤ t := ha.trans ht.1
        have hw_slice : ∀ s : ℝ, Measurable (fun x : ℝ ↦ w_lim s x) :=
          fun s ↦ hw_meas.comp (measurable_const.prodMk measurable_id)
        have h_lhs_ii : IntervalIntegrable
            (fun x ↦ max (w_lim (t + h_shift) x - w_lim t x) 0) volume (-R) R :=
          (IntegrableOn.of_bound measure_Icc_lt_top
            (((hw_slice (t + h_shift)).sub (hw_slice t)).max
              measurable_const).aestronglyMeasurable
            (2 * M₁)
            (ae_of_all _ fun x ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
              dsimp only [M₁, B₀, hw_slice, Pi.sub_apply]
              exact max_le (by linarith [(hw_bd (t + h_shift) x).2, (hw_bd t x).1])
                (by positivity))).intervalIntegrable
        have h_int_a : IntegrableOn
            (fun x ↦ |fullLogV (v (ψ n)) (t + h_shift) x - w_lim (t + h_shift) x|)
            (Icc (-R) R) volume :=
          (IntegrableOn.of_bound measure_Icc_lt_top
            ((show AEStronglyMeasurable (fun x ↦ fullLogV (v (ψ n)) (t + h_shift) x)
                (volume.restrict (Icc (-R) R)) from
              (hwn_cont.comp ((continuousOn_const (c := t + h_shift)).prodMk continuousOn_id)
                fun x hx ↦ ⟨⟨by linarith, by dsimp only [T_hi]; linarith [ht.2]⟩, hx⟩
              ).aestronglyMeasurable measurableSet_Icc).sub
              (hw_slice (t + h_shift)).aestronglyMeasurable).norm
            (2 * M₁)
            (ae_of_all _ fun x ↦ by
              simp only [Pi.sub_apply, Real.norm_eq_abs, abs_abs]
              have hwn_b := hwn_bd (t + h_shift) (add_nonneg ht0 hh) x
              have hw_b := abs_le.mpr (hw_bd (t + h_shift) x)
              dsimp only [M₁, B₀] at hwn_b ⊢
              linarith [abs_sub (fullLogV (v (ψ n)) (t + h_shift) x)
                (w_lim (t + h_shift) x)])).congr
            (ae_of_all _ fun x ↦ by simp only [Pi.sub_apply, Real.norm_eq_abs])
        have h_a_ii : IntervalIntegrable
            (fun x ↦ |fullLogV (v (ψ n)) (t + h_shift) x - w_lim (t + h_shift) x|) volume (-R) R :=
          (uIcc_of_le (by linarith : -R ≤ R) ▸ h_int_a).intervalIntegrable
        have h_int_b : IntegrableOn
            (fun x ↦ |fullLogV (v (ψ n)) t x - w_lim t x|) (Icc (-R) R) volume :=
          (IntegrableOn.of_bound measure_Icc_lt_top
            ((show AEStronglyMeasurable (fun x ↦ fullLogV (v (ψ n)) t x)
                (volume.restrict (Icc (-R) R)) from
              (hwn_cont.comp ((continuousOn_const (c := t)).prodMk continuousOn_id)
                fun x hx ↦ ⟨⟨ht0, by dsimp only [T_hi]; linarith [ht.2]⟩, hx⟩
              ).aestronglyMeasurable measurableSet_Icc).sub
              (hw_slice t).aestronglyMeasurable).norm
            (2 * M₁ + 1)
            (ae_of_all _ fun x ↦ by
              simp only [Pi.sub_apply, Real.norm_eq_abs, abs_abs]
              have hwn_b := hwn_bd t ht0 x
              have hw_b := abs_le.mpr (hw_bd t x)
              dsimp only [M₁, B₀] at hwn_b ⊢
              linarith [abs_sub (fullLogV (v (ψ n)) t x) (w_lim t x)])).congr
            (ae_of_all _ fun x ↦ by simp only [Pi.sub_apply, Real.norm_eq_abs])
        have h_b_ii : IntervalIntegrable
            (fun x ↦ |fullLogV (v (ψ n)) t x - w_lim t x|) volume (-R) R :=
          (uIcc_of_le (by linarith : -R ≤ R) ▸ h_int_b).intervalIntegrable
        have hm := intervalIntegral.integral_mono_on (μ := volume) (by linarith : -R ≤ R)
          h_lhs_ii (h_a_ii.add h_b_ii) fun x _ ↦ by
            have hanti : fullLogV (v (ψ n)) (t + h_shift) x ≤ fullLogV (v (ψ n)) t x := by
              have hv0_pos : 0 < v₀ (ψ n) x := (hAssump (ψ n)).2.2.2.2.2.2.2.2.1 x
              have hu_nn : ∀ s ≥ 0, 0 ≤ u_ext (ψ n) s x := fun s hs ↦
                (hsol_hc (ψ n)).1.1.nonneg_u (hε (ψ n)).1
                  (fun z ↦ ((hAssump (ψ n)).2.2.2.2.2.1 z).1.le) s hs x
              have hu_ii :
                  IntervalIntegrable (fun s ↦ u_ext (ψ n) s x) volume 0 (t + h_shift) :=
                ((hsol_hc (ψ n)).1.1.continuousOn_u.comp
                  (continuous_id.prodMk continuous_const).continuousOn
                  (s := Icc 0 (t + h_shift)) fun s hs ↦ ⟨hs.1, mem_univ x⟩
                ).intervalIntegrable_of_Icc (by linarith)
              have hint_le : (∫ s in (0 : ℝ)..t, u_ext (ψ n) s x) ≤
                  ∫ s in (0 : ℝ)..(t + h_shift), u_ext (ψ n) s x :=
                intervalIntegral.integral_mono_interval (μ := volume)
                  (a := 0) (b := t) (c := 0) (d := t + h_shift)
                  le_rfl ht0 (by linarith)
                  (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ hu_nn s hs.1.le) hu_ii
              have hv_le : v (ψ n) (t + h_shift) x ≤ v (ψ n) t x := by
                rw [(hsol_hc (ψ n)).1.1.v_eq_mul_exp_neg_integral (by linarith) x,
                  (hsol_hc (ψ n)).1.1.v_eq_mul_exp_neg_integral ht0 x]
                exact mul_le_mul_of_nonneg_left
                  (Real.exp_le_exp.mpr (neg_le_neg hint_le)) hv0_pos.le
              rw [fullLogV_def, fullLogV_def]
              exact Real.log_le_log ((hsol_hc (ψ n)).1.1.v_pos (hAssump (ψ n)).2.2.2.2.2.2.2.2.1
                (t + h_shift) (by linarith) x) hv_le
            have ha1 := abs_le.mp (abs_sub_comm (fullLogV (v (ψ n)) (t + h_shift) x)
              (w_lim (t + h_shift) x) ▸ le_rfl :
              |w_lim (t + h_shift) x - fullLogV (v (ψ n)) (t + h_shift) x| ≤
              |fullLogV (v (ψ n)) (t + h_shift) x - w_lim (t + h_shift) x|)
            have ha2 := abs_le.mp (le_rfl : |fullLogV (v (ψ n)) t x - w_lim t x| ≤ _)
            exact max_le (by linarith) (add_nonneg (abs_nonneg _) (abs_nonneg _))
        rw [intervalIntegral.integral_add h_a_ii h_b_ii] at hm
        exact hm
      have h_lhs_t_ii : IntervalIntegrable
          (fun t ↦ ∫ x in (-R)..R, max (w_lim (t + h_shift) x - w_lim t x) 0) volume a b := by
        have hbox_ab : volume (Ioc a b ×ˢ Ioc (-R) R) < ⊤ := by
          rw [Measure.volume_eq_prod, Measure.prod_prod]
          exact ENNReal.mul_lt_top measure_Ioc_lt_top measure_Ioc_lt_top
        have h_int2 : IntegrableOn
            (fun p : ℝ × ℝ ↦ max (w_lim (p.1 + h_shift) p.2 - w_lim p.1 p.2) 0)
            (Ioc a b ×ˢ Ioc (-R) R) volume :=
          IntegrableOn.of_bound hbox_ab
            (((hw_meas.comp ((measurable_fst.add measurable_const).prodMk measurable_snd)).sub
              hw_meas).max measurable_const).aestronglyMeasurable
            (2 * M₁)
            (ae_of_all _ fun p ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
              dsimp only [M₁, B₀]
              exact max_le (by linarith [(hw_bd (p.1 + h_shift) p.2).2, (hw_bd p.1 p.2).1])
                (by positivity))
        have h_int2' : Integrable
            (fun p : ℝ × ℝ ↦ max (w_lim (p.1 + h_shift) p.2 - w_lim p.1 p.2) 0)
            ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc (-R) R))) := by
          rwa [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at h_int2
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
        exact (h_int2'.integral_prod_left).congr
          (ae_of_all _ fun t ↦ (intervalIntegral.integral_of_le (by linarith : -R ≤ R)).symm)
      have h_rhs_t_ii : IntervalIntegrable
          (fun t ↦ ∫ x in (-R)..R, |fullLogV (v (ψ n)) t x - w_lim t x|) volume 0 T_hi := by
        have hbox_0t : volume (Ioc 0 T_hi ×ˢ Ioc (-R) R) < ⊤ := by
          rw [Measure.volume_eq_prod, Measure.prod_prod]
          exact ENNReal.mul_lt_top measure_Ioc_lt_top measure_Ioc_lt_top
        have h_int2 : IntegrableOn
            (fun p : ℝ × ℝ ↦ |fullLogV (v (ψ n)) p.1 p.2 - w_lim p.1 p.2|)
            (Ioc 0 T_hi ×ˢ Ioc (-R) R) volume :=
          IntegrableOn.of_bound hbox_0t
            (((hwn_cont.aestronglyMeasurable
              (isCompact_Icc.prod isCompact_Icc).measurableSet).mono_measure
              (Measure.restrict_mono (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
                le_rfl)).sub hw_meas.aestronglyMeasurable).norm
            (2 * M₁ + 1)
            (ae_restrict_of_forall_mem (measurableSet_Ioc.prod measurableSet_Ioc) fun p hp ↦ by
              rw [Real.norm_eq_abs, abs_abs]
              have hwn_b := hwn_bd p.1 hp.1.1.le p.2
              have hw_b := abs_le.mpr (hw_bd p.1 p.2)
              dsimp only [M₁, B₀] at hwn_b ⊢
              linarith [abs_sub (fullLogV (v (ψ n)) p.1 p.2) (w_lim p.1 p.2)])
        have h_int2' : Integrable
            (fun p : ℝ × ℝ ↦ |fullLogV (v (ψ n)) p.1 p.2 - w_lim p.1 p.2|)
            ((volume.restrict (Ioc 0 T_hi)).prod (volume.restrict (Ioc (-R) R))) := by
          rwa [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at h_int2
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT_hi.le]
        exact (h_int2'.integral_prod_left).congr
          (ae_of_all _ fun t ↦ (intervalIntegral.integral_of_le (by linarith : -R ≤ R)).symm)
      have hsub_shift : uIcc a b ⊆ uIcc (0 - h_shift) (T_hi - h_shift) := by
        rw [uIcc_of_le hab, uIcc_of_le (by dsimp only [T_hi]; linarith)]
        exact Icc_subset_Icc (by linarith) (by dsimp only [T_hi]; linarith)
      have hsub_base : uIcc a b ⊆ uIcc 0 T_hi := by
        rw [uIcc_of_le hab, uIcc_of_le hT_hi.le]
        exact Icc_subset_Icc ha (by dsimp only [T_hi]; linarith)
      have hm_t := intervalIntegral.integral_mono_on (μ := volume) hab h_lhs_t_ii
        (((h_rhs_t_ii.comp_add_right h_shift).mono_set hsub_shift).add
          (h_rhs_t_ii.mono_set hsub_base)) hslice_t
      rw [intervalIntegral.integral_add
          ((h_rhs_t_ii.comp_add_right h_shift).mono_set hsub_shift)
          (h_rhs_t_ii.mono_set hsub_base),
        intervalIntegral.integral_comp_add_right
          (fun t ↦ ∫ x in (-R)..R, |fullLogV (v (ψ n)) t x - w_lim t x|) h_shift] at hm_t
      have hi1 := intervalIntegral.integral_mono_interval (μ := volume)
        (a := a + h_shift) (b := b + h_shift)
        (c := 0) (d := T_hi) (by linarith) (by linarith [hab]) (by dsimp only [T_hi]; linarith)
        (ae_of_all _ fun t ↦
          intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ abs_nonneg _)
        h_rhs_t_ii
      have hi2 := intervalIntegral.integral_mono_interval (μ := volume)
        (a := a) (b := b)
        (c := 0) (d := T_hi) ha hab (by dsimp only [T_hi]; linarith)
        (ae_of_all _ fun t ↦
          intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ abs_nonneg _)
        h_rhs_t_ii
      linarith
    have hlim_rhs : Tendsto (fun n : ℕ ↦
        (∫ t in (0 : ℝ)..T_hi, ∫ x in (-R)..R, |fullLogV (v (ψ n)) t x - w_lim t x|) +
        (∫ t in (0 : ℝ)..T_hi, ∫ x in (-R)..R, |fullLogV (v (ψ n)) t x - w_lim t x|))
        atTop (𝓝 0) := by
      simpa using (hw_L1_conv T_hi hT_hi R hR).add (hw_L1_conv T_hi hT_hi R hR)
    exact le_antisymm (ge_of_tendsto' hlim_rhs hle_seq) hnn
  -- Slice a.e. properties in x for jump characterization
  have hx_ae_all : ∀ᵐ x : ℝ,
      (∀ᵐ t : ℝ ∂(volume.restrict (Ioi 0)),
        entropyQTilde μ (w_lim t x) = entropyQTilde μ (Real.log (v₀_lim x)) ∧
        w_lim t x ≤ Real.log (v₀_lim x) ∧
        (w_lim t x = branchNegOf μ (Real.log (v₀_lim x)) ∨
         w_lim t x = Real.log (v₀_lim x))) ∧
      (∀ (qa qb qh : ℚ), 0 ≤ qa → qa < qb → 0 < qh →
        ∀ᵐ t : ℝ ∂(volume.restrict (Ioo (qa : ℝ) (qb : ℝ))),
          w_lim (t + (qh : ℝ)) x ≤ w_lim t x) := by
    have h1 : ∀ᵐ x : ℝ, ∀ᵐ t : ℝ ∂(volume.restrict (Ioi 0)),
        entropyQTilde μ (w_lim t x) = entropyQTilde μ (Real.log (v₀_lim x)) ∧
        w_lim t x ≤ Real.log (v₀_lim x) ∧
        (w_lim t x = branchNegOf μ (Real.log (v₀_lim x)) ∨
         w_lim t x = Real.log (v₀_lim x)) := by
      have hent_swap : ∀ᵐ q : ℝ × ℝ ∂(volume.prod (volume.restrict (Ioi (0 : ℝ)))),
          entropyQTilde μ (w_lim q.2 q.1) = entropyQTilde μ (Real.log (v₀_lim q.1)) ∧
          w_lim q.2 q.1 ≤ Real.log (v₀_lim q.1) ∧
          (w_lim q.2 q.1 = branchNegOf μ (Real.log (v₀_lim q.1)) ∨
           w_lim q.2 q.1 = Real.log (v₀_lim q.1)) := by
        rw [← Measure.prod_swap, ae_map_iff measurable_swap.aemeasurable]
        · have hprod_eq : (volume.restrict (Ioi (0 : ℝ))).prod volume =
              volume.restrict (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) := by
            rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
          rw [hprod_eq]
          exact hent_ae
        · have hm_eq : MeasurableSet {p : ℝ × ℝ |
              entropyQTilde μ (w_lim p.1 p.2) = entropyQTilde μ (Real.log (v₀_lim p.2))} :=
            measurableSet_eq_fun ((continuous_entropyQTilde μ).measurable.comp hw_meas)
              ((continuous_entropyQTilde μ).measurable.comp
                (Real.measurable_log.comp (hv₀_lim_meas.comp measurable_snd)))
          have hm_le : MeasurableSet {p : ℝ × ℝ | w_lim p.1 p.2 ≤ Real.log (v₀_lim p.2)} :=
            measurableSet_le hw_meas
              (Real.measurable_log.comp (hv₀_lim_meas.comp measurable_snd))
          have hm_or : MeasurableSet {p : ℝ × ℝ |
              w_lim p.1 p.2 = branchNegOf μ (Real.log (v₀_lim p.2)) ∨
              w_lim p.1 p.2 = Real.log (v₀_lim p.2)} :=
            (measurableSet_eq_fun hw_meas ((measurable_branchNegOf μ).comp
              (Real.measurable_log.comp (hv₀_lim_meas.comp measurable_snd)))).union
              (measurableSet_eq_fun hw_meas
                (Real.measurable_log.comp (hv₀_lim_meas.comp measurable_snd)))
          exact measurable_swap (hm_eq.inter (hm_le.inter hm_or))
      exact Measure.ae_ae_of_ae_prod hent_swap
    have h2 : ∀ᵐ x : ℝ, ∀ (qa qb qh : ℚ), 0 ≤ qa → qa < qb → 0 < qh →
        ∀ᵐ t : ℝ ∂(volume.restrict (Ioo (qa : ℝ) (qb : ℝ))),
          w_lim (t + (qh : ℝ)) x ≤ w_lim t x := by
      rw [ae_all_iff]; intro qa
      rw [ae_all_iff]; intro qb
      rw [ae_all_iff]; intro qh
      by_cases hcond : 0 ≤ qa ∧ qa < qb ∧ 0 < qh
      · obtain ⟨hqa, hqab, hqh⟩ := hcond
        have hk_ae : ∀ k : ℕ,
            ∀ᵐ x : ℝ ∂(volume.restrict (Ioc (-((k : ℝ) + 1)) ((k : ℝ) + 1))),
              ∀ᵐ t : ℝ ∂(volume.restrict (Ioo (qa : ℝ) (qb : ℝ))),
                w_lim (t + (qh : ℝ)) x ≤ w_lim t x := by
          intro k
          let R : ℝ := (k : ℝ) + 1
          have hR : 0 < R := by dsimp only [R]; positivity
          have hint_box := hw_mono_int (qa : ℝ) (qb : ℝ) (qh : ℝ) R
            (by exact_mod_cast hqa) (by exact_mod_cast hqab.le)
            (by exact_mod_cast hqh.le) hR
          have hbox_q : volume (Ioc (qa : ℝ) (qb : ℝ) ×ˢ Ioc (-R) R) < ⊤ := by
            rw [Measure.volume_eq_prod, Measure.prod_prod]
            exact ENNReal.mul_lt_top measure_Ioc_lt_top measure_Ioc_lt_top
          have h_int2 : Integrable
              (fun p : ℝ × ℝ ↦ max (w_lim (p.1 + (qh : ℝ)) p.2 - w_lim p.1 p.2) 0)
              ((volume.restrict (Ioc (qa : ℝ) (qb : ℝ))).prod
                (volume.restrict (Ioc (-R) R))) := by
            have hprod_eq : (volume.restrict (Ioc (qa : ℝ) (qb : ℝ))).prod
                (volume.restrict (Ioc (-R) R)) =
                volume.restrict (Ioc (qa : ℝ) (qb : ℝ) ×ˢ Ioc (-R) R) := by
              rw [Measure.volume_eq_prod, Measure.prod_restrict]
            rw [hprod_eq]
            exact IntegrableOn.of_bound hbox_q
              (((hw_meas.comp ((measurable_fst.add measurable_const).prodMk measurable_snd)).sub
                hw_meas).max measurable_const).aestronglyMeasurable
              (2 * M₁)
              (ae_of_all _ fun p ↦ by
                rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
                dsimp only [M₁, B₀]
                exact max_le (by linarith [(hw_bd (p.1 + (qh : ℝ)) p.2).2, (hw_bd p.1 p.2).1])
                  (by positivity))
          have hprod_zero : (∫ p : ℝ × ℝ,
              max (w_lim (p.1 + (qh : ℝ)) p.2 - w_lim p.1 p.2) 0
              ∂((volume.restrict (Ioc (qa : ℝ) (qb : ℝ))).prod
                (volume.restrict (Ioc (-R) R)))) = 0 := by
            rw [MeasureTheory.integral_prod _ h_int2,
              ← intervalIntegral.integral_of_le (by exact_mod_cast hqab.le)]
            simpa only [intervalIntegral.integral_of_le (by linarith : -R ≤ R)] using hint_box
          have hae_prod := (integral_eq_zero_iff_of_nonneg_ae
            (Eventually.of_forall fun _ ↦ le_max_right _ _) h_int2).mp hprod_zero
          have hae_swap : ∀ᵐ q : ℝ × ℝ ∂((volume.restrict (Ioc (-R) R)).prod
              (volume.restrict (Ioc (qa : ℝ) (qb : ℝ)))),
              max (w_lim (q.2 + (qh : ℝ)) q.1 - w_lim q.2 q.1) 0 = 0 := by
            rw [← Measure.prod_swap, ae_map_iff measurable_swap.aemeasurable]
            · exact hae_prod
            · exact measurable_swap (measurableSet_eq_fun
                (((hw_meas.comp ((measurable_fst.add measurable_const).prodMk
                  measurable_snd)).sub hw_meas).max measurable_const) measurable_const)
          have hae_slice := Measure.ae_ae_of_ae_prod hae_swap
          filter_upwards [hae_slice] with x hx_t
          refine ae_mono (Measure.restrict_mono Ioo_subset_Ioc_self le_rfl) ?_
          filter_upwards [hx_t] with t ht
          have hmax0 : max (w_lim (t + (qh : ℝ)) x - w_lim t x) 0 ≤ 0 := le_of_eq ht
          linarith [le_max_left (w_lim (t + (qh : ℝ)) x - w_lim t x) 0]
        have hunion_univ : (⋃ k : ℕ, Ioc (-((k : ℝ) + 1)) ((k : ℝ) + 1)) = univ := by
          ext x
          simp only [mem_iUnion, mem_Ioc, mem_univ, iff_true]
          obtain ⟨k, hk⟩ := exists_nat_gt |x|
          exact ⟨k, by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
        have hall_k : ∀ᵐ x : ℝ ∂(volume.restrict (⋃ k : ℕ, Ioc (-((k : ℝ) + 1)) ((k : ℝ) + 1))),
            ∀ᵐ t : ℝ ∂(volume.restrict (Ioo (qa : ℝ) (qb : ℝ))),
              w_lim (t + (qh : ℝ)) x ≤ w_lim t x := by
          rw [ae_iff, Measure.restrict_apply' (MeasurableSet.iUnion fun _ ↦ measurableSet_Ioc)]
          have hsub_eq : ({x : ℝ | ¬∀ᵐ t : ℝ ∂(volume.restrict (Ioo (qa : ℝ) (qb : ℝ))),
              w_lim (t + (qh : ℝ)) x ≤ w_lim t x} ∩
              (⋃ k : ℕ, Ioc (-((k : ℝ) + 1)) ((k : ℝ) + 1))) =
              ⋃ k : ℕ, ({x : ℝ | ¬∀ᵐ t : ℝ ∂(volume.restrict (Ioo (qa : ℝ) (qb : ℝ))),
                w_lim (t + (qh : ℝ)) x ≤ w_lim t x} ∩
                Ioc (-((k : ℝ) + 1)) ((k : ℝ) + 1)) := by
            ext x
            simp only [mem_inter_iff, mem_iUnion]
            exact ⟨fun ⟨hx, k, hk⟩ ↦ ⟨k, hx, hk⟩, fun ⟨k, hx, hk⟩ ↦ ⟨hx, k, hk⟩⟩
          rw [hsub_eq]
          exact measure_iUnion_null fun k ↦ by
            have hk' := hk_ae k
            rwa [ae_iff, Measure.restrict_apply' measurableSet_Ioc] at hk'
        rw [hunion_univ, Measure.restrict_univ] at hall_k
        filter_upwards [hall_k] with x hx _ _ _
        exact hx
      · exact Eventually.of_forall fun _ hqa hqab hqh ↦ absurd ⟨hqa, hqab, hqh⟩ hcond
    filter_upwards [h1, h2] with x hx1 hx2
    exact ⟨hx1, hx2⟩
  have hregime_le : ∀ᵐ x : ℝ, v₀_lim x ≤ μ →
      ∀ᵐ t : ℝ ∂(volume.restrict (Ioi 0)),
        w_lim t x = Real.log (v₀_lim x) ∧ v_lim t x = v₀_lim x := by
    filter_upwards [hx_ae_all] with x hx hv_le
    have hv0_pos : 0 < v₀_lim x := (Real.exp_pos (-C₀)).trans_le (hv₀_lim_bd x).1
    have hlog_le : Real.log (v₀_lim x) ≤ Real.log μ := Real.log_le_log hv0_pos hv_le
    filter_upwards [hx.1] with t ht
    have hw_eq : w_lim t x = Real.log (v₀_lim x) :=
      (strictAntiOn_entropyQTilde hμ).injOn (ht.2.1.trans hlog_le) hlog_le ht.1
    exact ⟨hw_eq, by rw [hv_eq_exp, hw_eq, Real.exp_log hv0_pos]⟩
  have hregime_gt : ∀ᵐ x : ℝ, μ < v₀_lim x →
      (∀ t : ℝ, 0 < t → ENNReal.ofReal t < τ x →
        ∀ᵐ s : ℝ ∂(volume.restrict (Ioo 0 t)),
          w_lim s x = Real.log (v₀_lim x) ∧ v_lim s x = v₀_lim x) ∧
      (∀ t : ℝ, τ x < ENNReal.ofReal t →
        ∀ᵐ s : ℝ ∂(volume.restrict (Ioo (τ x).toReal t)),
          w_lim s x = branchNegOf μ (Real.log (v₀_lim x)) ∧
          v_lim s x = vBranchNegOf μ (v₀_lim x)) := by
    filter_upwards [hx_ae_all] with x hx hv_gt
    have hv0_pos : 0 < v₀_lim x := hμ.trans hv_gt
    have hlog_gt : Real.log μ < Real.log (v₀_lim x) := Real.log_lt_log hμ hv_gt
    have hbn_lt : branchNegOf μ (Real.log (v₀_lim x)) < Real.log μ :=
      branchNegOf_lt_log_of_ne hμ hlog_gt.ne'
    let Δ : ℝ := Real.log (v₀_lim x) - branchNegOf μ (Real.log (v₀_lim x))
    have hΔ_pos : 0 < Δ := by dsimp only [Δ]; linarith
    let g : ℝ → ℝ := fun s ↦ Δ⁻¹ * (Real.log (v₀_lim x) - w_lim s x)
    have hg_meas : Measurable g :=
      measurable_const.mul
        (measurable_const.sub (hw_meas.comp (measurable_id.prodMk measurable_const)))
    have hg_bin : ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))), g s = 0 ∨ g s = 1 := by
      filter_upwards [hx.1] with s hs
      rcases hs.2.2 with hbn | hself
      · right; dsimp only [g, Δ]; rw [hbn, inv_mul_cancel₀ hΔ_pos.ne']
      · left; dsimp only [g]; rw [hself, sub_self, mul_zero]
    have hg_mono : ∀ (qa qb qh : ℚ), 0 ≤ qa → qa < qb → 0 < qh →
        ∫ s in (qa : ℝ)..(qb : ℝ), g s ≤
          ∫ s in ((qa : ℝ) + (qh : ℝ))..((qb : ℝ) + (qh : ℝ)), g s := by
      intro qa qb qh hqa hqab hqh
      rw [← intervalIntegral.integral_comp_add_right g (qh : ℝ)]
      have hqab_r : (qa : ℝ) ≤ (qb : ℝ) := by exact_mod_cast hqab.le
      have hi1 : IntervalIntegrable g volume (qa : ℝ) (qb : ℝ) :=
        (IntegrableOn.of_bound measure_Icc_lt_top
          hg_meas.aestronglyMeasurable (Δ⁻¹ * (|Real.log (v₀_lim x)| + M₁))
          (ae_of_all _ fun s ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hΔ_pos)]
            dsimp only [M₁, B₀]
            exact mul_le_mul_of_nonneg_left
              (by linarith [abs_sub (Real.log (v₀_lim x)) (w_lim s x), abs_le.mpr (hw_bd s x)])
              (inv_nonneg.mpr hΔ_pos.le))).intervalIntegrable
      have hi2 : IntervalIntegrable (fun s ↦ g (s + (qh : ℝ))) volume (qa : ℝ) (qb : ℝ) := by
        have hi_shift : IntervalIntegrable g volume ((qa : ℝ) + (qh : ℝ)) ((qb : ℝ) + (qh : ℝ)) :=
          (IntegrableOn.of_bound measure_Icc_lt_top
            hg_meas.aestronglyMeasurable (Δ⁻¹ * (|Real.log (v₀_lim x)| + M₁))
            (ae_of_all _ fun s ↦ by
              rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hΔ_pos)]
              dsimp only [M₁, B₀]
              exact mul_le_mul_of_nonneg_left
                (by linarith [abs_sub (Real.log (v₀_lim x)) (w_lim s x), abs_le.mpr (hw_bd s x)])
                (inv_nonneg.mpr hΔ_pos.le))).intervalIntegrable
        simpa only [add_sub_cancel_right] using hi_shift.comp_add_right (qh : ℝ)
      rw [intervalIntegral.integral_of_le hqab_r, intervalIntegral.integral_of_le hqab_r]
      refine setIntegral_mono_ae_restrict hi1.1 hi2.1 ?_
      have hae_ioo := hx.2 qa qb qh hqa hqab hqh
      have hioo_eq : volume.restrict (Ioo (qa : ℝ) (qb : ℝ)) =
          volume.restrict (Ioc (qa : ℝ) (qb : ℝ)) := Measure.restrict_congr_set Ioo_ae_eq_Ioc
      rw [hioo_eq] at hae_ioo
      filter_upwards [hae_ioo] with s hs
      dsimp only [g]
      exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hΔ_pos.le)
    have hτ_eq : sSup { z : ℝ≥0∞ | ∃ t : ℝ, 0 < t ∧ z = ENNReal.ofReal t ∧
        ∫ s in (0 : ℝ)..t, g s = 0 } = τ x := by
      dsimp only [τ]
      rw [fullLimitJumpTime_def]
      congr 1; ext z
      simp only [mem_ofPred_eq]
      refine ⟨?_, ?_⟩
      · rintro ⟨t, ht, rfl, hgt0⟩
        refine ⟨t, ht, rfl, ?_⟩
        have heq_int : ∫ s in (0 : ℝ)..t, |Real.log (v₀_lim x) - w_lim s x| =
            Δ * ∫ s in (0 : ℝ)..t, g s := by
          dsimp only [g]
          rw [intervalIntegral.integral_const_mul, ← mul_assoc, mul_inv_cancel₀ hΔ_pos.ne', one_mul,
            intervalIntegral.integral_of_le ht.le, intervalIntegral.integral_of_le ht.le]
          refine setIntegral_congr_ae measurableSet_Ioc ?_
          have hae_t : ∀ᵐ s ∂(volume.restrict (Ioc 0 t)), w_lim s x ≤ Real.log (v₀_lim x) :=
            ae_mono (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)
              (hx.1.mono fun _ hs ↦ hs.2.1)
          exact ((ae_restrict_iff' measurableSet_Ioc).mp hae_t).mono fun s hs hmem ↦
            abs_of_nonneg (sub_nonneg.mpr (hs hmem))
        rw [heq_int, hgt0, mul_zero]
      · rintro ⟨t, ht, rfl, hwt0⟩
        refine ⟨t, ht, rfl, ?_⟩
        have heq_int : ∫ s in (0 : ℝ)..t, g s =
            Δ⁻¹ * ∫ s in (0 : ℝ)..t, |Real.log (v₀_lim x) - w_lim s x| := by
          dsimp only [g]
          rw [intervalIntegral.integral_const_mul,
            intervalIntegral.integral_of_le ht.le, intervalIntegral.integral_of_le ht.le]
          congr 1
          refine setIntegral_congr_ae measurableSet_Ioc ?_
          have hae_t : ∀ᵐ s ∂(volume.restrict (Ioc 0 t)), w_lim s x ≤ Real.log (v₀_lim x) :=
            ae_mono (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)
              (hx.1.mono fun _ hs ↦ hs.2.1)
          exact ((ae_restrict_iff' measurableSet_Ioc).mp hae_t).mono fun s hs hmem ↦
            (abs_of_nonneg (sub_nonneg.mpr (hs hmem))).symm
        rw [heq_int, hwt0, mul_zero]
    obtain ⟨hj_before, hj_after⟩ := exists_jumpTime_of_shift_mono_integral hg_meas hg_bin hg_mono
    rw [hτ_eq] at hj_before hj_after
    refine ⟨fun t ht hlt ↦ ?_, fun t hlt ↦ ?_⟩
    · filter_upwards [hj_before t ht hlt] with s hs0
      dsimp only [g] at hs0
      have hdiff0 : Real.log (v₀_lim x) - w_lim s x = 0 :=
        (mul_eq_zero.mp hs0).resolve_left (inv_ne_zero hΔ_pos.ne')
      have hw_eq : w_lim s x = Real.log (v₀_lim x) := by linarith
      exact ⟨hw_eq, by rw [hv_eq_exp, hw_eq, Real.exp_log hv0_pos]⟩
    · filter_upwards [hj_after t hlt] with s hs1
      dsimp only [g] at hs1
      have hdiff1 : Real.log (v₀_lim x) - w_lim s x = Δ := by
        have hmul := congr_arg (fun z ↦ Δ * z) hs1
        rwa [← mul_assoc, mul_inv_cancel₀ hΔ_pos.ne', one_mul, mul_one] at hmul
      have hw_eq : w_lim s x = branchNegOf μ (Real.log (v₀_lim x)) := by linarith
      exact ⟨hw_eq, by rw [hv_eq_exp, hw_eq, vBranchNegOf_def]⟩
  -- Step 6: Distributional conservation laws and Dirac representation
  have hdist_laws_ext := distributional_laws_of_limit hμ hC₀ hM₁_nn hε_ψ hε0_ψ
    (fun n ↦ (hsol_hc (ψ n)).1) (fun n ↦ hAssump (ψ n))
    hw_meas hw_bd hv_eq_exp hw_L1_conv hv_L1_conv hν_lim3_ext hregime_le hregime_gt
  -- Step 7: Support localization ν({0 < t ∧ φ_lim < 0}) = 0
  have hnu_loc := nu_null_of_phiLim_neg hε_ψ hε0_ψ
    (fun n ↦ hAssump (ψ n)) (fun n ↦ (hsol_hc (ψ n)).1) hφ_cont
    (fun T R hT hR ↦ hφ_unif_ext T hT R hR) hν_bf hν_lim3_ext
  have hφ_lip' : ∀ t ≥ 0, ∀ x y, |φ_lim t x - φ_lim t y| ≤ L_φ * |x - y| := by
    dsimp only [L_φ, C₁]
    exact fun t ht x y ↦ hφ_lip t ht y x
  refine ⟨ψ, φ_lim, w_lim, v_lim, ν, hψ_mono, hφ_cont, hφ_growth, hφ_lip', hφ_unif,
    hw_meas, hv_meas, hw_bd, hv_eq_exp, hwv_conv, hν_bf, hν_supp0, hν_lim3,
    hent_ae.mono fun _ h ↦ ⟨h.1, h.2.2⟩, hτ_meas, hregime_le, hregime_gt, ?_, hnu_loc⟩
  intro χ hχ_cd hχ_supp hχ_sub
  obtain ⟨hl1, hl2, hl3, hl4⟩ := hdist_laws_ext χ hχ_cd hχ_supp hχ_sub
  refine ⟨hl1, ?_, hl3, hl4⟩
  have hint_eq : ∀ n,
      (∫ p : ℝ × ℝ, u_ext (ψ n) p.1 p.2 * v (ψ n) p.1 p.2 * χ p.1 p.2) =
      ∫ p : ℝ × ℝ, u (ψ n) p.1 p.2 * v (ψ n) p.1 p.2 * χ p.1 p.2 := fun n ↦ by
    congr 1; ext p
    by_cases hp : 0 ≤ p.1
    · simp only [u_ext, smoothPastExtend_eq_of_nonneg hp]
    · have hχ0 : χ p.1 p.2 = 0 :=
        show Function.uncurry χ p = 0 from
          image_eq_zero_of_notMem_tsupport fun hm ↦ hp (hχ_sub hm).1.le
      simp [hχ0]
  simpa only [hint_eq] using hl2

/-- **Unconditional singular limit theorem for the full reaction-diffusion system
(`arXiv:2209.00100`, Theorem 2 `\label{th:diff}` and Section 3)**:
given initial data $(u^0_{\varepsilon_n}, v^0_{\varepsilon_n})$ with $\varepsilon_n \to 0^+$
satisfying `\eqref{assumption2}`--`\eqref{assumption1}`, constructs
the unique global classical solutions $(u_n, v_n)$ (`IsDiffSol`) and extracts a subsequence
$\varepsilon_{\psi(n)} \to 0^+$ satisfying all singular limit conclusions of Theorem 2:
locally uniform convergence of $\varphi_{\varepsilon}$, strong $L^p_{\mathrm{loc}}$ convergence of
$(w_\varepsilon, v_\varepsilon)$, local weak* convergence $u_\varepsilon \rightharpoonup \nu$,
entropy conservation, jump-time characterization (Theorem 2 (i)), distributional conservation
laws and Dirac representation (Theorem 2 (ii)), and support localization. -/
theorem fullSystem_asymptotic_limit {μ C₀ : ℝ}
    {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n ∧ ε n ≤ 1) (hε0 : Tendsto ε atTop (𝓝 0))
    {u₀ v₀ : ℕ → ℝ → ℝ}
    (hAssump : ∀ n, IsFullInitAssump (ε n) μ C₀ (u₀ n) (v₀ n))
    {v₀_lim : ℝ → ℝ} (hv₀_lim_meas : Measurable v₀_lim)
    (hv₀_lim_bd : ∀ x, Real.exp (-C₀) ≤ v₀_lim x ∧ v₀_lim x ≤ Real.exp C₀)
    (hv₀_lim_conv : ∀ R > 0, Tendsto (fun n ↦ ∫ x in (-R)..R, |v₀ n x - v₀_lim x|) atTop (𝓝 0)) :
    let B₀ : ℝ := Real.exp C₀ + μ * C₀ + 2 * C₀
    let M₁ : ℝ := max C₀ ((B₀ + 1) / μ)
    let C₁ : ℝ := C₀ + C₀ ^ 2 + Real.exp C₀
    let L_φ : ℝ := Real.sqrt (C₁ + μ)
    ∃ (u v : ℕ → ℝ → ℝ → ℝ) (ψ : ℕ → ℕ) (φ_lim w_lim v_lim : ℝ → ℝ → ℝ) (ν : Measure (ℝ × ℝ)),
      let τ : ℝ → ℝ≥0∞ := fullLimitJumpTime v₀_lim w_lim
      (∀ n, IsDiffSol (ε n) μ (u₀ n) (v₀ n) (u n) (v n)) ∧
      (∀ n u' v', IsDiffSol (ε n) μ (u₀ n) (v₀ n) u' v' →
        ∀ t ≥ 0, ∀ x, u' t x = u n t x ∧ v' t x = v n t x) ∧
      StrictMono ψ ∧ ContinuousOn (Function.uncurry φ_lim) (Ici 0 ×ˢ univ) ∧
      (∀ t ≥ 0, ∀ x,
        -(μ + C₀) * t - C₀ * Real.sqrt (1 + x ^ 2) - C₀ ≤ φ_lim t x ∧ φ_lim t x ≤ 0) ∧
      (∀ t ≥ 0, ∀ x y, |φ_lim t x - φ_lim t y| ≤ L_φ * |x - y|) ∧
      (∀ T > 0, ∀ R > 0,
        TendstoUniformlyOn (fun n ↦ Function.uncurry (fullHopfCole (ε (ψ n)) (u (ψ n))))
          (Function.uncurry φ_lim) atTop (Icc 0 T ×ˢ Icc (-R) R)) ∧
      Measurable (Function.uncurry w_lim) ∧ Measurable (Function.uncurry v_lim) ∧
      (∀ t x, -M₁ ≤ w_lim t x ∧ w_lim t x ≤ M₁) ∧
      (∀ t x, v_lim t x = Real.exp (w_lim t x)) ∧
      (∀ T > 0, ∀ R > 0, ∀ p : ℝ, 1 ≤ p →
        Tendsto (fun n ↦ ∫ t in (0 : ℝ)..T, ∫ x in (-R)..R,
          |fullLogV (v (ψ n)) t x - w_lim t x| ^ p) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ ∫ t in (0 : ℝ)..T, ∫ x in (-R)..R,
          |v (ψ n) t x - v_lim t x| ^ p) atTop (𝓝 0)) ∧
      IsBoundedlyFinite ν ∧ ν {p : ℝ × ℝ | p.1 < 0} = 0 ∧
      TendstoLocalWeak (fun n ↦ spaceTimeDensityMeasure (u (ψ n))) ν ∧
      (∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))),
        entropyQTilde μ (w_lim p.1 p.2) = entropyQTilde μ (Real.log (v₀_lim p.2)) ∧
        (w_lim p.1 p.2 = branchNegOf μ (Real.log (v₀_lim p.2)) ∨
         w_lim p.1 p.2 = Real.log (v₀_lim p.2))) ∧
      Measurable τ ∧
      (∀ᵐ x : ℝ, v₀_lim x ≤ μ →
        ∀ᵐ t : ℝ ∂(volume.restrict (Ioi 0)),
          w_lim t x = Real.log (v₀_lim x) ∧ v_lim t x = v₀_lim x) ∧
      (∀ᵐ x : ℝ, μ < v₀_lim x →
        (∀ t : ℝ, 0 < t → ENNReal.ofReal t < τ x →
          ∀ᵐ s : ℝ ∂(volume.restrict (Ioo 0 t)),
            w_lim s x = Real.log (v₀_lim x) ∧ v_lim s x = v₀_lim x) ∧
        (∀ t : ℝ, τ x < ENNReal.ofReal t →
          ∀ᵐ s : ℝ ∂(volume.restrict (Ioo (τ x).toReal t)),
            w_lim s x = branchNegOf μ (Real.log (v₀_lim x)) ∧
            v_lim s x = vBranchNegOf μ (v₀_lim x))) ∧
      (∀ (χ : ℝ → ℝ → ℝ), ContDiff ℝ 2 (Function.uncurry χ) →
        HasCompactSupport (Function.uncurry χ) →
        tsupport (Function.uncurry χ) ⊆ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) →
        (-(∫ p : ℝ × ℝ, w_lim p.1 p.2 * deriv (fun s ↦ χ s p.2) p.1) =
          -(∫ p : ℝ × ℝ, Function.uncurry χ p ∂ν)) ∧
        Tendsto (fun n ↦ ∫ p : ℝ × ℝ, u (ψ n) p.1 p.2 * v (ψ n) p.1 p.2 * χ p.1 p.2)
          atTop (𝓝 (μ * ∫ p : ℝ × ℝ, Function.uncurry χ p ∂ν)) ∧
        (-(∫ p : ℝ × ℝ, v_lim p.1 p.2 * deriv (fun s ↦ χ s p.2) p.1) =
          -(μ * ∫ p : ℝ × ℝ, Function.uncurry χ p ∂ν)) ∧
        (∀ R > 0, tsupport (Function.uncurry χ) ⊆ Ioi (0 : ℝ) ×ˢ Ioo (-R) R →
          ∫ p : ℝ × ℝ, Function.uncurry χ p ∂ν =
            ∫ x in (-R)..R,
              {x : ℝ | μ < v₀_lim x ∧ τ x < ⊤}.indicator
                (fun x ↦ (Real.log (v₀_lim x) - Real.log (vBranchNegOf μ (v₀_lim x))) *
                  χ (τ x).toReal x) x)) ∧
      ν {p : ℝ × ℝ | 0 < p.1 ∧ φ_lim p.1 p.2 < 0} = 0 := by
  intro B₀ M₁ C₁ L_φ
  choose u v hcl using fun n ↦ exists_isClassicalFullSol (hAssump n)
  have hsol : ∀ n, IsDiffSol (ε n) μ (u₀ n) (v₀ n) (u n) (v n) := fun n ↦ (hcl n).1
  have huniq : ∀ n u' v', IsDiffSol (ε n) μ (u₀ n) (v₀ n) u' v' →
      ∀ t ≥ 0, ∀ x, u' t x = u n t x ∧ v' t x = v n t x :=
    fun n _ _ h' ↦ eq_of_isDiffSol (hAssump n).1 h' (hsol n)
  obtain ⟨ψ, φ_lim, w_lim, v_lim, ν, hlim⟩ :=
    fullSystem_asymptotic_limit_of_isDiffSol hε hε0 hsol hAssump
      hv₀_lim_meas hv₀_lim_bd hv₀_lim_conv
  exact ⟨u, v, ψ, φ_lim, w_lim, v_lim, ν, hsol, huniq, hlim⟩

/-- **Concrete convergence witness for Theorem 2 (`fullSystemLimitWitness_converges`)**:
instantiates `fullSystem_asymptotic_limit` on the explicit smooth $L^1(\mathbb{R})$ crossing
family `exists_fullSystemLimitWitness` ($\mu = 2$, $C_0 = 8$, $\varepsilon_n = 1/(n+1)$,
$v^0_{\mathrm{lim}}(x) = 2 + x / \sqrt{1 + x^2}$) where both the inactive regime $x < 0$ and
the active jump regime $x > 0$ have positive measure. -/
theorem fullSystemLimitWitness_converges :
    let B₀ : ℝ := Real.exp 8 + 32
    let M₁ : ℝ := max 8 ((B₀ + 1) / 2)
    let C₁ : ℝ := Real.exp 8 + 72
    let L_φ : ℝ := Real.sqrt (C₁ + 2)
    ∃ (u v : ℕ → ℝ → ℝ → ℝ) (ψ : ℕ → ℕ) (φ_lim w_lim v_lim : ℝ → ℝ → ℝ) (ν : Measure (ℝ × ℝ)),
      let τ : ℝ → ℝ≥0∞ := fullLimitJumpTime limitWitnessV0Lim w_lim
      (∀ n, IsDiffSol (limitWitnessEps n) 2 (limitWitnessU0 n) (limitWitnessV0 n) (u n) (v n)) ∧
      (∀ n u' v', IsDiffSol (limitWitnessEps n) 2 (limitWitnessU0 n) (limitWitnessV0 n) u' v' →
        ∀ t ≥ 0, ∀ x, u' t x = u n t x ∧ v' t x = v n t x) ∧
      StrictMono ψ ∧ ContinuousOn (Function.uncurry φ_lim) (Ici 0 ×ˢ univ) ∧
      (∀ t ≥ 0, ∀ x, -10 * t - 8 * Real.sqrt (1 + x ^ 2) - 8 ≤ φ_lim t x ∧ φ_lim t x ≤ 0) ∧
      (∀ t ≥ 0, ∀ x y, |φ_lim t x - φ_lim t y| ≤ L_φ * |x - y|) ∧
      (∀ T > 0, ∀ R > 0, TendstoUniformlyOn
        (fun n ↦ Function.uncurry (fullHopfCole (limitWitnessEps (ψ n)) (u (ψ n))))
        (Function.uncurry φ_lim) atTop (Icc 0 T ×ˢ Icc (-R) R)) ∧
      Measurable (Function.uncurry w_lim) ∧ Measurable (Function.uncurry v_lim) ∧
      (∀ t x, -M₁ ≤ w_lim t x ∧ w_lim t x ≤ M₁) ∧ (∀ t x, v_lim t x = Real.exp (w_lim t x)) ∧
      (∀ T > 0, ∀ R > 0, ∀ p : ℝ, 1 ≤ p →
        Tendsto (fun n ↦ ∫ t in (0 : ℝ)..T, ∫ x in (-R)..R,
            |fullLogV (v (ψ n)) t x - w_lim t x| ^ p) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ ∫ t in (0 : ℝ)..T, ∫ x in (-R)..R,
            |v (ψ n) t x - v_lim t x| ^ p) atTop (𝓝 0)) ∧
      IsBoundedlyFinite ν ∧ ν {p : ℝ × ℝ | p.1 < 0} = 0 ∧
      TendstoLocalWeak (fun n ↦ spaceTimeDensityMeasure (u (ψ n))) ν ∧
      (∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))),
        entropyQTilde 2 (w_lim p.1 p.2) = entropyQTilde 2 (Real.log (limitWitnessV0Lim p.2)) ∧
        (w_lim p.1 p.2 = branchNegOf 2 (Real.log (limitWitnessV0Lim p.2)) ∨
         w_lim p.1 p.2 = Real.log (limitWitnessV0Lim p.2))) ∧ Measurable τ ∧
      (∀ᵐ x : ℝ, limitWitnessV0Lim x ≤ 2 → ∀ᵐ t : ℝ ∂(volume.restrict (Ioi 0)),
        w_lim t x = Real.log (limitWitnessV0Lim x) ∧ v_lim t x = limitWitnessV0Lim x) ∧
      (∀ᵐ x : ℝ, 2 < limitWitnessV0Lim x →
        (∀ t : ℝ, 0 < t → ENNReal.ofReal t < τ x → ∀ᵐ s : ℝ ∂(volume.restrict (Ioo 0 t)),
          w_lim s x = Real.log (limitWitnessV0Lim x) ∧ v_lim s x = limitWitnessV0Lim x) ∧
        (∀ t : ℝ, τ x < ENNReal.ofReal t →
          ∀ᵐ s : ℝ ∂(volume.restrict (Ioo (τ x).toReal t)),
            w_lim s x = branchNegOf 2 (Real.log (limitWitnessV0Lim x)) ∧
            v_lim s x = vBranchNegOf 2 (limitWitnessV0Lim x))) ∧
      (∀ (χ : ℝ → ℝ → ℝ), ContDiff ℝ 2 (Function.uncurry χ) →
        HasCompactSupport (Function.uncurry χ) → tsupport (Function.uncurry χ) ⊆ Ioi 0 ×ˢ univ →
        (-(∫ p : ℝ × ℝ, w_lim p.1 p.2 * deriv (fun s ↦ χ s p.2) p.1) =
          -(∫ p : ℝ × ℝ, Function.uncurry χ p ∂ν)) ∧
        Tendsto (fun n ↦ ∫ p : ℝ × ℝ, u (ψ n) p.1 p.2 * v (ψ n) p.1 p.2 * χ p.1 p.2)
          atTop (𝓝 (2 * ∫ p : ℝ × ℝ, Function.uncurry χ p ∂ν)) ∧
        (-(∫ p : ℝ × ℝ, v_lim p.1 p.2 * deriv (fun s ↦ χ s p.2) p.1) =
          -(2 * ∫ p : ℝ × ℝ, Function.uncurry χ p ∂ν)) ∧
        (∀ R > 0, tsupport (Function.uncurry χ) ⊆ Ioi (0 : ℝ) ×ˢ Ioo (-R) R →
          ∫ p : ℝ × ℝ, Function.uncurry χ p ∂ν = ∫ x in (-R)..R,
            {x : ℝ | 2 < limitWitnessV0Lim x ∧ τ x < ⊤}.indicator
              (fun x ↦ (Real.log (limitWitnessV0Lim x) -
                Real.log (vBranchNegOf 2 (limitWitnessV0Lim x))) * χ (τ x).toReal x) x)) ∧
      ν {p : ℝ × ℝ | 0 < p.1 ∧ φ_lim p.1 p.2 < 0} = 0 ∧
      (∀ x < 0, limitWitnessV0Lim x < 2) ∧ (∀ x > 0, 2 < limitWitnessV0Lim x) := by
  intro B₀ M₁ C₁ L_φ
  obtain ⟨hε, hε0, hAssump, hv₀m, hv₀bd, hv₀c, hlt, hgt, _⟩ := exists_fullSystemLimitWitness
  obtain ⟨u, v, ψ, φ_lim, w_lim, v_lim, ν, hsol, huniq, h1, h2, h3, h4, h5, h6, h7, h8, h9,
    h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ :=
    fullSystem_asymptotic_limit hε hε0 hAssump hv₀m hv₀bd hv₀c
  have hM₁_eq : max (8 : ℝ) ((Real.exp 8 + 2 * 8 + 2 * 8 + 1) / 2) = M₁ := by
    dsimp only [M₁, B₀]; ring_nf
  have hL_eq : Real.sqrt (8 + 8 ^ 2 + Real.exp 8 + 2) = L_φ := by
    dsimp only [L_φ, C₁]; ring_nf
  exact ⟨u, v, ψ, φ_lim, w_lim, v_lim, ν, hsol, huniq, h1, h2,
    fun t ht x ↦ by simpa [show -(2 + 8 : ℝ) = -10 by norm_num] using h3 t ht x,
    fun t ht x y ↦ by simpa only [hL_eq] using h4 t ht x y,
    h5, h6, h7,
    fun t x ↦ by simpa only [hM₁_eq] using h8 t x,
    h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, hlt, hgt⟩

end

end Papers.arxiv_2209_00100

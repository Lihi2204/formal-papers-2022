module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Ioan Bot, Mikhail A. Karapetyants, "A
   fast continuous time approach with time scaling for nonsmooth convex optimization",
   arXiv:2203.00711, https://arxiv.org/abs/2203.00711. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_00711.WellPosedness

import PaperLib.Analysis.ODE.QuasiFejer
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Energy Function, Lyapunov Estimates, and Objective Convergence Rates

Auxiliary time-scaling coefficient $w$, Lyapunov energy functional $E_c$, automatic local
absolute continuity lemmas, differential energy identity and Lyapunov inequalities, energy decay
and $L^1$ bounds, and accelerated $o$-rates for Moreau envelope values, gradients, velocities,
and objective values along the proximal path for `arXiv:2203.00711` (Boț–Karapetyants,
"A fast continuous time approach with time scaling for nonsmooth convex optimization",
staged source dated 2022-03-01).

## Main declarations

- **Auxiliary function and energy**: `wFun`, `wFun_def`, `wFun_eq_of_beta_eq_zero`, `energy`,
  `energy_def`, `energy_nonneg`.
- **Automatic local absolute continuity**: `absolutelyContinuousOnInterval_wFun`,
  `absolutelyContinuousOnInterval_beta`, `absolutelyContinuousOnInterval_tSq_mul`.
- **Energy differential identity and Lyapunov inequalities**: `energy_ac_and_ae_hasDerivAt`,
  `lyapunov_LF0`, `lyapunov_LF`, `lyapunov_LF1`, `lyapunov_dE1`.
- **Energy decay and $L^1$ estimates**: `theorem2_i_alpha_sub_one`, `theorem2_i_of_as2`,
  `moreauEnv_sub_optimalValue_le_energy_div`, `integrableOn_gradMoreau_norm_sq`,
  `integrableOn_wFun_moreauEnv_sub`, `integrableOn_t_mul_norm_derivWithin_sq`,
  `isBounded_image_Ici`, `integrableOn_t_mul_b_mul_moreauEnv_sub`, `theorem2_i_to_iv`,
  `theorem2_v_to_vii`, `lemma3_integrableOn_t_mul_wFun_inner`.
- **Fast convergence rates**: `theorem4_fast_rates`, `theorem4_fast_rates_of_beta_eq_zero`.

## Source correspondence

Anchored to `timescalingnonsmooth20220227.tex`
(`arXiv:2203.00711v1`), Section 2:
- Lines 291–304: `wFun`, `energy`, `energy_nonneg`.
- Theorem `\ref{Th_2}` (–, `\eqref{dE}`, `\eqref{LF_0}`, `\eqref{LF}`,
  `\eqref{R}`, `\eqref{I}`, `\eqref{I_1}`, `\eqref{LF_1}`, `\eqref{I_4}`, `\eqref{I_2}`):
  `energy_ac_and_ae_hasDerivAt`, `lyapunov_LF0`, `lyapunov_LF`, `lyapunov_LF1`,
  `theorem2_i_alpha_sub_one`, `theorem2_i_of_as2`, `moreauEnv_sub_optimalValue_le_energy_div`,
  `integrableOn_gradMoreau_norm_sq`, `integrableOn_wFun_moreauEnv_sub`,
  `integrableOn_t_mul_norm_derivWithin_sq`, `isBounded_image_Ici`,
  `integrableOn_t_mul_b_mul_moreauEnv_sub`, `theorem2_i_to_iv`, `theorem2_v_to_vii`.
- Lemma `\ref{lemma3}` (`\eqref{dE_1}`, `\eqref{I_3}`): `lyapunov_dE1`,
  `lemma3_integrableOn_t_mul_wFun_inner`.
- Theorem `\ref{CFVG}` (`\eqref{rates_1}`–`\eqref{rates_11}`): `theorem4_fast_rates`,
  `theorem4_fast_rates_of_beta_eq_zero`.

## Formalization Notes

In `arXiv:2203.00711v1`, Section 2:
1. Theorem `\ref{Th_2}` item `\ref{i}` states $\dot E_c(t) \le 0$ for all $c \in [0, \alpha - 1]$
   under `\eqref{tbbeta}` and `\eqref{As_1}` alone; however, for $c < \alpha - 1$ the coefficient
   of $\Phi_{\lambda(t)}(x(t)) - \Phi^*$ in `\eqref{LF}` includes $(\alpha - 1 - c)(\beta(t) +
   t \dot\beta(t))$ and can be positive (for example when $\alpha = 4$, $b \equiv 1$,
   $\beta \equiv 0$, $c = 0$). Under `\eqref{As_1}` monotonicity holds at $c = \alpha - 1$, and
   under `\eqref{As_2}` together with $b \ge 0$ it holds for every $c \in [\alpha - 1 - \varepsilon,
   \alpha - 1]$.
2. The proof of `\ref{lemma3}` (line 483) bounds the integral `\eqref{I_3}` by $E_{\alpha - 1}(t_0)$
   rather than $E_{\alpha - 1}(t_0) / \varepsilon$, omitting the factor $1 / \varepsilon$ from
   `\eqref{dE_1}`; the resulting finiteness `\eqref{I_3}` remains true.
3. The proof of Theorem `\ref{CFVG}` (lines 514–515) splits the limit of the difference quotient of
   $t \mapsto \nabla \Phi_{\lambda(t)}(x(t))$ into two separate limits whose individual existence is
   not guaranteed for merely convex lower semicontinuous $\Phi$. Using forward difference quotients
   $h \downarrow 0$ and bounding the spatial monotonicity term below by $0$ before passing to the
   limit yields the required inequality directly.
4. For strong global solutions in $W^{2,1}_{\mathrm{loc}}([t_0, \infty); H)$, differentiability of
   $E_c$, $\nabla \Phi_{\lambda(\cdot)}(x(\cdot))$, and $\dot x$, as well as the energy
   dissipativity inequalities, hold almost everywhere on $[t_0, \infty)$ rather than pointwise at
   every $t \ge t_0$; local absolute continuity of $w$, $\beta$, and $t \mapsto t^2 b(t)$ follows
   from differentiability and the respective differential inequalities (`\eqref{As_1}`,
   `\eqref{tbbeta}`, and `\eqref{As}`), with continuity of $b$ and nonnegativity of $\beta$ and $b$
   made explicit where used.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace Asymptotics

namespace Papers.arxiv_2203_00711

/-! ### 1. Auxiliary Function and Energy Functional -/

section EnergyDefs

/-- Auxiliary time-scaling coefficient
$w(t) = b(t) - \dot\beta(t) - \frac{\beta(t)}{t}$ on $[t_0, \infty)$. -/
noncomputable def wFun (β b : ℝ → ℝ) (t₀ t : ℝ) : ℝ :=
  b t - derivWithin β (Set.Ici t₀) t - β t / t

/-- Definitional unfolding of `Papers.arxiv_2203_00711.wFun`. -/
theorem wFun_def (β b : ℝ → ℝ) (t₀ t : ℝ) :
    wFun β b t₀ t = b t - derivWithin β (Set.Ici t₀) t - β t / t := rfl

/-- When $\beta \equiv 0$ on $[t_0, \infty)$, `wFun β b t₀ t = b t` for all $t \in [t_0, \infty)$.
-/
theorem wFun_eq_of_beta_eq_zero {β b : ℝ → ℝ} {t₀ t : ℝ} (ht : t ∈ Set.Ici t₀)
    (hβ_zero : ∀ s ∈ Set.Ici t₀, β s = 0) : wFun β b t₀ t = b t := by
  have hd := (hasDerivWithinAt_const t (Set.Ici t₀) (0 : ℝ)).congr hβ_zero (hβ_zero t ht)
  rw [wFun_def, hd.derivWithin (uniqueDiffOn_Ici t₀ t ht), hβ_zero t ht]; ring

/-- Lyapunov energy functional $E_c(t)$ associated with a global minimizer $z$ and parameter
$c \in \mathbb{R}$. -/
noncomputable def energy {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (Φ : H → EReal) (α : ℝ) (β b lam : ℝ → ℝ) (t₀ : ℝ) (z : H) (c : ℝ)
    (x : ℝ → H) (t : ℝ) : ℝ :=
  (t ^ 2 * wFun β b t₀ t + (α - 1 - c) * t * β t) *
      (moreauEnv Φ (lam t) (x t) - optimalValue Φ) +
    (1 / 2 : ℝ) * ‖c • (x t - z) + t • derivWithin x (Set.Ici t₀) t +
      (t * β t) • gradMoreau Φ (lam t) (x t)‖ ^ 2 +
    (c * (α - 1 - c) / 2) * ‖x t - z‖ ^ 2

/-- Definitional unfolding of `Papers.arxiv_2203_00711.energy`. -/
theorem energy_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (Φ : H → EReal) (α : ℝ) (β b lam : ℝ → ℝ) (t₀ : ℝ) (z : H) (c : ℝ) (x : ℝ → H) (t : ℝ) :
    energy Φ α β b lam t₀ z c x t =
      (t ^ 2 * wFun β b t₀ t + (α - 1 - c) * t * β t) *
          (moreauEnv Φ (lam t) (x t) - optimalValue Φ) +
        (1 / 2 : ℝ) * ‖c • (x t - z) + t • derivWithin x (Set.Ici t₀) t +
          (t * β t) • gradMoreau Φ (lam t) (x t)‖ ^ 2 +
        (c * (α - 1 - c) / 2) * ‖x t - z‖ ^ 2 := rfl

/-- Nonnegativity of `Papers.arxiv_2203_00711.energy` when $t \ge 0$, $w(t) \ge 0$, $\beta(t) \ge
0$,
$\lambda(t) > 0$, $c \in [0, \alpha - 1]$, and $\arg\min \Phi$ is nonempty. -/
theorem energy_nonneg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Φ : H → EReal} (hΦ : VariationalAnalysis.IsProperPotential Φ)
    (hmin : (argminSet Φ).Nonempty) {α : ℝ} {β b lam : ℝ → ℝ} {t₀ : ℝ} {z : H} {c : ℝ}
    {x : ℝ → H} {t : ℝ} (ht : 0 ≤ t) (hw : 0 ≤ wFun β b t₀ t) (hβ : 0 ≤ β t)
    (hlam : 0 < lam t) (hc : c ∈ Set.Icc 0 (α - 1)) :
    0 ≤ energy Φ α β b lam t₀ z c x t := by
  rw [energy_def]; have hsub := sub_nonneg.mpr hc.2
  have h1 := mul_nonneg (add_nonneg (mul_nonneg (sq_nonneg t) hw)
    (mul_nonneg (mul_nonneg hsub ht) hβ)) (moreauEnv_sub_optimalValue_nonneg hΦ hmin hlam (x t))
  have h2 : 0 ≤ (1 / 2 : ℝ) * ‖c • (x t - z) + t • derivWithin x (Set.Ici t₀) t +
      (t * β t) • gradMoreau Φ (lam t) (x t)‖ ^ 2 := by positivity
  linarith [mul_nonneg (div_nonneg (mul_nonneg hc.1 hsub) zero_le_two) (sq_nonneg ‖x t - z‖)]

end EnergyDefs

/-! ### 2. Automatic Local Absolute Continuity Helpers -/

section LocalACHelpers

/-- Automatic local absolute continuity of `wFun β b t₀` on `[t₀, ∞)` under `t₀ > 0`,
differentiability of `wFun β b t₀`, and `\eqref{As_1}`. -/
theorem absolutelyContinuousOnInterval_wFun {α : ℝ} {β b : ℝ → ℝ} {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hw_diff : DifferentiableOn ℝ (wFun β b t₀) (Set.Ici t₀))
    (has1 : ∀ t ∈ Set.Ici t₀,
      0 ≤ (α - 3) * wFun β b t₀ t - t * derivWithin (wFun β b t₀) (Set.Ici t₀) t) :
    ∀ a b', t₀ ≤ a → a ≤ b' → AbsolutelyContinuousOnInterval (wFun β b t₀) a b' := by
  refine ODE.absolutelyContinuousOnInterval_of_deriv_le_mul_div (C := α - 3) ht₀ hw_diff
    fun t ht ↦ ?_
  rw [div_mul_eq_mul_div, le_div_iff₀' (ht₀.trans_le ht)]; exact sub_nonneg.mp (has1 t ht)

/-- Automatic local absolute continuity of `β` on `[t₀, ∞)` under `t₀ > 0`, differentiability
and nonnegativity of `β`, continuity of `b`, and `\eqref{tbbeta}`. -/
theorem absolutelyContinuousOnInterval_beta {β b : ℝ → ℝ} {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hβ_diff : DifferentiableOn ℝ β (Set.Ici t₀)) (hβ_nn : ∀ t ∈ Set.Ici t₀, 0 ≤ β t)
    (hb_cont : ContinuousOn b (Set.Ici t₀)) (htbbeta : ∀ t ∈ Set.Ici t₀, 0 < wFun β b t₀ t) :
    ∀ a b', t₀ ≤ a → a ≤ b' → AbsolutelyContinuousOnInterval β a b' := by
  intro a b' ha hab'; have hsub : Set.Icc a b' ⊆ Set.Ici t₀ := fun _ ht ↦ ha.trans ht.1
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hb_cont.mono hsub)
  let g : ℝ → ℝ := fun t ↦ M * t - β t
  have hg_cont : ContinuousOn g (Set.Icc a b') :=
    (continuousOn_const.mul continuousOn_id).sub (hβ_diff.continuousOn.mono hsub)
  have hg_diff : ∀ t ∈ Set.Ioo a b', DifferentiableAt ℝ g t := fun t ht ↦
    (differentiableAt_id.const_mul M).sub
      ((hβ_diff t (ha.trans_lt ht.1).le).differentiableAt (Ici_mem_nhds (ha.trans_lt ht.1)))
  have hg_mono : MonotoneOn g (Set.Icc a b') := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b') hg_cont
      (fun t ht ↦ (hg_diff t (by rwa [interior_Icc] at ht)).differentiableWithinAt) fun t ht ↦ ?_
    rw [interior_Icc] at ht; have ht_gt := ha.trans_lt ht.1
    have hβ_at := (hβ_diff t ht_gt.le).differentiableAt (Ici_mem_nhds ht_gt)
    have hdg : deriv g t = M - deriv β t := by
      simpa only [mul_one] using (((hasDerivAt_id' t).const_mul M).fun_sub hβ_at.hasDerivAt).deriv
    have hdw : deriv β t = derivWithin β (Set.Ici t₀) t :=
      (derivWithin_of_mem_nhds (Ici_mem_nhds ht_gt)).symm
    have hw_pos := htbbeta t ht_gt.le; rw [wFun_def] at hw_pos
    have hβ_div_nn := div_nonneg (hβ_nn t ht_gt.le) (ht₀.trans ht_gt).le
    have hb_le : b t ≤ M := (le_abs_self (b t)).trans (hM t (Set.Ioo_subset_Icc_self ht))
    linarith
  have hg_ac := ODE.absolutelyContinuousOnInterval_of_monotoneOn_differentiableOn hab' hg_cont
    hg_mono hg_diff
  have hlin_ac : AbsolutelyContinuousOnInterval (fun t : ℝ ↦ M * t) a b' :=
    (contDiffOn_const.mul contDiffOn_id).absolutelyContinuousOnInterval
  exact (hlin_ac.fun_sub hg_ac).congr fun t _ ↦ by dsimp only [g]; ring

/-- Automatic local absolute continuity of `t ↦ t ^ 2 * b t` on `[t₀, ∞)` under `t₀ > 0`,
differentiability of `b`, and `\eqref{As}`. -/
theorem absolutelyContinuousOnInterval_tSq_mul {b : ℝ → ℝ} {t₀ C : ℝ} (ht₀ : 0 < t₀)
    (hb_diff : DifferentiableOn ℝ b (Set.Ici t₀))
    (has : ∀ t ∈ Set.Ici t₀, derivWithin (fun s ↦ s ^ 2 * b s) (Set.Ici t₀) t ≤ C * t * b t) :
    ∀ a b', t₀ ≤ a → a ≤ b' → AbsolutelyContinuousOnInterval (fun s ↦ s ^ 2 * b s) a b' := by
  refine ODE.absolutelyContinuousOnInterval_of_deriv_le_mul_div (C := C) ht₀
    ((differentiableOn_id.pow 2).mul hb_diff) fun t ht ↦ ?_
  have ht_ne := (ht₀.trans_le ht).ne'; refine (has t ht).trans_eq ?_; field_simp [ht_ne]

end LocalACHelpers

/-! ### 3. Private Calculus and Integration Helpers -/

section PrivateHelpers

private lemma derivWithin_Ici_eq_deriv_of_mem_Ioi {f : ℝ → ℝ} {t₀ t : ℝ} (ht : t ∈ Set.Ioi t₀) :
    derivWithin f (Set.Ici t₀) t = deriv f t := derivWithin_of_mem_nhds (Ici_mem_nhds ht)

private lemma ae_gt_of_restrict_Ici (t₀ : ℝ) : ∀ᵐ t ∂volume.restrict (Set.Ici t₀), t₀ < t := by
  have hae_ne : ∀ᵐ t : ℝ, t ≠ t₀ := by simp [MeasureTheory.ae_iff, MeasureTheory.measure_singleton]
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ici,
    MeasureTheory.ae_restrict_of_ae hae_ne] with t ht hne using lt_of_le_of_ne ht hne.symm

private lemma ae_Ici_of_ae_Icc {t₀ : ℝ} {P : ℝ → Prop}
    (h : ∀ n : ℕ, ∀ᵐ t ∂volume.restrict (Set.Icc t₀ (t₀ + (n : ℝ))), P t) :
    ∀ᵐ t ∂volume.restrict (Set.Ici t₀), P t := by
  rw [MeasureTheory.ae_restrict_iff' measurableSet_Ici]
  filter_upwards [MeasureTheory.ae_all_iff.2 fun n ↦
    (MeasureTheory.ae_restrict_iff' measurableSet_Icc).1 (h n)] with t ht ht_Ici
  obtain ⟨n, hn⟩ := exists_nat_ge (t - t₀); exact ht n ⟨ht_Ici, by linarith⟩

private lemma deriv_nonneg_of_monotoneOn_Ici {f : ℝ → ℝ} {t₀ t : ℝ}
    (hmono : MonotoneOn f (Set.Ici t₀)) (ht : t₀ < t) : 0 ≤ deriv f t := by
  rw [← derivWithin_Ici_eq_deriv_of_mem_Ioi ht]; exact hmono.derivWithin_nonneg

private lemma wFun_le_of_monotoneOn {β b : ℝ → ℝ} {t₀ t : ℝ} (ht₀ : 0 < t₀)
    (hβ_mono : MonotoneOn β (Set.Ici t₀)) (hβ_nn : ∀ s ∈ Set.Ici t₀, 0 ≤ β s)
    (ht : t ∈ Set.Ici t₀) : wFun β b t₀ t ≤ b t := by
  have hβ'_nn := hβ_mono.derivWithin_nonneg (x := t)
  have hβ_div_nn := div_nonneg (hβ_nn t ht) (ht₀.trans_le ht).le
  rw [wFun_def]; linarith

private lemma b_pos_of_monotoneOn {β b : ℝ → ℝ} {t₀ t : ℝ} (ht₀ : 0 < t₀)
    (hβ_mono : MonotoneOn β (Set.Ici t₀)) (hβ_nn : ∀ s ∈ Set.Ici t₀, 0 ≤ β s)
    (htbbeta : ∀ s ∈ Set.Ici t₀, 0 < wFun β b t₀ s) (ht : t ∈ Set.Ici t₀) : 0 < b t :=
  (htbbeta t ht).trans_le (wFun_le_of_monotoneOn ht₀ hβ_mono hβ_nn ht)

private lemma has1_of_as2 {α ε : ℝ} {β b : ℝ → ℝ} {t₀ : ℝ} (hε : 0 ≤ ε)
    (hb_nn : ∀ t ∈ Set.Ici t₀, 0 ≤ b t) (has2 : ∀ t ∈ Set.Ici t₀,
      ε * b t ≤ (α - 3) * wFun β b t₀ t - t * derivWithin (wFun β b t₀) (Set.Ici t₀) t) :
    ∀ t ∈ Set.Ici t₀,
      0 ≤ (α - 3) * wFun β b t₀ t - t * derivWithin (wFun β b t₀) (Set.Ici t₀) t :=
  fun t ht ↦ (mul_nonneg hε (hb_nn t ht)).trans (has2 t ht)

private lemma antitoneOn_of_locally_ac_ae_deriv_nonpos {E : ℝ → ℝ} {t₀ : ℝ}
    (hE_ac : ∀ a b', t₀ ≤ a → a ≤ b' → AbsolutelyContinuousOnInterval E a b')
    (hE_deriv : ∀ᵐ t ∂volume.restrict (Set.Ici t₀), deriv E t ≤ 0) : AntitoneOn E (Set.Ici t₀) := by
  intro a ha b' _ hab'; have hac := hE_ac a b' ha hab'
  have hle := intervalIntegral.integral_mono_ae_restrict hab' hac.intervalIntegrable_deriv
    intervalIntegrable_const (ae_restrict_of_ae_restrict_of_subset (fun _ hs ↦ ha.trans hs.1)
      hE_deriv)
  rw [hac.integral_deriv_eq_sub, intervalIntegral.integral_zero] at hle; linarith

private lemma integrableOn_Ioi_of_ae_deriv_add_le_zero {E f : ℝ → ℝ} {t₀ : ℝ}
    (hE_ac : ∀ a b', t₀ ≤ a → a ≤ b' → AbsolutelyContinuousOnInterval E a b')
    (hE_nn : ∀ t ∈ Set.Ici t₀, 0 ≤ E t) (hf_int : ∀ b', t₀ ≤ b' → IntervalIntegrable f volume t₀ b')
    (hf_nn : ∀ᵐ t ∂volume.restrict (Set.Ioi t₀), 0 ≤ f t)
    (hderiv : ∀ᵐ t ∂volume.restrict (Set.Ici t₀), deriv E t + f t ≤ 0) :
    IntegrableOn f (Set.Ioi t₀) := by
  refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (E t₀) t₀ (fun b' ↦ ?_) tendsto_id ?_
  · change IntegrableOn f (Set.Ioc t₀ b')
    rcases le_or_gt t₀ b' with hb' | hb'
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hb').1 (hf_int b' hb')
    · rw [Set.Ioc_eq_empty (not_lt.mpr hb'.le)]; exact integrableOn_empty
  · filter_upwards [eventually_ge_atTop t₀] with b' hb'
    change ∫ t in t₀..b', ‖f t‖ ≤ E t₀; have hac := hE_ac t₀ b' le_rfl hb'
    have hae_norm : ∀ᵐ t ∂volume.restrict (Set.Ioc t₀ b'), ‖f t‖ = f t :=
      (ae_restrict_of_ae_restrict_of_subset Set.Ioc_subset_Ioi_self hf_nn).mono
        fun _ ht ↦ Real.norm_of_nonneg ht
    have hnorm_eq : ∫ t in t₀..b', ‖f t‖ = ∫ t in t₀..b', f t := by
      rw [intervalIntegral.integral_of_le hb', intervalIntegral.integral_of_le hb',
        setIntegral_congr_ae measurableSet_Ioc ((MeasureTheory.ae_restrict_iff'
          measurableSet_Ioc).1 hae_norm)]
    have hint_le := intervalIntegral.integral_mono_ae_restrict hb' (hf_int b' hb')
      hac.intervalIntegrable_deriv.neg ((ae_restrict_of_ae_restrict_of_subset
        Set.Icc_subset_Ici_self hderiv).mono fun _ ht ↦
        show f _ ≤ (-deriv E) _ by dsimp only [Pi.neg_apply]; linarith)
    rw [hnorm_eq]; refine hint_le.trans ?_
    change ∫ u in t₀..b', (-deriv E) u ≤ E t₀
    rw [show ∫ t in t₀..b', (-deriv E) t = -(∫ t in t₀..b', deriv E t) from
      intervalIntegral.integral_neg, hac.integral_deriv_eq_sub]
    linarith [hE_nn b' hb']

private lemma intervalIntegrable_cont_Icc {f : ℝ → ℝ} {t₀ b' : ℝ} (hb' : t₀ ≤ b')
    (hf : ContinuousOn f (Set.Ici t₀)) : IntervalIntegrable f volume t₀ b' :=
  (hf.mono (by rw [Set.uIcc_of_le hb']; exact Set.Icc_subset_Ici_self)).intervalIntegrable

private lemma intervalIntegrable_derivWithin_ac_mul_cont {f g : ℝ → ℝ} {t₀ b' : ℝ} (hb' : t₀ ≤ b')
    (hf_ac : AbsolutelyContinuousOnInterval f t₀ b') (hg_cont : ContinuousOn g (Set.Ici t₀)) :
    IntervalIntegrable (fun t ↦ derivWithin f (Set.Ici t₀) t * g t) volume t₀ b' :=
  (hf_ac.intervalIntegrable_deriv.mul_continuousOn
    (hg_cont.mono (by rw [Set.uIcc_of_le hb']; exact Set.Icc_subset_Ici_self))).congr
    fun t ht ↦ by rw [Set.uIoc_of_le hb'] at ht; rw [derivWithin_Ici_eq_deriv_of_mem_Ioi ht.1]

private lemma isLittleO_one_div_of_tendsto_mul_nonneg {g w : ℝ → ℝ}
    (hw_pos : ∀ᶠ t in atTop, 0 < w t) (hg_nn : ∀ᶠ t in atTop, 0 ≤ g t)
    (hlim : Tendsto (fun t ↦ w t * g t) atTop (𝓝 0)) : g =o[atTop] (fun t ↦ 1 / w t) := by
  rw [Asymptotics.isLittleO_iff]; intro c hc
  filter_upwards [hw_pos, hg_nn, hlim.eventually (Iio_mem_nhds hc)] with t hwt hgt hmul
  have hle : w t * g t ≤ c := by
    simpa only [Real.norm_of_nonneg (mul_nonneg hwt.le hgt)] using hmul.le
  rw [Real.norm_of_nonneg hgt, Real.norm_of_nonneg (one_div_nonneg.mpr hwt.le), mul_one_div]
  exact (le_div_iff₀' hwt).mpr hle

private lemma continuousOn_gradMoreau_comp {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {Φ : H → EReal}
    (hΦ : VariationalAnalysis.IsProperPotential Φ)
    (hconv : Convex ℝ {q : H × ℝ | Φ q.1 ≤ q.2}) (hlsc : LowerSemicontinuous Φ)
    {S : Set ℝ} {lam : ℝ → ℝ} {x : ℝ → H} (hlam_cont : ContinuousOn lam S)
    (hlam_pos : ∀ t ∈ S, 0 < lam t) (hx_cont : ContinuousOn x S) :
    ContinuousOn (fun t ↦ gradMoreau Φ (lam t) (x t)) S :=
  (continuousOn_gradMoreau_prod hΦ hconv hlsc).comp
    (hlam_cont.prodMk hx_cont) fun t ht ↦ ⟨hlam_pos t ht, Set.mem_univ _⟩

private lemma continuousOn_of_locally_ac {f : ℝ → ℝ} {t₀ : ℝ}
    (hf_ac : ∀ a b', t₀ ≤ a → a ≤ b' → AbsolutelyContinuousOnInterval f a b') :
    ContinuousOn f (Set.Ici t₀) := fun t ht ↦ by
  have hle : t₀ ≤ t + 1 := by linarith [mem_Ici.mp ht]
  have hcont : ContinuousOn f (Set.Icc t₀ (t + 1)) := by
    simpa only [Set.uIcc_of_le hle] using (hf_ac t₀ (t + 1) le_rfl hle).continuousOn
  exact (hcont t ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin
    (mem_of_superset (inter_mem_nhdsWithin (Set.Ici t₀) (Iio_mem_nhds (by linarith)))
      fun _ hs ↦ ⟨hs.1, hs.2.le⟩)

private lemma continuousOn_moreauEnv_comp {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {Φ : H → EReal}
    (hΦ : VariationalAnalysis.IsProperPotential Φ)
    (hconv : Convex ℝ {q : H × ℝ | Φ q.1 ≤ q.2}) (hlsc : LowerSemicontinuous Φ)
    {α : ℝ} {β b lam : ℝ → ℝ} {t₀ : ℝ} {x₀ u₀ : H} {x : ℝ → H}
    (hlam_pos : ∀ t ∈ Set.Ici t₀, 0 < lam t)
    (hlam_ac : ∀ a b', t₀ ≤ a → a ≤ b' → AbsolutelyContinuousOnInterval lam a b')
    (hx : IsStrongGlobalSolution Φ α β b lam t₀ x₀ u₀ x) :
    ContinuousOn (fun t ↦ moreauEnv Φ (lam t) (x t) - optimalValue Φ) (Set.Ici t₀) := by
  refine (continuousOn_of_locally_ac fun a b' ha hab' ↦ ?_).sub continuousOn_const
  have hv_int : IntervalIntegrable (derivWithin x (Set.Ici t₀)) volume a b' :=
    (hx.continuousOn_derivWithin.mono (by
      rw [Set.uIcc_of_le hab']; exact fun _ hs ↦ ha.trans hs.1)).intervalIntegrable
  exact (moreauEnv_comp_ac_and_ae_hasDerivAt hΦ hconv hlsc hab' (hlam_ac a b' ha hab')
    (fun s hs ↦ hlam_pos s (ha.trans hs.1)) hv_int
    (fun s hs ↦ hx.eq_add_intervalIntegral ha hab' hs)).1

private lemma inner_deriv_gradMoreau_ge {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {Φ : H → EReal}
    (hΦ : VariationalAnalysis.IsProperPotential Φ)
    (hconv : Convex ℝ {q : H × ℝ | Φ q.1 ≤ q.2}) (hlsc : LowerSemicontinuous Φ)
    {lam : ℝ → ℝ} {x : ℝ → H} {t₀ t : ℝ} (ht_gt : t₀ < t)
    (hlam_mono : MonotoneOn lam (Set.Ici t₀)) (hlam_pos : ∀ s ∈ Set.Ici t₀, 0 < lam s)
    (hlam_d : HasDerivAt lam (deriv lam t) t) (hx_d : HasDerivAt x (derivWithin x (Set.Ici t₀) t) t)
    (hg_d : HasDerivAt (fun s ↦ gradMoreau Φ (lam s) (x s))
      (deriv (fun s ↦ gradMoreau Φ (lam s) (x s)) t) t) :
    -(2 * deriv lam t / lam t) * ‖gradMoreau Φ (lam t) (x t)‖ *
        ‖derivWithin x (Set.Ici t₀) t‖ ≤
      ⟪deriv (fun s ↦ gradMoreau Φ (lam s) (x s)) t, derivWithin x (Set.Ici t₀) t⟫_ℝ := by
  let g : ℝ → H := fun s ↦ gradMoreau Φ (lam s) (x s)
  let v : H := derivWithin x (Set.Ici t₀) t
  have hlim_lam : Tendsto (fun h : ℝ ↦ h⁻¹ * (lam (t + h) - lam t)) (𝓝[>] 0)
      (𝓝 (deriv lam t)) := by
    simpa only [smul_eq_mul] using (hlam_d.tendsto_slope_zero).mono_left (nhdsGT_le_nhdsNE 0)
  have hlim_x := (hx_d.tendsto_slope_zero).mono_left (nhdsGT_le_nhdsNE 0)
  have hlim_rhs : Tendsto (fun h : ℝ ↦ -((2 / lam t) * (h⁻¹ * (lam (t + h) - lam t)) * ‖g t‖ *
      ‖h⁻¹ • (x (t + h) - x t)‖)) (𝓝[>] 0) (𝓝 (-(2 * deriv lam t / lam t) * ‖g t‖ * ‖v‖)) := by
    rw [show -(2 * deriv lam t / lam t) * ‖g t‖ * ‖v‖ =
        -((2 / lam t) * deriv lam t * ‖g t‖ * ‖v‖) by ring]
    exact (((tendsto_const_nhds.mul hlim_lam).mul tendsto_const_nhds).mul hlim_x.norm).neg
  refine le_of_tendsto_of_tendsto hlim_rhs
    (((hg_d.tendsto_slope_zero).mono_left (nhdsGT_le_nhdsNE 0)).inner hlim_x) ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  have hth_mem : t + h ∈ Set.Ici t₀ := by change t₀ ≤ t + h; linarith
  have hlam_t_pos := hlam_pos t ht_gt.le; have hlam_th_pos := hlam_pos (t + h) hth_mem
  have hlam_le := hlam_mono ht_gt.le hth_mem (by linarith)
  let dx : H := h⁻¹ • (x (t + h) - x t)
  have hsplit : h⁻¹ • (g (t + h) - g t) =
      h⁻¹ • (gradMoreau Φ (lam (t + h)) (x (t + h)) - gradMoreau Φ (lam (t + h)) (x t)) +
        h⁻¹ • (gradMoreau Φ (lam (t + h)) (x t) - gradMoreau Φ (lam t) (x t)) := by
    rw [← smul_add, sub_add_sub_cancel]
  have hspatial_nn : 0 ≤ ⟪h⁻¹ • (gradMoreau Φ (lam (t + h)) (x (t + h)) -
      gradMoreau Φ (lam (t + h)) (x t)), dx⟫_ℝ := by
    dsimp only [dx]; rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc]
    exact mul_nonneg (mul_nonneg (inv_nonneg.2 hh.le) (inv_nonneg.2 hh.le))
      (inner_sub_gradMoreau_nonneg hΦ hconv hlsc hlam_th_pos (x (t + h)) (x t))
  have hparam_le : ‖h⁻¹ • (gradMoreau Φ (lam (t + h)) (x t) - gradMoreau Φ (lam t) (x t))‖ ≤
      (2 / lam t) * (h⁻¹ * (lam (t + h) - lam t)) * ‖g t‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hh.le), norm_sub_rev]
    have hvar := norm_gradMoreau_sub_le hΦ hconv hlsc hlam_t_pos hlam_th_pos (x t)
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hlam_le)] at hvar
    have hvar' : ‖gradMoreau Φ (lam t) (x t) - gradMoreau Φ (lam (t + h)) (x t)‖ ≤
        (2 / lam t) * (lam (t + h) - lam t) * ‖g t‖ :=
      hvar.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left zero_le_two hlam_t_pos hlam_le) (sub_nonneg.2 hlam_le))
        (norm_nonneg _))
    exact (mul_le_mul_of_nonneg_left hvar' (inv_nonneg.2 hh.le)).trans_eq (by ring)
  have hcs := neg_le_of_abs_le (abs_real_inner_le_norm
    (h⁻¹ • (gradMoreau Φ (lam (t + h)) (x t) - gradMoreau Φ (lam t) (x t))) dx)
  have hcs' := mul_le_mul_of_nonneg_right hparam_le (norm_nonneg dx)
  rw [hsplit, inner_add_left]
  change -((2 / lam t) * (h⁻¹ * (lam (t + h) - lam t)) * ‖g t‖ * ‖dx‖) ≤ _; linarith

private lemma theorem4_tendsto_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Φ : H → EReal} (hΦ : VariationalAnalysis.IsProperPotential Φ)
    {b lam : ℝ → ℝ} {t₀ : ℝ} {x : ℝ → H} (ht₀ : 0 < t₀)
    (hlam_pos : ∀ t ∈ Set.Ici t₀, 0 < lam t) (hb_nn : ∀ t ∈ Set.Ici t₀, 0 ≤ b t)
    {z : H} (hz : z ∈ argminSet Φ) {F G : ℝ → ℝ}
    (hF_def : ∀ t, F t = (t ^ 2 / 2) * ‖derivWithin x (Set.Ici t₀) t‖ ^ 2 +
      t ^ 2 * b t * (moreauEnv Φ (lam t) (x t) - optimalValue Φ))
    (hF_ac : ∀ a b', t₀ ≤ a → a ≤ b' → AbsolutelyContinuousOnInterval F a b')
    (hG_int : IntegrableOn G (Set.Ici t₀))
    (hF_le_G : ∀ᵐ t ∂volume.restrict (Set.Ici t₀), deriv F t ≤ G t)
    (hv_int_I : IntegrableOn (fun t ↦ t * ‖derivWithin x (Set.Ici t₀) t‖ ^ 2) (Set.Ioi t₀))
    (hφ_int_I : IntegrableOn
      (fun t ↦ t * b t * (moreauEnv Φ (lam t) (x t) - optimalValue Φ)) (Set.Ioi t₀)) :
    Tendsto F atTop (𝓝 0) := by
  have hF_nn : ∀ t ∈ Set.Ici t₀, 0 ≤ F t := fun t ht ↦ by
    have ht_nn := (ht₀.trans_le ht).le; have hb_nn' := hb_nn t ht
    have hφ_nn := moreauEnv_sub_optimalValue_nonneg hΦ ⟨z, hz⟩ (hlam_pos t ht) (x t)
    rw [hF_def t]; positivity
  obtain ⟨L, hL⟩ := ODE.exists_tendsto_of_ae_deriv_le_integrableOn hF_ac
    ⟨0, by rintro _ ⟨t, ht, rfl⟩; exact hF_nn t ht⟩ hG_int hF_le_G
  have hL_nn := ge_of_tendsto hL ((eventually_ge_atTop t₀).mono hF_nn)
  suffices L = 0 by rwa [this] at hL
  by_contra hne; have hL_pos : 0 < L := lt_of_le_of_ne hL_nn (Ne.symm hne)
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp (hL.eventually (Ici_mem_nhds (half_lt_self hL_pos)))
  set tstar : ℝ := max t₀ (max T₁ 1)
  have htstar_pos : 0 < tstar := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans
    (le_max_right _ _))
  have hhalf_int : IntegrableOn (fun t ↦ (t / 2) * ‖derivWithin x (Set.Ici t₀) t‖ ^ 2)
      (Set.Ioi t₀) := (hv_int_I.const_mul (1 / 2 : ℝ)).congr (Eventually.of_forall fun t ↦ by ring)
  have hinv_int : IntegrableOn (fun t : ℝ ↦ (L / 2) * t⁻¹) (Set.Ioi tstar) := by
    refine ((hhalf_int.add hφ_int_I).mono_set (Set.Ioi_subset_Ioi (le_max_left _ _))).mono'
      ((measurable_const.mul measurable_inv).aestronglyMeasurable) ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
    have ht_pos := htstar_pos.trans ht
    rw [Real.norm_of_nonneg (mul_nonneg (half_pos hL_pos).le (inv_nonneg.2 ht_pos.le))]
    have hdiv : (L / 2) * t⁻¹ ≤ F t / t := by
      rw [← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right
        (hT₁ t (((le_max_left _ _).trans (le_max_right _ _)).trans ht.le)) ht_pos.le
    refine hdiv.trans_eq ?_; rw [hF_def t]; dsimp only [Pi.add_apply]; field_simp [ht_pos.ne']
  have hinv_bad : IntegrableOn (fun t : ℝ ↦ t⁻¹) (Set.Ioi tstar) :=
    (hinv_int.const_mul (L / 2)⁻¹).congr (Eventually.of_forall fun t ↦ by
      have hL2_ne : L / 2 ≠ 0 := (half_pos hL_pos).ne'; field_simp [hL2_ne])
  exact not_integrableOn_Ioi_inv hinv_bad

end PrivateHelpers

section SharedContext

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {Φ : H → EReal} (hΦ : VariationalAnalysis.IsProperPotential Φ)
  (hconv : Convex ℝ {q : H × ℝ | Φ q.1 ≤ q.2}) (hlsc : LowerSemicontinuous Φ)
include hΦ hconv hlsc

private lemma theorem4_rates_of_tendsto_zero {b lam : ℝ → ℝ} {t₀ : ℝ} {x : ℝ → H} (ht₀ : 0 < t₀)
    (hlam_pos : ∀ t ∈ Set.Ici t₀, 0 < lam t) (hb_pos : ∀ t ∈ Set.Ici t₀, 0 < b t)
    {z : H} (hz : z ∈ argminSet Φ)
    (hF_lim : Tendsto (fun t ↦ (t ^ 2 / 2) * ‖derivWithin x (Set.Ici t₀) t‖ ^ 2 +
      t ^ 2 * b t * (moreauEnv Φ (lam t) (x t) - optimalValue Φ)) atTop (𝓝 0)) :
    ((fun t ↦ moreauEnv Φ (lam t) (x t) - optimalValue Φ) =o[atTop] (fun t ↦ 1 / (t ^ 2 * b t)) ∧
        (fun t ↦ ‖derivWithin x (Set.Ici t₀) t‖) =o[atTop] (fun t ↦ 1 / t) ∧
        (fun t ↦ ‖gradMoreau Φ (lam t) (x t)‖) =o[atTop]
          (fun t ↦ 1 / (t * Real.sqrt (b t * lam t))) ∧
        (fun t ↦ (Φ (prox Φ (lam t) (x t))).toReal - optimalValue Φ) =o[atTop]
          (fun t ↦ 1 / (t ^ 2 * b t)) ∧
        (fun t ↦ ‖prox Φ (lam t) (x t) - x t‖) =o[atTop]
          (fun t ↦ Real.sqrt (lam t) / (t * Real.sqrt (b t)))) ∧
      (Tendsto (fun t ↦ t ^ 2 * b t * (moreauEnv Φ (lam t) (x t) - optimalValue Φ))
          atTop (𝓝 0) ∧
        Tendsto (fun t ↦ t * ‖derivWithin x (Set.Ici t₀) t‖) atTop (𝓝 0) ∧
        Tendsto (fun t ↦ t * Real.sqrt (b t * lam t) * ‖gradMoreau Φ (lam t) (x t)‖)
          atTop (𝓝 0) ∧
        Tendsto (fun t ↦ t ^ 2 * b t * ((Φ (prox Φ (lam t) (x t))).toReal - optimalValue Φ))
          atTop (𝓝 0) ∧
        Tendsto (fun t ↦ (t * Real.sqrt (b t) / Real.sqrt (lam t)) *
            ‖prox Φ (lam t) (x t) - x t‖) atTop (𝓝 0)) := by
  let v : ℝ → H := derivWithin x (Set.Ici t₀); let g : ℝ → H := fun t ↦ gradMoreau Φ (lam t) (x t)
  let φ : ℝ → ℝ := fun t ↦ moreauEnv Φ (lam t) (x t) - optimalValue Φ
  have hb_nn : ∀ t ∈ Set.Ici t₀, 0 ≤ b t := fun t ht ↦ (hb_pos t ht).le
  have h1_lim : Tendsto (fun t ↦ t ^ 2 * b t * φ t) atTop (𝓝 0) :=
    squeeze_zero' (eventually_ge_atTop t₀ |>.mono fun t ht ↦ mul_nonneg (mul_nonneg (sq_nonneg t)
      (hb_nn t ht)) (moreauEnv_sub_optimalValue_nonneg hΦ ⟨z, hz⟩ (hlam_pos t ht) (x t)))
      (eventually_ge_atTop t₀ |>.mono fun t _ ↦ by
        linarith [mul_nonneg (div_nonneg (sq_nonneg t) zero_le_two) (sq_nonneg ‖v t‖)]) hF_lim
  have h2_lim : Tendsto (fun t ↦ t * ‖v t‖) atTop (𝓝 0) := by
    have hhalf : Tendsto (fun t ↦ (t ^ 2 / 2) * ‖v t‖ ^ 2) atTop (𝓝 0) :=
      squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity)
        (eventually_ge_atTop t₀ |>.mono fun t ht ↦ by
          linarith [mul_nonneg (mul_nonneg (sq_nonneg t) (hb_nn t ht))
            (moreauEnv_sub_optimalValue_nonneg hΦ ⟨z, hz⟩ (hlam_pos t ht) (x t))]) hF_lim
    have hsq : Tendsto (fun t ↦ (t * ‖v t‖) ^ 2) atTop (𝓝 0) := by
      simpa only [mul_zero, mul_pow] using (hhalf.const_mul (2 : ℝ)).congr fun t ↦ by ring
    exact (Real.sqrt_zero ▸ hsq.sqrt).congr' (eventually_ge_atTop t₀ |>.mono fun t ht ↦
      Real.sqrt_sq (mul_nonneg (ht₀.trans_le ht).le (norm_nonneg _)))
  have h4_lim : Tendsto (fun t ↦ t ^ 2 * b t *
      ((Φ (prox Φ (lam t) (x t))).toReal - optimalValue Φ)) atTop (𝓝 0) :=
    squeeze_zero' (eventually_ge_atTop t₀ |>.mono fun t ht ↦ mul_nonneg (mul_nonneg (sq_nonneg t)
      (hb_nn t ht)) (apply_prox_sub_optimalValue_nonneg hΦ hconv hlsc ⟨z, hz⟩ (hlam_pos t ht)
        (x t)))
      (eventually_ge_atTop t₀ |>.mono fun t ht ↦ by
        have hde := moreauEnv_sub_optimalValue_eq hΦ hconv hlsc ⟨z, hz⟩ (hlam_pos t ht) (x t)
        have hres_nn : 0 ≤ ‖prox Φ (lam t) (x t) - x t‖ ^ 2 / (2 * lam t) :=
          div_nonneg (sq_nonneg _) (mul_nonneg zero_le_two (hlam_pos t ht).le)
        exact mul_le_mul_of_nonneg_left (by dsimp only [φ]; linarith)
          (mul_nonneg (sq_nonneg t) (hb_nn t ht))) h1_lim
  have h5_lim : Tendsto (fun t ↦ (t * Real.sqrt (b t) / Real.sqrt (lam t)) *
      ‖prox Φ (lam t) (x t) - x t‖) atTop (𝓝 0) := by
    have hhalf : Tendsto (fun t ↦ t ^ 2 * b t *
        (‖prox Φ (lam t) (x t) - x t‖ ^ 2 / (2 * lam t))) atTop (𝓝 0) :=
      squeeze_zero' (eventually_ge_atTop t₀ |>.mono fun t ht ↦ mul_nonneg (mul_nonneg (sq_nonneg t)
        (hb_nn t ht)) (div_nonneg (sq_nonneg _) (mul_nonneg zero_le_two (hlam_pos t ht).le)))
        (eventually_ge_atTop t₀ |>.mono fun t ht ↦ by
          have hde := moreauEnv_sub_optimalValue_eq hΦ hconv hlsc ⟨z, hz⟩ (hlam_pos t ht) (x t)
          have hprox_nn := apply_prox_sub_optimalValue_nonneg hΦ hconv hlsc ⟨z, hz⟩
            (hlam_pos t ht) (x t)
          exact mul_le_mul_of_nonneg_left (by dsimp only [φ]; linarith)
            (mul_nonneg (sq_nonneg t) (hb_nn t ht))) h1_lim
    have hsq : Tendsto (fun t ↦
        ((t * Real.sqrt (b t) / Real.sqrt (lam t)) * ‖prox Φ (lam t) (x t) - x t‖) ^ 2)
        atTop (𝓝 0) := by
      refine ((hhalf.const_mul (2 : ℝ)).congr' ?_).trans_eq (by rw [mul_zero])
      filter_upwards [eventually_ge_atTop t₀] with t ht
      rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt (hb_nn t ht), Real.sq_sqrt (hlam_pos t ht).le]
      field_simp [(hlam_pos t ht).ne']
    exact (Real.sqrt_zero ▸ hsq.sqrt).congr' (eventually_ge_atTop t₀ |>.mono fun t ht ↦
      Real.sqrt_sq (mul_nonneg (div_nonneg (mul_nonneg (ht₀.trans_le ht).le
        (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)) (norm_nonneg _)))
  have h3_lim : Tendsto (fun t ↦ t * Real.sqrt (b t * lam t) * ‖g t‖) atTop (𝓝 0) := by
    refine h5_lim.congr' (eventually_ge_atTop t₀ |>.mono fun t ht ↦ ?_)
    have hlam_pos' := hlam_pos t ht; dsimp only [g]
    rw [norm_gradMoreau_eq_inv_mul_norm_sub_prox hΦ hconv hlsc hlam_pos' (x t),
      norm_sub_rev (x t), Real.sqrt_mul (hb_nn t ht)]
    have hsqrt_sq : Real.sqrt (lam t) * (lam t)⁻¹ = (Real.sqrt (lam t))⁻¹ := by
      have hs_ne := (Real.sqrt_pos.mpr hlam_pos').ne'
      calc Real.sqrt (lam t) * (lam t)⁻¹
        _ = Real.sqrt (lam t) * (Real.sqrt (lam t) * Real.sqrt (lam t))⁻¹ := by
            rw [Real.mul_self_sqrt hlam_pos'.le]
        _ = (Real.sqrt (lam t))⁻¹ := by field_simp [hs_ne]
    calc (t * Real.sqrt (b t) / Real.sqrt (lam t)) * ‖prox Φ (lam t) (x t) - x t‖
      _ = t * Real.sqrt (b t) * (Real.sqrt (lam t) * (lam t)⁻¹) *
            ‖prox Φ (lam t) (x t) - x t‖ := by rw [hsqrt_sq]; ring
      _ = t * (Real.sqrt (b t) * Real.sqrt (lam t)) *
            ((lam t)⁻¹ * ‖prox Φ (lam t) (x t) - x t‖) := by ring
  have hrate : ∀ {f w : ℝ → ℝ}, (∀ t ∈ Set.Ici t₀, 0 < w t) → (∀ t ∈ Set.Ici t₀, 0 ≤ f t) →
      Tendsto (fun t ↦ w t * f t) atTop (𝓝 0) → f =o[atTop] (fun t ↦ 1 / w t) :=
    fun hw hf hl ↦ isLittleO_one_div_of_tendsto_mul_nonneg
      (eventually_ge_atTop t₀ |>.mono hw) (eventually_ge_atTop t₀ |>.mono hf) hl
  exact ⟨⟨hrate (fun t ht ↦ mul_pos (sq_pos_of_pos (ht₀.trans_le ht)) (hb_pos t ht))
      (fun t ht ↦ moreauEnv_sub_optimalValue_nonneg hΦ ⟨z, hz⟩ (hlam_pos t ht) (x t)) h1_lim,
    hrate (fun t ht ↦ ht₀.trans_le ht) (fun _ _ ↦ norm_nonneg _) h2_lim,
    hrate (fun t ht ↦ mul_pos (ht₀.trans_le ht) (Real.sqrt_pos.mpr (mul_pos (hb_pos t ht)
      (hlam_pos t ht)))) (fun _ _ ↦ norm_nonneg _) h3_lim,
    hrate (fun t ht ↦ mul_pos (sq_pos_of_pos (ht₀.trans_le ht)) (hb_pos t ht))
      (fun t ht ↦ apply_prox_sub_optimalValue_nonneg hΦ hconv hlsc ⟨z, hz⟩ (hlam_pos t ht) (x t))
      h4_lim,
    (hrate (fun t ht ↦ div_pos (mul_pos (ht₀.trans_le ht) (Real.sqrt_pos.mpr (hb_pos t ht)))
      (Real.sqrt_pos.mpr (hlam_pos t ht))) (fun _ _ ↦ norm_nonneg _) h5_lim).congr_right
      fun t ↦ one_div_div _ _⟩, ⟨h1_lim, h2_lim, h3_lim, h4_lim, h5_lim⟩⟩

variable {α : ℝ} {β b lam : ℝ → ℝ} {t₀ : ℝ} {x₀ u₀ : H} {x : ℝ → H}

/-! ### 4. Energy Differential Identity and Lyapunov Inequalities -/

section EnergyDifferential

private lemma energy_ac_and_ae_hasDerivAt_Icc (ht₀ : 0 < t₀)
    (hlam_pos : ∀ t ∈ Set.Ici t₀, 0 < lam t)
    (hlam_ac : ∀ a b', t₀ ≤ a → a ≤ b' → AbsolutelyContinuousOnInterval lam a b')
    (hβ_ac : ∀ a b', t₀ ≤ a → a ≤ b' → AbsolutelyContinuousOnInterval β a b')
    (hw_ac : ∀ a b', t₀ ≤ a → a ≤ b' → AbsolutelyContinuousOnInterval (wFun β b t₀) a b')
    (hx : IsStrongGlobalSolution Φ α β b lam t₀ x₀ u₀ x) (z : H) (c : ℝ)
    {a b' : ℝ} (ha : t₀ ≤ a) (hab' : a ≤ b') :
    AbsolutelyContinuousOnInterval (energy Φ α β b lam t₀ z c x) a b' ∧
      ∀ᵐ t ∂volume.restrict (Set.Icc a b'),
        HasDerivAt (energy Φ α β b lam t₀ z c x)
          ((2 * t * wFun β b t₀ t + t ^ 2 * deriv (wFun β b t₀) t +
              (β t + t * deriv β t) * (α - 1 - c)) *
              (moreauEnv Φ (lam t) (x t) - optimalValue Φ) -
            (t ^ 2 * wFun β b t₀ t + t * β t * (α - 1 - c)) * (deriv lam t / 2) *
              ‖gradMoreau Φ (lam t) (x t)‖ ^ 2 -
            c * t * wFun β b t₀ t * ⟪gradMoreau Φ (lam t) (x t), x t - z⟫_ℝ -
            (α - 1 - c) * t * ‖derivWithin x (Set.Ici t₀) t‖ ^ 2 -
            t ^ 2 * β t * wFun β b t₀ t * ‖gradMoreau Φ (lam t) (x t)‖ ^ 2) t := by
  let v : ℝ → H := derivWithin x (Set.Ici t₀)
  let g : ℝ → H := fun t ↦ gradMoreau Φ (lam t) (x t)
  let w : ℝ → ℝ := wFun β b t₀
  let φ : ℝ → ℝ := fun t ↦ moreauEnv Φ (lam t) (x t) - optimalValue Φ
  let ψ₁ : ℝ → ℝ := fun t ↦ t ^ 2 * w t + (α - 1 - c) * t * β t
  let y : ℝ → H := fun t ↦ c • (x t - z) + t • v t + (t * β t) • g t
  have hv_int : IntervalIntegrable v volume a b' := (hx.continuousOn_derivWithin.mono (by
    rw [Set.uIcc_of_le hab']; exact fun _ ht ↦ ha.trans ht.1)).intervalIntegrable
  have hx_rep : ∀ t ∈ Set.Icc a b', x t = x a + ∫ s in a..t, v s :=
    fun t ht ↦ hx.eq_add_intervalIntegral ha hab' ht
  have hx_sub_rep : ∀ t ∈ Set.Icc a b', x t - z = (x a - z) + ∫ s in a..t, v s :=
    fun t ht ↦ by rw [hx_rep t ht]; abel
  obtain ⟨_, g', hg'_int, hg_rep, hg_deriv⟩ :=
    gradMoreau_comp_ac_and_ae_hasDerivAt_of_eq_add_intervalIntegral hΦ hconv hlsc hab'
      (hlam_ac a b' ha hab') (fun s hs ↦ hlam_pos s (ha.trans hs.1)) hv_int hx_rep
  obtain ⟨hφ_raw_ac, hφ_deriv⟩ :=
    moreauEnv_comp_ac_and_ae_hasDerivAt hΦ hconv hlsc hab' (hlam_ac a b' ha hab')
      (fun s hs ↦ hlam_pos s (ha.trans hs.1)) hv_int hx_rep
  have hφ_ac : AbsolutelyContinuousOnInterval φ a b' :=
    hφ_raw_ac.fun_sub (contDiffOn_const (c := optimalValue Φ)).absolutelyContinuousOnInterval
  have hid_ac : AbsolutelyContinuousOnInterval (fun s : ℝ ↦ s) a b' :=
    contDiffOn_id.absolutelyContinuousOnInterval
  have hψ₁_ac : AbsolutelyContinuousOnInterval ψ₁ a b' :=
    (((contDiffOn_id.pow 2).absolutelyContinuousOnInterval.fun_mul (hw_ac a b' ha hab')).add
      ((hid_ac.const_mul (α - 1 - c)).fun_mul (hβ_ac a b' ha hab'))).congr fun t _ ↦ by
      dsimp only [ψ₁, Pi.add_apply, id_eq]
  have hy₁_rep : ∀ t ∈ Set.Icc a b', c • (x t - z) = c • (x a - z) + ∫ s in a..t, c • v s :=
    fun t ht ↦ by rw [hx_sub_rep t ht, smul_add, intervalIntegral.integral_smul]
  have hy₁'_int : IntervalIntegrable (fun s ↦ c • v s) volume a b' := hv_int.smul c
  obtain ⟨hy₂'_int, hy₂_rep⟩ := bochner_smul_integral_eq_sub hab' hid_ac
    (hx.intervalIntegrable_deriv_derivWithin ha hab')
    (fun t ht ↦ hx.derivWithin_eq_add_intervalIntegral ha hab' ht)
  obtain ⟨hy₃'_int, hy₃_rep⟩ := bochner_smul_integral_eq_sub hab'
    (hid_ac.fun_mul (hβ_ac a b' ha hab')) hg'_int hg_rep
  let y' : ℝ → H := fun s ↦ c • v s + (deriv (fun u : ℝ ↦ u) s • v s + s • deriv v s) +
    (deriv (fun u ↦ u * β u) s • g s + (s * β s) • g' s)
  have hy_rep : ∀ t ∈ Set.Icc a b', y t = y a + ∫ s in a..t, y' s := fun t ht ↦ by
    have hsub := Set.uIcc_subset_uIcc Set.left_mem_uIcc (by rwa [Set.uIcc_of_le hab'])
    dsimp only [y, y']; rw [hy₁_rep t ht, hy₂_rep t ht, hy₃_rep t ht,
      intervalIntegral.integral_add ((hy₁'_int.mono_set hsub).add (hy₂'_int.mono_set hsub))
        (hy₃'_int.mono_set hsub),
      intervalIntegral.integral_add (hy₁'_int.mono_set hsub) (hy₂'_int.mono_set hsub)]; abel
  obtain ⟨hy_sq_ac, hy_sq_deriv⟩ := ac_norm_sq_and_ae_hasDerivAt hab'
    ((hy₁'_int.add hy₂'_int).add hy₃'_int) hy_rep
  obtain ⟨hx_sq_ac, hx_sq_deriv⟩ := ac_norm_sq_and_ae_hasDerivAt hab' hv_int hx_sub_rep
  refine ⟨(((hψ₁_ac.fun_mul hφ_ac).add (hy_sq_ac.const_mul (1 / 2 : ℝ))).add
      (hx_sq_ac.const_mul (c * (α - 1 - c) / 2))).congr fun t _ ↦ by
      dsimp only [Pi.add_apply]; rw [energy_def], ?_⟩
  have hsub_Icc : Set.Icc a b' ⊆ Set.Ici t₀ := fun _ ht ↦ ha.trans ht.1
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_Icc (ae_gt_of_restrict_Ici t₀),
    (MeasureTheory.ae_restrict_iff' measurableSet_Icc).2
      ((hw_ac a b' ha hab').ae_differentiableAt.mono fun t ht _ ↦
        ht (by rwa [Set.uIcc_of_le hab'])),
    (MeasureTheory.ae_restrict_iff' measurableSet_Icc).2
      ((hβ_ac a b' ha hab').ae_differentiableAt.mono fun t ht _ ↦
        ht (by rwa [Set.uIcc_of_le hab'])),
    hφ_deriv, hy_sq_deriv, hx_sq_deriv, hg_deriv,
    ae_restrict_of_ae_restrict_of_subset hsub_Icc hx.ae_hasDerivAt_derivWithin,
    ae_restrict_of_ae_restrict_of_subset hsub_Icc hx.ae_eq_zero] with
    t ht_gt hw_d hβ_d hφ_d hy_d hx_d hg_d _ hode
  have ht_ne := (ht₀.trans ht_gt).ne'
  have hψ₁_d : HasDerivAt ψ₁ (2 * t * w t + t ^ 2 * deriv w t +
      (α - 1 - c) * (β t + t * deriv β t)) t := by
    have ht2_d : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    refine ((ht2_d.mul hw_d.hasDerivAt).add (((hasDerivAt_id' t).const_mul (α - 1 - c)).mul
      hβ_d.hasDerivAt)).congr_deriv (by simp only [mul_one]; ring)
  have hsum_d := ((hψ₁_d.mul (by simpa only [φ] using hφ_d.sub_const (optimalValue Φ))).add
    (hy_d.const_mul (1 / 2 : ℝ))).add (hx_d.const_mul (c * (α - 1 - c) / 2))
  rw [show energy Φ α β b lam t₀ z c x = fun s ↦ ψ₁ s * φ s + (1 / 2 : ℝ) * ‖y s‖ ^ 2 +
      (c * (α - 1 - c) / 2) * ‖x s - z‖ ^ 2 by ext s; rw [energy_def]]
  refine hsum_d.congr_deriv ?_
  have hprod_β : deriv (fun u ↦ u * β u) t = β t + t * deriv β t := by
    simpa only [one_mul, add_comm] using ((hasDerivAt_id' t).fun_mul hβ_d.hasDerivAt).deriv
  have hode_t : t • deriv v t + (t * β t) • deriv g t = -(α • v t + (t * b t) • g t) := by
    have hmul : t • (deriv v t + (α / t) • v t + β t • deriv g t + b t • g t) = 0 := by
      rw [hode, smul_zero]
    simp only [smul_add, smul_smul, mul_div_cancel₀ _ ht_ne] at hmul
    exact eq_neg_of_add_eq_zero_left (by rw [← hmul]; module)
  have hw_rel : β t + t * deriv β t - t * b t = -(t * w t) := by
    dsimp only [w]; rw [wFun_def, derivWithin_Ici_eq_deriv_of_mem_Ioi ht_gt]
    field_simp [ht_ne]; ring
  have hy'_eq : y' t = -((α - 1 - c) • v t + (t * w t) • g t) := by
    dsimp only [y']; rw [deriv_id'', hprod_β, hg_d.deriv.symm]
    calc c • v t + ((1 : ℝ) • v t + t • deriv v t) +
          ((β t + t * deriv β t) • g t + (t * β t) • deriv g t)
      _ = (c + 1) • v t + (t • deriv v t + (t * β t) • deriv g t) +
          (β t + t * deriv β t) • g t := by module
      _ = -((α - 1 - c) • v t) + (β t + t * deriv β t - t * b t) • g t := by rw [hode_t]; module
      _ = -((α - 1 - c) • v t + (t * w t) • g t) := by rw [hw_rel]; module
  have hinner_y : ⟪y t, y' t⟫_ℝ = -(c * (α - 1 - c) * ⟪x t - z, v t⟫_ℝ) -
      c * t * w t * ⟪g t, x t - z⟫_ℝ - (α - 1 - c) * t * ‖v t‖ ^ 2 -
      t ^ 2 * w t * ⟪g t, v t⟫_ℝ - (α - 1 - c) * t * β t * ⟪g t, v t⟫_ℝ -
      t ^ 2 * β t * w t * ‖g t‖ ^ 2 := by
    rw [hy'_eq]; dsimp only [y]; simp only [inner_neg_right, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    rw [real_inner_comm (x t - z) (g t), real_inner_comm (v t) (g t)]; ring
  change (2 * t * w t + t ^ 2 * deriv w t + (α - 1 - c) * (β t + t * deriv β t)) * φ t +
      ψ₁ t * (⟪g t, v t⟫_ℝ - (1 / 2 : ℝ) * ‖g t‖ ^ 2 * deriv lam t) +
      (1 / 2 : ℝ) * (2 * ⟪y t, y' t⟫_ℝ) + (c * (α - 1 - c) / 2) * (2 * ⟪x t - z, v t⟫_ℝ) = _
  rw [show (1 / 2 : ℝ) * (2 * ⟪y t, y' t⟫_ℝ) = ⟪y t, y' t⟫_ℝ by ring, hinner_y]
  dsimp only [ψ₁]; ring

/-- **Energy differential identity (`\eqref{dE}`):** along any strong global solution, `energy` is
locally absolutely continuous on `[t₀, ∞)` and satisfies the exact energy derivative identity
almost everywhere on `[t₀, ∞)`. -/
theorem energy_ac_and_ae_hasDerivAt (ht₀ : 0 < t₀) (hlam_pos : ∀ t ∈ Set.Ici t₀, 0 < lam t)
    (hlam_ac : ∀ a b', t₀ ≤ a → a ≤ b' → AbsolutelyContinuousOnInterval lam a b')
    (hβ_ac : ∀ a b', t₀ ≤ a → a ≤ b' → AbsolutelyContinuousOnInterval β a b')
    (hw_ac : ∀ a b', t₀ ≤ a → a ≤ b' → AbsolutelyContinuousOnInterval (wFun β b t₀) a b')
    (hx : IsStrongGlobalSolution Φ α β b lam t₀ x₀ u₀ x) (z : H) (c : ℝ) :
    (∀ a b', t₀ ≤ a → a ≤ b' →
      AbsolutelyContinuousOnInterval (energy Φ α β b lam t₀ z c x) a b') ∧
      ∀ᵐ t ∂volume.restrict (Set.Ici t₀),
        HasDerivAt (energy Φ α β b lam t₀ z c x)
          ((2 * t * wFun β b t₀ t + t ^ 2 * deriv (wFun β b t₀) t +
              (β t + t * deriv β t) * (α - 1 - c)) *
              (moreauEnv Φ (lam t) (x t) - optimalValue Φ) -
            (t ^ 2 * wFun β b t₀ t + t * β t * (α - 1 - c)) * (deriv lam t / 2) *
              ‖gradMoreau Φ (lam t) (x t)‖ ^ 2 -
            c * t * wFun β b t₀ t * ⟪gradMoreau Φ (lam t) (x t), x t - z⟫_ℝ -
            (α - 1 - c) * t * ‖derivWithin x (Set.Ici t₀) t‖ ^ 2 -
            t ^ 2 * β t * wFun β b t₀ t * ‖gradMoreau Φ (lam t) (x t)‖ ^ 2) t :=
  ⟨fun _ _ ha hab' ↦ (energy_ac_and_ae_hasDerivAt_Icc hΦ hconv hlsc ht₀ hlam_pos hlam_ac hβ_ac
      hw_ac hx z c ha hab').1,
    ae_Ici_of_ae_Icc fun n ↦ (energy_ac_and_ae_hasDerivAt_Icc hΦ hconv hlsc ht₀ hlam_pos hlam_ac
      hβ_ac hw_ac hx z c le_rfl (by linarith [Nat.cast_nonneg (α := ℝ) n])).2⟩

/-- **First Lyapunov differential inequality (`\eqref{LF_0}`):** applying the convex subgradient
inequality at a minimizer `z ∈ argminSet Φ` when `0 ≤ c` and `0 ≤ wFun β b t₀`. -/
theorem lyapunov_LF0 (ht₀ : 0 < t₀) (hlam_pos : ∀ t ∈ Set.Ici t₀, 0 < lam t)
    (hlam_ac : ∀ a b', t₀ ≤ a → a ≤ b' → AbsolutelyContinuousOnInterval lam a b')
    (hβ_ac : ∀ a b', t₀ ≤ a → a ≤ b' → AbsolutelyContinuousOnInterval β a b')
    (hw_ac : ∀ a b', t₀ ≤ a → a ≤ b' → AbsolutelyContinuousOnInterval (wFun β b t₀) a b')
    (hx : IsStrongGlobalSolution Φ α β b lam t₀ x₀ u₀ x) {z : H} (hz : z ∈ argminSet Φ)
    {c : ℝ} (hc_nn : 0 ≤ c) (hw_nn : ∀ t ∈ Set.Ici t₀, 0 ≤ wFun β b t₀ t) :
    ∀ᵐ t ∂volume.restrict (Set.Ici t₀),
      deriv (energy Φ α β b lam t₀ z c x) t ≤
        ((2 - c) * t * wFun β b t₀ t + t ^ 2 * deriv (wFun β b t₀) t +
            (β t + t * deriv β t) * (α - 1 - c)) *
            (moreauEnv Φ (lam t) (x t) - optimalValue Φ) -
          ((t ^ 2 * wFun β b t₀ t + t * β t * (α - 1 - c)) * (deriv lam t / 2) +
              t ^ 2 * β t * wFun β b t₀ t) * ‖gradMoreau Φ (lam t) (x t)‖ ^ 2 -
          (α - 1 - c) * t * ‖derivWithin x (Set.Ici t₀) t‖ ^ 2 := by
  filter_upwards [(energy_ac_and_ae_hasDerivAt hΦ hconv hlsc ht₀ hlam_pos hlam_ac hβ_ac hw_ac hx
    z c).2, MeasureTheory.ae_restrict_mem measurableSet_Ici] with t hdt ht
  have hmul := mul_le_mul_of_nonneg_left
    (moreauEnv_sub_optimalValue_le_inner_gradMoreau hΦ hconv hlsc (hlam_pos t ht) hz (x t))
    (mul_nonneg (mul_nonneg hc_nn (ht₀.trans_le ht).le) (hw_nn t ht))
  rw [hdt.deriv]; linarith

/-- **Second Lyapunov differential inequality (`\eqref{LF}`):** dropping the nonpositive velocity
dissipation term `-(α - 1 - c) * t * ‖v t‖ ^ 2` when `c ≤ α - 1`. -/
theorem lyapunov_LF (ht₀ : 0 < t₀) (hlam_pos : ∀ t ∈ Set.Ici t₀, 0 < lam t)
    (hlam_ac : ∀ a b', t₀ ≤ a → a ≤ b' → AbsolutelyContinuousOnInterval lam a b')
    (hβ_ac : ∀ a b', t₀ ≤ a → a ≤ b' → AbsolutelyContinuousOnInterval β a b')
    (hw_ac : ∀ a b', t₀ ≤ a → a ≤ b' → AbsolutelyContinuousOnInterval (wFun β b t₀) a b')
    (hx : IsStrongGlobalSolution Φ α β b lam t₀ x₀ u₀ x) {z : H} (hz : z ∈ argminSet Φ)
    {c : ℝ} (hc_nn : 0 ≤ c) (hc_le : c ≤ α - 1)
    (hw_nn : ∀ t ∈ Set.Ici t₀, 0 ≤ wFun β b t₀ t) :
    ∀ᵐ t ∂volume.restrict (Set.Ici t₀), deriv (energy Φ α β b lam t₀ z c x) t ≤
      ((2 - c) * t * wFun β b t₀ t + t ^ 2 * deriv (wFun β b t₀) t +
          (β t + t * deriv β t) * (α - 1 - c)) *
          (moreauEnv Φ (lam t) (x t) - optimalValue Φ) -
        ((t ^ 2 * wFun β b t₀ t + t * β t * (α - 1 - c)) * (deriv lam t / 2) +
            t ^ 2 * β t * wFun β b t₀ t) * ‖gradMoreau Φ (lam t) (x t)‖ ^ 2 := by
  filter_upwards [lyapunov_LF0 hΦ hconv hlsc ht₀ hlam_pos hlam_ac hβ_ac hw_ac hx hz hc_nn hw_nn,
    MeasureTheory.ae_restrict_mem measurableSet_Ici] with t ht_le ht
  linarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr hc_le) (ht₀.trans_le ht).le)
    (sq_nonneg ‖derivWithin x (Set.Ici t₀) t‖)]

/-- **Shifted Lyapunov differential inequality (`\eqref{LF_1}`):** specialization of
`\eqref{LF_0}` to `c = α - 1 - ε` rewritten using `β t + t * deriv β t = t * (b t - w t)`. -/
theorem lyapunov_LF1 {ε : ℝ} (ht₀ : 0 < t₀) (hlam_pos : ∀ t ∈ Set.Ici t₀, 0 < lam t)
    (hlam_ac : ∀ a b', t₀ ≤ a → a ≤ b' → AbsolutelyContinuousOnInterval lam a b')
    (hβ_ac : ∀ a b', t₀ ≤ a → a ≤ b' → AbsolutelyContinuousOnInterval β a b')
    (hw_ac : ∀ a b', t₀ ≤ a → a ≤ b' → AbsolutelyContinuousOnInterval (wFun β b t₀) a b')
    (hx : IsStrongGlobalSolution Φ α β b lam t₀ x₀ u₀ x) {z : H} (hz : z ∈ argminSet Φ)
    (hε_le : ε ≤ α - 1) (hw_nn : ∀ t ∈ Set.Ici t₀, 0 ≤ wFun β b t₀ t) :
    ∀ᵐ t ∂volume.restrict (Set.Ici t₀), deriv (energy Φ α β b lam t₀ z (α - 1 - ε) x) t ≤
      -t * ((α - 3) * wFun β b t₀ t - t * deriv (wFun β b t₀) t - ε * b t) *
          (moreauEnv Φ (lam t) (x t) - optimalValue Φ) -
        ((t ^ 2 * wFun β b t₀ t + ε * t * β t) * (deriv lam t / 2) +
            t ^ 2 * β t * wFun β b t₀ t) * ‖gradMoreau Φ (lam t) (x t)‖ ^ 2 -
        ε * t * ‖derivWithin x (Set.Ici t₀) t‖ ^ 2 := by
  filter_upwards [lyapunov_LF0 hΦ hconv hlsc ht₀ hlam_pos hlam_ac hβ_ac hw_ac hx hz
    (c := α - 1 - ε) (sub_nonneg.mpr hε_le) hw_nn, ae_gt_of_restrict_Ici t₀] with t ht_le ht_gt
  have hw_rel : β t + t * deriv β t = t * b t - t * wFun β b t₀ t := by
    rw [wFun_def, derivWithin_Ici_eq_deriv_of_mem_Ioi ht_gt]
    field_simp [(ht₀.trans ht_gt).ne']; ring
  rw [show α - 1 - (α - 1 - ε) = ε by ring, hw_rel] at ht_le; exact ht_le.trans_eq (by ring)

/-- **Split Lyapunov inequality at `c = α - 1` (`\eqref{dE_1}`):** isolates the weighted
subgradient inner product `-ε * t * w t * ⟪gradMoreau Φ (lam t) (x t), x t - z⟫_ℝ`. -/
theorem lyapunov_dE1 {ε : ℝ} (ht₀ : 0 < t₀) (hlam_mono : MonotoneOn lam (Set.Ici t₀))
    (hlam_pos : ∀ t ∈ Set.Ici t₀, 0 < lam t)
    (hlam_ac : ∀ a b', t₀ ≤ a → a ≤ b' → AbsolutelyContinuousOnInterval lam a b')
    (hβ_nn : ∀ t ∈ Set.Ici t₀, 0 ≤ β t)
    (hβ_ac : ∀ a b', t₀ ≤ a → a ≤ b' → AbsolutelyContinuousOnInterval β a b')
    (hw_nn : ∀ t ∈ Set.Ici t₀, 0 ≤ wFun β b t₀ t)
    (hw_ac : ∀ a b', t₀ ≤ a → a ≤ b' → AbsolutelyContinuousOnInterval (wFun β b t₀) a b')
    (hx : IsStrongGlobalSolution Φ α β b lam t₀ x₀ u₀ x) {z : H} (hz : z ∈ argminSet Φ)
    (hε_le : ε ≤ α - 1) :
    ∀ᵐ t ∂volume.restrict (Set.Ici t₀), deriv (energy Φ α β b lam t₀ z (α - 1) x) t ≤
      (t ^ 2 * deriv (wFun β b t₀) t - (α - 3 - ε) * t * wFun β b t₀ t) *
          (moreauEnv Φ (lam t) (x t) - optimalValue Φ) -
        ε * t * wFun β b t₀ t * ⟪gradMoreau Φ (lam t) (x t), x t - z⟫_ℝ := by
  filter_upwards [(energy_ac_and_ae_hasDerivAt hΦ hconv hlsc ht₀ hlam_pos hlam_ac hβ_ac hw_ac hx z
    (α - 1)).2, ae_gt_of_restrict_Ici t₀] with t hdt ht_gt
  have ht := ht_gt.le; have hlam'_nn := deriv_nonneg_of_monotoneOn_Ici hlam_mono ht_gt
  have hmul := mul_le_mul_of_nonneg_left (moreauEnv_sub_optimalValue_le_inner_gradMoreau hΦ hconv
    hlsc (hlam_pos t ht) hz (x t)) (mul_nonneg (mul_nonneg (sub_nonneg.mpr hε_le)
    (ht₀.trans ht_gt).le) (hw_nn t ht))
  have hw_nn' := hw_nn t ht; have hβ_nn' := hβ_nn t ht
  have hg1_nn : 0 ≤ t ^ 2 * wFun β b t₀ t * (deriv lam t / 2) *
      ‖gradMoreau Φ (lam t) (x t)‖ ^ 2 := by positivity
  have hg2_nn : 0 ≤ t ^ 2 * β t * wFun β b t₀ t * ‖gradMoreau Φ (lam t) (x t)‖ ^ 2 := by positivity
  rw [hdt.deriv]; simp only [sub_self, mul_zero, add_zero, zero_mul, sub_zero] at *; linarith

end EnergyDifferential

/-! ### 5. Theorem 2 and Lemma 3: Energy Decay and Integrability Estimates -/

section Theorem2AndLemma3

private lemma ac_bundle_of_as1 (ht₀ : 0 < t₀) (hlam_mono : MonotoneOn lam (Set.Ici t₀))
    (hlam_diff : DifferentiableOn ℝ lam (Set.Ici t₀)) (hlam_pos : ∀ t ∈ Set.Ici t₀, 0 < lam t)
    (hβ_diff : DifferentiableOn ℝ β (Set.Ici t₀)) (hβ_nn : ∀ t ∈ Set.Ici t₀, 0 ≤ β t)
    (hb_cont : ContinuousOn b (Set.Ici t₀))
    (hw_diff : DifferentiableOn ℝ (wFun β b t₀) (Set.Ici t₀))
    (htbbeta : ∀ t ∈ Set.Ici t₀, 0 < wFun β b t₀ t) (has1 : ∀ t ∈ Set.Ici t₀,
      0 ≤ (α - 3) * wFun β b t₀ t - t * derivWithin (wFun β b t₀) (Set.Ici t₀) t)
    (hx : IsStrongGlobalSolution Φ α β b lam t₀ x₀ u₀ x) (z : H) (c : ℝ) :
    (∀ a b', t₀ ≤ a → a ≤ b' → AbsolutelyContinuousOnInterval lam a b') ∧
      (∀ a b', t₀ ≤ a → a ≤ b' → AbsolutelyContinuousOnInterval β a b') ∧
      (∀ a b', t₀ ≤ a → a ≤ b' → AbsolutelyContinuousOnInterval (wFun β b t₀) a b') ∧
      (∀ a b', t₀ ≤ a → a ≤ b' →
        AbsolutelyContinuousOnInterval (energy Φ α β b lam t₀ z c x) a b') := by
  have hlam_ac := ODE.absolutelyContinuousOnInterval_of_monotoneOn_differentiableOn_Ici
    hlam_mono hlam_diff
  have hβ_ac := absolutelyContinuousOnInterval_beta ht₀ hβ_diff hβ_nn hb_cont htbbeta
  have hw_ac := absolutelyContinuousOnInterval_wFun ht₀ hw_diff has1
  exact ⟨hlam_ac, hβ_ac, hw_ac,
    (energy_ac_and_ae_hasDerivAt hΦ hconv hlsc ht₀ hlam_pos hlam_ac hβ_ac hw_ac hx z c).1⟩

/-- **Theorem 2(i) at `c = α - 1`:** under `1 ≤ α`, `\eqref{tbbeta}`, and `\eqref{As_1}`,
the energy $E_{\alpha - 1}$ is antitone on $[t_0, \infty)$ with a.e. nonpositive derivative. -/
theorem theorem2_i_alpha_sub_one (hα : 1 ≤ α) (ht₀ : 0 < t₀) (hlam_mono : MonotoneOn lam
      (Set.Ici t₀)) (hlam_diff : DifferentiableOn ℝ lam (Set.Ici t₀)) (hlam_pos : ∀ t ∈
      Set.Ici t₀, 0 < lam t) (hβ_diff : DifferentiableOn ℝ β (Set.Ici t₀)) (hβ_nn : ∀ t ∈
      Set.Ici t₀, 0 ≤ β t) (hb_cont : ContinuousOn b (Set.Ici t₀)) (hw_diff : DifferentiableOn ℝ
      (wFun β b t₀) (Set.Ici t₀)) (htbbeta : ∀ t ∈ Set.Ici t₀, 0 < wFun β b t₀ t) (has1 : ∀ t ∈
      Set.Ici t₀, 0 ≤ (α - 3) * wFun β b t₀ t - t * derivWithin (wFun β b t₀) (Set.Ici t₀) t)
    {z : H} (hz : z ∈ argminSet Φ) (hx : IsStrongGlobalSolution Φ α β b lam t₀ x₀ u₀ x) :
    AntitoneOn (energy Φ α β b lam t₀ z (α - 1) x) (Set.Ici t₀) ∧
      ∀ᵐ t ∂volume.restrict (Set.Ici t₀), deriv (energy Φ α β b lam t₀ z (α - 1) x) t ≤ 0 := by
  obtain ⟨hlam_ac, hβ_ac, hw_ac, hE_ac⟩ := ac_bundle_of_as1 hΦ hconv hlsc ht₀ hlam_mono
    hlam_diff hlam_pos hβ_diff hβ_nn hb_cont hw_diff htbbeta has1 hx z (α - 1)
  have hderiv_le : ∀ᵐ t ∂volume.restrict (Set.Ici t₀),
      deriv (energy Φ α β b lam t₀ z (α - 1) x) t ≤ 0 := by
    filter_upwards [lyapunov_LF hΦ hconv hlsc ht₀ hlam_pos hlam_ac hβ_ac hw_ac hx hz
      (sub_nonneg.mpr hα) le_rfl (fun t ht ↦ (htbbeta t ht).le),
      ae_gt_of_restrict_Ici t₀] with t ht_le ht_gt
    have ht := ht_gt.le; have hlam'_nn := deriv_nonneg_of_monotoneOn_Ici hlam_mono ht_gt
    have hcoeff_le : (2 - (α - 1)) * t * wFun β b t₀ t + t ^ 2 * deriv (wFun β b t₀) t ≤ 0 := by
      rw [← derivWithin_Ici_eq_deriv_of_mem_Ioi ht_gt]
      linarith [mul_nonneg (ht₀.trans ht_gt).le (has1 t ht)]
    have h1 := mul_nonpos_of_nonpos_of_nonneg hcoeff_le
      (moreauEnv_sub_optimalValue_nonneg hΦ ⟨z, hz⟩ (hlam_pos t ht) (x t))
    have hw_nn := (htbbeta t ht).le; have hβ_nn' := hβ_nn t ht
    have h2 : 0 ≤ (t ^ 2 * wFun β b t₀ t * (deriv lam t / 2) + t ^ 2 * β t * wFun β b t₀ t) *
        ‖gradMoreau Φ (lam t) (x t)‖ ^ 2 := by positivity
    simp only [sub_self, mul_zero, add_zero] at ht_le; linarith
  exact ⟨antitoneOn_of_locally_ac_ae_deriv_nonpos hE_ac hderiv_le, hderiv_le⟩

/-- **Theorem 2(i) under `\eqref{As_2}` (repaired range):** under `\eqref{tbbeta}`,
`\eqref{As_2}`, and `0 ≤ b t`, for every `c ∈ Set.Icc (α - 1 - ε) (α - 1)`, the energy $E_c$
is antitone on $[t_0, \infty)$ with a.e. nonpositive derivative. -/
theorem theorem2_i_of_as2 {ε : ℝ} (ht₀ : 0 < t₀) (hlam_mono : MonotoneOn lam (Set.Ici t₀))
    (hlam_diff : DifferentiableOn ℝ lam (Set.Ici t₀)) (hlam_pos : ∀ t ∈ Set.Ici t₀, 0 < lam t)
    (hβ_diff : DifferentiableOn ℝ β (Set.Ici t₀)) (hβ_nn : ∀ t ∈ Set.Ici t₀, 0 ≤ β t)
    (hb_cont : ContinuousOn b (Set.Ici t₀)) (hb_nn : ∀ t ∈ Set.Ici t₀, 0 ≤ b t)
    (hw_diff : DifferentiableOn ℝ (wFun β b t₀) (Set.Ici t₀)) (htbbeta : ∀ t ∈ Set.Ici t₀,
      0 < wFun β b t₀ t) (hε : ε ∈ Set.Ioo 0 (α - 1)) (has2 : ∀ t ∈ Set.Ici t₀,
      ε * b t ≤ (α - 3) * wFun β b t₀ t - t * derivWithin (wFun β b t₀) (Set.Ici t₀) t)
    {z : H} (hz : z ∈ argminSet Φ) (hx : IsStrongGlobalSolution Φ α β b lam t₀ x₀ u₀ x)
    {c : ℝ} (hc : c ∈ Set.Icc (α - 1 - ε) (α - 1)) :
    AntitoneOn (energy Φ α β b lam t₀ z c x) (Set.Ici t₀) ∧
      ∀ᵐ t ∂volume.restrict (Set.Ici t₀), deriv (energy Φ α β b lam t₀ z c x) t ≤ 0 := by
  obtain ⟨hlam_ac, hβ_ac, hw_ac, hE_ac⟩ := ac_bundle_of_as1 hΦ hconv hlsc ht₀ hlam_mono
    hlam_diff hlam_pos hβ_diff hβ_nn hb_cont hw_diff htbbeta
    (has1_of_as2 hε.1.le hb_nn has2) hx z c
  have hderiv_le : ∀ᵐ t ∂volume.restrict (Set.Ici t₀),
      deriv (energy Φ α β b lam t₀ z c x) t ≤ 0 := by
    filter_upwards [lyapunov_LF hΦ hconv hlsc ht₀ hlam_pos hlam_ac hβ_ac hw_ac hx hz
      (by linarith [hε.2, hc.1]) hc.2 fun t ht ↦ (htbbeta t ht).le,
      ae_gt_of_restrict_Ici t₀] with t ht_le ht_gt
    have ht := ht_gt.le; have ht_pos := ht₀.trans ht_gt
    have hw_rel : β t + t * deriv β t = t * b t - t * wFun β b t₀ t := by
      rw [wFun_def, derivWithin_Ici_eq_deriv_of_mem_Ioi ht_gt]; field_simp [ht_pos.ne']; ring
    have hlam'_nn := deriv_nonneg_of_monotoneOn_Ici hlam_mono ht_gt
    have hcoeff_eq : (2 - c) * t * wFun β b t₀ t + t ^ 2 * deriv (wFun β b t₀) t +
        (β t + t * deriv β t) * (α - 1 - c) =
        -t * ((α - 3) * wFun β b t₀ t - t * derivWithin (wFun β b t₀) (Set.Ici t₀) t -
          (α - 1 - c) * b t) := by rw [hw_rel, derivWithin_Ici_eq_deriv_of_mem_Ioi ht_gt]; ring
    have hinner_nn : 0 ≤ (α - 3) * wFun β b t₀ t -
        t * derivWithin (wFun β b t₀) (Set.Ici t₀) t - (α - 1 - c) * b t := by
      linarith [has2 t ht, mul_nonneg (show 0 ≤ ε - (α - 1 - c) by linarith [hc.1]) (hb_nn t ht)]
    have h1 := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr ht_pos.le) hinner_nn)
      (moreauEnv_sub_optimalValue_nonneg hΦ ⟨z, hz⟩ (hlam_pos t ht) (x t))
    have h2 : 0 ≤ ((t ^ 2 * wFun β b t₀ t + t * β t * (α - 1 - c)) * (deriv lam t / 2) +
        t ^ 2 * β t * wFun β b t₀ t) * ‖gradMoreau Φ (lam t) (x t)‖ ^ 2 := by
      have hw_nn := (htbbeta t ht).le; have hβ_nn' := hβ_nn t ht
      have hδ_nn : 0 ≤ α - 1 - c := sub_nonneg.mpr hc.2; positivity
    rw [← hcoeff_eq] at h1; linarith
  exact ⟨antitoneOn_of_locally_ac_ae_deriv_nonpos hE_ac hderiv_le, hderiv_le⟩

/-- **Theorem 2(ii) (`\eqref{R}`):** $O(1 / (t^2 w(t)))$ upper bound on the Moreau envelope
surplus $\Phi_{\lambda(t)}(x(t)) - \Phi^*$ for all $t \ge t_0$. -/
theorem moreauEnv_sub_optimalValue_le_energy_div (hα : 1 ≤ α) (ht₀ : 0 < t₀)
    (hlam_mono : MonotoneOn lam (Set.Ici t₀)) (hlam_diff : DifferentiableOn ℝ lam (Set.Ici t₀))
    (hlam_pos : ∀ t ∈ Set.Ici t₀, 0 < lam t) (hβ_diff : DifferentiableOn ℝ β (Set.Ici t₀))
    (hβ_nn : ∀ t ∈ Set.Ici t₀, 0 ≤ β t) (hb_cont : ContinuousOn b (Set.Ici t₀))
    (hw_diff : DifferentiableOn ℝ (wFun β b t₀) (Set.Ici t₀)) (htbbeta : ∀ t ∈ Set.Ici t₀,
      0 < wFun β b t₀ t) (has1 : ∀ t ∈ Set.Ici t₀, 0 ≤ (α - 3) * wFun β b t₀ t -
      t * derivWithin (wFun β b t₀) (Set.Ici t₀) t) {z : H} (hz : z ∈ argminSet Φ)
    (hx : IsStrongGlobalSolution Φ α β b lam t₀ x₀ u₀ x) {t : ℝ} (ht : t ∈ Set.Ici t₀) :
    moreauEnv Φ (lam t) (x t) - optimalValue Φ ≤
      energy Φ α β b lam t₀ z (α - 1) x t₀ / (t ^ 2 * wFun β b t₀ t) := by
  have hle := (theorem2_i_alpha_sub_one hΦ hconv hlsc hα ht₀ hlam_mono hlam_diff hlam_pos
    hβ_diff hβ_nn hb_cont hw_diff htbbeta has1 hz hx).1 le_rfl ht ht
  have hden_pos := mul_pos (sq_pos_of_pos (ht₀.trans_le ht)) (htbbeta t ht)
  have hE_eq : energy Φ α β b lam t₀ z (α - 1) x t =
      t ^ 2 * wFun β b t₀ t * (moreauEnv Φ (lam t) (x t) - optimalValue Φ) +
        (1 / 2 : ℝ) * ‖(α - 1) • (x t - z) + t • derivWithin x (Set.Ici t₀) t +
          (t * β t) • gradMoreau Φ (lam t) (x t)‖ ^ 2 := by rw [energy_def, sub_self]; ring
  rw [le_div_iff₀' hden_pos]
  linarith [hE_eq, show (0 : ℝ) ≤ (1 / 2 : ℝ) * ‖(α - 1) • (x t - z) +
    t • derivWithin x (Set.Ici t₀) t + (t * β t) • gradMoreau Φ (lam t) (x t)‖ ^ 2 by positivity]

/-- **Theorem 2(iii) (`\eqref{I}`):** integrability on $(t_0, \infty)$ of
$\bigl(t^2 w(t) \frac{\dot\lambda(t)}{2} + t^2 \beta(t) w(t)\bigr)
\|\nabla \Phi_{\lambda(t)}(x(t))\|^2$. -/
theorem integrableOn_gradMoreau_norm_sq (hα : 1 ≤ α) (ht₀ : 0 < t₀)
    (hlam_mono : MonotoneOn lam (Set.Ici t₀)) (hlam_diff : DifferentiableOn ℝ lam (Set.Ici t₀))
    (hlam_pos : ∀ t ∈ Set.Ici t₀, 0 < lam t) (hβ_diff : DifferentiableOn ℝ β (Set.Ici t₀))
    (hβ_nn : ∀ t ∈ Set.Ici t₀, 0 ≤ β t) (hb_cont : ContinuousOn b (Set.Ici t₀))
    (hw_diff : DifferentiableOn ℝ (wFun β b t₀) (Set.Ici t₀)) (htbbeta : ∀ t ∈ Set.Ici t₀,
      0 < wFun β b t₀ t) (has1 : ∀ t ∈ Set.Ici t₀, 0 ≤ (α - 3) * wFun β b t₀ t -
      t * derivWithin (wFun β b t₀) (Set.Ici t₀) t) {z : H} (hz : z ∈ argminSet Φ)
    (hx : IsStrongGlobalSolution Φ α β b lam t₀ x₀ u₀ x) :
    IntegrableOn (fun t ↦ (t ^ 2 * wFun β b t₀ t * (derivWithin lam (Set.Ici t₀) t / 2) +
        t ^ 2 * β t * wFun β b t₀ t) * ‖gradMoreau Φ (lam t) (x t)‖ ^ 2) (Set.Ioi t₀) := by
  obtain ⟨hlam_ac, hβ_ac, hw_ac, hE_ac⟩ := ac_bundle_of_as1 hΦ hconv hlsc ht₀ hlam_mono
    hlam_diff hlam_pos hβ_diff hβ_nn hb_cont hw_diff htbbeta has1 hx z (α - 1)
  have hg_cont := continuousOn_gradMoreau_comp hΦ hconv hlsc hlam_diff.continuousOn hlam_pos
    hx.continuousOn
  let f : ℝ → ℝ := fun t ↦ (t ^ 2 * wFun β b t₀ t * (derivWithin lam (Set.Ici t₀) t / 2) +
      t ^ 2 * β t * wFun β b t₀ t) * ‖gradMoreau Φ (lam t) (x t)‖ ^ 2
  have hf_int : ∀ b', t₀ ≤ b' → IntervalIntegrable f volume t₀ b' := fun b' hb' ↦ by
    have hc1 : ContinuousOn (fun t ↦ t ^ 2 * wFun β b t₀ t / 2 *
        ‖gradMoreau Φ (lam t) (x t)‖ ^ 2) (Set.Ici t₀) :=
      (((continuousOn_pow 2).mul hw_diff.continuousOn).div_const 2).mul (hg_cont.norm.pow 2)
    have hc2 : ContinuousOn (fun t ↦ t ^ 2 * β t * wFun β b t₀ t *
        ‖gradMoreau Φ (lam t) (x t)‖ ^ 2) (Set.Ici t₀) :=
      (((continuousOn_pow 2).mul hβ_diff.continuousOn).mul hw_diff.continuousOn).mul
        (hg_cont.norm.pow 2)
    exact ((intervalIntegrable_derivWithin_ac_mul_cont hb' (hlam_ac t₀ b' le_rfl hb') hc1).add
      (intervalIntegrable_cont_Icc hb' hc2)).congr fun t _ ↦ by dsimp only [f]; ring
  have hf_nn : ∀ᵐ t ∂volume.restrict (Set.Ioi t₀), 0 ≤ f t :=
    (MeasureTheory.ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ by
      have hlam'_nn := hlam_mono.derivWithin_nonneg (x := t); have hw_nn := (htbbeta t ht.le).le
      have hβ_nn' := hβ_nn t ht.le; have ht_nn := (ht₀.trans ht).le; dsimp only [f]; positivity
  have hderiv_add : ∀ᵐ t ∂volume.restrict (Set.Ici t₀),
      deriv (energy Φ α β b lam t₀ z (α - 1) x) t + f t ≤ 0 := by
    filter_upwards [lyapunov_LF hΦ hconv hlsc ht₀ hlam_pos hlam_ac hβ_ac hw_ac hx hz
      (sub_nonneg.mpr hα) le_rfl (fun t ht ↦ (htbbeta t ht).le),
      ae_gt_of_restrict_Ici t₀] with t ht_le ht_gt
    have ht := ht_gt.le
    have hcoeff_le : (2 - (α - 1)) * t * wFun β b t₀ t + t ^ 2 * deriv (wFun β b t₀) t ≤ 0 := by
      rw [← derivWithin_Ici_eq_deriv_of_mem_Ioi ht_gt]
      linarith [mul_nonneg (ht₀.trans ht_gt).le (has1 t ht)]
    have h1 := mul_nonpos_of_nonpos_of_nonneg hcoeff_le
      (moreauEnv_sub_optimalValue_nonneg hΦ ⟨z, hz⟩ (hlam_pos t ht) (x t))
    simp only [sub_self, mul_zero, add_zero] at ht_le
    dsimp only [f]; rw [derivWithin_Ici_eq_deriv_of_mem_Ioi ht_gt]; linarith
  exact integrableOn_Ioi_of_ae_deriv_add_le_zero hE_ac
    (fun t ht ↦ energy_nonneg hΦ ⟨z, hz⟩ (ht₀.trans_le ht).le (htbbeta t ht).le (hβ_nn t ht)
      (hlam_pos t ht) ⟨sub_nonneg.mpr hα, le_rfl⟩) hf_int hf_nn hderiv_add

/-- **Theorem 2(iv) (`\eqref{I_1}`):** integrability on $(t_0, \infty)$ of
$\bigl((\alpha - 3) t w(t) - t^2 \dot w(t)\bigr) (\Phi_{\lambda(t)}(x(t)) - \Phi^*)$. -/
theorem integrableOn_wFun_moreauEnv_sub (hα : 1 ≤ α) (ht₀ : 0 < t₀)
    (hlam_mono : MonotoneOn lam (Set.Ici t₀)) (hlam_diff : DifferentiableOn ℝ lam (Set.Ici t₀))
    (hlam_pos : ∀ t ∈ Set.Ici t₀, 0 < lam t) (hβ_diff : DifferentiableOn ℝ β (Set.Ici t₀))
    (hβ_nn : ∀ t ∈ Set.Ici t₀, 0 ≤ β t) (hb_cont : ContinuousOn b (Set.Ici t₀))
    (hw_diff : DifferentiableOn ℝ (wFun β b t₀) (Set.Ici t₀)) (htbbeta : ∀ t ∈ Set.Ici t₀,
      0 < wFun β b t₀ t) (has1 : ∀ t ∈ Set.Ici t₀, 0 ≤ (α - 3) * wFun β b t₀ t -
      t * derivWithin (wFun β b t₀) (Set.Ici t₀) t) {z : H} (hz : z ∈ argminSet Φ)
    (hx : IsStrongGlobalSolution Φ α β b lam t₀ x₀ u₀ x) :
    IntegrableOn (fun t ↦ ((α - 3) * t * wFun β b t₀ t -
        t ^ 2 * derivWithin (wFun β b t₀) (Set.Ici t₀) t) *
        (moreauEnv Φ (lam t) (x t) - optimalValue Φ)) (Set.Ioi t₀) := by
  obtain ⟨hlam_ac, hβ_ac, hw_ac, hE_ac⟩ := ac_bundle_of_as1 hΦ hconv hlsc ht₀ hlam_mono
    hlam_diff hlam_pos hβ_diff hβ_nn hb_cont hw_diff htbbeta has1 hx z (α - 1)
  let φ : ℝ → ℝ := fun t ↦ moreauEnv Φ (lam t) (x t) - optimalValue Φ
  have hφ_cont := continuousOn_moreauEnv_comp hΦ hconv hlsc hlam_pos hlam_ac hx
  let f : ℝ → ℝ := fun t ↦
    ((α - 3) * t * wFun β b t₀ t - t ^ 2 * derivWithin (wFun β b t₀) (Set.Ici t₀) t) * φ t
  have hf_int : ∀ b', t₀ ≤ b' → IntervalIntegrable f volume t₀ b' := fun b' hb' ↦ by
    have hc1 : ContinuousOn (fun t ↦ (α - 3) * t * wFun β b t₀ t * φ t) (Set.Ici t₀) :=
      ((continuousOn_const.mul continuousOn_id).mul hw_diff.continuousOn).mul hφ_cont
    have hc2 : ContinuousOn (fun t ↦ -(t ^ 2 * φ t)) (Set.Ici t₀) :=
      ((continuousOn_pow 2).mul hφ_cont).neg
    exact ((intervalIntegrable_cont_Icc hb' hc1).add
      (intervalIntegrable_derivWithin_ac_mul_cont hb' (hw_ac t₀ b' le_rfl hb') hc2)).congr
      fun t _ ↦ by dsimp only [f]; ring
  have hf_nn : ∀ᵐ t ∂volume.restrict (Set.Ioi t₀), 0 ≤ f t :=
    (MeasureTheory.ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ mul_nonneg
      (by linarith [mul_nonneg (ht₀.trans ht).le (has1 t ht.le)])
      (moreauEnv_sub_optimalValue_nonneg hΦ ⟨z, hz⟩ (hlam_pos t ht.le) (x t))
  have hderiv_add : ∀ᵐ t ∂volume.restrict (Set.Ici t₀),
      deriv (energy Φ α β b lam t₀ z (α - 1) x) t + f t ≤ 0 := by
    filter_upwards [lyapunov_LF hΦ hconv hlsc ht₀ hlam_pos hlam_ac hβ_ac hw_ac hx hz
      (sub_nonneg.mpr hα) le_rfl (fun t ht ↦ (htbbeta t ht).le),
      ae_gt_of_restrict_Ici t₀] with t ht_le ht_gt
    have ht := ht_gt.le; have hlam'_nn := deriv_nonneg_of_monotoneOn_Ici hlam_mono ht_gt
    have hw_nn := (htbbeta t ht).le; have hβ_nn' := hβ_nn t ht; have ht_nn := (ht₀.trans ht_gt).le
    have h2 : 0 ≤ (t ^ 2 * wFun β b t₀ t * (deriv lam t / 2) + t ^ 2 * β t * wFun β b t₀ t) *
        ‖gradMoreau Φ (lam t) (x t)‖ ^ 2 := by positivity
    simp only [sub_self, mul_zero, add_zero] at ht_le
    dsimp only [f, φ]; rw [derivWithin_Ici_eq_deriv_of_mem_Ioi ht_gt]; linarith
  exact integrableOn_Ioi_of_ae_deriv_add_le_zero hE_ac
    (fun t ht ↦ energy_nonneg hΦ ⟨z, hz⟩ (ht₀.trans_le ht).le (htbbeta t ht).le (hβ_nn t ht)
      (hlam_pos t ht) ⟨sub_nonneg.mpr hα, le_rfl⟩) hf_int hf_nn hderiv_add

/-- **Theorem 2(v) (`\eqref{I_4}`):** under `\eqref{As_2}` and `0 ≤ b t`,
$t \|\dot x(t)\|^2 \in L^1(t_0, \infty)$. -/
theorem integrableOn_t_mul_norm_derivWithin_sq (ht₀ : 0 < t₀) (hlam_mono : MonotoneOn lam
      (Set.Ici t₀)) (hlam_diff : DifferentiableOn ℝ lam (Set.Ici t₀)) (hlam_pos : ∀ t ∈
      Set.Ici t₀, 0 < lam t) (hβ_diff : DifferentiableOn ℝ β (Set.Ici t₀)) (hβ_nn : ∀ t ∈
      Set.Ici t₀, 0 ≤ β t) (hb_cont : ContinuousOn b (Set.Ici t₀)) (hb_nn : ∀ t ∈ Set.Ici t₀,
      0 ≤ b t) (hw_diff : DifferentiableOn ℝ (wFun β b t₀) (Set.Ici t₀)) (htbbeta : ∀ t ∈
      Set.Ici t₀, 0 < wFun β b t₀ t) (hAs2 : ∃ ε ∈ Set.Ioo 0 (α - 1), ∀ t ∈ Set.Ici t₀,
      ε * b t ≤ (α - 3) * wFun β b t₀ t - t * derivWithin (wFun β b t₀) (Set.Ici t₀) t)
    {z : H} (hz : z ∈ argminSet Φ) (hx : IsStrongGlobalSolution Φ α β b lam t₀ x₀ u₀ x) :
    IntegrableOn (fun t ↦ t * ‖derivWithin x (Set.Ici t₀) t‖ ^ 2) (Set.Ioi t₀) := by
  obtain ⟨ε, hε, has2⟩ := hAs2
  obtain ⟨hlam_ac, hβ_ac, hw_ac, hE_ac⟩ := ac_bundle_of_as1 hΦ hconv hlsc ht₀ hlam_mono
    hlam_diff hlam_pos hβ_diff hβ_nn hb_cont hw_diff htbbeta
    (has1_of_as2 hε.1.le hb_nn has2) hx z (α - 1 - ε)
  let f : ℝ → ℝ := fun t ↦ ε * t * ‖derivWithin x (Set.Ici t₀) t‖ ^ 2
  have hf_int : ∀ b', t₀ ≤ b' → IntervalIntegrable f volume t₀ b' := fun b' hb' ↦
    intervalIntegrable_cont_Icc hb'
      ((continuousOn_const.mul continuousOn_id).mul (hx.continuousOn_derivWithin.norm.pow 2))
  have hf_nn : ∀ᵐ t ∂volume.restrict (Set.Ioi t₀), 0 ≤ f t :=
    (MeasureTheory.ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ by
      have ht_nn := (ht₀.trans ht).le; have hε_nn := hε.1.le; dsimp only [f]; positivity
  have hderiv_add : ∀ᵐ t ∂volume.restrict (Set.Ici t₀),
      deriv (energy Φ α β b lam t₀ z (α - 1 - ε) x) t + f t ≤ 0 := by
    filter_upwards [lyapunov_LF1 hΦ hconv hlsc ht₀ hlam_pos hlam_ac hβ_ac hw_ac hx hz hε.2.le
      fun t ht ↦ (htbbeta t ht).le, ae_gt_of_restrict_Ici t₀] with t ht_le ht_gt
    have ht := ht_gt.le; have hlam'_nn := deriv_nonneg_of_monotoneOn_Ici hlam_mono ht_gt
    have h1 : -t * ((α - 3) * wFun β b t₀ t - t * deriv (wFun β b t₀) t - ε * b t) *
        (moreauEnv Φ (lam t) (x t) - optimalValue Φ) ≤ 0 := by
      rw [← derivWithin_Ici_eq_deriv_of_mem_Ioi ht_gt]
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (ht₀.trans ht_gt).le) (sub_nonneg.mpr (has2 t ht)))
        (moreauEnv_sub_optimalValue_nonneg hΦ ⟨z, hz⟩ (hlam_pos t ht) (x t))
    have hw_nn := (htbbeta t ht).le; have hβ_nn' := hβ_nn t ht; have hε_nn := hε.1.le
    have ht_nn := (ht₀.trans ht_gt).le
    have h2 : 0 ≤ ((t ^ 2 * wFun β b t₀ t + ε * t * β t) * (deriv lam t / 2) +
        t ^ 2 * β t * wFun β b t₀ t) * ‖gradMoreau Φ (lam t) (x t)‖ ^ 2 := by positivity
    dsimp only [f]; linarith
  exact ((integrableOn_Ioi_of_ae_deriv_add_le_zero hE_ac (fun t ht ↦ energy_nonneg hΦ ⟨z, hz⟩
    (ht₀.trans_le ht).le (htbbeta t ht).le (hβ_nn t ht) (hlam_pos t ht) ⟨sub_nonneg.mpr hε.2.le,
      by linarith [hε.1]⟩) hf_int hf_nn hderiv_add).const_mul ε⁻¹).congr
    (Eventually.of_forall fun t ↦ by dsimp only [f]; field_simp [hε.1.ne'])

/-- **Theorem 2(vi):** under `\eqref{As_2}` and `0 ≤ b t`, the trajectory `x` is bounded on
`[t₀, ∞)`. -/
theorem isBounded_image_Ici (ht₀ : 0 < t₀) (hlam_mono : MonotoneOn lam (Set.Ici t₀))
    (hlam_diff : DifferentiableOn ℝ lam (Set.Ici t₀)) (hlam_pos : ∀ t ∈ Set.Ici t₀, 0 < lam t)
    (hβ_diff : DifferentiableOn ℝ β (Set.Ici t₀)) (hβ_nn : ∀ t ∈ Set.Ici t₀, 0 ≤ β t)
    (hb_cont : ContinuousOn b (Set.Ici t₀)) (hb_nn : ∀ t ∈ Set.Ici t₀, 0 ≤ b t)
    (hw_diff : DifferentiableOn ℝ (wFun β b t₀) (Set.Ici t₀)) (htbbeta : ∀ t ∈ Set.Ici t₀,
      0 < wFun β b t₀ t) (hAs2 : ∃ ε ∈ Set.Ioo 0 (α - 1), ∀ t ∈ Set.Ici t₀,
      ε * b t ≤ (α - 3) * wFun β b t₀ t - t * derivWithin (wFun β b t₀) (Set.Ici t₀) t)
    {z : H} (hz : z ∈ argminSet Φ) (hx : IsStrongGlobalSolution Φ α β b lam t₀ x₀ u₀ x) :
    Bornology.IsBounded (x '' Set.Ici t₀) := by
  obtain ⟨ε, hε, has2⟩ := hAs2
  have hanti := (theorem2_i_of_as2 hΦ hconv hlsc ht₀ hlam_mono hlam_diff hlam_pos hβ_diff hβ_nn
    hb_cont hb_nn hw_diff htbbeta hε has2 hz hx ⟨le_rfl, by linarith [hε.1]⟩).1
  set E₀ := energy Φ α β b lam t₀ z (α - 1 - ε) x t₀; set k := (α - 1 - ε) * ε / 2
  have hk_pos : 0 < k := by have hsub := sub_pos.mpr hε.2; positivity [hε.1]
  refine isBounded_iff_forall_norm_le.mpr ⟨‖z‖ + Real.sqrt (E₀ / k), ?_⟩
  rintro _ ⟨t, ht, rfl⟩; have hle_E := hanti le_rfl ht ht
  have hw_nn := (htbbeta t ht).le; have hβ_nn' := hβ_nn t ht; have ht_nn := (ht₀.trans_le ht).le
  have hφ_nn := moreauEnv_sub_optimalValue_nonneg hΦ ⟨z, hz⟩ (hlam_pos t ht) (x t)
  have hε_nn : 0 ≤ α - 1 - (α - 1 - ε) := by linarith [hε.1]
  have h1 : 0 ≤ (t ^ 2 * wFun β b t₀ t + (α - 1 - (α - 1 - ε)) * t * β t) *
      (moreauEnv Φ (lam t) (x t) - optimalValue Φ) := by positivity
  have h2 : 0 ≤ (1 / 2 : ℝ) * ‖(α - 1 - ε) • (x t - z) + t • derivWithin x (Set.Ici t₀) t +
      (t * β t) • gradMoreau Φ (lam t) (x t)‖ ^ 2 := by positivity
  have hsq_le : k * ‖x t - z‖ ^ 2 ≤ E₀ := by
    rw [energy_def, show (α - 1 - ε) * (α - 1 - (α - 1 - ε)) / 2 = k by dsimp only [k]; ring]
      at hle_E; linarith
  have hnorm_sub := (Real.sqrt_sq (norm_nonneg (x t - z))).symm.trans_le
    (Real.sqrt_le_sqrt ((le_div_iff₀' hk_pos).mpr hsq_le))
  calc ‖x t‖ = ‖(x t - z) + z‖ := by abel_nf
    _ ≤ ‖x t - z‖ + ‖z‖ := norm_add_le _ _
    _ ≤ ‖z‖ + Real.sqrt (E₀ / k) := by linarith

/-- **Theorem 2(vii) (`\eqref{I_2}`):** under `\eqref{As_2}` and `0 ≤ b t`,
$t b(t) (\Phi_{\lambda(t)}(x(t)) - \Phi^*) \in L^1(t_0, \infty)$. -/
theorem integrableOn_t_mul_b_mul_moreauEnv_sub (ht₀ : 0 < t₀) (hlam_mono : MonotoneOn lam
      (Set.Ici t₀)) (hlam_diff : DifferentiableOn ℝ lam (Set.Ici t₀)) (hlam_pos : ∀ t ∈
      Set.Ici t₀, 0 < lam t) (hβ_diff : DifferentiableOn ℝ β (Set.Ici t₀)) (hβ_nn : ∀ t ∈
      Set.Ici t₀, 0 ≤ β t) (hb_cont : ContinuousOn b (Set.Ici t₀)) (hb_nn : ∀ t ∈ Set.Ici t₀,
      0 ≤ b t) (hw_diff : DifferentiableOn ℝ (wFun β b t₀) (Set.Ici t₀)) (htbbeta : ∀ t ∈
      Set.Ici t₀, 0 < wFun β b t₀ t) (hAs2 : ∃ ε ∈ Set.Ioo 0 (α - 1), ∀ t ∈ Set.Ici t₀,
      ε * b t ≤ (α - 3) * wFun β b t₀ t - t * derivWithin (wFun β b t₀) (Set.Ici t₀) t)
    {z : H} (hz : z ∈ argminSet Φ) (hx : IsStrongGlobalSolution Φ α β b lam t₀ x₀ u₀ x) :
    IntegrableOn (fun t ↦ t * b t * (moreauEnv Φ (lam t) (x t) - optimalValue Φ)) (Set.Ioi t₀) := by
  obtain ⟨ε, hε, has2⟩ := hAs2
  have hiv := integrableOn_wFun_moreauEnv_sub hΦ hconv hlsc (by linarith [hε.1, hε.2]) ht₀
    hlam_mono hlam_diff hlam_pos hβ_diff hβ_nn hb_cont hw_diff htbbeta
    (has1_of_as2 hε.1.le hb_nn has2) hz hx
  have hφ_cont := continuousOn_moreauEnv_comp hΦ hconv hlsc hlam_pos
    (ODE.absolutelyContinuousOnInterval_of_monotoneOn_differentiableOn_Ici hlam_mono hlam_diff) hx
  have hmeas : AEStronglyMeasurable (fun t ↦ ε * t * b t * (moreauEnv Φ (lam t) (x t) -
      optimalValue Φ)) (volume.restrict (Set.Ioi t₀)) := ((((continuousOn_const.mul
    continuousOn_id).mul hb_cont).mul hφ_cont).mono Set.Ioi_subset_Ici_self).aestronglyMeasurable
    measurableSet_Ioi
  have hdom : ∀ᵐ t ∂volume.restrict (Set.Ioi t₀), ‖ε * t * b t * (moreauEnv Φ (lam t) (x t) -
      optimalValue Φ)‖ ≤ ((α - 3) * t * wFun β b t₀ t - t ^ 2 * derivWithin (wFun β b t₀)
      (Set.Ici t₀) t) * (moreauEnv Φ (lam t) (x t) - optimalValue Φ) := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
    have ht_pos := ht₀.trans ht
    have hφ_nn := moreauEnv_sub_optimalValue_nonneg hΦ ⟨z, hz⟩ (hlam_pos t ht.le) (x t)
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hε.1.le ht_pos.le)
      (hb_nn t ht.le)) hφ_nn)]
    exact mul_le_mul_of_nonneg_right
      (by linarith [mul_le_mul_of_nonneg_left (has2 t ht.le) ht_pos.le]) hφ_nn
  exact ((hiv.mono' hmeas hdom).const_mul ε⁻¹).congr (Eventually.of_forall fun t ↦ by
    field_simp [hε.1.ne'])

/-- **Theorem 2(i)–(iv) summary:** under `1 ≤ α`, `\eqref{tbbeta}`, and `\eqref{As_1}`. -/
theorem theorem2_i_to_iv (hα : 1 ≤ α) (ht₀ : 0 < t₀) (hlam_mono : MonotoneOn lam (Set.Ici t₀))
    (hlam_diff : DifferentiableOn ℝ lam (Set.Ici t₀)) (hlam_pos : ∀ t ∈ Set.Ici t₀, 0 < lam t)
    (hβ_diff : DifferentiableOn ℝ β (Set.Ici t₀)) (hβ_nn : ∀ t ∈ Set.Ici t₀, 0 ≤ β t)
    (hb_cont : ContinuousOn b (Set.Ici t₀)) (hw_diff : DifferentiableOn ℝ (wFun β b t₀)
      (Set.Ici t₀)) (htbbeta : ∀ t ∈ Set.Ici t₀, 0 < wFun β b t₀ t) (has1 : ∀ t ∈ Set.Ici t₀,
      0 ≤ (α - 3) * wFun β b t₀ t - t * derivWithin (wFun β b t₀) (Set.Ici t₀) t)
    {z : H} (hz : z ∈ argminSet Φ) (hx : IsStrongGlobalSolution Φ α β b lam t₀ x₀ u₀ x) :
    (AntitoneOn (energy Φ α β b lam t₀ z (α - 1) x) (Set.Ici t₀) ∧ ∀ᵐ t ∂volume.restrict
        (Set.Ici t₀), deriv (energy Φ α β b lam t₀ z (α - 1) x) t ≤ 0) ∧
      (∀ t ∈ Set.Ici t₀, moreauEnv Φ (lam t) (x t) - optimalValue Φ ≤
        energy Φ α β b lam t₀ z (α - 1) x t₀ / (t ^ 2 * wFun β b t₀ t)) ∧
      IntegrableOn (fun t ↦ (t ^ 2 * wFun β b t₀ t * (derivWithin lam (Set.Ici t₀) t / 2) +
          t ^ 2 * β t * wFun β b t₀ t) * ‖gradMoreau Φ (lam t) (x t)‖ ^ 2) (Set.Ioi t₀) ∧
      IntegrableOn (fun t ↦ ((α - 3) * t * wFun β b t₀ t - t ^ 2 * derivWithin (wFun β b t₀)
          (Set.Ici t₀) t) * (moreauEnv Φ (lam t) (x t) - optimalValue Φ)) (Set.Ioi t₀) :=
  ⟨theorem2_i_alpha_sub_one hΦ hconv hlsc hα ht₀ hlam_mono hlam_diff hlam_pos hβ_diff hβ_nn
      hb_cont hw_diff htbbeta has1 hz hx, fun _ ht ↦ moreauEnv_sub_optimalValue_le_energy_div hΦ
      hconv hlsc hα ht₀ hlam_mono hlam_diff hlam_pos hβ_diff hβ_nn hb_cont hw_diff htbbeta has1 hz
      hx ht, integrableOn_gradMoreau_norm_sq hΦ hconv hlsc hα ht₀ hlam_mono hlam_diff hlam_pos
      hβ_diff hβ_nn hb_cont hw_diff htbbeta has1 hz hx, integrableOn_wFun_moreauEnv_sub hΦ hconv
      hlsc hα ht₀ hlam_mono hlam_diff hlam_pos hβ_diff hβ_nn hb_cont hw_diff htbbeta has1 hz hx⟩

/-- **Theorem 2(v)–(vii) summary:** under `\eqref{As_2}` and `0 ≤ b t`. -/
theorem theorem2_v_to_vii (ht₀ : 0 < t₀) (hlam_mono : MonotoneOn lam (Set.Ici t₀))
    (hlam_diff : DifferentiableOn ℝ lam (Set.Ici t₀)) (hlam_pos : ∀ t ∈ Set.Ici t₀, 0 < lam t)
    (hβ_diff : DifferentiableOn ℝ β (Set.Ici t₀)) (hβ_nn : ∀ t ∈ Set.Ici t₀, 0 ≤ β t)
    (hb_cont : ContinuousOn b (Set.Ici t₀)) (hb_nn : ∀ t ∈ Set.Ici t₀, 0 ≤ b t)
    (hw_diff : DifferentiableOn ℝ (wFun β b t₀) (Set.Ici t₀)) (htbbeta : ∀ t ∈ Set.Ici t₀,
      0 < wFun β b t₀ t) (hAs2 : ∃ ε ∈ Set.Ioo 0 (α - 1), ∀ t ∈ Set.Ici t₀,
      ε * b t ≤ (α - 3) * wFun β b t₀ t - t * derivWithin (wFun β b t₀) (Set.Ici t₀) t)
    {z : H} (hz : z ∈ argminSet Φ) (hx : IsStrongGlobalSolution Φ α β b lam t₀ x₀ u₀ x) :
    IntegrableOn (fun t ↦ t * ‖derivWithin x (Set.Ici t₀) t‖ ^ 2) (Set.Ioi t₀) ∧
      Bornology.IsBounded (x '' Set.Ici t₀) ∧
      IntegrableOn (fun t ↦ t * b t * (moreauEnv Φ (lam t) (x t) - optimalValue Φ))
        (Set.Ioi t₀) :=
  ⟨integrableOn_t_mul_norm_derivWithin_sq hΦ hconv hlsc ht₀ hlam_mono hlam_diff hlam_pos hβ_diff
      hβ_nn hb_cont hb_nn hw_diff htbbeta hAs2 hz hx, isBounded_image_Ici hΦ hconv hlsc ht₀
      hlam_mono hlam_diff hlam_pos hβ_diff hβ_nn hb_cont hb_nn hw_diff htbbeta hAs2 hz hx,
    integrableOn_t_mul_b_mul_moreauEnv_sub hΦ hconv hlsc ht₀ hlam_mono hlam_diff hlam_pos hβ_diff
      hβ_nn hb_cont hb_nn hw_diff htbbeta hAs2 hz hx⟩

/-- **Lemma 3 (`\ref{lemma3}`, `\eqref{I_3}`):** when `β` is additionally nondecreasing on
`[t₀, ∞)`, $t w(t) \langle \nabla \Phi_{\lambda(t)}(x(t)), x(t) - z \rangle \in L^1(t_0, \infty)$.
-/
theorem lemma3_integrableOn_t_mul_wFun_inner (ht₀ : 0 < t₀) (hlam_mono : MonotoneOn lam
      (Set.Ici t₀)) (hlam_diff : DifferentiableOn ℝ lam (Set.Ici t₀)) (hlam_pos : ∀ t ∈
      Set.Ici t₀, 0 < lam t) (hβ_mono : MonotoneOn β (Set.Ici t₀)) (hβ_diff : DifferentiableOn ℝ β
      (Set.Ici t₀)) (hβ_nn : ∀ t ∈ Set.Ici t₀, 0 ≤ β t) (hb_cont : ContinuousOn b (Set.Ici t₀))
    (hw_diff : DifferentiableOn ℝ (wFun β b t₀) (Set.Ici t₀)) (htbbeta : ∀ t ∈ Set.Ici t₀,
      0 < wFun β b t₀ t) (hAs2 : ∃ ε ∈ Set.Ioo 0 (α - 1), ∀ t ∈ Set.Ici t₀,
      ε * b t ≤ (α - 3) * wFun β b t₀ t - t * derivWithin (wFun β b t₀) (Set.Ici t₀) t)
    {z : H} (hz : z ∈ argminSet Φ) (hx : IsStrongGlobalSolution Φ α β b lam t₀ x₀ u₀ x) :
    IntegrableOn (fun t ↦ t * wFun β b t₀ t * ⟪gradMoreau Φ (lam t) (x t), x t - z⟫_ℝ)
      (Set.Ioi t₀) := by
  obtain ⟨ε, hε, has2⟩ := hAs2
  obtain ⟨hlam_ac, hβ_ac, hw_ac, hE_ac⟩ := ac_bundle_of_as1 hΦ hconv hlsc ht₀ hlam_mono
    hlam_diff hlam_pos hβ_diff hβ_nn hb_cont hw_diff htbbeta (has1_of_as2 hε.1.le (fun t ht ↦
      (b_pos_of_monotoneOn ht₀ hβ_mono hβ_nn htbbeta ht).le) has2) hx z (α - 1)
  have hg_cont := continuousOn_gradMoreau_comp hΦ hconv hlsc hlam_diff.continuousOn hlam_pos
    hx.continuousOn
  let f : ℝ → ℝ := fun t ↦ ε * t * wFun β b t₀ t * ⟪gradMoreau Φ (lam t) (x t), x t - z⟫_ℝ
  have hf_int : ∀ b', t₀ ≤ b' → IntervalIntegrable f volume t₀ b' := fun b' hb' ↦
    intervalIntegrable_cont_Icc hb' (((continuousOn_const.mul continuousOn_id).mul
      hw_diff.continuousOn).mul (hg_cont.inner (hx.continuousOn.sub continuousOn_const)))
  have hf_nn : ∀ᵐ t ∂volume.restrict (Set.Ioi t₀), 0 ≤ f t :=
    (MeasureTheory.ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ by
      have hinner_nn := (moreauEnv_sub_optimalValue_nonneg hΦ ⟨z, hz⟩
        (hlam_pos t ht.le) (x t)).trans (moreauEnv_sub_optimalValue_le_inner_gradMoreau hΦ hconv
          hlsc (hlam_pos t ht.le) hz (x t))
      have ht_nn := (ht₀.trans ht).le; have hw_nn := (htbbeta t ht.le).le; have hε_nn := hε.1.le
      dsimp only [f]; positivity
  have hderiv_add : ∀ᵐ t ∂volume.restrict (Set.Ici t₀),
      deriv (energy Φ α β b lam t₀ z (α - 1) x) t + f t ≤ 0 := by
    filter_upwards [lyapunov_dE1 hΦ hconv hlsc ht₀ hlam_mono hlam_pos hlam_ac hβ_nn hβ_ac
      (fun t ht ↦ (htbbeta t ht).le) hw_ac hx hz hε.2.le,
      ae_gt_of_restrict_Ici t₀] with t ht_le ht_gt
    have ht := ht_gt.le; have hw_le_b := wFun_le_of_monotoneOn ht₀ hβ_mono hβ_nn (b := b) ht
    have hcoeff_le : t ^ 2 * deriv (wFun β b t₀) t - (α - 3 - ε) * t * wFun β b t₀ t ≤ 0 := by
      rw [← derivWithin_Ici_eq_deriv_of_mem_Ioi ht_gt]
      have h2 := (mul_le_mul_of_nonneg_left hw_le_b hε.1.le).trans (has2 t ht)
      linarith [mul_nonneg (ht₀.trans ht_gt).le (sub_nonneg.mpr h2)]
    have h1 := mul_nonpos_of_nonpos_of_nonneg hcoeff_le
      (moreauEnv_sub_optimalValue_nonneg hΦ ⟨z, hz⟩ (hlam_pos t ht) (x t))
    dsimp only [f]; linarith
  exact ((integrableOn_Ioi_of_ae_deriv_add_le_zero hE_ac (fun t ht ↦ energy_nonneg hΦ ⟨z, hz⟩
    (ht₀.trans_le ht).le (htbbeta t ht).le (hβ_nn t ht) (hlam_pos t ht) ⟨sub_nonneg.mpr
      (by linarith [hε.1, hε.2]), le_rfl⟩) hf_int hf_nn hderiv_add).const_mul ε⁻¹).congr
    (Eventually.of_forall fun t ↦ by dsimp only [f]; field_simp [hε.1.ne'])

end Theorem2AndLemma3

/-! ### 6. Theorem 4: Fast Convergence Rates and $\beta \equiv 0$ Corollary -/

section Theorem4

private lemma theorem4_F_ac_and_deriv_le (ht₀ : 0 < t₀)
    (hlam_mono : MonotoneOn lam (Set.Ici t₀)) (hlam_diff : DifferentiableOn ℝ lam (Set.Ici t₀))
    (hlam_pos : ∀ t ∈ Set.Ici t₀, 0 < lam t) (hβ_nn : ∀ t ∈ Set.Ici t₀, 0 ≤ β t)
    (hb_diff : DifferentiableOn ℝ b (Set.Ici t₀)) {z : H} (hz : z ∈ argminSet Φ) {C : ℝ}
    (hC : ∀ t ∈ Set.Ici t₀, derivWithin (fun s ↦ s ^ 2 * b s) (Set.Ici t₀) t ≤ C * t * b t)
    (hx : IsStrongGlobalSolution Φ α β b lam t₀ x₀ u₀ x) :
    let F : ℝ → ℝ := fun t ↦ (t ^ 2 / 2) * ‖derivWithin x (Set.Ici t₀) t‖ ^ 2 +
      t ^ 2 * b t * (moreauEnv Φ (lam t) (x t) - optimalValue Φ)
    let G : ℝ → ℝ := fun t ↦ max (2 - α) 0 * (t * ‖derivWithin x (Set.Ici t₀) t‖ ^ 2) +
      C * (t * b t * (moreauEnv Φ (lam t) (x t) - optimalValue Φ)) +
      max ((derivWithin lam (Set.Ici t₀) t / lam t) ^ 2 * t ^ 3 * (β t) ^ 2 -
        derivWithin lam (Set.Ici t₀) t * t ^ 2 * b t / 2) 0 * ‖gradMoreau Φ (lam t) (x t)‖ ^ 2
    (∀ a b', t₀ ≤ a → a ≤ b' → AbsolutelyContinuousOnInterval F a b') ∧
      ∀ᵐ t ∂volume.restrict (Set.Ici t₀), deriv F t ≤ G t := by
  intro F G
  have hlam_ac := ODE.absolutelyContinuousOnInterval_of_monotoneOn_differentiableOn_Ici
    hlam_mono hlam_diff
  have ht2b_ac := absolutelyContinuousOnInterval_tSq_mul ht₀ hb_diff hC
  let v : ℝ → H := derivWithin x (Set.Ici t₀); let g : ℝ → H := fun t ↦ gradMoreau Φ (lam t) (x t)
  let φ : ℝ → ℝ := fun t ↦ moreauEnv Φ (lam t) (x t) - optimalValue Φ
  have hF_ac_Icc : ∀ a b', t₀ ≤ a → a ≤ b' → AbsolutelyContinuousOnInterval F a b' ∧
      ∀ᵐ t ∂volume.restrict (Set.Icc a b'), HasDerivAt F (t * ‖v t‖ ^ 2 +
        t ^ 2 * ⟪deriv v t, v t⟫_ℝ + deriv (fun s ↦ s ^ 2 * b s) t * φ t +
        t ^ 2 * b t * (⟪g t, v t⟫_ℝ - (1 / 2 : ℝ) * ‖g t‖ ^ 2 * deriv lam t)) t := by
    intro a b' ha hab'
    have hv_int : IntervalIntegrable v volume a b' := (hx.continuousOn_derivWithin.mono (by
      rw [Set.uIcc_of_le hab']; exact fun _ ht ↦ ha.trans ht.1)).intervalIntegrable
    obtain ⟨hv_sq_ac, hv_sq_d⟩ := ac_norm_sq_and_ae_hasDerivAt hab'
      (hx.intervalIntegrable_deriv_derivWithin ha hab')
      (fun t ht ↦ hx.derivWithin_eq_add_intervalIntegral ha hab' ht)
    obtain ⟨hφ_raw_ac, hφ_d⟩ := moreauEnv_comp_ac_and_ae_hasDerivAt hΦ hconv hlsc hab'
      (hlam_ac a b' ha hab') (fun s hs ↦ hlam_pos s (ha.trans hs.1)) hv_int
      (fun t ht ↦ hx.eq_add_intervalIntegral ha hab' ht)
    refine ⟨(((contDiffOn_id.pow 2).div_const 2).absolutelyContinuousOnInterval.fun_mul
        hv_sq_ac).add ((ht2b_ac a b' ha hab').fun_mul (hφ_raw_ac.fun_sub
        (contDiffOn_const (c := optimalValue Φ)).absolutelyContinuousOnInterval)), ?_⟩
    filter_upwards [hv_sq_d, hφ_d, ae_restrict_of_ae_restrict_of_subset
      (fun (_ : ℝ) ht ↦ ha.trans ht.1) (ae_gt_of_restrict_Ici t₀)] with t hv_d hφ_dt ht_gt
    have ht2b_d : DifferentiableAt ℝ (fun s ↦ s ^ 2 * b s) t :=
      (((differentiableOn_id.pow 2).mul hb_diff) t ht_gt.le).differentiableAt (Ici_mem_nhds ht_gt)
    have ht2h_d : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
      simpa using (hasDerivAt_pow 2 t).div_const 2
    have hφ_sub_d : HasDerivAt φ (⟪g t, v t⟫_ℝ - (1 / 2 : ℝ) * ‖g t‖ ^ 2 * deriv lam t) t := by
      simpa only [φ] using hφ_dt.sub_const (optimalValue Φ)
    refine ((ht2h_d.mul hv_d).add (ht2b_d.hasDerivAt.mul hφ_sub_d)).congr_deriv
      (by rw [real_inner_comm (v t) (deriv v t)]; ring)
  have hg_deriv_ae : ∀ᵐ t ∂volume.restrict (Set.Ici t₀), HasDerivAt g (deriv g t) t := by
    refine ae_Ici_of_ae_Icc fun n ↦ ?_
    have hab' : t₀ ≤ t₀ + (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hv_int : IntervalIntegrable v volume t₀ (t₀ + n) := (hx.continuousOn_derivWithin.mono (by
      rw [Set.uIcc_of_le hab']; exact Set.Icc_subset_Ici_self)).intervalIntegrable
    obtain ⟨_, g', _, _, hg_d⟩ := gradMoreau_comp_ac_and_ae_hasDerivAt_of_eq_add_intervalIntegral
      hΦ hconv hlsc hab' (hlam_ac t₀ (t₀ + n) le_rfl hab') (fun s hs ↦ hlam_pos s hs.1)
      hv_int (fun s hs ↦ hx.eq_add_intervalIntegral le_rfl hab' hs)
    exact hg_d.mono fun t ht ↦ ht.deriv ▸ ht
  refine ⟨fun _ _ ha hab' ↦ (hF_ac_Icc _ _ ha hab').1, ?_⟩
  filter_upwards [ae_Ici_of_ae_Icc fun n ↦ (hF_ac_Icc t₀ (t₀ + n) le_rfl (by linarith)).2,
    hg_deriv_ae, hx.ae_eq_zero, ae_gt_of_restrict_Ici t₀] with t hFd hgd hode ht_gt
  have ht := ht_gt.le; have ht_pos := ht₀.trans ht_gt
  have hlam_d : HasDerivAt lam (deriv lam t) t := by
    have hd := (hlam_diff t ht).hasDerivWithinAt.hasDerivAt (Ici_mem_nhds ht_gt)
    rwa [derivWithin_Ici_eq_deriv_of_mem_Ioi ht_gt] at hd
  have hinner_g := inner_deriv_gradMoreau_ge hΦ hconv hlsc ht_gt hlam_mono hlam_pos hlam_d
    (hx.hasDerivAt ht_gt) hgd
  have hode_inner : t ^ 2 * ⟪deriv v t, v t⟫_ℝ + t ^ 2 * b t * ⟪g t, v t⟫_ℝ =
      -α * t * ‖v t‖ ^ 2 - t ^ 2 * β t * ⟪deriv g t, v t⟫_ℝ := by
    have h0 : ⟪deriv v t + (α / t) • v t + β t • deriv g t + b t • g t, v t⟫_ℝ = 0 := by
      rw [hode, inner_zero_left]
    simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at h0
    have hmul := congrArg (fun r ↦ t ^ 2 * r) h0
    linarith [show t ^ 2 * (α / t * ‖v t‖ ^ 2) = α * t * ‖v t‖ ^ 2 by field_simp [ht_pos.ne']]
  have hβ_term : -(t ^ 2 * β t * ⟪deriv g t, v t⟫_ℝ) ≤
      2 * (t * (deriv lam t / lam t * t * β t * ‖g t‖)) * ‖v t‖ := by
    have h1 := mul_le_mul_of_nonneg_left hinner_g (mul_nonneg (sq_nonneg t) (hβ_nn t ht))
    linarith [show 2 * (t * (deriv lam t / lam t * t * β t * ‖g t‖)) * ‖v t‖ =
      t ^ 2 * β t * (2 * deriv lam t / lam t * ‖g t‖ * ‖v t‖) by ring]
  have hyoung := mul_nonneg ht_pos.le (sq_nonneg (deriv lam t / lam t * t * β t * ‖g t‖ - ‖v t‖))
  have hC_term : deriv (fun s ↦ s ^ 2 * b s) t * φ t ≤ C * (t * b t * φ t) := by
    rw [← derivWithin_Ici_eq_deriv_of_mem_Ioi ht_gt]
    linarith [mul_le_mul_of_nonneg_right (hC t ht)
      (moreauEnv_sub_optimalValue_nonneg hΦ ⟨z, hz⟩ (hlam_pos t ht) (x t))]
  have hv_coeff := mul_le_mul_of_nonneg_right (le_max_left (2 - α) 0)
    (mul_nonneg ht_pos.le (sq_nonneg ‖v t‖))
  have hg_coeff := mul_le_mul_of_nonneg_right (le_max_left ((deriv lam t / lam t) ^ 2 * t ^ 3 *
    (β t) ^ 2 - deriv lam t * t ^ 2 * b t / 2) 0) (sq_nonneg ‖g t‖)
  rw [hFd.deriv]; dsimp only [G]; rw [derivWithin_Ici_eq_deriv_of_mem_Ioi ht_gt]
  linarith [show t ^ 2 * b t * (1 / 2 * ‖g t‖ ^ 2 * deriv lam t) =
    deriv lam t * t ^ 2 * b t / 2 * ‖g t‖ ^ 2 by ring]

/-- **Theorem 4 (, `\eqref{rates_1}`–`\eqref{rates_11}`):** under `\eqref{tbbeta}`,
`\eqref{As_2}`, `\eqref{As_4}`, and `\eqref{As}`, with nondecreasing `lam` and `β`, all five fast
asymptotic convergence rates hold both in little-$o$ notation and in explicit weighted limit form.
-/
theorem theorem4_fast_rates (hmin : (argminSet Φ).Nonempty) (ht₀ : 0 < t₀)
    (hlam_mono : MonotoneOn lam (Set.Ici t₀)) (hlam_diff : DifferentiableOn ℝ lam (Set.Ici t₀))
    (hlam_pos : ∀ t ∈ Set.Ici t₀, 0 < lam t) (hβ_mono : MonotoneOn β (Set.Ici t₀))
    (hβ_diff : DifferentiableOn ℝ β (Set.Ici t₀)) (hβ_nn : ∀ t ∈ Set.Ici t₀, 0 ≤ β t)
    (hb_diff : DifferentiableOn ℝ b (Set.Ici t₀)) (hw_diff : DifferentiableOn ℝ (wFun β b t₀)
      (Set.Ici t₀)) (htbbeta : ∀ t ∈ Set.Ici t₀, 0 < wFun β b t₀ t)
    (hAs2 : ∃ ε ∈ Set.Ioo 0 (α - 1), ∀ t ∈ Set.Ici t₀, ε * b t ≤ (α - 3) * wFun β b t₀ t -
      t * derivWithin (wFun β b t₀) (Set.Ici t₀) t)
    (hAs4 : IntegrableOn (fun t ↦ max ((derivWithin lam (Set.Ici t₀) t) ^ 2 * t ^ 3 * (β t) ^ 2 /
        (lam t) ^ 4 - derivWithin lam (Set.Ici t₀) t * t ^ 2 * b t / (2 * (lam t) ^ 2)) 0)
      (Set.Ioi t₀)) (hAs : ∃ C > 0, ∀ t ∈ Set.Ici t₀,
      derivWithin (fun s ↦ s ^ 2 * b s) (Set.Ici t₀) t ≤ C * t * b t)
    (hx : IsStrongGlobalSolution Φ α β b lam t₀ x₀ u₀ x) :
    ((fun t ↦ moreauEnv Φ (lam t) (x t) - optimalValue Φ) =o[atTop] (fun t ↦ 1 / (t ^ 2 * b t)) ∧
        (fun t ↦ ‖derivWithin x (Set.Ici t₀) t‖) =o[atTop] (fun t ↦ 1 / t) ∧
        (fun t ↦ ‖gradMoreau Φ (lam t) (x t)‖) =o[atTop]
          (fun t ↦ 1 / (t * Real.sqrt (b t * lam t))) ∧
        (fun t ↦ (Φ (prox Φ (lam t) (x t))).toReal - optimalValue Φ) =o[atTop]
          (fun t ↦ 1 / (t ^ 2 * b t)) ∧
        (fun t ↦ ‖prox Φ (lam t) (x t) - x t‖) =o[atTop]
          (fun t ↦ Real.sqrt (lam t) / (t * Real.sqrt (b t)))) ∧
      (Tendsto (fun t ↦ t ^ 2 * b t * (moreauEnv Φ (lam t) (x t) - optimalValue Φ)) atTop
          (𝓝 0) ∧ Tendsto (fun t ↦ t * ‖derivWithin x (Set.Ici t₀) t‖) atTop (𝓝 0) ∧
        Tendsto (fun t ↦ t * Real.sqrt (b t * lam t) * ‖gradMoreau Φ (lam t) (x t)‖) atTop
          (𝓝 0) ∧ Tendsto (fun t ↦ t ^ 2 * b t * ((Φ (prox Φ (lam t) (x t))).toReal -
          optimalValue Φ)) atTop (𝓝 0) ∧
        Tendsto (fun t ↦ (t * Real.sqrt (b t) / Real.sqrt (lam t)) *
          ‖prox Φ (lam t) (x t) - x t‖) atTop (𝓝 0)) := by
  obtain ⟨z, hz⟩ := hmin; obtain ⟨C, _, hC⟩ := hAs
  have hb_pos : ∀ t ∈ Set.Ici t₀, 0 < b t :=
    fun t ht ↦ b_pos_of_monotoneOn ht₀ hβ_mono hβ_nn htbbeta ht
  have hb_nn : ∀ t ∈ Set.Ici t₀, 0 ≤ b t := fun t ht ↦ (hb_pos t ht).le
  have hb_cont := hb_diff.continuousOn
  have hv_int_I := integrableOn_t_mul_norm_derivWithin_sq hΦ hconv hlsc ht₀ hlam_mono hlam_diff
    hlam_pos hβ_diff hβ_nn hb_cont hb_nn hw_diff htbbeta hAs2 hz hx
  have hx_bdd := isBounded_image_Ici hΦ hconv hlsc ht₀ hlam_mono hlam_diff hlam_pos hβ_diff
    hβ_nn hb_cont hb_nn hw_diff htbbeta hAs2 hz hx
  have hφ_int_I := integrableOn_t_mul_b_mul_moreauEnv_sub hΦ hconv hlsc ht₀ hlam_mono hlam_diff
    hlam_pos hβ_diff hβ_nn hb_cont hb_nn hw_diff htbbeta hAs2 hz hx
  obtain ⟨hF_ac, hF_le_G⟩ := theorem4_F_ac_and_deriv_le hΦ hconv hlsc ht₀ hlam_mono hlam_diff
    hlam_pos hβ_nn hb_diff hz hC hx
  let v : ℝ → H := derivWithin x (Set.Ici t₀); let g : ℝ → H := fun t ↦ gradMoreau Φ (lam t) (x t)
  let φ : ℝ → ℝ := fun t ↦ moreauEnv Φ (lam t) (x t) - optimalValue Φ
  let w3 : ℝ → ℝ := fun t ↦ max ((derivWithin lam (Set.Ici t₀) t / lam t) ^ 2 * t ^ 3 *
    (β t) ^ 2 - derivWithin lam (Set.Ici t₀) t * t ^ 2 * b t / 2) 0 * ‖g t‖ ^ 2
  let G : ℝ → ℝ := fun t ↦ max (2 - α) 0 * (t * ‖v t‖ ^ 2) + C * (t * b t * φ t) + w3 t
  have hG_int : IntegrableOn G (Set.Ici t₀) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    obtain ⟨Rx, hRx⟩ := isBounded_iff_forall_norm_le.mp hx_bdd; set M := max Rx 0 + ‖z‖
    have hg_cont := continuousOn_gradMoreau_comp hΦ hconv hlsc hlam_diff.continuousOn hlam_pos
      hx.continuousOn
    have hm_cont : ∀ {f : ℝ → ℝ}, ContinuousOn f (Set.Ici t₀) →
        AEStronglyMeasurable f (volume.restrict (Set.Ioi t₀)) :=
      fun hf ↦ (hf.mono Set.Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
    have hm_dlam : AEStronglyMeasurable (fun t ↦ derivWithin lam (Set.Ici t₀) t)
        (volume.restrict (Set.Ioi t₀)) :=
      (stronglyMeasurable_deriv lam).measurable.aestronglyMeasurable.congr
        ((MeasureTheory.ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦
          (derivWithin_Ici_eq_deriv_of_mem_Ioi ht).symm)
    have hw3_meas : AEStronglyMeasurable w3 (volume.restrict (Set.Ioi t₀)) :=
      ((((((hm_dlam.div₀ (hm_cont hlam_diff.continuousOn)).pow 2).mul
        (measurable_id.aestronglyMeasurable.pow 3)).mul ((hm_cont hβ_diff.continuousOn).pow 2)).sub
        (((hm_dlam.mul (measurable_id.aestronglyMeasurable.pow 2)).mul (hm_cont hb_cont)).div₀
          aestronglyMeasurable_const)).sup aestronglyMeasurable_const).mul
        (((hg_cont.mono Set.Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi).norm.pow 2)
    have hw3_dom : ∀ᵐ t ∂volume.restrict (Set.Ioi t₀),
        ‖w3 t‖ ≤ M ^ 2 * max ((derivWithin lam (Set.Ici t₀) t) ^ 2 * t ^ 3 * (β t) ^ 2 /
          (lam t) ^ 4 - derivWithin lam (Set.Ici t₀) t * t ^ 2 * b t / (2 * (lam t) ^ 2)) 0 := by
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
      have hlam_t_pos := hlam_pos t ht.le; have hlam_ne := hlam_t_pos.ne'
      have hxz_norm : ‖x t - z‖ ≤ M := by
        have h1 := norm_sub_le (x t) z; have h2 := hRx (x t) ⟨t, ht.le, rfl⟩
        dsimp only [M]; linarith [le_max_left Rx 0]
      have hg_sq_le : ‖g t‖ ^ 2 ≤ M ^ 2 / (lam t) ^ 2 := by
        have hg_le : ‖g t‖ ≤ M / lam t := by
          rw [div_eq_mul_inv, mul_comm M]
          exact (norm_gradMoreau_le_inv_mul_norm_sub hΦ hconv hlsc hlam_t_pos hz (x t)).trans
            (mul_le_mul_of_nonneg_left hxz_norm (inv_nonneg.2 hlam_t_pos.le))
        simpa only [div_pow] using pow_le_pow_left₀ (norm_nonneg _) hg_le 2
      rw [Real.norm_of_nonneg (by dsimp only [w3]; positivity)]; dsimp only [w3]
      set A := (derivWithin lam (Set.Ici t₀) t) ^ 2 * t ^ 3 * (β t) ^ 2 / (lam t) ^ 4 -
        derivWithin lam (Set.Ici t₀) t * t ^ 2 * b t / (2 * (lam t) ^ 2)
      have hrew : (derivWithin lam (Set.Ici t₀) t / lam t) ^ 2 * t ^ 3 * (β t) ^ 2 -
          derivWithin lam (Set.Ici t₀) t * t ^ 2 * b t / 2 = A * (lam t) ^ 2 := by
        dsimp only [A]; field_simp [hlam_ne]
      have hfac : max (A * (lam t) ^ 2) 0 * (M ^ 2 / (lam t) ^ 2) = M ^ 2 * max A 0 := by
        rcases le_total A 0 with hA | hA
        · rw [max_eq_right (mul_nonpos_of_nonpos_of_nonneg hA (sq_nonneg _)), max_eq_right hA,
            zero_mul, mul_zero]
        · rw [max_eq_left (mul_nonneg hA (sq_nonneg _)), max_eq_left hA]; field_simp [hlam_ne]
      exact (mul_le_mul_of_nonneg_left hg_sq_le (le_max_right _ _)).trans_eq
        (by rw [hrew]; exact hfac)
    exact ((hv_int_I.const_mul (max (2 - α) 0)).add (hφ_int_I.const_mul C)).add
      ((hAs4.const_mul (M ^ 2)).mono' hw3_meas hw3_dom)
  exact theorem4_rates_of_tendsto_zero hΦ hconv hlsc ht₀ hlam_pos hb_pos hz
    (theorem4_tendsto_zero hΦ ht₀ hlam_pos hb_nn hz (fun _ ↦ rfl) hF_ac hG_int hF_le_G
      hv_int_I hφ_int_I)

/-- **Theorem 4 specialization for $\beta \equiv 0$:** when $\beta \equiv 0$ on $[t_0, \infty)$,
`\eqref{As_4}` and `\eqref{As}` (with $C = \alpha - 1$) hold automatically from Theorem 2's
hypotheses alone. -/
theorem theorem4_fast_rates_of_beta_eq_zero (hmin : (argminSet Φ).Nonempty) (ht₀ : 0 < t₀)
    (hlam_mono : MonotoneOn lam (Set.Ici t₀)) (hlam_diff : DifferentiableOn ℝ lam (Set.Ici t₀))
    (hlam_pos : ∀ t ∈ Set.Ici t₀, 0 < lam t) (hβ_zero : ∀ t ∈ Set.Ici t₀, β t = 0)
    (hw_diff : DifferentiableOn ℝ (wFun β b t₀) (Set.Ici t₀)) (htbbeta : ∀ t ∈ Set.Ici t₀,
      0 < wFun β b t₀ t) (hAs2 : ∃ ε ∈ Set.Ioo 0 (α - 1), ∀ t ∈ Set.Ici t₀,
      ε * b t ≤ (α - 3) * wFun β b t₀ t - t * derivWithin (wFun β b t₀) (Set.Ici t₀) t)
    (hx : IsStrongGlobalSolution Φ α β b lam t₀ x₀ u₀ x) :
    ((fun t ↦ moreauEnv Φ (lam t) (x t) - optimalValue Φ) =o[atTop] (fun t ↦ 1 / (t ^ 2 * b t)) ∧
        (fun t ↦ ‖derivWithin x (Set.Ici t₀) t‖) =o[atTop] (fun t ↦ 1 / t) ∧
        (fun t ↦ ‖gradMoreau Φ (lam t) (x t)‖) =o[atTop]
          (fun t ↦ 1 / (t * Real.sqrt (b t * lam t))) ∧
        (fun t ↦ (Φ (prox Φ (lam t) (x t))).toReal - optimalValue Φ) =o[atTop]
          (fun t ↦ 1 / (t ^ 2 * b t)) ∧
        (fun t ↦ ‖prox Φ (lam t) (x t) - x t‖) =o[atTop]
          (fun t ↦ Real.sqrt (lam t) / (t * Real.sqrt (b t)))) ∧
      (Tendsto (fun t ↦ t ^ 2 * b t * (moreauEnv Φ (lam t) (x t) - optimalValue Φ)) atTop
          (𝓝 0) ∧ Tendsto (fun t ↦ t * ‖derivWithin x (Set.Ici t₀) t‖) atTop (𝓝 0) ∧
        Tendsto (fun t ↦ t * Real.sqrt (b t * lam t) * ‖gradMoreau Φ (lam t) (x t)‖) atTop
          (𝓝 0) ∧ Tendsto (fun t ↦ t ^ 2 * b t * ((Φ (prox Φ (lam t) (x t))).toReal -
          optimalValue Φ)) atTop (𝓝 0) ∧
        Tendsto (fun t ↦ (t * Real.sqrt (b t) / Real.sqrt (lam t)) *
          ‖prox Φ (lam t) (x t) - x t‖) atTop (𝓝 0)) := by
  have hw_eq_b : ∀ t ∈ Set.Ici t₀, wFun β b t₀ t = b t := fun t ht ↦
    wFun_eq_of_beta_eq_zero ht hβ_zero
  have hb_diff : DifferentiableOn ℝ b (Set.Ici t₀) := hw_diff.congr fun t ht ↦ (hw_eq_b t ht).symm
  have hb_pos : ∀ t ∈ Set.Ici t₀, 0 < b t := fun t ht ↦ by rw [← hw_eq_b t ht]; exact htbbeta t ht
  have hAs4 : IntegrableOn (fun t ↦ max ((derivWithin lam (Set.Ici t₀) t) ^ 2 * t ^ 3 *
      (β t) ^ 2 / (lam t) ^ 4 - derivWithin lam (Set.Ici t₀) t * t ^ 2 * b t /
      (2 * (lam t) ^ 2)) 0) (Set.Ioi t₀) := integrableOn_zero.congr_fun (fun t ht ↦ by
    have hlam'_nn := hlam_mono.derivWithin_nonneg (x := t); have ht_nn := (ht₀.trans ht).le
    have hb_nn' := (hb_pos t ht.le).le
    exact (max_eq_right (by
      simp only [hβ_zero t ht.le, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero, zero_div, zero_sub]
      exact neg_nonpos.mpr (by positivity))).symm) measurableSet_Ioi
  obtain ⟨ε, hε, has2⟩ := hAs2
  have hAs : ∃ C > 0, ∀ t ∈ Set.Ici t₀,
      derivWithin (fun s ↦ s ^ 2 * b s) (Set.Ici t₀) t ≤ C * t * b t := by
    refine ⟨α - 1, by linarith [hε.1, hε.2], fun t ht ↦ ?_⟩
    have hhas2_t := has2 t ht
    rw [hw_eq_b t ht, derivWithin_congr (fun s hs ↦ hw_eq_b s hs) (hw_eq_b t ht)] at hhas2_t
    have hb'_le : t * derivWithin b (Set.Ici t₀) t ≤ (α - 3) * b t := by
      linarith [mul_nonneg hε.1.le (hb_pos t ht).le]
    have ht2_d : HasDerivWithinAt (fun s : ℝ ↦ s ^ 2) (2 * t) (Set.Ici t₀) t := by
      simpa using (hasDerivAt_pow 2 t).hasDerivWithinAt
    rw [(ht2_d.fun_mul (hb_diff t ht).hasDerivWithinAt).derivWithin (uniqueDiffOn_Ici t₀ t ht)]
    linarith [mul_le_mul_of_nonneg_left hb'_le (ht₀.trans_le ht).le]
  exact theorem4_fast_rates hΦ hconv hlsc hmin ht₀ hlam_mono hlam_diff hlam_pos
    (fun s hs t ht _ ↦ by rw [hβ_zero s hs, hβ_zero t ht])
    ((differentiableOn_const (0 : ℝ)).congr fun t ht ↦ hβ_zero t ht)
    (fun t ht ↦ (hβ_zero t ht).ge) hb_diff hw_diff htbbeta ⟨ε, hε, has2⟩ hAs4 hAs hx

end Theorem4

end SharedContext

end Papers.arxiv_2203_00711

end

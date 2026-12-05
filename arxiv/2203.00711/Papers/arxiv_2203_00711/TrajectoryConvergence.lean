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

public import Papers.arxiv_2203_00711.EnergyAndRates

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Weak Trajectory Convergence to Global Minimizers

Weak trajectory convergence to a global minimizer of $\Phi$ in an arbitrary real Hilbert space $H$
for `arXiv:2203.00711` (`arXiv:2203.00711v1`, Boț–Karapetyants, "A fast continuous time approach
with time scaling for nonsmooth convex optimization", staged source dated 2022-03-01), covering
the auxiliary energy-difference, integral, and anchor-distance limit steps, repaired and
unmodified specializations of the main trajectory convergence result, and the boundedness-condition
variant.

## Main declarations

- **Auxiliary convergence steps**:
  `Papers.arxiv_2203_00711.tendsto_t_mul_beta_mul_moreauEnv_sub_of_as3`,
  `Papers.arxiv_2203_00711.tendsto_t_mul_beta_mul_moreauEnv_sub_of_bddAbove`,
  `Papers.arxiv_2203_00711.tendsto_integral_beta_mul_inner`,
  `Papers.arxiv_2203_00711.tendsto_norm_sub_of_tendsto_t_mul_beta`.
- **Weak trajectory convergence under vanishing scaling ratio**:
  `Papers.arxiv_2203_00711.theorem5_weak_convergence`,
  `Papers.arxiv_2203_00711.theorem5_weak_convergence_of_exists_pos_beta`,
  `Papers.arxiv_2203_00711.theorem5_weak_convergence_of_beta_eq_zero`.
- **Weak trajectory convergence under fast-rate hypotheses and bounded scaling ratio**:
  `Papers.arxiv_2203_00711.remark1_weak_convergence`,
  `Papers.arxiv_2203_00711.remark1_weak_convergence_of_exists_pos_beta`.
- **Appendix lemmas**:
  `Papers.arxiv_2203_00711.appendix_lemma_A`,
  `Papers.arxiv_2203_00711.appendix_lemma_O`.

## Source correspondence

Anchored to `timescalingnonsmooth20220227.tex`
(`arXiv:2203.00711v1`), Section 3 and Appendix:
- `\eqref{limitPhi}` (lines 614–620, 666–667):
  `tendsto_t_mul_beta_mul_moreauEnv_sub_of_as3`,
  `tendsto_t_mul_beta_mul_moreauEnv_sub_of_bddAbove`.
- `\eqref{limit}` (lines 642–645, 664–666): `tendsto_integral_beta_mul_inner`.
- Anchor-distance convergence via $E_{\alpha - 1 - \varepsilon} - E_{\alpha - 1}$, $p(t)$, $q(t)$,
  and Appendix Lemma  (lines 606–653, 951–953):
  `tendsto_norm_sub_of_tendsto_t_mul_beta`, `appendix_lemma_A`.
- Theorem  and Appendix Lemma  (lines 592–661, 957–970):
  `theorem5_weak_convergence`, `theorem5_weak_convergence_of_exists_pos_beta`,
  `theorem5_weak_convergence_of_beta_eq_zero`, `appendix_lemma_O`.
- Remark  (lines 663–668): `remark1_weak_convergence`,
  `remark1_weak_convergence_of_exists_pos_beta`.

## Formalization Notes

In `arXiv:2203.00711v1`, Section 3:
1. In the proof of  (lines 654–655) and in  (lines 663–668), the
   deduction of $\Phi(\mathrm{prox}_{\lambda(t)\Phi}(x(t))) \to \Phi^*$ and
   $\|\mathrm{prox}_{\lambda(t)\Phi}(x(t)) - x(t)\| \to 0$ from
   $t \beta(t)(\Phi_{\lambda(t)}(x(t)) - \Phi^*) \to 0$ and
   $\sup_{t \ge t_0} \lambda(t) / t < \infty$ divides by $t \beta(t)$ (using monotonicity of
   $\beta$), which requires $\beta(t_1) > 0$ for some $t_1 \ge t_0$. When $\beta \equiv 0$ and
   $t^2 b(t) \to 0$ with bounded $\lambda(t) / (t^2 b(t))$ failed (for example
   $\Phi(x) = \frac{1}{2} x^2$ on $\mathbb{R}$, $\alpha = 4$, $\beta \equiv 0$, $\lambda \equiv 1$,
   $b(t) = t^{-3}$), every standing assumption
   of  and  holds while trajectories converge to a nonzero limit not in
   $\arg\min \Phi = \{0\}$. Assuming `(∃ t₁ ∈ Set.Ici t₀, 0 < β t₁) ∨
   (∃ c > 0, ∀ᶠ t in atTop, c * lam t ≤ t ^ 2 * b t)` repairs both statements while covering both
   $\beta(t_1) > 0$ and all $\beta \equiv 0$ regimes with $c \lambda(t) \le t^2 b(t)$ (including
   every polynomial regime of Section 4, even at the boundary $n = -2$, $l = 0$).
2. On line 667 of , the displayed bound writes $\frac{\beta(t)}{t w(t)}$ after
   factoring out $t^2 b(t)(\Phi_{\lambda(t)}(x(t)) - \Phi^*)$; since $w(t) \le b(t)$ for
   nondecreasing $\beta \ge 0$, $\frac{\beta(t)}{t b(t)} \le \frac{\beta(t)}{t w(t)}$, so the middle
   inequality is valid as written.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2203_00711

/-! ### 1. Private Helpers -/

section PrivateHelpers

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

private lemma exists_tendsto_of_antitoneOn_bddBelow {E : ℝ → ℝ} {t₀ : ℝ}
    (hanti : AntitoneOn E (Set.Ici t₀)) (hbdd : ∀ t ∈ Set.Ici t₀, 0 ≤ E t) :
    ∃ l : ℝ, Tendsto E atTop (𝓝 l) := by
  have hne : (E '' Set.Ici t₀).Nonempty := ⟨E t₀, t₀, le_rfl, rfl⟩
  have hB : BddBelow (E '' Set.Ici t₀) := ⟨0, by rintro _ ⟨t, ht, rfl⟩; exact hbdd t ht⟩
  refine ⟨sInf (E '' Set.Ici t₀), tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b' hb' ↦ ?_⟩⟩
  · exact (eventually_ge_atTop t₀).mono fun t ht ↦ ha.trans_le (csInf_le hB ⟨t, ht, rfl⟩)
  · obtain ⟨_, ⟨t₁, ht₁, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne hb'
    exact (eventually_ge_atTop t₁).mono fun t ht ↦ (hanti ht₁ (ht₁.trans ht) ht).trans_lt hlt

private lemma continuousOn_gradMoreau_comp {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {Φ : H → EReal}
    (hΦ : VariationalAnalysis.IsProperPotential Φ)
    (hconv : Convex ℝ {q : H × ℝ | Φ q.1 ≤ q.2}) (hlsc : LowerSemicontinuous Φ)
    {S : Set ℝ} {lam : ℝ → ℝ} {x : ℝ → H} (hlam_cont : ContinuousOn lam S)
    (hlam_pos : ∀ t ∈ S, 0 < lam t) (hx_cont : ContinuousOn x S) :
    ContinuousOn (fun t ↦ gradMoreau Φ (lam t) (x t)) S :=
  (continuousOn_gradMoreau_prod hΦ hconv hlsc).comp
    (hlam_cont.prodMk hx_cont) fun t ht ↦ ⟨hlam_pos t ht, Set.mem_univ _⟩

private lemma bddAbove_ratio_of_tendsto_zero {β b : ℝ → ℝ} {t₀ : ℝ}
    (ht₀ : 0 < t₀) (hβ_diff : DifferentiableOn ℝ β (Set.Ici t₀))
    (hw_diff : DifferentiableOn ℝ (wFun β b t₀) (Set.Ici t₀))
    (htbbeta : ∀ t ∈ Set.Ici t₀, 0 < wFun β b t₀ t)
    (hAs3 : Tendsto (fun t ↦ β t / (t * wFun β b t₀ t)) atTop (𝓝 0)) :
    BddAbove ((fun t ↦ β t / (t * wFun β b t₀ t)) '' Set.Ici t₀) := by
  let r : ℝ → ℝ := fun t ↦ β t / (t * wFun β b t₀ t)
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hAs3.eventually (Iio_mem_nhds zero_lt_one))
  set T₁ : ℝ := max t₀ T
  have hsub : Set.Icc t₀ T₁ ⊆ Set.Ici t₀ := Set.Icc_subset_Ici_self
  have hr_cont : ContinuousOn r (Set.Ici t₀) :=
    hβ_diff.continuousOn.div (continuousOn_id.mul hw_diff.continuousOn) fun t ht ↦
      (mul_pos (ht₀.trans_le ht) (htbbeta t ht)).ne'
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hr_cont.mono hsub)
  refine ⟨max M 1, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  rcases le_or_gt t T₁ with ht_le | ht_gt
  · exact ((le_abs_self (r t)).trans (hM t ⟨ht, ht_le⟩)).trans (le_max_left M 1)
  · exact (hT t ((le_max_right t₀ T).trans ht_gt.le)).le.trans (le_max_right M 1)

private lemma hasDerivWithinAt_integral_of_continuousOn {f : ℝ → ℝ} {t₀ : ℝ}
    (hf : ContinuousOn f (Set.Ici t₀)) {t : ℝ} (ht : t ∈ Set.Ici t₀) :
    HasDerivWithinAt (fun τ ↦ ∫ s in t₀..τ, f s) (f t) (Set.Ici t₀) t := by
  let T : ℝ := t + 1
  have ht_mem : t ∈ Set.Icc t₀ T := ⟨ht, by linarith⟩
  have hfact : Fact (t ∈ Set.Icc t₀ T) := ⟨ht_mem⟩
  have hsub_uIcc : Set.uIcc t₀ t ⊆ Set.Ici t₀ := by
    rw [Set.uIcc_of_le ht]; exact Set.Icc_subset_Ici_self
  have hsub_Icc : Set.Icc t₀ T ⊆ Set.Ici t₀ := Set.Icc_subset_Ici_self
  have hprim : HasDerivWithinAt (fun τ ↦ ∫ s in t₀..τ, f s) (f t) (Set.Icc t₀ T) t :=
    intervalIntegral.integral_hasDerivWithinAt_right (hf.mono hsub_uIcc).intervalIntegrable
      ((hf.mono hsub_Icc).stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t)
      ((hf.mono hsub_Icc) t ht_mem)
  have hnhds : Set.Icc t₀ T ∈ 𝓝[Set.Ici t₀] t :=
    mem_of_superset (inter_mem_nhdsWithin (Set.Ici t₀) (Iio_mem_nhds (by linarith)))
      fun _ hs ↦ ⟨hs.1, hs.2.le⟩
  exact hprim.mono_of_mem_nhdsWithin hnhds

private lemma tendsto_prox_and_val_of_exists_pos_beta {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {Φ : H → EReal}
    (hΦ : VariationalAnalysis.IsProperPotential Φ)
    (hconv : Convex ℝ {q : H × ℝ | Φ q.1 ≤ q.2}) (hlsc : LowerSemicontinuous Φ)
    (hmin : (argminSet Φ).Nonempty) {β lam : ℝ → ℝ} {t₀ : ℝ} {x : ℝ → H}
    (ht₀ : 0 < t₀) (hlam_pos : ∀ t ∈ Set.Ici t₀, 0 < lam t)
    (hβ_mono : MonotoneOn β (Set.Ici t₀))
    (hAs5 : BddAbove ((fun t ↦ lam t / t) '' Set.Ici t₀))
    {t₁ : ℝ} (ht₁ : t₁ ∈ Set.Ici t₀) (hβ_t₁ : 0 < β t₁)
    (hlimPhi : Tendsto (fun t ↦ t * β t * (moreauEnv Φ (lam t) (x t) - optimalValue Φ))
      atTop (𝓝 0)) :
    Tendsto (fun t ↦ (Φ (prox Φ (lam t) (x t))).toReal) atTop (𝓝 (optimalValue Φ)) ∧
      Tendsto (fun t ↦ ‖prox Φ (lam t) (x t) - x t‖) atTop (𝓝 0) := by
  obtain ⟨M_raw, hM_raw⟩ := hAs5
  set M : ℝ := max M_raw 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hlam_le : ∀ t ∈ Set.Ici t₀, lam t ≤ M * t := fun t ht ↦ by
    have ht_pos := ht₀.trans_le ht
    have hdiv : lam t / t ≤ M := (hM_raw ⟨t, ht, rfl⟩).trans (le_max_left _ _)
    exact (div_le_iff₀ ht_pos).mp hdiv
  have ht₁_pos : 0 < t₁ := ht₀.trans_le ht₁
  have hsub_lim : Tendsto (fun t ↦ (Φ (prox Φ (lam t) (x t))).toReal - optimalValue Φ)
      atTop (𝓝 0) := by
    refine squeeze_zero' (eventually_ge_atTop t₁ |>.mono fun t ht ↦
      apply_prox_sub_optimalValue_nonneg hΦ hconv hlsc hmin (hlam_pos t (ht₁.trans ht)) (x t))
      (eventually_ge_atTop t₁ |>.mono fun t ht ↦ ?_)
      (by simpa only [mul_zero] using hlimPhi.const_mul (t₁ * β t₁)⁻¹)
    have ht₀_t : t ∈ Set.Ici t₀ := ht₁.trans ht
    have hβ_ge : β t₁ ≤ β t := hβ_mono ht₁ ht₀_t ht
    have htβ_ge : t₁ * β t₁ ≤ t * β t := mul_le_mul ht hβ_ge hβ_t₁.le (ht₁_pos.trans_le ht).le
    have hde := moreauEnv_sub_optimalValue_eq hΦ hconv hlsc hmin (hlam_pos t ht₀_t) (x t)
    have hres_nn : 0 ≤ ‖prox Φ (lam t) (x t) - x t‖ ^ 2 / (2 * lam t) :=
      div_nonneg (sq_nonneg _) (mul_nonneg zero_le_two (hlam_pos t ht₀_t).le)
    have hprox_le : (Φ (prox Φ (lam t) (x t))).toReal - optimalValue Φ ≤
        moreauEnv Φ (lam t) (x t) - optimalValue Φ := by linarith
    have hprox_nn := apply_prox_sub_optimalValue_nonneg hΦ hconv hlsc hmin (hlam_pos t ht₀_t) (x t)
    have htβ_pos : 0 < t₁ * β t₁ := mul_pos ht₁_pos hβ_t₁
    exact ((le_div_iff₀' htβ_pos).mpr
      ((mul_le_mul_of_nonneg_right htβ_ge hprox_nn).trans
        (mul_le_mul_of_nonneg_left hprox_le (mul_pos (ht₁_pos.trans_le ht)
          (hβ_t₁.trans_le hβ_ge)).le))).trans_eq (div_eq_inv_mul _ _)
  have hval_lim : Tendsto (fun t ↦ (Φ (prox Φ (lam t) (x t))).toReal)
      atTop (𝓝 (optimalValue Φ)) := by
    simpa only [zero_add, sub_add_cancel] using hsub_lim.add_const (optimalValue Φ)
  have hsq_lim : Tendsto (fun t ↦ ‖prox Φ (lam t) (x t) - x t‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (eventually_ge_atTop t₁ |>.mono fun t ht ↦ ?_)
      (by simpa only [mul_zero] using hlimPhi.const_mul (2 * M / β t₁))
    have ht₀_t : t ∈ Set.Ici t₀ := ht₁.trans ht
    have hlam_t_pos := hlam_pos t ht₀_t
    have hβ_ge : β t₁ ≤ β t := hβ_mono ht₁ ht₀_t ht
    have hde := moreauEnv_sub_optimalValue_eq hΦ hconv hlsc hmin hlam_t_pos (x t)
    have hprox_nn := apply_prox_sub_optimalValue_nonneg hΦ hconv hlsc hmin hlam_t_pos (x t)
    have hres_le : ‖prox Φ (lam t) (x t) - x t‖ ^ 2 / (2 * lam t) ≤
        moreauEnv Φ (lam t) (x t) - optimalValue Φ := by linarith
    have hsq_le1 : ‖prox Φ (lam t) (x t) - x t‖ ^ 2 ≤
        2 * lam t * (moreauEnv Φ (lam t) (x t) - optimalValue Φ) := by
      have hpos2 : 0 < 2 * lam t := mul_pos zero_lt_two hlam_t_pos
      exact (div_le_iff₀ hpos2).mp hres_le |>.trans_eq (mul_comm _ _)
    have hφ_nn := moreauEnv_sub_optimalValue_nonneg hΦ hmin hlam_t_pos (x t)
    have h2lam_le : 2 * lam t ≤ (2 * M / β t₁) * (t * β t) := by
      have h1 : 2 * lam t ≤ 2 * (M * t) :=
        mul_le_mul_of_nonneg_left (hlam_le t ht₀_t) zero_le_two
      have h2 : 2 * (M * t) = (2 * M / β t₁) * (t * β t₁) := by
        field_simp [hβ_t₁.ne']
      have h3 : (2 * M / β t₁) * (t * β t₁) ≤ (2 * M / β t₁) * (t * β t) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hβ_ge (ht₁_pos.trans_le ht).le)
          (div_nonneg (mul_nonneg zero_le_two hM_nn) hβ_t₁.le)
      exact h1.trans (h2.trans_le h3)
    exact hsq_le1.trans ((mul_le_mul_of_nonneg_right h2lam_le hφ_nn).trans_eq (mul_assoc _ _ _))
  have hnorm_lim : Tendsto (fun t ↦ ‖prox Φ (lam t) (x t) - x t‖) atTop (𝓝 0) :=
    (Real.sqrt_zero ▸ hsq_lim.sqrt).congr fun t ↦ Real.sqrt_sq (norm_nonneg _)
  exact ⟨hval_lim, hnorm_lim⟩

private lemma tendsto_prox_and_val_of_beta_eq_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {Φ : H → EReal}
    (hΦ : VariationalAnalysis.IsProperPotential Φ)
    (hconv : Convex ℝ {q : H × ℝ | Φ q.1 ≤ q.2}) (hlsc : LowerSemicontinuous Φ)
    (hmin : (argminSet Φ).Nonempty) {α : ℝ} {β b lam : ℝ → ℝ} {t₀ : ℝ} {x₀ u₀ : H} {x : ℝ → H}
    (ht₀ : 0 < t₀) (hlam_mono : MonotoneOn lam (Set.Ici t₀))
    (hlam_diff : DifferentiableOn ℝ lam (Set.Ici t₀)) (hlam_pos : ∀ t ∈ Set.Ici t₀, 0 < lam t)
    (hβ_zero : ∀ t ∈ Set.Ici t₀, β t = 0)
    (hw_diff : DifferentiableOn ℝ (wFun β b t₀) (Set.Ici t₀))
    (htbbeta : ∀ t ∈ Set.Ici t₀, 0 < wFun β b t₀ t)
    (hAs2 : ∃ ε ∈ Set.Ioo 0 (α - 1), ∀ t ∈ Set.Ici t₀,
      ε * b t ≤ (α - 3) * wFun β b t₀ t - t * derivWithin (wFun β b t₀) (Set.Ici t₀) t)
    {c : ℝ} (hc : 0 < c) (hcb : ∀ᶠ t in atTop, c * lam t ≤ t ^ 2 * b t)
    (hx : IsStrongGlobalSolution Φ α β b lam t₀ x₀ u₀ x) :
    Tendsto (fun t ↦ (Φ (prox Φ (lam t) (x t))).toReal) atTop (𝓝 (optimalValue Φ)) ∧
      Tendsto (fun t ↦ ‖prox Φ (lam t) (x t) - x t‖) atTop (𝓝 0) := by
  obtain ⟨-, -, -, -, hprox_val_lim, hprox_res_lim⟩ :=
    theorem4_fast_rates_of_beta_eq_zero hΦ hconv hlsc hmin ht₀ hlam_mono hlam_diff hlam_pos
      hβ_zero hw_diff htbbeta hAs2 hx
  have hlam0_pos : 0 < lam t₀ := hlam_pos t₀ le_rfl
  have hc_lam0_pos : 0 < c * lam t₀ := mul_pos hc hlam0_pos
  have hsub_lim : Tendsto (fun t ↦ (Φ (prox Φ (lam t) (x t))).toReal - optimalValue Φ)
      atTop (𝓝 0) := by
    refine squeeze_zero' (eventually_ge_atTop t₀ |>.mono fun t ht ↦
      apply_prox_sub_optimalValue_nonneg hΦ hconv hlsc hmin (hlam_pos t ht) (x t))
      ((eventually_ge_atTop t₀ |>.and hcb).mono fun t ⟨ht, hcb_t⟩ ↦ ?_)
      (by simpa only [mul_zero] using hprox_val_lim.const_mul (c * lam t₀)⁻¹)
    have ht2b_ge : c * lam t₀ ≤ t ^ 2 * b t :=
      (mul_le_mul_of_nonneg_left (hlam_mono le_rfl ht ht) hc.le).trans hcb_t
    have hprox_nn := apply_prox_sub_optimalValue_nonneg hΦ hconv hlsc hmin (hlam_pos t ht) (x t)
    exact (le_div_iff₀' hc_lam0_pos).mpr (mul_le_mul_of_nonneg_right ht2b_ge hprox_nn) |>.trans_eq
      (div_eq_inv_mul _ _)
  have hval_lim : Tendsto (fun t ↦ (Φ (prox Φ (lam t) (x t))).toReal)
      atTop (𝓝 (optimalValue Φ)) := by
    simpa only [zero_add, sub_add_cancel] using hsub_lim.add_const (optimalValue Φ)
  have hres_lim : Tendsto (fun t ↦ ‖prox Φ (lam t) (x t) - x t‖) atTop (𝓝 0) := by
    have hsqrt_c_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      ((eventually_ge_atTop t₀ |>.and hcb).mono fun t ⟨ht, hcb_t⟩ ↦ ?_)
      (by simpa only [mul_zero] using hprox_res_lim.const_mul (Real.sqrt c)⁻¹)
    have hlam_t_pos := hlam_pos t ht
    have hsqrt_le : Real.sqrt c * Real.sqrt (lam t) ≤ t * Real.sqrt (b t) := by
      have hsq := Real.sqrt_le_sqrt hcb_t
      rwa [Real.sqrt_mul hc.le, Real.sqrt_mul (sq_nonneg t),
        Real.sqrt_sq (ht₀.trans_le ht).le] at hsq
    have hratio_ge : Real.sqrt c ≤ t * Real.sqrt (b t) / Real.sqrt (lam t) :=
      (le_div_iff₀ (Real.sqrt_pos.mpr hlam_t_pos)).mpr hsqrt_le
    exact (le_div_iff₀' hsqrt_c_pos).mpr
      (mul_le_mul_of_nonneg_right hratio_ge (norm_nonneg _)) |>.trans_eq (div_eq_inv_mul _ _)
  exact ⟨hval_lim, hres_lim⟩

private lemma existsUnique_weak_limit_of_norm_and_prox {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {Φ : H → EReal}
    (hΦ : VariationalAnalysis.IsProperPotential Φ)
    (hconv : Convex ℝ {q : H × ℝ | Φ q.1 ≤ q.2}) (hlsc : LowerSemicontinuous Φ)
    (hmin : (argminSet Φ).Nonempty) {lam : ℝ → ℝ} {t₀ : ℝ} {x : ℝ → H}
    (hlam_pos : ∀ t ∈ Set.Ici t₀, 0 < lam t)
    (hnorm : ∀ z ∈ argminSet Φ, ∃ l : ℝ, Tendsto (fun t ↦ ‖x t - z‖) atTop (𝓝 l))
    (hprox_val : Tendsto (fun t ↦ (Φ (prox Φ (lam t) (x t))).toReal) atTop (𝓝 (optimalValue Φ)))
    (hprox_res : Tendsto (fun t ↦ ‖prox Φ (lam t) (x t) - x t‖) atTop (𝓝 0)) :
    ∃! x_star : H, x_star ∈ argminSet Φ ∧
      Tendsto (fun t ↦ toWeakSpace ℝ H (x t)) atTop (𝓝 (toWeakSpace ℝ H x_star)) := by
  refine ODE.existsUnique_mem_and_tendsto_toWeakSpace_of_tendsto_norm hmin hnorm
    fun tk z _ htk_top hweak_x ↦ ?_
  obtain ⟨K, hK⟩ := eventually_atTop.mp (htk_top.eventually (eventually_ge_atTop t₀))
  let s : ℕ → ℝ := fun k ↦ tk (k + K)
  have hs_top : Tendsto s atTop atTop := htk_top.comp (tendsto_add_atTop_nat K)
  have hs_ge : ∀ k, s k ∈ Set.Ici t₀ := fun k ↦ hK (k + K) (Nat.le_add_left K k)
  let u : ℕ → H := fun k ↦ prox Φ (lam (s k)) (x (s k))
  have hu_top : ∀ k, Φ (u k) ≠ ⊤ := fun k ↦
    apply_prox_ne_top hΦ hconv hlsc (hlam_pos (s k) (hs_ge k)) (x (s k))
  have hdiff_strong : Tendsto (fun k ↦ u k - x (s k)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (hprox_res.comp hs_top)
  have hdiff_weak : Tendsto (fun k ↦ toWeakSpace ℝ H (u k - x (s k)))
      atTop (𝓝 (toWeakSpace ℝ H 0)) :=
    ((toWeakSpaceCLM ℝ H).continuous.tendsto 0).comp hdiff_strong
  have hx_sub_weak : Tendsto (fun k ↦ toWeakSpace ℝ H (x (s k)))
      atTop (𝓝 (toWeakSpace ℝ H z)) := hweak_x.comp (tendsto_add_atTop_nat K)
  have hu_weak : Tendsto (fun k ↦ toWeakSpace ℝ H (u k))
      atTop (𝓝 (toWeakSpace ℝ H z)) := by
    have hsum := hdiff_weak.add hx_sub_weak
    rw [map_zero, zero_add] at hsum
    exact hsum.congr fun k ↦ by rw [← map_add, sub_add_cancel]
  exact mem_argminSet_of_tendsto_toWeakSpace_of_tendsto_toReal hΦ hconv hlsc hmin hu_top hu_weak
    (hprox_val.comp hs_top)

end PrivateHelpers

/-! ### 2. Auxiliary Convergence Steps -/

section AuxiliaryConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {Φ : H → EReal} (hΦ : VariationalAnalysis.IsProperPotential Φ)
  (hconv : Convex ℝ {q : H × ℝ | Φ q.1 ≤ q.2}) (hlsc : LowerSemicontinuous Φ)
  {α : ℝ} {β b lam : ℝ → ℝ} {t₀ : ℝ} {x₀ u₀ : H} {x : ℝ → H}
include hΦ hconv hlsc

/-- **Weighted Moreau-envelope surplus limit under vanishing scaling ratio:** when $1 \le \alpha$,
$w(t) > 0$, $(\alpha - 3) w(t) - t \dot w(t) \ge 0$, and $\beta(t) / (t w(t)) \to 0$, one has
$t \beta(t)(\Phi_{\lambda(t)}(x(t)) - \Phi^*) \to 0$ as $t \to \infty$. -/
theorem tendsto_t_mul_beta_mul_moreauEnv_sub_of_as3 (hmin : (argminSet Φ).Nonempty)
    (hα : 1 ≤ α) (ht₀ : 0 < t₀) (hlam_mono : MonotoneOn lam (Set.Ici t₀))
    (hlam_diff : DifferentiableOn ℝ lam (Set.Ici t₀)) (hlam_pos : ∀ t ∈ Set.Ici t₀, 0 < lam t)
    (hβ_diff : DifferentiableOn ℝ β (Set.Ici t₀)) (hβ_nn : ∀ t ∈ Set.Ici t₀, 0 ≤ β t)
    (hb_cont : ContinuousOn b (Set.Ici t₀))
    (hw_diff : DifferentiableOn ℝ (wFun β b t₀) (Set.Ici t₀))
    (htbbeta : ∀ t ∈ Set.Ici t₀, 0 < wFun β b t₀ t)
    (has1 : ∀ t ∈ Set.Ici t₀,
      0 ≤ (α - 3) * wFun β b t₀ t - t * derivWithin (wFun β b t₀) (Set.Ici t₀) t)
    (hAs3 : Tendsto (fun t ↦ β t / (t * wFun β b t₀ t)) atTop (𝓝 0))
    (hx : IsStrongGlobalSolution Φ α β b lam t₀ x₀ u₀ x) :
    Tendsto (fun t ↦ t * β t * (moreauEnv Φ (lam t) (x t) - optimalValue Φ)) atTop (𝓝 0) := by
  obtain ⟨z, hz⟩ := hmin
  set E₀ : ℝ := energy Φ α β b lam t₀ z (α - 1) x t₀
  refine squeeze_zero' (eventually_ge_atTop t₀ |>.mono fun t ht ↦
      mul_nonneg (mul_nonneg (ht₀.trans_le ht).le (hβ_nn t ht))
        (moreauEnv_sub_optimalValue_nonneg hΦ ⟨z, hz⟩ (hlam_pos t ht) (x t)))
    (eventually_ge_atTop t₀ |>.mono fun t ht ↦ ?_)
    (by simpa only [mul_zero] using hAs3.const_mul E₀)
  have hR := moreauEnv_sub_optimalValue_le_energy_div hΦ hconv hlsc hα ht₀ hlam_mono hlam_diff
    hlam_pos hβ_diff hβ_nn hb_cont hw_diff htbbeta has1 hz hx ht
  have ht_pos := ht₀.trans_le ht
  have hw_pos := htbbeta t ht
  refine (mul_le_mul_of_nonneg_left hR (mul_nonneg ht_pos.le (hβ_nn t ht))).trans_eq ?_
  dsimp only [E₀]
  field_simp [ht_pos.ne', hw_pos.ne']

/-- **Weighted Moreau-envelope surplus limit under fast-rate hypotheses and bounded scaling
ratio:** when the fast-rate hypotheses hold and $\beta(t) / (t w(t))$ is bounded above on
$[t_0, \infty)$, one has $t \beta(t)(\Phi_{\lambda(t)}(x(t)) - \Phi^*) \to 0$ as $t \to \infty$. -/
theorem tendsto_t_mul_beta_mul_moreauEnv_sub_of_bddAbove (hmin : (argminSet Φ).Nonempty)
    (ht₀ : 0 < t₀) (hlam_mono : MonotoneOn lam (Set.Ici t₀))
    (hlam_diff : DifferentiableOn ℝ lam (Set.Ici t₀)) (hlam_pos : ∀ t ∈ Set.Ici t₀, 0 < lam t)
    (hβ_mono : MonotoneOn β (Set.Ici t₀)) (hβ_diff : DifferentiableOn ℝ β (Set.Ici t₀))
    (hβ_nn : ∀ t ∈ Set.Ici t₀, 0 ≤ β t) (hb_diff : DifferentiableOn ℝ b (Set.Ici t₀))
    (hw_diff : DifferentiableOn ℝ (wFun β b t₀) (Set.Ici t₀))
    (htbbeta : ∀ t ∈ Set.Ici t₀, 0 < wFun β b t₀ t)
    (hAs2 : ∃ ε ∈ Set.Ioo 0 (α - 1), ∀ t ∈ Set.Ici t₀,
      ε * b t ≤ (α - 3) * wFun β b t₀ t - t * derivWithin (wFun β b t₀) (Set.Ici t₀) t)
    (hAs4 : IntegrableOn (fun t ↦ max ((derivWithin lam (Set.Ici t₀) t) ^ 2 * t ^ 3 * (β t) ^ 2 /
        (lam t) ^ 4 - derivWithin lam (Set.Ici t₀) t * t ^ 2 * b t / (2 * (lam t) ^ 2)) 0)
      (Set.Ioi t₀))
    (hAs : ∃ C > 0, ∀ t ∈ Set.Ici t₀,
      derivWithin (fun s ↦ s ^ 2 * b s) (Set.Ici t₀) t ≤ C * t * b t)
    (hVI : BddAbove ((fun t ↦ β t / (t * wFun β b t₀ t)) '' Set.Ici t₀))
    (hx : IsStrongGlobalSolution Φ α β b lam t₀ x₀ u₀ x) :
    Tendsto (fun t ↦ t * β t * (moreauEnv Φ (lam t) (x t) - optimalValue Φ)) atTop (𝓝 0) := by
  obtain ⟨-, h1_lim, -⟩ := theorem4_fast_rates hΦ hconv hlsc hmin ht₀ hlam_mono hlam_diff
    hlam_pos hβ_mono hβ_diff hβ_nn hb_diff hw_diff htbbeta hAs2 hAs4 hAs hx
  obtain ⟨K_raw, hK_raw⟩ := hVI
  set K : ℝ := max K_raw 0
  refine squeeze_zero' (eventually_ge_atTop t₀ |>.mono fun t ht ↦
      mul_nonneg (mul_nonneg (ht₀.trans_le ht).le (hβ_nn t ht))
        (moreauEnv_sub_optimalValue_nonneg hΦ hmin (hlam_pos t ht) (x t)))
    (eventually_ge_atTop t₀ |>.mono fun t ht ↦ ?_)
    (by simpa only [mul_zero] using h1_lim.const_mul K)
  have ht_pos := ht₀.trans_le ht
  have hw_pos := htbbeta t ht
  have hw_le_b := wFun_le_of_monotoneOn ht₀ hβ_mono hβ_nn (b := b) ht
  have hb_pos := hw_pos.trans_le hw_le_b
  have hratio_le : β t / (t * b t) ≤ K := by
    have h1 : β t / (t * b t) ≤ β t / (t * wFun β b t₀ t) :=
      div_le_div_of_nonneg_left (hβ_nn t ht) (mul_pos ht_pos hw_pos)
        (mul_le_mul_of_nonneg_left hw_le_b ht_pos.le)
    exact h1.trans ((hK_raw ⟨t, ht, rfl⟩).trans (le_max_left _ _))
  have hφ_nn := moreauEnv_sub_optimalValue_nonneg hΦ hmin (hlam_pos t ht) (x t)
  have hid : t * β t * (moreauEnv Φ (lam t) (x t) - optimalValue Φ) =
      (β t / (t * b t)) * (t ^ 2 * b t * (moreauEnv Φ (lam t) (x t) - optimalValue Φ)) := by
    field_simp [ht_pos.ne', hb_pos.ne']
  rw [hid]
  exact mul_le_mul_of_nonneg_right hratio_le
    (mul_nonneg (mul_nonneg (sq_nonneg t) hb_pos.le) hφ_nn)

/-- **Convergence of the improper Hessian-inner integral:** when $\beta(t) / (t w(t))$ is bounded
above on $[t_0, \infty)$, the integral
$\int_{t_0}^t \beta(s) \langle \nabla \Phi_{\lambda(s)}(x(s)), x(s) - z \rangle \, \mathrm{d}s$
converges to a finite real limit as $t \to \infty$ for every $z \in \arg\min_H \Phi$. -/
theorem tendsto_integral_beta_mul_inner (ht₀ : 0 < t₀)
    (hlam_mono : MonotoneOn lam (Set.Ici t₀)) (hlam_diff : DifferentiableOn ℝ lam (Set.Ici t₀))
    (hlam_pos : ∀ t ∈ Set.Ici t₀, 0 < lam t) (hβ_mono : MonotoneOn β (Set.Ici t₀))
    (hβ_diff : DifferentiableOn ℝ β (Set.Ici t₀)) (hβ_nn : ∀ t ∈ Set.Ici t₀, 0 ≤ β t)
    (hb_cont : ContinuousOn b (Set.Ici t₀))
    (hw_diff : DifferentiableOn ℝ (wFun β b t₀) (Set.Ici t₀))
    (htbbeta : ∀ t ∈ Set.Ici t₀, 0 < wFun β b t₀ t)
    (hAs2 : ∃ ε ∈ Set.Ioo 0 (α - 1), ∀ t ∈ Set.Ici t₀,
      ε * b t ≤ (α - 3) * wFun β b t₀ t - t * derivWithin (wFun β b t₀) (Set.Ici t₀) t)
    (hVI : BddAbove ((fun t ↦ β t / (t * wFun β b t₀ t)) '' Set.Ici t₀))
    {z : H} (hz : z ∈ argminSet Φ) (hx : IsStrongGlobalSolution Φ α β b lam t₀ x₀ u₀ x) :
    IntegrableOn (fun s ↦ β s * ⟪gradMoreau Φ (lam s) (x s), x s - z⟫_ℝ) (Set.Ioi t₀) ∧
      Tendsto (fun t ↦ ∫ s in t₀..t, β s * ⟪gradMoreau Φ (lam s) (x s), x s - z⟫_ℝ) atTop
        (𝓝 (∫ s in Set.Ioi t₀, β s * ⟪gradMoreau Φ (lam s) (x s), x s - z⟫_ℝ)) := by
  have hI3 := lemma3_integrableOn_t_mul_wFun_inner hΦ hconv hlsc ht₀ hlam_mono hlam_diff hlam_pos
    hβ_mono hβ_diff hβ_nn hb_cont hw_diff htbbeta hAs2 hz hx
  obtain ⟨K_raw, hK_raw⟩ := hVI
  set K : ℝ := max K_raw 0
  have hg_cont := continuousOn_gradMoreau_comp hΦ hconv hlsc hlam_diff.continuousOn hlam_pos
    hx.continuousOn
  have hf_cont : ContinuousOn (fun s ↦ β s * ⟪gradMoreau Φ (lam s) (x s), x s - z⟫_ℝ)
      (Set.Ici t₀) :=
    hβ_diff.continuousOn.mul (hg_cont.inner (hx.continuousOn.sub continuousOn_const))
  have hf_meas : AEStronglyMeasurable (fun s ↦ β s * ⟪gradMoreau Φ (lam s) (x s), x s - z⟫_ℝ)
      (volume.restrict (Set.Ioi t₀)) :=
    (hf_cont.mono Set.Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  have hint : IntegrableOn (fun s ↦ β s * ⟪gradMoreau Φ (lam s) (x s), x s - z⟫_ℝ)
      (Set.Ioi t₀) := by
    refine (hI3.const_mul K).mono' hf_meas ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with s hs
    have hs_pos := ht₀.trans hs
    have hw_pos := htbbeta s hs.le
    have hinner_nn : 0 ≤ ⟪gradMoreau Φ (lam s) (x s), x s - z⟫_ℝ :=
      (moreauEnv_sub_optimalValue_nonneg hΦ ⟨z, hz⟩ (hlam_pos s hs.le) (x s)).trans
        (moreauEnv_sub_optimalValue_le_inner_gradMoreau hΦ hconv hlsc (hlam_pos s hs.le) hz (x s))
    rw [Real.norm_of_nonneg (mul_nonneg (hβ_nn s hs.le) hinner_nn)]
    have hratio : β s / (s * wFun β b t₀ s) ≤ K :=
      (hK_raw ⟨s, hs.le, rfl⟩).trans (le_max_left _ _)
    have hβ_le : β s ≤ K * (s * wFun β b t₀ s) :=
      (div_le_iff₀ (mul_pos hs_pos hw_pos)).mp hratio
    exact (mul_le_mul_of_nonneg_right hβ_le hinner_nn).trans_eq (mul_assoc _ _ _)
  exact ⟨hint, intervalIntegral_tendsto_integral_Ioi t₀ hint tendsto_id⟩

/-- **Anchor-distance convergence for each minimizer $z \in \arg\min_H \Phi$:** combining the
monotone energies $E_{\alpha - 1}$ and $E_{\alpha - 1 - \varepsilon}$, the limit
$t \beta(t)(\Phi_{\lambda(t)}(x(t)) - \Phi^*) \to 0$, the improper Hessian-inner integral limit,
and `ODE.tendsto_of_add_div_mul_hasDerivWithinAt`, the anchor distance $\|x(t) - z\|$ converges as
$t \to \infty$. -/
theorem tendsto_norm_sub_of_tendsto_t_mul_beta (ht₀ : 0 < t₀)
    (hlam_mono : MonotoneOn lam (Set.Ici t₀)) (hlam_diff : DifferentiableOn ℝ lam (Set.Ici t₀))
    (hlam_pos : ∀ t ∈ Set.Ici t₀, 0 < lam t) (hβ_mono : MonotoneOn β (Set.Ici t₀))
    (hβ_diff : DifferentiableOn ℝ β (Set.Ici t₀)) (hβ_nn : ∀ t ∈ Set.Ici t₀, 0 ≤ β t)
    (hb_cont : ContinuousOn b (Set.Ici t₀))
    (hw_diff : DifferentiableOn ℝ (wFun β b t₀) (Set.Ici t₀))
    (htbbeta : ∀ t ∈ Set.Ici t₀, 0 < wFun β b t₀ t)
    (hAs2 : ∃ ε ∈ Set.Ioo 0 (α - 1), ∀ t ∈ Set.Ici t₀,
      ε * b t ≤ (α - 3) * wFun β b t₀ t - t * derivWithin (wFun β b t₀) (Set.Ici t₀) t)
    (hVI : BddAbove ((fun t ↦ β t / (t * wFun β b t₀ t)) '' Set.Ici t₀))
    (hlimPhi : Tendsto (fun t ↦ t * β t * (moreauEnv Φ (lam t) (x t) - optimalValue Φ))
      atTop (𝓝 0))
    {z : H} (hz : z ∈ argminSet Φ) (hx : IsStrongGlobalSolution Φ α β b lam t₀ x₀ u₀ x) :
    ∃ l : ℝ, Tendsto (fun t ↦ ‖x t - z‖) atTop (𝓝 l) := by
  obtain ⟨ε, hε, has2⟩ := hAs2
  have hα_gt : 1 < α := by linarith [hε.1, hε.2]
  have hα1_pos : 0 < α - 1 := sub_pos.mpr hα_gt
  have hb_nn : ∀ t ∈ Set.Ici t₀, 0 ≤ b t := fun t ht ↦
    (b_pos_of_monotoneOn ht₀ hβ_mono hβ_nn htbbeta ht).le
  have hanti₁ := (theorem2_i_alpha_sub_one hΦ hconv hlsc hα_gt.le ht₀ hlam_mono hlam_diff
    hlam_pos hβ_diff hβ_nn hb_cont hw_diff htbbeta (has1_of_as2 hε.1.le hb_nn has2) hz hx).1
  have hanti₂ := (theorem2_i_of_as2 hΦ hconv hlsc ht₀ hlam_mono hlam_diff hlam_pos hβ_diff hβ_nn
    hb_cont hb_nn hw_diff htbbeta hε has2 hz hx ⟨le_rfl, by linarith [hε.1]⟩).1
  obtain ⟨l₁, hl₁⟩ := exists_tendsto_of_antitoneOn_bddBelow hanti₁ fun t ht ↦
    energy_nonneg hΦ ⟨z, hz⟩ (ht₀.trans_le ht).le (htbbeta t ht).le (hβ_nn t ht) (hlam_pos t ht)
      ⟨hα1_pos.le, le_rfl⟩
  obtain ⟨l₂, hl₂⟩ := exists_tendsto_of_antitoneOn_bddBelow hanti₂ fun t ht ↦
    energy_nonneg hΦ ⟨z, hz⟩ (ht₀.trans_le ht).le (htbbeta t ht).le (hβ_nn t ht) (hlam_pos t ht)
      ⟨sub_nonneg.mpr hε.2.le, by linarith [hε.1]⟩
  let v : ℝ → H := derivWithin x (Set.Ici t₀)
  let g : ℝ → H := fun t ↦ gradMoreau Φ (lam t) (x t)
  let p : ℝ → ℝ := fun t ↦ ((α - 1) / 2) * ‖x t - z‖ ^ 2 + t * ⟪v t, x t - z⟫_ℝ +
    t * β t * ⟪g t, x t - z⟫_ℝ
  have hdiff_id : ∀ t, energy Φ α β b lam t₀ z (α - 1 - ε) x t -
      energy Φ α β b lam t₀ z (α - 1) x t =
      ε * (t * β t * (moreauEnv Φ (lam t) (x t) - optimalValue Φ)) - ε * p t := fun t ↦ by
    let u : H := (α - 1) • (x t - z) + t • v t + (t * β t) • g t
    have hvec : (α - 1 - ε) • (x t - z) + t • v t + (t * β t) • g t = u - ε • (x t - z) := by
      dsimp only [u]; module
    have hnsq : ‖u - ε • (x t - z)‖ ^ 2 =
        ‖u‖ ^ 2 - 2 * ε * ⟪u, x t - z⟫_ℝ + ε ^ 2 * ‖x t - z‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hε.1.le, mul_pow,
        real_inner_smul_right]; ring
    have hinner_u : ⟪u, x t - z⟫_ℝ = (α - 1) * ‖x t - z‖ ^ 2 + t * ⟪v t, x t - z⟫_ℝ +
        t * β t * ⟪g t, x t - z⟫_ℝ := by
      dsimp only [u]
      simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    rw [energy_def, energy_def, hvec, hnsq, hinner_u]
    dsimp only [p]; ring
  set L_p : ℝ := -(l₂ - l₁) / ε
  have hp_lim : Tendsto p atTop (𝓝 L_p) := by
    have hEdiff := hl₂.sub hl₁
    have hεp : Tendsto (fun t ↦ ε * p t) atTop (𝓝 (-(l₂ - l₁))) := by
      have h1 := (hlimPhi.const_mul ε).sub hEdiff
      rw [mul_zero, zero_sub] at h1
      exact h1.congr fun t ↦ by linarith [hdiff_id t]
    have h2 : Tendsto p atTop (𝓝 (ε⁻¹ * -(l₂ - l₁))) :=
      (hεp.const_mul ε⁻¹).congr (fun t ↦ by field_simp [hε.1.ne'])
    rwa [show ε⁻¹ * -(l₂ - l₁) = L_p by dsimp only [L_p]; ring] at h2
  let h_int : ℝ → ℝ := fun s ↦ β s * ⟪g s, x s - z⟫_ℝ
  obtain ⟨_, hI_lim⟩ := tendsto_integral_beta_mul_inner hΦ hconv hlsc ht₀ hlam_mono hlam_diff
    hlam_pos hβ_mono hβ_diff hβ_nn hb_cont hw_diff htbbeta ⟨ε, hε, has2⟩ hVI hz hx
  set I_inf : ℝ := ∫ s in Set.Ioi t₀, h_int s
  let q : ℝ → ℝ := fun t ↦ ((α - 1) / 2) * ‖x t - z‖ ^ 2 + (α - 1) * ∫ s in t₀..t, h_int s
  let q' : ℝ → ℝ := fun t ↦ (α - 1) * ⟪x t - z, v t⟫_ℝ + (α - 1) * h_int t
  have hg_cont := continuousOn_gradMoreau_comp hΦ hconv hlsc hlam_diff.continuousOn hlam_pos
    hx.continuousOn
  have hh_cont : ContinuousOn h_int (Set.Ici t₀) :=
    hβ_diff.continuousOn.mul (hg_cont.inner (hx.continuousOn.sub continuousOn_const))
  have hq'_cont : ContinuousOn q' (Set.Ici t₀) :=
    (continuousOn_const.mul ((hx.continuousOn.sub continuousOn_const).inner
      hx.continuousOn_derivWithin)).add (continuousOn_const.mul hh_cont)
  have hq_deriv : ∀ t ∈ Set.Ici t₀, HasDerivWithinAt q (q' t) (Set.Ici t₀) t := fun t ht ↦ by
    have hsub_d : HasDerivWithinAt (fun s ↦ x s - z) (v t) (Set.Ici t₀) t :=
      (hx.hasDerivWithinAt ht).sub_const z
    have hnsq_d : HasDerivWithinAt (fun s ↦ ‖x s - z‖ ^ 2) (2 * ⟪x t - z, v t⟫_ℝ)
        (Set.Ici t₀) t := by
      have hinn := hsub_d.inner ℝ hsub_d
      simp_rw [real_inner_self_eq_norm_sq] at hinn
      exact hinn.congr_deriv (by rw [real_inner_comm (v t) (x t - z), two_mul])
    have hint_d := hasDerivWithinAt_integral_of_continuousOn hh_cont ht
    exact (((hnsq_d.const_mul ((α - 1) / 2)).add (hint_d.const_mul (α - 1)))).congr_deriv
      (by dsimp only [q']; ring)
  have hqp_rel : ∀ t, q t + (t / (α - 1)) • q' t = p t + (α - 1) * ∫ s in t₀..t, h_int s :=
    fun t ↦ by
      dsimp only [q, q', p, h_int]
      rw [smul_eq_mul, real_inner_comm (x t - z) (v t)]
      field_simp [hα1_pos.ne']; ring
  have hcomb_lim : Tendsto (fun t ↦ q t + (t / (α - 1)) • q' t)
      atTop (𝓝 (L_p + (α - 1) * I_inf)) :=
    (hp_lim.add (hI_lim.const_mul (α - 1))).congr fun t ↦ (hqp_rel t).symm
  have hq_lim : Tendsto q atTop (𝓝 (L_p + (α - 1) * I_inf)) :=
    ODE.tendsto_of_add_div_mul_hasDerivWithinAt ht₀ hα1_pos hq'_cont hq_deriv hcomb_lim
  have hnsq_lim : Tendsto (fun t ↦ ‖x t - z‖ ^ 2) atTop (𝓝 ((2 / (α - 1)) * L_p)) := by
    have hsub_q : Tendsto (fun t ↦ q t - (α - 1) * ∫ s in t₀..t, h_int s) atTop (𝓝 L_p) := by
      simpa only [add_sub_cancel_right] using hq_lim.sub (hI_lim.const_mul (α - 1))
    exact (hsub_q.const_mul (2 / (α - 1))).congr fun t ↦ by
      dsimp only [q]; field_simp [hα1_pos.ne']; ring
  exact ⟨Real.sqrt ((2 / (α - 1)) * L_p),
    hnsq_lim.sqrt.congr fun t ↦ Real.sqrt_sq (norm_nonneg (x t - z))⟩

end AuxiliaryConvergence

/-! ### 3. Weak Convergence under Vanishing Scaling Ratio -/

section Theorem5

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {Φ : H → EReal} (hΦ : VariationalAnalysis.IsProperPotential Φ)
  (hconv : Convex ℝ {q : H × ℝ | Φ q.1 ≤ q.2}) (hlsc : LowerSemicontinuous Φ)
  {α : ℝ} {β b lam : ℝ → ℝ} {t₀ : ℝ} {x₀ u₀ : H} {x : ℝ → H}
include hΦ hconv hlsc

/-- **Weak trajectory convergence under vanishing scaling ratio (repaired form):** when $t_0 > 0$,
$\lambda$ and $\beta$ are nondecreasing and differentiable on $[t_0, \infty)$ with $\lambda > 0$
and $\beta \ge 0$, $b$ is continuous, $w > 0$ is differentiable with
$(\alpha - 3) w(t) - t \dot w(t) \ge \varepsilon b(t)$ for some $\varepsilon \in (0, \alpha - 1)$,
$\beta(t) / (t w(t)) \to 0$, $\lambda(t) / t$ is bounded above on $[t_0, \infty)$, and either
$\beta(t_1) > 0$ for some $t_1 \ge t_0$ or $c \lambda(t) \le t^2 b(t)$ eventually for some
$c > 0$, any strong global solution converges weakly in $H$ as $t \to \infty$ to a unique global
minimizer $x^\star \in \arg\min_H \Phi$. -/
theorem theorem5_weak_convergence (hmin : (argminSet Φ).Nonempty) (ht₀ : 0 < t₀)
    (hlam_mono : MonotoneOn lam (Set.Ici t₀)) (hlam_diff : DifferentiableOn ℝ lam (Set.Ici t₀))
    (hlam_pos : ∀ t ∈ Set.Ici t₀, 0 < lam t) (hβ_mono : MonotoneOn β (Set.Ici t₀))
    (hβ_diff : DifferentiableOn ℝ β (Set.Ici t₀)) (hβ_nn : ∀ t ∈ Set.Ici t₀, 0 ≤ β t)
    (hb_cont : ContinuousOn b (Set.Ici t₀))
    (hw_diff : DifferentiableOn ℝ (wFun β b t₀) (Set.Ici t₀))
    (htbbeta : ∀ t ∈ Set.Ici t₀, 0 < wFun β b t₀ t)
    (hAs2 : ∃ ε ∈ Set.Ioo 0 (α - 1), ∀ t ∈ Set.Ici t₀,
      ε * b t ≤ (α - 3) * wFun β b t₀ t - t * derivWithin (wFun β b t₀) (Set.Ici t₀) t)
    (hAs3 : Tendsto (fun t ↦ β t / (t * wFun β b t₀ t)) atTop (𝓝 0))
    (hAs5 : BddAbove ((fun t ↦ lam t / t) '' Set.Ici t₀))
    (hβ_or : (∃ t₁ ∈ Set.Ici t₀, 0 < β t₁) ∨
      (∃ c > 0, ∀ᶠ t in atTop, c * lam t ≤ t ^ 2 * b t))
    (hx : IsStrongGlobalSolution Φ α β b lam t₀ x₀ u₀ x) :
    ∃! x_star : H, x_star ∈ argminSet Φ ∧
      Tendsto (fun t ↦ toWeakSpace ℝ H (x t)) atTop (𝓝 (toWeakSpace ℝ H x_star)) := by
  obtain ⟨ε, hε, has2⟩ := hAs2
  have hb_nn : ∀ t ∈ Set.Ici t₀, 0 ≤ b t := fun t ht ↦
    (b_pos_of_monotoneOn ht₀ hβ_mono hβ_nn htbbeta ht).le
  have hlimPhi := tendsto_t_mul_beta_mul_moreauEnv_sub_of_as3 hΦ hconv hlsc hmin
    (by linarith [hε.1, hε.2]) ht₀ hlam_mono hlam_diff hlam_pos hβ_diff hβ_nn hb_cont hw_diff
    htbbeta (has1_of_as2 hε.1.le hb_nn has2) hAs3 hx
  have hVI := bddAbove_ratio_of_tendsto_zero ht₀ hβ_diff hw_diff htbbeta hAs3
  have hnorm : ∀ z ∈ argminSet Φ, ∃ l : ℝ, Tendsto (fun t ↦ ‖x t - z‖) atTop (𝓝 l) :=
    fun z hz ↦ tendsto_norm_sub_of_tendsto_t_mul_beta hΦ hconv hlsc ht₀ hlam_mono hlam_diff
      hlam_pos hβ_mono hβ_diff hβ_nn hb_cont hw_diff htbbeta ⟨ε, hε, has2⟩ hVI hlimPhi hz hx
  have hprox : Tendsto (fun t ↦ (Φ (prox Φ (lam t) (x t))).toReal) atTop (𝓝 (optimalValue Φ)) ∧
      Tendsto (fun t ↦ ‖prox Φ (lam t) (x t) - x t‖) atTop (𝓝 0) := by
    by_cases hpos : ∃ t₁ ∈ Set.Ici t₀, 0 < β t₁
    · obtain ⟨t₁, ht₁, hβ_t₁⟩ := hpos
      exact tendsto_prox_and_val_of_exists_pos_beta hΦ hconv hlsc hmin ht₀ hlam_pos hβ_mono
        hAs5 ht₁ hβ_t₁ hlimPhi
    · rcases hβ_or with hex | ⟨c, hc, hcb⟩
      · exact False.elim (hpos hex)
      · have hβ_zero : ∀ t ∈ Set.Ici t₀, β t = 0 := fun t ht ↦ by
          by_contra hne
          exact hpos ⟨t, ht, lt_of_le_of_ne (hβ_nn t ht) (Ne.symm hne)⟩
        exact tendsto_prox_and_val_of_beta_eq_zero hΦ hconv hlsc hmin ht₀ hlam_mono hlam_diff
          hlam_pos hβ_zero hw_diff htbbeta ⟨ε, hε, has2⟩ hc hcb hx
  exact existsUnique_weak_limit_of_norm_and_prox hΦ hconv hlsc hmin hlam_pos hnorm hprox.1 hprox.2

/-- **Weak trajectory convergence under vanishing scaling ratio when $\beta(t_1) > 0$:** whenever
Hessian-driven damping is strictly positive at some $t_1 \ge t_0$, weak convergence of any strong
global solution to a unique global minimizer holds under $\beta(t) / (t w(t)) \to 0$ and
boundedness of $\lambda(t) / t$ on $[t_0, \infty)$. -/
theorem theorem5_weak_convergence_of_exists_pos_beta (hmin : (argminSet Φ).Nonempty)
    (ht₀ : 0 < t₀) (hlam_mono : MonotoneOn lam (Set.Ici t₀))
    (hlam_diff : DifferentiableOn ℝ lam (Set.Ici t₀)) (hlam_pos : ∀ t ∈ Set.Ici t₀, 0 < lam t)
    (hβ_mono : MonotoneOn β (Set.Ici t₀)) (hβ_diff : DifferentiableOn ℝ β (Set.Ici t₀))
    (hβ_nn : ∀ t ∈ Set.Ici t₀, 0 ≤ β t) (hb_cont : ContinuousOn b (Set.Ici t₀))
    (hw_diff : DifferentiableOn ℝ (wFun β b t₀) (Set.Ici t₀))
    (htbbeta : ∀ t ∈ Set.Ici t₀, 0 < wFun β b t₀ t)
    (hAs2 : ∃ ε ∈ Set.Ioo 0 (α - 1), ∀ t ∈ Set.Ici t₀,
      ε * b t ≤ (α - 3) * wFun β b t₀ t - t * derivWithin (wFun β b t₀) (Set.Ici t₀) t)
    (hAs3 : Tendsto (fun t ↦ β t / (t * wFun β b t₀ t)) atTop (𝓝 0))
    (hAs5 : BddAbove ((fun t ↦ lam t / t) '' Set.Ici t₀))
    (hβ_pos : ∃ t₁ ∈ Set.Ici t₀, 0 < β t₁)
    (hx : IsStrongGlobalSolution Φ α β b lam t₀ x₀ u₀ x) :
    ∃! x_star : H, x_star ∈ argminSet Φ ∧
      Tendsto (fun t ↦ toWeakSpace ℝ H (x t)) atTop (𝓝 (toWeakSpace ℝ H x_star)) :=
  theorem5_weak_convergence hΦ hconv hlsc hmin ht₀ hlam_mono hlam_diff hlam_pos hβ_mono hβ_diff
    hβ_nn hb_cont hw_diff htbbeta hAs2 hAs3 hAs5 (Or.inl hβ_pos) hx

/-- **Weak trajectory convergence when $\beta \equiv 0$:** when $\beta \equiv 0$ on $[t_0, \infty)$
and $c \lambda(t) \le t^2 b(t)$ eventually for some $c > 0$, any strong global solution converges
weakly in $H$ to a unique global minimizer without requiring $\beta(t) / (t w(t)) \to 0$ or
boundedness of $\lambda(t) / t$. -/
theorem theorem5_weak_convergence_of_beta_eq_zero (hmin : (argminSet Φ).Nonempty)
    (ht₀ : 0 < t₀) (hlam_mono : MonotoneOn lam (Set.Ici t₀))
    (hlam_diff : DifferentiableOn ℝ lam (Set.Ici t₀)) (hlam_pos : ∀ t ∈ Set.Ici t₀, 0 < lam t)
    (hβ_zero : ∀ t ∈ Set.Ici t₀, β t = 0)
    (hw_diff : DifferentiableOn ℝ (wFun β b t₀) (Set.Ici t₀))
    (htbbeta : ∀ t ∈ Set.Ici t₀, 0 < wFun β b t₀ t)
    (hAs2 : ∃ ε ∈ Set.Ioo 0 (α - 1), ∀ t ∈ Set.Ici t₀,
      ε * b t ≤ (α - 3) * wFun β b t₀ t - t * derivWithin (wFun β b t₀) (Set.Ici t₀) t)
    (hcb_ex : ∃ c > 0, ∀ᶠ t in atTop, c * lam t ≤ t ^ 2 * b t)
    (hx : IsStrongGlobalSolution Φ α β b lam t₀ x₀ u₀ x) :
    ∃! x_star : H, x_star ∈ argminSet Φ ∧
      Tendsto (fun t ↦ toWeakSpace ℝ H (x t)) atTop (𝓝 (toWeakSpace ℝ H x_star)) := by
  obtain ⟨c, hc, hcb⟩ := hcb_ex
  have hβ_mono : MonotoneOn β (Set.Ici t₀) := fun s hs t ht _ ↦ by rw [hβ_zero s hs, hβ_zero t ht]
  have hβ_diff : DifferentiableOn ℝ β (Set.Ici t₀) :=
    (differentiableOn_const (0 : ℝ)).congr fun t ht ↦ hβ_zero t ht
  have hβ_nn : ∀ t ∈ Set.Ici t₀, 0 ≤ β t := fun t ht ↦ (hβ_zero t ht).ge
  have hb_cont : ContinuousOn b (Set.Ici t₀) :=
    hw_diff.continuousOn.congr fun t ht ↦ (wFun_eq_of_beta_eq_zero ht hβ_zero).symm
  have hVI : BddAbove ((fun t ↦ β t / (t * wFun β b t₀ t)) '' Set.Ici t₀) :=
    ⟨0, by rintro _ ⟨t, ht, rfl⟩; dsimp only; rw [hβ_zero t ht, zero_div]⟩
  have hlimPhi : Tendsto (fun t ↦ t * β t * (moreauEnv Φ (lam t) (x t) - optimalValue Φ))
      atTop (𝓝 0) :=
    tendsto_const_nhds.congr' ((eventually_ge_atTop t₀).mono fun t ht ↦ by
      dsimp only; rw [hβ_zero t ht]; ring)
  have hnorm : ∀ z ∈ argminSet Φ, ∃ l : ℝ, Tendsto (fun t ↦ ‖x t - z‖) atTop (𝓝 l) :=
    fun z hz ↦ tendsto_norm_sub_of_tendsto_t_mul_beta hΦ hconv hlsc ht₀ hlam_mono hlam_diff
      hlam_pos hβ_mono hβ_diff hβ_nn hb_cont hw_diff htbbeta hAs2 hVI hlimPhi hz hx
  obtain ⟨hprox_val, hprox_res⟩ := tendsto_prox_and_val_of_beta_eq_zero hΦ hconv hlsc hmin ht₀
    hlam_mono hlam_diff hlam_pos hβ_zero hw_diff htbbeta hAs2 hc hcb hx
  exact existsUnique_weak_limit_of_norm_and_prox hΦ hconv hlsc hmin hlam_pos hnorm hprox_val
    hprox_res

end Theorem5

/-! ### 4. Weak Convergence under Fast-Rate Hypotheses and Bounded Scaling Ratio -/

section Remark1

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {Φ : H → EReal} (hΦ : VariationalAnalysis.IsProperPotential Φ)
  (hconv : Convex ℝ {q : H × ℝ | Φ q.1 ≤ q.2}) (hlsc : LowerSemicontinuous Φ)
  {α : ℝ} {β b lam : ℝ → ℝ} {t₀ : ℝ} {x₀ u₀ : H} {x : ℝ → H}
include hΦ hconv hlsc

/-- **Weak trajectory convergence under fast-rate hypotheses and bounded scaling ratio (repaired
form):** under the fast-rate hypotheses together with boundedness of $\beta(t) / (t w(t))$ and
$\lambda(t) / t$ on $[t_0, \infty)$, and either $\beta(t_1) > 0$ for some $t_1 \ge t_0$ or
$c \lambda(t) \le t^2 b(t)$ eventually for some $c > 0$, any strong global solution converges
weakly in $H$ as $t \to \infty$ to a unique global minimizer $x^\star \in \arg\min_H \Phi$. -/
theorem remark1_weak_convergence (hmin : (argminSet Φ).Nonempty) (ht₀ : 0 < t₀)
    (hlam_mono : MonotoneOn lam (Set.Ici t₀)) (hlam_diff : DifferentiableOn ℝ lam (Set.Ici t₀))
    (hlam_pos : ∀ t ∈ Set.Ici t₀, 0 < lam t) (hβ_mono : MonotoneOn β (Set.Ici t₀))
    (hβ_diff : DifferentiableOn ℝ β (Set.Ici t₀)) (hβ_nn : ∀ t ∈ Set.Ici t₀, 0 ≤ β t)
    (hb_diff : DifferentiableOn ℝ b (Set.Ici t₀))
    (hw_diff : DifferentiableOn ℝ (wFun β b t₀) (Set.Ici t₀))
    (htbbeta : ∀ t ∈ Set.Ici t₀, 0 < wFun β b t₀ t)
    (hAs2 : ∃ ε ∈ Set.Ioo 0 (α - 1), ∀ t ∈ Set.Ici t₀,
      ε * b t ≤ (α - 3) * wFun β b t₀ t - t * derivWithin (wFun β b t₀) (Set.Ici t₀) t)
    (hAs4 : IntegrableOn (fun t ↦ max ((derivWithin lam (Set.Ici t₀) t) ^ 2 * t ^ 3 * (β t) ^ 2 /
        (lam t) ^ 4 - derivWithin lam (Set.Ici t₀) t * t ^ 2 * b t / (2 * (lam t) ^ 2)) 0)
      (Set.Ioi t₀))
    (hAs : ∃ C > 0, ∀ t ∈ Set.Ici t₀,
      derivWithin (fun s ↦ s ^ 2 * b s) (Set.Ici t₀) t ≤ C * t * b t)
    (hVI : BddAbove ((fun t ↦ β t / (t * wFun β b t₀ t)) '' Set.Ici t₀))
    (hVII : BddAbove ((fun t ↦ lam t / t) '' Set.Ici t₀))
    (hβ_or : (∃ t₁ ∈ Set.Ici t₀, 0 < β t₁) ∨
      (∃ c > 0, ∀ᶠ t in atTop, c * lam t ≤ t ^ 2 * b t))
    (hx : IsStrongGlobalSolution Φ α β b lam t₀ x₀ u₀ x) :
    ∃! x_star : H, x_star ∈ argminSet Φ ∧
      Tendsto (fun t ↦ toWeakSpace ℝ H (x t)) atTop (𝓝 (toWeakSpace ℝ H x_star)) := by
  have hlimPhi := tendsto_t_mul_beta_mul_moreauEnv_sub_of_bddAbove hΦ hconv hlsc hmin ht₀
    hlam_mono hlam_diff hlam_pos hβ_mono hβ_diff hβ_nn hb_diff hw_diff htbbeta hAs2 hAs4 hAs hVI hx
  have hnorm : ∀ z ∈ argminSet Φ, ∃ l : ℝ, Tendsto (fun t ↦ ‖x t - z‖) atTop (𝓝 l) :=
    fun z hz ↦ tendsto_norm_sub_of_tendsto_t_mul_beta hΦ hconv hlsc ht₀ hlam_mono hlam_diff
      hlam_pos hβ_mono hβ_diff hβ_nn hb_diff.continuousOn hw_diff htbbeta hAs2 hVI hlimPhi hz hx
  have hprox : Tendsto (fun t ↦ (Φ (prox Φ (lam t) (x t))).toReal) atTop (𝓝 (optimalValue Φ)) ∧
      Tendsto (fun t ↦ ‖prox Φ (lam t) (x t) - x t‖) atTop (𝓝 0) := by
    by_cases hpos : ∃ t₁ ∈ Set.Ici t₀, 0 < β t₁
    · obtain ⟨t₁, ht₁, hβ_t₁⟩ := hpos
      exact tendsto_prox_and_val_of_exists_pos_beta hΦ hconv hlsc hmin ht₀ hlam_pos hβ_mono
        hVII ht₁ hβ_t₁ hlimPhi
    · rcases hβ_or with hex | ⟨c, hc, hcb⟩
      · exact False.elim (hpos hex)
      · have hβ_zero : ∀ t ∈ Set.Ici t₀, β t = 0 := fun t ht ↦ by
          by_contra hne
          exact hpos ⟨t, ht, lt_of_le_of_ne (hβ_nn t ht) (Ne.symm hne)⟩
        exact tendsto_prox_and_val_of_beta_eq_zero hΦ hconv hlsc hmin ht₀ hlam_mono hlam_diff
          hlam_pos hβ_zero hw_diff htbbeta hAs2 hc hcb hx
  exact existsUnique_weak_limit_of_norm_and_prox hΦ hconv hlsc hmin hlam_pos hnorm hprox.1 hprox.2

/-- **Weak trajectory convergence under fast-rate hypotheses and bounded scaling ratio when
$\beta(t_1) > 0$:** whenever Hessian-driven damping is strictly positive at some $t_1 \ge t_0$,
weak convergence of any strong global solution to a unique global minimizer holds under the
fast-rate hypotheses and boundedness of $\beta(t) / (t w(t))$ and $\lambda(t) / t$ on
$[t_0, \infty)$. -/
theorem remark1_weak_convergence_of_exists_pos_beta (hmin : (argminSet Φ).Nonempty)
    (ht₀ : 0 < t₀) (hlam_mono : MonotoneOn lam (Set.Ici t₀))
    (hlam_diff : DifferentiableOn ℝ lam (Set.Ici t₀)) (hlam_pos : ∀ t ∈ Set.Ici t₀, 0 < lam t)
    (hβ_mono : MonotoneOn β (Set.Ici t₀)) (hβ_diff : DifferentiableOn ℝ β (Set.Ici t₀))
    (hβ_nn : ∀ t ∈ Set.Ici t₀, 0 ≤ β t) (hb_diff : DifferentiableOn ℝ b (Set.Ici t₀))
    (hw_diff : DifferentiableOn ℝ (wFun β b t₀) (Set.Ici t₀))
    (htbbeta : ∀ t ∈ Set.Ici t₀, 0 < wFun β b t₀ t)
    (hAs2 : ∃ ε ∈ Set.Ioo 0 (α - 1), ∀ t ∈ Set.Ici t₀,
      ε * b t ≤ (α - 3) * wFun β b t₀ t - t * derivWithin (wFun β b t₀) (Set.Ici t₀) t)
    (hAs4 : IntegrableOn (fun t ↦ max ((derivWithin lam (Set.Ici t₀) t) ^ 2 * t ^ 3 * (β t) ^ 2 /
        (lam t) ^ 4 - derivWithin lam (Set.Ici t₀) t * t ^ 2 * b t / (2 * (lam t) ^ 2)) 0)
      (Set.Ioi t₀))
    (hAs : ∃ C > 0, ∀ t ∈ Set.Ici t₀,
      derivWithin (fun s ↦ s ^ 2 * b s) (Set.Ici t₀) t ≤ C * t * b t)
    (hVI : BddAbove ((fun t ↦ β t / (t * wFun β b t₀ t)) '' Set.Ici t₀))
    (hVII : BddAbove ((fun t ↦ lam t / t) '' Set.Ici t₀))
    (hβ_pos : ∃ t₁ ∈ Set.Ici t₀, 0 < β t₁)
    (hx : IsStrongGlobalSolution Φ α β b lam t₀ x₀ u₀ x) :
    ∃! x_star : H, x_star ∈ argminSet Φ ∧
      Tendsto (fun t ↦ toWeakSpace ℝ H (x t)) atTop (𝓝 (toWeakSpace ℝ H x_star)) :=
  remark1_weak_convergence hΦ hconv hlsc hmin ht₀ hlam_mono hlam_diff hlam_pos hβ_mono hβ_diff
    hβ_nn hb_diff hw_diff htbbeta hAs2 hAs4 hAs hVI hVII (Or.inl hβ_pos) hx

end Remark1

/-! ### 5. Appendix Lemmas  and  -/

section AppendixLemmas

/-- **Appendix Lemma (, lines 951–953):** if $t_0 > 0$, $\alpha > 0$, and a continuously
differentiable curve $x$ on $[t_0, \infty)$ satisfies $x(t) + \frac{t}{\alpha}\dot x(t) \to L$ as
$t \to \infty$, then $x(t) \to L$ as $t \to \infty$. -/
theorem appendix_lemma_A {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {x x' : ℝ → E} {t₀ α : ℝ} {L : E} (ht₀ : 0 < t₀) (hα : 0 < α)
    (hx' : ContinuousOn x' (Set.Ici t₀))
    (hderiv : ∀ t ∈ Set.Ici t₀, HasDerivWithinAt x (x' t) (Set.Ici t₀) t)
    (hlim : Tendsto (fun t ↦ x t + (t / α) • x' t) atTop (𝓝 L)) :
    Tendsto x atTop (𝓝 L) :=
  ODE.tendsto_of_add_div_mul_hasDerivWithinAt ht₀ hα hx' hderiv hlim

/-- **Appendix Lemma (, lines 957–970):** continuous-time Opial's lemma in a real
Hilbert space $H$: if $S \subseteq H$ is nonempty, $\lim_{t \to \infty} \|x(t) - z\|$ exists for
every $z \in S$, and every weak sequential cluster point of $x(t)$ as $t \to \infty$ belongs to
$S$, then $x(t)$ converges weakly in $H$ to a unique element $x^\star \in S$. -/
theorem appendix_lemma_O {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {S : Set H} {x : ℝ → H} (hS : S.Nonempty)
    (hnorm : ∀ z ∈ S, ∃ l : ℝ, Tendsto (fun t ↦ ‖x t - z‖) atTop (𝓝 l))
    (hclust : ∀ (u : ℕ → ℝ) (z : H), StrictMono u → Tendsto u atTop atTop →
      Tendsto (fun k ↦ toWeakSpace ℝ H (x (u k))) atTop (𝓝 (toWeakSpace ℝ H z)) → z ∈ S) :
    ∃! x_star : H, x_star ∈ S ∧
      Tendsto (fun t ↦ toWeakSpace ℝ H (x t)) atTop (𝓝 (toWeakSpace ℝ H x_star)) :=
  ODE.existsUnique_mem_and_tendsto_toWeakSpace_of_tendsto_norm hS hnorm hclust

end AppendixLemmas

end Papers.arxiv_2203_00711

end

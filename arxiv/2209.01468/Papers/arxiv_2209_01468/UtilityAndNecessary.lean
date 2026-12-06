module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meisam Mohammady, "Randomized Privacy
   Budget Differential Privacy", arXiv:2209.01468 (v1), https://arxiv.org/abs/2209.01468. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2209_01468.Basic
public import Mathlib.Probability.Moments.Basic

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Probability.Moments.MGFAnalytic
import TauCeti.Analysis.Fourier.ExpNegAbs
import TauCeti.MeasureTheory.Integral.Bochner.Basic

/-!
# Usefulness Characterization, Utility Metrics, and Necessary Condition

This module formalizes Section 4.4 (`Characterizing the Utility`) of Meisam Mohammady,
*Randomized Privacy Budget Differential Privacy* (`arXiv:2209.01468v1`):

1. **Exact usefulness characterization and constrained optimization**: for any inverse-scale law
   $\nu$ supported on $(0, \infty)$ and error tolerance $\gamma \ge 0$, the randomized
   privacy-budget Laplace mechanism $\mathcal{M}_q(d, \nu)$ satisfies
   $\mathbb{P}(|\mathcal{M}_q(d, \nu) - q(d)| \le \gamma) = 1 - M_\nu(-\gamma)$
   (`randLaplaceMechanism_real_Icc_eq`, `randLaplaceMechanism_isUseful`), so maximizing
   usefulness over a feasible family reduces to minimizing $M_\nu(-\gamma)$
   (`optimalUsefulness_eq_one_sub_sInf`).
2. **Utility metrics in Table 1**: exact formulas for the $\ell_1$ error $\mathbb{E}[|X - q(d)|]$
   (`randLaplace_l1_error_eq`, `integral_Ioi_mgf_neg_eq`), the $\ell_2$ second moment
   $\mathbb{E}[(X - q(d))^2]$ and root-mean-square error (`randLaplace_l2_second_moment_eq`,
   `integral_Ioi_Ioi_mgf_neg_eq`, `randLaplace_l2_rmse_eq`), and differential entropy
   (`randLaplace_entropy_eq`, `randLaplace_entropy_eq_deriv_mgf`), together with concrete Dirac
   witnesses (`degenerate_l2_table_integral_diverges`, `degenerate_entropy_table_missing_log_two`)
   for the inner lower limit $x$ in the $\ell_2$ double integral and the $+\ln 2$ normalization term
   in entropy.
3. **Necessary condition to improve over the baseline Laplace mechanism**: via Hölder's inequality,
   $M_\nu(-\gamma) \ge M_\nu(\Delta q)^{-\gamma / \Delta q}$ (`mgf_neg_ge_mgf_pos_rpow`), which
   upper-bounds usefulness whenever $\ln M_\nu(\Delta q) \le \varepsilon$
   (`randLaplace_usefulness_le_baseline`) and yields the necessary condition
   $\mathbb{E}[u] / M'_\nu(-\Delta q) < M_\nu(\Delta q)$ for strict improvement
   (`randLaplace_necessary_condition_of_improves`).

## Main declarations

- `Papers.arxiv_2209_01468.randLaplaceMechanism_real_Icc_eq`,
  `Papers.arxiv_2209_01468.randLaplaceMechanism_isUseful`,
  `Papers.arxiv_2209_01468.optimalUsefulness_eq_one_sub_sInf`:
  usefulness formula in terms of the moment-generating function and constrained reduction.
- `Papers.arxiv_2209_01468.randLaplace_l1_error_eq`,
  `Papers.arxiv_2209_01468.integral_Ioi_mgf_neg_eq`,
  `Papers.arxiv_2209_01468.randLaplace_l2_second_moment_eq`,
  `Papers.arxiv_2209_01468.integral_Ioi_Ioi_mgf_neg_eq`,
  `Papers.arxiv_2209_01468.randLaplace_l2_rmse_eq`,
  `Papers.arxiv_2209_01468.randLaplace_entropy_eq`,
  `Papers.arxiv_2209_01468.randLaplace_entropy_eq_deriv_mgf`:
  expected $\ell_1$ error, $\ell_2$ second moment/RMSE, and differential entropy identities.
- `Papers.arxiv_2209_01468.degenerate_l2_table_integral_diverges`,
  `Papers.arxiv_2209_01468.degenerate_entropy_table_missing_log_two`:
  Dirac witnesses at $\nu = \delta_1$ for the $\ell_2$ inner integration domain and $+\ln 2$
  entropy constant.
- `Papers.arxiv_2209_01468.mgf_neg_ge_mgf_pos_rpow`,
  `Papers.arxiv_2209_01468.randLaplace_usefulness_le_baseline`,
  `Papers.arxiv_2209_01468.randLaplace_necessary_condition_of_improves`:
  necessary condition to outperform the classical Laplace mechanism.

## Source correspondence

From `main.tex` (`arXiv:2209.01468v1`), Section 4.4 (`Characterizing the Utility`):

- Constrained usefulness optimization (Eq. (12)–(13), Corollary 4.5,
  lines 350–386): `randLaplaceMechanism_real_Icc_eq`,
  `randLaplaceMechanism_isUseful`, `optimalUsefulness_eq_one_sub_sInf`.
- Table 1 utility metrics (lines 410–425): `randLaplace_l1_error_eq`,
  `integral_Ioi_mgf_neg_eq`, `randLaplace_l2_second_moment_eq`, `integral_Ioi_Ioi_mgf_neg_eq`,
  `randLaplace_l2_rmse_eq`, `randLaplace_entropy_eq`, `randLaplace_entropy_eq_deriv_mgf`,
  `degenerate_l2_table_integral_diverges`, `degenerate_entropy_table_missing_log_two`.
- Theorem 4.6 (Eq. (14), lines 432–439):
  `mgf_neg_ge_mgf_pos_rpow`, `randLaplace_usefulness_le_baseline`,
  `randLaplace_usefulness_le_baseline_unit`, `randLaplace_necessary_condition_of_improves`.

## Formalization notes

In `main.tex` (`arXiv:2209.01468v1`), Table 1
(line 420) writes the inner lower integration limit for the $\ell_2$
metric as $0$ rather than $x$ (which diverges for $\nu = \delta_1$; see
`degenerate_l2_table_integral_diverges`) and omits the $+\ln 2$ normalization constant in
differential entropy (see `degenerate_entropy_table_missing_log_two`).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Nat

namespace Papers.arxiv_2209_01468

/-! ### Usefulness characterization and constrained optimization -/

section UsefulnessCharacterization

variable {D : Type*}

/-- Integrability of $u \mapsto e^{-t u}$ for $t \ge 0$ under any finite measure supported on
$(0, \infty)$. -/
lemma integrable_exp_neg_mul_of_ae_pos {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hpos : ∀ᵐ u ∂ν, 0 < u) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun u : ℝ ↦ Real.exp (-t * u)) ν := by
  refine (integrable_const (1 : ℝ)).mono' (by fun_prop) ?_
  filter_upwards [hpos] with u hu
  rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
  nlinarith

/-- Exact ball probability of the Randomized DP Laplace mechanism: for a probability measure $\nu$
supported on $(0, \infty)$ and $\gamma \ge 0$,
$\mathbb{P}(|\mathcal{M}_q(d, \nu) - q(d)| \le \gamma) = 1 - M_\nu(-\gamma)$. -/
theorem randLaplaceMechanism_real_Icc_eq (q : D → ℝ) {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hpos : ∀ᵐ u ∂ν, 0 < u) {γ : ℝ} (hγ : 0 ≤ γ) (d : D) :
    (randLaplaceMechanism q ν d).real (Set.Icc (q d - γ) (q d + γ)) =
      1 - mgf id ν (-γ) := by
  have hE : MeasurableSet (Set.Icc (q d - γ) (q d + γ)) := measurableSet_Icc
  rw [measureReal_def, randLaplaceMechanism_def,
    Measure.bind_apply hE (measurable_laplaceMeasure_inv (q d)).aemeasurable]
  have h_ae : (fun u ↦ TauCeti.Probability.laplaceMeasure (q d) u⁻¹
      (Set.Icc (q d - γ) (q d + γ))) =ᵐ[ν]
      fun u ↦ ENNReal.ofReal (1 - Real.exp (-γ * u)) := by
    filter_upwards [hpos] with u hu
    have _ : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure (q d) u⁻¹) :=
      TauCeti.Probability.isProbabilityMeasure_laplaceMeasure (inv_pos.mpr hu) (q d)
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def,
      laplaceMeasure_real_Icc_eq (inv_pos.mpr hu) hγ (q d)]
    have hdiv : -γ / u⁻¹ = -γ * u := by rw [div_inv_eq_mul]
    rw [hdiv]
  have hint_exp : Integrable (fun u : ℝ ↦ Real.exp (-γ * u)) ν :=
    integrable_exp_neg_mul_of_ae_pos hpos hγ
  have hint_sub : Integrable (fun u : ℝ ↦ 1 - Real.exp (-γ * u)) ν :=
    (integrable_const (1 : ℝ)).sub hint_exp
  have hnonneg : 0 ≤ᵐ[ν] fun u : ℝ ↦ 1 - Real.exp (-γ * u) := by
    filter_upwards [hpos] with u hu
    have hexp : Real.exp (-γ * u) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      nlinarith
    change 0 ≤ 1 - Real.exp (-γ * u)
    linarith
  rw [lintegral_congr_ae h_ae, ← ofReal_integral_eq_lintegral_ofReal hint_sub hnonneg,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hnonneg),
    integral_sub (integrable_const (1 : ℝ)) hint_exp, integral_const, probReal_univ, one_smul]
  simp [mgf]

/-- Usefulness of the Randomized DP Laplace mechanism: for a probability measure $\nu$ supported on
$(0, \infty)$ and $\gamma \ge 0$, $\mathcal{M}_q(d, \nu)$ is $(\gamma, M_\nu(-\gamma))$-useful. -/
theorem randLaplaceMechanism_isUseful (q : D → ℝ) {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hpos : ∀ᵐ u ∂ν, 0 < u) {γ : ℝ} (hγ : 0 ≤ γ) :
    IsUseful q (randLaplaceMechanism q ν) γ (mgf id ν (-γ)) := by
  rw [isUseful_real_iff]
  intro d
  rw [randLaplaceMechanism_real_Icc_eq q hpos hγ d]

/-- Constrained usefulness maximization reduces to MGF minimization: over any nonempty feasible set
$S \subseteq \iota$ on which $i \mapsto M_{f(i)}(-\gamma)$ is bounded below,
$\sup_{i \in S} (1 - M_{f(i)}(-\gamma)) = 1 - \inf_{i \in S} M_{f(i)}(-\gamma)$. -/
theorem optimalUsefulness_eq_one_sub_sInf {ι : Type*} (f : ι → Measure ℝ) (S : Set ι) (γ : ℝ)
    (hS : S.Nonempty) (hbdd : BddBelow ((fun i ↦ mgf id (f i) (-γ)) '' S)) :
    sSup ((fun i ↦ 1 - mgf id (f i) (-γ)) '' S) =
      1 - sInf ((fun i ↦ mgf id (f i) (-γ)) '' S) := by
  set T : Set ℝ := (fun i ↦ mgf id (f i) (-γ)) '' S
  have hT : T.Nonempty := hS.image _
  have himg : (fun i ↦ 1 - mgf id (f i) (-γ)) '' S = (fun x : ℝ ↦ 1 - x) '' T := by
    ext y; simp [T]
  rw [himg]
  have hbdd_above : BddAbove ((fun x : ℝ ↦ 1 - x) '' T) := by
    rcases hbdd with ⟨m, hm⟩
    refine ⟨1 - m, ?_⟩
    rintro y ⟨x, hx, rfl⟩
    linarith [hm hx]
  refine le_antisymm ?_ ?_
  · refine csSup_le (hT.image _) ?_
    rintro y ⟨x, hx, rfl⟩
    linarith [csInf_le hbdd hx]
  · have hle : 1 - sSup ((fun x : ℝ ↦ 1 - x) '' T) ≤ sInf T := by
      refine le_csInf hT fun x hx ↦ ?_
      have hx' : 1 - x ≤ sSup ((fun x : ℝ ↦ 1 - x) '' T) :=
        le_csSup hbdd_above ⟨x, hx, rfl⟩
      linarith
    linarith

end UsefulnessCharacterization

/-! ### Utility metrics in Table 1 and Dirac witnesses -/

section TableMetrics

variable {D : Type*}

/-- Helper reducing the expectation of a nonnegative measurable function under
`randLaplaceMechanism q ν d` to the outer `ν`-integral of its conditional Laplace expectations. -/
private lemma integral_randLaplaceMechanism_of_nonneg (q : D → ℝ) {ν : Measure ℝ}
    (hpos : ∀ᵐ u ∂ν, 0 < u) (d : D) {g : ℝ → ℝ}
    (hg_meas : Measurable g) (hg_nonneg : ∀ x, 0 ≤ g x)
    (hg_int : ∀ u : ℝ, 0 < u → Integrable g (TauCeti.Probability.laplaceMeasure (q d) u⁻¹)) :
    ∫ x, g x ∂(randLaplaceMechanism q ν d) =
      (∫⁻ u, ENNReal.ofReal
        (∫ x, g x ∂(TauCeti.Probability.laplaceMeasure (q d) u⁻¹)) ∂ν).toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hg_nonneg)
    hg_meas.aestronglyMeasurable, randLaplaceMechanism_def,
    Measure.lintegral_bind (measurable_laplaceMeasure_inv (q d)).aemeasurable
      hg_meas.ennreal_ofReal.aemeasurable]
  congr 1
  refine lintegral_congr_ae ?_
  filter_upwards [hpos] with u hu
  rw [← ofReal_integral_eq_lintegral_ofReal (hg_int u hu)
    (Filter.Eventually.of_forall hg_nonneg)]

/-- Expected $\ell_1$ error of the Randomized DP Laplace mechanism:
$\mathbb{E}[|\mathcal{M}_q(d, \nu) - q(d)|] = \mathbb{E}_\nu[u^{-1}]$. -/
theorem randLaplace_l1_error_eq (q : D → ℝ) {ν : Measure ℝ}
    (hpos : ∀ᵐ u ∂ν, 0 < u) (hint : Integrable (fun u : ℝ ↦ u⁻¹) ν) (d : D) :
    ∫ x, |x - q d| ∂(randLaplaceMechanism q ν d) = ∫ u, u⁻¹ ∂ν := by
  have hg_meas : Measurable (fun x : ℝ ↦ |x - q d|) := by fun_prop
  have hg_int : ∀ u : ℝ, 0 < u →
      Integrable (fun x : ℝ ↦ |x - q d|) (TauCeti.Probability.laplaceMeasure (q d) u⁻¹) := by
    intro u _
    simpa using TauCeti.Probability.integrable_pow_abs_sub_laplaceMeasure (b := u⁻¹) (q d) 1
  rw [integral_randLaplaceMechanism_of_nonneg q hpos d hg_meas (fun _ ↦ abs_nonneg _) hg_int]
  have h_ae : (fun u ↦ ENNReal.ofReal (∫ x, |x - q d|
      ∂(TauCeti.Probability.laplaceMeasure (q d) u⁻¹))) =ᵐ[ν]
      fun u ↦ ENNReal.ofReal u⁻¹ := by
    filter_upwards [hpos] with u hu
    have hmom := TauCeti.Probability.integral_pow_abs_sub_laplaceMeasure (inv_pos.mpr hu) (q d) 1
    simp only [pow_one, Nat.factorial_one, Nat.cast_one, one_mul] at hmom
    rw [hmom]
  have hnonneg : 0 ≤ᵐ[ν] fun u : ℝ ↦ u⁻¹ := by
    filter_upwards [hpos] with u hu using inv_nonneg.mpr hu.le
  rw [lintegral_congr_ae h_ae, ← ofReal_integral_eq_lintegral_ofReal hint hnonneg,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hnonneg)]

/-- Table 1 $\ell_1$ MGF identity: $\int_0^\infty M_\nu(-x)\,dx = \mathbb{E}_\nu[u^{-1}]$. -/
theorem integral_Ioi_mgf_neg_eq {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hpos : ∀ᵐ u ∂ν, 0 < u) (hint : Integrable (fun u : ℝ ↦ u⁻¹) ν) :
    ∫ x in Set.Ioi (0 : ℝ), mgf id ν (-x) = ∫ u, u⁻¹ ∂ν := by
  have hmeas_mgf : Measurable (fun x : ℝ ↦ mgf id ν (-x)) := by
    have hcont : Continuous (fun p : ℝ × ℝ ↦ Real.exp (-p.2 * id p.1)) := by fun_prop
    exact (StronglyMeasurable.integral_prod_left hcont.stronglyMeasurable).measurable
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ mgf_nonneg)
    hmeas_mgf.aestronglyMeasurable]
  have h_inner : (fun x : ℝ ↦ ENNReal.ofReal (mgf id ν (-x))) =ᵐ[volume.restrict (Set.Ioi 0)]
      fun x ↦ ∫⁻ u, ENNReal.ofReal (Real.exp (-x * u)) ∂ν := by
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ ?_
    dsimp only
    have hint_x : Integrable (fun u : ℝ ↦ Real.exp (-x * u)) ν :=
      integrable_exp_neg_mul_of_ae_pos hpos (le_of_lt hx)
    have hmgf_x : mgf id ν (-x) = ∫ u, Real.exp (-x * u) ∂ν := rfl
    rw [hmgf_x, ← ofReal_integral_eq_lintegral_ofReal hint_x
      (Filter.Eventually.of_forall fun _ ↦ Real.exp_nonneg _)]
  have hmeas_prod : Measurable (Function.uncurry fun (x u : ℝ) ↦
      ENNReal.ofReal (Real.exp (-x * u))) :=
    ENNReal.measurable_ofReal.comp (by fun_prop)
  rw [lintegral_congr_ae h_inner,
    lintegral_lintegral_swap (μ := volume.restrict (Set.Ioi 0)) (ν := ν) hmeas_prod.aemeasurable]
  have h_outer : (fun u : ℝ ↦ ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-x * u))) =ᵐ[ν]
      fun u ↦ ENNReal.ofReal u⁻¹ := by
    filter_upwards [hpos] with u hu
    have hint_u : IntegrableOn (fun x : ℝ ↦ Real.exp (-u * x)) (Set.Ioi 0) :=
      integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hu) 0
    have hcongr : (fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-x * u))) =
        fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-u * x)) := by
      ext x; ring_nf
    rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hint_u
      (Filter.Eventually.of_forall fun _ ↦ Real.exp_nonneg _),
      integral_exp_mul_Ioi (neg_lt_zero.mpr hu) 0]
    have hval : -Real.exp (-u * 0) / -u = u⁻¹ := by
      simp only [mul_zero, Real.exp_zero]
      field_simp [hu.ne']
    rw [hval]
  have hnonneg : 0 ≤ᵐ[ν] fun u : ℝ ↦ u⁻¹ := by
    filter_upwards [hpos] with u hu using inv_nonneg.mpr hu.le
  rw [lintegral_congr_ae h_outer, ← ofReal_integral_eq_lintegral_ofReal hint hnonneg,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hnonneg)]

/-- Expected $\ell_2$ squared error of the Randomized DP Laplace mechanism:
$\mathbb{E}[(\mathcal{M}_q(d, \nu) - q(d))^2] = 2\,\mathbb{E}_\nu[u^{-2}]$. -/
theorem randLaplace_l2_second_moment_eq (q : D → ℝ) {ν : Measure ℝ}
    (hpos : ∀ᵐ u ∂ν, 0 < u) (hint : Integrable (fun u : ℝ ↦ (u ^ 2)⁻¹) ν) (d : D) :
    ∫ x, (x - q d) ^ 2 ∂(randLaplaceMechanism q ν d) = 2 * ∫ u, (u ^ 2)⁻¹ ∂ν := by
  have hg_meas : Measurable (fun x : ℝ ↦ (x - q d) ^ 2) := by fun_prop
  have hg_int : ∀ u : ℝ, 0 < u →
      Integrable (fun x : ℝ ↦ (x - q d) ^ 2) (TauCeti.Probability.laplaceMeasure (q d) u⁻¹) := by
    intro u _
    have h2 := TauCeti.Probability.integrable_pow_abs_sub_laplaceMeasure (b := u⁻¹) (q d) 2
    simpa only [sq_abs] using h2
  rw [integral_randLaplaceMechanism_of_nonneg q hpos d hg_meas (fun _ ↦ sq_nonneg _) hg_int]
  have h_ae : (fun u ↦ ENNReal.ofReal (∫ x, (x - q d) ^ 2
      ∂(TauCeti.Probability.laplaceMeasure (q d) u⁻¹))) =ᵐ[ν]
      fun u ↦ ENNReal.ofReal (2 * (u ^ 2)⁻¹) := by
    filter_upwards [hpos] with u hu
    have hmom := TauCeti.Probability.integral_pow_abs_sub_laplaceMeasure (inv_pos.mpr hu) (q d) 2
    simp only [sq_abs] at hmom
    rw [hmom]
    have h2 : (2 : ℕ).factorial = 2 := rfl
    rw [h2, Nat.cast_ofNat, inv_pow]
  have hnonneg : 0 ≤ᵐ[ν] fun u : ℝ ↦ 2 * (u ^ 2)⁻¹ := by
    filter_upwards [hpos] with u _ using by positivity
  rw [lintegral_congr_ae h_ae, ← ofReal_integral_eq_lintegral_ofReal (hint.const_mul 2) hnonneg,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hnonneg), integral_const_mul]

/-- Repaired Table 1 $\ell_2$ MGF double integral with lower inner limit $x$:
$\int_0^\infty \int_x^\infty M_\nu(-u)\,du\,dx = \mathbb{E}_\nu[u^{-2}]$. -/
theorem integral_Ioi_Ioi_mgf_neg_eq {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hpos : ∀ᵐ u ∂ν, 0 < u) (hint : Integrable (fun u : ℝ ↦ (u ^ 2)⁻¹) ν) :
    ∫ x in Set.Ioi (0 : ℝ), ∫ u in Set.Ioi x, mgf id ν (-u) = ∫ u, (u ^ 2)⁻¹ ∂ν := by
  have hint1 : Integrable (fun v : ℝ ↦ v⁻¹) ν := by
    refine ((integrable_const (1 : ℝ)).add hint).mono' (by fun_prop) ?_
    filter_upwards [hpos] with v hv
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hv.le)]
    have hinv : v⁻¹ ^ 2 = (v ^ 2)⁻¹ := inv_pow v 2
    change v⁻¹ ≤ 1 + (v ^ 2)⁻¹
    nlinarith [sq_nonneg (1 - v⁻¹)]
  have hmeas_mgf : Measurable (fun u : ℝ ↦ mgf id ν (-u)) := by
    have hcont : Continuous (fun p : ℝ × ℝ ↦ Real.exp (-p.2 * id p.1)) := by fun_prop
    exact (StronglyMeasurable.integral_prod_left hcont.stronglyMeasurable).measurable
  have hmeas_prod : Measurable (Function.uncurry fun (u v : ℝ) ↦
      ENNReal.ofReal (Real.exp (-u * v))) :=
    ENNReal.measurable_ofReal.comp (by fun_prop)
  have h_inner_eq : ∀ x : ℝ, 0 < x →
      ∫ u in Set.Ioi x, mgf id ν (-u) = ∫ v, v⁻¹ * Real.exp (-v * x) ∂ν := by
    intro x hx
    have h_ae_u : (fun u : ℝ ↦ ENNReal.ofReal (mgf id ν (-u))) =ᵐ[volume.restrict (Set.Ioi x)]
        fun u ↦ ∫⁻ v, ENNReal.ofReal (Real.exp (-u * v)) ∂ν := by
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ ?_
      dsimp only
      have hu0 : 0 ≤ u := le_trans hx.le (le_of_lt hu)
      have hint_u : Integrable (fun v : ℝ ↦ Real.exp (-u * v)) ν :=
        integrable_exp_neg_mul_of_ae_pos hpos hu0
      have hmgf_u : mgf id ν (-u) = ∫ v, Real.exp (-u * v) ∂ν := rfl
      rw [hmgf_u, ← ofReal_integral_eq_lintegral_ofReal hint_u
        (Filter.Eventually.of_forall fun _ ↦ Real.exp_nonneg _)]
    have h_ae_v : (fun v : ℝ ↦ ∫⁻ u in Set.Ioi x, ENNReal.ofReal (Real.exp (-u * v))) =ᵐ[ν]
        fun v ↦ ENNReal.ofReal (v⁻¹ * Real.exp (-v * x)) := by
      filter_upwards [hpos] with v hv
      have hint_v : IntegrableOn (fun u : ℝ ↦ Real.exp (-v * u)) (Set.Ioi x) :=
        integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hv) x
      have hcongr : (fun u : ℝ ↦ ENNReal.ofReal (Real.exp (-u * v))) =
          fun u : ℝ ↦ ENNReal.ofReal (Real.exp (-v * u)) := by
        ext u; ring_nf
      rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hint_v
        (Filter.Eventually.of_forall fun _ ↦ Real.exp_nonneg _),
        integral_exp_mul_Ioi (neg_lt_zero.mpr hv) x]
      have hval : -Real.exp (-v * x) / -v = v⁻¹ * Real.exp (-v * x) := by
        field_simp [hv.ne']
      rw [hval]
    have hint_vx : Integrable (fun v : ℝ ↦ v⁻¹ * Real.exp (-v * x)) ν := by
      refine hint1.mono' (by fun_prop) ?_
      filter_upwards [hpos] with v hv
      rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hv.le) (Real.exp_nonneg _))]
      have hexp : Real.exp (-v * x) ≤ 1 := by
        rw [Real.exp_le_one_iff]; nlinarith
      nlinarith [inv_nonneg.mpr hv.le]
    have hnonneg_vx : 0 ≤ᵐ[ν] fun v : ℝ ↦ v⁻¹ * Real.exp (-v * x) := by
      filter_upwards [hpos] with v hv using mul_nonneg (inv_nonneg.mpr hv.le) (Real.exp_nonneg _)
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ mgf_nonneg)
      hmeas_mgf.aestronglyMeasurable, lintegral_congr_ae h_ae_u,
      lintegral_lintegral_swap (μ := volume.restrict (Set.Ioi x)) (ν := ν)
        hmeas_prod.aemeasurable,
      lintegral_congr_ae h_ae_v, ← ofReal_integral_eq_lintegral_ofReal hint_vx hnonneg_vx,
      ENNReal.toReal_ofReal (integral_nonneg_of_ae hnonneg_vx)]
  rw [setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ h_inner_eq x hx]
  have hmeas_outer : Measurable (fun x : ℝ ↦ ∫ v, v⁻¹ * Real.exp (-v * x) ∂ν) := by
    have hm : Measurable (Function.uncurry fun v x : ℝ ↦ v⁻¹ * Real.exp (-v * x)) := by fun_prop
    exact (StronglyMeasurable.integral_prod_left hm.stronglyMeasurable).measurable
  have hnonneg_outer : ∀ x : ℝ, 0 ≤ ∫ v, v⁻¹ * Real.exp (-v * x) ∂ν := by
    intro x
    refine integral_nonneg_of_ae ?_
    filter_upwards [hpos] with v hv using mul_nonneg (inv_nonneg.mpr hv.le) (Real.exp_nonneg _)
  have h_outer_ae : (fun x : ℝ ↦ ENNReal.ofReal (∫ v, v⁻¹ * Real.exp (-v * x) ∂ν))
      =ᵐ[volume.restrict (Set.Ioi 0)]
      fun x ↦ ∫⁻ v, ENNReal.ofReal (v⁻¹ * Real.exp (-v * x)) ∂ν := by
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ ?_
    dsimp only
    have hint_vx : Integrable (fun v : ℝ ↦ v⁻¹ * Real.exp (-v * x)) ν := by
      refine hint1.mono' (by fun_prop) ?_
      filter_upwards [hpos] with v hv
      rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hv.le) (Real.exp_nonneg _))]
      have hexp : Real.exp (-v * x) ≤ 1 := by
        rw [Real.exp_le_one_iff]; nlinarith [le_of_lt hx]
      nlinarith [inv_nonneg.mpr hv.le]
    have hnonneg_vx : 0 ≤ᵐ[ν] fun v : ℝ ↦ v⁻¹ * Real.exp (-v * x) := by
      filter_upwards [hpos] with v hv using mul_nonneg (inv_nonneg.mpr hv.le) (Real.exp_nonneg _)
    exact ofReal_integral_eq_lintegral_ofReal hint_vx hnonneg_vx
  have hmeas_prod2 : Measurable (Function.uncurry fun (x v : ℝ) ↦
      ENNReal.ofReal (v⁻¹ * Real.exp (-v * x))) :=
    ENNReal.measurable_ofReal.comp (by fun_prop)
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hnonneg_outer)
    hmeas_outer.aestronglyMeasurable, lintegral_congr_ae h_outer_ae,
    lintegral_lintegral_swap (μ := volume.restrict (Set.Ioi 0)) (ν := ν)
      hmeas_prod2.aemeasurable]
  have h_final_ae : (fun v : ℝ ↦ ∫⁻ x in Set.Ioi (0 : ℝ),
      ENNReal.ofReal (v⁻¹ * Real.exp (-v * x))) =ᵐ[ν] fun v ↦ ENNReal.ofReal ((v ^ 2)⁻¹) := by
    filter_upwards [hpos] with v hv
    have hint_v : IntegrableOn (fun x : ℝ ↦ v⁻¹ * Real.exp (-v * x)) (Set.Ioi 0) :=
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hv) 0).const_mul _
    have hnonneg_v : ∀ x : ℝ, 0 ≤ v⁻¹ * Real.exp (-v * x) :=
      fun _ ↦ mul_nonneg (inv_nonneg.mpr hv.le) (Real.exp_nonneg _)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_v (Filter.Eventually.of_forall hnonneg_v),
      integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hv) 0]
    have hval : v⁻¹ * (-Real.exp (-v * 0) / -v) = (v ^ 2)⁻¹ := by
      simp only [mul_zero, Real.exp_zero]
      field_simp [hv.ne']
    rw [hval]
  have hnonneg2 : 0 ≤ᵐ[ν] fun v : ℝ ↦ (v ^ 2)⁻¹ := by
    filter_upwards [hpos] with v _ using by positivity
  rw [lintegral_congr_ae h_final_ae, ← ofReal_integral_eq_lintegral_ofReal hint hnonneg2,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hnonneg2)]

/-- Repaired Table 1 $\ell_2$ root-mean-square error formula:
$\sqrt{\mathbb{E}[(\mathcal{M}_q(d, \nu) - q(d))^2]} =
\sqrt{2 \int_0^\infty \int_x^\infty M_\nu(-u)\,du\,dx}$. -/
theorem randLaplace_l2_rmse_eq (q : D → ℝ) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hpos : ∀ᵐ u ∂ν, 0 < u) (hint : Integrable (fun u : ℝ ↦ (u ^ 2)⁻¹) ν) (d : D) :
    Real.sqrt (∫ x, (x - q d) ^ 2 ∂(randLaplaceMechanism q ν d)) =
      Real.sqrt (2 * ∫ x in Set.Ioi (0 : ℝ), ∫ u in Set.Ioi x, mgf id ν (-u)) := by
  rw [randLaplace_l2_second_moment_eq q hpos hint d, integral_Ioi_Ioi_mgf_neg_eq hpos hint]

/-- Dirac witness at $\nu = \delta_1$ for Table 1's $\ell_2$ entry: integrating $M_{\delta_1}(-u)$
on $(0, \infty)$ gives the constant $1$ (which is not integrable on $(0, \infty)$), whereas the
repaired inner integral on $(x, \infty)$ evaluates to $1$ (giving second moment $2$ and RMSE
$\sqrt{2}$). -/
theorem degenerate_l2_table_integral_diverges :
    (¬ IntegrableOn (fun _ : ℝ ↦ ∫ u in Set.Ioi (0 : ℝ), mgf id (Measure.dirac (1 : ℝ)) (-u))
      (Set.Ioi 0)) ∧
      (∫ x in Set.Ioi (0 : ℝ), ∫ u in Set.Ioi x, mgf id (Measure.dirac (1 : ℝ)) (-u) = 1) := by
  have hmgf : ∀ t : ℝ, mgf id (Measure.dirac (1 : ℝ)) t = Real.exp t := by
    intro t
    simp [mgf, integral_dirac]
  have hpos : ∀ᵐ u ∂(Measure.dirac (1 : ℝ)), 0 < u := by
    rw [ae_dirac_iff measurableSet_Ioi]
    exact zero_lt_one
  refine ⟨?_, ?_⟩
  · have hconst : (fun _ : ℝ ↦ ∫ u in Set.Ioi (0 : ℝ), mgf id (Measure.dirac (1 : ℝ)) (-u)) =
        fun _ : ℝ ↦ (1 : ℝ) := by
      ext _
      simp_rw [hmgf]
      exact integral_exp_neg_Ioi_zero
    rw [hconst, integrableOn_const_iff]
    norm_num
  · have hint : Integrable (fun u : ℝ ↦ (u ^ 2)⁻¹) (Measure.dirac (1 : ℝ)) :=
      integrable_dirac (by simp)
    rw [integral_Ioi_Ioi_mgf_neg_eq hpos hint, integral_dirac]
    norm_num

/-- Differential entropy identity for the Randomized DP Laplace density $p_\nu$:
$-\int_{\mathbb{R}} p_\nu(w) \ln p_\nu(w)\,dw =
\int_0^\infty -(2 p_\nu(x)) \ln(2 p_\nu(x))\,dx + \ln 2$. -/
theorem randLaplace_entropy_eq {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hpos : ∀ᵐ u ∂ν, 0 < u) (hint : Integrable id ν)
    (hent : Integrable (fun x : ℝ ↦ randLaplaceDensity ν x * Real.log (randLaplaceDensity ν x))) :
    ∫ w, -randLaplaceDensity ν w * Real.log (randLaplaceDensity ν w) =
      (∫ x in Set.Ioi (0 : ℝ),
        -(2 * randLaplaceDensity ν x) * Real.log (2 * randLaplaceDensity ν x)) + Real.log 2 := by
  have hdens_pos : ∀ x : ℝ, 0 < randLaplaceDensity ν x := by
    intro x
    rw [randLaplaceDensity_def]
    refine mul_pos (by norm_num) ?_
    have hint_x : Integrable (fun u : ℝ ↦ u * Real.exp (-u * |x|)) ν := by
      refine hint.norm.mono' (by fun_prop) ?_
      filter_upwards [hpos] with u hu
      have hexp : Real.exp (-u * |x|) ≤ 1 := by
        rw [Real.exp_le_one_iff]; nlinarith [abs_nonneg x]
      rw [Real.norm_of_nonneg (mul_nonneg hu.le (Real.exp_nonneg _)), id_eq, Real.norm_eq_abs,
        abs_of_pos hu]
      nlinarith
    have hnonneg_x : 0 ≤ᵐ[ν] fun u : ℝ ↦ u * Real.exp (-u * |x|) := by
      filter_upwards [hpos] with u hu using mul_nonneg hu.le (Real.exp_nonneg _)
    rw [integral_pos_iff_support_of_nonneg_ae hnonneg_x hint_x]
    have hsub : {u : ℝ | 0 < u} ⊆ Function.support (fun u : ℝ ↦ u * Real.exp (-u * |x|)) := by
      intro u hu
      exact mul_ne_zero hu.ne' (Real.exp_ne_zero _)
    have hmeas1 : ν {u : ℝ | 0 < u} = 1 := by
      have hcompl : ν {u : ℝ | 0 < u}ᶜ = 0 := ae_iff.mp hpos
      have htot := prob_add_prob_compl (μ := ν) (s := {u : ℝ | 0 < u}) measurableSet_Ioi
      rw [hcompl, add_zero] at htot
      exact htot
    calc (0 : ℝ≥0∞) < 1 := zero_lt_one
      _ = ν {u : ℝ | 0 < u} := hmeas1.symm
      _ ≤ ν (Function.support (fun u : ℝ ↦ u * Real.exp (-u * |x|))) := measure_mono hsub
  have h_lintegral_one : ∫⁻ w, ENNReal.ofReal (randLaplaceDensity ν w) = 1 := by
    let q0 : Unit → ℝ := fun _ ↦ 0
    have hprob : IsProbabilityMeasure (randLaplaceMechanism q0 ν ()) :=
      isProbabilityMeasure_randLaplaceMechanism q0 hpos ()
    have hwd := randLaplaceMechanism_eq_withDensity q0 hpos hint ()
    have huniv : randLaplaceMechanism q0 ν () Set.univ = 1 := measure_univ
    rw [hwd, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at huniv
    have hcongr : (fun w ↦ ENNReal.ofReal (randLaplaceDensity ν (w - q0 ()))) =
        fun w ↦ ENNReal.ofReal (randLaplaceDensity ν w) := by
      ext w; simp [q0]
    rwa [hcongr] at huniv
  have hint_dens : Integrable (randLaplaceDensity ν) := by
    refine ⟨(measurable_randLaplaceDensity ν).aestronglyMeasurable, ?_⟩
    have hnorm : (fun w ↦ ‖randLaplaceDensity ν w‖ₑ) =
        fun w ↦ ENNReal.ofReal (randLaplaceDensity ν w) := by
      ext w
      rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (hdens_pos w)]
    rw [HasFiniteIntegral, hnorm, h_lintegral_one]
    exact ENNReal.one_lt_top
  have hdens_int_one : ∫ w, randLaplaceDensity ν w = 1 := by
    have hnonneg : 0 ≤ᵐ[volume] randLaplaceDensity ν :=
      Filter.Eventually.of_forall fun w ↦ (hdens_pos w).le
    have h1 := h_lintegral_one
    rw [← ofReal_integral_eq_lintegral_ofReal hint_dens hnonneg] at h1
    exact ENNReal.ofReal_eq_one.mp h1
  have h_half_mass : ∫ x in Set.Ioi (0 : ℝ), 2 * randLaplaceDensity ν x = 1 := by
    have hcomp : ∫ w, randLaplaceDensity ν w =
        2 * ∫ x in Set.Ioi (0 : ℝ), randLaplaceDensity ν x := by
      calc ∫ w, randLaplaceDensity ν w
          = ∫ w, randLaplaceDensity ν |w| := by
            congr 1; ext w
            rcases le_total 0 w with hw | hw
            · rw [abs_of_nonneg hw]
            · rw [abs_of_nonpos hw, randLaplaceDensity_neg]
        _ = 2 * ∫ x in Set.Ioi (0 : ℝ), randLaplaceDensity ν x :=
            integral_comp_abs (f := randLaplaceDensity ν)
    rw [integral_const_mul, ← hcomp, hdens_int_one]
  have hent_neg : Integrable
      (fun w : ℝ ↦ -randLaplaceDensity ν w * Real.log (randLaplaceDensity ν w)) := by
    have hneg_eq : (fun w : ℝ ↦ -randLaplaceDensity ν w * Real.log (randLaplaceDensity ν w)) =
        fun w ↦ -(randLaplaceDensity ν w * Real.log (randLaplaceDensity ν w)) := by
      ext w; ring
    rw [hneg_eq]
    exact hent.neg
  have hcomp_ent : ∫ w, -randLaplaceDensity ν w * Real.log (randLaplaceDensity ν w) =
      2 * ∫ x in Set.Ioi (0 : ℝ),
        -randLaplaceDensity ν x * Real.log (randLaplaceDensity ν x) := by
    calc ∫ w, -randLaplaceDensity ν w * Real.log (randLaplaceDensity ν w)
        = ∫ w, -randLaplaceDensity ν |w| * Real.log (randLaplaceDensity ν |w|) := by
          congr 1; ext w
          rcases le_total 0 w with hw | hw
          · rw [abs_of_nonneg hw]
          · rw [abs_of_nonpos hw, randLaplaceDensity_neg]
      _ = 2 * ∫ x in Set.Ioi (0 : ℝ),
            -randLaplaceDensity ν x * Real.log (randLaplaceDensity ν x) :=
          integral_comp_abs
            (f := fun x ↦ -randLaplaceDensity ν x * Real.log (randLaplaceDensity ν x))
  have h_split : ∀ x : ℝ,
      -(2 * randLaplaceDensity ν x) * Real.log (2 * randLaplaceDensity ν x) =
        2 * (-randLaplaceDensity ν x * Real.log (randLaplaceDensity ν x)) -
          Real.log 2 * (2 * randLaplaceDensity ν x) := by
    intro x
    rw [Real.log_mul (by norm_num) (hdens_pos x).ne']
    ring
  simp_rw [h_split]
  rw [integral_sub ((hent_neg.integrableOn).const_mul 2)
      ((hint_dens.integrableOn.const_mul 2).const_mul _),
    integral_const_mul, integral_const_mul, h_half_mass, ← hcomp_ent]
  ring

/-- Repaired Table 1 differential entropy identity expressed directly in terms of $M'_\nu(-x)$:
$-\int_{\mathbb{R}} p_\nu(w) \ln p_\nu(w)\,dw =
\int_0^\infty -M'_\nu(-x) \ln M'_\nu(-x)\,dx + \ln 2$. -/
theorem randLaplace_entropy_eq_deriv_mgf {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hpos : ∀ᵐ u ∂ν, 0 < u) (hint : Integrable id ν)
    (hent : Integrable (fun x : ℝ ↦ randLaplaceDensity ν x * Real.log (randLaplaceDensity ν x))) :
    ∫ w, -randLaplaceDensity ν w * Real.log (randLaplaceDensity ν w) =
      (∫ x in Set.Ioi (0 : ℝ),
        -deriv (mgf id ν) (-x) * Real.log (deriv (mgf id ν) (-x))) + Real.log 2 := by
  have hsub : Set.Iic (0 : ℝ) ⊆ integrableExpSet id ν := fun t ht ↦
    (integrable_exp_neg_mul_of_ae_pos hpos (neg_nonneg.mpr ht)).congr
      (ae_of_all _ fun u ↦ congrArg Real.exp (by dsimp; ring))
  have hcongr : Set.EqOn
      (fun x : ℝ ↦ -(2 * randLaplaceDensity ν x) * Real.log (2 * randLaplaceDensity ν x))
      (fun x : ℝ ↦ -deriv (mgf id ν) (-x) * Real.log (deriv (mgf id ν) (-x))) (Set.Ioi 0) := by
    intro x hx
    have hmem : -x ∈ interior (integrableExpSet id ν) :=
      interior_mono hsub (by rw [interior_Iic]; exact neg_lt_zero.mpr (Set.mem_Ioi.mp hx))
    have hderiv_eq : deriv (mgf id ν) (-x) = 2 * randLaplaceDensity ν x := by
      rw [ProbabilityTheory.deriv_mgf hmem, randLaplaceDensity_def]
      rw [show (2 : ℝ) * ((1 / 2 : ℝ) * ∫ u, u * Real.exp (-u * |x|) ∂ν) =
          ∫ u, u * Real.exp (-u * |x|) ∂ν by ring]
      congr 1
      ext u
      dsimp only [id_eq]
      rw [abs_of_pos (Set.mem_Ioi.mp hx)]
      ring_nf
    dsimp only
    rw [hderiv_eq]
  rw [randLaplace_entropy_eq hpos hint hent, setIntegral_congr_fun measurableSet_Ioi hcongr]

/-- Dirac witness at $\nu = \delta_1$ for Table 1's entropy formula: the differential entropy of
$\mathrm{Lap}(0, 1)$ is $1 + \ln 2$, whereas the half-line integral $\int_0^\infty e^{-x} x\,dx$
equals $1$. -/
theorem degenerate_entropy_table_missing_log_two :
    ∫ w, -randLaplaceDensity (Measure.dirac (1 : ℝ)) w *
      Real.log (randLaplaceDensity (Measure.dirac (1 : ℝ)) w) = 1 + Real.log 2 := by
  have hdens : ∀ w : ℝ, randLaplaceDensity (Measure.dirac (1 : ℝ)) w =
      (1 / 2 : ℝ) * Real.exp (-|w|) := by
    intro w
    simp [randLaplaceDensity_apply, integral_dirac]
  have hpos : ∀ᵐ u ∂(Measure.dirac (1 : ℝ)), 0 < u := by
    rw [ae_dirac_iff measurableSet_Ioi]
    exact zero_lt_one
  have hint_id : Integrable id (Measure.dirac (1 : ℝ)) := integrable_dirac (by simp)
  have hent_Ioi : IntegrableOn
      (fun x : ℝ ↦ randLaplaceDensity (Measure.dirac (1 : ℝ)) x *
        Real.log (randLaplaceDensity (Measure.dirac (1 : ℝ)) x)) (Set.Ioi 0) := by
    have hformula : Set.EqOn
        (fun x : ℝ ↦ randLaplaceDensity (Measure.dirac (1 : ℝ)) x *
          Real.log (randLaplaceDensity (Measure.dirac (1 : ℝ)) x))
        (fun x : ℝ ↦ (1 / 2 : ℝ) * Real.log (1 / 2 : ℝ) * Real.exp (-(1 * x)) -
          (1 / 2 : ℝ) * (x ^ 1 * Real.exp (-(1 * x)))) (Set.Ioi 0) := by
      intro x hx
      dsimp only
      rw [hdens, abs_of_pos hx, Real.log_mul (by norm_num) (Real.exp_ne_zero _), Real.log_exp]
      simp only [one_mul, pow_one]
      ring
    have hint1 : IntegrableOn (fun x : ℝ ↦ Real.exp (-(1 * x))) (Set.Ioi 0) := by
      simpa using integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (zero_lt_one : (0 : ℝ) < 1)) 0
    have hint2 : IntegrableOn (fun x : ℝ ↦ x ^ 1 * Real.exp (-(1 * x))) (Set.Ioi 0) :=
      TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 1 zero_lt_one
    have hsub : IntegrableOn
        (fun x : ℝ ↦ (1 / 2 : ℝ) * Real.log (1 / 2 : ℝ) * Real.exp (-(1 * x)) -
          (1 / 2 : ℝ) * (x ^ 1 * Real.exp (-(1 * x)))) (Set.Ioi 0) :=
      (hint1.const_mul ((1 / 2 : ℝ) * Real.log (1 / 2 : ℝ))).sub
        (hint2.const_mul (1 / 2 : ℝ))
    exact hsub.congr_fun hformula.symm measurableSet_Ioi
  have hent : Integrable
      (fun x : ℝ ↦ randLaplaceDensity (Measure.dirac (1 : ℝ)) x *
        Real.log (randLaplaceDensity (Measure.dirac (1 : ℝ)) x)) := by
    have habs : (fun w ↦ randLaplaceDensity (Measure.dirac (1 : ℝ)) |w| *
        Real.log (randLaplaceDensity (Measure.dirac (1 : ℝ)) |w|)) =
        fun w ↦ randLaplaceDensity (Measure.dirac (1 : ℝ)) w *
          Real.log (randLaplaceDensity (Measure.dirac (1 : ℝ)) w) := by
      ext w
      rcases le_total 0 w with hw | hw
      · rw [abs_of_nonneg hw]
      · rw [abs_of_nonpos hw, randLaplaceDensity_neg]
    rw [← habs]
    exact TauCeti.MeasureTheory.integrable_comp_abs hent_Ioi
  rw [randLaplace_entropy_eq hpos hint_id hent]
  congr 1
  have h_integrand : Set.EqOn
      (fun x : ℝ ↦ -(2 * randLaplaceDensity (Measure.dirac (1 : ℝ)) x) *
        Real.log (2 * randLaplaceDensity (Measure.dirac (1 : ℝ)) x))
      (fun x : ℝ ↦ x ^ 1 * Real.exp (-(1 * x))) (Set.Ioi 0) := by
    intro x hx
    dsimp only
    rw [hdens, abs_of_pos hx]
    have h2 : 2 * ((1 / 2 : ℝ) * Real.exp (-x)) = Real.exp (-x) := by ring
    rw [h2, Real.log_exp]
    simp only [one_mul, pow_one]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi h_integrand,
    TauCeti.integral_pow_mul_exp_neg_mul_Ioi 1 zero_lt_one]
  norm_num

end TableMetrics

/-! ### Necessary condition to improve over the baseline Laplace mechanism -/

section NecessaryCondition

/-- Hölder / Jensen lower bound on the negative-argument MGF: for any probability measure $\nu$ and
$\Delta q, \gamma > 0$ such that $M_\nu(\Delta q)$ and $M_\nu(-\gamma)$ are finite,
$M_\nu(-\gamma) \ge M_\nu(\Delta q)^{-\gamma / \Delta q}$. -/
theorem mgf_neg_ge_mgf_pos_rpow {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {Δq γ : ℝ} (hΔq : 0 < Δq) (hγ : 0 < γ)
    (hint_pos : Integrable (fun u : ℝ ↦ Real.exp (Δq * u)) ν)
    (hint_neg : Integrable (fun u : ℝ ↦ Real.exp (-γ * u)) ν) :
    (mgf id ν Δq) ^ (-γ / Δq) ≤ mgf id ν (-γ) := by
  set M₁ : ℝ := mgf id ν (-γ)
  set M₂ : ℝ := mgf id ν Δq
  have hM₁ : 0 < M₁ := mgf_pos hint_neg
  have hM₂ : 0 < M₂ := mgf_pos hint_pos
  set w₁ : ℝ := Δq / (Δq + γ)
  set w₂ : ℝ := γ / (Δq + γ)
  have hsum_pos : 0 < Δq + γ := by linarith
  have hw₁ : 0 < w₁ := div_pos hΔq hsum_pos
  have hw₂ : 0 < w₂ := div_pos hγ hsum_pos
  have hw12 : w₁ + w₂ = 1 := by
    simp only [w₁, w₂]
    field_simp [hsum_pos.ne']
  have h_ptwise : ∀ u : ℝ,
      1 / (M₁ ^ w₁ * M₂ ^ w₂) ≤
        w₁ * (Real.exp (-γ * u) / M₁) + w₂ * (Real.exp (Δq * u) / M₂) := by
    intro u
    have hgm := Real.geom_mean_le_arith_mean2_weighted hw₁.le hw₂.le
      (p₁ := Real.exp (-γ * u) / M₁) (p₂ := Real.exp (Δq * u) / M₂)
      (div_nonneg (Real.exp_nonneg _) hM₁.le) (div_nonneg (Real.exp_nonneg _) hM₂.le) hw12
    have h_lhs : (Real.exp (-γ * u) / M₁) ^ w₁ * (Real.exp (Δq * u) / M₂) ^ w₂ =
        1 / (M₁ ^ w₁ * M₂ ^ w₂) := by
      rw [Real.div_rpow (Real.exp_nonneg _) hM₁.le, Real.div_rpow (Real.exp_nonneg _) hM₂.le,
        ← Real.exp_mul, ← Real.exp_mul, div_mul_div_comm, ← Real.exp_add]
      have hexp0 : -γ * u * w₁ + Δq * u * w₂ = 0 := by
        simp only [w₁, w₂]
        field_simp [hsum_pos.ne']
        ring
      rw [hexp0, Real.exp_zero]
    linarith
  have hint_rhs : Integrable
      (fun u : ℝ ↦ w₁ * (Real.exp (-γ * u) / M₁) + w₂ * (Real.exp (Δq * u) / M₂)) ν :=
    ((hint_neg.div_const M₁).const_mul w₁).add ((hint_pos.div_const M₂).const_mul w₂)
  have h_int_le : ∫ _ : ℝ, (1 / (M₁ ^ w₁ * M₂ ^ w₂)) ∂ν ≤
      ∫ u : ℝ, (w₁ * (Real.exp (-γ * u) / M₁) + w₂ * (Real.exp (Δq * u) / M₂)) ∂ν :=
    integral_mono (integrable_const _) hint_rhs h_ptwise
  rw [integral_const, probReal_univ, one_smul,
    integral_add ((hint_neg.div_const M₁).const_mul w₁) ((hint_pos.div_const M₂).const_mul w₂),
    integral_const_mul, integral_const_mul, integral_div, integral_div] at h_int_le
  have hM₁_eq : ∫ u : ℝ, Real.exp (-γ * u) ∂ν = M₁ := rfl
  have hM₂_eq : ∫ u : ℝ, Real.exp (Δq * u) ∂ν = M₂ := rfl
  rw [hM₁_eq, hM₂_eq, div_self hM₁.ne', div_self hM₂.ne', mul_one, mul_one, hw12] at h_int_le
  have hprod_pos : 0 < M₁ ^ w₁ * M₂ ^ w₂ :=
    mul_pos (Real.rpow_pos_of_pos hM₁ w₁) (Real.rpow_pos_of_pos hM₂ w₂)
  have h_one_le : 1 ≤ M₁ ^ w₁ * M₂ ^ w₂ := (div_le_one hprod_pos).mp h_int_le
  have h_pow_le : M₂ ^ (-w₂) ≤ M₁ ^ w₁ := by
    rw [Real.rpow_neg hM₂.le]
    exact (inv_le_iff_one_le_mul₀ (Real.rpow_pos_of_pos hM₂ w₂)).mpr (by linarith)
  have h_rpow := Real.rpow_le_rpow (Real.rpow_nonneg hM₂.le _) h_pow_le (inv_nonneg.mpr hw₁.le)
  rw [← Real.rpow_mul hM₂.le, ← Real.rpow_mul hM₁.le, mul_inv_cancel₀ hw₁.ne',
    Real.rpow_one] at h_rpow
  have hexp_eq : -w₂ * w₁⁻¹ = -γ / Δq := by
    simp only [w₁, w₂]
    field_simp [hΔq.ne', hsum_pos.ne']
  rwa [hexp_eq] at h_rpow

/-- Specialization of `mgf_neg_ge_mgf_pos_rpow` to probability measures supported on $(0, \infty)$,
where finiteness of $M_\nu(-\gamma)$ is automatic. -/
theorem mgf_neg_ge_mgf_pos_rpow_of_ae_pos {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hpos : ∀ᵐ u ∂ν, 0 < u) {Δq γ : ℝ} (hΔq : 0 < Δq) (hγ : 0 < γ)
    (hint_pos : Integrable (fun u : ℝ ↦ Real.exp (Δq * u)) ν) :
    (mgf id ν Δq) ^ (-γ / Δq) ≤ mgf id ν (-γ) :=
  mgf_neg_ge_mgf_pos_rpow hΔq hγ hint_pos (integrable_exp_neg_mul_of_ae_pos hpos hγ.le)

/-- Baseline usefulness upper bound: whenever $\ln M_\nu(\Delta q) \le \varepsilon$, the
usefulness of the Randomized DP Laplace mechanism at tolerance $\gamma \ge 0$ is at most the
usefulness $1 - e^{-\gamma \varepsilon / \Delta q}$ of the baseline $\varepsilon$-DP Laplace
mechanism. -/
theorem randLaplace_usefulness_le_baseline {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hpos : ∀ᵐ u ∂ν, 0 < u) {Δq γ ε : ℝ} (hΔq : 0 < Δq) (hγ : 0 ≤ γ)
    (hint_pos : Integrable (fun u : ℝ ↦ Real.exp (Δq * u)) ν)
    (hlog : Real.log (mgf id ν Δq) ≤ ε) :
    1 - mgf id ν (-γ) ≤ 1 - Real.exp (-γ * ε / Δq) := by
  rcases eq_or_lt_of_le hγ with rfl | hγ_pos
  · simp
  · have hmgf_pos : 0 < mgf id ν Δq := mgf_pos hint_pos
    have hrpow := mgf_neg_ge_mgf_pos_rpow_of_ae_pos hpos hΔq hγ_pos hint_pos
    have hexp_le : Real.exp (-γ * ε / Δq) ≤ (mgf id ν Δq) ^ (-γ / Δq) := by
      conv_rhs => rw [← Real.exp_log hmgf_pos, ← Real.exp_mul]
      rw [Real.exp_le_exp]
      have hnonpos : -γ / Δq ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hΔq.le
      have hmul := mul_le_mul_of_nonpos_right hlog hnonpos
      have heq1 : ε * (-γ / Δq) = -γ * ε / Δq := by ring
      linarith
    linarith

/-- Unit-sensitivity specialization ($\Delta q = 1$) of `randLaplace_usefulness_le_baseline`. -/
theorem randLaplace_usefulness_le_baseline_unit {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hpos : ∀ᵐ u ∂ν, 0 < u) {γ ε : ℝ} (hγ : 0 ≤ γ)
    (hint_pos : Integrable (fun u : ℝ ↦ Real.exp u) ν)
    (hlog : Real.log (mgf id ν 1) ≤ ε) :
    1 - mgf id ν (-γ) ≤ 1 - Real.exp (-γ * ε) := by
  have hint1 : Integrable (fun u : ℝ ↦ Real.exp (1 * u)) ν := by simpa using hint_pos
  have h := randLaplace_usefulness_le_baseline hpos zero_lt_one hγ hint1 hlog
  simpa using h

/-- Theorem 4.6 (`thm: RPLap mechut` / `necc`): for a Randomized DP Laplace mechanism with privacy
parameter $\varepsilon = \ln\bigl(\mathbb{E}[u] / \mathbb{E}[u e^{-\Delta q u}]\bigr)$ to strictly
improve usefulness over the $\varepsilon$-DP baseline Laplace mechanism at some $\gamma > 0$, it is
necessary that $\mathbb{E}[u] / \mathbb{E}[u e^{-\Delta q u}] < M_\nu(\Delta q)$. -/
theorem randLaplace_necessary_condition_of_improves {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hpos : ∀ᵐ u ∂ν, 0 < u) {Δq : ℝ} (hΔq : 0 < Δq)
    (hint_pos : Integrable (fun u : ℝ ↦ Real.exp (Δq * u)) ν)
    (h_imp : ∃ γ : ℝ, 0 < γ ∧
      1 - mgf id ν (-γ) >
        1 - Real.exp (-γ * Real.log ((∫ u, u ∂ν) / (∫ u, u * Real.exp (-Δq * u) ∂ν)) / Δq)) :
    (∫ u, u ∂ν) / (∫ u, u * Real.exp (-Δq * u) ∂ν) < mgf id ν Δq := by
  by_contra! hle
  have hlog : Real.log (mgf id ν Δq) ≤
      Real.log ((∫ u, u ∂ν) / (∫ u, u * Real.exp (-Δq * u) ∂ν)) :=
    Real.log_le_log (mgf_pos hint_pos) hle
  rcases h_imp with ⟨γ, hγ, himp⟩
  have hbound := randLaplace_usefulness_le_baseline hpos hΔq hγ.le hint_pos hlog
  linarith

end NecessaryCondition

end Papers.arxiv_2209_01468

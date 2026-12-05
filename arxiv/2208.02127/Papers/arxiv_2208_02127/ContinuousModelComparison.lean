module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prajakta Bedekar, Anthony J. Kearsley,
   Paul N. Patrone, "Prevalence Estimation and Optimal Classification Methods to Account for Time
   Dependence in Antibody Levels", arXiv:2208.02127 (v1), https://arxiv.org/abs/2208.02127.
   Original paper copyright (c) 2022 the author(s) (contribution of NIST, not subject to
   copyright in the United States), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2208_02127.ContinuousExtension

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Continuous-Time Equation (42) Comparison and Non-Degenerate Witness

Formalizes the Subsection 4.1 Equation `(42)` integrand time-argument
comparison and provides a full non-degenerate concrete witness for the continuous-time convolution
and $\Delta t \to 0$ limit identities in `Papers.arxiv_2208_02127.ContinuousExtension`.

## Main declarations

- `Papers.arxiv_2208_02127.compiledCtsPosCondDensity`,
  `Papers.arxiv_2208_02127.compiledCtsPosCondDensity_def`,
  `Papers.arxiv_2208_02127.compiledCtsPosCondDensity_discrepancy`,
  `Papers.arxiv_2208_02127.compiledCtsPosCondDensity_discrepancy_allReal`: literal compiled
  Subsection 4.1 Equation `(42)` expression and explicit normalized models showing that placing
  $t$ in $\tilde{R}$ and $T - t$ in $\tilde{f}$ over $(-\infty, T]$ omits pre-$t = 0$ infections
  and fails normalization even for smooth densities normalized for all $s \in \mathbb{R}$.
- `Papers.arxiv_2208_02127.exists_nondegenerate_continuous_model`: unconditional concrete
  instantiation of `Papers.arxiv_2208_02127.ctsTotalMass_eq_add_convolution`,
  `Papers.arxiv_2208_02127.convolution_ctsTruncIncidence_eq_sub`, and
  `Papers.arxiv_2208_02127.tendsto_ctsRespMass_sub_negMass_zero` with verified Fubini product
  integrability and nontrivial convolution term.

## Source correspondence

- Subsection 4.1, Equation `(42)`
  (`paper_timedependent_vsubmitted_arxiv.tex:420`):
  `Papers.arxiv_2208_02127.compiledCtsPosCondDensity`,
  `Papers.arxiv_2208_02127.compiledCtsPosCondDensity_def`,
  `Papers.arxiv_2208_02127.compiledCtsPosCondDensity_discrepancy`,
  `Papers.arxiv_2208_02127.compiledCtsPosCondDensity_discrepancy_allReal`.
- Non-vacuity witness for Equations `(43)`--`(45)` and
  `paper_timedependent_vsubmitted_arxiv.tex:426`:
  `Papers.arxiv_2208_02127.exists_nondegenerate_continuous_model`.

## Formalization Notes

- **Subsection 4.1, Equation `(42)` (`paper_timedependent_vsubmitted_arxiv.tex:420`)**: the
  compiled source writes
  $\tilde{P}(\mathbf{r}, T) = \int_{-\infty}^T \tilde{R}(\mathbf{r}, t)
  \frac{\tilde{f}(T - t)}{\tilde{q}(T)}\,dt$, placing $t$ in $\tilde{R}$ and $T - t$ in
  $\tilde{f}$ over $(-\infty, T]$. Under the change of variables $s = T - t$, integrating
  $\tilde{R}(\mathbf{r}, s)\frac{\tilde{f}(T - s)}{\tilde{q}(T)}$ over infection age
  $s \in [0, \infty)$ equals $\int_{-\infty}^T \tilde{R}(\mathbf{r}, T - t)
  \frac{\tilde{f}(t)}{\tilde{q}(T)}\,dt$ (`Papers.arxiv_2208_02127.ctsPosCondDensity`), which
  aligns with the kernel argument $T - t$ used in Equation `(43)`. In contrast, the literal
  printed integral `Papers.arxiv_2208_02127.compiledCtsPosCondDensity` over $(-\infty, T]$
  evaluates $\tilde{f}$ only on $[0, \infty)$ and therefore omits pre-$t = 0$ incidence,
  failing normalization on normalized continuous models even when $\tilde{R}(\mathbf{r}, s)$
  is normalized for every $s \in \mathbb{R}$
  (`Papers.arxiv_2208_02127.compiledCtsPosCondDensity_discrepancy` and
  `Papers.arxiv_2208_02127.compiledCtsPosCondDensity_discrepancy_allReal`).
-/

public section

namespace Papers.arxiv_2208_02127

open MeasureTheory
open scoped Topology

section CompiledDensityComparison

private lemma integral_expNegQuad_Ioi (s : ℝ) :
    ∫ r in Set.Ioi (0 : ℝ),
      (if 0 < r then (s ^ 2 + 1) * Real.exp (-(s ^ 2 + 1) * r) else 0) = 1 := by
  have hcongr : ∀ r ∈ Set.Ioi (0 : ℝ),
      (if 0 < r then (s ^ 2 + 1) * Real.exp (-(s ^ 2 + 1) * r) else 0) =
        (s ^ 2 + 1) * Real.exp (-(s ^ 2 + 1) * r) := fun r hr ↦ by
    simp [Set.mem_Ioi.mp hr]
  have hs_pos : 0 < s ^ 2 + 1 := by positivity
  have ha : -(s ^ 2 + 1) < 0 := by linarith
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    integral_exp_mul_Ioi ha 0]
  simp only [mul_zero, Real.exp_zero]
  field_simp

private lemma integrableOn_expNegQuad_Ioi (s : ℝ) :
    IntegrableOn
      (fun r ↦ if 0 < r then (s ^ 2 + 1) * Real.exp (-(s ^ 2 + 1) * r) else 0)
      (Set.Ioi (0 : ℝ)) volume := by
  have ha : -(s ^ 2 + 1) < 0 := by linarith [sq_nonneg s]
  have hbase : IntegrableOn (fun r ↦ (s ^ 2 + 1) * Real.exp (-(s ^ 2 + 1) * r))
      (Set.Ioi (0 : ℝ)) volume := (integrableOn_exp_mul_Ioi ha 0).const_mul (s ^ 2 + 1)
  refine hbase.congr_fun (fun r hr ↦ ?_) measurableSet_Ioi
  simp [Set.mem_Ioi.mp hr]

private lemma integral_expNegQuad_Ici (s : ℝ) :
    ∫ r in Set.Ici (1 : ℝ),
      (if 0 < r then (s ^ 2 + 1) * Real.exp (-(s ^ 2 + 1) * r) else 0) =
        Real.exp (-(s ^ 2 + 1)) := by
  have hcongr : ∀ r ∈ Set.Ici (1 : ℝ),
      (if 0 < r then (s ^ 2 + 1) * Real.exp (-(s ^ 2 + 1) * r) else 0) =
        (s ^ 2 + 1) * Real.exp (-(s ^ 2 + 1) * r) := fun r hr ↦ by
    have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one (Set.mem_Ici.mp hr)
    simp [hr0]
  have hs_pos : 0 < s ^ 2 + 1 := by positivity
  have ha : -(s ^ 2 + 1) < 0 := by linarith
  rw [setIntegral_congr_fun measurableSet_Ici hcongr, integral_Ici_eq_integral_Ioi,
    integral_const_mul, integral_exp_mul_Ioi ha 1]
  simp only [mul_one]
  field_simp

private lemma integrableOn_indicator_Icc_Iic (a b T c : ℝ) :
    IntegrableOn (fun t ↦ if t ∈ Set.Icc a b then c else 0) (Set.Iic T) volume := by
  have hbase : IntegrableOn (fun _ : ℝ ↦ c) (Set.Icc a b ∩ Set.Iic T) volume :=
    (continuousOn_const.integrableOn_Icc (a := a) (b := b)).mono_set Set.inter_subset_left
  have hind : IntegrableOn ((Set.Icc a b).indicator (fun _ ↦ c)) (Set.Iic T) volume :=
    (integrableOn_indicator_iff measurableSet_Icc.nullMeasurableSet).mpr hbase
  refine hind.congr_fun (fun t _ ↦ ?_) measurableSet_Iic
  simp [Set.indicator_apply]

private lemma measurable_expNegQuad :
    Measurable fun p : ℝ × ℝ ↦
      if 0 < p.1 then ((1 - p.2) ^ 2 + 1) * Real.exp (-((1 - p.2) ^ 2 + 1) * p.1) else 0 := by
  refine Measurable.ite (measurableSet_lt measurable_const measurable_fst) ?_ measurable_const
  have hsq : Measurable fun p : ℝ × ℝ ↦ (1 - p.2) ^ 2 + 1 :=
    ((measurable_const.sub measurable_snd).pow_const 2).add measurable_const
  exact hsq.mul (Real.continuous_exp.measurable.comp ((hsq.neg).mul measurable_fst))

/-- Unshifted integral $\int_{-\infty}^T \tilde{R}(\mathbf{r}, t)
\frac{\tilde{f}(T - t)}{\tilde{q}(T)}\,dt$ appearing in the printed Subsection 4.1 Equation
`(42)`, which omits pre-$t = 0$ infections whenever $\tilde{R}(\mathbf{r}, s)$ is evaluated at
the integration variable $t \le T$. -/
@[expose] noncomputable def compiledCtsPosCondDensity {E : Type*} (R : E → ℝ → ℝ)
    (fTilde : ℝ → ℝ) (r : E) (T : ℝ) : ℝ :=
  ∫ t in Set.Iic T, R r t * (fTilde (T - t) / ctsCumulativePrevalence fTilde T)

/-- Definitional unfolding of `Papers.arxiv_2208_02127.compiledCtsPosCondDensity`. -/
lemma compiledCtsPosCondDensity_def {E : Type*} (R : E → ℝ → ℝ) (fTilde : ℝ → ℝ)
    (r : E) (T : ℝ) :
    compiledCtsPosCondDensity R fTilde r T =
      ∫ t in Set.Iic T, R r t * (fTilde (T - t) / ctsCumulativePrevalence fTilde T) := rfl

/-- Explicit normalized continuous model on $\Omega = (0, \infty)$ demonstrating the time-argument
discrepancy in Equation `(42)`: with $\tilde{f}(t) = \frac{1}{2} \mathbf{1}_{[-1, 1]}(t)$
($\tilde{q}(1) = 1$) and infection-age exponential density
$\tilde{R}(r, s) = \mathbf{1}_{[0, \infty)}(s) e^{-r}$ satisfying
$\int_0^\infty \tilde{R}(r, s)\,dr = 1$ for all $s \ge 0$ and $\tilde{R}(r, 0) = N(r)$,
`Papers.arxiv_2208_02127.ctsPosCondDensity` integrates to $1$ on day $T = 1$, whereas
`Papers.arxiv_2208_02127.compiledCtsPosCondDensity` integrates to $1 / 2 \neq 1$. -/
theorem compiledCtsPosCondDensity_discrepancy :
    let Ω : Set ℝ := Set.Ioi 0
    let fTilde : ℝ → ℝ := fun t ↦ if t ∈ Set.Icc (-1 : ℝ) 1 then 1 / 2 else 0
    let N : ℝ → ℝ := fun r ↦ if 0 < r then Real.exp (-r) else 0
    let R : ℝ → ℝ → ℝ := fun r s ↦ if 0 ≤ s ∧ 0 < r then Real.exp (-r) else 0
    (∀ t, 0 ≤ fTilde t) ∧
      ctsCumulativePrevalence fTilde 1 = 1 ∧
      (∀ s ≥ 0, ∀ r, 0 ≤ R r s) ∧
      (∀ s ≥ 0, ∫ r in Ω, R r s = 1) ∧
      (∀ r, R r 0 = N r) ∧
      ∫ r in Ω, ctsPosCondDensity R fTilde r 1 = 1 ∧
      ∫ r in Ω, compiledCtsPosCondDensity R fTilde r 1 = 1 / 2 := by
  dsimp only
  set Ω : Set ℝ := Set.Ioi 0
  let fTilde : ℝ → ℝ := fun t ↦ if t ∈ Set.Icc (-1 : ℝ) 1 then 1 / 2 else 0
  let N : ℝ → ℝ := fun r ↦ if 0 < r then Real.exp (-r) else 0
  let R : ℝ → ℝ → ℝ := fun r s ↦ if 0 ≤ s ∧ 0 < r then Real.exp (-r) else 0
  have hf_nonneg : ∀ t, 0 ≤ fTilde t := fun t ↦ by
    dsimp only [fTilde]
    split_ifs <;> norm_num
  have hq1 : ctsCumulativePrevalence fTilde 1 = 1 := by
    rw [ctsCumulativePrevalence_def, ← integral_indicator measurableSet_Iic]
    have hind : (Set.Iic (1 : ℝ)).indicator fTilde =
        (Set.Icc (-1 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ) / 2) := by
      ext t
      simp only [Set.indicator_apply, fTilde, Set.mem_Icc, Set.mem_Iic]
      split_ifs <;> linarith
    rw [hind, integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
      Real.volume_real_Icc_of_le (by norm_num)]
    norm_num
  have hR_nonneg : ∀ s ≥ 0, ∀ r, 0 ≤ R r s := fun s _ r ↦ by
    dsimp only [R]
    split_ifs
    · exact (Real.exp_pos _).le
    · exact le_rfl
  have hR_one : ∀ s ≥ 0, ∫ r in Ω, R r s = 1 := by
    intro s hs
    have hcongr : ∀ r ∈ Ω, R r s = Real.exp (-r) := fun r hr ↦ by
      simp [R, hs, Set.mem_Ioi.mp hr]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_exp_neg_Ioi_zero]
  have hR0 : ∀ r, R r 0 = N r := fun r ↦ by
    simp [R, N]
  have hrep_pt : ∀ r ∈ Ω, ctsPosCondDensity R fTilde r 1 = Real.exp (-r) := by
    intro r hr
    have hr0 : 0 < r := Set.mem_Ioi.mp hr
    rw [ctsPosCondDensity_def, hq1]
    simp_rw [div_one]
    rw [← integral_indicator measurableSet_Iic]
    have hind : (Set.Iic (1 : ℝ)).indicator (fun t ↦ R r (1 - t) * fTilde t) =
        (Set.Icc (-1 : ℝ) 1).indicator (fun _ ↦ Real.exp (-r) * ((1 : ℝ) / 2)) := by
      ext t
      simp only [Set.indicator_apply, R, fTilde, Set.mem_Icc, Set.mem_Iic]
      split_ifs <;> grind
    rw [hind, integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
      Real.volume_real_Icc_of_le (by norm_num)]
    ring
  have hrep_one : ∫ r in Ω, ctsPosCondDensity R fTilde r 1 = 1 := by
    rw [setIntegral_congr_fun measurableSet_Ioi hrep_pt, integral_exp_neg_Ioi_zero]
  have hcomp_pt : ∀ r ∈ Ω, compiledCtsPosCondDensity R fTilde r 1 = (1 / 2) * Real.exp (-r) := by
    intro r hr
    have hr0 : 0 < r := Set.mem_Ioi.mp hr
    rw [compiledCtsPosCondDensity_def, hq1]
    simp_rw [div_one]
    rw [← integral_indicator measurableSet_Iic]
    have hind : (Set.Iic (1 : ℝ)).indicator (fun t ↦ R r t * fTilde (1 - t)) =
        (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ Real.exp (-r) * ((1 : ℝ) / 2)) := by
      ext t
      simp only [Set.indicator_apply, R, fTilde, Set.mem_Icc, Set.mem_Iic]
      split_ifs <;> grind
    rw [hind, integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
      Real.volume_real_Icc_of_le zero_le_one]
    ring
  have hcomp_half : ∫ r in Ω, compiledCtsPosCondDensity R fTilde r 1 = 1 / 2 := by
    rw [setIntegral_congr_fun measurableSet_Ioi hcomp_pt, integral_const_mul,
      integral_exp_neg_Ioi_zero, mul_one]
  exact ⟨hf_nonneg, hq1, hR_nonneg, hR_one, hR0, hrep_one, hcomp_half⟩

/-- Stronger all-real counterexample for the Equation `(42)` argument order: even for the
smoothly time-varying kernel
$\tilde{R}_{\mathrm{all}}(r, s) = \mathbf{1}_{(0, \infty)}(r) (s^2 + 1) e^{-(s^2 + 1) r}$
normalized to $\int_0^\infty \tilde{R}_{\mathrm{all}}(r, s)\,dr = 1$ for every $s \in \mathbb{R}$
and matching $N(r)$ at $s = 0$, pre-$0$ incidence
$\tilde{f}_{\mathrm{past}} = \mathbf{1}_{[-2, -1]}$ has $\tilde{q}(1) = 1$ and
$\int_0^\infty \tilde{P}(r, 1)\,dr = 1$, whereas the compiled integral
`Papers.arxiv_2208_02127.compiledCtsPosCondDensity` vanishes identically. -/
theorem compiledCtsPosCondDensity_discrepancy_allReal :
    let Ω : Set ℝ := Set.Ioi 0
    let N : ℝ → ℝ := fun r ↦ if 0 < r then Real.exp (-r) else 0
    let R_all : ℝ → ℝ → ℝ :=
      fun r s ↦ if 0 < r then (s ^ 2 + 1) * Real.exp (-(s ^ 2 + 1) * r) else 0
    let fTilde_past : ℝ → ℝ := fun t ↦ if t ∈ Set.Icc (-2 : ℝ) (-1) then 1 else 0
    (∀ t, 0 ≤ fTilde_past t) ∧
      ctsCumulativePrevalence fTilde_past 1 = 1 ∧
      (∀ s : ℝ, ∀ r, 0 ≤ R_all r s) ∧
      (∀ s : ℝ, ∫ r in Ω, R_all r s = 1) ∧
      (∀ r, R_all r 0 = N r) ∧
      ∫ r in Ω, ctsPosCondDensity R_all fTilde_past r 1 = 1 ∧
      (∀ r, compiledCtsPosCondDensity R_all fTilde_past r 1 = 0) ∧
      ∫ r in Ω, compiledCtsPosCondDensity R_all fTilde_past r 1 = 0 := by
  dsimp only
  set Ω : Set ℝ := Set.Ioi 0
  let N : ℝ → ℝ := fun r ↦ if 0 < r then Real.exp (-r) else 0
  let R_all : ℝ → ℝ → ℝ :=
    fun r s ↦ if 0 < r then (s ^ 2 + 1) * Real.exp (-(s ^ 2 + 1) * r) else 0
  let fTilde_past : ℝ → ℝ := fun t ↦ if t ∈ Set.Icc (-2 : ℝ) (-1) then 1 else 0
  have hf_nonneg : ∀ t, 0 ≤ fTilde_past t := fun t ↦ by
    dsimp only [fTilde_past]
    split_ifs <;> norm_num
  have hq1 : ctsCumulativePrevalence fTilde_past 1 = 1 := by
    rw [ctsCumulativePrevalence_def, ← integral_indicator measurableSet_Iic]
    have hind : (Set.Iic (1 : ℝ)).indicator fTilde_past =
        (Set.Icc (-2 : ℝ) (-1)).indicator (fun _ ↦ (1 : ℝ)) := by
      ext t
      simp only [Set.indicator_apply, fTilde_past, Set.mem_Icc, Set.mem_Iic]
      split_ifs <;> linarith
    rw [hind, integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
      Real.volume_real_Icc_of_le (by norm_num)]
    norm_num
  have hR_nonneg : ∀ s : ℝ, ∀ r, 0 ≤ R_all r s := fun s r ↦ by
    dsimp only [R_all]
    split_ifs
    · positivity
    · exact le_rfl
  have hR_one : ∀ s : ℝ, ∫ r in Ω, R_all r s = 1 := fun s ↦ integral_expNegQuad_Ioi s
  have hR0 : ∀ r, R_all r 0 = N r := fun r ↦ by
    dsimp only [R_all, N]
    simp
  have h_prod_int : Integrable (fun p : ℝ × ℝ ↦ R_all p.1 (1 - p.2) *
      (fTilde_past p.2 / ctsCumulativePrevalence fTilde_past 1))
      ((volume.restrict Ω).prod (volume.restrict (Set.Iic 1))) := by
    have hmeas_f : Measurable fTilde_past :=
      Measurable.ite measurableSet_Icc measurable_const measurable_const
    have hmeas : Measurable (fun p : ℝ × ℝ ↦ R_all p.1 (1 - p.2) *
        (fTilde_past p.2 / ctsCumulativePrevalence fTilde_past 1)) :=
      measurable_expNegQuad.mul ((hmeas_f.comp measurable_snd).div_const _)
    have hdom_r : Integrable (fun r ↦ 10 * Real.exp (-r)) (volume.restrict Ω) :=
      (integrableOn_exp_neg_Ioi 0).const_mul 10
    have hdom_t : Integrable fTilde_past (volume.restrict (Set.Iic 1)) :=
      integrableOn_indicator_Icc_Iic (-2) (-1) 1 1
    refine (hdom_r.mul_prod hdom_t).mono' hmeas.aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun p ↦ ?_
    rw [hq1, div_one, Real.norm_of_nonneg (mul_nonneg (hR_nonneg _ _) (hf_nonneg _))]
    by_cases hp2 : p.2 ∈ Set.Icc (-2 : ℝ) (-1)
    · have hsq_le : (1 - p.2) ^ 2 + 1 ≤ 10 := by nlinarith [hp2.1, hp2.2]
      have hsq_ge : 1 ≤ (1 - p.2) ^ 2 + 1 := by linarith [sq_nonneg (1 - p.2)]
      by_cases hp1 : 0 < p.1
      · have hexp : Real.exp (-((1 - p.2) ^ 2 + 1) * p.1) ≤ Real.exp (-p.1) :=
          Real.exp_le_exp.mpr (by nlinarith)
        have hfp : fTilde_past p.2 = 1 := ite_eq_left_iff.mpr fun h ↦ absurd hp2 h
        have hRp : R_all p.1 (1 - p.2) =
            ((1 - p.2) ^ 2 + 1) * Real.exp (-((1 - p.2) ^ 2 + 1) * p.1) :=
          ite_eq_left_iff.mpr fun h ↦ absurd hp1 h
        rw [hfp, hRp, mul_one]
        nlinarith [Real.exp_pos (-p.1)]
      · have hRp : R_all p.1 (1 - p.2) = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h hp1
        rw [hRp, zero_mul]
        exact mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le) (hf_nonneg _)
    · have hfp : fTilde_past p.2 = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h hp2
      rw [hfp, mul_zero, mul_zero]
  have hrep_one : ∫ r in Ω, ctsPosCondDensity R_all fTilde_past r 1 = 1 :=
    setIntegral_ctsPosCondDensity_eq_one h_prod_int (fun s _ ↦ hR_one s)
      (by rw [hq1]; exact one_ne_zero)
  have hcomp_pt : ∀ r, compiledCtsPosCondDensity R_all fTilde_past r 1 = 0 := by
    intro r
    rw [compiledCtsPosCondDensity_def, setIntegral_eq_zero_of_forall_eq_zero]
    intro t ht
    have hnot : 1 - t ∉ Set.Icc (-2 : ℝ) (-1) := by
      intro hmem
      linarith [Set.mem_Iic.mp ht, hmem.2]
    have hft : fTilde_past (1 - t) = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h hnot
    simp [hft]
  have hcomp_zero : ∫ r in Ω, compiledCtsPosCondDensity R_all fTilde_past r 1 = 0 := by
    simp [hcomp_pt]
  exact ⟨hf_nonneg, hq1, hR_nonneg, hR_one, hR0, hrep_one, hcomp_pt, hcomp_zero⟩

/-- Unconditional non-vacuity witness instantiating
`Papers.arxiv_2208_02127.ctsTotalMass_eq_add_convolution`,
`Papers.arxiv_2208_02127.convolution_ctsTruncIncidence_eq_sub`, and
`Papers.arxiv_2208_02127.tendsto_ctsRespMass_sub_negMass_zero` on a concrete time-varying
exponential model over $\Omega = (0, \infty)$ and $D_P = [1, \infty)$ at $T = 1$, verifying
every normalization, continuity, and Fubini product-integrability hypothesis with a strictly
negative convolution term. -/
theorem exists_nondegenerate_continuous_model :
    let Ω : Set ℝ := Set.Ioi 0
    let DP : Set ℝ := Set.Ici 1
    let N : ℝ → ℝ := fun r ↦ if 0 < r then Real.exp (-r) else 0
    let R : ℝ → ℝ → ℝ :=
      fun r s ↦ if 0 < r then (s ^ 2 + 1) * Real.exp (-(s ^ 2 + 1) * r) else 0
    let fTilde : ℝ → ℝ := fun t ↦ if t ∈ Set.Icc (-1 : ℝ) 1 then 1 / 2 else 0
    let N_P := ∫ r in DP, N r
    let R_P := fun s ↦ ∫ r in DP, R r s
    MeasurableSet DP ∧
      IntegrableOn N DP volume ∧
      (∀ s ≥ 0, IntegrableOn (fun r ↦ R r s) DP volume) ∧
      Integrable (fun p : ℝ × ℝ ↦ (R p.1 (1 - p.2) - N p.1) * fTilde p.2)
        ((volume.restrict DP).prod (volume.restrict (Set.Iic 1))) ∧
      IntegrableOn fTilde (Set.Iic 1) ∧
      ctsCumulativePrevalence fTilde 1 = 1 ∧
      (∀ s : ℝ, ∫ r in Ω, R r s = 1) ∧
      (∀ r, R r 0 = N r) ∧
      N_P = Real.exp (-1) ∧
      (∀ s : ℝ, R_P s = Real.exp (-(s ^ 2 + 1))) ∧
      Filter.Tendsto (fun Δt ↦ R_P Δt - N_P) (𝓝 0) (𝓝 0) ∧
      ctsTotalMass volume DP N R fTilde 1 = N_P +
        (MeasureTheory.convolution (ctsTruncIncidence fTilde 1) (ctsKernelDiff R_P N_P)
          (ContinuousLinearMap.mul ℝ ℝ) volume) 1 ∧
      (MeasureTheory.convolution (ctsTruncIncidence fTilde 1) (ctsKernelDiff R_P N_P)
        (ContinuousLinearMap.mul ℝ ℝ) volume) 1 < 0 := by
  dsimp only
  set Ω : Set ℝ := Set.Ioi 0
  set DP : Set ℝ := Set.Ici 1
  let N : ℝ → ℝ := fun r ↦ if 0 < r then Real.exp (-r) else 0
  let R : ℝ → ℝ → ℝ :=
    fun r s ↦ if 0 < r then (s ^ 2 + 1) * Real.exp (-(s ^ 2 + 1) * r) else 0
  let fTilde : ℝ → ℝ := fun t ↦ if t ∈ Set.Icc (-1 : ℝ) 1 then 1 / 2 else 0
  let N_P := ∫ r in DP, N r
  let R_P := fun s ↦ ∫ r in DP, R r s
  have hDP : MeasurableSet DP := measurableSet_Ici
  have hN_int : IntegrableOn N DP volume := by
    refine ((integrableOn_exp_neg_Ioi 0).mono_set (Set.Ici_subset_Ioi.mpr zero_lt_one)).congr_fun
      ?_ hDP
    intro r hr
    simp [N, lt_of_lt_of_le zero_lt_one (Set.mem_Ici.mp hr)]
  have hR_int : ∀ s ≥ 0, IntegrableOn (fun r ↦ R r s) DP volume := fun s _ ↦
    (integrableOn_expNegQuad_Ioi s).mono_set (Set.Ici_subset_Ioi.mpr zero_lt_one)
  have hf_nonneg : ∀ t, 0 ≤ fTilde t := fun t ↦ by
    dsimp only [fTilde]
    split_ifs <;> norm_num
  have hf_int : IntegrableOn fTilde (Set.Iic 1) volume :=
    integrableOn_indicator_Icc_Iic (-1) 1 1 (1 / 2)
  have h_prod_int : Integrable (fun p : ℝ × ℝ ↦ (R p.1 (1 - p.2) - N p.1) * fTilde p.2)
      ((volume.restrict DP).prod (volume.restrict (Set.Iic 1))) := by
    have hmeas_N : Measurable fun p : ℝ × ℝ ↦ N p.1 :=
      Measurable.ite (measurableSet_lt measurable_const measurable_fst)
        (Real.continuous_exp.measurable.comp measurable_fst.neg) measurable_const
    have hmeas_f : Measurable fTilde :=
      Measurable.ite measurableSet_Icc measurable_const measurable_const
    have hmeas : Measurable (fun p : ℝ × ℝ ↦ (R p.1 (1 - p.2) - N p.1) * fTilde p.2) :=
      (measurable_expNegQuad.sub hmeas_N).mul (hmeas_f.comp measurable_snd)
    have hdom_r : Integrable (fun r ↦ 6 * Real.exp (-r)) (volume.restrict DP) :=
      ((integrableOn_exp_neg_Ioi 0).mono_set (Set.Ici_subset_Ioi.mpr zero_lt_one)).const_mul 6
    refine (hdom_r.mul_prod hf_int).mono' hmeas.aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun p ↦ ?_
    rw [Real.norm_eq_abs]
    by_cases hp2 : p.2 ∈ Set.Icc (-1 : ℝ) 1
    · have hsq_le : (1 - p.2) ^ 2 + 1 ≤ 5 := by nlinarith [hp2.1, hp2.2]
      have hsq_ge : 1 ≤ (1 - p.2) ^ 2 + 1 := by linarith [sq_nonneg (1 - p.2)]
      have hfp_nonneg : 0 ≤ fTilde p.2 := hf_nonneg p.2
      by_cases hp1 : 0 < p.1
      · have hexp : Real.exp (-((1 - p.2) ^ 2 + 1) * p.1) ≤ Real.exp (-p.1) :=
          Real.exp_le_exp.mpr (by nlinarith)
        have hRp : R p.1 (1 - p.2) =
            ((1 - p.2) ^ 2 + 1) * Real.exp (-((1 - p.2) ^ 2 + 1) * p.1) :=
          ite_eq_left_iff.mpr fun h ↦ absurd hp1 h
        have hNp : N p.1 = Real.exp (-p.1) := ite_eq_left_iff.mpr fun h ↦ absurd hp1 h
        have hR_le : R p.1 (1 - p.2) ≤ 5 * Real.exp (-p.1) := by
          rw [hRp]
          nlinarith [Real.exp_pos (-p.1)]
        have hR_nn : 0 ≤ R p.1 (1 - p.2) := by
          rw [hRp]
          positivity
        have habs : |R p.1 (1 - p.2) - N p.1| ≤ 6 * Real.exp (-p.1) := by
          rw [hNp, abs_le]
          constructor <;> linarith [Real.exp_pos (-p.1)]
        calc
          |(R p.1 (1 - p.2) - N p.1) * fTilde p.2| =
              |R p.1 (1 - p.2) - N p.1| * |fTilde p.2| := abs_mul _ _
          _ = |R p.1 (1 - p.2) - N p.1| * fTilde p.2 := by rw [abs_of_nonneg hfp_nonneg]
          _ ≤ 6 * Real.exp (-p.1) * fTilde p.2 := mul_le_mul_of_nonneg_right habs hfp_nonneg
      · have hRp : R p.1 (1 - p.2) = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h hp1
        have hNp : N p.1 = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h hp1
        rw [hRp, hNp, sub_self, zero_mul, abs_zero]
        exact mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le) hfp_nonneg
    · have hfp : fTilde p.2 = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h hp2
      rw [hfp, mul_zero, abs_zero, mul_zero]
  have hq1 : ctsCumulativePrevalence fTilde 1 = 1 := by
    rw [ctsCumulativePrevalence_def, ← integral_indicator measurableSet_Iic]
    have hind : (Set.Iic (1 : ℝ)).indicator fTilde =
        (Set.Icc (-1 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ) / 2) := by
      ext t
      simp only [Set.indicator_apply, fTilde, Set.mem_Icc, Set.mem_Iic]
      split_ifs <;> linarith
    rw [hind, integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
      Real.volume_real_Icc_of_le (by norm_num)]
    norm_num
  have hR_one : ∀ s : ℝ, ∫ r in Ω, R r s = 1 := fun s ↦ integral_expNegQuad_Ioi s
  have hR0 : ∀ r, R r 0 = N r := fun r ↦ by
    dsimp only [R, N]
    simp
  have hRP_eq : ∀ s : ℝ, R_P s = Real.exp (-(s ^ 2 + 1)) := fun s ↦ integral_expNegQuad_Ici s
  have hNP_eq : N_P = Real.exp (-1) := by
    have h0 := hRP_eq 0
    have hN_eq : N_P = R_P 0 := by
      dsimp only [N_P, R_P]
      exact setIntegral_congr_fun hDP fun r _ ↦ (hR0 r).symm
    rw [hN_eq, h0]
    norm_num
  have htend : Filter.Tendsto (fun Δt ↦ R_P Δt - N_P) (𝓝 0) (𝓝 0) := by
    have hcont : ContinuousAt R_P 0 := by
      have hcont_fn : Continuous R_P := by
        simp_rw [show R_P = fun s : ℝ ↦ Real.exp (-(s ^ 2 + 1)) from funext hRP_eq]
        exact Real.continuous_exp.comp (((continuous_pow 2).add continuous_const).neg)
      exact hcont_fn.continuousAt
    exact tendsto_ctsRespMass_sub_negMass_zero (Filter.Eventually.of_forall hR0) hcont
  have hconv_id : ctsTotalMass volume DP N R fTilde 1 = N_P +
      (MeasureTheory.convolution (ctsTruncIncidence fTilde 1) (ctsKernelDiff R_P N_P)
        (ContinuousLinearMap.mul ℝ ℝ) volume) 1 :=
    ctsTotalMass_eq_add_convolution hDP hN_int hR_int h_prod_int hf_int
      (by rw [hq1]; exact one_ne_zero)
  have hconv_neg : (MeasureTheory.convolution (ctsTruncIncidence fTilde 1)
      (ctsKernelDiff R_P N_P) (ContinuousLinearMap.mul ℝ ℝ) volume) 1 < 0 := by
    rw [convolution_ctsTruncIncidence_eq]
    let g : ℝ → ℝ := (Set.Icc (-1 : ℝ) 0).indicator (fun _ ↦ (Real.exp (-2) - Real.exp (-1)) / 2)
    have h_lhs_int : IntegrableOn (fun t ↦ (R_P (1 - t) - N_P) * fTilde t)
        (Set.Iic 1) volume := by
      have hcont : Continuous (fun t ↦ R_P (1 - t) - N_P) := by
        simp_rw [show R_P = fun s : ℝ ↦ Real.exp (-(s ^ 2 + 1)) from funext hRP_eq]
        exact (Real.continuous_exp.comp
          (((continuous_const.sub continuous_id).pow 2 |>.add continuous_const).neg)).sub
            continuous_const
      have hbd : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |R_P (1 - t) - N_P| ≤ 2 := by
        intro t _
        rw [hRP_eq, hNP_eq, abs_le]
        have h1 : Real.exp (-((1 - t) ^ 2 + 1)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by linarith [sq_nonneg (1 - t)])
        have h2 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
        constructor
        · linarith [Real.exp_pos (-((1 - t) ^ 2 + 1))]
        · linarith [Real.exp_pos (-1 : ℝ)]
      have hdom : IntegrableOn (fun t ↦ 2 * fTilde t) (Set.Iic 1) volume := hf_int.const_mul 2
      have hmeas_g : Measurable (fun t ↦ (R_P (1 - t) - N_P) * fTilde t) :=
        hcont.measurable.mul (Measurable.ite measurableSet_Icc measurable_const measurable_const)
      refine hdom.mono' hmeas_g.aestronglyMeasurable ?_
      refine Filter.Eventually.of_forall fun t ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf_nonneg t)]
      by_cases ht : t ∈ Set.Icc (-1 : ℝ) 1
      · exact mul_le_mul_of_nonneg_right (hbd t ht) (hf_nonneg t)
      · have hft : fTilde t = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h ht
        rw [hft, mul_zero, mul_zero]
    have hg_int : IntegrableOn g (Set.Iic 1) volume := by
      have hind : g = fun t ↦ if t ∈ Set.Icc (-1 : ℝ) 0 then
          (Real.exp (-2) - Real.exp (-1)) / 2 else 0 := by
        ext t
        simp [g, Set.indicator_apply]
      rw [hind]
      exact integrableOn_indicator_Icc_Iic (-1) 0 1 ((Real.exp (-2) - Real.exp (-1)) / 2)
    have hle : ∀ t ∈ Set.Iic (1 : ℝ), (R_P (1 - t) - N_P) * fTilde t ≤ g t := by
      intro t _
      rw [hRP_eq, hNP_eq]
      by_cases ht1 : t ∈ Set.Icc (-1 : ℝ) 0
      · have ht2 : t ∈ Set.Icc (-1 : ℝ) 1 := ⟨ht1.1, le_trans ht1.2 zero_le_one⟩
        have hft : fTilde t = 1 / 2 := ite_eq_left_iff.mpr fun h ↦ absurd ht2 h
        have hexp : Real.exp (-((1 - t) ^ 2 + 1)) ≤ Real.exp (-2) := by
          refine Real.exp_le_exp.mpr ?_
          nlinarith [ht1.2]
        have hg_val : g t = (Real.exp (-2) - Real.exp (-1)) / 2 := by
          simp [g, ht1]
        rw [hft, hg_val]
        linarith
      · have hg_val : g t = 0 := by simp [g, ht1]
        rw [hg_val]
        by_cases ht2 : t ∈ Set.Icc (-1 : ℝ) 1
        · have hft : fTilde t = 1 / 2 := ite_eq_left_iff.mpr fun h ↦ absurd ht2 h
          have hexp : Real.exp (-((1 - t) ^ 2 + 1)) ≤ Real.exp (-1) :=
            Real.exp_le_exp.mpr (by linarith [sq_nonneg (1 - t)])
          rw [hft]
          nlinarith
        · have hft : fTilde t = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h ht2
          rw [hft, mul_zero]
    have hint_le : ∫ t in Set.Iic 1, (R_P (1 - t) - N_P) * fTilde t ≤ ∫ t in Set.Iic 1, g t :=
      setIntegral_mono_on h_lhs_int hg_int measurableSet_Iic hle
    have hg_eval : ∫ t in Set.Iic (1 : ℝ), g t = (Real.exp (-2) - Real.exp (-1)) / 2 := by
      rw [← integral_indicator measurableSet_Iic]
      have hind : (Set.Iic (1 : ℝ)).indicator g = g := by
        ext t
        by_cases ht : t ∈ Set.Icc (-1 : ℝ) 0
        · have ht_iic : t ∈ Set.Iic (1 : ℝ) := le_trans ht.2 zero_le_one
          simp [ht_iic]
        · have hg0 : g t = 0 := by simp [g, ht]
          by_cases ht_iic : t ∈ Set.Iic (1 : ℝ) <;> simp [ht_iic, hg0]
      rw [hind]
      dsimp only [g]
      rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
        Real.volume_real_Icc_of_le (by norm_num)]
      ring
    have hstrict : (Real.exp (-2) - Real.exp (-1)) / 2 < 0 := by
      have : Real.exp (-2 : ℝ) < Real.exp (-1 : ℝ) := Real.exp_lt_exp.mpr (by norm_num)
      linarith
    exact lt_of_le_of_lt (hint_le.trans_eq hg_eval) hstrict
  exact ⟨hDP, hN_int, hR_int, h_prod_int, hf_int, hq1, hR_one, hR0, hNP_eq, hRP_eq, htend,
    hconv_id, hconv_neg⟩

end CompiledDensityComparison

end Papers.arxiv_2208_02127

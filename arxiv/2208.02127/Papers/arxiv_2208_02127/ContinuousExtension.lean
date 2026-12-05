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

public import Mathlib.Analysis.Convolution
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Continuous-Time Extension and Convolution Identity

Formalizes Subsection 4.1 of Prajakta Bedekar, Anthony J. Kearsley, and
Paul N. Patrone, *Prevalence Estimation and Optimal Classification Methods to Account for Time
Dependence in Antibody Levels* (`arXiv:2208.02127v1`).

## Main declarations

- `Papers.arxiv_2208_02127.ctsDiscreteIncidence`,
  `Papers.arxiv_2208_02127.sum_ctsDiscreteIncidence_eq`: discretization of a continuous incidence
  rate $\tilde{f}$ on $(-\infty, 0]$ and $(n - 1, n]$ recovering
  $\sum_{n=0}^N f(n) = \int_{-\infty}^N \tilde{f}(t)\,dt$.
- `Papers.arxiv_2208_02127.ctsCumulativePrevalence`: continuous cumulative prevalence
  $\tilde{q}(T) = \int_{-\infty}^T \tilde{f}(t)\,dt$.
- `Papers.arxiv_2208_02127.ctsPosCondDensity`,
  `Papers.arxiv_2208_02127.ctsPosCondDensity_eq_integral_Ici`,
  `Papers.arxiv_2208_02127.setIntegral_ctsPosCondDensity_eq_one`: continuous positive conditional
  density $\tilde{P}(\mathbf{r}, T) = \int_{-\infty}^T \tilde{R}(\mathbf{r}, T - t)
  \frac{\tilde{f}(t)}{\tilde{q}(T)}\,dt$, change-of-variables equivalence to
  $\int_0^\infty \tilde{R}(\mathbf{r}, s) \frac{\tilde{f}(T - s)}{\tilde{q}(T)}\,ds$, and
  probability density normalization over $\Omega$.
- `Papers.arxiv_2208_02127.ctsTotalDensity`, `Papers.arxiv_2208_02127.ctsTotalMass`,
  `Papers.arxiv_2208_02127.ctsTruncIncidence`, `Papers.arxiv_2208_02127.ctsKernelDiff`,
  `Papers.arxiv_2208_02127.ctsTotalMass_eq_add_convolution`,
  `Papers.arxiv_2208_02127.convolution_ctsTruncIncidence_eq_sub`,
  `Papers.arxiv_2208_02127.tendsto_ctsRespMass_sub_negMass_zero`: continuous total probability
  mass $\tilde{Q}_P(T) = N_P + (\tilde{f} \mathds{1}_{(-\infty, T]} * g)(T)$, deconvolution equation
  $(\tilde{f} \mathds{1}_{(-\infty, T]} * g)(T) = \tilde{Q}_P(T) - N_P$, and vanishing
  discrete-denominator limit $R_P(\Delta t) - N_P \to 0$ as $\Delta t \to 0$.

## Source correspondence

- Subsection 4.1:
  - Equations `(40)`--`(41)` (time discretization $f_0 = \int_{-\infty}^0 \tilde{f}(t)\,dt$,
    $f(n) = \int_{n-1}^n \tilde{f}(t)\,dt$, and $\tilde{q}(N) = \sum_{n=0}^N f(n) =
    \int_{-\infty}^N \tilde{f}(t)\,dt$): `Papers.arxiv_2208_02127.ctsDiscreteIncidence`,
    `Papers.arxiv_2208_02127.sum_ctsDiscreteIncidence_eq`,
    `Papers.arxiv_2208_02127.ctsCumulativePrevalence`,
    `Papers.arxiv_2208_02127.ctsCumulativePrevalence_nat_eq`.
  - Equation `(42)` (continuous positive density $\tilde{P}(\mathbf{r}, T)$, argument $T - t$ in
    $\tilde{R}$): `Papers.arxiv_2208_02127.ctsPosCondDensity`,
    `Papers.arxiv_2208_02127.ctsPosCondDensity_eq_integral_Ici`,
    `Papers.arxiv_2208_02127.setIntegral_ctsPosCondDensity_eq_one`.
  - Equations `(43)`--`(45)` (continuous total probability mass & convolution identity
    $\tilde{Q}_P(T) = N_P + \int_{-\infty}^T (R_P(T - t) - N_P) \tilde{f}(t)\,dt =
    N_P + (\tilde{f} \mathds{1}_{(-\infty, T]} * g)(T)$) and
    `paper_timedependent_vsubmitted_arxiv.tex:426` ($\Delta t \to 0$ denominator limit):
    `Papers.arxiv_2208_02127.ctsTotalDensity`, `Papers.arxiv_2208_02127.ctsTotalMass`,
    `Papers.arxiv_2208_02127.ctsTruncIncidence`, `Papers.arxiv_2208_02127.ctsKernelDiff`,
    `Papers.arxiv_2208_02127.convolution_ctsTruncIncidence_eq`,
    `Papers.arxiv_2208_02127.ctsTotalMass_eq_add_integral`,
    `Papers.arxiv_2208_02127.ctsTotalMass_eq_add_convolution`,
    `Papers.arxiv_2208_02127.convolution_ctsTruncIncidence_eq_sub`,
    `Papers.arxiv_2208_02127.tendsto_ctsRespMass_sub_negMass_zero`.

## Formalization Notes

- See `Papers.arxiv_2208_02127.ContinuousModelComparison` for the literal compiled
  Subsection 4.1 Equation `(42)` (`paper_timedependent_vsubmitted_arxiv.tex:420`) integral
  comparison and concrete normalized continuous model witness.
-/

public section

namespace Papers.arxiv_2208_02127

open Finset MeasureTheory
open scoped Topology

section Discretization

/-- Time-discretized incidence fraction $f(n)$ obtained from a continuous incidence rate
$\tilde{f} : \mathbb{R} \to \mathbb{R}$ via $f_0 = \int_{-\infty}^0 \tilde{f}(t)\,dt$ and
$f(n) = \int_{n-1}^n \tilde{f}(t)\,dt$ for $n \ge 1$. -/
@[expose] noncomputable def ctsDiscreteIncidence (fTilde : ℝ → ℝ) : ℕ → ℝ
  | 0 => ∫ t in Set.Iic (0 : ℝ), fTilde t
  | n + 1 => ∫ t in Set.Ioc (n : ℝ) ((n + 1 : ℕ) : ℝ), fTilde t

/-- Discretized incidence at index $0$: $f_0 = \int_{-\infty}^0 \tilde{f}(t)\,dt$. -/
lemma ctsDiscreteIncidence_zero (fTilde : ℝ → ℝ) :
    ctsDiscreteIncidence fTilde 0 = ∫ t in Set.Iic (0 : ℝ), fTilde t := rfl

/-- Discretized incidence at index $0$ written over $(-\infty, 0)$. -/
lemma ctsDiscreteIncidence_zero_eq_Iio (fTilde : ℝ → ℝ) :
    ctsDiscreteIncidence fTilde 0 = ∫ t in Set.Iio (0 : ℝ), fTilde t := by
  rw [ctsDiscreteIncidence_zero, integral_Iic_eq_integral_Iio]

/-- Discretized incidence at index $n + 1$: $f(n + 1) = \int_n^{n+1} \tilde{f}(t)\,dt$. -/
lemma ctsDiscreteIncidence_succ (fTilde : ℝ → ℝ) (n : ℕ) :
    ctsDiscreteIncidence fTilde (n + 1) =
      ∫ t in Set.Ioc (n : ℝ) ((n + 1 : ℕ) : ℝ), fTilde t := rfl

/-- Discretized incidence at index $n + 1$ as an interval integral. -/
lemma ctsDiscreteIncidence_succ_eq_intervalIntegral (fTilde : ℝ → ℝ) (n : ℕ) :
    ctsDiscreteIncidence fTilde (n + 1) =
      ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), fTilde t := by
  rw [ctsDiscreteIncidence_succ,
    intervalIntegral.integral_of_le (by exact_mod_cast Nat.le_succ n)]

/-- Summing discretized incidence from $0$ to $N$ recovers the continuous cumulative integral
$\sum_{n=0}^N f(n) = \int_{-\infty}^N \tilde{f}(t)\,dt$. -/
theorem sum_ctsDiscreteIncidence_eq {fTilde : ℝ → ℝ} {N : ℕ}
    (hf : IntegrableOn fTilde (Set.Iic (N : ℝ))) :
    ∑ n ∈ range (N + 1), ctsDiscreteIncidence fTilde n =
      ∫ t in Set.Iic (N : ℝ), fTilde t := by
  induction N with
  | zero =>
    simp [ctsDiscreteIncidence_zero]
  | succ k ih =>
    have hle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
    have hfk : IntegrableOn fTilde (Set.Iic (k : ℝ)) :=
      hf.mono_set (Set.Iic_subset_Iic.mpr hle)
    have hf_ioc : IntegrableOn fTilde (Set.Ioc (k : ℝ) ((k + 1 : ℕ) : ℝ)) :=
      hf.mono_set Set.Ioc_subset_Iic_self
    rw [sum_range_succ, ih hfk, ctsDiscreteIncidence_succ, ← setIntegral_union
      (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc hfk hf_ioc,
      Set.Iic_union_Ioc_eq_Iic hle]

/-- Open-ray form $\sum_{n=0}^N f(n) = \int_{-\infty}^N \tilde{f}(t)\,dt$ of cumulative
incidence discretization. -/
theorem sum_ctsDiscreteIncidence_eq_Iio {fTilde : ℝ → ℝ} {N : ℕ}
    (hf : IntegrableOn fTilde (Set.Iic (N : ℝ))) :
    ∑ n ∈ range (N + 1), ctsDiscreteIncidence fTilde n =
      ∫ t in Set.Iio (N : ℝ), fTilde t := by
  rw [sum_ctsDiscreteIncidence_eq hf, integral_Iic_eq_integral_Iio]

end Discretization

section ContinuousDensities

/-- Continuous-time cumulative prevalence $\tilde{q}(T) = \int_{-\infty}^T \tilde{f}(t)\,dt$
up to time $T \in \mathbb{R}$. -/
@[expose] noncomputable def ctsCumulativePrevalence (fTilde : ℝ → ℝ) (T : ℝ) : ℝ :=
  ∫ t in Set.Iic T, fTilde t

/-- Definitional unfolding of `Papers.arxiv_2208_02127.ctsCumulativePrevalence`. -/
lemma ctsCumulativePrevalence_def (fTilde : ℝ → ℝ) (T : ℝ) :
    ctsCumulativePrevalence fTilde T = ∫ t in Set.Iic T, fTilde t := rfl

/-- At integer days $N \in \mathbb{N}$, $\tilde{q}(N) = \sum_{n=0}^N f(n)$. -/
theorem ctsCumulativePrevalence_nat_eq {fTilde : ℝ → ℝ} {N : ℕ}
    (hf : IntegrableOn fTilde (Set.Iic (N : ℝ))) :
    ctsCumulativePrevalence fTilde N =
      ∑ n ∈ range (N + 1), ctsDiscreteIncidence fTilde n := by
  rw [ctsCumulativePrevalence_def, sum_ctsDiscreteIncidence_eq hf]

/-- Continuous-time positive conditional density $\tilde{P}(\mathbf{r}, T)$:
$$\tilde{P}(\mathbf{r}, T) = \int_{-\infty}^T \tilde{R}(\mathbf{r}, T - t)
  \frac{\tilde{f}(t)}{\tilde{q}(T)}\,dt.$$ -/
@[expose] noncomputable def ctsPosCondDensity {E : Type*} (R : E → ℝ → ℝ) (fTilde : ℝ → ℝ)
    (r : E) (T : ℝ) : ℝ :=
  ∫ t in Set.Iic T, R r (T - t) * (fTilde t / ctsCumulativePrevalence fTilde T)

/-- Definitional unfolding of `Papers.arxiv_2208_02127.ctsPosCondDensity`. -/
lemma ctsPosCondDensity_def {E : Type*} (R : E → ℝ → ℝ) (fTilde : ℝ → ℝ)
    (r : E) (T : ℝ) :
    ctsPosCondDensity R fTilde r T =
      ∫ t in Set.Iic T, R r (T - t) * (fTilde t / ctsCumulativePrevalence fTilde T) := rfl

/-- Change-of-variables $s = T - t$ expressing $\tilde{P}(\mathbf{r}, T)$ over infection age
$s \in [0, \infty)$:
$\tilde{P}(\mathbf{r}, T) = \int_0^\infty \tilde{R}(\mathbf{r}, s)
\frac{\tilde{f}(T - s)}{\tilde{q}(T)}\,ds$. -/
theorem ctsPosCondDensity_eq_integral_Ici {E : Type*} (R : E → ℝ → ℝ) (fTilde : ℝ → ℝ)
    (r : E) (T : ℝ) :
    ctsPosCondDensity R fTilde r T =
      ∫ s in Set.Ici (0 : ℝ), R r s * (fTilde (T - s) / ctsCumulativePrevalence fTilde T) := by
  let h : ℝ → ℝ := fun t ↦ R r (T - t) * (fTilde t / ctsCumulativePrevalence fTilde T)
  rw [ctsPosCondDensity_def, ← integral_indicator measurableSet_Iic,
    ← integral_sub_left_eq_self (fun t ↦ (Set.Iic T).indicator h t) volume T]
  have hind : (fun s ↦ (Set.Iic T).indicator h (T - s)) =
      (Set.Ici (0 : ℝ)).indicator (fun s ↦ R r s * (fTilde (T - s) /
        ctsCumulativePrevalence fTilde T)) := by
    ext s
    by_cases hs : 0 ≤ s
    · have hTs : T - s ∈ Set.Iic T := sub_le_self T hs
      simp [h, hs, hTs]
    · have hTs : T - s ∉ Set.Iic T := by
        intro hmem
        exact hs ((sub_le_self_iff T).mp hmem)
      simp [h, hs, hTs]
  rw [hind, integral_indicator measurableSet_Ici]

/-- Normalization of `Papers.arxiv_2208_02127.ctsPosCondDensity`: if
$\int_\Omega \tilde{R}(r, s)\,d\rho(r) = 1$ for all infection ages $s \ge 0$ and
$\tilde{q}(T) \neq 0$, then $\int_\Omega \tilde{P}(r, T)\,d\rho(r) = 1$. -/
theorem setIntegral_ctsPosCondDensity_eq_one {E : Type*} [MeasurableSpace E]
    {ρ : Measure E} [SFinite ρ] {Ω : Set E} {R : E → ℝ → ℝ} {fTilde : ℝ → ℝ} {T : ℝ}
    (h_int : Integrable (fun p : E × ℝ ↦ R p.1 (T - p.2) *
      (fTilde p.2 / ctsCumulativePrevalence fTilde T))
      ((ρ.restrict Ω).prod (volume.restrict (Set.Iic T))))
    (hR_one : ∀ s ≥ 0, ∫ r in Ω, R r s ∂ρ = 1)
    (hq : ctsCumulativePrevalence fTilde T ≠ 0) :
    ∫ r in Ω, ctsPosCondDensity R fTilde r T ∂ρ = 1 := by
  simp only [ctsPosCondDensity_def]
  rw [integral_integral_swap h_int]
  have hinner : ∀ t ∈ Set.Iic T,
      ∫ r in Ω, R r (T - t) * (fTilde t / ctsCumulativePrevalence fTilde T) ∂ρ =
        fTilde t / ctsCumulativePrevalence fTilde T := by
    intro t ht
    rw [integral_mul_const, hR_one (T - t) (sub_nonneg.mpr ht), one_mul]
  rw [setIntegral_congr_fun measurableSet_Iic hinner, integral_div,
    ← ctsCumulativePrevalence_def, div_self hq]

/-- Continuous-time total probability density $\tilde{Q}(\mathbf{r}, T)$:
$$\tilde{Q}(\mathbf{r}, T) = \tilde{q}(T) \tilde{P}(\mathbf{r}, T) +
  (1 - \tilde{q}(T)) N(\mathbf{r}).$$ -/
@[expose] noncomputable def ctsTotalDensity {E : Type*} (N : E → ℝ) (R : E → ℝ → ℝ)
    (fTilde : ℝ → ℝ) (r : E) (T : ℝ) : ℝ :=
  ctsCumulativePrevalence fTilde T * ctsPosCondDensity R fTilde r T +
    (1 - ctsCumulativePrevalence fTilde T) * N r

/-- Definitional unfolding of `Papers.arxiv_2208_02127.ctsTotalDensity`. -/
lemma ctsTotalDensity_def {E : Type*} (N : E → ℝ) (R : E → ℝ → ℝ) (fTilde : ℝ → ℝ)
    (r : E) (T : ℝ) :
    ctsTotalDensity N R fTilde r T =
      ctsCumulativePrevalence fTilde T * ctsPosCondDensity R fTilde r T +
        (1 - ctsCumulativePrevalence fTilde T) * N r := rfl

/-- Pointwise change-of-variables formula for $\tilde{Q}(\mathbf{r}, T)$ when
$\tilde{q}(T) \neq 0$:
$$\tilde{Q}(\mathbf{r}, T) = N(\mathbf{r}) +
  \int_{-\infty}^T (\tilde{R}(\mathbf{r}, T - t) - N(\mathbf{r})) \tilde{f}(t)\,dt.$$ -/
theorem ctsTotalDensity_eq_add_integral {E : Type*} (N : E → ℝ) (R : E → ℝ → ℝ)
    (fTilde : ℝ → ℝ) (r : E) (T : ℝ)
    (hf : IntegrableOn fTilde (Set.Iic T))
    (hRf : IntegrableOn (fun t ↦ R r (T - t) * fTilde t) (Set.Iic T))
    (hq : ctsCumulativePrevalence fTilde T ≠ 0) :
    ctsTotalDensity N R fTilde r T =
      N r + ∫ t in Set.Iic T, (R r (T - t) - N r) * fTilde t := by
  rw [ctsTotalDensity_def, ctsPosCondDensity_def, ← integral_const_mul]
  have hmul : (fun t ↦ ctsCumulativePrevalence fTilde T *
      (R r (T - t) * (fTilde t / ctsCumulativePrevalence fTilde T))) =
      fun t ↦ R r (T - t) * fTilde t := by
    ext t
    field_simp
  rw [hmul]
  have hsub : ∫ t in Set.Iic T, (R r (T - t) - N r) * fTilde t =
      (∫ t in Set.Iic T, R r (T - t) * fTilde t) -
        N r * ctsCumulativePrevalence fTilde T := by
    have hfun : (fun t ↦ (R r (T - t) - N r) * fTilde t) =
        fun t ↦ R r (T - t) * fTilde t - N r * fTilde t := by
      ext t; ring
    rw [hfun, integral_sub hRf (hf.const_mul (N r)), integral_const_mul,
      ← ctsCumulativePrevalence_def fTilde T]
  rw [hsub]
  ring

/-- Continuous total probability mass
$\tilde{Q}_P(T) = \int_{D_P} \tilde{Q}(\mathbf{r}, T)\,d\rho(\mathbf{r})$ inside measurable
region $D_P$. -/
@[expose] noncomputable def ctsTotalMass {E : Type*} [MeasurableSpace E] (ρ : Measure E)
    (DP : Set E) (N : E → ℝ) (R : E → ℝ → ℝ) (fTilde : ℝ → ℝ) (T : ℝ) : ℝ :=
  ∫ r in DP, ctsTotalDensity N R fTilde r T ∂ρ

/-- Definitional unfolding of `Papers.arxiv_2208_02127.ctsTotalMass`. -/
lemma ctsTotalMass_def {E : Type*} [MeasurableSpace E] (ρ : Measure E) (DP : Set E)
    (N : E → ℝ) (R : E → ℝ → ℝ) (fTilde : ℝ → ℝ) (T : ℝ) :
    ctsTotalMass ρ DP N R fTilde T = ∫ r in DP, ctsTotalDensity N R fTilde r T ∂ρ := rfl

/-- Left-truncated incidence function $(\tilde{f} \mathds{1}_{(-\infty, T]})(t)$. -/
@[expose] noncomputable def ctsTruncIncidence (fTilde : ℝ → ℝ) (T t : ℝ) : ℝ :=
  if t ≤ T then fTilde t else 0

/-- Definitional unfolding of `Papers.arxiv_2208_02127.ctsTruncIncidence`. -/
lemma ctsTruncIncidence_def (fTilde : ℝ → ℝ) (T t : ℝ) :
    ctsTruncIncidence fTilde T t = if t ≤ T then fTilde t else 0 := rfl

/-- Centered response kernel $g(t) = R_P(t) - N_P$. -/
@[expose] def ctsKernelDiff (R_P : ℝ → ℝ) (N_P t : ℝ) : ℝ :=
  R_P t - N_P

/-- Definitional unfolding of `Papers.arxiv_2208_02127.ctsKernelDiff`. -/
lemma ctsKernelDiff_def (R_P : ℝ → ℝ) (N_P t : ℝ) :
    ctsKernelDiff R_P N_P t = R_P t - N_P := rfl

/-- Continuous convolution identity:
$(\tilde{f} \mathds{1}_{(-\infty, T]} * g)(T) =
\int_{-\infty}^T (R_P(T - t) - N_P) \tilde{f}(t)\,dt$. -/
theorem convolution_ctsTruncIncidence_eq (fTilde R_P : ℝ → ℝ) (N_P T : ℝ) :
    (MeasureTheory.convolution (ctsTruncIncidence fTilde T) (ctsKernelDiff R_P N_P)
      (ContinuousLinearMap.mul ℝ ℝ) volume) T =
      ∫ t in Set.Iic T, (R_P (T - t) - N_P) * fTilde t := by
  rw [convolution_def, ← integral_indicator measurableSet_Iic]
  congr 1 with t
  by_cases ht : t ≤ T
  · simp [ctsTruncIncidence_def, ctsKernelDiff_def, ht, mul_comm]
  · simp [ctsTruncIncidence_def, ht]

/-- Integral representation of $\tilde{Q}_P(T)$ over measurable region $D_P$:
$$\tilde{Q}_P(T) = N_P + \int_{-\infty}^T (R_P(T - t) - N_P) \tilde{f}(t)\,dt,$$
where $N_P = \int_{D_P} N(\mathbf{r})\,d\rho(\mathbf{r})$ and
$R_P(s) = \int_{D_P} \tilde{R}(\mathbf{r}, s)\,d\rho(\mathbf{r})$. -/
theorem ctsTotalMass_eq_add_integral {E : Type*} [MeasurableSpace E]
    {ρ : Measure E} [SFinite ρ] {DP : Set E} (hDP : MeasurableSet DP)
    {N : E → ℝ} {R : E → ℝ → ℝ} {fTilde : ℝ → ℝ} {T : ℝ}
    (hN_int : IntegrableOn N DP ρ)
    (hR_int : ∀ s ≥ 0, IntegrableOn (fun r ↦ R r s) DP ρ)
    (h_int : Integrable (fun p : E × ℝ ↦ (R p.1 (T - p.2) - N p.1) * fTilde p.2)
      ((ρ.restrict DP).prod (volume.restrict (Set.Iic T))))
    (hf : IntegrableOn fTilde (Set.Iic T))
    (hq : ctsCumulativePrevalence fTilde T ≠ 0) :
    ctsTotalMass ρ DP N R fTilde T =
      (∫ r in DP, N r ∂ρ) +
        ∫ t in Set.Iic T, ((∫ r in DP, R r (T - t) ∂ρ) - ∫ r in DP, N r ∂ρ) * fTilde t := by
  have hRf_ae : ∀ᵐ r ∂(ρ.restrict DP),
      IntegrableOn (fun t ↦ R r (T - t) * fTilde t) (Set.Iic T) := by
    filter_upwards [h_int.prod_right_ae] with r h_diff
    have hsum : (fun t ↦ R r (T - t) * fTilde t) =
        fun t ↦ (R r (T - t) - N r) * fTilde t + N r * fTilde t := by
      ext t
      ring
    rw [hsum]
    exact h_diff.add (hf.const_mul (N r))
  have hcongr_ae : ∀ᵐ r ∂ρ, r ∈ DP →
      ctsTotalDensity N R fTilde r T =
        N r + ∫ t in Set.Iic T, (R r (T - t) - N r) * fTilde t := by
    filter_upwards [(ae_restrict_iff' hDP).mp hRf_ae] with r hRf hr
    exact ctsTotalDensity_eq_add_integral N R fTilde r T hf (hRf hr) hq
  have hfub_int : Integrable (fun r ↦ ∫ t in Set.Iic T, (R r (T - t) - N r) * fTilde t)
      (ρ.restrict DP) := h_int.integral_prod_left
  rw [ctsTotalMass_def, setIntegral_congr_ae hDP hcongr_ae, integral_add hN_int hfub_int,
    integral_integral_swap h_int]
  congr 1
  refine setIntegral_congr_fun measurableSet_Iic fun t ht ↦ ?_
  rw [integral_mul_const, integral_sub (hR_int (T - t) (sub_nonneg.mpr ht)) hN_int]

/-- Convolution representation of $\tilde{Q}_P(T)$ over measurable region $D_P$:
$$\tilde{Q}_P(T) = N_P + (\tilde{f} \mathds{1}_{(-\infty, T]} * g)(T),$$
where $N_P = \int_{D_P} N(\mathbf{r})\,d\rho(\mathbf{r})$ and
$g(s) = (\int_{D_P} \tilde{R}(\mathbf{r}, s)\,d\rho(\mathbf{r})) - N_P$. -/
theorem ctsTotalMass_eq_add_convolution {E : Type*} [MeasurableSpace E]
    {ρ : Measure E} [SFinite ρ] {DP : Set E} (hDP : MeasurableSet DP)
    {N : E → ℝ} {R : E → ℝ → ℝ} {fTilde : ℝ → ℝ} {T : ℝ}
    (hN_int : IntegrableOn N DP ρ)
    (hR_int : ∀ s ≥ 0, IntegrableOn (fun r ↦ R r s) DP ρ)
    (h_int : Integrable (fun p : E × ℝ ↦ (R p.1 (T - p.2) - N p.1) * fTilde p.2)
      ((ρ.restrict DP).prod (volume.restrict (Set.Iic T))))
    (hf : IntegrableOn fTilde (Set.Iic T))
    (hq : ctsCumulativePrevalence fTilde T ≠ 0) :
    let N_P := ∫ r in DP, N r ∂ρ
    let R_P := fun s ↦ ∫ r in DP, R r s ∂ρ
    ctsTotalMass ρ DP N R fTilde T = N_P +
      (MeasureTheory.convolution (ctsTruncIncidence fTilde T) (ctsKernelDiff R_P N_P)
        (ContinuousLinearMap.mul ℝ ℝ) volume) T := by
  dsimp only
  rw [ctsTotalMass_eq_add_integral hDP hN_int hR_int h_int hf hq,
    convolution_ctsTruncIncidence_eq]

/-- Deconvolution identity $(\tilde{f} \mathds{1}_{(-\infty, T]} * g)(T) = \tilde{Q}_P(T) - N_P$. -/
theorem convolution_ctsTruncIncidence_eq_sub {E : Type*} [MeasurableSpace E]
    {ρ : Measure E} [SFinite ρ] {DP : Set E} (hDP : MeasurableSet DP)
    {N : E → ℝ} {R : E → ℝ → ℝ} {fTilde : ℝ → ℝ} {T : ℝ}
    (hN_int : IntegrableOn N DP ρ)
    (hR_int : ∀ s ≥ 0, IntegrableOn (fun r ↦ R r s) DP ρ)
    (h_int : Integrable (fun p : E × ℝ ↦ (R p.1 (T - p.2) - N p.1) * fTilde p.2)
      ((ρ.restrict DP).prod (volume.restrict (Set.Iic T))))
    (hf : IntegrableOn fTilde (Set.Iic T))
    (hq : ctsCumulativePrevalence fTilde T ≠ 0) :
    let N_P := ∫ r in DP, N r ∂ρ
    let R_P := fun s ↦ ∫ r in DP, R r s ∂ρ
    (MeasureTheory.convolution (ctsTruncIncidence fTilde T) (ctsKernelDiff R_P N_P)
        (ContinuousLinearMap.mul ℝ ℝ) volume) T =
      ctsTotalMass ρ DP N R fTilde T - N_P := by
  dsimp only
  rw [ctsTotalMass_eq_add_convolution hDP hN_int hR_int h_int hf hq, add_sub_cancel_left]

/-- Remark in Subsection 4.1 (`paper_timedependent_vsubmitted_arxiv.tex:426`): if
$\tilde{R}(\mathbf{r}, 0) = N(\mathbf{r})$ for $\rho|_{D_P}$-a.e. $\mathbf{r}$ and
$\Delta t \mapsto \int_{D_P} \tilde{R}(\mathbf{r}, \Delta t)\,d\rho(\mathbf{r})$ is continuous
at $0$, then the discrete-scheme denominator $R_P(\Delta t) - N_P$ tends to $0$ as
$\Delta t \to 0$. -/
lemma tendsto_ctsRespMass_sub_negMass_zero {E : Type*} [MeasurableSpace E]
    {ρ : Measure E} {DP : Set E} {N : E → ℝ} {R : E → ℝ → ℝ}
    (hR0 : ∀ᵐ r ∂(ρ.restrict DP), R r 0 = N r)
    (hcont : ContinuousAt (fun Δt ↦ ∫ r in DP, R r Δt ∂ρ) 0) :
    Filter.Tendsto (fun Δt ↦ (∫ r in DP, R r Δt ∂ρ) - ∫ r in DP, N r ∂ρ) (𝓝 0) (𝓝 0) := by
  have h_eq : (∫ r in DP, R r 0 ∂ρ) = ∫ r in DP, N r ∂ρ := integral_congr_ae hR0
  have hsub : Filter.Tendsto (fun Δt ↦ (∫ r in DP, R r Δt ∂ρ) - ∫ r in DP, N r ∂ρ)
      (𝓝 0) (𝓝 ((∫ r in DP, R r 0 ∂ρ) - ∫ r in DP, N r ∂ρ)) :=
    hcont.tendsto.sub tendsto_const_nhds
  simpa [h_eq] using hsub

end ContinuousDensities

end Papers.arxiv_2208_02127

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

public import PaperLib.Optimization.GlobalOptimization.SpatialBranchAndBound.Hyperrectangle
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.WithDensity
public import TauCeti.Probability.Density

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Time-Dependent Serology Probability Models

Formalizes Section 2 and Subsection 2.1 of Prajakta Bedekar, Anthony J. Kearsley, and
Paul N. Patrone, *Prevalence Estimation and Optimal Classification Methods to Account for Time
Dependence in Antibody Levels* (`arXiv:2208.02127v1`).

## Main declarations

- `Papers.arxiv_2208_02127.rectilinearDomain`,
  `Papers.arxiv_2208_02127.rectilinearHyperrectangle`,
  `Papers.arxiv_2208_02127.toSet_rectilinearHyperrectangle`: rectilinear instrument measurement
  domain $\Omega = [l_1, u_1] \times \cdots \times [l_n, u_n] \subset \mathbb{R}^n$ and its
  canonical `Optimization.Hyperrectangle` witness.
- `Papers.arxiv_2208_02127.cumulativePrevalence`: cumulative prevalence
  $q(T) = \sum_{t=0}^T f(t)$ on day $T$.
- `Papers.arxiv_2208_02127.posCondDensity`: conditional positive density
  $P(\mathbf{r}, T) = \sum_{t=0}^T R(\mathbf{r}, t) \frac{f(T - t)}{q(T)}$.
- `Papers.arxiv_2208_02127.totalDensity`,
  `Papers.arxiv_2208_02127.totalDensity_eq_add_sum`: total population density
  $Q(\mathbf{r}, T) = q(T) P(\mathbf{r}, T) + (1 - q(T)) N(\mathbf{r})$ and its change-of-variables
  expansion $N(\mathbf{r}) + \sum_{t=0}^{T-1} f(t) (R(\mathbf{r}, T - t) - N(\mathbf{r}))$.
- `Papers.arxiv_2208_02127.domainDensityMeasure`, `Papers.arxiv_2208_02127.negProbMeasure`,
  `Papers.arxiv_2208_02127.posProbMeasure`, `Papers.arxiv_2208_02127.totalProbMeasure`:
  Borel probability measures associated with $N$, $P(\cdot, T)$, and $Q(\cdot, T)$ on $\Omega$,
  together with normalization and nonnegativity theorems.

## Source correspondence

- Section 2: `rectilinearDomain`, `rectilinearHyperrectangle`,
  `toSet_rectilinearHyperrectangle`, `mem_rectilinearDomain`, `measurableSet_rectilinearDomain`,
  `isCompact_rectilinearDomain`, `nonempty_rectilinearDomain_iff`.
- Subsection 2.1:
  - Cumulative prevalence $q(T)$: `cumulativePrevalence`, `cumulativePrevalence_zero`,
    `cumulativePrevalence_succ`, `cumulativePrevalence_nonneg`, `monotoneOn_cumulativePrevalence`.
  - Equations `(1)`--`(3)`: `posCondDensity`,
    `cumulativePrevalence_mul_posCondDensity`, `posCondDensity_nonneg`,
    `setIntegral_posCondDensity_eq_one`.
  - Equations `(4)`--`(6)`: `totalDensity`, `totalDensity_eq_add_sum`,
    `totalDensity_nonneg`, `setIntegral_totalDensity_eq_one`.
  - Borel probability measures (Subsection 2.3, Equations `(19)`--`(20)`): `domainDensityMeasure`,
    `negProbMeasure`, `posProbMeasure`, `totalProbMeasure`, and `IsProbabilityMeasure` instances.
-/

public section

namespace Papers.arxiv_2208_02127

open Finset MeasureTheory PaperLib
open scoped ENNReal

section RectilinearDomain

/-- Rectilinear instrument measurement domain
$\Omega = [l_1, u_1] \times \cdots \times [l_n, u_n] \subset \mathbb{R}^n$ determined by
lower and upper limits of detection `l i` and `u i` across `n` antibody targets. -/
@[expose] def rectilinearDomain {n : ℕ} (l u : Fin n → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {r | ∀ i, r i ∈ Set.Icc (l i) (u i)}

/-- Definitional unfolding of `Papers.arxiv_2208_02127.rectilinearDomain`. -/
lemma rectilinearDomain_def {n : ℕ} (l u : Fin n → ℝ) :
    rectilinearDomain l u = {r | ∀ i, r i ∈ Set.Icc (l i) (u i)} := rfl

/-- Membership characterization of `Papers.arxiv_2208_02127.rectilinearDomain`. -/
@[simp, grind =]
lemma mem_rectilinearDomain {n : ℕ} {l u : Fin n → ℝ} {r : EuclideanSpace ℝ (Fin n)} :
    r ∈ rectilinearDomain l u ↔ ∀ i, r i ∈ Set.Icc (l i) (u i) := Iff.rfl

/-- Canonical `Optimization.Hyperrectangle` witness corresponding to `rectilinearDomain l u`
when `l i ≤ u i` for all `i`. -/
@[expose] noncomputable def rectilinearHyperrectangle {n : ℕ} (l u : Fin n → ℝ)
    (hlu : ∀ i, l i ≤ u i) : Optimization.Hyperrectangle n :=
  ⟨WithLp.toLp 2 l, WithLp.toLp 2 u, hlu⟩

/-- Definitional unfolding of `Papers.arxiv_2208_02127.rectilinearHyperrectangle`. -/
lemma rectilinearHyperrectangle_def {n : ℕ} (l u : Fin n → ℝ) (hlu : ∀ i, l i ≤ u i) :
    rectilinearHyperrectangle l u hlu = ⟨WithLp.toLp 2 l, WithLp.toLp 2 u, hlu⟩ := rfl

/-- The carrier set of `Papers.arxiv_2208_02127.rectilinearHyperrectangle` coincides with
`Papers.arxiv_2208_02127.rectilinearDomain`. -/
theorem toSet_rectilinearHyperrectangle {n : ℕ} {l u : Fin n → ℝ} (hlu : ∀ i, l i ≤ u i) :
    (rectilinearHyperrectangle l u hlu).toSet = rectilinearDomain l u := by
  ext r
  simp [Optimization.Hyperrectangle.mem_toSet_iff, rectilinearHyperrectangle_def]

/-- A rectilinear measurement domain is nonempty if and only if `l i ≤ u i` for all `i`. -/
lemma nonempty_rectilinearDomain_iff {n : ℕ} {l u : Fin n → ℝ} :
    (rectilinearDomain l u).Nonempty ↔ ∀ i, l i ≤ u i :=
  ⟨fun ⟨_, hr⟩ i ↦ (hr i).1.trans (hr i).2,
    fun hlu ↦ ⟨WithLp.toLp 2 l, fun i ↦ ⟨le_rfl, hlu i⟩⟩⟩

private lemma rectilinearDomain_eq_empty_of_not_le {n : ℕ} {l u : Fin n → ℝ}
    (h : ¬ ∀ i, l i ≤ u i) : rectilinearDomain l u = ∅ :=
  Set.not_nonempty_iff_eq_empty.mp (mt nonempty_rectilinearDomain_iff.mp h)

/-- Every rectilinear measurement domain is Borel measurable. -/
lemma measurableSet_rectilinearDomain {n : ℕ} (l u : Fin n → ℝ) :
    MeasurableSet (rectilinearDomain l u) := by
  by_cases hlu : ∀ i, l i ≤ u i
  · exact toSet_rectilinearHyperrectangle hlu ▸
      (rectilinearHyperrectangle l u hlu).isClosed_toSet.measurableSet
  · exact (rectilinearDomain_eq_empty_of_not_le hlu).symm ▸ MeasurableSet.empty

/-- Every rectilinear measurement domain is compact in $\mathbb{R}^n$. -/
lemma isCompact_rectilinearDomain {n : ℕ} (l u : Fin n → ℝ) :
    IsCompact (rectilinearDomain l u) := by
  by_cases hlu : ∀ i, l i ≤ u i
  · exact toSet_rectilinearHyperrectangle hlu ▸
      (rectilinearHyperrectangle l u hlu).isCompact_toSet
  · exact (rectilinearDomain_eq_empty_of_not_le hlu).symm ▸ isCompact_empty

end RectilinearDomain

section Densities

/-- Cumulative prevalence $q(T) = \sum_{t=0}^T f(t)$ on day $T \in \mathbb{N}$, where
$f(t)$ denotes the fraction of the population infected on day $t$. -/
@[expose] def cumulativePrevalence (f : ℕ → ℝ) (T : ℕ) : ℝ :=
  ∑ t ∈ range (T + 1), f t

/-- Definitional unfolding of `Papers.arxiv_2208_02127.cumulativePrevalence`. -/
lemma cumulativePrevalence_def (f : ℕ → ℝ) (T : ℕ) :
    cumulativePrevalence f T = ∑ t ∈ range (T + 1), f t := rfl

/-- At day $T = 0$, the cumulative prevalence equals $f(0)$. -/
@[simp]
lemma cumulativePrevalence_zero (f : ℕ → ℝ) : cumulativePrevalence f 0 = f 0 := by
  simp [cumulativePrevalence_def]

/-- Day-to-day recurrence $q(T + 1) = q(T) + f(T + 1)$ for cumulative prevalence. -/
lemma cumulativePrevalence_succ (f : ℕ → ℝ) (T : ℕ) :
    cumulativePrevalence f (T + 1) = cumulativePrevalence f T + f (T + 1) := by
  simp [cumulativePrevalence_def, sum_range_succ]

/-- Cumulative prevalence is nonnegative when daily incidence fractions are nonnegative. -/
lemma cumulativePrevalence_nonneg {f : ℕ → ℝ} {T : ℕ} (hf : ∀ t ≤ T, 0 ≤ f t) :
    0 ≤ cumulativePrevalence f T :=
  sum_nonneg fun t ht ↦ hf t (Nat.lt_succ_iff.mp (mem_range.mp ht))

/-- Cumulative prevalence is monotone nondecreasing on any horizon where incidence is
nonnegative. -/
lemma monotoneOn_cumulativePrevalence {f : ℕ → ℝ} {N : ℕ} (hf : ∀ t ≤ N, 0 ≤ f t) :
    MonotoneOn (cumulativePrevalence f) (Set.Iic N) := by
  intro a _ b hb hab
  simp only [cumulativePrevalence_def]
  exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.add_le_add_right hab 1))
    fun t ht _ ↦ hf t ((Nat.lt_succ_iff.mp (mem_range.mp ht)).trans hb)

/-- If cumulative prevalence vanishes at day $T$ under nonnegative incidence, every daily
incidence up to day $T$ vanishes. -/
lemma eq_zero_of_cumulativePrevalence_eq_zero {f : ℕ → ℝ} {T : ℕ}
    (hf : ∀ t ≤ T, 0 ≤ f t) (hq : cumulativePrevalence f T = 0) {t : ℕ} (ht : t ≤ T) :
    f t = 0 := by
  rw [cumulativePrevalence_def, sum_eq_zero_iff_of_nonneg
    (fun s hs ↦ hf s (Nat.lt_succ_iff.mp (mem_range.mp hs)))] at hq
  exact hq t (mem_range.mpr (Nat.lt_succ_of_le ht))

/-- Conditional probability density $P(\mathbf{r}, T)$ of measurement $\mathbf{r}$ on day $T$
given a positive sample, defined by
$P(\mathbf{r}, T) = \sum_{t=0}^T R(\mathbf{r}, t) \frac{f(T - t)}{q(T)}$. -/
@[expose] noncomputable def posCondDensity {E : Type*} (R : E → ℕ → ℝ) (f : ℕ → ℝ)
    (r : E) (T : ℕ) : ℝ :=
  ∑ t ∈ range (T + 1), R r t * (f (T - t) / cumulativePrevalence f T)

/-- Definitional unfolding of `Papers.arxiv_2208_02127.posCondDensity`. -/
lemma posCondDensity_def {E : Type*} (R : E → ℕ → ℝ) (f : ℕ → ℝ) (r : E) (T : ℕ) :
    posCondDensity R f r T =
      ∑ t ∈ range (T + 1), R r t * (f (T - t) / cumulativePrevalence f T) := rfl

/-- At day $T = 0$, if $f(0) \neq 0$, then $P(\mathbf{r}, 0) = R(\mathbf{r}, 0)$. -/
lemma posCondDensity_zero {E : Type*} (R : E → ℕ → ℝ) {f : ℕ → ℝ} (r : E) (hf0 : f 0 ≠ 0) :
    posCondDensity R f r 0 = R r 0 := by
  simp [posCondDensity_def, div_self hf0]

/-- Nonnegativity of $P(\mathbf{r}, T)$ when $R(\mathbf{r}, t) \ge 0$ and $f(t) \ge 0$. -/
lemma posCondDensity_nonneg {E : Type*} {R : E → ℕ → ℝ} {f : ℕ → ℝ} {r : E} {T : ℕ}
    (hR : ∀ t ≤ T, 0 ≤ R r t) (hf : ∀ t ≤ T, 0 ≤ f t) :
    0 ≤ posCondDensity R f r T := by
  rw [posCondDensity_def]
  refine sum_nonneg fun t ht ↦ ?_
  have htT : t ≤ T := Nat.lt_succ_iff.mp (mem_range.mp ht)
  exact mul_nonneg (hR t htT) (div_nonneg (hf (T - t) (Nat.sub_le T t))
    (cumulativePrevalence_nonneg hf))

/-- Product identity $q(T) P(\mathbf{r}, T) = \sum_{t=0}^T f(t) R(\mathbf{r}, T - t)$
whenever $q(T) \neq 0$. -/
theorem cumulativePrevalence_mul_posCondDensity' {E : Type*} (R : E → ℕ → ℝ) {f : ℕ → ℝ}
    (r : E) {T : ℕ} (hq : cumulativePrevalence f T ≠ 0) :
    cumulativePrevalence f T * posCondDensity R f r T =
      ∑ t ∈ range (T + 1), f t * R r (T - t) := by
  rw [posCondDensity_def, mul_sum]
  have hsum : ∑ t ∈ range (T + 1), cumulativePrevalence f T *
      (R r t * (f (T - t) / cumulativePrevalence f T)) =
      ∑ t ∈ range (T + 1), R r t * f (T - t) :=
    sum_congr rfl fun t _ ↦ by field_simp
  rw [hsum, ← sum_range_reflect (fun t ↦ f t * R r (T - t)) (T + 1)]
  refine sum_congr rfl fun t ht ↦ ?_
  have htT : t ≤ T := Nat.lt_succ_iff.mp (mem_range.mp ht)
  have hidx : T + 1 - 1 - t = T - t := by omega
  rw [hidx, Nat.sub_sub_self htT, mul_comm]

/-- Unconditional product identity $q(T) P(\mathbf{r}, T) = \sum_{t=0}^T f(t) R(\mathbf{r}, T - t)$
whenever $f(t) \ge 0$ for all $t \le T$ (including at $q(T) = 0$). -/
theorem cumulativePrevalence_mul_posCondDensity {E : Type*} (R : E → ℕ → ℝ) {f : ℕ → ℝ}
    (r : E) {T : ℕ} (hf : ∀ t ≤ T, 0 ≤ f t) :
    cumulativePrevalence f T * posCondDensity R f r T =
      ∑ t ∈ range (T + 1), f t * R r (T - t) := by
  rcases eq_or_ne (cumulativePrevalence f T) 0 with hq | hq
  · rw [posCondDensity_def, mul_sum, hq]
    simp only [zero_mul, sum_const_zero]
    exact (sum_eq_zero fun t ht ↦ by
      rw [eq_zero_of_cumulativePrevalence_eq_zero hf hq (Nat.lt_succ_iff.mp (mem_range.mp ht)),
        zero_mul]).symm
  · exact cumulativePrevalence_mul_posCondDensity' R r hq

/-- Total probability density $Q(\mathbf{r}, T) = q(T) P(\mathbf{r}, T) + (1 - q(T)) N(\mathbf{r})$
that a sample collected on day $T$ yields antibody measurement $\mathbf{r}$. -/
@[expose] noncomputable def totalDensity {E : Type*} (N : E → ℝ) (R : E → ℕ → ℝ) (f : ℕ → ℝ)
    (r : E) (T : ℕ) : ℝ :=
  cumulativePrevalence f T * posCondDensity R f r T +
    (1 - cumulativePrevalence f T) * N r

/-- Definitional unfolding of `Papers.arxiv_2208_02127.totalDensity`. -/
lemma totalDensity_def {E : Type*} (N : E → ℝ) (R : E → ℕ → ℝ) (f : ℕ → ℝ) (r : E) (T : ℕ) :
    totalDensity N R f r T = cumulativePrevalence f T * posCondDensity R f r T +
      (1 - cumulativePrevalence f T) * N r := rfl

private lemma totalDensity_algebraic_aux {E : Type*} {N : E → ℝ} {R : E → ℕ → ℝ} {f : ℕ → ℝ}
    {r : E} {T : ℕ} (hR0 : R r 0 = N r)
    (hmul : cumulativePrevalence f T * posCondDensity R f r T =
      ∑ t ∈ range (T + 1), f t * R r (T - t)) :
    totalDensity N R f r T = N r + ∑ t ∈ range T, f t * (R r (T - t) - N r) := by
  rw [totalDensity_def, hmul, sum_range_succ, Nat.sub_self, hR0, cumulativePrevalence_def,
    sum_range_succ]
  simp only [mul_sub, sum_sub_distrib, ← sum_mul]
  ring

/-- Change-of-variables expansion of the total density: assuming $R(\mathbf{r}, 0) = N(\mathbf{r})$
and $f(t) \ge 0$ for $t \le T$,
$Q(\mathbf{r}, T) = N(\mathbf{r}) +
\sum_{t=0}^{T-1} f(t) (R(\mathbf{r}, T - t) - N(\mathbf{r}))$. -/
theorem totalDensity_eq_add_sum {E : Type*} {N : E → ℝ} {R : E → ℕ → ℝ} {f : ℕ → ℝ}
    {r : E} {T : ℕ} (hR0 : R r 0 = N r) (hf : ∀ t ≤ T, 0 ≤ f t) :
    totalDensity N R f r T = N r + ∑ t ∈ range T, f t * (R r (T - t) - N r) :=
  totalDensity_algebraic_aux hR0 (cumulativePrevalence_mul_posCondDensity R r hf)

/-- Change-of-variables expansion of $Q(\mathbf{r}, T)$ when $q(T) \neq 0$. -/
theorem totalDensity_eq_add_sum' {E : Type*} {N : E → ℝ} {R : E → ℕ → ℝ} {f : ℕ → ℝ}
    {r : E} {T : ℕ} (hR0 : R r 0 = N r) (hq : cumulativePrevalence f T ≠ 0) :
    totalDensity N R f r T = N r + ∑ t ∈ range T, f t * (R r (T - t) - N r) :=
  totalDensity_algebraic_aux hR0 (cumulativePrevalence_mul_posCondDensity' R r hq)

/-- At day $T = 0$, if $R(\mathbf{r}, 0) = N(\mathbf{r})$ and $f(0) \ge 0$, then
$Q(\mathbf{r}, 0) = N(\mathbf{r})$. -/
@[simp]
lemma totalDensity_zero {E : Type*} {N : E → ℝ} {R : E → ℕ → ℝ} {f : ℕ → ℝ} {r : E}
    (hR0 : R r 0 = N r) (hf0 : 0 ≤ f 0) : totalDensity N R f r 0 = N r := by
  rw [totalDensity_eq_add_sum hR0 (fun t ht ↦ Nat.le_zero.mp ht ▸ hf0), range_zero, sum_empty,
    add_zero]

/-- Nonnegativity of $Q(\mathbf{r}, T)$ when $N(\mathbf{r}) \ge 0$, $R(\mathbf{r}, t) \ge 0$,
$f(t) \ge 0$, and $q(T) \le 1$. -/
lemma totalDensity_nonneg {E : Type*} {N : E → ℝ} {R : E → ℕ → ℝ} {f : ℕ → ℝ} {r : E} {T : ℕ}
    (hN : 0 ≤ N r) (hR : ∀ t ≤ T, 0 ≤ R r t) (hf : ∀ t ≤ T, 0 ≤ f t)
    (hq : cumulativePrevalence f T ≤ 1) :
    0 ≤ totalDensity N R f r T := by
  rw [totalDensity_def]
  exact add_nonneg
    (mul_nonneg (cumulativePrevalence_nonneg hf) (posCondDensity_nonneg hR hf))
    (mul_nonneg (sub_nonneg.mpr hq) hN)

end Densities

section ProbabilityMeasures

variable {E : Type*} [MeasurableSpace E]

/-- Measurability of $r \mapsto P(r, T)$ from measurability of $r \mapsto R(r, t)$ for
$t \le T$. -/
lemma measurable_posCondDensity {R : E → ℕ → ℝ} (f : ℕ → ℝ) {T : ℕ}
    (hR : ∀ t ≤ T, Measurable (fun r ↦ R r t)) :
    Measurable (fun r ↦ posCondDensity R f r T) := by
  simp only [posCondDensity_def]
  exact Finset.measurable_fun_sum (range (T + 1)) fun t ht ↦
    (hR t (Nat.lt_succ_iff.mp (mem_range.mp ht))).mul_const _

/-- Measurability of $r \mapsto Q(r, T)$ from measurability of $N$ and $r \mapsto R(r, t)$ for
$t \le T$. -/
lemma measurable_totalDensity {N : E → ℝ} {R : E → ℕ → ℝ} (f : ℕ → ℝ) {T : ℕ}
    (hN : Measurable N) (hR : ∀ t ≤ T, Measurable (fun r ↦ R r t)) :
    Measurable (fun r ↦ totalDensity N R f r T) := by
  simp only [totalDensity_def]
  exact (measurable_const.mul (measurable_posCondDensity f hR)).add (measurable_const.mul hN)

/-- Integrability of $r \mapsto P(r, T)$ over $\Omega$ when each $r \mapsto R(r, t)$ ($t \le T$)
is integrable over $\Omega$. -/
theorem integrableOn_posCondDensity {ρ : Measure E} {Ω : Set E} {R : E → ℕ → ℝ}
    (f : ℕ → ℝ) {T : ℕ} (hR : ∀ t ≤ T, IntegrableOn (fun r ↦ R r t) Ω ρ) :
    IntegrableOn (fun r ↦ posCondDensity R f r T) Ω ρ := by
  simp only [posCondDensity_def]
  exact integrable_finsetSum (range (T + 1)) fun t ht ↦
    (hR t (Nat.lt_succ_iff.mp (mem_range.mp ht))).mul_const _

/-- Normalization of $P(\cdot, T)$: if $\int_\Omega R(r, t)\,d\rho(r) = 1$ for every $t \le T$
and $q(T) \neq 0$, then $\int_\Omega P(r, T)\,d\rho(r) = 1$. -/
theorem setIntegral_posCondDensity_eq_one {ρ : Measure E} {Ω : Set E} {R : E → ℕ → ℝ}
    {f : ℕ → ℝ} {T : ℕ} (hR_int : ∀ t ≤ T, IntegrableOn (fun r ↦ R r t) Ω ρ)
    (hR_one : ∀ t ≤ T, ∫ r in Ω, R r t ∂ρ = 1) (hq : cumulativePrevalence f T ≠ 0) :
    ∫ r in Ω, posCondDensity R f r T ∂ρ = 1 := by
  simp only [posCondDensity_def]
  rw [integral_finsetSum (range (T + 1)) fun t ht ↦
    (hR_int t (Nat.lt_succ_iff.mp (mem_range.mp ht))).mul_const _]
  have h1 : ∑ t ∈ range (T + 1), ∫ r in Ω, R r t * (f (T - t) / cumulativePrevalence f T) ∂ρ =
      ∑ t ∈ range (T + 1), f (T - t) / cumulativePrevalence f T :=
    sum_congr rfl fun t ht ↦ by
      rw [integral_mul_const, hR_one t (Nat.lt_succ_iff.mp (mem_range.mp ht)), one_mul]
  have h2 : ∑ t ∈ range (T + 1), f (T - t) / cumulativePrevalence f T =
      ∑ t ∈ range (T + 1), f t / cumulativePrevalence f T := by
    rw [← sum_range_reflect (fun t ↦ f t / cumulativePrevalence f T) (T + 1)]
    refine sum_congr rfl fun t ht ↦ ?_
    have htT : t ≤ T := Nat.lt_succ_iff.mp (mem_range.mp ht)
    have hidx : T + 1 - 1 - t = T - t := by omega
    rw [hidx]
  rw [h1, h2, ← sum_div, ← cumulativePrevalence_def, div_self hq]

/-- Integrability of $r \mapsto Q(r, T)$ over $\Omega$ when $N$ and $r \mapsto R(r, t)$
($t \le T$) are integrable over $\Omega$. -/
theorem integrableOn_totalDensity {ρ : Measure E} {Ω : Set E} {N : E → ℝ} {R : E → ℕ → ℝ}
    (f : ℕ → ℝ) {T : ℕ} (hN : IntegrableOn N Ω ρ)
    (hR : ∀ t ≤ T, IntegrableOn (fun r ↦ R r t) Ω ρ) :
    IntegrableOn (fun r ↦ totalDensity N R f r T) Ω ρ := by
  simp only [totalDensity_def]
  exact ((integrableOn_posCondDensity f hR).const_mul _).add (hN.const_mul _)

/-- Normalization of $Q(\cdot, T)$: if $\int_\Omega N\,d\rho = 1$,
$\int_\Omega R(\cdot, t)\,d\rho = 1$ for $t \le T$, $R(\cdot, 0) = N$ $\rho$-a.e. on $\Omega$,
and $f(t) \ge 0$ for $t \le T$, then $\int_\Omega Q(r, T)\,d\rho(r) = 1$. -/
theorem setIntegral_totalDensity_eq_one {ρ : Measure E} {Ω : Set E} {N : E → ℝ}
    {R : E → ℕ → ℝ} {f : ℕ → ℝ} {T : ℕ} (hN_int : IntegrableOn N Ω ρ)
    (hN_one : ∫ r in Ω, N r ∂ρ = 1) (hR_int : ∀ t ≤ T, IntegrableOn (fun r ↦ R r t) Ω ρ)
    (hR_one : ∀ t ≤ T, ∫ r in Ω, R r t ∂ρ = 1)
    (hR0 : ∀ᵐ r ∂(ρ.restrict Ω), R r 0 = N r) (hf : ∀ t ≤ T, 0 ≤ f t) :
    ∫ r in Ω, totalDensity N R f r T ∂ρ = 1 := by
  have hcongr : (fun r ↦ totalDensity N R f r T) =ᵐ[ρ.restrict Ω]
      (fun r ↦ N r + ∑ t ∈ range T, f t * (R r (T - t) - N r)) := by
    filter_upwards [hR0] with r hr0
    exact totalDensity_eq_add_sum hr0 hf
  have hterm_int : ∀ t ∈ range T, IntegrableOn (fun r ↦ f t * (R r (T - t) - N r)) Ω ρ :=
    fun t _ ↦ (((hR_int (T - t) (Nat.sub_le T t)).sub hN_int).const_mul (f t)).congr
      (ae_of_all _ fun _ ↦ rfl)
  rw [integral_congr_ae hcongr, integral_add hN_int (integrable_finsetSum (range T) hterm_int),
    hN_one, integral_finsetSum (range T) hterm_int]
  have hzero : ∑ t ∈ range T, ∫ r in Ω, f t * (R r (T - t) - N r) ∂ρ = 0 :=
    sum_eq_zero fun t _ ↦ by
      have hsub : T - t ≤ T := Nat.sub_le T t
      rw [integral_const_mul, integral_sub (hR_int (T - t) hsub) hN_int,
        hR_one (T - t) hsub, hN_one, sub_self, mul_zero]
  rw [hzero, add_zero]

/-- Borel measure on $E$ obtained by restricting reference measure $\rho$ to $\Omega$ and
weighting by the nonnegative part of density $g$. -/
@[expose] noncomputable def domainDensityMeasure (ρ : Measure E) (Ω : Set E)
    (g : E → ℝ) : Measure E :=
  (ρ.restrict Ω).withDensity (fun r ↦ ENNReal.ofReal (g r))

/-- Definitional unfolding of `Papers.arxiv_2208_02127.domainDensityMeasure`. -/
lemma domainDensityMeasure_def (ρ : Measure E) (Ω : Set E) (g : E → ℝ) :
    domainDensityMeasure ρ Ω g =
      (ρ.restrict Ω).withDensity (fun r ↦ ENNReal.ofReal (g r)) := rfl

/-- A density $g$ that is nonnegative a.e. on $\Omega$ with $\int_\Omega g\,d\rho = 1$ defines a
probability measure via `Papers.arxiv_2208_02127.domainDensityMeasure`. -/
theorem isProbabilityMeasure_domainDensityMeasure {ρ : Measure E} {Ω : Set E} {g : E → ℝ}
    (hg_nonneg : ∀ᵐ r ∂(ρ.restrict Ω), 0 ≤ g r)
    (hg_int : IntegrableOn g Ω ρ) (hg_one : ∫ r in Ω, g r ∂ρ = 1) :
    IsProbabilityMeasure (domainDensityMeasure ρ Ω g) := by
  refine ⟨?_⟩
  rw [domainDensityMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hg_int hg_nonneg, hg_one, ENNReal.ofReal_one]

/-- Real-valued probability mass of a measurable set $X$ under
`Papers.arxiv_2208_02127.domainDensityMeasure`. -/
theorem domainDensityMeasure_real_eq {ρ : Measure E} {Ω : Set E} {g : E → ℝ}
    (hg_nonneg : ∀ᵐ r ∂(ρ.restrict Ω), 0 ≤ g r) (hg_int : IntegrableOn g Ω ρ)
    {X : Set E} (hX : MeasurableSet X) :
    (domainDensityMeasure ρ Ω g).real X = ∫ r in Ω ∩ X, g r ∂ρ := by
  rw [domainDensityMeasure_def, TauCeti.Probability.measureReal_withDensity_ofReal
    (ae_restrict_of_ae hg_nonneg) hX hg_int.integrableOn.aestronglyMeasurable.aemeasurable,
    Measure.restrict_restrict hX, Set.inter_comm]

/-- Real-valued probability mass of a measurable subset $X \subseteq \Omega$ under
`Papers.arxiv_2208_02127.domainDensityMeasure`. -/
theorem domainDensityMeasure_real_eq_of_subset {ρ : Measure E} {Ω : Set E} {g : E → ℝ}
    (hg_nonneg : ∀ᵐ r ∂(ρ.restrict Ω), 0 ≤ g r) (hg_int : IntegrableOn g Ω ρ)
    {X : Set E} (hX : MeasurableSet X) (hXΩ : X ⊆ Ω) :
    (domainDensityMeasure ρ Ω g).real X = ∫ r in X, g r ∂ρ := by
  rw [domainDensityMeasure_real_eq hg_nonneg hg_int hX, Set.inter_eq_self_of_subset_right hXΩ]

/-- Conditional probability measure $\mu_N$ for negative samples on $\Omega$. -/
@[expose] noncomputable def negProbMeasure (ρ : Measure E) (Ω : Set E) (N : E → ℝ) : Measure E :=
  domainDensityMeasure ρ Ω N

/-- Definitional unfolding of `Papers.arxiv_2208_02127.negProbMeasure`. -/
lemma negProbMeasure_def (ρ : Measure E) (Ω : Set E) (N : E → ℝ) :
    negProbMeasure ρ Ω N = domainDensityMeasure ρ Ω N := rfl

/-- `Papers.arxiv_2208_02127.negProbMeasure` is a probability measure whenever $N \ge 0$ a.e.
on $\Omega$ and $\int_\Omega N\,d\rho = 1$. -/
theorem isProbabilityMeasure_negProbMeasure {ρ : Measure E} {Ω : Set E} {N : E → ℝ}
    (hN_nonneg : ∀ᵐ r ∂(ρ.restrict Ω), 0 ≤ N r)
    (hN_int : IntegrableOn N Ω ρ) (hN_one : ∫ r in Ω, N r ∂ρ = 1) :
    IsProbabilityMeasure (negProbMeasure ρ Ω N) :=
  isProbabilityMeasure_domainDensityMeasure hN_nonneg hN_int hN_one

/-- Conditional probability measure $\mu_P(T)$ for positive samples on day $T$. -/
@[expose] noncomputable def posProbMeasure (ρ : Measure E) (Ω : Set E) (R : E → ℕ → ℝ)
    (f : ℕ → ℝ) (T : ℕ) : Measure E :=
  domainDensityMeasure ρ Ω (fun r ↦ posCondDensity R f r T)

/-- Definitional unfolding of `Papers.arxiv_2208_02127.posProbMeasure`. -/
lemma posProbMeasure_def (ρ : Measure E) (Ω : Set E) (R : E → ℕ → ℝ) (f : ℕ → ℝ) (T : ℕ) :
    posProbMeasure ρ Ω R f T = domainDensityMeasure ρ Ω (fun r ↦ posCondDensity R f r T) := rfl

private lemma ae_forall_le_of_forall_ae {μ : Measure E} {R : E → ℕ → ℝ} {T : ℕ}
    (hR : ∀ t ≤ T, ∀ᵐ r ∂μ, 0 ≤ R r t) : ∀ᵐ r ∂μ, ∀ t ≤ T, 0 ≤ R r t := by
  rw [ae_all_iff]
  intro t
  by_cases ht : t ≤ T
  · exact (hR t ht).mono fun r hr _ ↦ hr
  · exact ae_of_all _ fun _ h ↦ absurd h ht

/-- `Papers.arxiv_2208_02127.posProbMeasure` is a probability measure when
$R(\cdot, t) \ge 0$, $\int_\Omega R(\cdot, t)\,d\rho = 1$, $f \ge 0$, and $q(T) > 0$. -/
theorem isProbabilityMeasure_posProbMeasure {ρ : Measure E} {Ω : Set E} {R : E → ℕ → ℝ}
    {f : ℕ → ℝ} {T : ℕ} (hR_nonneg : ∀ t ≤ T, ∀ᵐ r ∂(ρ.restrict Ω), 0 ≤ R r t)
    (hR_int : ∀ t ≤ T, IntegrableOn (fun r ↦ R r t) Ω ρ)
    (hR_one : ∀ t ≤ T, ∫ r in Ω, R r t ∂ρ = 1)
    (hf : ∀ t ≤ T, 0 ≤ f t) (hq : 0 < cumulativePrevalence f T) :
    IsProbabilityMeasure (posProbMeasure ρ Ω R f T) :=
  isProbabilityMeasure_domainDensityMeasure
    ((ae_forall_le_of_forall_ae hR_nonneg).mono fun _ hr ↦ posCondDensity_nonneg hr hf)
    (integrableOn_posCondDensity f hR_int)
    (setIntegral_posCondDensity_eq_one hR_int hR_one hq.ne')

/-- Total population probability measure $\mu_Q(T)$ on day $T$. -/
@[expose] noncomputable def totalProbMeasure (ρ : Measure E) (Ω : Set E) (N : E → ℝ)
    (R : E → ℕ → ℝ) (f : ℕ → ℝ) (T : ℕ) : Measure E :=
  domainDensityMeasure ρ Ω (fun r ↦ totalDensity N R f r T)

/-- Definitional unfolding of `Papers.arxiv_2208_02127.totalProbMeasure`. -/
lemma totalProbMeasure_def (ρ : Measure E) (Ω : Set E) (N : E → ℝ) (R : E → ℕ → ℝ)
    (f : ℕ → ℝ) (T : ℕ) :
    totalProbMeasure ρ Ω N R f T =
      domainDensityMeasure ρ Ω (fun r ↦ totalDensity N R f r T) := rfl

/-- `Papers.arxiv_2208_02127.totalProbMeasure` is a probability measure under standard model
assumptions. -/
theorem isProbabilityMeasure_totalProbMeasure {ρ : Measure E} {Ω : Set E} {N : E → ℝ}
    {R : E → ℕ → ℝ} {f : ℕ → ℝ} {T : ℕ}
    (hN_nonneg : ∀ᵐ r ∂(ρ.restrict Ω), 0 ≤ N r) (hN_int : IntegrableOn N Ω ρ)
    (hN_one : ∫ r in Ω, N r ∂ρ = 1)
    (hR_nonneg : ∀ t ≤ T, ∀ᵐ r ∂(ρ.restrict Ω), 0 ≤ R r t)
    (hR_int : ∀ t ≤ T, IntegrableOn (fun r ↦ R r t) Ω ρ)
    (hR_one : ∀ t ≤ T, ∫ r in Ω, R r t ∂ρ = 1)
    (hR0 : ∀ᵐ r ∂(ρ.restrict Ω), R r 0 = N r)
    (hf : ∀ t ≤ T, 0 ≤ f t) (hq : cumulativePrevalence f T ≤ 1) :
    IsProbabilityMeasure (totalProbMeasure ρ Ω N R f T) := by
  have hae : ∀ᵐ r ∂(ρ.restrict Ω), 0 ≤ totalDensity N R f r T := by
    filter_upwards [hN_nonneg, ae_forall_le_of_forall_ae hR_nonneg] with r hrN hrR
    exact totalDensity_nonneg hrN hrR hf hq
  exact isProbabilityMeasure_domainDensityMeasure hae (integrableOn_totalDensity f hN_int hR_int)
    (setIntegral_totalDensity_eq_one hN_int hN_one hR_int hR_one hR0 hf)

end ProbabilityMeasures

section NonVacuityWitness

/-- Intended-domain non-vacuity check on the rectilinear cube $[0, 1]^2 \subset \mathbb{R}^2$:
uniform negative response $N = 1$, time-varying response $R(\mathbf{r}, t)$ satisfying
$R(\cdot, 0) = N$, and constant incidence $f(t) = 1 / 10$ produce genuine Borel probability
measures `negProbMeasure`, `posProbMeasure`, and `totalProbMeasure` on day $T = 2$. -/
theorem exists_nondegenerate_serology_probability_model :
    let Ω := rectilinearDomain (n := 2) (fun _ ↦ 0) (fun _ ↦ 1)
    let N : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1
    let R : EuclideanSpace ℝ (Fin 2) → ℕ → ℝ := fun r t ↦
      if t = 0 then 1 else 2 * r 0
    let f : ℕ → ℝ := fun _ ↦ (1 : ℝ) / 10
    IsProbabilityMeasure (negProbMeasure volume Ω N) ∧
      IsProbabilityMeasure (posProbMeasure volume Ω R f 2) ∧
      IsProbabilityMeasure (totalProbMeasure volume Ω N R f 2) := by
  intro Ω N R f
  have hΩ_meas : MeasurableSet Ω := measurableSet_rectilinearDomain _ _
  have hΩ_comp : IsCompact Ω := isCompact_rectilinearDomain _ _
  have h_one_int : IntegrableOn N Ω volume := continuousOn_const.integrableOn_compact hΩ_comp
  have h_r0_int : IntegrableOn (fun r : EuclideanSpace ℝ (Fin 2) ↦ 2 * r 0) Ω volume :=
    (continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)).continuousOn
      |>.integrableOn_compact hΩ_comp
  let e : ℝ × ℝ ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
    (MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ)).symm.trans
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
  have hmp : MeasurePreserving e (volume.prod volume) volume :=
    (PiLp.volume_preserving_toLp (Fin 2)).comp
      (MeasureTheory.volume_preserving_piFinTwo (fun _ : Fin 2 ↦ ℝ)).symm
  let sq : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  have hsq_meas : MeasurableSet sq := measurableSet_Icc.prod measurableSet_Icc
  have hΩ_eq : Ω = e '' sq := by
    ext r
    simp only [Ω, sq, e, mem_rectilinearDomain, Set.mem_image, Set.mem_prod,
      MeasurableEquiv.trans_apply, MeasurableEquiv.toLp_apply,
      MeasurableEquiv.piFinTwo_symm_apply, Set.mem_Icc]
    exact ⟨fun h ↦ ⟨(r 0, r 1), ⟨h 0, h 1⟩, by ext i; fin_cases i <;> rfl⟩,
      fun ⟨⟨a, b⟩, ⟨ha, hb⟩, hr⟩ i ↦ by subst hr; fin_cases i <;> assumption⟩
  have hvol_one : (volume : Measure (EuclideanSpace ℝ (Fin 2))) Ω = 1 := by
    rw [hΩ_eq, ← hmp.map_eq, Measure.map_apply e.measurable
        (e.measurableEmbedding.measurableSet_image.mpr hsq_meas),
      Set.preimage_image_eq _ e.injective, Measure.prod_prod, Real.volume_Icc, sub_zero,
      ENNReal.ofReal_one, one_mul]
  have hN_one : ∫ r in Ω, N r ∂volume = 1 := by
    rw [setIntegral_const, smul_eq_mul, measureReal_def, hvol_one, ENNReal.toReal_one, one_mul]
  have hr0_one : ∫ r in Ω, (2 * r 0 : ℝ) ∂volume = 1 := by
    rw [← hmp.setIntegral_preimage_emb e.measurableEmbedding (fun r ↦ 2 * r 0) Ω, hΩ_eq,
      Set.preimage_image_eq _ e.injective]
    have hprod : ∫ p in sq, (2 * (e p) 0 : ℝ) ∂(volume.prod volume) =
        ∫ t in Set.Icc (0 : ℝ) 1, (2 * t : ℝ) := by
      simpa [sq, e] using setIntegral_prod_mul (μ := (volume : Measure ℝ))
        (ν := (volume : Measure ℝ)) (fun t : ℝ ↦ 2 * t) (fun _ : ℝ ↦ (1 : ℝ))
        (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1)
    rw [hprod, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_const_mul, integral_id]
    norm_num
  have hN_nonneg : ∀ᵐ r ∂(volume.restrict Ω), 0 ≤ N r := ae_of_all _ fun _ ↦ zero_le_one
  have hR_nonneg : ∀ t ≤ 2, ∀ᵐ r ∂(volume.restrict Ω), 0 ≤ R r t := fun t _ ↦ by
    rcases eq_or_ne t 0 with rfl | ht
    · exact ae_of_all _ fun _ ↦ zero_le_one
    · exact (ae_restrict_iff' hΩ_meas).mpr (ae_of_all _ fun r hr ↦ by
        simpa [R, ht] using mul_nonneg zero_le_two (mem_rectilinearDomain.mp hr 0).1)
  have hR_int : ∀ t ≤ 2, IntegrableOn (fun r ↦ R r t) Ω volume := fun t _ ↦ by
    rcases eq_or_ne t 0 with rfl | ht
    · exact h_one_int.congr_fun (fun _ _ ↦ rfl) hΩ_meas
    · exact h_r0_int.congr_fun (fun r _ ↦ (ite_eq_right_iff.mpr fun h ↦ absurd h ht).symm)
        hΩ_meas
  have hR_one : ∀ t ≤ 2, ∫ r in Ω, R r t ∂volume = 1 := fun t _ ↦ by
    rcases eq_or_ne t 0 with rfl | ht
    · exact hN_one
    · exact (setIntegral_congr_fun hΩ_meas
        fun r _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h ht).trans hr0_one
  have hf : ∀ t ≤ 2, 0 ≤ f t := fun _ _ ↦ by norm_num [f]
  exact ⟨isProbabilityMeasure_negProbMeasure hN_nonneg h_one_int hN_one,
    isProbabilityMeasure_posProbMeasure hR_nonneg hR_int hR_one hf
      (by simp [cumulativePrevalence_def, f]),
    isProbabilityMeasure_totalProbMeasure hN_nonneg h_one_int hN_one hR_nonneg hR_int hR_one
      (ae_of_all _ fun _ ↦ rfl) hf (by simp [cumulativePrevalence_def, f]; norm_num)⟩

end NonVacuityWitness

end Papers.arxiv_2208_02127

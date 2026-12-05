module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark B. Villarino, "A Quadratic Harmonic
   Approximation", arXiv:2204.09226, https://arxiv.org/abs/2204.09226. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Planar Geometric Regions and Telescoping Harmonic Identities

This module formalizes the harmonic series preliminaries and the two-dimensional planar area
decomposition from Mark B. Villarino, *A Quadratic Harmonic Approximation* (`arXiv:2204.09226v1`).
All results are proved unconditionally under standard Lean axioms on Mathlib's canonical
`harmonic`, `Real.eulerMascheroniConstant`, and two-dimensional Lebesgue measure
`MeasureTheory.volume` / `MeasureTheory.volume.real` on `ℝ × ℝ`.

Over each unit interval $[n, n + 1]$ ($n \ge 1$), the trapezoid $T_n$ bounded below by the $x$-axis
and above by the secant line joining $(n, 1 / n)$ to $(n + 1, 1 / (n + 1))$ decomposes into three
almost-everywhere disjoint measurable regions:
* the inscribed rectangle $r_n$ of height $1 / (n + 1)$ and area $1 / (n + 1)$;
* the curvilinear right-angled triangle of area $\delta_n$ between $y = 1 / (n + 1)$ and the
  hyperbola $y = 1 / x$;
* the convex-hull sliver of area $\sigma_n$ between the hyperbola $y = 1 / x$ and the secant line.

Summing $\delta_p$ from $p = n$ to $\infty$ via Young's telescoping argument yields
$\sum_{p=n}^\infty \delta_p = \gamma_n - \gamma$, where $\gamma_n = H_n - \ln n$, and combining
this identity with the telescoping sum $\sum_{p=n}^\infty (\delta_p + \sigma_p) = 1 / (2n)$ gives
the exact representation
$$H_n = \ln n + \gamma + \frac{1}{2n} - \sum_{p=n}^\infty \sigma_p.$$

## Main declarations

* `Papers.arxiv_2204_09226.harmonic_cast_eq_sum_Icc`: cast formula
  $H_n = \sum_{k=1}^n \frac{1}{k}$ in $\mathbb{R}$.
* `Papers.arxiv_2204_09226.one_add_div_two_le_harmonic_two_pow`,
  `Papers.arxiv_2204_09226.one_add_div_two_lt_harmonic_two_pow`,
  `Papers.arxiv_2204_09226.harmonic_two_pow_eq_one_add_div_two_iff`,
  `Papers.arxiv_2204_09226.not_one_add_div_two_lt_harmonic_two_pow_one`: Oresme's dyadic lower
  bound $H_{2^k} \ge 1 + k / 2$, strict inequality for $k \ge 2$, and boundary equality iff
  $k \in \{0, 1\}$.
* `Papers.arxiv_2204_09226.not_summable_one_div_nat_add_one`,
  `Papers.arxiv_2204_09226.strictAnti_one_div_nat_add_one`,
  `Papers.arxiv_2204_09226.tendsto_one_div_nat_add_one`: divergence of $\sum_{n=1}^\infty 1 / n$
  while its terms strictly decrease to $0$.
* `Papers.arxiv_2204_09226.secantLine`: the affine secant line joining $(n, 1 / n)$ and
  $(n + 1, 1 / (n + 1))$, with `Papers.arxiv_2204_09226.secantLine_sub_one_div`,
  `Papers.arxiv_2204_09226.one_div_le_secantLine`, and
  `Papers.arxiv_2204_09226.one_div_lt_secantLine`.
* `Papers.arxiv_2204_09226.trapezoidRegion`, `Papers.arxiv_2204_09226.rectRegion`,
  `Papers.arxiv_2204_09226.curvilinearTriangle`, `Papers.arxiv_2204_09226.sliverRegion`,
  `Papers.arxiv_2204_09226.upperTriangle`: closed planar regions in $\mathbb{R} \times \mathbb{R}$
  with measurability, vertex memberships, union decompositions
  `Papers.arxiv_2204_09226.upperTriangle_eq_union` and
  `Papers.arxiv_2204_09226.trapezoidRegion_eq_union`, and `AEDisjoint` lemmas.
* `Papers.arxiv_2204_09226.trapezoidArea`, `Papers.arxiv_2204_09226.rectArea`,
  `Papers.arxiv_2204_09226.curvilinearArea`, `Papers.arxiv_2204_09226.sliverArea`,
  `Papers.arxiv_2204_09226.upperTriangleArea`: two-dimensional Lebesgue areas via
  `MeasureTheory.volume.real`, together with additivity (`trapezoidArea_eq_add`,
  `upperTriangleArea_eq_add`) and integral/logarithmic formulas (`rectArea_eq`,
  `trapezoidArea_eq`, `upperTriangleArea_eq`, `curvilinearArea_add_sliverArea`,
  `curvilinearArea_eq_integral`, `curvilinearArea_eq_log`, `sliverArea_eq_integral`,
  `sliverArea_eq_log`).
* `Papers.arxiv_2204_09226.harmonicDiscrepancy`,
  `Papers.arxiv_2204_09226.tendsto_harmonicDiscrepancy`,
  `Papers.arxiv_2204_09226.sum_Ico_curvilinearArea`,
  `Papers.arxiv_2204_09226.sum_Icc_curvilinearArea_ne`,
  `Papers.arxiv_2204_09226.hasSum_curvilinearArea_add`,
  `Papers.arxiv_2204_09226.tsum_curvilinearArea_add`,
  `Papers.arxiv_2204_09226.tsum_curvilinearArea_subtype`: Young's telescoping evaluation of
  $\sum_{p=n}^\infty \delta_p = \gamma_n - \gamma$.
* `Papers.arxiv_2204_09226.sliverTail`,
  `Papers.arxiv_2204_09226.one_div_two_mul_eq_harmonic_sub_log_sub_euler_add_sliverTail`,
  `Papers.arxiv_2204_09226.harmonic_eq_log_add_euler_add_one_div_two_mul_sub_sliverTail`,
  `Papers.arxiv_2204_09226.sliverTail_one`,
  `Papers.arxiv_2204_09226.tsum_sliverArea_add_one_zero`: exact harmonic number representation in
  terms of the sliver area tail $\sum_{p=n}^\infty \sigma_p$.

## Source correspondence

* Section 1, unnumbered harmonic-number display (lines 87–90):
  `Papers.arxiv_2204_09226.harmonic_cast_eq_sum_Icc`.
* Section 1, unnumbered display for Oresme's dyadic inequality and harmonic divergence remarks
  (lines 91–99):
  `Papers.arxiv_2204_09226.one_add_div_two_le_harmonic_two_pow`,
  `Papers.arxiv_2204_09226.one_add_div_two_lt_harmonic_two_pow`,
  `Papers.arxiv_2204_09226.not_summable_one_div_nat_add_one`,
  `Papers.arxiv_2204_09226.strictAnti_one_div_nat_add_one`,
  `Papers.arxiv_2204_09226.tendsto_one_div_nat_add_one`.
* Section 2, trapezoid decomposition and diagram (lines 152–196):
  `Papers.arxiv_2204_09226.secantLine`, `Papers.arxiv_2204_09226.trapezoidRegion`,
  `Papers.arxiv_2204_09226.rectRegion`, `Papers.arxiv_2204_09226.curvilinearTriangle`,
  `Papers.arxiv_2204_09226.sliverRegion`, `Papers.arxiv_2204_09226.upperTriangle`,
  `Papers.arxiv_2204_09226.trapezoidRegion_eq_union`,
  `Papers.arxiv_2204_09226.trapezoidArea_eq_add`, `Papers.arxiv_2204_09226.rectArea_eq`.
* Section 2, Equation (3) and Young's telescoping proof (lines 198–219):
  `Papers.arxiv_2204_09226.harmonicDiscrepancy`,
  `Papers.arxiv_2204_09226.tendsto_harmonicDiscrepancy`,
  `Papers.arxiv_2204_09226.sum_Ico_curvilinearArea`,
  `Papers.arxiv_2204_09226.tsum_curvilinearArea_add`,
  `Papers.arxiv_2204_09226.tsum_curvilinearArea_subtype`.
* Section 2, upper right-angled triangle and sliver tail identities (lines 220–241):
  `Papers.arxiv_2204_09226.upperTriangleArea_eq`,
  `Papers.arxiv_2204_09226.curvilinearArea_add_sliverArea`,
  `Papers.arxiv_2204_09226.one_div_two_mul_eq_harmonic_sub_log_sub_euler_add_sliverTail`,
  `Papers.arxiv_2204_09226.harmonic_eq_log_add_euler_add_one_div_two_mul_sub_sliverTail`,
  `Papers.arxiv_2204_09226.sliverArea_eq_integral`,
  `Papers.arxiv_2204_09226.sliverArea_eq_log`.
-/

public section

namespace Papers.arxiv_2204_09226

/-! ### Harmonic Numbers, Oresme's Dyadic Bound, and Divergence -/

private lemma harmonic_cast_eq_sum_range (n : ℕ) :
    (harmonic n : ℝ) = ∑ i ∈ Finset.range n, (1 : ℝ) / (i + 1) := by
  simp [harmonic, one_div]

/-- Real cast representation of the $n$-th harmonic number as $\sum_{k=1}^n \frac{1}{k}$. -/
theorem harmonic_cast_eq_sum_Icc (n : ℕ) :
    (harmonic n : ℝ) = ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / k := by
  simp [harmonic_eq_sum_Icc, one_div]

private lemma one_half_le_harmonic_two_pow_succ_sub (k : ℕ) :
    (1 : ℝ) / 2 ≤ (harmonic (2 ^ (k + 1)) : ℝ) - harmonic (2 ^ k) := by
  have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
  rw [harmonic_cast_eq_sum_range, harmonic_cast_eq_sum_range, hpow, Finset.sum_range_add,
    add_sub_cancel_left]
  have hterm : ∀ i ∈ Finset.range (2 ^ k),
      (1 : ℝ) / (2 ^ (k + 1) : ℕ) ≤ (1 : ℝ) / ((2 ^ k + i : ℕ) + 1) := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hle : ((2 ^ k + i : ℕ) : ℝ) + 1 ≤ (2 ^ (k + 1) : ℕ) := by
      exact_mod_cast (by omega : 2 ^ k + i + 1 ≤ 2 ^ k + 2 ^ k).trans_eq hpow.symm
    exact one_div_le_one_div_of_le (by positivity) hle
  calc
    (1 : ℝ) / 2 = (2 ^ k : ℝ) * ((1 : ℝ) / (2 ^ (k + 1) : ℕ)) := by
      push_cast
      rw [pow_succ]
      have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
      field_simp [h2k]
    _ = ∑ _i ∈ Finset.range (2 ^ k), (1 : ℝ) / (2 ^ (k + 1) : ℕ) := by
      simp
    _ ≤ ∑ i ∈ Finset.range (2 ^ k), (1 : ℝ) / ((2 ^ k + i : ℕ) + 1) :=
      Finset.sum_le_sum hterm

/-- Oresme's non-strict dyadic lower bound $1 + \frac{k}{2} \le H_{2^k}$ for every natural
number $k$. -/
theorem one_add_div_two_le_harmonic_two_pow (k : ℕ) :
    1 + (k : ℝ) / 2 ≤ harmonic (2 ^ k) := by
  induction k with
  | zero =>
    simp [harmonic]
  | succ k ih =>
    have hstep := one_half_le_harmonic_two_pow_succ_sub k
    push_cast
    linarith

/-- Oresme's strict dyadic lower bound $1 + \frac{k}{2} < H_{2^k}$ for every integer $k \ge 2$. -/
theorem one_add_div_two_lt_harmonic_two_pow {k : ℕ} (hk : 2 ≤ k) :
    1 + (k : ℝ) / 2 < harmonic (2 ^ k) := by
  induction k, hk using Nat.le_induction with
  | base =>
    norm_num [harmonic, Finset.sum_range_succ]
  | succ k _hk ih =>
    have hstep := one_half_le_harmonic_two_pow_succ_sub k
    push_cast
    linarith

/-- Equality $H_{2^k} = 1 + \frac{k}{2}$ in Oresme's dyadic bound holds if and only if $k = 0$
or $k = 1$. -/
theorem harmonic_two_pow_eq_one_add_div_two_iff (k : ℕ) :
    (harmonic (2 ^ k) : ℝ) = 1 + (k : ℝ) / 2 ↔ k = 0 ∨ k = 1 := by
  constructor
  · intro heq
    by_contra hne
    have hk : 2 ≤ k := by omega
    exact (one_add_div_two_lt_harmonic_two_pow hk).ne' heq
  · rintro (rfl | rfl) <;> norm_num [harmonic, Finset.sum_range_succ]

/-- Counterexample showing that the strict form $1 + \frac{k}{2} < H_{2^k}$ fails at $k = 1$,
since $H_2 = \frac{3}{2} = 1 + \frac{1}{2}$. -/
theorem not_one_add_div_two_lt_harmonic_two_pow_one :
    ¬ (1 + ((1 : ℕ) : ℝ) / 2 < harmonic (2 ^ 1)) := by
  have heq : (harmonic (2 ^ 1) : ℝ) = 1 + ((1 : ℕ) : ℝ) / 2 :=
    (harmonic_two_pow_eq_one_add_div_two_iff 1).mpr (Or.inr rfl)
  linarith

/-- Divergence of the harmonic series $\sum_{n=0}^\infty \frac{1}{n + 1}$, deduced directly from
Oresme's dyadic lower bound. -/
theorem not_summable_one_div_nat_add_one :
    ¬ Summable (fun n : ℕ ↦ (1 : ℝ) / (n + 1)) := by
  intro hsum
  let S : ℝ := ∑' n : ℕ, (1 : ℝ) / (n + 1)
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * S)
  have hle : (harmonic (2 ^ k) : ℝ) ≤ S := by
    rw [harmonic_cast_eq_sum_range]
    exact hsum.sum_le_tsum (Finset.range (2 ^ k)) (fun _ _ ↦ by positivity)
  have horesme := one_add_div_two_le_harmonic_two_pow k
  linarith

/-- The terms $\frac{1}{n + 1}$ of the harmonic series are strictly decreasing. -/
theorem strictAnti_one_div_nat_add_one :
    StrictAnti (fun n : ℕ ↦ (1 : ℝ) / (n + 1)) := by
  refine strictAnti_nat_of_succ_lt (fun n ↦ ?_)
  push_cast
  exact one_div_lt_one_div_of_lt (by positivity) (by linarith)

/-- The terms $\frac{1}{n + 1}$ of the harmonic series converge to $0$ as $n \to \infty$. -/
theorem tendsto_one_div_nat_add_one :
    Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n + 1)) Filter.atTop (nhds 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

/-! ### Secant Top of the Trapezoid -/

/-- The affine secant function joining $\bigl(n, \frac{1}{n}\bigr)$ at $x = n$ to
$\bigl(n + 1, \frac{1}{n + 1}\bigr)$ at $x = n + 1$. -/
noncomputable def secantLine (n : ℕ) (x : ℝ) : ℝ :=
  1 / (n : ℝ) + (1 / ((n : ℝ) + 1) - 1 / (n : ℝ)) * (x - n)

/-- Definitional unfolding of `secantLine`. -/
theorem secantLine_def (n : ℕ) (x : ℝ) :
    secantLine n x = 1 / (n : ℝ) + (1 / ((n : ℝ) + 1) - 1 / (n : ℝ)) * (x - n) := by
  rfl

/-- At the left endpoint $x = n$, the secant line takes the value $\frac{1}{n}$. -/
@[simp, grind =]
theorem secantLine_natCast (n : ℕ) :
    secantLine n n = 1 / (n : ℝ) := by
  simp [secantLine]

/-- At the right endpoint $x = n + 1$, the secant line takes the value $\frac{1}{n + 1}$. -/
@[simp, grind =]
theorem secantLine_natCast_add_one (n : ℕ) :
    secantLine n ((n : ℝ) + 1) = 1 / ((n : ℝ) + 1) := by
  simp [secantLine]

/-- Exact rational factorization of the vertical gap between the secant line and the hyperbola
$y = \frac{1}{x}$ for $n \ge 1$ and $x \ne 0$. -/
theorem secantLine_sub_one_div {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ≠ 0) :
    secantLine n x - 1 / x =
      (x - n) * ((n : ℝ) + 1 - x) / ((n : ℝ) * ((n : ℝ) + 1) * x) := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [secantLine_def]
  field_simp [hn0, hn1, hx]
  ring

/-- Convexity inequality showing that the hyperbola $y = \frac{1}{x}$ lies on or below its secant
chord on $[n, n + 1]$ for $n \ge 1$. -/
theorem one_div_le_secantLine {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : x ∈ Set.Icc (n : ℝ) (n + 1)) :
    1 / x ≤ secantLine n x := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hxpos : 0 < x := by linarith [hx.1]
  have hsub := secantLine_sub_one_div hn hxpos.ne'
  have hnum1 : 0 ≤ x - n := sub_nonneg.mpr hx.1
  have hnum2 : 0 ≤ (n : ℝ) + 1 - x := sub_nonneg.mpr hx.2
  have hnonneg : 0 ≤ (x - n) * ((n : ℝ) + 1 - x) / ((n : ℝ) * ((n : ℝ) + 1) * x) := by
    positivity
  linarith

/-- Strict convexity inequality showing that $y = \frac{1}{x}$ lies strictly below its secant
chord on the open interval $(n, n + 1)$ for $n \ge 1$. -/
theorem one_div_lt_secantLine {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : x ∈ Set.Ioo (n : ℝ) (n + 1)) :
    1 / x < secantLine n x := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hxpos : 0 < x := by linarith [hx.1]
  have hsub := secantLine_sub_one_div hn hxpos.ne'
  have hnum1 : 0 < x - n := sub_pos.mpr hx.1
  have hnum2 : 0 < (n : ℝ) + 1 - x := sub_pos.mpr hx.2
  have hpos : 0 < (x - n) * ((n : ℝ) + 1 - x) / ((n : ℝ) * ((n : ℝ) + 1) * x) := by
    positivity
  linarith

private lemma continuous_secantLine (n : ℕ) : Continuous (secantLine n) := by
  unfold secantLine
  fun_prop

private lemma measurable_secantLine (n : ℕ) : Measurable (secantLine n) :=
  (continuous_secantLine n).measurable

private lemma one_div_add_one_le_one_div {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : x ∈ Set.Icc (n : ℝ) (n + 1)) :
    1 / ((n : ℝ) + 1) ≤ 1 / x := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hxpos : 0 < x := by linarith [hx.1]
  exact one_div_le_one_div_of_le hxpos hx.2

/-! ### Closed Planar Regions in `ℝ × ℝ` -/

/-- The closed trapezoid $T_n \subseteq \mathbb{R} \times \mathbb{R}$ over $[n, n + 1]$ bounded
below by $y = 0$ and above by `secantLine n`. -/
def trapezoidRegion (n : ℕ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Set.Icc (n : ℝ) (n + 1) ∧ p.2 ∈ Set.Icc 0 (secantLine n p.1)}

/-- The closed inscribed rectangle $r_n \subseteq \mathbb{R} \times \mathbb{R}$ over $[n, n + 1]$
of height $\frac{1}{n + 1}$. -/
def rectRegion (n : ℕ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Set.Icc (n : ℝ) (n + 1) ∧ p.2 ∈ Set.Icc 0 (1 / ((n : ℝ) + 1))}

/-- The closed curvilinear right-angled triangle over $[n, n + 1]$ bounded below by
$y = \frac{1}{n + 1}$ and above by the hyperbola $y = \frac{1}{x}$. -/
def curvilinearTriangle (n : ℕ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Set.Icc (n : ℝ) (n + 1) ∧ p.2 ∈ Set.Icc (1 / ((n : ℝ) + 1)) (1 / p.1)}

/-- The closed sliver region over $[n, n + 1]$ bounded below by the hyperbola $y = \frac{1}{x}$
and above by `secantLine n`. -/
def sliverRegion (n : ℕ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Set.Icc (n : ℝ) (n + 1) ∧ p.2 ∈ Set.Icc (1 / p.1) (secantLine n p.1)}

/-- The closed right-angled triangle at the top of the trapezoid over $[n, n + 1]$, bounded below
by $y = \frac{1}{n + 1}$ and above by `secantLine n`. -/
def upperTriangle (n : ℕ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Set.Icc (n : ℝ) (n + 1) ∧ p.2 ∈ Set.Icc (1 / ((n : ℝ) + 1)) (secantLine n p.1)}

/-- Definitional characterization of `trapezoidRegion`. -/
theorem trapezoidRegion_def (n : ℕ) :
    trapezoidRegion n =
      {p | p.1 ∈ Set.Icc (n : ℝ) (n + 1) ∧ p.2 ∈ Set.Icc 0 (secantLine n p.1)} := by
  rfl

/-- Definitional characterization of `rectRegion`. -/
theorem rectRegion_def (n : ℕ) :
    rectRegion n =
      {p | p.1 ∈ Set.Icc (n : ℝ) (n + 1) ∧ p.2 ∈ Set.Icc 0 (1 / ((n : ℝ) + 1))} := by
  rfl

/-- Definitional characterization of `curvilinearTriangle`. -/
theorem curvilinearTriangle_def (n : ℕ) :
    curvilinearTriangle n =
      {p | p.1 ∈ Set.Icc (n : ℝ) (n + 1) ∧ p.2 ∈ Set.Icc (1 / ((n : ℝ) + 1)) (1 / p.1)} := by
  rfl

/-- Definitional characterization of `sliverRegion`. -/
theorem sliverRegion_def (n : ℕ) :
    sliverRegion n =
      {p | p.1 ∈ Set.Icc (n : ℝ) (n + 1) ∧ p.2 ∈ Set.Icc (1 / p.1) (secantLine n p.1)} := by
  rfl

/-- Definitional characterization of `upperTriangle`. -/
theorem upperTriangle_def (n : ℕ) :
    upperTriangle n = {p | p.1 ∈ Set.Icc (n : ℝ) (n + 1) ∧
      p.2 ∈ Set.Icc (1 / ((n : ℝ) + 1)) (secantLine n p.1)} := by
  rfl

/-- Pointwise membership characterization for `trapezoidRegion`. -/
@[simp, grind =]
theorem mem_trapezoidRegion {n : ℕ} {p : ℝ × ℝ} :
    p ∈ trapezoidRegion n ↔
      p.1 ∈ Set.Icc (n : ℝ) (n + 1) ∧ p.2 ∈ Set.Icc 0 (secantLine n p.1) := by
  rfl

/-- Pointwise membership characterization for `rectRegion`. -/
@[simp, grind =]
theorem mem_rectRegion {n : ℕ} {p : ℝ × ℝ} :
    p ∈ rectRegion n ↔
      p.1 ∈ Set.Icc (n : ℝ) (n + 1) ∧ p.2 ∈ Set.Icc 0 (1 / ((n : ℝ) + 1)) := by
  rfl

/-- Pointwise membership characterization for `curvilinearTriangle`. -/
@[simp, grind =]
theorem mem_curvilinearTriangle {n : ℕ} {p : ℝ × ℝ} :
    p ∈ curvilinearTriangle n ↔
      p.1 ∈ Set.Icc (n : ℝ) (n + 1) ∧ p.2 ∈ Set.Icc (1 / ((n : ℝ) + 1)) (1 / p.1) := by
  rfl

/-- Pointwise membership characterization for `sliverRegion`. -/
@[simp, grind =]
theorem mem_sliverRegion {n : ℕ} {p : ℝ × ℝ} :
    p ∈ sliverRegion n ↔
      p.1 ∈ Set.Icc (n : ℝ) (n + 1) ∧ p.2 ∈ Set.Icc (1 / p.1) (secantLine n p.1) := by
  rfl

/-- Pointwise membership characterization for `upperTriangle`. -/
@[simp, grind =]
theorem mem_upperTriangle {n : ℕ} {p : ℝ × ℝ} :
    p ∈ upperTriangle n ↔
      p.1 ∈ Set.Icc (n : ℝ) (n + 1) ∧ p.2 ∈ Set.Icc (1 / ((n : ℝ) + 1)) (secantLine n p.1) := by
  rfl

/-- Every trapezoid region `trapezoidRegion n` is Borel measurable in `ℝ × ℝ`. -/
theorem measurableSet_trapezoidRegion (n : ℕ) : MeasurableSet (trapezoidRegion n) :=
  measurableSet_region_between_cc measurable_const (measurable_secantLine n) measurableSet_Icc

/-- Every inscribed rectangle `rectRegion n` is Borel measurable in `ℝ × ℝ`. -/
theorem measurableSet_rectRegion (n : ℕ) : MeasurableSet (rectRegion n) :=
  measurableSet_region_between_cc measurable_const measurable_const measurableSet_Icc

/-- Every curvilinear triangle `curvilinearTriangle n` is Borel measurable in `ℝ × ℝ`. -/
theorem measurableSet_curvilinearTriangle (n : ℕ) : MeasurableSet (curvilinearTriangle n) :=
  measurableSet_region_between_cc measurable_const (by fun_prop) measurableSet_Icc

/-- Every sliver region `sliverRegion n` is Borel measurable in `ℝ × ℝ`. -/
theorem measurableSet_sliverRegion (n : ℕ) : MeasurableSet (sliverRegion n) :=
  measurableSet_region_between_cc (by fun_prop) (measurable_secantLine n) measurableSet_Icc

/-- Every upper right-angled triangle `upperTriangle n` is Borel measurable in `ℝ × ℝ`. -/
theorem measurableSet_upperTriangle (n : ℕ) : MeasurableSet (upperTriangle n) :=
  measurableSet_region_between_cc measurable_const (measurable_secantLine n) measurableSet_Icc

/-! ### Diagram Vertex Memberships and Planar Decompositions -/

/-- All five labelled diagram points $A = (n, 0)$, $B = (n + 1, 0)$, $C = (n, 1 / n)$,
$D = (n + 1, 1 / (n + 1))$, and $E = (n, 1 / (n + 1))$ belong to `trapezoidRegion n` for
$n \ge 1$. -/
theorem vertices_mem_trapezoidRegion {n : ℕ} (hn : 1 ≤ n) :
    ((n : ℝ), (0 : ℝ)) ∈ trapezoidRegion n ∧
      ((n : ℝ) + 1, (0 : ℝ)) ∈ trapezoidRegion n ∧
      ((n : ℝ), 1 / (n : ℝ)) ∈ trapezoidRegion n ∧
      ((n : ℝ) + 1, 1 / ((n : ℝ) + 1)) ∈ trapezoidRegion n ∧
      ((n : ℝ), 1 / ((n : ℝ) + 1)) ∈ trapezoidRegion n := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hle : 1 / ((n : ℝ) + 1) ≤ 1 / (n : ℝ) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have h0n : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
  have h0n1 : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
  simp only [mem_trapezoidRegion, Set.mem_Icc, secantLine_natCast, secantLine_natCast_add_one]
  refine ⟨⟨⟨le_rfl, by linarith⟩, ⟨le_rfl, h0n⟩⟩,
    ⟨⟨by linarith, le_rfl⟩, ⟨le_rfl, h0n1⟩⟩,
    ⟨⟨le_rfl, by linarith⟩, ⟨h0n, le_rfl⟩⟩,
    ⟨⟨by linarith, le_rfl⟩, ⟨h0n1, le_rfl⟩⟩,
    ⟨⟨le_rfl, by linarith⟩, ⟨h0n1, hle⟩⟩⟩

/-- The four corners $A = (n, 0)$, $B = (n + 1, 0)$, $D = (n + 1, 1 / (n + 1))$, and
$E = (n, 1 / (n + 1))$ belong to `rectRegion n`. -/
theorem vertices_mem_rectRegion (n : ℕ) :
    ((n : ℝ), (0 : ℝ)) ∈ rectRegion n ∧
      ((n : ℝ) + 1, (0 : ℝ)) ∈ rectRegion n ∧
      ((n : ℝ) + 1, 1 / ((n : ℝ) + 1)) ∈ rectRegion n ∧
      ((n : ℝ), 1 / ((n : ℝ) + 1)) ∈ rectRegion n := by
  have h0n1 : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
  simp only [mem_rectRegion, Set.mem_Icc]
  exact ⟨⟨⟨le_rfl, by linarith⟩, ⟨le_rfl, h0n1⟩⟩,
    ⟨⟨by linarith, le_rfl⟩, ⟨le_rfl, h0n1⟩⟩,
    ⟨⟨by linarith, le_rfl⟩, ⟨h0n1, le_rfl⟩⟩,
    ⟨⟨le_rfl, by linarith⟩, ⟨h0n1, le_rfl⟩⟩⟩

/-- The three vertices $C = (n, 1 / n)$, $D = (n + 1, 1 / (n + 1))$, and $E = (n, 1 / (n + 1))$
belong to `curvilinearTriangle n` and `upperTriangle n` for $n \ge 1$, while $C$ and $D$ belong to
`sliverRegion n`. -/
theorem vertices_mem_upper_pieces {n : ℕ} (hn : 1 ≤ n) :
    ((n : ℝ), 1 / (n : ℝ)) ∈ curvilinearTriangle n ∧
      ((n : ℝ) + 1, 1 / ((n : ℝ) + 1)) ∈ curvilinearTriangle n ∧
      ((n : ℝ), 1 / ((n : ℝ) + 1)) ∈ curvilinearTriangle n ∧
      ((n : ℝ), 1 / (n : ℝ)) ∈ sliverRegion n ∧
      ((n : ℝ) + 1, 1 / ((n : ℝ) + 1)) ∈ sliverRegion n ∧
      ((n : ℝ), 1 / (n : ℝ)) ∈ upperTriangle n ∧
      ((n : ℝ) + 1, 1 / ((n : ℝ) + 1)) ∈ upperTriangle n ∧
      ((n : ℝ), 1 / ((n : ℝ) + 1)) ∈ upperTriangle n := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hle : 1 / ((n : ℝ) + 1) ≤ 1 / (n : ℝ) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  simp only [mem_curvilinearTriangle, mem_sliverRegion, mem_upperTriangle, Set.mem_Icc,
    secantLine_natCast, secantLine_natCast_add_one]
  exact ⟨⟨⟨le_rfl, by linarith⟩, ⟨hle, le_rfl⟩⟩,
    ⟨⟨by linarith, le_rfl⟩, ⟨le_rfl, le_rfl⟩⟩,
    ⟨⟨le_rfl, by linarith⟩, ⟨le_rfl, hle⟩⟩,
    ⟨⟨le_rfl, by linarith⟩, ⟨le_rfl, le_rfl⟩⟩,
    ⟨⟨by linarith, le_rfl⟩, ⟨le_rfl, le_rfl⟩⟩,
    ⟨⟨le_rfl, by linarith⟩, ⟨hle, le_rfl⟩⟩,
    ⟨⟨by linarith, le_rfl⟩, ⟨le_rfl, le_rfl⟩⟩,
    ⟨⟨le_rfl, by linarith⟩, ⟨le_rfl, hle⟩⟩⟩

/-- For $n \ge 1$, the upper right-angled triangle decomposes as the union of the curvilinear
triangle and the sliver region. -/
theorem upperTriangle_eq_union {n : ℕ} (hn : 1 ≤ n) :
    upperTriangle n = curvilinearTriangle n ∪ sliverRegion n := by
  ext p
  simp only [mem_upperTriangle, Set.mem_union, mem_curvilinearTriangle, mem_sliverRegion]
  constructor
  · rintro ⟨hx, hy1, hy2⟩
    rcases le_total p.2 (1 / p.1) with hle | hge
    · exact Or.inl ⟨hx, hy1, hle⟩
    · exact Or.inr ⟨hx, hge, hy2⟩
  · rintro (⟨hx, hy1, hy2⟩ | ⟨hx, hy1, hy2⟩)
    · exact ⟨hx, hy1, hy2.trans (one_div_le_secantLine hn hx)⟩
    · exact ⟨hx, (one_div_add_one_le_one_div hn hx).trans hy1, hy2⟩

/-- For $n \ge 1$, the trapezoid decomposes into the inscribed rectangle and the upper right-angled
triangle. -/
theorem trapezoidRegion_eq_rectRegion_union_upperTriangle {n : ℕ} (hn : 1 ≤ n) :
    trapezoidRegion n = rectRegion n ∪ upperTriangle n := by
  ext p
  simp only [mem_trapezoidRegion, Set.mem_union, mem_rectRegion, mem_upperTriangle]
  constructor
  · rintro ⟨hx, hy1, hy2⟩
    rcases le_total p.2 (1 / ((n : ℝ) + 1)) with hle | hge
    · exact Or.inl ⟨hx, hy1, hle⟩
    · exact Or.inr ⟨hx, hge, hy2⟩
  · rintro (⟨hx, hy1, hy2⟩ | ⟨hx, hy1, hy2⟩)
    · have htop : 1 / ((n : ℝ) + 1) ≤ secantLine n p.1 :=
        (one_div_add_one_le_one_div hn hx).trans (one_div_le_secantLine hn hx)
      exact ⟨hx, hy1, hy2.trans htop⟩
    · have hpos : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
      exact ⟨hx, hpos.trans hy1, hy2⟩

/-- Three-piece set decomposition of the trapezoid $T_n$ into the rectangle, curvilinear triangle,
and sliver for $n \ge 1$. -/
theorem trapezoidRegion_eq_union {n : ℕ} (hn : 1 ≤ n) :
    trapezoidRegion n = rectRegion n ∪ curvilinearTriangle n ∪ sliverRegion n := by
  rw [trapezoidRegion_eq_rectRegion_union_upperTriangle hn, upperTriangle_eq_union hn,
    Set.union_assoc]

/-! ### Product Measure Helpers and Almost-Everywhere Disjointness -/

private lemma volume_region_Icc {a b : ℝ} {f g : ℝ → ℝ}
    (hf : Measurable f) (hg : Measurable g) :
    MeasureTheory.volume
        {p : ℝ × ℝ | p.1 ∈ Set.Icc a b ∧ p.2 ∈ Set.Icc (f p.1) (g p.1)} =
      ∫⁻ x in Set.Icc a b, ENNReal.ofReal (g x - f x) := by
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ∈ Set.Icc a b ∧ p.2 ∈ Set.Icc (f p.1) (g p.1)}
  have hs : MeasurableSet S := measurableSet_region_between_cc hf hg measurableSet_Icc
  change MeasureTheory.volume S = _
  rw [MeasureTheory.Measure.volume_eq_prod ℝ ℝ, MeasureTheory.Measure.prod_apply hs]
  have hslice :
      (fun x : ℝ ↦ MeasureTheory.volume (Prod.mk x ⁻¹' S)) =
        (Set.Icc a b).indicator (fun x : ℝ ↦ ENNReal.ofReal (g x - f x)) := by
    funext x
    rw [Set.indicator_apply]
    split_ifs with hx
    · have hpre : Prod.mk x ⁻¹' S = Set.Icc (f x) (g x) := by
        ext y
        simp only [Set.mem_preimage, S, Set.mem_ofPred_eq, hx, true_and]
      rw [hpre, Real.volume_Icc]
    · have hpre : Prod.mk x ⁻¹' S = ∅ := by
        ext y
        simp only [Set.mem_preimage, S, Set.mem_ofPred_eq, hx, false_and, Set.mem_empty_iff_false]
      rw [hpre, MeasureTheory.measure_empty]
  rw [hslice, MeasureTheory.lintegral_indicator measurableSet_Icc]

private lemma volume_graph_Icc {a b : ℝ} {f : ℝ → ℝ} (hf : Measurable f) :
    MeasureTheory.volume
        {p : ℝ × ℝ | p.1 ∈ Set.Icc a b ∧ p.2 ∈ Set.Icc (f p.1) (f p.1)} = 0 := by
  rw [volume_region_Icc hf hf]
  simp

private lemma volume_region_Icc_eq_ofReal_integral {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_cont : ContinuousOn f (Set.Icc a b)) (hg_cont : ContinuousOn g (Set.Icc a b))
    (hfg : ∀ x ∈ Set.Icc a b, f x ≤ g x) :
    MeasureTheory.volume
        {p : ℝ × ℝ | p.1 ∈ Set.Icc a b ∧ p.2 ∈ Set.Icc (f p.1) (g p.1)} =
      ENNReal.ofReal (∫ x in a..b, (g x - f x)) := by
  rw [volume_region_Icc hf_meas hg_meas]
  have hint : MeasureTheory.IntegrableOn (fun x ↦ g x - f x) (Set.Icc a b) :=
    (hg_cont.sub hf_cont).integrableOn_Icc
  have hnn : 0 ≤ᵐ[MeasureTheory.volume.restrict (Set.Icc a b)] (fun x ↦ g x - f x) :=
    (MeasureTheory.ae_restrict_iff' measurableSet_Icc).mpr
      (Filter.Eventually.of_forall fun x hx ↦ sub_nonneg.mpr (hfg x hx))
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint hnn,
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]

private lemma volume_real_region_Icc {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_cont : ContinuousOn f (Set.Icc a b)) (hg_cont : ContinuousOn g (Set.Icc a b))
    (hfg : ∀ x ∈ Set.Icc a b, f x ≤ g x) :
    MeasureTheory.volume.real
        {p : ℝ × ℝ | p.1 ∈ Set.Icc a b ∧ p.2 ∈ Set.Icc (f p.1) (g p.1)} =
      ∫ x in a..b, (g x - f x) := by
  rw [MeasureTheory.measureReal_def,
    volume_region_Icc_eq_ofReal_integral hab hf_meas hg_meas hf_cont hg_cont hfg]
  have hnonneg : 0 ≤ ∫ x in a..b, (g x - f x) :=
    intervalIntegral.integral_nonneg hab (fun x hx ↦ sub_nonneg.mpr (hfg x hx))
  exact ENNReal.toReal_ofReal hnonneg

/-- The inscribed rectangle and the upper right-angled triangle intersect only along a horizontal
line segment of two-dimensional Lebesgue measure zero. -/
theorem aeDisjoint_rectRegion_upperTriangle (n : ℕ) :
    MeasureTheory.AEDisjoint MeasureTheory.volume (rectRegion n) (upperTriangle n) := by
  refine MeasureTheory.measure_mono_null ?_
    (volume_graph_Icc (a := (n : ℝ)) (b := (n : ℝ) + 1)
      (f := fun _ ↦ 1 / ((n : ℝ) + 1)) measurable_const)
  rintro p ⟨⟨hx, _hy0, hy1⟩, ⟨_hx', hy2, _hy3⟩⟩
  exact ⟨hx, hy2, hy1⟩

/-- The inscribed rectangle and the curvilinear triangle intersect only along their shared
horizontal boundary segment, so they are `AEDisjoint` with respect to planar Lebesgue measure. -/
theorem aeDisjoint_rectRegion_curvilinearTriangle (n : ℕ) :
    MeasureTheory.AEDisjoint MeasureTheory.volume (rectRegion n) (curvilinearTriangle n) := by
  refine MeasureTheory.measure_mono_null ?_
    (volume_graph_Icc (a := (n : ℝ)) (b := (n : ℝ) + 1)
      (f := fun _ ↦ 1 / ((n : ℝ) + 1)) measurable_const)
  rintro p ⟨⟨hx, _hy0, hy1⟩, ⟨_hx', hy2, _hy3⟩⟩
  exact ⟨hx, hy2, hy1⟩

/-- The curvilinear triangle and the sliver region intersect only along the hyperbolic arc
$y = \frac{1}{x}$, which has two-dimensional Lebesgue measure zero. -/
theorem aeDisjoint_curvilinearTriangle_sliverRegion (n : ℕ) :
    MeasureTheory.AEDisjoint MeasureTheory.volume (curvilinearTriangle n) (sliverRegion n) := by
  refine MeasureTheory.measure_mono_null ?_
    (volume_graph_Icc (a := (n : ℝ)) (b := (n : ℝ) + 1)
      (f := fun x : ℝ ↦ 1 / x) (by fun_prop))
  rintro p ⟨⟨hx, _hy0, hy1⟩, ⟨_hx', hy2, _hy3⟩⟩
  exact ⟨hx, hy2, hy1⟩

/-- For $n \ge 1$, the inscribed rectangle and the sliver region meet only at the single corner
$(n + 1, 1 / (n + 1))$ and are therefore `AEDisjoint` with respect to planar Lebesgue measure. -/
theorem aeDisjoint_rectRegion_sliverRegion {n : ℕ} (hn : 1 ≤ n) :
    MeasureTheory.AEDisjoint MeasureTheory.volume (rectRegion n) (sliverRegion n) := by
  refine MeasureTheory.measure_mono_null ?_
    (volume_graph_Icc (a := (n : ℝ)) (b := (n : ℝ) + 1)
      (f := fun _ ↦ 1 / ((n : ℝ) + 1)) measurable_const)
  rintro p ⟨⟨hx, _hy0, hy1⟩, ⟨_hx', hy2, _hy3⟩⟩
  exact ⟨hx, (one_div_add_one_le_one_div hn hx).trans hy2, hy1⟩

/-! ### Genuine Two-Dimensional Lebesgue Areas and Exact Formulas -/

/-- Two-dimensional Lebesgue area of the trapezoid $T_n$. -/
noncomputable def trapezoidArea (n : ℕ) : ℝ :=
  MeasureTheory.volume.real (trapezoidRegion n)

/-- Two-dimensional Lebesgue area of the inscribed rectangle $r_n$. -/
noncomputable def rectArea (n : ℕ) : ℝ :=
  MeasureTheory.volume.real (rectRegion n)

/-- Two-dimensional Lebesgue area $\delta_n$ of the curvilinear right-angled triangle. -/
noncomputable def curvilinearArea (n : ℕ) : ℝ :=
  MeasureTheory.volume.real (curvilinearTriangle n)

/-- Two-dimensional Lebesgue area $\sigma_n$ of the sliver region between $y = \frac{1}{x}$ and
the secant chord. -/
noncomputable def sliverArea (n : ℕ) : ℝ :=
  MeasureTheory.volume.real (sliverRegion n)

/-- Two-dimensional Lebesgue area of the upper right-angled triangle at the top of $T_n$. -/
noncomputable def upperTriangleArea (n : ℕ) : ℝ :=
  MeasureTheory.volume.real (upperTriangle n)

/-- Definitional unfolding of `trapezoidArea`. -/
theorem trapezoidArea_def (n : ℕ) :
    trapezoidArea n = MeasureTheory.volume.real (trapezoidRegion n) := by
  rfl

/-- Definitional unfolding of `rectArea`. -/
theorem rectArea_def (n : ℕ) :
    rectArea n = MeasureTheory.volume.real (rectRegion n) := by
  rfl

/-- Definitional unfolding of `curvilinearArea`. -/
theorem curvilinearArea_def (n : ℕ) :
    curvilinearArea n = MeasureTheory.volume.real (curvilinearTriangle n) := by
  rfl

/-- Definitional unfolding of `sliverArea`. -/
theorem sliverArea_def (n : ℕ) :
    sliverArea n = MeasureTheory.volume.real (sliverRegion n) := by
  rfl

/-- Definitional unfolding of `upperTriangleArea`. -/
theorem upperTriangleArea_def (n : ℕ) :
    upperTriangleArea n = MeasureTheory.volume.real (upperTriangle n) := by
  rfl

/-- Nonnegativity of `trapezoidArea n` for every natural number $n$. -/
theorem trapezoidArea_nonneg (n : ℕ) : 0 ≤ trapezoidArea n :=
  MeasureTheory.measureReal_nonneg

/-- Nonnegativity of `rectArea n` for every natural number $n$. -/
theorem rectArea_nonneg (n : ℕ) : 0 ≤ rectArea n :=
  MeasureTheory.measureReal_nonneg

/-- Nonnegativity of `curvilinearArea n` for every natural number $n$. -/
theorem curvilinearArea_nonneg (n : ℕ) : 0 ≤ curvilinearArea n :=
  MeasureTheory.measureReal_nonneg

/-- Nonnegativity of `sliverArea n` for every natural number $n$. -/
theorem sliverArea_nonneg (n : ℕ) : 0 ≤ sliverArea n :=
  MeasureTheory.measureReal_nonneg

/-- Nonnegativity of `upperTriangleArea n` for every natural number $n$. -/
theorem upperTriangleArea_nonneg (n : ℕ) : 0 ≤ upperTriangleArea n :=
  MeasureTheory.measureReal_nonneg

private lemma continuousOn_one_div_Icc {n : ℕ} (hn : 1 ≤ n) :
    ContinuousOn (fun x : ℝ ↦ 1 / x) (Set.Icc (n : ℝ) (n + 1)) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  exact continuousOn_const.div continuousOn_id (fun x hx ↦ by linarith [hx.1])

private lemma volume_rectRegion_ne_top (n : ℕ) :
    MeasureTheory.volume (rectRegion n) ≠ ⊤ := by
  rw [rectRegion_def, volume_region_Icc_eq_ofReal_integral (by linarith) measurable_const
    measurable_const continuousOn_const continuousOn_const (fun _ _ ↦ by positivity)]
  exact ENNReal.ofReal_ne_top

private lemma volume_curvilinearTriangle_ne_top {n : ℕ} (hn : 1 ≤ n) :
    MeasureTheory.volume (curvilinearTriangle n) ≠ ⊤ := by
  rw [curvilinearTriangle_def, volume_region_Icc_eq_ofReal_integral (by linarith)
    measurable_const (by fun_prop) continuousOn_const (continuousOn_one_div_Icc hn)
    (fun x hx ↦ one_div_add_one_le_one_div hn hx)]
  exact ENNReal.ofReal_ne_top

private lemma volume_sliverRegion_ne_top {n : ℕ} (hn : 1 ≤ n) :
    MeasureTheory.volume (sliverRegion n) ≠ ⊤ := by
  rw [sliverRegion_def, volume_region_Icc_eq_ofReal_integral (by linarith)
    (by fun_prop) (measurable_secantLine n) (continuousOn_one_div_Icc hn)
    (continuous_secantLine n).continuousOn (fun x hx ↦ one_div_le_secantLine hn hx)]
  exact ENNReal.ofReal_ne_top

private lemma volume_upperTriangle_ne_top {n : ℕ} (hn : 1 ≤ n) :
    MeasureTheory.volume (upperTriangle n) ≠ ⊤ := by
  rw [upperTriangle_def, volume_region_Icc_eq_ofReal_integral (by linarith)
    measurable_const (measurable_secantLine n) continuousOn_const
    (continuous_secantLine n).continuousOn
    (fun x hx ↦ (one_div_add_one_le_one_div hn hx).trans (one_div_le_secantLine hn hx))]
  exact ENNReal.ofReal_ne_top

/-- Finite additivity of two-dimensional Lebesgue area on `upperTriangle n` for $n \ge 1$. -/
theorem upperTriangleArea_eq_add {n : ℕ} (hn : 1 ≤ n) :
    upperTriangleArea n = curvilinearArea n + sliverArea n := by
  rw [upperTriangleArea_def, curvilinearArea_def, sliverArea_def, upperTriangle_eq_union hn]
  exact MeasureTheory.measureReal_union₀ (measurableSet_sliverRegion n).nullMeasurableSet
    (aeDisjoint_curvilinearTriangle_sliverRegion n) (volume_curvilinearTriangle_ne_top hn)
    (volume_sliverRegion_ne_top hn)

/-- Finite additivity of two-dimensional Lebesgue area across the three-piece decomposition of
`trapezoidRegion n` for $n \ge 1$. -/
theorem trapezoidArea_eq_add {n : ℕ} (hn : 1 ≤ n) :
    trapezoidArea n = rectArea n + curvilinearArea n + sliverArea n := by
  rw [trapezoidArea_def, trapezoidRegion_eq_rectRegion_union_upperTriangle hn,
    MeasureTheory.measureReal_union₀ (measurableSet_upperTriangle n).nullMeasurableSet
      (aeDisjoint_rectRegion_upperTriangle n) (volume_rectRegion_ne_top n)
      (volume_upperTriangle_ne_top hn),
     ← rectArea_def, ← upperTriangleArea_def, upperTriangleArea_eq_add hn, add_assoc]

/-- Exact Lebesgue area formula $\mathrm{Area}(r_n) = \frac{1}{n + 1}$ for the inscribed
rectangle. -/
@[simp, grind =]
theorem rectArea_eq (n : ℕ) :
    rectArea n = 1 / ((n : ℝ) + 1) := by
  rw [rectArea_def, rectRegion_def, volume_real_region_Icc (by linarith) measurable_const
    measurable_const continuousOn_const continuousOn_const (fun _ _ ↦ by positivity)]
  simp

/-- Strict positivity of `rectArea n` for every natural number $n$. -/
theorem rectArea_pos (n : ℕ) : 0 < rectArea n := by
  rw [rectArea_eq]
  positivity

/-- Exact Lebesgue area formula $\mathrm{Area}(T_n) = \frac{1}{2}\bigl(\frac{1}{n} +
\frac{1}{n + 1}\bigr)$ for the trapezoid over $[n, n + 1]$ when $n \ge 1$. -/
theorem trapezoidArea_eq {n : ℕ} (hn : 1 ≤ n) :
    trapezoidArea n = (1 / 2) * (1 / (n : ℝ) + 1 / ((n : ℝ) + 1)) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : ∀ x ∈ Set.Icc (n : ℝ) (n + 1), 0 ≤ secantLine n x := by
    intro x hx
    have h0 : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
    exact h0.trans ((one_div_add_one_le_one_div hn hx).trans (one_div_le_secantLine hn hx))
  rw [trapezoidArea_def, trapezoidRegion_def, volume_real_region_Icc (by linarith)
    measurable_const (measurable_secantLine n) continuousOn_const
    (continuous_secantLine n).continuousOn hpos]
  let F : ℝ → ℝ := fun x ↦
    (1 / (n : ℝ)) * (x - n) + (1 / 2) * (1 / ((n : ℝ) + 1) - 1 / (n : ℝ)) * (x - n) ^ 2
  have hderiv : ∀ x ∈ Set.uIcc (n : ℝ) ((n : ℝ) + 1),
      HasDerivAt F (secantLine n x - 0) x := by
    intro x _hx
    have hd1 : HasDerivAt (fun t : ℝ ↦ t - (n : ℝ)) 1 x := (hasDerivAt_id x).sub_const (n : ℝ)
    have hd2 : HasDerivAt (fun t : ℝ ↦ (t - (n : ℝ)) ^ 2) (2 * (x - n) ^ 1 * 1) x := hd1.pow 2
    have hd := (hd1.const_mul (1 / (n : ℝ))).add
      (hd2.const_mul ((1 / 2) * (1 / ((n : ℝ) + 1) - 1 / (n : ℝ))))
    convert hd using 1
    rw [secantLine_def]
    ring
  have hint : IntervalIntegrable (fun x ↦ secantLine n x - 0) MeasureTheory.volume
      (n : ℝ) ((n : ℝ) + 1) :=
    ((continuous_secantLine n).sub continuous_const).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [F]
  ring

/-- Base-case evaluation of `trapezoidArea` at $n = 1$. -/
@[simp, grind =]
theorem trapezoidArea_one : trapezoidArea 1 = 3 / 4 := by
  rw [trapezoidArea_eq le_rfl]
  norm_num

/-- Strict positivity of `trapezoidArea n` for $n \ge 1$. -/
theorem trapezoidArea_pos {n : ℕ} (hn : 1 ≤ n) : 0 < trapezoidArea n := by
  rw [trapezoidArea_eq hn]
  positivity

/-- Exact Lebesgue area formula $\frac{1}{2}\bigl(\frac{1}{n} - \frac{1}{n + 1}\bigr)$ for the
upper right-angled triangle when $n \ge 1$. -/
theorem upperTriangleArea_eq {n : ℕ} (hn : 1 ≤ n) :
    upperTriangleArea n = (1 / 2) * (1 / (n : ℝ) - 1 / ((n : ℝ) + 1)) := by
  have htrap := trapezoidArea_eq_add hn
  have hup := upperTriangleArea_eq_add hn
  have ht := trapezoidArea_eq hn
  have hr := rectArea_eq n
  linarith

/-- Base-case evaluation of `upperTriangleArea` at $n = 1$. -/
@[simp, grind =]
theorem upperTriangleArea_one : upperTriangleArea 1 = 1 / 4 := by
  rw [upperTriangleArea_eq le_rfl]
  norm_num

/-- Strict positivity of `upperTriangleArea n` for $n \ge 1$. -/
theorem upperTriangleArea_pos {n : ℕ} (hn : 1 ≤ n) : 0 < upperTriangleArea n := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlt : 1 / ((n : ℝ) + 1) < 1 / (n : ℝ) :=
    one_div_lt_one_div_of_lt (by positivity) (by linarith)
  rw [upperTriangleArea_eq hn]
  linarith

/-- The sum $\delta_n + \sigma_n$ of the curvilinear triangle area and sliver area equals the area
$\frac{1}{2}\bigl(\frac{1}{n} - \frac{1}{n + 1}\bigr)$ of the upper right-angled triangle for
$n \ge 1$. -/
theorem curvilinearArea_add_sliverArea {n : ℕ} (hn : 1 ≤ n) :
    curvilinearArea n + sliverArea n = (1 / 2) * (1 / (n : ℝ) - 1 / ((n : ℝ) + 1)) := by
  rw [← upperTriangleArea_eq_add hn, upperTriangleArea_eq hn]

private lemma integral_one_div_nat_to_succ {n : ℕ} (hn : 1 ≤ n) :
    (∫ x in (n : ℝ)..((n : ℝ) + 1), 1 / x) = Real.log ((n : ℝ) + 1) - Real.log n := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hderiv : ∀ x ∈ Set.uIcc (n : ℝ) ((n : ℝ) + 1), HasDerivAt Real.log (1 / x) x := by
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    have hx0 : x ≠ 0 := by linarith [hx.1]
    simpa [one_div] using Real.hasDerivAt_log hx0
  have hint : IntervalIntegrable (fun x : ℝ ↦ 1 / x) MeasureTheory.volume
      (n : ℝ) ((n : ℝ) + 1) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (by linarith)]
    exact continuousOn_one_div_Icc hn
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

/-- Integral representation $\delta_n = \int_n^{n+1} \frac{1}{x}\,dx - \frac{1}{n + 1}$ of the
curvilinear triangle area for $n \ge 1$. -/
theorem curvilinearArea_eq_integral {n : ℕ} (hn : 1 ≤ n) :
    curvilinearArea n = (∫ x in (n : ℝ)..((n : ℝ) + 1), 1 / x) - 1 / ((n : ℝ) + 1) := by
  rw [curvilinearArea_def, curvilinearTriangle_def, volume_real_region_Icc (by linarith)
    measurable_const (by fun_prop) continuousOn_const (continuousOn_one_div_Icc hn)
    (fun x hx ↦ one_div_add_one_le_one_div hn hx)]
  have hint1 : IntervalIntegrable (fun x : ℝ ↦ 1 / x) MeasureTheory.volume
      (n : ℝ) ((n : ℝ) + 1) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (by linarith)]
    exact continuousOn_one_div_Icc hn
  have hint2 : IntervalIntegrable (fun _ : ℝ ↦ 1 / ((n : ℝ) + 1)) MeasureTheory.volume
      (n : ℝ) ((n : ℝ) + 1) :=
    continuous_const.intervalIntegrable _ _
  rw [intervalIntegral.integral_sub hint1 hint2]
  simp

/-- Closed logarithmic formula $\delta_n = \ln(n + 1) - \ln n - \frac{1}{n + 1}$ for the
curvilinear triangle area when $n \ge 1$. -/
theorem curvilinearArea_eq_log {n : ℕ} (hn : 1 ≤ n) :
    curvilinearArea n = Real.log ((n : ℝ) + 1) - Real.log n - 1 / ((n : ℝ) + 1) := by
  rw [curvilinearArea_eq_integral hn, integral_one_div_nat_to_succ hn]

/-- Base-case evaluation of `curvilinearArea` at $n = 1$. -/
@[simp, grind =]
theorem curvilinearArea_one : curvilinearArea 1 = Real.log 2 - 1 / 2 := by
  rw [curvilinearArea_eq_log le_rfl]
  norm_num

/-- Strict positivity of the curvilinear triangle area $\delta_n$ for $n \ge 1$. -/
theorem curvilinearArea_pos {n : ℕ} (hn : 1 ≤ n) : 0 < curvilinearArea n := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [curvilinearArea_def, curvilinearTriangle_def, volume_real_region_Icc (by linarith)
    measurable_const (by fun_prop) continuousOn_const (continuousOn_one_div_Icc hn)
    (fun x hx ↦ one_div_add_one_le_one_div hn hx)]
  have hint : IntervalIntegrable (fun x : ℝ ↦ 1 / x - 1 / ((n : ℝ) + 1)) MeasureTheory.volume
      (n : ℝ) ((n : ℝ) + 1) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (by linarith)]
    exact (continuousOn_one_div_Icc hn).sub continuousOn_const
  refine intervalIntegral.intervalIntegral_pos_of_pos_on hint (fun x hx ↦ ?_) (by linarith)
  have hxpos : 0 < x := by linarith [hx.1]
  exact sub_pos.mpr (one_div_lt_one_div_of_lt hxpos hx.2)

/-- Integral representation $\sigma_n = \frac{1}{2}\bigl(\frac{1}{n} + \frac{1}{n + 1}\bigr) -
\int_n^{n+1} \frac{1}{x}\,dx$ of the sliver area as the trapezoid area minus the area under the
hyperbola for $n \ge 1$. -/
theorem sliverArea_eq_integral {n : ℕ} (hn : 1 ≤ n) :
    sliverArea n =
      (1 / 2) * (1 / (n : ℝ) + 1 / ((n : ℝ) + 1)) - ∫ x in (n : ℝ)..((n : ℝ) + 1), 1 / x := by
  have htrap := trapezoidArea_eq_add hn
  have ht := trapezoidArea_eq hn
  have hr := rectArea_eq n
  have hc := curvilinearArea_eq_integral hn
  linarith

/-- Closed logarithmic formula $\sigma_n = \frac{1}{2n} + \frac{1}{2n(1 + 1/n)} -
\ln\bigl(1 + \frac{1}{n}\bigr)$ for the sliver area when $n \ge 1$. -/
theorem sliverArea_eq_log {n : ℕ} (hn : 1 ≤ n) :
    sliverArea n =
      1 / (2 * (n : ℝ)) + 1 / (2 * (n : ℝ) * (1 + 1 / (n : ℝ))) -
        Real.log (1 + 1 / (n : ℝ)) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  rw [sliverArea_eq_integral hn, integral_one_div_nat_to_succ hn,
    ← Real.log_div (by positivity) hn0]
  have hdiv : ((n : ℝ) + 1) / (n : ℝ) = 1 + 1 / (n : ℝ) := by
    field_simp [hn0]
  have hrat : (1 / 2) * (1 / (n : ℝ) + 1 / ((n : ℝ) + 1)) =
      1 / (2 * (n : ℝ)) + 1 / (2 * (n : ℝ) * (1 + 1 / (n : ℝ))) := by
    have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have h2 : 1 + 1 / (n : ℝ) ≠ 0 := by positivity
    field_simp [hn0, h1, h2]
  rw [hdiv, hrat]

/-- Base-case evaluation of `sliverArea` at $n = 1$. -/
@[simp, grind =]
theorem sliverArea_one : sliverArea 1 = 3 / 4 - Real.log 2 := by
  rw [sliverArea_eq_log le_rfl]
  norm_num

/-- Strict positivity of the sliver area $\sigma_n$ for $n \ge 1$. -/
theorem sliverArea_pos {n : ℕ} (hn : 1 ≤ n) : 0 < sliverArea n := by
  rw [sliverArea_def, sliverRegion_def, volume_real_region_Icc (by linarith)
    (by fun_prop) (measurable_secantLine n) (continuousOn_one_div_Icc hn)
    (continuous_secantLine n).continuousOn (fun x hx ↦ one_div_le_secantLine hn hx)]
  have hint : IntervalIntegrable (fun x : ℝ ↦ secantLine n x - 1 / x) MeasureTheory.volume
      (n : ℝ) ((n : ℝ) + 1) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (by linarith)]
    exact (continuous_secantLine n).continuousOn.sub (continuousOn_one_div_Icc hn)
  exact intervalIntegral.intervalIntegral_pos_of_pos_on hint
    (fun _x hx ↦ sub_pos.mpr (one_div_lt_secantLine hn hx)) (by linarith)

/-! ### Harmonic Discrepancy, Young's Telescoping Sum, and Sliver Tail -/

/-- The harmonic-logarithmic discrepancy sequence $\gamma_n := H_n - \ln n$. -/
noncomputable def harmonicDiscrepancy (n : ℕ) : ℝ :=
  (harmonic n : ℝ) - Real.log n

/-- Definitional unfolding of `harmonicDiscrepancy`. -/
theorem harmonicDiscrepancy_def (n : ℕ) :
    harmonicDiscrepancy n = (harmonic n : ℝ) - Real.log n := by
  rfl

/-- Evaluation of `harmonicDiscrepancy` at $n = 0$ (using $\ln 0 = 0$). -/
@[simp, grind =]
theorem harmonicDiscrepancy_zero : harmonicDiscrepancy 0 = 0 := by
  simp [harmonicDiscrepancy]

/-- Base-case evaluation $\gamma_1 = 1$. -/
@[simp, grind =]
theorem harmonicDiscrepancy_one : harmonicDiscrepancy 1 = 1 := by
  simp [harmonicDiscrepancy]

/-- Convergence $\lim_{n \to \infty} \gamma_n = \gamma$ to the Euler-Mascheroni constant. -/
theorem tendsto_harmonicDiscrepancy :
    Filter.Tendsto harmonicDiscrepancy Filter.atTop (nhds Real.eulerMascheroniConstant) :=
  Real.tendsto_harmonic_sub_log

/-- Young's finite telescoping identity over the half-open index interval $[n, N)$ for
$1 \le n \le N$. -/
theorem sum_Ico_curvilinearArea {n N : ℕ} (hn : 1 ≤ n) (hnN : n ≤ N) :
    ∑ p ∈ Finset.Ico n N, curvilinearArea p =
      (Real.log N - (harmonic N : ℝ)) - (Real.log n - (harmonic n : ℝ)) := by
  induction N, hnN using Nat.le_induction with
  | base =>
    simp
  | succ N hle ih =>
    have hN : 1 ≤ N := hn.trans hle
    rw [Finset.sum_Ico_succ_top hle, ih, curvilinearArea_eq_log hN, harmonic_succ]
    push_cast
    rw [inv_eq_one_div]
    ring

/-- Strict inequality showing that the inclusive finite sum $\sum_{p=n}^N \delta_p$ never equals
$(\ln N - H_N) - (\ln n - H_n)$ for $1 \le n \le N$, since $\delta_N > 0$. -/
theorem sum_Icc_curvilinearArea_ne {n N : ℕ} (hn : 1 ≤ n) (hnN : n ≤ N) :
    ∑ p ∈ Finset.Icc n N, curvilinearArea p ≠
      (Real.log N - (harmonic N : ℝ)) - (Real.log n - (harmonic n : ℝ)) := by
  have hN : 1 ≤ N := hn.trans hnN
  have hpos : 0 < curvilinearArea N := curvilinearArea_pos hN
  rw [← Finset.insert_right_Ico hnN, Finset.sum_insert Finset.right_notMem_Ico,
    sum_Ico_curvilinearArea hn hnN]
  linarith

/-- Young's infinite series evaluation $\sum_{k=0}^\infty \delta_{n + k} = \gamma_n - \gamma$ for
$n \ge 1$. -/
theorem hasSum_curvilinearArea_add {n : ℕ} (hn : 1 ≤ n) :
    HasSum (fun k : ℕ ↦ curvilinearArea (n + k))
      (harmonicDiscrepancy n - Real.eulerMascheroniConstant) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ curvilinearArea_nonneg (n + k))]
  have hsum : (fun m : ℕ ↦ ∑ k ∈ Finset.range m, curvilinearArea (n + k)) =
      fun m : ℕ ↦ harmonicDiscrepancy n - harmonicDiscrepancy (m + n) := by
    funext m
    have hrange : ∑ k ∈ Finset.range m, curvilinearArea (n + k) =
        ∑ p ∈ Finset.Ico n (n + m), curvilinearArea p := by
      rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    rw [hrange, sum_Ico_curvilinearArea hn (Nat.le_add_right n m), Nat.add_comm n m,
      harmonicDiscrepancy_def, harmonicDiscrepancy_def]
    ring
  rw [hsum]
  exact tendsto_const_nhds.sub (tendsto_harmonicDiscrepancy.comp (Filter.tendsto_add_atTop_nat n))

/-- Summability of the shifted curvilinear area sequence $k \mapsto \delta_{n + k}$ for
$n \ge 1$. -/
theorem summable_curvilinearArea_add {n : ℕ} (hn : 1 ≤ n) :
    Summable (fun k : ℕ ↦ curvilinearArea (n + k)) :=
  (hasSum_curvilinearArea_add hn).summable

/-- Global summability of `curvilinearArea` over $\mathbb{N}$. -/
theorem summable_curvilinearArea : Summable curvilinearArea := by
  rw [← summable_nat_add_iff 1]
  simpa [Nat.add_comm] using summable_curvilinearArea_add (n := 1) le_rfl

/-- Evaluation $\sum_{k=0}^\infty \delta_{n + k} = \gamma_n - \gamma$ in `tsum` form for
$n \ge 1$. -/
theorem tsum_curvilinearArea_add {n : ℕ} (hn : 1 ≤ n) :
    (∑' k : ℕ, curvilinearArea (n + k)) =
      harmonicDiscrepancy n - Real.eulerMascheroniConstant :=
  (hasSum_curvilinearArea_add hn).tsum_eq

private def equivSubtypeGe (n : ℕ) : ℕ ≃ {p : ℕ // n ≤ p} where
  toFun k := ⟨n + k, Nat.le_add_right n k⟩
  invFun p := p.1 - n
  left_inv k := Nat.add_sub_cancel_left n k
  right_inv p := Subtype.ext (Nat.add_sub_of_le p.2)

/-- Subtype-indexed evaluation $\sum_{p \ge n} \delta_p = \gamma_n - \gamma$ for $n \ge 1$. -/
theorem tsum_curvilinearArea_subtype {n : ℕ} (hn : 1 ≤ n) :
    (∑' p : {p : ℕ // n ≤ p}, curvilinearArea p) =
      harmonicDiscrepancy n - Real.eulerMascheroniConstant := by
  rw [← (equivSubtypeGe n).tsum_eq (fun p : {p : ℕ // n ≤ p} ↦ curvilinearArea p)]
  exact tsum_curvilinearArea_add hn

private lemma hasSum_upperTriangleArea_add {n : ℕ} (hn : 1 ≤ n) :
    HasSum (fun k : ℕ ↦ upperTriangleArea (n + k)) (1 / (2 * (n : ℝ))) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ upperTriangleArea_nonneg (n + k))]
  have hpart : ∀ m : ℕ, ∑ k ∈ Finset.range m, upperTriangleArea (n + k) =
      (1 / 2) * (1 / (n : ℝ) - 1 / ((n + m : ℕ) : ℝ)) := by
    intro m
    induction m with
    | zero =>
      simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, upperTriangleArea_eq (hn.trans (Nat.le_add_right n m))]
      push_cast
      ring
  simp_rw [hpart]
  have hlim : Filter.Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((n + m : ℕ) : ℝ))
      Filter.atTop (nhds 0) := by
    have hcomp := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp
      (Filter.tendsto_add_atTop_nat n)
    refine hcomp.congr (fun m ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [Nat.add_comm]
  have ht : Filter.Tendsto
      (fun m : ℕ ↦ (1 / 2 : ℝ) * (1 / (n : ℝ) - 1 / ((n + m : ℕ) : ℝ)))
      Filter.atTop (nhds ((1 / 2 : ℝ) * (1 / (n : ℝ) - 0))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.sub hlim)
  have heq : (1 / 2 : ℝ) * (1 / (n : ℝ) - 0) = 1 / (2 * (n : ℝ)) := by ring
  rwa [heq] at ht

/-- The infinite tail $\sum_{k=0}^\infty \sigma_{n + k}$ of sliver areas starting at $n$. -/
noncomputable def sliverTail (n : ℕ) : ℝ :=
  ∑' k : ℕ, sliverArea (n + k)

/-- Definitional unfolding of `sliverTail`. -/
theorem sliverTail_def (n : ℕ) :
    sliverTail n = ∑' k : ℕ, sliverArea (n + k) := by
  rfl

/-- Exact convergent sum of the shifted sliver areas $k \mapsto \sigma_{n + k}$ for $n \ge 1$. -/
theorem hasSum_sliverArea_add {n : ℕ} (hn : 1 ≤ n) :
    HasSum (fun k : ℕ ↦ sliverArea (n + k))
      (1 / (2 * (n : ℝ)) - (harmonicDiscrepancy n - Real.eulerMascheroniConstant)) := by
  have hsub := (hasSum_upperTriangleArea_add hn).sub (hasSum_curvilinearArea_add hn)
  refine hsub.congr_fun (fun k ↦ ?_)
  have hnk : 1 ≤ n + k := hn.trans (Nat.le_add_right n k)
  linarith [upperTriangleArea_eq_add hnk]

/-- Summability of the shifted sliver area sequence $k \mapsto \sigma_{n + k}$ for $n \ge 1$. -/
theorem summable_sliverArea_add {n : ℕ} (hn : 1 ≤ n) :
    Summable (fun k : ℕ ↦ sliverArea (n + k)) :=
  (hasSum_sliverArea_add hn).summable

/-- Global summability of `sliverArea` over $\mathbb{N}$. -/
theorem summable_sliverArea : Summable sliverArea := by
  rw [← summable_nat_add_iff 1]
  simpa [Nat.add_comm] using summable_sliverArea_add (n := 1) le_rfl

/-- Subtype-indexed representation $\sum_{p \ge n} \sigma_p$ of `sliverTail n`. -/
theorem sliverTail_eq_tsum_subtype (n : ℕ) :
    sliverTail n = ∑' p : {p : ℕ // n ≤ p}, sliverArea p := by
  rw [sliverTail_def]
  exact (equivSubtypeGe n).tsum_eq (fun p : {p : ℕ // n ≤ p} ↦ sliverArea p)

/-- One-step splitting $\sum_{p=n}^\infty \sigma_p = \sigma_n + \sum_{p=n+1}^\infty \sigma_p$ of
the sliver tail for $n \ge 1$. -/
theorem sliverTail_eq_add_succ {n : ℕ} (hn : 1 ≤ n) :
    sliverTail n = sliverArea n + sliverTail (n + 1) := by
  rw [sliverTail_def, (summable_sliverArea_add hn).tsum_eq_zero_add, Nat.add_zero, sliverTail_def]
  congr 1
  refine tsum_congr (fun k ↦ ?_)
  congr 1
  omega

/-- Shifted-index representation of `sliverTail (n + 1)` as $\sum_{k=0}^\infty \sigma_{n + (k + 1)}$
for $n \ge 1$. -/
theorem sliverTail_eq_tsum_add_one {n : ℕ} (hn : 1 ≤ n) :
    sliverTail (n + 1) = ∑' k : ℕ, sliverArea (n + (k + 1)) := by
  have h1 := sliverTail_eq_add_succ hn
  have h2 := (summable_sliverArea_add hn).tsum_eq_zero_add
  rw [Nat.add_zero, ← sliverTail_def] at h2
  linarith

/-- Nonnegativity of `sliverTail n` for every natural number $n$. -/
theorem sliverTail_nonneg (n : ℕ) : 0 ≤ sliverTail n :=
  tsum_nonneg (fun k ↦ sliverArea_nonneg (n + k))

/-- Strict positivity of `sliverTail n` for $n \ge 1$. -/
theorem sliverTail_pos {n : ℕ} (hn : 1 ≤ n) : 0 < sliverTail n := by
  rw [sliverTail_eq_add_succ hn]
  exact add_pos_of_pos_of_nonneg (sliverArea_pos hn) (sliverTail_nonneg (n + 1))

/-- Strict upper bound $\sigma_n < \sum_{p=n}^\infty \sigma_p$ for $n \ge 1$. -/
theorem sliverArea_lt_sliverTail {n : ℕ} (hn : 1 ≤ n) :
    sliverArea n < sliverTail n := by
  rw [sliverTail_eq_add_succ hn]
  have hpos : 0 < sliverTail (n + 1) := sliverTail_pos (by omega)
  linarith

/-- Exact telescoping identity $\frac{1}{2n} = H_n - \ln n - \gamma + \sum_{p=n}^\infty \sigma_p$
for $n \ge 1$. -/
theorem one_div_two_mul_eq_harmonic_sub_log_sub_euler_add_sliverTail {n : ℕ} (hn : 1 ≤ n) :
    1 / (2 * (n : ℝ)) =
      (harmonic n : ℝ) - Real.log n - Real.eulerMascheroniConstant + sliverTail n := by
  have htsum : sliverTail n =
      1 / (2 * (n : ℝ)) - (harmonicDiscrepancy n - Real.eulerMascheroniConstant) :=
    (hasSum_sliverArea_add hn).tsum_eq
  rw [harmonicDiscrepancy_def] at htsum
  linarith

/-- Exact geometric harmonic representation
$H_n = \ln n + \gamma + \frac{1}{2n} - \sum_{p=n}^\infty \sigma_p$ for $n \ge 1$. -/
theorem harmonic_eq_log_add_euler_add_one_div_two_mul_sub_sliverTail {n : ℕ} (hn : 1 ≤ n) :
    (harmonic n : ℝ) =
      Real.log n + Real.eulerMascheroniConstant + 1 / (2 * (n : ℝ)) - sliverTail n := by
  linarith [one_div_two_mul_eq_harmonic_sub_log_sub_euler_add_sliverTail hn]

/-- Exact evaluation $\sum_{p=1}^\infty \sigma_p = \gamma - \frac{1}{2}$ at $n = 1$. -/
@[simp, grind =]
theorem sliverTail_one :
    sliverTail 1 = Real.eulerMascheroniConstant - 1 / 2 := by
  have h := one_div_two_mul_eq_harmonic_sub_log_sub_euler_add_sliverTail (n := 1) le_rfl
  norm_num [harmonic] at h
  linarith

/-- Unshifted series evaluation $\sum_{k=0}^\infty \sigma_{k + 1} = \gamma - \frac{1}{2}$. -/
theorem tsum_sliverArea_add_one_zero :
    (∑' k : ℕ, sliverArea (k + 1)) = Real.eulerMascheroniConstant - 1 / 2 := by
  have heq : (∑' k : ℕ, sliverArea (k + 1)) = sliverTail 1 := by
    rw [sliverTail_def]
    exact tsum_congr (fun k ↦ by rw [Nat.add_comm])
  rw [heq, sliverTail_one]

end Papers.arxiv_2204_09226

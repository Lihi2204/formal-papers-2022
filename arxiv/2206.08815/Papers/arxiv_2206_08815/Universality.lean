module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gernot Akemann, Sung-Soo Byun, Markus Ebke,
   "Universality of the Number Variance in Rotational Invariant Two-Dimensional Coulomb Gases",
   arXiv:2206.08815, https://arxiv.org/abs/2206.08815, DOI:
   https://doi.org/10.1007/s10955-022-03005-2. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2206_08815.FiniteN
public import Papers.arxiv_2206_08815.Ginibre
public import Papers.arxiv_2206_08815.LaplaceEngine

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Bulk and Edge Number-Variance Universality, Convergence in Probability, and Rate Counterexample

This module formalizes under standard Lean axioms the main universality theorems of Akemann, Byun,
and Ebke (`arXiv:2206.08815v2`):

1. **Theorem 1.2**: universal bulk and edge scaling limits for the
   complex ($\beta = 2$) and symplectic ($\beta = 4$) number variances `complexNumberVariance` and
   `symplecticNumberVariance` under `IsSuitablePotential`, together with their direct Ginibre
   specializations (`ginibrePotential 2` and `ginibrePotential 4`);
2. **Corollary 1.3**: the $O(N)$ variance upper bound
   $V_N^{(\beta)}(a) \le N / 4$, the macroscopic expected-count limit
   $E_N^{(\beta)}(a) / N \to a g'(a) / \beta$, and convergence in probability of
   $\mathcal{N}_a / N$ to $a g'(a) / \beta$ for $a \in (0, 1]$, both per-$N$ and as canonical
   `MeasureTheory.TendstoInMeasure` on `Measure.infinitePi`;
3. **Edge Convergence-Rate Counterexample (`erratum_suitablePotential_rate`)**: a smooth family
   `erratumPotential N r = (((1 + N ^ (-1/4)) * r ^ 2 : ℝ) : EReal)` converging with all
   derivatives locally uniformly to `ginibreRadialProfile 2`, satisfying every condition of
   literal Definition 1.1, yet violating Theorem 1.2 (ii) at $\mathcal{S} = 0$
   ($a = 1$) because $g'_N(1) - g'(1) = 2 N^{-1/4} \ne o(N^{-1/2})$.

## Main declarations

- `Papers.arxiv_2206_08815.tendsto_complexNumberVariance_bulk`,
  `Papers.arxiv_2206_08815.tendsto_symplecticNumberVariance_bulk`,
  `Papers.arxiv_2206_08815.tendsto_complexNumberVariance_edge`,
  `Papers.arxiv_2206_08815.tendsto_symplecticNumberVariance_edge`,
  `Papers.arxiv_2206_08815.tendsto_ginibre_complexNumberVariance_bulk`,
  `Papers.arxiv_2206_08815.tendsto_ginibre_symplecticNumberVariance_bulk`,
  `Papers.arxiv_2206_08815.tendsto_ginibre_complexNumberVariance_edge`,
  `Papers.arxiv_2206_08815.tendsto_ginibre_symplecticNumberVariance_edge`
- `Papers.arxiv_2206_08815.complexNumberVariance_le_natCast_div_four`,
  `Papers.arxiv_2206_08815.symplecticNumberVariance_le_natCast_div_four`,
  `Papers.arxiv_2206_08815.tendsto_complexExpectedCount_div_natCast`,
  `Papers.arxiv_2206_08815.tendsto_symplecticExpectedCount_div_natCast`,
  `Papers.arxiv_2206_08815.tendstoInProb_complexDiscCount_div`,
  `Papers.arxiv_2206_08815.tendstoInProb_symplecticDiscCount_div`,
  `Papers.arxiv_2206_08815.tendstoInMeasure_complexDiscCount_div`,
  `Papers.arxiv_2206_08815.tendstoInMeasure_symplecticDiscCount_div`
- `Papers.arxiv_2206_08815.erratumPotential`,
  `Papers.arxiv_2206_08815.erratumPotential_def`,
  `Papers.arxiv_2206_08815.erratum_suitablePotential_rate`

## Source correspondence

- `ABEv2.tex`:
  - Definition 1.1 (`\label{Qsuit}`, lines 341–353) and Section 4.1 (lines 1451–1569);
  - Theorem 1.2 (`\label{Thm_number variance}`, `\eqref{VN bulk}`, `\eqref{VN edge}`,
    lines 422–439) and Section 3.2 (`\eqref{VN Ginibre}`, lines 1312–1381);
  - Corollary 1.3 (`\label{Cor_in prob conv}`, `\eqref{in prob conv}`, lines 458–464) and
    `\eqref{EN asymp}` (lines 1576–1589).

## Formalization Notes

- Definition 1.1 (`\label{Qsuit}`, lines 341–353 of `arXiv:2206.08815v2`) states no rate for
  $g_N \to g$ as $N \to \infty$ (and states $C^2(0, 1]$ instead of $C^2(0, R)$ with $R > 1$).
  For `erratumPotential N r = (((1 + N ^ (-1/4)) * r ^ 2 : ℝ) : EReal)`, every condition of
  literal Definition 1.1 holds smoothly on $(0, \infty)$ with $g_N \to g_{\mathrm{Gin}}$ in
  $C^\infty$ locally uniformly, yet at $\mathcal{S} = 0$ ($a = 1$) the rescaled variance converges
  to $0$ instead of $1 / \sqrt{\pi}$ (`erratum_suitablePotential_rate`).
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory Set
open scoped ContDiff Nat Real Topology ENNReal

namespace Papers.arxiv_2206_08815

/-! ### 1. Theorem 1.2: Bulk and edge number-variance universality -/

private lemma complexNumberVariance_eq_momentVarianceSum {gseq : ℕ → ℝ → EReal} {gLim : ℝ → ℝ}
    (h : IsSuitablePotential 2 gseq gLim) {N : ℕ} (hN : 1 ≤ N) (a : ℝ) :
    complexNumberVariance N (gseq N) a = momentVarianceSum 1 N (gseq N) a := by
  rw [complexNumberVariance_eq_sum (h.hasFiniteMoments hN N) a, momentVarianceSum_one]

private lemma symplecticNumberVariance_eq_momentVarianceSum {gseq : ℕ → ℝ → EReal} {gLim : ℝ → ℝ}
    (h : IsSuitablePotential 4 gseq gLim) {N : ℕ} (hN : 1 ≤ N) (a : ℝ) :
    symplecticNumberVariance N (gseq N) a = momentVarianceSum 2 N (gseq N) a := by
  rw [symplecticNumberVariance_eq_sum (h.hasFiniteMoments hN (2 * N)) a, momentVarianceSum_two]

/-- Theorem 1.2 (i) (Bulk, $\beta = 2$): for any suitable potential at $\beta = 2$ and
$a \in (0, 1)$, $\frac{2}{\sqrt{N \Delta Q(a)}} V_N^{(2)}(a) \to \frac{2a}{\sqrt{\pi}}$. -/
theorem tendsto_complexNumberVariance_bulk {gseq : ℕ → ℝ → EReal} {gLim : ℝ → ℝ}
    (h : IsSuitablePotential 2 gseq gLim) {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun N : ℕ ↦
        2 / Real.sqrt ((N : ℝ) * radialLaplacian gLim a) * complexNumberVariance N (gseq N) a)
      atTop (𝓝 (2 * a / Real.sqrt Real.pi)) := by
  refine (tendsto_momentVarianceSum_bulk (d := 1) le_rfl (by simpa using h) ha).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [complexNumberVariance_eq_momentVarianceSum h hN a, Nat.cast_one, mul_one]

/-- Theorem 1.2 (i) (Bulk, $\beta = 4$): for any suitable potential at $\beta = 4$ and
$a \in (0, 1)$, $\frac{4}{\sqrt{N \Delta Q(a)}} V_N^{(4)}(a) \to \frac{2a}{\sqrt{\pi}}$. -/
theorem tendsto_symplecticNumberVariance_bulk {gseq : ℕ → ℝ → EReal} {gLim : ℝ → ℝ}
    (h : IsSuitablePotential 4 gseq gLim) {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun N : ℕ ↦
        4 / Real.sqrt ((N : ℝ) * radialLaplacian gLim a) * symplecticNumberVariance N (gseq N) a)
      atTop (𝓝 (2 * a / Real.sqrt Real.pi)) := by
  have h2 : IsSuitablePotential (2 * ((2 : ℕ) : ℝ)) gseq gLim := by norm_num; exact h
  refine (tendsto_momentVarianceSum_bulk (d := 2) (by decide) h2 ha).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [symplecticNumberVariance_eq_momentVarianceSum h hN a]; norm_num

/-- Theorem 1.2 (ii) (Edge, $\beta = 2$): for any suitable potential at $\beta = 2$ and
$\mathcal{S} \in \mathbb{R}$,
$\frac{2}{\sqrt{N \Delta Q(1)}} V_N^{(2)}(1 - \mathcal{S}/\sqrt{2 \Delta Q(1) N}) \to
\frac{2}{\sqrt{\pi}} f(\mathcal{S})$. -/
theorem tendsto_complexNumberVariance_edge {gseq : ℕ → ℝ → EReal} {gLim : ℝ → ℝ}
    (h : IsSuitablePotential 2 gseq gLim) (S : ℝ) :
    Tendsto (fun N : ℕ ↦
        2 / Real.sqrt ((N : ℝ) * radialLaplacian gLim 1) *
          complexNumberVariance N (gseq N)
            (1 - S / Real.sqrt (2 * radialLaplacian gLim 1 * (N : ℝ))))
      atTop (𝓝 (2 / Real.sqrt Real.pi * edgeScalingFun S)) := by
  refine (tendsto_momentVarianceSum_edge (d := 1) le_rfl (by simpa using h) S).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [complexNumberVariance_eq_momentVarianceSum h hN, Nat.cast_one, mul_one]

/-- Theorem 1.2 (ii) (Edge, $\beta = 4$): for any suitable potential at $\beta = 4$ and
$\mathcal{S} \in \mathbb{R}$,
$\frac{4}{\sqrt{N \Delta Q(1)}} V_N^{(4)}(1 - \mathcal{S}/\sqrt{2 \Delta Q(1) N}) \to
\frac{2}{\sqrt{\pi}} f(\mathcal{S})$. -/
theorem tendsto_symplecticNumberVariance_edge {gseq : ℕ → ℝ → EReal} {gLim : ℝ → ℝ}
    (h : IsSuitablePotential 4 gseq gLim) (S : ℝ) :
    Tendsto (fun N : ℕ ↦
        4 / Real.sqrt ((N : ℝ) * radialLaplacian gLim 1) *
          symplecticNumberVariance N (gseq N)
            (1 - S / Real.sqrt (2 * radialLaplacian gLim 1 * (N : ℝ))))
      atTop (𝓝 (2 / Real.sqrt Real.pi * edgeScalingFun S)) := by
  have h2 : IsSuitablePotential (2 * ((2 : ℕ) : ℝ)) gseq gLim := by norm_num; exact h
  refine (tendsto_momentVarianceSum_edge (d := 2) (by decide) h2 S).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [symplecticNumberVariance_eq_momentVarianceSum h hN]; norm_num

/-- Complex Ginibre ($\beta = 2$, $\Delta Q_{\mathrm{Gin}} = 1$) bulk number-variance limit. -/
theorem tendsto_ginibre_complexNumberVariance_bulk {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun N : ℕ ↦ 2 / Real.sqrt (N : ℝ) * complexNumberVariance N (ginibrePotential 2) a)
      atTop (𝓝 (2 * a / Real.sqrt Real.pi)) := by
  have h := tendsto_complexNumberVariance_bulk (isSuitablePotential_ginibre two_pos) ha
  simpa only [radialLaplacian_ginibreRadialProfile 2 ha.1.ne',
    show (2 : ℝ) / 2 = 1 by norm_num, mul_one] using h

/-- Symplectic Ginibre ($\beta = 4$, $\Delta Q_{\mathrm{Gin}} = 2$) bulk number-variance limit. -/
theorem tendsto_ginibre_symplecticNumberVariance_bulk {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun N : ℕ ↦
        4 / Real.sqrt (2 * (N : ℝ)) * symplecticNumberVariance N (ginibrePotential 4) a)
      atTop (𝓝 (2 * a / Real.sqrt Real.pi)) := by
  have h := tendsto_symplecticNumberVariance_bulk
    (isSuitablePotential_ginibre (by norm_num : (0 : ℝ) < 4)) ha
  simpa only [radialLaplacian_ginibreRadialProfile 4 ha.1.ne',
    show (4 : ℝ) / 2 = 2 by norm_num, mul_comm (2 : ℝ)] using h

/-- Complex Ginibre ($\beta = 2$, $\Delta Q_{\mathrm{Gin}} = 1$) edge number-variance limit. -/
theorem tendsto_ginibre_complexNumberVariance_edge (S : ℝ) :
    Tendsto (fun N : ℕ ↦
        2 / Real.sqrt (N : ℝ) *
          complexNumberVariance N (ginibrePotential 2) (1 - S / Real.sqrt (2 * (N : ℝ))))
      atTop (𝓝 (2 / Real.sqrt Real.pi * edgeScalingFun S)) := by
  have h := tendsto_complexNumberVariance_edge (isSuitablePotential_ginibre two_pos) S
  simpa only [radialLaplacian_ginibreRadialProfile 2 one_ne_zero,
    show (2 : ℝ) / 2 = 1 by norm_num, mul_one, one_mul] using h

/-- Symplectic Ginibre ($\beta = 4$, $\Delta Q_{\mathrm{Gin}} = 2$) edge number-variance limit. -/
theorem tendsto_ginibre_symplecticNumberVariance_edge (S : ℝ) :
    Tendsto (fun N : ℕ ↦
        4 / Real.sqrt (2 * (N : ℝ)) *
          symplecticNumberVariance N (ginibrePotential 4) (1 - S / Real.sqrt (4 * (N : ℝ))))
      atTop (𝓝 (2 / Real.sqrt Real.pi * edgeScalingFun S)) := by
  have h := tendsto_symplecticNumberVariance_edge
    (isSuitablePotential_ginibre (by norm_num : (0 : ℝ) < 4)) S
  simpa only [radialLaplacian_ginibreRadialProfile 4 one_ne_zero,
    show (4 : ℝ) / 2 = 2 by norm_num,
    show ∀ N : ℕ, (N : ℝ) * 2 = 2 * (N : ℝ) from fun N ↦ mul_comm _ _,
    show ∀ N : ℕ, 2 * 2 * (N : ℝ) = 4 * (N : ℝ) from fun N ↦ by ring] using h

/-! ### 2. Corollary 1.3: $O(N)$ variance bound and convergence in probability -/

private lemma lower_mul_upper_div_sq_le_quarter {N : ℕ} {g : ℝ → EReal} {M : ℕ}
    (h : HasFiniteMoments N M g) {j : ℕ} (hj : j < M) (a : ℝ) :
    lowerTruncMoment N g j a * upperTruncMoment N g j a / planarMoment N g j ^ 2 ≤ 1 / 4 := by
  rcases lt_or_ge a 0 with ha | ha
  · have hzero : lowerTruncMoment N g j a = 0 := by
      rw [lowerTruncMoment_def]
      have hemp : {z : ℂ | ‖z‖ < a} = ∅ := Set.ext fun z ↦ by
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
        exact ha.le.trans (norm_nonneg z)
      rw [hemp, setIntegral_empty]
    rw [hzero, zero_mul, zero_div]
    norm_num
  · have hint := ((hasFiniteMoments_iff N M g).mp h).2 j hj |>.1
    have hpm_ne : planarMoment N g j ≠ 0 := h.planarMoment_ne_zero hj
    have hsum := planarMoment_eq_lowerTruncMoment_add_upperTruncMoment ha hint
    let p : ℝ := lowerTruncMoment N g j a / planarMoment N g j
    let q : ℝ := upperTruncMoment N g j a / planarMoment N g j
    have hpq : p + q = 1 := by
      dsimp only [p, q]
      rw [← add_div, ← hsum, div_self hpm_ne]
    have hid : lowerTruncMoment N g j a * upperTruncMoment N g j a / planarMoment N g j ^ 2 =
        p * q := by
      dsimp only [p, q]; ring
    rw [hid]
    nlinarith [sq_nonneg (p - q), hpq]

/-- Uniform finite-$N$ variance bound $V_N^{(2)}(a) \le N / 4$ for all $a \in \mathbb{R}$. -/
theorem complexNumberVariance_le_natCast_div_four {N : ℕ} {g : ℝ → EReal}
    (h : HasFiniteMoments N N g) (a : ℝ) :
    complexNumberVariance N g a ≤ (N : ℝ) / 4 := by
  rw [complexNumberVariance_eq_sum h a]
  calc
    ∑ j ∈ Finset.range N,
        lowerTruncMoment N g j a * upperTruncMoment N g j a / planarMoment N g j ^ 2
      ≤ ∑ _j ∈ Finset.range N, (1 / 4 : ℝ) :=
        Finset.sum_le_sum fun j hj ↦
          lower_mul_upper_div_sq_le_quarter h (Finset.mem_range.mp hj) a
    _ = (N : ℝ) / 4 := by simp [div_eq_mul_inv]

/-- Uniform finite-$N$ variance bound $V_N^{(4)}(a) \le N / 4$ for all $a \in \mathbb{R}$. -/
theorem symplecticNumberVariance_le_natCast_div_four {N : ℕ} {g : ℝ → EReal}
    (h : HasFiniteMoments N (2 * N) g) (a : ℝ) :
    symplecticNumberVariance N g a ≤ (N : ℝ) / 4 := by
  rw [symplecticNumberVariance_eq_sum h a]
  calc
    ∑ j ∈ Finset.range N,
        lowerTruncMoment N g (2 * j + 1) a * upperTruncMoment N g (2 * j + 1) a /
          planarMoment N g (2 * j + 1) ^ 2
      ≤ ∑ _j ∈ Finset.range N, (1 / 4 : ℝ) :=
        Finset.sum_le_sum fun j hj ↦ by
          have hjN := Finset.mem_range.mp hj
          exact lower_mul_upper_div_sq_le_quarter h (by omega) a
    _ = (N : ℝ) / 4 := by simp [div_eq_mul_inv]

/-- Macroscopic expected-count limit (`\eqref{EN asymp}`, $\beta = 2$): for $a \in (0, 1]$,
$E_N^{(2)}(a) / N \to a g_{\mathrm{lim}}'(a) / 2$. -/
theorem tendsto_complexExpectedCount_div_natCast {gseq : ℕ → ℝ → EReal} {gLim : ℝ → ℝ}
    (h : IsSuitablePotential 2 gseq gLim) {a : ℝ} (ha : a ∈ Set.Ioc (0 : ℝ) 1) :
    Tendsto (fun N : ℕ ↦ complexExpectedCount N (gseq N) a / (N : ℝ))
      atTop (𝓝 (a * deriv gLim a / 2)) := by
  have h1 : IsSuitablePotential (2 * ((1 : ℕ) : ℝ)) gseq gLim := by simpa using h
  refine ((tendsto_momentMeanSum_div_natCast (d := 1) le_rfl h1 ha).congr' ?_).trans_eq
    (by simp)
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [complexExpectedCount_eq_sum (h.hasFiniteMoments hN N) a, momentMeanSum_one]

/-- Macroscopic expected-count limit (`\eqref{EN asymp}`, $\beta = 4$): for $a \in (0, 1]$,
$E_N^{(4)}(a) / N \to a g_{\mathrm{lim}}'(a) / 4$. -/
theorem tendsto_symplecticExpectedCount_div_natCast {gseq : ℕ → ℝ → EReal} {gLim : ℝ → ℝ}
    (h : IsSuitablePotential 4 gseq gLim) {a : ℝ} (ha : a ∈ Set.Ioc (0 : ℝ) 1) :
    Tendsto (fun N : ℕ ↦ symplecticExpectedCount N (gseq N) a / (N : ℝ))
      atTop (𝓝 (a * deriv gLim a / 4)) := by
  have h2 : IsSuitablePotential (2 * ((2 : ℕ) : ℝ)) gseq gLim := by norm_num; exact h
  refine ((tendsto_momentMeanSum_div_natCast (d := 2) (by decide) h2 ha).congr' ?_).trans_eq
    (by norm_num)
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [symplecticExpectedCount_eq_sum (h.hasFiniteMoments hN (2 * N)) a, momentMeanSum_two]

private lemma isFiniteMeasure_of_prob {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (h : IsProbabilityMeasure μ) : IsFiniteMeasure μ :=
  ⟨by rw [h.measure_univ]; exact ENNReal.one_lt_top⟩

private lemma tendstoInProb_div_of_variance_bound
    {P : (N : ℕ) → Measure (Fin N → ℂ)} {X : (N : ℕ) → (Fin N → ℂ) → ℝ} {m : ℝ}
    (hP : ∀ N ≥ 1, IsProbabilityMeasure (P N)) (hLp : ∀ N ≥ 1, MemLp (X N) 2 (P N))
    (hvar : ∀ N ≥ 1, ProbabilityTheory.variance (X N) (P N) ≤ (N : ℝ) / 4)
    (hmean : Tendsto (fun N : ℕ ↦ (∫ z, X N z ∂P N) / (N : ℝ)) atTop (𝓝 m)) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun N : ℕ ↦ P N {z | ε ≤ |X N z / (N : ℝ) - m|}) atTop (𝓝 0) := by
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  have hbound_real : Tendsto (fun N : ℕ ↦ 1 / (4 * (N : ℝ) * (ε / 2) ^ 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)).atTop_mul_const
        (sq_pos_of_pos hε2))
  have hbound_enn : Tendsto
      (fun N : ℕ ↦ ENNReal.ofReal (1 / (4 * (N : ℝ) * (ε / 2) ^ 2))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hbound_real
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound_enn
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [eventually_ge_atTop 1,
    hmean.eventually (Metric.ball_mem_nhds m hε2)] with N hN hm_ball
  have hfin : IsFiniteMeasure (P N) := isFiniteMeasure_of_prob (hP N hN)
  have hNR_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let Y : (Fin N → ℂ) → ℝ := fun z ↦ X N z / (N : ℝ)
  have hY_Lp : MemLp Y 2 (P N) := by
    simpa [Y, div_eq_mul_inv, mul_comm] using (hLp N hN).const_mul ((N : ℝ)⁻¹)
  have hY_int : (∫ z, Y z ∂P N) = (∫ z, X N z ∂P N) / (N : ℝ) := integral_div (N : ℝ) (X N)
  have hY_var : ProbabilityTheory.variance Y (P N) ≤ 1 / (4 * (N : ℝ)) := by
    have hv : ProbabilityTheory.variance Y (P N) =
        ProbabilityTheory.variance (X N) (P N) * ((N : ℝ)⁻¹) ^ 2 := by
      simpa [Y, div_eq_mul_inv] using variance_mul_const ((N : ℝ)⁻¹) (X N) (P N)
    rw [hv]
    refine (mul_le_mul_of_nonneg_right (hvar N hN) (sq_nonneg _)).trans_eq ?_
    field_simp [hNR_pos.ne']
  have hm_dist : |(∫ z, X N z ∂P N) / (N : ℝ) - m| < ε / 2 := by
    simpa [Real.dist_eq] using hm_ball
  have hsub : {z | ε ≤ |Y z - m|} ⊆ {z | ε / 2 ≤ |Y z - ∫ w, Y w ∂P N|} := by
    intro z hz
    rw [mem_ofPred_eq] at hz ⊢; rw [hY_int]
    have htri := abs_sub_le (Y z) ((∫ w, X N w ∂P N) / (N : ℝ)) m
    linarith
  have hcheb := (measure_mono hsub).trans (@meas_ge_le_variance_div_sq _ _ _ hfin Y hY_Lp _ hε2)
  exact hcheb.trans (ENNReal.ofReal_le_ofReal
    ((div_le_div_of_nonneg_right hY_var (sq_nonneg _)).trans_eq (by ring)))

/-- Corollary 1.3 ($\beta = 2$, per-$N$): for $a \in (0, 1]$, $\mathcal{N}_a / N \to
a g_{\mathrm{lim}}'(a) / 2$ in probability as $N \to \infty$. -/
theorem tendstoInProb_complexDiscCount_div {gseq : ℕ → ℝ → EReal} {gLim : ℝ → ℝ}
    (h : IsSuitablePotential 2 gseq gLim) {a : ℝ} (ha : a ∈ Set.Ioc (0 : ℝ) 1) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun N : ℕ ↦
        complexCoulombMeasure N (gseq N)
          {z | ε ≤ |discCount N a z / (N : ℝ) - a * deriv gLim a / 2|})
        atTop (𝓝 0) :=
  tendstoInProb_div_of_variance_bound
    (fun N hN ↦ isProbabilityMeasure_complexCoulombMeasure (h.hasFiniteMoments hN N))
    (fun N hN ↦ @memLp_discCount N a 2 _
      (isFiniteMeasure_of_prob
        (isProbabilityMeasure_complexCoulombMeasure (h.hasFiniteMoments hN N))))
    (fun N hN ↦ by
      rw [← complexNumberVariance_def]
      exact complexNumberVariance_le_natCast_div_four (h.hasFiniteMoments hN N) a)
    (by simpa only [← complexExpectedCount_def] using tendsto_complexExpectedCount_div_natCast h ha)

/-- Corollary 1.3 ($\beta = 4$, per-$N$): for $a \in (0, 1]$, $\mathcal{N}_a / N \to
a g_{\mathrm{lim}}'(a) / 4$ in probability as $N \to \infty$. -/
theorem tendstoInProb_symplecticDiscCount_div {gseq : ℕ → ℝ → EReal} {gLim : ℝ → ℝ}
    (h : IsSuitablePotential 4 gseq gLim) {a : ℝ} (ha : a ∈ Set.Ioc (0 : ℝ) 1) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun N : ℕ ↦
        symplecticCoulombMeasure N (gseq N)
          {z | ε ≤ |discCount N a z / (N : ℝ) - a * deriv gLim a / 4|})
        atTop (𝓝 0) :=
  tendstoInProb_div_of_variance_bound
    (fun N hN ↦ isProbabilityMeasure_symplecticCoulombMeasure (h.hasFiniteMoments hN (2 * N)))
    (fun N hN ↦ @memLp_discCount N a 2 _
      (isFiniteMeasure_of_prob
        (isProbabilityMeasure_symplecticCoulombMeasure (h.hasFiniteMoments hN (2 * N)))))
    (fun N hN ↦ by
      rw [← symplecticNumberVariance_def]
      exact symplecticNumberVariance_le_natCast_div_four (h.hasFiniteMoments hN (2 * N)) a)
    (by
      simpa only [← symplecticExpectedCount_def] using
        tendsto_symplecticExpectedCount_div_natCast h ha)

private lemma tendstoInMeasure_discCount_div {P : (N : ℕ) → Measure (Fin N → ℂ)}
    (hP : ∀ N ≥ 1, IsProbabilityMeasure (P N)) {a m : ℝ}
    (hprob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun N : ℕ ↦ P N {z | ε ≤ |discCount N a z / (N : ℝ) - m|}) atTop (𝓝 0)) :
    TendstoInMeasure (Measure.infinitePi (fun N : ℕ ↦ P (N + 1)))
      (fun (N : ℕ) (x : ∀ k : ℕ, Fin (k + 1) → ℂ) ↦
        discCount (N + 1) a (x N) / ((N + 1 : ℕ) : ℝ))
      atTop (fun _ ↦ m) := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  have hμ : ∀ N : ℕ, IsProbabilityMeasure (P (N + 1)) := fun N ↦ hP (N + 1) (by omega)
  refine ((hprob ε hε).comp (tendsto_add_atTop_nat 1)).congr fun N ↦ ?_
  dsimp only [Function.comp_apply]
  let S : Set (Fin (N + 1) → ℂ) :=
    {z | ε ≤ |discCount (N + 1) a z / ((N + 1 : ℕ) : ℝ) - m|}
  have hS_meas : MeasurableSet S :=
    measurableSet_Ici.preimage (((measurable_discCount (N + 1) a).div_const _).sub_const _).norm
  have hmap := congrArg (fun ν : Measure (Fin (N + 1) → ℂ) ↦ ν S)
    (@Measure.infinitePi_map_eval ℕ (fun k ↦ Fin (k + 1) → ℂ) _ (fun k ↦ P (k + 1)) hμ N)
  rw [Measure.map_apply (measurable_pi_apply N) hS_meas] at hmap
  simpa [S, Real.norm_eq_abs] using hmap.symm

/-- Corollary 1.3 ($\beta = 2$, canonical `TendstoInMeasure`): on the infinite product space
`Measure.infinitePi (fun N : ℕ ↦ complexCoulombMeasure (N + 1) (gseq (N + 1)))`, the rescaled
disc counts converge in measure to $a g_{\mathrm{lim}}'(a) / 2$. -/
theorem tendstoInMeasure_complexDiscCount_div {gseq : ℕ → ℝ → EReal} {gLim : ℝ → ℝ}
    (h : IsSuitablePotential 2 gseq gLim) {a : ℝ} (ha : a ∈ Set.Ioc (0 : ℝ) 1) :
    TendstoInMeasure
      (Measure.infinitePi (fun N : ℕ ↦ complexCoulombMeasure (N + 1) (gseq (N + 1))))
      (fun (N : ℕ) (x : ∀ k : ℕ, Fin (k + 1) → ℂ) ↦
        discCount (N + 1) a (x N) / ((N + 1 : ℕ) : ℝ))
      atTop (fun _ ↦ a * deriv gLim a / 2) :=
  tendstoInMeasure_discCount_div
    (fun N hN ↦ isProbabilityMeasure_complexCoulombMeasure (h.hasFiniteMoments hN N))
    (tendstoInProb_complexDiscCount_div h ha)

/-- Corollary 1.3 ($\beta = 4$, canonical `TendstoInMeasure`): on the infinite product space
`Measure.infinitePi (fun N : ℕ ↦ symplecticCoulombMeasure (N + 1) (gseq (N + 1)))`, the rescaled
disc counts converge in measure to $a g_{\mathrm{lim}}'(a) / 4$. -/
theorem tendstoInMeasure_symplecticDiscCount_div {gseq : ℕ → ℝ → EReal} {gLim : ℝ → ℝ}
    (h : IsSuitablePotential 4 gseq gLim) {a : ℝ} (ha : a ∈ Set.Ioc (0 : ℝ) 1) :
    TendstoInMeasure
      (Measure.infinitePi (fun N : ℕ ↦ symplecticCoulombMeasure (N + 1) (gseq (N + 1))))
      (fun (N : ℕ) (x : ∀ k : ℕ, Fin (k + 1) → ℂ) ↦
        discCount (N + 1) a (x N) / ((N + 1 : ℕ) : ℝ))
      atTop (fun _ ↦ a * deriv gLim a / 4) :=
  tendstoInMeasure_discCount_div
    (fun N hN ↦ isProbabilityMeasure_symplecticCoulombMeasure (h.hasFiniteMoments hN (2 * N)))
    (tendstoInProb_symplecticDiscCount_div h ha)

/-! ### 3. Edge convergence-rate counterexample (`erratum_suitablePotential_rate`) -/

/-- Counterexample radial potential $g_N(r) = (1 + N^{-1/4}) r^2$ satisfying every condition of
literal Definition 1.1 while failing Theorem 1.2 (ii) at $\mathcal{S} = 0$. -/
def erratumPotential (N : ℕ) (r : ℝ) : EReal :=
  (((1 + (N : ℝ) ^ (-(1 / 4 : ℝ))) * r ^ 2 : ℝ) : EReal)

theorem erratumPotential_def (N : ℕ) (r : ℝ) :
    erratumPotential N r = (((1 + (N : ℝ) ^ (-(1 / 4 : ℝ))) * r ^ 2 : ℝ) : EReal) := by rfl

private lemma erratumPotential_eq_ginibrePotential (N : ℕ) :
    erratumPotential N = ginibrePotential (2 * (1 + (N : ℝ) ^ (-(1 / 4 : ℝ)))) := by
  ext r
  rw [erratumPotential_def, ginibrePotential_def, ginibreRadialProfile_def]
  congr 1; ring

private lemma regularizedUpperGamma_nat_mono_left {j N : ℕ} (hj : 1 ≤ j) (hjn : j ≤ N)
    {x : ℝ} (hx : 0 ≤ x) :
    Real.regularizedUpperGamma (j : ℝ) x ≤ Real.regularizedUpperGamma (N : ℝ) x := by
  have hj0 : j ≠ 0 := by omega
  have hN0 : N ≠ 0 := by omega
  rw [Real.regularizedUpperGamma_natCast hj0 hx, Real.regularizedUpperGamma_natCast hN0 hx]
  refine mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hjn) fun _ _ _ ↦ by positivity)
    (Real.exp_pos _).le

private lemma log_one_add_sub_le_neg_sq_div_four {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Real.log (1 + u) - u ≤ -u ^ 2 / 4 := by
  let ψ : ℝ → ℝ := fun t ↦ Real.log (1 + t) - t + t ^ 2 / 4
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt ψ (1 / (1 + t) - 1 + t / 2) t := fun t ht ↦ by
    have h1t : (1 + t : ℝ) ≠ 0 := by linarith [ht.1]
    have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) (1 / (1 + t)) t := by
      simpa using ((hasDerivAt_id t).const_add 1).log h1t
    have hpow : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 4) (t / 2) t := by
      simpa using ((hasDerivAt_pow 2 t).div_const 4).congr_deriv (by ring)
    exact (hlog.sub (hasDerivAt_id t)).add hpow
  have hanti : AntitoneOn ψ (Icc 0 1) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        have htI := interior_subset ht
        rw [(hderiv t htI).deriv]
        have h1t : 1 + t ≠ 0 := by linarith [htI.1]
        have hpos : 0 < 2 * (1 + t) := by linarith [htI.1]
        have heq : 1 / (1 + t) - 1 + t / 2 = t * (t - 1) / (2 * (1 + t)) := by
          field_simp [hpos.ne', h1t]; ring
        rw [heq]
        exact div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos htI.1 (by linarith [htI.2])) hpos.le
  have hle := hanti (left_mem_Icc.mpr zero_le_one) ⟨hu0, hu1⟩ hu0
  have hψ0 : Real.log (1 + 0) - 0 + 0 ^ 2 / 4 = 0 := by simp
  dsimp only [ψ] at hle
  linarith [hψ0]

/-- **Erratum 1 Counterexample (`arXiv:2206.08815v2`, Definition 1.1 & Theorem 1.2 (ii))**:
`erratumPotential N r = (((1 + N ^ (-1/4)) * r ^ 2 : ℝ) : EReal)` satisfies every condition of
literal Definition 1.1 smoothly on $(0, \infty)$ with $g_N \to g_{\mathrm{Gin}}$ locally uniformly
in $C^\infty$, yet at $\mathcal{S} = 0$ ($a = 1$) the rescaled variance converges to $0$ instead of
$1 / \sqrt{\pi}$, showing that `IsSuitablePotential` requires a rate condition
$g'_N - g' = o(N^{-1/2})$ at the edge. -/
theorem erratum_suitablePotential_rate :
    let gN : ℕ → ℝ → ℝ := fun N r ↦ (1 + (N : ℝ) ^ (-(1 / 4 : ℝ))) * r ^ 2
    let gLim : ℝ → ℝ := ginibreRadialProfile 2
    (∀ N ≥ 1, ∀ r : ℝ, erratumPotential N r = (gN N r : EReal)) ∧
    (∀ N ≥ 1, Tendsto (fun r : ℝ ↦ gN N r / Real.log r) atTop atTop) ∧
    (∀ N ≥ 1, ContDiffOn ℝ 2 (gN N) (Set.Ioi 0) ∧ ContDiff ℝ ⊤ (gN N)) ∧
    (∀ N ≥ 1, ∀ r ∈ Set.Ioi (0 : ℝ), 0 < radialLaplacian (gN N) r) ∧
    (∀ N ≥ 1, StrictMonoOn (fun r : ℝ ↦ r * deriv (gN N) r) (Set.Ioi 0)) ∧
    (∀ r ∈ Set.Ioi (0 : ℝ), 0 < radialLaplacian gLim r) ∧
    (Tendsto (fun r : ℝ ↦ r * deriv gLim r) (𝓝[>] 0) (𝓝 0) ∧ deriv gLim 1 = 2) ∧
    (∀ k : ℕ, ∀ r₁ r₂ : ℝ,
      TendstoUniformlyOn (fun (N : ℕ) (r : ℝ) ↦ iteratedDeriv k (gN N) r)
        (iteratedDeriv k gLim) atTop (Set.Icc r₁ r₂)) ∧
    (∀ N M : ℕ, 1 ≤ N → HasFiniteMoments N M (erratumPotential N)) ∧
    Tendsto (fun N : ℕ ↦
      2 / Real.sqrt ((N : ℝ) * radialLaplacian gLim 1) *
        complexNumberVariance N (erratumPotential N) 1) atTop (𝓝 0) ∧
    (2 / Real.sqrt Real.pi * edgeScalingFun 0 = 1 / Real.sqrt Real.pi ∧
      (1 / Real.sqrt Real.pi : ℝ) ≠ 0) ∧
    ¬ IsSuitablePotential 2 erratumPotential gLim := by
  intro gN gLim
  have hgLim_eq : ∀ r : ℝ, gLim r = r ^ 2 := fun r ↦ by
    dsimp [gLim]; rw [ginibreRadialProfile_def]; ring
  have hc_pos (N : ℕ) : 0 < 1 + (N : ℝ) ^ (-(1 / 4 : ℝ)) := by positivity
  have hβ_pos (N : ℕ) : 0 < 2 * (1 + (N : ℝ) ^ (-(1 / 4 : ℝ))) := by positivity
  have hgN_eq (N : ℕ) : gN N = ginibreRadialProfile (2 * (1 + (N : ℝ) ^ (-(1 / 4 : ℝ)))) := by
    ext r; dsimp [gN]; rw [ginibreRadialProfile_def]; ring
  have hc_gLim (N : ℕ) : gN N = fun r ↦ (1 + (N : ℝ) ^ (-(1 / 4 : ℝ))) * gLim r := by
    ext r; dsimp [gN]; rw [hgLim_eq]
  have hcd_Lim : ContDiff ℝ ⊤ gLim := by
    rw [show gLim = fun r : ℝ ↦ r ^ 2 from funext hgLim_eq]; fun_prop
  have hcd_N (N : ℕ) : ContDiff ℝ ⊤ (gN N) := by dsimp [gN]; fun_prop
  have hlap1 : radialLaplacian gLim 1 = 1 := by
    dsimp [gLim]; rw [radialLaplacian_ginibreRadialProfile 2 one_ne_zero]; norm_num
  have h_edge0 : 2 / Real.sqrt Real.pi * edgeScalingFun 0 = 1 / Real.sqrt Real.pi ∧
      (1 / Real.sqrt Real.pi : ℝ) ≠ 0 := by
    rw [edgeScalingFun_zero]
    exact ⟨by ring, one_div_ne_zero (Real.sqrt_pos.mpr Real.pi_pos).ne'⟩
  have h_vanish : Tendsto (fun N : ℕ ↦
      2 / Real.sqrt ((N : ℝ) * radialLaplacian gLim 1) *
        complexNumberVariance N (erratumPotential N) 1) atTop (𝓝 0) := by
    rw [hlap1]
    have hlim_env : Tendsto (fun N : ℕ ↦
        2 * Real.sqrt (N : ℝ) * Real.exp (-Real.sqrt (N : ℝ) / 4)) atTop (𝓝 0) := by
      have hsq_top : Tendsto (fun N : ℕ ↦ Real.sqrt (N : ℝ) / 4) atTop atTop :=
        (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).atTop_div_const
          (by norm_num)
      have h0 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hsq_top).const_mul 8
      rw [mul_zero] at h0
      refine h0.congr fun N ↦ ?_
      simp only [Function.comp_apply, pow_one, neg_div]; ring
    refine squeeze_zero' ?_ ?_ hlim_env
    · filter_upwards [eventually_ge_atTop 1] with N _
      rw [complexNumberVariance_def]; exact mul_nonneg (by positivity) (variance_nonneg _ _)
    · filter_upwards [eventually_ge_atTop 1] with N hN
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have hNR_pos : (0 : ℝ) < (N : ℝ) := zero_lt_one.trans_le hN1
      have hsq_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNR_pos
      let xN : ℝ := (N : ℝ) ^ (-(1 / 4 : ℝ))
      have hxN_pos : 0 < xN := Real.rpow_pos_of_pos hNR_pos _
      have hxN_le1 : xN ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num)
      have hlog_bound : Real.log (1 + xN) - xN ≤ -xN ^ 2 / 4 :=
        log_one_add_sub_le_neg_sq_div_four hxN_pos.le hxN_le1
      have hNx2 : (N : ℝ) * (-xN ^ 2 / 4) = -Real.sqrt (N : ℝ) / 4 := by
        have hx2 : xN ^ 2 = (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
          dsimp [xN]; rw [← Real.rpow_natCast, ← Real.rpow_mul hNR_pos.le]; norm_num
        have hsqrt : (N : ℝ) * (N : ℝ) ^ (-(1 / 2 : ℝ)) = Real.sqrt (N : ℝ) := by
          rw [Real.sqrt_eq_rpow]
          calc
            (N : ℝ) * (N : ℝ) ^ (-(1 / 2 : ℝ)) =
                (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by rw [Real.rpow_one]
            _ = (N : ℝ) ^ ((1 : ℝ) + -(1 / 2 : ℝ)) := (Real.rpow_add hNR_pos _ _).symm
            _ = (N : ℝ) ^ (1 / 2 : ℝ) := by norm_num
        rw [hx2]; linear_combination -(1 / 4 : ℝ) * hsqrt
      have hQ_bound : Real.regularizedUpperGamma (N : ℝ) ((N : ℝ) * (1 + xN)) ≤
          Real.exp (-Real.sqrt (N : ℝ) / 4) :=
        (regularizedUpperGamma_mul_one_add_le_exp hN hxN_pos).trans
          (Real.exp_le_exp.mpr (by nlinarith [hlog_bound, hNx2]))
      have hfm := hasFiniteMoments_ginibre (hβ_pos N) hN N
      rw [← erratumPotential_eq_ginibrePotential N] at hfm
      have hvar_eq : complexNumberVariance N (erratumPotential N) 1 =
          ∑ j ∈ Finset.range N,
            TauCeti.regularizedGamma ((j + 1 : ℕ) : ℝ) ((N : ℝ) * (1 + xN)) *
              Real.regularizedUpperGamma ((j + 1 : ℕ) : ℝ) ((N : ℝ) * (1 + xN)) := by
        rw [complexNumberVariance_eq_sum hfm 1]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [sq, mul_div_mul_comm, erratumPotential_eq_ginibrePotential N,
          lowerTruncMoment_div_planarMoment_ginibre hN (hβ_pos N) j zero_le_one,
          upperTruncMoment_div_planarMoment_ginibre hN (hβ_pos N) j zero_le_one]
        have hc_arg : 2 * (1 + xN) / 2 * (N : ℝ) * (1 : ℝ) ^ 2 = (N : ℝ) * (1 + xN) := by
          dsimp [xN]; ring
        rw [hc_arg]; norm_cast
      have hvar_le : complexNumberVariance N (erratumPotential N) 1 ≤
          (N : ℝ) * Real.exp (-Real.sqrt (N : ℝ) / 4) := by
        rw [hvar_eq]
        refine (Finset.sum_le_sum (g := fun _ ↦ Real.exp (-Real.sqrt (N : ℝ) / 4))
          fun j hj ↦ ?_).trans_eq (by simp)
        have hP := TauCeti.regularizedGamma_le_one ((j + 1 : ℕ) : ℝ) ((N : ℝ) * (1 + xN))
        have hQnn := Real.regularizedUpperGamma_nonneg ((j + 1 : ℕ) : ℝ) ((N : ℝ) * (1 + xN))
        exact (mul_le_of_le_one_left hQnn hP).trans
          ((regularizedUpperGamma_nat_mono_left (Nat.succ_pos j) (Finset.mem_range.mp hj)
            (by positivity)).trans hQ_bound)
      rw [mul_one]
      refine (mul_le_mul_of_nonneg_left hvar_le (by positivity)).trans_eq ?_
      have hsq := Real.mul_self_sqrt hNR_pos.le
      field_simp [hsq_pos.ne']; nlinarith
  refine ⟨fun _ _ _ ↦ rfl, fun N _ ↦ ?_,
      fun N _ ↦ ⟨((hcd_N N).of_le (by simp)).contDiffOn, hcd_N N⟩,
      fun N _ r hr ↦ ?_, fun N _ ↦ ?_, fun r hr ↦ ?_, ⟨?_, ?_⟩, fun k r₁ r₂ ↦ ?_,
      fun N M hN ↦ ?_, h_vanish, h_edge0, fun hsuit ↦ ?_⟩
  · refine tendsto_atTop_mono' atTop ?_ (tendsto_id.const_mul_atTop (hc_pos N))
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with r hr1
    have hlog_pos : 0 < Real.log r := Real.log_pos hr1
    have hlog_le : Real.log r ≤ r :=
      (Real.log_le_sub_one_of_pos (zero_lt_one.trans hr1)).trans (by linarith)
    dsimp only [gN, id_eq]; rw [le_div_iff₀ hlog_pos]
    exact (mul_le_mul_of_nonneg_left hlog_le (by positivity)).trans_eq (by ring)
  · rw [hgN_eq N, radialLaplacian_ginibreRadialProfile _ (mem_Ioi.mp hr).ne']; linarith [hc_pos N]
  · have hder : ∀ r : ℝ, deriv (gN N) r = 2 * (1 + (N : ℝ) ^ (-(1 / 4 : ℝ))) * r := fun r ↦
      (((hasDerivAt_pow 2 r).const_mul _).congr_deriv (by ring)).deriv
    intro x hx y hy hxy
    simp_rw [hder]
    have hx0 : 0 < x := mem_Ioi.mp hx
    nlinarith [hc_pos N, mul_pos (hc_pos N) (by nlinarith [hx0, hxy] : 0 < y * y - x * x)]
  · dsimp [gLim]; rw [radialLaplacian_ginibreRadialProfile 2 (mem_Ioi.mp hr).ne']; norm_num
  · have hder : deriv gLim = fun r : ℝ ↦ 2 * r := by
      rw [show gLim = fun x ↦ x ^ 2 from funext hgLim_eq]
      exact funext fun r ↦ ((hasDerivAt_pow 2 r).congr_deriv (by ring)).deriv
    have hlim : Tendsto (fun r : ℝ ↦ r * deriv gLim r) (𝓝 0) (𝓝 0) := by
      rw [hder]; simpa using (by fun_prop : Continuous fun r : ℝ ↦ r * (2 * r)).tendsto 0
    exact hlim.mono_left nhdsWithin_le_nhds
  · rw [show gLim = fun r : ℝ ↦ r ^ 2 from funext hgLim_eq]; simp
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    rcases lt_or_ge r₂ r₁ with hr | hr
    · exact Eventually.of_forall fun N r hr_mem ↦
        absurd (hr_mem.1.trans hr_mem.2) (not_le_of_gt hr)
    · obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (hcd_Lim.continuous_iteratedDeriv k le_top).continuousOn
      have hlim_rpow : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-(1 / 4 : ℝ)) * (M + 1)) atTop (𝓝 0) := by
        simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4) |>.comp
          (tendsto_natCast_atTop_atTop (R := ℝ))).mul_const (M + 1)
      filter_upwards [hlim_rpow.eventually (eventually_lt_nhds hε)] with N hN r hr_mem
      have hdiff : iteratedDeriv k (gN N) r - iteratedDeriv k gLim r =
          (N : ℝ) ^ (-(1 / 4 : ℝ)) * iteratedDeriv k gLim r := by
        rw [hc_gLim N, iteratedDeriv_const_mul_field (1 + (N : ℝ) ^ (-(1 / 4 : ℝ))) gLim]; ring
      rw [Real.dist_eq, abs_sub_comm, hdiff, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _)]
      have hbound : |iteratedDeriv k gLim r| ≤ M := by simpa [Real.norm_eq_abs] using hM r hr_mem
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by linarith)
        (Real.rpow_nonneg (Nat.cast_nonneg N) _)) hN
  · rw [erratumPotential_eq_ginibrePotential N]; exact hasFiniteMoments_ginibre (hβ_pos N) hN M
  · have hedge := tendsto_complexNumberVariance_edge hsuit 0
    simp only [zero_div, sub_zero] at hedge
    exact h_edge0.2 (h_edge0.1.symm.trans (tendsto_nhds_unique hedge h_vanish))

end Papers.arxiv_2206_08815

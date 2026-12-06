module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Azam Imomov, "On conditioned limit
   structure of the Markov branching process without finite second moment", arXiv:2201.01941v1,
   https://arxiv.org/abs/2201.01941. Original paper copyright (c) 2021 Imomov A.A, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2201_01941.MarkovQProcess

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Kolmogorov Differential Equations and Uniqueness of the Markov Q-Process

This module formalizes the second half of Section 4.1 (`main.tex` lines 1095–1228,
Eqs. (4.9)–(4.14), Theorem 14, and its Corollary) of Azam A. Imomov's paper *"On conditioned limit
structure of the Markov Branching Process without finite second moment"* (`arXiv:2201.01941v1`),
under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2201.01941».mqpQMatrixPGF`, `Papers.«arxiv-2201.01941».mqpTimeDerivPGF`,
  `Papers.«arxiv-2201.01941».mqpAuxGenerator`,
  `Papers.«arxiv-2201.01941».mqpAuxGenerator_eq_mbpScaledInfinitesimalPGF`,
  `Papers.«arxiv-2201.01941».mqpQMatrixPGF_eq`,
  `Papers.«arxiv-2201.01941».mqpQMatrixPGF_eq_mqpTimeDerivPGF_zero`,
  `Papers.«arxiv-2201.01941».mqpAuxGenerator_printed_formula_counterexample`,
  `Papers.«arxiv-2201.01941».mqpTimeDerivPGF_eq`,
  `Papers.«arxiv-2201.01941».hasDerivWithinAt_mqpPGF_Ici`.
- `Papers.«arxiv-2201.01941».mqpSinglePGF_zero_time`,
  `Papers.«arxiv-2201.01941».hasDerivWithinAt_mqpSinglePGF_zero`,
  `Papers.«arxiv-2201.01941».mqpSinglePGF_add`,
  `Papers.«arxiv-2201.01941».mqpSinglePGF_eq_exp_integral`,
  `Papers.«arxiv-2201.01941».mqpPGF_eq_exp_integral`,
  `Papers.«arxiv-2201.01941».corollary_mqpSinglePGF_ode_iff`,
  `Papers.«arxiv-2201.01941».corollary_mqpSinglePGF_ode_iff_zero_counterexample`,
  `Papers.«arxiv-2201.01941».eq_mqpSinglePGF_of_hasDerivWithinAt`,
  `Papers.«arxiv-2201.01941».tendstoUniformlyOn_slope_mqpSinglePGF`,
  `Papers.«arxiv-2201.01941».eq_mqpTransitionProb_of_backward_kolmogorov`,
  `Papers.«arxiv-2201.01941».theorem14`.

## Source correspondence

- `main.tex` (`arXiv:2201.01941v1`), Section 4.1–4.2 (opening):
  - Generator generating functions and Eq. (4.9): `mqpQMatrixPGF`, `mqpQMatrixPGF_def`,
    `mqpQMatrixPGF_zero_left`, `mqpQMatrixPGF_zero_right`, `mqpTimeDerivPGF`,
    `mqpTimeDerivPGF_def`, `mqpTimeDerivPGF_zero_right`, `mqpAuxGenerator`,
    `mqpAuxGenerator_def`, `mqpAuxGenerator_zero`,
    `mqpAuxGenerator_eq_mbpScaledInfinitesimalPGF`, `mqpQMatrixPGF_eq`,
    `mqpQMatrixPGF_eq_mqpTimeDerivPGF_zero`, `mqpAuxGenerator_printed_formula_counterexample`,
    `mqpTimeDerivPGF_eq`, `hasDerivWithinAt_mqpPGF_Ici`.
  - Theorem 14, Eqs. (4.10)–(4.14), and Corollary: `mqpSinglePGF_zero_time`,
    `mqpSinglePGF_eq_exp_integral`, `mqpPGF_eq_exp_integral`,
    `hasDerivWithinAt_mqpSinglePGF_Ici`, `hasDerivWithinAt_mqpSinglePGF_zero`,
    `mqpSinglePGF_add`, `corollary_mqpSinglePGF_ode_iff`,
    `corollary_mqpSinglePGF_ode_iff_zero_counterexample`,
    `eq_mqpSinglePGF_of_hasDerivWithinAt`, `tendstoUniformlyOn_slope_mqpSinglePGF`,
    `eq_mqpTransitionProb_of_backward_kolmogorov`, `theorem14`.

## Formalization notes

- In the unnumbered display for $m(s)$ preceding Eq. (4.9) (`main.tex` lines 1107–1123),
  omitting the single-death rate $q_{i, i - 1} = (i - 1) q^{-1} a_0$ from Eq. (4.6) drops the
  constant term $a_0 / q$ from $m(s)$; the exact auxiliary generator is
  $m_{\mathrm{true}}(s) = a_0 / q + s \ln \beta + \int_0^s h(x)\,dx = \widehat{f}(s)$
  (`mqpAuxGenerator`, with `mqpAuxGenerator_printed_formula_counterexample` refuting the
  constant-free expression on `binaryMBPRates 2 1` at $i = 2, s = 1 / 2$), leaving $i = 1$
  (Eq. (4.10)) unchanged since $(i - 1) = 0$.
- In the Corollary to Theorem 14 (`main.tex` lines 1207–1215), Eq. (4.13) writes
  $\int_0^t h(\widehat{F}(\tau; s))\,d\tau = \ln(G(t; s) / s)$ without excluding $s = 0$, where
  $G(t; 0) / 0$ is $0 / 0$ and $G_{\mathrm{cand}} \equiv 0$ solves Eq. (4.10) while
  $\int_0^t h(\widehat{F}(\tau; 0))\,d\tau = \ln \mathcal{Q}_{11}(t) < 0$ for $t > 0$
  (`corollary_mqpSinglePGF_ode_iff` on $s \in (0, 1)$, with
  `corollary_mqpSinglePGF_ode_iff_zero_counterexample` witnessing the failure at $s = 0, t = 1$).
  Similarly, Eqs. (4.9) (`mqpTimeDerivPGF_eq`) and (4.12) (`mqpSinglePGF_add`) carry a $0 / 0$
  removable singularity at $(t, s) = (0, 0)$ where $\widehat{F}(0; 0) = 0$.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology Asymptotics

namespace Papers.arxiv_2201_01941

/-! ### 1. Generator generating functions and Eq. (4.9) -/

/-- Generating function $\mathcal{G}_i(s) = \sum_{j = 0}^\infty q_{ij} s^j$ of the $i$-th row of
the MQP q-matrix. -/
noncomputable def mqpQMatrixPGF (a : ℕ → ℝ) (i : ℕ) (s : ℝ) : ℝ :=
  ∑' j : ℕ, mqpQMatrix a i j * s ^ j

/-- Definitional unfolding of `mqpQMatrixPGF`. -/
theorem mqpQMatrixPGF_def (a : ℕ → ℝ) (i : ℕ) (s : ℝ) :
    mqpQMatrixPGF a i s = ∑' j : ℕ, mqpQMatrix a i j * s ^ j := by rfl

@[simp, grind =]
theorem mqpQMatrixPGF_zero_left (a : ℕ → ℝ) (s : ℝ) : mqpQMatrixPGF a 0 s = 0 := by
  simp [mqpQMatrixPGF]

@[simp]
theorem mqpQMatrixPGF_zero_right (a : ℕ → ℝ) (i : ℕ) : mqpQMatrixPGF a i 0 = 0 := by
  rw [mqpQMatrixPGF]
  convert (tsum_zero : (∑' _ : ℕ, (0 : ℝ)) = 0) with j
  rcases eq_or_ne j 0 with rfl | hj
  · simp
  · simp [zero_pow hj]

/-- Time-derivative generating function
$\mathcal{G}_i(t; s) = \sum_{j = 0}^\infty \mathcal{Q}'_{ij}(t) s^j$. -/
noncomputable def mqpTimeDerivPGF (a : ℕ → ℝ) (i : ℕ) (t s : ℝ) : ℝ :=
  ∑' j : ℕ, derivWithin (mqpTransitionProb a i j) (Ici 0) t * s ^ j

/-- Definitional unfolding of `mqpTimeDerivPGF`. -/
theorem mqpTimeDerivPGF_def (a : ℕ → ℝ) (i : ℕ) (t s : ℝ) :
    mqpTimeDerivPGF a i t s =
      ∑' j : ℕ, derivWithin (mqpTransitionProb a i j) (Ici 0) t * s ^ j := by rfl

@[simp]
theorem mqpTimeDerivPGF_zero_right (a : ℕ → ℝ) (i : ℕ) (t : ℝ) :
    mqpTimeDerivPGF a i t 0 = 0 := by
  rw [mqpTimeDerivPGF]
  convert (tsum_zero : (∑' _ : ℕ, (0 : ℝ)) = 0) with j
  rcases eq_or_ne j 0 with rfl | hj
  · simp [show mqpTransitionProb a i 0 = Function.const ℝ 0 from
      funext (mqpTransitionProb_zero_right a i)]
  · simp [zero_pow hj]

/-- Repaired auxiliary generator
$m(s) = \frac{a_0}{q} + s \ln \beta + \int_0^s h(x)\,dx$ incorporating the $j = i - 1$ death
transition. -/
noncomputable def mqpAuxGenerator (a : ℕ → ℝ) (s : ℝ) : ℝ :=
  a 0 / mbpExtinctionProb a + s * Real.log (mbpDecayBase a) +
    ∫ x in (0 : ℝ)..s, mqpReducedInfinitesimalPGF a x

/-- Definitional unfolding of `mqpAuxGenerator`. -/
theorem mqpAuxGenerator_def (a : ℕ → ℝ) (s : ℝ) :
    mqpAuxGenerator a s =
      a 0 / mbpExtinctionProb a + s * Real.log (mbpDecayBase a) +
        ∫ x in (0 : ℝ)..s, mqpReducedInfinitesimalPGF a x := by rfl

@[simp]
theorem mqpAuxGenerator_zero (a : ℕ → ℝ) :
    mqpAuxGenerator a 0 = a 0 / mbpExtinctionProb a := by simp [mqpAuxGenerator]

private lemma mbpExtinctionProb_mul_mem_Icc {a : ℕ → ℝ} (har : IsMarkovBranchingRates a)
    {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) : mbpExtinctionProb a * s ∈ Icc (-1 : ℝ) 1 := by
  have hq0 := (mbpExtinctionProb_pos har).le
  refine abs_le.mp ((abs_mul _ _).trans_le ?_)
  rw [abs_of_nonneg hq0]
  exact (mul_le_of_le_one_right hq0 (abs_le.mpr hs)).trans (mbpExtinctionProb_le_one har)

private lemma continuousOn_mqpReducedInfinitesimalPGF {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a) :
    ContinuousOn (mqpReducedInfinitesimalPGF a) (Icc (-1 : ℝ) 1) := by
  have har := ha.isMarkovBranchingRates
  have heq : mqpReducedInfinitesimalPGF a = fun s ↦
      mbpInfinitesimalPGFDeriv a (mbpExtinctionProb a * s) -
        mbpInfinitesimalPGFDeriv a (mbpExtinctionProb a) :=
    funext (mqpReducedInfinitesimalPGF_def a)
  rw [heq]
  exact ((continuousOn_mbpInfinitesimalPGFDeriv ha).comp
    (continuous_const.mul continuous_id).continuousOn
    (fun s hs ↦ mbpExtinctionProb_mul_mem_Icc har hs)).sub continuousOn_const

private lemma summable_abs_mqpQMatrix {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a) (i : ℕ) :
    Summable (fun j : ℕ ↦ |mqpQMatrix a i j|) := by
  rcases eq_or_ne i 0 with rfl | hi0; · simp
  have hi1 : 1 ≤ i := by omega
  rw [← summable_nat_add_iff (i + 1)]
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun m ↦ ?_)
    (((summable_nat_add_iff 2).mpr (summable_mqpIntensity ha)).mul_left (i : ℝ))
  have hgt : i < m + (i + 1) := by omega
  have hnn := mqpQMatrix_nonneg_of_ne ha hgt.ne
  rw [abs_of_nonneg hnn, mqpQMatrix_of_gt a hi1 hgt,
    show m + (i + 1) - i + 1 = m + 2 by omega]
  have hpos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
  rw [div_le_iff₀ hpos]
  have hle : ((m + (i + 1) : ℕ) : ℝ) ≤ (i : ℝ) * ((m + 2 : ℕ) : ℝ) := by
    exact_mod_cast (by nlinarith : m + (i + 1) ≤ i * (m + 2))
  exact mul_right_comm ((i : ℝ)) (mqpIntensity a (m + 2)) _ ▸
    mul_le_mul_of_nonneg_right hle (mqpIntensity_nonneg_of_ne_one ha (by omega))

/-- Identification $m(s) = \widehat{f}(s)$ and power-series expansion of $\int_0^s h(u)\,du$ on
$[0, 1]$. -/
theorem mqpAuxGenerator_eq_mbpScaledInfinitesimalPGF {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    mqpAuxGenerator a s = mbpScaledInfinitesimalPGF a s ∧
      ∫ u in (0 : ℝ)..s, mqpReducedInfinitesimalPGF a u =
        ∑' j : ℕ, if j = 0 then 0 else mqpIntensity a j / (j : ℝ) * s ^ j := by
  have har := ha.isMarkovBranchingRates
  have hq0 := mbpExtinctionProb_pos har
  have hq1 := mbpExtinctionProb_le_one har
  have hcont_h : ContinuousOn (mqpReducedInfinitesimalPGF a) (Icc 0 s) :=
    (continuousOn_mqpReducedInfinitesimalPGF ha).mono
      (fun x hx ↦ ⟨by linarith [hx.1], hx.2.trans hs.2⟩)
  have h1 : mqpAuxGenerator a s = mbpScaledInfinitesimalPGF a s := by
    let F : ℝ → ℝ := fun x ↦ mbpScaledInfinitesimalPGF a x - x * Real.log (mbpDecayBase a)
    have hFc : ContinuousOn F (Icc 0 s) :=
      ((continuousOn_mbpScaledInfinitesimalPGF har).mono
        (Icc_subset_Icc (by norm_num) hs.2)).sub
        (continuousOn_id.mul continuousOn_const)
    have hFd : ∀ x ∈ Ioo (0 : ℝ) s, HasDerivAt F (mqpReducedInfinitesimalPGF a x) x :=
      fun x hx ↦ by
        have hqx : |mbpExtinctionProb a * x| < 1 := by
          rw [abs_of_nonneg (mul_nonneg hq0.le hx.1.le)]
          exact (mul_lt_of_lt_one_right hq0 (hx.2.trans_le hs.2)).trans_le hq1
        exact ((hasDerivAt_mbpScaledInfinitesimalPGF har hqx).sub
          (((hasDerivAt_id x).mul_const (Real.log (mbpDecayBase a))).congr_deriv
            (one_mul _))).congr_deriv
          (by rw [mqpReducedInfinitesimalPGF_def, mbpDecayBase_def, Real.log_exp])
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1 hFc hFd
      (hcont_h.intervalIntegrable_of_Icc hs.1)
    dsimp only [F] at hftc
    rw [mbpScaledInfinitesimalPGF_zero, zero_mul, sub_zero] at hftc
    rw [mqpAuxGenerator_def, hftc]; ring
  have h2 : ∫ u in (0 : ℝ)..s, mqpReducedInfinitesimalPGF a u =
      ∑' j : ℕ, if j = 0 then 0 else mqpIntensity a j / (j : ℝ) * s ^ j := by
    let term : ℕ → ℝ → ℝ := fun j x ↦ if j = 0 then 0 else mqpIntensity a j / (j : ℝ) * x ^ j
    have hterm_le : ∀ j : ℕ, ∀ x ∈ Icc (-1 : ℝ) 1, ‖term j x‖ ≤ |mqpIntensity a j| :=
      fun j x hx ↦ by
        dsimp only [term]; split_ifs with hj; · simp
        have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hj
        have hj_pos : (0 : ℝ) < (j : ℝ) := by linarith
        rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hj_pos, abs_pow]
        exact (mul_le_of_le_one_right (div_nonneg (abs_nonneg _) hj_pos.le)
          (pow_le_one₀ (abs_nonneg x) (abs_le.mpr hx))).trans (div_le_self (abs_nonneg _) hj1)
    let H : ℝ → ℝ := fun x ↦ ∑' j : ℕ, term j x
    have hHc : ContinuousOn H (Icc 0 s) := (continuousOn_tsum
      (fun j ↦ by
        dsimp only [term]; split_ifs; · exact continuousOn_const
        exact continuousOn_const.mul (continuousOn_pow j))
      (summable_mqpIntensity ha).abs hterm_le).mono
      (fun x hx ↦ ⟨by linarith [hx.1], hx.2.trans hs.2⟩)
    have hHd : ∀ x ∈ Ioo (0 : ℝ) s, HasDerivAt H (mqpReducedInfinitesimalPGF a x) x :=
      fun x hx ↦ by
        have hx_oo : x ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hx.1], hx.2.trans_le hs.2⟩
        have hdt := hasDerivAt_tsum_of_isPreconnected (summable_mqpIntensity ha).abs
          isOpen_Ioo isPreconnected_Ioo
          (g' := fun j y ↦ mqpIntensity a j * y ^ (j - 1))
          (fun j y _ ↦ by
            dsimp only [term]; rcases j with _ | m
            · simp only [↓reduceIte, mqpIntensity_zero, zero_mul]; exact hasDerivAt_const y (0 : ℝ)
            · simp only [Nat.succ_ne_zero, ↓reduceIte]
              have hm : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
              exact ((hasDerivAt_pow (m + 1) y).const_mul _).congr_deriv
                (by simp only [Nat.add_sub_cancel]; field_simp [hm]))
          (fun j y hy ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_pow]
            exact mul_le_of_le_one_right (abs_nonneg _)
              (pow_le_one₀ (abs_nonneg y) (abs_lt.mpr hy).le))
          hx_oo
          (Summable.of_norm_bounded (summable_mqpIntensity ha).abs
            (hterm_le · x ⟨hx_oo.1.le, hx_oo.2.le⟩)) hx_oo
        exact hdt.congr_deriv (hasSum_mqpReducedInfinitesimalPGF ha
          ⟨hx_oo.1.le, hx_oo.2.le⟩).tsum_eq
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1 hHc hHd
      (hcont_h.intervalIntegrable_of_Icc hs.1)
    have hH0 : H 0 = 0 := by
      dsimp only [H, term]
      convert (tsum_zero : (∑' _ : ℕ, (0 : ℝ)) = 0) with j
      rcases eq_or_ne j 0 with rfl | hj
      · simp
      · simp [zero_pow hj]
    rw [hftc, hH0, sub_zero]
  exact ⟨h1, h2⟩

private lemma mqpQMatrixPGF_eq_Icc {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a) {i : ℕ}
    (hi : 1 ≤ i) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    mqpQMatrixPGF a i s =
      (((i - 1 : ℕ) : ℝ) * mqpAuxGenerator a s + mqpInfinitesimalPGF a s) * s ^ (i - 1) := by
  have hq0 := mbpExtinctionProb_pos ha.isMarkovBranchingRates
  have hint := (mqpAuxGenerator_eq_mbpScaledInfinitesimalPGF ha hs).2
  have hs_abs : |s| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1], hs.2⟩
  have hsum_int : HasSum (fun k : ℕ ↦ if k = 0 then (0 : ℝ) else mqpIntensity a k / (k : ℝ) * s ^ k)
      (∫ u in (0 : ℝ)..s, mqpReducedInfinitesimalPGF a u) := by
    rw [hint]
    refine (Summable.of_norm_bounded (summable_mqpIntensity ha).abs fun k ↦ ?_).hasSum
    split_ifs with hk; · simp
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hk_pos, abs_pow]
    exact (mul_le_of_le_one_right (div_nonneg (abs_nonneg _) hk_pos.le)
      (pow_le_one₀ (abs_nonneg s) hs_abs)).trans (div_le_self (abs_nonneg _) hk1)
  have hsum_g : HasSum (fun k : ℕ ↦ mqpIntensity a k * s ^ k) (mqpInfinitesimalPGF a s) := by
    rw [mqpInfinitesimalPGF_def]
    refine (Summable.of_norm_bounded (summable_mqpIntensity ha).abs fun k ↦ ?_).hasSum
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg s) hs_abs)
  have hcomb := (((hasSum_ite_eq (0 : ℕ) (a 0 / mbpExtinctionProb a)).add
    ((hasSum_ite_eq (1 : ℕ) (s * Real.log (mbpDecayBase a))).add hsum_int)).mul_left
      ((i - 1 : ℕ) : ℝ)).add hsum_g |>.mul_right (s ^ (i - 1))
  rw [← add_assoc, ← mqpAuxGenerator_def] at hcomb
  have hshift : HasSum (fun j : ℕ ↦ mqpQMatrix a i j * s ^ j)
      ((((i - 1 : ℕ) : ℝ) * mqpAuxGenerator a s + mqpInfinitesimalPGF a s) * s ^ (i - 1)) := by
    rw [← hasSum_nat_add_iff' (i - 1)]
    have hzero : ∑ r ∈ Finset.range (i - 1), mqpQMatrix a i r * s ^ r = 0 :=
      Finset.sum_eq_zero fun r hr ↦ by
        rw [Finset.mem_range] at hr
        rw [mqpQMatrix_of_add_one_lt a (by omega), zero_mul]
    rw [hzero, sub_zero]
    refine hcomb.congr_fun fun k ↦ ?_
    rcases k with _ | _ | m
    · simp only [zero_add, ↓reduceIte, Nat.zero_ne_one, add_zero, mqpIntensity_zero, zero_mul]
      rcases eq_or_lt_of_le hi with rfl | hi2
      · simp
      · rw [mqpQMatrix_subdiag a hi2, div_eq_mul_inv]; ring
    · simp only [show 1 + (i - 1) = i by omega, Nat.one_ne_zero, ↓reduceIte, zero_add,
        Nat.cast_one, div_one, pow_one, mqpQMatrix_diag a hi]
      have hpow : s ^ i = s ^ (i - 1) * s := by rw [← pow_succ, Nat.sub_add_cancel hi]
      rw [Nat.cast_sub hi, Nat.cast_one, hpow]; ring
    · have hgt : i < m + 2 + (i - 1) := by omega
      simp only [Nat.succ_ne_zero, show m + 2 ≠ 1 by omega, ↓reduceIte, zero_add]
      rw [mqpQMatrix_of_gt a hi hgt, show m + 2 + (i - 1) - i + 1 = m + 2 by omega]
      have hm2 : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [pow_add, Nat.cast_add]; field_simp [hm2]; ring
  rw [mqpQMatrixPGF_def, hshift.tsum_eq]

/-- Closed-form identity $\mathcal{G}_i(s) = ((i - 1) m(s) + g(s)) s^{i - 1}$ for $i \ge 1$ and
$s \in [0, 1)$. -/
theorem mqpQMatrixPGF_eq {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a) {i : ℕ} (hi : 1 ≤ i)
    {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    mqpQMatrixPGF a i s =
      (((i - 1 : ℕ) : ℝ) * mqpAuxGenerator a s + mqpInfinitesimalPGF a s) * s ^ (i - 1) :=
  mqpQMatrixPGF_eq_Icc ha hi ⟨hs.1, hs.2.le⟩

/-- Generator generating-function identity
$\mathcal{G}_i(s) = \sum_{j = 0}^\infty \mathcal{Q}'_{ij}(0^+) s^j = \mathcal{G}_i(0; s)$ for
$i \ge 1$. -/
theorem mqpQMatrixPGF_eq_mqpTimeDerivPGF_zero {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a)
    {i : ℕ} (hi : 1 ≤ i) (s : ℝ) :
    mqpQMatrixPGF a i s = mqpTimeDerivPGF a i 0 s := by
  rw [mqpQMatrixPGF_def, mqpTimeDerivPGF_def]
  refine tsum_congr fun j ↦ ?_
  rcases eq_or_ne j 0 with rfl | hj0
  · simp [show mqpTransitionProb a i 0 = Function.const ℝ 0 from
      funext (mqpTransitionProb_zero_right a i)]
  · rw [(hasDerivWithinAt_mqpTransitionProb_zero ha hi (by omega)).derivWithin
      (uniqueDiffWithinAt_Ici 0)]

/-- Counterexample on `binaryMBPRates 2 1` at $i = 2$ and $s = 1 / 2$: omitting the single-death
constant term $a_0 / q$ from $m(s)$ undercounts $\mathcal{G}_2(1 / 2)$ by $(a_0 / q)(1 / 2) = 1$. -/
theorem mqpAuxGenerator_printed_formula_counterexample :
    let a := binaryMBPRates 2 1
    let mPrinted := (1 / 2 : ℝ) * Real.log (mbpDecayBase a) +
      ∫ x in (0 : ℝ)..(1 / 2), mqpInfinitesimalPGF a x / x
    HasFiniteBranchingMean a ∧
    mqpAuxGenerator a (1 / 2) = 2 + mPrinted ∧
    mqpQMatrixPGF a 2 (1 / 2) ≠
      (((2 - 1 : ℕ) : ℝ) * mPrinted + mqpInfinitesimalPGF a (1 / 2)) / (1 / 2) *
        (1 / 2 : ℝ) ^ 2 := by
  dsimp only
  have ha : HasFiniteBranchingMean (binaryMBPRates 2 1) :=
    hasFiniteBranchingMean_binaryMBPRates (by norm_num) (by norm_num)
  have hq : mbpExtinctionProb (binaryMBPRates 2 1) = 1 := by
    rw [mbpExtinctionProb_binaryMBPRates (by norm_num) (by norm_num)]; norm_num
  have hint : (∫ x in (0 : ℝ)..(1 / 2), mqpInfinitesimalPGF (binaryMBPRates 2 1) x / x) =
      ∫ x in (0 : ℝ)..(1 / 2), mqpReducedInfinitesimalPGF (binaryMBPRates 2 1) x := by
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x hx ↦ ?_)
    rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hx
    rw [(mqpInfinitesimalPGF_eq ha ⟨by linarith [hx.1], by linarith [hx.2]⟩).2,
      mul_div_cancel_left₀ _ hx.1.ne']
  have hm : mqpAuxGenerator (binaryMBPRates 2 1) (1 / 2) =
      2 + ((1 / 2 : ℝ) * Real.log (mbpDecayBase (binaryMBPRates 2 1)) +
        ∫ x in (0 : ℝ)..(1 / 2), mqpInfinitesimalPGF (binaryMBPRates 2 1) x / x) := by
    rw [mqpAuxGenerator_def, hq, binaryMBPRates_zero, hint]; ring
  refine ⟨ha, hm, ?_⟩
  rw [mqpQMatrixPGF_eq ha (by norm_num) ⟨by norm_num, by norm_num⟩, hm]
  intro h; linarith

private lemma mbpScaledPGF_mem_Ico {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a) {t s : ℝ}
    (ht : 0 ≤ t) (hs : s ∈ Ico (0 : ℝ) 1) : mbpScaledPGF a t s ∈ Ico (0 : ℝ) 1 := by
  have har := ha.isMarkovBranchingRates
  have hq0 := mbpExtinctionProb_pos har
  refine ⟨mbpScaledPGF_nonneg har t ⟨hs.1, hs.2.le⟩, ?_⟩
  rw [mbpScaledPGF_apply, div_lt_one hq0]
  exact mbpPGF_lt_extinctionProb ha ht (mul_nonneg hq0.le hs.1) (mul_lt_of_lt_one_right hq0 hs.2)

private lemma mqpSinglePGF_eq_exp_aux {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a) {t s : ℝ}
    (ht : 0 ≤ t) (hs : s ∈ Ico (0 : ℝ) 1) :
    mqpSinglePGF a t s =
      s * Real.exp (∫ τ in (0 : ℝ)..t, mqpReducedInfinitesimalPGF a (mbpScaledPGF a τ s)) := by
  have har := ha.isMarkovBranchingRates
  have hq0 := mbpExtinctionProb_pos har
  have hq1 := mbpExtinctionProb_le_one har
  have hqs_lt : mbpExtinctionProb a * s < mbpExtinctionProb a := mul_lt_of_lt_one_right hq0 hs.2
  have hd := (hasDerivAt_mbpPGF_right_eq_exp ha ht (mul_nonneg hq0.le hs.1)
    (hqs_lt.trans_le hq1) hqs_lt.ne).deriv
  rw [mqpSinglePGF_eq ha ht hs, hd, mbpDecayBase_def, Real.rpow_def_of_pos (Real.exp_pos _),
    Real.log_exp, div_mul_eq_mul_div, mul_div_assoc, ← Real.exp_sub]
  congr 2
  have hcf : ContinuousOn (fun τ : ℝ ↦
      mbpInfinitesimalPGFDeriv a (mbpPGF a τ (mbpExtinctionProb a * s))) (Icc 0 t) :=
    (continuousOn_mbpInfinitesimalPGFDeriv ha).comp
      ((continuousOn_mbpPGF_Ici har ⟨by linarith [mul_nonneg hq0.le hs.1],
        (hqs_lt.trans_le hq1).le⟩).mono fun _ hτ ↦ hτ.1)
      fun τ _ ↦ abs_le.mp (abs_mbpPGF_le_one har τ
        (abs_le.mpr ⟨by linarith [mul_nonneg hq0.le hs.1], (hqs_lt.trans_le hq1).le⟩))
  have hconst : mbpInfinitesimalPGFDeriv a (mbpExtinctionProb a) * t =
      ∫ _τ in (0 : ℝ)..t, mbpInfinitesimalPGFDeriv a (mbpExtinctionProb a) := by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
  rw [hconst, ← intervalIntegral.integral_sub (hcf.intervalIntegrable_of_Icc ht)
    intervalIntegrable_const]
  refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun τ _ ↦ ?_)
  rw [mqpReducedInfinitesimalPGF_def, mbpScaledPGF_apply, mul_div_cancel₀ _ hq0.ne']

private lemma hasDerivWithinAt_mqpSinglePGF_aux {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a)
    {t s : ℝ} (ht : 0 ≤ t) (hs : s ∈ Ico (0 : ℝ) 1) :
    HasDerivWithinAt (fun u : ℝ ↦ mqpSinglePGF a u s)
      (mqpReducedInfinitesimalPGF a (mbpScaledPGF a t s) * mqpSinglePGF a t s) (Ici 0) t := by
  have har := ha.isMarkovBranchingRates
  let ψ : ℝ → ℝ := fun u ↦ mqpReducedInfinitesimalPGF a (mbpScaledPGF a (max u 0) s)
  have hsc_c : ContinuousOn (fun u : ℝ ↦ mbpScaledPGF a u s) (Ici 0) := fun u hu ↦
    (hasDerivWithinAt_mbpScaledPGF_Ici har hu ⟨by linarith [hs.1], hs.2.le⟩).continuousWithinAt
  have hψ_c : Continuous ψ := (continuousOn_mqpReducedInfinitesimalPGF ha).comp_continuous
    (hsc_c.comp_continuous (continuous_id.max continuous_const) fun x ↦ le_max_right x 0)
    fun x ↦ abs_le.mp (abs_mbpScaledPGF_le_one ha (le_max_right x 0)
      (abs_le.mpr ⟨by linarith [hs.1], hs.2.le⟩))
  have hd_int : HasDerivAt (fun u : ℝ ↦ ∫ τ in (0 : ℝ)..u, ψ τ) (ψ t) t :=
    intervalIntegral.integral_hasDerivAt_right (hψ_c.intervalIntegrable 0 t)
      (hψ_c.stronglyMeasurableAtFilter _ _) hψ_c.continuousAt
  have hd_exp := (hd_int.exp.const_mul s).hasDerivWithinAt (s := Ici (0 : ℝ))
  have heq : ∀ u ≥ 0, s * Real.exp (∫ τ in (0 : ℝ)..u, ψ τ) = mqpSinglePGF a u s := fun u hu ↦ by
    rw [mqpSinglePGF_eq_exp_aux ha hu hs]; congr 2
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun τ hτ ↦ ?_)
    rw [uIoc_of_le hu] at hτ; dsimp only [ψ]; rw [max_eq_left hτ.1.le]
  refine (hd_exp.congr (fun u hu ↦ (heq u hu).symm) (heq t ht).symm).congr_deriv ?_
  rw [← mul_assoc, heq t ht]; dsimp only [ψ]; rw [max_eq_left ht, mul_comm]

private lemma mqpTimeDerivPGF_eq_sum_qmatrix {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a)
    {i : ℕ} (hi : 1 ≤ i) {t s : ℝ} (ht : 0 ≤ t) (hs : s ∈ Icc (0 : ℝ) 1) :
    mqpTimeDerivPGF a i t s = ∑' k : ℕ, mqpQMatrix a i k * mqpPGF a k t s := by
  have hs_abs : |s| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1], hs.2⟩
  let F : ℕ → ℕ → ℝ := fun k j ↦ mqpQMatrix a i k * mqpTransitionProb a k j t * s ^ j
  have hle : ∀ k j, |F k j| ≤ |mqpQMatrix a i k| * mqpTransitionProb a k j t := fun k j ↦ by
    dsimp only [F]
    rw [abs_mul, abs_mul, abs_of_nonneg (mqpTransitionProb_nonneg ha k j t), abs_pow]
    exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (mqpTransitionProb_nonneg ha k j t))
      (pow_le_one₀ (abs_nonneg s) hs_abs)
  have hrow_abs : ∀ k, Summable (fun j : ℕ ↦ |F k j|) := fun k ↦ by
    rcases eq_or_ne k 0 with rfl | hk0; · simp [F]
    exact Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (hle k)
      ((summable_mqpTransitionProb ha (by omega) ht).mul_left _)
  have habs : Summable (fun p : ℕ × ℕ ↦ |F p.1 p.2|) :=
    (summable_prod_of_nonneg fun _ ↦ abs_nonneg _).mpr ⟨hrow_abs,
      Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ abs_nonneg _) (fun k ↦ by
        rcases eq_or_ne k 0 with rfl | hk0; · simp [F]
        exact (hasSum_le (hle k) (hrow_abs k).hasSum
          ((hasSum_mqpTransitionProb ha (by omega) ht).mul_left |mqpQMatrix a i k|)).trans_eq
          (mul_one _)) (summable_abs_mqpQMatrix ha i)⟩
  have hcol : ∀ j, Summable (fun k : ℕ ↦ F k j) := fun j ↦
    habs.of_abs.comp_injective (Prod.mk_left_injective j)
  have hrow : ∀ k, Summable (fun j : ℕ ↦ F k j) := fun k ↦
    habs.of_abs.comp_injective (Prod.mk_right_injective k)
  have hcomm := Summable.tsum_comm' habs.of_abs hrow hcol
  have hlhs : mqpTimeDerivPGF a i t s = ∑' j : ℕ, ∑' k : ℕ, F k j := by
    rw [mqpTimeDerivPGF_def]; refine tsum_congr fun j ↦ ?_
    rcases eq_or_ne j 0 with rfl | hj0
    · simp [show mqpTransitionProb a i 0 = Function.const ℝ 0 from
        funext (mqpTransitionProb_zero_right a i), F]
    · rw [(deriv_mqpTransitionProb_eq_tsum_mqpQMatrix_mul ha hi (by omega) ht).2, ← tsum_mul_right]
  have hrhs : (∑' k : ℕ, ∑' j : ℕ, F k j) = ∑' k : ℕ, mqpQMatrix a i k * mqpPGF a k t s :=
    tsum_congr fun k ↦ by dsimp only [F]; simp_rw [mul_assoc]; rw [tsum_mul_left, mqpPGF_def]
  rw [hlhs, hcomm, hrhs]

/-- Generating-function differential identity
$\mathcal{G}_i(t; s) = \frac{(i - 1) m(\widehat{F}(t; s)) + g(\widehat{F}(t; s))}{\widehat{F}(t; s)}
G_i(t; s)$ whenever $\widehat{F}(t; s) \ne 0$. -/
theorem mqpTimeDerivPGF_eq {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a) {i : ℕ} (hi : 1 ≤ i)
    {t s : ℝ} (ht : 0 ≤ t) (hs : s ∈ Ico (0 : ℝ) 1) (hF : mbpScaledPGF a t s ≠ 0) :
    mqpTimeDerivPGF a i t s =
      (((i - 1 : ℕ) : ℝ) * mqpAuxGenerator a (mbpScaledPGF a t s) +
        mqpInfinitesimalPGF a (mbpScaledPGF a t s)) / mbpScaledPGF a t s * mqpPGF a i t s := by
  have hsc := mbpScaledPGF_mem_Ico ha ht hs
  rw [mqpTimeDerivPGF_eq_sum_qmatrix ha hi ht ⟨hs.1, hs.2.le⟩]
  have hterm : ∀ k : ℕ, mqpQMatrix a i k * mqpPGF a k t s =
      (mqpSinglePGF a t s / mbpScaledPGF a t s) * (mqpQMatrix a i k * (mbpScaledPGF a t s) ^ k) :=
    fun k ↦ by
      rcases eq_or_ne k 0 with rfl | hk0; · simp
      have hk_pow : (mbpScaledPGF a t s) ^ k =
          (mbpScaledPGF a t s) ^ (k - 1) * mbpScaledPGF a t s := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      rw [mqpPGF_eq ha (by omega) ht ⟨hs.1, hs.2.le⟩, hk_pow]
      field_simp [hF]
  simp_rw [hterm]
  rw [tsum_mul_left, ← mqpQMatrixPGF_def, mqpQMatrixPGF_eq ha hi hsc,
    mqpPGF_eq ha hi ht ⟨hs.1, hs.2.le⟩]
  field_simp [hF]

/-- Time-differentiability $\partial_t G_i(t; s) = \mathcal{G}_i(t; s)$ of the MQP generating
function on $[0, \infty)$ for $i \ge 1$ and $s \in [0, 1)$. -/
theorem hasDerivWithinAt_mqpPGF_Ici {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a) {i : ℕ}
    (hi : 1 ≤ i) {t s : ℝ} (ht : 0 ≤ t) (hs : s ∈ Ico (0 : ℝ) 1) :
    HasDerivWithinAt (fun u : ℝ ↦ mqpPGF a i u s) (mqpTimeDerivPGF a i t s) (Ici 0) t := by
  rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
  · simp only [mqpPGF_zero_right, mqpTimeDerivPGF_zero_right]
    exact hasDerivWithinAt_const t (Ici 0) 0
  · have har := ha.isMarkovBranchingRates
    have hq0 := mbpExtinctionProb_pos har
    have hsc := mbpScaledPGF_mem_Ico ha ht hs
    have hF_pos : 0 < mbpScaledPGF a t s := by
      rw [mbpScaledPGF_apply]
      rcases eq_or_lt_of_le ht with rfl | ht_pos
      · rw [mbpPGF_zero_time]; exact div_pos (mul_pos hq0 hs_pos) hq0
      · refine div_pos (lt_of_lt_of_le ?_ (monotoneOn_mbpPGF har t ⟨le_rfl, zero_le_one⟩
          ⟨mul_nonneg hq0.le hs.1, (mul_lt_of_lt_one_right hq0 hs.2).le.trans
            (mbpExtinctionProb_le_one har)⟩ (mul_nonneg hq0.le hs.1))) hq0
        have h0 := mbpTransitionProb_pos ha le_rfl 0 ht_pos
        rwa [← mbpPGF_zero_right] at h0
    have hd_F : HasDerivWithinAt (fun u : ℝ ↦ (mbpScaledPGF a u s) ^ (i - 1))
        (((i - 1 : ℕ) : ℝ) * (mbpScaledPGF a t s) ^ (i - 1 - 1) *
          mbpScaledInfinitesimalPGF a (mbpScaledPGF a t s)) (Ici 0) t :=
      (hasDerivWithinAt_mbpScaledPGF_Ici har ht ⟨by linarith [hs.1], hs.2.le⟩).pow (i - 1)
    have hd_G := hasDerivWithinAt_mqpSinglePGF_aux ha ht hs
    have hd_prod := (hd_F.mul hd_G).congr
      (fun u hu ↦ mqpPGF_eq ha hi hu ⟨hs.1, hs.2.le⟩)
      (mqpPGF_eq ha hi ht ⟨hs.1, hs.2.le⟩)
    refine hd_prod.congr_deriv ?_
    rw [mqpTimeDerivPGF_eq ha hi ht hs hF_pos.ne',
      (mqpAuxGenerator_eq_mbpScaledInfinitesimalPGF ha ⟨hsc.1, hsc.2.le⟩).1,
      (mqpInfinitesimalPGF_eq ha ⟨by linarith [hsc.1], hsc.2.le⟩).2,
      mqpPGF_eq ha hi ht ⟨hs.1, hs.2.le⟩]
    rcases eq_or_lt_of_le hi with rfl | hi2
    · simp only [Nat.sub_self, Nat.cast_zero, pow_zero, zero_mul, zero_add, one_mul]
      field_simp [hF_pos.ne']
    · have hpow : (mbpScaledPGF a t s) ^ (i - 1) =
          mbpScaledPGF a t s * (mbpScaledPGF a t s) ^ (i - 1 - 1) := by
        rw [← pow_succ', show i - 1 - 1 + 1 = i - 1 by omega]
      rw [hpow]; field_simp [hF_pos.ne']

/-! ### 2. Exponential representation, Theorem 14, and backward Kolmogorov uniqueness -/

/-- Boundary condition $G(0; s) = s$ of the single-ancestor MQP generating function. -/
theorem mqpSinglePGF_zero_time (a : ℕ → ℝ) (s : ℝ) : mqpSinglePGF a 0 s = s := by
  rw [mqpSinglePGF_def, mqpPGF_def, tsum_eq_single 1]
  · simp [mqpTransitionProb_zero_time a le_rfl 1]
  · intro j hj1; simp [mqpTransitionProb_zero_time a le_rfl j, Ne.symm hj1]

/-- Exponential integral representation $G(t; s) = s \exp(\int_0^t h(\widehat{F}(\tau; s))\,d\tau)$
for $t \ge 0$ and $s \in [0, 1)$. -/
theorem mqpSinglePGF_eq_exp_integral {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a) {t s : ℝ}
    (ht : 0 ≤ t) (hs : s ∈ Ico (0 : ℝ) 1) :
    mqpSinglePGF a t s =
      s * Real.exp (∫ τ in (0 : ℝ)..t, mqpReducedInfinitesimalPGF a (mbpScaledPGF a τ s)) :=
  mqpSinglePGF_eq_exp_aux ha ht hs

/-- Exponential integral representation
$G_i(t; s) = s \widehat{F}(t; s)^{i - 1} \exp(\int_0^t h(\widehat{F}(\tau; s))\,d\tau)$ for
$i \ge 1$, $t \ge 0$, and $s \in [0, 1)$. -/
theorem mqpPGF_eq_exp_integral {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a) {i : ℕ} (hi : 1 ≤ i)
    {t s : ℝ} (ht : 0 ≤ t) (hs : s ∈ Ico (0 : ℝ) 1) :
    mqpPGF a i t s =
      s * (mbpScaledPGF a t s) ^ (i - 1) *
        Real.exp (∫ τ in (0 : ℝ)..t, mqpReducedInfinitesimalPGF a (mbpScaledPGF a τ s)) := by
  rw [mqpPGF_eq ha hi ht ⟨hs.1, hs.2.le⟩, mqpSinglePGF_eq_exp_integral ha ht hs]; ring

/-- Differential equation $\partial_t G(t; s) = h(\widehat{F}(t; s)) G(t; s)$ on $[0, \infty)$
for $s \in [0, 1)$. -/
theorem hasDerivWithinAt_mqpSinglePGF_Ici {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a) {t s : ℝ}
    (ht : 0 ≤ t) (hs : s ∈ Ico (0 : ℝ) 1) :
    HasDerivWithinAt (fun u : ℝ ↦ mqpSinglePGF a u s)
      (mqpReducedInfinitesimalPGF a (mbpScaledPGF a t s) * mqpSinglePGF a t s) (Ici 0) t :=
  hasDerivWithinAt_mqpSinglePGF_aux ha ht hs

/-- Infinitesimal expansion $G'(\varepsilon \downarrow 0; s) = g(s)$ at $t = 0$ for
$s \in [0, 1)$. -/
theorem hasDerivWithinAt_mqpSinglePGF_zero {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a) {s : ℝ}
    (hs : s ∈ Ico (0 : ℝ) 1) :
    HasDerivWithinAt (fun ε : ℝ ↦ mqpSinglePGF a ε s) (mqpInfinitesimalPGF a s) (Ici 0) 0 := by
  refine (hasDerivWithinAt_mqpSinglePGF_Ici ha le_rfl hs).congr_deriv ?_
  rw [mqpSinglePGF_zero_time, mbpScaledPGF_apply, mbpPGF_zero_time,
    mul_div_cancel_left₀ _ (mbpExtinctionProb_pos ha.isMarkovBranchingRates).ne', mul_comm,
    (mqpInfinitesimalPGF_eq ha ⟨by linarith [hs.1], hs.2.le⟩).2]

/-- Functional composition identity
$G(t + \tau; s) = \frac{G(t; \widehat{F}(\tau; s))}{\widehat{F}(\tau; s)} G(\tau; s)$ for
$t, \tau \ge 0$ and $s \in [0, 1)$ whenever $\widehat{F}(\tau; s) \ne 0$. -/
theorem mqpSinglePGF_add {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a) {t τ s : ℝ}
    (ht : 0 ≤ t) (hτ : 0 ≤ τ) (hs : s ∈ Ico (0 : ℝ) 1) (hF : mbpScaledPGF a τ s ≠ 0) :
    mqpSinglePGF a (t + τ) s =
      mqpSinglePGF a t (mbpScaledPGF a τ s) / mbpScaledPGF a τ s * mqpSinglePGF a τ s := by
  have har := ha.isMarkovBranchingRates
  have hsc := mbpScaledPGF_mem_Ico ha hτ hs
  have hcont_h :
      Continuous (fun u : ℝ ↦ mqpReducedInfinitesimalPGF a (mbpScaledPGF a (max u 0) s)) :=
    (continuousOn_mqpReducedInfinitesimalPGF ha).comp_continuous
      ((ContinuousOn.comp_continuous (fun u hu ↦
        (hasDerivWithinAt_mbpScaledPGF_Ici har hu ⟨by linarith [hs.1], hs.2.le⟩).continuousWithinAt)
        (continuous_id.max continuous_const) fun x ↦ le_max_right x 0))
      fun x ↦ abs_le.mp (abs_mbpScaledPGF_le_one ha (le_max_right x 0)
        (abs_le.mpr ⟨by linarith [hs.1], hs.2.le⟩))
  have hsplit : ∫ u in (0 : ℝ)..(t + τ), mqpReducedInfinitesimalPGF a (mbpScaledPGF a u s) =
      (∫ u in (0 : ℝ)..τ, mqpReducedInfinitesimalPGF a (mbpScaledPGF a u s)) +
      ∫ v in (0 : ℝ)..t, mqpReducedInfinitesimalPGF a (mbpScaledPGF a v (mbpScaledPGF a τ s)) := by
    have hcongr : ∀ a₁ b₁ : ℝ, 0 ≤ a₁ → a₁ ≤ b₁ →
        ∫ u in a₁..b₁, mqpReducedInfinitesimalPGF a (mbpScaledPGF a u s) =
          ∫ u in a₁..b₁, mqpReducedInfinitesimalPGF a (mbpScaledPGF a (max u 0) s) :=
      fun a₁ b₁ ha₁ hab ↦
        intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun u hu ↦ by
          rw [uIoc_of_le hab] at hu; rw [max_eq_left (ha₁.trans hu.1.le)])
    rw [hcongr 0 (t + τ) le_rfl (add_nonneg ht hτ), hcongr 0 τ le_rfl hτ,
      ← intervalIntegral.integral_add_adjacent_intervals (hcont_h.intervalIntegrable 0 τ)
        (hcont_h.intervalIntegrable τ (t + τ))]
    congr 1
    have hshift := intervalIntegral.integral_comp_add_right
      (fun u : ℝ ↦ mqpReducedInfinitesimalPGF a (mbpScaledPGF a (max u 0) s)) τ (a := 0) (b := t)
    rw [zero_add] at hshift
    rw [← hshift]
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun v hv ↦ ?_)
    rw [uIoc_of_le ht] at hv
    rw [max_eq_left (add_nonneg hv.1.le hτ), mbpScaledPGF_add ha hv.1.le hτ
      ⟨by linarith [hs.1], hs.2.le⟩]
  rw [mqpSinglePGF_eq_exp_integral ha (add_nonneg ht hτ) hs,
    mqpSinglePGF_eq_exp_integral ha ht hsc, mqpSinglePGF_eq_exp_integral ha hτ hs, hsplit,
    Real.exp_add]
  field_simp [hF]

private lemma eq_mul_exp_of_hasDerivWithinAt {G ψ : ℝ → ℝ} (hψ : ContinuousOn ψ (Ici 0))
    {s₀ : ℝ} (hG0 : G 0 = s₀) (hGd : ∀ t ≥ 0, HasDerivWithinAt G (ψ t * G t) (Ici 0) t) :
    ∀ t ≥ 0, G t = s₀ * Real.exp (∫ τ in (0 : ℝ)..t, ψ τ) := by
  let ψm : ℝ → ℝ := fun u ↦ ψ (max u 0)
  have hψm : Continuous ψm := hψ.comp_continuous (continuous_id.max continuous_const)
    fun x ↦ le_max_right x 0
  let H : ℝ → ℝ := fun t ↦ G t * Real.exp (-(∫ τ in (0 : ℝ)..t, ψm τ))
  have hHd : ∀ t ≥ 0, HasDerivWithinAt H 0 (Ici 0) t := fun t ht ↦ by
    have hd_i : HasDerivAt (fun u : ℝ ↦ ∫ τ in (0 : ℝ)..u, ψm τ) (ψ t) t := by
      simpa [ψm, max_eq_left ht] using intervalIntegral.integral_hasDerivAt_right
        (hψm.intervalIntegrable 0 t) (hψm.stronglyMeasurableAtFilter _ _) hψm.continuousAt
    exact ((hGd t ht).mul (hd_i.neg.exp.hasDerivWithinAt (s := Ici (0 : ℝ)))).congr_deriv (by ring)
  have hHc : ContinuousOn H (Ici 0) := fun t ht ↦ (hHd t ht).continuousWithinAt
  have hHi : ∀ t ∈ interior (Ici (0 : ℝ)), HasDerivWithinAt H 0 (interior (Ici 0)) t :=
    fun t ht ↦ (hHd t (interior_subset ht)).mono interior_subset
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hHc hHi fun _ _ ↦ le_rfl
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hHc hHi fun _ _ ↦ le_rfl
  intro t ht
  have hHt : H t = s₀ := by
    have hle := hanti (le_rfl : (0 : ℝ) ∈ Ici 0) ht ht
    have hge := hmono (le_rfl : (0 : ℝ) ∈ Ici 0) ht ht
    have hH0 : H 0 = s₀ := by simp [H, hG0]
    linarith
  have hint_eq : ∫ τ in (0 : ℝ)..t, ψm τ = ∫ τ in (0 : ℝ)..t, ψ τ :=
    intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun τ hτ ↦ by
      rw [uIoc_of_le ht] at hτ; dsimp only [ψm]; rw [max_eq_left hτ.1.le])
  calc G t = H t * Real.exp (∫ τ in (0 : ℝ)..t, ψm τ) := by
        dsimp only [H]; rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ = s₀ * Real.exp (∫ τ in (0 : ℝ)..t, ψ τ) := by rw [hHt, hint_eq]

/-- Equivalence between the linear ODE $\partial_t G = h(\widehat{F}) G$ with $G(0) = s$ and the
logarithmic integral equation $\int_0^t h(\widehat{F}(\tau; s))\,d\tau = \ln(G(t) / s)$ for
$s \in (0, 1)$. -/
theorem corollary_mqpSinglePGF_ode_iff {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) (G_cand : ℝ → ℝ) :
    (G_cand 0 = s ∧ ∀ t ≥ 0,
      HasDerivWithinAt G_cand
        (mqpReducedInfinitesimalPGF a (mbpScaledPGF a t s) * G_cand t) (Ici 0) t) ↔
    (G_cand 0 = s ∧ (∀ t ≥ 0, 0 < G_cand t) ∧ ∀ t ≥ 0,
      ∫ τ in (0 : ℝ)..t, mqpReducedInfinitesimalPGF a (mbpScaledPGF a τ s) =
        Real.log (G_cand t / s)) := by
  have har := ha.isMarkovBranchingRates
  let ψ : ℝ → ℝ := fun u ↦ mqpReducedInfinitesimalPGF a (mbpScaledPGF a u s)
  have hψ : ContinuousOn ψ (Ici 0) := (continuousOn_mqpReducedInfinitesimalPGF ha).comp
    (fun u hu ↦ (hasDerivWithinAt_mbpScaledPGF_Ici har hu
      ⟨by linarith [hs.1], hs.2.le⟩).continuousWithinAt)
    fun u hu ↦ abs_le.mp (abs_mbpScaledPGF_le_one ha hu (abs_le.mpr ⟨by linarith [hs.1], hs.2.le⟩))
  constructor
  · rintro ⟨h0, hd⟩
    have heq := eq_mul_exp_of_hasDerivWithinAt hψ h0 hd
    refine ⟨h0, fun t ht ↦ heq t ht ▸ mul_pos hs.1 (Real.exp_pos _), fun t ht ↦ ?_⟩
    rw [heq t ht, mul_div_cancel_left₀ _ hs.1.ne', Real.log_exp]
  · rintro ⟨h0, hpos, hlog⟩
    refine ⟨h0, fun t ht ↦ ?_⟩
    have heq : ∀ u ≥ 0, G_cand u = mqpSinglePGF a u s := fun u hu ↦ by
      rw [mqpSinglePGF_eq_exp_integral ha hu ⟨hs.1.le, hs.2⟩]
      change G_cand u = s * Real.exp (∫ τ in (0 : ℝ)..u, ψ τ)
      rw [hlog u hu, Real.exp_log (div_pos (hpos u hu) hs.1), mul_div_cancel₀ _ hs.1.ne']
    exact ((hasDerivWithinAt_mqpSinglePGF_Ici ha ht ⟨hs.1.le, hs.2⟩).congr
      (fun u hu ↦ heq u hu) (heq t ht)).congr_deriv (by rw [heq t ht])

/-- Boundary counterexample at $s = 0$ for Corollary (4.13) of Theorem 14: for
`a = binaryMBPRates 2 1`, the zero solution $G_{\mathrm{cand}}(t) = G(t; 0) = 0$ solves the ODE
(4.10) with $G(0) = 0$, whereas at $t = 1$ we have $G(1; 0) = 0$, $\ln(G(1; 0) / 0) = 0$, and
$\int_0^1 h(\widehat{F}(\tau; 0))\,d\tau = \ln \mathcal{Q}_{11}(1) < 0$. -/
theorem corollary_mqpSinglePGF_ode_iff_zero_counterexample :
    let a : ℕ → ℝ := binaryMBPRates 2 1
    let G0 : ℝ → ℝ := fun t ↦ mqpSinglePGF a t 0
    HasFiniteBranchingMean a ∧
      (G0 0 = 0 ∧ ∀ t ≥ 0,
        HasDerivWithinAt G0
          (mqpReducedInfinitesimalPGF a (mbpScaledPGF a t 0) * G0 t) (Ici 0) t) ∧
      G0 1 = 0 ∧
      (∫ τ in (0 : ℝ)..1, mqpReducedInfinitesimalPGF a (mbpScaledPGF a τ 0)) =
        Real.log (mqpTransitionProb a 1 1 1) ∧
      (∫ τ in (0 : ℝ)..1, mqpReducedInfinitesimalPGF a (mbpScaledPGF a τ 0)) < 0 ∧
      (∫ τ in (0 : ℝ)..1, mqpReducedInfinitesimalPGF a (mbpScaledPGF a τ 0)) ≠
        Real.log (G0 1 / 0) := by
  intro a G0
  have ha := hasFiniteBranchingMean_binaryMBPRates two_pos zero_lt_one
  have hG0_zero : ∀ t, G0 t = 0 := fun t ↦ mqpSinglePGF_zero_right a t
  have hode : G0 0 = 0 ∧ ∀ t ≥ 0,
      HasDerivWithinAt G0
        (mqpReducedInfinitesimalPGF a (mbpScaledPGF a t 0) * G0 t) (Ici 0) t := by
    refine ⟨hG0_zero 0, fun t ht ↦ ?_⟩
    simpa [G0] using hasDerivWithinAt_mqpSinglePGF_Ici ha ht ⟨le_rfl, zero_lt_one⟩
  have hint_eq : (∫ τ in (0 : ℝ)..1, mqpReducedInfinitesimalPGF a (mbpScaledPGF a τ 0)) =
      Real.log (mqpTransitionProb a 1 1 1) := by
    have har := ha.isMarkovBranchingRates
    have hq0 : 0 < mbpExtinctionProb a := mbpExtinctionProb_pos har
    have hd := (hasDerivAt_mbpPGF_right ha zero_le_one le_rfl zero_lt_one hq0.ne).unique
      (hasDerivAt_mbpPGF_right_eq_exp ha zero_le_one le_rfl zero_lt_one hq0.ne)
    rw [mbpInfinitesimalPGF_zero] at hd
    have hq11 : mqpTransitionProb a 1 1 1 =
        Real.exp (∫ τ in (0 : ℝ)..1, mqpReducedInfinitesimalPGF a (mbpScaledPGF a τ 0)) := by
      rw [mqpTransitionProb_of_pos a le_rfl le_rfl 1, mbpTransitionProb_one_one_eq ha zero_le_one,
        hd]
      simp only [Nat.cast_one, sub_self, zpow_zero, mul_one, one_mul]
      rw [mbpDecayBase_def, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, one_div,
        ← Real.exp_neg, ← Real.exp_add]
      congr 1
      have hcf : ContinuousOn (fun τ : ℝ ↦
          mbpInfinitesimalPGFDeriv a (mbpPGF a τ 0)) (Icc 0 1) :=
        (continuousOn_mbpInfinitesimalPGFDeriv ha).comp
          ((continuousOn_mbpPGF_Ici har (by norm_num)).mono fun _ hτ ↦ hτ.1)
          fun τ _ ↦ abs_le.mp (abs_mbpPGF_le_one har τ (by norm_num))
      have hconst : mbpInfinitesimalPGFDeriv a (mbpExtinctionProb a) * 1 =
          ∫ _τ in (0 : ℝ)..1, mbpInfinitesimalPGFDeriv a (mbpExtinctionProb a) := by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
      rw [hconst, ← sub_eq_neg_add,
        ← intervalIntegral.integral_sub (hcf.intervalIntegrable_of_Icc zero_le_one)
          intervalIntegrable_const]
      refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun τ _ ↦ ?_)
      rw [mqpReducedInfinitesimalPGF_def, mbpScaledPGF_apply, mul_zero,
        mul_div_cancel₀ _ hq0.ne']
    rw [hq11, Real.log_exp]
  have hQ11_pos : 0 < mqpTransitionProb a 1 1 1 :=
    (theorem12 ha).2.2.2.1 1 le_rfl 1 le_rfl 1 zero_lt_one
  have hQ12_pos : 0 < mqpTransitionProb a 1 2 1 :=
    (theorem12 ha).2.2.2.1 1 le_rfl 2 (by omega) 1 zero_lt_one
  have hsum : HasSum (fun j : ℕ ↦ mqpTransitionProb a 1 j 1) 1 :=
    (theorem12 ha).2.2.1 1 le_rfl 1 zero_le_one
  have hle1 : mqpTransitionProb a 1 1 1 + mqpTransitionProb a 1 2 1 ≤ 1 := by
    have hfin := hsum.summable.sum_le_tsum ({1, 2} : Finset ℕ)
      fun j _ ↦ mqpTransitionProb_nonneg ha 1 j 1
    rw [Finset.sum_pair (by norm_num), hsum.tsum_eq] at hfin
    exact hfin
  have hQ11_lt1 : mqpTransitionProb a 1 1 1 < 1 := by linarith
  have hlog_neg : Real.log (mqpTransitionProb a 1 1 1) < 0 :=
    Real.log_neg hQ11_pos hQ11_lt1
  refine ⟨ha, hode, hG0_zero 1, hint_eq, hint_eq ▸ hlog_neg, ?_⟩
  rw [hint_eq, hG0_zero 1, zero_div, Real.log_zero]
  exact hlog_neg.ne

/-- Uniqueness of the single-ancestor MQP generating function ODE on $[0, 1)$. -/
theorem eq_mqpSinglePGF_of_hasDerivWithinAt {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a) {s : ℝ}
    (hs : s ∈ Ico (0 : ℝ) 1) {G_cand : ℝ → ℝ} (h0 : G_cand 0 = s)
    (hd : ∀ t ≥ 0, HasDerivWithinAt G_cand
      (mqpReducedInfinitesimalPGF a (mbpScaledPGF a t s) * G_cand t) (Ici 0) t) :
    ∀ t ≥ 0, G_cand t = mqpSinglePGF a t s := by
  have har := ha.isMarkovBranchingRates
  let ψ : ℝ → ℝ := fun u ↦ mqpReducedInfinitesimalPGF a (mbpScaledPGF a u s)
  have hψ : ContinuousOn ψ (Ici 0) := (continuousOn_mqpReducedInfinitesimalPGF ha).comp
    (fun u hu ↦ (hasDerivWithinAt_mbpScaledPGF_Ici har hu
      ⟨by linarith [hs.1], hs.2.le⟩).continuousWithinAt)
    fun u hu ↦ abs_le.mp (abs_mbpScaledPGF_le_one ha hu (abs_le.mpr ⟨by linarith [hs.1], hs.2.le⟩))
  intro t ht
  rw [eq_mul_exp_of_hasDerivWithinAt hψ h0 hd t ht, mqpSinglePGF_eq_exp_integral ha ht hs]

/-- Uniform differentiability of $t \mapsto G(t; s)$ across $s \in [0, 1)$:
$(G(t + h; s) - G(t; s)) / h \to h(\widehat{F}(t; s)) G(t; s)$ uniformly on $[0, 1)$ as
$h \downarrow 0$ (and two-sided on $h \to 0, h \ne 0$ when $t > 0$). -/
theorem tendstoUniformlyOn_slope_mqpSinglePGF {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a)
    {t : ℝ} (ht : 0 ≤ t) :
    TendstoUniformlyOn (fun h s ↦ (mqpSinglePGF a (t + h) s - mqpSinglePGF a t s) / h)
      (fun s ↦ mqpReducedInfinitesimalPGF a (mbpScaledPGF a t s) * mqpSinglePGF a t s)
      (𝓝[>] 0) (Ico (0 : ℝ) 1) ∧
    (0 < t → TendstoUniformlyOn (fun h s ↦ (mqpSinglePGF a (t + h) s - mqpSinglePGF a t s) / h)
      (fun s ↦ mqpReducedInfinitesimalPGF a (mbpScaledPGF a t s) * mqpSinglePGF a t s)
      (𝓝[≠] 0) (Ico (0 : ℝ) 1)) := by
  have har := ha.isMarkovBranchingRates
  have hq0 := mbpExtinctionProb_pos har
  have ha0 : 0 ≤ a 0 := har.a_zero_pos.le
  let M : ℝ := 2 * (∑' j : ℕ, |(j : ℝ) * a j|) + 1
  have hM_pos : 0 < M := add_pos_of_nonneg_of_pos
    (mul_nonneg zero_le_two (tsum_nonneg fun _ ↦ abs_nonneg _)) zero_lt_one
  have hh_bdd : ∀ x ∈ Icc (0 : ℝ) 1, |mqpReducedInfinitesimalPGF a x| ≤ M := fun x hx ↦ by
    have hb : ∀ y ∈ Icc (-1 : ℝ) 1, |mbpInfinitesimalPGFDeriv a y| ≤
        ∑' j : ℕ, |(j : ℝ) * a j| := fun y hy ↦ by
      have hs := summable_mbpInfinitesimalPGFDeriv ha (abs_le.mpr hy)
      rw [mbpInfinitesimalPGFDeriv_apply, ← Real.norm_eq_abs]
      exact (norm_tsum_le_tsum_norm hs.norm).trans (hs.norm.tsum_le_tsum (fun j ↦ by
        rw [Real.norm_eq_abs, abs_mul ((j : ℝ) * a j), abs_pow]
        exact mul_le_of_le_one_right (abs_nonneg _)
          (pow_le_one₀ (abs_nonneg y) (abs_le.mpr hy))) ha.summable_abs_mul)
    rw [mqpReducedInfinitesimalPGF_def]
    have h1 := hb (mbpExtinctionProb a * x)
      (mbpExtinctionProb_mul_mem_Icc har ⟨by linarith [hx.1], hx.2⟩)
    have h2 := hb (mbpExtinctionProb a) ⟨by linarith [hq0], mbpExtinctionProb_le_one har⟩
    have htri := abs_sub (mbpInfinitesimalPGFDeriv a (mbpExtinctionProb a * x))
      (mbpInfinitesimalPGFDeriv a (mbpExtinctionProb a))
    dsimp only [M]; linarith
  let L : ℝ := a 0 / mbpExtinctionProb a + |Real.log (mbpDecayBase a)| + 1
  have hL_pos : 0 < L := by dsimp only [L]; positivity
  have hF_lip : ∀ u ≥ 0, ∀ v ≥ 0, ∀ s ∈ Ico (0 : ℝ) 1,
      |mbpScaledPGF a u s - mbpScaledPGF a v s| ≤ L * |u - v| := fun u hu v hv s hs ↦ by
    have hbd : ∀ w ∈ Ici (0 : ℝ), ‖mbpScaledInfinitesimalPGF a (mbpScaledPGF a w s)‖ ≤ L :=
      fun w hw ↦ by
        have hsc : mbpScaledPGF a w s ∈ Icc (0 : ℝ) 1 :=
          ⟨mbpScaledPGF_nonneg har w ⟨hs.1, hs.2.le⟩, mbpScaledPGF_le_one ha hw ⟨hs.1, hs.2.le⟩⟩
        have hnn : 0 ≤ mbpScaledInfinitesimalPGF a (mbpScaledPGF a w s) := by
          rcases eq_or_lt_of_le hsc.2 with h1 | hlt
          · rw [h1, mbpScaledInfinitesimalPGF_one har]
          · exact (mbpScaledInfinitesimalPGF_pos har ⟨hsc.1, hlt⟩).le
        have hup := mbpScaledInfinitesimalPGF_le_div_mbpExtinctionProb_mul_one_sub har hsc
        rw [Real.norm_eq_abs, abs_of_nonneg hnn]
        have h1s : 1 - mbpScaledPGF a w s ≤ 1 := by linarith [hsc.1]
        have hmul : a 0 / mbpExtinctionProb a * (1 - mbpScaledPGF a w s) ≤
            a 0 / mbpExtinctionProb a := mul_le_of_le_one_right (by positivity) h1s
        dsimp only [L]; linarith [abs_nonneg (Real.log (mbpDecayBase a))]
    simpa [Real.norm_eq_abs] using (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun w hw ↦ hasDerivWithinAt_mbpScaledPGF_Ici har hw ⟨by linarith [hs.1], hs.2.le⟩)
      hbd hv hu
  have huc_h : UniformContinuousOn (mqpReducedInfinitesimalPGF a) (Icc 0 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous
      ((continuousOn_mqpReducedInfinitesimalPGF ha).mono fun x hx ↦ ⟨by linarith [hx.1], hx.2⟩)
  have hcore : ∀ ε > 0, ∃ δ > 0, ∀ h : ℝ, h ≠ 0 → |h| < δ → 0 ≤ t + h → ∀ s ∈ Ico (0 : ℝ) 1,
      |mqpReducedInfinitesimalPGF a (mbpScaledPGF a t s) * mqpSinglePGF a t s -
        (mqpSinglePGF a (t + h) s - mqpSinglePGF a t s) / h| < ε := fun ε hε ↦ by
    rw [Metric.uniformContinuousOn_iff] at huc_h
    obtain ⟨η, hη, huc_η⟩ := huc_h (ε / 2) (half_pos hε)
    let δ : ℝ := min (1 / M) (min (η / L) (ε / (2 * M ^ 2)))
    have hδ : 0 < δ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
    refine ⟨δ, hδ, fun h hne hlt hth s hs ↦ ?_⟩
    have hG_nn : 0 ≤ mqpSinglePGF a t s := by
      rw [mqpSinglePGF_def, mqpPGF_def]
      exact tsum_nonneg fun j ↦ mul_nonneg (mqpTransitionProb_nonneg ha 1 j t) (pow_nonneg hs.1 j)
    have hG_le : mqpSinglePGF a t s ≤ 1 := by
      rw [mqpSinglePGF_def, mqpPGF_def, ← tsum_mqpTransitionProb ha le_rfl ht]
      exact (summable_mqpPGF ha le_rfl ht (abs_le.mpr ⟨by linarith [hs.1], hs.2.le⟩)).tsum_le_tsum
        (fun j ↦ mul_le_of_le_one_right (mqpTransitionProb_nonneg ha 1 j t)
          (pow_le_one₀ hs.1 hs.2.le)) (summable_mqpTransitionProb ha le_rfl ht)
    let ψ : ℝ → ℝ := fun u ↦ mqpReducedInfinitesimalPGF a (mbpScaledPGF a (max u 0) s)
    have hψ_c : Continuous ψ := (continuousOn_mqpReducedInfinitesimalPGF ha).comp_continuous
      ((ContinuousOn.comp_continuous (fun u hu ↦
        (hasDerivWithinAt_mbpScaledPGF_Ici har hu ⟨by linarith [hs.1], hs.2.le⟩).continuousWithinAt)
        (continuous_id.max continuous_const) fun x ↦ le_max_right x 0))
      fun x ↦ abs_le.mp (abs_mbpScaledPGF_le_one ha (le_max_right x 0)
        (abs_le.mpr ⟨by linarith [hs.1], hs.2.le⟩))
    let J : ℝ := ∫ u in t..(t + h), ψ u
    have hratio : mqpSinglePGF a (t + h) s = mqpSinglePGF a t s * Real.exp J := by
      have heq_i : ∀ w ≥ 0, ∫ u in (0 : ℝ)..w, mqpReducedInfinitesimalPGF a (mbpScaledPGF a u s) =
          ∫ u in (0 : ℝ)..w, ψ u := fun w hw ↦
        intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun u hu ↦ by
          rw [uIoc_of_le hw] at hu; dsimp only [ψ]; rw [max_eq_left hu.1.le])
      rw [mqpSinglePGF_eq_exp_integral ha hth hs, mqpSinglePGF_eq_exp_integral ha ht hs,
        heq_i (t + h) hth, heq_i t ht, mul_assoc, ← Real.exp_add,
        intervalIntegral.integral_add_adjacent_intervals (hψ_c.intervalIntegrable 0 t)
          (hψ_c.intervalIntegrable t (t + h))]
    have hJ_le : |J| ≤ M * |h| := by
      have hsub : ∀ u ∈ uIoc t (t + h), ‖ψ u‖ ≤ M := fun u _ ↦ by
        rw [Real.norm_eq_abs]; exact hh_bdd _ ⟨mbpScaledPGF_nonneg har _ ⟨hs.1, hs.2.le⟩,
          mbpScaledPGF_le_one ha (le_max_right u 0) ⟨hs.1, hs.2.le⟩⟩
      simpa [J, Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const hsub
    have hJ_le1 : |J| ≤ 1 := hJ_le.trans ((mul_le_mul_of_nonneg_left
      (hlt.le.trans (min_le_left _ _)) hM_pos.le).trans_eq (mul_one_div_cancel hM_pos.ne'))
    have hexp_err : |(Real.exp J - 1 - J) / h| < ε / 2 := by
      rw [abs_div]
      have hsq : |Real.exp J - 1 - J| ≤ M ^ 2 * |h| ^ 2 := by
        calc |Real.exp J - 1 - J| ≤ J ^ 2 := Real.abs_exp_sub_one_sub_id_le hJ_le1
          _ = |J| ^ 2 := (sq_abs J).symm
          _ ≤ (M * |h|) ^ 2 := pow_le_pow_left₀ (abs_nonneg J) hJ_le 2
          _ = M ^ 2 * |h| ^ 2 := by ring
      have hdiv : |Real.exp J - 1 - J| / |h| ≤ M ^ 2 * |h| := by
        rw [div_le_iff₀ (abs_pos.mpr hne)]
        linarith [hsq, show M ^ 2 * |h| ^ 2 = M ^ 2 * |h| * |h| by ring]
      have hlt_eps : |h| < ε / (2 * M ^ 2) :=
        hlt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      exact hdiv.trans_lt (by
        have hmul := mul_lt_mul_of_pos_left hlt_eps (sq_pos_of_pos hM_pos)
        rwa [show M ^ 2 * (ε / (2 * M ^ 2)) = ε / 2 by field_simp [hM_pos.ne']] at hmul)
    have hint_err : |J / h - mqpReducedInfinitesimalPGF a (mbpScaledPGF a t s)| ≤ ε / 2 := by
      have hconst : mqpReducedInfinitesimalPGF a (mbpScaledPGF a t s) =
          (∫ _u in t..(t + h), ψ t) / h := by
        dsimp only [ψ]; rw [max_eq_left ht, intervalIntegral.integral_const, add_sub_cancel_left,
          smul_eq_mul, mul_div_cancel_left₀ _ hne]
      rw [hconst, ← sub_div, ← intervalIntegral.integral_sub (hψ_c.intervalIntegrable t (t + h))
        intervalIntegrable_const, abs_div]
      have hpt : ∀ u ∈ uIoc t (t + h), ‖ψ u - ψ t‖ ≤ ε / 2 := fun u hu ↦ by
        have hu0 : 0 ≤ u := by
          rcases le_total t (t + h) with hle | hge
          · rw [uIoc_of_le hle] at hu; linarith [hu.1]
          · rw [uIoc_of_ge hge] at hu; linarith [hu.1]
        have hut : |u - t| ≤ |h| := by
          rcases le_total t (t + h) with hle | hge
          · rw [uIoc_of_le hle] at hu
            rw [abs_of_nonneg (by linarith [hu.1]), abs_of_nonneg (by linarith)]; linarith [hu.2]
          · rw [uIoc_of_ge hge] at hu
            rw [abs_of_nonpos (by linarith [hu.2]), abs_of_nonpos (by linarith)]; linarith [hu.1]
        dsimp only [ψ]; rw [max_eq_left hu0, max_eq_left ht, Real.norm_eq_abs]
        refine (huc_η _ ⟨mbpScaledPGF_nonneg har u ⟨hs.1, hs.2.le⟩,
          mbpScaledPGF_le_one ha hu0 ⟨hs.1, hs.2.le⟩⟩ _
          ⟨mbpScaledPGF_nonneg har t ⟨hs.1, hs.2.le⟩,
            mbpScaledPGF_le_one ha ht ⟨hs.1, hs.2.le⟩⟩ ?_).le
        rw [Real.dist_eq]
        have hlt_L : |h| < η / L := hlt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
        exact (hF_lip u hu0 t ht s hs).trans_lt
          ((mul_le_mul_of_nonneg_left hut hL_pos.le).trans_lt
            (by simpa [mul_div_cancel₀ _ hL_pos.ne'] using mul_lt_mul_of_pos_left hlt_L hL_pos))
      have hni := intervalIntegral.norm_integral_le_of_norm_le_const hpt
      rw [Real.norm_eq_abs, add_sub_cancel_left] at hni
      exact (div_le_iff₀ (abs_pos.mpr hne)).mpr hni
    have halg : mqpReducedInfinitesimalPGF a (mbpScaledPGF a t s) * mqpSinglePGF a t s -
        (mqpSinglePGF a (t + h) s - mqpSinglePGF a t s) / h =
        -(mqpSinglePGF a t s * ((Real.exp J - 1 - J) / h +
          (J / h - mqpReducedInfinitesimalPGF a (mbpScaledPGF a t s)))) := by
      rw [hratio]; field_simp [hne]; ring
    rw [halg, abs_neg, abs_mul, abs_of_nonneg hG_nn]
    exact (mul_le_of_le_one_left (abs_nonneg _) hG_le).trans_lt
      ((abs_add_le _ _).trans_lt (by linarith))
  refine ⟨Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_,
    fun ht_pos ↦ Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_⟩
  · obtain ⟨δ, hδ, hb⟩ := hcore ε hε
    filter_upwards [inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hδ))
      self_mem_nhdsWithin] with h ⟨hball, hh0⟩ s hs
    rw [Real.dist_eq]; exact hb h hh0.out.ne' (by simpa [Real.dist_eq] using hball)
      (add_nonneg ht hh0.out.le) s hs
  · obtain ⟨δ, hδ, hb⟩ := hcore ε hε
    filter_upwards [inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 (lt_min hδ ht_pos)))
      self_mem_nhdsWithin] with h ⟨hball, hhne⟩ s hs
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at hball
    rw [Real.dist_eq]; exact hb h hhne (hball.trans_le (min_le_left _ _))
      (by linarith [abs_lt.mp (hball.trans_le (min_le_right _ _))]) s hs

private lemma hasSum_mqpQMatrix_row {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a) {i : ℕ}
    (hi : 1 ≤ i) : HasSum (mqpQMatrix a i) 0 := by
  have h1 := mqpQMatrixPGF_eq_Icc ha hi ⟨zero_le_one, le_rfl⟩
  rw [mqpQMatrixPGF_def,
    (mqpAuxGenerator_eq_mbpScaledInfinitesimalPGF ha ⟨zero_le_one, le_rfl⟩).1,
    mbpScaledInfinitesimalPGF_one ha.isMarkovBranchingRates, mqpInfinitesimalPGF_one ha] at h1
  simp only [one_pow, mul_one, mul_zero, add_zero] at h1
  exact h1 ▸ (summable_abs_mqpQMatrix ha i).of_abs.hasSum

private lemma one_sub_pow_le_mul {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (k : ℕ) :
    1 - s ^ k ≤ (k : ℝ) * (1 - s) := by
  induction k with
  | zero => simp
  | succ m ih =>
    have h1 : 1 - s ^ (m + 1) = (1 - s ^ m) + s ^ m * (1 - s) := by rw [pow_succ]; ring
    have h2 : s ^ m * (1 - s) ≤ 1 * (1 - s) :=
      mul_le_mul_of_nonneg_right (pow_le_one₀ hs0 hs1) (sub_nonneg.mpr hs1)
    rw [h1, Nat.cast_add, Nat.cast_one]; linarith

private lemma exists_mqpLyapunov {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a) :
    ∃ V : ℕ → ℝ, (∀ k, 0 ≤ V k) ∧ Tendsto V atTop atTop ∧
      ∀ i ≥ 1, Summable (fun k : ℕ ↦ mqpQMatrix a i k * V k) ∧
        (∑' k : ℕ, mqpQMatrix a i k * V k) ≤ 1 := by
  have hstep : ∀ n : ℕ, ∃ s : ℝ, s ∈ Ico (0 : ℝ) 1 ∧ 1 - s ≤ (1 / 2 : ℝ) ^ (n + 1) ∧
      |mqpReducedInfinitesimalPGF a s| ≤ (1 / 2 : ℝ) ^ (n + 1) := fun n ↦ by
    have hc := (continuousOn_mqpReducedInfinitesimalPGF ha) 1 ⟨by norm_num, le_rfl⟩
    rw [ContinuousWithinAt, mqpReducedInfinitesimalPGF_one, Metric.tendsto_nhdsWithin_nhds] at hc
    obtain ⟨δ, hδ, hb⟩ := hc ((1 / 2 : ℝ) ^ (n + 1)) (by positivity)
    let η : ℝ := min (1 / 2) (min ((1 / 2 : ℝ) ^ (n + 1)) (δ / 2))
    have hη_pos : 0 < η := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
    have hη_le : η ≤ 1 / 2 := min_le_left _ _
    refine ⟨1 - η, ⟨by linarith, by linarith⟩, ?_, ?_⟩
    · simp only [sub_sub_cancel]; exact (min_le_right _ _).trans (min_le_left _ _)
    · have hd := @hb (1 - η) ⟨by linarith, by linarith⟩ (by
        rw [Real.dist_eq, show 1 - η - 1 = -η by ring, abs_neg, abs_of_pos hη_pos]
        exact ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hδ))
      rw [Real.dist_eq, sub_zero] at hd; exact hd.le
  choose sSeq hsSeq using hstep
  have hgeom : HasSum (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) 1 := by
    have hg := hasSum_geometric_two.mul_left (1 / 2 : ℝ)
    rw [show (1 / 2 : ℝ) * 2 = 1 by norm_num] at hg
    exact hg.congr_fun fun n ↦ by rw [pow_succ']
  let V : ℕ → ℝ := fun k ↦ ∑' n : ℕ, (1 - sSeq n ^ k)
  have hV_summ : ∀ k : ℕ, Summable (fun n : ℕ ↦ 1 - sSeq n ^ k) := fun k ↦
    Summable.of_nonneg_of_le
      (fun n ↦ sub_nonneg.mpr (pow_le_one₀ (hsSeq n).1.1 (hsSeq n).1.2.le))
      (fun n ↦ (one_sub_pow_le_mul (hsSeq n).1.1 (hsSeq n).1.2.le k).trans
        (mul_le_mul_of_nonneg_left (hsSeq n).2.1 (Nat.cast_nonneg k)))
      (hgeom.summable.mul_left (k : ℝ))
  have hV_nn : ∀ k : ℕ, 0 ≤ V k := fun k ↦
    tsum_nonneg fun n ↦ sub_nonneg.mpr (pow_le_one₀ (hsSeq n).1.1 (hsSeq n).1.2.le)
  have hV_top : Tendsto V atTop atTop := by
    rw [Filter.tendsto_atTop]; intro M
    obtain ⟨N, hN⟩ := exists_nat_gt (max M 0 + 1)
    have hlim : ∀ m : ℕ, Tendsto (fun k : ℕ ↦ ∑ n ∈ Finset.range m, (1 - sSeq n ^ k))
        atTop (𝓝 (m : ℝ)) := fun m ↦ by
      induction m with
      | zero => simp
      | succ r ih =>
        simp_rw [Finset.sum_range_succ]
        rw [Nat.cast_add, Nat.cast_one]
        refine ih.add ?_
        simpa using tendsto_const_nhds.sub
          (tendsto_pow_atTop_nhds_zero_of_lt_one (hsSeq r).1.1 (hsSeq r).1.2)
    have hM_lt : M < (N : ℝ) := by linarith [le_max_left M 0]
    filter_upwards [(tendsto_order.mp (hlim N)).1 M hM_lt] with k hk
    exact hk.le.trans ((hV_summ k).sum_le_tsum (Finset.range N) fun n _ ↦
      sub_nonneg.mpr (pow_le_one₀ (hsSeq n).1.1 (hsSeq n).1.2.le))
  refine ⟨V, hV_nn, hV_top, fun i hi ↦ ?_⟩
  let F : ℕ → ℕ → ℝ := fun n k ↦ if k = i then 0 else mqpQMatrix a i k * (1 - sSeq n ^ k)
  have hF_nn : ∀ n k, 0 ≤ F n k := fun n k ↦ by
    dsimp only [F]; split_ifs with hki; · exact le_rfl
    exact mul_nonneg (mqpQMatrix_nonneg_of_ne ha (Ne.symm hki))
      (sub_nonneg.mpr (pow_le_one₀ (hsSeq n).1.1 (hsSeq n).1.2.le))
  have hpgf_neg_le : ∀ n : ℕ, -mqpQMatrixPGF a i (sSeq n) ≤ (1 / 2 : ℝ) ^ (n + 1) := fun n ↦ by
    have hs := (hsSeq n).1
    rw [mqpQMatrixPGF_eq ha hi hs,
      (mqpAuxGenerator_eq_mbpScaledInfinitesimalPGF ha ⟨hs.1, hs.2.le⟩).1,
      (mqpInfinitesimalPGF_eq ha ⟨by linarith [hs.1], hs.2.le⟩).2]
    have hm_nn : 0 ≤ ((i - 1 : ℕ) : ℝ) * mbpScaledInfinitesimalPGF a (sSeq n) *
        sSeq n ^ (i - 1) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (mbpScaledInfinitesimalPGF_pos ha.isMarkovBranchingRates hs).le) (pow_nonneg hs.1 _)
    have hh_le : -(sSeq n * mqpReducedInfinitesimalPGF a (sSeq n) * sSeq n ^ (i - 1)) ≤
        (1 / 2 : ℝ) ^ (n + 1) := by
      have hpow : sSeq n * sSeq n ^ (i - 1) ≤ 1 :=
        (mul_le_of_le_one_right hs.1 (pow_le_one₀ hs.1 hs.2.le)).trans hs.2.le
      calc -(sSeq n * mqpReducedInfinitesimalPGF a (sSeq n) * sSeq n ^ (i - 1))
          = (-mqpReducedInfinitesimalPGF a (sSeq n)) * (sSeq n * sSeq n ^ (i - 1)) := by ring
        _ ≤ |mqpReducedInfinitesimalPGF a (sSeq n)| * (sSeq n * sSeq n ^ (i - 1)) :=
          mul_le_mul_of_nonneg_right (neg_le_abs _)
            (mul_nonneg hs.1 (pow_nonneg hs.1 _))
        _ ≤ |mqpReducedInfinitesimalPGF a (sSeq n)| * 1 :=
          mul_le_mul_of_nonneg_left hpow (abs_nonneg _)
        _ ≤ (1 / 2 : ℝ) ^ (n + 1) := by linarith [(hsSeq n).2.2]
    linarith [show -((((i - 1 : ℕ) : ℝ) * mbpScaledInfinitesimalPGF a (sSeq n) +
        sSeq n * mqpReducedInfinitesimalPGF a (sSeq n)) * sSeq n ^ (i - 1)) =
      -(((i - 1 : ℕ) : ℝ) * mbpScaledInfinitesimalPGF a (sSeq n) * sSeq n ^ (i - 1)) +
        -(sSeq n * mqpReducedInfinitesimalPGF a (sSeq n) * sSeq n ^ (i - 1)) by ring]
  have hF_row : ∀ n : ℕ, HasSum (F n)
      (-mqpQMatrixPGF a i (sSeq n) - mqpQMatrix a i i * (1 - sSeq n ^ i)) := fun n ↦ by
    have hs_pgf : HasSum (fun k : ℕ ↦ mqpQMatrix a i k * sSeq n ^ k)
        (mqpQMatrixPGF a i (sSeq n)) := by
      rw [mqpQMatrixPGF_def]
      refine (Summable.of_norm_bounded (summable_abs_mqpQMatrix ha i) fun k ↦ ?_).hasSum
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (hsSeq n).1.1]
      exact mul_le_of_le_one_right (abs_nonneg _)
        (pow_le_one₀ (hsSeq n).1.1 (hsSeq n).1.2.le)
    have hdiff := ((hasSum_mqpQMatrix_row ha hi).sub hs_pgf).sub
      (hasSum_ite_eq i (mqpQMatrix a i i * (1 - sSeq n ^ i)))
    rw [zero_sub] at hdiff
    refine hdiff.congr_fun fun k ↦ ?_
    dsimp only [F]; by_cases hki : k = i
    · subst hki; simp; ring
    · simp [hki]; ring
  have hF_prod : Summable (fun p : ℕ × ℕ ↦ F p.1 p.2) :=
    (summable_prod_of_nonneg fun p ↦ hF_nn p.1 p.2).mpr
      ⟨fun n ↦ (hF_row n).summable,
        Summable.of_nonneg_of_le (fun n ↦ tsum_nonneg (hF_nn n)) (fun n ↦ by
          have hdiag_le : -mqpQMatrix a i i * (1 - sSeq n ^ i) ≤
              (-mqpQMatrix a i i * (i : ℝ)) * (1 / 2 : ℝ) ^ (n + 1) := by
            have hq_pos : 0 ≤ -mqpQMatrix a i i :=
              neg_nonneg.mpr (mqpQMatrix_diag_lt_zero ha hi).le
            have h1 := (one_sub_pow_le_mul (hsSeq n).1.1 (hsSeq n).1.2.le i).trans
              (mul_le_mul_of_nonneg_left (hsSeq n).2.1 (Nat.cast_nonneg i))
            linarith [mul_le_mul_of_nonneg_left h1 hq_pos]
          have hts := (hF_row n).tsum_eq
          linarith [hpgf_neg_le n])
          (hgeom.summable.mul_left (1 + -mqpQMatrix a i i * (i : ℝ)))⟩
  have hcol : ∀ k : ℕ, Summable (fun n : ℕ ↦ F n k) := fun k ↦
    hF_prod.comp_injective (Prod.mk_left_injective k)
  have hcol_eq : ∀ k : ℕ, (∑' n : ℕ, F n k) = if k = i then 0 else mqpQMatrix a i k * V k :=
    fun k ↦ by
      dsimp only [F, V]; by_cases hki : k = i
      · subst hki; simp
      · simp [hki, tsum_mul_left]
  have hoff_hasSum : HasSum (fun k : ℕ ↦ if k = i then 0 else mqpQMatrix a i k * V k)
      (∑' n : ℕ, ∑' k : ℕ, F n k) := by
    have hs_k : HasSum (fun k : ℕ ↦ ∑' n : ℕ, F n k) (∑' n : ℕ, ∑' k : ℕ, F n k) := by
      rw [← Summable.tsum_comm' hF_prod (fun n ↦ (hF_row n).summable) hcol]
      exact (hF_prod.prod_symm.hasSum.prod_fiberwise fun k ↦ (hcol k).hasSum).summable.hasSum
    exact hs_k.congr_fun fun k ↦ (hcol_eq k).symm
  have hdiag_hasSum : HasSum (fun n : ℕ ↦ mqpQMatrix a i i * (1 - sSeq n ^ i))
      (mqpQMatrix a i i * V i) := (hV_summ i).hasSum.mul_left _
  have hfull_hasSum : HasSum (fun k : ℕ ↦ mqpQMatrix a i k * V k)
      ((∑' n : ℕ, ∑' k : ℕ, F n k) + mqpQMatrix a i i * V i) :=
    (hoff_hasSum.add (hasSum_ite_eq i (mqpQMatrix a i i * V i))).congr_fun fun k ↦ by
      by_cases hki : k = i <;> simp [hki]
  refine ⟨hfull_hasSum.summable, ?_⟩
  rw [hfull_hasSum.tsum_eq]
  have hsum_n : HasSum (fun n : ℕ ↦ -mqpQMatrixPGF a i (sSeq n))
      ((∑' n : ℕ, ∑' k : ℕ, F n k) + mqpQMatrix a i i * V i) := by
    have hfn : Summable (fun n : ℕ ↦ ∑' k : ℕ, F n k) :=
      (hF_prod.hasSum.prod_fiberwise fun n ↦ (hF_row n).summable.hasSum).summable
    exact (hfn.hasSum.add hdiag_hasSum).congr_fun fun n ↦ by
      rw [(hF_row n).tsum_eq]; ring
  rw [← hsum_n.tsum_eq, ← hgeom.tsum_eq]
  exact hsum_n.summable.tsum_le_tsum hpgf_neg_le hgeom.summable

private lemma deriv_nonneg_of_le_on_Ico {f : ℝ → ℝ} {t₀ f' : ℝ} (ht₀ : 0 < t₀)
    (hd : HasDerivAt f f' t₀) (hle : ∀ t ∈ Ico 0 t₀, f t ≤ f t₀) : 0 ≤ f' := by
  have hsl := hasDerivWithinAt_iff_tendsto_slope.mp (hd.hasDerivWithinAt (s := Iio t₀))
  rw [show Iio t₀ \ {t₀} = Iio t₀ by
    ext x; simp only [Set.mem_sdiff, mem_Iio, mem_singleton_iff, and_iff_left_iff_imp]
    exact ne_of_lt] at hsl
  refine ge_of_tendsto hsl ?_
  filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds ht₀), self_mem_nhdsWithin] with t ht0 htt₀
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (hle t ⟨ht0.out.le, htt₀⟩))
    (sub_nonpos.mpr htt₀.out.le)

private lemma nonpos_of_backward_kolmogorov_subsolution {a : ℕ → ℝ}
    (ha : HasFiniteBranchingMean a) {D : ℕ → ℝ → ℝ}
    (hD0 : ∀ i ≥ 1, D i 0 ≤ 0)
    (hDbdd : ∃ B ≥ 0, ∀ i ≥ 1, ∀ t ≥ 0, D i t ≤ B)
    (hDc : ∀ i ≥ 1, ContinuousOn (D i) (Ici 0))
    (hDd : ∀ i ≥ 1, ∀ t > 0, Summable (fun k : ℕ ↦ mqpQMatrix a i k * D k t) ∧
      HasDerivAt (D i) (∑' k : ℕ, mqpQMatrix a i k * D k t) t) :
    ∀ i ≥ 1, ∀ T ≥ 0, D i T ≤ 0 := by
  obtain ⟨V, hV_nn, hV_top, hV_drift⟩ := exists_mqpLyapunov ha
  obtain ⟨B, hB0, hB⟩ := hDbdd
  intro i₁ hi₁ T hT
  rcases eq_or_lt_of_le hT with rfl | hT_pos; · exact hD0 i₁ hi₁
  by_contra hpos_T; push Not at hpos_T
  let ε : ℝ := D i₁ T / (2 * (V i₁ + 2 * T + 1))
  have hden1 : 0 < V i₁ + 2 * T + 1 := by linarith [hV_nn i₁]
  have hden_pos : 0 < 2 * (V i₁ + 2 * T + 1) := by linarith
  have hε_pos : 0 < ε := div_pos hpos_T hden_pos
  have hV_ev := (Filter.tendsto_atTop.mp hV_top) (B / ε + 1)
  rw [Filter.eventually_atTop] at hV_ev
  obtain ⟨N₁, hN₁⟩ := hV_ev
  let N : ℕ := max i₁ N₁
  have hi₁_le : i₁ ≤ N := le_max_left _ _
  let W : ℕ → ℝ → ℝ := fun i t ↦ D i t - ε * (V i + 2 * t + 1)
  have hW_T_pos : 0 < W i₁ T := by
    dsimp only [W, ε]
    have hval : D i₁ T / (2 * (V i₁ + 2 * T + 1)) * (V i₁ + 2 * T + 1) = D i₁ T / 2 := by
      field_simp [hden1.ne']
    linarith
  have hW_cont : ∀ i ≥ 1, ContinuousOn (W i) (Icc 0 T) := fun i hi ↦
    ((hDc i hi).mono Icc_subset_Ici_self).sub
      (continuousOn_const.mul ((continuousOn_const.add
        (continuousOn_const.mul continuousOn_id)).add continuousOn_const))
  have hmax_t : ∀ i : ℕ, ∃ t ∈ Icc (0 : ℝ) T, ∀ u ∈ Icc (0 : ℝ) T,
      (if 1 ≤ i then W i u else 0) ≤ (if 1 ≤ i then W i t else 0) := fun i ↦ by
    by_cases hi : 1 ≤ i
    · simp only [hi, ↓reduceIte]
      obtain ⟨t, ht, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT) (hW_cont i hi)
      exact ⟨t, ht, fun u hu ↦ hmax hu⟩
    · exact ⟨0, ⟨le_rfl, hT⟩, fun u _ ↦ by simp [hi]⟩
  choose tMax htMax using hmax_t
  have hfin_ne : (Finset.Icc 1 N).Nonempty := ⟨i₁, Finset.mem_Icc.mpr ⟨hi₁, hi₁_le⟩⟩
  obtain ⟨i₀, hi₀_mem, hi₀_max⟩ := Finset.exists_max_image (Finset.Icc 1 N)
    (fun i ↦ W i (tMax i)) hfin_ne
  have hi₀_1 : 1 ≤ i₀ := (Finset.mem_Icc.mp hi₀_mem).1
  let t₀ : ℝ := tMax i₀
  have ht₀_mem : t₀ ∈ Icc (0 : ℝ) T := (htMax i₀).1
  have hW_pos : 0 < W i₀ t₀ := by
    have h1 : W i₁ T ≤ W i₁ (tMax i₁) := by
      have hm := (htMax i₁).2 T ⟨hT, le_rfl⟩
      simpa [hi₁] using hm
    exact hW_T_pos.trans_le (h1.trans (hi₀_max i₁ (Finset.mem_Icc.mpr ⟨hi₁, hi₁_le⟩)))
  have ht₀_pos : 0 < t₀ := by
    refine lt_of_le_of_ne ht₀_mem.1 fun hz ↦ ?_
    have hW0 : W i₀ 0 ≤ 0 := by
      dsimp only [W]
      have hd0 := hD0 i₀ hi₀_1
      have hvp : 0 ≤ ε * (V i₀ + 2 * 0 + 1) := mul_nonneg hε_pos.le (by linarith [hV_nn i₀])
      linarith
    rw [← hz] at hW_pos
    linarith
  have hW_le_all : ∀ k ≥ 1, W k t₀ ≤ W i₀ t₀ := fun k hk1 ↦ by
    by_cases hkN : k ≤ N
    · have h1 : W k t₀ ≤ W k (tMax k) := by
        have hm := (htMax k).2 t₀ ht₀_mem
        simpa [hk1] using hm
      exact h1.trans (hi₀_max k (Finset.mem_Icc.mpr ⟨hk1, hkN⟩))
    · have hk_ge : N₁ ≤ k := (le_max_right i₁ N₁).trans (Nat.le_of_not_le hkN)
      have hVk : B / ε + 1 ≤ V k := hN₁ k hk_ge
      have hεVk : B + ε ≤ ε * V k := by
        have hm := mul_le_mul_of_nonneg_left hVk hε_pos.le
        rwa [mul_add, mul_div_cancel₀ _ hε_pos.ne', mul_one] at hm
      have hDk : D k t₀ ≤ B := hB k hk1 t₀ ht₀_mem.1
      have hneg : W k t₀ < 0 := by
        dsimp only [W]
        have hpos_extra : 0 < ε * (2 * t₀ + 1) := mul_pos hε_pos (by linarith)
        linarith
      exact hneg.le.trans hW_pos.le
  let C₀ : ℝ := W i₀ t₀ + ε * (2 * t₀ + 1)
  have hq_term_le : ∀ k : ℕ,
      mqpQMatrix a i₀ k * D k t₀ ≤ mqpQMatrix a i₀ k * (ε * V k + C₀) := fun k ↦ by
    rcases eq_or_ne k 0 with rfl | hk0; · simp
    by_cases hki : k = i₀
    · subst hki
      have heq : D k t₀ = ε * V k + C₀ := by dsimp only [C₀, W]; ring
      rw [heq]
    · have hle_k : D k t₀ ≤ ε * V k + C₀ := by
        have hw := hW_le_all k (by omega)
        dsimp only [C₀, W] at hw ⊢; linarith
      exact mul_le_mul_of_nonneg_left hle_k (mqpQMatrix_nonneg_of_ne ha (Ne.symm hki))
  obtain ⟨hs_D, hd_D⟩ := hDd i₀ hi₀_1 t₀ ht₀_pos
  obtain ⟨hs_V, hle_V⟩ := hV_drift i₀ hi₀_1
  have hs_rhs : HasSum (fun k : ℕ ↦ mqpQMatrix a i₀ k * (ε * V k + C₀))
      (ε * (∑' k : ℕ, mqpQMatrix a i₀ k * V k)) := by
    have h1 := (hs_V.hasSum.mul_left ε).add ((hasSum_mqpQMatrix_row ha hi₀_1).mul_right C₀)
    rw [zero_mul, add_zero] at h1
    exact h1.congr_fun fun k ↦ by ring
  have hderiv_D_le : (∑' k : ℕ, mqpQMatrix a i₀ k * D k t₀) ≤ ε :=
    (hs_D.tsum_le_tsum hq_term_le hs_rhs.summable).trans
      ((hs_rhs.tsum_eq.le).trans (by nlinarith))
  have hd_W : HasDerivAt (W i₀) ((∑' k : ℕ, mqpQMatrix a i₀ k * D k t₀) - 2 * ε) t₀ := by
    have hd_lin : HasDerivAt (fun t : ℝ ↦ ε * (V i₀ + 2 * t + 1)) (2 * ε) t₀ := by
      have h1 := (((hasDerivAt_id t₀).const_mul (2 : ℝ)).const_add (V i₀)).add_const (1 : ℝ)
      exact (h1.const_mul ε).congr_deriv (by ring)
    exact hd_D.sub hd_lin
  have hge0 : 0 ≤ (∑' k : ℕ, mqpQMatrix a i₀ k * D k t₀) - 2 * ε :=
    deriv_nonneg_of_le_on_Ico ht₀_pos hd_W fun t ht ↦ by
      have hm := (htMax i₀).2 t ⟨ht.1, ht.2.le.trans ht₀_mem.2⟩
      simpa [hi₀_1] using hm
  linarith

/-- Uniqueness of bounded solutions to the backward Kolmogorov system
$\mathcal{Q}'_{ij}(t) = \sum_{k \ge 1} q_{ik} \mathcal{Q}_{kj}(t)$ with initial condition
$\mathcal{Q}_{ij}(0) = \delta_{ij}$ on $\mathcal{E} = \{1, 2, \dots\}$. -/
theorem eq_mqpTransitionProb_of_backward_kolmogorov {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a)
    {R : ℕ → ℕ → ℝ → ℝ}
    (hR_bdd : ∀ i ≥ 1, ∀ j ≥ 1, ∀ t ≥ 0, |R i j t| ≤ 1)
    (hR_zero : ∀ i ≥ 1, ∀ j ≥ 1, R i j 0 = if i = j then 1 else 0)
    (hR_deriv : ∀ i ≥ 1, ∀ j ≥ 1, ∀ t ≥ 0,
      HasDerivWithinAt (R i j) (∑' k : ℕ, mqpQMatrix a i k * R k j t) (Ici 0) t) :
    ∀ i ≥ 1, ∀ j ≥ 1, ∀ t ≥ 0, R i j t = mqpTransitionProb a i j t := by
  intro i hi j hj t ht
  have hs_R : ∀ i' ≥ 1, ∀ u ≥ 0, Summable (fun k : ℕ ↦ mqpQMatrix a i' k * R k j u) :=
    fun i' _ u hu ↦ Summable.of_norm_bounded (summable_abs_mqpQMatrix ha i') fun k ↦ by
      rcases eq_or_ne k 0 with rfl | hk0; · simp
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (hR_bdd k (by omega) j hj u hu)
  have hQ_deriv : ∀ i' ≥ 1, ∀ u ≥ 0,
      Summable (fun k : ℕ ↦ mqpQMatrix a i' k * mqpTransitionProb a k j u) ∧
      HasDerivWithinAt (mqpTransitionProb a i' j)
        (∑' k : ℕ, mqpQMatrix a i' k * mqpTransitionProb a k j u) (Ici 0) u :=
    fun i' hi' u hu ↦ by
      obtain ⟨hs, heq⟩ := deriv_mqpTransitionProb_eq_tsum_mqpQMatrix_mul ha hi' hj hu
      exact ⟨hs, heq ▸ (differentiableOn_mqpTransitionProb_Ici ha i' j u hu).hasDerivWithinAt⟩
  have hR_cont : ∀ i' ≥ 1, ContinuousOn (R i' j) (Ici 0) :=
    fun i' hi' u hu ↦ (hR_deriv i' hi' j hj u hu).continuousWithinAt
  have hsub : R i j t - mqpTransitionProb a i j t ≤ 0 :=
    nonpos_of_backward_kolmogorov_subsolution ha
      (D := fun i' u ↦ R i' j u - mqpTransitionProb a i' j u)
      (fun i' hi' ↦ by rw [hR_zero i' hi' j hj, mqpTransitionProb_zero_time a hi' j, sub_self])
      ⟨2, by norm_num, fun i' hi' u hu ↦ by
        have h1 := (le_abs_self _).trans (hR_bdd i' hi' j hj u hu)
        have h2 := mqpTransitionProb_nonneg ha i' j u
        linarith⟩
      (fun i' hi' ↦ (hR_cont i' hi').sub
        (uniformContinuousOn_mqpTransitionProb ha hi' hj).continuousOn)
      (fun i' hi' u hu ↦ by
        have h1 := (hR_deriv i' hi' j hj u hu.le).hasDerivAt (Ici_mem_nhds hu)
        obtain ⟨hsQ, hdQ⟩ := hQ_deriv i' hi' u hu.le
        have h2 := hdQ.hasDerivAt (Ici_mem_nhds hu)
        have hsD := ((hs_R i' hi' u hu.le).sub hsQ).congr fun k ↦ (mul_sub _ _ _).symm
        refine ⟨hsD, (h1.sub h2).congr_deriv ?_⟩
        rw [← (hs_R i' hi' u hu.le).tsum_sub hsQ]
        exact tsum_congr fun k ↦ (mul_sub _ _ _).symm)
      i hi t ht
  have hsup : mqpTransitionProb a i j t - R i j t ≤ 0 :=
    nonpos_of_backward_kolmogorov_subsolution ha
      (D := fun i' u ↦ mqpTransitionProb a i' j u - R i' j u)
      (fun i' hi' ↦ by rw [mqpTransitionProb_zero_time a hi' j, hR_zero i' hi' j hj, sub_self])
      ⟨2, by norm_num, fun i' hi' u hu ↦ by
        have h1 := mqpTransitionProb_le_one ha hi' j hu
        have h2 := (neg_le_abs _).trans (hR_bdd i' hi' j hj u hu)
        linarith⟩
      (fun i' hi' ↦ (uniformContinuousOn_mqpTransitionProb ha hi' hj).continuousOn.sub
        (hR_cont i' hi'))
      (fun i' hi' u hu ↦ by
        obtain ⟨hsQ, hdQ⟩ := hQ_deriv i' hi' u hu.le
        have h1 := hdQ.hasDerivAt (Ici_mem_nhds hu)
        have h2 := (hR_deriv i' hi' j hj u hu.le).hasDerivAt (Ici_mem_nhds hu)
        have hsD := (hsQ.sub (hs_R i' hi' u hu.le)).congr fun k ↦ (mul_sub _ _ _).symm
        refine ⟨hsD, (h1.sub h2).congr_deriv ?_⟩
        rw [← hsQ.tsum_sub (hs_R i' hi' u hu.le)]
        exact tsum_congr fun k ↦ (mul_sub _ _ _).symm)
      i hi t ht
  linarith

/-- Uniform time-differentiability of $G(t; s)$ on $[0, 1)$, uniqueness of the backward Kolmogorov
transition family $\{\mathcal{Q}_{ij}(t)\}$, and unique generating-function ODE characterization
$\partial_t G(t; s) = h(\widehat{F}(t; s)) G(t; s)$ with $G(0; s) = s$. -/
theorem theorem14 {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a) :
    (∀ t ≥ 0,
      TendstoUniformlyOn (fun h s ↦ (mqpSinglePGF a (t + h) s - mqpSinglePGF a t s) / h)
        (fun s ↦ mqpReducedInfinitesimalPGF a (mbpScaledPGF a t s) * mqpSinglePGF a t s)
        (𝓝[>] 0) (Ico (0 : ℝ) 1)) ∧
    (∀ s : ℝ, mqpSinglePGF a 0 s = s) ∧
    (∀ t ≥ 0, ∀ s ∈ Ico (0 : ℝ) 1,
      HasDerivWithinAt (fun u : ℝ ↦ mqpSinglePGF a u s)
        (mqpReducedInfinitesimalPGF a (mbpScaledPGF a t s) * mqpSinglePGF a t s) (Ici 0) t) ∧
    (∀ s ∈ Ico (0 : ℝ) 1, ∀ G_cand : ℝ → ℝ,
      G_cand 0 = s →
      (∀ t ≥ 0, HasDerivWithinAt G_cand
        (mqpReducedInfinitesimalPGF a (mbpScaledPGF a t s) * G_cand t) (Ici 0) t) →
      ∀ t ≥ 0, G_cand t = mqpSinglePGF a t s) ∧
    (∀ R : ℕ → ℕ → ℝ → ℝ,
      (∀ i ≥ 1, ∀ j ≥ 1, ∀ t ≥ 0, |R i j t| ≤ 1) →
      (∀ i ≥ 1, ∀ j ≥ 1, R i j 0 = if i = j then 1 else 0) →
      (∀ i ≥ 1, ∀ j ≥ 1, ∀ t ≥ 0,
        HasDerivWithinAt (R i j) (∑' k : ℕ, mqpQMatrix a i k * R k j t) (Ici 0) t) →
      ∀ i ≥ 1, ∀ j ≥ 1, ∀ t ≥ 0, R i j t = mqpTransitionProb a i j t) :=
  ⟨fun _ ht ↦ (tendstoUniformlyOn_slope_mqpSinglePGF ha ht).1,
    mqpSinglePGF_zero_time a,
    fun _ ht _ hs ↦ hasDerivWithinAt_mqpSinglePGF_Ici ha ht hs,
    fun _ hs _ h0 hd ↦ eq_mqpSinglePGF_of_hasDerivWithinAt ha hs h0 hd,
    fun _ hbdd h0 hd ↦ eq_mqpTransitionProb_of_backward_kolmogorov ha hbdd h0 hd⟩

end Papers.arxiv_2201_01941

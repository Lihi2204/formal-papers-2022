module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hossein Teimoori Faal, "On Gosper-Karaji
   algebraic Identities", arXiv:2212.10979, https://arxiv.org/abs/2212.10979. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
public import PaperLib.Combinatorics.Derangements.Analytic
public import PaperLib.NumberTheory.Harmonic.LinearEulerSum
public import Papers.arxiv_2212_10979.KarajiSumming

import Mathlib.Analysis.PSeriesComplex
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Partial Zeta Series, Incomplete Gamma Derangement Sums, and 3D Zeta Repair

This module formalizes Examples 1.1, 1.2, and 1.4 of Section 1 (Introduction) of Hossein Teimoori
Faal, *On Gosper-Karaji algebraic Identities* (`arXiv:2212.10979`,
`GosperKarajiDec2022.tex`, lines 171–200 and 234–241), covering the
quadratic partial-zeta series obtained from 2D Karaji L-summing, the incomplete-Gamma integral and
combinatorial L-summing identities for derangements, and the counterexample plus repaired cubic
partial-zeta series from 3D Karaji L-summing (Erratum 3).

## Main declarations

- **Partial zeta sums and quadratic zeta series (Example 1.1)**:
  `Papers.arxiv_2212_10979.partialZeta`,
  `Papers.arxiv_2212_10979.partialZeta_def`,
  `Papers.arxiv_2212_10979.partialZeta_zero`,
  `Papers.arxiv_2212_10979.partialZeta_succ`,
  `Papers.arxiv_2212_10979.partialZeta_eq_sum_range`,
  `Papers.arxiv_2212_10979.partialZeta_ofReal`,
  `Papers.arxiv_2212_10979.sum_partialZeta_div_cpow`,
  `Papers.arxiv_2212_10979.summable_partialZeta_div_cpow`,
  `Papers.arxiv_2212_10979.hasSum_partialZeta_div_cpow`,
  `Papers.arxiv_2212_10979.tsum_partialZeta_div_cpow`,
  `Papers.arxiv_2212_10979.summable_genHarmonic_div_rpow`,
  `Papers.arxiv_2212_10979.tsum_genHarmonic_div_rpow`,
  `Papers.arxiv_2212_10979.linearEulerSum_eq_tsum_partialZeta_re`,
  `Papers.arxiv_2212_10979.linearEulerSum_diag_of_karaji`
- **Incomplete Gamma function and derangement identities (Example 1.2)**:
  `Papers.arxiv_2212_10979.incompleteGamma`,
  `Papers.arxiv_2212_10979.incompleteGamma_def`,
  `Papers.arxiv_2212_10979.incompleteGamma_eq_upperIncompleteGamma`,
  `Papers.arxiv_2212_10979.incompleteGamma_nat_succ_neg_one`,
  `Papers.arxiv_2212_10979.numDerangements_eq_inv_exp_mul_incompleteGamma`,
  `Papers.arxiv_2212_10979.numDerangements_eq_inv_exp_mul_integral`,
  `Papers.arxiv_2212_10979.card_derangements_fin_eq_inv_exp_mul_integral`,
  `Papers.arxiv_2212_10979.numDerangements_le_mul`,
  `Papers.arxiv_2212_10979.karaji_derangements_sum_int`,
  `Papers.arxiv_2212_10979.karaji_derangements_sum`,
  `Papers.arxiv_2212_10979.karaji_derangements_sum_real`,
  `Papers.arxiv_2212_10979.karaji_derangements_integral_sum`,
  `Papers.arxiv_2212_10979.karaji_derangements_incompleteGamma_sum`
- **Cubic partial-zeta identity and Erratum 3 counterexample (Example 1.4)**:
  `Papers.arxiv_2212_10979.sum_partialZeta_sq_sub_div_cpow`,
  `Papers.arxiv_2212_10979.summable_partialZeta_sq_sub_div_cpow`,
  `Papers.arxiv_2212_10979.hasSum_partialZeta_sq_sub_div_cpow`,
  `Papers.arxiv_2212_10979.tsum_partialZeta_sq_sub_div_cpow`,
  `Papers.arxiv_2212_10979.summable_genHarmonic_sq_sub_div_rpow`,
  `Papers.arxiv_2212_10979.tsum_genHarmonic_sq_sub_div_rpow`,
  `Papers.arxiv_2212_10979.erratum3_zeta_3d_counterexample`

## Source correspondence

- `GosperKarajiDec2022.tex`, Section 1 (lines 171–200, 234–241):
  - Example 1.1 (lines 171–181): `Papers.arxiv_2212_10979.partialZeta`,
    `Papers.arxiv_2212_10979.sum_partialZeta_div_cpow`,
    `Papers.arxiv_2212_10979.tsum_partialZeta_div_cpow`,
    `Papers.arxiv_2212_10979.tsum_genHarmonic_div_rpow`,
    `Papers.arxiv_2212_10979.linearEulerSum_diag_of_karaji`
  - Example 1.2 (lines 183–200): `Papers.arxiv_2212_10979.incompleteGamma`,
    `Papers.arxiv_2212_10979.incompleteGamma_eq_upperIncompleteGamma`,
    `Papers.arxiv_2212_10979.incompleteGamma_nat_succ_neg_one`,
    `Papers.arxiv_2212_10979.numDerangements_eq_inv_exp_mul_incompleteGamma`,
    `Papers.arxiv_2212_10979.numDerangements_eq_inv_exp_mul_integral`,
    `Papers.arxiv_2212_10979.card_derangements_fin_eq_inv_exp_mul_integral`,
    `Papers.arxiv_2212_10979.karaji_derangements_sum`,
    `Papers.arxiv_2212_10979.karaji_derangements_integral_sum`,
    `Papers.arxiv_2212_10979.karaji_derangements_incompleteGamma_sum`
  - Example 1.4 (lines 234–241): `Papers.arxiv_2212_10979.erratum3_zeta_3d_counterexample`,
    `Papers.arxiv_2212_10979.sum_partialZeta_sq_sub_div_cpow`,
    `Papers.arxiv_2212_10979.tsum_partialZeta_sq_sub_div_cpow`,
    `Papers.arxiv_2212_10979.tsum_genHarmonic_sq_sub_div_rpow`

## Formalization Notes

- **Erratum 3 (Example 1.4, lines 234–241)**: the printed 3D partial-zeta identity omits the
  square on $\zeta_k(s)$ in the first term and writes $(\zeta^2(s) - \zeta(3s)) / 2$ instead of
  $(\zeta^3(s) - \zeta(3s)) / 3$; witnessed at `s = 2` in
  `Papers.arxiv_2212_10979.erratum3_zeta_3d_counterexample` and repaired in
  `Papers.arxiv_2212_10979.tsum_partialZeta_sq_sub_div_cpow`.
- **Example 1.1 domain note (lines 173–175)**: the source writes `$s \in \Re(s)$` where
  $\mathrm{Re}(s) > 1$ (or real $s > 1$) is required for convergence of the Dirichlet series;
  formalized for `s : ℂ` with `1 < s.re` (`Papers.arxiv_2212_10979.tsum_partialZeta_div_cpow`)
  and `s : ℝ` with `1 < s` (`Papers.arxiv_2212_10979.tsum_genHarmonic_div_rpow`).
- **Example 1.2 bound-variable note (lines 192, 197)**: the source prints
  $f(i) = \Gamma(n+1, -1) = e \times D_n$ and $\sum_{i=1}^n D(k)$ with free variable typos for
  the bound index $i$; all Lean statements use the intended bound index $i$.
-/

public section

namespace Papers.arxiv_2212_10979

open Filter Finset
open scoped Topology

private lemma sum_Icc_one_eq_sum_range_succ {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, f k) = ∑ k ∈ Finset.range n, f (k + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_Icc_succ_top (Nat.succ_pos n), ih, Finset.sum_range_succ]

/-! ### Example 1.1: Partial Zeta Sums and Infinite Quadratic Zeta Series -/

/-- Partial Dirichlet sum `ζ_n(s) = ∑_{k=1}^n k^{-s}` for `n : ℕ` and `s : ℂ`. -/
noncomputable def partialZeta (n : ℕ) (s : ℂ) : ℂ :=
  ∑ k ∈ Finset.Icc 1 n, (k : ℂ) ^ (-s)

/-- Unfolding equation for `partialZeta`. -/
lemma partialZeta_def (n : ℕ) (s : ℂ) :
    partialZeta n s = ∑ k ∈ Finset.Icc 1 n, (k : ℂ) ^ (-s) := by rfl

/-- At `n = 0`, `partialZeta 0 s = 0`. -/
@[simp, grind =]
lemma partialZeta_zero (s : ℂ) : partialZeta 0 s = 0 := by simp [partialZeta_def]

/-- Successor recurrence `partialZeta (n + 1) s = partialZeta n s + (n + 1 : ℂ) ^ (-s)`. -/
@[simp, grind =]
lemma partialZeta_succ (n : ℕ) (s : ℂ) :
    partialZeta (n + 1) s = partialZeta n s + (n + 1 : ℂ) ^ (-s) := by
  rw [partialZeta_def, Finset.sum_Icc_succ_top (Nat.succ_pos n), ← partialZeta_def]; push_cast; rfl

/-- Range-indexed form `partialZeta n s = ∑ k ∈ Finset.range n, (k + 1 : ℂ) ^ (-s)`. -/
lemma partialZeta_eq_sum_range (n : ℕ) (s : ℂ) :
    partialZeta n s = ∑ k ∈ Finset.range n, (k + 1 : ℂ) ^ (-s) := by
  rw [partialZeta_def, sum_Icc_one_eq_sum_range_succ]
  exact Finset.sum_congr rfl fun k _ ↦ by push_cast; rfl

/-- Bridge to real generalized harmonic numbers:
`partialZeta n (s : ℂ) = Harmonic.genHarmonic n s`. -/
theorem partialZeta_ofReal (n : ℕ) (s : ℝ) :
    partialZeta n (s : ℂ) = ((Harmonic.genHarmonic n s : ℝ) : ℂ) := by
  rw [partialZeta_def, Harmonic.genHarmonic_def, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg, Complex.ofReal_cpow (Nat.cast_nonneg k)]

private lemma ofReal_nat_add_one_cpow (k : ℕ) (s : ℝ) :
    ((k + 1 : ℕ) : ℂ) ^ (s : ℂ) = ((((k : ℝ) + 1) ^ s : ℝ) : ℂ) := by
  have hb : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  rw [← Complex.ofReal_natCast, hb, ← Complex.ofReal_cpow (by positivity)]

private lemma cpow_neg_eq_one_div_cpow (k : ℕ) (s : ℂ) :
    (k : ℂ) ^ (-s) = 1 / (k : ℂ) ^ s := by rw [Complex.cpow_neg, one_div]

private lemma cpow_neg_mul_cpow_neg {k : ℕ} (hk : 1 ≤ k) (s₁ s₂ : ℂ) :
    (k : ℂ) ^ (-s₁) * (k : ℂ) ^ (-s₂) = (k : ℂ) ^ (-(s₁ + s₂)) := by
  rw [← Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr (by omega)), neg_add]

/-- Finite Karaji identity for `partialZeta`, valid for all `n : ℕ` and all `s : ℂ`:
`∑_{k=1}^n ζ_k(s) / k^s = (ζ_n(s)^2 + ζ_n(2 s)) / 2`. -/
theorem sum_partialZeta_div_cpow (n : ℕ) (s : ℂ) :
    ∑ k ∈ Finset.Icc 1 n, partialZeta k s / (k : ℂ) ^ s =
      (partialZeta n s ^ 2 + partialZeta n (2 * s)) / 2 := by
  have h := karaji_L_sum_2d (fun i j : ℕ ↦ (i : ℂ) ^ (-s) * (j : ℂ) ^ (-s)) n
  have hlhs : (∑ k ∈ Finset.Icc 1 n, ∑ i ∈ Finset.Icc 1 n, (k : ℂ) ^ (-s) * (i : ℂ) ^ (-s)) =
      partialZeta n s ^ 2 := by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, partialZeta_def, sq]
  have hdiag : (∑ k ∈ Finset.Icc 1 n, (k : ℂ) ^ (-s) * (k : ℂ) ^ (-s)) =
      partialZeta n (2 * s) :=
    Finset.sum_congr rfl fun k hk ↦ by
      rw [cpow_neg_mul_cpow_neg (Finset.mem_Icc.mp hk).1, two_mul]
  have h1 : (∑ k ∈ Finset.Icc 1 n, ∑ i ∈ Finset.Icc 1 k, (i : ℂ) ^ (-s) * (k : ℂ) ^ (-s)) =
      ∑ k ∈ Finset.Icc 1 n, partialZeta k s / (k : ℂ) ^ s :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [← Finset.sum_mul, ← partialZeta_def, cpow_neg_eq_one_div_cpow, mul_one_div]
  have h2 : (∑ k ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 k, (k : ℂ) ^ (-s) * (j : ℂ) ^ (-s)) =
      ∑ k ∈ Finset.Icc 1 n, partialZeta k s / (k : ℂ) ^ s :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [← Finset.mul_sum, ← partialZeta_def, cpow_neg_eq_one_div_cpow, mul_comm, mul_one_div]
  rw [hlhs, Finset.sum_sub_distrib, Finset.sum_add_distrib, hdiag, h1, h2, ← two_mul] at h
  rw [eq_div_iff two_ne_zero]
  linear_combination -h

private lemma summable_norm_one_div_nat_add_one_cpow {s : ℂ} (hs : 1 < s.re) :
    Summable (fun k : ℕ ↦ ‖1 / ((k + 1 : ℕ) : ℂ) ^ s‖) :=
  (summable_nat_add_iff (f := fun k : ℕ ↦ ‖1 / (k : ℂ) ^ s‖) 1).mpr
    (Complex.summable_one_div_nat_cpow.mpr hs).norm

private lemma tendsto_partialZeta_atTop {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun n : ℕ ↦ partialZeta n s) atTop (𝓝 (riemannZeta s)) := by
  have hsum : Summable (fun k : ℕ ↦ 1 / (k + 1 : ℂ) ^ s) := by
    simpa [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff (f := fun k : ℕ ↦ 1 / (k : ℂ) ^ s) 1).mpr
        (Complex.summable_one_div_nat_cpow.mpr hs)
  have hhas : HasSum (fun k : ℕ ↦ 1 / (k + 1 : ℂ) ^ s) (riemannZeta s) :=
    (zeta_eq_tsum_one_div_nat_add_one_cpow hs) ▸ hsum.hasSum
  have hpart : (fun n : ℕ ↦ partialZeta n s) =
      fun n : ℕ ↦ ∑ k ∈ Finset.range n, 1 / (k + 1 : ℂ) ^ s := funext fun n ↦ by
    rw [partialZeta_eq_sum_range]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [Complex.cpow_neg, one_div]
  rw [hpart]; exact hhas.tendsto_sum_nat

private lemma norm_partialZeta_le {s : ℂ} (hs : 1 < s.re) (n : ℕ) :
    ‖partialZeta n s‖ ≤ ∑' k : ℕ, ‖1 / ((k + 1 : ℕ) : ℂ) ^ s‖ := by
  rw [partialZeta_eq_sum_range]
  refine (norm_sum_le _ _).trans ?_
  have hle : (∑ k ∈ Finset.range n, ‖(k + 1 : ℂ) ^ (-s)‖) =
      ∑ k ∈ Finset.range n, ‖1 / ((k + 1 : ℕ) : ℂ) ^ s‖ :=
    Finset.sum_congr rfl fun k _ ↦ by rw [Complex.cpow_neg, one_div, Nat.cast_add, Nat.cast_one]
  rw [hle]
  exact (summable_norm_one_div_nat_add_one_cpow hs).sum_le_tsum (Finset.range n)
    fun _ _ ↦ norm_nonneg _

/-- Summability of `∑' k, ζ_{k+1}(s) / (k + 1)^s` for `1 < s.re`. -/
theorem summable_partialZeta_div_cpow {s : ℂ} (hs : 1 < s.re) :
    Summable (fun k : ℕ ↦ partialZeta (k + 1) s / ((k + 1 : ℕ) : ℂ) ^ s) := by
  set C : ℝ := ∑' j : ℕ, ‖1 / ((j + 1 : ℕ) : ℂ) ^ s‖
  refine Summable.of_norm_bounded ((summable_norm_one_div_nat_add_one_cpow hs).mul_left C)
    fun k ↦ ?_
  rw [div_eq_mul_one_div, norm_mul]
  exact mul_le_mul_of_nonneg_right (norm_partialZeta_le hs (k + 1)) (norm_nonneg _)

/-- `HasSum` evaluation of `∑' k, ζ_{k+1}(s) / (k + 1)^s = (ζ(s)^2 + ζ(2s)) / 2`
for `1 < s.re`. -/
theorem hasSum_partialZeta_div_cpow {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun k : ℕ ↦ partialZeta (k + 1) s / ((k + 1 : ℕ) : ℂ) ^ s)
      ((riemannZeta s ^ 2 + riemannZeta (2 * s)) / 2) := by
  have hsum := summable_partialZeta_div_cpow hs
  have hs2 : 1 < (2 * s).re := by rw [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat]; linarith
  have hpart : (fun n : ℕ ↦
      ∑ k ∈ Finset.range n, partialZeta (k + 1) s / ((k + 1 : ℕ) : ℂ) ^ s) =
      fun n : ℕ ↦ (partialZeta n s ^ 2 + partialZeta n (2 * s)) / 2 := funext fun n ↦ by
    rw [← sum_Icc_one_eq_sum_range_succ (fun k ↦ partialZeta k s / (k : ℂ) ^ s) n,
      sum_partialZeta_div_cpow n s]
  have hlim : Tendsto (fun n : ℕ ↦
      ∑ k ∈ Finset.range n, partialZeta (k + 1) s / ((k + 1 : ℕ) : ℂ) ^ s)
      atTop (𝓝 ((riemannZeta s ^ 2 + riemannZeta (2 * s)) / 2)) := by
    rw [hpart]
    exact (((tendsto_partialZeta_atTop hs).pow 2).add (tendsto_partialZeta_atTop hs2)).div_const 2
  exact (tendsto_nhds_unique hsum.hasSum.tendsto_sum_nat hlim) ▸ hsum.hasSum

/-- Evaluation `∑' k, ζ_{k+1}(s) / (k + 1)^s = (ζ(s)^2 + ζ(2s)) / 2` for `1 < s.re`. -/
theorem tsum_partialZeta_div_cpow {s : ℂ} (hs : 1 < s.re) :
    (∑' k : ℕ, partialZeta (k + 1) s / ((k + 1 : ℕ) : ℂ) ^ s) =
      (riemannZeta s ^ 2 + riemannZeta (2 * s)) / 2 :=
  (hasSum_partialZeta_div_cpow hs).tsum_eq

private lemma riemannZeta_ofReal_im_zero {s : ℝ} (hs : 1 < s) :
    (riemannZeta (s : ℂ)).im = 0 := by
  have hsc : 1 < (s : ℂ).re := by simpa using hs
  have hlim : Tendsto (fun n : ℕ ↦ (partialZeta n (s : ℂ)).im) atTop
      (𝓝 (riemannZeta (s : ℂ)).im) :=
    (Complex.continuous_im.continuousAt.tendsto).comp (tendsto_partialZeta_atTop hsc)
  have hzero : (fun n : ℕ ↦ (partialZeta n (s : ℂ)).im) = fun _ ↦ 0 :=
    funext fun n ↦ by rw [partialZeta_ofReal, Complex.ofReal_im]
  rw [hzero] at hlim; exact tendsto_nhds_unique hlim tendsto_const_nhds

/-- Summability of `∑' k, H_{k+1,s} / (k + 1)^s` for real `s > 1`. -/
theorem summable_genHarmonic_div_rpow {s : ℝ} (hs : 1 < s) :
    Summable (fun k : ℕ ↦ Harmonic.genHarmonic (k + 1) s / ((k : ℝ) + 1) ^ s) := by
  have hsc : 1 < (s : ℂ).re := by simpa using hs
  refine (Complex.reCLM.summable (summable_partialZeta_div_cpow hsc)).congr fun k ↦ ?_
  rw [Complex.reCLM_apply, partialZeta_ofReal, ofReal_nat_add_one_cpow,
    ← Complex.ofReal_div, Complex.ofReal_re]

/-- Real specialization of the quadratic zeta identity for `s > 1`:
`∑' k, H_{k+1,s} / (k + 1)^s = ((Re ζ(s))^2 + Re ζ(2s)) / 2`. -/
theorem tsum_genHarmonic_div_rpow {s : ℝ} (hs : 1 < s) :
    (∑' k : ℕ, Harmonic.genHarmonic (k + 1) s / ((k : ℝ) + 1) ^ s) =
      ((riemannZeta (s : ℂ)).re ^ 2 + (riemannZeta ((2 * s : ℝ) : ℂ)).re) / 2 := by
  have hsc : 1 < (s : ℂ).re := by simpa using hs
  have hhas := Complex.reCLM.hasSum (hasSum_partialZeta_div_cpow hsc)
  have hterm : (fun k : ℕ ↦
      Complex.reCLM (partialZeta (k + 1) (s : ℂ) / ((k + 1 : ℕ) : ℂ) ^ (s : ℂ))) =
      fun k : ℕ ↦ Harmonic.genHarmonic (k + 1) s / ((k : ℝ) + 1) ^ s :=
    funext fun k ↦ by
      rw [Complex.reCLM_apply, partialZeta_ofReal, ofReal_nat_add_one_cpow,
        ← Complex.ofReal_div, Complex.ofReal_re]
  have him : (riemannZeta (s : ℂ)).im = 0 := riemannZeta_ofReal_im_zero hs
  have hsq : (riemannZeta (s : ℂ) ^ 2).re = (riemannZeta (s : ℂ)).re ^ 2 := by
    rw [sq, Complex.mul_re, him, mul_zero, sub_zero, ← sq]
  have hrhs : Complex.reCLM ((riemannZeta (s : ℂ) ^ 2 + riemannZeta (2 * (s : ℂ))) / 2) =
      ((riemannZeta (s : ℂ)).re ^ 2 + (riemannZeta ((2 * s : ℝ) : ℂ)).re) / 2 := by
    rw [Complex.reCLM_apply]; simp only [Complex.div_ofNat_re, Complex.add_re, hsq]; push_cast; rfl
  rw [hterm, hrhs] at hhas
  exact hhas.tsum_eq

/-- Termwise bridge identifying `Harmonic.linearEulerSum n n` with the real part of Karaji's
partial-zeta series at `s = n`. -/
theorem linearEulerSum_eq_tsum_partialZeta_re (n : ℕ) :
    Harmonic.linearEulerSum n n =
      ∑' k : ℕ, (partialZeta (k + 1) (n : ℂ) / ((k + 1 : ℕ) : ℂ) ^ (n : ℂ)).re := by
  rw [Harmonic.linearEulerSum_def]
  refine tsum_congr fun k ↦ ?_
  have hn_cast : (n : ℂ) = ((n : ℝ) : ℂ) := by norm_cast
  have hpow : ((k + 1 : ℕ) : ℂ) ^ ((n : ℝ) : ℂ) = ((((k : ℝ) + 1) ^ n : ℝ) : ℂ) := by
    rw [ofReal_nat_add_one_cpow, Real.rpow_natCast]
  rw [hn_cast, partialZeta_ofReal, hpow, ← Complex.ofReal_div, Complex.ofReal_re]

/-- Diagonal Euler-sum evaluation (`n ≥ 2`) deduced from Karaji's quadratic zeta identity
`tsum_genHarmonic_div_rpow` (matching `Harmonic.linearEulerSum_diag`). -/
theorem linearEulerSum_diag_of_karaji {n : ℕ} (hn : 2 ≤ n) :
    Harmonic.linearEulerSum n n =
      ((riemannZeta (n : ℂ)).re ^ 2 + (riemannZeta (((2 * n : ℕ) : ℂ))).re) / 2 := by
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have h := tsum_genHarmonic_div_rpow hn1
  have hcast : (((2 * (n : ℝ) : ℝ) : ℂ)) = (((2 * n : ℕ) : ℂ)) := by push_cast; rfl
  rw [Harmonic.linearEulerSum_def]
  simp_rw [← Real.rpow_natCast ((_ : ℝ) + 1) n]
  simpa only [hcast, Complex.ofReal_natCast] using h

/-! ### Example 1.2: Derangements and Incomplete Gamma Integral -/

/-- Upper incomplete Gamma integral `Γ(a, z) = ∫_z^∞ e^{-t} t^{a - 1} dt` without clamping the
lower endpoint to `0`, supporting negative lower limits such as `z = -1` at integer `a = n + 1`. -/
noncomputable def incompleteGamma (a z : ℝ) : ℝ :=
  ∫ t in Set.Ioi z, Real.exp (-t) * t ^ (a - 1)

/-- Unfolding equation for `incompleteGamma`. -/
theorem incompleteGamma_def (a z : ℝ) :
    incompleteGamma a z = ∫ t in Set.Ioi z, Real.exp (-t) * t ^ (a - 1) := by rfl

/-- On `0 ≤ z`, `incompleteGamma a z` agrees with `Real.upperIncompleteGamma a z`. -/
theorem incompleteGamma_eq_upperIncompleteGamma {a z : ℝ} (hz : 0 ≤ z) :
    incompleteGamma a z = Real.upperIncompleteGamma a z := by
  rw [incompleteGamma_def, Real.upperIncompleteGamma_eq_integral hz]
  exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ mul_comm _ _

/-- At `a = n + 1` and `z = -1`, `Γ(n + 1, -1) = e * D_n`. -/
theorem incompleteGamma_nat_succ_neg_one (n : ℕ) :
    incompleteGamma (n + 1 : ℝ) (-1) = Real.exp 1 * (numDerangements n : ℝ) := by
  rw [incompleteGamma_def, add_sub_cancel_right]
  have hpow : (fun t : ℝ ↦ Real.exp (-t) * t ^ (n : ℝ)) =
      fun t : ℝ ↦ Real.exp (-t) * t ^ n :=
    funext fun t ↦ by rw [Real.rpow_natCast]
  rw [hpow, Nat.integral_exp_neg_mul_pow_Ioi_neg_one n]

/-- Hassani's incomplete Gamma representation of derangements:
`D_n = e^{-1} Γ(n + 1, -1)`. -/
theorem numDerangements_eq_inv_exp_mul_incompleteGamma (n : ℕ) :
    (numDerangements n : ℝ) = Real.exp (-1) * incompleteGamma (n + 1 : ℝ) (-1) := by
  rw [incompleteGamma_nat_succ_neg_one n, ← mul_assoc, ← Real.exp_add]; norm_num

/-- Hassani's incomplete Gamma integral representation of derangements:
`D_n = e^{-1} ∫_{-1}^∞ e^{-t} t^n dt`. -/
theorem numDerangements_eq_inv_exp_mul_integral (n : ℕ) :
    (numDerangements n : ℝ) =
      Real.exp (-1) * ∫ t in Set.Ioi (-1 : ℝ), Real.exp (-t) * t ^ n := by
  rw [Nat.integral_exp_neg_mul_pow_Ioi_neg_one n, ← mul_assoc, ← Real.exp_add]; norm_num

/-- Set-level cardinality form of `numDerangements_eq_inv_exp_mul_integral` for
`derangements (Fin n)`. -/
theorem card_derangements_fin_eq_inv_exp_mul_integral (n : ℕ) :
    (Fintype.card (derangements (Fin n)) : ℝ) =
      Real.exp (-1) * ∫ t in Set.Ioi (-1 : ℝ), Real.exp (-t) * t ^ n := by
  rw [card_derangements_fin_eq_numDerangements, numDerangements_eq_inv_exp_mul_integral]

/-- For every `k ≥ 1`, `numDerangements k ≤ k * numDerangements k`, ensuring the natural-number
subtraction in the derangement L-summing identity is exact. -/
theorem numDerangements_le_mul {k : ℕ} (hk : 1 ≤ k) :
    numDerangements k ≤ k * numDerangements k :=
  Nat.le_mul_of_pos_left _ hk

/-- Integer-valued combinatorial L-summing identity for derangements. -/
theorem karaji_derangements_sum_int (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n,
      ((∑ i ∈ Finset.Icc 1 k, (numDerangements i : ℤ)) +
        (k : ℤ) * (numDerangements k : ℤ) - (numDerangements k : ℤ)) =
      (n : ℤ) * ∑ i ∈ Finset.Icc 1 n, (numDerangements i : ℤ) := by
  simpa only [nsmul_eq_mul] using
    karaji_L_sum_univariate_one (fun i ↦ (numDerangements i : ℤ)) n

/-- Natural-number combinatorial L-summing identity for derangements. -/
theorem karaji_derangements_sum (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n,
      ((∑ i ∈ Finset.Icc 1 k, numDerangements i) +
        k * numDerangements k - numDerangements k) =
      n * ∑ i ∈ Finset.Icc 1 n, numDerangements i := by
  zify
  have hcast : (∑ k ∈ Finset.Icc 1 n, (((∑ i ∈ Finset.Icc 1 k, numDerangements i) +
      k * numDerangements k - numDerangements k : ℕ) : ℤ)) =
      ∑ k ∈ Finset.Icc 1 n, ((∑ i ∈ Finset.Icc 1 k, (numDerangements i : ℤ)) +
        (k : ℤ) * (numDerangements k : ℤ) - (numDerangements k : ℤ)) :=
    Finset.sum_congr rfl fun k hk ↦ by
      have hle : numDerangements k ≤
          (∑ i ∈ Finset.Icc 1 k, numDerangements i) + k * numDerangements k :=
        le_trans (numDerangements_le_mul (Finset.mem_Icc.mp hk).1) (Nat.le_add_left _ _)
      rw [Int.ofNat_sub hle]; push_cast; rfl
  rw [hcast, karaji_derangements_sum_int]

/-- Real-valued combinatorial L-summing identity for derangements. -/
theorem karaji_derangements_sum_real (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n,
      ((∑ i ∈ Finset.Icc 1 k, (numDerangements i : ℝ)) +
        (k : ℝ) * (numDerangements k : ℝ) - (numDerangements k : ℝ)) =
      (n : ℝ) * ∑ i ∈ Finset.Icc 1 n, (numDerangements i : ℝ) := by
  have h := congrArg (Int.cast (R := ℝ)) (karaji_derangements_sum_int n)
  simpa only [Int.cast_sum, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast] using h

/-- Incomplete-Gamma integral form of the L-summing identity for derangements. -/
theorem karaji_derangements_integral_sum (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n,
      ((∑ i ∈ Finset.Icc 1 k, ∫ t in Set.Ioi (-1 : ℝ), Real.exp (-t) * t ^ i) +
        (k : ℝ) * (∫ t in Set.Ioi (-1 : ℝ), Real.exp (-t) * t ^ k) -
        (∫ t in Set.Ioi (-1 : ℝ), Real.exp (-t) * t ^ k)) =
      (n : ℝ) * ∑ i ∈ Finset.Icc 1 n, ∫ t in Set.Ioi (-1 : ℝ), Real.exp (-t) * t ^ i := by
  simpa only [nsmul_eq_mul] using
    karaji_L_sum_univariate_one (fun i ↦ ∫ t in Set.Ioi (-1 : ℝ), Real.exp (-t) * t ^ i) n

/-- Incomplete-Gamma form of the L-summing identity for derangements obtained by applying
`karaji_L_sum_univariate_one` to `i ↦ incompleteGamma (i + 1) (-1) = e * D_i`. -/
theorem karaji_derangements_incompleteGamma_sum (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n,
      ((∑ i ∈ Finset.Icc 1 k, incompleteGamma (i + 1 : ℝ) (-1)) +
        (k : ℝ) * incompleteGamma (k + 1 : ℝ) (-1) -
        incompleteGamma (k + 1 : ℝ) (-1)) =
      (n : ℝ) * ∑ i ∈ Finset.Icc 1 n, incompleteGamma (i + 1 : ℝ) (-1) := by
  simpa only [nsmul_eq_mul] using
    karaji_L_sum_univariate_one (fun i ↦ incompleteGamma (i + 1 : ℝ) (-1)) n

/-! ### Example 1.4 / Erratum 3: Cubic Partial-Zeta Identity and Counterexample -/

private lemma partialZeta_sq_div_of_reord (k : ℕ) (s : ℂ) (f : ℕ → ℕ → ℂ)
    (hf : ∀ i j : ℕ, f i j = (k : ℂ) ^ (-s) * ((i : ℂ) ^ (-s) * (j : ℂ) ^ (-s))) :
    (∑ i ∈ Finset.Icc 1 k, ∑ j ∈ Finset.Icc 1 k, f i j) = partialZeta k s ^ 2 / (k : ℂ) ^ s := by
  rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hf i j]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← partialZeta_def]
  rw [cpow_neg_eq_one_div_cpow]; ring

/-- Finite 3D partial-zeta identity derived from `karaji_L_sum_3d` for all `n : ℕ` and `s : ℂ`:
`∑_{k=1}^n (ζ_k(s)^2 / k^s - ζ_k(s) / k^{2s}) = (ζ_n(s)^3 - ζ_n(3 s)) / 3`. -/
theorem sum_partialZeta_sq_sub_div_cpow (n : ℕ) (s : ℂ) :
    ∑ k ∈ Finset.Icc 1 n,
      (partialZeta k s ^ 2 / (k : ℂ) ^ s - partialZeta k s / (k : ℂ) ^ (2 * s)) =
      (partialZeta n s ^ 3 - partialZeta n (3 * s)) / 3 := by
  have h := karaji_L_sum_3d (fun i j k : ℕ ↦ (i : ℂ) ^ (-s) * (j : ℂ) ^ (-s) * (k : ℂ) ^ (-s)) n
  have hlhs : (∑ k ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 n, ∑ i ∈ Finset.Icc 1 n,
      (i : ℂ) ^ (-s) * (j : ℂ) ^ (-s) * (k : ℂ) ^ (-s)) = partialZeta n s ^ 3 := by
    simp_rw [← Finset.sum_mul, ← Finset.mul_sum, ← partialZeta_def]; ring
  have hrhs1 : (∑ k ∈ Finset.Icc 1 n,
      ((∑ i ∈ Finset.Icc 1 k, ∑ j ∈ Finset.Icc 1 k,
          (k : ℂ) ^ (-s) * (i : ℂ) ^ (-s) * (j : ℂ) ^ (-s)) +
        (∑ i ∈ Finset.Icc 1 k, ∑ j ∈ Finset.Icc 1 k,
          (i : ℂ) ^ (-s) * (k : ℂ) ^ (-s) * (j : ℂ) ^ (-s)) +
        (∑ i ∈ Finset.Icc 1 k, ∑ j ∈ Finset.Icc 1 k,
          (i : ℂ) ^ (-s) * (j : ℂ) ^ (-s) * (k : ℂ) ^ (-s)))) =
      3 * ∑ k ∈ Finset.Icc 1 n, partialZeta k s ^ 2 / (k : ℂ) ^ s := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [partialZeta_sq_div_of_reord k s _ (fun _ _ ↦ by ring),
      partialZeta_sq_div_of_reord k s _ (fun _ _ ↦ by ring),
      partialZeta_sq_div_of_reord k s _ (fun _ _ ↦ by ring)]; ring
  have hrhs2 : (∑ k ∈ Finset.Icc 1 n,
      ((∑ j ∈ Finset.Icc 1 k, (k : ℂ) ^ (-s) * (j : ℂ) ^ (-s) * (k : ℂ) ^ (-s)) +
        (∑ j ∈ Finset.Icc 1 k, (k : ℂ) ^ (-s) * (k : ℂ) ^ (-s) * (j : ℂ) ^ (-s)) +
        (∑ i ∈ Finset.Icc 1 k, (i : ℂ) ^ (-s) * (k : ℂ) ^ (-s) * (k : ℂ) ^ (-s)))) =
      3 * ∑ k ∈ Finset.Icc 1 n, partialZeta k s / (k : ℂ) ^ (2 * s) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hmul : (k : ℂ) ^ (-s) * (k : ℂ) ^ (-s) = 1 / (k : ℂ) ^ (2 * s) := by
      rw [cpow_neg_mul_cpow_neg (Finset.mem_Icc.mp hk).1, ← two_mul, cpow_neg_eq_one_div_cpow]
    have hlin : ∀ g : ℕ → ℂ, (∀ j, g j = ((k : ℂ) ^ (-s) * (k : ℂ) ^ (-s)) * (j : ℂ) ^ (-s)) →
        (∑ j ∈ Finset.Icc 1 k, g j) = partialZeta k s / (k : ℂ) ^ (2 * s) := fun g hg ↦ by
      simp_rw [hg, ← Finset.mul_sum, ← partialZeta_def, hmul, one_div_mul_eq_div]
    rw [hlin _ (fun _ ↦ by ring), hlin _ (fun _ ↦ by ring), hlin _ (fun _ ↦ by ring)]; ring
  have hdiag : (∑ k ∈ Finset.Icc 1 n, (k : ℂ) ^ (-s) * (k : ℂ) ^ (-s) * (k : ℂ) ^ (-s)) =
      partialZeta n (3 * s) := Finset.sum_congr rfl fun k hk ↦ by
    have hk1 := (Finset.mem_Icc.mp hk).1
    rw [cpow_neg_mul_cpow_neg hk1, cpow_neg_mul_cpow_neg hk1]; congr 2; ring
  rw [hlhs, hrhs1, hrhs2, hdiag] at h
  rw [Finset.sum_sub_distrib, eq_div_iff (by norm_num : (3 : ℂ) ≠ 0)]
  linear_combination -h

private lemma summable_partialZeta_sq_div_cpow {s : ℂ} (hs : 1 < s.re) :
    Summable (fun k : ℕ ↦ partialZeta (k + 1) s ^ 2 / ((k + 1 : ℕ) : ℂ) ^ s) := by
  set C : ℝ := ∑' j : ℕ, ‖1 / ((j + 1 : ℕ) : ℂ) ^ s‖
  refine Summable.of_norm_bounded ((summable_norm_one_div_nat_add_one_cpow hs).mul_left (C ^ 2))
    fun k ↦ ?_
  rw [div_eq_mul_one_div, norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (norm_partialZeta_le hs (k + 1)) 2) (norm_nonneg _)

private lemma summable_partialZeta_div_two_mul_cpow {s : ℂ} (hs : 1 < s.re) :
    Summable (fun k : ℕ ↦ partialZeta (k + 1) s / ((k + 1 : ℕ) : ℂ) ^ (2 * s)) := by
  have hs2 : 1 < (2 * s).re := by
    rw [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat]
    linarith
  set C : ℝ := ∑' j : ℕ, ‖1 / ((j + 1 : ℕ) : ℂ) ^ s‖
  refine Summable.of_norm_bounded ((summable_norm_one_div_nat_add_one_cpow hs2).mul_left C)
    fun k ↦ ?_
  rw [div_eq_mul_one_div, norm_mul]
  exact mul_le_mul_of_nonneg_right (norm_partialZeta_le hs (k + 1)) (norm_nonneg _)

/-- Summability of the repaired 3D zeta series for `1 < s.re`. -/
theorem summable_partialZeta_sq_sub_div_cpow {s : ℂ} (hs : 1 < s.re) :
    Summable (fun k : ℕ ↦
      partialZeta (k + 1) s ^ 2 / ((k + 1 : ℕ) : ℂ) ^ s -
        partialZeta (k + 1) s / ((k + 1 : ℕ) : ℂ) ^ (2 * s)) :=
  (summable_partialZeta_sq_div_cpow hs).sub (summable_partialZeta_div_two_mul_cpow hs)

/-- `HasSum` evaluation of the repaired 3D zeta identity for `1 < s.re`:
`∑_{k=1}^∞ (ζ_k(s)^2 / k^s - ζ_k(s) / k^{2s}) = (ζ(s)^3 - ζ(3 s)) / 3`. -/
theorem hasSum_partialZeta_sq_sub_div_cpow {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun k : ℕ ↦
      partialZeta (k + 1) s ^ 2 / ((k + 1 : ℕ) : ℂ) ^ s -
        partialZeta (k + 1) s / ((k + 1 : ℕ) : ℂ) ^ (2 * s))
      ((riemannZeta s ^ 3 - riemannZeta (3 * s)) / 3) := by
  have hsum := summable_partialZeta_sq_sub_div_cpow hs
  have hs3 : 1 < (3 * s).re := by rw [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat]; linarith
  have hpart : (fun n : ℕ ↦ ∑ k ∈ Finset.range n,
      (partialZeta (k + 1) s ^ 2 / ((k + 1 : ℕ) : ℂ) ^ s -
        partialZeta (k + 1) s / ((k + 1 : ℕ) : ℂ) ^ (2 * s))) =
      fun n : ℕ ↦ (partialZeta n s ^ 3 - partialZeta n (3 * s)) / 3 := funext fun n ↦ by
    rw [← sum_Icc_one_eq_sum_range_succ
      (fun k ↦ partialZeta k s ^ 2 / (k : ℂ) ^ s - partialZeta k s / (k : ℂ) ^ (2 * s)) n,
      sum_partialZeta_sq_sub_div_cpow n s]
  have hlim : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n,
      (partialZeta (k + 1) s ^ 2 / ((k + 1 : ℕ) : ℂ) ^ s -
        partialZeta (k + 1) s / ((k + 1 : ℕ) : ℂ) ^ (2 * s)))
      atTop (𝓝 ((riemannZeta s ^ 3 - riemannZeta (3 * s)) / 3)) := by
    rw [hpart]
    exact (((tendsto_partialZeta_atTop hs).pow 3).sub (tendsto_partialZeta_atTop hs3)).div_const 3
  exact (tendsto_nhds_unique hsum.hasSum.tendsto_sum_nat hlim) ▸ hsum.hasSum

/-- Evaluation `∑' k, (ζ_{k+1}(s)^2 / (k + 1)^s - ζ_{k+1}(s) / (k + 1)^{2s}) =
(ζ(s)^3 - ζ(3 s)) / 3` for `1 < s.re`. -/
theorem tsum_partialZeta_sq_sub_div_cpow {s : ℂ} (hs : 1 < s.re) :
    (∑' k : ℕ, (partialZeta (k + 1) s ^ 2 / ((k + 1 : ℕ) : ℂ) ^ s -
      partialZeta (k + 1) s / ((k + 1 : ℕ) : ℂ) ^ (2 * s))) =
      (riemannZeta s ^ 3 - riemannZeta (3 * s)) / 3 :=
  (hasSum_partialZeta_sq_sub_div_cpow hs).tsum_eq

private lemma partialZeta_sq_sub_div_ofReal (k : ℕ) (s : ℝ) :
    (partialZeta (k + 1) (s : ℂ) ^ 2 / ((k + 1 : ℕ) : ℂ) ^ (s : ℂ) -
        partialZeta (k + 1) (s : ℂ) / ((k + 1 : ℕ) : ℂ) ^ (2 * (s : ℂ))).re =
      Harmonic.genHarmonic (k + 1) s ^ 2 / ((k : ℝ) + 1) ^ s -
        Harmonic.genHarmonic (k + 1) s / ((k : ℝ) + 1) ^ (2 * s) := by
  have h2 : (2 * (s : ℂ)) = ((2 * s : ℝ) : ℂ) := by push_cast; rfl
  rw [partialZeta_ofReal, h2, ofReal_nat_add_one_cpow, ofReal_nat_add_one_cpow,
    ← Complex.ofReal_pow, ← Complex.ofReal_div, ← Complex.ofReal_div, ← Complex.ofReal_sub,
    Complex.ofReal_re]

/-- Summability of the real repaired 3D zeta series for `1 < s`. -/
theorem summable_genHarmonic_sq_sub_div_rpow {s : ℝ} (hs : 1 < s) :
    Summable (fun k : ℕ ↦
      Harmonic.genHarmonic (k + 1) s ^ 2 / ((k : ℝ) + 1) ^ s -
        Harmonic.genHarmonic (k + 1) s / ((k : ℝ) + 1) ^ (2 * s)) := by
  have hsc : 1 < (s : ℂ).re := by simpa using hs
  refine (Complex.reCLM.summable (summable_partialZeta_sq_sub_div_cpow hsc)).congr fun k ↦ ?_
  rw [Complex.reCLM_apply, partialZeta_sq_sub_div_ofReal]

/-- Real specialization of `tsum_partialZeta_sq_sub_div_cpow` for `1 < s`. -/
theorem tsum_genHarmonic_sq_sub_div_rpow {s : ℝ} (hs : 1 < s) :
    (∑' k : ℕ, (Harmonic.genHarmonic (k + 1) s ^ 2 / ((k : ℝ) + 1) ^ s -
      Harmonic.genHarmonic (k + 1) s / ((k : ℝ) + 1) ^ (2 * s))) =
      ((riemannZeta (s : ℂ)).re ^ 3 - (riemannZeta ((3 * s : ℝ) : ℂ)).re) / 3 := by
  have hsc : 1 < (s : ℂ).re := by simpa using hs
  have hhas := Complex.reCLM.hasSum (hasSum_partialZeta_sq_sub_div_cpow hsc)
  have hterm : (fun k : ℕ ↦ Complex.reCLM
      (partialZeta (k + 1) (s : ℂ) ^ 2 / ((k + 1 : ℕ) : ℂ) ^ (s : ℂ) -
        partialZeta (k + 1) (s : ℂ) / ((k + 1 : ℕ) : ℂ) ^ (2 * (s : ℂ)))) =
      fun k : ℕ ↦ Harmonic.genHarmonic (k + 1) s ^ 2 / ((k : ℝ) + 1) ^ s -
        Harmonic.genHarmonic (k + 1) s / ((k : ℝ) + 1) ^ (2 * s) :=
    funext fun k ↦ by rw [Complex.reCLM_apply, partialZeta_sq_sub_div_ofReal]
  have hpow3 : (riemannZeta (s : ℂ) ^ 3).re = (riemannZeta (s : ℂ)).re ^ 3 := by
    rw [pow_succ, pow_two, Complex.mul_re, Complex.mul_re, riemannZeta_ofReal_im_zero hs]; ring
  have hrhs : Complex.reCLM ((riemannZeta (s : ℂ) ^ 3 - riemannZeta (3 * (s : ℂ))) / 3) =
      ((riemannZeta (s : ℂ)).re ^ 3 - (riemannZeta ((3 * s : ℝ) : ℂ)).re) / 3 := by
    rw [Complex.reCLM_apply, Complex.div_re]
    simp only [Complex.re_ofNat, Complex.im_ofNat, Complex.normSq_ofNat, mul_zero,
      Complex.sub_re, hpow3]
    push_cast; ring
  rw [hterm, hrhs] at hhas; exact hhas.tsum_eq

/-- Counterexample at `s = 2` refuting the identity
`∑_{k=1}^∞ (ζ_k(s)/k^s - ζ_k(s)/k^{2s}) = (ζ(s)^2 - ζ(3s))/2`, since `S_{2,4} ≥ 69/64`
whereas `(ζ(4) + ζ(6))/2 < 1.07`. -/
theorem erratum3_zeta_3d_counterexample :
    (∑' k : ℕ, (partialZeta (k + 1) 2 / ((k + 1 : ℕ) : ℂ) ^ 2 -
      partialZeta (k + 1) 2 / ((k + 1 : ℕ) : ℂ) ^ (2 * 2))) ≠
      (riemannZeta 2 ^ 2 - riemannZeta (3 * 2)) / 2 := by
  have hs1 : Summable (fun k : ℕ ↦ partialZeta (k + 1) 2 / ((k + 1 : ℕ) : ℂ) ^ 2) := by
    simpa [Complex.cpow_natCast] using summable_partialZeta_div_cpow (s := 2) (by norm_num)
  have hs_real := Harmonic.summable_linearEulerSum (n := 2) (m := 4) (by decide) (by decide)
  have hterm4 : ∀ k : ℕ, partialZeta (k + 1) 2 / ((k + 1 : ℕ) : ℂ) ^ (2 * 2) =
      ((Harmonic.genHarmonic (k + 1) ((2 : ℕ) : ℝ) / ((k : ℝ) + 1) ^ 4 : ℝ) : ℂ) := fun k ↦ by
    have h4 : ((k + 1 : ℕ) : ℂ) ^ (2 * 2) = ((((k : ℝ) + 1) ^ 4 : ℝ) : ℂ) := by push_cast; norm_num
    have h2 : (2 : ℂ) = (((2 : ℕ) : ℝ) : ℂ) := by norm_num
    rw [h2, partialZeta_ofReal, h4, ← Complex.ofReal_div]
  have hs2 : Summable (fun k : ℕ ↦ partialZeta (k + 1) 2 / ((k + 1 : ℕ) : ℂ) ^ (2 * 2)) :=
    (Complex.ofRealCLM.summable hs_real).congr fun k ↦ by rw [Complex.ofRealCLM_apply, ← hterm4 k]
  intro heq
  rw [hs1.tsum_sub hs2] at heq
  have hfirst : (∑' k : ℕ, partialZeta (k + 1) 2 / ((k + 1 : ℕ) : ℂ) ^ 2) =
      (riemannZeta 2 ^ 2 + riemannZeta (2 * 2)) / 2 := by
    simpa [Complex.cpow_natCast] using tsum_partialZeta_div_cpow (s := 2) (by norm_num)
  have hsecond : (∑' k : ℕ, partialZeta (k + 1) 2 / ((k + 1 : ℕ) : ℂ) ^ (2 * 2)) =
      (Harmonic.linearEulerSum 2 4 : ℂ) := by
    rw [Harmonic.linearEulerSum_def, Complex.ofReal_tsum]; exact tsum_congr hterm4
  rw [hfirst, hsecond] at heq
  have hre := congrArg Complex.re heq
  have him2 : (riemannZeta 2).im = 0 := by
    simpa using Harmonic.im_riemannZeta_nat (n := 2) (by decide)
  have hsq2 : (riemannZeta 2 ^ 2).re = (riemannZeta 2).re ^ 2 := by
    rw [sq, Complex.mul_re, him2, mul_zero, sub_zero, ← sq]
  simp only [Complex.sub_re, Complex.div_ofNat_re, Complex.add_re, hsq2, Complex.ofReal_re] at hre
  have h46 : Harmonic.linearEulerSum 2 4 = ((riemannZeta 4).re + (riemannZeta 6).re) / 2 := by
    rw [show (2 * 2 : ℂ) = 4 by norm_num, show (3 * 2 : ℂ) = 6 by norm_num] at hre; linarith
  have hlo : (69 : ℝ) / 64 ≤ Harmonic.linearEulerSum 2 4 := by
    have hsum := hs_real.sum_le_tsum ({0, 1} : Finset ℕ) fun k _ ↦
      div_nonneg (Harmonic.genHarmonic_nonneg (k + 1) (2 : ℝ)) (by positivity)
    rw [Finset.sum_pair (by decide)] at hsum
    have hsum' : Harmonic.genHarmonic (0 + 1) (2 : ℝ) / (((0 : ℕ) : ℝ) + 1) ^ 4 +
        Harmonic.genHarmonic (1 + 1) (2 : ℝ) / (((1 : ℕ) : ℝ) + 1) ^ 4 ≤
        Harmonic.linearEulerSum 2 4 := by rw [Harmonic.linearEulerSum_def]; convert hsum using 2
    have h0 : Harmonic.genHarmonic (0 + 1) (2 : ℝ) / (((0 : ℕ) : ℝ) + 1) ^ 4 = 1 := by
      simp [Harmonic.genHarmonic_succ]
    have h1 : Harmonic.genHarmonic (1 + 1) (2 : ℝ) / (((1 : ℕ) : ℝ) + 1) ^ 4 = 5 / 64 := by
      rw [Harmonic.genHarmonic_succ, Harmonic.genHarmonic_one_left]; norm_num [Real.rpow_neg]
    linarith
  have hhi : ((riemannZeta 4).re + (riemannZeta 6).re) / 2 < 69 / 64 := by
    rw [Harmonic.riemannZeta_four_re, Harmonic.riemannZeta_six_re]
    linarith [pow_lt_pow_left₀ Real.pi_lt_d2 Real.pi_pos.le (by decide : 4 ≠ 0),
      pow_lt_pow_left₀ Real.pi_lt_d2 Real.pi_pos.le (by decide : 6 ≠ 0)]
  linarith

end Papers.arxiv_2212_10979

end

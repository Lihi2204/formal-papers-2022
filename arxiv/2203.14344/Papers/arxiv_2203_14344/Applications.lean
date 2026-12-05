module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. M. Sitnik, "On generalizations of
   discrete and integral Cauchy-Bunyakovskii inequalities by the method of mean values. Some
   applications", arXiv:2203.14344 (v1), https://arxiv.org/abs/2203.14344. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.CyclicPlancherel
public import PaperLib.Analysis.QCalculus.Basic
public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
public import PaperLib.LinearAlgebra.BilinearForm.LorentzianSpectrum
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Papers.arxiv_2203_14344.Means
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Applications: DFT Uncertainty, Incomplete Gamma, Lorentz–Aczél, Jackson $q$-Integral, and
Pontryagin Forms

This module formalizes Sections 5.1, 5.2, 5.4, 5.5, and 5.6 of S. M. Sitnik's paper
`arXiv:2203.14344v1`:

1. **Section 5.1 (DFT uncertainty principle, L. A. Minin)**: Minin's Cauchy–Schwarz and Parseval
   proof of $A B \ge n$ on `EuclideanSpace ℂ (ZMod n)` via `ZMod.unitaryDFT`, counterexamples
   disproving both directions of the source's claimed equality condition, and the sharp repaired
   equality characterization.
2. **Section 5.2 (Gamma and incomplete Gamma inequalities)**: refinement of log-convexity of
   Euler's Gamma function via the integral max–min Cauchy–Bunyakovskii inequality on $(0, \infty)$
   and its normalized ratio bounds.
3. **Section 5.4 (Aczél's inequality in Lorentz space)**: refinement of Aczél's reverse
   Cauchy–Bunyakovskii inequality under the sharp sign condition $x_0 y_0 \ge 0$, its canonical
   `LinearMap.BilinForm.lorentzForm` formulation and Lorentz–Minkowski reverse triangle corollary,
   together with a counterexample showing necessity of $x_0 y_0 \ge 0$.
4. **Section 5.5 (Jackson $q$-integral CDE refinement)**: counterexample to the spurious outer
   squares on the right-hand side of the source's display and proof of the repaired Jackson
   $q$-integral Cauchy–Bunyakovskii refinement via `QCalculus.jacksonIntegral`.
5. **Section 5.6 (Sign-indefinite $(+, +, -, -)$ Pontryagin–Lorentz form)**: canonical
   `LinearMap.BilinForm` formulation, expanded polynomial and Lagrange signed-squares identities
   over any commutative ring, plus real indefiniteness witnesses.

All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2203_14344.unitaryDFT_eq_sum_exp`,
  `Papers.arxiv_2203_14344.unitaryDFT_symm_eq_sum_exp`,
  `Papers.arxiv_2203_14344.minin_dft_pointwise_bound`,
  `Papers.arxiv_2203_14344.minin_dft_uncertainty`,
  `Papers.arxiv_2203_14344.minin_dft_uncertainty_eq_iff`,
  `Papers.arxiv_2203_14344.minin_dft_eq_counterexample_fwd`,
  `Papers.arxiv_2203_14344.minin_dft_eq_counterexample_bwd`:
  Minin's DFT uncertainty inequality, repaired sharp equality condition, and counterexamples to
  both directions of the source's equality claim.
* `Papers.arxiv_2203_14344.gamma_incomplete_refinement`,
  `Papers.arxiv_2203_14344.gamma_incomplete_ratio_bounds`:
  incomplete Gamma refinement of Euler Gamma log-convexity and its normalized ratio bounds.
* `Papers.arxiv_2203_14344.aczel_lorentz_refinement`,
  `Papers.arxiv_2203_14344.aczel_lorentzForm_refinement`,
  `Papers.arxiv_2203_14344.lorentz_minkowski_reverse_triangle`,
  `Papers.arxiv_2203_14344.lorentz_minkowski_reverse_triangle_refinement`,
  `Papers.arxiv_2203_14344.aczel_lorentz_neg_prod_counterexample`:
  Aczél's Lorentz-space refinement, canonical `lorentzForm` version, reverse Minkowski triangle
  inequality and its $A$-dependent refinement, and counterexample when $x_0 y_0 < 0$.
* `Papers.arxiv_2203_14344.jackson_cde_spurious_squares_counterexample`,
  `Papers.arxiv_2203_14344.jacksonIntegral_cde`,
  `Papers.arxiv_2203_14344.jacksonIntegral_cde_of_continuousOn`:
  counterexample to the source's outer squares and repaired Jackson $q$-integral CDE refinement.
* `Papers.arxiv_2203_14344.pontryaginBilinForm`,
  `Papers.arxiv_2203_14344.pontryaginBilinForm_apply`,
  `Papers.arxiv_2203_14344.pontryaginForm`,
  `Papers.arxiv_2203_14344.pontryaginForm_eq_bilinForm`,
  `Papers.arxiv_2203_14344.pontryagin_expanded_identity`,
  `Papers.arxiv_2203_14344.pontryagin_lagrange_identity`,
  `Papers.arxiv_2203_14344.pontryagin_form_indefinite`:
  sign-indefinite $(+, +, -, -)$ Pontryagin–Lorentz bilinear form, defect form, Lagrange
  identity, and witnesses.

## Source correspondence

* `arxivKB.tex` (`arXiv:2203.14344v1`):
  * Subsection 5.1 (lines 1063–1088): `unitaryDFT_eq_sum_exp`, `unitaryDFT_symm_eq_sum_exp`,
    `minin_dft_pointwise_bound`, `minin_dft_uncertainty`, `minin_dft_uncertainty_eq_iff`,
    `minin_dft_eq_counterexample_fwd`, `minin_dft_eq_counterexample_bwd`
  * Subsection 5.2 (, , lines 1090–1150):
    `gamma_incomplete_refinement`, `gamma_incomplete_ratio_bounds`
  * Subsection 5.4 (lines 1329–1361): `aczel_lorentz_refinement`,
    `aczel_lorentzForm_refinement`, `lorentz_minkowski_reverse_triangle`,
    `lorentz_minkowski_reverse_triangle_refinement`, `aczel_lorentz_neg_prod_counterexample`
  * Subsection 5.5 (lines 1363–1381): `jackson_cde_spurious_squares_counterexample`,
    `jacksonIntegral_cde`, `jacksonIntegral_cde_of_continuousOn`
  * Subsection 5.6 (lines 1383–1413): `pontryaginBilinForm`, `pontryaginForm`,
    `pontryaginForm_eq_bilinForm`, `pontryagin_expanded_identity`, `pontryagin_lagrange_identity`,
    `pontryagin_form_indefinite`

## Formalization notes

* Subsection 5.1 (Theorem 11, lines 1074–1076): both directions of the source's equality claim for
  $A B = n$ fail on `ZMod 4` (`minin_dft_eq_counterexample_fwd`, `minin_dft_eq_counterexample_bwd`);
  the sharp characterization is proved in `minin_dft_uncertainty_eq_iff`.
* Subsection 5.4 (Theorem 14, lines 1338–1357): omits the sign hypothesis $x_0 y_0 \ge 0$
  (`aczel_lorentz_neg_prod_counterexample`); the repaired theorem under $0 \le x_0 y_0$ is proved
  in `aczel_lorentz_refinement` and `aczel_lorentzForm_refinement`.
* Subsection 5.5 (Theorem 15, lines 1371–1381): prints spurious outer squares on the right-hand
  side (`jackson_cde_spurious_squares_counterexample`); the repaired inequality is proved in
  `jacksonIntegral_cde` and `jacksonIntegral_cde_of_continuousOn`.
-/

public section

open Filter Real Set MeasureTheory
open scoped Topology BigOperators ComplexConjugate

namespace Papers.arxiv_2203_14344

/-! ### 1. Section 5.1 — Minin's DFT Uncertainty Principle -/

section MininDFT

/-- Explicit exponential formula for `ZMod.unitaryDFT`, matching
$b_j = \frac{1}{\sqrt{n}} \sum_{k=0}^{n-1} a_k w^{-jk}$ with $w = e^{2\pi i / n}$. -/
theorem unitaryDFT_eq_sum_exp {n : ℕ} [NeZero n] (a : EuclideanSpace ℂ (ZMod n)) (j : ZMod n) :
    ZMod.unitaryDFT n a j =
      (Real.sqrt n : ℂ)⁻¹ *
        ∑ k : ZMod n,
          a k * Complex.exp (-2 * Real.pi * Complex.I * ((j.val * k.val : ℕ) : ℂ) / (n : ℂ)) := by
  rw [ZMod.unitaryDFT_apply, ZMod.dft_apply]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcast : -(k * j) = (-(j.val * k.val : ℕ) : ℤ) := by
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, mul_comm]
  rw [smul_eq_mul, hcast, ZMod.stdAddChar_coe]
  push_cast
  rw [mul_comm]
  congr 2
  ring

/-- Explicit exponential formula for the inverse unitary DFT `(ZMod.unitaryDFT n).symm`, matching
$a_m = \frac{1}{\sqrt{n}} \sum_{k=0}^{n-1} b_k w^{mk}$ with $w = e^{2\pi i / n}$. -/
theorem unitaryDFT_symm_eq_sum_exp {n : ℕ} [NeZero n] (b : EuclideanSpace ℂ (ZMod n))
    (m : ZMod n) :
    (ZMod.unitaryDFT n).symm b m =
      (Real.sqrt n : ℂ)⁻¹ *
        ∑ k : ZMod n,
          b k * Complex.exp (2 * Real.pi * Complex.I * ((m.val * k.val : ℕ) : ℂ) / (n : ℂ)) := by
  rw [ZMod.unitaryDFT_symm_apply, ZMod.invDFT_apply]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hsqrt : (Real.sqrt n : ℂ) * (n : ℂ)⁻¹ = (Real.sqrt n : ℂ)⁻¹ := by
    have hsq : (Real.sqrt n : ℂ) ^ 2 = (n : ℂ) := by exact_mod_cast Real.sq_sqrt hn_pos.le
    have hsne : (Real.sqrt n : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hn_pos).ne'
    have hnne : (n : ℂ) ≠ 0 := by exact_mod_cast hn_pos.ne'
    field_simp [hsne, hnne]
    exact hsq
  rw [smul_eq_mul, ← mul_assoc, hsqrt]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcast : k * m = ((m.val * k.val : ℕ) : ℤ) := by
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, mul_comm]
  rw [smul_eq_mul, hcast, ZMod.stdAddChar_coe]
  push_cast
  rw [mul_comm]

private lemma norm_stdAddChar_eq_one {n : ℕ} [NeZero n] (z : ZMod n) :
    ‖ZMod.stdAddChar z‖ = 1 := by
  rw [ZMod.stdAddChar_apply]
  exact Circle.norm_coe _

private lemma norm_unitaryDFT_le_sum_norm {n : ℕ} [NeZero n] (a : EuclideanSpace ℂ (ZMod n))
    (j : ZMod n) :
    ‖ZMod.unitaryDFT n a j‖ ≤ (Real.sqrt n)⁻¹ * ∑ k : ZMod n, ‖a k‖ := by
  rw [ZMod.unitaryDFT_apply, ZMod.dft_apply, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Real.sqrt_nonneg _))
  calc ‖∑ k : ZMod n, ZMod.stdAddChar (-(k * j)) • a k‖
      ≤ ∑ k : ZMod n, ‖ZMod.stdAddChar (-(k * j)) • a k‖ := norm_sum_le _ _
    _ = ∑ k : ZMod n, ‖a k‖ := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [norm_smul, norm_stdAddChar_eq_one, one_mul]

private lemma finset_card_mul_sum_sq_sub_sq_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (s.card : ℝ) * (∑ i ∈ s, f i ^ 2) - (∑ i ∈ s, f i) ^ 2 =
      (1 / 2 : ℝ) * ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 := by
  have h : ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
      2 * ((s.card : ℝ) * (∑ i ∈ s, f i ^ 2) - (∑ i ∈ s, f i) ^ 2) := by
    calc ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2
        = ∑ i ∈ s, ∑ j ∈ s, (f i ^ 2 - 2 * f i * f j + f j ^ 2) :=
            Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ i ∈ s, ((∑ j ∈ s, f i ^ 2) - (∑ j ∈ s, 2 * f i * f j) + ∑ j ∈ s, f j ^ 2) :=
            Finset.sum_congr rfl fun i _ ↦ by rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = (∑ i ∈ s, (s.card : ℝ) * f i ^ 2) - (∑ i ∈ s, 2 * f i * ∑ j ∈ s, f j) +
            (∑ _i ∈ s, ∑ j ∈ s, f j ^ 2) := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
            congr 1; congr 1
            · exact Finset.sum_congr rfl fun i _ ↦ by rw [Finset.sum_const, nsmul_eq_mul]
            · exact Finset.sum_congr rfl fun i _ ↦ by rw [Finset.mul_sum]
      _ = 2 * ((s.card : ℝ) * (∑ i ∈ s, f i ^ 2) - (∑ i ∈ s, f i) ^ 2) := by
            rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul,
              ← Finset.mul_sum]
            ring
  linarith

private lemma finset_sq_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  have hlag := finset_card_mul_sum_sq_sub_sq_sum s f
  have hnn : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith

private lemma finset_sq_sum_eq_card_mul_sum_sq_iff {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 = (s.card : ℝ) * (∑ i ∈ s, f i ^ 2) ↔
      ∀ i ∈ s, ∀ j ∈ s, f i = f j := by
  have hlag := finset_card_mul_sum_sq_sub_sq_sum s f
  constructor
  · intro heq i hi j hj
    have hsum0 : ∑ a ∈ s, ∑ b ∈ s, (f a - f b) ^ 2 = 0 := by linarith
    have hi0 : ∑ b ∈ s, (f i - f b) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun a _ ↦
        Finset.sum_nonneg fun b _ ↦ sq_nonneg _)).mp hsum0 i hi
    have hij0 : (f i - f j) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun b _ ↦ sq_nonneg _)).mp hi0 j hj
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hij0)
  · intro hconst
    have hsum0 : ∑ a ∈ s, ∑ b ∈ s, (f a - f b) ^ 2 = 0 :=
      Finset.sum_eq_zero fun a ha ↦ Finset.sum_eq_zero fun b hb ↦ by
        rw [hconst a ha b hb, sub_self, zero_pow two_ne_zero]
    linarith

private lemma sum_norm_support_eq {n : ℕ} [NeZero n] (a : EuclideanSpace ℂ (ZMod n))
    (S : Finset (ZMod n)) (hS : ∀ k, k ∈ S ↔ a k ≠ 0) :
    ∑ k ∈ S, ‖a k‖ = ∑ k : ZMod n, ‖a k‖ := by
  refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_
  have hk0 : a k = 0 := not_not.mp ((hS k).not.mp hk)
  simp [hk0]

private lemma sum_norm_sq_support_eq {n : ℕ} [NeZero n] (a : EuclideanSpace ℂ (ZMod n))
    (S : Finset (ZMod n)) (hS : ∀ k, k ∈ S ↔ a k ≠ 0) :
    ∑ k ∈ S, ‖a k‖ ^ 2 = ‖a‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_
  have hk0 : a k = 0 := not_not.mp ((hS k).not.mp hk)
  simp [hk0]

/-- Pointwise bound in Minin's proof of the DFT uncertainty principle:
$|b_j| \le \sqrt{A / n} \|a\|_2$ where $A = |\mathrm{supp}(a)|$. -/
theorem minin_dft_pointwise_bound {n : ℕ} [NeZero n] (a : EuclideanSpace ℂ (ZMod n))
    (j : ZMod n) :
    ‖ZMod.unitaryDFT n a j‖ ≤
      Real.sqrt (((Function.support a).ncard : ℝ) / n) * ‖a‖ := by
  classical
  let S : Finset (ZMod n) := Finset.univ.filter (fun k ↦ a k ≠ 0)
  have hS : ∀ k, k ∈ S ↔ a k ≠ 0 := fun k ↦ by simp [S]
  have hcard : S.card = (Function.support a).ncard := by
    have hcoe : (S : Set (ZMod n)) = Function.support a := by
      ext k; simp [S, Function.mem_support]
    rw [← hcoe, Set.ncard_coe_finset]
  have hcs := finset_sq_sum_le_card_mul_sum_sq S (fun k ↦ ‖a k‖)
  rw [sum_norm_support_eq a S hS, sum_norm_sq_support_eq a S hS, hcard] at hcs
  have hsum_le : ∑ k : ZMod n, ‖a k‖ ≤ Real.sqrt ((Function.support a).ncard : ℝ) * ‖a‖ := by
    have hnn : 0 ≤ ∑ k : ZMod n, ‖a k‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have hrhs : 0 ≤ Real.sqrt ((Function.support a).ncard : ℝ) * ‖a‖ := by positivity
    rw [← Real.sqrt_sq hnn, ← Real.sqrt_sq hrhs]
    refine Real.sqrt_le_sqrt ?_
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    exact hcs
  calc ‖ZMod.unitaryDFT n a j‖
      ≤ (Real.sqrt n)⁻¹ * ∑ k : ZMod n, ‖a k‖ := norm_unitaryDFT_le_sum_norm a j
    _ ≤ (Real.sqrt n)⁻¹ * (Real.sqrt ((Function.support a).ncard : ℝ) * ‖a‖) :=
        mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (Real.sqrt_nonneg _))
    _ = Real.sqrt (((Function.support a).ncard : ℝ) / n) * ‖a‖ := by
        rw [Real.sqrt_div (Nat.cast_nonneg _), div_eq_inv_mul, mul_assoc]

/-- Minin's DFT uncertainty principle: for any nonzero vector $a \in \mathbb{C}^{\mathbb{Z}/n}$
and its unitary DFT $b$, the support sizes $A = |\mathrm{supp}(a)|$ and
$B = |\mathrm{supp}(b)|$ satisfy $n \le A B$. -/
theorem minin_dft_uncertainty {n : ℕ} [NeZero n] {a : EuclideanSpace ℂ (ZMod n)} (ha : a ≠ 0) :
    n ≤ (Function.support a).ncard * (Function.support (ZMod.unitaryDFT n a)).ncard := by
  classical
  set b := ZMod.unitaryDFT n a
  let Sb : Finset (ZMod n) := Finset.univ.filter (fun j ↦ b j ≠ 0)
  have hSb : ∀ j, j ∈ Sb ↔ b j ≠ 0 := fun j ↦ by simp [Sb]
  have hB : Sb.card = (Function.support b).ncard := by
    have hcoe : (Sb : Set (ZMod n)) = Function.support b := by
      ext j; simp [Sb, Function.mem_support]
    rw [← hcoe, Set.ncard_coe_finset]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have ha_pos : 0 < ‖a‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr ha)
  have hparseval : ‖a‖ ^ 2 = ∑ j ∈ Sb, ‖b j‖ ^ 2 := by
    rw [sum_norm_sq_support_eq b Sb hSb]
    exact congrArg (· ^ 2) ((ZMod.unitaryDFT n).norm_map a).symm
  have hbound : ∑ j ∈ Sb, ‖b j‖ ^ 2 ≤
      (Sb.card : ℝ) * (((Function.support a).ncard : ℝ) / n * ‖a‖ ^ 2) := by
    calc ∑ j ∈ Sb, ‖b j‖ ^ 2
        ≤ ∑ _j ∈ Sb, (((Function.support a).ncard : ℝ) / n * ‖a‖ ^ 2) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hsq := pow_le_pow_left₀ (norm_nonneg _) (minin_dft_pointwise_bound a j) 2
          rwa [mul_pow, Real.sq_sqrt (div_nonneg (Nat.cast_nonneg _) hn_pos.le)] at hsq
      _ = (Sb.card : ℝ) * (((Function.support a).ncard : ℝ) / n * ‖a‖ ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  rw [← hparseval, hB] at hbound
  have hreal : (n : ℝ) ≤
      ((Function.support a).ncard : ℝ) * ((Function.support b).ncard : ℝ) := by
    have hmul : (n : ℝ) * ‖a‖ ^ 2 ≤
        ((Function.support a).ncard : ℝ) * ((Function.support b).ncard : ℝ) * ‖a‖ ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hbound hn_pos.le
      have h2 : (n : ℝ) * (((Function.support b).ncard : ℝ) *
          (((Function.support a).ncard : ℝ) / (n : ℝ) * ‖a‖ ^ 2)) =
          ((Function.support a).ncard : ℝ) * ((Function.support b).ncard : ℝ) * ‖a‖ ^ 2 := by
        field_simp [hn_pos.ne']
      linarith
    exact le_of_mul_le_mul_right hmul ha_pos
  exact_mod_cast hreal

/-- Repaired sharp equality characterization for Minin's DFT uncertainty principle:
for $a \neq 0$ and $b = \mathrm{unitaryDFT}_n(a)$, equality $A B = n$ holds if and only if
every $j \in \mathrm{supp}(b)$ achieves equality in the triangle inequality
$\|b_j\| = n^{-1/2} \sum_k \|a_k\|$ and all nonzero coordinates of $a$ have equal modulus. -/
theorem minin_dft_uncertainty_eq_iff {n : ℕ} [NeZero n] {a : EuclideanSpace ℂ (ZMod n)}
    (ha : a ≠ 0) :
    let b := ZMod.unitaryDFT n a
    (Function.support a).ncard * (Function.support b).ncard = n ↔
      (∀ j ∈ Function.support b, ‖b j‖ = (Real.sqrt n)⁻¹ * ∑ k : ZMod n, ‖a k‖) ∧
      (∀ k₁ ∈ Function.support a, ∀ k₂ ∈ Function.support a, ‖a k₁‖ = ‖a k₂‖) := by
  classical
  intro b
  let Sa : Finset (ZMod n) := Finset.univ.filter (fun k ↦ a k ≠ 0)
  let Sb : Finset (ZMod n) := Finset.univ.filter (fun j ↦ b j ≠ 0)
  have hSa : ∀ k, k ∈ Sa ↔ a k ≠ 0 := fun k ↦ by simp [Sa]
  have hSb : ∀ j, j ∈ Sb ↔ b j ≠ 0 := fun j ↦ by simp [Sb]
  have hA : Sa.card = (Function.support a).ncard := by
    have hcoe : (Sa : Set (ZMod n)) = Function.support a := by
      ext k; simp [Sa, Function.mem_support]
    rw [← hcoe, Set.ncard_coe_finset]
  have hB : Sb.card = (Function.support b).ncard := by
    have hcoe : (Sb : Set (ZMod n)) = Function.support b := by
      ext j; simp [Sb, Function.mem_support]
    rw [← hcoe, Set.ncard_coe_finset]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have ha_pos : 0 < ‖a‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr ha)
  have hparseval : ∑ j ∈ Sb, ‖b j‖ ^ 2 = ‖a‖ ^ 2 := by
    rw [sum_norm_sq_support_eq b Sb hSb]
    exact congrArg (· ^ 2) ((ZMod.unitaryDFT n).norm_map a)
  have hb_ne : b ≠ 0 := by
    intro hb0
    have hnorm : ‖a‖ = 0 := by
      rw [← (ZMod.unitaryDFT n).norm_map a, show ZMod.unitaryDFT n a = b from rfl, hb0, norm_zero]
    exact ha (norm_eq_zero.mp hnorm)
  have hSb_pos : (0 : ℝ) < Sb.card := by
    obtain ⟨j, hj⟩ : ∃ j, b j ≠ 0 := by
      by_contra h
      push Not at h
      exact hb_ne (WithLp.ofLp_injective _ (funext h))
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨j, (hSb j).mpr hj⟩)
  set C : ℝ := (Real.sqrt n)⁻¹ * ∑ k : ZMod n, ‖a k‖
  have hC_nn : 0 ≤ C := mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  have hC_sq : C ^ 2 = (n : ℝ)⁻¹ * (∑ k : ZMod n, ‖a k‖) ^ 2 := by
    rw [mul_pow, inv_pow, Real.sq_sqrt hn_pos.le]
  have hstep1 : ∑ j ∈ Sb, ‖b j‖ ^ 2 ≤ ∑ _j ∈ Sb, C ^ 2 :=
    Finset.sum_le_sum fun j _ ↦
      pow_le_pow_left₀ (norm_nonneg _) (norm_unitaryDFT_le_sum_norm a j) 2
  have hcs : (∑ k : ZMod n, ‖a k‖) ^ 2 ≤ (Sa.card : ℝ) * ‖a‖ ^ 2 := by
    rw [← sum_norm_support_eq a Sa hSa, ← sum_norm_sq_support_eq a Sa hSa]
    exact finset_sq_sum_le_card_mul_sum_sq Sa (fun k ↦ ‖a k‖)
  have hstep2 : ∑ _j ∈ Sb, C ^ 2 ≤ ((Sa.card : ℝ) * (Sb.card : ℝ) / n) * ‖a‖ ^ 2 := by
    rw [Finset.sum_const, nsmul_eq_mul, hC_sq]
    have h1 := mul_le_mul_of_nonneg_left hcs (mul_nonneg hSb_pos.le (inv_nonneg.mpr hn_pos.le))
    have h2 : (Sb.card : ℝ) * (n : ℝ)⁻¹ * ((Sa.card : ℝ) * ‖a‖ ^ 2) =
        (Sa.card : ℝ) * (Sb.card : ℝ) / (n : ℝ) * ‖a‖ ^ 2 := by
      field_simp [hn_pos.ne']
    linarith
  have hEqReal : (Function.support a).ncard * (Function.support b).ncard = n ↔
      ∑ j ∈ Sb, ‖b j‖ ^ 2 = ((Sa.card : ℝ) * (Sb.card : ℝ) / n) * ‖a‖ ^ 2 := by
    rw [← hA, ← hB, hparseval]
    constructor
    · intro heq
      have hcast : (Sa.card : ℝ) * (Sb.card : ℝ) = n := by exact_mod_cast heq
      rw [hcast, div_self hn_pos.ne', one_mul]
    · intro heq
      have hdiv : (Sa.card : ℝ) * (Sb.card : ℝ) / n = 1 := by
        have h1 : 1 * ‖a‖ ^ 2 = ((Sa.card : ℝ) * (Sb.card : ℝ) / n) * ‖a‖ ^ 2 := by
          simpa using heq
        exact (mul_right_cancel₀ ha_pos.ne' h1).symm
      have hcast : (Sa.card : ℝ) * (Sb.card : ℝ) = n := (div_eq_one_iff_eq hn_pos.ne').mp hdiv
      exact_mod_cast hcast
  rw [hEqReal]
  constructor
  · intro heq
    have h1_eq : ∑ j ∈ Sb, ‖b j‖ ^ 2 = ∑ _j ∈ Sb, C ^ 2 := le_antisymm hstep1 (heq ▸ hstep2)
    have h2_eq : ∑ _j ∈ Sb, C ^ 2 = ((Sa.card : ℝ) * (Sb.card : ℝ) / n) * ‖a‖ ^ 2 :=
      le_antisymm hstep2 (heq ▸ hstep1)
    constructor
    · intro j hj
      have hjSb : j ∈ Sb := (hSb j).mpr hj
      have hsq_eq : ‖b j‖ ^ 2 = C ^ 2 := by
        have hdiff0 : ∑ i ∈ Sb, (C ^ 2 - ‖b i‖ ^ 2) = 0 := by
          rw [Finset.sum_sub_distrib, h1_eq, sub_self]
        have hpt0 : C ^ 2 - ‖b j‖ ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
            sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _)
              (norm_unitaryDFT_le_sum_norm a i) 2)).mp hdiff0 j hjSb
        linarith
      nlinarith [norm_nonneg (b j), hC_nn]
    · intro k₁ hk₁ k₂ hk₂
      rw [Finset.sum_const, nsmul_eq_mul, hC_sq] at h2_eq
      have hcs_eq : (∑ k : ZMod n, ‖a k‖) ^ 2 = (Sa.card : ℝ) * ‖a‖ ^ 2 := by
        have hmul : (Sb.card : ℝ) * (n : ℝ)⁻¹ * (∑ k : ZMod n, ‖a k‖) ^ 2 =
            (Sb.card : ℝ) * (n : ℝ)⁻¹ * ((Sa.card : ℝ) * ‖a‖ ^ 2) := by
          have hrew : (Sb.card : ℝ) * (n : ℝ)⁻¹ * ((Sa.card : ℝ) * ‖a‖ ^ 2) =
              (Sa.card : ℝ) * (Sb.card : ℝ) / (n : ℝ) * ‖a‖ ^ 2 := by
            rw [div_eq_mul_inv]; ring
          linarith
        exact mul_left_cancel₀ (mul_ne_zero hSb_pos.ne' (inv_ne_zero hn_pos.ne')) hmul
      rw [← sum_norm_support_eq a Sa hSa, ← sum_norm_sq_support_eq a Sa hSa] at hcs_eq
      exact (finset_sq_sum_eq_card_mul_sum_sq_iff Sa (fun k ↦ ‖a k‖)).mp hcs_eq
        k₁ ((hSa k₁).mpr hk₁) k₂ ((hSa k₂).mpr hk₂)
  · rintro ⟨htri, hmod⟩
    have h1_eq : ∑ j ∈ Sb, ‖b j‖ ^ 2 = ∑ _j ∈ Sb, C ^ 2 :=
      Finset.sum_congr rfl fun j hj ↦ by rw [htri j ((hSb j).mp hj)]
    have hcs_eq : (∑ k : ZMod n, ‖a k‖) ^ 2 = (Sa.card : ℝ) * ‖a‖ ^ 2 := by
      rw [← sum_norm_support_eq a Sa hSa, ← sum_norm_sq_support_eq a Sa hSa]
      exact (finset_sq_sum_eq_card_mul_sum_sq_iff Sa (fun k ↦ ‖a k‖)).mpr
        fun k₁ hk₁ k₂ hk₂ ↦ hmod k₁ ((hSa k₁).mp hk₁) k₂ ((hSa k₂).mp hk₂)
    rw [h1_eq, Finset.sum_const, nsmul_eq_mul, hC_sq, hcs_eq, div_eq_mul_inv]
    ring

private lemma stdAddChar_zmod4_zero : ZMod.stdAddChar (0 : ZMod 4) = 1 := by simp

private lemma stdAddChar_zmod4_one : ZMod.stdAddChar (1 : ZMod 4) = Complex.I := by
  have h := ZMod.stdAddChar_coe (N := 4) 1
  simp only [Int.cast_one, mul_one] at h
  rw [h, show (2 : ℂ) * Real.pi * Complex.I / (4 : ℕ) = (Real.pi / 2 : ℂ) * Complex.I by
    push_cast; ring, Complex.exp_mul_I]
  simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]

private lemma stdAddChar_zmod4_two : ZMod.stdAddChar (2 : ZMod 4) = -1 := by
  simpa using ZMod.stdAddChar_half_period (L := 4) (h := 2) rfl

private lemma stdAddChar_zmod4_three : ZMod.stdAddChar (3 : ZMod 4) = -Complex.I := by
  have h : (3 : ZMod 4) = (1 : ZMod 4) + (2 : ZMod 4) := by decide
  rw [h, AddChar.map_add_eq_mul, stdAddChar_zmod4_one, stdAddChar_zmod4_two]
  ring

private lemma zmod4_sum {M : Type*} [AddCommMonoid M] (f : ZMod 4 → M) :
    ∑ k : ZMod 4, f k = f 0 + f 1 + f 2 + f 3 := by
  have huniv : (Finset.univ : Finset (ZMod 4)) =
      Finset.cons 0 (Finset.cons 1 (Finset.cons 2 {3} (by decide)) (by decide)) (by decide) := by
    decide
  rw [huniv, Finset.sum_cons, Finset.sum_cons, Finset.sum_cons, Finset.sum_singleton]
  rw [add_assoc, add_assoc]

private lemma sqrt_four_cast_complex : (Real.sqrt (4 : ℕ) : ℂ) = 2 := by
  have : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  exact_mod_cast this

private lemma zmod4_cases (P : ZMod 4 → Prop) (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (k : ZMod 4) : P k := by
  fin_cases k
  · exact h0
  · exact h1
  · exact h2
  · exact h3

/-- Counterexample disproving the forward direction of the source's claimed equality condition in
Minin's DFT uncertainty theorem: on $\mathbb{Z}/4$, the vector $a = (0, 1, 0, -1)$ achieves
$A B = 4 = n$ with $A = B = 2$, yet neither $a$ nor $b = \mathrm{unitaryDFT}_4(a)$ has all nonzero
entries equal. -/
theorem minin_dft_eq_counterexample_fwd :
    ∃ a : EuclideanSpace ℂ (ZMod 4),
      let b := ZMod.unitaryDFT 4 a
      a ≠ 0 ∧
      (Function.support a).ncard * (Function.support b).ncard = 4 ∧
      ¬ (∀ k₁ ∈ Function.support a, ∀ k₂ ∈ Function.support a, a k₁ = a k₂) ∧
      ¬ (∀ j₁ ∈ Function.support b, ∀ j₂ ∈ Function.support b, b j₁ = b j₂) := by
  let a : EuclideanSpace ℂ (ZMod 4) :=
    WithLp.toLp 2 (fun k : ZMod 4 ↦ if k = 1 then (1 : ℂ) else if k = 3 then (-1 : ℂ) else 0)
  refine ⟨a, ?_⟩
  dsimp only
  set b := ZMod.unitaryDFT 4 a
  have ha0 : a 0 = 0 := by
    change (if (0 : ZMod 4) = 1 then (1 : ℂ) else if (0 : ZMod 4) = 3 then -1 else 0) = 0
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by decide),
      ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)]
  have ha1 : a 1 = 1 := by simp [a]
  have ha2 : a 2 = 0 := by
    change (if (2 : ZMod 4) = 1 then (1 : ℂ) else if (2 : ZMod 4) = 3 then -1 else 0) = 0
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by decide),
      ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)]
  have ha3 : a 3 = -1 := by
    change (if (3 : ZMod 4) = 1 then (1 : ℂ) else if (3 : ZMod 4) = 3 then -1 else 0) = -1
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by decide),
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  have hb_eval : ∀ j : ZMod 4,
      b j = (2 : ℂ)⁻¹ * (ZMod.stdAddChar (-j) - ZMod.stdAddChar (-(3 * j))) := by
    intro j
    rw [ZMod.unitaryDFT_apply, ZMod.dft_apply, sqrt_four_cast_complex, zmod4_sum]
    simp only [smul_eq_mul, ha0, ha1, ha2, ha3, one_mul]
    ring
  have hb0 : b 0 = 0 := by rw [hb_eval 0]; simp
  have hb1 : b 1 = -Complex.I := by
    rw [hb_eval 1, show -(1 : ZMod 4) = 3 by decide, show -(3 * 1 : ZMod 4) = 1 by decide,
      stdAddChar_zmod4_three, stdAddChar_zmod4_one]
    ring
  have hb2 : b 2 = 0 := by
    rw [hb_eval 2, show -(2 : ZMod 4) = 2 by decide, show -(3 * 2 : ZMod 4) = 2 by decide]
    ring
  have hb3 : b 3 = Complex.I := by
    rw [hb_eval 3, show -(3 : ZMod 4) = 1 by decide, show -(3 * 3 : ZMod 4) = 3 by decide,
      stdAddChar_zmod4_one, stdAddChar_zmod4_three]
    ring
  have hsupp_a : Function.support (⇑a) = ({1, 3} : Set (ZMod 4)) := by
    ext k
    refine zmod4_cases (fun k ↦ k ∈ Function.support (⇑a) ↔ k ∈ ({1, 3} : Set (ZMod 4)))
      ?_ ?_ ?_ ?_ k
    · simp only [Function.mem_support, ha0, ne_eq, not_true_eq_false, Set.mem_insert_iff,
        Set.mem_singleton_iff, false_iff]; decide
    · simp [ha1]
    · simp only [Function.mem_support, ha2, ne_eq, not_true_eq_false, Set.mem_insert_iff,
        Set.mem_singleton_iff, false_iff]; decide
    · simp [ha3]
  have hsupp_b : Function.support (⇑b) = ({1, 3} : Set (ZMod 4)) := by
    ext j
    refine zmod4_cases (fun j ↦ j ∈ Function.support (⇑b) ↔ j ∈ ({1, 3} : Set (ZMod 4)))
      ?_ ?_ ?_ ?_ j
    · simp only [Function.mem_support, hb0, ne_eq, not_true_eq_false, Set.mem_insert_iff,
        Set.mem_singleton_iff, false_iff]; decide
    · simp [hb1, Complex.I_ne_zero]
    · simp only [Function.mem_support, hb2, ne_eq, not_true_eq_false, Set.mem_insert_iff,
        Set.mem_singleton_iff, false_iff]; decide
    · simp [hb3, Complex.I_ne_zero]
  have hA : (Function.support (⇑a)).ncard = 2 := by
    rw [hsupp_a, Set.ncard_pair (by decide : (1 : ZMod 4) ≠ 3)]
  have hB : (Function.support (⇑b)).ncard = 2 := by
    rw [hsupp_b, Set.ncard_pair (by decide : (1 : ZMod 4) ≠ 3)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h0
    have := congrArg (fun v : EuclideanSpace ℂ (ZMod 4) ↦ v 1) h0
    simp [ha1] at this
  · rw [hA, hB]
  · intro h
    have heq := h 1 (by simp [ha1]) 3 (by simp [ha3])
    rw [ha1, ha3] at heq
    norm_num at heq
  · intro h
    have heq := h 1 (by simp [hb1, Complex.I_ne_zero]) 3 (by simp [hb3, Complex.I_ne_zero])
    rw [hb1, hb3] at heq
    have : (2 : ℂ) * Complex.I = 0 := by linear_combination -heq
    exact Complex.I_ne_zero ((mul_eq_zero.mp this).resolve_left (by norm_num))

/-- Counterexample disproving the converse direction of the source's claimed equality condition in
Minin's DFT uncertainty theorem: on $\mathbb{Z}/4$, the vector $a = (1, 1, 0, 0)$ has all nonzero
entries equal to $1$, yet $A = 2$ and $B = 3$, so $A B = 6 \neq 4$. -/
theorem minin_dft_eq_counterexample_bwd :
    ∃ a : EuclideanSpace ℂ (ZMod 4),
      let b := ZMod.unitaryDFT 4 a
      a ≠ 0 ∧
      (∀ k₁ ∈ Function.support a, ∀ k₂ ∈ Function.support a, a k₁ = a k₂) ∧
      (Function.support a).ncard * (Function.support b).ncard ≠ 4 := by
  let a : EuclideanSpace ℂ (ZMod 4) :=
    WithLp.toLp 2 (fun k : ZMod 4 ↦ if k = 0 ∨ k = 1 then (1 : ℂ) else 0)
  refine ⟨a, ?_⟩
  dsimp only
  set b := ZMod.unitaryDFT 4 a
  have ha0 : a 0 = 1 := by simp [a]
  have ha1 : a 1 = 1 := by simp [a]
  have ha2 : a 2 = 0 := by
    change (if (2 : ZMod 4) = 0 ∨ (2 : ZMod 4) = 1 then (1 : ℂ) else 0) = 0
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)]
  have ha3 : a 3 = 0 := by
    change (if (3 : ZMod 4) = 0 ∨ (3 : ZMod 4) = 1 then (1 : ℂ) else 0) = 0
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)]
  have hb_eval : ∀ j : ZMod 4, b j = (2 : ℂ)⁻¹ * (1 + ZMod.stdAddChar (-j)) := by
    intro j
    rw [ZMod.unitaryDFT_apply, ZMod.dft_apply, sqrt_four_cast_complex, zmod4_sum]
    simp only [smul_eq_mul, ha0, ha1, ha2, ha3, zero_mul, neg_zero,
      stdAddChar_zmod4_zero, one_mul]
    ring
  have hb0 : b 0 = 1 := by rw [hb_eval 0, neg_zero, stdAddChar_zmod4_zero]; norm_num
  have hb1 : b 1 = (2 : ℂ)⁻¹ * (1 - Complex.I) := by
    rw [hb_eval 1, show -(1 : ZMod 4) = 3 by decide, stdAddChar_zmod4_three]; ring
  have hb2 : b 2 = 0 := by
    rw [hb_eval 2, show -(2 : ZMod 4) = 2 by decide, stdAddChar_zmod4_two]; ring
  have hb3 : b 3 = (2 : ℂ)⁻¹ * (1 + Complex.I) := by
    rw [hb_eval 3, show -(3 : ZMod 4) = 1 by decide, stdAddChar_zmod4_one]
  have hb1_ne : b 1 ≠ 0 := by
    rw [hb1]
    intro h
    have h1 : (1 - Complex.I : ℂ) = 0 :=
      (mul_eq_zero.mp h).resolve_left (inv_ne_zero (by norm_num))
    have hre := congrArg Complex.re h1
    simp at hre
  have hb3_ne : b 3 ≠ 0 := by
    rw [hb3]
    intro h
    have h1 : (1 + Complex.I : ℂ) = 0 :=
      (mul_eq_zero.mp h).resolve_left (inv_ne_zero (by norm_num))
    have hre := congrArg Complex.re h1
    simp at hre
  have hsupp_a : Function.support (⇑a) = ({0, 1} : Set (ZMod 4)) := by
    ext k
    refine zmod4_cases (fun k ↦ k ∈ Function.support (⇑a) ↔ k ∈ ({0, 1} : Set (ZMod 4)))
      ?_ ?_ ?_ ?_ k
    · simp [ha0]
    · simp [ha1]
    · simp only [Function.mem_support, ha2, ne_eq, not_true_eq_false, Set.mem_insert_iff,
        Set.mem_singleton_iff, false_iff]; decide
    · simp only [Function.mem_support, ha3, ne_eq, not_true_eq_false, Set.mem_insert_iff,
        Set.mem_singleton_iff, false_iff]; decide
  have hsupp_b : Function.support (⇑b) = ({0, 1, 3} : Set (ZMod 4)) := by
    ext j
    refine zmod4_cases (fun j ↦ j ∈ Function.support (⇑b) ↔ j ∈ ({0, 1, 3} : Set (ZMod 4)))
      ?_ ?_ ?_ ?_ j
    · simp [hb0]
    · simp [hb1_ne]
    · simp only [Function.mem_support, hb2, ne_eq, not_true_eq_false, Set.mem_insert_iff,
        Set.mem_singleton_iff, false_iff]; decide
    · simp [hb3_ne]
  have hA : (Function.support (⇑a)).ncard = 2 := by
    rw [hsupp_a, Set.ncard_pair (by decide : (0 : ZMod 4) ≠ 1)]
  have hB : (Function.support (⇑b)).ncard = 3 := by
    have hset : ({0, 1, 3} : Set (ZMod 4)) =
        ((({0, 1, 3} : Finset (ZMod 4)) : Set (ZMod 4))) := by
      simp
    rw [hsupp_b, hset, Set.ncard_coe_finset]
    decide
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    have := congrArg (fun v : EuclideanSpace ℂ (ZMod 4) ↦ v 0) h0
    simp [ha0] at this
  · intro k₁ hk₁ k₂ hk₂
    rw [hsupp_a] at hk₁ hk₂
    rcases hk₁ with rfl | rfl <;> rcases hk₂ with rfl | rfl <;> simp [ha0, ha1]
  · rw [hA, hB]; decide

end MininDFT

/-! ### 2. Section 5.2 — Gamma and Incomplete Gamma Function Inequalities -/

section IncompleteGamma

private lemma sq_integral_mul_le {μ : Measure ℝ} {u v : ℝ → ℝ}
    (hu : Integrable (fun x ↦ u x ^ 2) μ)
    (hv : Integrable (fun x ↦ v x ^ 2) μ)
    (huv : Integrable (fun x ↦ u x * v x) μ) :
    (∫ x, u x * v x ∂μ) ^ 2 ≤ (∫ x, u x ^ 2 ∂μ) * (∫ x, v x ^ 2 ∂μ) := by
  have hquad : ∀ t : ℝ,
      0 ≤ (∫ x, u x ^ 2 ∂μ) * (t * t) + (-2 * ∫ x, u x * v x ∂μ) * t + ∫ x, v x ^ 2 ∂μ := by
    intro t
    have hnn : 0 ≤ ∫ x, (t * u x - v x) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : (fun x ↦ (t * u x - v x) ^ 2) =
        (fun x ↦ (t * t) * u x ^ 2 + (-2 * t) * (u x * v x) + v x ^ 2) := by
      ext x; ring
    have hi1 : Integrable (fun x ↦ (t * t) * u x ^ 2) μ := hu.const_mul (t * t)
    have hi2 : Integrable (fun x ↦ (-2 * t) * (u x * v x)) μ := huv.const_mul (-2 * t)
    have hi12 : Integrable (fun x ↦ (t * t) * u x ^ 2 + (-2 * t) * (u x * v x)) μ := hi1.add hi2
    rw [hexp, integral_add hi12 hv, integral_add hi1 hi2,
      integral_const_mul, integral_const_mul] at hnn
    linarith
  have hdisc := discrim_le_zero hquad
  unfold discrim at hdisc
  linarith

private lemma lowerIncompleteGamma_eq_Ioc {s : ℝ} :
    TauCeti.lowerIncompleteGamma s 1 = ∫ t in Ioc (0 : ℝ) 1, t ^ (s - 1) * Real.exp (-t) := by
  rw [TauCeti.lowerIncompleteGamma_eq_integral zero_le_one,
    intervalIntegral.integral_of_le zero_le_one]

private lemma integrableOn_rpow_mul_exp_neg_Ioc {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun t : ℝ ↦ t ^ (s - 1) * Real.exp (-t)) (Ioc 0 1) :=
  (Real.integrableOn_rpow_mul_exp_neg_Ioi_of_pos hs le_rfl).mono_set Ioc_subset_Ioi_self

/-- Refinement of Euler Gamma log-convexity by incomplete Gamma functions:
for $a > 0$,
$$\Gamma(a + 1)^2 \le (\gamma(a, 1) + \Gamma(a + 2, 1))(\gamma(a + 2, 1) + \Gamma(a, 1))
  \le \Gamma(a + 2)\Gamma(a).$$ -/
theorem gamma_incomplete_refinement {a : ℝ} (ha : 0 < a) :
    Real.Gamma (a + 1) ^ 2 ≤
      (TauCeti.lowerIncompleteGamma a 1 + Real.upperIncompleteGamma (a + 2) 1) *
      (TauCeti.lowerIncompleteGamma (a + 2) 1 + Real.upperIncompleteGamma a 1) ∧
    (TauCeti.lowerIncompleteGamma a 1 + Real.upperIncompleteGamma (a + 2) 1) *
      (TauCeti.lowerIncompleteGamma (a + 2) 1 + Real.upperIncompleteGamma a 1) ≤
      Real.Gamma (a + 2) * Real.Gamma a := by
  let f : ℝ → ℝ := fun x ↦ x ^ ((a + 1) / 2) * Real.exp (-x / 2)
  let g : ℝ → ℝ := fun x ↦ x ^ ((a - 1) / 2) * Real.exp (-x / 2)
  let u : ℝ → ℝ := fun x ↦ max (f x) (g x)
  let v : ℝ → ℝ := fun x ↦ min (f x) (g x)
  have ha1 : 0 < a + 1 := by linarith
  have ha2 : 0 < a + 2 := by linarith
  have hmul_exp : ∀ {p q x : ℝ}, 0 < x →
      (x ^ p * Real.exp (-x / 2)) * (x ^ q * Real.exp (-x / 2)) =
        x ^ (p + q) * Real.exp (-x) := fun {p q x} hx ↦ by
    calc (x ^ p * Real.exp (-x / 2)) * (x ^ q * Real.exp (-x / 2))
        = (x ^ p * x ^ q) * (Real.exp (-x / 2) * Real.exp (-x / 2)) := by ring
      _ = x ^ (p + q) * Real.exp (-x / 2 + -x / 2) := by rw [← Real.rpow_add hx, ← Real.exp_add]
      _ = x ^ (p + q) * Real.exp (-x) := by congr 2; ring
  have hfg_eq : ∀ x ∈ Ioi (0 : ℝ), f x * g x = x ^ a * Real.exp (-x) := fun x hx ↦ by
    dsimp only [f, g]; rw [hmul_exp hx]; congr 2; ring
  have hf_sq : ∀ x ∈ Ioi (0 : ℝ), f x ^ 2 = x ^ (a + 1) * Real.exp (-x) := fun x hx ↦ by
    dsimp only [f]; rw [sq, hmul_exp hx]; congr 2; ring
  have hg_sq : ∀ x ∈ Ioi (0 : ℝ), g x ^ 2 = x ^ (a - 1) * Real.exp (-x) := fun x hx ↦ by
    dsimp only [g]; rw [sq, hmul_exp hx]; congr 2; ring
  have hf_eq_mul_g : ∀ x ∈ Ioi (0 : ℝ), f x = x * g x := fun x hx ↦ by
    dsimp only [f, g]
    have hx' : 0 < x := hx
    calc x ^ ((a + 1) / 2) * Real.exp (-x / 2)
        = x ^ ((1 : ℝ) + (a - 1) / 2) * Real.exp (-x / 2) := by congr 2; ring
      _ = x * (x ^ ((a - 1) / 2) * Real.exp (-x / 2)) := by
          rw [Real.rpow_add hx', Real.rpow_one, mul_assoc]
  have hg_pos : ∀ x ∈ Ioi (0 : ℝ), 0 < g x := fun x hx ↦
    mul_pos (Real.rpow_pos_of_pos hx _) (Real.exp_pos _)
  have hf_le_g : ∀ x ∈ Ioc (0 : ℝ) 1, f x ≤ g x := fun x hx ↦ by
    rw [hf_eq_mul_g x hx.1]; nlinarith [hx.2, hg_pos x hx.1]
  have hg_le_f : ∀ x ∈ Ioi (1 : ℝ), g x ≤ f x := fun x hx ↦ by
    have hx0 : x ∈ Ioi (0 : ℝ) := lt_trans zero_lt_one hx
    rw [hf_eq_mul_g x hx0]; nlinarith [le_of_lt (show (1 : ℝ) < x from hx), hg_pos x hx0]
  have hu_Ioc : EqOn (fun x ↦ u x ^ 2) (fun x ↦ x ^ (a - 1) * Real.exp (-x)) (Ioc 0 1) :=
    fun x hx ↦ by simp only [u, max_eq_right (hf_le_g x hx), hg_sq x hx.1]
  have hu_Ioi : EqOn (fun x ↦ u x ^ 2) (fun x ↦ x ^ (a + 1) * Real.exp (-x)) (Ioi 1) :=
    fun x hx ↦ by simp only [u, max_eq_left (hg_le_f x hx), hf_sq x (lt_trans zero_lt_one hx)]
  have hv_Ioc : EqOn (fun x ↦ v x ^ 2) (fun x ↦ x ^ (a + 1) * Real.exp (-x)) (Ioc 0 1) :=
    fun x hx ↦ by simp only [v, min_eq_left (hf_le_g x hx), hf_sq x hx.1]
  have hv_Ioi : EqOn (fun x ↦ v x ^ 2) (fun x ↦ x ^ (a - 1) * Real.exp (-x)) (Ioi 1) :=
    fun x hx ↦ by simp only [v, min_eq_right (hg_le_f x hx), hg_sq x (lt_trans zero_lt_one hx)]
  have hsplit : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  have hdisj : Disjoint (Ioc (0 : ℝ) 1) (Ioi 1) := Ioc_disjoint_Ioi_same
  have hia_Ioc := integrableOn_rpow_mul_exp_neg_Ioc ha
  have hia2_Ioc : IntegrableOn (fun t : ℝ ↦ t ^ (a + 1) * Real.exp (-t)) (Ioc 0 1) := by
    simpa [show a + 2 - 1 = a + 1 by ring] using integrableOn_rpow_mul_exp_neg_Ioc ha2
  have hia_Ioi := Real.integrableOn_rpow_mul_exp_neg_Ioi (s := a) zero_lt_one
  have hia2_Ioi : IntegrableOn (fun t : ℝ ↦ t ^ (a + 1) * Real.exp (-t)) (Ioi 1) := by
    simpa [show a + 2 - 1 = a + 1 by ring] using
      Real.integrableOn_rpow_mul_exp_neg_Ioi (s := a + 2) zero_lt_one
  have hu_int_Ioc : IntegrableOn (fun x ↦ u x ^ 2) (Ioc 0 1) :=
    hia_Ioc.congr_fun hu_Ioc.symm measurableSet_Ioc
  have hu_int_Ioi : IntegrableOn (fun x ↦ u x ^ 2) (Ioi 1) :=
    hia2_Ioi.congr_fun hu_Ioi.symm measurableSet_Ioi
  have hv_int_Ioc : IntegrableOn (fun x ↦ v x ^ 2) (Ioc 0 1) :=
    hia2_Ioc.congr_fun hv_Ioc.symm measurableSet_Ioc
  have hv_int_Ioi : IntegrableOn (fun x ↦ v x ^ 2) (Ioi 1) :=
    hia_Ioi.congr_fun hv_Ioi.symm measurableSet_Ioi
  have hu_int : IntegrableOn (fun x ↦ u x ^ 2) (Ioi 0) := by
    rw [hsplit]; exact hu_int_Ioc.union hu_int_Ioi
  have hv_int : IntegrableOn (fun x ↦ v x ^ 2) (Ioi 0) := by
    rw [hsplit]; exact hv_int_Ioc.union hv_int_Ioi
  have huv_eq : EqOn (fun x ↦ u x * v x) (fun x ↦ x ^ a * Real.exp (-x)) (Ioi 0) := by
    intro x hx
    dsimp only
    rw [show u x * v x = f x * g x from max_mul_min (f x) (g x), hfg_eq x hx]
  have huv_int : IntegrableOn (fun x ↦ u x * v x) (Ioi 0) := by
    have hgam1 : IntegrableOn (fun t : ℝ ↦ t ^ a * Real.exp (-t)) (Ioi 0) := by
      simpa [show a + 1 - 1 = a by ring] using
        Real.integrableOn_rpow_mul_exp_neg_Ioi_of_pos ha1 le_rfl
    exact hgam1.congr_fun huv_eq.symm measurableSet_Ioi
  have hint_u : ∫ x in Ioi (0 : ℝ), u x ^ 2 =
      TauCeti.lowerIncompleteGamma a 1 + Real.upperIncompleteGamma (a + 2) 1 := by
    rw [hsplit, setIntegral_union hdisj measurableSet_Ioi hu_int_Ioc hu_int_Ioi,
      setIntegral_congr_fun measurableSet_Ioc hu_Ioc,
      setIntegral_congr_fun measurableSet_Ioi hu_Ioi,
      lowerIncompleteGamma_eq_Ioc, Real.upperIncompleteGamma_eq_integral zero_le_one]
    congr 2; ext t; congr 2; ring
  have hint_v : ∫ x in Ioi (0 : ℝ), v x ^ 2 =
      TauCeti.lowerIncompleteGamma (a + 2) 1 + Real.upperIncompleteGamma a 1 := by
    rw [hsplit, setIntegral_union hdisj measurableSet_Ioi hv_int_Ioc hv_int_Ioi,
      setIntegral_congr_fun measurableSet_Ioc hv_Ioc,
      setIntegral_congr_fun measurableSet_Ioi hv_Ioi,
      lowerIncompleteGamma_eq_Ioc, Real.upperIncompleteGamma_eq_integral zero_le_one]
    congr 2; ext t; congr 2; ring
  have hint_uv : ∫ x in Ioi (0 : ℝ), u x * v x = Real.Gamma (a + 1) := by
    rw [setIntegral_congr_fun measurableSet_Ioi huv_eq, Real.Gamma_eq_integral ha1]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [show a + 1 - 1 = a by ring, mul_comm]
  constructor
  · have hcs := sq_integral_mul_le hu_int hv_int huv_int
    rwa [hint_u, hint_v, hint_uv] at hcs
  · have hga : TauCeti.lowerIncompleteGamma a 1 + Real.upperIncompleteGamma a 1 =
        Real.Gamma a := Real.lowerIncompleteGamma_add_upperIncompleteGamma ha 1
    have hga2 : TauCeti.lowerIncompleteGamma (a + 2) 1 + Real.upperIncompleteGamma (a + 2) 1 =
        Real.Gamma (a + 2) := Real.lowerIncompleteGamma_add_upperIncompleteGamma ha2 1
    have hγ_le : TauCeti.lowerIncompleteGamma (a + 2) 1 ≤ TauCeti.lowerIncompleteGamma a 1 := by
      rw [lowerIncompleteGamma_eq_Ioc, lowerIncompleteGamma_eq_Ioc]
      refine setIntegral_mono_on (by simpa [show a + 2 - 1 = a + 1 by ring] using hia2_Ioc)
        hia_Ioc measurableSet_Ioc fun t ht ↦ ?_
      rw [show a + 2 - 1 = a + 1 by ring]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      have ht2 : t ^ (2 : ℝ) ≤ 1 := by
        rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]; nlinarith [ht.1, ht.2]
      calc t ^ (a + 1) = t ^ ((a - 1) + 2) := by congr 1; ring
        _ = t ^ (a - 1) * t ^ (2 : ℝ) := Real.rpow_add ht.1 _ _
        _ ≤ t ^ (a - 1) * 1 := mul_le_mul_of_nonneg_left ht2 (Real.rpow_pos_of_pos ht.1 _).le
        _ = t ^ (a - 1) := mul_one _
    have hΓ_le : Real.upperIncompleteGamma a 1 ≤ Real.upperIncompleteGamma (a + 2) 1 := by
      rw [Real.upperIncompleteGamma_eq_integral zero_le_one,
        Real.upperIncompleteGamma_eq_integral zero_le_one]
      refine setIntegral_mono_on hia_Ioi
        (by simpa [show a + 2 - 1 = a + 1 by ring] using hia2_Ioi)
        measurableSet_Ioi fun t ht ↦ ?_
      rw [show a + 2 - 1 = a + 1 by ring]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      have ht0 : 0 < t := lt_trans zero_lt_one ht
      have ht2 : 1 ≤ t ^ (2 : ℝ) := by
        rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
        nlinarith [le_of_lt (show (1 : ℝ) < t from ht)]
      calc t ^ (a - 1) = t ^ (a - 1) * 1 := (mul_one _).symm
        _ ≤ t ^ (a - 1) * t ^ (2 : ℝ) :=
            mul_le_mul_of_nonneg_left ht2 (Real.rpow_pos_of_pos ht0 _).le
        _ = t ^ ((a - 1) + 2) := (Real.rpow_add ht0 _ _).symm
        _ = t ^ (a + 1) := by congr 1; ring
    have hdiff : Real.Gamma (a + 2) * Real.Gamma a -
        (TauCeti.lowerIncompleteGamma a 1 + Real.upperIncompleteGamma (a + 2) 1) *
        (TauCeti.lowerIncompleteGamma (a + 2) 1 + Real.upperIncompleteGamma a 1) =
        (Real.upperIncompleteGamma (a + 2) 1 - Real.upperIncompleteGamma a 1) *
        (TauCeti.lowerIncompleteGamma a 1 - TauCeti.lowerIncompleteGamma (a + 2) 1) := by
      rw [← hga, ← hga2]; ring
    nlinarith [mul_nonneg (sub_nonneg.mpr hΓ_le) (sub_nonneg.mpr hγ_le)]

/-- Normalized ratio form of the incomplete Gamma refinement: for $a > 0$,
$$\frac{a}{a + 1} \le
  \frac{(\gamma(a, 1) + \Gamma(a + 2, 1))(\gamma(a + 2, 1) + \Gamma(a, 1))}
       {\Gamma(a + 2)\Gamma(a)} \le 1.$$ -/
theorem gamma_incomplete_ratio_bounds {a : ℝ} (ha : 0 < a) :
    a / (a + 1) ≤
      (TauCeti.lowerIncompleteGamma a 1 + Real.upperIncompleteGamma (a + 2) 1) *
        (TauCeti.lowerIncompleteGamma (a + 2) 1 + Real.upperIncompleteGamma a 1) /
        (Real.Gamma (a + 2) * Real.Gamma a) ∧
    (TauCeti.lowerIncompleteGamma a 1 + Real.upperIncompleteGamma (a + 2) 1) *
      (TauCeti.lowerIncompleteGamma (a + 2) 1 + Real.upperIncompleteGamma a 1) /
      (Real.Gamma (a + 2) * Real.Gamma a) ≤ 1 := by
  have ⟨hlo, hhi⟩ := gamma_incomplete_refinement ha
  have ha1 : 0 < a + 1 := by linarith
  have ha2 : 0 < a + 2 := by linarith
  have hGa_pos : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha
  have hden_pos : 0 < Real.Gamma (a + 2) * Real.Gamma a :=
    mul_pos (Real.Gamma_pos_of_pos ha2) hGa_pos
  have hG1 : Real.Gamma (a + 1) = a * Real.Gamma a := Real.Gamma_add_one ha.ne'
  have hG2 : Real.Gamma (a + 2) = (a + 1) * (a * Real.Gamma a) := by
    rw [show a + 2 = (a + 1) + 1 by ring, Real.Gamma_add_one ha1.ne', hG1]
  have hratio : Real.Gamma (a + 1) ^ 2 / (Real.Gamma (a + 2) * Real.Gamma a) = a / (a + 1) := by
    rw [hG1, hG2]
    field_simp [ha.ne', ha1.ne', hGa_pos.ne']
  exact ⟨by rw [← hratio]; exact div_le_div_of_nonneg_right hlo hden_pos.le,
    (div_le_one hden_pos).mpr hhi⟩

end IncompleteGamma

/-! ### 3. Section 5.4 — Aczél's Inequality in Lorentz Space -/

section AczelLorentz

/-- Refinement of Aczél's reverse Cauchy–Bunyakovskii inequality in Lorentz space: given any
intermediate quantity $A$ between $(\sum_k x_k y_k)^2$ and $(\sum_k x_k^2)(\sum_k y_k^2)$ with
timelike vectors $x_0^2 \ge \sum_k x_k^2$, $y_0^2 \ge \sum_k y_k^2$ satisfying $x_0 y_0 \ge 0$,
$$(x_0 y_0 - \sum_k x_k y_k)^2 \ge (x_0 y_0 - \sqrt{A})^2
  \ge (x_0^2 - \sum_k x_k^2)(y_0^2 - \sum_k y_k^2).$$ -/
theorem aczel_lorentz_refinement {ι : Type*} (s : Finset ι) {x₀ y₀ A : ℝ} {x y : ι → ℝ}
    (hxy0 : 0 ≤ x₀ * y₀)
    (hA_lo : (∑ k ∈ s, x k * y k) ^ 2 ≤ A)
    (hA_hi : A ≤ (∑ k ∈ s, x k ^ 2) * (∑ k ∈ s, y k ^ 2))
    (hx0 : 0 ≤ x₀ ^ 2 - ∑ k ∈ s, x k ^ 2)
    (hy0 : 0 ≤ y₀ ^ 2 - ∑ k ∈ s, y k ^ 2) :
    (x₀ * y₀ - ∑ k ∈ s, x k * y k) ^ 2 ≥ (x₀ * y₀ - Real.sqrt A) ^ 2 ∧
    (x₀ * y₀ - Real.sqrt A) ^ 2 ≥
      (x₀ ^ 2 - ∑ k ∈ s, x k ^ 2) * (y₀ ^ 2 - ∑ k ∈ s, y k ^ 2) := by
  set P := ∑ k ∈ s, x k * y k
  set X := ∑ k ∈ s, x k ^ 2
  set Y := ∑ k ∈ s, y k ^ 2
  have hX_nn : 0 ≤ X := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hY_nn : 0 ≤ Y := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hXY_le : X * Y ≤ (x₀ * y₀) ^ 2 := by
    have h3 : X * Y ≤ x₀ ^ 2 * y₀ ^ 2 :=
      mul_le_mul (by linarith) (by linarith) hY_nn (sq_nonneg x₀)
    nlinarith
  have hsqrtA_le_sqrtXY : Real.sqrt A ≤ Real.sqrt (X * Y) := Real.sqrt_le_sqrt hA_hi
  have hsqrtXY_le : Real.sqrt (X * Y) ≤ x₀ * y₀ := by
    rw [← Real.sqrt_sq hxy0]; exact Real.sqrt_le_sqrt hXY_le
  have hsqrtA_le : Real.sqrt A ≤ x₀ * y₀ := le_trans hsqrtA_le_sqrtXY hsqrtXY_le
  have hP_le_sqrtA : P ≤ Real.sqrt A := by
    calc P ≤ |P| := le_abs_self P
      _ = Real.sqrt (P ^ 2) := (Real.sqrt_sq_eq_abs P).symm
      _ ≤ Real.sqrt A := Real.sqrt_le_sqrt hA_lo
  constructor
  · exact pow_le_pow_left₀ (sub_nonneg.mpr hsqrtA_le) (by linarith) 2
  · have hstep1 : (x₀ * y₀ - Real.sqrt (X * Y)) ^ 2 ≤ (x₀ * y₀ - Real.sqrt A) ^ 2 :=
      pow_le_pow_left₀ (sub_nonneg.mpr hsqrtXY_le) (by linarith) 2
    have hstep2 : (x₀ ^ 2 - X) * (y₀ ^ 2 - Y) ≤ (x₀ * y₀ - Real.sqrt (X * Y)) ^ 2 := by
      have habs : |x₀| * |y₀| = x₀ * y₀ := by rw [← abs_mul, abs_of_nonneg hxy0]
      have hsq : (|x₀| * Real.sqrt Y - |y₀| * Real.sqrt X) ^ 2 =
          (x₀ * y₀ - Real.sqrt (X * Y)) ^ 2 - (x₀ ^ 2 - X) * (y₀ ^ 2 - Y) := by
        have h1 : (|x₀| * Real.sqrt Y) ^ 2 = x₀ ^ 2 * Y := by
          rw [mul_pow, sq_abs, Real.sq_sqrt hY_nn]
        have h2 : (|y₀| * Real.sqrt X) ^ 2 = y₀ ^ 2 * X := by
          rw [mul_pow, sq_abs, Real.sq_sqrt hX_nn]
        have h3 : (|x₀| * Real.sqrt Y) * (|y₀| * Real.sqrt X) = x₀ * y₀ * Real.sqrt (X * Y) := by
          calc (|x₀| * Real.sqrt Y) * (|y₀| * Real.sqrt X)
              = (|x₀| * |y₀|) * (Real.sqrt X * Real.sqrt Y) := by ring
            _ = x₀ * y₀ * Real.sqrt (X * Y) := by rw [habs, ← Real.sqrt_mul hX_nn]
        have h4 : Real.sqrt (X * Y) ^ 2 = X * Y := Real.sq_sqrt (mul_nonneg hX_nn hY_nn)
        nlinarith
      nlinarith [sq_nonneg (|x₀| * Real.sqrt Y - |y₀| * Real.sqrt X)]
    exact le_trans hstep2 hstep1

/-- Canonical bilinear-form formulation of Aczél's refinement on
`LinearMap.BilinForm.lorentzForm ℝ n`. -/
theorem aczel_lorentzForm_refinement (n : ℕ) {u v : ℝ × (Fin n → ℝ)} {A : ℝ}
    (huv0 : 0 ≤ u.1 * v.1)
    (hA_lo : (∑ k : Fin n, u.2 k * v.2 k) ^ 2 ≤ A)
    (hA_hi : A ≤ (∑ k : Fin n, u.2 k ^ 2) * (∑ k : Fin n, v.2 k ^ 2))
    (hu0 : 0 ≤ LinearMap.BilinForm.lorentzForm ℝ n u u)
    (hv0 : 0 ≤ LinearMap.BilinForm.lorentzForm ℝ n v v) :
    (LinearMap.BilinForm.lorentzForm ℝ n u v) ^ 2 ≥ (u.1 * v.1 - Real.sqrt A) ^ 2 ∧
    (u.1 * v.1 - Real.sqrt A) ^ 2 ≥
      LinearMap.BilinForm.lorentzForm ℝ n u u * LinearMap.BilinForm.lorentzForm ℝ n v v := by
  simp only [LinearMap.BilinForm.lorentzForm_apply, ← sq] at hu0 hv0 ⊢
  exact aczel_lorentz_refinement Finset.univ huv0 hA_lo hA_hi hu0 hv0

/-- Reverse Minkowski triangle inequality for timelike vectors in Lorentz space
`LinearMap.BilinForm.lorentzForm ℝ n`, deduced from `aczel_lorentzForm_refinement`. -/
theorem lorentz_minkowski_reverse_triangle (n : ℕ) {u v : ℝ × (Fin n → ℝ)}
    (huv0 : 0 ≤ u.1 * v.1)
    (hu0 : 0 ≤ LinearMap.BilinForm.lorentzForm ℝ n u u)
    (hv0 : 0 ≤ LinearMap.BilinForm.lorentzForm ℝ n v v) :
    Real.sqrt (LinearMap.BilinForm.lorentzForm ℝ n u u) +
      Real.sqrt (LinearMap.BilinForm.lorentzForm ℝ n v v) ≤
      Real.sqrt (LinearMap.BilinForm.lorentzForm ℝ n (u + v) (u + v)) := by
  set B := LinearMap.BilinForm.lorentzForm ℝ n
  have hCS : (∑ k : Fin n, u.2 k * v.2 k) ^ 2 ≤
      (∑ k : Fin n, u.2 k ^ 2) * (∑ k : Fin n, v.2 k ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u.2 v.2
  have href := aczel_lorentzForm_refinement n (A := (∑ k : Fin n, u.2 k * v.2 k) ^ 2)
    huv0 le_rfl hCS hu0 hv0
  have hBuv_nn : 0 ≤ B u v := by
    have hu0' : ∑ k : Fin n, u.2 k ^ 2 ≤ u.1 ^ 2 := by
      simp only [B, LinearMap.BilinForm.lorentzForm_apply, ← sq] at hu0; linarith
    have hv0' : ∑ k : Fin n, v.2 k ^ 2 ≤ v.1 ^ 2 := by
      simp only [B, LinearMap.BilinForm.lorentzForm_apply, ← sq] at hv0; linarith
    have hP_sq : (∑ k : Fin n, u.2 k * v.2 k) ^ 2 ≤ (u.1 * v.1) ^ 2 := by
      calc (∑ k : Fin n, u.2 k * v.2 k) ^ 2
          ≤ (∑ k : Fin n, u.2 k ^ 2) * (∑ k : Fin n, v.2 k ^ 2) := hCS
        _ ≤ u.1 ^ 2 * v.1 ^ 2 :=
            mul_le_mul hu0' hv0' (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg u.1)
        _ = (u.1 * v.1) ^ 2 := by ring
    have hP_le : ∑ k : Fin n, u.2 k * v.2 k ≤ u.1 * v.1 := by
      calc ∑ k : Fin n, u.2 k * v.2 k
          ≤ |∑ k : Fin n, u.2 k * v.2 k| := le_abs_self _
        _ = Real.sqrt ((∑ k : Fin n, u.2 k * v.2 k) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt ((u.1 * v.1) ^ 2) := Real.sqrt_le_sqrt hP_sq
        _ = u.1 * v.1 := Real.sqrt_sq huv0
    simp only [B, LinearMap.BilinForm.lorentzForm_apply]; linarith
  have hsqrt_le : Real.sqrt (B u u) * Real.sqrt (B v v) ≤ B u v := by
    rw [← Real.sqrt_mul hu0, ← Real.sqrt_sq hBuv_nn]
    exact Real.sqrt_le_sqrt (le_trans href.2 href.1)
  have hadd : B (u + v) (u + v) = B u u + 2 * B u v + B v v := by
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
      (LinearMap.BilinForm.isSymm_lorentzForm ℝ n).eq v u]; ring
  refine Real.le_sqrt_of_sq_le ?_
  rw [add_sq, Real.sq_sqrt hu0, Real.sq_sqrt hv0, hadd]; linarith

/-- Refined reverse Minkowski triangle inequality for timelike vectors in Lorentz space
`LinearMap.BilinForm.lorentzForm ℝ n`, inserting the $A$-dependent intermediate term from
`aczel_lorentzForm_refinement`. -/
theorem lorentz_minkowski_reverse_triangle_refinement (n : ℕ) {u v : ℝ × (Fin n → ℝ)} {A : ℝ}
    (huv0 : 0 ≤ u.1 * v.1)
    (hA_lo : (∑ k : Fin n, u.2 k * v.2 k) ^ 2 ≤ A)
    (hA_hi : A ≤ (∑ k : Fin n, u.2 k ^ 2) * (∑ k : Fin n, v.2 k ^ 2))
    (hu0 : 0 ≤ LinearMap.BilinForm.lorentzForm ℝ n u u)
    (hv0 : 0 ≤ LinearMap.BilinForm.lorentzForm ℝ n v v) :
    Real.sqrt (LinearMap.BilinForm.lorentzForm ℝ n u u) +
      Real.sqrt (LinearMap.BilinForm.lorentzForm ℝ n v v) ≤
      Real.sqrt (LinearMap.BilinForm.lorentzForm ℝ n u u +
        LinearMap.BilinForm.lorentzForm ℝ n v v + 2 * (u.1 * v.1 - Real.sqrt A)) ∧
    Real.sqrt (LinearMap.BilinForm.lorentzForm ℝ n u u +
        LinearMap.BilinForm.lorentzForm ℝ n v v + 2 * (u.1 * v.1 - Real.sqrt A)) ≤
      Real.sqrt (LinearMap.BilinForm.lorentzForm ℝ n (u + v) (u + v)) := by
  set B := LinearMap.BilinForm.lorentzForm ℝ n
  have href := aczel_lorentzForm_refinement n huv0 hA_lo hA_hi hu0 hv0
  have hu0' : ∑ k : Fin n, u.2 k ^ 2 ≤ u.1 ^ 2 := by
    simp only [B, LinearMap.BilinForm.lorentzForm_apply, ← sq] at hu0; linarith
  have hv0' : ∑ k : Fin n, v.2 k ^ 2 ≤ v.1 ^ 2 := by
    simp only [B, LinearMap.BilinForm.lorentzForm_apply, ← sq] at hv0; linarith
  have hA_le : A ≤ (u.1 * v.1) ^ 2 := by
    calc A ≤ (∑ k : Fin n, u.2 k ^ 2) * (∑ k : Fin n, v.2 k ^ 2) := hA_hi
      _ ≤ u.1 ^ 2 * v.1 ^ 2 :=
          mul_le_mul hu0' hv0' (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg u.1)
      _ = (u.1 * v.1) ^ 2 := by ring
  have hsqrtA_le : Real.sqrt A ≤ u.1 * v.1 := by
    calc Real.sqrt A ≤ Real.sqrt ((u.1 * v.1) ^ 2) := Real.sqrt_le_sqrt hA_le
      _ = u.1 * v.1 := Real.sqrt_sq huv0
  have hsqrt_le : Real.sqrt (B u u) * Real.sqrt (B v v) ≤ u.1 * v.1 - Real.sqrt A := by
    rw [← Real.sqrt_mul hu0, ← Real.sqrt_sq (sub_nonneg.mpr hsqrtA_le)]
    exact Real.sqrt_le_sqrt href.2
  have hP_le_sqrtA : ∑ k : Fin n, u.2 k * v.2 k ≤ Real.sqrt A := by
    calc ∑ k : Fin n, u.2 k * v.2 k
        ≤ |∑ k : Fin n, u.2 k * v.2 k| := le_abs_self _
      _ = Real.sqrt ((∑ k : Fin n, u.2 k * v.2 k) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt A := Real.sqrt_le_sqrt hA_lo
  have hadd : B (u + v) (u + v) = B u u + 2 * B u v + B v v := by
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
      (LinearMap.BilinForm.isSymm_lorentzForm ℝ n).eq v u]; ring
  constructor
  · refine Real.le_sqrt_of_sq_le ?_
    rw [add_sq, Real.sq_sqrt hu0, Real.sq_sqrt hv0]; linarith
  · refine Real.sqrt_le_sqrt ?_
    have hBuv : u.1 * v.1 - Real.sqrt A ≤ B u v := by
      simp only [B, LinearMap.BilinForm.lorentzForm_apply]; linarith
    linarith

/-- Counterexample showing that the sign hypothesis $x_0 y_0 \ge 0$ is necessary in
`aczel_lorentz_refinement`: at $x_0 = 2$, $y_0 = -2$, $x = (1, 0)$, $y = (0, 1)$, $A = 1$, all
other hypotheses hold, yet $(x_0 y_0 - \sum x_k y_k)^2 = 16 < 25 = (x_0 y_0 - \sqrt{A})^2$. -/
theorem aczel_lorentz_neg_prod_counterexample :
    ∃ (x₀ y₀ A : ℝ) (x y : Fin 2 → ℝ),
      (∑ k : Fin 2, x k * y k) ^ 2 ≤ A ∧
      A ≤ (∑ k : Fin 2, x k ^ 2) * (∑ k : Fin 2, y k ^ 2) ∧
      0 ≤ x₀ ^ 2 - ∑ k : Fin 2, x k ^ 2 ∧
      0 ≤ y₀ ^ 2 - ∑ k : Fin 2, y k ^ 2 ∧
      (x₀ * y₀ - ∑ k : Fin 2, x k * y k) ^ 2 < (x₀ * y₀ - Real.sqrt A) ^ 2 := by
  refine ⟨2, -2, 1, ![1, 0], ![0, 1], ?_, ?_, ?_, ?_, ?_⟩
  · simp [Fin.sum_univ_two]
  · simp [Fin.sum_univ_two]
  · simp [Fin.sum_univ_two]
  · simp [Fin.sum_univ_two]
  · simp [Fin.sum_univ_two]; norm_num

end AczelLorentz

/-! ### 4. Section 5.5 — Jackson $q$-Integral Cauchy–Bunyakovskii Refinement -/

section JacksonQIntegral

private lemma mean_mul_complementary_between {M : ℝ → ℝ → ℝ} (hM : IsAbstractMean M)
    {x₁ x₂ y₁ y₂ : ℝ} (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) (hy₁ : 0 ≤ y₁) (hy₂ : 0 ≤ y₂)
    (hM2 : 0 < M x₂ y₂) :
    min (x₁ * y₂) (x₂ * y₁) ≤ M x₁ y₁ * complementaryMean M x₂ y₂ ∧
    M x₁ y₁ * complementaryMean M x₂ y₂ ≤ max (x₁ * y₂) (x₂ * y₁) := by
  rw [complementaryMean_def, mul_div_assoc']
  rcases le_total (x₁ * y₂) (x₂ * y₁) with hle | hle
  · rw [min_eq_left hle, max_eq_right hle, le_div_iff₀ hM2, div_le_iff₀ hM2]
    have hlo : x₁ * M x₂ y₂ ≤ x₂ * M x₁ y₁ := by
      calc x₁ * M x₂ y₂ = M (x₁ * x₂) (x₁ * y₂) := (hM.homogeneous hx₁ hx₂ hy₂).symm
        _ ≤ M (x₁ * x₂) (x₂ * y₁) := hM.mono_right (mul_nonneg hx₁ hx₂) (mul_nonneg hx₁ hy₂) hle
        _ = M (x₂ * x₁) (x₂ * y₁) := by rw [mul_comm x₁ x₂]
        _ = x₂ * M x₁ y₁ := hM.homogeneous hx₂ hx₁ hy₁
    have hhi : M x₁ y₁ * y₂ ≤ y₁ * M x₂ y₂ := by
      calc M x₁ y₁ * y₂ = y₂ * M x₁ y₁ := mul_comm _ _
        _ = M (y₂ * x₁) (y₂ * y₁) := (hM.homogeneous hy₂ hx₁ hy₁).symm
        _ = M (x₁ * y₂) (y₁ * y₂) := by rw [mul_comm y₂ x₁, mul_comm y₂ y₁]
        _ ≤ M (x₂ * y₁) (y₁ * y₂) := hM.mono_left (mul_nonneg hx₁ hy₂) hle (mul_nonneg hy₁ hy₂)
        _ = M (y₁ * x₂) (y₁ * y₂) := by rw [mul_comm x₂ y₁]
        _ = y₁ * M x₂ y₂ := hM.homogeneous hy₁ hx₂ hy₂
    exact ⟨by nlinarith [mul_le_mul_of_nonneg_right hlo hy₂],
      by nlinarith [mul_le_mul_of_nonneg_right hhi hx₂]⟩
  · rw [min_eq_right hle, max_eq_left hle, le_div_iff₀ hM2, div_le_iff₀ hM2]
    have hlo : y₁ * M x₂ y₂ ≤ M x₁ y₁ * y₂ := by
      calc y₁ * M x₂ y₂ = M (y₁ * x₂) (y₁ * y₂) := (hM.homogeneous hy₁ hx₂ hy₂).symm
        _ = M (x₂ * y₁) (y₁ * y₂) := by rw [mul_comm y₁ x₂]
        _ ≤ M (x₁ * y₂) (y₁ * y₂) := hM.mono_left (mul_nonneg hx₂ hy₁) hle (mul_nonneg hy₁ hy₂)
        _ = M (y₂ * x₁) (y₂ * y₁) := by rw [mul_comm x₁ y₂, mul_comm y₁ y₂]
        _ = y₂ * M x₁ y₁ := hM.homogeneous hy₂ hx₁ hy₁
        _ = M x₁ y₁ * y₂ := mul_comm _ _
    have hhi : x₂ * M x₁ y₁ ≤ x₁ * M x₂ y₂ := by
      calc x₂ * M x₁ y₁ = M (x₂ * x₁) (x₂ * y₁) := (hM.homogeneous hx₂ hx₁ hy₁).symm
        _ = M (x₁ * x₂) (x₂ * y₁) := by rw [mul_comm x₂ x₁]
        _ ≤ M (x₁ * x₂) (x₁ * y₂) := hM.mono_right (mul_nonneg hx₁ hx₂) (mul_nonneg hx₂ hy₁) hle
        _ = x₁ * M x₂ y₂ := hM.homogeneous hx₁ hx₂ hy₂
    exact ⟨by nlinarith [mul_le_mul_of_nonneg_right hlo hx₂],
      by nlinarith [mul_le_mul_of_nonneg_right hhi hy₂]⟩

private lemma two_point_cde_sq {M : ℝ → ℝ → ℝ} (hM : IsAbstractMean M)
    {x₁ x₂ y₁ y₂ : ℝ} (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) (hy₁ : 0 ≤ y₁) (hy₂ : 0 ≤ y₂) :
    M x₁ y₁ ^ 2 * complementaryMean M x₂ y₂ ^ 2 +
      M x₂ y₂ ^ 2 * complementaryMean M x₁ y₁ ^ 2 ≤
      x₁ ^ 2 * y₂ ^ 2 + x₂ ^ 2 * y₁ ^ 2 := by
  set a := M x₁ y₁ * complementaryMean M x₂ y₂
  set b := M x₂ y₂ * complementaryMean M x₁ y₁
  set c := x₁ * y₂
  set d := x₂ * y₁
  have ha_nn : 0 ≤ a := mul_nonneg (hM.nonneg hx₁ hy₁) (hM.complementaryMean_nonneg hx₂ hy₂)
  have hb_nn : 0 ≤ b := mul_nonneg (hM.nonneg hx₂ hy₂) (hM.complementaryMean_nonneg hx₁ hy₁)
  have hc_nn : 0 ≤ c := mul_nonneg hx₁ hy₂
  have hd_nn : 0 ≤ d := mul_nonneg hx₂ hy₁
  have hab : a * b = c * d := by
    calc a * b = (M x₁ y₁ * complementaryMean M x₁ y₁) *
          (M x₂ y₂ * complementaryMean M x₂ y₂) := by ring
      _ = (x₁ * y₁) * (x₂ * y₂) := by
          rw [hM.mul_complementaryMean hx₁ hy₁, hM.mul_complementaryMean hx₂ hy₂]
      _ = c * d := by ring
  suffices h : a ^ 2 + b ^ 2 ≤ c ^ 2 + d ^ 2 by
    have h1 : a ^ 2 = M x₁ y₁ ^ 2 * complementaryMean M x₂ y₂ ^ 2 := mul_pow _ _ 2
    have h2 : b ^ 2 = M x₂ y₂ ^ 2 * complementaryMean M x₁ y₁ ^ 2 := mul_pow _ _ 2
    have h3 : c ^ 2 = x₁ ^ 2 * y₂ ^ 2 := mul_pow _ _ 2
    have h4 : d ^ 2 = x₂ ^ 2 * y₁ ^ 2 := mul_pow _ _ 2
    linarith
  rcases eq_or_lt_of_le ha_nn with ha0 | ha_pos
  · rw [← ha0, zero_pow two_ne_zero, zero_add]
    rcases eq_or_lt_of_le (hM.nonneg hx₁ hy₁) with hM10 | hM1_pos
    · have hb0 : b = 0 := by simp [b, complementaryMean_def, ← hM10]
      rw [hb0, zero_pow two_ne_zero]; positivity
    · have hb_le : b ≤ max d c := (mean_mul_complementary_between hM hx₂ hx₁ hy₂ hy₁ hM1_pos).2
      have hmax_sq : (max d c) ^ 2 ≤ c ^ 2 + d ^ 2 := by
        rcases le_total d c with h | h
        · rw [max_eq_right h]; nlinarith
        · rw [max_eq_left h]; nlinarith
      exact le_trans (pow_le_pow_left₀ hb_nn hb_le 2) hmax_sq
  · have hM2_pos : 0 < M x₂ y₂ := by
      rcases eq_or_lt_of_le (hM.nonneg hx₂ hy₂) with h0 | hpos
      · exfalso
        have ha0 : a = 0 := by simp [a, complementaryMean_def, ← h0]
        linarith
      · exact hpos
    have ⟨hlo, hhi⟩ := mean_mul_complementary_between hM hx₁ hx₂ hy₁ hy₂ hM2_pos
    have hprod_nn : 0 ≤ (c ^ 2 - a ^ 2) * (a ^ 2 - d ^ 2) := by
      rcases le_total c d with hcd | hdc
      · rw [min_eq_left hcd] at hlo; rw [max_eq_right hcd] at hhi
        nlinarith [pow_le_pow_left₀ hc_nn hlo 2, pow_le_pow_left₀ ha_nn hhi 2]
      · rw [min_eq_right hdc] at hlo; rw [max_eq_left hdc] at hhi
        nlinarith [pow_le_pow_left₀ hd_nn hlo 2, pow_le_pow_left₀ ha_nn hhi 2]
    have hab2 : a ^ 2 * b ^ 2 = c ^ 2 * d ^ 2 := by
      have := congrArg (· ^ 2) hab; nlinarith
    have hid : a ^ 2 * ((c ^ 2 + d ^ 2) - (a ^ 2 + b ^ 2)) =
        (c ^ 2 - a ^ 2) * (a ^ 2 - d ^ 2) := by nlinarith
    nlinarith [sq_pos_of_pos ha_pos]

private lemma complementaryMean_le_max {M : ℝ → ℝ → ℝ} (hM : IsAbstractMean M)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    complementaryMean M x y ≤ max x y := by
  rw [complementaryMean_def]
  rcases eq_or_lt_of_le (hM.nonneg hx hy) with h0 | hpos
  · rw [← h0, div_zero]; exact le_trans hx (le_max_left x y)
  · rw [div_le_iff₀ hpos]
    have hmin := (hM.internality hx hy).1
    rcases le_total x y with hxy | hyx
    · rw [min_eq_left hxy] at hmin; rw [max_eq_right hxy]
      calc x * y = y * x := mul_comm _ _
        _ ≤ y * M x y := mul_le_mul_of_nonneg_left hmin hy
    · rw [min_eq_right hyx] at hmin; rw [max_eq_left hyx]
      exact mul_le_mul_of_nonneg_left hmin hx

private lemma finite_weighted_cde {M : ℝ → ℝ → ℝ} (hM : IsAbstractMean M)
    (s : Finset ℕ) {w x y : ℕ → ℝ}
    (hw : ∀ k ∈ s, 0 ≤ w k) (hx : ∀ k ∈ s, 0 ≤ x k) (hy : ∀ k ∈ s, 0 ≤ y k) :
    (∑ k ∈ s, w k * (x k * y k)) ^ 2 ≤
      (∑ k ∈ s, w k * M (x k) (y k) ^ 2) *
        (∑ k ∈ s, w k * complementaryMean M (x k) (y k) ^ 2) ∧
    (∑ k ∈ s, w k * M (x k) (y k) ^ 2) *
      (∑ k ∈ s, w k * complementaryMean M (x k) (y k) ^ 2) ≤
      (∑ k ∈ s, w k * x k ^ 2) * (∑ k ∈ s, w k * y k ^ 2) := by
  constructor
  · have hcs := Finset.sum_mul_sq_le_sq_mul_sq s
      (fun k ↦ Real.sqrt (w k) * M (x k) (y k))
      (fun k ↦ Real.sqrt (w k) * complementaryMean M (x k) (y k))
    have hlhs : ∑ k ∈ s,
        (Real.sqrt (w k) * M (x k) (y k)) *
          (Real.sqrt (w k) * complementaryMean M (x k) (y k)) =
        ∑ k ∈ s, w k * (x k * y k) :=
      Finset.sum_congr rfl fun k hk ↦ by
        calc (Real.sqrt (w k) * M (x k) (y k)) *
              (Real.sqrt (w k) * complementaryMean M (x k) (y k))
            = (Real.sqrt (w k) * Real.sqrt (w k)) *
                (M (x k) (y k) * complementaryMean M (x k) (y k)) := by ring
          _ = w k * (x k * y k) := by
              rw [Real.mul_self_sqrt (hw k hk), hM.mul_complementaryMean (hx k hk) (hy k hk)]
    have hr1 : ∑ k ∈ s, (Real.sqrt (w k) * M (x k) (y k)) ^ 2 =
        ∑ k ∈ s, w k * M (x k) (y k) ^ 2 :=
      Finset.sum_congr rfl fun k hk ↦ by rw [mul_pow, Real.sq_sqrt (hw k hk)]
    have hr2 : ∑ k ∈ s, (Real.sqrt (w k) * complementaryMean M (x k) (y k)) ^ 2 =
        ∑ k ∈ s, w k * complementaryMean M (x k) (y k) ^ 2 :=
      Finset.sum_congr rfl fun k hk ↦ by rw [mul_pow, Real.sq_sqrt (hw k hk)]
    rwa [hlhs, hr1, hr2] at hcs
  · have hexp : ∀ a b : ℕ → ℝ,
        (∑ i ∈ s, w i * a i) * (∑ j ∈ s, w j * b j) =
          ∑ i ∈ s, ∑ j ∈ s, (w i * w j) * (a i * b j) := fun a b ↦ by
      rw [Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hsym : ∀ a b : ℕ → ℝ,
        2 * ∑ i ∈ s, ∑ j ∈ s, (w i * w j) * (a i * b j) =
          ∑ i ∈ s, ∑ j ∈ s, (w i * w j) * (a i * b j + a j * b i) := fun a b ↦ by
      have hswap : ∑ i ∈ s, ∑ j ∈ s, (w i * w j) * (a j * b i) =
          ∑ i ∈ s, ∑ j ∈ s, (w i * w j) * (a i * b j) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      have hadd : ∑ i ∈ s, ∑ j ∈ s, (w i * w j) * (a i * b j + a j * b i) =
          (∑ i ∈ s, ∑ j ∈ s, (w i * w j) * (a i * b j)) +
          (∑ i ∈ s, ∑ j ∈ s, (w i * w j) * (a j * b i)) := by
        simp_rw [mul_add, Finset.sum_add_distrib]
      linarith
    rw [hexp (fun k ↦ M (x k) (y k) ^ 2) (fun k ↦ complementaryMean M (x k) (y k) ^ 2),
      hexp (fun k ↦ x k ^ 2) (fun k ↦ y k ^ 2)]
    have hL := hsym (fun k ↦ M (x k) (y k) ^ 2) (fun k ↦ complementaryMean M (x k) (y k) ^ 2)
    have hR := hsym (fun k ↦ x k ^ 2) (fun k ↦ y k ^ 2)
    have hle2 : ∑ i ∈ s, ∑ j ∈ s, (w i * w j) *
          (M (x i) (y i) ^ 2 * complementaryMean M (x j) (y j) ^ 2 +
            M (x j) (y j) ^ 2 * complementaryMean M (x i) (y i) ^ 2) ≤
        ∑ i ∈ s, ∑ j ∈ s, (w i * w j) * (x i ^ 2 * y j ^ 2 + x j ^ 2 * y i ^ 2) :=
      Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦
        mul_le_mul_of_nonneg_left
          (two_point_cde_sq hM (hx i hi) (hx j hj) (hy i hi) (hy j hj))
          (mul_nonneg (hw i hi) (hw j hj))
    linarith

/-- Counterexample showing that the outer squares on the right-hand side of the source's Jackson
$q$-integral display fail: at $q = 1/2$, $f = g \equiv 1/2$, and $M = A$, the middle product
equals $1/16$, whereas the source's squared right-hand side equals $1/256 < 1/16$. -/
theorem jackson_cde_spurious_squares_counterexample :
    let q : ℝ := 1 / 2
    let f : ℝ → ℝ := fun _ ↦ 1 / 2
    let g : ℝ → ℝ := fun _ ↦ 1 / 2
    QCalculus.jacksonIntegral q (fun t ↦ (arithMean (f t) (g t)) ^ 2) 1 *
      QCalculus.jacksonIntegral q (fun t ↦ (complementaryMean arithMean (f t) (g t)) ^ 2) 1 =
      1 / 16 ∧
    (QCalculus.jacksonIntegral q (fun t ↦ f t ^ 2) 1) ^ 2 *
      (QCalculus.jacksonIntegral q (fun t ↦ g t ^ 2) 1) ^ 2 = 1 / 256 ∧
    (QCalculus.jacksonIntegral q (fun t ↦ f t ^ 2) 1) ^ 2 *
      (QCalculus.jacksonIntegral q (fun t ↦ g t ^ 2) 1) ^ 2 <
      QCalculus.jacksonIntegral q (fun t ↦ (arithMean (f t) (g t)) ^ 2) 1 *
        QCalculus.jacksonIntegral q
          (fun t ↦ (complementaryMean arithMean (f t) (g t)) ^ 2) 1 := by
  have hconst : ∀ c : ℝ, QCalculus.jacksonIntegral (1 / 2 : ℝ) (fun _ ↦ c) 1 = c := by
    intro c
    rw [QCalculus.jacksonIntegral_def, mul_one, tsum_mul_right,
      tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    ring
  have hA : arithMean (1 / 2 : ℝ) (1 / 2) = 1 / 2 := by rw [arithMean_def]; norm_num
  have hC : complementaryMean arithMean (1 / 2 : ℝ) (1 / 2) = 1 / 2 := by
    rw [complementaryMean_def, hA]; norm_num
  dsimp only
  simp only [hA, hC, hconst]
  norm_num

/-- Repaired Jackson $q$-integral Cauchy–Bunyakovskii refinement: for $0 \le q < 1$, an abstract
mean $M$, and functions $f, g : \mathbb{R} \to \mathbb{R}$ nonnegative and square-summable along
the geometric lattice $\{q^k\}_{k \ge 0}$,
$$\left(\int_0^1 f(t) g(t)\,d_q t\right)^2
  \le \left(\int_0^1 M(f(t), g(t))^2\,d_q t\right)
      \left(\int_0^1 M^*(f(t), g(t))^2\,d_q t\right)
  \le \left(\int_0^1 f(t)^2\,d_q t\right)\left(\int_0^1 g(t)^2\,d_q t\right).$$ -/
theorem jacksonIntegral_cde {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    {M : ℝ → ℝ → ℝ} (hM : IsAbstractMean M) {f g : ℝ → ℝ}
    (hf_nn : ∀ k : ℕ, 0 ≤ f (q ^ k)) (hg_nn : ∀ k : ℕ, 0 ≤ g (q ^ k))
    (hf_sum : Summable (fun k : ℕ ↦ q ^ k * f (q ^ k) ^ 2))
    (hg_sum : Summable (fun k : ℕ ↦ q ^ k * g (q ^ k) ^ 2)) :
    (QCalculus.jacksonIntegral q (fun t ↦ f t * g t) 1) ^ 2 ≤
      QCalculus.jacksonIntegral q (fun t ↦ M (f t) (g t) ^ 2) 1 *
      QCalculus.jacksonIntegral q (fun t ↦ complementaryMean M (f t) (g t) ^ 2) 1 ∧
    QCalculus.jacksonIntegral q (fun t ↦ M (f t) (g t) ^ 2) 1 *
      QCalculus.jacksonIntegral q (fun t ↦ complementaryMean M (f t) (g t) ^ 2) 1 ≤
      QCalculus.jacksonIntegral q (fun t ↦ f t ^ 2) 1 *
      QCalculus.jacksonIntegral q (fun t ↦ g t ^ 2) 1 := by
  let w : ℕ → ℝ := fun k ↦ q ^ k
  let x : ℕ → ℝ := fun k ↦ f (q ^ k)
  let y : ℕ → ℝ := fun k ↦ g (q ^ k)
  have hw_nn : ∀ k, 0 ≤ w k := fun k ↦ pow_nonneg hq0 k
  have hfg_sum : Summable (fun k : ℕ ↦ w k * (x k * y k)) := by
    refine Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (hw_nn k) (mul_nonneg (hf_nn k) (hg_nn k)))
      (fun k ↦ ?_) (hf_sum.add hg_sum)
    have hmul := mul_le_mul_of_nonneg_left
      (show x k * y k ≤ x k ^ 2 + y k ^ 2 by nlinarith [sq_nonneg (x k - y k)]) (hw_nn k)
    linarith
  have hM_sum : Summable (fun k : ℕ ↦ w k * M (x k) (y k) ^ 2) := by
    refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (hw_nn k) (sq_nonneg _))
      (fun k ↦ ?_) (hf_sum.add hg_sum)
    have hsq := pow_le_pow_left₀ (hM.nonneg (hf_nn k) (hg_nn k))
      (hM.internality (hf_nn k) (hg_nn k)).2 2
    have hle2 : M (x k) (y k) ^ 2 ≤ x k ^ 2 + y k ^ 2 := by
      rcases le_total (x k) (y k) with h | h
      · rw [max_eq_right h] at hsq; nlinarith
      · rw [max_eq_left h] at hsq; nlinarith
    have hmul := mul_le_mul_of_nonneg_left hle2 (hw_nn k)
    linarith
  have hC_sum : Summable (fun k : ℕ ↦ w k * complementaryMean M (x k) (y k) ^ 2) := by
    refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (hw_nn k) (sq_nonneg _))
      (fun k ↦ ?_) (hf_sum.add hg_sum)
    have hsq := pow_le_pow_left₀ (hM.complementaryMean_nonneg (hf_nn k) (hg_nn k))
      (complementaryMean_le_max hM (hf_nn k) (hg_nn k)) 2
    have hle2 : complementaryMean M (x k) (y k) ^ 2 ≤ x k ^ 2 + y k ^ 2 := by
      rcases le_total (x k) (y k) with h | h
      · rw [max_eq_right h] at hsq; nlinarith
      · rw [max_eq_left h] at hsq; nlinarith
    have hmul := mul_le_mul_of_nonneg_left hle2 (hw_nn k)
    linarith
  have htsum_lo : (∑' k, w k * (x k * y k)) ^ 2 ≤
      (∑' k, w k * M (x k) (y k) ^ 2) * (∑' k, w k * complementaryMean M (x k) (y k) ^ 2) :=
    le_of_tendsto_of_tendsto (hfg_sum.hasSum.tendsto_sum_nat.pow 2)
      (hM_sum.hasSum.tendsto_sum_nat.mul hC_sum.hasSum.tendsto_sum_nat)
      (Eventually.of_forall fun N ↦
        (finite_weighted_cde hM (Finset.range N) (fun k _ ↦ hw_nn k) (fun k _ ↦ hf_nn k)
          (fun k _ ↦ hg_nn k)).1)
  have htsum_hi : (∑' k, w k * M (x k) (y k) ^ 2) *
        (∑' k, w k * complementaryMean M (x k) (y k) ^ 2) ≤
      (∑' k, w k * x k ^ 2) * (∑' k, w k * y k ^ 2) :=
    le_of_tendsto_of_tendsto (hM_sum.hasSum.tendsto_sum_nat.mul hC_sum.hasSum.tendsto_sum_nat)
      (hf_sum.hasSum.tendsto_sum_nat.mul hg_sum.hasSum.tendsto_sum_nat)
      (Eventually.of_forall fun N ↦
        (finite_weighted_cde hM (Finset.range N) (fun k _ ↦ hw_nn k) (fun k _ ↦ hf_nn k)
          (fun k _ ↦ hg_nn k)).2)
  have h1q : 0 ≤ (1 - q) ^ 2 := (sq_pos_of_pos (sub_pos.mpr hq1)).le
  simp only [QCalculus.jacksonIntegral_def, mul_one, one_mul]
  constructor
  · have h := mul_le_mul_of_nonneg_left htsum_lo h1q
    have hL : ((1 - q) * ∑' k, w k * (x k * y k)) ^ 2 =
        (1 - q) ^ 2 * (∑' k, w k * (x k * y k)) ^ 2 := mul_pow _ _ 2
    have hM' : ((1 - q) * ∑' k, w k * M (x k) (y k) ^ 2) *
          ((1 - q) * ∑' k, w k * complementaryMean M (x k) (y k) ^ 2) =
        (1 - q) ^ 2 * ((∑' k, w k * M (x k) (y k) ^ 2) *
          (∑' k, w k * complementaryMean M (x k) (y k) ^ 2)) := by ring
    dsimp only [w, x, y] at hL hM' h
    linarith
  · have h := mul_le_mul_of_nonneg_left htsum_hi h1q
    have hM' : ((1 - q) * ∑' k, w k * M (x k) (y k) ^ 2) *
          ((1 - q) * ∑' k, w k * complementaryMean M (x k) (y k) ^ 2) =
        (1 - q) ^ 2 * ((∑' k, w k * M (x k) (y k) ^ 2) *
          (∑' k, w k * complementaryMean M (x k) (y k) ^ 2)) := by ring
    have hR : ((1 - q) * ∑' k, w k * x k ^ 2) * ((1 - q) * ∑' k, w k * y k ^ 2) =
        (1 - q) ^ 2 * ((∑' k, w k * x k ^ 2) * (∑' k, w k * y k ^ 2)) := by ring
    dsimp only [w, x, y] at hM' hR h
    linarith

/-- Specialization of `jacksonIntegral_cde` to continuous nonnegative functions on $[0, 1]$,
where geometric summability holds automatically for all $0 \le q < 1$. -/
theorem jacksonIntegral_cde_of_continuousOn {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    {M : ℝ → ℝ → ℝ} (hM : IsAbstractMean M) {f g : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc 0 1)) (hg_cont : ContinuousOn g (Icc 0 1))
    (hf_nn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ f t) (hg_nn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ g t) :
    (QCalculus.jacksonIntegral q (fun t ↦ f t * g t) 1) ^ 2 ≤
      QCalculus.jacksonIntegral q (fun t ↦ M (f t) (g t) ^ 2) 1 *
      QCalculus.jacksonIntegral q (fun t ↦ complementaryMean M (f t) (g t) ^ 2) 1 ∧
    QCalculus.jacksonIntegral q (fun t ↦ M (f t) (g t) ^ 2) 1 *
      QCalculus.jacksonIntegral q (fun t ↦ complementaryMean M (f t) (g t) ^ 2) 1 ≤
      QCalculus.jacksonIntegral q (fun t ↦ f t ^ 2) 1 *
      QCalculus.jacksonIntegral q (fun t ↦ g t ^ 2) 1 := by
  have hqk : ∀ k : ℕ, q ^ k ∈ Icc (0 : ℝ) 1 := fun k ↦
    ⟨pow_nonneg hq0 k, pow_le_one₀ hq0 hq1.le⟩
  have hsum_of_cont : ∀ h : ℝ → ℝ, ContinuousOn h (Icc 0 1) →
      Summable (fun k : ℕ ↦ q ^ k * h (q ^ k) ^ 2) := fun h hcont ↦ by
    obtain ⟨C, hC⟩ := (isCompact_Icc.image_of_continuousOn (hcont.pow 2)).bddAbove
    refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (pow_nonneg hq0 k) (sq_nonneg _))
      (fun k ↦ ?_) ((summable_geometric_of_lt_one hq0 hq1).mul_right (max C 0))
    have hk_le : h (q ^ k) ^ 2 ≤ max C 0 :=
      le_trans (hC ⟨q ^ k, hqk k, rfl⟩) (le_max_left C 0)
    exact mul_le_mul_of_nonneg_left hk_le (pow_nonneg hq0 k)
  exact jacksonIntegral_cde hq0 hq1 hM (fun k ↦ hf_nn _ (hqk k)) (fun k ↦ hg_nn _ (hqk k))
    (hsum_of_cont f hf_cont) (hsum_of_cont g hg_cont)

end JacksonQIntegral

/-! ### 5. Section 5.6 — Sign-Indefinite $(+, +, -, -)$ Pontryagin–Lorentz Lagrange Identity -/

section PontryaginLagrange

/-- Canonical symmetric bilinear form of signature `(+, +, -, -)` on `Fin 4 → R`, given by
`pontryaginBilinForm R x y = x 0 * y 0 + x 1 * y 1 - x 2 * y 2 - x 3 * y 3`. -/
def pontryaginBilinForm (R : Type*) [CommRing R] : LinearMap.BilinForm R (Fin 4 → R) :=
  LinearMap.mk₂ R (fun x y ↦ x 0 * y 0 + x 1 * y 1 - x 2 * y 2 - x 3 * y 3)
    (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
    (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
    (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)

theorem pontryaginBilinForm_def (R : Type*) [CommRing R] (x y : Fin 4 → R) :
    pontryaginBilinForm R x y = x 0 * y 0 + x 1 * y 1 - x 2 * y 2 - x 3 * y 3 := by rfl

@[simp] theorem pontryaginBilinForm_apply (R : Type*) [CommRing R] (x y : Fin 4 → R) :
    pontryaginBilinForm R x y = x 0 * y 0 + x 1 * y 1 - x 2 * y 2 - x 3 * y 3 := by rfl

/-- The `(+, +, -, -)` Pontryagin bilinear form is symmetric over any commutative ring `R`. -/
theorem isSymm_pontryaginBilinForm (R : Type*) [CommRing R] :
    (pontryaginBilinForm R).IsSymm :=
  ⟨fun _ _ ↦ by simp only [pontryaginBilinForm_apply]; ring⟩

/-- The sign-indefinite $(+, +, -, -)$ Pontryagin–Lorentz Cauchy–Aczél defect form on
$R^4 \times R^4$:
$$\Phi(x, y) = (x_1 y_1 + x_2 y_2 - x_3 y_3 - x_4 y_4)^2
  - (x_1^2 + x_2^2 - x_3^2 - x_4^2)(y_1^2 + y_2^2 - y_3^2 - y_4^2).$$ -/
def pontryaginForm {R : Type*} [CommRing R] (x y : Fin 4 → R) : R :=
  (x 0 * y 0 + x 1 * y 1 - x 2 * y 2 - x 3 * y 3) ^ 2 -
    (x 0 ^ 2 + x 1 ^ 2 - x 2 ^ 2 - x 3 ^ 2) * (y 0 ^ 2 + y 1 ^ 2 - y 2 ^ 2 - y 3 ^ 2)

theorem pontryaginForm_def {R : Type*} [CommRing R] :
    (pontryaginForm (R := R)) = fun x y ↦
      (x 0 * y 0 + x 1 * y 1 - x 2 * y 2 - x 3 * y 3) ^ 2 -
        (x 0 ^ 2 + x 1 ^ 2 - x 2 ^ 2 - x 3 ^ 2) * (y 0 ^ 2 + y 1 ^ 2 - y 2 ^ 2 - y 3 ^ 2) := by
  rfl

@[simp] theorem pontryaginForm_apply {R : Type*} [CommRing R] (x y : Fin 4 → R) :
    pontryaginForm x y =
      (x 0 * y 0 + x 1 * y 1 - x 2 * y 2 - x 3 * y 3) ^ 2 -
        (x 0 ^ 2 + x 1 ^ 2 - x 2 ^ 2 - x 3 ^ 2) * (y 0 ^ 2 + y 1 ^ 2 - y 2 ^ 2 - y 3 ^ 2) := by
  rfl

/-- Expression of `pontryaginForm` as the Cauchy–Aczél defect of `pontryaginBilinForm`. -/
theorem pontryaginForm_eq_bilinForm {R : Type*} [CommRing R] (x y : Fin 4 → R) :
    pontryaginForm x y =
      (pontryaginBilinForm R x y) ^ 2 -
        pontryaginBilinForm R x x * pontryaginBilinForm R y y := by
  simp only [pontryaginForm_apply, pontryaginBilinForm_apply]; ring

/-- Expanded intermediate polynomial form of the $(+, +, -, -)$ Pontryagin–Lorentz defect over any
commutative ring. -/
theorem pontryagin_expanded_identity {R : Type*} [CommRing R]
    (x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄ : R) :
    (x₁ * y₁ + x₂ * y₂ - x₃ * y₃ - x₄ * y₄) ^ 2 -
      (x₁ ^ 2 + x₂ ^ 2 - x₃ ^ 2 - x₄ ^ 2) * (y₁ ^ 2 + y₂ ^ 2 - y₃ ^ 2 - y₄ ^ 2) =
      y₂ ^ 2 * x₄ ^ 2 + y₁ ^ 2 * x₃ ^ 2 + x₂ ^ 2 * y₃ ^ 2 + x₁ ^ 2 * y₃ ^ 2 +
      y₁ ^ 2 * x₄ ^ 2 + x₁ ^ 2 * y₄ ^ 2 + y₄ ^ 2 * x₂ ^ 2 + y₂ ^ 2 * x₃ ^ 2 -
      y₄ ^ 2 * x₃ ^ 2 - y₃ ^ 2 * x₄ ^ 2 - x₁ ^ 2 * y₂ ^ 2 - y₁ ^ 2 * x₂ ^ 2 +
      2 * y₄ * x₃ * y₃ * x₄ + 2 * x₁ * y₁ * x₂ * y₂ -
      2 * x₁ * y₁ * x₃ * y₃ - 2 * x₂ * y₂ * x₃ * y₃ -
      2 * x₁ * y₄ * y₁ * x₄ - 2 * y₄ * x₂ * y₂ * x₄ := by
  ring

/-- Lagrange signed-squares identity for the $(+, +, -, -)$ Pontryagin–Lorentz defect over any
commutative ring (covering both $\mathbb{R}$ and $\mathbb{C}$ simultaneously). -/
theorem pontryagin_lagrange_identity {R : Type*} [CommRing R]
    (x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄ : R) :
    (x₁ * y₁ + x₂ * y₂ - x₃ * y₃ - x₄ * y₄) ^ 2 -
      (x₁ ^ 2 + x₂ ^ 2 - x₃ ^ 2 - x₄ ^ 2) * (y₁ ^ 2 + y₂ ^ 2 - y₃ ^ 2 - y₄ ^ 2) =
      (y₃ * x₁ - x₃ * y₁) ^ 2 + (x₄ * y₁ - x₁ * y₄) ^ 2 +
      (y₃ * x₂ - y₂ * x₃) ^ 2 + (y₂ * x₄ - y₄ * x₂) ^ 2 -
      (y₂ * x₁ - y₁ * x₂) ^ 2 - (y₃ * x₄ - x₃ * y₄) ^ 2 := by
  ring

/-- The $(+, +, -, -)$ Pontryagin–Lorentz form on $\mathbb{R}^4 \times \mathbb{R}^4$ is genuinely
sign-indefinite: it attains strictly positive, strictly negative, and zero values on nonzero pairs
of vectors. -/
theorem pontryagin_form_indefinite :
    (∃ x y : Fin 4 → ℝ, x ≠ 0 ∧ y ≠ 0 ∧ 0 < pontryaginForm x y) ∧
    (∃ x y : Fin 4 → ℝ, x ≠ 0 ∧ y ≠ 0 ∧ pontryaginForm x y < 0) ∧
    (∃ x y : Fin 4 → ℝ, x ≠ 0 ∧ y ≠ 0 ∧ pontryaginForm x y = 0) := by
  refine ⟨⟨![1, 0, 0, 0], ![0, 0, 1, 0], ?_, ?_, ?_⟩,
    ⟨![1, 0, 0, 0], ![0, 1, 0, 0], ?_, ?_, ?_⟩,
    ⟨![1, 0, 1, 0], ![0, 1, 0, 1], ?_, ?_, ?_⟩⟩
  · intro h; have := congrFun h 0; norm_num at this
  · intro h; have := congrFun h 2; norm_num at this
  · simp [pontryaginForm_apply]
  · intro h; have := congrFun h 0; norm_num at this
  · intro h; have := congrFun h 1; norm_num at this
  · simp [pontryaginForm_apply]
  · intro h; have := congrFun h 0; norm_num at this
  · intro h; have := congrFun h 1; norm_num at this
  · simp [pontryaginForm_apply]

end PontryaginLagrange

end Papers.arxiv_2203_14344

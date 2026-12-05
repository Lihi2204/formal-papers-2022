module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jian-Feng Cai, Jae Kyu Choi, Jianbin Yang,
   "Approximation Theory of Wavelet Frame Based Image Restoration", arXiv:2208.10416,
   https://arxiv.org/abs/2208.10416, DOI: https://doi.org/10.1016/j.acha.2024.101712. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2208_10416.Defs
public import Papers.arxiv_2208_10416.WaveletTransform
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Nat.Choose.Sum

/-!
# Tensor-Product B-Spline Wavelet Frame Masks and Total Variation Bound

Order-$r$ univariate and tensor-product 2D B-spline wavelet frame masks, trigonometric Fourier
series representations, verification of the Unitary Extension Principle (UEP) and multi-level
perfect reconstruction, explicit $r = 2$ piecewise linear B-spline filters, filter $\ell_1$-norm
bounds, the low-pass difference factorization identity, and discrete total variation domination
by the wavelet frame $\ell_1$-norm (`Lemma 1`) for Jian-Feng Cai, Jae Kyu Choi, and Jianbin Yang,
*Approximation Theory of Wavelet Frame Based Image Restoration* (`arXiv:2208.10416`), proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2208_10416.avgFilter1D`, `Papers.arxiv_2208_10416.diffFilter1D`,
  `Papers.arxiv_2208_10416.iterConv1D`: univariate first-order averaging filter $\mathbf{p}$,
  first-order difference filter $\mathbf{q}$, and iterated discrete convolution powers.
* `Papers.arxiv_2208_10416.diffFilter2D_e1`, `Papers.arxiv_2208_10416.diffFilter2D_e2`:
  two-dimensional coordinate difference filters $\mathbf{q}_{\mathbf{e}_1}$ and
  $\mathbf{q}_{\mathbf{e}_2}$.
* `Papers.arxiv_2208_10416.bsplineMask1D`, `Papers.arxiv_2208_10416.bsplineMask2D`,
  `Papers.arxiv_2208_10416.bsplineMask1D_isUEP1D`,
  `Papers.arxiv_2208_10416.bsplineMask2D_isUEP2D`,
  `Papers.arxiv_2208_10416.bsplineMask2D_perfect_recon`,
  `Papers.arxiv_2208_10416.piecewiseLinearBSplineMasks_eq`: order-$r$ B-spline framelet masks,
  UEP verification, perfect reconstruction, and explicit $r = 2$ mask values.
* `Papers.arxiv_2208_10416.filter2DL1Norm_bsplineMask2D_zero`,
  `Papers.arxiv_2208_10416.filter2DL1Norm_bsplineMask2D_le`,
  `Papers.arxiv_2208_10416.conv1D_bsplineMask1D_zero_diffFilter1D`: filter $\ell_1$-norm bounds
  and low-pass difference identity $\mathbf{a}_0 \ast \mathbf{q} = r^{-1/2} \mathbf{p} \ast
  \mathbf{a}_1$.
* `Papers.arxiv_2208_10416.bsplineTVConst`,
  `Papers.arxiv_2208_10416.discreteTV_le_sum_pconv_diff`,
  `Papers.arxiv_2208_10416.lemma1_discreteTV_le_waveletL1Norm`: discrete total variation bound
  $\|\nabla \mathbf{u}\|_1 \le C_{\mathbf{W}} \|\mathbf{W}\mathbf{u}\|_1$ (`Lemma 1`).

## Source correspondence

* `FrameApproximation_ArXiv.tex` (`arXiv:2208.10416`):
  - Piecewise linear B-spline filters (Section 2.1, eq. (2.6), lines 678–688).
  - Discrete gradient `\label{DiscreteGradient}`, discrete total variation `\label{DiscreteTV}`,
    and `Lemma 1` `\label{Lemma1}`, `\label{Lemma1Result}` (Section 2.2, lines 822–837).
  - Proof of `Lemma 1` `\label{ProofLemma1}`,
    `\label{1DFilterExplicitHigh}` (Section 3.2, lines 1249–1340).

## Formalization Notes

None.
-/

public section

open Finset

namespace Papers.arxiv_2208_10416

/-! ### 1. Univariate Elementary Filters, Shift, and Iterated Convolution -/

/-- One-dimensional first-order averaging filter $\mathbf{p} = [1, 1]$ supported at $\{0, 1\}$. -/
noncomputable def avgFilter1D : Filter1D :=
  Finsupp.single 0 1 + Finsupp.single 1 1

theorem avgFilter1D_def : avgFilter1D = Finsupp.single 0 1 + Finsupp.single 1 1 := by
  rw [avgFilter1D]

@[simp, grind =]
theorem avgFilter1D_apply (k : ℤ) :
    avgFilter1D k = if k = 0 ∨ k = 1 then 1 else 0 := by
  rw [avgFilter1D_def, Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply]
  by_cases h0 : k = 0
  · subst h0; simp
  · by_cases h1 : k = 1
    · subst h1; simp
    · simp [h0, h1, eq_comm]

/-- One-dimensional first-order difference filter $\mathbf{q} = [1, -1]$ supported at
$\{0, 1\}$. -/
noncomputable def diffFilter1D : Filter1D :=
  Finsupp.single 0 1 - Finsupp.single 1 1

theorem diffFilter1D_def : diffFilter1D = Finsupp.single 0 1 - Finsupp.single 1 1 := by
  rw [diffFilter1D]

@[simp, grind =]
theorem diffFilter1D_apply (k : ℤ) :
    diffFilter1D k = if k = 0 then 1 else if k = 1 then -1 else 0 := by
  rw [diffFilter1D_def, Finsupp.sub_apply, Finsupp.single_apply, Finsupp.single_apply]
  by_cases h0 : k = 0
  · subst h0; simp
  · by_cases h1 : k = 1
    · subst h1; simp
    · simp [h0, h1, eq_comm]

private noncomputable def shift1D (s : ℤ) (a : Filter1D) : Filter1D :=
  a.mapDomain fun n ↦ n - s

private lemma shift1D_apply (s : ℤ) (a : Filter1D) (k : ℤ) :
    shift1D s a k = a (k + s) := by
  have hinj : Function.Injective (fun n : ℤ ↦ n - s) := fun _ _ h ↦ sub_left_inj.mp h
  simpa [shift1D] using Finsupp.mapDomain_apply_of_injective hinj a (k + s)

private lemma fourierSeries1D_shift1D (s : ℤ) (a : Filter1D) (ξ : ℝ) :
    fourierSeries1D (shift1D s a) ξ =
      Complex.exp (Complex.I * ξ * (s : ℂ)) * fourierSeries1D a ξ := by
  classical
  have hinj : Function.Injective (fun n : ℤ ↦ n - s) := fun _ _ h ↦ sub_left_inj.mp h
  rw [fourierSeries1D_eq_sum_of_support_subset (shift1D s a) Finsupp.mapDomain_support,
    Finset.sum_image hinj.injOn, fourierSeries1D_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [shift1D_apply, sub_add_cancel]
  have hexp : Complex.exp (-Complex.I * ξ * ((n - s : ℤ) : ℂ)) =
      Complex.exp (Complex.I * ξ * (s : ℂ)) * Complex.exp (-Complex.I * ξ * (n : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]; ring

private lemma filter1DL1Norm_shift1D (s : ℤ) (a : Filter1D) :
    filter1DL1Norm (shift1D s a) = filter1DL1Norm a := by
  classical
  have hinj : Function.Injective (fun n : ℤ ↦ n - s) := fun _ _ h ↦ sub_left_inj.mp h
  rw [filter1DL1Norm_eq_sum_of_support_subset (shift1D s a) Finsupp.mapDomain_support,
    Finset.sum_image hinj.injOn, filter1DL1Norm_def]
  exact Finset.sum_congr rfl fun n _ ↦ by rw [shift1D_apply, sub_add_cancel]

/-- $m$-fold discrete convolution power $\mathbf{a}^m = \mathbf{a} \ast \cdots \ast \mathbf{a}$
with $\mathbf{a}^0 = \boldsymbol{\delta}$. -/
noncomputable def iterConv1D : ℕ → Filter1D → Filter1D
  | 0, _ => dirac1D
  | m + 1, a => conv1D a (iterConv1D m a)

@[simp, grind =]
theorem iterConv1D_zero (a : Filter1D) : iterConv1D 0 a = dirac1D := by rw [iterConv1D]

@[simp, grind =]
theorem iterConv1D_succ (m : ℕ) (a : Filter1D) :
    iterConv1D (m + 1) a = conv1D a (iterConv1D m a) := by rw [iterConv1D]

theorem fourierSeries1D_iterConv1D (m : ℕ) (a : Filter1D) (ξ : ℝ) :
    fourierSeries1D (iterConv1D m a) ξ = fourierSeries1D a ξ ^ m := by
  induction m with
  | zero => simp
  | succ m ih => simp [fourierSeries1D_conv1D, ih, pow_succ']

theorem filter1DL1Norm_iterConv1D_le (m : ℕ) (a : Filter1D) :
    filter1DL1Norm (iterConv1D m a) ≤ filter1DL1Norm a ^ m := by
  induction m with
  | zero =>
    rw [iterConv1D_zero, pow_zero, dirac1D_def,
      filter1DL1Norm_eq_sum_of_support_subset _ Finsupp.support_single_subset]; simp
  | succ m ih =>
    rw [iterConv1D_succ, pow_succ']
    exact (filter1DL1Norm_conv1D_le a (iterConv1D m a)).trans
      (mul_le_mul_of_nonneg_left ih (filter1DL1Norm_nonneg a))

/-- Trigonometric Fourier series $\widehat{\mathbf{p}}(\xi) = 2 e^{-i\xi/2} \cos(\xi/2)$. -/
theorem fourierSeries1D_avgFilter1D (ξ : ℝ) :
    fourierSeries1D avgFilter1D ξ =
      2 * Complex.exp (-Complex.I * ξ / 2) * (Real.cos (ξ / 2) : ℂ) := by
  rw [avgFilter1D_def, fourierSeries1D_add, fourierSeries1D_single, fourierSeries1D_single,
    Complex.ofReal_cos]
  change (1 : ℂ) * Complex.exp (-Complex.I * ξ * (0 : ℤ)) +
      (1 : ℂ) * Complex.exp (-Complex.I * ξ * (1 : ℤ)) =
    2 * Complex.exp (-Complex.I * ξ / 2) *
      ((Complex.exp (((ξ / 2 : ℝ) : ℂ) * Complex.I) +
        Complex.exp (-((ξ / 2 : ℝ) : ℂ) * Complex.I)) / 2)
  have h1 : Complex.exp (-Complex.I * ξ / 2) * Complex.exp (((ξ / 2 : ℝ) : ℂ) * Complex.I) = 1 := by
    rw [← Complex.exp_add, show -Complex.I * ξ / 2 + ((ξ / 2 : ℝ) : ℂ) * Complex.I = 0 by
      push_cast; ring, Complex.exp_zero]
  have h2 : Complex.exp (-Complex.I * ξ / 2) * Complex.exp (-((ξ / 2 : ℝ) : ℂ) * Complex.I) =
      Complex.exp (-Complex.I * ξ * (1 : ℤ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  calc (1 : ℂ) * Complex.exp (-Complex.I * ξ * (0 : ℤ)) +
        (1 : ℂ) * Complex.exp (-Complex.I * ξ * (1 : ℤ))
      = 1 + Complex.exp (-Complex.I * ξ * (1 : ℤ)) := by simp
    _ = Complex.exp (-Complex.I * ξ / 2) * Complex.exp (((ξ / 2 : ℝ) : ℂ) * Complex.I) +
          Complex.exp (-Complex.I * ξ / 2) * Complex.exp (-((ξ / 2 : ℝ) : ℂ) * Complex.I) := by
        rw [h1, h2]
    _ = 2 * Complex.exp (-Complex.I * ξ / 2) *
          ((Complex.exp (((ξ / 2 : ℝ) : ℂ) * Complex.I) +
            Complex.exp (-((ξ / 2 : ℝ) : ℂ) * Complex.I)) / 2) := by ring

/-- Trigonometric Fourier series $\widehat{\mathbf{q}}(\xi) = 2i e^{-i\xi/2} \sin(\xi/2)$. -/
theorem fourierSeries1D_diffFilter1D (ξ : ℝ) :
    fourierSeries1D diffFilter1D ξ =
      2 * Complex.I * Complex.exp (-Complex.I * ξ / 2) * (Real.sin (ξ / 2) : ℂ) := by
  have hsub : diffFilter1D = Finsupp.single 0 1 + (-1 : ℝ) • Finsupp.single 1 1 := by
    ext k; simp [diffFilter1D_def, sub_eq_add_neg]
  rw [hsub, fourierSeries1D_add, fourierSeries1D_smul, fourierSeries1D_single,
    fourierSeries1D_single, Complex.ofReal_sin]
  change (1 : ℂ) * Complex.exp (-Complex.I * ξ * (0 : ℤ)) +
      ((-1 : ℝ) : ℂ) * ((1 : ℂ) * Complex.exp (-Complex.I * ξ * (1 : ℤ))) =
    2 * Complex.I * Complex.exp (-Complex.I * ξ / 2) *
      ((Complex.exp (-((ξ / 2 : ℝ) : ℂ) * Complex.I) -
        Complex.exp (((ξ / 2 : ℝ) : ℂ) * Complex.I)) * Complex.I / 2)
  have h1 : Complex.exp (-Complex.I * ξ / 2) * Complex.exp (((ξ / 2 : ℝ) : ℂ) * Complex.I) = 1 := by
    rw [← Complex.exp_add, show -Complex.I * ξ / 2 + ((ξ / 2 : ℝ) : ℂ) * Complex.I = 0 by
      push_cast; ring, Complex.exp_zero]
  have h2 : Complex.exp (-Complex.I * ξ / 2) * Complex.exp (-((ξ / 2 : ℝ) : ℂ) * Complex.I) =
      Complex.exp (-Complex.I * ξ * (1 : ℤ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  calc (1 : ℂ) * Complex.exp (-Complex.I * ξ * (0 : ℤ)) +
        ((-1 : ℝ) : ℂ) * ((1 : ℂ) * Complex.exp (-Complex.I * ξ * (1 : ℤ)))
      = 1 - Complex.exp (-Complex.I * ξ * (1 : ℤ)) := by simp [sub_eq_add_neg]
    _ = -((Complex.exp (-Complex.I * ξ / 2) * Complex.exp (-((ξ / 2 : ℝ) : ℂ) * Complex.I)) -
          (Complex.exp (-Complex.I * ξ / 2) * Complex.exp (((ξ / 2 : ℝ) : ℂ) * Complex.I))) := by
        rw [h1, h2]; ring
    _ = Complex.I ^ 2 *
          ((Complex.exp (-Complex.I * ξ / 2) * Complex.exp (-((ξ / 2 : ℝ) : ℂ) * Complex.I)) -
            (Complex.exp (-Complex.I * ξ / 2) * Complex.exp (((ξ / 2 : ℝ) : ℂ) * Complex.I))) := by
        rw [Complex.I_sq]; ring
    _ = 2 * Complex.I * Complex.exp (-Complex.I * ξ / 2) *
          ((Complex.exp (-((ξ / 2 : ℝ) : ℂ) * Complex.I) -
            Complex.exp (((ξ / 2 : ℝ) : ℂ) * Complex.I)) * Complex.I / 2) := by ring

theorem filter1DL1Norm_avgFilter1D : filter1DL1Norm avgFilter1D = 2 := by
  have hsub : avgFilter1D.support ⊆ ({0, 1} : Finset ℤ) := by
    intro k hk
    rw [Finsupp.mem_support_iff, avgFilter1D_apply] at hk
    simp only [Finset.mem_insert, Finset.mem_singleton]
    split_ifs at hk with h
    · exact h
    · exact absurd rfl hk
  rw [filter1DL1Norm_eq_sum_of_support_subset avgFilter1D hsub, Finset.sum_pair (by decide)]
  norm_num

theorem filter1DL1Norm_diffFilter1D : filter1DL1Norm diffFilter1D = 2 := by
  have hsub : diffFilter1D.support ⊆ ({0, 1} : Finset ℤ) := by
    intro k hk
    rw [Finsupp.mem_support_iff, diffFilter1D_apply] at hk
    simp only [Finset.mem_insert, Finset.mem_singleton]
    split_ifs at hk with h0 h1
    · exact Or.inl h0
    · exact Or.inr h1
    · exact absurd rfl hk
  rw [filter1DL1Norm_eq_sum_of_support_subset diffFilter1D hsub, Finset.sum_pair (by decide)]
  norm_num

private lemma conv1D_avgFilter1D_apply (b : Filter1D) (k : ℤ) :
    conv1D avgFilter1D b k = b k + b (k - 1) := by
  have hsub : avgFilter1D.support ⊆ ({0, 1} : Finset ℤ) := by
    intro n hn
    rw [Finsupp.mem_support_iff, avgFilter1D_apply] at hn
    simp only [Finset.mem_insert, Finset.mem_singleton]
    split_ifs at hn with h
    · exact h
    · exact absurd rfl hn
  rw [conv1D_apply,
    Finset.sum_subset hsub (fun n _ hn ↦ by simp [Finsupp.notMem_support_iff.mp hn]),
    Finset.sum_pair (by decide)]
  simp

private lemma conv1D_diffFilter1D_apply (b : Filter1D) (k : ℤ) :
    conv1D diffFilter1D b k = b k - b (k - 1) := by
  have hsub : diffFilter1D.support ⊆ ({0, 1} : Finset ℤ) := by
    intro n hn
    rw [Finsupp.mem_support_iff, diffFilter1D_apply] at hn
    simp only [Finset.mem_insert, Finset.mem_singleton]
    split_ifs at hn with h0 h1
    · exact Or.inl h0
    · exact Or.inr h1
    · exact absurd rfl hn
  rw [conv1D_apply,
    Finset.sum_subset hsub (fun n _ hn ↦ by simp [Finsupp.notMem_support_iff.mp hn]),
    Finset.sum_pair (by decide)]
  simp [sub_eq_add_neg]

/-- Binomial coefficient evaluation of the $m$-fold convolution power $\mathbf{p}^m$. -/
theorem iterConv1D_avgFilter1D_apply (m : ℕ) (k : ℤ) :
    iterConv1D m avgFilter1D k =
      if 0 ≤ k ∧ k ≤ (m : ℤ) then (m.choose k.toNat : ℝ) else 0 := by
  induction m generalizing k with
  | zero =>
    rw [iterConv1D_zero, dirac1D_def, Finsupp.single_apply]
    by_cases hk : k = 0
    · subst hk; simp
    · have hnot : ¬((0 : ℤ) ≤ k ∧ k ≤ 0) := by omega
      have hk0 : ¬((0 : ℤ) = k) := Ne.symm hk
      simp [hk0, hnot]
  | succ m ih =>
    rw [iterConv1D_succ, conv1D_avgFilter1D_apply, ih k, ih (k - 1)]
    by_cases hk0 : k = 0
    · subst hk0
      have h1 : (0 : ℤ) ≤ 0 ∧ (0 : ℤ) ≤ (m : ℤ) := ⟨le_rfl, Nat.cast_nonneg m⟩
      have h2 : ¬((0 : ℤ) ≤ 0 - 1 ∧ (0 : ℤ) - 1 ≤ (m : ℤ)) := by omega
      have h3 : (0 : ℤ) ≤ 0 ∧ (0 : ℤ) ≤ ((m + 1 : ℕ) : ℤ) := ⟨le_rfl, Nat.cast_nonneg (m + 1)⟩
      rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h,
        ite_eq_right_iff.mpr fun h ↦ absurd h h2,
        ite_eq_left_iff.mpr fun h ↦ absurd h3 h]
      simp
    · by_cases hkm1 : k = (m : ℤ) + 1
      · subst hkm1
        have h1 : ¬((0 : ℤ) ≤ (m : ℤ) + 1 ∧ (m : ℤ) + 1 ≤ (m : ℤ)) := by omega
        have h2 : (0 : ℤ) ≤ (m : ℤ) + 1 - 1 ∧ (m : ℤ) + 1 - 1 ≤ (m : ℤ) := by omega
        have h3 : (0 : ℤ) ≤ (m : ℤ) + 1 ∧ (m : ℤ) + 1 ≤ ((m + 1 : ℕ) : ℤ) := by omega
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1,
          ite_eq_left_iff.mpr fun h ↦ absurd h2 h,
          ite_eq_left_iff.mpr fun h ↦ absurd h3 h]
        have htoNat : ((m : ℤ) + 1).toNat = m + 1 := by omega
        simp [htoNat]
      · by_cases hmid : 1 ≤ k ∧ k ≤ (m : ℤ)
        · have ha : (0 : ℤ) ≤ k ∧ k ≤ (m : ℤ) := by omega
          have hb : (0 : ℤ) ≤ k - 1 ∧ k - 1 ≤ (m : ℤ) := by omega
          have hc : (0 : ℤ) ≤ k ∧ k ≤ ((m + 1 : ℕ) : ℤ) := by omega
          rw [ite_eq_left_iff.mpr fun h ↦ absurd ha h,
            ite_eq_left_iff.mpr fun h ↦ absurd hb h,
            ite_eq_left_iff.mpr fun h ↦ absurd hc h]
          obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = (j + 1 : ℕ) := ⟨(k - 1).toNat, by omega⟩
          have hj1 : ((j + 1 : ℕ) : ℤ).toNat = j + 1 := Int.toNat_natCast (j + 1)
          have hj0 : (((j + 1 : ℕ) : ℤ) - 1).toNat = j := by omega
          rw [hj1, hj0, Nat.choose_succ_succ, Nat.cast_add, add_comm]
        · have ha : ¬((0 : ℤ) ≤ k ∧ k ≤ (m : ℤ)) := by omega
          have hb : ¬((0 : ℤ) ≤ k - 1 ∧ k - 1 ≤ (m : ℤ)) := by omega
          have hc : ¬((0 : ℤ) ≤ k ∧ k ≤ ((m + 1 : ℕ) : ℤ)) := by omega
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha,
            ite_eq_right_iff.mpr fun h ↦ absurd h hb,
            ite_eq_right_iff.mpr fun h ↦ absurd h hc]
          simp

theorem filter1DL1Norm_iterConv1D_avgFilter1D (m : ℕ) :
    filter1DL1Norm (iterConv1D m avgFilter1D) = (2 : ℝ) ^ m := by
  have hsub : (iterConv1D m avgFilter1D).support ⊆ Finset.Icc (0 : ℤ) (m : ℤ) := by
    intro k hk
    rw [Finsupp.mem_support_iff, iterConv1D_avgFilter1D_apply] at hk
    rw [Finset.mem_Icc]
    split_ifs at hk with h
    · exact h
    · exact absurd rfl hk
  rw [filter1DL1Norm_eq_sum_of_support_subset _ hsub]
  have hbij :
      ∑ k ∈ Finset.Icc (0 : ℤ) (m : ℤ), |iterConv1D m avgFilter1D k| =
        ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) := by
    refine Finset.sum_bij (fun k _ ↦ k.toNat) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_Icc] at hk
      rw [Finset.mem_range]
      omega
    · intro k₁ hk₁ k₂ hk₂ h
      rw [Finset.mem_Icc] at hk₁ hk₂
      omega
    · intro j hj
      rw [Finset.mem_range] at hj
      refine ⟨(j : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Int.toNat_natCast j⟩
    · intro k hk
      rw [Finset.mem_Icc] at hk
      rw [iterConv1D_avgFilter1D_apply, ite_eq_left_iff.mpr fun h ↦ absurd hk h,
        abs_of_nonneg (Nat.cast_nonneg _)]
  rw [hbij]
  exact_mod_cast Nat.sum_range_choose m

/-- Two-dimensional horizontal first-order difference filter $\mathbf{q}_{\mathbf{e}_1} =
\mathbf{q} \otimes \boldsymbol{\delta}$. -/
noncomputable def diffFilter2D_e1 : Filter2D :=
  tensorFilter diffFilter1D dirac1D

theorem diffFilter2D_e1_def : diffFilter2D_e1 = tensorFilter diffFilter1D dirac1D := by
  rw [diffFilter2D_e1]

/-- Two-dimensional vertical first-order difference filter $\mathbf{q}_{\mathbf{e}_2} =
\boldsymbol{\delta} \otimes \mathbf{q}$. -/
noncomputable def diffFilter2D_e2 : Filter2D :=
  tensorFilter dirac1D diffFilter1D

theorem diffFilter2D_e2_def : diffFilter2D_e2 = tensorFilter dirac1D diffFilter1D := by
  rw [diffFilter2D_e2]

private lemma filter1DL1Norm_dirac1D : filter1DL1Norm dirac1D = 1 := by
  rw [dirac1D_def, filter1DL1Norm_eq_sum_of_support_subset _ Finsupp.support_single_subset]
  simp

theorem filter2DL1Norm_diffFilter2D_e1 : filter2DL1Norm diffFilter2D_e1 = 2 := by
  rw [diffFilter2D_e1_def, filter2DL1Norm_tensorFilter, filter1DL1Norm_diffFilter1D,
    filter1DL1Norm_dirac1D, mul_one]

theorem filter2DL1Norm_diffFilter2D_e2 : filter2DL1Norm diffFilter2D_e2 = 2 := by
  rw [diffFilter2D_e2_def, filter2DL1Norm_tensorFilter, filter1DL1Norm_dirac1D,
    filter1DL1Norm_diffFilter1D, one_mul]

/-! ### 2. Order-$r$ B-Spline Wavelet Frame Masks and UEP -/

/-- Univariate B-spline wavelet frame mask $\mathbf{a}_\alpha$ of order $r$ for
$\alpha \in \{0, \dots, r\}$, centered by the half-order shift $\lfloor r / 2 \rfloor$
(`\label{1DFilterExplicitLow}`–`\label{1DFilterExplicitHigh}`). -/
noncomputable def bsplineMask1D (r : ℕ) (α : Fin (r + 1)) : Filter1D :=
  if α.val = 0 then
    (2 : ℝ) ^ (-(r : ℤ)) • shift1D ((r / 2 : ℕ) : ℤ) (iterConv1D r avgFilter1D)
  else
    ((-1 : ℝ) ^ (α.val + 1) * (2 : ℝ) ^ (-(r : ℤ)) * Real.sqrt (r.choose α.val)) •
      shift1D ((r / 2 : ℕ) : ℤ)
        (conv1D (iterConv1D (r - α.val) avgFilter1D) (iterConv1D α.val diffFilter1D))

theorem bsplineMask1D_zero_apply (r : ℕ) (k : ℤ) :
    bsplineMask1D r 0 k =
      (2 : ℝ) ^ (-(r : ℤ)) * iterConv1D r avgFilter1D (k + ((r / 2 : ℕ) : ℤ)) := by
  simp [bsplineMask1D, shift1D_apply]

theorem bsplineMask1D_ne_zero_apply (r : ℕ) {α : Fin (r + 1)} (hα : α.val ≠ 0) (k : ℤ) :
    bsplineMask1D r α k =
      (-1 : ℝ) ^ (α.val + 1) * (2 : ℝ) ^ (-(r : ℤ)) * Real.sqrt (r.choose α.val) *
        conv1D (iterConv1D (r - α.val) avgFilter1D) (iterConv1D α.val diffFilter1D)
          (k + ((r / 2 : ℕ) : ℤ)) := by
  simp [bsplineMask1D, hα, shift1D_apply, mul_assoc]

/-- Trigonometric Fourier series of the univariate B-spline low-pass mask $\mathbf{a}_0$. -/
theorem fourierSeries1D_bsplineMask1D_zero (r : ℕ) (ξ : ℝ) :
    fourierSeries1D (bsplineMask1D r 0) ξ =
      Complex.exp (-Complex.I * ((r % 2 : ℕ) : ℂ) * ξ / 2) *
        ((Real.cos (ξ / 2) : ℂ) ^ r) := by
  simp only [bsplineMask1D, Fin.val_zero, ↓reduceIte]
  rw [fourierSeries1D_smul, fourierSeries1D_shift1D, fourierSeries1D_iterConv1D,
    fourierSeries1D_avgFilter1D, mul_pow, mul_pow]
  have h2 : (((2 : ℝ) ^ (-(r : ℤ)) : ℝ) : ℂ) * ((2 : ℂ) ^ r) = 1 := by
    rw [zpow_neg, zpow_natCast, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_ofNat]
    exact inv_mul_cancel₀ (pow_ne_zero r two_ne_zero)
  have hexp :
      Complex.exp (Complex.I * ξ * (((r / 2 : ℕ) : ℤ) : ℂ)) *
        Complex.exp (-Complex.I * ξ / 2) ^ r =
      Complex.exp (-Complex.I * ((r % 2 : ℕ) : ℂ) * ξ / 2) := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    have hdiv : (r : ℂ) = 2 * ((r / 2 : ℕ) : ℂ) + ((r % 2 : ℕ) : ℂ) := by
      exact_mod_cast (Nat.div_add_mod r 2).symm
    simp only [Int.cast_natCast]
    calc Complex.I * ξ * ((r / 2 : ℕ) : ℂ) + (r : ℂ) * (-Complex.I * ξ / 2)
        = Complex.I * ξ * ((r / 2 : ℕ) : ℂ) +
            (2 * ((r / 2 : ℕ) : ℂ) + ((r % 2 : ℕ) : ℂ)) * (-Complex.I * ξ / 2) := by
          rw [hdiv]
      _ = -Complex.I * ((r % 2 : ℕ) : ℂ) * ξ / 2 := by ring
  calc (((2 : ℝ) ^ (-(r : ℤ)) : ℝ) : ℂ) *
        (Complex.exp (Complex.I * ξ * (((r / 2 : ℕ) : ℤ) : ℂ)) *
          ((2 : ℂ) ^ r * Complex.exp (-Complex.I * ξ / 2) ^ r * (Real.cos (ξ / 2) : ℂ) ^ r))
      = ((((2 : ℝ) ^ (-(r : ℤ)) : ℝ) : ℂ) * (2 : ℂ) ^ r) *
          (Complex.exp (Complex.I * ξ * (((r / 2 : ℕ) : ℤ) : ℂ)) *
            Complex.exp (-Complex.I * ξ / 2) ^ r) * (Real.cos (ξ / 2) : ℂ) ^ r := by ring
    _ = Complex.exp (-Complex.I * ((r % 2 : ℕ) : ℂ) * ξ / 2) *
          ((Real.cos (ξ / 2) : ℂ) ^ r) := by rw [h2, one_mul, hexp]

/-- Trigonometric Fourier series of the univariate B-spline high-pass mask $\mathbf{a}_\alpha$
for $1 \le \alpha \le r$. -/
theorem fourierSeries1D_bsplineMask1D_ne_zero (r : ℕ) {α : Fin (r + 1)} (hα : α.val ≠ 0) (ξ : ℝ) :
    fourierSeries1D (bsplineMask1D r α) ξ =
      -((-Complex.I) ^ α.val) * Complex.exp (-Complex.I * ((r % 2 : ℕ) : ℂ) * ξ / 2) *
        (Real.sqrt (r.choose α.val) : ℂ) *
        ((Real.cos (ξ / 2) : ℂ) ^ (r - α.val)) *
        ((Real.sin (ξ / 2) : ℂ) ^ α.val) := by
  simp only [bsplineMask1D, hα, ↓reduceIte]
  rw [fourierSeries1D_smul, fourierSeries1D_shift1D, fourierSeries1D_conv1D,
    fourierSeries1D_iterConv1D, fourierSeries1D_iterConv1D,
    fourierSeries1D_avgFilter1D, fourierSeries1D_diffFilter1D,
    mul_pow, mul_pow, mul_pow, mul_pow, mul_pow]
  have hαle : α.val ≤ r := Nat.lt_succ_iff.mp α.isLt
  have h2 :
      (((2 : ℝ) ^ (-(r : ℤ)) : ℝ) : ℂ) * ((2 : ℂ) ^ (r - α.val) * (2 : ℂ) ^ α.val) = 1 := by
    rw [← pow_add, Nat.sub_add_cancel hαle, zpow_neg, zpow_natCast, Complex.ofReal_inv,
      Complex.ofReal_pow, Complex.ofReal_ofNat]
    exact inv_mul_cancel₀ (pow_ne_zero r two_ne_zero)
  have hI :
      ((-1 : ℝ) ^ (α.val + 1) : ℂ) * (Complex.I ^ α.val) = -((-Complex.I) ^ α.val) := by
    have hpow : ((-1 : ℂ) * Complex.I) ^ α.val = (-1 : ℂ) ^ α.val * Complex.I ^ α.val :=
      mul_pow (-1 : ℂ) Complex.I α.val
    rw [neg_eq_neg_one_mul Complex.I, hpow]
    push_cast
    rw [pow_succ']
    ring
  have hexp :
      Complex.exp (Complex.I * ξ * (((r / 2 : ℕ) : ℤ) : ℂ)) *
        (Complex.exp (-Complex.I * ξ / 2) ^ (r - α.val) *
          Complex.exp (-Complex.I * ξ / 2) ^ α.val) =
      Complex.exp (-Complex.I * ((r % 2 : ℕ) : ℂ) * ξ / 2) := by
    rw [← pow_add, Nat.sub_add_cancel hαle, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    have hdiv : (r : ℂ) = 2 * ((r / 2 : ℕ) : ℂ) + ((r % 2 : ℕ) : ℂ) := by
      exact_mod_cast (Nat.div_add_mod r 2).symm
    simp only [Int.cast_natCast]
    calc Complex.I * ξ * ((r / 2 : ℕ) : ℂ) + (r : ℂ) * (-Complex.I * ξ / 2)
        = Complex.I * ξ * ((r / 2 : ℕ) : ℂ) +
            (2 * ((r / 2 : ℕ) : ℂ) + ((r % 2 : ℕ) : ℂ)) * (-Complex.I * ξ / 2) := by
          rw [hdiv]
      _ = -Complex.I * ((r % 2 : ℕ) : ℂ) * ξ / 2 := by ring
  have hcast :
      (((-1 : ℝ) ^ (α.val + 1) * (2 : ℝ) ^ (-(r : ℤ)) * Real.sqrt (r.choose α.val) : ℝ) : ℂ) =
        ((-1 : ℝ) ^ (α.val + 1) : ℂ) * (((2 : ℝ) ^ (-(r : ℤ)) : ℝ) : ℂ) *
          (Real.sqrt (r.choose α.val) : ℂ) := by
    push_cast
    ring
  rw [hcast]
  calc (((-1 : ℝ) ^ (α.val + 1) : ℂ) * (((2 : ℝ) ^ (-(r : ℤ)) : ℝ) : ℂ) *
          (Real.sqrt (r.choose α.val) : ℂ)) *
        (Complex.exp (Complex.I * ξ * (((r / 2 : ℕ) : ℤ) : ℂ)) *
          ((2 : ℂ) ^ (r - α.val) * Complex.exp (-Complex.I * ξ / 2) ^ (r - α.val) *
              (Real.cos (ξ / 2) : ℂ) ^ (r - α.val) *
            ((2 : ℂ) ^ α.val * Complex.I ^ α.val * Complex.exp (-Complex.I * ξ / 2) ^ α.val *
              (Real.sin (ξ / 2) : ℂ) ^ α.val)))
      = ((((-1 : ℝ) ^ (α.val + 1) : ℂ) * Complex.I ^ α.val) *
          ((((2 : ℝ) ^ (-(r : ℤ)) : ℝ) : ℂ) * ((2 : ℂ) ^ (r - α.val) * (2 : ℂ) ^ α.val)) *
          (Complex.exp (Complex.I * ξ * (((r / 2 : ℕ) : ℤ) : ℂ)) *
            (Complex.exp (-Complex.I * ξ / 2) ^ (r - α.val) *
              Complex.exp (-Complex.I * ξ / 2) ^ α.val)) *
          (Real.sqrt (r.choose α.val) : ℂ) *
          (Real.cos (ξ / 2) : ℂ) ^ (r - α.val) * (Real.sin (ξ / 2) : ℂ) ^ α.val) := by ring
    _ = -((-Complex.I) ^ α.val) * Complex.exp (-Complex.I * ((r % 2 : ℕ) : ℂ) * ξ / 2) *
          (Real.sqrt (r.choose α.val) : ℂ) *
          ((Real.cos (ξ / 2) : ℂ) ^ (r - α.val)) *
          ((Real.sin (ξ / 2) : ℂ) ^ α.val) := by rw [hI, h2, hexp]; ring

private lemma norm_exp_I_mul_real (y : ℝ) : ‖Complex.exp (Complex.I * (y : ℂ))‖ = 1 := by
  have harg : Complex.I * (y : ℂ) = ((y : ℂ) * Complex.I) := mul_comm _ _
  rw [harg, Complex.norm_exp_ofReal_mul_I]

/-- Univariate B-spline wavelet frame masks of order $r \ge 1$ satisfy the 1D Unitary Extension
Principle. -/
theorem bsplineMask1D_isUEP1D {r : ℕ} (hr : 1 ≤ r) : IsUEP1D (bsplineMask1D r) := by
  rw [isUEP1D_iff]
  intro ξ
  have hexp_norm : ‖Complex.exp (-Complex.I * ((r % 2 : ℕ) : ℂ) * ξ / 2)‖ = 1 := by
    have harg :
        -Complex.I * ((r % 2 : ℕ) : ℂ) * ξ / 2 =
          Complex.I * (((-((r % 2 : ℕ) : ℝ) * ξ / 2 : ℝ) : ℂ)) := by
      push_cast
      ring
    rw [harg, norm_exp_I_mul_real]
  have hnorm_term :
      ∀ α : Fin (r + 1),
        ‖fourierSeries1D (bsplineMask1D r α) ξ‖ ^ 2 =
        (r.choose α.val : ℝ) *
          (Real.sin (ξ / 2) ^ 2) ^ α.val * (Real.cos (ξ / 2) ^ 2) ^ (r - α.val) := by
    intro α
    by_cases hα : α.val = 0
    · have hα0 : α = 0 := Fin.ext hα
      subst hα0
      rw [fourierSeries1D_bsplineMask1D_zero, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_eq_abs, hexp_norm, one_mul, ← pow_mul, mul_comm r 2, pow_mul, sq_abs]
      simp
    · rw [fourierSeries1D_bsplineMask1D_ne_zero r hα]
      simp only [norm_mul, norm_neg, norm_pow, Complex.norm_I, one_pow, hexp_norm,
        one_mul, Complex.norm_real, Real.norm_eq_abs]
      have hcos2 :
          (|Real.cos (ξ / 2)| ^ (r - α.val)) ^ 2 = (Real.cos (ξ / 2) ^ 2) ^ (r - α.val) := by
        rw [← pow_mul, mul_comm, pow_mul, sq_abs]
      have hsin2 :
          (|Real.sin (ξ / 2)| ^ α.val) ^ 2 = (Real.sin (ξ / 2) ^ 2) ^ α.val := by
        rw [← pow_mul, mul_comm, pow_mul, sq_abs]
      rw [mul_pow, mul_pow, sq_abs, Real.sq_sqrt (Nat.cast_nonneg _), hcos2, hsin2]
      ring
  constructor
  · simp_rw [hnorm_term]
    rw [Fin.sum_univ_eq_sum_range
      (fun j ↦ (r.choose j : ℝ) * (Real.sin (ξ / 2) ^ 2) ^ j * (Real.cos (ξ / 2) ^ 2) ^ (r - j))]
    have hbin := add_pow (Real.sin (ξ / 2) ^ 2) (Real.cos (ξ / 2) ^ 2) r
    rw [add_comm (Real.sin (ξ / 2) ^ 2), Real.cos_sq_add_sin_sq, one_pow] at hbin
    rw [hbin]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  · have hpi : (ξ + Real.pi) / 2 = ξ / 2 + Real.pi / 2 := by ring
    have hexp_prod :
        Complex.exp (-Complex.I * ((r % 2 : ℕ) : ℂ) * ξ / 2) *
          star (Complex.exp (-Complex.I * ((r % 2 : ℕ) : ℂ) * ((ξ : ℂ) + Real.pi) / 2)) =
        Complex.exp (Complex.I * ((r % 2 : ℕ) : ℂ) * Real.pi / 2) := by
      change Complex.exp _ * (starRingEnd ℂ) (Complex.exp _) = _
      rw [← Complex.exp_conj, ← Complex.exp_add]
      congr 1
      simp only [map_add, map_div₀, map_mul, map_neg, Complex.conj_I, Complex.conj_natCast,
        Complex.conj_ofReal, map_ofNat]
      ring
    have hstar_neg_I :
        ∀ n : ℕ, star (-((-Complex.I) ^ n)) = -(Complex.I ^ n) := by
      intro n
      rw [star_neg, star_pow, star_neg, Complex.star_def, Complex.conj_I, neg_neg]
    have hcross :
        ∀ α : Fin (r + 1),
          fourierSeries1D (bsplineMask1D r α) ξ *
            star (fourierSeries1D (bsplineMask1D r α) (ξ + Real.pi)) =
          (Complex.exp (Complex.I * ((r % 2 : ℕ) : ℂ) * Real.pi / 2) *
              ((Real.cos (ξ / 2) : ℂ) ^ r) * ((Real.sin (ξ / 2) : ℂ) ^ r)) *
            (((-1 : ℂ) ^ (r - α.val)) * (r.choose α.val : ℂ)) := by
      intro α
      by_cases hα : α.val = 0
      · have hα0 : α = 0 := Fin.ext hα
        subst hα0
        rw [fourierSeries1D_bsplineMask1D_zero r ξ,
          fourierSeries1D_bsplineMask1D_zero r (ξ + Real.pi), hpi, Real.cos_add_pi_div_two]
        rw [star_mul, star_pow, Complex.ofReal_neg, star_neg, Complex.star_def,
          Complex.conj_ofReal, neg_pow, Complex.ofReal_add]
        calc (Complex.exp (-Complex.I * ((r % 2 : ℕ) : ℂ) * ξ / 2) * (Real.cos (ξ / 2) : ℂ) ^ r) *
              (((-1 : ℂ) ^ r * (Real.sin (ξ / 2) : ℂ) ^ r) *
                star (Complex.exp (-Complex.I * ((r % 2 : ℕ) : ℂ) * ((ξ : ℂ) + Real.pi) / 2)))
            = (Complex.exp (-Complex.I * ((r % 2 : ℕ) : ℂ) * ξ / 2) *
                star (Complex.exp (-Complex.I * ((r % 2 : ℕ) : ℂ) * ((ξ : ℂ) + Real.pi) / 2))) *
              (Real.cos (ξ / 2) : ℂ) ^ r * (Real.sin (ξ / 2) : ℂ) ^ r * (-1 : ℂ) ^ r := by ring
          _ = (Complex.exp (Complex.I * ((r % 2 : ℕ) : ℂ) * Real.pi / 2) *
                ((Real.cos (ξ / 2) : ℂ) ^ r) * ((Real.sin (ξ / 2) : ℂ) ^ r)) *
              (((-1 : ℂ) ^ (r - 0)) * (r.choose 0 : ℂ)) := by
              rw [hexp_prod]; simp
      · rw [fourierSeries1D_bsplineMask1D_ne_zero r hα ξ,
          fourierSeries1D_bsplineMask1D_ne_zero r hα (ξ + Real.pi), hpi,
          Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
        have hαle : α.val ≤ r := Nat.lt_succ_iff.mp α.isLt
        rw [star_mul, star_mul, star_mul, star_mul, hstar_neg_I,
          star_pow, star_pow, Complex.ofReal_neg, star_neg, neg_pow, Complex.ofReal_add]
        simp only [Complex.star_def, Complex.conj_ofReal]
        have hIprod :
            (-((-1 : ℂ) ^ α.val * Complex.I ^ α.val)) * (-(Complex.I ^ α.val)) = 1 := by
          calc (-((-1 : ℂ) ^ α.val * Complex.I ^ α.val)) * (-(Complex.I ^ α.val))
              = (-1 : ℂ) ^ α.val * (Complex.I ^ α.val * Complex.I ^ α.val) := by ring
            _ = (-1 : ℂ) ^ α.val * (Complex.I ^ 2) ^ α.val := by
                rw [← pow_add, ← two_mul, pow_mul]
            _ = ((-1 : ℂ) * (-1 : ℂ)) ^ α.val := by rw [Complex.I_sq, ← mul_pow]
            _ = 1 := by norm_num
        have hsqrt :
            (Real.sqrt (r.choose α.val) : ℂ) * (Real.sqrt (r.choose α.val) : ℂ) =
              (r.choose α.val : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
        have hcos :
            (Real.cos (ξ / 2) : ℂ) ^ (r - α.val) * (Real.cos (ξ / 2) : ℂ) ^ α.val =
              (Real.cos (ξ / 2) : ℂ) ^ r := by
          rw [← pow_add, Nat.sub_add_cancel hαle]
        have hsin :
            (Real.sin (ξ / 2) : ℂ) ^ α.val * (Real.sin (ξ / 2) : ℂ) ^ (r - α.val) =
              (Real.sin (ξ / 2) : ℂ) ^ r := by
          rw [← pow_add, Nat.add_sub_cancel' hαle]
        calc (-((-1 : ℂ) ^ α.val * Complex.I ^ α.val) *
                Complex.exp (-Complex.I * ((r % 2 : ℕ) : ℂ) * ξ / 2) *
                (Real.sqrt (r.choose α.val) : ℂ) *
                (Real.cos (ξ / 2) : ℂ) ^ (r - α.val) * (Real.sin (ξ / 2) : ℂ) ^ α.val) *
              ((Real.cos (ξ / 2) : ℂ) ^ α.val *
                ((-(Real.sin (ξ / 2) : ℂ)) ^ (r - α.val) *
                  ((Real.sqrt (r.choose α.val) : ℂ) *
                    (star (Complex.exp (-Complex.I * ((r % 2 : ℕ) : ℂ) * ((ξ : ℂ) + Real.pi) / 2)) *
                      -(Complex.I ^ α.val)))))
            = ((-((-1 : ℂ) ^ α.val * Complex.I ^ α.val)) * (-(Complex.I ^ α.val))) *
                (Complex.exp (-Complex.I * ((r % 2 : ℕ) : ℂ) * ξ / 2) *
                  star (Complex.exp (-Complex.I * ((r % 2 : ℕ) : ℂ) * ((ξ : ℂ) + Real.pi) / 2))) *
                ((Real.sqrt (r.choose α.val) : ℂ) * (Real.sqrt (r.choose α.val) : ℂ)) *
                ((Real.cos (ξ / 2) : ℂ) ^ (r - α.val) * (Real.cos (ξ / 2) : ℂ) ^ α.val) *
                ((Real.sin (ξ / 2) : ℂ) ^ α.val * (Real.sin (ξ / 2) : ℂ) ^ (r - α.val)) *
                (-1 : ℂ) ^ (r - α.val) := by rw [neg_pow]; ring
          _ = (Complex.exp (Complex.I * ((r % 2 : ℕ) : ℂ) * Real.pi / 2) *
                ((Real.cos (ξ / 2) : ℂ) ^ r) * ((Real.sin (ξ / 2) : ℂ) ^ r)) *
              (((-1 : ℂ) ^ (r - α.val)) * (r.choose α.val : ℂ)) := by
              rw [hIprod, one_mul, hexp_prod, hsqrt, hcos, hsin]; ring
    simp_rw [hcross, ← Finset.mul_sum]
    have hsum_alt :
        ∑ α : Fin (r + 1), ((-1 : ℂ) ^ (r - α.val)) * (r.choose α.val : ℂ) = 0 := by
      rw [Fin.sum_univ_eq_sum_range
        (fun j ↦ ((-1 : ℂ) ^ (r - j)) * (r.choose j : ℂ))]
      have hbin := add_pow (1 : ℂ) (-1 : ℂ) r
      simp only [add_neg_cancel, one_pow, one_mul] at hbin
      rw [zero_pow (by omega : r ≠ 0)] at hbin
      rw [hbin]
    rw [hsum_alt, mul_zero]

/-- Two-dimensional tensor-product B-spline wavelet frame mask
$\mathbf{a}_{(\alpha_1, \alpha_2)} = \mathbf{a}_{\alpha_1} \otimes \mathbf{a}_{\alpha_2}$
of order $r$. -/
noncomputable def bsplineMask2D (r : ℕ) (α : BandIdx r) : Filter2D :=
  tensorFilter (bsplineMask1D r α.1) (bsplineMask1D r α.2)

theorem bsplineMask2D_def (r : ℕ) (α : BandIdx r) :
    bsplineMask2D r α = tensorFilter (bsplineMask1D r α.1) (bsplineMask1D r α.2) := by
  rw [bsplineMask2D]

@[simp, grind =]
theorem bsplineMask2D_apply (r : ℕ) (α : BandIdx r) (k : ℤ × ℤ) :
    bsplineMask2D r α k = bsplineMask1D r α.1 k.1 * bsplineMask1D r α.2 k.2 := by
  rw [bsplineMask2D_def, tensorFilter_apply]

/-- Two-dimensional tensor-product B-spline wavelet frame masks of order $r \ge 1$ satisfy the 2D
Unitary Extension Principle. -/
theorem bsplineMask2D_isUEP2D {r : ℕ} (hr : 1 ≤ r) : IsUEP2D (bsplineMask2D r) := by
  have h2d := (bsplineMask1D_isUEP1D hr).tensorProduct
  have heq :
      (fun α : BandIdx r ↦ tensorFilter (bsplineMask1D r α.1) (bsplineMask1D r α.2)) =
        bsplineMask2D r := by
    ext α k
    rw [bsplineMask2D_def]
  rwa [heq] at h2d

/-- Multi-level fast framelet perfect reconstruction $\mathbf{W}^T \mathbf{W} \mathbf{u} =
\mathbf{u}$ for tensor-product B-spline wavelet frame masks of order $r \ge 1$. -/
theorem bsplineMask2D_perfect_recon {r N L : ℕ} (hr : 1 ≤ r) (hL : 1 ≤ L) (u : Grid N → ℝ) :
    waveletSynthesis (bsplineMask2D r) L (fun l α ↦ waveletAnalysis (bsplineMask2D r) l α u) = u :=
  (bsplineMask2D_isUEP2D hr).waveletSynthesis_waveletAnalysis_eq hL u

/-- Explicit evaluation of the $r = 2$ piecewise linear B-spline filters $\mathbf{a}_0,
\mathbf{a}_1, \mathbf{a}_2$ supported on $\{-1, 0, 1\}$. -/
theorem piecewiseLinearBSplineMasks_eq :
    (bsplineMask1D 2 0 (-1) = 1 / 4 ∧ bsplineMask1D 2 0 0 = 1 / 2 ∧
      bsplineMask1D 2 0 1 = 1 / 4) ∧
    (bsplineMask1D 2 1 (-1) = Real.sqrt 2 / 4 ∧ bsplineMask1D 2 1 0 = 0 ∧
      bsplineMask1D 2 1 1 = -Real.sqrt 2 / 4) ∧
    (bsplineMask1D 2 2 (-1) = -1 / 4 ∧ bsplineMask1D 2 2 0 = 1 / 2 ∧
      bsplineMask1D 2 2 1 = -1 / 4) := by
  have hp2 :
      iterConv1D 2 avgFilter1D 0 = 1 ∧ iterConv1D 2 avgFilter1D 1 = 2 ∧
        iterConv1D 2 avgFilter1D 2 = 1 := by
    refine ⟨?_, ?_, ?_⟩ <;> (rw [iterConv1D_avgFilter1D_apply]; norm_num)
  have hpq :
      conv1D avgFilter1D diffFilter1D 0 = 1 ∧ conv1D avgFilter1D diffFilter1D 1 = 0 ∧
        conv1D avgFilter1D diffFilter1D 2 = -1 := by
    refine ⟨?_, ?_, ?_⟩ <;>
      (rw [conv1D_avgFilter1D_apply, diffFilter1D_apply, diffFilter1D_apply]; norm_num)
  have hq2 :
      iterConv1D 2 diffFilter1D 0 = 1 ∧ iterConv1D 2 diffFilter1D 1 = -2 ∧
        iterConv1D 2 diffFilter1D 2 = 1 := by
    refine ⟨?_, ?_, ?_⟩ <;>
      (rw [iterConv1D_succ, iterConv1D_succ, iterConv1D_zero, conv1D_dirac1D_right,
        conv1D_diffFilter1D_apply, diffFilter1D_apply, diffFilter1D_apply]; norm_num)
  have hidx1 : (-1 : ℤ) + ((2 / 2 : ℕ) : ℤ) = 0 := by norm_num
  have hidx2 : (0 : ℤ) + ((2 / 2 : ℕ) : ℤ) = 1 := by norm_num
  have hidx3 : (1 : ℤ) + ((2 / 2 : ℕ) : ℤ) = 2 := by norm_num
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · rw [bsplineMask1D_zero_apply, hidx1, hp2.1]; norm_num
  · rw [bsplineMask1D_zero_apply, hidx2, hp2.2.1]; norm_num
  · rw [bsplineMask1D_zero_apply, hidx3, hp2.2.2]; norm_num
  · rw [bsplineMask1D_ne_zero_apply 2 (by decide)]
    simp only [Fin.val_one, hidx1]
    rw [iterConv1D_succ, iterConv1D_succ, iterConv1D_zero, iterConv1D_zero,
      conv1D_dirac1D_right, conv1D_dirac1D_right, hpq.1]; norm_num; ring
  · rw [bsplineMask1D_ne_zero_apply 2 (by decide)]
    simp only [Fin.val_one, hidx2]
    rw [iterConv1D_succ, iterConv1D_succ, iterConv1D_zero, iterConv1D_zero,
      conv1D_dirac1D_right, conv1D_dirac1D_right, hpq.2.1]; norm_num
  · rw [bsplineMask1D_ne_zero_apply 2 (by decide)]
    simp only [Fin.val_one, hidx3]
    rw [iterConv1D_succ, iterConv1D_succ, iterConv1D_zero, iterConv1D_zero,
      conv1D_dirac1D_right, conv1D_dirac1D_right, hpq.2.2]; norm_num; ring
  · rw [bsplineMask1D_ne_zero_apply 2 (by decide)]
    simp only [Fin.val_two, Nat.sub_self, hidx1]
    rw [iterConv1D_zero, conv1D_dirac1D_left, hq2.1]; norm_num
  · rw [bsplineMask1D_ne_zero_apply 2 (by decide)]
    simp only [Fin.val_two, Nat.sub_self, hidx2]
    rw [iterConv1D_zero, conv1D_dirac1D_left, hq2.2.1]; norm_num
  · rw [bsplineMask1D_ne_zero_apply 2 (by decide)]
    simp only [Fin.val_two, Nat.sub_self, hidx3]
    rw [iterConv1D_zero, conv1D_dirac1D_left, hq2.2.2]; norm_num

/-! ### 3. Filter $\ell_1$-Norms and Low-Pass Difference Identity -/

theorem filter1DL1Norm_bsplineMask1D_zero (r : ℕ) :
    filter1DL1Norm (bsplineMask1D r 0) = 1 := by
  simp only [bsplineMask1D, Fin.val_zero, ↓reduceIte]
  rw [filter1DL1Norm_smul, filter1DL1Norm_shift1D, filter1DL1Norm_iterConv1D_avgFilter1D,
    abs_of_pos (zpow_pos (by norm_num) _), zpow_neg, zpow_natCast]
  exact inv_mul_cancel₀ (pow_ne_zero r two_ne_zero)

theorem filter1DL1Norm_bsplineMask1D_le (r : ℕ) (α : Fin (r + 1)) :
    filter1DL1Norm (bsplineMask1D r α) ≤ Real.sqrt (r.choose α.val) := by
  by_cases hα : α.val = 0
  · have hα0 : α = 0 := Fin.ext hα
    subst hα0
    rw [filter1DL1Norm_bsplineMask1D_zero]
    simp
  · simp only [bsplineMask1D, hα, ↓reduceIte]
    have hαle : α.val ≤ r := Nat.lt_succ_iff.mp α.isLt
    rw [filter1DL1Norm_smul, filter1DL1Norm_shift1D]
    have habs :
        |(-1 : ℝ) ^ (α.val + 1) * (2 : ℝ) ^ (-(r : ℤ)) * Real.sqrt (r.choose α.val)| =
          (2 : ℝ) ^ (-(r : ℤ)) * Real.sqrt (r.choose α.val) := by
      rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_pos (zpow_pos (by norm_num) _), abs_of_nonneg (Real.sqrt_nonneg _)]
    rw [habs]
    have hconv :
        filter1DL1Norm
            (conv1D (iterConv1D (r - α.val) avgFilter1D) (iterConv1D α.val diffFilter1D)) ≤
          (2 : ℝ) ^ r := by
      calc filter1DL1Norm
              (conv1D (iterConv1D (r - α.val) avgFilter1D) (iterConv1D α.val diffFilter1D))
          ≤ filter1DL1Norm (iterConv1D (r - α.val) avgFilter1D) *
              filter1DL1Norm (iterConv1D α.val diffFilter1D) :=
            filter1DL1Norm_conv1D_le _ _
        _ ≤ (2 : ℝ) ^ (r - α.val) * (2 : ℝ) ^ α.val := by
            rw [filter1DL1Norm_iterConv1D_avgFilter1D]
            exact mul_le_mul_of_nonneg_left
              ((filter1DL1Norm_iterConv1D_le α.val diffFilter1D).trans
                (by rw [filter1DL1Norm_diffFilter1D]))
              (pow_nonneg (by norm_num) _)
        _ = (2 : ℝ) ^ r := by rw [← pow_add, Nat.sub_add_cancel hαle]
    calc (2 : ℝ) ^ (-(r : ℤ)) * Real.sqrt (r.choose α.val) *
          filter1DL1Norm
            (conv1D (iterConv1D (r - α.val) avgFilter1D) (iterConv1D α.val diffFilter1D))
        ≤ (2 : ℝ) ^ (-(r : ℤ)) * Real.sqrt (r.choose α.val) * (2 : ℝ) ^ r :=
          mul_le_mul_of_nonneg_left hconv (by positivity)
      _ = ((2 : ℝ) ^ (-(r : ℤ)) * (2 : ℝ) ^ r) * Real.sqrt (r.choose α.val) := by ring
      _ = Real.sqrt (r.choose α.val) := by
          rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero r two_ne_zero), one_mul]

/-- The 2D low-pass B-spline filter has $\ell_1$-norm
$\|\mathbf{a}_{\mathbf{0}}\|_{\ell_1(\mathbb{Z}^2)} = 1$. -/
theorem filter2DL1Norm_bsplineMask2D_zero (r : ℕ) :
    filter2DL1Norm (bsplineMask2D r (0, 0)) = 1 := by
  rw [bsplineMask2D_def, filter2DL1Norm_tensorFilter, filter1DL1Norm_bsplineMask1D_zero, mul_one]

/-- Every 2D B-spline filter satisfies
$\|\mathbf{a}_{\boldsymbol{\alpha}}\|_{\ell_1(\mathbb{Z}^2)} \le
\sqrt{\binom{\mathbf{r}}{\boldsymbol{\alpha}}}$. -/
theorem filter2DL1Norm_bsplineMask2D_le (r : ℕ) (α : BandIdx r) :
    filter2DL1Norm (bsplineMask2D r α) ≤
      Real.sqrt ((r.choose α.1.val : ℝ) * (r.choose α.2.val : ℝ)) := by
  rw [bsplineMask2D_def, filter2DL1Norm_tensorFilter,
    Real.sqrt_mul (Nat.cast_nonneg _)]
  exact mul_le_mul (filter1DL1Norm_bsplineMask1D_le r α.1)
    (filter1DL1Norm_bsplineMask1D_le r α.2) (filter1DL1Norm_nonneg _) (Real.sqrt_nonneg _)

/-- Low-pass difference identity
$\mathbf{a}_0 \ast \mathbf{q} = r^{-1/2}\,\mathbf{p} \ast \mathbf{a}_1$ for $r \ge 1$. -/
theorem conv1D_bsplineMask1D_zero_diffFilter1D {r : ℕ} (hr : 1 ≤ r) :
    conv1D (bsplineMask1D r 0) diffFilter1D =
      (r : ℝ) ^ (-(1 / 2 : ℝ)) • conv1D avgFilter1D (bsplineMask1D r ⟨1, by omega⟩) := by
  refine eq_of_fourierSeries1D_eq fun ξ ↦ ?_
  rw [fourierSeries1D_conv1D, fourierSeries1D_smul, fourierSeries1D_conv1D,
    fourierSeries1D_bsplineMask1D_zero, fourierSeries1D_diffFilter1D,
    fourierSeries1D_avgFilter1D, fourierSeries1D_bsplineMask1D_ne_zero r (by simp)]
  have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hr_sqrt : (((r : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (Real.sqrt (r : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, Real.rpow_neg hrpos.le, ← Real.sqrt_eq_rpow,
      inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr hrpos), Complex.ofReal_one]
  have hcos :
      (Real.cos (ξ / 2) : ℂ) * ((Real.cos (ξ / 2) : ℂ) ^ (r - 1)) =
        (Real.cos (ξ / 2) : ℂ) ^ r := by
    conv_rhs => rw [← Nat.sub_add_cancel hr, pow_succ']
  simp only [Nat.choose_one_right, pow_one, neg_neg]
  calc (Complex.exp (-Complex.I * ((r % 2 : ℕ) : ℂ) * ξ / 2) * (Real.cos (ξ / 2) : ℂ) ^ r) *
        (2 * Complex.I * Complex.exp (-Complex.I * ξ / 2) * (Real.sin (ξ / 2) : ℂ))
      = 1 * Complex.I *
          (2 * Complex.exp (-Complex.I * ξ / 2) *
            (Complex.exp (-Complex.I * ((r % 2 : ℕ) : ℂ) * ξ / 2) *
              ((Real.cos (ξ / 2) : ℂ) * (Real.cos (ξ / 2) : ℂ) ^ (r - 1)) *
              (Real.sin (ξ / 2) : ℂ))) := by
        rw [hcos]; ring
    _ = (((r : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          (2 * Complex.exp (-Complex.I * ξ / 2) * (Real.cos (ξ / 2) : ℂ) *
            (Complex.I * Complex.exp (-Complex.I * ((r % 2 : ℕ) : ℂ) * ξ / 2) *
              (Real.sqrt (r : ℝ) : ℂ) * (Real.cos (ξ / 2) : ℂ) ^ (r - 1) *
              (Real.sin (ξ / 2) : ℂ))) := by
        rw [← hr_sqrt]; ring

private lemma conv2D_tensorFilter (a₁ a₂ b₁ b₂ : Filter1D) :
    conv2D (tensorFilter a₁ a₂) (tensorFilter b₁ b₂) =
      tensorFilter (conv1D a₁ b₁) (conv1D a₂ b₂) := by
  refine eq_of_fourierSeries2D_eq fun ξ₁ ξ₂ ↦ ?_
  simp only [fourierSeries2D_conv2D, fourierSeries2D_tensorFilter, fourierSeries1D_conv1D]
  ring

private lemma tensorFilter_smul_left (c : ℝ) (a b : Filter1D) :
    tensorFilter (c • a) b = c • tensorFilter a b := by
  ext k; simp [tensorFilter_apply, mul_assoc]

private lemma tensorFilter_smul_right (c : ℝ) (a b : Filter1D) :
    tensorFilter a (c • b) = c • tensorFilter a b := by
  ext k; simp [tensorFilter_apply]; ring

private lemma reflect2D_smul (c : ℝ) (a : Filter2D) :
    reflect2D (c • a) = c • reflect2D a := by
  ext k; simp [reflect2D_apply]

private lemma pconv_smul_left {N : ℕ} (c : ℝ) (a : Filter2D) (u : Grid N → ℝ) :
    pconv (c • a) u = c • pconv a u := by
  ext k
  rw [Pi.smul_apply, smul_eq_mul, pconv_eq_sum_of_support_subset (c • a) Finsupp.support_smul,
    pconv_eq_sum_support, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp [mul_assoc]

/-- Two-dimensional horizontal low-pass difference factorization. -/
theorem conv2D_reflect2D_bsplineMask2D_zero_diffFilter2D_e1 {r : ℕ} (hr : 1 ≤ r) :
    conv2D (reflect2D (bsplineMask2D r (0, 0))) (reflect2D diffFilter2D_e1) =
      (r : ℝ) ^ (-(1 / 2 : ℝ)) •
        conv2D (reflect2D (tensorFilter avgFilter1D dirac1D))
          (reflect2D (bsplineMask2D r (⟨1, by omega⟩, 0))) := by
  rw [← reflect2D_conv2D, ← reflect2D_conv2D, ← reflect2D_smul]
  congr 1
  rw [bsplineMask2D_def, diffFilter2D_e1_def, conv2D_tensorFilter,
    conv1D_bsplineMask1D_zero_diffFilter1D hr, conv1D_dirac1D_right,
    ← conv1D_dirac1D_left (bsplineMask1D r 0), tensorFilter_smul_left, ← conv2D_tensorFilter,
    ← bsplineMask2D_def r (⟨1, by omega⟩, 0)]

/-- Two-dimensional vertical low-pass difference factorization. -/
theorem conv2D_reflect2D_bsplineMask2D_zero_diffFilter2D_e2 {r : ℕ} (hr : 1 ≤ r) :
    conv2D (reflect2D (bsplineMask2D r (0, 0))) (reflect2D diffFilter2D_e2) =
      (r : ℝ) ^ (-(1 / 2 : ℝ)) •
        conv2D (reflect2D (tensorFilter dirac1D avgFilter1D))
          (reflect2D (bsplineMask2D r (0, ⟨1, by omega⟩))) := by
  rw [← reflect2D_conv2D, ← reflect2D_conv2D, ← reflect2D_smul]
  congr 1
  rw [bsplineMask2D_def, diffFilter2D_e2_def, conv2D_tensorFilter,
    conv1D_bsplineMask1D_zero_diffFilter1D hr, conv1D_dirac1D_right,
    ← conv1D_dirac1D_left (bsplineMask1D r 0), tensorFilter_smul_right, ← conv2D_tensorFilter,
    ← bsplineMask2D_def r (0, ⟨1, by omega⟩)]

theorem gridL1Norm_pconv_bsplineMask2D_zero_diffFilter2D_e1_le {r N : ℕ} (hr : 1 ≤ r)
    (u : Grid N → ℝ) :
    gridL1Norm
        (pconv (conv2D (reflect2D (bsplineMask2D r (0, 0))) (reflect2D diffFilter2D_e1)) u) ≤
      (2 / Real.sqrt (r : ℝ)) *
        gridL1Norm (waveletAnalysis (bsplineMask2D r) 0 (⟨1, by omega⟩, 0) u) := by
  have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  rw [conv2D_reflect2D_bsplineMask2D_zero_diffFilter2D_e1 hr, pconv_smul_left, gridL1Norm_smul,
    pconv_conv2D, waveletAnalysis_def, multilevelFilter_zero]
  have hnorm :
      filter2DL1Norm (reflect2D (tensorFilter avgFilter1D dirac1D)) = 2 := by
    rw [filter2DL1Norm_reflect2D, filter2DL1Norm_tensorFilter, filter1DL1Norm_avgFilter1D,
      filter1DL1Norm_dirac1D, mul_one]
  have habs : |(r : ℝ) ^ (-(1 / 2 : ℝ))| * 2 = 2 / Real.sqrt (r : ℝ) := by
    rw [abs_of_pos (Real.rpow_pos_of_pos hrpos _), Real.rpow_neg hrpos.le,
      ← Real.sqrt_eq_rpow, inv_mul_eq_div]
  calc |(r : ℝ) ^ (-(1 / 2 : ℝ))| *
        gridL1Norm
          (pconv (reflect2D (tensorFilter avgFilter1D dirac1D))
            (pconv (reflect2D (bsplineMask2D r (⟨1, by omega⟩, 0))) u))
      ≤ |(r : ℝ) ^ (-(1 / 2 : ℝ))| *
          (filter2DL1Norm (reflect2D (tensorFilter avgFilter1D dirac1D)) *
            gridL1Norm (pconv (reflect2D (bsplineMask2D r (⟨1, by omega⟩, 0))) u)) :=
        mul_le_mul_of_nonneg_left (gridL1Norm_pconv_le _ _) (abs_nonneg _)
    _ = (|(r : ℝ) ^ (-(1 / 2 : ℝ))| * 2) *
          gridL1Norm (pconv (reflect2D (bsplineMask2D r (⟨1, by omega⟩, 0))) u) := by
        rw [hnorm]; ring
    _ = (2 / Real.sqrt (r : ℝ)) *
          gridL1Norm (pconv (reflect2D (bsplineMask2D r (⟨1, by omega⟩, 0))) u) := by
        rw [habs]

theorem gridL1Norm_pconv_bsplineMask2D_zero_diffFilter2D_e2_le {r N : ℕ} (hr : 1 ≤ r)
    (u : Grid N → ℝ) :
    gridL1Norm
        (pconv (conv2D (reflect2D (bsplineMask2D r (0, 0))) (reflect2D diffFilter2D_e2)) u) ≤
      (2 / Real.sqrt (r : ℝ)) *
        gridL1Norm (waveletAnalysis (bsplineMask2D r) 0 (0, ⟨1, by omega⟩) u) := by
  have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  rw [conv2D_reflect2D_bsplineMask2D_zero_diffFilter2D_e2 hr, pconv_smul_left, gridL1Norm_smul,
    pconv_conv2D, waveletAnalysis_def, multilevelFilter_zero]
  have hnorm :
      filter2DL1Norm (reflect2D (tensorFilter dirac1D avgFilter1D)) = 2 := by
    rw [filter2DL1Norm_reflect2D, filter2DL1Norm_tensorFilter, filter1DL1Norm_dirac1D,
      filter1DL1Norm_avgFilter1D, one_mul]
  have habs : |(r : ℝ) ^ (-(1 / 2 : ℝ))| * 2 = 2 / Real.sqrt (r : ℝ) := by
    rw [abs_of_pos (Real.rpow_pos_of_pos hrpos _), Real.rpow_neg hrpos.le,
      ← Real.sqrt_eq_rpow, inv_mul_eq_div]
  calc |(r : ℝ) ^ (-(1 / 2 : ℝ))| *
        gridL1Norm
          (pconv (reflect2D (tensorFilter dirac1D avgFilter1D))
            (pconv (reflect2D (bsplineMask2D r (0, ⟨1, by omega⟩))) u))
      ≤ |(r : ℝ) ^ (-(1 / 2 : ℝ))| *
          (filter2DL1Norm (reflect2D (tensorFilter dirac1D avgFilter1D)) *
            gridL1Norm (pconv (reflect2D (bsplineMask2D r (0, ⟨1, by omega⟩))) u)) :=
        mul_le_mul_of_nonneg_left (gridL1Norm_pconv_le _ _) (abs_nonneg _)
    _ = (|(r : ℝ) ^ (-(1 / 2 : ℝ))| * 2) *
          gridL1Norm (pconv (reflect2D (bsplineMask2D r (0, ⟨1, by omega⟩))) u) := by
        rw [hnorm]; ring
    _ = (2 / Real.sqrt (r : ℝ)) *
          gridL1Norm (pconv (reflect2D (bsplineMask2D r (0, ⟨1, by omega⟩))) u) := by
        rw [habs]

/-! ### 4. Discrete Total Variation Bound (`Lemma 1`) -/

/-- Constant $C_{\mathbf{W}} = 6 \max_{\boldsymbol{\alpha} \in \mathbb{B}}
\sqrt{\binom{\mathbf{r}}{\boldsymbol{\alpha}}} \ge 6$ governing the total variation bound of
order-$r$ tensor-product B-spline wavelet frames. -/
noncomputable def bsplineTVConst (r : ℕ) : ℝ :=
  6 *
    (Finset.univ.sup' ⟨(0, 0), Finset.mem_univ _⟩ fun α : BandIdx r ↦
      if α = (0, 0) then 0 else Real.sqrt ((r.choose α.1.val : ℝ) * (r.choose α.2.val : ℝ)))

theorem bsplineTVConst_def (r : ℕ) :
    bsplineTVConst r =
      6 *
        (Finset.univ.sup' ⟨(0, 0), Finset.mem_univ _⟩ fun α : BandIdx r ↦
          if α = (0, 0) then 0 else
            Real.sqrt ((r.choose α.1.val : ℝ) * (r.choose α.2.val : ℝ))) := by
  rw [bsplineTVConst]

theorem six_mul_sqrt_choose_le_bsplineTVConst {r : ℕ} {α : BandIdx r} (hα : α ≠ (0, 0)) :
    6 * Real.sqrt ((r.choose α.1.val : ℝ) * (r.choose α.2.val : ℝ)) ≤ bsplineTVConst r := by
  rw [bsplineTVConst_def]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have hle := Finset.le_sup'
    (fun β : BandIdx r ↦
      if β = (0, 0) then 0 else Real.sqrt ((r.choose β.1.val : ℝ) * (r.choose β.2.val : ℝ)))
    (Finset.mem_univ α)
  rwa [ite_eq_right_iff.mpr fun h ↦ absurd h hα] at hle

theorem six_le_bsplineTVConst {r : ℕ} (hr : 1 ≤ r) : 6 ≤ bsplineTVConst r := by
  let e1 : BandIdx r := (⟨1, by omega⟩, 0)
  have he1 : e1 ≠ (0, 0) := by
    intro h; have h1 : (1 : ℕ) = 0 := congrArg (fun x : BandIdx r ↦ x.1.val) h; omega
  have hle := six_mul_sqrt_choose_le_bsplineTVConst he1
  have hval :
      6 * Real.sqrt ((r.choose e1.1.val : ℝ) * (r.choose e1.2.val : ℝ)) = 6 * Real.sqrt r := by
    simp [e1]
  have h1r : (1 : ℝ) ≤ Real.sqrt (r : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hr)
  linarith [hval ▸ hle]

theorem one_le_bsplineTVConst {r : ℕ} (hr : 1 ≤ r) : 1 ≤ bsplineTVConst r := by
  linarith [six_le_bsplineTVConst hr]

private lemma modEq_iff_eq_of_lt {N a b : ℕ} (ha : a < N) (hb : b < N) :
    (0 : ℤ) ≡ (a : ℤ) - (b : ℤ) [ZMOD N] ↔ a = b := by
  rw [Int.modEq_iff_dvd]
  constructor
  · rintro ⟨c, hc⟩
    have hN : (0 : ℤ) ≤ (N : ℤ) := Nat.cast_nonneg N
    have h1 : -(N : ℤ) < (a : ℤ) - (b : ℤ) := by omega
    have h2 : (a : ℤ) - (b : ℤ) < (N : ℤ) := by omega
    rcases lt_trichotomy c 0 with hlt | rfl | hgt
    · have hm := mul_le_mul_of_nonneg_left (by omega : c ≤ -1) hN; linarith
    · omega
    · have hm := mul_le_mul_of_nonneg_left (by omega : 1 ≤ c) hN; linarith
  · rintro rfl; simp

private lemma modEq_neg_one_iff_eq_succ_of_lt {N a b : ℕ} (ha : a + 1 < N) (hb : b < N) :
    (-1 : ℤ) ≡ (a : ℤ) - (b : ℤ) [ZMOD N] ↔ b = a + 1 := by
  rw [Int.modEq_iff_dvd]
  constructor
  · rintro ⟨c, hc⟩
    have hN : (0 : ℤ) ≤ (N : ℤ) := Nat.cast_nonneg N
    have h1 : -(N : ℤ) < (a : ℤ) - (b : ℤ) - (-1 : ℤ) := by omega
    have h2 : (a : ℤ) - (b : ℤ) - (-1 : ℤ) < (N : ℤ) := by omega
    rcases lt_trichotomy c 0 with hlt | rfl | hgt
    · have hm := mul_le_mul_of_nonneg_left (by omega : c ≤ -1) hN; linarith
    · omega
    · have hm := mul_le_mul_of_nonneg_left (by omega : 1 ≤ c) hN; linarith
  · rintro rfl; refine ⟨0, ?_⟩; push_cast; ring

private lemma pconv_reflect2D_diffFilter2D_e1_step {N : ℕ} {i : ℕ} (hi : i + 1 < N) (j : Fin N)
    (u : Grid N → ℝ) :
    pconv (reflect2D diffFilter2D_e1) u (⟨i, by omega⟩, j) =
      u (⟨i, by omega⟩, j) - u (⟨i + 1, hi⟩, j) := by
  have hsub : (reflect2D diffFilter2D_e1).support ⊆ ({(0, 0), (-1, 0)} : Finset (ℤ × ℤ)) := by
    intro m hm
    rw [Finsupp.mem_support_iff, reflect2D_apply, diffFilter2D_e1_def, tensorFilter_apply,
      diffFilter1D_apply, dirac1D_def, Finsupp.single_apply] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
    split_ifs at hm <;> simp_all
    omega
  rw [pconv_def]
  have hterm :
      ∀ n : Grid N,
        periodize2D N (reflect2D diffFilter2D_e1)
          ((i : ℤ) - (n.1 : ℤ), (j : ℤ) - (n.2 : ℤ)) * u n =
        (if n = (⟨i, by omega⟩, j) then u (⟨i, by omega⟩, j) else 0) +
        (if n = (⟨i + 1, hi⟩, j) then -u (⟨i + 1, hi⟩, j) else 0) := by
    intro n
    rw [periodize2D_def, Finset.sum_filter,
      Finset.sum_subset hsub (fun m _ hm ↦ by simp [Finsupp.notMem_support_iff.mp hm]),
      Finset.sum_pair (by decide)]
    have h0 :
        (((0 : ℤ) ≡ (i : ℤ) - (n.1 : ℤ) [ZMOD N]) ∧
          ((0 : ℤ) ≡ (j : ℤ) - (n.2 : ℤ) [ZMOD N])) ↔
        n = (⟨i, by omega⟩, j) := by
      rw [modEq_iff_eq_of_lt (by omega) n.1.isLt, modEq_iff_eq_of_lt j.isLt n.2.isLt,
        Prod.ext_iff, Fin.ext_iff, Fin.ext_iff]
      tauto
    have h1 :
        (((-1 : ℤ) ≡ (i : ℤ) - (n.1 : ℤ) [ZMOD N]) ∧
          ((0 : ℤ) ≡ (j : ℤ) - (n.2 : ℤ) [ZMOD N])) ↔
        n = (⟨i + 1, hi⟩, j) := by
      rw [modEq_neg_one_iff_eq_succ_of_lt hi n.1.isLt, modEq_iff_eq_of_lt j.isLt n.2.isLt,
        Prod.ext_iff, Fin.ext_iff, Fin.ext_iff]
      tauto
    have hv0 : reflect2D diffFilter2D_e1 (0, 0) = 1 := by
      simp [reflect2D_apply, diffFilter2D_e1_def, dirac1D_def]
    have hv1 : reflect2D diffFilter2D_e1 (-1, 0) = -1 := by
      simp [reflect2D_apply, diffFilter2D_e1_def, dirac1D_def]
    rw [hv0, hv1, add_mul]
    congr 1
    · by_cases hn : n = (⟨i, by omega⟩, j)
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd (h0.mpr hn) h,
          ite_eq_left_iff.mpr fun h ↦ absurd hn h, hn, one_mul]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd (h0.mp h) hn,
          ite_eq_right_iff.mpr fun h ↦ absurd h hn, zero_mul]
    · by_cases hn : n = (⟨i + 1, hi⟩, j)
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd (h1.mpr hn) h,
          ite_eq_left_iff.mpr fun h ↦ absurd hn h, hn, neg_one_mul]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd (h1.mp h) hn,
          ite_eq_right_iff.mpr fun h ↦ absurd h hn, zero_mul]
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

private lemma pconv_reflect2D_diffFilter2D_e2_step {N : ℕ} (i : Fin N) {j : ℕ} (hj : j + 1 < N)
    (u : Grid N → ℝ) :
    pconv (reflect2D diffFilter2D_e2) u (i, ⟨j, by omega⟩) =
      u (i, ⟨j, by omega⟩) - u (i, ⟨j + 1, hj⟩) := by
  have hsub : (reflect2D diffFilter2D_e2).support ⊆ ({(0, 0), (0, -1)} : Finset (ℤ × ℤ)) := by
    intro m hm
    rw [Finsupp.mem_support_iff, reflect2D_apply, diffFilter2D_e2_def, tensorFilter_apply,
      diffFilter1D_apply, dirac1D_def, Finsupp.single_apply] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
    split_ifs at hm <;> simp_all
    omega
  rw [pconv_def]
  have hterm :
      ∀ n : Grid N,
        periodize2D N (reflect2D diffFilter2D_e2)
          ((i : ℤ) - (n.1 : ℤ), (j : ℤ) - (n.2 : ℤ)) * u n =
        (if n = (i, ⟨j, by omega⟩) then u (i, ⟨j, by omega⟩) else 0) +
        (if n = (i, ⟨j + 1, hj⟩) then -u (i, ⟨j + 1, hj⟩) else 0) := by
    intro n
    rw [periodize2D_def, Finset.sum_filter,
      Finset.sum_subset hsub (fun m _ hm ↦ by simp [Finsupp.notMem_support_iff.mp hm]),
      Finset.sum_pair (by decide)]
    have h0 :
        (((0 : ℤ) ≡ (i : ℤ) - (n.1 : ℤ) [ZMOD N]) ∧
          ((0 : ℤ) ≡ (j : ℤ) - (n.2 : ℤ) [ZMOD N])) ↔
        n = (i, ⟨j, by omega⟩) := by
      rw [modEq_iff_eq_of_lt i.isLt n.1.isLt, modEq_iff_eq_of_lt (by omega) n.2.isLt,
        Prod.ext_iff, Fin.ext_iff, Fin.ext_iff]
      tauto
    have h1 :
        (((0 : ℤ) ≡ (i : ℤ) - (n.1 : ℤ) [ZMOD N]) ∧
          ((-1 : ℤ) ≡ (j : ℤ) - (n.2 : ℤ) [ZMOD N])) ↔
        n = (i, ⟨j + 1, hj⟩) := by
      rw [modEq_iff_eq_of_lt i.isLt n.1.isLt, modEq_neg_one_iff_eq_succ_of_lt hj n.2.isLt,
        Prod.ext_iff, Fin.ext_iff, Fin.ext_iff]
      tauto
    have hv0 : reflect2D diffFilter2D_e2 (0, 0) = 1 := by
      simp [reflect2D_apply, diffFilter2D_e2_def, dirac1D_def]
    have hv1 : reflect2D diffFilter2D_e2 (0, -1) = -1 := by
      simp [reflect2D_apply, diffFilter2D_e2_def, dirac1D_def]
    rw [hv0, hv1, add_mul]
    congr 1
    · by_cases hn : n = (i, ⟨j, by omega⟩)
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd (h0.mpr hn) h,
          ite_eq_left_iff.mpr fun h ↦ absurd hn h, hn, one_mul]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd (h0.mp h) hn,
          ite_eq_right_iff.mpr fun h ↦ absurd h hn, zero_mul]
    · by_cases hn : n = (i, ⟨j + 1, hj⟩)
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd (h1.mpr hn) h,
          ite_eq_left_iff.mpr fun h ↦ absurd hn h, hn, neg_one_mul]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd (h1.mp h) hn,
          ite_eq_right_iff.mpr fun h ↦ absurd h hn, zero_mul]
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

private lemma sum_range_sub_one_le_fin {N : ℕ} (f : Fin N → ℝ) (hf : ∀ x : Fin N, 0 ≤ f x) :
    (∑ x ∈ Finset.range (N - 1), if h : x < N then f ⟨x, h⟩ else 0) ≤ ∑ x : Fin N, f x := by
  let g : {x // x ∈ Finset.range (N - 1)} → Fin N :=
    fun x ↦ ⟨x.1, by have hx := Finset.mem_range.mp x.2; omega⟩
  have hginj : Function.Injective g := fun a b h ↦ Subtype.ext (Fin.ext_iff.mp h)
  have hattach :
      (∑ x ∈ Finset.range (N - 1), if h : x < N then f ⟨x, h⟩ else 0) =
        ∑ y ∈ (Finset.range (N - 1)).attach.image g, f y := by
    rw [Finset.sum_image (fun a _ b _ h ↦ hginj h), ← Finset.sum_attach]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hx : x.1 < N := by have h := Finset.mem_range.mp x.2; omega
    rw [dite_eq_left hx]
  rw [hattach]
  exact Finset.sum_le_univ_sum_of_nonneg hf

/-- Discrete total variation is bounded by the $\ell_1$-norms of the two periodic coordinate
difference convolutions. -/
theorem discreteTV_le_sum_pconv_diff {N : ℕ} (u : Grid N → ℝ) :
    discreteTV u ≤
      gridL1Norm (pconv (reflect2D diffFilter2D_e1) u) +
        gridL1Norm (pconv (reflect2D diffFilter2D_e2) u) := by
  rw [discreteTV_def]
  refine add_le_add ?_ ?_
  · rw [gridL1Norm_def, Fintype.sum_prod_type]
    have hcol :
        ∀ j : Fin N,
          (∑ i ∈ Finset.range (N - 1),
            if h1 : i + 1 < N then |u (⟨i + 1, h1⟩, j) - u (⟨i, by omega⟩, j)| else 0) ≤
          ∑ i : Fin N, |pconv (reflect2D diffFilter2D_e1) u (i, j)| := by
      intro j
      have hterm :
          ∀ i ∈ Finset.range (N - 1),
            (if h1 : i + 1 < N then |u (⟨i + 1, h1⟩, j) - u (⟨i, by omega⟩, j)| else 0) =
            if h : i < N then |pconv (reflect2D diffFilter2D_e1) u (⟨i, h⟩, j)| else 0 := by
        intro i hi
        rw [Finset.mem_range] at hi
        have h1 : i + 1 < N := by omega
        have h0 : i < N := by omega
        rw [dite_eq_left h1, dite_eq_left h0, pconv_reflect2D_diffFilter2D_e1_step h1 j u,
          abs_sub_comm]
      rw [Finset.sum_congr rfl hterm]
      exact sum_range_sub_one_le_fin (fun i : Fin N ↦ |pconv (reflect2D diffFilter2D_e1) u (i, j)|)
        (fun _ ↦ abs_nonneg _)
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun j _ ↦ hcol j
  · rw [gridL1Norm_def, Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hterm :
        ∀ j ∈ Finset.range (N - 1),
          (if h2 : j + 1 < N then |u (i, ⟨j + 1, h2⟩) - u (i, ⟨j, by omega⟩)| else 0) =
          if h : j < N then |pconv (reflect2D diffFilter2D_e2) u (i, ⟨j, h⟩)| else 0 := by
      intro j hj
      rw [Finset.mem_range] at hj
      have h2 : j + 1 < N := by omega
      have h0 : j < N := by omega
      rw [dite_eq_left h2, dite_eq_left h0, pconv_reflect2D_diffFilter2D_e2_step i h2 u,
        abs_sub_comm]
    rw [Finset.sum_congr rfl hterm]
    exact sum_range_sub_one_le_fin (fun j : Fin N ↦ |pconv (reflect2D diffFilter2D_e2) u (i, j)|)
      (fun _ ↦ abs_nonneg _)

private lemma sum_highpass_add_zero {r : ℕ} {M : Type*} [AddCommMonoid M]
    (f : BandIdx r → M) :
    (∑ α : BandIdx r with α ≠ (0, 0), f α) + f (0, 0) = ∑ α : BandIdx r, f α := by
  have hmem : ((0 : Fin (r + 1)), (0 : Fin (r + 1))) ∈ (Finset.univ : Finset (BandIdx r)) :=
    Finset.mem_univ _
  have hfilt :
      Finset.filter (fun α : BandIdx r ↦ α ≠ (0, 0)) Finset.univ =
        Finset.univ.erase (0, 0) := by
    ext α; simp [and_comm]
  rw [hfilt, add_comm, Finset.add_sum_erase _ f hmem]

private lemma gridL1Norm_finset_sum_le {ι : Type*} {N : ℕ} (s : Finset ι)
    (f : ι → Grid N → ℝ) :
    gridL1Norm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, gridL1Norm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (gridL1Norm_add_le _ _).trans (add_le_add_right ih _)

/-- Discrete total variation domination: for any tensor-product B-spline
wavelet frame transform of order $r \ge 1$ with $L \ge 1$ decomposition levels, the discrete
total variation of every image $\mathbf{u} \in \mathbb{R}^{\boldsymbol{\Omega}}$ satisfies
$\|\nabla \mathbf{u}\|_1 \le C_{\mathbf{W}} \|\mathbf{W}\mathbf{u}\|_1$ with
$C_{\mathbf{W}} \ge 1$ independent of $|\boldsymbol{\Omega}|$ and $L$. -/
theorem lemma1_discreteTV_le_waveletL1Norm {r N L : ℕ} (hr : 1 ≤ r) (hL : 1 ≤ L)
    (u : Grid N → ℝ) :
    discreteTV u ≤ bsplineTVConst r * waveletL1Norm (bsplineMask2D r) L u := by
  have huep := bsplineMask2D_isUEP2D hr
  have hdecomp :
      ∀ q : Filter2D,
        pconv (reflect2D q) u =
          ∑ α : BandIdx r,
            pconv (bsplineMask2D r α)
              (pconv (conv2D (reflect2D (bsplineMask2D r α)) (reflect2D q)) u) := by
    intro q
    calc pconv (reflect2D q) u
        = pconv (conv2D dirac2D (reflect2D q)) u := by rw [conv2D_dirac2D_left]
      _ = pconv
            (conv2D (∑ α : BandIdx r, conv2D (bsplineMask2D r α) (reflect2D (bsplineMask2D r α)))
              (reflect2D q)) u := by
          rw [huep.sum_conv_reflect_eq_dirac]
      _ = pconv
            (∑ α : BandIdx r,
              conv2D (bsplineMask2D r α)
                (conv2D (reflect2D (bsplineMask2D r α)) (reflect2D q))) u := by
          congr 1
          refine eq_of_fourierSeries2D_eq fun ξ₁ ξ₂ ↦ ?_
          simp only [fourierSeries2D_conv2D, fourierSeries2D_finset_sum, Finset.sum_mul, mul_assoc]
      _ = ∑ α : BandIdx r,
            pconv (conv2D (bsplineMask2D r α)
              (conv2D (reflect2D (bsplineMask2D r α)) (reflect2D q))) u :=
          pconv_finset_sum_left _ _ u
      _ = ∑ α : BandIdx r,
            pconv (bsplineMask2D r α)
              (pconv (conv2D (reflect2D (bsplineMask2D r α)) (reflect2D q)) u) :=
          Finset.sum_congr rfl fun α _ ↦ pconv_conv2D _ _ u
  have hhigh_bound :
      ∀ (q : Filter2D) (hq : filter2DL1Norm (reflect2D q) = 2) (α : BandIdx r),
        filter2DL1Norm (bsplineMask2D r α) *
            gridL1Norm (pconv (conv2D (reflect2D (bsplineMask2D r α)) (reflect2D q)) u) ≤
          2 * Real.sqrt ((r.choose α.1.val : ℝ) * (r.choose α.2.val : ℝ)) *
            gridL1Norm (waveletAnalysis (bsplineMask2D r) 0 α u) := by
    intro q hq α
    have hinner :
        gridL1Norm (pconv (conv2D (reflect2D (bsplineMask2D r α)) (reflect2D q)) u) ≤
          2 * gridL1Norm (waveletAnalysis (bsplineMask2D r) 0 α u) := by
      rw [conv2D_comm, pconv_conv2D, waveletAnalysis_def, multilevelFilter_zero]
      calc gridL1Norm
              (pconv (reflect2D q) (pconv (reflect2D (bsplineMask2D r α)) u))
          ≤ filter2DL1Norm (reflect2D q) *
              gridL1Norm (pconv (reflect2D (bsplineMask2D r α)) u) :=
            gridL1Norm_pconv_le _ _
        _ = 2 * gridL1Norm (pconv (reflect2D (bsplineMask2D r α)) u) := by rw [hq]
    calc filter2DL1Norm (bsplineMask2D r α) *
          gridL1Norm (pconv (conv2D (reflect2D (bsplineMask2D r α)) (reflect2D q)) u)
        ≤ Real.sqrt ((r.choose α.1.val : ℝ) * (r.choose α.2.val : ℝ)) *
            (2 * gridL1Norm (waveletAnalysis (bsplineMask2D r) 0 α u)) :=
          mul_le_mul (filter2DL1Norm_bsplineMask2D_le r α) hinner
            (gridL1Norm_nonneg _) (Real.sqrt_nonneg _)
      _ = 2 * Real.sqrt ((r.choose α.1.val : ℝ) * (r.choose α.2.val : ℝ)) *
            gridL1Norm (waveletAnalysis (bsplineMask2D r) 0 α u) := by ring
  have hq_norm1 : filter2DL1Norm (reflect2D diffFilter2D_e1) = 2 := by
    rw [filter2DL1Norm_reflect2D, filter2DL1Norm_diffFilter2D_e1]
  have hq_norm2 : filter2DL1Norm (reflect2D diffFilter2D_e2) = 2 := by
    rw [filter2DL1Norm_reflect2D, filter2DL1Norm_diffFilter2D_e2]
  let S1 : ℝ :=
    ∑ α : BandIdx r with α ≠ (0, 0),
      2 * Real.sqrt ((r.choose α.1.val : ℝ) * (r.choose α.2.val : ℝ)) *
        gridL1Norm (waveletAnalysis (bsplineMask2D r) 0 α u)
  have hbound1 :
      gridL1Norm (pconv (reflect2D diffFilter2D_e1) u) ≤
        S1 + (2 / Real.sqrt (r : ℝ)) *
          gridL1Norm (waveletAnalysis (bsplineMask2D r) 0 (⟨1, by omega⟩, 0) u) := by
    rw [hdecomp diffFilter2D_e1]
    calc gridL1Norm
            (∑ α : BandIdx r,
              pconv (bsplineMask2D r α)
                (pconv (conv2D (reflect2D (bsplineMask2D r α)) (reflect2D diffFilter2D_e1)) u))
        ≤ ∑ α : BandIdx r,
            gridL1Norm
              (pconv (bsplineMask2D r α)
                (pconv (conv2D (reflect2D (bsplineMask2D r α)) (reflect2D diffFilter2D_e1)) u)) :=
          gridL1Norm_finset_sum_le _ _
      _ ≤ ∑ α : BandIdx r,
            filter2DL1Norm (bsplineMask2D r α) *
              gridL1Norm
                (pconv (conv2D (reflect2D (bsplineMask2D r α)) (reflect2D diffFilter2D_e1)) u) :=
          Finset.sum_le_sum fun α _ ↦ gridL1Norm_pconv_le _ _
      _ = (∑ α : BandIdx r with α ≠ (0, 0),
            filter2DL1Norm (bsplineMask2D r α) *
              gridL1Norm
                (pconv (conv2D (reflect2D (bsplineMask2D r α)) (reflect2D diffFilter2D_e1)) u)) +
          filter2DL1Norm (bsplineMask2D r (0, 0)) *
            gridL1Norm
              (pconv (conv2D (reflect2D (bsplineMask2D r (0, 0)))
                (reflect2D diffFilter2D_e1)) u) :=
          (sum_highpass_add_zero _).symm
      _ ≤ S1 +
          (2 / Real.sqrt (r : ℝ)) *
            gridL1Norm (waveletAnalysis (bsplineMask2D r) 0 (⟨1, by omega⟩, 0) u) := by
          refine add_le_add (Finset.sum_le_sum fun α _ ↦ hhigh_bound diffFilter2D_e1 hq_norm1 α) ?_
          rw [filter2DL1Norm_bsplineMask2D_zero, one_mul]
          exact gridL1Norm_pconv_bsplineMask2D_zero_diffFilter2D_e1_le hr u
  have hbound2 :
      gridL1Norm (pconv (reflect2D diffFilter2D_e2) u) ≤
        S1 + (2 / Real.sqrt (r : ℝ)) *
          gridL1Norm (waveletAnalysis (bsplineMask2D r) 0 (0, ⟨1, by omega⟩) u) := by
    rw [hdecomp diffFilter2D_e2]
    calc gridL1Norm
            (∑ α : BandIdx r,
              pconv (bsplineMask2D r α)
                (pconv (conv2D (reflect2D (bsplineMask2D r α)) (reflect2D diffFilter2D_e2)) u))
        ≤ ∑ α : BandIdx r,
            gridL1Norm
              (pconv (bsplineMask2D r α)
                (pconv (conv2D (reflect2D (bsplineMask2D r α)) (reflect2D diffFilter2D_e2)) u)) :=
          gridL1Norm_finset_sum_le _ _
      _ ≤ ∑ α : BandIdx r,
            filter2DL1Norm (bsplineMask2D r α) *
              gridL1Norm
                (pconv (conv2D (reflect2D (bsplineMask2D r α)) (reflect2D diffFilter2D_e2)) u) :=
          Finset.sum_le_sum fun α _ ↦ gridL1Norm_pconv_le _ _
      _ = (∑ α : BandIdx r with α ≠ (0, 0),
            filter2DL1Norm (bsplineMask2D r α) *
              gridL1Norm
                (pconv (conv2D (reflect2D (bsplineMask2D r α)) (reflect2D diffFilter2D_e2)) u)) +
          filter2DL1Norm (bsplineMask2D r (0, 0)) *
            gridL1Norm
              (pconv (conv2D (reflect2D (bsplineMask2D r (0, 0)))
                (reflect2D diffFilter2D_e2)) u) :=
          (sum_highpass_add_zero _).symm
      _ ≤ S1 +
          (2 / Real.sqrt (r : ℝ)) *
            gridL1Norm (waveletAnalysis (bsplineMask2D r) 0 (0, ⟨1, by omega⟩) u) := by
          refine add_le_add (Finset.sum_le_sum fun α _ ↦ hhigh_bound diffFilter2D_e2 hq_norm2 α) ?_
          rw [filter2DL1Norm_bsplineMask2D_zero, one_mul]
          exact gridL1Norm_pconv_bsplineMask2D_zero_diffFilter2D_e2_le hr u
  have h1r : (1 : ℝ) ≤ Real.sqrt (r : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hr)
  have h2div : 2 / Real.sqrt (r : ℝ) ≤ 2 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  let e1 : BandIdx r := (⟨1, by omega⟩, 0)
  let e2 : BandIdx r := (0, ⟨1, by omega⟩)
  have he1 : e1 ≠ (0, 0) := by
    intro h; have h1 : (1 : ℕ) = 0 := congrArg (fun x : BandIdx r ↦ x.1.val) h; omega
  have he2 : e2 ≠ (0, 0) := by
    intro h; have h1 : (1 : ℕ) = 0 := congrArg (fun x : BandIdx r ↦ x.2.val) h; omega
  have he12 : e1 ≠ e2 := by
    intro h; have h1 : (1 : ℕ) = 0 := congrArg (fun x : BandIdx r ↦ x.1.val) h; omega
  let termFn : BandIdx r → ℝ := fun α ↦
    2 * Real.sqrt ((r.choose α.1.val : ℝ) * (r.choose α.2.val : ℝ)) *
      gridL1Norm (waveletAnalysis (bsplineMask2D r) 0 α u)
  have hterm_e1_le :
      (2 / Real.sqrt (r : ℝ)) * gridL1Norm (waveletAnalysis (bsplineMask2D r) 0 e1 u) ≤
        termFn e1 := by
    dsimp [termFn]
    refine mul_le_mul_of_nonneg_right ?_ (gridL1Norm_nonneg _)
    have hsqrt_e1 :
        Real.sqrt ((r.choose e1.1.val : ℝ) * (r.choose e1.2.val : ℝ)) = Real.sqrt r := by simp [e1]
    rw [hsqrt_e1]; linarith
  have hterm_e2_le :
      (2 / Real.sqrt (r : ℝ)) * gridL1Norm (waveletAnalysis (bsplineMask2D r) 0 e2 u) ≤
        termFn e2 := by
    dsimp [termFn]
    refine mul_le_mul_of_nonneg_right ?_ (gridL1Norm_nonneg _)
    have hsqrt_e2 :
        Real.sqrt ((r.choose e2.1.val : ℝ) * (r.choose e2.2.val : ℝ)) = Real.sqrt r := by simp [e2]
    rw [hsqrt_e2]; linarith
  have he12_le :
      (2 / Real.sqrt (r : ℝ)) * gridL1Norm (waveletAnalysis (bsplineMask2D r) 0 e1 u) +
        (2 / Real.sqrt (r : ℝ)) * gridL1Norm (waveletAnalysis (bsplineMask2D r) 0 e2 u) ≤
      S1 := by
    have hsub12 :
        ({e1, e2} : Finset (BandIdx r)) ⊆
          Finset.univ.filter (fun α : BandIdx r ↦ α ≠ (0, 0)) := by
      intro α hα
      simp only [Finset.mem_insert, Finset.mem_singleton] at hα
      rcases hα with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ e1, he1⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ e2, he2⟩
    have hpair_le : termFn e1 + termFn e2 ≤ S1 := by
      have hsum_pair :
          ∑ α ∈ ({e1, e2} : Finset (BandIdx r)), termFn α = termFn e1 + termFn e2 :=
        Finset.sum_pair he12
      rw [← hsum_pair]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub12
        (fun α _ _ ↦ mul_nonneg (by positivity) (gridL1Norm_nonneg _))
    linarith [hterm_e1_le, hterm_e2_le]
  have hsum6 :
      (∑ α : BandIdx r with α ≠ (0, 0),
        6 * Real.sqrt ((r.choose α.1.val : ℝ) * (r.choose α.2.val : ℝ)) *
          gridL1Norm (waveletAnalysis (bsplineMask2D r) 0 α u)) = 3 * S1 := by
    dsimp [S1]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun α _ ↦ by ring
  have hlevel0 :
      (∑ α : BandIdx r with α ≠ (0, 0),
        gridL1Norm (waveletAnalysis (bsplineMask2D r) 0 α u)) ≤
      waveletL1Norm (bsplineMask2D r) L u := by
    rw [waveletL1Norm_def, Finset.sum_comm]
    have hswap :
        (∑ l ∈ Finset.range L, ∑ k : Grid N, ∑ α : BandIdx r with α ≠ (0, 0),
          |waveletAnalysis (bsplineMask2D r) l α u k|) =
        ∑ l ∈ Finset.range L, ∑ α : BandIdx r with α ≠ (0, 0),
          gridL1Norm (waveletAnalysis (bsplineMask2D r) l α u) := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [gridL1Norm_def]
    rw [hswap]
    exact Finset.single_le_sum
      (f := fun l ↦ ∑ α : BandIdx r with α ≠ (0, 0),
        gridL1Norm (waveletAnalysis (bsplineMask2D r) l α u))
      (fun l _ ↦ Finset.sum_nonneg fun α _ ↦ gridL1Norm_nonneg _)
      (Finset.mem_range.mpr hL)
  calc discreteTV u
      ≤ gridL1Norm (pconv (reflect2D diffFilter2D_e1) u) +
          gridL1Norm (pconv (reflect2D diffFilter2D_e2) u) :=
        discreteTV_le_sum_pconv_diff u
    _ ≤ (S1 + (2 / Real.sqrt (r : ℝ)) * gridL1Norm (waveletAnalysis (bsplineMask2D r) 0 e1 u)) +
        (S1 + (2 / Real.sqrt (r : ℝ)) * gridL1Norm (waveletAnalysis (bsplineMask2D r) 0 e2 u)) :=
        add_le_add hbound1 hbound2
    _ ≤ 3 * S1 := by linarith [he12_le]
    _ = ∑ α : BandIdx r with α ≠ (0, 0),
          6 * Real.sqrt ((r.choose α.1.val : ℝ) * (r.choose α.2.val : ℝ)) *
            gridL1Norm (waveletAnalysis (bsplineMask2D r) 0 α u) := hsum6.symm
    _ ≤ ∑ α : BandIdx r with α ≠ (0, 0),
          bsplineTVConst r * gridL1Norm (waveletAnalysis (bsplineMask2D r) 0 α u) := by
        refine Finset.sum_le_sum fun α hα ↦ ?_
        have hαne : α ≠ (0, 0) := (Finset.mem_filter.mp hα).2
        exact mul_le_mul_of_nonneg_right
          (six_mul_sqrt_choose_le_bsplineTVConst hαne) (gridL1Norm_nonneg _)
    _ = bsplineTVConst r *
          ∑ α : BandIdx r with α ≠ (0, 0),
            gridL1Norm (waveletAnalysis (bsplineMask2D r) 0 α u) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ bsplineTVConst r * waveletL1Norm (bsplineMask2D r) L u :=
        mul_le_mul_of_nonneg_left hlevel0 (by linarith [one_le_bsplineTVConst hr])

end Papers.arxiv_2208_10416

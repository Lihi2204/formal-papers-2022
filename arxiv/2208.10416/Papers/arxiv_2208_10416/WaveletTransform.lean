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
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Discrete Wavelet Frame Transforms and the Unitary Extension Principle

One- and two-dimensional discrete-time Fourier series of finitely supported masks, the Unitary
Extension Principle (UEP) and its preservation under tensor products, Fourier inversion and the
spatial UEP partition identity, discrete $\ell_1$ filter norms and Young's inequality for
periodic convolutions, adjointness of analysis and synthesis operators, and multi-level perfect
reconstruction under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2208_10416.fourierSeries1D`, `Papers.arxiv_2208_10416.fourierSeries2D`:
  discrete-time Fourier series of finitely supported 1D and 2D filters.
* `Papers.arxiv_2208_10416.IsUEP1D`, `Papers.arxiv_2208_10416.IsUEP2D`,
  `Papers.arxiv_2208_10416.IsUEP1D.tensorProduct`: 1D and 2D Unitary Extension Principle and
  closure under 2D tensor-product filter construction.
* `Papers.arxiv_2208_10416.dirac1D`, `Papers.arxiv_2208_10416.dirac2D`,
  `Papers.arxiv_2208_10416.IsUEP2D.sum_conv_reflect_eq_dirac`: discrete Dirac filters and the
  spatial UEP identity $\sum_{\boldsymbol{\alpha}} \mathbf{a}_{\boldsymbol{\alpha}} \ast
  \mathbf{a}_{\boldsymbol{\alpha}}[-\cdot] = \boldsymbol{\delta}$.
* `Papers.arxiv_2208_10416.filter1DL1Norm`, `Papers.arxiv_2208_10416.filter2DL1Norm`,
  `Papers.arxiv_2208_10416.gridL1Norm_pconv_le`, `Papers.arxiv_2208_10416.pconv_conv2D`,
  `Papers.arxiv_2208_10416.pconv_dirac2D`: discrete filter $\ell_1$-norms, periodic Young's
  inequality, and convolution algebra on `Grid N`.
* `Papers.arxiv_2208_10416.inner_pconv_reflect`,
  `Papers.arxiv_2208_10416.IsUEP2D.singleLevel_perfect_recon`,
  `Papers.arxiv_2208_10416.IsUEP2D.waveletSynthesis_waveletAnalysis_eq`,
  `Papers.arxiv_2208_10416.IsUEP2D.parseval_gridL2NormSq`: periodic adjointness, single-level
  and multi-level perfect reconstruction $\mathbf{W}^T \mathbf{W} \mathbf{u} = \mathbf{u}$, and
  discrete Parseval tight-frame energy conservation.

## Source correspondence

* `FrameApproximation_ArXiv.tex` (`arXiv:2208.10416`):
  - Fourier series of masks and Eq. `\label{UEP}`, tensor-product masks (Section 2.1,
    lines 668–702).
  - Cascade filters `\label{FilterDefinition}`, periodized convolution `\label{ConvolutionMeaning}`,
    fast framelet transform `\label{Decomposition}`, and perfect reconstruction
    `\label{PerfectRecon}` (Section 2.1, lines 704–734).
  - Spatial UEP identity and discrete Young's inequality step `\label{IntermediateResult}`
    (Section 3.2, lines 1277–1291).

## Formalization Notes

None.
-/

public section

open Finset

namespace Papers.arxiv_2208_10416

/-! ### 1. Discrete-Time Fourier Series of 1D and 2D Filters -/

/-- Discrete-time Fourier series $\widehat{\mathbf{a}}(\xi) =
\sum_{k \in \mathbb{Z}} \mathbf{a}[k]\,e^{-i \xi k}$ of a finitely supported 1D filter. -/
noncomputable def fourierSeries1D (a : Filter1D) (ξ : ℝ) : ℂ :=
  ∑ k ∈ a.support, (a k : ℂ) * Complex.exp (-Complex.I * ξ * k)

theorem fourierSeries1D_def (a : Filter1D) (ξ : ℝ) :
    fourierSeries1D a ξ =
      ∑ k ∈ a.support, (a k : ℂ) * Complex.exp (-Complex.I * ξ * k) := by rfl

/-- Discrete-time Fourier series $\widehat{\mathbf{a}}(\xi_1, \xi_2) =
\sum_{\mathbf{k} \in \mathbb{Z}^2} \mathbf{a}[\mathbf{k}]\,e^{-i(\xi_1 k_1 + \xi_2 k_2)}$ of a
finitely supported 2D filter. -/
noncomputable def fourierSeries2D (a : Filter2D) (ξ₁ ξ₂ : ℝ) : ℂ :=
  ∑ k ∈ a.support, (a k : ℂ) * Complex.exp (-Complex.I * (ξ₁ * k.1 + ξ₂ * k.2))

theorem fourierSeries2D_def (a : Filter2D) (ξ₁ ξ₂ : ℝ) :
    fourierSeries2D a ξ₁ ξ₂ =
      ∑ k ∈ a.support, (a k : ℂ) * Complex.exp (-Complex.I * (ξ₁ * k.1 + ξ₂ * k.2)) := by rfl

theorem fourierSeries1D_eq_sum_of_support_subset {s : Finset ℤ} (a : Filter1D)
    (hs : a.support ⊆ s) (ξ : ℝ) :
    fourierSeries1D a ξ = ∑ k ∈ s, (a k : ℂ) * Complex.exp (-Complex.I * ξ * k) := by
  rw [fourierSeries1D_def]
  exact Finset.sum_subset hs fun k _ hk ↦ by simp [Finsupp.notMem_support_iff.mp hk]

theorem fourierSeries2D_eq_sum_of_support_subset {s : Finset (ℤ × ℤ)} (a : Filter2D)
    (hs : a.support ⊆ s) (ξ₁ ξ₂ : ℝ) :
    fourierSeries2D a ξ₁ ξ₂ =
      ∑ k ∈ s, (a k : ℂ) * Complex.exp (-Complex.I * (ξ₁ * k.1 + ξ₂ * k.2)) := by
  rw [fourierSeries2D_def]
  exact Finset.sum_subset hs fun k _ hk ↦ by simp [Finsupp.notMem_support_iff.mp hk]

@[simp, grind =]
theorem fourierSeries1D_zero (ξ : ℝ) : fourierSeries1D 0 ξ = 0 := by simp [fourierSeries1D_def]

@[simp, grind =]
theorem fourierSeries2D_zero (ξ₁ ξ₂ : ℝ) : fourierSeries2D 0 ξ₁ ξ₂ = 0 := by
  simp [fourierSeries2D_def]

@[simp, grind =]
theorem fourierSeries1D_single (k : ℤ) (c : ℝ) (ξ : ℝ) :
    fourierSeries1D (Finsupp.single k c) ξ = (c : ℂ) * Complex.exp (-Complex.I * ξ * k) := by
  rw [fourierSeries1D_eq_sum_of_support_subset (Finsupp.single k c) Finsupp.support_single_subset]
  simp

@[simp, grind =]
theorem fourierSeries2D_single (k : ℤ × ℤ) (c : ℝ) (ξ₁ ξ₂ : ℝ) :
    fourierSeries2D (Finsupp.single k c) ξ₁ ξ₂ =
      (c : ℂ) * Complex.exp (-Complex.I * (ξ₁ * k.1 + ξ₂ * k.2)) := by
  rw [fourierSeries2D_eq_sum_of_support_subset (Finsupp.single k c) Finsupp.support_single_subset]
  simp

theorem fourierSeries1D_add (a b : Filter1D) (ξ : ℝ) :
    fourierSeries1D (a + b) ξ = fourierSeries1D a ξ + fourierSeries1D b ξ := by
  classical
  rw [fourierSeries1D_eq_sum_of_support_subset (a + b) Finsupp.support_add,
    fourierSeries1D_eq_sum_of_support_subset a Finset.subset_union_left,
    fourierSeries1D_eq_sum_of_support_subset b Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [add_mul]

theorem fourierSeries2D_add (a b : Filter2D) (ξ₁ ξ₂ : ℝ) :
    fourierSeries2D (a + b) ξ₁ ξ₂ = fourierSeries2D a ξ₁ ξ₂ + fourierSeries2D b ξ₁ ξ₂ := by
  classical
  rw [fourierSeries2D_eq_sum_of_support_subset (a + b) Finsupp.support_add,
    fourierSeries2D_eq_sum_of_support_subset a Finset.subset_union_left,
    fourierSeries2D_eq_sum_of_support_subset b Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [add_mul]

theorem fourierSeries1D_smul (c : ℝ) (a : Filter1D) (ξ : ℝ) :
    fourierSeries1D (c • a) ξ = (c : ℂ) * fourierSeries1D a ξ := by
  rw [fourierSeries1D_eq_sum_of_support_subset (c • a) Finsupp.support_smul,
    fourierSeries1D_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [mul_assoc]

theorem fourierSeries2D_smul (c : ℝ) (a : Filter2D) (ξ₁ ξ₂ : ℝ) :
    fourierSeries2D (c • a) ξ₁ ξ₂ = (c : ℂ) * fourierSeries2D a ξ₁ ξ₂ := by
  rw [fourierSeries2D_eq_sum_of_support_subset (c • a) Finsupp.support_smul,
    fourierSeries2D_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [mul_assoc]

theorem fourierSeries1D_finset_sum {ι : Type*} (s : Finset ι) (a : ι → Filter1D) (ξ : ℝ) :
    fourierSeries1D (∑ i ∈ s, a i) ξ = ∑ i ∈ s, fourierSeries1D (a i) ξ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, fourierSeries1D_add, ih]

theorem fourierSeries2D_finset_sum {ι : Type*} (s : Finset ι) (a : ι → Filter2D) (ξ₁ ξ₂ : ℝ) :
    fourierSeries2D (∑ i ∈ s, a i) ξ₁ ξ₂ = ∑ i ∈ s, fourierSeries2D (a i) ξ₁ ξ₂ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, fourierSeries2D_add, ih]

private lemma support_tensorFilter_subset (a₁ a₂ : Filter1D) :
    (tensorFilter a₁ a₂).support ⊆ a₁.support ×ˢ a₂.support := by
  intro k hk
  rw [Finsupp.mem_support_iff, tensorFilter_apply] at hk
  rcases mul_ne_zero_iff.mp hk with ⟨h1, h2⟩
  exact Finset.mem_product.mpr ⟨Finsupp.mem_support_iff.mpr h1, Finsupp.mem_support_iff.mpr h2⟩

/-- The 2D Fourier series of a tensor-product filter factors as the product of the 1D Fourier
series. -/
theorem fourierSeries2D_tensorFilter (a₁ a₂ : Filter1D) (ξ₁ ξ₂ : ℝ) :
    fourierSeries2D (tensorFilter a₁ a₂) ξ₁ ξ₂ =
      fourierSeries1D a₁ ξ₁ * fourierSeries1D a₂ ξ₂ := by
  rw [fourierSeries2D_eq_sum_of_support_subset _ (support_tensorFilter_subset a₁ a₂),
    fourierSeries1D_def, fourierSeries1D_def, Finset.sum_product, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
  have hexp : Complex.exp (-Complex.I * (ξ₁ * k₁ + ξ₂ * k₂)) =
      Complex.exp (-Complex.I * ξ₁ * k₁) * Complex.exp (-Complex.I * ξ₂ * k₂) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [tensorFilter_apply, Complex.ofReal_mul, hexp]; ring

private lemma support_conv1D_subset (a b : Filter1D) :
    (conv1D a b).support ⊆ a.support.biUnion fun n ↦ b.support.image fun m ↦ n + m := by
  classical
  intro k hk
  rw [Finsupp.mem_support_iff, conv1D_apply] at hk
  obtain ⟨n, hn, hprod⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
  rcases mul_ne_zero_iff.mp hprod with ⟨_, hb⟩
  exact Finset.mem_biUnion.mpr
    ⟨n, hn, Finset.mem_image.mpr ⟨k - n, Finsupp.mem_support_iff.mpr hb, add_sub_cancel n k⟩⟩

/-- Convolution of 1D filters corresponds to pointwise multiplication of their Fourier series. -/
theorem fourierSeries1D_conv1D (a b : Filter1D) (ξ : ℝ) :
    fourierSeries1D (conv1D a b) ξ = fourierSeries1D a ξ * fourierSeries1D b ξ := by
  classical
  let S := a.support.biUnion fun n ↦ b.support.image fun m ↦ n + m
  rw [fourierSeries1D_eq_sum_of_support_subset (conv1D a b) (support_conv1D_subset a b)]
  simp_rw [conv1D_apply, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]
  rw [Finset.sum_comm, fourierSeries1D_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hsub : b.support ⊆ S.image fun k ↦ k - n := fun m hm ↦ Finset.mem_image.mpr
    ⟨n + m, Finset.mem_biUnion.mpr ⟨n, hn, Finset.mem_image.mpr ⟨m, hm, rfl⟩⟩,
      add_sub_cancel_left n m⟩
  rw [fourierSeries1D_eq_sum_of_support_subset b hsub,
    Finset.sum_image (by intro k₁ _ k₂ _ h; exact sub_left_inj.mp h), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hexp : Complex.exp (-Complex.I * ξ * (k : ℤ)) =
      Complex.exp (-Complex.I * ξ * n) * Complex.exp (-Complex.I * ξ * (k - n : ℤ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]; ring

private lemma support_conv2D_subset (a b : Filter2D) :
    (conv2D a b).support ⊆ a.support.biUnion fun n ↦ b.support.image fun m ↦ n + m := by
  classical
  intro k hk
  rw [Finsupp.mem_support_iff, conv2D_apply] at hk
  obtain ⟨n, hn, hprod⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
  rcases mul_ne_zero_iff.mp hprod with ⟨_, hb⟩
  exact Finset.mem_biUnion.mpr
    ⟨n, hn, Finset.mem_image.mpr ⟨k - n, Finsupp.mem_support_iff.mpr hb, add_sub_cancel n k⟩⟩

/-- Convolution of 2D filters corresponds to pointwise multiplication of their Fourier series. -/
theorem fourierSeries2D_conv2D (a b : Filter2D) (ξ₁ ξ₂ : ℝ) :
    fourierSeries2D (conv2D a b) ξ₁ ξ₂ =
      fourierSeries2D a ξ₁ ξ₂ * fourierSeries2D b ξ₁ ξ₂ := by
  classical
  let S := a.support.biUnion fun n ↦ b.support.image fun m ↦ n + m
  rw [fourierSeries2D_eq_sum_of_support_subset (conv2D a b) (support_conv2D_subset a b)]
  simp_rw [conv2D_apply, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]
  rw [Finset.sum_comm, fourierSeries2D_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hsub : b.support ⊆ S.image fun k ↦ k - n := fun m hm ↦ Finset.mem_image.mpr
    ⟨n + m, Finset.mem_biUnion.mpr ⟨n, hn, Finset.mem_image.mpr ⟨m, hm, rfl⟩⟩,
      add_sub_cancel_left n m⟩
  rw [fourierSeries2D_eq_sum_of_support_subset b hsub,
    Finset.sum_image (by intro k₁ _ k₂ _ h; exact sub_left_inj.mp h), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hexp : Complex.exp (-Complex.I * (ξ₁ * k.1 + ξ₂ * k.2)) =
      Complex.exp (-Complex.I * (ξ₁ * n.1 + ξ₂ * n.2)) *
        Complex.exp (-Complex.I * (ξ₁ * (k - n).1 + ξ₂ * (k - n).2)) := by
    rw [← Complex.exp_add]; congr 1
    simp only [Prod.fst_sub, Prod.snd_sub, Int.cast_sub]; ring
  rw [hexp]; ring

private lemma support_reflect2D_subset (a : Filter2D) :
    (reflect2D a).support ⊆ a.support.image (Neg.neg : ℤ × ℤ → ℤ × ℤ) := by
  classical
  intro k hk
  rw [Finsupp.mem_support_iff, reflect2D_apply] at hk
  exact Finset.mem_image.mpr ⟨-k, Finsupp.mem_support_iff.mpr hk, neg_neg k⟩

/-- Spatial reflection of a 2D filter corresponds to complex conjugation of its Fourier series. -/
theorem fourierSeries2D_reflect2D (a : Filter2D) (ξ₁ ξ₂ : ℝ) :
    fourierSeries2D (reflect2D a) ξ₁ ξ₂ = star (fourierSeries2D a ξ₁ ξ₂) := by
  classical
  rw [fourierSeries2D_eq_sum_of_support_subset (reflect2D a) (support_reflect2D_subset a),
    Finset.sum_image neg_injective.injOn, fourierSeries2D_def]
  change (∑ k ∈ a.support, _) = (starRingEnd ℂ) (∑ k ∈ a.support, _)
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [reflect2D_apply, neg_neg, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  congr 2
  simp only [Prod.fst_neg, Prod.snd_neg, Int.cast_neg, map_mul, map_neg, map_add,
    Complex.conj_I, Complex.conj_ofReal, ← Complex.ofReal_intCast]
  ring

private lemma support_upsample2D_subset (l : ℕ) (a : Filter2D) :
    (upsample2D l a).support ⊆
      a.support.image fun k : ℤ × ℤ ↦ ((2 : ℤ) ^ l * k.1, (2 : ℤ) ^ l * k.2) := by
  classical
  intro k hk
  rw [Finsupp.mem_support_iff] at hk
  by_contra hnot
  apply hk
  refine upsample2D_apply_of_not_dvd l a k ?_
  rintro ⟨⟨m₁, hm₁⟩, ⟨m₂, hm₂⟩⟩
  have hm : (m₁, m₂) ∈ a.support := by
    rw [Finsupp.mem_support_iff]
    intro hz
    apply hk
    have hkeq : k = ((2 : ℤ) ^ l * (m₁, m₂).1, (2 : ℤ) ^ l * (m₁, m₂).2) := Prod.ext hm₁ hm₂
    rw [hkeq, upsample2D_apply_mul, hz]
  exact hnot (Finset.mem_image.mpr ⟨(m₁, m₂), hm, Prod.ext hm₁.symm hm₂.symm⟩)

/-- Dyadic upsampling at scale $2^l$ dilates the frequency variables by $2^l$. -/
theorem fourierSeries2D_upsample2D (l : ℕ) (a : Filter2D) (ξ₁ ξ₂ : ℝ) :
    fourierSeries2D (upsample2D l a) ξ₁ ξ₂ =
      fourierSeries2D a ((2 : ℝ) ^ l * ξ₁) ((2 : ℝ) ^ l * ξ₂) := by
  classical
  have hinj :
      Function.Injective (fun k : ℤ × ℤ ↦ ((2 : ℤ) ^ l * k.1, (2 : ℤ) ^ l * k.2)) := by
    have h2 : (2 : ℤ) ^ l ≠ 0 := pow_ne_zero l (by decide)
    intro k₁ k₂ h
    simp only [Prod.mk.injEq, mul_eq_mul_left_iff, h2, or_false] at h
    exact Prod.ext h.1 h.2
  rw [fourierSeries2D_eq_sum_of_support_subset (upsample2D l a) (support_upsample2D_subset l a),
    Finset.sum_image hinj.injOn, fourierSeries2D_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [upsample2D_apply_mul]; congr 2; push_cast; ring

/-! ### 2. Unitary Extension Principle and Tensor-Product Tight Frame Masks -/

/-- One-dimensional Unitary Extension Principle (UEP) for a finitely supported filter bank
$\{\mathbf{a}_0, \dots, \mathbf{a}_r\}$. -/
def IsUEP1D {r : ℕ} (a : Fin (r + 1) → Filter1D) : Prop :=
  ∀ ξ : ℝ,
    ∑ α : Fin (r + 1), ‖fourierSeries1D (a α) ξ‖ ^ 2 = 1 ∧
      ∑ α : Fin (r + 1),
        fourierSeries1D (a α) ξ * star (fourierSeries1D (a α) (ξ + Real.pi)) = 0

@[simp, grind =]
theorem isUEP1D_iff {r : ℕ} (a : Fin (r + 1) → Filter1D) :
    IsUEP1D a ↔
      ∀ ξ : ℝ,
        ∑ α : Fin (r + 1), ‖fourierSeries1D (a α) ξ‖ ^ 2 = 1 ∧
          ∑ α : Fin (r + 1),
            fourierSeries1D (a α) ξ * star (fourierSeries1D (a α) (ξ + Real.pi)) = 0 := Iff.rfl

theorem IsUEP1D.sum_norm_sq {r : ℕ} {a : Fin (r + 1) → Filter1D} (ha : IsUEP1D a) (ξ : ℝ) :
    ∑ α : Fin (r + 1), ‖fourierSeries1D (a α) ξ‖ ^ 2 = 1 :=
  (ha ξ).1

theorem IsUEP1D.sum_mul_star_add_pi {r : ℕ} {a : Fin (r + 1) → Filter1D}
    (ha : IsUEP1D a) (ξ : ℝ) :
    ∑ α : Fin (r + 1),
      fourierSeries1D (a α) ξ * star (fourierSeries1D (a α) (ξ + Real.pi)) = 0 :=
  (ha ξ).2

/-- Two-dimensional Unitary Extension Principle (UEP) for a finitely supported filter bank
$\{\mathbf{a}_{\boldsymbol{\alpha}} : \boldsymbol{\alpha} \in \{0, \dots, r\}^2\}$. -/
def IsUEP2D {r : ℕ} (a : BandIdx r → Filter2D) : Prop :=
  ∀ ξ₁ ξ₂ : ℝ,
    ∑ α : BandIdx r, ‖fourierSeries2D (a α) ξ₁ ξ₂‖ ^ 2 = 1 ∧
      ∀ ν ∈ ({(0, Real.pi), (Real.pi, 0), (Real.pi, Real.pi)} : Finset (ℝ × ℝ)),
        ∑ α : BandIdx r,
          fourierSeries2D (a α) ξ₁ ξ₂ *
            star (fourierSeries2D (a α) (ξ₁ + ν.1) (ξ₂ + ν.2)) = 0

@[simp, grind =]
theorem isUEP2D_iff {r : ℕ} (a : BandIdx r → Filter2D) :
    IsUEP2D a ↔
      ∀ ξ₁ ξ₂ : ℝ,
        ∑ α : BandIdx r, ‖fourierSeries2D (a α) ξ₁ ξ₂‖ ^ 2 = 1 ∧
          ∀ ν ∈ ({(0, Real.pi), (Real.pi, 0), (Real.pi, Real.pi)} : Finset (ℝ × ℝ)),
            ∑ α : BandIdx r,
              fourierSeries2D (a α) ξ₁ ξ₂ *
                star (fourierSeries2D (a α) (ξ₁ + ν.1) (ξ₂ + ν.2)) = 0 := Iff.rfl

theorem IsUEP2D.sum_norm_sq {r : ℕ} {a : BandIdx r → Filter2D} (ha : IsUEP2D a) (ξ₁ ξ₂ : ℝ) :
    ∑ α : BandIdx r, ‖fourierSeries2D (a α) ξ₁ ξ₂‖ ^ 2 = 1 :=
  (ha ξ₁ ξ₂).1

theorem IsUEP2D.sum_mul_star {r : ℕ} {a : BandIdx r → Filter2D} (ha : IsUEP2D a) (ξ₁ ξ₂ : ℝ)
    {ν : ℝ × ℝ} (hν : ν ∈ ({(0, Real.pi), (Real.pi, 0), (Real.pi, Real.pi)} : Finset (ℝ × ℝ))) :
    ∑ α : BandIdx r,
      fourierSeries2D (a α) ξ₁ ξ₂ *
        star (fourierSeries2D (a α) (ξ₁ + ν.1) (ξ₂ + ν.2)) = 0 :=
  (ha ξ₁ ξ₂).2 ν hν

/-- Tensor products of a 1D UEP filter bank satisfy the 2D Unitary Extension Principle. -/
theorem IsUEP1D.tensorProduct {r : ℕ} {a1 : Fin (r + 1) → Filter1D} (ha : IsUEP1D a1) :
    IsUEP2D (fun α : BandIdx r ↦ tensorFilter (a1 α.1) (a1 α.2)) := by
  intro ξ₁ ξ₂
  constructor
  · simp_rw [fourierSeries2D_tensorFilter, norm_mul, mul_pow]
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, ha.sum_norm_sq ξ₂, mul_one, ha.sum_norm_sq ξ₁]
  · intro ν hν
    have hfact :
        ∑ α : BandIdx r,
          fourierSeries2D (tensorFilter (a1 α.1) (a1 α.2)) ξ₁ ξ₂ *
            star (fourierSeries2D (tensorFilter (a1 α.1) (a1 α.2)) (ξ₁ + ν.1) (ξ₂ + ν.2)) =
        (∑ α₁ : Fin (r + 1),
          fourierSeries1D (a1 α₁) ξ₁ * star (fourierSeries1D (a1 α₁) (ξ₁ + ν.1))) *
        (∑ α₂ : Fin (r + 1),
          fourierSeries1D (a1 α₂) ξ₂ * star (fourierSeries1D (a1 α₂) (ξ₂ + ν.2))) := by
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun α₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun α₂ _ ↦ ?_
      simp only [fourierSeries2D_tensorFilter, star_mul']; ring
    rw [hfact]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hν
    rcases hν with rfl | rfl | rfl
    · dsimp only; rw [ha.sum_mul_star_add_pi ξ₂, mul_zero]
    · dsimp only; rw [ha.sum_mul_star_add_pi ξ₁, zero_mul]
    · dsimp only; rw [ha.sum_mul_star_add_pi ξ₁, zero_mul]

/-! ### 3. Fourier Inversion and Spatial UEP Identity -/

/-- One-dimensional discrete Dirac filter $\delta[k]$ supported at $k = 0$. -/
noncomputable def dirac1D : Filter1D := Finsupp.single 0 1

theorem dirac1D_def : dirac1D = Finsupp.single 0 1 := by rfl

@[simp, grind =]
theorem fourierSeries1D_dirac1D (ξ : ℝ) : fourierSeries1D dirac1D ξ = 1 := by simp [dirac1D_def]

/-- Two-dimensional discrete Dirac filter $\boldsymbol{\delta}[\mathbf{k}]$ supported at
$\mathbf{k} = (0, 0)$. -/
noncomputable def dirac2D : Filter2D := Finsupp.single (0, 0) 1

theorem dirac2D_def : dirac2D = Finsupp.single (0, 0) 1 := by rfl

@[simp, grind =]
theorem fourierSeries2D_dirac2D (ξ₁ ξ₂ : ℝ) : fourierSeries2D dirac2D ξ₁ ξ₂ = 1 := by
  simp [dirac2D_def]

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ}
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hi_int : IntervalIntegrable (f i) MeasureTheory.volume a b :=
      hf i (Finset.mem_insert_self i s)
    have hs_int : ∀ j ∈ s, IntervalIntegrable (f j) MeasureTheory.volume a b :=
      fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hsum_int : IntervalIntegrable (fun x ↦ ∑ j ∈ s, f j x) MeasureTheory.volume a b := by
      simpa [Finset.sum_fn] using IntervalIntegrable.sum s hs_int
    simp_rw [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add hi_int hsum_int, ih hs_int]

private lemma integral_exp_I_mul_int (n : ℤ) :
    ∫ ξ in (-Real.pi)..Real.pi, Complex.exp (Complex.I * (n : ℂ) * ξ) =
      if n = 0 then (2 * Real.pi : ℂ) else 0 := by
  by_cases hn : n = 0
  · subst hn; simp [two_mul]
  · simp only [hn, ↓reduceIte]
    have hc : Complex.I * (n : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hn)
    rw [integral_exp_mul_complex hc]
    have harg : Complex.I * (n : ℂ) * (Real.pi : ℂ) =
        Complex.I * (n : ℂ) * ((-Real.pi : ℝ) : ℂ) + (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, sub_self, zero_div]

private lemma fourierSeries1D_coeff_eq (a : Filter1D) (m : ℤ) :
    (2 * Real.pi : ℂ) * (a m : ℂ) =
      ∫ ξ in (-Real.pi)..Real.pi, fourierSeries1D a ξ * Complex.exp (Complex.I * ξ * m) := by
  classical
  let S : Finset ℤ := insert m a.support
  have hcont : ∀ k ∈ S, IntervalIntegrable
      (fun ξ : ℝ ↦ (a k : ℂ) * Complex.exp (Complex.I * ((m - k : ℤ) : ℂ) * ξ))
      MeasureTheory.volume (-Real.pi) Real.pi := fun k _ ↦
    (Continuous.const_mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)) _).intervalIntegrable _ _
  have hfun : (fun ξ : ℝ ↦ fourierSeries1D a ξ * Complex.exp (Complex.I * ξ * m)) =
      fun ξ : ℝ ↦ ∑ k ∈ S, (a k : ℂ) * Complex.exp (Complex.I * ((m - k : ℤ) : ℂ) * ξ) := by
    ext ξ
    rw [fourierSeries1D_eq_sum_of_support_subset a (Finset.subset_insert m a.support),
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  rw [hfun, intervalIntegral_finset_sum S hcont]
  have hterm : ∀ k ∈ S,
      (∫ ξ in (-Real.pi)..Real.pi,
        (a k : ℂ) * Complex.exp (Complex.I * ((m - k : ℤ) : ℂ) * ξ)) =
      if k = m then (2 * Real.pi : ℂ) * (a m : ℂ) else 0 := by
    intro k _
    rw [intervalIntegral.integral_const_mul, integral_exp_I_mul_int (m - k)]
    by_cases hkm : k = m
    · subst hkm; simp [mul_comm]
    · simp [hkm, sub_ne_zero.mpr (Ne.symm hkm)]
  rw [Finset.sum_congr rfl hterm]; simp [S]

/-- Two finitely supported 1D filters with identical Fourier series are equal. -/
theorem eq_of_fourierSeries1D_eq {a b : Filter1D}
    (h : ∀ ξ : ℝ, fourierSeries1D a ξ = fourierSeries1D b ξ) : a = b := by
  ext m
  have hcoeff : (2 * Real.pi : ℂ) * (a m : ℂ) = (2 * Real.pi : ℂ) * (b m : ℂ) := by
    rw [fourierSeries1D_coeff_eq, fourierSeries1D_coeff_eq]
    congr 1; ext ξ; rw [h ξ]
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  exact Complex.ofReal_injective (mul_left_cancel₀ h2pi hcoeff)

private lemma fourierSeries2D_coeff_eq (a : Filter2D) (m : ℤ × ℤ) :
    (2 * Real.pi : ℂ) ^ 2 * (a m : ℂ) =
      ∫ ξ₁ in (-Real.pi)..Real.pi, ∫ ξ₂ in (-Real.pi)..Real.pi,
        fourierSeries2D a ξ₁ ξ₂ * Complex.exp (Complex.I * (ξ₁ * m.1 + ξ₂ * m.2)) := by
  classical
  let S : Finset (ℤ × ℤ) := insert m a.support
  have hinner : ∀ ξ₁ : ℝ,
      (∫ ξ₂ in (-Real.pi)..Real.pi,
        fourierSeries2D a ξ₁ ξ₂ * Complex.exp (Complex.I * (ξ₁ * m.1 + ξ₂ * m.2))) =
      ∑ k ∈ S, ((a k : ℂ) * Complex.exp (Complex.I * ((m.1 - k.1 : ℤ) : ℂ) * ξ₁)) *
        (if m.2 - k.2 = 0 then (2 * Real.pi : ℂ) else 0) := by
    intro ξ₁
    have hfun : (fun ξ₂ : ℝ ↦
        fourierSeries2D a ξ₁ ξ₂ * Complex.exp (Complex.I * (ξ₁ * m.1 + ξ₂ * m.2))) =
        fun ξ₂ : ℝ ↦ ∑ k ∈ S,
          ((a k : ℂ) * Complex.exp (Complex.I * ((m.1 - k.1 : ℤ) : ℂ) * ξ₁)) *
            Complex.exp (Complex.I * ((m.2 - k.2 : ℤ) : ℂ) * ξ₂) := by
      ext ξ₂
      rw [fourierSeries2D_eq_sum_of_support_subset a (Finset.subset_insert m a.support),
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_assoc, mul_assoc, ← Complex.exp_add, ← Complex.exp_add]; congr 2; push_cast; ring
    have hint : ∀ k ∈ S, IntervalIntegrable
        (fun ξ₂ : ℝ ↦ ((a k : ℂ) * Complex.exp (Complex.I * ((m.1 - k.1 : ℤ) : ℂ) * ξ₁)) *
          Complex.exp (Complex.I * ((m.2 - k.2 : ℤ) : ℂ) * ξ₂))
        MeasureTheory.volume (-Real.pi) Real.pi := fun k _ ↦
      (Continuous.const_mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)) _).intervalIntegrable _ _
    rw [hfun, intervalIntegral_finset_sum S hint]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, integral_exp_I_mul_int (m.2 - k.2)]
  simp_rw [hinner]
  have houter_int : ∀ k ∈ S, IntervalIntegrable
      (fun ξ₁ : ℝ ↦ ((a k : ℂ) * Complex.exp (Complex.I * ((m.1 - k.1 : ℤ) : ℂ) * ξ₁)) *
        (if m.2 - k.2 = 0 then (2 * Real.pi : ℂ) else 0))
      MeasureTheory.volume (-Real.pi) Real.pi := fun k _ ↦
    ((Continuous.const_mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)) _).mul
        continuous_const).intervalIntegrable _ _
  rw [intervalIntegral_finset_sum S houter_int]
  have hterm : ∀ k ∈ S,
      (∫ ξ₁ in (-Real.pi)..Real.pi,
        ((a k : ℂ) * Complex.exp (Complex.I * ((m.1 - k.1 : ℤ) : ℂ) * ξ₁)) *
          (if m.2 - k.2 = 0 then (2 * Real.pi : ℂ) else 0)) =
      if k = m then (2 * Real.pi : ℂ) ^ 2 * (a m : ℂ) else 0 := by
    intro k _
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
      integral_exp_I_mul_int (m.1 - k.1)]
    by_cases hkm : k = m
    · subst hkm; simp only [sub_self, ↓reduceIte]; ring
    · simp only [hkm, ↓reduceIte]
      have hne : m.1 - k.1 ≠ 0 ∨ m.2 - k.2 ≠ 0 := by
        by_contra hboth; push Not at hboth
        exact hkm (Prod.ext (sub_eq_zero.mp hboth.1).symm (sub_eq_zero.mp hboth.2).symm)
      rcases hne with h1 | h2
      · simp [h1]
      · simp [h2]
  rw [Finset.sum_congr rfl hterm]; simp [S]

/-- Two finitely supported 2D filters with identical Fourier series are equal. -/
theorem eq_of_fourierSeries2D_eq {a b : Filter2D}
    (h : ∀ ξ₁ ξ₂ : ℝ, fourierSeries2D a ξ₁ ξ₂ = fourierSeries2D b ξ₁ ξ₂) : a = b := by
  ext m
  have hcoeff : (2 * Real.pi : ℂ) ^ 2 * (a m : ℂ) = (2 * Real.pi : ℂ) ^ 2 * (b m : ℂ) := by
    rw [fourierSeries2D_coeff_eq, fourierSeries2D_coeff_eq]
    congr 1; ext ξ₁; congr 1; ext ξ₂; rw [h ξ₁ ξ₂]
  have h2pi : (2 * Real.pi : ℂ) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  exact Complex.ofReal_injective (mul_left_cancel₀ h2pi hcoeff)

theorem conv1D_comm (a b : Filter1D) : conv1D a b = conv1D b a :=
  eq_of_fourierSeries1D_eq fun ξ ↦ by simp [fourierSeries1D_conv1D, mul_comm]

theorem conv1D_assoc (a b c : Filter1D) : conv1D (conv1D a b) c = conv1D a (conv1D b c) :=
  eq_of_fourierSeries1D_eq fun ξ ↦ by simp [fourierSeries1D_conv1D, mul_assoc]

@[simp, grind =]
theorem conv1D_dirac1D_left (a : Filter1D) : conv1D dirac1D a = a :=
  eq_of_fourierSeries1D_eq fun ξ ↦ by simp [fourierSeries1D_conv1D]

@[simp, grind =]
theorem conv1D_dirac1D_right (a : Filter1D) : conv1D a dirac1D = a :=
  eq_of_fourierSeries1D_eq fun ξ ↦ by simp [fourierSeries1D_conv1D]

theorem conv2D_comm (a b : Filter2D) : conv2D a b = conv2D b a :=
  eq_of_fourierSeries2D_eq fun ξ₁ ξ₂ ↦ by simp [fourierSeries2D_conv2D, mul_comm]

theorem conv2D_assoc (a b c : Filter2D) : conv2D (conv2D a b) c = conv2D a (conv2D b c) :=
  eq_of_fourierSeries2D_eq fun ξ₁ ξ₂ ↦ by simp [fourierSeries2D_conv2D, mul_assoc]

@[simp, grind =]
theorem conv2D_dirac2D_left (a : Filter2D) : conv2D dirac2D a = a :=
  eq_of_fourierSeries2D_eq fun ξ₁ ξ₂ ↦ by simp [fourierSeries2D_conv2D]

@[simp, grind =]
theorem conv2D_dirac2D_right (a : Filter2D) : conv2D a dirac2D = a :=
  eq_of_fourierSeries2D_eq fun ξ₁ ξ₂ ↦ by simp [fourierSeries2D_conv2D]

@[simp, grind =]
theorem reflect2D_reflect2D (a : Filter2D) : reflect2D (reflect2D a) = a :=
  eq_of_fourierSeries2D_eq fun ξ₁ ξ₂ ↦ by simp [fourierSeries2D_reflect2D]

theorem reflect2D_conv2D (a b : Filter2D) :
    reflect2D (conv2D a b) = conv2D (reflect2D a) (reflect2D b) :=
  eq_of_fourierSeries2D_eq fun ξ₁ ξ₂ ↦ by
    simp [fourierSeries2D_reflect2D, fourierSeries2D_conv2D, star_mul']

/-- Spatial form of the 2D Unitary Extension Principle:
$\sum_{\boldsymbol{\alpha}} \mathbf{a}_{\boldsymbol{\alpha}} \ast
\mathbf{a}_{\boldsymbol{\alpha}}[-\cdot] = \boldsymbol{\delta}$. -/
theorem IsUEP2D.sum_conv_reflect_eq_dirac {r : ℕ} {a : BandIdx r → Filter2D}
    (ha : IsUEP2D a) :
    ∑ α : BandIdx r, conv2D (a α) (reflect2D (a α)) = dirac2D := by
  refine eq_of_fourierSeries2D_eq fun ξ₁ ξ₂ ↦ ?_
  rw [fourierSeries2D_finset_sum, fourierSeries2D_dirac2D]
  have hmul : ∀ α : BandIdx r,
      fourierSeries2D (conv2D (a α) (reflect2D (a α))) ξ₁ ξ₂ =
        ((‖fourierSeries2D (a α) ξ₁ ξ₂‖ ^ 2 : ℝ) : ℂ) := fun α ↦ by
    rw [fourierSeries2D_conv2D, fourierSeries2D_reflect2D, Complex.ofReal_pow]
    exact Complex.mul_conj' (fourierSeries2D (a α) ξ₁ ξ₂)
  simp_rw [hmul]
  rw [← Complex.ofReal_sum, ha.sum_norm_sq ξ₁ ξ₂, Complex.ofReal_one]

/-- Dyadically upsampled 2D UEP filters preserve the spatial Dirac partition identity at every
scale $2^l$. -/
theorem IsUEP2D.sum_upsample2D_conv_reflect_eq_dirac {r : ℕ} {a : BandIdx r → Filter2D}
    (ha : IsUEP2D a) (l : ℕ) :
    ∑ α : BandIdx r,
      conv2D (upsample2D l (a α)) (reflect2D (upsample2D l (a α))) = dirac2D := by
  refine eq_of_fourierSeries2D_eq fun ξ₁ ξ₂ ↦ ?_
  rw [fourierSeries2D_finset_sum, fourierSeries2D_dirac2D]
  have hmul : ∀ α : BandIdx r,
      fourierSeries2D (conv2D (upsample2D l (a α)) (reflect2D (upsample2D l (a α)))) ξ₁ ξ₂ =
        ((‖fourierSeries2D (a α) ((2 : ℝ) ^ l * ξ₁) ((2 : ℝ) ^ l * ξ₂)‖ ^ 2 : ℝ) : ℂ) :=
    fun α ↦ by
      rw [fourierSeries2D_conv2D, fourierSeries2D_reflect2D, fourierSeries2D_upsample2D,
        Complex.ofReal_pow]
      exact Complex.mul_conj' _
  simp_rw [hmul]
  rw [← Complex.ofReal_sum, ha.sum_norm_sq, Complex.ofReal_one]

/-! ### 4. Filter $\ell_1$-Norms, Periodic Convolutions, and Discrete Young's Inequality -/

/-- Discrete $\ell_1$-norm $\|\mathbf{a}\|_{\ell_1(\mathbb{Z})} =
\sum_{k \in \mathbb{Z}} |\mathbf{a}[k]|$ of a finitely supported 1D filter. -/
def filter1DL1Norm (a : Filter1D) : ℝ := ∑ k ∈ a.support, |a k|

theorem filter1DL1Norm_def (a : Filter1D) : filter1DL1Norm a = ∑ k ∈ a.support, |a k| := by rfl

/-- Discrete $\ell_1$-norm $\|\mathbf{a}\|_{\ell_1(\mathbb{Z}^2)} =
\sum_{\mathbf{k} \in \mathbb{Z}^2} |\mathbf{a}[\mathbf{k}]|$ of a finitely supported 2D filter. -/
def filter2DL1Norm (a : Filter2D) : ℝ := ∑ k ∈ a.support, |a k|

theorem filter2DL1Norm_def (a : Filter2D) : filter2DL1Norm a = ∑ k ∈ a.support, |a k| := by rfl

theorem filter1DL1Norm_eq_sum_of_support_subset {s : Finset ℤ} (a : Filter1D)
    (hs : a.support ⊆ s) : filter1DL1Norm a = ∑ k ∈ s, |a k| := by
  rw [filter1DL1Norm_def]
  exact Finset.sum_subset hs fun k _ hk ↦ by simp [Finsupp.notMem_support_iff.mp hk]

theorem filter2DL1Norm_eq_sum_of_support_subset {s : Finset (ℤ × ℤ)} (a : Filter2D)
    (hs : a.support ⊆ s) : filter2DL1Norm a = ∑ k ∈ s, |a k| := by
  rw [filter2DL1Norm_def]
  exact Finset.sum_subset hs fun k _ hk ↦ by simp [Finsupp.notMem_support_iff.mp hk]

@[simp, grind =]
theorem filter1DL1Norm_zero : filter1DL1Norm 0 = 0 := by simp [filter1DL1Norm_def]

@[simp, grind =]
theorem filter2DL1Norm_zero : filter2DL1Norm 0 = 0 := by simp [filter2DL1Norm_def]

theorem filter1DL1Norm_nonneg (a : Filter1D) : 0 ≤ filter1DL1Norm a :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

theorem filter2DL1Norm_nonneg (a : Filter2D) : 0 ≤ filter2DL1Norm a :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

theorem filter1DL1Norm_smul (c : ℝ) (a : Filter1D) :
    filter1DL1Norm (c • a) = |c| * filter1DL1Norm a := by
  rw [filter1DL1Norm_eq_sum_of_support_subset (c • a) Finsupp.support_smul,
    filter1DL1Norm_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [abs_mul]

theorem filter2DL1Norm_smul (c : ℝ) (a : Filter2D) :
    filter2DL1Norm (c • a) = |c| * filter2DL1Norm a := by
  rw [filter2DL1Norm_eq_sum_of_support_subset (c • a) Finsupp.support_smul,
    filter2DL1Norm_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [abs_mul]

@[simp, grind =]
theorem filter2DL1Norm_reflect2D (a : Filter2D) :
    filter2DL1Norm (reflect2D a) = filter2DL1Norm a := by
  classical
  rw [filter2DL1Norm_eq_sum_of_support_subset (reflect2D a) (support_reflect2D_subset a),
    Finset.sum_image neg_injective.injOn, filter2DL1Norm_def]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [reflect2D_apply, neg_neg]

theorem filter2DL1Norm_tensorFilter (a₁ a₂ : Filter1D) :
    filter2DL1Norm (tensorFilter a₁ a₂) = filter1DL1Norm a₁ * filter1DL1Norm a₂ := by
  rw [filter2DL1Norm_eq_sum_of_support_subset _ (support_tensorFilter_subset a₁ a₂),
    filter1DL1Norm_def, filter1DL1Norm_def, Finset.sum_product, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k₂ _ ↦ by simp [abs_mul]

/-- Discrete Young's inequality on $\mathbb{Z}$:
$\|\mathbf{a} \ast \mathbf{b}\|_{\ell_1(\mathbb{Z})} \le
\|\mathbf{a}\|_{\ell_1(\mathbb{Z})}\,\|\mathbf{b}\|_{\ell_1(\mathbb{Z})}$. -/
theorem filter1DL1Norm_conv1D_le (a b : Filter1D) :
    filter1DL1Norm (conv1D a b) ≤ filter1DL1Norm a * filter1DL1Norm b := by
  classical
  let S := a.support.biUnion fun n ↦ b.support.image fun m ↦ n + m
  rw [filter1DL1Norm_eq_sum_of_support_subset (conv1D a b) (support_conv1D_subset a b)]
  calc ∑ k ∈ S, |conv1D a b k|
      ≤ ∑ k ∈ S, ∑ n ∈ a.support, |a n| * |b (k - n)| :=
        Finset.sum_le_sum fun k _ ↦ by
          rw [conv1D_apply]
          exact (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun n _ ↦ le_of_eq (abs_mul (a n) (b (k - n))))
    _ = ∑ n ∈ a.support, |a n| * (∑ k ∈ S, |b (k - n)|) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun n _ ↦ (Finset.mul_sum _ _ _).symm
    _ = filter1DL1Norm a * filter1DL1Norm b := by
        rw [filter1DL1Norm_def, Finset.sum_mul]
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        congr 1
        have hsub : b.support ⊆ S.image fun k ↦ k - n := fun m hm ↦ Finset.mem_image.mpr
          ⟨n + m, Finset.mem_biUnion.mpr ⟨n, hn, Finset.mem_image.mpr ⟨m, hm, rfl⟩⟩,
            add_sub_cancel_left n m⟩
        rw [filter1DL1Norm_eq_sum_of_support_subset b hsub,
          Finset.sum_image (by intro k₁ _ k₂ _ h; exact sub_left_inj.mp h)]

/-- Discrete Young's inequality on $\mathbb{Z}^2$:
$\|\mathbf{a} \ast \mathbf{b}\|_{\ell_1(\mathbb{Z}^2)} \le
\|\mathbf{a}\|_{\ell_1(\mathbb{Z}^2)}\,\|\mathbf{b}\|_{\ell_1(\mathbb{Z}^2)}$. -/
theorem filter2DL1Norm_conv2D_le (a b : Filter2D) :
    filter2DL1Norm (conv2D a b) ≤ filter2DL1Norm a * filter2DL1Norm b := by
  classical
  let S := a.support.biUnion fun n ↦ b.support.image fun m ↦ n + m
  rw [filter2DL1Norm_eq_sum_of_support_subset (conv2D a b) (support_conv2D_subset a b)]
  calc ∑ k ∈ S, |conv2D a b k|
      ≤ ∑ k ∈ S, ∑ n ∈ a.support, |a n| * |b (k - n)| :=
        Finset.sum_le_sum fun k _ ↦ by
          rw [conv2D_apply]
          exact (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun n _ ↦ le_of_eq (abs_mul (a n) (b (k - n))))
    _ = ∑ n ∈ a.support, |a n| * (∑ k ∈ S, |b (k - n)|) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun n _ ↦ (Finset.mul_sum _ _ _).symm
    _ = filter2DL1Norm a * filter2DL1Norm b := by
        rw [filter2DL1Norm_def, Finset.sum_mul]
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        congr 1
        have hsub : b.support ⊆ S.image fun k ↦ k - n := fun m hm ↦ Finset.mem_image.mpr
          ⟨n + m, Finset.mem_biUnion.mpr ⟨n, hn, Finset.mem_image.mpr ⟨m, hm, rfl⟩⟩,
            add_sub_cancel_left n m⟩
        rw [filter2DL1Norm_eq_sum_of_support_subset b hsub,
          Finset.sum_image (by intro k₁ _ k₂ _ h; exact sub_left_inj.mp h)]

/-- Periodic lattice shift $\mathbf{k} - \mathbf{m} \pmod N$ on `Grid N`. -/
def gridSubMod {N : ℕ} (k : Grid N) (m : ℤ × ℤ) : Grid N :=
  have hN : (0 : ℤ) < (N : ℤ) := Nat.cast_pos.mpr k.1.pos
  (⟨(((k.1 : ℤ) - m.1) % (N : ℤ)).toNat, by
      have := Int.emod_lt_of_pos ((k.1 : ℤ) - m.1) hN
      have := Int.emod_nonneg ((k.1 : ℤ) - m.1) hN.ne'
      omega⟩,
   ⟨(((k.2 : ℤ) - m.2) % (N : ℤ)).toNat, by
      have := Int.emod_lt_of_pos ((k.2 : ℤ) - m.2) hN
      have := Int.emod_nonneg ((k.2 : ℤ) - m.2) hN.ne'
      omega⟩)

private lemma coe_fst_gridSubMod {N : ℕ} (k : Grid N) (m : ℤ × ℤ) :
    (((gridSubMod k m).1 : ℕ) : ℤ) = ((k.1 : ℤ) - m.1) % (N : ℤ) := by
  have hN : (0 : ℤ) < (N : ℤ) := Nat.cast_pos.mpr k.1.pos
  exact Int.toNat_of_nonneg (Int.emod_nonneg ((k.1 : ℤ) - m.1) hN.ne')

private lemma coe_snd_gridSubMod {N : ℕ} (k : Grid N) (m : ℤ × ℤ) :
    (((gridSubMod k m).2 : ℕ) : ℤ) = ((k.2 : ℤ) - m.2) % (N : ℤ) := by
  have hN : (0 : ℤ) < (N : ℤ) := Nat.cast_pos.mpr k.1.pos
  exact Int.toNat_of_nonneg (Int.emod_nonneg ((k.2 : ℤ) - m.2) hN.ne')

@[simp, grind =]
theorem gridSubMod_zero {N : ℕ} (k : Grid N) : gridSubMod k 0 = k := by
  apply Prod.ext <;> apply Fin.ext <;> apply Nat.cast_injective (R := ℤ)
  · rw [coe_fst_gridSubMod, Prod.fst_zero, sub_zero]
    exact Int.emod_eq_of_lt (Nat.cast_nonneg _) (Nat.cast_lt.mpr k.1.isLt)
  · rw [coe_snd_gridSubMod, Prod.snd_zero, sub_zero]
    exact Int.emod_eq_of_lt (Nat.cast_nonneg _) (Nat.cast_lt.mpr k.2.isLt)

theorem gridSubMod_gridSubMod {N : ℕ} (k : Grid N) (m₁ m₂ : ℤ × ℤ) :
    gridSubMod (gridSubMod k m₁) m₂ = gridSubMod k (m₁ + m₂) := by
  apply Prod.ext <;> apply Fin.ext <;> apply Nat.cast_injective (R := ℤ)
  · rw [coe_fst_gridSubMod, coe_fst_gridSubMod, coe_fst_gridSubMod,
      Int.sub_emod (((k.1 : ℤ) - m₁.1) % (N : ℤ)), Int.emod_emod, ← Int.sub_emod]
    congr 1; simp [sub_sub]
  · rw [coe_snd_gridSubMod, coe_snd_gridSubMod, coe_snd_gridSubMod,
      Int.sub_emod (((k.2 : ℤ) - m₁.2) % (N : ℤ)), Int.emod_emod, ← Int.sub_emod]
    congr 1; simp [sub_sub]

private def gridSubModEquiv (N : ℕ) (m : ℤ × ℤ) : Grid N ≃ Grid N where
  toFun k := gridSubMod k m
  invFun k := gridSubMod k (-m)
  left_inv k := by simp [gridSubMod_gridSubMod]
  right_inv k := by simp [gridSubMod_gridSubMod]

private lemma modEq_gridSubMod_iff {N : ℕ} (k n : Grid N) (m : ℤ × ℤ) :
    (m.1 ≡ (k.1 : ℤ) - (n.1 : ℤ) [ZMOD N] ∧ m.2 ≡ (k.2 : ℤ) - (n.2 : ℤ) [ZMOD N]) ↔
      n = gridSubMod k m := by
  have hcoord : ∀ (a b : Fin N) (x : ℤ),
      x ≡ (a : ℤ) - (b : ℤ) [ZMOD N] ↔ (b : ℤ) = ((a : ℤ) - x) % (N : ℤ) := fun a b x ↦ by
    have hswap : x ≡ (a : ℤ) - (b : ℤ) [ZMOD N] ↔ (b : ℤ) ≡ (a : ℤ) - x [ZMOD N] := by
      simp only [Int.modEq_iff_dvd]
      exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, by linarith⟩, fun ⟨c, hc⟩ ↦ ⟨c, by linarith⟩⟩
    rw [hswap, Int.ModEq, Int.emod_eq_of_lt (Nat.cast_nonneg _) (Nat.cast_lt.mpr b.isLt)]
  rw [hcoord k.1 n.1 m.1, hcoord k.2 n.2 m.2, ← coe_fst_gridSubMod, ← coe_snd_gridSubMod]
  simp [Prod.ext_iff, Fin.ext_iff]

/-- Spatial sum representation of periodic convolution on `Grid N`. -/
theorem pconv_eq_sum_support {N : ℕ} (a : Filter2D) (u : Grid N → ℝ) (k : Grid N) :
    pconv a u k = ∑ m ∈ a.support, a m * u (gridSubMod k m) := by
  rw [pconv_def]
  simp_rw [periodize2D_def, Finset.sum_mul, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp [modEq_gridSubMod_iff k _ m]

theorem pconv_eq_sum_of_support_subset {N : ℕ} {s : Finset (ℤ × ℤ)} (a : Filter2D)
    (hs : a.support ⊆ s) (u : Grid N → ℝ) (k : Grid N) :
    pconv a u k = ∑ m ∈ s, a m * u (gridSubMod k m) := by
  rw [pconv_eq_sum_support]
  exact Finset.sum_subset hs fun m _ hm ↦ by simp [Finsupp.notMem_support_iff.mp hm]

@[simp, grind =]
theorem pconv_zero_left {N : ℕ} (u : Grid N → ℝ) : pconv 0 u = 0 := by
  ext k; simp [pconv_eq_sum_support]

@[simp, grind =]
theorem pconv_zero_right {N : ℕ} (a : Filter2D) : pconv a (0 : Grid N → ℝ) = 0 := by
  ext k; simp [pconv_eq_sum_support]

theorem pconv_add_left {N : ℕ} (a b : Filter2D) (u : Grid N → ℝ) :
    pconv (a + b) u = pconv a u + pconv b u := by
  classical
  ext k
  rw [Pi.add_apply, pconv_eq_sum_of_support_subset (a + b) Finsupp.support_add,
    pconv_eq_sum_of_support_subset a Finset.subset_union_left,
    pconv_eq_sum_of_support_subset b Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun m _ ↦ by simp [add_mul]

theorem pconv_add_right {N : ℕ} (a : Filter2D) (u v : Grid N → ℝ) :
    pconv a (u + v) = pconv a u + pconv a v := by
  ext k; simp [pconv_eq_sum_support, mul_add, Finset.sum_add_distrib]

theorem pconv_finset_sum_left {ι : Type*} {N : ℕ} (s : Finset ι) (a : ι → Filter2D)
    (u : Grid N → ℝ) : pconv (∑ i ∈ s, a i) u = ∑ i ∈ s, pconv (a i) u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, pconv_add_left, ih]

theorem pconv_finset_sum_right {ι : Type*} {N : ℕ} (a : Filter2D) (s : Finset ι)
    (u : ι → Grid N → ℝ) : pconv a (∑ i ∈ s, u i) = ∑ i ∈ s, pconv a (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, pconv_add_right, ih]

/-- Periodic convolution with the discrete Dirac filter is the identity on `Grid N`. -/
@[simp, grind =]
theorem pconv_dirac2D {N : ℕ} (u : Grid N → ℝ) : pconv dirac2D u = u := by
  ext k
  rw [dirac2D_def,
    pconv_eq_sum_of_support_subset (Finsupp.single (0, 0) 1) Finsupp.support_single_subset]
  simp [show ((0 : ℤ), (0 : ℤ)) = (0 : ℤ × ℤ) from rfl]

/-- Associativity linking non-periodic 2D filter convolution and periodic grid convolution:
$(\mathbf{a} \ast \mathbf{b}) \circledast \mathbf{u} =
\mathbf{a} \circledast (\mathbf{b} \circledast \mathbf{u})$. -/
theorem pconv_conv2D {N : ℕ} (a b : Filter2D) (u : Grid N → ℝ) :
    pconv (conv2D a b) u = pconv a (pconv b u) := by
  classical
  ext k
  let S := a.support.biUnion fun n ↦ b.support.image fun m ↦ n + m
  rw [pconv_eq_sum_of_support_subset (conv2D a b) (support_conv2D_subset a b)]
  simp_rw [conv2D_apply, Finset.sum_mul]
  rw [Finset.sum_comm, pconv_eq_sum_support]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [pconv_eq_sum_support, Finset.mul_sum]
  have hsub : b.support ⊆ S.image fun p ↦ p - n := fun m hm ↦ Finset.mem_image.mpr
    ⟨n + m, Finset.mem_biUnion.mpr ⟨n, hn, Finset.mem_image.mpr ⟨m, hm, rfl⟩⟩,
      add_sub_cancel_left n m⟩
  have hb_eq : ∑ m ∈ b.support, a n * (b m * u (gridSubMod (gridSubMod k n) m)) =
      ∑ m ∈ S.image (fun p ↦ p - n), a n * (b m * u (gridSubMod (gridSubMod k n) m)) :=
    Finset.sum_subset hsub fun m _ hm ↦ by simp [Finsupp.notMem_support_iff.mp hm]
  rw [hb_eq, Finset.sum_image (by intro p₁ _ p₂ _ h; exact sub_left_inj.mp h)]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [gridSubMod_gridSubMod, add_sub_cancel, mul_assoc]

/-- Discrete Young's inequality for periodic convolution on `Grid N`:
$\|\mathbf{a} \circledast \mathbf{u}\|_{\ell_1(\boldsymbol{\Omega})} \le
\|\mathbf{a}\|_{\ell_1(\mathbb{Z}^2)}\,\|\mathbf{u}\|_{\ell_1(\boldsymbol{\Omega})}$. -/
theorem gridL1Norm_pconv_le {N : ℕ} (a : Filter2D) (u : Grid N → ℝ) :
    gridL1Norm (pconv a u) ≤ filter2DL1Norm a * gridL1Norm u := by
  rw [gridL1Norm_def, filter2DL1Norm_def]
  calc ∑ k : Grid N, |pconv a u k|
      ≤ ∑ k : Grid N, ∑ m ∈ a.support, |a m| * |u (gridSubMod k m)| :=
        Finset.sum_le_sum fun k _ ↦ by
          rw [pconv_eq_sum_support]
          exact (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun m _ ↦ le_of_eq (abs_mul (a m) (u (gridSubMod k m))))
    _ = ∑ m ∈ a.support, |a m| * (∑ k : Grid N, |u (gridSubModEquiv N m k)|) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun m _ ↦ (Finset.mul_sum _ _ _).symm
    _ = (∑ m ∈ a.support, |a m|) * gridL1Norm u := by
        rw [Finset.sum_mul, gridL1Norm_def]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        congr 1
        exact Equiv.sum_comp (gridSubModEquiv N m) fun k ↦ |u k|

/-! ### 5. Adjointness and Multi-Level Perfect Reconstruction -/

theorem periodize2D_reflect2D (N : ℕ) (a : Filter2D) (k : ℤ × ℤ) :
    periodize2D N (reflect2D a) k = periodize2D N a (-k) := by
  classical
  have hsub1 : (reflect2D a).support ⊆ a.support.image (Neg.neg : ℤ × ℤ → ℤ × ℤ) :=
    support_reflect2D_subset a
  rw [periodize2D_def, periodize2D_def, Finset.sum_filter, Finset.sum_filter,
    Finset.sum_subset hsub1 (by intro m _ hm; simp [Finsupp.notMem_support_iff.mp hm]),
    Finset.sum_image neg_injective.injOn]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hmod : ∀ x y : ℤ, -x ≡ y [ZMOD N] ↔ x ≡ -y [ZMOD N] :=
    fun _ _ ↦ ⟨fun h ↦ by simpa using h.neg, fun h ↦ by simpa using h.neg⟩
  simp [hmod]

/-- Periodic convolution with $\mathbf{a}[-\cdot]$ is the $\ell_2(\boldsymbol{\Omega})$-adjoint of
periodic convolution with $\mathbf{a}$. -/
theorem inner_pconv_reflect {N : ℕ} (a : Filter2D) (u v : Grid N → ℝ) :
    ∑ k : Grid N, pconv (reflect2D a) u k * v k = ∑ k : Grid N, u k * pconv a v k := by
  simp_rw [pconv_def, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  have href : periodize2D N (reflect2D a) ((k.1 : ℤ) - (n.1 : ℤ), (k.2 : ℤ) - (n.2 : ℤ)) =
      periodize2D N a ((n.1 : ℤ) - (k.1 : ℤ), (n.2 : ℤ) - (k.2 : ℤ)) := by
    rw [periodize2D_reflect2D]; congr 1; ext <;> simp
  rw [href]; ring

/-- Single-level tight framelet perfect reconstruction on `Grid N`. -/
theorem IsUEP2D.singleLevel_perfect_recon {r N : ℕ} {a : BandIdx r → Filter2D}
    (ha : IsUEP2D a) (u : Grid N → ℝ) :
    ∑ α : BandIdx r, pconv (a α) (pconv (reflect2D (a α)) u) = u := by
  calc ∑ α : BandIdx r, pconv (a α) (pconv (reflect2D (a α)) u)
      = ∑ α : BandIdx r, pconv (conv2D (a α) (reflect2D (a α))) u := by simp only [← pconv_conv2D]
    _ = pconv (∑ α : BandIdx r, conv2D (a α) (reflect2D (a α))) u := by
        rw [← pconv_finset_sum_left]
    _ = pconv dirac2D u := by rw [ha.sum_conv_reflect_eq_dirac]
    _ = u := pconv_dirac2D u

/-- Single-level perfect reconstruction for dyadically upsampled UEP filters at scale $2^l$. -/
theorem IsUEP2D.upsample2D_perfect_recon {r N : ℕ} {a : BandIdx r → Filter2D}
    (ha : IsUEP2D a) (l : ℕ) (u : Grid N → ℝ) :
    ∑ α : BandIdx r,
      pconv (upsample2D l (a α)) (pconv (reflect2D (upsample2D l (a α))) u) = u := by
  calc ∑ α : BandIdx r, pconv (upsample2D l (a α)) (pconv (reflect2D (upsample2D l (a α))) u)
      = ∑ α : BandIdx r, pconv (conv2D (upsample2D l (a α)) (reflect2D (upsample2D l (a α)))) u :=
        by simp only [← pconv_conv2D]
    _ = pconv (∑ α : BandIdx r,
          conv2D (upsample2D l (a α)) (reflect2D (upsample2D l (a α)))) u := by
        rw [← pconv_finset_sum_left]
    _ = pconv dirac2D u := by rw [ha.sum_upsample2D_conv_reflect_eq_dirac l]
    _ = u := pconv_dirac2D u

/-- Cascade recursion for the multi-level framelet analysis operator. -/
theorem waveletAnalysis_succ {r N : ℕ} (a : BandIdx r → Filter2D) (l : ℕ)
    (α : BandIdx r) (u : Grid N → ℝ) :
    waveletAnalysis a (l + 1) α u =
      pconv (reflect2D (upsample2D (l + 1) (a α))) (waveletAnalysis a l (0, 0) u) := by
  rw [waveletAnalysis_def, multilevelFilter_succ, reflect2D_conv2D, pconv_conv2D,
    ← waveletAnalysis_def]

/-- Two-scale synthesis collapse at level $l + 1$ into the level-$l$ low-pass component. -/
theorem IsUEP2D.sum_pconv_multilevelFilter_succ {r N : ℕ} {a : BandIdx r → Filter2D}
    (ha : IsUEP2D a) (l : ℕ) (u : Grid N → ℝ) :
    ∑ α : BandIdx r,
      pconv (multilevelFilter a (l + 1) α) (waveletAnalysis a (l + 1) α u) =
    pconv (multilevelFilter a l (0, 0)) (waveletAnalysis a l (0, 0) u) := by
  have hterm : ∀ α : BandIdx r,
      pconv (multilevelFilter a (l + 1) α) (waveletAnalysis a (l + 1) α u) =
        pconv (multilevelFilter a l (0, 0)) (pconv (upsample2D (l + 1) (a α))
          (pconv (reflect2D (upsample2D (l + 1) (a α))) (waveletAnalysis a l (0, 0) u))) := by
    intro α; rw [multilevelFilter_succ, conv2D_comm, pconv_conv2D, waveletAnalysis_succ]
  simp_rw [hterm]
  rw [← pconv_finset_sum_right, ha.upsample2D_perfect_recon (l + 1)]

private lemma sum_highpass_add_lowpass {r : ℕ} {M : Type*} [AddCommMonoid M]
    (f : BandIdx r → M) :
    (∑ α : BandIdx r with α ≠ (0, 0), f α) + f (0, 0) = ∑ α : BandIdx r, f α := by
  have hmem : ((0 : Fin (r + 1)), (0 : Fin (r + 1))) ∈ (Finset.univ : Finset (BandIdx r)) :=
    Finset.mem_univ _
  have hfilt : Finset.filter (fun α : BandIdx r ↦ α ≠ (0, 0)) Finset.univ =
      Finset.univ.erase (0, 0) := by ext α; simp [and_comm]
  rw [hfilt, add_comm, Finset.add_sum_erase _ f hmem]

/-- Multi-level fast framelet perfect reconstruction $\mathbf{W}^T \mathbf{W} \mathbf{u} =
\mathbf{u}$ for $L \ge 1$ decomposition levels under the 2D Unitary Extension Principle. -/
theorem IsUEP2D.waveletSynthesis_waveletAnalysis_eq {r N : ℕ}
    {a : BandIdx r → Filter2D} (ha : IsUEP2D a) {L : ℕ} (hL : 1 ≤ L) (u : Grid N → ℝ) :
    waveletSynthesis a L (fun l α ↦ waveletAnalysis a l α u) = u := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hL
  induction m with
  | zero =>
    rw [waveletSynthesis_def]
    simp only [Nat.zero_add, zero_lt_one, ↓reduceIte, Nat.sub_self, Finset.range_one,
      Finset.sum_singleton]
    rw [sum_highpass_add_lowpass]
    simp_rw [waveletAnalysis_def, multilevelFilter_zero]
    exact ha.singleLevel_perfect_recon u
  | succ m ih =>
    have hstep : waveletSynthesis a (m + 1 + 1) (fun l α ↦ waveletAnalysis a l α u) =
        waveletSynthesis a (m + 1) (fun l α ↦ waveletAnalysis a l α u) := by
      rw [waveletSynthesis_def, waveletSynthesis_def]
      simp only [Nat.add_pos_right _ zero_lt_one, ↓reduceIte, Nat.add_sub_cancel]
      rw [Finset.sum_range_succ, add_assoc, sum_highpass_add_lowpass,
        ha.sum_pconv_multilevelFilter_succ m u]
    rw [hstep, ih (Nat.le_add_left 1 m)]

/-- Multi-level synthesis $\mathbf{W}^T$ is the $\ell_2(\boldsymbol{\Omega})$-adjoint of the
multi-level analysis operator $\mathbf{W}$. -/
theorem inner_waveletSynthesis_eq {r N : ℕ} (a : BandIdx r → Filter2D) {L : ℕ} (hL : 1 ≤ L)
    (c : ℕ → BandIdx r → Grid N → ℝ) (u : Grid N → ℝ) :
    ∑ k : Grid N, waveletSynthesis a L c k * u k =
      (∑ l ∈ Finset.range L, ∑ α : BandIdx r with α ≠ (0, 0),
        ∑ k : Grid N, c l α k * waveletAnalysis a l α u k) +
      ∑ k : Grid N, c (L - 1) (0, 0) k * waveletAnalysis a (L - 1) (0, 0) u k := by
  have hLpos : 0 < L := hL
  have hadj : ∀ (l : ℕ) (α : BandIdx r),
      ∑ k : Grid N, pconv (multilevelFilter a l α) (c l α) k * u k =
        ∑ k : Grid N, c l α k * waveletAnalysis a l α u k := by
    intro l α
    conv_lhs => rw [← reflect2D_reflect2D (multilevelFilter a l α)]
    rw [inner_pconv_reflect, ← waveletAnalysis_def]
  rw [waveletSynthesis_def]
  simp only [hLpos, ↓reduceIte, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  congr 1
  · simp_rw [Finset.sum_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun α _ ↦ hadj l α
  · exact hadj (L - 1) (0, 0)

/-- Discrete Parseval tight-frame identity on `Grid N`: the squared $\ell_2$-norm of $\mathbf{u}$
equals the sum of squared $\ell_2$-norms of its multi-level framelet coefficients. -/
theorem IsUEP2D.parseval_gridL2NormSq {r N : ℕ} {a : BandIdx r → Filter2D}
    (ha : IsUEP2D a) {L : ℕ} (hL : 1 ≤ L) (u : Grid N → ℝ) :
    gridL2NormSq u =
      (∑ l ∈ Finset.range L, ∑ α : BandIdx r with α ≠ (0, 0),
        gridL2NormSq (waveletAnalysis a l α u)) +
      gridL2NormSq (waveletAnalysis a (L - 1) (0, 0) u) := by
  have hrecon := ha.waveletSynthesis_waveletAnalysis_eq hL u
  calc gridL2NormSq u
      = ∑ k : Grid N, u k * u k := by simp [gridL2NormSq_def, sq]
    _ = ∑ k : Grid N, waveletSynthesis a L (fun l α ↦ waveletAnalysis a l α u) k * u k := by
        simp_rw [hrecon]
    _ = (∑ l ∈ Finset.range L, ∑ α : BandIdx r with α ≠ (0, 0),
          gridL2NormSq (waveletAnalysis a l α u)) +
        gridL2NormSq (waveletAnalysis a (L - 1) (0, 0) u) := by
        rw [inner_waveletSynthesis_eq a hL]
        simp [gridL2NormSq_def, sq]

end Papers.arxiv_2208_10416

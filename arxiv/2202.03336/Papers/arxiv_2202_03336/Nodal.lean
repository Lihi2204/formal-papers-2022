module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Sinan Ozkan, İbrahim Adalar, "Inverse
   nodal problems for Sturm-Liouville equation with nonlocal boundary conditions",
   arXiv:2202.03336, https://arxiv.org/abs/2202.03336, DOI:
   https://doi.org/10.1016/j.jmaa.2022.126904. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2202_03336.Lemma3

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Green's Identity (Eq. (16)), Eigenvalue Differences, and Dense Nodal Subsets (`arXiv:2202.03336`)

This module formalizes the Green / Wronskian integration-by-parts identity (Equation (16) in
Section 3.1 of `main.tex`, `arXiv:2202.03336`), the uniform
eigenvalue-difference bound `‖λ_n - λ̃_n‖ = O(1)` for problems sharing the same leading spectral
frequency, and the congruence-class dense nodal subset predicate `IsDenseNodalMod` needed for the
uniqueness and reconstruction theorems in Cases (i)–(iii).

## Main declarations

* `Papers.arxiv_2202_03336.wronskian_sub_eq_mul_integral`: Equation (16) Wronskian / Green
  identity on any subinterval `[a, b] ⊆ [0, 1]`.
* `Papers.arxiv_2202_03336.eigenfn_wronskian_norm_le_of_common_zero`,
  `Papers.arxiv_2202_03336.tendsto_eigenfn_wronskian_zero_of_common_zeros`: common-zero
  Wronskian estimate and convergence to `0` as `x_k → a`.
* `Papers.arxiv_2202_03336.norm_eigenvalSeq_sub_eventually_le`: uniform `O(1)` bound on
  `‖λ_n - λ̃_n‖` when `lemma1BaseFreq h H = lemma1BaseFreq h̃ H̃`.
* `Papers.arxiv_2202_03336.IsDenseNodalMod`, `Papers.arxiv_2202_03336.isDenseNodalMod_def`,
  `Papers.arxiv_2202_03336.isDenseNodalMod_iff`,
  `Papers.arxiv_2202_03336.isDenseNodalMod_of_eventually_eq`,
  `Papers.arxiv_2202_03336.exists_seq_nodalZeroSeq_tendsto_of_isDenseNodalMod`,
  `Papers.arxiv_2202_03336.isDenseNodalMod_univ`: dense nodal subsets modulo `M` and their
  properties.

## Source correspondence

* `main.tex` (`arXiv:2202.03336`), Section 3 (`lines 545–546`,
  `lines 579–582`, and Section 3.1 Eq. (16) `lines 600–634`).

## Formalization Notes

* `main.tex:545, 565, 784, 865` assume an arbitrary dense nodal subset `X₀ ⊂ X`, whereas
  uniqueness fails if `X₀` is dense only along a single residue class `m ≡ 0` modulo `2 r₀ r₁`
  (resp. `2 r₁`, `2 r₀`) or avoids `m ≡ 0`; `IsDenseNodalMod` tracks density per residue class
  modulo `M`. See `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology
open scoped Real

namespace Papers.arxiv_2202_03336

/-! ### Wronskian Identity (Equation (16)) and Eigenvalue Difference Bound -/

section WronskianAndEigenvalueDiff

private lemma wronskian_sub_eq_mul_integral_of_le {q : ℝ → ℝ} (_hq : ContinuousOn q (Icc 0 1))
    {lam₁ lam₂ : ℂ} {y₁ y₁' y₂ y₂' : ℝ → ℂ}
    (hy₁ : IsSturmEqOn q lam₁ y₁ y₁') (hy₂ : IsSturmEqOn q lam₂ y₂ y₂')
    {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (hab : a ≤ b) :
    (y₁' b * y₂ b - y₂' b * y₁ b) - (y₁' a * y₂ a - y₂' a * y₁ a) =
      (lam₂ - lam₁) * ∫ x in a..b, y₁ x * y₂ x := by
  let F : ℝ → ℂ := fun x ↦ y₁' x * y₂ x - y₂' x * y₁ x
  let F' : ℝ → ℂ := fun x ↦ (lam₂ - lam₁) * (y₁ x * y₂ x)
  have hsub : Icc a b ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ha.1 hb.2
  have hy₁_c : ContinuousOn y₁ (Icc 0 1) := fun x hx ↦ (hy₁.1 x hx).continuousWithinAt
  have hy₁'_c : ContinuousOn y₁' (Icc 0 1) := fun x hx ↦ (hy₁.2 x hx).continuousWithinAt
  have hy₂_c : ContinuousOn y₂ (Icc 0 1) := fun x hx ↦ (hy₂.1 x hx).continuousWithinAt
  have hy₂'_c : ContinuousOn y₂' (Icc 0 1) := fun x hx ↦ (hy₂.2 x hx).continuousWithinAt
  have hF_c : ContinuousOn F (Icc a b) :=
    ((hy₁'_c.mul hy₂_c).sub (hy₂'_c.mul hy₁_c)).mono hsub
  have hF'_c : ContinuousOn F' (Icc a b) :=
    (continuousOn_const.mul (hy₁_c.mul hy₂_c)).mono hsub
  have hF_deriv : ∀ x ∈ Ioo (min a b) (max a b), HasDerivWithinAt F (F' x) (Ioi x) x :=
    fun x hx ↦ by
    rw [min_eq_left hab, max_eq_right hab] at hx
    have hx01 : x ∈ Ioo (0 : ℝ) 1 := ⟨ha.1.trans_lt hx.1, lt_of_lt_of_le hx.2 hb.2⟩
    have hmem : Icc (0 : ℝ) 1 ∈ 𝓝 x := Icc_mem_nhds hx01.1 hx01.2
    have hx_icc : x ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hx01
    have hd1 : HasDerivAt y₁ (y₁' x) x := (hy₁.1 x hx_icc).hasDerivAt hmem
    have hd1' : HasDerivAt y₁' (((q x : ℂ) - lam₁) * y₁ x) x := (hy₁.2 x hx_icc).hasDerivAt hmem
    have hd2 : HasDerivAt y₂ (y₂' x) x := (hy₂.1 x hx_icc).hasDerivAt hmem
    have hd2' : HasDerivAt y₂' (((q x : ℂ) - lam₂) * y₂ x) x := (hy₂.2 x hx_icc).hasDerivAt hmem
    have hprod : HasDerivAt F (F' x) x :=
      ((hd1'.mul hd2).sub (hd2'.mul hd1)).congr_deriv (by dsimp only [F']; ring)
    exact hprod.hasDerivWithinAt
  have hint : IntervalIntegrable F' MeasureTheory.volume a b :=
    (hF'_c.mono (by rw [uIcc_of_le hab])).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right
    (by rwa [uIcc_of_le hab]) hF_deriv hint
  dsimp only [F, F'] at hftc
  rw [← hftc, intervalIntegral.integral_const_mul]

/-- **Equation (16) Wronskian / Green identity**: for two solutions `(y₁, y₁')` of
`-y'' + q y = lam₁ y` and `(y₂, y₂')` of `-y'' + q y = lam₂ y` on `[0, 1]` and any
`a, b ∈ [0, 1]`, `(y₁' b * y₂ b - y₂' b * y₁ b) - (y₁' a * y₂ a - y₂' a * y₁ a)` equals
`(lam₂ - lam₁) * ∫ x in a..b, y₁ x * y₂ x`. -/
theorem wronskian_sub_eq_mul_integral {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1))
    {lam₁ lam₂ : ℂ} {y₁ y₁' y₂ y₂' : ℝ → ℂ}
    (hy₁ : IsSturmEqOn q lam₁ y₁ y₁') (hy₂ : IsSturmEqOn q lam₂ y₂ y₂')
    {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    (y₁' b * y₂ b - y₂' b * y₁ b) - (y₁' a * y₂ a - y₂' a * y₁ a) =
      (lam₂ - lam₁) * ∫ x in a..b, y₁ x * y₂ x := by
  rcases le_total a b with hab | hba
  · exact wronskian_sub_eq_mul_integral_of_le hq hy₁ hy₂ ha hb hab
  · have h := wronskian_sub_eq_mul_integral_of_le hq hy₁ hy₂ hb ha hba
    rw [intervalIntegral.integral_symm b a]
    linear_combination -h

/-- **Common-zero Wronskian bound**: if `eigenfn q h γ₀ ξ₀ · lam₁` and
`eigenfn q h' γ₀' ξ₀' · lam₂` share a zero `x₀ ∈ [0, 1]` and are uniformly bounded by `M₁` and
`M₂` on `[0, 1]`, then at any `a ∈ [0, 1]` their Wronskian satisfies
`‖φ₁'(a) φ₂(a) - φ₂'(a) φ₁(a)‖ ≤ ‖lam₁ - lam₂‖ * M₁ * M₂ * |x₀ - a|`. -/
theorem eigenfn_wronskian_norm_le_of_common_zero {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1))
    {h h' : WithTop ℝ} {γ₀ γ₀' ξ₀ ξ₀' : ℝ} {lam₁ lam₂ : ℂ}
    {x₀ a M₁ M₂ : ℝ} (hx₀ : x₀ ∈ Icc (0 : ℝ) 1) (ha : a ∈ Icc (0 : ℝ) 1)
    (hz₁ : eigenfn q h γ₀ ξ₀ x₀ lam₁ = 0) (hz₂ : eigenfn q h' γ₀' ξ₀' x₀ lam₂ = 0)
    (hM₁ : ∀ t ∈ Icc (0 : ℝ) 1, ‖eigenfn q h γ₀ ξ₀ t lam₁‖ ≤ M₁)
    (hM₂ : ∀ t ∈ Icc (0 : ℝ) 1, ‖eigenfn q h' γ₀' ξ₀' t lam₂‖ ≤ M₂) :
    ‖eigenfnDeriv q h γ₀ ξ₀ a lam₁ * eigenfn q h' γ₀' ξ₀' a lam₂ -
        eigenfnDeriv q h' γ₀' ξ₀' a lam₂ * eigenfn q h γ₀ ξ₀ a lam₁‖ ≤
      ‖lam₁ - lam₂‖ * M₁ * M₂ * |x₀ - a| := by
  have hy₁ := isSturmEqOn_eigenfn hq h γ₀ ξ₀ lam₁
  have hy₂ := isSturmEqOn_eigenfn hq h' γ₀' ξ₀' lam₂
  have hid := wronskian_sub_eq_mul_integral hq hy₁ hy₂ ha hx₀
  rw [hz₁, hz₂, mul_zero, mul_zero, sub_zero, zero_sub] at hid
  have hneg : eigenfnDeriv q h γ₀ ξ₀ a lam₁ * eigenfn q h' γ₀' ξ₀' a lam₂ -
      eigenfnDeriv q h' γ₀' ξ₀' a lam₂ * eigenfn q h γ₀ ξ₀ a lam₁ =
      (lam₁ - lam₂) * ∫ t in a..x₀,
        eigenfn q h γ₀ ξ₀ t lam₁ * eigenfn q h' γ₀' ξ₀' t lam₂ := by
    linear_combination -hid
  have hM₁_nn : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ x₀ hx₀)
  have hint : ‖∫ t in a..x₀, eigenfn q h γ₀ ξ₀ t lam₁ * eigenfn q h' γ₀' ξ₀' t lam₂‖ ≤
      (M₁ * M₂) * |x₀ - a| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
    have ht_icc : t ∈ Icc (0 : ℝ) 1 := by
      rw [uIoc_eq_union] at ht
      rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨ha.1.trans h1.le, h2.trans hx₀.2⟩
      · exact ⟨hx₀.1.trans h1.le, h2.trans ha.2⟩
    rw [norm_mul]
    exact mul_le_mul (hM₁ t ht_icc) (hM₂ t ht_icc) (norm_nonneg _) hM₁_nn
  rw [hneg, norm_mul]
  calc ‖lam₁ - lam₂‖ * ‖∫ t in a..x₀, _‖ ≤ ‖lam₁ - lam₂‖ * (M₁ * M₂ * |x₀ - a|) :=
        mul_le_mul_of_nonneg_left hint (norm_nonneg _)
    _ = ‖lam₁ - lam₂‖ * M₁ * M₂ * |x₀ - a| := by ring

private lemma lemma1BaseFreq_bounds {h H : WithTop ℝ} (hCase : h ≠ ⊤ ∨ H ≠ ⊤) (n : ℕ) :
    (n : ℝ) * π ≤ lemma1BaseFreq h H n ∧ lemma1BaseFreq h H n ≤ ((n : ℝ) + 1 / 2) * π := by
  induction h using WithTop.recTopCoe with
  | top =>
    induction H using WithTop.recTopCoe with
    | top => exact absurd hCase (by simp)
    | coe H₀ => simp only [lemma1BaseFreq_top_coe]; exact ⟨by nlinarith [Real.pi_pos], le_rfl⟩
  | coe h₀ =>
    induction H using WithTop.recTopCoe with
    | top => simp only [lemma1BaseFreq_coe_top]; exact ⟨by nlinarith [Real.pi_pos], le_rfl⟩
    | coe H₀ => simp only [lemma1BaseFreq_coe_coe]; exact ⟨le_rfl, by nlinarith [Real.pi_pos]⟩

private lemma exists_abs_lemma1Kappa_bound (q : ℝ → ℝ) (h H : WithTop ℝ) (hCase : h ≠ ⊤ ∨ H ≠ ⊤)
    (γ₀ γ₁ ξ₀ ξ₁ : ℝ) :
    ∃ M ≥ (0 : ℝ), ∀ n : ℕ, |lemma1Kappa q h H γ₀ γ₁ ξ₀ ξ₁ n| ≤ M := by
  induction h using WithTop.recTopCoe with
  | top =>
    induction H using WithTop.recTopCoe with
    | top => exact absurd hCase (by simp)
    | coe H₀ =>
      exact ⟨|H₀ + ODE.sturmHalfInt q 1| + |γ₁|, by positivity,
        fun n ↦ by simp only [lemma1Kappa_top_coe]; exact abs_kappaCaseTwo_le q H₀ γ₁ ξ₁ n⟩
  | coe h₀ =>
    induction H using WithTop.recTopCoe with
    | top =>
      exact ⟨|ODE.sturmHalfInt q 1 - h₀| + |γ₀|, by positivity,
        fun n ↦ by simp only [lemma1Kappa_coe_top]; exact abs_kappaCaseThree_le q h₀ γ₀ ξ₀ n⟩
    | coe H₀ =>
      exact ⟨|ODE.sturmHalfInt q 1 + H₀ - h₀| + |γ₁| + |γ₀|, by positivity,
        fun n ↦ by
          simp only [lemma1Kappa_coe_coe]
          exact abs_kappaCaseOne_le q h₀ H₀ γ₀ γ₁ ξ₀ ξ₁ n⟩

/-- **Uniform `O(1)` eigenvalue difference bound**: for two problems sharing the same leading
spectral frequency `lemma1BaseFreq h H = lemma1BaseFreq h̃ H̃` (i.e. both in Case (i), or both
using half-integer `k_n⁰ = (n + 1/2) π`), `‖λ_n - λ̃_n‖ ≤ C` eventually. -/
theorem norm_eigenvalSeq_sub_eventually_le
    {q q' : ℝ → ℝ} (hq : ContDiffOn ℝ 1 q (Icc 0 1)) (hq' : ContDiffOn ℝ 1 q' (Icc 0 1))
    {h H h' H' : WithTop ℝ} (hCase : h ≠ ⊤ ∨ H ≠ ⊤) (hCase' : h' ≠ ⊤ ∨ H' ≠ ⊤)
    (hBase : lemma1BaseFreq h H = lemma1BaseFreq h' H')
    (γ₀ γ₁ γ₀' γ₁' : ℝ) {ξ₀ ξ₁ ξ₀' ξ₁' : ℝ}
    (hξ₀ : ξ₀ ∈ Icc (0 : ℝ) 1) (hξ₁ : ξ₁ ∈ Icc (0 : ℝ) 1)
    (hξ₀' : ξ₀' ∈ Icc (0 : ℝ) 1) (hξ₁' : ξ₁' ∈ Icc (0 : ℝ) 1) :
    ∃ C ≥ 0, ∀ᶠ n : ℕ in atTop,
      ‖eigenvalSeq q h H γ₀ γ₁ ξ₀ ξ₁ n -
          eigenvalSeq q' h' H' γ₀' γ₁' ξ₀' ξ₁' n‖ ≤ C := by
  obtain ⟨N₁, C₁, hC₁, hL1⟩ := lemma1 hq h H hCase γ₀ γ₁ hξ₀ hξ₁
  obtain ⟨N₂, C₂, hC₂, hL2⟩ := lemma1 hq' h' H' hCase' γ₀' γ₁' hξ₀' hξ₁'
  obtain ⟨M₁, hM₁, hκ₁⟩ := exists_abs_lemma1Kappa_bound q h H hCase γ₀ γ₁ ξ₀ ξ₁
  obtain ⟨M₂, hM₂, hκ₂⟩ := exists_abs_lemma1Kappa_bound q' h' H' hCase' γ₀' γ₁' ξ₀' ξ₁'
  let D : ℝ := C₁ + C₂ + (M₁ + M₂) / π
  let B : ℝ := 4 * π + (M₁ + M₂) / π + C₁ + C₂ + 2
  refine ⟨D * B, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (max 1 (max N₁ N₂))] with n hn
  have hn1 : 1 ≤ n := (le_max_left 1 _).trans hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn1
  have hn1_r : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn1
  have h1 := hL1 n ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
  have h2 := hL2 n ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
  let k₁ := eigenFreq q h H γ₀ γ₁ ξ₀ ξ₁ n
  let k₂ := eigenFreq q' h' H' γ₀' γ₁' ξ₀' ξ₁' n
  let k₀ := lemma1BaseFreq h H n
  have hk₀_bd := lemma1BaseFreq_bounds hCase n
  have hk₀_pos : 0 < k₀ := lt_of_lt_of_le (mul_pos hn_pos Real.pi_pos) hk₀_bd.1
  have h2' := h2.2.2.2.2
  rw [← hBase] at h2'
  have hκ_dif : |(lemma1Kappa q h H γ₀ γ₁ ξ₀ ξ₁ n - lemma1Kappa q' h' H' γ₀' γ₁' ξ₀' ξ₁' n) / k₀| ≤
      ((M₁ + M₂) / π) / (n : ℝ) := by
    rw [abs_div, abs_of_pos hk₀_pos]
    calc |lemma1Kappa q h H γ₀ γ₁ ξ₀ ξ₁ n - lemma1Kappa q' h' H' γ₀' γ₁' ξ₀' ξ₁' n| / k₀
        ≤ (M₁ + M₂) / ((n : ℝ) * π) :=
          div_le_div₀ (by positivity) ((abs_sub _ _).trans (add_le_add (hκ₁ n) (hκ₂ n)))
            (mul_pos hn_pos Real.pi_pos) hk₀_bd.1
      _ = ((M₁ + M₂) / π) / (n : ℝ) := by ring
  have hC1_le : C₁ / (n : ℝ) ^ 2 ≤ C₁ / (n : ℝ) :=
    div_le_div_of_nonneg_left hC₁ hn_pos (by nlinarith)
  have hC2_le : C₂ / (n : ℝ) ^ 2 ≤ C₂ / (n : ℝ) :=
    div_le_div_of_nonneg_left hC₂ hn_pos (by nlinarith)
  have hkdif : |k₁ - k₂| ≤ D / (n : ℝ) := by
    have hid : k₁ - k₂ =
        (k₁ - (k₀ + lemma1Kappa q h H γ₀ γ₁ ξ₀ ξ₁ n / k₀)) -
        (k₂ - (k₀ + lemma1Kappa q' h' H' γ₀' γ₁' ξ₀' ξ₁' n / k₀)) +
        (lemma1Kappa q h H γ₀ γ₁ ξ₀ ξ₁ n - lemma1Kappa q' h' H' γ₀' γ₁' ξ₀' ξ₁' n) / k₀ := by
      ring
    rw [hid]
    calc |(_ - _) + _| ≤ |_ - _| + |(_ - _) / k₀| := abs_add_le _ _
      _ ≤ (|k₁ - _| + |k₂ - _|) + |(_ - _) / k₀| := add_le_add (abs_sub _ _) le_rfl
      _ ≤ (C₁ / (n : ℝ) + C₂ / (n : ℝ)) + ((M₁ + M₂) / π) / (n : ℝ) :=
          add_le_add (add_le_add (h1.2.2.2.2.trans hC1_le) (h2'.trans hC2_le)) hκ_dif
      _ = D / (n : ℝ) := by dsimp only [D]; ring
  have hsum_single : ∀ {k κ C₀ M₀ : ℝ},
      |k - (k₀ + κ / k₀)| ≤ C₀ / (n : ℝ) ^ 2 → |κ| ≤ M₀ → 0 ≤ C₀ → 0 ≤ M₀ →
      k ≤ (2 * π + M₀ / π + C₀ + 1) * (n : ℝ) := fun {k κ C₀ M₀} hk hκ hC₀ hM₀ ↦ by
    have hk_up : k ≤ k₀ + |κ / k₀| + C₀ / (n : ℝ) ^ 2 := by
      have h1a := (abs_le.1 hk).2
      have h1b := le_abs_self (κ / k₀)
      linarith
    have hκ_le : |κ / k₀| ≤ (M₀ / π) * (n : ℝ) := by
      rw [abs_div, abs_of_pos hk₀_pos]
      calc |κ| / k₀ ≤ M₀ / ((n : ℝ) * π) :=
            div_le_div₀ hM₀ hκ (mul_pos hn_pos Real.pi_pos) hk₀_bd.1
        _ ≤ M₀ / (1 * π) :=
          div_le_div_of_nonneg_left hM₀ (by positivity) (by nlinarith [Real.pi_pos])
        _ = (M₀ / π) * 1 := by ring
        _ ≤ (M₀ / π) * (n : ℝ) := mul_le_mul_of_nonneg_left hn1_r (by positivity)
    have hC_le : C₀ / (n : ℝ) ^ 2 ≤ C₀ * (n : ℝ) := by
      calc C₀ / (n : ℝ) ^ 2 ≤ C₀ / 1 :=
            div_le_div_of_nonneg_left hC₀ zero_lt_one (one_le_pow₀ hn1_r)
        _ = C₀ * 1 := by ring
        _ ≤ C₀ * (n : ℝ) := mul_le_mul_of_nonneg_left hn1_r hC₀
    have hk₀_2pi : k₀ ≤ 2 * π * (n : ℝ) := hk₀_bd.2.trans (by nlinarith [Real.pi_pos])
    linarith
  have hk₁_ub : k₁ ≤ (2 * π + M₁ / π + C₁ + 1) * (n : ℝ) :=
    hsum_single h1.2.2.2.2 (hκ₁ n) hC₁ hM₁
  have hk₂_ub : k₂ ≤ (2 * π + M₂ / π + C₂ + 1) * (n : ℝ) :=
    hsum_single h2' (hκ₂ n) hC₂ hM₂
  have hksum : |k₁ + k₂| ≤ B * (n : ℝ) := by
    rw [abs_of_pos (add_pos h1.1 h2.1)]
    calc k₁ + k₂ ≤ (2 * π + M₁ / π + C₁ + 1) * (n : ℝ) + (2 * π + M₂ / π + C₂ + 1) * (n : ℝ) :=
          add_le_add hk₁_ub hk₂_ub
      _ = B * (n : ℝ) := by dsimp only [B]; ring
  rw [h1.2.1, h2.2.1, ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, show k₁ ^ 2 - k₂ ^ 2 = (k₁ - k₂) * (k₁ + k₂) by ring,
    abs_mul]
  calc |k₁ - k₂| * |k₁ + k₂| ≤ (D / (n : ℝ)) * (B * (n : ℝ)) :=
        mul_le_mul hkdif hksum (abs_nonneg _) (by positivity)
    _ = D * B := by field_simp [hn_pos.ne']

private lemma exists_eigenfn_uniform_bound {q : ℝ → ℝ} (hq : ContDiffOn ℝ 1 q (Icc 0 1))
    (h H : WithTop ℝ) (hCase : h ≠ ⊤ ∨ H ≠ ⊤) (γ₀ γ₁ : ℝ)
    {ξ₀ ξ₁ : ℝ} (hξ₀ : ξ₀ ∈ Icc (0 : ℝ) 1) (hξ₁ : ξ₁ ∈ Icc (0 : ℝ) 1) :
    ∃ N₀ : ℕ, ∃ M ≥ 0, ∀ n ≥ N₀, ∀ x ∈ Icc (0 : ℝ) 1,
      ‖eigenfn q h γ₀ ξ₀ x (eigenvalSeq q h H γ₀ γ₁ ξ₀ ξ₁ n)‖ ≤ M := by
  induction h using WithTop.recTopCoe with
  | top =>
    induction H using WithTop.recTopCoe with
    | top => exact absurd hCase (by simp)
    | coe H₀ =>
      obtain ⟨N₁, C₁, hC₁, hL1⟩ := lemma1_caseTwo hq H₀ γ₀ γ₁ ξ₀ hξ₁
      obtain ⟨N₂, K, hK, _, _, hL2⟩ := lemma2_caseTwo_neg hq H₀ γ₀ γ₁ ξ₀ hξ₁
      obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hq.continuousOn
      have hM₀_nn : 0 ≤ M₀ := (norm_nonneg (q 0)).trans (hM₀ 0 ⟨le_rfl, zero_le_one⟩)
      have hM_q : ∀ t ∈ Icc (0 : ℝ) 1, |q t| ≤ M₀ := fun t ht ↦ by
        simpa only [Real.norm_eq_abs] using hM₀ t ht
      let M_k : ℝ := |H₀ + ODE.sturmHalfInt q 1| + |γ₁|
      let N_cut : ℕ := max 1 (Nat.ceil (M_k / π + C₁ + 1))
      refine ⟨max N_cut (max N₁ N₂), 1 + M₀ / 2 + K, by positivity, fun n hn x hx ↦ ?_⟩
      have hnc : N_cut ≤ n := (le_max_left _ _).trans hn
      have hn1 : 1 ≤ n := (le_max_left 1 _).trans hnc
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn1
      have hn1_r : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn1
      have h1 := hL1 n ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
      have h2 := (hL2 n ((le_max_right _ _).trans ((le_max_right _ _).trans hn)) x hx).1
      set k := eigenFreq q ⊤ (H₀ : WithTop ℝ) γ₀ γ₁ ξ₀ ξ₁ n
      have hceil : M_k / π + C₁ + 1 ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 1 _).trans hnc)
      have hκ_le : |kappaCaseTwo q H₀ γ₁ ξ₁ n / (((n : ℝ) + 1 / 2) * π)| ≤ M_k / π := by
        have hk₀_pos : 0 < ((n : ℝ) + 1 / 2) * π := by positivity
        rw [abs_div, abs_of_pos hk₀_pos]
        exact div_le_div₀ (by positivity) (abs_kappaCaseTwo_le q H₀ γ₁ ξ₁ n) Real.pi_pos
          (by nlinarith [Real.pi_pos])
      have hC_le : C₁ / (n : ℝ) ^ 2 ≤ C₁ :=
        div_le_self hC₁ (one_le_pow₀ hn1_r)
      have hk_ge : 1 ≤ k := by
        have hlo : ((n : ℝ) + 1 / 2) * π + kappaCaseTwo q H₀ γ₁ ξ₁ n / (((n : ℝ) + 1 / 2) * π) -
            C₁ / (n : ℝ) ^ 2 ≤ k := by linarith [(abs_le.1 h1.2.2.2.2).1]
        have hneg : -(M_k / π) ≤ kappaCaseTwo q H₀ γ₁ ξ₁ n / (((n : ℝ) + 1 / 2) * π) := by
          linarith [(abs_le.1 hκ_le).1]
        have hpi3 : 3 * (n : ℝ) ≤ ((n : ℝ) + 1 / 2) * π := by nlinarith [Real.pi_gt_three]
        linarith
      have hQ : |ODE.sturmHalfInt q x| ≤ M₀ / 2 := by
        rw [ODE.sturmHalfInt_def, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
        have hi : ‖∫ t in (0 : ℝ)..x, q t‖ ≤ M₀ * |x - 0| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ by
            rw [uIoc_of_le hx.1] at ht
            simpa only [Real.norm_eq_abs] using hM_q t ⟨ht.1.le, ht.2.trans hx.2⟩
        have hi' : |∫ t in (0 : ℝ)..x, q t| ≤ M₀ := by
          have habs : |x - 0| ≤ 1 := by rw [sub_zero, abs_of_nonneg hx.1]; exact hx.2
          simpa only [Real.norm_eq_abs] using
            hi.trans ((mul_le_mul_of_nonneg_left habs hM₀_nn).trans_eq (mul_one M₀))
        linarith
      have hsin_le : ‖Complex.sin ((k : ℂ) * x) / (k : ℂ)‖ ≤ 1 := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_sin, ← Complex.ofReal_div,
          Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos h1.1]
        exact (div_le_one h1.1).2 ((Real.abs_sin_le_one _).trans hk_ge)
      have hcos_le : ‖(ODE.sturmHalfInt q x : ℂ) * Complex.cos ((k : ℂ) * x) / (k : ℂ) ^ 2‖ ≤
          M₀ / 2 := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_cos, ← Complex.ofReal_mul,
          ← Complex.ofReal_pow, ← Complex.ofReal_div, Complex.norm_real, Real.norm_eq_abs,
          abs_div, abs_mul, abs_pow, abs_of_pos h1.1]
        have h1_sq : 1 ≤ k ^ 2 := one_le_pow₀ hk_ge
        calc |ODE.sturmHalfInt q x| * |Real.cos (k * x)| / k ^ 2
            ≤ ((M₀ / 2) * 1) / 1 :=
              div_le_div₀ (by positivity) (mul_le_mul hQ (Real.abs_cos_le_one _) (abs_nonneg _)
                (by positivity)) zero_lt_one h1_sq
          _ = M₀ / 2 := by ring
      have hK_le : K / (n : ℝ) ^ 3 ≤ K := div_le_self hK (one_le_pow₀ hn1_r)
      have htri := norm_add_le
        (-eigenfn q ⊤ γ₀ ξ₀ x (eigenvalSeq q ⊤ (H₀ : WithTop ℝ) γ₀ γ₁ ξ₀ ξ₁ n) -
          (Complex.sin ((k : ℂ) * x) / (k : ℂ) -
            (ODE.sturmHalfInt q x : ℂ) * Complex.cos ((k : ℂ) * x) / (k : ℂ) ^ 2))
        (Complex.sin ((k : ℂ) * x) / (k : ℂ) -
          (ODE.sturmHalfInt q x : ℂ) * Complex.cos ((k : ℂ) * x) / (k : ℂ) ^ 2)
      rw [sub_add_cancel, norm_neg] at htri
      have hsub_le := htri.trans (add_le_add (h2.trans hK_le) (norm_sub_le _ _))
      linarith
  | coe h₀ =>
    induction H using WithTop.recTopCoe with
    | top =>
      obtain ⟨N₀, _, _, _, _, M, hM, hL2⟩ := lemma2_caseThree hq h₀ γ₀ γ₁ hξ₀ ξ₁
      exact ⟨N₀, M, hM, fun n hn x hx ↦ ((hL2 n hn).2 x hx).1⟩
    | coe H₀ =>
      obtain ⟨N₀, _, _, _, _, M, hM, hL2⟩ := lemma2_caseOne hq h₀ H₀ γ₀ γ₁ hξ₀ hξ₁
      exact ⟨N₀, M, hM, fun n hn x hx ↦ (hL2 n hn x hx).1⟩

/-- **Equation (16) limit at an accumulation point**: if `eigenfn q h γ₀ ξ₀ · λ_{idx k}` and
`eigenfn q h' γ₀' ξ₀' · λ'_{idx k}` vanish at common points `x_k ∈ [0, 1]` converging to
`a ∈ [0, 1]` with `idx k → ∞` and `lemma1BaseFreq h H = lemma1BaseFreq h' H'`, then their
Wronskian at `a` converges to `0`. -/
theorem tendsto_eigenfn_wronskian_zero_of_common_zeros
    {q : ℝ → ℝ} (hq : ContDiffOn ℝ 1 q (Icc 0 1))
    {h H h' H' : WithTop ℝ} (hCase : h ≠ ⊤ ∨ H ≠ ⊤) (hCase' : h' ≠ ⊤ ∨ H' ≠ ⊤)
    (hBase : lemma1BaseFreq h H = lemma1BaseFreq h' H')
    (γ₀ γ₁ γ₀' γ₁' : ℝ) {ξ₀ ξ₁ ξ₀' ξ₁' : ℝ}
    (hξ₀ : ξ₀ ∈ Icc (0 : ℝ) 1) (hξ₁ : ξ₁ ∈ Icc (0 : ℝ) 1)
    (hξ₀' : ξ₀' ∈ Icc (0 : ℝ) 1) (hξ₁' : ξ₁' ∈ Icc (0 : ℝ) 1)
    {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    {idx : ℕ → ℕ} {x_seq : ℕ → ℝ}
    (hidx : Tendsto idx atTop atTop)
    (hx_mem : ∀ᶠ k in atTop, x_seq k ∈ Icc (0 : ℝ) 1)
    (hx_lim : Tendsto x_seq atTop (𝓝 a))
    (hz₁ : ∀ᶠ k in atTop,
      eigenfn q h γ₀ ξ₀ (x_seq k) (eigenvalSeq q h H γ₀ γ₁ ξ₀ ξ₁ (idx k)) = 0)
    (hz₂ : ∀ᶠ k in atTop,
      eigenfn q h' γ₀' ξ₀' (x_seq k) (eigenvalSeq q h' H' γ₀' γ₁' ξ₀' ξ₁' (idx k)) = 0) :
    Tendsto (fun k ↦
      eigenfnDeriv q h γ₀ ξ₀ a (eigenvalSeq q h H γ₀ γ₁ ξ₀ ξ₁ (idx k)) *
          eigenfn q h' γ₀' ξ₀' a (eigenvalSeq q h' H' γ₀' γ₁' ξ₀' ξ₁' (idx k)) -
        eigenfnDeriv q h' γ₀' ξ₀' a (eigenvalSeq q h' H' γ₀' γ₁' ξ₀' ξ₁' (idx k)) *
          eigenfn q h γ₀ ξ₀ a (eigenvalSeq q h H γ₀ γ₁ ξ₀ ξ₁ (idx k)))
      atTop (𝓝 0) := by
  obtain ⟨C, hC, hlam⟩ :=
    norm_eigenvalSeq_sub_eventually_le hq hq hCase hCase' hBase γ₀ γ₁ γ₀' γ₁' hξ₀ hξ₁ hξ₀' hξ₁'
  obtain ⟨N₁, M₁, hM₁, hbd₁⟩ := exists_eigenfn_uniform_bound hq h H hCase γ₀ γ₁ hξ₀ hξ₁
  obtain ⟨N₂, M₂, hM₂, hbd₂⟩ := exists_eigenfn_uniform_bound hq h' H' hCase' γ₀' γ₁' hξ₀' hξ₁'
  have hbnd : ∀ᶠ k in atTop,
      ‖eigenfnDeriv q h γ₀ ξ₀ a (eigenvalSeq q h H γ₀ γ₁ ξ₀ ξ₁ (idx k)) *
          eigenfn q h' γ₀' ξ₀' a (eigenvalSeq q h' H' γ₀' γ₁' ξ₀' ξ₁' (idx k)) -
        eigenfnDeriv q h' γ₀' ξ₀' a (eigenvalSeq q h' H' γ₀' γ₁' ξ₀' ξ₁' (idx k)) *
          eigenfn q h γ₀ ξ₀ a (eigenvalSeq q h H γ₀ γ₁ ξ₀ ξ₁ (idx k))‖ ≤
        (C * M₁ * M₂) * |x_seq k - a| := by
    filter_upwards [hidx.eventually hlam, hidx.eventually (eventually_ge_atTop N₁),
      hidx.eventually (eventually_ge_atTop N₂), hx_mem, hz₁, hz₂] with
        k hlamk hn1 hn2 hxm hz1k hz2k
    have hw := eigenfn_wronskian_norm_le_of_common_zero hq.continuousOn hxm ha hz1k hz2k
      (hbd₁ _ hn1) (hbd₂ _ hn2)
    refine hw.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hlamk hM₁) hM₂
  have hzero : Tendsto (fun k ↦ (C * M₁ * M₂) * |x_seq k - a|) atTop (𝓝 0) := by
    have hsub : Tendsto (fun k ↦ |x_seq k - a|) atTop (𝓝 0) := by
      simpa only [Real.dist_eq] using tendsto_iff_dist_tendsto_zero.1 hx_lim
    simpa only [mul_zero] using hsub.const_mul (C * M₁ * M₂)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbnd hzero

end WronskianAndEigenvalueDiff

/-! ### Congruence-Class Dense Nodal Subsets -/

section DenseNodalSubset

/-- Predicate stating that the selected nodal zero index subset `S : ∀ n, Set (Fin n)` is dense
in `[0, 1]` along the congruence class `n ≡ r [MOD M]`. -/
def IsDenseNodalMod (S : ∀ n : ℕ, Set (Fin n)) (q : ℝ → ℝ) (h H : WithTop ℝ)
    (γ₀ γ₁ ξ₀ ξ₁ : ℝ) (M r : ℕ) : Prop :=
  0 < M ∧ ∀ x ∈ Icc (0 : ℝ) 1, ∀ ε > 0, ∀ N : ℕ,
    ∃ n ≥ N, n % M = r % M ∧ ∃ j ∈ S n,
      |nodalZeroSeq q h H γ₀ γ₁ ξ₀ ξ₁ n j - x| < ε

/-- Definitional unfolding of `IsDenseNodalMod`. -/
theorem isDenseNodalMod_def (S : ∀ n : ℕ, Set (Fin n)) (q : ℝ → ℝ) (h H : WithTop ℝ)
    (γ₀ γ₁ ξ₀ ξ₁ : ℝ) (M r : ℕ) :
    IsDenseNodalMod S q h H γ₀ γ₁ ξ₀ ξ₁ M r =
      (0 < M ∧ ∀ x ∈ Icc (0 : ℝ) 1, ∀ ε > 0, ∀ N : ℕ,
        ∃ n ≥ N, n % M = r % M ∧ ∃ j ∈ S n,
          |nodalZeroSeq q h H γ₀ γ₁ ξ₀ ξ₁ n j - x| < ε) := by
  rfl

/-- Characterization of `IsDenseNodalMod`. -/
@[simp, grind =]
theorem isDenseNodalMod_iff {S : ∀ n : ℕ, Set (Fin n)} {q : ℝ → ℝ} {h H : WithTop ℝ}
    {γ₀ γ₁ ξ₀ ξ₁ : ℝ} {M r : ℕ} :
    IsDenseNodalMod S q h H γ₀ γ₁ ξ₀ ξ₁ M r ↔
      0 < M ∧ ∀ x ∈ Icc (0 : ℝ) 1, ∀ ε > 0, ∀ N : ℕ,
        ∃ n ≥ N, n % M = r % M ∧ ∃ j ∈ S n,
          |nodalZeroSeq q h H γ₀ γ₁ ξ₀ ξ₁ n j - x| < ε :=
  Iff.rfl

/-- Transfer of `IsDenseNodalMod` when two problems agree eventually on the selected nodal
indices `j ∈ S n`. -/
theorem isDenseNodalMod_of_eventually_eq {S : ∀ n : ℕ, Set (Fin n)}
    {q q' : ℝ → ℝ} {h H h' H' : WithTop ℝ} {γ₀ γ₁ γ₀' γ₁' ξ₀ ξ₁ ξ₀' ξ₁' : ℝ} {M r : ℕ}
    (hd : IsDenseNodalMod S q h H γ₀ γ₁ ξ₀ ξ₁ M r)
    (heq : ∀ᶠ n : ℕ in atTop, ∀ j ∈ S n,
      nodalZeroSeq q h H γ₀ γ₁ ξ₀ ξ₁ n j = nodalZeroSeq q' h' H' γ₀' γ₁' ξ₀' ξ₁' n j) :
    IsDenseNodalMod S q' h' H' γ₀' γ₁' ξ₀' ξ₁' M r := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 heq
  refine ⟨hd.1, fun x hx ε hε N ↦ ?_⟩
  obtain ⟨n, hn, hmod, j, hjS, hdist⟩ := hd.2 x hx ε hε (max N N₀)
  refine ⟨n, (le_max_left _ _).trans hn, hmod, j, hjS, ?_⟩
  rwa [← hN₀ n ((le_max_right _ _).trans hn) j hjS]

/-- Extract from `IsDenseNodalMod ... M r` a strictly increasing index sequence `idx : ℕ → ℕ` in
the congruence class `idx k ≡ r [MOD M]` and selected indices `j k ∈ S (idx k)` such that
`nodalZeroSeq ... (idx k) (j k) → x`. -/
theorem exists_seq_nodalZeroSeq_tendsto_of_isDenseNodalMod
    {S : ∀ n : ℕ, Set (Fin n)} {q : ℝ → ℝ} {h H : WithTop ℝ} {γ₀ γ₁ ξ₀ ξ₁ : ℝ} {M r : ℕ}
    (hd : IsDenseNodalMod S q h H γ₀ γ₁ ξ₀ ξ₁ M r) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ∃ (idx : ℕ → ℕ) (j : ∀ k : ℕ, Fin (idx k)),
      StrictMono idx ∧ (∀ k, idx k % M = r % M) ∧ (∀ k, j k ∈ S (idx k)) ∧
      Tendsto (fun k ↦ nodalZeroSeq q h H γ₀ γ₁ ξ₀ ξ₁ (idx k) (j k)) atTop (𝓝 x) := by
  classical
  have step : ∀ (k N : ℕ), ∃ p : Σ n : ℕ, Fin n,
      N ≤ p.1 ∧ p.1 % M = r % M ∧ p.2 ∈ S p.1 ∧
        |nodalZeroSeq q h H γ₀ γ₁ ξ₀ ξ₁ p.1 p.2 - x| < 1 / ((k : ℝ) + 1) := fun k N ↦ by
    obtain ⟨n, hn, hmod, j, hjS, hdist⟩ := hd.2 x hx (1 / ((k : ℝ) + 1)) (by positivity) N
    exact ⟨⟨n, j⟩, hn, hmod, hjS, hdist⟩
  let seq : ℕ → Σ n : ℕ, Fin n := Nat.rec
    (step 0 0).choose
    (fun k prev ↦ (step (k + 1) (prev.1 + 1)).choose)
  have hseq0 : (seq 0).1 % M = r % M ∧ (seq 0).2 ∈ S (seq 0).1 ∧
      |nodalZeroSeq q h H γ₀ γ₁ ξ₀ ξ₁ (seq 0).1 (seq 0).2 - x| < 1 / (((0 : ℕ) : ℝ) + 1) := by
    have hs := (step 0 0).choose_spec
    exact ⟨hs.2.1, hs.2.2.1, hs.2.2.2⟩
  have hseq_succ : ∀ k : ℕ, (seq k).1 < (seq (k + 1)).1 ∧
      (seq (k + 1)).1 % M = r % M ∧ (seq (k + 1)).2 ∈ S (seq (k + 1)).1 ∧
      |nodalZeroSeq q h H γ₀ γ₁ ξ₀ ξ₁ (seq (k + 1)).1 (seq (k + 1)).2 - x| <
        1 / (((k + 1 : ℕ) : ℝ) + 1) := fun k ↦ by
    have hs := (step (k + 1) ((seq k).1 + 1)).choose_spec
    exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2⟩
  refine ⟨fun k ↦ (seq k).1, fun k ↦ (seq k).2,
    strictMono_nat_of_lt_succ fun k ↦ (hseq_succ k).1, ?_, ?_, ?_⟩
  · intro k; cases k with | zero => exact hseq0.1 | succ k => exact (hseq_succ k).2.1
  · intro k; cases k with | zero => exact hseq0.2.1 | succ k => exact (hseq_succ k).2.2.1
  · rw [Metric.tendsto_atTop]
    intro ε hε
    refine ⟨Nat.ceil (1 / ε) + 1, fun k hk ↦ ?_⟩
    have hceil : 1 / ε < (k : ℝ) + 1 := by
      have h1 : 1 / ε ≤ (Nat.ceil (1 / ε) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (1 / ε) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have hlt : 1 / ((k : ℝ) + 1) < ε := (div_lt_iff₀ (by positivity : 0 < (k : ℝ) + 1)).2 <| by
      rw [mul_comm]; exact (div_lt_iff₀ hε).1 hceil
    have hdist : |nodalZeroSeq q h H γ₀ γ₁ ξ₀ ξ₁ (seq k).1 (seq k).2 - x| <
        1 / ((k : ℝ) + 1) := by
      cases k with | zero => exact hseq0.2.2 | succ k => exact (hseq_succ k).2.2.2
    simpa only [Real.dist_eq] using hdist.trans hlt

private lemma affine_grid_approx {n : ℕ} (hn : 1 ≤ n) {a b x : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1 / 2) (hx : x ∈ Icc (0 : ℝ) 1) :
    let j : Fin n := ⟨min (n - 1) (Nat.floor ((n : ℝ) * x)),
      lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hn zero_lt_one)⟩
    |((j : ℝ) + a) / ((n : ℝ) + b) - x| ≤ 2 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hnb_pos : 0 < (n : ℝ) + b := by linarith
  let m : ℕ := min (n - 1) (Nat.floor ((n : ℝ) * x))
  have hm_cast : ((⟨m, lt_of_le_of_lt (min_le_left _ _)
      (Nat.sub_lt hn zero_lt_one)⟩ : Fin n) : ℝ) = (m : ℝ) := rfl
  dsimp only
  rw [hm_cast]
  have hmul_lo : (m : ℝ) - 1 < (n : ℝ) * x := by
    have hfl : ((Nat.floor ((n : ℝ) * x) : ℕ) : ℝ) ≤ (n : ℝ) * x :=
      Nat.floor_le (mul_nonneg hn_pos.le hx.1)
    have hml : (m : ℝ) ≤ Nat.floor ((n : ℝ) * x) := by exact_mod_cast min_le_right _ _
    linarith
  have hmul_hi : (n : ℝ) * x ≤ (m : ℝ) + 1 := by
    rcases le_total (n - 1) (Nat.floor ((n : ℝ) * x)) with hge | hle
    · have hm_eq : m = n - 1 := min_eq_left hge
      have hn_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn, Nat.cast_one]
      have hx1 : (n : ℝ) * x ≤ n := by nlinarith [hx.2]
      rw [hm_eq, hn_cast]
      linarith
    · have hm_eq : m = Nat.floor ((n : ℝ) * x) := min_eq_right hle
      rw [hm_eq]
      exact (Nat.lt_floor_add_one ((n : ℝ) * x)).le
  have hnum : |((m : ℝ) + a) - x * ((n : ℝ) + b)| ≤ 2 := by
    have h1 : -2 ≤ ((m : ℝ) + a) - x * ((n : ℝ) + b) := by nlinarith [hx.1, hx.2]
    have h2 : ((m : ℝ) + a) - x * ((n : ℝ) + b) ≤ 2 := by nlinarith [hx.1, hx.2]
    exact abs_le.2 ⟨h1, h2⟩
  rw [show ((m : ℝ) + a) / ((n : ℝ) + b) - x =
      (((m : ℝ) + a) - x * ((n : ℝ) + b)) / ((n : ℝ) + b) by field_simp [hnb_pos.ne'],
    abs_div, abs_of_pos hnb_pos]
  exact div_le_div₀ (by positivity) hnum hn_pos (by linarith)

private lemma exists_unif_nodal_zero_o_inv {q : ℝ → ℝ} (hq : ContDiffOn ℝ 1 q (Icc 0 1))
    (h H : WithTop ℝ) (hCase : h ≠ ⊤ ∨ H ≠ ⊤) (γ₀ γ₁ : ℝ)
    {ξ₀ ξ₁ : ℝ} (hξ₀ : ξ₀ ∈ Icc (0 : ℝ) 1) (hξ₁ : ξ₁ ∈ Icc (0 : ℝ) 1) :
    ∃ N₀ : ℕ, ∃ a b : ℝ, ∃ B ≥ 0,
      0 ≤ a ∧ a ≤ 1 ∧ 0 ≤ b ∧ b ≤ 1 / 2 ∧
      ∀ n ≥ N₀, ∀ j : Fin n,
        |nodalZeroSeq q h H γ₀ γ₁ ξ₀ ξ₁ n j - ((j : ℝ) + a) / ((n : ℝ) + b)| ≤ B / (n : ℝ) ^ 2 := by
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hq.continuousOn
  have hM₀_nn : 0 ≤ M₀ := (norm_nonneg (q 0)).trans (hM₀ 0 ⟨le_rfl, zero_le_one⟩)
  have hM_q : ∀ t ∈ Icc (0 : ℝ) 1, |q t| ≤ M₀ := fun t ht ↦ by
    simpa only [Real.norm_eq_abs] using hM₀ t ht
  have hQ_bd : ∀ x ∈ Icc (0 : ℝ) 1, |ODE.sturmHalfInt q x| ≤ M₀ / 2 := fun x hx ↦ by
    rw [ODE.sturmHalfInt_def, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
    have hi : ‖∫ t in (0 : ℝ)..x, q t‖ ≤ M₀ * |x - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ by
        rw [uIoc_of_le hx.1] at ht
        simpa only [Real.norm_eq_abs] using hM_q t ⟨ht.1.le, ht.2.trans hx.2⟩
    have habs : |x - 0| ≤ 1 := by rw [sub_zero, abs_of_nonneg hx.1]; exact hx.2
    have hi' : |∫ t in (0 : ℝ)..x, q t| ≤ M₀ := by
      simpa only [Real.norm_eq_abs] using
        hi.trans ((mul_le_mul_of_nonneg_left habs hM₀_nn).trans_eq (mul_one M₀))
    linarith
  induction h using WithTop.recTopCoe with
  | top =>
    induction H using WithTop.recTopCoe with
    | top => exact absurd hCase (by simp)
    | coe H₀ =>
      obtain ⟨N₀, C, hC, hL3⟩ := lemma3_caseTwo hq H₀ γ₀ γ₁ ξ₀ hξ₁
      let B : ℝ := (|H₀| + M₀ / 2 + |γ₁|) / π ^ 2 + (M₀ / 2) / π ^ 2 + C
      refine ⟨max 1 N₀, 1, 1 / 2, B, by positivity, zero_le_one, le_rfl, by norm_num, le_rfl,
        fun n hn j ↦ ?_⟩
      have hn1 : 1 ≤ n := (le_max_left 1 _).trans hn
      have hn1_r : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn1
      obtain ⟨hnod, hjs⟩ := hL3 n ((le_max_right 1 _).trans hn)
      have hj := hjs j
      set x := nodalZeroSeq q ⊤ (H₀ : WithTop ℝ) γ₀ γ₁ ξ₀ ξ₁ n j
      have hx_mem : x ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self (hnod.2.1 j)
      have hden_ge : (n : ℝ) ^ 2 * π ^ 2 ≤ ((n : ℝ) + 1 / 2) ^ 2 * π ^ 2 := by
        gcongr; linarith
      have hj_le : ((j : ℝ) + 1) / ((n : ℝ) + 1 / 2) ≤ 1 := by
        have hjn : (j : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
        rw [div_le_one (by positivity)]; linarith
      have ht1 : |((H₀ + ODE.sturmHalfInt q 1 -
          (-1 : ℝ) ^ n * γ₁ * Real.sin (((n : ℝ) + 1 / 2) * π * ξ₁)) /
            (((n : ℝ) + 1 / 2) ^ 2 * π ^ 2)) * (((j : ℝ) + 1) / ((n : ℝ) + 1 / 2))| ≤
          ((|H₀| + M₀ / 2 + |γ₁|) / π ^ 2) / (n : ℝ) ^ 2 := by
        have hQ1 := hQ_bd 1 ⟨zero_le_one, le_rfl⟩
        have hnum : |H₀ + ODE.sturmHalfInt q 1 -
            (-1 : ℝ) ^ n * γ₁ * Real.sin (((n : ℝ) + 1 / 2) * π * ξ₁)| ≤
            |H₀| + M₀ / 2 + |γ₁| := by
          have hs : |(-1 : ℝ) ^ n * γ₁ * Real.sin (((n : ℝ) + 1 / 2) * π * ξ₁)| ≤ |γ₁| := by
            rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
            exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
          exact (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (by linarith)) hs)
        rw [abs_mul, abs_div, abs_of_pos (by positivity : 0 < ((n : ℝ) + 1 / 2) ^ 2 * π ^ 2),
          abs_of_nonneg (by positivity : 0 ≤ ((j : ℝ) + 1) / ((n : ℝ) + 1 / 2))]
        calc |H₀ + ODE.sturmHalfInt q 1 - _| / (((n : ℝ) + 1 / 2) ^ 2 * π ^ 2) *
              (((j : ℝ) + 1) / ((n : ℝ) + 1 / 2))
            ≤ (|H₀| + M₀ / 2 + |γ₁|) / ((n : ℝ) ^ 2 * π ^ 2) * 1 :=
              mul_le_mul (div_le_div₀ (by positivity) hnum (by positivity) hden_ge) hj_le
                (by positivity) (by positivity)
          _ = ((|H₀| + M₀ / 2 + |γ₁|) / π ^ 2) / (n : ℝ) ^ 2 := by ring
      have ht2 : |ODE.sturmHalfInt q x / (((n : ℝ) + 1 / 2) ^ 2 * π ^ 2)| ≤
          ((M₀ / 2) / π ^ 2) / (n : ℝ) ^ 2 := by
        rw [abs_div, abs_of_pos (by positivity : 0 < ((n : ℝ) + 1 / 2) ^ 2 * π ^ 2)]
        exact (div_le_div₀ (by positivity) (hQ_bd x hx_mem) (by positivity) hden_ge).trans_eq
          (by ring)
      have hC_le : C / (n : ℝ) ^ 3 ≤ C / (n : ℝ) ^ 2 :=
        div_le_div_of_nonneg_left hC (sq_pos_of_pos (Nat.cast_pos.2 hn1))
          (by nlinarith)
      have hsub : x - ((j : ℝ) + 1) / ((n : ℝ) + 1 / 2) =
          (x - (((j : ℝ) + 1) / ((n : ℝ) + 1 / 2) -
            ((H₀ + ODE.sturmHalfInt q 1 -
                (-1 : ℝ) ^ n * γ₁ * Real.sin (((n : ℝ) + 1 / 2) * π * ξ₁)) /
                (((n : ℝ) + 1 / 2) ^ 2 * π ^ 2)) * (((j : ℝ) + 1) / ((n : ℝ) + 1 / 2)) +
            ODE.sturmHalfInt q x / (((n : ℝ) + 1 / 2) ^ 2 * π ^ 2))) -
          ((H₀ + ODE.sturmHalfInt q 1 -
              (-1 : ℝ) ^ n * γ₁ * Real.sin (((n : ℝ) + 1 / 2) * π * ξ₁)) /
              (((n : ℝ) + 1 / 2) ^ 2 * π ^ 2)) * (((j : ℝ) + 1) / ((n : ℝ) + 1 / 2)) +
          ODE.sturmHalfInt q x / (((n : ℝ) + 1 / 2) ^ 2 * π ^ 2) := by
        ring
      rw [hsub]
      calc |(_ - _) + _| ≤ |_ - _| + |ODE.sturmHalfInt q x / (((n : ℝ) + 1 / 2) ^ 2 * π ^ 2)| :=
            abs_add_le _ _
        _ ≤ (|x - _| + |_|) + |ODE.sturmHalfInt q x / (((n : ℝ) + 1 / 2) ^ 2 * π ^ 2)| :=
            add_le_add (abs_sub _ _) le_rfl
        _ ≤ (C / (n : ℝ) ^ 2 + ((|H₀| + M₀ / 2 + |γ₁|) / π ^ 2) / (n : ℝ) ^ 2) +
              ((M₀ / 2) / π ^ 2) / (n : ℝ) ^ 2 := add_le_add (add_le_add (hj.trans hC_le) ht1) ht2
        _ = B / (n : ℝ) ^ 2 := by dsimp only [B]; ring
  | coe h₀ =>
    induction H using WithTop.recTopCoe with
    | top =>
      obtain ⟨N₀, C, hC, hL3⟩ := lemma3_caseThree hq h₀ γ₀ γ₁ hξ₀ ξ₁
      let B : ℝ := (|h₀| + M₀ / 2 + |γ₀|) / π ^ 2 + (M₀ / 2 + |h₀| + |γ₀|) / π ^ 2 + C
      refine ⟨max 1 N₀, 1 / 2, 1 / 2, B, by positivity, by norm_num, by norm_num,
        by norm_num, le_rfl, fun n hn j ↦ ?_⟩
      have hn1 : 1 ≤ n := (le_max_left 1 _).trans hn
      have hn1_r : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn1
      obtain ⟨hnod, hjs⟩ := hL3 n ((le_max_right 1 _).trans hn)
      have hj := hjs j
      set x := nodalZeroSeq q (h₀ : WithTop ℝ) ⊤ γ₀ γ₁ ξ₀ ξ₁ n j
      have hx_mem : x ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self (hnod.2.1 j)
      have hden_ge : (n : ℝ) ^ 2 * π ^ 2 ≤ ((n : ℝ) + 1 / 2) ^ 2 * π ^ 2 := by
        gcongr; linarith
      have hj_le : ((j : ℝ) + 1 / 2) / ((n : ℝ) + 1 / 2) ≤ 1 := by
        have hjn : (j : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
        rw [div_le_one (by positivity)]; linarith
      have ht1 : |((h₀ - ODE.sturmHalfInt q 1 -
          γ₀ * Real.cos (((n : ℝ) + 1 / 2) * π * ξ₀)) /
            (((n : ℝ) + 1 / 2) ^ 2 * π ^ 2)) * (((j : ℝ) + 1 / 2) / ((n : ℝ) + 1 / 2))| ≤
          ((|h₀| + M₀ / 2 + |γ₀|) / π ^ 2) / (n : ℝ) ^ 2 := by
        have hQ1 := hQ_bd 1 ⟨zero_le_one, le_rfl⟩
        have hnum : |h₀ - ODE.sturmHalfInt q 1 - γ₀ * Real.cos (((n : ℝ) + 1 / 2) * π * ξ₀)| ≤
            |h₀| + M₀ / 2 + |γ₀| := by
          have hc : |γ₀ * Real.cos (((n : ℝ) + 1 / 2) * π * ξ₀)| ≤ |γ₀| := by
            rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
          exact (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (by linarith)) hc)
        rw [abs_mul, abs_div, abs_of_pos (by positivity : 0 < ((n : ℝ) + 1 / 2) ^ 2 * π ^ 2),
          abs_of_nonneg (by positivity : 0 ≤ ((j : ℝ) + 1 / 2) / ((n : ℝ) + 1 / 2))]
        calc |_| / (((n : ℝ) + 1 / 2) ^ 2 * π ^ 2) * (((j : ℝ) + 1 / 2) / ((n : ℝ) + 1 / 2))
            ≤ (|h₀| + M₀ / 2 + |γ₀|) / ((n : ℝ) ^ 2 * π ^ 2) * 1 :=
              mul_le_mul (div_le_div₀ (by positivity) hnum (by positivity) hden_ge) hj_le
                (by positivity) (by positivity)
          _ = ((|h₀| + M₀ / 2 + |γ₀|) / π ^ 2) / (n : ℝ) ^ 2 := by ring
      have ht2 : |(ODE.sturmHalfInt q x - h₀ + γ₀ * Real.cos (((n : ℝ) + 1 / 2) * π * ξ₀)) /
            (((n : ℝ) + 1 / 2) ^ 2 * π ^ 2)| ≤
          ((M₀ / 2 + |h₀| + |γ₀|) / π ^ 2) / (n : ℝ) ^ 2 := by
        have hQx := hQ_bd x hx_mem
        have hc : |γ₀ * Real.cos (((n : ℝ) + 1 / 2) * π * ξ₀)| ≤ |γ₀| := by
          rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
        have hnum : |ODE.sturmHalfInt q x - h₀ + γ₀ * Real.cos (((n : ℝ) + 1 / 2) * π * ξ₀)| ≤
            M₀ / 2 + |h₀| + |γ₀| :=
          (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (by linarith)) hc)
        rw [abs_div, abs_of_pos (by positivity : 0 < ((n : ℝ) + 1 / 2) ^ 2 * π ^ 2)]
        exact (div_le_div₀ (by positivity) hnum (by positivity) hden_ge).trans_eq (by ring)
      have hC_le : C / (n : ℝ) ^ 3 ≤ C / (n : ℝ) ^ 2 :=
        div_le_div_of_nonneg_left hC (sq_pos_of_pos (Nat.cast_pos.2 hn1)) (by nlinarith)
      have hsub : x - ((j : ℝ) + 1 / 2) / ((n : ℝ) + 1 / 2) =
          (x - (((j : ℝ) + 1 / 2) / ((n : ℝ) + 1 / 2) +
            ((h₀ - ODE.sturmHalfInt q 1 - γ₀ * Real.cos (((n : ℝ) + 1 / 2) * π * ξ₀)) /
                (((n : ℝ) + 1 / 2) ^ 2 * π ^ 2)) * (((j : ℝ) + 1 / 2) / ((n : ℝ) + 1 / 2)) +
            (ODE.sturmHalfInt q x - h₀ + γ₀ * Real.cos (((n : ℝ) + 1 / 2) * π * ξ₀)) /
              (((n : ℝ) + 1 / 2) ^ 2 * π ^ 2))) +
          ((h₀ - ODE.sturmHalfInt q 1 - γ₀ * Real.cos (((n : ℝ) + 1 / 2) * π * ξ₀)) /
              (((n : ℝ) + 1 / 2) ^ 2 * π ^ 2)) * (((j : ℝ) + 1 / 2) / ((n : ℝ) + 1 / 2)) +
          (ODE.sturmHalfInt q x - h₀ + γ₀ * Real.cos (((n : ℝ) + 1 / 2) * π * ξ₀)) /
            (((n : ℝ) + 1 / 2) ^ 2 * π ^ 2) := by
        ring
      rw [hsub]
      calc |(_ + _) + _| ≤ |_ + _| + |_ / (((n : ℝ) + 1 / 2) ^ 2 * π ^ 2)| := abs_add_le _ _
        _ ≤ (|x - _| + |_|) + |_| := add_le_add (abs_add_le _ _) le_rfl
        _ ≤ (C / (n : ℝ) ^ 2 + ((|h₀| + M₀ / 2 + |γ₀|) / π ^ 2) / (n : ℝ) ^ 2) +
              ((M₀ / 2 + |h₀| + |γ₀|) / π ^ 2) / (n : ℝ) ^ 2 :=
            add_le_add (add_le_add (hj.trans hC_le) ht1) ht2
        _ = B / (n : ℝ) ^ 2 := by dsimp only [B]; ring
    | coe H₀ =>
      obtain ⟨N₀, C, hC, hL3⟩ := lemma3_caseOne hq h₀ H₀ γ₀ γ₁ hξ₀ hξ₁
      let B : ℝ := (|h₀| + |H₀| + M₀ / 2 + |γ₁| + |γ₀|) / π ^ 2 +
        (M₀ / 2 + |h₀| + |γ₀|) / π ^ 2 + C
      refine ⟨max 1 N₀, 1 / 2, 0, B, by positivity, by norm_num, by norm_num,
        le_rfl, by norm_num, fun n hn j ↦ ?_⟩
      have hn1 : 1 ≤ n := (le_max_left 1 _).trans hn
      have hn1_r : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn1
      obtain ⟨hnod, hjs⟩ := hL3 n ((le_max_right 1 _).trans hn)
      have hj := hjs j
      set x := nodalZeroSeq q (h₀ : WithTop ℝ) (H₀ : WithTop ℝ) γ₀ γ₁ ξ₀ ξ₁ n j
      have hx_mem : x ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self (hnod.2.1 j)
      have hj_le : ((j : ℝ) + 1 / 2) / (n : ℝ) ≤ 1 := by
        have hjn : (j : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
        rw [div_le_one (Nat.cast_pos.2 hn1)]; linarith
      have ht1 : |((h₀ - H₀ - ODE.sturmHalfInt q 1 + (-1 : ℝ) ^ n *
          (γ₁ * Real.cos ((n : ℝ) * π * ξ₁) - γ₀ * Real.cos ((n : ℝ) * π * (1 - ξ₀)))) /
            ((n : ℝ) ^ 2 * π ^ 2)) * (((j : ℝ) + 1 / 2) / (n : ℝ))| ≤
          ((|h₀| + |H₀| + M₀ / 2 + |γ₁| + |γ₀|) / π ^ 2) / (n : ℝ) ^ 2 := by
        have hQ1 := hQ_bd 1 ⟨zero_le_one, le_rfl⟩
        have hc : |(-1 : ℝ) ^ n * (γ₁ * Real.cos ((n : ℝ) * π * ξ₁) -
            γ₀ * Real.cos ((n : ℝ) * π * (1 - ξ₀)))| ≤ |γ₁| + |γ₀| := by
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          have h1c : |γ₁ * Real.cos ((n : ℝ) * π * ξ₁)| ≤ |γ₁| := by
            rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
          have h2c : |γ₀ * Real.cos ((n : ℝ) * π * (1 - ξ₀))| ≤ |γ₀| := by
            rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
          exact (abs_sub _ _).trans (add_le_add h1c h2c)
        have hnum : |h₀ - H₀ - ODE.sturmHalfInt q 1 + (-1 : ℝ) ^ n *
            (γ₁ * Real.cos ((n : ℝ) * π * ξ₁) - γ₀ * Real.cos ((n : ℝ) * π * (1 - ξ₀)))| ≤
            |h₀| + |H₀| + M₀ / 2 + |γ₁| + |γ₀| := by
          have h12 : |h₀ - H₀ - ODE.sturmHalfInt q 1| ≤ |h₀| + |H₀| + M₀ / 2 :=
            (abs_sub _ _).trans (add_le_add (abs_sub _ _) hQ1)
          exact (abs_add_le _ _).trans (by linarith)
        rw [abs_mul, abs_div, abs_of_pos (by positivity : 0 < (n : ℝ) ^ 2 * π ^ 2),
          abs_of_nonneg (by positivity : 0 ≤ ((j : ℝ) + 1 / 2) / (n : ℝ))]
        calc |_| / ((n : ℝ) ^ 2 * π ^ 2) * (((j : ℝ) + 1 / 2) / (n : ℝ))
            ≤ (|h₀| + |H₀| + M₀ / 2 + |γ₁| + |γ₀|) / ((n : ℝ) ^ 2 * π ^ 2) * 1 :=
              mul_le_mul (div_le_div_of_nonneg_right hnum (by positivity)) hj_le
                (by positivity) (by positivity)
          _ = ((|h₀| + |H₀| + M₀ / 2 + |γ₁| + |γ₀|) / π ^ 2) / (n : ℝ) ^ 2 := by ring
      have ht2 : |(ODE.sturmHalfInt q x - h₀ + γ₀ * Real.cos ((n : ℝ) * π * ξ₀)) /
            ((n : ℝ) ^ 2 * π ^ 2)| ≤
          ((M₀ / 2 + |h₀| + |γ₀|) / π ^ 2) / (n : ℝ) ^ 2 := by
        have hQx := hQ_bd x hx_mem
        have hc : |γ₀ * Real.cos ((n : ℝ) * π * ξ₀)| ≤ |γ₀| := by
          rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
        have hnum : |ODE.sturmHalfInt q x - h₀ + γ₀ * Real.cos ((n : ℝ) * π * ξ₀)| ≤
            M₀ / 2 + |h₀| + |γ₀| :=
          (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (by linarith)) hc)
        rw [abs_div, abs_of_pos (by positivity : 0 < (n : ℝ) ^ 2 * π ^ 2)]
        exact (div_le_div_of_nonneg_right hnum (by positivity)).trans_eq (by ring)
      have hC_le : C / (n : ℝ) ^ 3 ≤ C / (n : ℝ) ^ 2 :=
        div_le_div_of_nonneg_left hC (sq_pos_of_pos (Nat.cast_pos.2 hn1)) (by nlinarith)
      have hsub : x - ((j : ℝ) + 1 / 2) / ((n : ℝ) + 0) =
          (x - (((j : ℝ) + 1 / 2) / (n : ℝ) +
            ((h₀ - H₀ - ODE.sturmHalfInt q 1 + (-1 : ℝ) ^ n *
                (γ₁ * Real.cos ((n : ℝ) * π * ξ₁) - γ₀ * Real.cos ((n : ℝ) * π * (1 - ξ₀)))) /
                ((n : ℝ) ^ 2 * π ^ 2)) * (((j : ℝ) + 1 / 2) / (n : ℝ)) +
            (ODE.sturmHalfInt q x - h₀ + γ₀ * Real.cos ((n : ℝ) * π * ξ₀)) /
              ((n : ℝ) ^ 2 * π ^ 2))) +
          ((h₀ - H₀ - ODE.sturmHalfInt q 1 + (-1 : ℝ) ^ n *
              (γ₁ * Real.cos ((n : ℝ) * π * ξ₁) - γ₀ * Real.cos ((n : ℝ) * π * (1 - ξ₀)))) /
              ((n : ℝ) ^ 2 * π ^ 2)) * (((j : ℝ) + 1 / 2) / (n : ℝ)) +
          (ODE.sturmHalfInt q x - h₀ + γ₀ * Real.cos ((n : ℝ) * π * ξ₀)) /
            ((n : ℝ) ^ 2 * π ^ 2) := by
        rw [add_zero]; ring
      rw [hsub]
      calc |(_ + _) + _| ≤ |_ + _| + |_ / ((n : ℝ) ^ 2 * π ^ 2)| := abs_add_le _ _
        _ ≤ (|x - _| + |_|) + |_| := add_le_add (abs_add_le _ _) le_rfl
        _ ≤ (C / (n : ℝ) ^ 2 + ((|h₀| + |H₀| + M₀ / 2 + |γ₁| + |γ₀|) / π ^ 2) / (n : ℝ) ^ 2) +
              ((M₀ / 2 + |h₀| + |γ₀|) / π ^ 2) / (n : ℝ) ^ 2 :=
            add_le_add (add_le_add (hj.trans hC_le) ht1) ht2
        _ = B / (n : ℝ) ^ 2 := by dsimp only [B]; ring

/-- **Non-vacuity of `IsDenseNodalMod`**: the full set of nodal points (`S n = univ`) is dense in
`[0, 1]` along every congruence class `r` modulo any `M > 0`, in all three boundary cases. -/
theorem isDenseNodalMod_univ {q : ℝ → ℝ} (hq : ContDiffOn ℝ 1 q (Icc 0 1))
    (h H : WithTop ℝ) (hCase : h ≠ ⊤ ∨ H ≠ ⊤) (γ₀ γ₁ : ℝ)
    {ξ₀ ξ₁ : ℝ} (hξ₀ : ξ₀ ∈ Icc (0 : ℝ) 1) (hξ₁ : ξ₁ ∈ Icc (0 : ℝ) 1)
    {M : ℕ} (hM : 0 < M) (r : ℕ) :
    IsDenseNodalMod (fun _ ↦ univ) q h H γ₀ γ₁ ξ₀ ξ₁ M r := by
  obtain ⟨N₀, a, b, B, hB, ha0, ha1, hb0, hb1, hbd⟩ :=
    exists_unif_nodal_zero_o_inv hq h H hCase γ₀ γ₁ hξ₀ hξ₁
  refine ⟨hM, fun x hx ε hε N ↦ ?_⟩
  let K : ℕ := max 1 (max N₀ (Nat.ceil ((B + 2) / ε) + 1))
  let n : ℕ := M * max K N + (r % M)
  have hK1 : 1 ≤ K := le_max_left 1 _
  have hMK : K ≤ M * max K N := by
    calc K ≤ 1 * max K N := by rw [one_mul]; exact le_max_left _ _
      _ ≤ M * max K N := Nat.mul_le_mul_right _ hM
  have hMN : N ≤ M * max K N := by
    calc N ≤ 1 * max K N := by rw [one_mul]; exact le_max_right _ _
      _ ≤ M * max K N := Nat.mul_le_mul_right _ hM
  have hn_ge_N : N ≤ n := hMN.trans (Nat.le_add_right _ _)
  have hn_ge_K : K ≤ n := hMK.trans (Nat.le_add_right _ _)
  have hn1 : 1 ≤ n := hK1.trans hn_ge_K
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn1
  have hmod : n % M = r % M := by
    dsimp only [n]
    rw [Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod, Nat.mod_mod]
  let j : Fin n := ⟨min (n - 1) (Nat.floor ((n : ℝ) * x)),
    lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hn1 zero_lt_one)⟩
  refine ⟨n, hn_ge_N, hmod, j, trivial, ?_⟩
  have h1 := hbd n ((le_max_left _ _).trans ((le_max_right 1 _).trans hn_ge_K)) j
  have h2 := affine_grid_approx hn1 ha0 ha1 hb0 hb1 hx
  have hceil : (B + 2) / ε + 1 ≤ (n : ℝ) := by
    have hK_c : Nat.ceil ((B + 2) / ε) + 1 ≤ K := (le_max_right _ _).trans (le_max_right 1 _)
    have hc : (B + 2) / ε + 1 ≤ (K : ℝ) := by
      have hK_r : ((Nat.ceil ((B + 2) / ε) + 1 : ℕ) : ℝ) ≤ K := Nat.cast_le.2 hK_c
      push_cast at hK_r
      linarith [Nat.le_ceil ((B + 2) / ε)]
    exact hc.trans (by exact_mod_cast hn_ge_K)
  have hB_le : B / (n : ℝ) ^ 2 ≤ B / (n : ℝ) :=
    div_le_div_of_nonneg_left hB hn_pos (by nlinarith [show (1 : ℝ) ≤ n from Nat.one_le_cast.2 hn1])
  have htri : |nodalZeroSeq q h H γ₀ γ₁ ξ₀ ξ₁ n j - x| ≤ (B + 2) / (n : ℝ) := by
    rw [show nodalZeroSeq q h H γ₀ γ₁ ξ₀ ξ₁ n j - x =
        (nodalZeroSeq q h H γ₀ γ₁ ξ₀ ξ₁ n j - ((j : ℝ) + a) / ((n : ℝ) + b)) +
        (((j : ℝ) + a) / ((n : ℝ) + b) - x) by ring]
    exact (abs_add_le _ _).trans ((add_le_add (h1.trans hB_le) h2).trans_eq (by ring))
  have hlt : (B + 2) / (n : ℝ) < ε :=
    (div_lt_iff₀ hn_pos).2 (by
      have hm := (div_le_iff₀ hε).1 (by linarith : (B + 2) / ε ≤ (n : ℝ) - 1)
      nlinarith)
  exact htri.trans_lt hlt

end DenseNodalSubset

end Papers.arxiv_2202_03336

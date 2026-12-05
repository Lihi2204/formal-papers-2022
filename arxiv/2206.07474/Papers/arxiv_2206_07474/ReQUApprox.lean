module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lingfeng Li, Xue-cheng Tai, Jiang Yang,
   Quanhui Zhu, "Priori Error Estimate of Deep Mixed Residual Method for Elliptic PDEs",
   arXiv:2206.07474, https://arxiv.org/abs/2206.07474. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_07474.ReQUNetwork
public import Papers.arxiv_2206_07474.UnitCubeDomain

import PaperLib.Analysis.Approximation.BarronRidge
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Quantitative $H^1$ and $H(\mathrm{div})$ ReQU Approximation for Barron Functions

Formalizes the quantitative $O(m^{-1/2})$ two-layer ReQU neural network approximation rates on
the open unit hypercube $\Omega = (0, 1)^d$ for functions in the third-order Fourier Barron spaces
$\mathcal{B}^3(\Omega)$ and $\mathcal{B}^3(\Omega; \mathbb{R}^d)$ and for $\nabla u$ with
$u \in \mathcal{B}^4(\Omega)$, bypassing the invalid periodic cosine-series claim in Appendix A
via a direct Fourier-integral representation, $\ell^1$-normalized cosine ridge approximations,
integral convex-hull closure, and the Hilbert-space Maurey--Jones--Barron convex-hull theorem.

## Main declarations

* 1D $C^3([-1, 1])$ ReQU approximation: `approx_oneDim_C3_requ`.
* Convex-hull generator class & width-$m$ bridge: `requAtomSet`, `requAtomSet_def`,
  `zero_mem_requAtomSet`, `norm_mem_requAtomSet_le`,
  `exists_mem_scalarReQUClass_of_avg_mem_requAtomSet`.
* Scalar, vector, $H(\mathrm{div})$, and $\mathcal{B}^4$ gradient rates:
  `requ_approx_scalar_barron`, `requ_approx_scalar_barron_sq`, `requ_approx_vec_barron`,
  `requ_approx_vec_barron_hdiv`, `requ_approx_gradient_barron_four`,
  `witness_requ_approx_unitSquare`.

## Source correspondence

Cites `arXiv:2206.07474v1` (`Error_MRM_SINUMv0.tex`):
* Appendix A (`\label{app_approx_er}`, lines 1066--1212): `approx_oneDim_C3_requ`, `requAtomSet`,
  `norm_mem_requAtomSet_le`.
* Section 4.1 (`\label{theorem:H1sp}`, lines 546--563):
  `requ_approx_scalar_barron`, `requ_approx_scalar_barron_sq`, `requ_approx_vec_barron`,
  `requ_approx_vec_barron_hdiv`, `requ_approx_gradient_barron_four`.

## Formalization Notes

See `Papers/arxiv_2206_07474/README.md` (`## Formalization Notes`) for the sign-index typo in
Appendix A eq. (1099) and the invalid periodic cosine-series claim in Appendix A lines 1179--1183
(repaired via direct Fourier-integral representation on $(0, 1)^d$).
-/

public section

noncomputable section

namespace Papers.arxiv_2206_07474

open Bornology Filter MeasureTheory Metric Set TauCeti TauCeti.PDE TopologicalSpace
open scoped ENNReal Gradient InnerProductSpace NNReal Topology

/-! ### Section 1: Explicit 1D `C³([-1, 1])` ReLU→ReQU Approximation -/

section OneDimC3ReQU

private lemma differentiable_deriv_of_contDiff_two {f : ℝ → ℝ} (hf : ContDiff ℝ (2 : ℕ∞) f) :
    Differentiable ℝ (deriv f) := (contDiff_succ_iff_deriv.mp
  (hf : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) f)).2.2.differentiable one_ne_zero

private lemma hasDerivAt_comp_neg {f : ℝ → ℝ} {f' x : ℝ} (h : HasDerivAt f f' (-x)) :
    HasDerivAt (fun t ↦ f (-t)) (-f') x := (h.comp x (hasDerivAt_neg x)).congr_deriv (by ring)

private lemma deriv_comp_neg {f : ℝ → ℝ} (hf : Differentiable ℝ f) (x : ℝ) :
    deriv (fun t ↦ f (-t)) x = -deriv f (-x) := (hasDerivAt_comp_neg (hf (-x)).hasDerivAt).deriv

private lemma second_deriv_comp_neg {f : ℝ → ℝ} (hf : ContDiff ℝ (2 : ℕ∞) f) (x : ℝ) :
    deriv (deriv (fun t ↦ f (-t))) x = deriv (deriv f) (-x) := by
  rw [show deriv (fun t ↦ f (-t)) = fun t ↦ -deriv f (-t) from
    funext (deriv_comp_neg (hf.differentiable (by decide)))]
  exact ((hasDerivAt_comp_neg ((differentiable_deriv_of_contDiff_two hf)
    (-x)).hasDerivAt).neg.congr_deriv (by ring)).deriv

private lemma third_deriv_comp_neg {f : ℝ → ℝ} (hf : ContDiff ℝ (3 : ℕ∞) f) (x : ℝ) :
    deriv (deriv (deriv (fun t ↦ f (-t)))) x = -deriv (deriv (deriv f)) (-x) := by
  rw [show deriv (deriv (fun t ↦ f (-t))) = fun t ↦ deriv (deriv f) (-t) from
    funext (second_deriv_comp_neg (hf.of_le (by decide)))]
  exact deriv_comp_neg (differentiable_deriv_of_contDiff_two
    (contDiff_succ_iff_deriv.mp (hf : ContDiff ℝ ((2 : WithTop ℕ∞) + 1) f)).2.2) x

private theorem second_diff_eq_sq_mul_second_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ (2 : ℕ∞) f)
    {x h : ℝ} (hh : 0 < h) : ∃ ξ ∈ Set.Ioo (x - h) (x + h),
    f (x + h) - 2 * f x + f (x - h) = h ^ 2 * deriv (deriv f) ξ := by
  have hf1 := hf.differentiable (by decide); have := hf1.continuous
  have hf' := differentiable_deriv_of_contDiff_two hf
  obtain ⟨t₁, ht₁, hrat⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
    (fun t ↦ f (x + t) - 2 * f x + f (x - t)) (fun t ↦ deriv f (x + t) - deriv f (x - t))
    hh (by fun_prop)
    (fun t _ ↦ (((hf1 (x + t)).hasDerivAt.comp t ((hasDerivAt_id' t).const_add x)).sub_const
      (2 * f x) |>.add ((hf1 (x - t)).hasDerivAt.comp t
      ((hasDerivAt_id' t).const_sub x))).congr_deriv (by ring))
    (fun t ↦ t ^ 2) (fun t ↦ 2 * t) (by fun_prop) (fun t _ ↦ by simpa using hasDerivAt_pow 2 t)
  obtain ⟨ξ, hξ, hξeq⟩ := exists_deriv_eq_slope (deriv f) (by linarith [ht₁.1] : x - t₁ < x + t₁)
    hf'.continuous.continuousOn hf'.differentiableOn
  have hslope : deriv f (x + t₁) - deriv f (x - t₁) = (2 * t₁) * deriv (deriv f) ξ := by
    rw [show 2 * t₁ = x + t₁ - (x - t₁) by ring, hξeq,
      mul_div_cancel₀ _ (by linarith [ht₁.1])]
  simp only [add_zero, sub_zero, zero_pow two_ne_zero, hslope] at hrat
  exact ⟨ξ, ⟨by linarith [ht₁.2, hξ.1], by linarith [ht₁.2, hξ.2]⟩,
    mul_right_cancel₀ (by linarith [ht₁.1] : 2 * t₁ ≠ 0) (by linear_combination -hrat)⟩

private theorem abs_third_diff_second_order_le {g : ℝ → ℝ} (hg : ContDiff ℝ (3 : ℕ∞) g)
    {z h B₃ : ℝ} (hh : 0 < h) (hB₃ : ∀ t ∈ Set.Icc (z - 2 * h) (z + 2 * h),
      |deriv (deriv (deriv g)) t| ≤ B₃) : |(g (z + 2 * h) - 2 * g (z + h) + g z) -
      (g z - 2 * g (z - h) + g (z - 2 * h))| ≤ 2 * h ^ 3 * B₃ := by
  have hg1 := hg.differentiable (by decide); have := hg1.continuous
  have hg' : ContDiff ℝ (2 : ℕ∞) (deriv g) :=
    (contDiff_succ_iff_deriv.mp (hg : ContDiff ℝ ((2 : WithTop ℕ∞) + 1) g)).2.2
  let Ψ : ℝ → ℝ := fun s ↦ g (z + h + s) - 2 * g (z + s) + g (z - h + s)
  let Ψ' : ℝ → ℝ := fun s ↦ deriv g (z + h + s) - 2 * deriv g (z + s) + deriv g (z - h + s)
  obtain ⟨s₀, hs₀, hs₀eq⟩ := exists_hasDerivAt_eq_slope Ψ Ψ' (by linarith : -h < h) (by fun_prop)
    fun s _ ↦ ((((hg1 (z + h + s)).hasDerivAt.comp s ((hasDerivAt_id' s).const_add (z + h))).sub
      (((hg1 (z + s)).hasDerivAt.comp s ((hasDerivAt_id' s).const_add z)).const_mul 2)).add
      ((hg1 (z - h + s)).hasDerivAt.comp s ((hasDerivAt_id' s).const_add (z - h)))).congr_deriv
      (by simp only [Ψ']; ring)
  obtain ⟨ξ, hξ, hξeq⟩ := second_diff_eq_sq_mul_second_deriv hg' (x := z + s₀) hh
  have h1 : Ψ h - Ψ (-h) = (2 * h) * Ψ' s₀ := by
    rw [hs₀eq, show h - -h = 2 * h by ring, mul_div_cancel₀ _ (by linarith)]
  rw [show Ψ h = g (z + 2 * h) - 2 * g (z + h) + g z by simp only [Ψ]; ring_nf,
    show Ψ (-h) = g z - 2 * g (z - h) + g (z - 2 * h) by simp only [Ψ]; ring_nf] at h1
  rw [show (g (z + 2 * h) - 2 * g (z + h) + g z) - (g z - 2 * g (z - h) + g (z - 2 * h)) =
      2 * h ^ 3 * deriv (deriv (deriv g)) ξ by
    rw [h1, show Ψ' s₀ = deriv g (z + s₀ + h) - 2 * deriv g (z + s₀) + deriv g (z + s₀ - h) by
      simp only [Ψ']; ring_nf, hξeq]; ring, abs_mul, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left
    (hB₃ ξ ⟨by linarith [hs₀.1, hξ.1], by linarith [hs₀.2, hξ.2]⟩) (by positivity)

private theorem abs_sub_zero_le_half_sq_of_deriv_zero {f : ℝ → ℝ} (hf : ContDiff ℝ (2 : ℕ∞) f)
    (hf'0 : deriv f 0 = 0) {h B₂ : ℝ} (hh : 0 < h) (hB₂ : ∀ t ∈ Set.Icc (0 : ℝ) h,
    |deriv (deriv f) t| ≤ B₂) : |f h - f 0| ≤ (1 / 2 : ℝ) * h ^ 2 * B₂ := by
  have hf1 := hf.differentiable (by decide); have hf' := differentiable_deriv_of_contDiff_two hf
  obtain ⟨t₁, ht₁, hrat⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f (deriv f) hh
    hf1.continuous.continuousOn (fun t _ ↦ (hf1 t).hasDerivAt) (fun t ↦ t ^ 2) (fun t ↦ 2 * t)
    (by fun_prop) (fun t _ ↦ by simpa using hasDerivAt_pow 2 t)
  obtain ⟨ξ, hξ, hξeq⟩ := exists_deriv_eq_slope (deriv f) ht₁.1
    hf'.continuous.continuousOn hf'.differentiableOn
  have h1 : deriv f t₁ = t₁ * deriv (deriv f) ξ := by
    rw [hf'0, sub_zero, sub_zero] at hξeq; rw [hξeq, mul_div_cancel₀ _ ht₁.1.ne']
  rw [show f h - f 0 = (1 / 2 : ℝ) * h ^ 2 * deriv (deriv f) ξ from
    mul_right_cancel₀ (by linarith [ht₁.1] : 2 * t₁ ≠ 0)
      (by linear_combination -(by simpa [h1] using hrat :
        h ^ 2 * (t₁ * deriv (deriv f) ξ) = (f h - f 0) * (2 * t₁))),
    abs_mul, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (hB₂ ξ ⟨hξ.1.le, (hξ.2.trans ht₁.2).le⟩) (by positivity)

private lemma unitKnot_eq (m k : ℕ) : Real.gridKnot 0 1 m k = (k : ℝ) * (m : ℝ)⁻¹ := by
  simp [Real.gridKnot_def, div_eq_mul_inv]

private lemma unitKnot_mem_Icc {m k : ℕ} (hm : 0 < m) (hk : k ≤ m) :
    Real.gridKnot 0 1 m k ∈ Set.Icc (0 : ℝ) 1 := Real.gridKnot_mem_Icc zero_le_one hm hk

private lemma unitKnot_succ_sub (m k : ℕ) : Real.gridKnot 0 1 m (k + 1) -
    Real.gridKnot 0 1 m k = (m : ℝ)⁻¹ := by simp [Real.gridKnot_succ_sub, one_div]

private lemma unitSlope_eq (f : ℝ → ℝ) (m k : ℕ) : Real.gridSlope 0 1 m f k =
    (f (Real.gridKnot 0 1 m (k + 1)) - f (Real.gridKnot 0 1 m k)) * (m : ℝ) := by
  simp [Real.gridSlope_def, div_eq_mul_inv]

private def halfReQUBias (m : ℕ) (j : Fin (m + 2)) : ℝ := (1 - (j : ℝ)) * (m : ℝ)⁻¹

private def halfReQUCoeff (f : ℝ → ℝ) (m : ℕ) (j : Fin (m + 2)) : ℝ :=
  ((if (j : ℕ) < m then Real.gridSlopeDiff 0 1 m f j else 0) -
    (if 2 ≤ (j : ℕ) then Real.gridSlopeDiff 0 1 m f (j - 2) else 0)) * (m : ℝ) / 4

private def halfReQU (f : ℝ → ℝ) (m : ℕ) (z : ℝ) : ℝ :=
  ∑ j : Fin (m + 2), halfReQUCoeff f m j * requ (z + halfReQUBias m j)

private theorem halfReQU_eq_raw (f : ℝ → ℝ) (m : ℕ) (z : ℝ) :
    halfReQU f m z = ∑ k : Fin m, (Real.gridSlopeDiff 0 1 m f k * (m : ℝ) / 4) *
      (requ (z - Real.gridKnot 0 1 m k + (m : ℝ)⁻¹) -
        requ (z - Real.gridKnot 0 1 m k - (m : ℝ)⁻¹)) := by
  let c : ℕ → ℝ := fun k ↦ Real.gridSlopeDiff 0 1 m f k * (m : ℝ) / 4
  have h1 : ∀ j : Fin (m + 2), halfReQUCoeff f m j * requ (z + halfReQUBias m j) =
      (if (j : ℕ) < m then c j * requ (z + (1 - (j : ℝ)) * (m : ℝ)⁻¹) else 0) -
      (if 2 ≤ (j : ℕ) then c (j - 2) * requ (z + (1 - (j : ℝ)) * (m : ℝ)⁻¹) else 0) :=
    fun j ↦ by simp only [halfReQUCoeff, halfReQUBias, c]; split_ifs <;> ring
  rw [halfReQU]; simp_rw [h1, Finset.sum_sub_distrib]
  have hA : (∑ j : Fin (m + 2),
      if (j : ℕ) < m then c j * requ (z + (1 - (j : ℝ)) * (m : ℝ)⁻¹) else 0) =
      ∑ k ∈ Finset.range m, c k * requ (z - Real.gridKnot 0 1 m k + (m : ℝ)⁻¹) := by
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ if j < m then
        c j * requ (z + (1 - (j : ℝ)) * (m : ℝ)⁻¹) else 0) (m + 2), Finset.sum_range_add,
      add_eq_left.mpr (Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega)]
    exact Finset.sum_congr rfl fun k hk ↦ by
      simp only [Finset.mem_range.mp hk, ↓reduceIte, unitKnot_eq]; ring_nf
  have hB : (∑ j : Fin (m + 2),
      if 2 ≤ (j : ℕ) then c (j - 2) * requ (z + (1 - (j : ℝ)) * (m : ℝ)⁻¹) else 0) =
      ∑ k ∈ Finset.range m, c k * requ (z - Real.gridKnot 0 1 m k - (m : ℝ)⁻¹) := by
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ if 2 ≤ j then c (j - 2) *
        requ (z + (1 - (j : ℝ)) * (m : ℝ)⁻¹) else 0) (m + 2), show m + 2 = 2 + m by omega,
      Finset.sum_range_add, Finset.sum_eq_zero (fun j hj ↦ ite_eq_right_iff.mpr fun h ↦ by
        simp only [Finset.mem_range] at hj; omega), zero_add]
    exact Finset.sum_congr rfl fun k _ ↦ by simp only [show 2 ≤ 2 + k by omega, ↓reduceIte,
      show 2 + k - 2 = k by omega, unitKnot_eq]; push_cast; ring_nf
  rw [hA, hB, Fin.sum_univ_eq_sum_range (fun k ↦ c k *
    (requ (z - Real.gridKnot 0 1 m k + (m : ℝ)⁻¹) -
      requ (z - Real.gridKnot 0 1 m k - (m : ℝ)⁻¹))) m, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by dsimp only [c]; ring

private theorem abs_halfReQUBias_le {m : ℕ} (hm : 0 < m) (j : Fin (m + 2)) :
    |halfReQUBias m j| ≤ 1 := by
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [halfReQUBias, abs_mul, abs_of_nonneg (inv_nonneg.mpr hmpos.le),
    ← div_eq_mul_inv, div_le_one hmpos, abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) j, (by exact_mod_cast hm : (1 : ℝ) ≤ m),
    (by exact_mod_cast Nat.lt_succ_iff.mp j.isLt : (j : ℝ) ≤ m + 1)]

private theorem abs_gridSlopeDiff_zero_le {f : ℝ → ℝ} (hf : ContDiff ℝ (2 : ℕ∞) f)
    {m : ℕ} (hm : 0 < m) (hf'0 : deriv f 0 = 0) {B₂ : ℝ}
    (hB₂ : ∀ t ∈ Set.Icc (0 : ℝ) 1, |deriv (deriv f) t| ≤ B₂) :
    |Real.gridSlopeDiff 0 1 m f 0| ≤ (1 / 2 : ℝ) * (m : ℝ)⁻¹ * B₂ := by
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [show Real.gridSlopeDiff 0 1 m f 0 = (f (m : ℝ)⁻¹ - f 0) * (m : ℝ) by
    simp [Real.gridSlopeDiff_zero, unitSlope_eq, unitKnot_eq], abs_mul, abs_of_nonneg hmpos.le]
  exact (mul_le_mul_of_nonneg_right (abs_sub_zero_le_half_sq_of_deriv_zero hf hf'0
    (inv_pos.mpr hmpos) fun t ht ↦ hB₂ t ⟨ht.1, ht.2.trans (inv_le_one_of_one_le₀
      (by exact_mod_cast hm))⟩) hmpos.le).trans_eq (by rw [sq]; field_simp [hmpos.ne'])

private theorem abs_gridSlopeDiff_pos_le {f : ℝ → ℝ} (hf : ContDiff ℝ (2 : ℕ∞) f)
    {m k : ℕ} (hm : 0 < m) (hk1 : 1 ≤ k) (hkm : k < m) {B₂ : ℝ}
    (hB₂ : ∀ t ∈ Set.Icc (0 : ℝ) 1, |deriv (deriv f) t| ≤ B₂) :
    |Real.gridSlopeDiff 0 1 m f k| ≤ (m : ℝ)⁻¹ * B₂ := by
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm; have hk1' : (k - 1 : ℕ) + 1 = k := by omega
  have hks := unitKnot_succ_sub m (k - 1); rw [hk1'] at hks
  rw [show Real.gridSlopeDiff 0 1 m f k = (f (Real.gridKnot 0 1 m k + (m : ℝ)⁻¹) -
      2 * f (Real.gridKnot 0 1 m k) + f (Real.gridKnot 0 1 m k - (m : ℝ)⁻¹)) * (m : ℝ) by
      rw [show k = (k - 1) + 1 from hk1'.symm, Real.gridSlopeDiff_succ, unitSlope_eq,
        unitSlope_eq, hk1', show Real.gridKnot 0 1 m (k + 1) = Real.gridKnot 0 1 m k + (m : ℝ)⁻¹
          by linarith [unitKnot_succ_sub m k], show Real.gridKnot 0 1 m (k - 1) =
          Real.gridKnot 0 1 m k - (m : ℝ)⁻¹ by linarith]; ring,
    abs_mul, abs_of_nonneg hmpos.le]
  obtain ⟨ξ, hξ, hξeq⟩ := second_diff_eq_sq_mul_second_deriv hf (x := Real.gridKnot 0 1 m k)
    (inv_pos.mpr hmpos)
  have hdiff_le : |f (Real.gridKnot 0 1 m k + (m : ℝ)⁻¹) - 2 * f (Real.gridKnot 0 1 m k) +
      f (Real.gridKnot 0 1 m k - (m : ℝ)⁻¹)| ≤ (m : ℝ)⁻¹ ^ 2 * B₂ := by
    rw [hξeq, abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hB₂ ξ ⟨(unitKnot_mem_Icc hm (by omega : k - 1 ≤ m)).1.trans
      (by linarith [hξ.1]), (by linarith [hξ.2, unitKnot_succ_sub m k] :
        ξ ≤ Real.gridKnot 0 1 m (k + 1)).trans (unitKnot_mem_Icc hm hkm).2⟩) (sq_nonneg _)
  exact (mul_le_mul_of_nonneg_right hdiff_le hmpos.le).trans_eq
    (by rw [sq]; field_simp [hmpos.ne'])

private theorem abs_halfReQUCoeff_interior_le {f : ℝ → ℝ} (hf : ContDiff ℝ (3 : ℕ∞) f)
    {m j : ℕ} (hm : 0 < m) (hj3 : 3 ≤ j) (hjm : j < m) {B₃ : ℝ}
    (hB₃ : ∀ t ∈ Set.Icc (0 : ℝ) 1, |deriv (deriv (deriv f)) t| ≤ B₃) :
    |halfReQUCoeff f m ⟨j, by omega⟩| ≤ (1 / 2 : ℝ) * (m : ℝ)⁻¹ * B₃ := by
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let z : ℝ := Real.gridKnot 0 1 m (j - 1); let h : ℝ := (m : ℝ)⁻¹
  have hstep : ∀ a b, a + 1 = b → Real.gridKnot 0 1 m b - Real.gridKnot 0 1 m a = h :=
    fun a b hab ↦ hab ▸ unitKnot_succ_sub m a
  have hz_p2 : Real.gridKnot 0 1 m (j + 1) = z + 2 * h := by
    linarith [unitKnot_succ_sub m j, hstep (j - 1) j (by omega)]
  have hz_m2 : Real.gridKnot 0 1 m (j - 3) = z - 2 * h := by
    linarith [hstep (j - 2) (j - 1) (by omega), hstep (j - 3) (j - 2) (by omega)]
  have hsd_diff : Real.gridSlopeDiff 0 1 m f j - Real.gridSlopeDiff 0 1 m f (j - 2) =
      ((f (z + 2 * h) - 2 * f (z + h) + f z) - (f z - 2 * f (z - h) + f (z - 2 * h))) *
        (m : ℝ) := by
    have hs1 := Real.gridSlopeDiff_succ 0 1 m f (j - 1)
    have hs2 := Real.gridSlopeDiff_succ 0 1 m f (j - 3)
    rw [show (j - 1) + 1 = j by omega] at hs1; rw [show (j - 3) + 1 = j - 2 by omega] at hs2
    rw [hs1, hs2]; simp only [unitSlope_eq, show (j - 1) + 1 = j by omega,
      show (j - 2) + 1 = j - 1 by omega, show (j - 3) + 1 = j - 2 by omega, hz_p2, hz_m2,
      show Real.gridKnot 0 1 m j = z + h by linarith [hstep (j - 1) j (by omega)],
      show Real.gridKnot 0 1 m (j - 2) = z - h by
        linarith [hstep (j - 2) (j - 1) (by omega)]]; ring
  rw [show halfReQUCoeff f m ⟨j, by omega⟩ = ((f (z + 2 * h) - 2 * f (z + h) + f z) -
      (f z - 2 * f (z - h) + f (z - 2 * h))) * ((m : ℝ) ^ 2 / 4) by
      simp only [halfReQUCoeff, hjm, ↓reduceIte, show 2 ≤ j by omega]; rw [hsd_diff]; ring,
    abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 2 / 4)]
  exact (mul_le_mul_of_nonneg_right (abs_third_diff_second_order_le hf (z := z)
    (inv_pos.mpr hmpos) fun t ht ↦ hB₃ t ⟨(unitKnot_mem_Icc hm (by omega : j - 3 ≤ m)).1.trans
      (by linarith [ht.1, hz_m2]), (by linarith [ht.2, hz_p2] :
        t ≤ Real.gridKnot 0 1 m (j + 1)).trans (unitKnot_mem_Icc hm hjm).2⟩)
    (by positivity)).trans_eq (by field_simp [hmpos.ne']; ring)

private theorem sum_abs_halfReQUCoeff_le {f : ℝ → ℝ} (hf : ContDiff ℝ (3 : ℕ∞) f)
    {m : ℕ} (hm : 0 < m) (hf'0 : deriv f 0 = 0) {B₂ B₃ : ℝ}
    (hB₂ : ∀ t ∈ Set.Icc (0 : ℝ) 1, |deriv (deriv f) t| ≤ B₂)
    (hB₃ : ∀ t ∈ Set.Icc (0 : ℝ) 1, |deriv (deriv (deriv f)) t| ≤ B₃) :
    ∑ j : Fin (m + 2), |halfReQUCoeff f m j| ≤ (5 / 4 : ℝ) * B₂ + (1 / 2 : ℝ) * B₃ := by
  classical
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hB₂0 : 0 ≤ B₂ := (abs_nonneg _).trans (hB₂ 0 ⟨le_rfl, zero_le_one⟩)
  have hB₃0 : 0 ≤ B₃ := (abs_nonneg _).trans (hB₃ 0 ⟨le_rfl, zero_le_one⟩)
  have hc0 : |Real.gridSlopeDiff 0 1 m f 0| * (m : ℝ) / 4 ≤ (1 / 8 : ℝ) * B₂ :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (abs_gridSlopeDiff_zero_le
      (hf.of_le (by decide)) hm hf'0 hB₂) hmpos.le) (by norm_num)).trans_eq
      (by field_simp [hmpos.ne']; ring)
  have hck : ∀ k, 1 ≤ k → k < m → |Real.gridSlopeDiff 0 1 m f k| * (m : ℝ) / 4 ≤
      (1 / 4 : ℝ) * B₂ := fun k hk1 hkm ↦
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (abs_gridSlopeDiff_pos_le
      (hf.of_le (by decide)) hm hk1 hkm hB₂) hmpos.le) (by norm_num)).trans_eq
      (by field_simp [hmpos.ne'])
  have htri : ∀ j : Fin (m + 2), |halfReQUCoeff f m j| ≤
      (if (j : ℕ) < m then |Real.gridSlopeDiff 0 1 m f j| * (m : ℝ) / 4 else 0) +
      (if 2 ≤ (j : ℕ) then |Real.gridSlopeDiff 0 1 m f (j - 2)| * (m : ℝ) / 4 else 0) :=
    fun j ↦ by
      dsimp only [halfReQUCoeff]
      rw [div_eq_mul_inv, abs_mul, abs_mul, abs_of_nonneg hmpos.le,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (4 : ℝ)⁻¹)]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (abs_sub _ _) hmpos.le)
        (by positivity)).trans_eq (by split_ifs <;> ring)
  let S : Finset (Fin (m + 2)) := Finset.univ.filter fun j ↦ 3 ≤ (j : ℕ) ∧ (j : ℕ) < m
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun j : Fin (m + 2) ↦ 3 ≤ (j : ℕ) ∧ (j : ℕ) < m) (fun j ↦ |halfReQUCoeff f m j|)]
  have hS1 : (∑ j ∈ S, |halfReQUCoeff f m j|) ≤ (1 / 2 : ℝ) * B₃ := by
    refine (Finset.sum_le_card_nsmul S _ ((1 / 2 : ℝ) * (m : ℝ)⁻¹ * B₃) fun j hj ↦
      abs_halfReQUCoeff_interior_le hf hm (Finset.mem_filter.mp hj).2.1
        (Finset.mem_filter.mp hj).2.2 hB₃).trans ?_
    have hScard : (S.card : ℝ) ≤ m := by
      exact_mod_cast (Finset.card_le_card_of_injOn (s := S) (t := Finset.range m) Fin.val
        (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2.2)
        Fin.val_injective.injOn).trans_eq (Finset.card_range m)
    rw [nsmul_eq_mul]; exact (mul_le_mul_of_nonneg_right hScard
      (by positivity)).trans_eq (by field_simp [hmpos.ne'])
  let A : Finset (Fin (m + 2)) := {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩}
  let B : Finset (Fin (m + 2)) := {⟨m, by omega⟩, ⟨m + 1, by omega⟩}
  have hsub : Finset.univ.filter (fun j : Fin (m + 2) ↦ ¬ (3 ≤ (j : ℕ) ∧ (j : ℕ) < m)) ⊆
      A ∪ B := fun j hj ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff, A, B] at hj ⊢; omega
  have hA : ∑ j ∈ A, |halfReQUCoeff f m j| ≤ (3 / 4 : ℝ) * B₂ := by
    have h0 : |halfReQUCoeff f m ⟨0, by omega⟩| ≤ (1 / 8 : ℝ) * B₂ := by
      have h := htri ⟨0, by omega⟩
      simp only [hm, ↓reduceIte, show ¬(2 ≤ 0) by omega, add_zero] at h; linarith
    have h1 : |halfReQUCoeff f m ⟨1, by omega⟩| ≤ (1 / 4 : ℝ) * B₂ := by
      have h := htri ⟨1, by omega⟩; simp only [show ¬(2 ≤ 1) by omega, ↓reduceIte, add_zero] at h
      split_ifs at h with h1m; exacts [h.trans (hck 1 le_rfl h1m), h.trans (by positivity)]
    have h2 : |halfReQUCoeff f m ⟨2, by omega⟩| ≤ (3 / 8 : ℝ) * B₂ := by
      have h := htri ⟨2, by omega⟩; simp only [le_rfl, ↓reduceIte, Nat.sub_self] at h
      split_ifs at h with h2m; exacts [by linarith [hck 2 (by omega) h2m], by linarith]
    rw [Finset.sum_insert (by simp), Finset.sum_pair (by simp)]; linarith
  have hB : ∑ j ∈ B, |halfReQUCoeff f m j| ≤ (1 / 2 : ℝ) * B₂ := by
    refine (Finset.sum_le_card_nsmul B _ ((1 / 4 : ℝ) * B₂) fun j hj ↦ by
      simp only [B, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hj
      have h1 := htri j; simp only [show ¬ ((j : ℕ) < m) by omega, ↓reduceIte, zero_add] at h1
      split_ifs at h1 with h2j
      · rcases eq_or_ne ((j : ℕ) - 2) 0 with h0 | hpos
        · rw [h0] at h1; linarith
        · exact h1.trans (hck ((j : ℕ) - 2) (by omega) (by omega))
      · exact h1.trans (by positivity)).trans ?_
    rw [nsmul_eq_mul]; exact (mul_le_mul_of_nonneg_right
      (by exact_mod_cast Finset.card_le_two : (B.card : ℝ) ≤ 2) (by positivity)).trans_eq
      (by ring)
  have huni := Finset.sum_union_inter (f := fun j ↦ |halfReQUCoeff f m j|) (s₁ := A) (s₂ := B)
  have hnn : 0 ≤ ∑ j ∈ A ∩ B, |halfReQUCoeff f m j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  linarith [Finset.sum_le_sum_of_subset_of_nonneg (f := fun j ↦ |halfReQUCoeff f m j|)
    hsub fun _ _ _ ↦ abs_nonneg _]

private theorem exists_unitCell_of_mem_Icc {m : ℕ} (hm : 0 < m)
    {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    ∃ r < m, z ∈ Set.Icc (Real.gridKnot 0 1 m r) (Real.gridKnot 0 1 m (r + 1)) := by
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  by_cases htop : z = 1
  · refine ⟨m - 1, Nat.sub_lt hm zero_lt_one, ?_⟩
    rw [htop, show m - 1 + 1 = m by omega, Real.gridKnot_self hm.ne']
    exact ⟨(unitKnot_mem_Icc hm (Nat.sub_le m 1)).2, le_rfl⟩
  · have hz1 : z < 1 := lt_of_le_of_ne hz.2 htop
    set s : ℝ := z * (m : ℝ); have hs0 : 0 ≤ s := mul_nonneg hz.1 hmpos.le
    refine ⟨Nat.floor s, (Nat.floor_lt hs0).mpr (by nlinarith), ?_, ?_⟩
    · rw [unitKnot_eq, ← div_eq_mul_inv, div_le_iff₀ hmpos]; exact Nat.floor_le hs0
    · rw [unitKnot_eq, Nat.cast_add, Nat.cast_one, ← div_eq_mul_inv, le_div_iff₀ hmpos]
      exact (Nat.lt_floor_add_one s).le

private theorem abs_sub_affine_secant_le {f : ℝ → ℝ} (hf : ContDiff ℝ (2 : ℕ∞) f)
    {u h B₂ : ℝ} (hh : 0 < h) (hB₂ : ∀ t ∈ Set.Icc u (u + h), |deriv (deriv f) t| ≤ B₂)
    {z : ℝ} (hz : z ∈ Set.Icc u (u + h)) :
    |f z - (f u + ((f (u + h) - f u) / h) * (z - u))| ≤ (1 / 2 : ℝ) * h ^ 2 * B₂ := by
  have hf1 := hf.differentiable (by decide); have hf' := differentiable_deriv_of_contDiff_two hf
  have hB₂0 : 0 ≤ B₂ := (abs_nonneg _).trans (hB₂ u ⟨le_rfl, le_add_of_nonneg_right hh.le⟩)
  rcases eq_or_lt_of_le hz.1 with rfl | huz
  · simp only [sub_self, mul_zero, add_zero, abs_zero]; positivity
  rcases eq_or_lt_of_le hz.2 with rfl | hzv
  · rw [add_sub_cancel_left, div_mul_cancel₀ _ hh.ne', add_sub_cancel, sub_self, abs_zero]
    positivity
  obtain ⟨η₁, hη₁, h₁eq⟩ := exists_deriv_eq_slope f huz hf1.continuous.continuousOn
    hf1.differentiableOn
  obtain ⟨η₂, hη₂, h₂eq⟩ := exists_deriv_eq_slope f hzv hf1.continuous.continuousOn
    hf1.differentiableOn
  have heq : f z - (f u + ((f (u + h) - f u) / h) * (z - u)) =
      ((u + h - z) * (z - u) / h) * (deriv f η₁ - deriv f η₂) := by
    have h₁ : f z - f u = deriv f η₁ * (z - u) := by rw [h₁eq, div_mul_cancel₀ _ (by linarith)]
    have h₂ : f (u + h) - f z = deriv f η₂ * (u + h - z) := by
      rw [h₂eq, div_mul_cancel₀ _ (by linarith)]
    field_simp [hh.ne']; linear_combination (u + h - z) * h₁ - (z - u) * h₂
  have hmv := (convex_Icc u (u + h)).norm_image_sub_le_of_norm_deriv_le (fun w _ ↦ hf' w)
    (fun w hw ↦ by simpa [Real.norm_eq_abs] using hB₂ w hw)
    ⟨hz.1.trans hη₂.1.le, hη₂.2.le⟩ ⟨hη₁.1.le, hη₁.2.le.trans hz.2⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmv; rw [heq, abs_mul, abs_of_nonneg (by positivity)]
  have hη_dist : |η₁ - η₂| ≤ h :=
    abs_le.mpr ⟨by linarith [hη₁.1, hη₂.2], by linarith [hη₁.2, hη₂.1]⟩
  refine (mul_le_mul (div_le_div_of_nonneg_right (by
    nlinarith [sq_nonneg ((u + h - z) - (z - u)), hh.le] :
    (u + h - z) * (z - u) ≤ (1 / 2 : ℝ) * h ^ 2) hh.le) (hmv.trans
    (mul_le_mul_of_nonneg_left hη_dist hB₂0 |>.trans_eq (mul_comm _ _)))
    (abs_nonneg _) (by positivity)).trans_eq (by field_simp [hh.ne'])

private def hatStep (h y : ℝ) : ℝ := (Real.relu (y + h) - Real.relu (y - h)) / (2 * h)

private theorem hasDerivAt_requ_diff_scaled {c a h : ℝ} (z : ℝ) :
    HasDerivAt (fun t ↦ a * (requ (t - c + h) - requ (t - c - h)))
      (a * (2 * Real.relu (z - c + h) - 2 * Real.relu (z - c - h))) z :=
  (((hasDerivAt_requ (z - c + h)).comp z (((hasDerivAt_id z).sub_const c).add_const h)
    |>.congr_deriv (by ring)).sub
    ((hasDerivAt_requ (z - c - h)).comp z (((hasDerivAt_id z).sub_const c).sub_const h)
      |>.congr_deriv (by ring))).const_mul a

private theorem hatStep_of_le_neg {h y : ℝ} (hh : 0 ≤ h) (hy : y ≤ -h) : hatStep h y = 0 := by
  rw [hatStep, Real.relu_of_nonpos (by linarith), Real.relu_of_nonpos (by linarith)]; simp

private theorem hatStep_of_le {h y : ℝ} (hh : 0 < h) (hy : h ≤ y) : hatStep h y = 1 := by
  rw [hatStep, Real.relu_of_nonneg (by linarith), Real.relu_of_nonneg (by linarith),
    show y + h - (y - h) = 2 * h by ring, div_self (by linarith)]

private theorem hatStep_of_mem_Icc {h y : ℝ} (hy : y ∈ Set.Icc (-h) h) :
    hatStep h y = (y + h) / (2 * h) := by
  rw [hatStep, Real.relu_of_nonneg (by linarith [hy.1]), Real.relu_of_nonpos (by linarith [hy.2]),
    sub_zero]

private theorem halfReQU_sub_reluInterp1D_eq {g : ℝ → ℝ} {m : ℕ} (hm : 0 < m) (y : ℝ) :
    halfReQU g m y - (Real.reluInterp1D 0 1 m g y - g 0) =
      -∑ k : Fin m, (Real.gridSlopeDiff 0 1 m g k * (m : ℝ) / 4) *
        requReluErr (m : ℝ)⁻¹ (y - Real.gridKnot 0 1 m k) := by
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [halfReQU_eq_raw, Real.reluInterp1D_def, add_sub_cancel_left, eq_neg_iff_add_eq_zero,
    sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have h4 := congrArg ((Real.gridSlopeDiff 0 1 m g k * (m : ℝ) / 4) * ·)
    (four_mul_relu_eq_requ_sub_requ_add (m : ℝ)⁻¹ (y - Real.gridKnot 0 1 m k))
  rw [← mul_assoc, show Real.gridSlopeDiff 0 1 m g k * (m : ℝ) / 4 * (4 * (m : ℝ)⁻¹) =
    Real.gridSlopeDiff 0 1 m g k by field_simp [hmpos.ne']] at h4; linarith

private lemma gridKnot_one_le (m : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (m : ℝ)⁻¹ ≤ Real.gridKnot 0 1 m k := by
  rw [unitKnot_eq]; exact le_mul_of_one_le_left
    (inv_nonneg.mpr (Nat.cast_nonneg m)) (by exact_mod_cast hk)

private theorem abs_half_approx_val_le {f : ℝ → ℝ} (hf : ContDiff ℝ (2 : ℕ∞) f)
    (hf'0 : deriv f 0 = 0) {m : ℕ} (hm : 0 < m) {B₂ : ℝ} (hB₂ : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
    |deriv (deriv f) t| ≤ B₂) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    |f z - (f 0 + halfReQU f m z + halfReQU (fun t ↦ f (-t)) m (-z))| ≤ 2 * B₂ / (m : ℝ) := by
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm; have hpos : 0 < (m : ℝ)⁻¹ := inv_pos.mpr hmpos
  let g_neg : ℝ → ℝ := fun t ↦ f (-t)
  have hf_neg : ContDiff ℝ (2 : ℕ∞) g_neg := hf.comp contDiff_neg
  have hf_neg0 : deriv g_neg 0 = 0 := by
    rw [deriv_comp_neg (hf.differentiable (by decide)) 0, neg_zero, hf'0, neg_zero]
  have hB₂p : ∀ t ∈ Set.Icc (0 : ℝ) 1, |deriv (deriv f) t| ≤ B₂ :=
    fun t ht ↦ hB₂ t ⟨by linarith [ht.1], ht.2⟩
  have hB₂0 : 0 ≤ B₂ := (abs_nonneg _).trans (hB₂ 0 ⟨by norm_num, by norm_num⟩)
  obtain ⟨r, hr, hzr⟩ := exists_unitCell_of_mem_Icc hm hz
  have hneg_relu : Real.reluInterp1D 0 1 m g_neg (-z) - g_neg 0 = 0 := by
    rw [Real.reluInterp1D_def, add_sub_cancel_left]; exact Finset.sum_eq_zero fun k _ ↦ by
      rw [Real.relu_of_nonpos (by linarith [hz.1, (unitKnot_mem_Icc hm k.isLt.le).1]), mul_zero]
  let term : (ℝ → ℝ) → ℝ → Fin m → ℝ := fun g y k ↦ (Real.gridSlopeDiff 0 1 m g k * (m : ℝ) / 4)
    * requReluErr (m : ℝ)⁻¹ (y - Real.gridKnot 0 1 m k)
  have heq_main : f z - (f 0 + halfReQU f m z + halfReQU g_neg m (-z)) =
      (f z - Real.reluInterp1D 0 1 m f z) +
        ((∑ k : Fin m, term f z k) + ∑ k : Fin m, term g_neg (-z) k) := by
    have h2 := halfReQU_sub_reluInterp1D_eq (g := g_neg) hm (-z); rw [hneg_relu] at h2
    have h1 := halfReQU_sub_reluInterp1D_eq (g := f) hm z; dsimp only [term]; linarith
  have h1 : |f z - Real.reluInterp1D 0 1 m f z| ≤ (1 / 2 : ℝ) * (m : ℝ)⁻¹ ^ 2 * B₂ := by
    rw [Real.reluInterp1D_eq_affine_on_cell zero_lt_one hr f hzr, show Real.gridSlope 0 1 m f r =
        (f (Real.gridKnot 0 1 m r + (m : ℝ)⁻¹) - f (Real.gridKnot 0 1 m r)) / (m : ℝ)⁻¹ by
        rw [unitSlope_eq, show Real.gridKnot 0 1 m (r + 1) = Real.gridKnot 0 1 m r + (m : ℝ)⁻¹
          by linarith [unitKnot_succ_sub m r], div_inv_eq_mul]]
    exact abs_sub_affine_secant_le hf hpos (fun t ht ↦ hB₂p t ⟨(unitKnot_mem_Icc hm hr.le).1.trans
      ht.1, (by linarith [ht.2, unitKnot_succ_sub m r] : t ≤ Real.gridKnot 0 1 m (r + 1)).trans
      (unitKnot_mem_Icc hm hr).2⟩) ⟨hzr.1, by linarith [hzr.2, unitKnot_succ_sub m r]⟩
  have h2 : |∑ k : Fin m, term f z k| ≤ (1 / 2 : ℝ) * (m : ℝ)⁻¹ ^ 2 * B₂ := by
    have hvan : ∀ k : Fin m, k.1 ≠ r → k.1 ≠ r + 1 → term f z k = 0 := fun k hk1 hk2 ↦ by
      refine mul_eq_zero_of_right _ (requReluErr_of_abs_ge hpos.le ?_)
      rcases lt_or_gt_of_ne hk1 with hlt | hgt
      · have hle : Real.gridKnot 0 1 m (k.1 + 1) ≤ Real.gridKnot 0 1 m r := by
          simp only [unitKnot_eq]; gcongr; omega
        rw [abs_of_nonneg] <;> linarith [hzr.1, hle, unitKnot_succ_sub m k.1]
      · have hle : Real.gridKnot 0 1 m (r + 2) ≤ Real.gridKnot 0 1 m k.1 := by
          simp only [unitKnot_eq]; gcongr; omega
        rw [abs_of_nonpos] <;> linarith [hzr.2, hle, unitKnot_succ_sub m (r + 1)]
    have hterm : ∀ k : Fin m, |term f z k| ≤ (1 / 4 : ℝ) * (m : ℝ)⁻¹ ^ 2 * B₂ := fun k ↦ by
      have hsd : |Real.gridSlopeDiff 0 1 m f k| ≤ (m : ℝ)⁻¹ * B₂ := by
        rcases eq_or_ne (k : ℕ) 0 with hk0 | hk0
        · rw [hk0]; exact (abs_gridSlopeDiff_zero_le hf hm hf'0 hB₂p).trans (by nlinarith)
        · exact abs_gridSlopeDiff_pos_le hf hm (Nat.pos_of_ne_zero hk0) k.isLt hB₂p
      dsimp only [term]; rw [abs_mul, abs_div, abs_mul,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), abs_of_nonneg hmpos.le]
      exact (mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsd hmpos.le)
        (by norm_num)) (abs_requReluErr_le hpos.le _) (abs_nonneg _) (by positivity)).trans_eq
        (by field_simp [hmpos.ne'])
    rw [← Finset.add_sum_erase (Finset.univ : Finset (Fin m)) (term f z)
      (Finset.mem_univ ⟨r, hr⟩)]
    refine (abs_add_le _ _).trans ?_; by_cases h1m : r + 1 < m
    · rw [Finset.sum_eq_single ⟨r + 1, h1m⟩ (fun k hk hne ↦ hvan k
        (fun h ↦ (Finset.mem_erase.mp hk).1 (Fin.ext h)) (fun h ↦ hne (Fin.ext h))) fun hn ↦
        absurd (Finset.mem_erase.mpr ⟨by simp, Finset.mem_univ _⟩) hn]
      linarith [hterm ⟨r, hr⟩, hterm ⟨r + 1, h1m⟩]
    · rw [Finset.sum_eq_zero fun k hk ↦ hvan k
        (fun h ↦ (Finset.mem_erase.mp hk).1 (Fin.ext h)) (by have := k.isLt; omega),
        abs_zero, add_zero]
      linarith [hterm ⟨r, hr⟩, show 0 ≤ (m : ℝ)⁻¹ ^ 2 * B₂ by positivity]
  have h3 : |∑ k : Fin m, term g_neg (-z) k| ≤ (1 / 8 : ℝ) * (m : ℝ)⁻¹ ^ 2 * B₂ := by
    rw [Finset.sum_eq_single ⟨0, hm⟩ (fun k _ hk0 ↦ by
      have hk1 := gridKnot_one_le m (Nat.pos_of_ne_zero fun h ↦ hk0 (Fin.ext h))
      dsimp only [term]; rw [requReluErr_of_abs_ge hpos.le (by rw [abs_of_nonpos] <;>
        linarith [hz.1, hk1]), mul_zero]) (fun hn ↦ absurd (Finset.mem_univ _) hn)]
    dsimp only [term]; rw [abs_mul, abs_div, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4),
      abs_of_nonneg hmpos.le]
    exact (mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (abs_gridSlopeDiff_zero_le hf_neg hm hf_neg0 fun t ht ↦ by
        rw [second_deriv_comp_neg hf t]; exact hB₂ (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩)
      hmpos.le) (by norm_num)) (abs_requReluErr_le hpos.le _) (abs_nonneg _)
      (by positivity)).trans_eq (by field_simp [hmpos.ne']; ring)
  have hm2 : (m : ℝ)⁻¹ ^ 2 ≤ (m : ℝ)⁻¹ := by
    simpa [sq] using mul_le_mul_of_nonneg_left
      (inv_le_one_of_one_le₀ (by exact_mod_cast hm)) hpos.le
  rw [heq_main, div_eq_mul_inv]
  nlinarith [(abs_add_le _ _).trans (add_le_add h1 ((abs_add_le _ _).trans (add_le_add h2 h3))),
    mul_le_mul_of_nonneg_right hm2 hB₂0, show 0 ≤ (m : ℝ)⁻¹ ^ 2 * B₂ by positivity]

private theorem hasDerivAt_halfReQU (g : ℝ → ℝ) {m : ℕ} (hm : 0 < m) (t : ℝ) :
    HasDerivAt (halfReQU g m) (∑ k : Fin m, Real.gridSlopeDiff 0 1 m g k *
      hatStep (m : ℝ)⁻¹ (t - Real.gridKnot 0 1 m k)) t := by
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [show halfReQU g m = fun y ↦ ∑ k : Fin m, (Real.gridSlopeDiff 0 1 m g k * (m : ℝ) / 4) *
    (requ (y - Real.gridKnot 0 1 m k + (m : ℝ)⁻¹) -
      requ (y - Real.gridKnot 0 1 m k - (m : ℝ)⁻¹)) from funext (halfReQU_eq_raw g m)]
  exact HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin m))) fun k _ ↦
    (hasDerivAt_requ_diff_scaled (c := Real.gridKnot 0 1 m k)
      (a := Real.gridSlopeDiff 0 1 m g k * (m : ℝ) / 4) (h := (m : ℝ)⁻¹) t).congr_deriv
      (by simp only [hatStep]; field_simp [hmpos.ne']; ring)

private theorem abs_half_approx_deriv_le {f : ℝ → ℝ} (hf : ContDiff ℝ (2 : ℕ∞) f) {m : ℕ}
    (hm : 0 < m) {B₂ : ℝ} (hB₂ : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |deriv (deriv f) t| ≤ B₂)
    {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    |deriv f z - deriv (fun t ↦ f 0 + halfReQU f m t + halfReQU (fun s ↦ f (-s)) m (-t)) z|
      ≤ 3 * B₂ / (m : ℝ) := by
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm; have hpos : 0 < (m : ℝ)⁻¹ := inv_pos.mpr hmpos
  have hf1 := hf.differentiable (by decide); have hf' := differentiable_deriv_of_contDiff_two hf
  have hB₂0 : 0 ≤ B₂ := (abs_nonneg _).trans (hB₂ 0 ⟨by norm_num, by norm_num⟩)
  let g_neg : ℝ → ℝ := fun s ↦ f (-s); let derivRaw : (ℝ → ℝ) → ℝ → ℝ := fun g t ↦
    ∑ k : Fin m, Real.gridSlopeDiff 0 1 m g k * hatStep (m : ℝ)⁻¹ (t - Real.gridKnot 0 1 m k)
  rw [show deriv (fun t ↦ f 0 + halfReQU f m t + halfReQU g_neg m (-t)) z = derivRaw f z -
      derivRaw g_neg (-z) from ((((hasDerivAt_halfReQU f hm z).const_add (f 0)).add
      (hasDerivAt_comp_neg (hasDerivAt_halfReQU g_neg hm (-z)))).congr_of_eventuallyEq
      (.of_forall fun _ ↦ rfl)).congr_deriv (by dsimp only [derivRaw]; ring) |>.deriv]
  obtain ⟨r, hr, hzr⟩ := exists_unitCell_of_mem_Icc hm hz
  let θ : ℝ := (z - Real.gridKnot 0 1 m r) * (m : ℝ)
  have hθ0 : 0 ≤ θ := mul_nonneg (sub_nonneg.mpr hzr.1) hmpos.le
  have hθ1 : θ ≤ 1 := (mul_le_mul_of_nonneg_right (by linarith [hzr.2, unitKnot_succ_sub m r] :
    z - Real.gridKnot 0 1 m r ≤ (m : ℝ)⁻¹) hmpos.le).trans_eq (inv_mul_cancel₀ hmpos.ne')
  have hz_eq : z = Real.gridKnot 0 1 m r + θ * (m : ℝ)⁻¹ := by
    dsimp only [θ]; rw [mul_assoc, mul_inv_cancel₀ hmpos.ne', mul_one]; ring
  have hhat_r : hatStep (m : ℝ)⁻¹ (z - Real.gridKnot 0 1 m r) = (1 + θ) / 2 := by
    rw [show z - Real.gridKnot 0 1 m r = θ * (m : ℝ)⁻¹ by linarith,
      hatStep_of_mem_Icc ⟨by nlinarith, by nlinarith⟩]; field_simp [hmpos.ne']; ring
  have hhat_r1 : hatStep (m : ℝ)⁻¹ (z - Real.gridKnot 0 1 m (r + 1)) = θ / 2 := by
    rw [show z - Real.gridKnot 0 1 m (r + 1) = (θ - 1) * (m : ℝ)⁻¹ by
      linarith [unitKnot_succ_sub m r], hatStep_of_mem_Icc ⟨by nlinarith, by nlinarith⟩]
    field_simp [hmpos.ne']; ring
  have hprefix : ∀ s : ℕ, (∑ k ∈ Finset.range s, Real.gridSlopeDiff 0 1 m f k) =
      if s = 0 then 0 else Real.gridSlope 0 1 m f (s - 1) := fun s ↦ by
    induction s with | zero => simp | succ s ih =>
      rw [Finset.sum_range_succ, ih]; rcases eq_or_ne s 0 with rfl | hs0
      · simp [Real.gridSlopeDiff_zero]
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs0; rw [Real.gridSlopeDiff_succ]; simp
  have hderiv_pos_eq : derivRaw f z =
      (if r = 0 then 0 else Real.gridSlope 0 1 m f (r - 1)) +
        Real.gridSlopeDiff 0 1 m f r * ((1 + θ) / 2) +
        (if r + 1 < m then Real.gridSlopeDiff 0 1 m f (r + 1) * (θ / 2) else 0) := by
    let φ : ℕ → ℝ := fun k ↦ Real.gridSlopeDiff 0 1 m f k *
      hatStep (m : ℝ)⁻¹ (z - Real.gridKnot 0 1 m k)
    dsimp only [derivRaw]; rw [Fin.sum_univ_eq_sum_range φ m,
      ← Finset.sum_range_add_sum_Ico φ (Nat.succ_le_of_lt hr), Finset.sum_range_succ]
    have hhead : (∑ k ∈ Finset.range r, φ k) =
        if r = 0 then 0 else Real.gridSlope 0 1 m f (r - 1) := by
      rw [← hprefix r]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hle : Real.gridKnot 0 1 m (k + 1) ≤ Real.gridKnot 0 1 m r := by
        simp only [unitKnot_eq]; gcongr; exact Finset.mem_range.mp hk
      dsimp only [φ]
      rw [hatStep_of_le hpos (by linarith [hzr.1, unitKnot_succ_sub m k]), mul_one]
    have htail : (∑ k ∈ Finset.Ico (r + 2) m, φ k) = 0 := Finset.sum_eq_zero fun k hk ↦ by
      have hle : Real.gridKnot 0 1 m (r + 2) ≤ Real.gridKnot 0 1 m k := by
        simp only [unitKnot_eq]; gcongr; exact (Finset.mem_Ico.mp hk).1
      dsimp only [φ]
      rw [hatStep_of_le_neg hpos.le (by linarith [hzr.2, unitKnot_succ_sub m (r + 1)]), mul_zero]
    rw [hhead]
    by_cases h1m : r + 1 < m
    · rw [Finset.sum_eq_sum_Ico_succ_bot h1m, show r + 1 + 1 = r + 2 by omega, htail, add_zero]
      dsimp only [φ]; rw [hhat_r, hhat_r1]; simp only [h1m, ↓reduceIte]
    · dsimp only [φ]; rw [hhat_r]
      simp only [h1m, ↓reduceIte, Finset.Ico_eq_empty (by omega), Finset.sum_empty, add_zero]
  have hderiv_neg_eq : -derivRaw g_neg (-z) =
      if r = 0 then ((1 - θ) / 2) * ((f 0 - f (-(m : ℝ)⁻¹)) * (m : ℝ)) else 0 := by
    dsimp only [derivRaw]; rw [Finset.sum_eq_single ⟨0, hm⟩ (fun k _ hk0 ↦ by
      have hk1 := gridKnot_one_le m (Nat.pos_of_ne_zero fun h ↦ hk0 (Fin.ext h))
      rw [hatStep_of_le_neg hpos.le (by linarith [hz.1, hk1]), mul_zero])
      (fun hn ↦ absurd (Finset.mem_univ _) hn)]
    split_ifs with hr0
    · subst hr0; rw [show -z - Real.gridKnot 0 1 m 0 = (-θ) * (m : ℝ)⁻¹ by
        rw [Real.gridKnot_zero, hz_eq, Real.gridKnot_zero, zero_add]; ring,
        hatStep_of_mem_Icc ⟨by nlinarith, by nlinarith⟩, show (-θ * (m : ℝ)⁻¹ + (m : ℝ)⁻¹) /
        (2 * (m : ℝ)⁻¹) = (1 - θ) / 2 by field_simp [hmpos.ne']; ring, neg_mul_eq_neg_mul,
        show -Real.gridSlopeDiff 0 1 m g_neg 0 = (f 0 - f (-(m : ℝ)⁻¹)) * (m : ℝ) by
          simp only [Real.gridSlopeDiff_zero, unitSlope_eq, Real.gridKnot_zero, zero_add,
            unitKnot_eq, Nat.cast_one, one_mul, g_neg, neg_zero]; ring]; ring
    · have h1 := gridKnot_one_le m (Nat.pos_of_ne_zero hr0); rw [Real.gridKnot_zero, sub_zero,
        hatStep_of_le_neg hpos.le (by linarith [hzr.1]), mul_zero, neg_zero]
  have hsecant_lip : ∀ {a b : ℝ}, -1 ≤ a → a < b → b ≤ 1 →
      (∀ t ∈ Set.Icc a b, |z - t| ≤ 2 * (m : ℝ)⁻¹) →
      |deriv f z - (f b - f a) / (b - a)| ≤ 2 * B₂ / (m : ℝ) := fun ha hab hb hdist ↦ by
    obtain ⟨ξ, hξ, hξeq⟩ := exists_deriv_eq_slope f hab hf1.continuous.continuousOn
      hf1.differentiableOn
    have hmv := (convex_Icc (-1 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le (fun w _ ↦ hf' w)
      (fun w hw ↦ by simpa [Real.norm_eq_abs] using hB₂ w hw)
      ⟨ha.trans hξ.1.le, hξ.2.le.trans hb⟩ ⟨by linarith [hz.1], hz.2⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmv; rw [← hξeq]
    exact (hmv.trans (mul_le_mul_of_nonneg_left (hdist _ ⟨hξ.1.le, hξ.2.le⟩) hB₂0)).trans_eq
      (by rw [div_eq_mul_inv]; ring)
  have hsl_pos : ∀ k < m, ((1 ≤ r ∧ k = r - 1) ∨ k = r ∨ k = r + 1) →
      |deriv f z - Real.gridSlope 0 1 m f k| ≤ 2 * B₂ / (m : ℝ) := fun k hkm hcase ↦ by
    rw [show Real.gridSlope 0 1 m f k = (f (Real.gridKnot 0 1 m (k + 1)) -
        f (Real.gridKnot 0 1 m k)) / (Real.gridKnot 0 1 m (k + 1) - Real.gridKnot 0 1 m k) by
      rw [unitSlope_eq, unitKnot_succ_sub, div_inv_eq_mul]]
    refine hsecant_lip (by linarith [(unitKnot_mem_Icc hm hkm.le).1])
      (by linarith [unitKnot_succ_sub m k]) (unitKnot_mem_Icc hm hkm).2 fun t ht ↦ abs_le.mpr ?_
    have hs1 := unitKnot_succ_sub m r; rcases hcase with ⟨hr1, rfl⟩ | rfl | rfl
    · have hs0 := unitKnot_succ_sub m (r - 1); rw [Nat.sub_add_cancel hr1] at hs0 ht
      constructor <;> linarith [ht.1, ht.2, hzr.1, hzr.2, hs0, hs1]
    · constructor <;> linarith [ht.1, ht.2, hzr.1, hzr.2, hs1, hpos.le]
    · constructor <;> linarith [ht.1, ht.2, hzr.1, hzr.2, hs1, unitKnot_succ_sub m (r + 1)]
  let s0 : ℝ := (f 0 - f (-(m : ℝ)⁻¹)) * (m : ℝ)
  have hsl_neg : r = 0 → |deriv f z - s0| ≤ 2 * B₂ / (m : ℝ) := fun hr0 ↦ by
    subst hr0; rw [show s0 = (f 0 - f (-(m : ℝ)⁻¹)) / (0 - -(m : ℝ)⁻¹) by
      dsimp only [s0]; rw [zero_sub, neg_neg, div_inv_eq_mul]]
    refine hsecant_lip (by linarith [inv_le_one_of_one_le₀ (by exact_mod_cast hm : (1 : ℝ) ≤ m)])
      (by linarith) zero_le_one fun t ht ↦ ?_
    rw [abs_of_nonneg (by linarith [ht.2, hz.1])]
    linarith [ht.1, show z ≤ (m : ℝ)⁻¹ by simpa [unitKnot_eq] using hzr.2]
  let sL : ℝ := if r = 0 then s0 else Real.gridSlope 0 1 m f (r - 1)
  let sM : ℝ := Real.gridSlope 0 1 m f r
  let sR : ℝ := if r + 1 < m then Real.gridSlope 0 1 m f (r + 1) else sM
  have hsL : |deriv f z - sL| ≤ 2 * B₂ / (m : ℝ) := by
    dsimp only [sL]; split_ifs with hr0
    · exact hsl_neg hr0
    · exact hsl_pos (r - 1) (by omega) (Or.inl ⟨Nat.pos_of_ne_zero hr0, rfl⟩)
  have hsM : |deriv f z - sM| ≤ 2 * B₂ / (m : ℝ) := hsl_pos r hr (Or.inr (Or.inl rfl))
  have hsR : |deriv f z - sR| ≤ 2 * B₂ / (m : ℝ) := by
    dsimp only [sR]; split_ifs with h1m; exacts [hsl_pos (r + 1) h1m (Or.inr (Or.inr rfl)), hsM]
  rw [show derivRaw f z - derivRaw g_neg (-z) =
      ((1 - θ) / 2) * sL + (1 / 2 : ℝ) * sM + (θ / 2) * sR by
    rw [sub_eq_add_neg, hderiv_pos_eq, hderiv_neg_eq]; dsimp only [sL, sM, sR, s0]
    by_cases hr0 : r = 0
    · subst hr0; by_cases h1m : 1 < m <;> simp [h1m] <;> ring
    · by_cases h1m : r + 1 < m <;> simp [hr0, h1m, Real.gridSlopeDiff_def] <;> ring]
  have hw1 : 0 ≤ (1 - θ) / 2 := div_nonneg (sub_nonneg.mpr hθ1) zero_le_two
  have hw3 : 0 ≤ θ / 2 := div_nonneg hθ0 zero_le_two
  have hsum : ((1 - θ) / 2) * (2 * B₂ / (m : ℝ)) + (1 / 2 : ℝ) * (2 * B₂ / (m : ℝ)) +
      (θ / 2) * (2 * B₂ / (m : ℝ)) = 2 * B₂ / (m : ℝ) := by ring
  rw [show deriv f z - (((1 - θ) / 2) * sL + (1 / 2 : ℝ) * sM + (θ / 2) * sR) =
      ((1 - θ) / 2) * (deriv f z - sL) + (1 / 2 : ℝ) * (deriv f z - sM) +
        (θ / 2) * (deriv f z - sR) by ring]
  exact ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
    (by rw [abs_mul, abs_of_nonneg hw1]) (by rw [abs_mul, abs_of_nonneg (by norm_num)])))
    (by rw [abs_mul, abs_of_nonneg hw3]))).trans <|
    (le_of_le_of_eq (by linarith [mul_le_mul_of_nonneg_left hsL hw1,
      mul_le_mul_of_nonneg_left hsM (by norm_num : (0 : ℝ) ≤ 1 / 2),
      mul_le_mul_of_nonneg_left hsR hw3]) hsum).trans
      (div_le_div_of_nonneg_right (by linarith [hB₂0]) hmpos.le)

private lemma differentiable_halfReQU (g : ℝ → ℝ) (m : ℕ) : Differentiable ℝ (halfReQU g m) :=
  Differentiable.fun_sum fun _ _ ↦ ((contDiff_one_requ.differentiable one_ne_zero).comp
    (differentiable_id.add_const _)).const_mul _

/-- Explicit 1D $C^3([-1, 1])$ ReQU network approximation: for $g \in C^3(\mathbb{R})$ with
second and third derivatives bounded by $B_2, B_3$ on $[-1, 1]$ and $m \ge 1$, there exists a
shallow ReQU network with sign-unit weights $\varepsilon_j \in \{1, -1\}$, bounded biases
$|b_j| \le 1$, $|c| \le |g(0)|$, $\ell^1$ output bound
$\sum_j |a_j| \le |g'(0)|/2 + \frac{5}{2} B_2 + B_3$, and $W^{1,\infty}([-1, 1])$ error
$\le 2 B_2 / m$ (value) and $\le 3 B_2 / m$ (derivative). -/
theorem approx_oneDim_C3_requ {g : ℝ → ℝ} (hg : ContDiff ℝ (3 : ℕ∞) g) {B₂ B₃ : ℝ}
    (hB₂ : ∀ z ∈ Set.Icc (-1 : ℝ) 1, |deriv (deriv g) z| ≤ B₂)
    (hB₃ : ∀ z ∈ Set.Icc (-1 : ℝ) 1, |deriv (deriv (deriv g)) z| ≤ B₃) {m : ℕ} (hm : 0 < m) :
    ∃ (K : ℕ) (c : ℝ) (a ε b : Fin K → ℝ), (∀ j, ε j = 1 ∨ ε j = -1) ∧ (∀ j, |b j| ≤ 1) ∧
      |c| ≤ |g 0| ∧ (∑ j : Fin K, |a j|) ≤ |deriv g 0| / 2 + (5 / 2 : ℝ) * B₂ + B₃ ∧
      (∀ z ∈ Set.Icc (-1 : ℝ) 1,
        |g z - (c + ∑ j : Fin K, a j * requ (ε j * z + b j))| ≤ 2 * B₂ / (m : ℝ)) ∧
      (∀ z ∈ Set.Icc (-1 : ℝ) 1, |deriv g z -
        deriv (fun t ↦ c + ∑ j : Fin K, a j * requ (ε j * t + b j)) z| ≤ 3 * B₂ / (m : ℝ)) := by
  let d0 : ℝ := deriv g 0; let f : ℝ → ℝ := fun z ↦ g z - d0 * z
  have hf : ContDiff ℝ (3 : ℕ∞) f := hg.sub (contDiff_const.mul contDiff_id)
  have hf2 : ContDiff ℝ (2 : ℕ∞) f := hf.of_le (by decide)
  have hf' : deriv f = fun z ↦ deriv g z - d0 := funext fun z ↦ (((hg.differentiable
    (by decide) z).hasDerivAt.sub ((hasDerivAt_id z).const_mul d0)).congr_deriv (by simp)).deriv
  have hf'' : deriv (deriv f) = deriv (deriv g) := funext fun z ↦ by
    rw [hf']; exact (((differentiable_deriv_of_contDiff_two (hg.of_le (by decide)))
      z).hasDerivAt.sub_const d0).deriv
  have hf'0 : deriv f 0 = 0 := by simp [hf', d0]
  have hfB₂ : ∀ z ∈ Set.Icc (-1 : ℝ) 1, |deriv (deriv f) z| ≤ B₂ := fun z hz ↦ hf'' ▸ hB₂ z hz
  let f_neg : ℝ → ℝ := fun z ↦ f (-z)
  have hf_neg : ContDiff ℝ (3 : ℕ∞) f_neg := hf.comp contDiff_neg
  have hf_neg2 : ContDiff ℝ (2 : ℕ∞) f_neg := hf_neg.of_le (by decide)
  have hf_neg'0 : deriv f_neg 0 = 0 := by
    rw [deriv_comp_neg (hf.differentiable (by decide)) 0, neg_zero, hf'0, neg_zero]
  have hf_neg_B₂ : ∀ z ∈ Set.Icc (-1 : ℝ) 1, |deriv (deriv f_neg) z| ≤ B₂ := fun z hz ↦ by
    rw [second_deriv_comp_neg hf2 z]; exact hfB₂ (-z) ⟨by linarith [hz.2], by linarith [hz.1]⟩
  let ι := Fin (m + 2) ⊕ Fin (m + 2) ⊕ Bool
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι; let K : ℕ := Fintype.card ι
  let a' : ι → ℝ := fun
    | .inl j => halfReQUCoeff f m j
    | .inr (.inl j) => halfReQUCoeff f_neg m j
    | .inr (.inr true) => d0 / 4 | .inr (.inr false) => -d0 / 4
  let ε' : ι → ℝ := fun
    | .inl _ => 1 | .inr (.inl _) => -1
    | .inr (.inr b0) => if b0 then 1 else -1
  let b' : ι → ℝ := fun
    | .inl j => halfReQUBias m j | .inr (.inl j) => halfReQUBias m j
    | .inr (.inr _) => 1
  let a := a' ∘ e.symm; let ε := ε' ∘ e.symm; let b := b' ∘ e.symm
  have hsum_eq : ∀ z : ℝ, (f 0 + ∑ j : Fin K, a j * requ (ε j * z + b j)) =
      (f 0 + halfReQU f m z + halfReQU f_neg m (-z)) +
        (d0 / 4) * (requ (z + 1) - requ (-z + 1)) := fun z ↦ by
    dsimp only [a, ε, b, Function.comp_apply]
    rw [Fintype.sum_equiv e.symm _ (fun x ↦ a' x * requ (ε' x * z + b' x)) fun _ ↦ rfl,
      Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_bool]
    dsimp only [a', ε', b']
    simp only [↓reduceIte, Bool.false_eq_true, one_mul, neg_one_mul]
    change f 0 + (halfReQU f m z + (halfReQU f_neg m (-z) +
      (d0 / 4 * requ (z + 1) + -d0 / 4 * requ (-z + 1)))) = _; ring
  refine ⟨K, f 0, a, ε, b, fun j ↦ ?_, fun j ↦ ?_, by simp [f], ?_, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · rcases h : e.symm j with i | i | b0; exacts [Or.inl (by simp [ε, ε', h]),
      Or.inr (by simp [ε, ε', h]), by cases b0 <;> [right; left] <;> simp [ε, ε', h]]
  · rcases h : e.symm j with i | i | _ <;> simp [b, b', h, abs_halfReQUBias_le hm]
  · simp only [a, Function.comp_apply]
    rw [Fintype.sum_equiv e.symm _ (fun x ↦ |a' x|) fun _ ↦ rfl,
      Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_bool]
    have h1 := sum_abs_halfReQUCoeff_le hf hm hf'0 (fun t ht ↦ hfB₂ t ⟨by linarith [ht.1], ht.2⟩)
      (fun t ht ↦ hf'' ▸ hB₃ t ⟨by linarith [ht.1], ht.2⟩)
    have h2 := sum_abs_halfReQUCoeff_le hf_neg hm hf_neg'0
      (fun t ht ↦ hf_neg_B₂ t ⟨by linarith [ht.1], ht.2⟩) fun z hz ↦ by
        rw [third_deriv_comp_neg hf z, abs_neg]
        exact hf'' ▸ hB₃ (-z) ⟨by linarith [hz.2], by linarith [hz.1]⟩
    dsimp only [a']
    simp only [abs_div, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4)]
    linarith
  · have hlin : g z = f z + (d0 / 4) * (requ (z + 1) - requ (-z + 1)) := by
      have hr := requ_sub_requ_div_four_of_mem_Icc hz; dsimp only [f]; linear_combination -d0 * hr
    rw [hsum_eq z, hlin, add_sub_add_right_eq_sub]; rcases le_total 0 z with hz0 | hz0
    · exact abs_half_approx_val_le hf2 hf'0 hm hfB₂ ⟨hz0, hz.2⟩
    · have hbd := abs_half_approx_val_le hf_neg2 hf_neg'0 hm hf_neg_B₂
        (z := -z) ⟨by linarith, by linarith [hz.1]⟩
      rw [show (fun t ↦ f_neg (-t)) = f from funext fun t ↦ by simp [f_neg]] at hbd
      simpa [f_neg, add_assoc, add_comm (halfReQU f m z) (halfReQU f_neg m (-z))] using hbd
  · rw [show (fun t ↦ f 0 + ∑ j : Fin K, a j * requ (ε j * t + b j)) = fun t ↦
      (f 0 + halfReQU f m t + halfReQU f_neg m (-t)) +
        (d0 / 4) * (requ (t + 1) - requ (-t + 1)) from funext hsum_eq]
    have hd_lin : HasDerivAt (fun t ↦ (d0 / 4) * (requ (t + 1) - requ (-t + 1))) d0 z := by
      refine (((((hasDerivAt_requ (z + 1)).comp z ((hasDerivAt_id z).add_const 1)).sub
        ((hasDerivAt_requ (-z + 1)).comp z ((hasDerivAt_neg z).add_const 1))).const_mul
          (d0 / 4)).congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)).congr_deriv ?_
      rw [Real.relu_of_nonneg (by linarith [hz.1]), Real.relu_of_nonneg (by linarith [hz.2])]
      ring
    have hderiv_add : deriv (fun t ↦ (f 0 + halfReQU f m t + halfReQU f_neg m (-t)) +
          (d0 / 4) * (requ (t + 1) - requ (-t + 1))) z =
        deriv (fun t ↦ f 0 + halfReQU f m t + halfReQU f_neg m (-t)) z + d0 :=
      ((((differentiable_halfReQU f m).const_add _).add ((differentiable_halfReQU f_neg m).comp
        differentiable_neg) z).hasDerivAt.add hd_lin).deriv
    rw [hderiv_add, show deriv g z = deriv f z + d0 by rw [hf']; ring, add_sub_add_right_eq_sub]
    rcases le_total 0 z with hz0 | hz0
    · exact abs_half_approx_deriv_le hf2 hm hfB₂ ⟨hz0, hz.2⟩
    · have hbd := abs_half_approx_deriv_le hf_neg2 hm hf_neg_B₂
        (z := -z) ⟨by linarith, by linarith [hz.1]⟩
      let G : ℝ → ℝ := fun t ↦ f_neg 0 + halfReQU f_neg m t + halfReQU f m (-t)
      have hderiv_G : deriv (fun t ↦ f 0 + halfReQU f m t + halfReQU f_neg m (-t)) z =
          -deriv G (-z) := by
        rw [show (fun t ↦ f 0 + halfReQU f m t + halfReQU f_neg m (-t)) = fun t ↦ G (-t) from
          funext fun t ↦ by simp only [G, neg_neg, f_neg, neg_zero]; ring]
        exact (hasDerivAt_comp_neg (((differentiable_halfReQU f_neg m (-z)).const_add _).add
          ((differentiable_halfReQU f m).comp differentiable_neg (-z))).hasDerivAt).deriv
      rw [show deriv f z = -deriv f_neg (-z) by
          dsimp only [f_neg]
          rw [deriv_comp_neg (hf.differentiable (by decide)) (-z), neg_neg, neg_neg], hderiv_G,
        show -deriv f_neg (-z) - -deriv G (-z) = -(deriv f_neg (-z) - deriv G (-z)) by ring,
        abs_neg]; simpa [G, f_neg] using hbd

end OneDimC3ReQU

/-! ### Section 2: ReQU Generator Set, `H¹((0, 1)^d)` Norm Bound, and Width-`m` Bridge -/

section ReQUConvexHull

/-- Single-neuron ReQU generator class in $H^1((0, 1)^d)$: Sobolev embeddings of
$x \mapsto c + a\,\mathrm{ReQU}(\langle \omega, x \rangle + b)$ with $|c| \le 2 B$,
$|a| \le 8 B$, $\|\omega\|_2 \le 1$, and $|b| \le 1$. -/
def requAtomSet (d : ℕ) (B : ℝ) : Set (TauCeti.W1p volume (unitCubeOpens d) 2) :=
  {g | ∃ (c a : ℝ) (ω : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    (hφ : ContDiff ℝ (1 : ℕ∞) (fun x ↦ c + a * requ (⟪ω, x⟫_ℝ + b))),
    |c| ≤ 2 * B ∧ |a| ≤ 8 * B ∧ ‖ω‖ ≤ 1 ∧ |b| ≤ 1 ∧
    g = w1pOfContDiff1 (isBounded_unitCubeOpens d) hφ}

theorem requAtomSet_def (d : ℕ) (B : ℝ) :
    requAtomSet d B =
      {g | ∃ (c a : ℝ) (ω : EuclideanSpace ℝ (Fin d)) (b : ℝ)
        (hφ : ContDiff ℝ (1 : ℕ∞) (fun x ↦ c + a * requ (⟪ω, x⟫_ℝ + b))),
        |c| ≤ 2 * B ∧ |a| ≤ 8 * B ∧ ‖ω‖ ≤ 1 ∧ |b| ≤ 1 ∧
        g = w1pOfContDiff1 (isBounded_unitCubeOpens d) hφ} := by rfl

private lemma contDiff_one_requAtom {d : ℕ} (c a : ℝ) (ω : EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    ContDiff ℝ (1 : ℕ∞) (fun x : EuclideanSpace ℝ (Fin d) ↦ c + a * requ (⟪ω, x⟫_ℝ + b)) :=
  contDiff_const.add (contDiff_const.mul
    (contDiff_one_requ.comp ((innerSL ℝ ω).contDiff.add contDiff_const)))

/-- The zero Sobolev function belongs to `requAtomSet d B` whenever $0 \le B$. -/
theorem zero_mem_requAtomSet {d : ℕ} {B : ℝ} (hB : 0 ≤ B) :
    (0 : TauCeti.W1p volume (unitCubeOpens d) 2) ∈ requAtomSet d B := by
  have hφ := contDiff_one_requAtom (0 : ℝ) 0 (0 : EuclideanSpace ℝ (Fin d)) 0
  refine ⟨0, 0, 0, 0, hφ, by simp; linarith, by simp; linarith, by simp, by simp, ?_⟩
  rw [← w1pOfContDiff1_zero (isBounded_unitCubeOpens d)]
  exact eq_w1pOfContDiff1_of_value_ae (isBounded_unitCubeOpens d) hφ
    ((w1pOfContDiff1_value_ae (isBounded_unitCubeOpens d) _).mono fun _ hx ↦ by simpa using hx)

/-- Quantitative $H^1((0, 1)^d)$ norm bound for every atom in `requAtomSet d B`:
$\|g\|_{H^1((0, 1)^d)} \le \sqrt{((8d + 16\sqrt{d} + 10) B)^2 + (16(\sqrt{d} + 1) B)^2}$. -/
theorem norm_mem_requAtomSet_le {d : ℕ} {B : ℝ} {g : TauCeti.W1p volume (unitCubeOpens d) 2}
    (hg : g ∈ requAtomSet d B) :
    ‖g‖ ≤ Real.sqrt (((8 * (d : ℝ) + 16 * Real.sqrt d + 10) * B) ^ 2 +
      (16 * (Real.sqrt d + 1) * B) ^ 2) := by
  rcases hg with ⟨c, a, ω, b, hφ, hc, ha, hω, hb, rfl⟩
  let θ : ScalarTwoLayerWeights d 1 := (c, fun _ ↦ a, fun _ ↦ ω, fun _ ↦ b)
  have hθ : θ ∈ scalarWeightBox d 1 B :=
    mem_scalarWeightBox_iff.mpr ⟨hc, fun _ ↦ ha, fun _ ↦ hω, fun _ ↦ hb⟩
  have hcd := contDiff_one_evalScalarTwoLayer contDiff_one_requ θ
  have hsq := norm_w1pOfContDiff1_sq_le_of_sup_on_closure (isBounded_unitCubeOpens d) hcd
    (B₀ := (8 * (d : ℝ) + 16 * Real.sqrt d + 10) * B) (B₁ := 16 * (Real.sqrt d + 1) * B)
    (fun x hx ↦ (abs_evalScalarTwoLayer_le (isAdmissibleActivation_requ d) hθ
      (abs_coord_le_one_of_mem_closure_unitCubeOpens hx)).trans_eq (by
        rw [show (Real.sqrt d + 1) ^ 2 = (d : ℝ) + 2 * Real.sqrt d + 1 by
          nlinarith [Real.sq_sqrt (Nat.cast_nonneg d)]]; ring))
    (fun x hx ↦ (norm_gradient_evalScalarTwoLayer_le (isAdmissibleActivation_requ d) hθ
      (abs_coord_le_one_of_mem_closure_unitCubeOpens hx)).trans_eq (by ring))
  rw [volume_unitCubeOpens, ENNReal.toReal_one, one_mul,
    ← eq_w1pOfContDiff1_of_value_ae (isBounded_unitCubeOpens d) hcd
      ((w1pOfContDiff1_value_ae (isBounded_unitCubeOpens d) hφ).trans
        (.of_forall fun x ↦ by rw [evalScalarTwoLayer_def]; simp [θ]))] at hsq
  exact Real.le_sqrt_of_sq_le hsq

private lemma w1pOfContDiff1_requ_sum_mem_convexHull {d K : ℕ} {B : ℝ} (hB : 0 < B) {c : ℝ}
    {a b : Fin K → ℝ} {ω : Fin K → EuclideanSpace ℝ (Fin d)} (hc : |c| ≤ 2 * B)
    (ha : ∑ j : Fin K, |a j| ≤ 8 * B) (hω : ∀ j, ‖ω j‖ ≤ 1) (hb : ∀ j, |b j| ≤ 1)
    {hφ : ContDiff ℝ (1 : ℕ∞) (fun x ↦ c + ∑ j : Fin K, a j * requ (⟪ω j, x⟫_ℝ + b j))} :
    w1pOfContDiff1 (isBounded_unitCubeOpens d) hφ ∈ convexHull ℝ (requAtomSet d B) := by
  let p : Option (Fin K) → ℝ := fun
    | none => 1 - (∑ j : Fin K, |a j|) / (8 * B) | some j => |a j| / (8 * B)
  let atom : Option (Fin K) → EuclideanSpace ℝ (Fin d) → ℝ := fun
    | none => fun x ↦ c + (0 : ℝ) * requ (⟪(0 : EuclideanSpace ℝ (Fin d)), x⟫_ℝ + 0)
    | some j => fun x ↦ c + (if 0 ≤ a j then 8 * B else -(8 * B)) * requ (⟪ω j, x⟫_ℝ + b j)
  have hatom_cd : ∀ y, ContDiff ℝ (1 : ℕ∞) (atom y) := fun
    | none => contDiff_one_requAtom c 0 0 0 | some j => contDiff_one_requAtom c _ (ω j) (b j)
  let g := fun y ↦ w1pOfContDiff1 (isBounded_unitCubeOpens d) (hatom_cd y)
  have hsum_eq :
      ∑ y : Option (Fin K), p y • g y = w1pOfContDiff1 (isBounded_unitCubeOpens d) hφ := by
    refine eq_w1pOfContDiff1_of_value_ae (isBounded_unitCubeOpens d) hφ ?_
    filter_upwards [TauCeti.W1p.value_finsetSum_ae Finset.univ (fun y ↦ p y • g y),
      ae_all_iff.mpr fun y ↦ TauCeti.W1p.value_smul_ae (p y) (g y),
      ae_all_iff.mpr fun y ↦ w1pOfContDiff1_value_ae (isBounded_unitCubeOpens d) (hatom_cd y)]
      with x hsum hsm hval
    have hpt : ∀ y, (TauCeti.W1p.value (p y • g y) : EuclideanSpace ℝ (Fin d) → ℝ) x =
        p y * atom y x := fun y ↦ by rw [hsm y, Pi.smul_apply, smul_eq_mul, hval y]
    have hsome : ∀ j : Fin K, p (some j) * atom (some j) x =
        (|a j| / (8 * B)) * c + a j * requ (⟪ω j, x⟫_ℝ + b j) := fun j ↦ by
      dsimp only [p, atom]; rw [mul_add, ← mul_assoc, show (|a j| / (8 * B)) *
          (if 0 ≤ a j then 8 * B else -(8 * B)) = a j by
        split_ifs with h <;> [rw [abs_of_nonneg h]; rw [abs_of_neg (not_le.mp h)]] <;>
          field_simp [hB.ne']]
    rw [hsum]; simp_rw [hpt, Fintype.sum_option, hsome, Finset.sum_add_distrib, ← Finset.sum_mul,
      ← Finset.sum_div]; dsimp only [p, atom]; simp only [zero_mul, add_zero]; ring
  rw [← hsum_eq]
  refine (convex_convexHull ℝ (requAtomSet d B)).sum_mem (fun
      | none, _ => sub_nonneg.mpr ((div_le_one (by positivity)).mpr ha)
      | some j, _ => div_nonneg (abs_nonneg _) (by positivity))
    (by rw [Fintype.sum_option, ← Finset.sum_div]; dsimp only [p]; ring)
    fun y _ ↦ subset_convexHull ℝ (requAtomSet d B) <| match y with
      | none => ⟨c, 0, 0, 0, hatom_cd none, hc, by simp; linarith, by simp, by simp, rfl⟩
      | some j => ⟨c, _, ω j, b j, hatom_cd (some j), hc,
          by split_ifs <;> simp [abs_of_pos hB], hω j, hb j, rfl⟩

/-- Any uniform average of $m \ge 1$ atoms from `requAtomSet d B` is realized in $H^1((0, 1)^d)$
by a width-$m$ ReQU network in `scalarNetClass d m requ B`. -/
theorem exists_mem_scalarReQUClass_of_avg_mem_requAtomSet {d m : ℕ} (hm : 0 < m) {B : ℝ}
    {g : Fin m → TauCeti.W1p volume (unitCubeOpens d) 2} (hg : ∀ i, g i ∈ requAtomSet d B) :
    ∃ (u_m : EuclideanSpace ℝ (Fin d) → ℝ) (_ : u_m ∈ scalarNetClass d m requ B)
      (hu_cd : ContDiff ℝ (1 : ℕ∞) u_m),
      w1pOfContDiff1 (isBounded_unitCubeOpens d) hu_cd = (m : ℝ)⁻¹ • ∑ i : Fin m, g i := by
  choose c a ω b hφ hprop using hg; have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let θ : ScalarTwoLayerWeights d m := ((m : ℝ)⁻¹ * ∑ i : Fin m, c i, a, ω, b)
  have hθ : θ ∈ scalarWeightBox d m B := mem_scalarWeightBox_iff.mpr ⟨by
    rw [show θ.1 = (m : ℝ)⁻¹ * ∑ i : Fin m, c i from rfl, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr hmpos.le)]
    exact (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ ↦ (hprop i).1)) (inv_nonneg.mpr hmpos.le)).trans_eq
      (by simp [inv_mul_cancel_left₀ hmpos.ne']),
    fun i ↦ (hprop i).2.1, fun i ↦ (hprop i).2.2.1, fun i ↦ (hprop i).2.2.2.1⟩
  have hcd := contDiff_one_evalScalarTwoLayer contDiff_one_requ θ
  refine ⟨evalScalarTwoLayer requ θ, mem_scalarNetClass_iff.mpr ⟨θ, hθ, rfl⟩, hcd, ?_⟩
  symm; refine eq_w1pOfContDiff1_of_value_ae (isBounded_unitCubeOpens d) hcd ?_
  filter_upwards [TauCeti.W1p.value_smul_ae (m : ℝ)⁻¹ (∑ i : Fin m, g i),
    TauCeti.W1p.value_finsetSum_ae Finset.univ g,
    ae_all_iff.mpr fun i ↦ w1pOfContDiff1_value_ae (isBounded_unitCubeOpens d) (hφ i)]
    with x hsm hsum hval
  have hgi : ∀ i : Fin m, (TauCeti.W1p.value (g i) : EuclideanSpace ℝ (Fin d) → ℝ) x =
      c i + a i * requ (⟪ω i, x⟫_ℝ + b i) := fun i ↦ by rw [(hprop i).2.2.2.2]; exact hval i
  rw [hsm, Pi.smul_apply, smul_eq_mul, hsum]
  simp_rw [hgi, Finset.sum_add_distrib, mul_add, evalScalarTwoLayer_def]; simp only [θ]

end ReQUConvexHull

/-! ### Section 3: Fourier-Integral Convex-Hull Proof of Scalar `H¹` Rate -/

section FourierIntegralAndScalarRate

private def cosRidge {d : ℕ} (ω : EuclideanSpace ℝ (Fin d)) (α : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := Real.cos (⟪ω, x⟫_ℝ + α) / barronWeight 3 ω

private lemma contDiff_one_cosRidge {d : ℕ} (ω : EuclideanSpace ℝ (Fin d)) (α : ℝ) :
    ContDiff ℝ (1 : ℕ∞) (cosRidge ω α) :=
  (Real.contDiff_cos.comp ((innerSL ℝ ω).contDiff.add contDiff_const)).div_const _

private def cosRidgeW1p {d : ℕ} (ω : EuclideanSpace ℝ (Fin d)) (α : ℝ) :
    TauCeti.W1p volume (unitCubeOpens d) 2 :=
  w1pOfContDiff1 (isBounded_unitCubeOpens d) (contDiff_one_cosRidge ω α)

private lemma gradient_cosRidge {d : ℕ} (ω : EuclideanSpace ℝ (Fin d)) (α : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∇ (cosRidge ω α) x = (-Real.sin (⟪ω, x⟫_ℝ + α) / barronWeight 3 ω) • ω := by
  have hc := ((Real.hasDerivAt_cos (⟪ω, x⟫_ℝ + α)).div_const (barronWeight 3 ω)).comp_hasFDerivAt
    x ((innerSL ℝ ω).hasFDerivAt.add_const α)
  refine ext_inner_right ℝ fun v ↦ ?_; rw [inner_gradient_left, show cosRidge ω α =
    (fun t ↦ Real.cos t / barronWeight 3 ω) ∘ fun y ↦ ((innerSL ℝ ω) y + α) from rfl, hc.fderiv,
    smul_apply, smul_eq_mul, innerSL_apply_apply, real_inner_smul_left, real_inner_comm]

private lemma norm_cosRidgeW1p_le_one {d : ℕ} (ω : EuclideanSpace ℝ (Fin d)) (α : ℝ) :
    ‖cosRidgeW1p ω α‖ ≤ 1 := by
  have hwpos := barronWeight_pos 3 ω
  have hsq := norm_w1pOfContDiff1_sq_le_of_sup_on_closure (isBounded_unitCubeOpens d)
    (contDiff_one_cosRidge ω α) (B₀ := 1 / barronWeight 3 ω) (B₁ := l1Norm ω / barronWeight 3 ω)
    (fun x _ ↦ by
      dsimp only [cosRidge]; rw [abs_div, abs_of_pos hwpos]
      exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) hwpos.le)
    (fun x _ ↦ by
      rw [gradient_cosRidge, norm_smul, Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos hwpos]
      exact (mul_le_mul (div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hwpos.le)
        (norm_le_l1Norm ω) (norm_nonneg _) (by positivity)).trans_eq (by ring))
  rw [volume_unitCubeOpens, ENNReal.toReal_one, one_mul] at hsq
  refine Real.sqrt_one ▸ Real.le_sqrt_of_sq_le (hsq.trans ?_)
  rw [show barronWeight 3 ω = (1 + l1Norm ω) ^ 3 by
    rw [barronWeight_def, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast],
    div_pow, div_pow, ← add_div,
    div_le_one (sq_pos_of_pos (pow_pos (by linarith [l1Norm_nonneg ω]) 3)), ← pow_mul]
  exact (by nlinarith [l1Norm_nonneg ω] : (1 : ℝ) ^ 2 + l1Norm ω ^ 2 ≤ (1 + l1Norm ω) ^ 2).trans
    (pow_le_pow_right₀ (m := 2) (n := 3 * 2) (by linarith [l1Norm_nonneg ω]) (by norm_num))

private lemma continuous_cosRidgeW1p (d : ℕ) :
    Continuous (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ cosRidgeW1p p.1 p.2) := by
  let K : Type _ := ↥(closure (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d))))
  have : CompactSpace K :=
    isCompact_iff_compactSpace.mp (isBounded_unitCubeOpens d).isCompact_closure
  have hinn : Continuous (fun q : (EuclideanSpace ℝ (Fin d) × ℝ) × K ↦
      ⟪q.1.1, q.2.1⟫_ℝ + q.1.2) := ((continuous_fst.comp continuous_fst).inner
    (continuous_subtype_val.comp continuous_snd)).add (continuous_snd.comp continuous_fst)
  let F₀ : C(EuclideanSpace ℝ (Fin d) × ℝ, C(K, ℝ)) := ContinuousMap.curry
    ⟨fun q : (EuclideanSpace ℝ (Fin d) × ℝ) × K ↦ cosRidge q.1.1 q.1.2 q.2.1,
      (Real.continuous_cos.comp hinn).div ((continuous_barronWeight 3).comp
        (continuous_fst.comp continuous_fst)) fun q ↦ (barronWeight_pos 3 q.1.1).ne'⟩
  let F₁ : C(EuclideanSpace ℝ (Fin d) × ℝ, C(K, EuclideanSpace ℝ (Fin d))) := ContinuousMap.curry
    ⟨fun q : (EuclideanSpace ℝ (Fin d) × ℝ) × K ↦ ∇ (cosRidge q.1.1 q.1.2) q.2.1, by
      simp_rw [gradient_cosRidge]; exact (((Real.continuous_sin.comp hinn).neg).div
        ((continuous_barronWeight 3).comp (continuous_fst.comp continuous_fst))
        fun q ↦ (barronWeight_pos 3 q.1.1).ne').smul (continuous_fst.comp continuous_fst)⟩
  rw [continuous_iff_continuousAt]; intro p₀; rw [Metric.continuousAt_iff']; intro ε hε
  filter_upwards [Metric.continuousAt_iff'.mp F₀.continuous.continuousAt (ε / 2) (half_pos hε),
    Metric.continuousAt_iff'.mp F₁.continuous.continuousAt (ε / 2) (half_pos hε)] with p h0 h1
  rw [dist_eq_norm] at h0 h1 ⊢
  rw [cosRidgeW1p, cosRidgeW1p, ← w1pOfContDiff1_sub (isBounded_unitCubeOpens d)
    (contDiff_one_cosRidge p.1 p.2) (contDiff_one_cosRidge p₀.1 p₀.2)]
  have hsq := norm_w1pOfContDiff1_sq_le_of_sup_on_closure (isBounded_unitCubeOpens d)
    ((contDiff_one_cosRidge p.1 p.2).sub (contDiff_one_cosRidge p₀.1 p₀.2))
    (fun x hx ↦ (Real.norm_eq_abs _).symm.trans_le
      (ContinuousMap.norm_coe_le_norm (F₀ p - F₀ p₀) ⟨x, hx⟩))
    (fun x hx ↦ by
      have hgrad : ∇ (fun y ↦ cosRidge p.1 p.2 y - cosRidge p₀.1 p₀.2 y) x =
          ∇ (cosRidge p.1 p.2) x - ∇ (cosRidge p₀.1 p₀.2) x :=
        ext_inner_right ℝ fun v ↦ by
          rw [show (fun y ↦ cosRidge p.1 p.2 y - cosRidge p₀.1 p₀.2 y) =
              cosRidge p.1 p.2 - cosRidge p₀.1 p₀.2 from rfl,
            inner_gradient_left, fderiv_sub
            ((contDiff_one_cosRidge p.1 p.2).differentiable one_ne_zero x)
            ((contDiff_one_cosRidge p₀.1 p₀.2).differentiable one_ne_zero x),
            sub_apply, inner_sub_left, inner_gradient_left, inner_gradient_left]
      exact (congrArg norm hgrad).trans_le
        (ContinuousMap.norm_coe_le_norm (F₁ p - F₁ p₀) ⟨x, hx⟩))
  rw [volume_unitCubeOpens, ENNReal.toReal_one, one_mul] at hsq
  exact lt_of_pow_lt_pow_left₀ 2 hε.le (hsq.trans_lt (by
    nlinarith [pow_lt_pow_left₀ h0 (norm_nonneg _) two_ne_zero,
      pow_lt_pow_left₀ h1 (norm_nonneg _) two_ne_zero]))

private lemma stronglyMeasurable_cosRidgeW1p (d : ℕ) :
    StronglyMeasurable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ cosRidgeW1p p.1 p.2) :=
  (continuous_cosRidgeW1p d).stronglyMeasurable

private lemma stronglyMeasurable_cosRidgeW1p_comp {d : ℕ} {θ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hθ : Measurable θ) : StronglyMeasurable (fun ω ↦ cosRidgeW1p ω (θ ω)) := by
  let g := fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ cosRidgeW1p p.1 p.2
  have hg : StronglyMeasurable g := stronglyMeasurable_cosRidgeW1p d
  let p : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) × ℝ := fun ω ↦ (ω, θ ω)
  have hp : Measurable p := measurable_id.prodMk hθ
  exact ⟨fun n ↦ (hg.approx n).comp p hp, fun ω ↦ hg.tendsto_approx (p ω)⟩

private lemma hasDerivAt_inner_comp {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) {h : ℝ → ℝ}
    (hh : Differentiable ℝ h) (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun y ↦ h (⟪w, y⟫_ℝ)) (deriv h (⟪w, x⟫_ℝ) • innerSL ℝ w) x :=
  (hh (⟪w, x⟫_ℝ)).hasDerivAt.comp_hasFDerivAt x (innerSL ℝ w).hasFDerivAt

private theorem cosRidge_smul_mem_closure_convexHull {d : ℕ} {B M : ℝ} (hB : 0 < B)
    (hM0 : 0 < M) (hMB : M < (11 / 10 : ℝ) * B) (ω : EuclideanSpace ℝ (Fin d)) (α : ℝ) :
    M • cosRidgeW1p ω α ∈ closure (convexHull ℝ (requAtomSet d B)) := by
  by_cases hω : ω = 0
  · subst hω
    have hφ := contDiff_one_requAtom (M * Real.cos α) 0 (0 : EuclideanSpace ℝ (Fin d)) 0
    have heq : M • cosRidgeW1p (0 : EuclideanSpace ℝ (Fin d)) α =
        w1pOfContDiff1 (isBounded_unitCubeOpens d) hφ :=
      eq_w1pOfContDiff1_of_value_ae (isBounded_unitCubeOpens d) hφ <| by
        filter_upwards [TauCeti.W1p.value_smul_ae M (cosRidgeW1p 0 α),
          w1pOfContDiff1_value_ae (isBounded_unitCubeOpens d) (contDiff_one_cosRidge 0 α)] with
          x hsm hv
        rw [hsm, Pi.smul_apply, smul_eq_mul]; dsimp only [cosRidgeW1p]; rw [hv]; simp [cosRidge]
    exact heq ▸ subset_closure (subset_convexHull ℝ (requAtomSet d B) ⟨M * Real.cos α, 0, 0, 0,
      hφ, by rw [abs_mul, abs_of_pos hM0]; nlinarith [Real.abs_cos_le_one α],
      by simp; linarith, by simp, by simp, rfl⟩)
  · have hl1_pos : 0 < l1Norm ω := lt_of_le_of_ne (l1Norm_nonneg ω) fun h ↦
      hω (norm_eq_zero.mp (le_antisymm ((norm_le_l1Norm ω).trans h.symm.le) (norm_nonneg ω)))
    let r : ℝ := l1Norm ω; let w : EuclideanSpace ℝ (Fin d) := r⁻¹ • ω
    have hw_l1 : l1Norm w = 1 := by
      rw [l1Norm_smul, abs_of_pos (inv_pos.mpr hl1_pos), inv_mul_cancel₀ hl1_pos.ne']
    have hw_norm : ‖w‖ ≤ 1 := (norm_le_l1Norm w).trans_eq hw_l1
    have hw_inner : ∀ x ∈ closure (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d))),
        ⟪w, x⟫_ℝ ∈ Set.Icc (-1 : ℝ) 1 := fun x hx ↦ abs_le.mp <| by
      have hterm : ∀ i, |⟪w.ofLp i, x.ofLp i⟫_ℝ| ≤ |w i| := fun i ↦ by
        rw [RCLike.inner_apply, conj_trivial, abs_mul, mul_comm]
        exact mul_le_of_le_one_right (abs_nonneg _)
          (abs_coord_le_one_of_mem_closure_unitCubeOpens hx i)
      rw [PiLp.inner_apply]; exact (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq (by simp [← l1Norm_def, hw_l1]))
    have hω_eq : ω = r • w := by rw [smul_smul, mul_inv_cancel₀ hl1_pos.ne', one_smul]
    let g : ℝ → ℝ := fun z ↦ M * Real.cos (r * z + α) / (1 + r) ^ 3
    have hlin_d : ∀ z, HasDerivAt (fun t ↦ r * t + α) r z := fun z ↦ by
      simpa using ((hasDerivAt_id z).const_mul r).add_const α
    have hg_cd : ContDiff ℝ (3 : ℕ∞) g := ((contDiff_const.mul (Real.contDiff_cos.comp
      ((contDiff_const.mul contDiff_id).add contDiff_const))).div_const _).of_le le_top
    have hg1 : deriv g = fun z ↦ -(M * r / (1 + r) ^ 3) * Real.sin (r * z + α) := funext fun z ↦
      ((((Real.hasDerivAt_cos (r * z + α)).comp z (hlin_d z)).const_mul M).div_const
        ((1 + r) ^ 3)).congr_deriv (by ring) |>.deriv
    have hg2 : deriv (deriv g) = fun z ↦ -(M * r ^ 2 / (1 + r) ^ 3) * Real.cos (r * z + α) :=
      hg1 ▸ funext fun z ↦ (((Real.hasDerivAt_sin (r * z + α)).comp z (hlin_d z)).const_mul
        (-(M * r / (1 + r) ^ 3))).congr_deriv (by ring) |>.deriv
    have hg3 : deriv (deriv (deriv g)) = fun z ↦ (M * r ^ 3 / (1 + r) ^ 3) *
        Real.sin (r * z + α) := hg2 ▸ funext fun z ↦ (((Real.hasDerivAt_cos (r * z + α)).comp
      z (hlin_d z)).const_mul (-(M * r ^ 2 / (1 + r) ^ 3))).congr_deriv (by ring) |>.deriv
    have h1r : 0 < 1 + r := by linarith
    have h1r3 : 0 < (1 + r) ^ 3 := pow_pos h1r 3
    let B₂ : ℝ := (4 / 27 : ℝ) * M; have hB₂_pos : 0 < B₂ := by positivity
    have hbd_trig : ∀ {c s B' : ℝ}, 0 ≤ c → |s| ≤ 1 → c ≤ B' * (1 + r) ^ 3 →
        |(c / (1 + r) ^ 3) * s| ≤ B' := fun hc0 hs hcb ↦ by
      rw [abs_mul, abs_div, abs_of_nonneg hc0, abs_of_pos h1r3]
      exact (mul_le_of_le_one_right (by positivity) hs).trans ((div_le_iff₀ h1r3).mpr hcb)
    have hbd1 : |deriv g 0| ≤ B₂ := by
      rw [hg1]; dsimp only; rw [neg_mul, abs_neg]
      refine hbd_trig (by positivity) (Real.abs_sin_le_one _) ?_
      linarith [show 0 ≤ M * ((2 * r - 1) ^ 2 * (r + 4)) by positivity,
        show 27 * (B₂ * (1 + r) ^ 3 - M * r) = M * ((2 * r - 1) ^ 2 * (r + 4)) by
          dsimp only [B₂]; ring]
    have hbd2 : ∀ z, |deriv (deriv g) z| ≤ B₂ := fun z ↦ by
      rw [hg2]; dsimp only; rw [neg_mul, abs_neg]
      refine hbd_trig (by positivity) (Real.abs_cos_le_one _) ?_
      linarith [show 0 ≤ M * ((r - 2) ^ 2 * (4 * r + 1)) by positivity,
        show 27 * (B₂ * (1 + r) ^ 3 - M * r ^ 2) = M * ((r - 2) ^ 2 * (4 * r + 1)) by
          dsimp only [B₂]; ring]
    have hbd3 : ∀ z, |deriv (deriv (deriv g)) z| ≤ M := fun z ↦ by
      rw [hg3]; dsimp only; exact hbd_trig (by positivity) (Real.abs_sin_le_one _)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl1_pos.le (by linarith) 3) hM0.le)
    rw [Metric.mem_closure_iff]; intro δ hδ
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (4 * B₂ / δ); let N : ℕ := max N₀ 1
    have hN : 0 < N := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hN_lt : 4 * B₂ / (N : ℝ) < δ := (div_lt_iff₀ (Nat.cast_pos.mpr hN)).mpr
      (((div_lt_iff₀ hδ).mp (hN₀.trans_le (by exact_mod_cast le_max_left N₀ 1))).trans_eq
        (mul_comm _ _))
    obtain ⟨K, c, a, εs, b, hεs, hb, hc0, ha_sum, hval_bd, hder_bd⟩ :=
      approx_oneDim_C3_requ hg_cd (fun z _ ↦ hbd2 z) (fun z _ ↦ hbd3 z) hN
    have hc_bd : |c| ≤ 2 * B := by
      have hg0 : |g 0| ≤ M := by
        dsimp only [g]; rw [abs_div, abs_mul, abs_of_pos hM0, abs_of_pos h1r3]
        exact (div_le_self (by positivity) (one_le_pow₀ (by linarith))).trans
          (mul_le_of_le_one_right hM0.le (Real.abs_cos_le_one _))
      linarith
    have ha_bd : ∑ j : Fin K, |a j| ≤ 8 * B := by dsimp only [B₂] at *; nlinarith
    let h₂ : ℝ → ℝ := fun t ↦ c + ∑ j : Fin K, a j * requ (εs j * t + b j)
    have hh₂_cd : ContDiff ℝ (1 : ℕ∞) h₂ := contDiff_const.add (ContDiff.sum fun j _ ↦
      contDiff_const.mul (contDiff_one_requ.comp ((contDiff_const.mul contDiff_id).add
        contDiff_const)))
    let φ : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun x ↦ c + ∑ j : Fin K, a j * requ (⟪εs j • w, x⟫_ℝ + b j)
    have hφ_eq : φ = fun x ↦ h₂ (⟪w, x⟫_ℝ) :=
      funext fun x ↦ by simp [φ, h₂, real_inner_smul_left]
    have hφ_cd : ContDiff ℝ (1 : ℕ∞) φ := hφ_eq ▸ hh₂_cd.comp (innerSL ℝ w).contDiff
    refine ⟨w1pOfContDiff1 (isBounded_unitCubeOpens d) hφ_cd,
      w1pOfContDiff1_requ_sum_mem_convexHull hB hc_bd ha_bd (fun j ↦ by
        rcases hεs j with h1 | h1 <;> simp [h1, hw_norm]) hb, ?_⟩
    rw [dist_eq_norm, cosRidgeW1p, ← w1pOfContDiff1_smul (isBounded_unitCubeOpens d) M,
      ← w1pOfContDiff1_sub (isBounded_unitCubeOpens d)]
    have hMg_eq : (fun x ↦ M * cosRidge ω α x) = fun x ↦ g (⟪w, x⟫_ℝ) := funext fun x ↦ by
      dsimp only [cosRidge, g]
      rw [barronWeight_def, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        show ⟪ω, x⟫_ℝ = r * ⟪w, x⟫_ℝ by rw [hω_eq, real_inner_smul_left]]; ring
    let hMφ : ContDiff ℝ (1 : ℕ∞) (M • cosRidge ω α) :=
      (contDiff_const (c := M)).smul (contDiff_one_cosRidge ω α)
    have hsq := norm_w1pOfContDiff1_sq_le_of_sup_on_closure (isBounded_unitCubeOpens d)
      (hMφ.sub hφ_cd) (B₀ := 2 * B₂ / (N : ℝ)) (B₁ := 3 * B₂ / (N : ℝ))
      (fun x hx ↦ by
        change |M * cosRidge ω α x - φ x| ≤ 2 * B₂ / (N : ℝ)
        rw [congrFun hMg_eq x, congrFun hφ_eq x]; exact hval_bd (⟪w, x⟫_ℝ) (hw_inner x hx))
      (fun x hx ↦ by
        have hfd : HasFDerivAt (M • cosRidge ω α - φ)
            ((deriv g (⟪w, x⟫_ℝ) - deriv h₂ (⟪w, x⟫_ℝ)) • innerSL ℝ w) x := by
          rw [show (M • cosRidge ω α - φ) = fun y ↦ g (⟪w, y⟫_ℝ) - h₂ (⟪w, y⟫_ℝ) from funext
            fun y ↦ by
              change M * cosRidge ω α y - φ y = _; rw [congrFun hMg_eq y, congrFun hφ_eq y]]
          exact ((hasDerivAt_inner_comp w (hg_cd.differentiable (by decide)) x).sub
            (hasDerivAt_inner_comp w (hh₂_cd.differentiable one_ne_zero) x)).congr_fderiv
            (by ext v; simp [sub_smul])
        have hgrad_eq : ∇ (M • cosRidge ω α - φ) x =
            (deriv g (⟪w, x⟫_ℝ) - deriv h₂ (⟪w, x⟫_ℝ)) • w := ext_inner_right ℝ fun v ↦ by
          rw [inner_gradient_left, hfd.fderiv, smul_apply, smul_eq_mul, innerSL_apply_apply,
            real_inner_smul_left w]
        rw [show (fun y ↦ (M • cosRidge ω α) y - φ y) = M • cosRidge ω α - φ from rfl,
          hgrad_eq, norm_smul, Real.norm_eq_abs]
        exact (mul_le_mul (hder_bd (⟪w, x⟫_ℝ) (hw_inner x hx)) hw_norm (norm_nonneg _)
          (by positivity)).trans_eq (mul_one _))
    rw [volume_unitCubeOpens, ENNReal.toReal_one, one_mul] at hsq
    have h13 : (2 * B₂ / (N : ℝ)) ^ 2 + (3 * B₂ / (N : ℝ)) ^ 2 < (4 * B₂ / (N : ℝ)) ^ 2 := by
      rw [← sub_pos, show (4 * B₂ / (N : ℝ)) ^ 2 - ((2 * B₂ / (N : ℝ)) ^ 2 +
        (3 * B₂ / (N : ℝ)) ^ 2) = 3 * (B₂ / N) ^ 2 by ring]; positivity
    exact lt_of_pow_lt_pow_left₀ 2 hδ.le
      (hsq.trans_lt (h13.trans (pow_lt_pow_left₀ hN_lt (by positivity) two_ne_zero)))

private lemma requ_approx_scalar_barron_of_ae_zero {d m : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : MemBarron3 (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d))) u)
    (hzero : ∀ x ∈ (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d))), u x = 0) :
    ∃ (u_m : EuclideanSpace ℝ (Fin d) → ℝ)
      (_ : u_m ∈ scalarReQUClass (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d))) m u)
      (hu_cd : ContDiff ℝ (1 : ℕ∞) u_m),
      ‖w1pOfMemBarron (isBounded_unitCubeOpens d) (by norm_num) hu -
        w1pOfContDiff1 (isBounded_unitCubeOpens d) hu_cd‖ ≤
          (8 * (d : ℝ) + 32 * Real.sqrt d + 26) *
          barronNorm3 (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d))) u / Real.sqrt m := by
  have hc0 : ContDiff ℝ (1 : ℕ∞) (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ)) := contDiff_const
  have hu0 : w1pOfMemBarron (isBounded_unitCubeOpens d) (by norm_num) hu =
      w1pOfContDiff1 (isBounded_unitCubeOpens d) hc0 :=
    (eq_w1pOfMemBarron_of_value_ae (isBounded_unitCubeOpens d) (by norm_num) hu (by
      filter_upwards [w1pOfContDiff1_value_ae (isBounded_unitCubeOpens d) hc0,
        ae_restrict_mem (unitCubeOpens d).isOpen.measurableSet] with x hx hxΩ
      exact hx.trans (hzero x hxΩ).symm)).symm
  refine ⟨0, zero_mem_scalarReQUClass _ m u, contDiff_const, ?_⟩; rw [hu0, sub_self, norm_zero]
  have := barronNorm_nonneg (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d))) 3 u; positivity

/-- **Quantitative $H^1((0, 1)^d)$ ReQU approximation rate**: for any
$m \ge 1$ and scalar Barron function $u \in \mathcal{B}^3((0, 1)^d)$, there exists a width-$m$
ReQU network $u_m \in V^m_u$ satisfying
$\|u - u_m\|_{H^1((0, 1)^d)} \le \frac{8 d + 32\sqrt{d} + 26}{\sqrt{m}} \|u\|_{\mathcal{B}^3}$. -/
theorem requ_approx_scalar_barron {d m : ℕ} (hm : 0 < m) {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : MemBarron3 (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d))) u) :
    ∃ (u_m : EuclideanSpace ℝ (Fin d) → ℝ)
      (_ : u_m ∈ scalarReQUClass (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d))) m u)
      (hu_cd : ContDiff ℝ (1 : ℕ∞) u_m),
      ‖w1pOfMemBarron (isBounded_unitCubeOpens d) (by norm_num) hu -
        w1pOfContDiff1 (isBounded_unitCubeOpens d) hu_cd‖ ≤
          (8 * (d : ℝ) + 32 * Real.sqrt d + 26) *
          barronNorm3 (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d))) u / Real.sqrt m := by
  let Ω := (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d))); let B : ℝ := barronNorm3 Ω u
  rcases eq_or_lt_of_le (barronNorm_nonneg Ω 3 u : 0 ≤ B) with hB_eq | hB_pos
  · exact requ_approx_scalar_barron_of_ae_zero hu fun x hxΩ ↦ abs_eq_zero.mp (le_antisymm
      ((abs_apply_le_barronNorm (by norm_num) hu hxΩ).trans hB_eq.symm.le) (abs_nonneg _))
  · obtain ⟨f, hf, hMf_lt⟩ :=
      exists_isBarronDensityOn_lt (div_pos hB_pos (by norm_num : (0 : ℝ) < 10)) hu
    obtain ⟨hf_meas, hf_int, hf_rep⟩ := (isBarronDensityOn_def Ω 3 u f).mp hf
    let M_f : ℝ := ∫ ω, barronWeight 3 ω * ‖f ω‖
    have hMf0 : 0 ≤ M_f :=
      integral_nonneg fun ω ↦ mul_nonneg (barronWeight_nonneg 3 ω) (norm_nonneg (f ω))
    rcases eq_or_lt_of_le hMf0 with hMf_eq | hMf_pos
    · have hf_zero : f =ᵐ[volume] 0 := ((integral_eq_zero_iff_of_nonneg_ae (.of_forall fun ω ↦
        mul_nonneg (barronWeight_nonneg 3 ω) (norm_nonneg (f ω))) hf_int).mp hMf_eq.symm).mono
        fun ω hω ↦ norm_eq_zero.mp ((mul_eq_zero.mp hω).resolve_left (barronWeight_pos 3 ω).ne')
      exact requ_approx_scalar_barron_of_ae_zero hu fun x hxΩ ↦ Complex.ofReal_eq_zero.mp <| by
        rw [hf_rep x hxΩ]
        exact (integral_congr_ae (hf_zero.mono fun ω hω ↦ by simp [hω])).trans
          (integral_zero (μ := volume) (G := ℂ))
    · let f' : EuclideanSpace ℝ (Fin d) → ℂ := hf_meas.mk f
      have hf'_meas : Measurable f' := hf_meas.measurable_mk; have hf'_ae := hf_meas.ae_eq_mk
      let wFun := fun ω ↦ ENNReal.ofReal (barronWeight 3 ω * ‖f' ω‖)
      have hwFun_meas : Measurable wFun :=
        ((continuous_barronWeight 3).measurable.mul hf'_meas.norm).ennreal_ofReal
      let ρMeas := (ENNReal.ofReal M_f)⁻¹ • volume.withDensity wFun
      have hprob : IsProbabilityMeasure ρMeas := ⟨by
        have hMf_eq' : (∫ ω, barronWeight 3 ω * ‖f' ω‖) = M_f :=
          integral_congr_ae (hf'_ae.symm.mono fun ω hω ↦ by dsimp only [f']; rw [hω])
        rw [smul_apply, smul_eq_mul, withDensity_apply wFun MeasurableSet.univ, setLIntegral_univ,
          ← ofReal_integral_eq_lintegral_ofReal
            (hf_int.congr (hf'_ae.mono fun ω hω ↦ by dsimp only; rw [hω]))
            (.of_forall fun ω ↦ mul_nonneg (barronWeight_nonneg 3 ω) (norm_nonneg _)), hMf_eq']
        exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hMf_pos).ne' ENNReal.ofReal_ne_top⟩
      let Φ : EuclideanSpace ℝ (Fin d) → TauCeti.W1p volume (unitCubeOpens d) 2 :=
        fun ω ↦ M_f • cosRidgeW1p ω (Complex.arg (f' ω))
      have hΦ_int : Integrable Φ ρMeas := (integrable_const M_f).mono'
        ((stronglyMeasurable_cosRidgeW1p_comp <| Complex.measurable_arg.comp
          hf'_meas).const_smul M_f).aestronglyMeasurable (.of_forall fun ω ↦ by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hMf_pos]
            exact mul_le_of_le_one_right hMf_pos.le (norm_cosRidgeW1p_le_one _ _))
      have hint_mem : (∫ ω, Φ ω ∂ρMeas) ∈ closure (convexHull ℝ (requAtomSet d B)) :=
        (convex_convexHull ℝ (requAtomSet d B)).closure.integral_mem isClosed_closure
          (.of_forall fun ω ↦ cosRidge_smul_mem_closure_convexHull hB_pos hMf_pos
            (by dsimp only [M_f, B, Ω]; linarith) ω _) hΦ_int
      have hint_eq : (∫ ω, Φ ω ∂ρMeas) =
          w1pOfMemBarron (isBounded_unitCubeOpens d) (by norm_num) hu := by
        refine TauCeti.W1p.ext_value (ext_inner_left ℝ fun φ ↦ ?_); let ν := volume.restrict Ω
        rw [show ⟪φ, TauCeti.W1p.value (∫ ω, Φ ω ∂ρMeas)⟫_ℝ =
            ∫ ω, ⟪φ, TauCeti.W1p.value (Φ ω)⟫_ℝ ∂ρMeas by
          simpa using (((innerSL ℝ φ).comp TauCeti.W1p.valueL).integral_comp_comm hΦ_int).symm,
          integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal hMf_pos.le,
          smul_eq_mul, integral_withDensity_eq_integral_toReal_smul hwFun_meas
            (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
        have hre : ∀ ω x, ‖f' ω‖ * Real.cos (⟪ω, x⟫_ℝ + Complex.arg (f' ω)) =
            (Complex.exp (Complex.I * (⟪ω, x⟫_ℝ : ℂ)) * f' ω).re := fun ω x ↦ by
          conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I (f' ω)]
          rw [← mul_assoc, mul_comm (Complex.exp _), mul_assoc, ← Complex.exp_add,
            show Complex.I * (⟪ω, x⟫_ℝ : ℂ) + (Complex.arg (f' ω) : ℂ) * Complex.I =
              ((⟪ω, x⟫_ℝ + Complex.arg (f' ω) : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.re_ofReal_mul, Complex.exp_mul_I, Complex.add_re, Complex.mul_I_re,
            ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_re, Complex.ofReal_im,
            neg_zero, add_zero]
        have hlin : (fun ω ↦ (wFun ω).toReal • ⟪φ, TauCeti.W1p.value (Φ ω)⟫_ℝ) = fun ω ↦ M_f *
            ∫ x, (Complex.exp (Complex.I * (⟪ω, x⟫_ℝ : ℂ)) * f' ω).re * φ x ∂ν := by
          ext ω; dsimp only [wFun]
          rw [smul_eq_mul, ENNReal.toReal_ofReal (mul_nonneg (barronWeight_nonneg 3 ω)
              (norm_nonneg _)), show TauCeti.W1p.value (Φ ω) = M_f • TauCeti.W1p.value
              (cosRidgeW1p ω (Complex.arg (f' ω))) by simp only [Φ, ← TauCeti.W1p.valueL_apply,
              map_smul], inner_smul_right, L2.inner_def, ← mul_assoc, mul_comm
              (barronWeight 3 ω * ‖f' ω‖) M_f, mul_assoc, ← integral_const_mul]
          refine congrArg (M_f * ·) <| integral_congr_ae ((w1pOfContDiff1_value_ae
            (isBounded_unitCubeOpens d) (contDiff_one_cosRidge ω (Complex.arg (f' ω)))).mono
            fun x hx ↦ ?_)
          simp only [RCLike.inner_apply, conj_trivial, cosRidgeW1p] at hx ⊢
          rw [hx]; dsimp only [cosRidge]
          rw [show barronWeight 3 ω * ‖f' ω‖ *
                (Real.cos (⟪ω, x⟫_ℝ + Complex.arg (f' ω)) / barronWeight 3 ω * φ x) =
              (‖f' ω‖ * Real.cos (⟪ω, x⟫_ℝ + Complex.arg (f' ω))) * φ x by
            field_simp [(barronWeight_pos 3 ω).ne'], hre]
        let F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
          fun ω x ↦ (Complex.exp (Complex.I * (⟪ω, x⟫_ℝ : ℂ)) * f' ω).re * φ x
        have hF_meas : AEStronglyMeasurable (Function.uncurry F) (volume.prod ν) :=
          (Complex.continuous_re.measurable.comp <|
            (Complex.continuous_exp.measurable.comp (measurable_const.mul
              (Complex.continuous_ofReal.measurable.comp continuous_inner.measurable))).mul
              (hf'_meas.comp measurable_fst)).aestronglyMeasurable.mul
            (Lp.aestronglyMeasurable φ).comp_snd
        have hF_int : Integrable (Function.uncurry F) (volume.prod ν) := by
          have : IsFiniteMeasure ν := ⟨by simp [ν, Ω]⟩
          have hφ_int : Integrable (fun x ↦ ‖φ x‖) ν := ((Lp.memLp φ).integrable one_le_two).norm
          have hf'_norm_int : Integrable (fun ω ↦ ‖f' ω‖) volume :=
            (hf.integrable_density (by norm_num)).norm.congr
              (hf'_ae.mono fun _ h ↦ congrArg norm h)
          refine (hf'_norm_int.mul_prod hφ_int).mono' hF_meas (.of_forall fun ⟨ω, x⟩ ↦ ?_)
          simp only [Function.uncurry_apply_pair, F, Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right ((Complex.abs_re_le_norm _).trans_eq <| by
            rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul])
            (abs_nonneg _)
        rw [hlin, integral_const_mul, ← mul_assoc, inv_mul_cancel₀ hMf_pos.ne', one_mul,
          integral_integral_swap hF_int, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [w1pOfMemBarron_value_ae (isBounded_unitCubeOpens d) (by norm_num) hu,
          ae_restrict_mem (unitCubeOpens d).isOpen.measurableSet] with x hux hxΩ
        simp only [F, RCLike.inner_apply, conj_trivial]; rw [integral_mul_const, hux]; congr 1
        simp_rw [← Complex.reCLM_apply]
        have hint_f' : (∫ ω, Complex.exp (Complex.I * (⟪ω, x⟫_ℝ : ℂ)) * f' ω) =
            ∫ ω, Complex.exp (Complex.I * (⟪ω, x⟫_ℝ : ℂ)) * f ω :=
          integral_congr_ae (hf'_ae.symm.mono fun ω hω ↦ by dsimp only [f']; rw [hω])
        rw [Complex.reCLM.integral_comp_comm ((hf.integrable_exp_mul (by norm_num) x).congr
            (hf'_ae.mono fun ω hω ↦ by dsimp only; rw [hω])), Complex.reCLM_apply,
          hint_f', ← hf_rep x hxΩ, Complex.ofReal_re]
      let M₀ : ℝ := (8 * (d : ℝ) + 16 * Real.sqrt d + 10) * B
      let M₁ : ℝ := 16 * (Real.sqrt d + 1) * B
      have hbc : Real.sqrt (M₀ ^ 2 + M₁ ^ 2) < (8 * (d : ℝ) + 32 * Real.sqrt d + 26) * B := by
        rw [show (8 * (d : ℝ) + 32 * Real.sqrt d + 26) * B = M₀ + M₁ by dsimp only [M₀, M₁]; ring,
          Real.sqrt_lt' (by positivity)]
        nlinarith [show 0 < M₀ by positivity, show 0 < M₁ by positivity]
      obtain ⟨g, hg_mem, hdist⟩ :=
        InnerProductSpace.exists_avg_dist_le_div_sqrt_of_lt_of_mem_closure_convexHull
          (fun _ hg ↦ norm_mem_requAtomSet_le hg) hbc (hint_eq ▸ hint_mem) hm
      obtain ⟨u_m, hu_mem, hu_cd, hu_eq⟩ :=
        exists_mem_scalarReQUClass_of_avg_mem_requAtomSet hm hg_mem
      exact ⟨u_m, mem_scalarReQUClass_iff.mpr (mem_scalarNetClass_iff.mp hu_mem), hu_cd,
        hu_eq.symm ▸ hdist⟩

/-- **Squared $H^1((0, 1)^d)$ ReQU approximation rate**: for $m \ge 1$
and $u \in \mathcal{B}^3((0, 1)^d)$, there exists $u_m \in V^m_u$ with
$\|u - u_m\|_{H^1((0, 1)^d)}^2 \le \frac{(8 d + 32\sqrt{d} + 26)^2}{m} \|u\|_{\mathcal{B}^3}^2$.
-/
theorem requ_approx_scalar_barron_sq {d m : ℕ} (hm : 0 < m) {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : MemBarron3 (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d))) u) :
    ∃ (u_m : EuclideanSpace ℝ (Fin d) → ℝ)
      (_ : u_m ∈ scalarReQUClass (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d))) m u)
      (hu_cd : ContDiff ℝ (1 : ℕ∞) u_m),
      ‖w1pOfMemBarron (isBounded_unitCubeOpens d) (by norm_num) hu -
        w1pOfContDiff1 (isBounded_unitCubeOpens d) hu_cd‖ ^ 2 ≤ (8 * (d : ℝ) + 32 * Real.sqrt d +
          26) ^ 2 * barronNorm3 (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d))) u ^ 2 /
          (m : ℝ) := by
  obtain ⟨u_m, hu_mem, hu_cd, hbd⟩ := requ_approx_scalar_barron hm hu
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hbd 2
  rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)] at hsq; exact ⟨u_m, hu_mem, hu_cd, hsq⟩

end FourierIntegralAndScalarRate

/-! ### Section 4: Vector `H¹`, `H(div)`, `B⁴` Gradient Rates, and Planar Witness -/

section VectorHDivAndGradient

/-- **Vector $H^1((0, 1)^d; \mathbb{R}^d)$ ReQU approximation rate**:
for $m \ge 1$ and $\boldsymbol{u} \in \mathcal{B}^3((0, 1)^d; \mathbb{R}^d)$, there exists
$\boldsymbol{\psi}_m \in W^m_{\boldsymbol{u}}$ satisfying
$\|\boldsymbol{u} - \boldsymbol{\psi}_m\|_{H^1((0, 1)^d; \mathbb{R}^d)}^2 \le
\frac{(8 d + 32\sqrt{d} + 26)^2}{m} \|\boldsymbol{u}\|_{\mathcal{B}^3}^2$. -/
theorem requ_approx_vec_barron {d m : ℕ} (hm : 0 < m)
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu : MemVecBarron3 (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d))) u) :
    ∃ (ψ_m : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (_ : ψ_m ∈ vecReQUClass (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d))) m u)
      (hψ_cd : ∀ j : Fin d, ContDiff ℝ (1 : ℕ∞) (fun x ↦ ψ_m x j)),
      ‖sobolevH1VecOfMemVecBarron (isBounded_unitCubeOpens d) (by norm_num) hu -
        sobolevH1VecOfContDiff1 (isBounded_unitCubeOpens d) hψ_cd‖ ^ 2 ≤
        (8 * (d : ℝ) + 32 * Real.sqrt d + 26) ^ 2 *
          vecBarronNorm3 (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d))) u ^ 2 / (m : ℝ) := by
  choose u_j hu_j hu_j_cd hbd_j using fun j : Fin d ↦
    requ_approx_scalar_barron_sq hm ((memVecBarron_iff _ _ _).mp hu j)
  choose Θ hΘ_box hΘ_eq using fun j ↦ mem_scalarReQUClass_iff.mp (hu_j j)
  let ψ_m := evalVecTwoLayer requ Θ
  have hψ_cd := contDiff_one_evalVecTwoLayer_coord contDiff_one_requ Θ
  refine ⟨ψ_m, mem_vecReQUClass_iff.mpr ⟨Θ, mem_vecWeightBox_iff.mpr hΘ_box, rfl⟩, hψ_cd, ?_⟩
  rw [PiLp.norm_sq_eq_of_L2, vecBarronNorm_sq, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [PiLp.sub_apply, sobolevH1VecOfMemVecBarron_apply, sobolevH1VecOfContDiff1_apply,
    eq_w1pOfContDiff1_of_value_ae (isBounded_unitCubeOpens d) (hu_j_cd j)
      ((w1pOfContDiff1_value_ae (isBounded_unitCubeOpens d) (hψ_cd j)).trans
        (.of_forall fun x ↦ (evalVecTwoLayer_apply requ Θ x j).trans (congrFun (hΘ_eq j) x)))]
  exact hbd_j j

/-- **$H(\mathrm{div}; (0, 1)^d)$ ReQU approximation rate**: for $d, m \ge 1$ and
$\boldsymbol{u} \in \mathcal{B}^3((0, 1)^d; \mathbb{R}^d)$, there exists
$\boldsymbol{\psi}_m \in W^m_{\boldsymbol{u}}$ with
$\|\boldsymbol{u} - \boldsymbol{\psi}_m\|_{H(\mathrm{div})}^2 \le
d \frac{(8 d + 32\sqrt{d} + 26)^2}{m} \|\boldsymbol{u}\|_{\mathcal{B}^3}^2$. -/
theorem requ_approx_vec_barron_hdiv {d m : ℕ} (hd : 0 < d) (hm : 0 < m)
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu : MemVecBarron3 (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d))) u) :
    ∃ (ψ_m : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (_ : ψ_m ∈ vecReQUClass (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d))) m u)
      (hψ_cd : ∀ j : Fin d, ContDiff ℝ (1 : ℕ∞) (fun x ↦ ψ_m x j)),
      ‖MeasureTheory.HDiv.ofSobolevH1VecL (sobolevH1VecOfMemVecBarron
          (isBounded_unitCubeOpens d) (by norm_num) hu) - MeasureTheory.HDiv.ofSobolevH1VecL
          (sobolevH1VecOfContDiff1 (isBounded_unitCubeOpens d) hψ_cd)‖ ^ 2 ≤
        (d : ℝ) * (8 * (d : ℝ) + 32 * Real.sqrt d + 26) ^ 2 *
          vecBarronNorm3 (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d))) u ^ 2 / (m : ℝ) := by
  obtain ⟨ψ_m, hψ_mem, hψ_cd, hbd⟩ := requ_approx_vec_barron hm hu
  refine ⟨ψ_m, hψ_mem, hψ_cd, ?_⟩; rw [← map_sub]
  exact (MeasureTheory.HDiv.norm_ofSobolevH1VecL_sq_le_of_pos hd _).trans
    ((mul_le_mul_of_nonneg_left hbd (Nat.cast_nonneg d)).trans_eq (by ring))

/-- **Gradient $H^1$ and $H(\mathrm{div})$ ReQU approximation for $\mathcal{B}^4((0, 1)^d)$**:
for $d, m \ge 1$ and $u \in \mathcal{B}^4((0, 1)^d)$, there exists
$\boldsymbol{\psi}_m \in W^m_{\nabla u} \subseteq W^m_u$ approximating $\nabla u$ at rate
$O(m^{-1/2})$ in both $H^1$ and $H(\mathrm{div})$ scaled by $\|u\|_{\mathcal{B}^4((0, 1)^d)}$. -/
theorem requ_approx_gradient_barron_four {d m : ℕ} (hd : 0 < d) (hm : 0 < m)
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : MemBarron (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d))) 4 u) :
    ∃ (ψ_m : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (_ : ψ_m ∈ vecReQUClass (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d))) m (∇ u))
      (_ : ψ_m ∈ vecReQUScalarBoundClass (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d))) m u)
      (hψ_cd : ∀ j : Fin d, ContDiff ℝ (1 : ℕ∞) (fun x ↦ ψ_m x j)),
      ‖sobolevH1VecOfMemVecBarron (isBounded_unitCubeOpens d) (by norm_num)
          (memVecBarron_gradient_of_memBarron_add_one (Ω := unitCubeOpens d) (s := 3)
            (by norm_num) (show MemBarron _ (3 + 1) u by norm_num; exact hu)).1 -
        sobolevH1VecOfContDiff1 (isBounded_unitCubeOpens d) hψ_cd‖ ^ 2 ≤
        (8 * (d : ℝ) + 32 * Real.sqrt d + 26) ^ 2 *
          barronNorm (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d))) 4 u ^ 2 / (m : ℝ) ∧
      ‖MeasureTheory.HDiv.ofSobolevH1VecL (sobolevH1VecOfMemVecBarron (isBounded_unitCubeOpens d)
          (by norm_num) (memVecBarron_gradient_of_memBarron_add_one (Ω := unitCubeOpens d)
            (s := 3) (by norm_num) (show MemBarron _ (3 + 1) u by norm_num; exact hu)).1) -
        MeasureTheory.HDiv.ofSobolevH1VecL (sobolevH1VecOfContDiff1 (isBounded_unitCubeOpens d)
          hψ_cd)‖ ^ 2 ≤ (d : ℝ) * (8 * (d : ℝ) + 32 * Real.sqrt d + 26) ^ 2 *
          barronNorm (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d))) 4 u ^ 2 / (m : ℝ) := by
  have hgu := memVecBarron_gradient_of_memBarron_add_one (Ω := unitCubeOpens d) (s := 3)
    (by norm_num) (show MemBarron _ (3 + 1) u by norm_num; exact hu)
  obtain ⟨ψ_m, hψ_vec, hψ_cd, hbd⟩ := requ_approx_vec_barron hm hgu.1
  have hH1 : ‖sobolevH1VecOfMemVecBarron (isBounded_unitCubeOpens d) (by norm_num) hgu.1 -
        sobolevH1VecOfContDiff1 (isBounded_unitCubeOpens d) hψ_cd‖ ^ 2 ≤
      (8 * (d : ℝ) + 32 * Real.sqrt d + 26) ^ 2 *
        barronNorm (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d))) 4 u ^ 2 / (m : ℝ) :=
    hbd.trans <| div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (vecBarronNorm_nonneg _ _ _) (by simpa [show (3 : ℝ) + 1 = 4 by norm_num] using hgu.2) 2)
      (sq_nonneg _)) (Nat.cast_nonneg m)
  refine ⟨ψ_m, hψ_vec, vecReQUClass_gradient_subset_vecReQUScalarBoundClass m hu hψ_vec, hψ_cd,
    hH1, ?_⟩; rw [← map_sub]
  exact (MeasureTheory.HDiv.norm_ofSobolevH1VecL_sq_le_of_pos hd _).trans
    ((mul_le_mul_of_nonneg_left hH1 (Nat.cast_nonneg d)).trans_eq (by ring))

/-- Non-vacuity witness on the planar unit square $(0, 1)^2$: $u(x) = \cos(\pi x_0)$ lies in
$\mathcal{B}^4((0, 1)^2)$ with strictly positive Barron norm and admits width-$m$ scalar and
gradient ReQU approximations at the quantitative rate. -/
theorem witness_requ_approx_unitSquare {m : ℕ} (hm : 0 < m) :
    let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ Real.cos (Real.pi * x 0)
    MemBarron (unitCubeOpens 2 : Set (EuclideanSpace ℝ (Fin 2))) 4 u ∧
      0 < barronNorm (unitCubeOpens 2 : Set (EuclideanSpace ℝ (Fin 2))) 4 u ∧
      (∃ (u_m : EuclideanSpace ℝ (Fin 2) → ℝ)
          (_ : u_m ∈ scalarReQUClass (unitCubeOpens 2 : Set (EuclideanSpace ℝ (Fin 2))) m u)
          (hu_cd : ContDiff ℝ (1 : ℕ∞) u_m),
          ‖w1pOfMemBarron (isBounded_unitCubeOpens 2) (by norm_num)
              (ContDiff.memBarron_of_isBounded (s := 3) (isBounded_unitCubeOpens 2) (by norm_num)
                (Real.contDiff_cos.comp ((contDiff_const (c := Real.pi)).mul
                  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff))) -
            w1pOfContDiff1 (isBounded_unitCubeOpens 2) hu_cd‖ ≤
            (8 * (2 : ℝ) + 32 * Real.sqrt 2 + 26) *
              barronNorm3 (unitCubeOpens 2 : Set (EuclideanSpace ℝ (Fin 2))) u /
                Real.sqrt m) := by
  intro u
  have hu4 : MemBarron (unitCubeOpens 2 : Set (EuclideanSpace ℝ (Fin 2))) 4 u :=
    ContDiff.memBarron_of_isBounded (isBounded_unitCubeOpens 2) (by norm_num) <|
      Real.contDiff_cos.comp
        (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff)
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 4, 1 / 2]
  have hu_pos : 0 < u x₀ := by
    change 0 < Real.cos (Real.pi * (![1 / 4, 1 / 2] : Fin 2 → ℝ) 0)
    rw [Matrix.cons_val_zero, show Real.pi * (1 / 4 : ℝ) = Real.pi / 4 by ring,
      Real.cos_pi_div_four]
    positivity
  have hx₀ : x₀ ∈ (unitCubeOpens 2 : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [SetLike.mem_coe, mem_unitCubeOpens_iff]; intro k
    change (![1 / 4, 1 / 2] : Fin 2 → ℝ) k ∈ Set.Ioo (0 : ℝ) 1
    fin_cases k <;> norm_num
  have hpos : 0 < barronNorm (unitCubeOpens 2 : Set (EuclideanSpace ℝ (Fin 2))) 4 u :=
    (abs_pos.mpr hu_pos.ne').trans_le (abs_apply_le_barronNorm (by norm_num) hu4 hx₀)
  exact ⟨hu4, hpos, requ_approx_scalar_barron hm (hu4.mono (by norm_num))⟩

end VectorHDivAndGradient

end Papers.arxiv_2206_07474

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lian Hu, Songxiao Li, Rong Yang,
   "Generalized weighted composition operators on weighted Hardy spaces", arXiv:2204.10489,
   https://arxiv.org/abs/2204.10489. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Star.SelfAdjoint
public import Papers.arxiv_2204_10489.Characterization
public import Papers.arxiv_2204_10489.Defs

import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Hermitian and Normal Characterizations for $J_w$-Symmetric Operators

Formalizes Theorems 3, 4, and 5 of Lian Hu, Songxiao Li, and Rong Yang,
"Generalized weighted composition operators on weighted Hardy spaces" (`arXiv:2204.10489`):

1. **Theorem 3 (`theorem3_isSelfAdjoint_iff`, `theorem3_isSelfAdjoint_iff_mem_range`)**:
   a bounded $J_w$-symmetric generalized weighted composition operator $D_{m,\psi,\varphi}$ on
   $H^2(\beta)$ with $\psi \not\equiv 0$ is self-adjoint (`IsSelfAdjoint`) if and only if
   $\psi^{(m)}(0), \varphi'(0) \in \mathbb{R}$ and $\overline{\varphi(0)} = \bar{w}\varphi(0)$.
2. **Theorem 4 (`theorem4_isStarNormal_of_map_zero`)**: if $\varphi(0) = 0$ and
   $\psi \not\equiv 0$, every bounded $J_w$-symmetric $D_{m,\psi,\varphi}$ acts diagonally on
   the orthonormal basis `WeightedHardySpace.hilbertBasis (fun n ↦ β n ^ 2)` and is therefore
   normal (`IsStarNormal`).
3. **Theorem 5 (`theorem5_isStarNormal_iff_of_deriv_zero`)**: if $\varphi'(0) = 0$ and
   $\psi \not\equiv 0$, a bounded $J_w$-symmetric $D_{m,\psi,\varphi}$ is normal
   (`IsStarNormal`) if and only if $\overline{\varphi(0)} = \bar{w}\varphi(0)$.
4. **Non-vacuity witness (`nonvacuity_witness_hardy_zero_proj`)**: exhibits $D_{0, 1, 0}$ on
   $H^2(\mathbb{D})$ satisfying `IsPaperWeight`, `IsDiscSelfMap`, `DifferentiableOn`,
   $\psi \not\equiv 0$, `IsCSymmetric`, `IsSelfAdjoint`, and `IsStarNormal`.

## Main declarations

* `Papers.arxiv_2204_10489.theorem3_isSelfAdjoint_iff`,
  `Papers.arxiv_2204_10489.theorem3_isSelfAdjoint_iff_mem_range`.
* `Papers.arxiv_2204_10489.theorem4_isStarNormal_of_map_zero`.
* `Papers.arxiv_2204_10489.theorem5_isStarNormal_iff_of_deriv_zero`.
* `Papers.arxiv_2204_10489.nonvacuity_witness_hardy_zero_proj`.

## Source correspondence

In `main.tex` (`arXiv:2204.10489`):
- ,  (lines 158–165): derived via `theorem1_forward` into the
  private predicate `SymbolFormulasHold`.
- Theorem 3 (lines 367–461): `theorem3_isSelfAdjoint_iff`,
  `theorem3_isSelfAdjoint_iff_mem_range`.
- Theorem 4 (lines 465–487): `theorem4_isStarNormal_of_map_zero`.
- Theorem 5 (lines 491–535): `theorem5_isStarNormal_iff_of_deriv_zero`.

## Formalization Notes

In `main.tex` (`arXiv:2204.10489`), lines 396–403 (in the proof of
Theorem 3) set $z = 0$ in  to deduce $\overline{\varphi(0)} = \bar{w}\varphi(0)$
from $\overline{\psi(0)\varphi(0)} = \bar{w}^{m+1}\psi(0)\varphi(0)$. For $m \ge 1$, however,
 implies $\psi(0) = 0$, so that equation collapses to $0 = 0$. This secondary
proof gap is non-blocking and is handled cleanly via $\psi^{(m)}(0) \ne 0$ by differentiating
$\psi(z)(\overline{\varphi(w\bar{z})} - \bar{w}\varphi(z)) = 0$ $m$ times at $z = 0$.
-/

public section

noncomputable section

namespace Papers.arxiv_2204_10489

open Complex Filter Metric Set Topology InnerProductSpace PaperLib
open scoped ENNReal NNReal Real ComplexConjugate InnerProductSpace

/-! ### Symbol Formulas Predicate -/

section SymbolFormulas

/-- The explicit symbol formulas `(equ1)` (in cleared-denominator product form) and `(equ2)`
together with `iteratedDeriv m ψ 0 ≠ 0` characterizing nontrivial $J_w$-symmetric generalized
weighted composition operators $D_{m,\psi,\varphi}$. -/
private def SymbolFormulasHold (β : ℕ → ℝ) [IsDiscWeight (fun n ↦ β n ^ 2)] (m : ℕ)
    (w : Circle) (φ ψ : ℂ → ℂ) (hφ : IsDiscSelfMap φ) : Prop :=
  (∀ z ∈ Metric.ball (0 : ℂ) 1,
    ((m + 1 : ℂ) * (star (w : ℂ)) ^ (m + 1) * ((β m ^ 2 : ℝ) : ℂ) *
        seriesP β m (w : ℂ) (φ 0) z) * φ z =
      φ 0 * ((m + 1 : ℂ) * (star (w : ℂ)) ^ (m + 1) * ((β m ^ 2 : ℝ) : ℂ) *
        seriesP β m (w : ℂ) (φ 0) z) +
      ((β (m + 1) ^ 2 : ℝ) : ℂ) * deriv φ 0 * seriesQ β m (w : ℂ) (φ 0) z) ∧
  (∀ z ∈ Metric.ball (0 : ℂ) 1,
    ψ z = (((β m ^ 2 : ℝ) : ℂ) * iteratedDeriv m ψ 0 / ((m.factorial : ℂ) ^ 2)) *
      DFunLike.coe (WeightedHardySpace.derivReproducingKernel (fun n ↦ β n ^ 2) m
        (z := (w : ℂ) * star (φ 0))
        (by
          rw [mem_ball_zero_iff, norm_mul, Circle.norm_coe, one_mul, norm_star]
          exact mem_ball_zero_iff.mp (hφ.2 (mem_ball_self zero_lt_one)))) z) ∧
  iteratedDeriv m ψ 0 ≠ 0

/-- Characterization of `SymbolFormulasHold`. -/
private theorem symbolFormulasHold_iff (β : ℕ → ℝ) [IsDiscWeight (fun n ↦ β n ^ 2)] (m : ℕ)
    (w : Circle) (φ ψ : ℂ → ℂ) (hφ : IsDiscSelfMap φ) :
    SymbolFormulasHold β m w φ ψ hφ ↔
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        ((m + 1 : ℂ) * (star (w : ℂ)) ^ (m + 1) * ((β m ^ 2 : ℝ) : ℂ) *
            seriesP β m (w : ℂ) (φ 0) z) * φ z =
          φ 0 * ((m + 1 : ℂ) * (star (w : ℂ)) ^ (m + 1) * ((β m ^ 2 : ℝ) : ℂ) *
            seriesP β m (w : ℂ) (φ 0) z) +
          ((β (m + 1) ^ 2 : ℝ) : ℂ) * deriv φ 0 * seriesQ β m (w : ℂ) (φ 0) z) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        ψ z = (((β m ^ 2 : ℝ) : ℂ) * iteratedDeriv m ψ 0 / ((m.factorial : ℂ) ^ 2)) *
          DFunLike.coe (WeightedHardySpace.derivReproducingKernel (fun n ↦ β n ^ 2) m
            (z := (w : ℂ) * star (φ 0))
            (by
              rw [mem_ball_zero_iff, norm_mul, Circle.norm_coe, one_mul, norm_star]
              exact mem_ball_zero_iff.mp (hφ.2 (mem_ball_self zero_lt_one)))) z) ∧
      iteratedDeriv m ψ 0 ≠ 0 :=
  Iff.rfl

end SymbolFormulas

/-! ### Kernel and Power-Series Helpers -/

section Helpers

private lemma circle_star_mul_self (w : Circle) : star (w : ℂ) * (w : ℂ) = 1 := by
  have h : ‖(w : ℂ)‖ = 1 := Circle.norm_coe w
  rw [Complex.star_def, Complex.conj_mul', h]; norm_num

private lemma circle_self_mul_star (w : Circle) : (w : ℂ) * star (w : ℂ) = 1 := by
  rw [mul_comm, circle_star_mul_self]

private lemma circle_coe_ne_zero (w : Circle) : (w : ℂ) ≠ 0 := by
  intro h; have hn := Circle.norm_coe w; rw [h, norm_zero] at hn; norm_num at hn

private lemma circle_star_ne_zero (w : Circle) : star (w : ℂ) ≠ 0 :=
  star_ne_zero.mpr (circle_coe_ne_zero w)

private lemma circle_mul_star_mem_ball (w : Circle) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (w : ℂ) * star z ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Circle.norm_coe, one_mul, norm_star]
  exact mem_ball_zero_iff.mp hz

private lemma star_mem_ball {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    star z ∈ Metric.ball (0 : ℂ) 1 := by
  rwa [mem_ball_zero_iff, norm_star, ← mem_ball_zero_iff]

private lemma descFactorial_cast_eq_div (m k : ℕ) :
    ((m + k).descFactorial m : ℂ) = ((m + k).factorial : ℂ) / (k.factorial : ℂ) := by
  rw [Nat.descFactorial_eq_div (Nat.le_add_right m k), Nat.add_sub_cancel_left,
    Nat.cast_div (Nat.factorial_dvd_factorial (Nat.le_add_left k m))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))]

private lemma hasSum_seriesP {β : ℕ → ℝ} [IsDiscWeight (fun n ↦ β n ^ 2)] (m : ℕ)
    {u a₀ z : ℂ} (hu : ‖u‖ ≤ 1) (ha₀ : a₀ ∈ Metric.ball (0 : ℂ) 1)
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun k : ℕ ↦
      (((m + k).factorial : ℂ) / ((k.factorial : ℂ) * ((β (m + k) ^ 2 : ℝ) : ℂ))) *
        (star u * a₀ * z) ^ k) (seriesP β m u a₀ z) := by
  have hmem : z - 0 ∈ Metric.eball (0 : ℂ) 1 := by
    simpa [← ENNReal.coe_one, Metric.eball_coe] using hz
  have hs := (hasFPowerSeriesOnBall_seriesP (β := β) m hu ha₀).hasSum hmem
  rw [sub_zero, zero_add] at hs
  refine hs.congr_fun fun k ↦ ?_
  simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_pow]
  ring

private lemma derivReproducingKernel_apply_eq_seriesP (β : ℕ → ℝ)
    [IsDiscWeight (fun n ↦ β n ^ 2)] (m : ℕ) {α z : ℂ}
    (hα : α ∈ Metric.ball (0 : ℂ) 1) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    DFunLike.coe (WeightedHardySpace.derivReproducingKernel (fun n ↦ β n ^ 2) m hα) z =
      z ^ m * seriesP β m 1 (star α) z := by
  let K := WeightedHardySpace.derivReproducingKernel (fun n ↦ β n ^ 2) m hα
  change DFunLike.coe K z = _
  rw [K.apply_of_mem hz,
    ← (K.hasSum_coeff_mul_pow hz).summable.sum_add_tsum_nat_add m,
    Finset.sum_eq_zero fun i hi ↦ by
      dsimp only [K]
      rw [WeightedHardySpace.coeff_derivReproducingKernel,
        ite_eq_right_iff.mpr (fun h ↦ False.elim (not_lt.mpr h (Finset.mem_range.mp hi))),
        zero_mul],
    zero_add,
    ← ((hasSum_seriesP (β := β) m (by norm_num) (star_mem_ball hα) hz).mul_left
      (z ^ m)).tsum_eq]
  refine tsum_congr fun k ↦ ?_
  dsimp only [K]
  rw [Nat.add_comm k m, WeightedHardySpace.coeff_derivReproducingKernel,
    ite_eq_left_iff.mpr (fun h ↦ False.elim (h (Nat.le_add_right m k))),
    Nat.add_sub_cancel_left, Complex.ofReal_natCast, descFactorial_cast_eq_div,
    starRingEnd_apply, star_one, one_mul, mul_pow, pow_add, ← div_div]
  ring

private lemma iteratedDeriv_reproducingKernel_apply (β : ℕ → ℝ)
    [IsDiscWeight (fun n ↦ β n ^ 2)] (m : ℕ) {α ζ : ℂ}
    (hα : α ∈ Metric.ball (0 : ℂ) 1) (hζ : ζ ∈ Metric.ball (0 : ℂ) 1) :
    iteratedDeriv m
        (DFunLike.coe (WeightedHardySpace.reproducingKernel (fun n ↦ β n ^ 2) hα)) ζ =
      (star α) ^ m * seriesP β m 1 ζ (star α) := by
  have hs := WeightedHardySpace.hasSum_iteratedDeriv
    (WeightedHardySpace.reproducingKernel (fun n ↦ β n ^ 2) hα) m hζ
  rw [← hs.tsum_eq, ← hs.summable.sum_add_tsum_nat_add m,
    Finset.sum_eq_zero fun i hi ↦ by
      rw [Nat.descFactorial_of_lt (Finset.mem_range.mp hi), Nat.cast_zero, zero_mul, zero_mul],
    zero_add,
    ← ((hasSum_seriesP (β := β) m (by norm_num) hζ (star_mem_ball hα)).mul_left
      ((star α) ^ m)).tsum_eq]
  refine tsum_congr fun k ↦ ?_
  rw [Nat.add_comm k m, Nat.add_sub_cancel_left, WeightedHardySpace.coeff_reproducingKernel,
    descFactorial_cast_eq_div, starRingEnd_apply, star_one, one_mul, pow_add, mul_pow, ← div_div]
  ring

private lemma iteratedDeriv_derivReproducingKernel_apply (β : ℕ → ℝ)
    [IsDiscWeight (fun n ↦ β n ^ 2)] (m : ℕ) {α ζ : ℂ}
    (hα : α ∈ Metric.ball (0 : ℂ) 1) (hζ : ζ ∈ Metric.ball (0 : ℂ) 1) :
    iteratedDeriv m
        (DFunLike.coe (WeightedHardySpace.derivReproducingKernel (fun n ↦ β n ^ 2) m hα)) ζ =
      ∑' k : ℕ, (((m + k).factorial : ℂ) ^ 2 /
        ((k.factorial : ℂ) ^ 2 * ((β (m + k) ^ 2 : ℝ) : ℂ))) * (star α * ζ) ^ k := by
  have hs := WeightedHardySpace.hasSum_iteratedDeriv
    (WeightedHardySpace.derivReproducingKernel (fun n ↦ β n ^ 2) m hα) m hζ
  rw [← hs.tsum_eq, ← hs.summable.sum_add_tsum_nat_add m,
    Finset.sum_eq_zero fun i hi ↦ by
      rw [Nat.descFactorial_of_lt (Finset.mem_range.mp hi), Nat.cast_zero, zero_mul, zero_mul],
    zero_add]
  refine tsum_congr fun k ↦ ?_
  rw [Nat.add_comm k m, Nat.add_sub_cancel_left, WeightedHardySpace.coeff_derivReproducingKernel,
    ite_eq_left_iff.mpr (fun h ↦ False.elim (h (Nat.le_add_right m k))),
    Nat.add_sub_cancel_left, Complex.ofReal_natCast, descFactorial_cast_eq_div,
    starRingEnd_apply, mul_pow]
  ring

private lemma iteratedDeriv_lt_derivReproducingKernel_zero (β : ℕ → ℝ)
    [IsDiscWeight (fun n ↦ β n ^ 2)] {k m : ℕ} (hkm : k < m) {α : ℂ}
    (hα : α ∈ Metric.ball (0 : ℂ) 1) :
    iteratedDeriv k
        (DFunLike.coe
          (WeightedHardySpace.derivReproducingKernel (fun n ↦ β n ^ 2) m hα)) 0 = 0 := by
  have hcoeff := (WeightedHardySpace.derivReproducingKernel
    (fun n ↦ β n ^ 2) m hα).coeff_eq_iteratedDeriv k
  rw [WeightedHardySpace.coeff_derivReproducingKernel,
    ite_eq_right_iff.mpr (fun h ↦ False.elim (not_le.mpr hkm h))] at hcoeff
  exact (div_eq_zero_iff.mp hcoeff.symm).resolve_right
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))

private lemma star_seriesP_one {β : ℕ → ℝ} [IsDiscWeight (fun n ↦ β n ^ 2)] (m : ℕ)
    {a z : ℂ} (ha : a ∈ Metric.ball (0 : ℂ) 1) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    star (seriesP β m 1 a z) = seriesP β m 1 (star a) (star z) := by
  rw [← (hasSum_seriesP (β := β) m (by norm_num) ha hz).tsum_eq,
    ← (hasSum_seriesP (β := β) m (by norm_num) (star_mem_ball ha) (star_mem_ball hz)).tsum_eq,
    Complex.star_def, Complex.conj_tsum]
  refine tsum_congr fun k ↦ ?_
  simp only [map_mul, map_div₀, map_natCast, Complex.conj_ofReal, map_pow, map_one,
    ← Complex.star_def, one_mul]

private lemma differentiableOn_conj_w_conj (w : Circle) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1)) :
    DifferentiableOn ℂ (fun z : ℂ ↦ star (g ((w : ℂ) * star z))) (Metric.ball (0 : ℂ) 1) := by
  intro z hz
  have hdiff := hg.differentiableAt (isOpen_ball.mem_nhds (circle_mul_star_mem_ball w hz))
  have heq : (fun ζ : ℂ ↦ star (g ((w : ℂ) * star ζ))) =
      (⇑(starRingEnd ℂ) ∘ g ∘ ⇑(starRingEnd ℂ)) ∘ (fun ζ : ℂ ↦ star (w : ℂ) * ζ) := by
    funext ζ; simp only [Function.comp_apply, ← Complex.star_def, star_mul, star_star, mul_comm]
  rw [heq]
  have hcc : DifferentiableAt ℂ (⇑(starRingEnd ℂ) ∘ g ∘ ⇑(starRingEnd ℂ)) (star (w : ℂ) * z) := by
    refine differentiableAt_conj_conj_iff.mpr ?_
    convert hdiff using 2; simp only [← Complex.star_def, star_mul, star_star, mul_comm]
  exact (hcc.comp z ((differentiableAt_const _).mul differentiableAt_id)).differentiableWithinAt

private lemma iteratedDeriv_conj_w_conj (w : Circle) (k : ℕ) (g : ℂ → ℂ) (z : ℂ) :
    iteratedDeriv k (fun ζ : ℂ ↦ star (g ((w : ℂ) * star ζ))) z =
      (star (w : ℂ)) ^ k * star (iteratedDeriv k g ((w : ℂ) * star z)) := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    have hfun : iteratedDeriv k (fun ζ : ℂ ↦ star (g ((w : ℂ) * star ζ))) =
        fun ζ : ℂ ↦ (star (w : ℂ)) ^ k * star (iteratedDeriv k g ((w : ℂ) * star ζ)) :=
      funext ih
    rw [iteratedDeriv_succ, iteratedDeriv_succ, hfun, deriv_const_mul_field]
    have hinner : deriv (fun ζ : ℂ ↦ star (iteratedDeriv k g ((w : ℂ) * star ζ))) z =
        star (w : ℂ) * star (deriv (iteratedDeriv k g) ((w : ℂ) * star z)) := by
      have heq : (fun ζ : ℂ ↦ star (iteratedDeriv k g ((w : ℂ) * star ζ))) =
          fun ζ : ℂ ↦ (⇑(starRingEnd ℂ) ∘ iteratedDeriv k g ∘ ⇑(starRingEnd ℂ))
            (star (w : ℂ) * ζ) := by
        funext ζ
        simp only [Function.comp_apply, ← Complex.star_def, star_mul, star_star, mul_comm]
      rw [heq, deriv_comp_mul_left (star (w : ℂ))
        (f := ⇑(starRingEnd ℂ) ∘ iteratedDeriv k g ∘ ⇑(starRingEnd ℂ)), deriv_conj_conj]
      simp only [Function.comp_apply, smul_eq_mul, ← Complex.star_def, star_mul, star_star]
      rw [mul_comm (star z) (w : ℂ)]
    rw [hinner, pow_succ']; ring

private lemma isSelfAdjoint_iff_reproducingKernel (β : ℕ → ℝ) [IsDiscWeight (fun n ↦ β n ^ 2)]
    (T : WeightedHardySpace (fun n ↦ β n ^ 2) →L[ℂ] WeightedHardySpace (fun n ↦ β n ^ 2)) :
    IsSelfAdjoint T ↔
      ∀ (α : ℂ) (hα : α ∈ Metric.ball (0 : ℂ) 1),
        T.adjoint (WeightedHardySpace.reproducingKernel (fun n ↦ β n ^ 2) hα) =
          T (WeightedHardySpace.reproducingKernel (fun n ↦ β n ^ 2) hα) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric, LinearMap.IsSymmetric]
  refine ⟨fun hsym α hα ↦ ext_inner_right ℂ fun f ↦ by
      rw [ContinuousLinearMap.adjoint_inner_left]
      exact (hsym (WeightedHardySpace.reproducingKernel (fun n ↦ β n ^ 2) hα) f).symm,
    fun hker f g ↦ ?_⟩
  have heq : T.adjoint f = T f := WeightedHardySpace.ext fun α hα ↦ by
    rw [← WeightedHardySpace.inner_reproducingKernel_left (fun n ↦ β n ^ 2) hα (T.adjoint f),
      ← WeightedHardySpace.inner_reproducingKernel_left (fun n ↦ β n ^ 2) hα (T f),
      ContinuousLinearMap.adjoint_inner_right, ← hker α hα,
      ContinuousLinearMap.adjoint_inner_left]
  change ⟪T f, g⟫_ℂ = ⟪f, T g⟫_ℂ
  rw [← heq, ContinuousLinearMap.adjoint_inner_left]

private lemma op_eq_iff_reproducingKernel (β : ℕ → ℝ) [IsDiscWeight (fun n ↦ β n ^ 2)]
    (A B : WeightedHardySpace (fun n ↦ β n ^ 2) →L[ℂ] WeightedHardySpace (fun n ↦ β n ^ 2)) :
    A = B ↔
      ∀ (α : ℂ) (hα : α ∈ Metric.ball (0 : ℂ) 1),
        A (WeightedHardySpace.reproducingKernel (fun n ↦ β n ^ 2) hα) =
          B (WeightedHardySpace.reproducingKernel (fun n ↦ β n ^ 2) hα) := by
  refine ⟨fun h α _ ↦ by rw [h], fun hker ↦ ?_⟩
  refine ContinuousLinearMap.ext fun f ↦ ext_inner_left ℂ fun g ↦ ?_
  rw [← ContinuousLinearMap.adjoint_inner_left A, ← ContinuousLinearMap.adjoint_inner_left B]
  have hadj : A.adjoint g = B.adjoint g := WeightedHardySpace.ext fun α hα ↦ by
    rw [← WeightedHardySpace.inner_reproducingKernel_left (fun n ↦ β n ^ 2) hα (A.adjoint g),
      ← WeightedHardySpace.inner_reproducingKernel_left (fun n ↦ β n ^ 2) hα (B.adjoint g),
      ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right, hker α hα]
  rw [hadj]

private lemma symbolFormulasHold_of_theorem1_forward (β : ℕ → ℝ)
    [IsDiscWeight (fun n ↦ β n ^ 2)] (m : ℕ) (w : Circle) (φ ψ : ℂ → ℂ)
    (hφ : IsDiscSelfMap φ) (hψ : DifferentiableOn ℂ ψ (Metric.ball (0 : ℂ) 1))
    (hne : ∃ z ∈ Metric.ball (0 : ℂ) 1, ψ z ≠ 0)
    (hb : IsBoundedGenWeightedComp β m ψ φ)
    (hsymm : (genWeightedCompOp β m ψ φ hφ.2 hb).IsCSymmetric (genSchwarzConj β w)) :
    SymbolFormulasHold β m w φ ψ hφ := by
  obtain ⟨hpsi_ne, hpsi_eq, hphi_eq, _⟩ := theorem1_forward β w m hφ hψ hne hb hsymm
  refine ⟨fun z hz ↦ ?_, hpsi_eq, hpsi_ne⟩
  have hden : (m + 1 : ℂ) * (star (w : ℂ)) ^ (m + 1) * ((β m ^ 2 : ℝ) : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Nat.cast_add_one_ne_zero m)
      (pow_ne_zero (m + 1) (circle_star_ne_zero w)))
      (Complex.ofReal_ne_zero.mpr (IsDiscWeight.ne_zero (β := fun n ↦ β n ^ 2) m))
  have hmul := congr_arg
    (fun x : ℂ ↦ ((m + 1 : ℂ) * (star (w : ℂ)) ^ (m + 1) * ((β m ^ 2 : ℝ) : ℂ)) * x)
    (hphi_eq z hz)
  have hcancel :
      ((m + 1 : ℂ) * (star (w : ℂ)) ^ (m + 1) * ((β m ^ 2 : ℝ) : ℂ)) *
          ((((β (m + 1) ^ 2 : ℝ) : ℂ) * deriv φ 0 /
            ((m + 1 : ℂ) * (star (w : ℂ)) ^ (m + 1) * ((β m ^ 2 : ℝ) : ℂ))) *
            seriesQ β m (w : ℂ) (φ 0) z) =
        ((β (m + 1) ^ 2 : ℝ) : ℂ) * deriv φ 0 * seriesQ β m (w : ℂ) (φ 0) z := by
    rw [← mul_assoc, mul_div_cancel₀ _ hden]
  rw [mul_add, hcancel] at hmul
  linear_combination hmul

end Helpers

/-! ### Theorem 3: Hermitian Characterization -/

section Theorem3

private lemma isSelfAdjoint_iff_kernel_series_eq (β : ℕ → ℝ) [IsDiscWeight (fun n ↦ β n ^ 2)]
    (m : ℕ) (w : Circle) (φ ψ : ℂ → ℂ)
    (hφ : MapsTo φ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1))
    (hb : IsBoundedGenWeightedComp β m ψ φ)
    (hsymm : (genWeightedCompOp β m ψ φ hφ hb).IsCSymmetric (genSchwarzConj β w)) :
    IsSelfAdjoint (genWeightedCompOp β m ψ φ hφ hb) ↔
      ∀ (α z : ℂ), α ∈ Metric.ball (0 : ℂ) 1 → z ∈ Metric.ball (0 : ℂ) 1 →
        star (ψ ((w : ℂ) * star z)) *
            (α ^ m * seriesP β m 1 (star (φ ((w : ℂ) * star z))) α) =
          ψ z * ((star (w : ℂ) * α) ^ m * seriesP β m (w : ℂ) (φ z) α) := by
  let T := genWeightedCompOp β m ψ φ hφ hb
  let J := genSchwarzConj β w
  have hJ : InnerProductSpace.IsConjugation J := isConjugation_genSchwarzConj β w
  have hpoint : ∀ {α z : ℂ} (hα : α ∈ Metric.ball (0 : ℂ) 1) (hz : z ∈ Metric.ball (0 : ℂ) 1),
      DFunLike.coe (J (T (WeightedHardySpace.reproducingKernel (fun n ↦ β n ^ 2) hα))) z =
        star (ψ ((w : ℂ) * star z)) *
          (α ^ m * seriesP β m 1 (star (φ ((w : ℂ) * star z))) α) ∧
      DFunLike.coe (T (J (WeightedHardySpace.reproducingKernel (fun n ↦ β n ^ 2) hα))) z =
        ψ z * ((star (w : ℂ) * α) ^ m * seriesP β m (w : ℂ) (φ z) α) := by
    intro α z hα hz
    have hwz := circle_mul_star_mem_ball w hz
    refine ⟨?_, ?_⟩
    · rw [genSchwarzConj_apply, genWeightedCompOp_apply_of_mem β m ψ φ hφ hb _ hwz,
        star_mul, iteratedDeriv_reproducingKernel_apply β m hα (hφ hwz),
        star_mul, star_pow, star_star, star_seriesP_one m (hφ hwz) (star_mem_ball hα),
        star_star]
      ring
    · rw [genSchwarzConj_reproducingKernel, genWeightedCompOp_apply_of_mem β m ψ φ hφ hb _ hz,
        iteratedDeriv_reproducingKernel_apply β m (circle_mul_star_mem_ball w hα) (hφ hz),
        show star ((w : ℂ) * star α) = star (w : ℂ) * α by rw [star_mul, star_star, mul_comm]]
      have hser : seriesP β m 1 (φ z) (star (w : ℂ) * α) = seriesP β m (w : ℂ) (φ z) α := by
        rw [← (hasSum_seriesP (β := β) m (by norm_num) (hφ hz)
            (by rw [mem_ball_zero_iff, norm_mul, norm_star, Circle.norm_coe, one_mul]
                exact mem_ball_zero_iff.mp hα)).tsum_eq,
          ← (hasSum_seriesP (β := β) m (by rw [Circle.norm_coe]) (hφ hz) hα).tsum_eq]
        refine tsum_congr fun k ↦ ?_; rw [star_one, one_mul]; ring_nf
      rw [hser]
  rw [isSelfAdjoint_iff_reproducingKernel]
  refine ⟨fun hadj α z hα hz ↦ ?_, fun heq α hα ↦ ?_⟩
  · have hker : J (T (WeightedHardySpace.reproducingKernel (fun n ↦ β n ^ 2) hα)) =
        T (J (WeightedHardySpace.reproducingKernel (fun n ↦ β n ^ 2) hα)) := by
      rw [← hadj α hα, hJ.isCSymmetric_iff_intertwine.mp hsymm]
    have hval := congr_arg
      (fun f : WeightedHardySpace (fun n ↦ β n ^ 2) ↦ DFunLike.coe f z) hker
    rwa [(hpoint hα hz).1, (hpoint hα hz).2] at hval
  · have hJker : J (T (WeightedHardySpace.reproducingKernel (fun n ↦ β n ^ 2) hα)) =
        T (J (WeightedHardySpace.reproducingKernel (fun n ↦ β n ^ 2) hα)) :=
      WeightedHardySpace.ext fun z hz ↦ by
        rw [(hpoint hα hz).1, (hpoint hα hz).2]; exact heq α z hα hz
    rw [hJ.isCSymmetric_iff_intertwine.mp hsymm] at hJker
    calc
      T.adjoint (WeightedHardySpace.reproducingKernel (fun n ↦ β n ^ 2) hα)
          = J (J (T.adjoint (WeightedHardySpace.reproducingKernel (fun n ↦ β n ^ 2) hα))) :=
            (hJ _).symm
      _ = J (J (T (WeightedHardySpace.reproducingKernel (fun n ↦ β n ^ 2) hα))) := by rw [hJker]
      _ = T (WeightedHardySpace.reproducingKernel (fun n ↦ β n ^ 2) hα) := hJ _

/-- **Theorem 3** (`main.tex:367-461`): Under the symbol formulas `(equ1)` and `(equ2)` with
$\psi^{(m)}(0) \ne 0$, a bounded $J_w$-symmetric generalized weighted composition operator
$D_{m,\psi,\varphi}$ on $H^2(\beta)$ is Hermitian (`IsSelfAdjoint`) if and only if
$\mathrm{Im}(\psi^{(m)}(0)) = 0$, $\mathrm{Im}(\varphi'(0)) = 0$, and
$\overline{\varphi(0)} = \bar{w}\varphi(0)$. -/
private theorem theorem3_of_symbol_formulas (β : ℕ → ℝ) [IsDiscWeight (fun n ↦ β n ^ 2)]
    (m : ℕ) (w : Circle) (φ ψ : ℂ → ℂ)
    (hφ : IsDiscSelfMap φ) (hψ : DifferentiableOn ℂ ψ (Metric.ball (0 : ℂ) 1))
    (hb : IsBoundedGenWeightedComp β m ψ φ)
    (hsymm : (genWeightedCompOp β m ψ φ hφ.2 hb).IsCSymmetric (genSchwarzConj β w))
    (hform : SymbolFormulasHold β m w φ ψ hφ) :
    IsSelfAdjoint (genWeightedCompOp β m ψ φ hφ.2 hb) ↔
      (iteratedDeriv m ψ 0).im = 0 ∧ (deriv φ 0).im = 0 ∧ star (φ 0) = star (w : ℂ) * φ 0 := by
  rcases hform with ⟨hequ1, hequ2, ha2_ne⟩
  have hβm_ne : ((β m ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (IsDiscWeight.ne_zero (β := fun n ↦ β n ^ 2) m)
  have hβm1_ne : ((β (m + 1) ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (IsDiscWeight.ne_zero (β := fun n ↦ β n ^ 2) (m + 1))
  have hm_fact_ne : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hm1_fact_ne : ((m + 1).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1))
  have hm1_ne : (m + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  have hwm_ne : (star (w : ℂ)) ^ m ≠ 0 := pow_ne_zero m (circle_star_ne_zero w)
  have hwm1_ne : (star (w : ℂ)) ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) (circle_star_ne_zero w)
  have h0_ball : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have ha0_ball : φ 0 ∈ Metric.ball (0 : ℂ) 1 := hφ.2 h0_ball
  have hstar_ofReal : ∀ r : ℝ, star (r : ℂ) = (r : ℂ) := Complex.conj_ofReal
  have hstar_nat : ∀ n : ℕ, star (n : ℂ) = (n : ℂ) := Complex.conj_natCast
  rw [isSelfAdjoint_iff_kernel_series_eq β m w φ ψ hφ.2 hb hsymm]
  constructor
  · intro hker
    have hseries_eq : ∀ (α z : ℂ), α ∈ Metric.ball (0 : ℂ) 1 → z ∈ Metric.ball (0 : ℂ) 1 →
        star (ψ ((w : ℂ) * star z)) * seriesP β m 1 (star (φ ((w : ℂ) * star z))) α =
          ψ z * (star (w : ℂ)) ^ m * seriesP β m (w : ℂ) (φ z) α := by
      intro α z hα hz
      have hα_ne : ∀ ζ ∈ Metric.ball (0 : ℂ) 1 \ ({0} : Set ℂ),
          star (ψ ((w : ℂ) * star z)) * seriesP β m 1 (star (φ ((w : ℂ) * star z))) ζ =
            ψ z * (star (w : ℂ)) ^ m * seriesP β m (w : ℂ) (φ z) ζ := by
        intro ζ ⟨hζ, hζ0⟩
        have h1 := hker ζ z hζ hz; rw [mul_pow] at h1
        refine mul_left_cancel₀ (pow_ne_zero m hζ0) ?_
        linear_combination h1
      by_cases hα0 : α = 0
      · subst hα0
        have hc1 : ContinuousAt (fun ζ : ℂ ↦
            star (ψ ((w : ℂ) * star z)) * seriesP β m 1 (star (φ ((w : ℂ) * star z))) ζ) 0 :=
          continuousAt_const.mul
            ((differentiableOn_seriesP (β := β) m (by norm_num)
              (star_mem_ball (hφ.2 (circle_mul_star_mem_ball w hz)))).continuousOn.continuousAt
              (isOpen_ball.mem_nhds h0_ball))
        have hc2 : ContinuousAt (fun ζ : ℂ ↦
            ψ z * (star (w : ℂ)) ^ m * seriesP β m (w : ℂ) (φ z) ζ) 0 :=
          continuousAt_const.mul
            ((differentiableOn_seriesP (β := β) m (by rw [Circle.norm_coe])
              (hφ.2 hz)).continuousOn.continuousAt
              (isOpen_ball.mem_nhds h0_ball))
        have hnhds : Metric.ball (0 : ℂ) 1 \ ({0} : Set ℂ) ∈ 𝓝[≠] (0 : ℂ) := by
          rw [Set.sdiff_eq, Set.inter_comm]
          exact inter_mem_nhdsWithin ({0}ᶜ) (isOpen_ball.mem_nhds h0_ball)
        exact tendsto_nhds_unique (hc1.tendsto.mono_left nhdsWithin_le_nhds)
          ((hc2.tendsto.mono_left nhdsWithin_le_nhds).congr'
            (Filter.eventuallyEq_of_mem hnhds fun ζ hζ ↦ (hα_ne ζ hζ).symm))
      · exact hα_ne α ⟨hα, hα0⟩
    have hψ_sym : ∀ z ∈ Metric.ball (0 : ℂ) 1,
        star (ψ ((w : ℂ) * star z)) = (star (w : ℂ)) ^ m * ψ z := by
      intro z hz
      have h0 := hseries_eq 0 z h0_ball hz; rw [seriesP_zero, seriesP_zero] at h0
      refine mul_right_cancel₀ (div_ne_zero hm_fact_ne hβm_ne) ?_; linear_combination h0
    have ha2_im : (iteratedDeriv m ψ 0).im = 0 := by
      have hev : (fun z : ℂ ↦ star (ψ ((w : ℂ) * star z))) =ᶠ[𝓝 (0 : ℂ)]
          fun z : ℂ ↦ (star (w : ℂ)) ^ m * ψ z :=
        Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds h0_ball) hψ_sym
      have hd := hev.iteratedDeriv_eq m
      rw [iteratedDeriv_conj_w_conj, star_zero, mul_zero, iteratedDeriv_const_mul_field] at hd
      exact Complex.conj_eq_iff_im.mp (mul_left_cancel₀ hwm_ne hd)
    have hprod_zero : ∀ z ∈ Metric.ball (0 : ℂ) 1,
        ψ z * (star (φ ((w : ℂ) * star z)) - star (w : ℂ) * φ z) = 0 := by
      intro z hz
      have hev : (fun α : ℂ ↦
          star (ψ ((w : ℂ) * star z)) * seriesP β m 1 (star (φ ((w : ℂ) * star z))) α)
          =ᶠ[𝓝 (0 : ℂ)]
          fun α : ℂ ↦ ψ z * (star (w : ℂ)) ^ m * seriesP β m (w : ℂ) (φ z) α :=
        Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds h0_ball) fun α hα ↦ hseries_eq α z hα hz
      have hd := hev.iteratedDeriv_eq 1
      rw [iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
        iteratedDeriv_seriesP_zero (β := β) m 1 (by norm_num)
          (star_mem_ball (hφ.2 (circle_mul_star_mem_ball w hz))),
        iteratedDeriv_seriesP_zero (β := β) m 1 (by rw [Circle.norm_coe]) (hφ.2 hz),
        hψ_sym z hz] at hd
      simp only [star_one, one_mul, pow_one] at hd
      have hcancel := mul_left_cancel₀
        (mul_ne_zero (div_ne_zero hm1_fact_ne hβm1_ne) hwm_ne)
        (show (((m + 1).factorial : ℂ) / ((β (m + 1) ^ 2 : ℝ) : ℂ) * (star (w : ℂ)) ^ m) *
            (ψ z * star (φ ((w : ℂ) * star z))) =
            (((m + 1).factorial : ℂ) / ((β (m + 1) ^ 2 : ℝ) : ℂ) * (star (w : ℂ)) ^ m) *
            (ψ z * (star (w : ℂ) * φ z)) by linear_combination hd)
      linear_combination hcancel
    let g : ℂ → ℂ := fun z ↦ star (φ ((w : ℂ) * star z)) - star (w : ℂ) * φ z
    have hg_diff : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1) :=
      (differentiableOn_conj_w_conj w hφ.1).sub ((differentiableOn_const _).mul hφ.1)
    have hψ_lt_zero : ∀ k < m, iteratedDeriv k ψ 0 = 0 := fun k hkm ↦ by
      have hev : ψ =ᶠ[𝓝 (0 : ℂ)] fun z ↦
          (((β m ^ 2 : ℝ) : ℂ) * iteratedDeriv m ψ 0 / ((m.factorial : ℂ) ^ 2)) *
            DFunLike.coe (WeightedHardySpace.derivReproducingKernel (fun n ↦ β n ^ 2) m
              (circle_mul_star_mem_ball w ha0_ball)) z :=
        Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds h0_ball) hequ2
      rw [hev.iteratedDeriv_eq k, iteratedDeriv_const_mul_field,
        iteratedDeriv_lt_derivReproducingKernel_zero β hkm, mul_zero]
    have hfg0 : (fun z : ℂ ↦ ψ z * g z) =ᶠ[𝓝 (0 : ℂ)] (0 : ℂ → ℂ) :=
      Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds h0_ball) hprod_zero
    have hg0 : g 0 = 0 := by
      have hd := hfg0.iteratedDeriv_eq m
      have hcψ : ContDiffAt ℂ m ψ 0 :=
        (hψ.analyticOnNhd isOpen_ball 0 h0_ball).contDiffAt.of_le le_top
      have hcg : ContDiffAt ℂ m g 0 :=
        (hg_diff.analyticOnNhd isOpen_ball 0 h0_ball).contDiffAt.of_le le_top
      rw [iteratedDeriv_const_zero, iteratedDeriv_fun_mul hcψ hcg, Finset.sum_range_succ,
        Finset.sum_eq_zero fun i hi ↦ by
          rw [hψ_lt_zero i (Finset.mem_range.mp hi), mul_zero, zero_mul],
        zero_add, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self,
        iteratedDeriv_zero] at hd
      exact (mul_eq_zero.mp hd).resolve_left ha2_ne
    have ha0_eq : star (φ 0) = star (w : ℂ) * φ 0 := by
      have h0 : star (φ ((w : ℂ) * star (0 : ℂ))) - star (w : ℂ) * φ 0 = 0 := hg0
      rw [star_zero, mul_zero] at h0; exact sub_eq_zero.mp h0
    have ha1_im : (deriv φ 0).im = 0 := by
      have hd := hfg0.iteratedDeriv_eq (m + 1)
      have hcψ : ContDiffAt ℂ (m + 1) ψ 0 :=
        (hψ.analyticOnNhd isOpen_ball 0 h0_ball).contDiffAt.of_le le_top
      have hcg : ContDiffAt ℂ (m + 1) g 0 :=
        (hg_diff.analyticOnNhd isOpen_ball 0 h0_ball).contDiffAt.of_le le_top
      rw [iteratedDeriv_const_zero, iteratedDeriv_fun_mul hcψ hcg, Finset.sum_range_succ,
        Finset.sum_range_succ,
        Finset.sum_eq_zero fun i hi ↦ by
          rw [hψ_lt_zero i (Finset.mem_range.mp hi), mul_zero, zero_mul],
        zero_add, Nat.sub_self, iteratedDeriv_zero, hg0, mul_zero, add_zero,
        Nat.add_sub_cancel_left, iteratedDeriv_one, Nat.choose_succ_self_right, Nat.cast_add,
        Nat.cast_one] at hd
      have hdg0 : deriv g 0 = 0 :=
        (mul_eq_zero.mp hd).resolve_left (mul_ne_zero hm1_ne ha2_ne)
      have hdg0_val : deriv g 0 = star (w : ℂ) * star (deriv φ 0) - star (w : ℂ) * deriv φ 0 := by
        change deriv (fun z : ℂ ↦ star (φ ((w : ℂ) * star z)) - star (w : ℂ) * φ z) 0 = _
        rw [deriv_fun_sub ((differentiableOn_conj_w_conj w hφ.1).differentiableAt
              (isOpen_ball.mem_nhds h0_ball))
            ((hφ.1.differentiableAt (isOpen_ball.mem_nhds h0_ball)).const_mul (star (w : ℂ))),
          ← iteratedDeriv_one, iteratedDeriv_conj_w_conj, star_zero, mul_zero, pow_one,
          iteratedDeriv_one, deriv_const_mul_field]
      rw [hdg0_val] at hdg0
      exact Complex.conj_eq_iff_im.mp
        (mul_left_cancel₀ (circle_star_ne_zero w) (sub_eq_zero.mp hdg0))
    exact ⟨ha2_im, ha1_im, ha0_eq⟩
  · rintro ⟨ha2_im, ha1_im, ha0_eq⟩
    have ha2_star : star (iteratedDeriv m ψ 0) = iteratedDeriv m ψ 0 :=
      Complex.conj_eq_iff_im.mpr ha2_im
    have ha1_star : star (deriv φ 0) = deriv φ 0 := Complex.conj_eq_iff_im.mpr ha1_im
    have hwa0 : (w : ℂ) * star (φ 0) = φ 0 := by
      rw [ha0_eq, ← mul_assoc, circle_self_mul_star, one_mul]
    have hψ_sym : ∀ z ∈ Metric.ball (0 : ℂ) 1,
        star (ψ ((w : ℂ) * star z)) = (star (w : ℂ)) ^ m * ψ z := by
      intro z hz
      have hwz := circle_mul_star_mem_ball w hz
      rw [hequ2 _ hwz, hequ2 z hz, derivReproducingKernel_apply_eq_seriesP β m _ hwz,
        derivReproducingKernel_apply_eq_seriesP β m _ hz]
      simp only [hwa0]
      simp only [star_mul, star_div₀, star_pow, star_star, ha2_star, hstar_ofReal, hstar_nat,
        star_seriesP_one m (star_mem_ball ha0_ball) hwz]
      have hser : seriesP β m 1 (φ 0) (z * star (w : ℂ)) = seriesP β m 1 (star (φ 0)) z := by
        rw [← (hasSum_seriesP (β := β) m (by norm_num) ha0_ball
            (by rw [mem_ball_zero_iff, norm_mul, norm_star, Circle.norm_coe, mul_one]
                exact mem_ball_zero_iff.mp hz)).tsum_eq,
          ← (hasSum_seriesP (β := β) m (by norm_num) (star_mem_ball ha0_ball) hz).tsum_eq]
        refine tsum_congr fun k ↦ ?_; simp only [star_one, one_mul]; congr 2
        calc
          φ 0 * (z * star (w : ℂ)) = (star (w : ℂ) * φ 0) * z := by ring
          _ = star (φ 0) * z := by rw [← ha0_eq]
      rw [hser]; ring
    have hP_sym : ∀ (k : ℕ) (z : ℂ), z ∈ Metric.ball (0 : ℂ) 1 →
        star (seriesP β k (w : ℂ) (φ 0) ((w : ℂ) * star z)) = seriesP β k (w : ℂ) (φ 0) z := by
      intro k z hz
      rw [← (hasSum_seriesP (β := β) k (by rw [Circle.norm_coe]) ha0_ball
          (circle_mul_star_mem_ball w hz)).tsum_eq,
        ← (hasSum_seriesP (β := β) k (by rw [Circle.norm_coe]) ha0_ball hz).tsum_eq,
        Complex.star_def, Complex.conj_tsum]
      refine tsum_congr fun n ↦ ?_
      simp only [← Complex.star_def, star_mul, star_div₀, star_pow, star_star,
        hstar_nat, hstar_ofReal]
      have hbase : z * star (w : ℂ) * (star (φ 0) * (w : ℂ)) = star (w : ℂ) * φ 0 * z := by
        calc
          z * star (w : ℂ) * (star (φ 0) * (w : ℂ))
              = z * (star (w : ℂ) * ((w : ℂ) * star (φ 0))) := by ring
          _ = z * (star (w : ℂ) * φ 0) := by rw [hwa0]
          _ = star (w : ℂ) * φ 0 * z := by ring
      rw [hbase]; ring
    have hQ_sym : ∀ z ∈ Metric.ball (0 : ℂ) 1,
        star (seriesQ β m (w : ℂ) (φ 0) ((w : ℂ) * star z)) =
          (w : ℂ) ^ (2 * m + 1) * seriesQ β m (w : ℂ) (φ 0) z := by
      intro z hz
      rw [seriesQ_eq_mul_seriesP, seriesQ_eq_mul_seriesP, star_mul, star_mul, star_pow, star_star,
        star_mul, star_star, hP_sym (m + 1) z hz]
      have hpow : (w : ℂ) ^ (m + 1) * (star (w : ℂ) * z) =
          (w : ℂ) ^ (2 * m + 1) * ((star (w : ℂ)) ^ (m + 1) * z) := by
        calc
          (w : ℂ) ^ (m + 1) * (star (w : ℂ) * z)
              = (w : ℂ) ^ m * ((w : ℂ) * star (w : ℂ)) * z := by rw [pow_succ]; ring
          _ = (w : ℂ) ^ m * ((w : ℂ) * star (w : ℂ)) ^ (m + 1) * z := by
                rw [circle_self_mul_star, one_pow]
          _ = (w : ℂ) ^ (2 * m + 1) * ((star (w : ℂ)) ^ (m + 1) * z) := by
                rw [mul_pow, ← mul_assoc, ← pow_add, show m + (m + 1) = 2 * m + 1 by omega]; ring
      calc
        seriesP β (m + 1) (w : ℂ) (φ 0) z * (z * star (w : ℂ) * (w : ℂ) ^ (m + 1))
            = ((w : ℂ) ^ (m + 1) * (star (w : ℂ) * z)) *
                seriesP β (m + 1) (w : ℂ) (φ 0) z := by ring
        _ = (w : ℂ) ^ (2 * m + 1) * ((star (w : ℂ)) ^ (m + 1) * z) *
              seriesP β (m + 1) (w : ℂ) (φ 0) z := by rw [hpow]
        _ = (w : ℂ) ^ (2 * m + 1) *
              ((star (w : ℂ)) ^ (m + 1) * z * seriesP β (m + 1) (w : ℂ) (φ 0) z) := by ring
    have hφ_sym : ∀ z ∈ Metric.ball (0 : ℂ) 1,
        star (φ ((w : ℂ) * star z)) = star (w : ℂ) * φ z := by
      let C₀ : ℂ := (m + 1 : ℂ) * (star (w : ℂ)) ^ (m + 1) * ((β m ^ 2 : ℝ) : ℂ)
      have hC₀_ne : C₀ ≠ 0 := mul_ne_zero (mul_ne_zero hm1_ne hwm1_ne) hβm_ne
      have hstar_C₀ : star C₀ = (w : ℂ) ^ (2 * m + 2) * C₀ := by
        dsimp only [C₀]
        simp only [star_mul, star_add, star_one, star_pow, star_star, hstar_nat, hstar_ofReal]
        have hpow : (w : ℂ) ^ (m + 1) = (w : ℂ) ^ (2 * m + 2) * (star (w : ℂ)) ^ (m + 1) := by
          calc
            (w : ℂ) ^ (m + 1) = (w : ℂ) ^ (m + 1) * ((w : ℂ) * star (w : ℂ)) ^ (m + 1) := by
              rw [circle_self_mul_star, one_pow, mul_one]
            _ = (w : ℂ) ^ (2 * m + 2) * (star (w : ℂ)) ^ (m + 1) := by
              rw [mul_pow, ← mul_assoc, ← pow_add,
                show m + 1 + (m + 1) = 2 * m + 2 by omega]
        rw [hpow]; ring
      have hprod_p : ∀ z ∈ Metric.ball (0 : ℂ) 1,
          seriesP β m (w : ℂ) (φ 0) z * ((w : ℂ) * star (φ ((w : ℂ) * star z)) - φ z) = 0 := by
        intro z hz
        have h1 := congr_arg star (hequ1 ((w : ℂ) * star z) (circle_mul_star_mem_ball w hz))
        have h2 := hequ1 z hz
        change star (C₀ * seriesP β m (w : ℂ) (φ 0) ((w : ℂ) * star z) *
            φ ((w : ℂ) * star z)) =
          star (φ 0 * (C₀ * seriesP β m (w : ℂ) (φ 0) ((w : ℂ) * star z)) +
            ((β (m + 1) ^ 2 : ℝ) : ℂ) * deriv φ 0 *
              seriesQ β m (w : ℂ) (φ 0) ((w : ℂ) * star z)) at h1
        change C₀ * seriesP β m (w : ℂ) (φ 0) z * φ z =
          φ 0 * (C₀ * seriesP β m (w : ℂ) (φ 0) z) +
            ((β (m + 1) ^ 2 : ℝ) : ℂ) * deriv φ 0 * seriesQ β m (w : ℂ) (φ 0) z at h2
        simp only [star_mul, star_add, hstar_ofReal, hstar_C₀, hP_sym m z hz, hQ_sym z hz,
          ha0_eq, ha1_star] at h1
        rw [pow_succ] at h1
        refine mul_left_cancel₀
          (mul_ne_zero (pow_ne_zero (2 * m + 1) (circle_coe_ne_zero w)) hC₀_ne) ?_
        linear_combination h1 - (w : ℂ) ^ (2 * m + 1) * h2 +
          (w : ℂ) ^ (2 * m + 1) * C₀ * seriesP β m (w : ℂ) (φ 0) z * φ 0 *
            circle_self_mul_star w
      have hp_cont : ContinuousAt (seriesP β m (w : ℂ) (φ 0)) 0 :=
        (differentiableOn_seriesP (β := β) m (by rw [Circle.norm_coe])
          ha0_ball).continuousOn.continuousAt (isOpen_ball.mem_nhds h0_ball)
      have hev_eq : (fun z : ℂ ↦ (w : ℂ) * star (φ ((w : ℂ) * star z))) =ᶠ[𝓝 (0 : ℂ)] φ := by
        filter_upwards
          [hp_cont.eventually_ne (by rw [seriesP_zero]; exact div_ne_zero hm_fact_ne hβm_ne),
            isOpen_ball.mem_nhds h0_ball] with z hpz hz
        exact sub_eq_zero.mp ((mul_eq_zero.mp (hprod_p z hz)).resolve_left hpz)
      have heqOn :=
        (((differentiableOn_const (w : ℂ)).mul
          (differentiableOn_conj_w_conj w hφ.1)).analyticOnNhd
          isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
          (hφ.1.analyticOnNhd isOpen_ball) (convex_ball (0 : ℂ) 1).isPreconnected h0_ball hev_eq
      intro z hz
      have hzw := heqOn hz
      change (w : ℂ) * star (φ ((w : ℂ) * star z)) = φ z at hzw
      calc
        star (φ ((w : ℂ) * star z)) = (star (w : ℂ) * (w : ℂ)) * star (φ ((w : ℂ) * star z)) := by
          rw [circle_star_mul_self, one_mul]
        _ = star (w : ℂ) * ((w : ℂ) * star (φ ((w : ℂ) * star z))) := by ring
        _ = star (w : ℂ) * φ z := by rw [hzw]
    intro α z hα hz
    rw [hψ_sym z hz, hφ_sym z hz]
    have hser : seriesP β m 1 (star (w : ℂ) * φ z) α = seriesP β m (w : ℂ) (φ z) α := by
      rw [← (hasSum_seriesP (β := β) m (by norm_num)
          (by rw [mem_ball_zero_iff, norm_mul, norm_star, Circle.norm_coe, one_mul]
              exact mem_ball_zero_iff.mp (hφ.2 hz)) hα).tsum_eq,
        ← (hasSum_seriesP (β := β) m (by rw [Circle.norm_coe]) (hφ.2 hz) hα).tsum_eq]
      refine tsum_congr fun k ↦ ?_; rw [star_one, one_mul]
    rw [hser, mul_pow]; ring

/-- **Theorem 3** (`∈ Set.range Complex.ofReal` form): Under the hypotheses of
`theorem3_of_symbol_formulas`, $D_{m,\psi,\varphi}$ is Hermitian (`IsSelfAdjoint`) if and only if
$\psi^{(m)}(0) \in \mathbb{R}$, $\varphi'(0) \in \mathbb{R}$, and
$\overline{\varphi(0)} = \bar{w}\varphi(0)$. -/
private theorem theorem3_of_symbol_formulas_mem_range (β : ℕ → ℝ)
    [IsDiscWeight (fun n ↦ β n ^ 2)] (m : ℕ) (w : Circle) (φ ψ : ℂ → ℂ)
    (hφ : IsDiscSelfMap φ) (hψ : DifferentiableOn ℂ ψ (Metric.ball (0 : ℂ) 1))
    (hb : IsBoundedGenWeightedComp β m ψ φ)
    (hsymm : (genWeightedCompOp β m ψ φ hφ.2 hb).IsCSymmetric (genSchwarzConj β w))
    (hform : SymbolFormulasHold β m w φ ψ hφ) :
    IsSelfAdjoint (genWeightedCompOp β m ψ φ hφ.2 hb) ↔
      iteratedDeriv m ψ 0 ∈ Set.range Complex.ofReal ∧
        deriv φ 0 ∈ Set.range Complex.ofReal ∧
        star (φ 0) = star (w : ℂ) * φ 0 := by
  have hiff : ∀ z : ℂ, z.im = 0 ↔ z ∈ Set.range Complex.ofReal := fun z ↦
    ⟨fun h ↦ ⟨z.re, Complex.ext rfl h.symm⟩, fun ⟨r, hr⟩ ↦ by rw [← hr, Complex.ofReal_im]⟩
  rw [theorem3_of_symbol_formulas β m w φ ψ hφ hψ hb hsymm hform, hiff, hiff]

/-- **Theorem 3** (`main.tex:367-461`): A bounded $J_w$-symmetric generalized weighted
composition operator $D_{m,\psi,\varphi}$ on $H^2(\beta)$ with holomorphic $\psi \not\equiv 0$
is Hermitian (`IsSelfAdjoint`) if and only if $\mathrm{Im}(\psi^{(m)}(0)) = 0$,
$\mathrm{Im}(\varphi'(0)) = 0$, and $\overline{\varphi(0)} = \bar{w}\varphi(0)$. -/
theorem theorem3_isSelfAdjoint_iff (β : ℕ → ℝ) [IsDiscWeight (fun n ↦ β n ^ 2)]
    (m : ℕ) (w : Circle) (φ ψ : ℂ → ℂ) (hφ : IsDiscSelfMap φ)
    (hψ : DifferentiableOn ℂ ψ (Metric.ball (0 : ℂ) 1))
    (hne : ∃ z ∈ Metric.ball (0 : ℂ) 1, ψ z ≠ 0)
    (hb : IsBoundedGenWeightedComp β m ψ φ)
    (hsymm : (genWeightedCompOp β m ψ φ hφ.2 hb).IsCSymmetric (genSchwarzConj β w)) :
    IsSelfAdjoint (genWeightedCompOp β m ψ φ hφ.2 hb) ↔
      (iteratedDeriv m ψ 0).im = 0 ∧ (deriv φ 0).im = 0 ∧ star (φ 0) = star (w : ℂ) * φ 0 :=
  theorem3_of_symbol_formulas β m w φ ψ hφ hψ hb hsymm
    (symbolFormulasHold_of_theorem1_forward β m w φ ψ hφ hψ hne hb hsymm)

/-- **Theorem 3** (`∈ Set.range Complex.ofReal` form, `main.tex:367-461`): A bounded
$J_w$-symmetric generalized weighted composition operator $D_{m,\psi,\varphi}$ on $H^2(\beta)$
with holomorphic $\psi \not\equiv 0$ is Hermitian (`IsSelfAdjoint`) if and only if
$\psi^{(m)}(0) \in \mathbb{R}$, $\varphi'(0) \in \mathbb{R}$, and
$\overline{\varphi(0)} = \bar{w}\varphi(0)$. -/
theorem theorem3_isSelfAdjoint_iff_mem_range (β : ℕ → ℝ) [IsDiscWeight (fun n ↦ β n ^ 2)]
    (m : ℕ) (w : Circle) (φ ψ : ℂ → ℂ) (hφ : IsDiscSelfMap φ)
    (hψ : DifferentiableOn ℂ ψ (Metric.ball (0 : ℂ) 1))
    (hne : ∃ z ∈ Metric.ball (0 : ℂ) 1, ψ z ≠ 0)
    (hb : IsBoundedGenWeightedComp β m ψ φ)
    (hsymm : (genWeightedCompOp β m ψ φ hφ.2 hb).IsCSymmetric (genSchwarzConj β w)) :
    IsSelfAdjoint (genWeightedCompOp β m ψ φ hφ.2 hb) ↔
      iteratedDeriv m ψ 0 ∈ Set.range Complex.ofReal ∧
        deriv φ 0 ∈ Set.range Complex.ofReal ∧
        star (φ 0) = star (w : ℂ) * φ 0 :=
  theorem3_of_symbol_formulas_mem_range β m w φ ψ hφ hψ hb hsymm
    (symbolFormulasHold_of_theorem1_forward β m w φ ψ hφ hψ hne hb hsymm)

end Theorem3

/-! ### Theorem 4: Normality When $\varphi(0) = 0$ -/

section Theorem4

/-- **Theorem 4** (`main.tex:465-487`): If $\varphi(0) = 0$ and the symbol formulas `(equ1)` and
`(equ2)` hold, then $D_{m,\psi,\varphi}$ acts diagonally on the orthonormal basis
`WeightedHardySpace.hilbertBasis (fun n ↦ β n ^ 2)` and is therefore normal (`IsStarNormal`). -/
private theorem theorem4_of_symbol_formulas (β : ℕ → ℝ)
    [IsDiscWeight (fun n ↦ β n ^ 2)] (m : ℕ) (w : Circle) (φ ψ : ℂ → ℂ)
    (hφ : IsDiscSelfMap φ) (hφ0 : φ 0 = 0)
    (hb : IsBoundedGenWeightedComp β m ψ φ)
    (hform : SymbolFormulasHold β m w φ ψ hφ) :
    IsStarNormal (genWeightedCompOp β m ψ φ hφ.2 hb) := by
  rcases hform with ⟨hequ1, hequ2, _⟩
  have hβm_ne : ((β m ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (IsDiscWeight.ne_zero (β := fun n ↦ β n ^ 2) m)
  have hβm1_ne : ((β (m + 1) ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (IsDiscWeight.ne_zero (β := fun n ↦ β n ^ 2) (m + 1))
  have hm_fact_ne : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hm1_fact_ne : ((m + 1).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1))
  have hwm1_ne : (star (w : ℂ)) ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) (circle_star_ne_zero w)
  have hφ_lin : ∀ z ∈ Metric.ball (0 : ℂ) 1, φ z = deriv φ 0 * z := by
    intro z hz
    have h1 := hequ1 z hz
    rw [hφ0, seriesP_a0_zero, seriesQ_a0_zero] at h1
    have hcoeff : ((m + 1 : ℂ) * (star (w : ℂ)) ^ (m + 1) * ((β m ^ 2 : ℝ) : ℂ) *
        ((m.factorial : ℂ) / ((β m ^ 2 : ℝ) : ℂ))) =
        ((m + 1).factorial : ℂ) * (star (w : ℂ)) ^ (m + 1) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]; field_simp [hβm_ne]
    have hrhs : (0 : ℂ) * ((m + 1 : ℂ) * (star (w : ℂ)) ^ (m + 1) * ((β m ^ 2 : ℝ) : ℂ) *
        ((m.factorial : ℂ) / ((β m ^ 2 : ℝ) : ℂ))) +
        ((β (m + 1) ^ 2 : ℝ) : ℂ) * deriv φ 0 *
          (((m + 1).factorial : ℂ) / ((β (m + 1) ^ 2 : ℝ) : ℂ) * (star (w : ℂ)) ^ (m + 1) * z) =
        (((m + 1).factorial : ℂ) * (star (w : ℂ)) ^ (m + 1)) * (deriv φ 0 * z) := by
      field_simp [hβm1_ne]; ring
    rw [hrhs, hcoeff] at h1
    exact mul_left_cancel₀ (mul_ne_zero hm1_fact_ne hwm1_ne) h1
  have hψ_mon : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ψ z = (iteratedDeriv m ψ 0 / (m.factorial : ℂ)) * z ^ m := by
    intro z hz
    have h2 := hequ2 z hz
    rw [derivReproducingKernel_apply_eq_seriesP β m _ hz,
      show star ((w : ℂ) * star (φ 0)) = 0 by simp [hφ0], seriesP_a0_zero] at h2
    rw [h2]; field_simp [hβm_ne, hm_fact_ne]
  let T := genWeightedCompOp β m ψ φ hφ.2 hb
  let b := WeightedHardySpace.hilbertBasis (fun n ↦ β n ^ 2)
  let eig : ℕ → ℂ := fun j ↦
    iteratedDeriv m ψ 0 * (j.descFactorial m : ℂ) * (deriv φ 0) ^ (j - m) / (m.factorial : ℂ)
  have hTb : ∀ j : ℕ, T (b j) = eig j • b j := by
    intro j
    refine WeightedHardySpace.ext fun z hz ↦ ?_
    rw [genWeightedCompOp_apply_of_mem β m ψ φ hφ.2 hb (b j) hz, WeightedHardySpace.smul_apply,
      WeightedHardySpace.hilbertBasis_apply (fun n ↦ β n ^ 2) j]
    have hfun : DFunLike.coe (((Real.sqrt (β j ^ 2))⁻¹ : ℂ) •
        WeightedHardySpace.monomial (fun n ↦ β n ^ 2) j) =
        ((Real.sqrt (β j ^ 2))⁻¹ : ℂ) •
          DFunLike.coe (WeightedHardySpace.monomial (fun n ↦ β n ^ 2) j) :=
      funext fun ζ ↦ WeightedHardySpace.smul_apply _ _ ζ
    rw [hfun, iteratedDeriv_const_smul_field]
    change ψ z * (((Real.sqrt (β j ^ 2))⁻¹ : ℂ) *
        iteratedDeriv m
          (DFunLike.coe (WeightedHardySpace.monomial (fun n ↦ β n ^ 2) j)) (φ z)) =
      eig j * (((Real.sqrt (β j ^ 2))⁻¹ : ℂ) *
        DFunLike.coe (WeightedHardySpace.monomial (fun n ↦ β n ^ 2) j) z)
    rw [WeightedHardySpace.iteratedDeriv_monomial_of_mem (fun n ↦ β n ^ 2) m j (hφ.2 hz),
      WeightedHardySpace.monomial_apply_of_mem (fun n ↦ β n ^ 2) j hz]
    by_cases hmj : m ≤ j
    · rw [hψ_mon z hz, hφ_lin z hz, mul_pow]; dsimp only [eig]
      have hzpow : z ^ j = z ^ m * z ^ (j - m) := by rw [← pow_add, Nat.add_sub_of_le hmj]
      rw [hzpow]; ring
    · dsimp only [eig]; rw [Nat.descFactorial_of_lt (not_le.mp hmj), Nat.cast_zero]; ring
  have hTadj_b : ∀ j : ℕ, T.adjoint (b j) = star (eig j) • b j := by
    intro j
    refine b.repr.injective (Subtype.ext (funext fun k ↦ ?_))
    rw [b.repr_apply_apply, b.repr_apply_apply, ContinuousLinearMap.adjoint_inner_right,
      hTb k, inner_smul_left, inner_smul_right, orthonormal_iff_ite.mp b.orthonormal k j]
    split_ifs with hkj
    · subst hkj; simp
    · simp
  rw [isStarNormal_iff, ContinuousLinearMap.star_eq_adjoint, Commute, SemiconjBy]
  refine ContinuousLinearMap.ext fun x ↦ ?_
  have hsum1 : HasSum (fun j : ℕ ↦ b.repr x j • (T.adjoint * T) (b j)) ((T.adjoint * T) x) :=
    ((b.hasSum_repr x).map (T.adjoint * T) (T.adjoint * T).continuous).congr_fun fun j ↦
      (map_smul (T.adjoint * T) (b.repr x j) (b j)).symm
  have hsum2 : HasSum (fun j : ℕ ↦ b.repr x j • (T * T.adjoint) (b j)) ((T * T.adjoint) x) :=
    ((b.hasSum_repr x).map (T * T.adjoint) (T * T.adjoint).continuous).congr_fun fun j ↦
      (map_smul (T * T.adjoint) (b.repr x j) (b j)).symm
  have hterm : (fun j : ℕ ↦ b.repr x j • (T.adjoint * T) (b j)) =
      fun j : ℕ ↦ b.repr x j • (T * T.adjoint) (b j) := by
    funext j
    change b.repr x j • T.adjoint (T (b j)) = b.repr x j • T (T.adjoint (b j))
    rw [hTb j, hTadj_b j, map_smul, map_smul, hTadj_b j, hTb j,
      smul_smul, smul_smul, smul_smul, smul_smul, mul_right_comm]
  rw [hterm] at hsum1
  exact hsum1.unique hsum2

/-- **Theorem 4** (`main.tex:465-487`): If $\varphi(0) = 0$ and $\psi \not\equiv 0$ is
holomorphic, then every bounded $J_w$-symmetric generalized weighted composition operator
$D_{m,\psi,\varphi}$ on $H^2(\beta)$ is normal (`IsStarNormal`). -/
theorem theorem4_isStarNormal_of_map_zero (β : ℕ → ℝ) [IsDiscWeight (fun n ↦ β n ^ 2)]
    (m : ℕ) (w : Circle) (φ ψ : ℂ → ℂ) (hφ : IsDiscSelfMap φ)
    (hψ : DifferentiableOn ℂ ψ (Metric.ball (0 : ℂ) 1))
    (hne : ∃ z ∈ Metric.ball (0 : ℂ) 1, ψ z ≠ 0)
    (hb : IsBoundedGenWeightedComp β m ψ φ)
    (hsymm : (genWeightedCompOp β m ψ φ hφ.2 hb).IsCSymmetric (genSchwarzConj β w))
    (hφ0 : φ 0 = 0) :
    IsStarNormal (genWeightedCompOp β m ψ φ hφ.2 hb) :=
  theorem4_of_symbol_formulas β m w φ ψ hφ hφ0 hb
    (symbolFormulasHold_of_theorem1_forward β m w φ ψ hφ hψ hne hb hsymm)

end Theorem4

/-! ### Theorem 5: Normality When $\varphi'(0) = 0$ -/

section Theorem5

/-- **Theorem 5** (`main.tex:491-535`): If $\varphi'(0) = 0$ and the symbol formulas `(equ1)` and
`(equ2)` hold with $\psi^{(m)}(0) \ne 0$, then a bounded $J_w$-symmetric generalized weighted
composition operator $D_{m,\psi,\varphi}$ on $H^2(\beta)$ is normal (`IsStarNormal`) if and only
if $\overline{\varphi(0)} = \bar{w}\varphi(0)$. -/
private theorem theorem5_of_symbol_formulas (β : ℕ → ℝ)
    [IsDiscWeight (fun n ↦ β n ^ 2)] (m : ℕ) (w : Circle) (φ ψ : ℂ → ℂ)
    (hφ : IsDiscSelfMap φ) (hφ'0 : deriv φ 0 = 0)
    (hb : IsBoundedGenWeightedComp β m ψ φ)
    (hform : SymbolFormulasHold β m w φ ψ hφ) :
    IsStarNormal (genWeightedCompOp β m ψ φ hφ.2 hb) ↔ star (φ 0) = star (w : ℂ) * φ 0 := by
  rcases hform with ⟨hequ1, hequ2, ha2_ne⟩
  have hβm_ne : ((β m ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (IsDiscWeight.ne_zero (β := fun n ↦ β n ^ 2) m)
  have hm_fact_ne : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hm1_fact_ne : ((m + 1).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1))
  have hβm1_ne : ((β (m + 1) ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (IsDiscWeight.ne_zero (β := fun n ↦ β n ^ 2) (m + 1))
  have hm1_ne : (m + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  have hwm1_ne : (star (w : ℂ)) ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) (circle_star_ne_zero w)
  have ha0_ball : φ 0 ∈ Metric.ball (0 : ℂ) 1 := hφ.2 (mem_ball_self zero_lt_one)
  have hwa0_ball : (w : ℂ) * star (φ 0) ∈ Metric.ball (0 : ℂ) 1 :=
    circle_mul_star_mem_ball w ha0_ball
  have hφ_const : ∀ z ∈ Metric.ball (0 : ℂ) 1, φ z = φ 0 := by
    have hprod : ∀ z ∈ Metric.ball (0 : ℂ) 1,
        seriesP β m (w : ℂ) (φ 0) z * (φ z - φ 0) = 0 := by
      intro z hz
      have h1 := hequ1 z hz
      rw [hφ'0, mul_zero, zero_mul, add_zero] at h1
      refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hm1_ne hwm1_ne) hβm_ne) ?_
      calc
        ((m + 1 : ℂ) * (star (w : ℂ)) ^ (m + 1) * ((β m ^ 2 : ℝ) : ℂ)) *
            (seriesP β m (w : ℂ) (φ 0) z * (φ z - φ 0))
            = ((m + 1 : ℂ) * (star (w : ℂ)) ^ (m + 1) * ((β m ^ 2 : ℝ) : ℂ) *
                seriesP β m (w : ℂ) (φ 0) z) * φ z -
              φ 0 * ((m + 1 : ℂ) * (star (w : ℂ)) ^ (m + 1) * ((β m ^ 2 : ℝ) : ℂ) *
                seriesP β m (w : ℂ) (φ 0) z) := by ring
        _ = ((m + 1 : ℂ) * (star (w : ℂ)) ^ (m + 1) * ((β m ^ 2 : ℝ) : ℂ)) * 0 := by
              rw [sub_eq_zero.mpr h1, mul_zero]
    have hp_cont : ContinuousAt (seriesP β m (w : ℂ) (φ 0)) 0 :=
      (differentiableOn_seriesP (β := β) m (by rw [Circle.norm_coe])
        ha0_ball).continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
    have hev_eq : φ =ᶠ[𝓝 (0 : ℂ)] fun _ ↦ φ 0 := by
      filter_upwards
        [hp_cont.eventually_ne (by rw [seriesP_zero]; exact div_ne_zero hm_fact_ne hβm_ne),
          isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)] with z hpz hz
      exact sub_eq_zero.mp ((mul_eq_zero.mp (hprod z hz)).resolve_left hpz)
    exact (hφ.1.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
      ((differentiableOn_const (φ 0)).analyticOnNhd isOpen_ball)
      (convex_ball (0 : ℂ) 1).isPreconnected (mem_ball_self zero_lt_one) hev_eq
  let T := genWeightedCompOp β m ψ φ hφ.2 hb
  have hTadj_dk : ∀ (α : ℂ) (hα : α ∈ Metric.ball (0 : ℂ) 1),
      T.adjoint (WeightedHardySpace.derivReproducingKernel (fun n ↦ β n ^ 2) m hα) =
        star (iteratedDeriv m ψ α) •
          WeightedHardySpace.derivReproducingKernel (fun n ↦ β n ^ 2) m ha0_ball := by
    intro α hα
    refine ext_inner_right ℂ fun f ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left,
      WeightedHardySpace.inner_derivReproducingKernel_left, inner_smul_left, starRingEnd_apply,
      star_star, WeightedHardySpace.inner_derivReproducingKernel_left]
    have hev : (⇑(T f)) =ᶠ[𝓝 α] fun z : ℂ ↦ iteratedDeriv m (⇑f) (φ 0) * ψ z := by
      filter_upwards [isOpen_ball.mem_nhds hα] with z hz
      change DFunLike.coe (T f) z = iteratedDeriv m (DFunLike.coe f) (φ 0) * ψ z
      rw [genWeightedCompOp_apply_of_mem β m ψ φ hφ.2 hb f hz, hφ_const z hz, mul_comm]
    rw [hev.iteratedDeriv_eq m, iteratedDeriv_const_mul_field, mul_comm]
  let c : ℂ := ((β m ^ 2 : ℝ) : ℂ) * iteratedDeriv m ψ 0 / ((m.factorial : ℂ) ^ 2)
  have hc_ne : c ≠ 0 := div_ne_zero (mul_ne_zero hβm_ne ha2_ne) (pow_ne_zero 2 hm_fact_ne)
  let M : ℂ := iteratedDeriv m
    (DFunLike.coe (WeightedHardySpace.derivReproducingKernel (fun n ↦ β n ^ 2) m ha0_ball))
    (φ 0)
  have hM_eq : M = ∑' k : ℕ, (((m + k).factorial : ℂ) ^ 2 /
      ((k.factorial : ℂ) ^ 2 * ((β (m + k) ^ 2 : ℝ) : ℂ))) * (star (φ 0) * φ 0) ^ k :=
    iteratedDeriv_derivReproducingKernel_apply β m ha0_ball ha0_ball
  have hM_wa0 : iteratedDeriv m
      (DFunLike.coe (WeightedHardySpace.derivReproducingKernel (fun n ↦ β n ^ 2) m hwa0_ball))
      ((w : ℂ) * star (φ 0)) = M := by
    rw [iteratedDeriv_derivReproducingKernel_apply β m hwa0_ball hwa0_ball, hM_eq]
    refine tsum_congr fun k ↦ ?_; congr 2
    calc
      star ((w : ℂ) * star (φ 0)) * ((w : ℂ) * star (φ 0))
          = (star (w : ℂ) * (w : ℂ)) * (star (φ 0) * φ 0) := by rw [star_mul, star_star]; ring
      _ = star (φ 0) * φ 0 := by rw [circle_star_mul_self, one_mul]
  have hM_ne : M ≠ 0 := by
    let termR : ℕ → ℝ := fun k ↦
      ((m + k).factorial : ℝ) ^ 2 / ((k.factorial : ℝ) ^ 2 * β (m + k) ^ 2) * (‖φ 0‖ ^ 2) ^ k
    have hcast : ∀ k : ℕ, (((m + k).factorial : ℂ) ^ 2 /
        ((k.factorial : ℂ) ^ 2 * ((β (m + k) ^ 2 : ℝ) : ℂ))) * (star (φ 0) * φ 0) ^ k =
        (termR k : ℂ) := fun k ↦ by
      rw [show star (φ 0) * φ 0 = ((‖φ 0‖ ^ 2 : ℝ) : ℂ) by
        rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]]
      dsimp only [termR]; push_cast; rfl
    have hsumC : Summable fun k : ℕ ↦ (termR k : ℂ) := by
      have hs := (WeightedHardySpace.hasSum_iteratedDeriv
        (WeightedHardySpace.derivReproducingKernel (fun n ↦ β n ^ 2) m ha0_ball)
        m ha0_ball).summable
      refine ((summable_nat_add_iff m).mpr hs).congr fun k ↦ ?_
      rw [Nat.add_comm k m, Nat.add_sub_cancel_left,
        WeightedHardySpace.coeff_derivReproducingKernel,
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h (Nat.le_add_right m k))),
        Nat.add_sub_cancel_left]
      simp only [Complex.ofReal_natCast, descFactorial_cast_eq_div, starRingEnd_apply]
      rw [← hcast k, mul_pow]
      ring
    have hsumR : Summable termR := Complex.summable_ofReal.mp hsumC
    have h0_pos : 0 < termR 0 := by
      dsimp only [termR]
      rw [add_zero, Nat.factorial_zero, Nat.cast_one, one_pow, one_mul, pow_zero, mul_one]
      exact div_pos (sq_pos_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos m)))
        (IsDiscWeight.pos (β := fun n ↦ β n ^ 2) m)
    intro hM0
    have hle : termR 0 ≤ M.re := by
      rw [hM_eq]; simp_rw [hcast]; rw [← Complex.ofReal_tsum, Complex.ofReal_re]
      exact hsumR.le_tsum 0 fun k _ ↦ by dsimp only [termR]; positivity
    rw [hM0, Complex.zero_re] at hle; linarith
  have hM_star : star M = M := by
    have hstar_ofReal : ∀ r : ℝ, star (r : ℂ) = (r : ℂ) := Complex.conj_ofReal
    have hstar_nat : ∀ n : ℕ, star (n : ℂ) = (n : ℂ) := Complex.conj_natCast
    rw [hM_eq, Complex.star_def, Complex.conj_tsum]
    refine tsum_congr fun k ↦ ?_
    simp only [← Complex.star_def, star_mul, star_div₀, star_pow, star_star,
      hstar_nat, hstar_ofReal]
    ring
  rw [isStarNormal_iff, ContinuousLinearMap.star_eq_adjoint, Commute, SemiconjBy,
    op_eq_iff_reproducingKernel]
  have hker_eval : ∀ (α z : ℂ) (hα : α ∈ Metric.ball (0 : ℂ) 1) (hz : z ∈ Metric.ball (0 : ℂ) 1),
      DFunLike.coe
          ((T.adjoint * T) (WeightedHardySpace.reproducingKernel (fun n ↦ β n ^ 2) hα)) z =
        DFunLike.coe
          ((T * T.adjoint) (WeightedHardySpace.reproducingKernel (fun n ↦ β n ^ 2) hα)) z ↔
      (star α) ^ m * seriesP β m 1 (φ 0) (star α) *
          (z ^ m * seriesP β m 1 (star (φ 0)) z) =
        (star α) ^ m * seriesP β m 1 ((w : ℂ) * star (φ 0)) (star α) *
          (z ^ m * seriesP β m 1 (star ((w : ℂ) * star (φ 0))) z) := by
    intro α z hα hz
    have hTK_eq : T (WeightedHardySpace.reproducingKernel (fun n ↦ β n ^ 2) hα) =
        (c * iteratedDeriv m
          (DFunLike.coe (WeightedHardySpace.reproducingKernel (fun n ↦ β n ^ 2) hα)) (φ 0)) •
          WeightedHardySpace.derivReproducingKernel (fun n ↦ β n ^ 2) m hwa0_ball := by
      refine WeightedHardySpace.ext fun ζ hζ ↦ ?_
      rw [genWeightedCompOp_apply_of_mem β m ψ φ hφ.2 hb _ hζ, hφ_const ζ hζ, hequ2 ζ hζ,
        WeightedHardySpace.smul_apply]
      dsimp only [c]; ring
    have hψ_deriv_wa0 : iteratedDeriv m ψ ((w : ℂ) * star (φ 0)) = c * M := by
      have hev : ψ =ᶠ[𝓝 ((w : ℂ) * star (φ 0))] fun ζ : ℂ ↦
          c * DFunLike.coe
            (WeightedHardySpace.derivReproducingKernel (fun n ↦ β n ^ 2) m hwa0_ball) ζ :=
        Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hwa0_ball) hequ2
      rw [hev.iteratedDeriv_eq m, iteratedDeriv_const_mul_field, hM_wa0]
    have hLHS :
        DFunLike.coe
            ((T.adjoint * T) (WeightedHardySpace.reproducingKernel (fun n ↦ β n ^ 2) hα)) z =
          (c * star c * M) *
            ((star α) ^ m * seriesP β m 1 (φ 0) (star α) *
              (z ^ m * seriesP β m 1 (star (φ 0)) z)) := by
      change DFunLike.coe
        (T.adjoint (T (WeightedHardySpace.reproducingKernel (fun n ↦ β n ^ 2) hα))) z = _
      rw [hTK_eq, map_smul, hTadj_dk _ hwa0_ball, hψ_deriv_wa0, star_mul, hM_star]
      change DFunLike.coe ((c * iteratedDeriv m
          (DFunLike.coe (WeightedHardySpace.reproducingKernel (fun n ↦ β n ^ 2) hα)) (φ 0)) •
          ((M * star c) •
            WeightedHardySpace.derivReproducingKernel (fun n ↦ β n ^ 2) m ha0_ball)) z = _
      rw [WeightedHardySpace.smul_apply, WeightedHardySpace.smul_apply,
        iteratedDeriv_reproducingKernel_apply β m hα ha0_ball,
        derivReproducingKernel_apply_eq_seriesP β m ha0_ball hz]
      ring
    have hmid :
        iteratedDeriv m
            (DFunLike.coe (WeightedHardySpace.derivReproducingKernel
              (fun n ↦ β n ^ 2) m (hφ.2 hα))) (φ 0) = M := by
      rw [iteratedDeriv_derivReproducingKernel_apply β m (hφ.2 hα) ha0_ball, hφ_const α hα,
        ← hM_eq]
    have hRHS :
        DFunLike.coe
            ((T * T.adjoint) (WeightedHardySpace.reproducingKernel (fun n ↦ β n ^ 2) hα)) z =
          (c * star c * M) *
            ((star α) ^ m * seriesP β m 1 ((w : ℂ) * star (φ 0)) (star α) *
              (z ^ m * seriesP β m 1 (star ((w : ℂ) * star (φ 0))) z)) := by
      change DFunLike.coe
        (T (T.adjoint (WeightedHardySpace.reproducingKernel (fun n ↦ β n ^ 2) hα))) z = _
      rw [lemma1_adjoint_reproducingKernel β m ψ φ hφ.2 hb hα, map_smul]
      rw [WeightedHardySpace.smul_apply, genWeightedCompOp_apply_of_mem β m ψ φ hφ.2 hb _ hz,
        hφ_const z hz, hmid, hequ2 α hα, hequ2 z hz,
        derivReproducingKernel_apply_eq_seriesP β m hwa0_ball hα,
        derivReproducingKernel_apply_eq_seriesP β m hwa0_ball hz,
        star_mul, star_mul, star_pow, star_seriesP_one m (star_mem_ball hwa0_ball) hα, star_star]
      dsimp only [c]
      ring
    rw [hLHS, hRHS]
    exact mul_right_inj' (mul_ne_zero (mul_ne_zero hc_ne (star_ne_zero.mpr hc_ne)) hM_ne)
  constructor
  · intro hnorm
    have hseries_eq : ∀ z ∈ Metric.ball (0 : ℂ) 1,
        seriesP β m 1 (star (φ 0)) z = seriesP β m 1 (star ((w : ℂ) * star (φ 0))) z := by
      intro z hz
      by_cases hz0 : z = 0
      · subst hz0; rw [seriesP_zero, seriesP_zero]
      · have hα_ne : ∀ α ∈ Metric.ball (0 : ℂ) 1 \ ({0} : Set ℂ),
            seriesP β m 1 (φ 0) (star α) * seriesP β m 1 (star (φ 0)) z =
              seriesP β m 1 ((w : ℂ) * star (φ 0)) (star α) *
                seriesP β m 1 (star ((w : ℂ) * star (φ 0))) z := by
          intro α ⟨hα, hα0⟩
          have h1 := (hker_eval α z hα hz).mp
            (congr_arg (fun f : WeightedHardySpace (fun n ↦ β n ^ 2) ↦ DFunLike.coe f z)
              (hnorm α hα))
          refine mul_left_cancel₀
            (mul_ne_zero (pow_ne_zero m (star_ne_zero.mpr hα0)) (pow_ne_zero m hz0)) ?_
          linear_combination h1
        have hd1 : ContinuousAt (seriesP β m (1 : ℂ) (φ 0)) (star (0 : ℂ)) := by
          rw [star_zero]
          exact (differentiableOn_seriesP (β := β) m (by norm_num)
            ha0_ball).continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
        have hd2 : ContinuousAt (seriesP β m (1 : ℂ) ((w : ℂ) * star (φ 0))) (star (0 : ℂ)) := by
          rw [star_zero]
          exact (differentiableOn_seriesP (β := β) m (by norm_num)
            hwa0_ball).continuousOn.continuousAt
            (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
        have hc1 : ContinuousAt (fun α : ℂ ↦
            seriesP β m (1 : ℂ) (φ 0) (star α) * seriesP β m (1 : ℂ) (star (φ 0)) z) 0 :=
          (hd1.comp continuous_star.continuousAt).mul continuousAt_const
        have hc2 : ContinuousAt (fun α : ℂ ↦
            seriesP β m (1 : ℂ) ((w : ℂ) * star (φ 0)) (star α) *
              seriesP β m (1 : ℂ) (star ((w : ℂ) * star (φ 0))) z) 0 :=
          (hd2.comp continuous_star.continuousAt).mul continuousAt_const
        have hnhds : Metric.ball (0 : ℂ) 1 \ ({0} : Set ℂ) ∈ 𝓝[≠] (0 : ℂ) := by
          rw [Set.sdiff_eq, Set.inter_comm]
          exact inter_mem_nhdsWithin ({0}ᶜ) (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
        have h0 := tendsto_nhds_unique (hc1.tendsto.mono_left nhdsWithin_le_nhds)
          ((hc2.tendsto.mono_left nhdsWithin_le_nhds).congr'
            (Filter.eventuallyEq_of_mem hnhds fun α hα ↦ (hα_ne α hα).symm))
        rw [star_zero, seriesP_zero, seriesP_zero] at h0
        exact mul_left_cancel₀ (div_ne_zero hm_fact_ne hβm_ne) h0
    have hev : seriesP β m 1 (star (φ 0)) =ᶠ[𝓝 (0 : ℂ)]
        seriesP β m 1 (star ((w : ℂ) * star (φ 0))) :=
      Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)) hseries_eq
    have hd := hev.iteratedDeriv_eq 1
    rw [iteratedDeriv_seriesP_zero (β := β) m 1 (by norm_num) (star_mem_ball ha0_ball),
      iteratedDeriv_seriesP_zero (β := β) m 1 (by norm_num) (star_mem_ball hwa0_ball)] at hd
    simp only [star_one, one_mul, pow_one] at hd
    have hres := mul_left_cancel₀ (div_ne_zero hm1_fact_ne hβm1_ne) hd
    rw [star_mul, star_star, mul_comm] at hres
    exact hres
  · intro ha0_eq α hα
    refine WeightedHardySpace.ext fun z hz ↦ ?_
    change DFunLike.coe
        ((T.adjoint * T) (WeightedHardySpace.reproducingKernel (fun n ↦ β n ^ 2) hα)) z =
      DFunLike.coe
        ((T * T.adjoint) (WeightedHardySpace.reproducingKernel (fun n ↦ β n ^ 2) hα)) z
    rw [hker_eval α z hα hz,
      show (w : ℂ) * star (φ 0) = φ 0 by rw [ha0_eq, ← mul_assoc, circle_self_mul_star, one_mul]]

/-- **Theorem 5** (`main.tex:491-535`): If $\varphi'(0) = 0$ and $\psi \not\equiv 0$ is
holomorphic, then a bounded $J_w$-symmetric generalized weighted composition operator
$D_{m,\psi,\varphi}$ on $H^2(\beta)$ is normal (`IsStarNormal`) if and only if
$\overline{\varphi(0)} = \bar{w}\varphi(0)$. -/
theorem theorem5_isStarNormal_iff_of_deriv_zero (β : ℕ → ℝ) [IsDiscWeight (fun n ↦ β n ^ 2)]
    (m : ℕ) (w : Circle) (φ ψ : ℂ → ℂ) (hφ : IsDiscSelfMap φ)
    (hψ : DifferentiableOn ℂ ψ (Metric.ball (0 : ℂ) 1))
    (hne : ∃ z ∈ Metric.ball (0 : ℂ) 1, ψ z ≠ 0)
    (hb : IsBoundedGenWeightedComp β m ψ φ)
    (hsymm : (genWeightedCompOp β m ψ φ hφ.2 hb).IsCSymmetric (genSchwarzConj β w))
    (hφ'0 : deriv φ 0 = 0) :
    IsStarNormal (genWeightedCompOp β m ψ φ hφ.2 hb) ↔ star (φ 0) = star (w : ℂ) * φ 0 :=
  theorem5_of_symbol_formulas β m w φ ψ hφ hφ'0 hb
    (symbolFormulasHold_of_theorem1_forward β m w φ ψ hφ hψ hne hb hsymm)

end Theorem5

/-! ### Non-Vacuity Witness -/

section NonVacuity

private lemma nonvacuity_witness_of_const_one (β : ℕ → ℝ)
    [IsDiscWeight (fun n ↦ β n ^ 2)] (hβ1 : ∀ n : ℕ, β n = 1) :
    ∃ (m : ℕ) (w : Circle) (φ ψ : ℂ → ℂ) (hφ : IsDiscSelfMap φ)
      (hb : IsBoundedGenWeightedComp β m ψ φ),
      DifferentiableOn ℂ ψ (Metric.ball (0 : ℂ) 1) ∧
      (∃ z ∈ Metric.ball (0 : ℂ) 1, ψ z ≠ 0) ∧
      (genWeightedCompOp β m ψ φ hφ.2 hb).IsCSymmetric (genSchwarzConj β w) ∧
      φ 0 = 0 ∧ deriv φ 0 = 0 ∧
      IsSelfAdjoint (genWeightedCompOp β m ψ φ hφ.2 hb) ∧
      IsStarNormal (genWeightedCompOp β m ψ φ hφ.2 hb) := by
  let φ : ℂ → ℂ := fun _ ↦ (0 : ℂ)
  let ψ : ℂ → ℂ := fun _ ↦ (1 : ℂ)
  have hφ : IsDiscSelfMap φ :=
    ⟨differentiableOn_const 0, fun _ _ ↦ mem_ball_self zero_lt_one⟩
  have hψ : DifferentiableOn ℂ ψ (Metric.ball (0 : ℂ) 1) := differentiableOn_const 1
  have hne : ∃ z ∈ Metric.ball (0 : ℂ) 1, ψ z ≠ 0 :=
    ⟨0, mem_ball_self zero_lt_one, one_ne_zero⟩
  have hb : IsBoundedGenWeightedComp β 0 ψ φ := by
    rw [isBoundedGenWeightedComp_iff]
    intro f
    refine ⟨f 0 • WeightedHardySpace.monomial (fun n ↦ β n ^ 2) 0, fun z hz ↦ ?_⟩
    rw [WeightedHardySpace.smul_apply,
      WeightedHardySpace.monomial_apply_of_mem (fun n ↦ β n ^ 2) 0 hz,
      pow_zero, mul_one, iteratedDeriv_zero]
    dsimp only [ψ, φ]; rw [one_mul]
  let T := genWeightedCompOp β 0 ψ φ hφ.2 hb
  have hT_eq : ∀ f : WeightedHardySpace (fun n ↦ β n ^ 2),
      T f = f 0 • WeightedHardySpace.monomial (fun n ↦ β n ^ 2) 0 := by
    intro f
    refine WeightedHardySpace.ext fun z hz ↦ ?_
    rw [genWeightedCompOp_apply_of_mem β 0 ψ φ hφ.2 hb f hz, WeightedHardySpace.smul_apply,
      WeightedHardySpace.monomial_apply_of_mem (fun n ↦ β n ^ 2) 0 hz,
      pow_zero, mul_one, iteratedDeriv_zero]
    dsimp only [ψ, φ]; rw [one_mul]
  have hmono_inner : ∀ h : WeightedHardySpace (fun n ↦ β n ^ 2),
      ⟪WeightedHardySpace.monomial (fun n ↦ β n ^ 2) 0, h⟫_ℂ = DFunLike.coe h 0 := by
    intro h
    rw [WeightedHardySpace.inner_def]
    refine (tsum_eq_single 0 fun n hn ↦ ?_).trans ?_
    · rw [WeightedHardySpace.coeff_monomial,
        ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hn), map_zero, zero_mul, zero_mul]
    · rw [WeightedHardySpace.coeff_monomial, ite_eq_left_iff.mpr (fun h0 ↦ absurd rfl h0),
        map_one, one_mul, hβ1 0, one_pow, Complex.ofReal_one, mul_one,
        ← WeightedHardySpace.apply_zero h]
  have hT_adj : T.adjoint = T := by
    refine ContinuousLinearMap.ext fun f ↦ ext_inner_right ℂ fun g ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left, hT_eq g, hT_eq f, inner_smul_right,
      inner_smul_left,
      ← inner_conj_symm f (WeightedHardySpace.monomial (fun n ↦ β n ^ 2) 0),
      hmono_inner f, hmono_inner g, mul_comm]
  have hsymm : T.IsCSymmetric (genSchwarzConj β 1) := by
    rw [ContinuousLinearMap.isCSymmetric_iff]
    intro f
    rw [hT_adj, hT_eq f, hT_eq (genSchwarzConj β 1 f)]
    refine WeightedHardySpace.ext fun z hz ↦ ?_
    change DFunLike.coe (f 0 • WeightedHardySpace.monomial (fun n ↦ β n ^ 2) 0) z =
      DFunLike.coe ((genSchwarzConj β 1)
        (DFunLike.coe ((genSchwarzConj β 1) f) 0 •
          WeightedHardySpace.monomial (fun n ↦ β n ^ 2) 0)) z
    simp only [genSchwarzConj_apply, Circle.coe_one, one_mul, star_zero, mul_zero]
    rw [WeightedHardySpace.smul_apply, WeightedHardySpace.smul_apply,
      WeightedHardySpace.monomial_apply_of_mem (fun n ↦ β n ^ 2) 0 hz,
      WeightedHardySpace.monomial_apply_of_mem (fun n ↦ β n ^ 2) 0 (star_mem_ball hz)]
    simp
  refine ⟨0, 1, φ, ψ, hφ, hb, hψ, hne, hsymm, rfl, deriv_const (0 : ℂ) (0 : ℂ), ?_, ?_⟩
  · exact (theorem3_isSelfAdjoint_iff β 0 1 φ ψ hφ hψ hne hb hsymm).mpr
      ⟨by simp [ψ], by simp [φ], by simp [φ]⟩
  · exact theorem4_isStarNormal_of_map_zero β 0 1 φ ψ hφ hψ hne hb hsymm rfl

/-- Non-vacuity witness on $H^2(\mathbb{D})$ ($\beta \equiv 1$, $w = 1$): the rank-one projection
$D_{0, 1, 0} f(z) = f(0)$ (`m = 0`, `ψ = fun _ ↦ 1`, `φ = fun _ ↦ 0`) satisfies `IsPaperWeight`,
`IsDiscWeight`, `IsDiscSelfMap`, `DifferentiableOn`, $\psi \not\equiv 0$,
`IsBoundedGenWeightedComp`, `IsCSymmetric`, `φ 0 = 0`, `deriv φ 0 = 0`, `IsSelfAdjoint`, and
`IsStarNormal`. -/
theorem nonvacuity_witness_hardy_zero_proj :
    let β : ℕ → ℝ := fun _ ↦ (1 : ℝ)
    ∃ (m : ℕ) (w : Circle) (φ ψ : ℂ → ℂ) (hφ : IsDiscSelfMap φ)
      (hb : @IsBoundedGenWeightedComp β isPaperWeight_const_one.isDiscWeight_sq m ψ φ),
      IsPaperWeight β ∧
      IsDiscWeight (fun n ↦ β n ^ 2) ∧
      DifferentiableOn ℂ ψ (Metric.ball (0 : ℂ) 1) ∧
      (∃ z ∈ Metric.ball (0 : ℂ) 1, ψ z ≠ 0) ∧
      @ContinuousLinearMap.IsCSymmetric (WeightedHardySpace (fun n ↦ β n ^ 2))
        (@WeightedHardySpace.instNormedAddCommGroup _ isPaperWeight_const_one.isDiscWeight_sq)
        (@WeightedHardySpace.instInnerProductSpace _ isPaperWeight_const_one.isDiscWeight_sq)
        (@WeightedHardySpace.instCompleteSpace _ isPaperWeight_const_one.isDiscWeight_sq)
        (@genSchwarzConj β isPaperWeight_const_one.isDiscWeight_sq w)
        (@genWeightedCompOp β isPaperWeight_const_one.isDiscWeight_sq m ψ φ hφ.2 hb) ∧
      φ 0 = 0 ∧ deriv φ 0 = 0 ∧
      @IsSelfAdjoint _
        (@ContinuousLinearMap.instStarId ℂ (WeightedHardySpace (fun n ↦ β n ^ 2)) _
          (@WeightedHardySpace.instNormedAddCommGroup _
            isPaperWeight_const_one.isDiscWeight_sq)
          (@WeightedHardySpace.instInnerProductSpace _
            isPaperWeight_const_one.isDiscWeight_sq)
          (@WeightedHardySpace.instCompleteSpace _
            isPaperWeight_const_one.isDiscWeight_sq))
        (@genWeightedCompOp β isPaperWeight_const_one.isDiscWeight_sq m ψ φ hφ.2 hb) ∧
      @IsStarNormal _
        (@ContinuousLinearMap.instMul ℂ _ (WeightedHardySpace (fun n ↦ β n ^ 2))
          (@WeightedHardySpace.instNormedAddCommGroup _
            isPaperWeight_const_one.isDiscWeight_sq).toUniformSpace.toTopologicalSpace
          (@WeightedHardySpace.instAddCommGroup _
            isPaperWeight_const_one.isDiscWeight_sq).toAddCommMonoid
          (@WeightedHardySpace.instModule _ isPaperWeight_const_one.isDiscWeight_sq))
        (@ContinuousLinearMap.instStarId ℂ (WeightedHardySpace (fun n ↦ β n ^ 2)) _
          (@WeightedHardySpace.instNormedAddCommGroup _
            isPaperWeight_const_one.isDiscWeight_sq)
          (@WeightedHardySpace.instInnerProductSpace _
            isPaperWeight_const_one.isDiscWeight_sq)
          (@WeightedHardySpace.instCompleteSpace _
            isPaperWeight_const_one.isDiscWeight_sq))
        (@genWeightedCompOp β isPaperWeight_const_one.isDiscWeight_sq m ψ φ hφ.2 hb) := by
  intro β
  have : IsDiscWeight (fun n ↦ β n ^ 2) := isPaperWeight_const_one.isDiscWeight_sq
  rcases nonvacuity_witness_of_const_one β (fun _ ↦ rfl) with
    ⟨m, w, φ, ψ, hφ, hb, hψ, hne, hsymm, hφ0, hφ'0, hadj, hnorm⟩
  exact ⟨m, w, φ, ψ, hφ, hb, isPaperWeight_const_one, this,
    hψ, hne, hsymm, hφ0, hφ'0, hadj, hnorm⟩

end NonVacuity

end Papers.arxiv_2204_10489

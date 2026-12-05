/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yun Xu, Shanli Ye, Zhihui Zhou, "A
   Derivative-Hilbert operator Acting on Dirichlet spaces", arXiv:2207.08368,
   https://arxiv.org/abs/2207.08368. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2207_08368.BergmanDefs
public import Papers.arxiv_2207_08368.Defs
public import Papers.arxiv_2207_08368.HomogeneousKernel
public import Papers.arxiv_2207_08368.TestFun
public import Papers.arxiv_2207_08368.WellDefined

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Papers.arxiv_2207_08368.CarlesonMoments

/-!
# Boundedness of the Derivative-Hilbert Operator on Dirichlet Spaces

This module proves Theorem 2.2 and Corollary 2.1 of `arXiv:2207.08368`,
characterizing boundedness of $\mathcal{DH}_\mu : \mathcal{D}_\alpha \to \mathcal{D}_\beta$
($0 < \alpha \le 2$, $2 \le \beta < 4$) via $(2 - (\beta - \alpha)/2)$-Carleson measures and
moment decay $\mu_n = O(n^{-(2 - (\beta - \alpha)/2)})$.

## Main declarations

* `Papers.arxiv_2207_08368.sOpCoeff`, `Papers.arxiv_2207_08368.sOp_tail_bound`,
  `Papers.arxiv_2207_08368.sOp`, `Papers.arxiv_2207_08368.derivHilbertCLM`,
  `Papers.arxiv_2207_08368.derivHilbertCLM_eq_comp`,
  `Papers.arxiv_2207_08368.isBoundedDerivHilbert_of_moment_isBigO`: the auxiliary operator
  $S_\mu$ on $H^2$, its tail $L^2$ estimate, the factorization $\mathcal{DH}_\mu = T_\beta \circ
  S_\mu \circ V_\alpha$, and $(ii) \Rightarrow (iii)$ of Theorem 2.2.
* `Papers.arxiv_2207_08368.isCarlesonMeasure_of_isBoundedDerivHilbert`: implication
  $(iii) \Rightarrow (i)$ of Theorem 2.2, using the uniform test functions `testFun`, norm bound
  `norm_testFun_le`, and Carleson tail lower bound `tail_le_mul_norm_apply_testFun` imported from
  `TestFun.lean`.
* `Papers.arxiv_2207_08368.derivHilbert_bounded_tfae`,
  `Papers.arxiv_2207_08368.isBoundedDerivHilbert_iff_isCarlesonMeasure`,
  `Papers.arxiv_2207_08368.isBoundedDerivHilbert_iff_moment_isBigO`: Theorem 2.2.
* `Papers.arxiv_2207_08368.derivHilbert_bounded_bergman_iff`: Corollary 2.1 ($\alpha = \beta = 2$
  on `Complex.DiskBergmanSpace 2`).

## Source correspondence

In `main.tex` (`arXiv:2207.08368`):
- Section 2 (`main.tex:145-244`): Theorem 2.2, auxiliary operator $S_\mu$,
  factorization $T_\beta \circ S_\mu \circ V_\alpha = \mathcal{DH}_\mu$, and Carleson necessity
  combining the uniform test-function family $g_t$ and tail lower bound from `TestFun.lean`.
- Section 2 (`main.tex:248-251`): Corollary 2.1 on the Bergman space $A^2$.

## References

* Y. Xu, S. Ye, and Z. Zhou, *A Derivative-Hilbert operator Acting on Dirichlet spaces*,
  arXiv:2207.08368.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2207_08368

/-! ### Section 1: The Auxiliary Operator $S_\mu$ on $H^2$ and Factorization -/

/-- The $n$-th Taylor coefficient of the auxiliary operator $S_\mu$ on $H^2$:
$$(S_\mu f)_n = \sum_{k=0}^\infty (n + 1)^{(3 - \beta)/2} (k + 1)^{(\alpha - 1)/2} \mu_{n,k} a_k.$$
-/
def sOpCoeff (μ : Measure ℝ) (α β : ℝ) (a : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑' k : ℕ,
    ((((n : ℝ) + 1) ^ ((3 - β) / 2) * ((k : ℝ) + 1) ^ ((α - 1) / 2) *
      hankelEntry μ n k : ℝ) : ℂ) * a k

/-- Definitional equality for `sOpCoeff`. -/
theorem sOpCoeff_def (μ : Measure ℝ) (α β : ℝ) (a : ℕ → ℂ) (n : ℕ) :
    sOpCoeff μ α β a n =
      ∑' k : ℕ,
        ((((n : ℝ) + 1) ^ ((3 - β) / 2) * ((k : ℝ) + 1) ^ ((α - 1) / 2) *
          hankelEntry μ n k : ℝ) : ℂ) * a k := by rfl

/-- Evaluation formula for `sOpCoeff`. -/
@[simp] theorem sOpCoeff_apply (μ : Measure ℝ) (α β : ℝ) (a : ℕ → ℂ) (n : ℕ) :
    sOpCoeff μ α β a n =
      ∑' k : ℕ,
        ((((n : ℝ) + 1) ^ ((3 - β) / 2) * ((k : ℝ) + 1) ^ ((α - 1) / 2) *
          hankelEntry μ n k : ℝ) : ℂ) * a k := by rfl

/-- Tail $\ell^2$ estimate for `sOpCoeff` under an `ℝ≥0∞` integral moment bound
$\int_{[0, 1)} t^m\,d\mu(t) \le C (m + 2)^{-(2 - (\beta - \alpha)/2)}$ ($0 \le C$) valid for
all $m \ge N$. Setting $N = 0$ yields global boundedness of $S_\mu$ on $H^2$; general $N$ yields
operator-norm convergence of finite-rank truncations for compactness. -/
theorem sOp_tail_bound {μ : Measure ℝ} [IsFiniteMeasure μ] {α β C : ℝ} {N : ℕ}
    (hα₀ : 0 < α) (hα₂ : α ≤ 2) (hβ₂ : 2 ≤ β) (hβ₄ : β < 4) (hC : 0 ≤ C)
    (hmom : ∀ m : ℕ, N ≤ m →
      ∫⁻ t in Set.Ico (0 : ℝ) 1, ENNReal.ofReal (t ^ m) ∂μ ≤
        ENNReal.ofReal (C * ((m : ℝ) + 2) ^ (-(2 - (β - α) / 2))))
    (f : HardySpaceTwo) :
    (∀ n : ℕ, N ≤ n → Summable (fun k : ℕ ↦
      ‖((((n : ℝ) + 1) ^ ((3 - β) / 2) * ((k : ℝ) + 1) ^ ((α - 1) / 2) *
        hankelEntry μ n k : ℝ) : ℂ) * f.coeff k‖)) ∧
    Summable (fun n : ℕ ↦ if N ≤ n then ‖sOpCoeff μ α β f.coeff n‖ ^ 2 else 0) ∧
    ∑' n : ℕ, (if N ≤ n then ‖sOpCoeff μ α β f.coeff n‖ ^ 2 else 0) ≤
      (C * realBeta (2 - β / 2) (α / 2)) ^ 2 * ‖f‖ ^ 2 := by
  have hk_bound := dirichletKernel_hardySpace_bound hα₀ hα₂ hβ₂ hβ₄ f
  have hterm_le : ∀ n : ℕ, N ≤ n → ∀ k : ℕ,
      ‖((((n : ℝ) + 1) ^ ((3 - β) / 2) * ((k : ℝ) + 1) ^ ((α - 1) / 2) *
        hankelEntry μ n k : ℝ) : ℂ) * f.coeff k‖ ≤
        C * (dirichletKernel α β ((n : ℝ) + 1) ((k : ℝ) + 1) * ‖f.coeff k‖) := by
    intro n hn k
    have hcoeff_nn : 0 ≤ ((n : ℝ) + 1) ^ ((3 - β) / 2) * ((k : ℝ) + 1) ^ ((α - 1) / 2) *
        hankelEntry μ n k := by
      rw [hankelEntry_apply]
      exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _)
        (Real.rpow_nonneg (by positivity) _)) (moment_nonneg μ _)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hcoeff_nn, hankelEntry_apply,
      dirichletKernel_apply]
    have hm := hmom (n + k) (le_trans hn (Nat.le_add_right n k))
    have hadd : (((n + k : ℕ) : ℝ) + 2) = ((n : ℝ) + 1) + ((k : ℝ) + 1) := by
      push_cast; ring
    rw [hadd, lintegral_pow_Ico_eq_ofReal_moment μ (n + k),
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC (Real.rpow_nonneg (by positivity) _)),
      Real.rpow_neg (by positivity)] at hm
    have h1 : ((n : ℝ) + 1) ^ ((3 - β) / 2) * ((k : ℝ) + 1) ^ ((α - 1) / 2) *
        moment μ (n + k) ≤
        C * (((n : ℝ) + 1) ^ ((3 - β) / 2) * ((k : ℝ) + 1) ^ ((α - 1) / 2) /
          (((n : ℝ) + 1) + ((k : ℝ) + 1)) ^ (2 - (β - α) / 2)) := by
      have hbase_nn : 0 ≤ ((n : ℝ) + 1) ^ ((3 - β) / 2) * ((k : ℝ) + 1) ^ ((α - 1) / 2) :=
        mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by positivity) _)
      have hmul := mul_le_mul_of_nonneg_left hm hbase_nn
      calc ((n : ℝ) + 1) ^ ((3 - β) / 2) * ((k : ℝ) + 1) ^ ((α - 1) / 2) * moment μ (n + k)
          ≤ ((n : ℝ) + 1) ^ ((3 - β) / 2) * ((k : ℝ) + 1) ^ ((α - 1) / 2) *
              (C * ((((n : ℝ) + 1) + ((k : ℝ) + 1)) ^ (2 - (β - α) / 2))⁻¹) := hmul
        _ = C * (((n : ℝ) + 1) ^ ((3 - β) / 2) * ((k : ℝ) + 1) ^ ((α - 1) / 2) /
              (((n : ℝ) + 1) + ((k : ℝ) + 1)) ^ (2 - (β - α) / 2)) := by
            rw [div_eq_mul_inv]; ring
    calc ((n : ℝ) + 1) ^ ((3 - β) / 2) * ((k : ℝ) + 1) ^ ((α - 1) / 2) *
          moment μ (n + k) * ‖f.coeff k‖
        ≤ (C * (((n : ℝ) + 1) ^ ((3 - β) / 2) * ((k : ℝ) + 1) ^ ((α - 1) / 2) /
            (((n : ℝ) + 1) + ((k : ℝ) + 1)) ^ (2 - (β - α) / 2))) * ‖f.coeff k‖ :=
          mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ = C * (((n : ℝ) + 1) ^ ((3 - β) / 2) * ((k : ℝ) + 1) ^ ((α - 1) / 2) /
            (((n : ℝ) + 1) + ((k : ℝ) + 1)) ^ (2 - (β - α) / 2) * ‖f.coeff k‖) := by ring
  have hsum_inner : ∀ n : ℕ, N ≤ n → Summable (fun k : ℕ ↦
      ‖((((n : ℝ) + 1) ^ ((3 - β) / 2) * ((k : ℝ) + 1) ^ ((α - 1) / 2) *
        hankelEntry μ n k : ℝ) : ℂ) * f.coeff k‖) := fun n hn ↦
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hterm_le n hn) ((hk_bound.1 n).mul_left C)
  have hrow_sq : ∀ n : ℕ,
      (if N ≤ n then ‖sOpCoeff μ α β f.coeff n‖ ^ 2 else 0) ≤
        C ^ 2 * (∑' k : ℕ, dirichletKernel α β ((n : ℝ) + 1) ((k : ℝ) + 1) * ‖f.coeff k‖) ^ 2 := by
    intro n
    split_ifs with hn
    · have hnorm_le : ‖sOpCoeff μ α β f.coeff n‖ ≤
          C * ∑' k : ℕ, dirichletKernel α β ((n : ℝ) + 1) ((k : ℝ) + 1) * ‖f.coeff k‖ := by
        rw [sOpCoeff_apply, ← tsum_mul_left]
        exact (norm_tsum_le_tsum_norm (hsum_inner n hn)).trans
          ((hsum_inner n hn).tsum_le_tsum (hterm_le n hn) ((hk_bound.1 n).mul_left C))
      calc ‖sOpCoeff μ α β f.coeff n‖ ^ 2
          ≤ (C * ∑' k : ℕ, dirichletKernel α β ((n : ℝ) + 1) ((k : ℝ) + 1) * ‖f.coeff k‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
        _ = C ^ 2 * (∑' k : ℕ, dirichletKernel α β ((n : ℝ) + 1) ((k : ℝ) + 1) *
              ‖f.coeff k‖) ^ 2 := mul_pow _ _ 2
    · exact mul_nonneg (sq_nonneg C) (sq_nonneg _)
  have hsum_outer : Summable (fun n : ℕ ↦ if N ≤ n then ‖sOpCoeff μ α β f.coeff n‖ ^ 2 else 0) :=
    Summable.of_nonneg_of_le (fun n ↦ by split_ifs <;> positivity) hrow_sq
      (hk_bound.2.1.mul_left (C ^ 2))
  refine ⟨hsum_inner, hsum_outer, ?_⟩
  calc ∑' n : ℕ, (if N ≤ n then ‖sOpCoeff μ α β f.coeff n‖ ^ 2 else 0)
      ≤ ∑' n : ℕ, C ^ 2 * (∑' k : ℕ, dirichletKernel α β ((n : ℝ) + 1) ((k : ℝ) + 1) *
          ‖f.coeff k‖) ^ 2 :=
        hsum_outer.tsum_le_tsum hrow_sq (hk_bound.2.1.mul_left (C ^ 2))
    _ = C ^ 2 * ∑' n : ℕ, (∑' k : ℕ, dirichletKernel α β ((n : ℝ) + 1) ((k : ℝ) + 1) *
          ‖f.coeff k‖) ^ 2 := tsum_mul_left
    _ ≤ C ^ 2 * ((realBeta (2 - β / 2) (α / 2)) ^ 2 * ‖f‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hk_bound.2.2 (sq_nonneg C)
    _ = (C * realBeta (2 - β / 2) (α / 2)) ^ 2 * ‖f‖ ^ 2 := by ring

/-- The bounded linear operator $S_\mu : H^2 \to H^2$ constructed under the moment decay
$\mu_n = O(n^{-(2 - (\beta - \alpha)/2)})$ for $0 < \alpha \le 2$ and $2 \le \beta < 4$. -/
def sOp {μ : Measure ℝ} [IsFiniteMeasure μ] {α β : ℝ} (hα₀ : 0 < α) (hα₂ : α ≤ 2) (hβ₂ : 2 ≤ β)
    (hβ₄ : β < 4)
    (hO : (fun n : ℕ ↦ moment μ n) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-(2 - (β - α) / 2))) :
    HardySpaceTwo →L[ℂ] HardySpaceTwo := by
  have hC_ex := moment_isBigO_iff_forall_le_add_two.mp hO
  let C : ℝ := hC_ex.choose
  have hC : 0 < C := hC_ex.choose_spec.1
  have hmom : ∀ m : ℕ, 0 ≤ m →
      ∫⁻ t in Set.Ico (0 : ℝ) 1, ENNReal.ofReal (t ^ m) ∂μ ≤
        ENNReal.ofReal (C * ((m : ℝ) + 2) ^ (-(2 - (β - α) / 2))) :=
    fun m _ ↦ hC_ex.choose_spec.2 m
  have hbound : ∀ f : HardySpaceTwo,
      (∀ n : ℕ, Summable (fun k : ℕ ↦
        ‖((((n : ℝ) + 1) ^ ((3 - β) / 2) * ((k : ℝ) + 1) ^ ((α - 1) / 2) *
          hankelEntry μ n k : ℝ) : ℂ) * f.coeff k‖)) ∧
      Summable (fun n : ℕ ↦ ‖sOpCoeff μ α β f.coeff n‖ ^ 2 * (1 : ℝ)) ∧
      ∑' n : ℕ, ‖sOpCoeff μ α β f.coeff n‖ ^ 2 * (1 : ℝ) ≤
        (C * realBeta (2 - β / 2) (α / 2)) ^ 2 * ‖f‖ ^ 2 := fun f ↦ by
    have h := sOp_tail_bound hα₀ hα₂ hβ₂ hβ₄ hC.le hmom f
    refine ⟨fun n ↦ h.1 n (Nat.zero_le n), ?_, ?_⟩
    · simpa only [Nat.zero_le, ↓reduceIte, mul_one] using h.2.1
    · simpa only [Nat.zero_le, ↓reduceIte, mul_one] using h.2.2
  let L : HardySpaceTwo →ₗ[ℂ] HardySpaceTwo :=
    { toFun f := Complex.WeightedHardySpace.ofCoeff (sOpCoeff μ α β f.coeff) (hbound f).2.1
      map_add' f g := Complex.WeightedHardySpace.ext_coeff fun n ↦ by
        simp only [Complex.WeightedHardySpace.coeff_ofCoeff, Complex.WeightedHardySpace.coeff_add,
          sOpCoeff_apply]
        have hf := ((hbound f).1 n).of_norm
        have hg := ((hbound g).1 n).of_norm
        rw [← hf.tsum_add hg]
        exact tsum_congr fun k ↦ by ring
      map_smul' c f := Complex.WeightedHardySpace.ext_coeff fun n ↦ by
        simp only [Complex.WeightedHardySpace.coeff_ofCoeff, Complex.WeightedHardySpace.coeff_smul,
          RingHom.id_apply, sOpCoeff_apply, ← tsum_mul_left]
        exact tsum_congr fun k ↦ by ring }
  exact L.mkContinuous (C * realBeta (2 - β / 2) (α / 2)) fun f ↦ by
    have hnorm : ‖L f‖ ^ 2 ≤ (C * realBeta (2 - β / 2) (α / 2) * ‖f‖) ^ 2 := by
      rw [Complex.WeightedHardySpace.norm_sq_eq_tsum, mul_pow]
      exact (hbound f).2.2
    have hnn : 0 ≤ C * realBeta (2 - β / 2) (α / 2) * ‖f‖ :=
      mul_nonneg (mul_nonneg hC.le (realBeta_pos (by linarith) (by linarith)).le) (norm_nonneg f)
    nlinarith [norm_nonneg (L f)]

/-- Taylor coefficients of `sOp`. -/
@[simp] theorem coeff_sOp {μ : Measure ℝ} [IsFiniteMeasure μ] {α β : ℝ} (hα₀ : 0 < α)
    (hα₂ : α ≤ 2) (hβ₂ : 2 ≤ β) (hβ₄ : β < 4)
    (hO : (fun n : ℕ ↦ moment μ n) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-(2 - (β - α) / 2)))
    (f : HardySpaceTwo) (n : ℕ) :
    (sOp hα₀ hα₂ hβ₂ hβ₄ hO f).coeff n = sOpCoeff μ α β f.coeff n := by
  rfl

/-- The bounded Derivative-Hilbert operator $\mathcal{DH}_\mu = T_\beta \circ S_\mu \circ V_\alpha$
from $\mathcal{D}_\alpha$ into $\mathcal{D}_\beta$ under $\mu_n = O(n^{-(2 - (\beta - \alpha)/2)})$.
-/
def derivHilbertCLM {μ : Measure ℝ} [IsFiniteMeasure μ] {α β : ℝ} (hα₀ : 0 < α) (hα₂ : α ≤ 2)
    (hβ₂ : 2 ≤ β) (hβ₄ : β < 4)
    (hO : (fun n : ℕ ↦ moment μ n) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-(2 - (β - α) / 2))) :
    DirichletSpace α →L[ℂ] DirichletSpace β :=
  (tOp β).toLinearIsometry.toContinuousLinearMap.comp
    ((sOp hα₀ hα₂ hβ₂ hβ₄ hO).comp (vOp α).toLinearIsometry.toContinuousLinearMap)

/-- Factorization identity $\mathcal{DH}_\mu = T_\beta \circ S_\mu \circ V_\alpha$. -/
theorem derivHilbertCLM_eq_comp {μ : Measure ℝ} [IsFiniteMeasure μ] {α β : ℝ} (hα₀ : 0 < α)
    (hα₂ : α ≤ 2) (hβ₂ : 2 ≤ β) (hβ₄ : β < 4)
    (hO : (fun n : ℕ ↦ moment μ n) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-(2 - (β - α) / 2))) :
    derivHilbertCLM hα₀ hα₂ hβ₂ hβ₄ hO =
      (tOp β).toLinearIsometry.toContinuousLinearMap.comp
        ((sOp hα₀ hα₂ hβ₂ hβ₄ hO).comp (vOp α).toLinearIsometry.toContinuousLinearMap) := by
  rfl

/-- Taylor coefficients of `derivHilbertCLM` match `derivHilbertCoeff`. -/
theorem coeff_derivHilbertCLM {μ : Measure ℝ} [IsFiniteMeasure μ] {α β : ℝ} (hα₀ : 0 < α)
    (hα₂ : α ≤ 2) (hβ₂ : 2 ≤ β) (hβ₄ : β < 4)
    (hO : (fun n : ℕ ↦ moment μ n) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-(2 - (β - α) / 2)))
    (f : DirichletSpace α) (n : ℕ) :
    (derivHilbertCLM hα₀ hα₂ hβ₂ hβ₄ hO f).coeff n = derivHilbertCoeff μ f.coeff n := by
  change (tOp β (sOp hα₀ hα₂ hβ₂ hβ₄ hO (vOp α f))).coeff n = derivHilbertCoeff μ f.coeff n
  rw [coeff_tOp, coeff_sOp, sOpCoeff_apply, derivHilbertCoeff_apply, hankelCoeff_apply,
    ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [coeff_vOp]
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hn_pow : ((n : ℝ) + 1) ^ ((β - 1) / 2) * ((n : ℝ) + 1) ^ ((3 - β) / 2) = (n : ℝ) + 1 := by
    rw [← Real.rpow_add hn_pos]
    have hexp : (β - 1) / 2 + (3 - β) / 2 = 1 := by ring
    rw [hexp, Real.rpow_one]
  have hk_pow : ((k : ℝ) + 1) ^ ((α - 1) / 2) * ((k : ℝ) + 1) ^ ((1 - α) / 2) = 1 := by
    rw [← Real.rpow_add hk_pos]
    have hexp : (α - 1) / 2 + (1 - α) / 2 = 0 := by ring
    rw [hexp, Real.rpow_zero]
  have hreal :
      ((((n : ℝ) + 1) ^ ((β - 1) / 2) : ℝ) : ℂ) *
        ((((n : ℝ) + 1) ^ ((3 - β) / 2) * ((k : ℝ) + 1) ^ ((α - 1) / 2) *
          hankelEntry μ n k : ℝ) : ℂ) *
        ((((k : ℝ) + 1) ^ ((1 - α) / 2) : ℝ) : ℂ) =
      ((n : ℂ) + 1) * (hankelEntry μ n k : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
    have hcalc : ((n : ℝ) + 1) ^ ((β - 1) / 2) *
        (((n : ℝ) + 1) ^ ((3 - β) / 2) * ((k : ℝ) + 1) ^ ((α - 1) / 2) * hankelEntry μ n k) *
        ((k : ℝ) + 1) ^ ((1 - α) / 2) = ((n : ℝ) + 1) * hankelEntry μ n k := by
      calc ((n : ℝ) + 1) ^ ((β - 1) / 2) *
            (((n : ℝ) + 1) ^ ((3 - β) / 2) * ((k : ℝ) + 1) ^ ((α - 1) / 2) * hankelEntry μ n k) *
            ((k : ℝ) + 1) ^ ((1 - α) / 2)
          = (((n : ℝ) + 1) ^ ((β - 1) / 2) * ((n : ℝ) + 1) ^ ((3 - β) / 2)) *
            (((k : ℝ) + 1) ^ ((α - 1) / 2) * ((k : ℝ) + 1) ^ ((1 - α) / 2)) *
            hankelEntry μ n k := by ring
        _ = ((n : ℝ) + 1) * 1 * hankelEntry μ n k := by rw [hn_pow, hk_pow]
        _ = ((n : ℝ) + 1) * hankelEntry μ n k := by ring
    rw [hcalc, Complex.ofReal_mul]
    push_cast
    rfl
  calc ((((n : ℝ) + 1) ^ ((β - 1) / 2) : ℝ) : ℂ) *
        (((((n : ℝ) + 1) ^ ((3 - β) / 2) * ((k : ℝ) + 1) ^ ((α - 1) / 2) *
          hankelEntry μ n k : ℝ) : ℂ) *
          (((((k : ℝ) + 1) ^ ((1 - α) / 2) : ℝ) : ℂ) * f.coeff k))
      = ((((n : ℝ) + 1) ^ ((β - 1) / 2) : ℝ) : ℂ) *
          ((((n : ℝ) + 1) ^ ((3 - β) / 2) * ((k : ℝ) + 1) ^ ((α - 1) / 2) *
            hankelEntry μ n k : ℝ) : ℂ) *
          ((((k : ℝ) + 1) ^ ((1 - α) / 2) : ℝ) : ℂ) * f.coeff k := by ring
    _ = ((n : ℂ) + 1) * (hankelEntry μ n k : ℂ) * f.coeff k := by rw [hreal]
    _ = ((n : ℂ) + 1) * ((hankelEntry μ n k : ℂ) * f.coeff k) := by ring

/-- On the open unit disc $\mathbb{D}$, `derivHilbertCLM` evaluates to `derivHilbertOpFun`. -/
theorem derivHilbertCLM_apply_of_mem {μ : Measure ℝ} [IsFiniteMeasure μ] {α β : ℝ} (hα₀ : 0 < α)
    (hα₂ : α ≤ 2) (hβ₂ : 2 ≤ β) (hβ₄ : β < 4)
    (hO : (fun n : ℕ ↦ moment μ n) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-(2 - (β - α) / 2)))
    (f : DirichletSpace α) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    derivHilbertCLM hα₀ hα₂ hβ₂ hβ₄ hO f z = derivHilbertOpFun μ f.coeff z := by
  rw [Complex.WeightedHardySpace.apply_of_mem _ hz, derivHilbertOpFun_def]
  exact tsum_congr fun n ↦ by rw [coeff_derivHilbertCLM]

/-- **Implication $(ii) \Rightarrow (iii)$ of Theorem 2.2**: moment decay
$\mu_n = O(n^{-(2 - (\beta - \alpha)/2)})$ implies boundedness of
$\mathcal{DH}_\mu : \mathcal{D}_\alpha \to \mathcal{D}_\beta$. -/
theorem isBoundedDerivHilbert_of_moment_isBigO {μ : Measure ℝ} [IsFiniteMeasure μ] {α β : ℝ}
    (hα₀ : 0 < α) (hα₂ : α ≤ 2) (hβ₂ : 2 ≤ β) (hβ₄ : β < 4)
    (hO : (fun n : ℕ ↦ moment μ n) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-(2 - (β - α) / 2))) :
    IsBoundedDerivHilbert μ α β := by
  rw [isBoundedDerivHilbert_iff]
  exact ⟨derivHilbertCLM hα₀ hα₂ hβ₂ hβ₄ hO, fun f _ hz ↦
    derivHilbertCLM_apply_of_mem hα₀ hα₂ hβ₂ hβ₄ hO f hz⟩

/-! ### Section 2: Theorem 2.2 and Corollary 2.1 -/

/-- **Implication $(iii) \Rightarrow (i)$ of Theorem 2.2**: if $\mathcal{DH}_\mu$ is bounded from
$\mathcal{D}_\alpha$ into $\mathcal{D}_\beta$ ($0 < \alpha \le 2$, $2 \le \beta < 4$), then $\mu$
is a $(2 - (\beta - \alpha)/2)$-Carleson measure. -/
theorem isCarlesonMeasure_of_isBoundedDerivHilbert {μ : Measure ℝ} [IsFiniteMeasure μ] {α β : ℝ}
    (hα₀ : 0 < α) (hα₂ : α ≤ 2) (hβ₄ : β < 4)
    (hμ : SatisfiesMomentDecay μ α) (hbd : IsBoundedDerivHilbert μ α β) :
    IsCarlesonMeasure μ (2 - (β - α) / 2) := by
  rw [isBoundedDerivHilbert_iff] at hbd
  obtain ⟨T, hT⟩ := hbd
  obtain ⟨C, hC, htail⟩ := tail_le_mul_norm_apply_testFun hα₀ hβ₄ hμ T hT
  let M : ℝ := Real.sqrt (Real.exp 2 * Real.Gamma (4 - α))
  let s : ℝ := 2 - (β - α) / 2
  have hs : 0 < s := by dsimp only [s]; linarith
  have hδ : (0 : ℝ) < 1 - Real.sqrt (1 / 2) := by
    have hlt : Real.sqrt (1 / 2) < 1 := by
      rw [Real.sqrt_lt' zero_lt_one]; norm_num
    linarith
  let C_hi : ℝ := C * (‖T‖ * M)
  let C_lo : ℝ := μ.real (Set.Ico (0 : ℝ) 1) / (1 - Real.sqrt (1 / 2)) ^ s
  rw [isCarlesonMeasure_iff]
  refine ⟨max 1 (max C_hi C_lo), lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun t ht ↦ ?_⟩
  by_cases ht2 : 1 / 2 ≤ t ^ 2
  · have ht₀ : 0 < t := by
      by_contra hle
      push Not at hle
      have h0 : t = 0 := le_antisymm hle ht.1
      rw [h0] at ht2
      norm_num at ht2
    have hnormT : ‖T (testFun α ht₀ ht.2)‖ ≤ ‖T‖ * M :=
      (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_testFun_le hα₂ ht₀ ht.2)
        (norm_nonneg T))
    calc μ.real (Set.Ico t 1)
        ≤ C * (1 - t) ^ s * ‖T (testFun α ht₀ ht.2)‖ := htail ht₀ ht.2 ht2
      _ ≤ C * (1 - t) ^ s * (‖T‖ * M) :=
          mul_le_mul_of_nonneg_left hnormT
            (mul_nonneg hC.le (Real.rpow_nonneg (by linarith [ht.2]) s))
      _ = C_hi * (1 - t) ^ s := by dsimp only [C_hi]; ring
      _ ≤ max 1 (max C_hi C_lo) * (1 - t) ^ s :=
          mul_le_mul_of_nonneg_right ((le_max_left C_hi C_lo).trans (le_max_right 1 _))
            (Real.rpow_nonneg (by linarith [ht.2]) s)
  · push Not at ht2
    have ht_lt : t < Real.sqrt (1 / 2) := by
      rw [Real.lt_sqrt ht.1]
      exact ht2
    have h1t_ge : 1 - Real.sqrt (1 / 2) ≤ 1 - t := by linarith
    have hpow : (1 - Real.sqrt (1 / 2)) ^ s ≤ (1 - t) ^ s :=
      Real.rpow_le_rpow hδ.le h1t_ge hs.le
    have hmono : μ.real (Set.Ico t 1) ≤ μ.real (Set.Ico (0 : ℝ) 1) :=
      ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (Set.Ico_subset_Ico_left ht.1))
    calc μ.real (Set.Ico t 1)
        ≤ μ.real (Set.Ico (0 : ℝ) 1) := hmono
      _ = C_lo * (1 - Real.sqrt (1 / 2)) ^ s := by
          dsimp only [C_lo]
          exact (div_mul_cancel₀ _ (Real.rpow_pos_of_pos hδ s).ne').symm
      _ ≤ max 1 (max C_hi C_lo) * (1 - t) ^ s := by
          refine mul_le_mul ((le_max_right C_hi C_lo).trans (le_max_right 1 _)) hpow
            (Real.rpow_nonneg hδ.le s) ?_
          exact le_trans zero_le_one (le_max_left _ _)

/-- **Theorem 2.2**: Suppose $0 < \alpha \le 2$, $2 \le \beta < 4$, and $\mu$ is
a finite positive Borel measure on $[0, 1)$ satisfying the moment-decay condition of Theorem 2.1.
Then the following are equivalent:
1. $\mu$ is a $(2 - (\beta - \alpha)/2)$-Carleson measure;
2. $\mu_n = O(n^{-(2 - (\beta - \alpha)/2)})$;
3. $\mathcal{DH}_\mu$ is a bounded operator from $\mathcal{D}_\alpha$ into $\mathcal{D}_\beta$. -/
theorem derivHilbert_bounded_tfae {μ : Measure ℝ} [IsFiniteMeasure μ] {α β : ℝ}
    (hα₀ : 0 < α) (hα₂ : α ≤ 2) (hβ₂ : 2 ≤ β) (hβ₄ : β < 4)
    (hμ : SatisfiesMomentDecay μ α) :
    List.TFAE [
      IsCarlesonMeasure μ (2 - (β - α) / 2),
      (fun n : ℕ ↦ moment μ n) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-(2 - (β - α) / 2))),
      IsBoundedDerivHilbert μ α β
    ] := by
  tfae_have 1 → 2 := fun h ↦ h.moment_isBigO (by linarith)
  tfae_have 2 → 3 := fun h ↦ isBoundedDerivHilbert_of_moment_isBigO hα₀ hα₂ hβ₂ hβ₄ h
  tfae_have 3 → 1 := fun h ↦ isCarlesonMeasure_of_isBoundedDerivHilbert hα₀ hα₂ hβ₄ hμ h
  tfae_finish

/-- Equivalence $(iii) \Leftrightarrow (i)$ of Theorem 2.2: $\mathcal{DH}_\mu$ is bounded from
$\mathcal{D}_\alpha$ into $\mathcal{D}_\beta$ if and only if $\mu$ is a
$(2 - (\beta - \alpha)/2)$-Carleson measure. -/
theorem isBoundedDerivHilbert_iff_isCarlesonMeasure {μ : Measure ℝ} [IsFiniteMeasure μ] {α β : ℝ}
    (hα₀ : 0 < α) (hα₂ : α ≤ 2) (hβ₂ : 2 ≤ β) (hβ₄ : β < 4)
    (hμ : SatisfiesMomentDecay μ α) :
    IsBoundedDerivHilbert μ α β ↔ IsCarlesonMeasure μ (2 - (β - α) / 2) :=
  (derivHilbert_bounded_tfae hα₀ hα₂ hβ₂ hβ₄ hμ).out 3 1

/-- Equivalence $(iii) \Leftrightarrow (ii)$ of Theorem 2.2: $\mathcal{DH}_\mu$ is bounded from
$\mathcal{D}_\alpha$ into $\mathcal{D}_\beta$ if and only if
$\mu_n = O(n^{-(2 - (\beta - \alpha)/2)})$. -/
theorem isBoundedDerivHilbert_iff_moment_isBigO {μ : Measure ℝ} [IsFiniteMeasure μ] {α β : ℝ}
    (hα₀ : 0 < α) (hα₂ : α ≤ 2) (hβ₂ : 2 ≤ β) (hβ₄ : β < 4)
    (hμ : SatisfiesMomentDecay μ α) :
    IsBoundedDerivHilbert μ α β ↔
      (fun n : ℕ ↦ moment μ n) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-(2 - (β - α) / 2))) :=
  (derivHilbert_bounded_tfae hα₀ hα₂ hβ₂ hβ₄ hμ).out 3 2

/-- **Corollary 2.1**: Taking $\alpha = \beta = 2$ in Theorem 2.2, the Derivative-Hilbert operator
$\mathcal{DH}_\mu$ is bounded on the Bergman space $A^2 = \mathrm{DiskBergmanSpace}\;2$ if and only
if $\mu$ is a $2$-Carleson measure. -/
theorem derivHilbert_bounded_bergman_iff {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : SatisfiesMomentDecay μ 2) :
    IsBoundedDerivHilbertOnBergman μ ↔ IsCarlesonMeasure μ 2 := by
  rw [isBoundedDerivHilbertOnBergman_iff]
  simpa only [sub_self, zero_div, sub_zero] using
    isBoundedDerivHilbert_iff_isCarlesonMeasure (μ := μ) (α := 2) (β := 2)
      zero_lt_two le_rfl le_rfl (by norm_num) hμ

end Papers.arxiv_2207_08368

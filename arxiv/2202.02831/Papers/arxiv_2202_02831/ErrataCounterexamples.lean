module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Orvieto, Hans Kersting, Frank
   Proske, Francis Bach, Aurelien Lucchi, "Anticorrelated Noise Injection for Improved
   Generalization", arXiv:2202.02831 (v1), https://arxiv.org/abs/2202.02831. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2202_02831.Defs
public import Papers.arxiv_2202_02831.ImplicitRegularization
public import Papers.arxiv_2202_02831.LinearDynamics
public import Papers.arxiv_2202_02831.WideningValleyLandscape

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Counterexamples for Source Discrepancies

This module proves explicit, standard-Lean-axioms counterexamples witnessing each genuine
mathematical discrepancy in the compiled source of `arXiv:2202.02831v1`
(`paper.tex` and `appendix.tex`). Every discrepancy is repairable and documented alongside its
sharp repair in `README.md#formalization-notes`.

## Main declarations

* `erratum_cor_anti_variations_noncommuting`: refutes the left-factored matrix product order in
  Corollary C.2 (`appendix.tex:260`) for non-commuting `2 × 2` matrices.
* `erratum_cor_ito_discrete_const_exponent`: refutes the printed finite-`k` exponent `2(k + 1)`
  in Corollary C.5 (`appendix.tex:306`) at `d = 1`, `ρ = 1/2`, `k = 0`.
* `erratum_wv_hessian_bottom_right`: refutes the `(2, 2)` Hessian block `‖u‖` printed in
  Eq. `eq:gradientHessianWV` (`paper.tex:376`), showing the true entry is `‖u‖ ^ 2`.
* `erratum_wv_pgd_surrogate_factor_two`: refutes the factor-of-2 surrogate simplification and
  resulting dimension thresholds `2 / α ^ 2` and `2 / α ^ 4` in Appendix C.2
  (`appendix.tex:436, 441, 449`) and Theorem 3.1 (`paper.tex:421`).
* `erratum_wv_anti_v_contraction_interval`: shows that `(1 - α ^ 2 / 2, 1 / 2)` is empty for all
  `α ∈ (0, 1)` and refutes the printed one-step `v`-contraction inequality in Appendix C.2
  (`appendix.tex:458-460`).
* `erratum_sparse_loss_cross_coeff`: refutes the cross-term factor `2` in Eq. `eq:sparse_loss`
  (`paper.tex:482, 484`) on an explicit isotropic sparse dataset.
* `erratum_anti_cond_var_linear`: refutes the leading `η ^ 2 ‖∇ L(z_0)‖ ^ 2` term in
  Eq. `eq:conditional_variance_anti` (`appendix.tex:38-55`) on a linear loss.
* `erratum_modifiedLoss_not_beta_smooth`: gives two sharp witnesses on `ℝ^1` refuting the
  `β`-smoothness claim for `L̃` in Appendix B (`appendix.tex:104`) and Theorem 2.1
  (`paper.tex:297`), showing both that Lipschitz 3rd derivatives do not bound the smoothness of
  `L̃` and that global gradient Lipschitzness of `L` is genuinely necessary.
* `erratum_implicit_reg_unbounded_sigma`: shows on `L(x) = sin (x 0)` that without an upper bound
  on `|σ|` (`appendix.tex:95`), the uniform `O(ε) + O(|σ|^3)` bound of Theorem 2.1 fails.

## Source correspondence

Corresponds to the source discrepancies documented in `README.md#formalization-notes` for
`arXiv:2202.02831v1`.

## Formalization Notes

This module witnesses all documented errata in `arXiv:2202.02831v1`.
-/

open MeasureTheory ProbabilityTheory Topology
open scoped BigOperators InnerProductSpace RealInnerProductSpace Laplacian Gradient NNReal

namespace Papers.arxiv_2202_02831

public section

/-! ### 1. Matrix Order in Corollary C.2 (`appendix.tex:260`) -/

/-- **Counterexample to the left-factored order in Corollary C.2** (`appendix.tex:260`,
`arXiv:2202.02831v1`): there exist non-commuting `2 × 2` matrices `A` and vectors `ξ` such that
at `k = 2` with `w₀ = 0`, the true iterate `linearDynIterates A 0 (antiNoiseIncrement ξ) 3`
disagrees with the printed expression placing `A_{i+1} - I` on the left of `∏_{j=i+2}^k A_j`. -/
theorem erratum_cor_anti_variations_noncommuting :
    ∃ (A : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (ξ : ℕ → Fin 2 → ℝ),
      A 1 * A 2 ≠ A 2 * A 1 ∧
      linearDynIterates A 0 (antiNoiseIncrement ξ) 3 ≠
        (matProd A 0 2).mulVec 0 + ξ 2 +
          ∑ i ∈ Finset.range 2, ((A (i + 1) - 1) * matProd A (i + 2) 2).mulVec (ξ i) := by
  let A : ℕ → Matrix (Fin 2) (Fin 2) ℝ
    | 1 => !![1, 1; 0, 1]
    | 2 => !![1, 0; 1, 1]
    | _ => 1
  let ξ : ℕ → Fin 2 → ℝ
    | 0 => ![1, 0]
    | _ => 0
  refine ⟨A, ξ, ?_, ?_⟩
  · intro hcomm
    have h00 := congrFun (congrFun hcomm 0) 0
    simp [A, Matrix.mul_apply, Fin.sum_univ_two] at h00
  · intro heq
    have h0 := congrFun heq 0
    simp only [linearDynIterates_succ, linearDynIterates_zero, antiNoiseIncrement_zero,
      antiNoiseIncrement_succ, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add, matProd_self, matProd_of_gt A (by decide : 2 < 3), Matrix.mulVec_zero,
      Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mul_one, Pi.add_apply, Pi.sub_apply] at h0
    simp only [A, ξ, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply,
      Matrix.sub_apply, Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply] at h0
    norm_num at h0

/-! ### 2. Finite-`k` Geometric Exponent in Corollary C.5 (`appendix.tex:306`) -/

/-- **Counterexample to the printed finite-`k` exponent in Corollary C.5** (`appendix.tex:306`,
`arXiv:2202.02831v1`): on `canonicalBernoulliMeasure 1` / `canonicalBernoulliNoise 1 1` with
`d = 1`, `ρ = 1/2`, `w₀ = 0`, and `k = 0`, the true second moment equals `1`, whereas the printed
formula with numerator `1 - ρ ^ (2 * (k + 1))` evaluates to `5 / 4 ≠ 1`. -/
theorem erratum_cor_ito_discrete_const_exponent :
    (∫ ω, ‖scalarDynIterates (fun _ ↦ (1 / 2 : ℝ)) (0 : Euc 1)
        (antiNoiseIncrement (fun j ↦ canonicalBernoulliNoise 1 1 j ω)) 1‖ ^ 2
        ∂canonicalBernoulliMeasure 1) = 1 ∧
    ((1 / 2 : ℝ) ^ (2 * 1) * ‖(0 : Euc 1)‖ ^ 2 +
        (1 + (1 - (1 / 2 : ℝ)) ^ 2 * (1 - (1 / 2 : ℝ) ^ (2 * 1)) /
          (1 - (1 / 2 : ℝ) ^ 2)) * ((1 : ℝ) * 1 ^ 2)) = 5 / 4 ∧
    (∫ ω, ‖scalarDynIterates (fun _ ↦ (1 / 2 : ℝ)) (0 : Euc 1)
        (antiNoiseIncrement (fun j ↦ canonicalBernoulliNoise 1 1 j ω)) 1‖ ^ 2
        ∂canonicalBernoulliMeasure 1) ≠
      ((1 / 2 : ℝ) ^ (2 * 1) * ‖(0 : Euc 1)‖ ^ 2 +
        (1 + (1 - (1 / 2 : ℝ)) ^ 2 * (1 - (1 / 2 : ℝ) ^ (2 * 1)) /
          (1 - (1 / 2 : ℝ) ^ 2)) * ((1 : ℝ) * 1 ^ 2)) := by
  have htrue :
      (∫ ω, ‖scalarDynIterates (fun _ ↦ (1 / 2 : ℝ)) (0 : Euc 1)
          (antiNoiseIncrement (fun j ↦ canonicalBernoulliNoise 1 1 j ω)) 1‖ ^ 2
          ∂canonicalBernoulliMeasure 1) = 1 := by
    simp only [scalarDynIterates_succ, scalarDynIterates_zero, smul_zero, zero_add,
      antiNoiseIncrement_zero]
    simpa using (isSymmetricBernoulliNoise_canonical 1 1).integral_norm_sq 0
  have hprinted :
      ((1 / 2 : ℝ) ^ (2 * 1) * ‖(0 : Euc 1)‖ ^ 2 +
          (1 + (1 - (1 / 2 : ℝ)) ^ 2 * (1 - (1 / 2 : ℝ) ^ (2 * 1)) /
            (1 - (1 / 2 : ℝ) ^ 2)) * ((1 : ℝ) * 1 ^ 2)) = 5 / 4 := by
    simp only [norm_zero]
    norm_num
  refine ⟨htrue, hprinted, ?_⟩
  rw [htrue, hprinted]
  norm_num

/-! ### 3. Bottom-Right Hessian Entry of Widening Valley (`paper.tex:376`) -/

/-- **Counterexample to the `(2, 2)` Hessian block in Eq. `eq:gradientHessianWV`**
(`paper.tex:376`, `arXiv:2202.02831v1`): at `d = 1`, `u = (2)`, `v = 0`, the bottom-right entry
of `∇^2 L(u, v)` is `‖u‖ ^ 2 = 4`, not `‖u‖ = 2`. -/
theorem erratum_wv_hessian_bottom_right :
    let u : Euc 1 := EuclideanSpace.single 0 (2 : ℝ)
    let w : WVSpace 1 := WithLp.toLp 2 (u, (0 : ℝ))
    let e₂ : WVSpace 1 := WithLp.toLp 2 ((0 : Euc 1), (1 : ℝ))
    ⟪e₂, TauCeti.hessianOperator wideningValleyLoss w e₂⟫_ℝ = ‖u‖ ^ 2 ∧
    ⟪e₂, TauCeti.hessianOperator wideningValleyLoss w e₂⟫_ℝ ≠ ‖u‖ := by
  dsimp only
  set u : Euc 1 := EuclideanSpace.single 0 (2 : ℝ)
  set w : WVSpace 1 := WithLp.toLp 2 (u, (0 : ℝ))
  set e₂ : WVSpace 1 := WithLp.toLp 2 ((0 : Euc 1), (1 : ℝ))
  have hentry : ⟪e₂, TauCeti.hessianOperator wideningValleyLoss w e₂⟫_ℝ = ‖u‖ ^ 2 := by
    rw [show e₂ = WithLp.toLp 2 ((0 : Euc 1), (1 : ℝ)) from rfl,
      wideningValley_hessianOperator_apply]
    simp [w, WithLp.prod_inner_apply]
  have hnorm : ‖u‖ = 2 := by
    simp [u]
  refine ⟨hentry, ?_⟩
  rw [hentry, hnorm]
  norm_num

/-! ### 4. Factor-of-2 Surrogate Discrepancy in Appendix C.2 (`appendix.tex:436–449`) -/

/-- **Counterexample to the factor-of-2 surrogate simplification and dimension thresholds in
Appendix C.2 and Theorem 3.1** (`appendix.tex:436, 441, 449`, `paper.tex:421`,
`arXiv:2202.02831v1`): for `ρ = 1 - 2 σ^2 / (α^3 D)` with `σ^2 ∈ (0, α^3 D / 2]`, the exact limit
`d σ^2 / (1 - ρ^2)` equals `d D^2 α^6 / (4 D α^3 - 4 σ^2) ≤ d D α^3 / 2`, disagreeing with the
printed factor-of-2 formula and lying outside `(d D α^3 / 2, d D α^3)`. Concretely at `α = 1/2`,
`D = 1`, `σ = 1/8`, both `d = 8 = 2 / α^2` and `d = 32 = 2 / α^4` stay strictly below `D / α`. -/
theorem erratum_wv_pgd_surrogate_factor_two :
    (∀ {α D σ : ℝ} {d : ℕ}, α ∈ Set.Ioo (0 : ℝ) 1 → 0 < D →
      σ ^ 2 ∈ Set.Ioc (0 : ℝ) (α ^ 3 * D / 2) → 0 < d →
      let ρ : ℝ := 1 - 2 * σ ^ 2 / (α ^ 3 * D)
      (d : ℝ) * σ ^ 2 / (1 - ρ ^ 2) =
        (d : ℝ) * D ^ 2 * α ^ 6 / (4 * D * α ^ 3 - 4 * σ ^ 2) ∧
      (d : ℝ) * σ ^ 2 / (1 - ρ ^ 2) ≠
        (d : ℝ) * D ^ 2 * α ^ 6 / (2 * D * α ^ 3 - 2 * σ ^ 2) ∧
      (d : ℝ) * σ ^ 2 / (1 - ρ ^ 2) ≤ (d : ℝ) * D * α ^ 3 / 2) ∧
    (let α : ℝ := 1 / 2
     let D : ℝ := 1
     let σ : ℝ := 1 / 8
     let ρ : ℝ := 1 - 2 * σ ^ 2 / (α ^ 3 * D)
     (8 : ℝ) = 2 / α ^ 2 ∧ (32 : ℝ) = 2 / α ^ 4 ∧
     (8 : ℝ) * σ ^ 2 / (1 - ρ ^ 2) < D / α ∧
     (32 : ℝ) * σ ^ 2 / (1 - ρ ^ 2) < D / α) := by
  constructor
  · intro α D σ d hα hD hσ hd
    dsimp only
    set ρ : ℝ := 1 - 2 * σ ^ 2 / (α ^ 3 * D)
    have hα0 : 0 < α := hα.1
    have hα_ne : α ≠ 0 := ne_of_gt hα0
    have hD_ne : D ≠ 0 := ne_of_gt hD
    have hσ2_pos : 0 < σ ^ 2 := hσ.1
    have hσ2_le : σ ^ 2 ≤ α ^ 3 * D / 2 := hσ.2
    have hden4 : 0 < 4 * D * α ^ 3 - 4 * σ ^ 2 := by nlinarith [pow_pos hα0 3]
    have hden2 : 0 < 2 * D * α ^ 3 - 2 * σ ^ 2 := by nlinarith [pow_pos hα0 3]
    have h1mρ2 : 1 - ρ ^ 2 = σ ^ 2 * (4 * D * α ^ 3 - 4 * σ ^ 2) / (α ^ 3 * D) ^ 2 := by
      simp only [ρ]
      field_simp [hα_ne, hD_ne]
      ring
    have heq : (d : ℝ) * σ ^ 2 / (1 - ρ ^ 2) =
        (d : ℝ) * D ^ 2 * α ^ 6 / (4 * D * α ^ 3 - 4 * σ ^ 2) := by
      rw [h1mρ2]
      have hσ_ne : σ ≠ 0 := by intro h; rw [h] at hσ2_pos; norm_num at hσ2_pos
      have hden4_ne : 4 * D * α ^ 3 - 4 * σ ^ 2 ≠ 0 := ne_of_gt hden4
      field_simp [hα_ne, hD_ne, hσ_ne, hden4_ne]
    refine ⟨heq, ?_, ?_⟩
    · rw [heq]
      intro hbad
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
      have hnum_pos : 0 < (d : ℝ) * D ^ 2 * α ^ 6 := by positivity
      have hcross : (d : ℝ) * D ^ 2 * α ^ 6 * (2 * D * α ^ 3 - 2 * σ ^ 2) =
          (d : ℝ) * D ^ 2 * α ^ 6 * (4 * D * α ^ 3 - 4 * σ ^ 2) :=
        (div_eq_div_iff (ne_of_gt hden4) (ne_of_gt hden2)).mp hbad
      nlinarith
    · rw [heq, div_le_div_iff₀ hden4 (by norm_num : (0 : ℝ) < 2)]
      have hd_nonneg : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
      have hfac : 2 * D * α ^ 3 ≤ 4 * D * α ^ 3 - 4 * σ ^ 2 := by linarith
      have hprod : (d : ℝ) * D * α ^ 3 * (2 * D * α ^ 3) ≤
          (d : ℝ) * D * α ^ 3 * (4 * D * α ^ 3 - 4 * σ ^ 2) :=
        mul_le_mul_of_nonneg_left hfac (by positivity)
      linarith
  · norm_num

/-! ### 5. Empty Interval and One-Step `v`-Bound in Appendix C.2 (`appendix.tex:458-460`) -/

/-- **Counterexample to the one-step `v`-contraction interval in Appendix C.2**
(`appendix.tex:458-460`, `arXiv:2202.02831v1`): for every `α ∈ (0, 1)`, `1 / 2 < 1 - α ^ 2 / 2`
so the open interval `(1 - α ^ 2 / 2, 1 / 2)` is empty; concretely at `α = 1/2`, `D = 1`,
`η = 1/4`, `σ = 1/16`, `u = (1)`, reachable `v = σ`, and `εv = 2 σ`, the printed one-step bound
`|(1 - η ‖u‖^2) v + εv| ≤ (1/2) |v| + 2 σ` fails. -/
theorem erratum_wv_anti_v_contraction_interval :
    (∀ {α : ℝ}, α ∈ Set.Ioo (0 : ℝ) 1 →
      (1 / 2 : ℝ) < 1 - α ^ 2 / 2 ∧ Set.Ioo (1 - α ^ 2 / 2) (1 / 2 : ℝ) = ∅) ∧
    (let α : ℝ := 1 / 2
     let D : ℝ := 1
     let η : ℝ := 1 / 4
     let σ : ℝ := 1 / 16
     let u : Euc 1 := EuclideanSpace.single 0 (1 : ℝ)
     let v : ℝ := σ
     let εv : ℝ := 2 * σ
     ‖u‖ ^ 2 ∈ Set.Ioo (α * D) (D / α) ∧
     (1 / 2 : ℝ) * |v| + 2 * σ < |(1 - η * ‖u‖ ^ 2) * v + εv|) := by
  constructor
  · intro α hα
    have hlt : (1 / 2 : ℝ) < 1 - α ^ 2 / 2 := by nlinarith [hα.1, hα.2]
    exact ⟨hlt, Set.Ioo_eq_empty_of_le (le_of_lt hlt)⟩
  · dsimp only
    have hnorm : ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ = 1 := by simp
    rw [hnorm]
    constructor
    · constructor <;> norm_num
    · norm_num

/-! ### 6. Cross-Term Coefficient in Eq. `eq:sparse_loss` (`paper.tex:454, 482, 484`) -/

/-- **Counterexample to the cross-term factor `2` in Eq. `eq:sparse_loss`**
(`paper.tex:454, 482, 484`, `arXiv:2202.02831v1`): on the `M = 4, m = 2, d = 2` (`1 < m, 1 < d`)
Hadamard isotropic sparse dataset with rows `(1, 1, 1, 1)`, `(1, -1, 1, -1)`, `(1, 1, -1, -1)`,
`(1, -1, -1, 1)` and `y = (1, 1, 1, 1)` at `u = e_0` and `v = 1`, the true excess loss equals
`-1 / 2`, whereas the printed Eq. `eq:sparse_loss` formula evaluates to `-3 / 2 ≠ -1 / 2`. -/
theorem erratum_sparse_loss_cross_coeff :
    let m : ℕ := 2
    let d : ℕ := 2
    let x : Fin 4 → Euc (m + d) :=
      ![(EuclideanSpace.equiv (Fin 4) ℝ).symm ![1, 1, 1, 1],
        (EuclideanSpace.equiv (Fin 4) ℝ).symm ![1, -1, 1, -1],
        (EuclideanSpace.equiv (Fin 4) ℝ).symm ![1, 1, -1, -1],
        (EuclideanSpace.equiv (Fin 4) ℝ).symm ![1, -1, -1, 1]]
    let y : Fin 4 → ℝ := ![1, 1, 1, 1]
    let u : Euc (m + d) := EuclideanSpace.single 0 (1 : ℝ)
    let v : ℝ := 1
    1 < m ∧ 1 < d ∧
    (∀ a b : Fin (m + d), (1 / 4 : ℝ) * ∑ i : Fin 4, x i a * x i b = if a = b then 1 else 0) ∧
    (∀ j : Fin d, (1 / 4 : ℝ) * ∑ i : Fin 4, y i * x i (Fin.natAdd m j) = 0) ∧
    ((1 / (2 * 4 : ℝ)) * ∑ i : Fin 4, (y i - v * ⟪u, x i⟫_ℝ) ^ 2 -
        (1 / (2 * 4 : ℝ)) * ∑ i : Fin 4, (y i) ^ 2) = -(1 / 2) ∧
    ((1 / 2 : ℝ) * v ^ 2 * ‖u‖ ^ 2 -
        2 * v * ∑ j : Fin m,
          u (Fin.castAdd d j) * ((1 / 4 : ℝ) * ∑ i : Fin 4, y i * x i (Fin.castAdd d j))) =
      -(3 / 2) ∧
    ((1 / (2 * 4 : ℝ)) * ∑ i : Fin 4, (y i - v * ⟪u, x i⟫_ℝ) ^ 2 -
        (1 / (2 * 4 : ℝ)) * ∑ i : Fin 4, (y i) ^ 2) ≠
      ((1 / 2 : ℝ) * v ^ 2 * ‖u‖ ^ 2 -
        2 * v * ∑ j : Fin m,
          u (Fin.castAdd d j) * ((1 / 4 : ℝ) * ∑ i : Fin 4, y i * x i (Fin.castAdd d j))) := by
  dsimp only
  set x : Fin 4 → Euc 4 :=
    ![(EuclideanSpace.equiv (Fin 4) ℝ).symm ![1, 1, 1, 1],
      (EuclideanSpace.equiv (Fin 4) ℝ).symm ![1, -1, 1, -1],
      (EuclideanSpace.equiv (Fin 4) ℝ).symm ![1, 1, -1, -1],
      (EuclideanSpace.equiv (Fin 4) ℝ).symm ![1, -1, -1, 1]]
  set y : Fin 4 → ℝ := ![1, 1, 1, 1]
  set u : Euc 4 := EuclideanSpace.single 0 (1 : ℝ)
  have hiso : ∀ a b : Fin 4,
      (1 / 4 : ℝ) * ∑ i : Fin 4, x i a * x i b = if a = b then 1 else 0 := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_four, x] <;> norm_num
  have horth : ∀ j : Fin 2,
      (1 / 4 : ℝ) * ∑ i : Fin 4, y i * x i (Fin.natAdd 2 j) = 0 := by
    intro j
    fin_cases j <;> simp [Fin.sum_univ_four, x, y]
  have hinner : ∀ i : Fin 4, ⟪u, x i⟫_ℝ = 1 := by
    intro i
    fin_cases i <;> simp [u, x, EuclideanSpace.inner_single_left]
  have htrue :
      ((1 / (2 * 4 : ℝ)) * ∑ i : Fin 4, (y i - (1 : ℝ) * ⟪u, x i⟫_ℝ) ^ 2 -
          (1 / (2 * 4 : ℝ)) * ∑ i : Fin 4, (y i) ^ 2) = -(1 / 2) := by
    simp [Fin.sum_univ_four, y, hinner]
    norm_num
  have hprinted :
      ((1 / 2 : ℝ) * (1 : ℝ) ^ 2 * ‖u‖ ^ 2 -
          2 * (1 : ℝ) * ∑ j : Fin 2,
            u (Fin.castAdd 2 j) * ((1 / 4 : ℝ) * ∑ i : Fin 4, y i * x i (Fin.castAdd 2 j))) =
        -(3 / 2) := by
    have hnorm : ‖u‖ = 1 := by simp [u]
    rw [hnorm]
    simp [Fin.sum_univ_two, Fin.sum_univ_four, u, x, y, EuclideanSpace.single]
    norm_num
  refine ⟨by decide, by decide, hiso, horth, htrue, hprinted, ?_⟩
  rw [htrue, hprinted]
  norm_num

/-! ### 7. Conditional Variance Leading Term in Appendix A (`appendix.tex:38-55`) -/

/-- **Counterexample to the leading term in Eq. `eq:conditional_variance_anti`**
(`appendix.tex:38-55`, `arXiv:2202.02831v1`): for the linear loss `L(z) = z 0` on `Euc 1` with
`η = 1`, `σ = 1`, and `z₀ = 0`, the gradient is constant `∇ L(z) = e_0`, so the one-step Anti-PGD
iterate `z₁ = z₀ - η ∇ L(z₀ + ξ₀)` is deterministic `-e_0` with variance `0`, whereas the printed
leading term `η ^ 2 (∇ L(z₀)_0) ^ 2` equals `1 ≠ 0`. -/
theorem erratum_anti_cond_var_linear :
    let L : Euc 1 → ℝ := fun z ↦ z 0
    let μ := canonicalBernoulliMeasure 1
    let ξ := canonicalBernoulliNoise 1 1
    let z₁ := fun ω ↦ antiPgdZIterates L 1 (0 : Euc 1) (fun j ↦ ξ j ω) 1
    (∀ z : Euc 1, gradient L z = EuclideanSpace.single 0 (1 : ℝ)) ∧
    (∀ ω, z₁ ω = -EuclideanSpace.single 0 (1 : ℝ)) ∧
    (∫ ω, (z₁ ω 0 - ∫ ω', z₁ ω' 0 ∂μ) ^ 2 ∂μ) = 0 ∧
    (1 : ℝ) ^ 2 * (gradient L 0 0) ^ 2 = 1 ∧
    (∫ ω, (z₁ ω 0 - ∫ ω', z₁ ω' 0 ∂μ) ^ 2 ∂μ) ≠ (1 : ℝ) ^ 2 * (gradient L 0 0) ^ 2 := by
  dsimp only
  set L : Euc 1 → ℝ := fun z ↦ z 0
  set μ := canonicalBernoulliMeasure 1
  set ξ := canonicalBernoulliNoise 1 1
  set z₁ := fun ω ↦ antiPgdZIterates L 1 (0 : Euc 1) (fun j ↦ ξ j ω) 1
  have hgrad : ∀ z : Euc 1, gradient L z = EuclideanSpace.single 0 (1 : ℝ) := fun z ↦ by
    have hL : L = (InnerProductSpace.toDual ℝ (Euc 1)) (EuclideanSpace.single 0 (1 : ℝ)) := by
      ext y
      simp [L, EuclideanSpace.inner_single_left]
    have hfd : HasFDerivAt L
        ((InnerProductSpace.toDual ℝ (Euc 1)) (EuclideanSpace.single 0 (1 : ℝ))) z := by
      rw [hL]
      exact ((InnerProductSpace.toDual ℝ (Euc 1)) (EuclideanSpace.single 0 (1 : ℝ))).hasFDerivAt
    simpa using hfd.hasGradientAt.gradient
  have hz1 : ∀ ω, z₁ ω = -EuclideanSpace.single 0 (1 : ℝ) := fun ω ↦ by
    simp [z₁, hgrad]
  have hvar : (∫ ω, (z₁ ω 0 - ∫ ω', z₁ ω' 0 ∂μ) ^ 2 ∂μ) = 0 := by
    simp [hz1, integral_const]
  have hlead : (1 : ℝ) ^ 2 * (gradient L 0 0) ^ 2 = 1 := by
    simp [hgrad]
  refine ⟨hgrad, hz1, hvar, hlead, ?_⟩
  rw [hvar, hlead]
  norm_num

/-! ### 8. Smoothness of the Modified Loss in Appendix B (`appendix.tex:104`, `paper.tex:297`) -/

private lemma hasGradientAt_euc1_comp {g : ℝ → ℝ} {g' : ℝ} {x : Euc 1}
    (hg : HasDerivAt g g' (x 0)) :
    HasGradientAt (fun y : Euc 1 ↦ g (y 0)) (g' • EuclideanSpace.single 0 (1 : ℝ)) x := by
  let p : Euc 1 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  have hfd : HasFDerivAt (fun y : Euc 1 ↦ g (p y)) (g' • p) x :=
    hg.comp_hasFDerivAt x p.hasFDerivAt
  have hdual : g' • p =
      (InnerProductSpace.toDual ℝ (Euc 1)) (g' • EuclideanSpace.single 0 (1 : ℝ)) := by
    ext y
    simp [p, EuclideanSpace.inner_single_left]
  rw [hdual] at hfd
  simpa [p] using hfd.hasGradientAt

private lemma laplacian_euc1_of_grad {L : Euc 1 → ℝ} {g' : ℝ → ℝ} {g'' : ℝ → ℝ}
    (hgrad : ∀ x : Euc 1, gradient L x = g' (x 0) • EuclideanSpace.single 0 (1 : ℝ))
    (hderiv : ∀ t : ℝ, HasDerivAt g' (g'' t) t) (x : Euc 1) :
    Δ L x = g'' (x 0) := by
  let p : Euc 1 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  let e₀ : Euc 1 := EuclideanSpace.single 0 (1 : ℝ)
  have hfd : HasFDerivAt (gradient L) ((g'' (x 0) • p).smulRight e₀) x := by
    have hfun : gradient L = fun y : Euc 1 ↦ g' (p y) • e₀ := by
      ext y i
      simpa [p, e₀] using congrArg (fun v : Euc 1 ↦ v i) (hgrad y)
    rw [hfun]
    exact ((hderiv (x 0)).comp_hasFDerivAt x p.hasFDerivAt).smul_const e₀
  have hhess : TauCeti.hessianOperator L x = (g'' (x 0) • p).smulRight e₀ := by
    rw [← TauCeti.fderiv_gradient L x, hfd.fderiv]
  rw [laplacian_eq_trace_hessianOperator, hhess]
  let b : Module.Basis (Fin 1) ℝ (Euc 1) := (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis
  rw [LinearMap.trace_eq_matrix_trace ℝ b]
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_one, LinearMap.toMatrix_apply]
  have hb0 : b 0 = e₀ := by simp [b, e₀, EuclideanSpace.basisFun_apply]
  rw [hb0]
  change (b.repr (((g'' (x 0) • p).smulRight e₀) e₀)) 0 = g'' (x 0)
  simp [b, p, e₀, EuclideanSpace.basisFun_repr]

private lemma norm_iteratedFDeriv_euc1_sub_le {g : ℝ → ℝ} (hg : ContDiff ℝ 4 g)
    (x y : Euc 1) :
    ‖iteratedFDeriv ℝ 3 (fun z : Euc 1 ↦ g (z 0)) x -
        iteratedFDeriv ℝ 3 (fun z : Euc 1 ↦ g (z 0)) y‖ ≤
      |iteratedDeriv 3 g (x 0) - iteratedDeriv 3 g (y 0)| := by
  let p : Euc 1 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  have hcomp : (fun z : Euc 1 ↦ g (z 0)) = g ∘ p := rfl
  have h34 : (3 : WithTop ℕ∞) ≤ 4 := by norm_cast
  rw [hcomp, p.iteratedFDeriv_comp_right hg x h34, p.iteratedFDeriv_comp_right hg y h34]
  refine ContinuousMultilinearMap.opNorm_le_bound (abs_nonneg _) fun m ↦ ?_
  simp only [sub_apply, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod,
    iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, ← smul_sub, smul_eq_mul, Real.norm_eq_abs,
    abs_mul, mul_comm, Finset.abs_prod]
  have hprod : ∏ i : Fin 3, |p (m i)| ≤ ∏ i : Fin 3, ‖m i‖ := by
    gcongr with i
    simpa [p, Real.norm_eq_abs] using PiLp.norm_apply_le (m i) (0 : Fin 1)
  exact mul_le_mul_of_nonneg_left hprod (abs_nonneg _)

/-- **Counterexamples to the `β`-smoothness claim for `L̃` in Appendix B and Theorem 2.1**
(`appendix.tex:104`, `paper.tex:297`, `arXiv:2202.02831v1`):
1. `L₁(x) = 2 (x 0)^2` on `Euc 1` is nonnegative, `C^4`, has `1`-Lipschitz (identically zero)
   3rd derivative, and `4`-Lipschitz gradient, yet `∇ L̃₁ = ∇ L₁` is not `1`-Lipschitz.
2. `L₂(x) = (x 0)^4` on `Euc 1` is nonnegative, `C^4`, and has `24`-Lipschitz 3rd derivative, yet
   `∇ L̃₂` is not globally `M`-Lipschitz for any `M : ℝ≥0`. -/
theorem erratum_modifiedLoss_not_beta_smooth :
    (let L₁ : Euc 1 → ℝ := fun x ↦ 2 * (x 0) ^ 2
     (∀ x, 0 ≤ L₁ x) ∧
     ContDiff ℝ 4 L₁ ∧
     LipschitzWith 1 (iteratedFDeriv ℝ 3 L₁) ∧
     LipschitzWith 4 (gradient L₁) ∧
     ¬ LipschitzWith 1 (gradient (modifiedLoss L₁ 1))) ∧
    (let L₂ : Euc 1 → ℝ := fun x ↦ (x 0) ^ 4
     (∀ x, 0 ≤ L₂ x) ∧
     ContDiff ℝ 4 L₂ ∧
     LipschitzWith 24 (iteratedFDeriv ℝ 3 L₂) ∧
     ∀ M : ℝ≥0, ¬ LipschitzWith M (gradient (modifiedLoss L₂ 1))) := by
  dsimp only
  let p : Euc 1 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  let e₀ : Euc 1 := EuclideanSpace.single 0 (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  constructor
  · set L₁ : Euc 1 → ℝ := fun x ↦ 2 * (x 0) ^ 2
    have hnonneg : ∀ x, 0 ≤ L₁ x := fun x ↦ by positivity
    have hcd : ContDiff ℝ 4 L₁ := contDiff_const.mul (p.contDiff.pow 2)
    have hg1_cd : ContDiff ℝ 4 (fun t : ℝ ↦ 2 * t ^ 2) :=
      contDiff_const.mul (contDiff_id.pow 2)
    have hit3_g1 : ∀ t : ℝ, iteratedDeriv 3 (fun s : ℝ ↦ 2 * s ^ 2) t = 0 := by
      have hd1 : deriv (fun s : ℝ ↦ 2 * s ^ 2) = fun s ↦ 4 * s := by
        ext s; rw [((hasDerivAt_pow 2 s).const_mul (2 : ℝ)).deriv]; norm_num; ring
      have hd2 : deriv (fun s : ℝ ↦ 4 * s) = fun _ ↦ (4 : ℝ) := by
        ext s; simp
      intro t
      rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, hd1, hd2, deriv_const]
    have hlip3 : LipschitzWith 1 (iteratedFDeriv ℝ 3 L₁) := by
      refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      rw [dist_eq_norm]
      have hle := norm_iteratedFDeriv_euc1_sub_le hg1_cd x y
      rw [hit3_g1 (x 0), hit3_g1 (y 0), sub_self, abs_zero] at hle
      exact hle.trans (by positivity)
    have hgrad1 : ∀ x : Euc 1, gradient L₁ x = (4 * x 0) • e₀ := fun x ↦ by
      have h : HasDerivAt (fun t : ℝ ↦ 2 * t ^ 2) (4 * x 0) (x 0) := by
        convert (hasDerivAt_pow 2 (x 0)).const_mul (2 : ℝ) using 1
        ring
      exact (hasGradientAt_euc1_comp h).gradient
    have hlip_grad : LipschitzWith 4 (gradient L₁) := by
      refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      rw [dist_eq_norm, hgrad1 x, hgrad1 y, ← sub_smul, norm_smul, he₀_norm, mul_one,
        Real.norm_eq_abs, show 4 * x 0 - 4 * y 0 = 4 * (x - y) 0 by simp; ring, abs_mul,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), NNReal.coe_ofNat, dist_eq_norm]
      exact mul_le_mul_of_nonneg_left
        (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) (0 : Fin 1)) (by norm_num)
    have hlap1 : ∀ x : Euc 1, Δ L₁ x = 4 := fun x ↦
      laplacian_euc1_of_grad hgrad1
        (fun t ↦ by simpa using (hasDerivAt_id t).const_mul (4 : ℝ)) x
    have hgrad_mod1 : ∀ x : Euc 1, gradient (modifiedLoss L₁ 1) x = (4 * x 0) • e₀ := fun x ↦ by
      have hfun : modifiedLoss L₁ 1 = fun y : Euc 1 ↦ 2 * (y 0) ^ 2 + 2 := by
        ext y; rw [modifiedLoss_apply, hlap1 y]; simp only [L₁]; ring
      rw [hfun]
      have h : HasDerivAt (fun t : ℝ ↦ 2 * t ^ 2 + 2) (4 * x 0) (x 0) := by
        convert ((hasDerivAt_pow 2 (x 0)).const_mul (2 : ℝ)).add_const (2 : ℝ) using 1
        ring
      exact (hasGradientAt_euc1_comp h).gradient
    have hnot1 : ¬ LipschitzWith 1 (gradient (modifiedLoss L₁ 1)) := by
      intro hlip
      have hle := hlip.dist_le_mul e₀ 0
      rw [hgrad_mod1 e₀, hgrad_mod1 0, dist_eq_norm, dist_eq_norm, sub_zero] at hle
      have he0 : e₀ 0 = 1 := by simp [e₀]
      simp only [he0, PiLp.zero_apply, mul_one, mul_zero, zero_smul, sub_zero, norm_smul,
        he₀_norm, NNReal.coe_one, Real.norm_eq_abs] at hle
      norm_num at hle
    exact ⟨hnonneg, hcd, hlip3, hlip_grad, hnot1⟩
  · set L₂ : Euc 1 → ℝ := fun x ↦ (x 0) ^ 4
    have hnonneg : ∀ x, 0 ≤ L₂ x := fun x ↦ by positivity
    have hcd : ContDiff ℝ 4 L₂ := p.contDiff.pow 4
    have hg2_cd : ContDiff ℝ 4 (fun t : ℝ ↦ t ^ 4) := contDiff_id.pow 4
    have hit3_g2 : ∀ t : ℝ, iteratedDeriv 3 (fun s : ℝ ↦ s ^ 4) t = 24 * t := by
      have hd1 : deriv (fun s : ℝ ↦ s ^ 4) = fun s ↦ 4 * s ^ 3 := by
        ext s; simp [(hasDerivAt_pow 4 s).deriv]
      have hd2 : deriv (fun s : ℝ ↦ 4 * s ^ 3) = fun s ↦ 12 * s ^ 2 := by
        ext s; rw [((hasDerivAt_pow 3 s).const_mul (4 : ℝ)).deriv]; norm_num; ring
      have hd3 : deriv (fun s : ℝ ↦ 12 * s ^ 2) = fun s ↦ 24 * s := by
        ext s; rw [((hasDerivAt_pow 2 s).const_mul (12 : ℝ)).deriv]; norm_num; ring
      intro t
      rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, hd1, hd2, hd3]
    have hlip3 : LipschitzWith 24 (iteratedFDeriv ℝ 3 L₂) := by
      refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      rw [dist_eq_norm]
      have hle := norm_iteratedFDeriv_euc1_sub_le hg2_cd x y
      rw [hit3_g2 (x 0), hit3_g2 (y 0), show 24 * x 0 - 24 * y 0 = 24 * (x - y) 0 by simp; ring,
        abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 24)] at hle
      refine hle.trans ?_
      rw [NNReal.coe_ofNat, dist_eq_norm]
      exact mul_le_mul_of_nonneg_left
        (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) (0 : Fin 1)) (by norm_num)
    have hgrad2 : ∀ x : Euc 1, gradient L₂ x = (4 * (x 0) ^ 3) • e₀ := fun x ↦ by
      have h : HasDerivAt (fun t : ℝ ↦ t ^ 4) (4 * (x 0) ^ 3) (x 0) := by
        simpa using hasDerivAt_pow 4 (x 0)
      exact (hasGradientAt_euc1_comp h).gradient
    have hlap2 : ∀ x : Euc 1, Δ L₂ x = 12 * (x 0) ^ 2 := fun x ↦
      laplacian_euc1_of_grad (g'' := fun t ↦ 12 * t ^ 2) hgrad2
        (fun t ↦ by
          convert (hasDerivAt_pow 3 t).const_mul (4 : ℝ) using 1
          ring) x
    have hgrad_mod2 : ∀ x : Euc 1,
        gradient (modifiedLoss L₂ 1) x = (4 * (x 0) ^ 3 + 12 * x 0) • e₀ := fun x ↦ by
      have hfun : modifiedLoss L₂ 1 = fun y : Euc 1 ↦ (y 0) ^ 4 + 6 * (y 0) ^ 2 := by
        ext y; rw [modifiedLoss_apply, hlap2 y]; simp only [L₂]; ring
      rw [hfun]
      have h : HasDerivAt (fun t : ℝ ↦ t ^ 4 + 6 * t ^ 2) (4 * (x 0) ^ 3 + 12 * x 0) (x 0) := by
        convert (hasDerivAt_pow 4 (x 0)).add ((hasDerivAt_pow 2 (x 0)).const_mul (6 : ℝ)) using 1
        ring
      exact (hasGradientAt_euc1_comp h).gradient
    refine ⟨hnonneg, hcd, hlip3, fun M hlip ↦ ?_⟩
    set r : ℝ := (M : ℝ) + 1
    have hr_pos : 0 < r := by positivity
    have hle := hlip.dist_le_mul (r • e₀) 0
    rw [hgrad_mod2 (r • e₀), hgrad_mod2 0, dist_eq_norm, dist_eq_norm, sub_zero] at hle
    have hre0 : (r • e₀) 0 = r := by simp [e₀]
    simp only [hre0, PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, add_zero, zero_smul, sub_zero, norm_smul, he₀_norm, mul_one,
      Real.norm_eq_abs] at hle
    rw [abs_of_pos hr_pos, abs_of_pos (by positivity : 0 < 4 * r ^ 3 + 12 * r)] at hle
    have hfac : (4 * r ^ 2 + 12) * r ≤ (M : ℝ) * r := by linarith
    have hdiv : 4 * r ^ 2 + 12 ≤ (M : ℝ) := le_of_mul_le_mul_right hfac hr_pos
    nlinarith [M.coe_nonneg]

/-- **Counterexample showing an upper bound on `|σ|` is necessary in Theorem 2.1**
(`appendix.tex:95`, `paper.tex:299-301`, `arXiv:2202.02831v1`): on `L(x) = sin (x 0)` (`Euc 1`,
bounded below by `-1`, `C^4`, `1`-Lipschitz gradient, `1`-Lipschitz 3rd derivative) with `z₀ = 0`,
`ε = 1`, `c₁ = c₂ = 1`, `c₃ = 1 / 16`, for any `C_ε, C_σ : ℝ` independent of `σ`, there exist
`σ ≠ 0`, `η = 1 / σ^2` (satisfying `η * modifiedLossSmoothnessConst 1 1 1 σ ≤ 1`), and
`N = ⌈σ^2 / 16⌉ > 0` such that the expected average squared gradient norm of `modifiedLoss L σ`
strictly exceeds `C_ε * ε + C_σ * |σ|^3`. -/
theorem erratum_implicit_reg_unbounded_sigma :
    let L : Euc 1 → ℝ := fun x ↦ Real.sin (x 0)
    (∀ z, -1 ≤ L z) ∧
    ContDiff ℝ 4 L ∧
    LipschitzWith 1 (gradient L) ∧
    LipschitzWith 1 (iteratedFDeriv ℝ 3 L) ∧
    ∀ C_ε C_σ : ℝ, ∃ (σ η : ℝ) (N : ℕ),
      σ ≠ 0 ∧ 0 < N ∧
      1 * (1 / σ ^ 2) ≤ η ∧ η ≤ 1 * (1 / σ ^ 2) ∧
      η * (modifiedLossSmoothnessConst 1 1 1 σ : ℝ) ≤ 1 ∧
      (1 / 16 : ℝ) * σ ^ 2 / 1 ^ 2 ≤ (N : ℝ) ∧
      C_ε * 1 + C_σ * |σ| ^ 3 <
        ∫ ω, ((1 / (N : ℝ)) * ∑ n ∈ Finset.range N,
          ‖gradient (modifiedLoss L σ)
            (antiPgdZIterates L η 0 (fun k ↦ canonicalBernoulliNoise 1 σ k ω) n)‖ ^ 2)
          ∂canonicalBernoulliMeasure 1 := by
  dsimp only
  let L : Euc 1 → ℝ := fun x ↦ Real.sin (x 0)
  let p0 : Euc 1 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  let e₀ : Euc 1 := EuclideanSpace.single 0 (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hp0_fd : ∀ x : Euc 1, HasFDerivAt (fun y : Euc 1 ↦ y 0) p0 x := fun x ↦ by
    have hfun : (fun y : Euc 1 ↦ y 0) = p0 := by ext y; simp [p0]
    rw [hfun]; exact p0.hasFDerivAt
  have hL_bdd : ∀ z, -1 ≤ L z := fun z ↦ Real.neg_one_le_sin (z 0)
  have hL_smooth : ContDiff ℝ 4 L := Real.contDiff_sin.comp p0.contDiff
  have hgrad_eq : ∀ x : Euc 1, gradient L x = Real.cos (x 0) • e₀ := fun x ↦
    (hasGradientAt_euc1_comp (Real.hasDerivAt_sin (x 0))).gradient
  have hcos_lip : ∀ x y : Euc 1, |Real.cos (x 0) - Real.cos (y 0)| ≤ ‖x - y‖ := fun x y ↦
    (by simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul (x 0) (y 0) :
      |Real.cos (x 0) - Real.cos (y 0)| ≤ |x 0 - y 0|).trans <| by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 0
  have hL_lipGrad : LipschitzWith 1 (gradient L) := by
    rw [lipschitzWith_iff_dist_le_mul]; intro x y
    rw [dist_eq_norm, dist_eq_norm, hgrad_eq x, hgrad_eq y, ← sub_smul, norm_smul, he₀_norm,
      mul_one, Real.norm_eq_abs, NNReal.coe_one, one_mul]
    exact hcos_lip x y
  have hit2 : ∀ x u v : Euc 1,
      iteratedFDeriv ℝ 2 L x ![u, v] = (-Real.sin (x 0)) * (u 0 * v 0) := by
    intro x u v
    rw [iteratedFDeriv_two_eq_inner_fderiv_gradient (hL_smooth.of_le (by norm_num))]
    have hgrad_fd : HasFDerivAt (gradient L)
        (ContinuousLinearMap.smulRight p0 (EuclideanSpace.single (0 : Fin 1) (-Real.sin (x 0))))
        x := by
      have hfun : gradient L = fun y ↦ Real.cos (y 0) • e₀ := funext hgrad_eq
      rw [hfun]
      have hcos : HasFDerivAt (fun y : Euc 1 ↦ Real.cos (y 0)) ((-Real.sin (x 0)) • p0) x := by
        simpa [Function.comp_def] using
          HasDerivAt.comp_hasFDerivAt x (Real.hasDerivAt_cos (x 0)) (hp0_fd x)
      convert hcos.smul_const e₀ using 1
      ext w i; fin_cases i; simp [p0, e₀, EuclideanSpace.single, mul_comm]
    rw [hgrad_fd.fderiv]
    simp only [ContinuousLinearMap.smulRight_apply, inner_smul_left, RCLike.conj_to_real,
      EuclideanSpace.inner_single_left]
    change (u 0) * (-Real.sin (x 0) * v 0) = _; ring
  have hit3 : ∀ x : Euc 1, ∀ m : Fin 3 → Euc 1,
      iteratedFDeriv ℝ 3 L x m = (-Real.cos (x 0)) * (m 0 0 * m 1 0 * m 2 0) := by
    intro x m
    have hdiff2 := diff_iter2_of_contDiff (hL_smooth.of_le (by norm_num)) x
    rw [hdiff2.iteratedFDeriv_succ_apply_left']
    have htail : (fun y : Euc 1 ↦ iteratedFDeriv ℝ 2 L y (Fin.tail m)) =
        fun y ↦ (-Real.sin (y 0)) * (m 1 0 * m 2 0) := by
      ext y
      have hmt : Fin.tail m = ![m 1, m 2] := by ext k; fin_cases k <;> rfl
      rw [hmt, hit2 y (m 1) (m 2)]
    rw [htail]
    have hfd : HasFDerivAt (fun y : Euc 1 ↦ (-Real.sin (y 0)) * (m 1 0 * m 2 0))
        (((-Real.cos (x 0)) * (m 1 0 * m 2 0)) • p0) x := by
      simpa [Function.comp_def] using
        HasDerivAt.comp_hasFDerivAt x (((Real.hasDerivAt_sin (x 0)).neg).mul_const _) (hp0_fd x)
    rw [hfd.fderiv]
    change ((-Real.cos (x 0)) * (m 1 0 * m 2 0)) * (m 0 0) = _; ring
  have hL_lip3 : LipschitzWith 1 (iteratedFDeriv ℝ 3 L) := by
    rw [lipschitzWith_iff_dist_le_mul]; intro x y
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
    refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg (x - y)) fun m ↦ ?_
    simp only [sub_apply, hit3, Real.norm_eq_abs, Fin.prod_univ_three]
    have hfac : (-Real.cos (x 0)) * (m 0 0 * m 1 0 * m 2 0) -
        (-Real.cos (y 0)) * (m 0 0 * m 1 0 * m 2 0) =
        -(Real.cos (x 0) - Real.cos (y 0)) * (m 0 0 * m 1 0 * m 2 0) := by ring
    rw [hfac, abs_mul, abs_neg, abs_mul, abs_mul]
    have hm0 : |m 0 0| ≤ ‖m 0‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (m 0) 0
    have hm1 : |m 1 0| ≤ ‖m 1‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (m 1) 0
    have hm2 : |m 2 0| ≤ ‖m 2‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (m 2) 0
    have hprod : |m 0 0| * |m 1 0| * |m 2 0| ≤ ‖m 0‖ * ‖m 1‖ * ‖m 2‖ := by gcongr
    exact mul_le_mul (hcos_lip x y) hprod (by positivity) (norm_nonneg _)
  have hlap_sin : ∀ x : Euc 1, Δ L x = -Real.sin (x 0) := fun x ↦
    laplacian_euc1_of_grad (g' := fun t ↦ Real.cos t) (g'' := fun t ↦ -Real.sin t)
      hgrad_eq Real.hasDerivAt_cos x
  refine ⟨hL_bdd, hL_smooth, hL_lipGrad, hL_lip3, fun C_ε C_σ ↦ ?_⟩
  let M : ℝ := max C_ε 0 + max C_σ 0
  let σ : ℝ := max (128 * M + 10) 10
  let η : ℝ := 1 / σ ^ 2
  let N : ℕ := Nat.ceil (σ ^ 2 / 16)
  have hM_nn : 0 ≤ M := by positivity
  have hσ_ge : 10 ≤ σ := le_max_right _ _
  have hσ_pos : 0 < σ := by linarith
  have hσ_ne : σ ≠ 0 := hσ_pos.ne'
  have hσ_big : 128 * M + 10 ≤ σ := le_max_left _ _
  have hN_pos : 0 < N := Nat.ceil_pos.mpr (by positivity)
  have hN_ge : (1 / 16 : ℝ) * σ ^ 2 / 1 ^ 2 ≤ (N : ℝ) := by
    calc (1 / 16 : ℝ) * σ ^ 2 / 1 ^ 2 = σ ^ 2 / 16 := by ring
      _ ≤ (N : ℝ) := Nat.le_ceil _
  have hstep : η * (modifiedLossSmoothnessConst 1 1 1 σ : ℝ) ≤ 1 := by
    have h1 : (modifiedLossSmoothnessConst 1 1 1 σ : ℝ) = 1 + σ ^ 2 / 2 := by
      rw [modifiedLossSmoothnessConst_coe]; simp
    rw [h1]
    have hσ2 : 100 ≤ σ ^ 2 := by nlinarith
    have hdiv : (1 / σ ^ 2) * (1 + σ ^ 2 / 2) = 1 / σ ^ 2 + 1 / 2 := by
      field_simp [hσ_ne]
    change (1 / σ ^ 2) * (1 + σ ^ 2 / 2) ≤ 1
    rw [hdiv]
    have hle : 1 / σ ^ 2 ≤ 1 / 100 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hσ2
    linarith
  have hgrad_mod : ∀ z : Euc 1,
      gradient (modifiedLoss L σ) z = ((1 - σ ^ 2 / 2) * Real.cos (z 0)) • e₀ := fun z ↦ by
    have hfun : modifiedLoss L σ = fun y : Euc 1 ↦ (1 - σ ^ 2 / 2) * Real.sin (y 0) := by
      ext y; rw [modifiedLoss_apply, hlap_sin y]; simp only [L]; ring
    rw [hfun]
    have hderiv : HasDerivAt (fun t : ℝ ↦ (1 - σ ^ 2 / 2) * Real.sin t)
        ((1 - σ ^ 2 / 2) * Real.cos (z 0)) (z 0) :=
      (Real.hasDerivAt_sin (z 0)).const_mul _
    exact (hasGradientAt_euc1_comp hderiv).gradient
  have hiter_bound : ∀ (ξ : ℕ → Euc 1) (n : ℕ), ‖antiPgdZIterates L η 0 ξ n‖ ≤ (n : ℝ) * η := by
    intro ξ n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [antiPgdZIterates_succ]
      have hg_le : ‖gradient L (antiPgdZIterates L η 0 ξ n + ξ n)‖ ≤ 1 := by
        rw [hgrad_eq, norm_smul, he₀_norm, mul_one, Real.norm_eq_abs]
        exact Real.abs_cos_le_one _
      calc ‖antiPgdZIterates L η 0 ξ n - η • gradient L (antiPgdZIterates L η 0 ξ n + ξ n)‖
          ≤ ‖antiPgdZIterates L η 0 ξ n‖ +
              ‖η • gradient L (antiPgdZIterates L η 0 ξ n + ξ n)‖ := norm_sub_le _ _
        _ ≤ (n : ℝ) * η + η * 1 := by
            gcongr
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ η)]
            exact mul_le_mul_of_nonneg_left hg_le (by positivity)
        _ = ((n + 1 : ℕ) : ℝ) * η := by push_cast; ring
  have hpt_lb : ∀ ω, σ ^ 4 / 64 ≤ (1 / (N : ℝ)) * ∑ n ∈ Finset.range N,
      ‖gradient (modifiedLoss L σ)
        (antiPgdZIterates L η 0 (fun k ↦ canonicalBernoulliNoise 1 σ k ω) n)‖ ^ 2 := by
    intro ω
    have hterm : ∀ n ∈ Finset.range N, σ ^ 4 / 64 ≤ ‖gradient (modifiedLoss L σ)
        (antiPgdZIterates L η 0 (fun k ↦ canonicalBernoulliNoise 1 σ k ω) n)‖ ^ 2 := by
      intro n hn
      have hn_lt : (n : ℝ) < σ ^ 2 / 16 := Nat.lt_ceil.mp (Finset.mem_range.mp hn)
      let zn := antiPgdZIterates L η 0 (fun k ↦ canonicalBernoulliNoise 1 σ k ω) n
      have hzn0 : |zn 0| ≤ 1 / 16 := by
        have h1 : |zn 0| ≤ ‖zn‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le zn (0 : Fin 1)
        have h2 := hiter_bound (fun k ↦ canonicalBernoulliNoise 1 σ k ω) n
        have h3 : (n : ℝ) * η ≤ (σ ^ 2 / 16) * (1 / σ ^ 2) :=
          mul_le_mul_of_nonneg_right hn_lt.le (by positivity)
        have h4 : (σ ^ 2 / 16) * (1 / σ ^ 2) = 1 / 16 := by field_simp [hσ_ne]
        linarith
      have hcos : 1 / 2 ≤ Real.cos (zn 0) := by
        have hdiff : |Real.cos (zn 0) - 1| ≤ |zn 0| := by
          simpa [Real.dist_eq, Real.cos_zero] using Real.lipschitzWith_cos.dist_le_mul (zn 0) 0
        have hlow := (abs_le.mp (hdiff.trans hzn0)).1
        linarith
      have hcos2 : 1 / 4 ≤ (Real.cos (zn 0)) ^ 2 := by nlinarith
      have hcoef : σ ^ 2 / 4 ≤ -(1 - σ ^ 2 / 2) := by nlinarith
      have hcoef2 : σ ^ 4 / 16 ≤ (1 - σ ^ 2 / 2) ^ 2 := by
        have hsq : (σ ^ 2 / 4) ^ 2 ≤ (-(1 - σ ^ 2 / 2)) ^ 2 := by nlinarith
        linarith [show (σ ^ 2 / 4) ^ 2 = σ ^ 4 / 16 by ring,
          show (-(1 - σ ^ 2 / 2)) ^ 2 = (1 - σ ^ 2 / 2) ^ 2 by ring]
      rw [hgrad_mod zn, norm_smul, he₀_norm, mul_one, Real.norm_eq_abs, sq_abs, mul_pow]
      nlinarith
    have hsum : (N : ℝ) * (σ ^ 4 / 64) ≤ ∑ n ∈ Finset.range N, ‖gradient (modifiedLoss L σ)
        (antiPgdZIterates L η 0 (fun k ↦ canonicalBernoulliNoise 1 σ k ω) n)‖ ^ 2 := by
      calc (N : ℝ) * (σ ^ 4 / 64) = ∑ _n ∈ Finset.range N, (σ ^ 4 / 64) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum hterm
    have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN_pos).ne'
    calc σ ^ 4 / 64 = (1 / (N : ℝ)) * ((N : ℝ) * (σ ^ 4 / 64)) := by field_simp [hN_ne]
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by positivity)
  have hint_fn : Integrable (fun ω ↦ (1 / (N : ℝ)) * ∑ n ∈ Finset.range N,
      ‖gradient (modifiedLoss L σ)
        (antiPgdZIterates L η 0 (fun k ↦ canonicalBernoulliNoise 1 σ k ω) n)‖ ^ 2)
      (canonicalBernoulliMeasure 1) := by
    have hterm_meas : ∀ n : ℕ, Measurable (fun ω ↦ ‖gradient (modifiedLoss L σ)
        (antiPgdZIterates L η 0 (fun k ↦ canonicalBernoulliNoise 1 σ k ω) n)‖ ^ 2) := fun n ↦ by
      have hm := measurable_antiPgdZIterates hL_lipGrad.continuous
        (isSymmetricBernoulliNoise_canonical 1 σ) η 0 n
      have hcont : Continuous (fun z : Euc 1 ↦ ‖gradient (modifiedLoss L σ) z‖ ^ 2) := by
        have hg : Continuous (gradient (modifiedLoss L σ)) := by
          rw [show gradient (modifiedLoss L σ) =
              fun z ↦ ((1 - σ ^ 2 / 2) * Real.cos (z 0)) • e₀ from funext hgrad_mod]
          exact (continuous_const.mul (Real.continuous_cos.comp (p0.continuous))).smul
            continuous_const
        exact hg.norm.pow 2
      exact hcont.measurable.comp hm
    have hsum_meas : Measurable (fun ω ↦ (1 / (N : ℝ)) * ∑ n ∈ Finset.range N,
        ‖gradient (modifiedLoss L σ)
          (antiPgdZIterates L η 0 (fun k ↦ canonicalBernoulliNoise 1 σ k ω) n)‖ ^ 2) :=
      measurable_const.mul (Finset.measurable_sum _ fun n _ ↦ hterm_meas n)
    refine Integrable.of_bound hsum_meas.aestronglyMeasurable ((1 - σ ^ 2 / 2) ^ 2)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hterm_le : ∀ n ∈ Finset.range N, ‖gradient (modifiedLoss L σ)
        (antiPgdZIterates L η 0 (fun k ↦ canonicalBernoulliNoise 1 σ k ω) n)‖ ^ 2 ≤
        (1 - σ ^ 2 / 2) ^ 2 := fun n _ ↦ by
      rw [hgrad_mod, norm_smul, he₀_norm, mul_one, Real.norm_eq_abs, sq_abs, mul_pow]
      exact mul_le_of_le_one_right (sq_nonneg _) (Real.cos_sq_le_one _)
    have hsum_le : (1 / (N : ℝ)) * ∑ n ∈ Finset.range N, ‖gradient (modifiedLoss L σ)
        (antiPgdZIterates L η 0 (fun k ↦ canonicalBernoulliNoise 1 σ k ω) n)‖ ^ 2 ≤
        (1 - σ ^ 2 / 2) ^ 2 := by
      have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN_pos).ne'
      calc (1 / (N : ℝ)) * ∑ n ∈ Finset.range N, ‖gradient (modifiedLoss L σ)
              (antiPgdZIterates L η 0 (fun k ↦ canonicalBernoulliNoise 1 σ k ω) n)‖ ^ 2
          ≤ (1 / (N : ℝ)) * ∑ _n ∈ Finset.range N, (1 - σ ^ 2 / 2) ^ 2 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_le) (by positivity)
        _ = (1 / (N : ℝ)) * ((N : ℝ) * (1 - σ ^ 2 / 2) ^ 2) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ = (1 - σ ^ 2 / 2) ^ 2 := by field_simp [hN_ne]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))]
    exact hsum_le
  have hint_lb : σ ^ 4 / 64 ≤ ∫ ω, ((1 / (N : ℝ)) * ∑ n ∈ Finset.range N,
      ‖gradient (modifiedLoss L σ)
        (antiPgdZIterates L η 0 (fun k ↦ canonicalBernoulliNoise 1 σ k ω) n)‖ ^ 2)
      ∂canonicalBernoulliMeasure 1 := by
    calc σ ^ 4 / 64
        = ∫ _ω, (σ ^ 4 / 64) ∂canonicalBernoulliMeasure 1 := by simp
      _ ≤ _ := integral_mono (integrable_const _) hint_fn hpt_lb
  have hlt_strict : C_ε * 1 + C_σ * |σ| ^ 3 < σ ^ 4 / 64 := by
    have hCε : C_ε ≤ M := (le_max_left C_ε 0).trans (le_add_of_nonneg_right (le_max_right _ _))
    have hCσ : C_σ ≤ M := (le_max_left C_σ 0).trans (le_add_of_nonneg_left (le_max_right _ _))
    rw [abs_of_pos hσ_pos]
    have hσ3_pos : 0 < σ ^ 3 := pow_pos hσ_pos 3
    have h1 : C_ε * 1 + C_σ * σ ^ 3 ≤ M * σ ^ 3 + M * σ ^ 3 := by
      have hσ3_ge1 : 1 ≤ σ ^ 3 := by nlinarith
      nlinarith
    have h128 : 128 * M < σ := by linarith
    have h2 : 2 * M * σ ^ 3 < σ ^ 4 / 64 := by
      calc 2 * M * σ ^ 3 = (128 * M) * σ ^ 3 / 64 := by ring
        _ < σ * σ ^ 3 / 64 := by gcongr
        _ = σ ^ 4 / 64 := by ring
    linarith
  exact ⟨σ, η, N, hσ_ne, hN_pos, (one_mul _).le, (one_mul _).ge, hstep, hN_ge,
    hlt_strict.trans_le hint_lb⟩

end

end Papers.arxiv_2202_02831

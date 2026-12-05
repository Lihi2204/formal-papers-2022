module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dennis Nieman, Botond Szabo, Harry van
   Zanten, "Uncertainty quantification for sparse spectral variational approximations in
   Gaussian process regression", arXiv:2212.11031, https://arxiv.org/abs/2212.11031. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2212_11031.Defs
public import Papers.arxiv_2212_11031.MatrixBounds

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance

/-!
# Posterior Mean Estimation Error (Lemma `l:loss`)

Formalization of Section 3, Lemma `l:loss` (eqs. `e:F`, `e:convRate`, `def:bias:var`) and
Appendix A.6 (`sec:proof:loss`, eqs. `e:pzerodelta`, `e:scoreu`, `e:deltaleft`, `e:pdelta`,
`e:deltaleftbound`, `e:Omega`, `e:f0negl`) of Nieman, Szabo, and van Zanten (`arXiv:2212.11031`):

- **Population shrinkage operator**: `shrinkOp`, `shrinkOpFun`, `shrinkOp_ae_eq_shrinkOpFun`,
  `inner_shrinkOp_basis`, `norm_sq_sub_shrinkOp_eq_biasTerm` ($\|f_0 - F f_0\|^2 = B_n$),
  `norm_sq_shrinkOp_eq`, `norm_sq_shrinkOp_le`, `norm_sq_shrinkOp_le_nuWeight_zero_sq`,
  `norm_sq_sub_shrinkOp_le`.
- **Score equations and decomposition**: `scoreEq_varPostMeanCoeff` (`e:scoreu`), `empScoreOp`,
  `popScoreOp`, `empScoreOp_varPostMean_eq_zero`, `popScoreOp_shrinkOp_eq_zero`,
  `inner_varPostMean_sub_shrinkOp_eq`, `norm_sq_varPostMean_sub_shrinkOp_eq`, `empScoreResidualSq`,
  `norm_sq_varPostMean_sub_shrinkOp_le_decomp`.
- **Score residual variance & deterministic norm bounds**: `integral_empScoreResidualSq_le`,
  `norm_sq_varPostMean_le`, `norm_sq_varPostMean_le_nuWeight_zero_sq`.
- **Measurability, integrability, and main loss bounds**: `measurable_varPostMeanCoeff`,
  `measurable_varPostMean`, `integrable_norm_sq_varPostMean_sub`,
  `integrable_norm_sq_varPostMean_sub_shrinkOp`, `expected_norm_sq_varPostMean_sub_shrinkOp_le`
  (`e:pzerodelta`), `lemma_loss_general`, and `lemma_loss` (Lemma `l:loss`).
-/

public section

namespace Papers.arxiv_2212_11031

open MeasureTheory ProbabilityTheory Matrix InnerProductSpace Filter
open scoped InnerProductSpace BigOperators ENNReal NNReal Topology

section ShrinkageOperator

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

private lemma norm_sub_sq_le_two_mul {E : Type*} [SeminormedAddCommGroup E] (u v : E) :
    ‖u - v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  have h1 : ‖u - v‖ ^ 2 ≤ (‖u‖ + ‖v‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le u v) 2
  nlinarith [sq_nonneg (‖u‖ - ‖v‖)]

private lemma summable_inner_sq (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (g : Lp ℝ 2 μ) :
    Summable fun j : ℕ ↦ ⟪g, b j⟫_ℝ ^ 2 := by
  refine ((lp.memℓp (b.repr g)).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).congr
    fun j ↦ ?_
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [h2, Real.rpow_two, b.repr_apply_apply, real_inner_comm, Real.norm_eq_abs, sq_abs]

private lemma norm_sq_eq_tsum_inner_sq (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (g : Lp ℝ 2 μ) :
    ‖g‖ ^ 2 = ∑' j : ℕ, ⟪g, b j⟫_ℝ ^ 2 := by
  have htsum := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) (b.repr g)
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [h2, Real.rpow_two, b.repr.norm_map] at htsum
  rw [htsum]
  exact tsum_congr fun j ↦ by
    rw [Real.rpow_two, b.repr_apply_apply, real_inner_comm, Real.norm_eq_abs, sq_abs]

private lemma nuWeight_le_nuWeight_zero {lam : ℕ → ℝ} (hlam_anti : Antitone lam)
    (hlam_nn : ∀ j, 0 ≤ lam j) {σ : ℝ} (hσ : 0 < σ) (n j : ℕ) :
    nuWeight lam σ n j ≤ nuWeight lam σ n 0 := by
  have hdenj : 0 < σ ^ 2 + (n : ℝ) * lam j :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos hσ) (mul_nonneg (Nat.cast_nonneg n) (hlam_nn j))
  have hle : σ ^ 2 + (n : ℝ) * lam j ≤ σ ^ 2 + (n : ℝ) * lam 0 := by
    nlinarith [hlam_anti (Nat.zero_le j), Nat.cast_nonneg (α := ℝ) n]
  have h1 := one_sub_nuWeight hlam_nn hσ n j
  have h0 := one_sub_nuWeight hlam_nn hσ n 0
  linarith [div_le_div_of_nonneg_left (sq_nonneg σ) hdenj hle]

/-- Population shrinkage operator $F = \sum_{j < m} \nu_j \langle \cdot, \varphi_j\rangle
\varphi_j$ on $L^2(\mathcal{X}, \mu)$ (Appendix A.6, line 766). -/
noncomputable def shrinkOp (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (lam : ℕ → ℝ) (σ : ℝ)
    (n m : ℕ) (f : Lp ℝ 2 μ) : Lp ℝ 2 μ :=
  ∑ j ∈ Finset.range m, nuWeight lam σ n j • ⟪f, b j⟫_ℝ • b j

lemma shrinkOp_def (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (lam : ℕ → ℝ) (σ : ℝ)
    (n m : ℕ) (f : Lp ℝ 2 μ) :
    shrinkOp b lam σ n m f =
      ∑ j ∈ Finset.range m, nuWeight lam σ n j • ⟪f, b j⟫_ℝ • b j := by rfl

/-- Pointwise representative of the population shrinkage operator $F f(x) =
\sum_{j < m} \nu_j \langle f, \varphi_j\rangle \varphi_j(x)$. -/
noncomputable def shrinkOpFun (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (lam : ℕ → ℝ) (σ : ℝ)
    (φ : ℕ → X → ℝ) (n m : ℕ) (f : Lp ℝ 2 μ) (x : X) : ℝ :=
  ∑ j ∈ Finset.range m, nuWeight lam σ n j * ⟪f, b j⟫_ℝ * φ j x

lemma shrinkOpFun_def (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (lam : ℕ → ℝ) (σ : ℝ)
    (φ : ℕ → X → ℝ) (n m : ℕ) (f : Lp ℝ 2 μ) (x : X) :
    shrinkOpFun b lam σ φ n m f x =
      ∑ j ∈ Finset.range m, nuWeight lam σ n j * ⟪f, b j⟫_ℝ * φ j x := by rfl

/-- `shrinkOpFun` is a pointwise a.e. representative of `shrinkOp`. -/
theorem shrinkOp_ae_eq_shrinkOpFun (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (lam : ℕ → ℝ) (σ : ℝ)
    {φ : ℕ → X → ℝ} (hφ_ae : ∀ j, (b j : X → ℝ) =ᵐ[μ] φ j) (n m : ℕ) (f : Lp ℝ 2 μ) :
    (shrinkOp b lam σ n m f : X → ℝ) =ᵐ[μ] shrinkOpFun b lam σ φ n m f := by
  induction m with
  | zero =>
    simp only [shrinkOp_def, Finset.range_zero, Finset.sum_empty]
    exact (Lp.coeFn_zero ℝ 2 μ).trans (ae_of_all _ fun x ↦ by simp [shrinkOpFun_def])
  | succ k ih =>
    simp only [shrinkOp_def, Finset.sum_range_succ] at ih ⊢
    filter_upwards [Lp.coeFn_add (∑ j ∈ Finset.range k, nuWeight lam σ n j • ⟪f, b j⟫_ℝ • b j)
      (nuWeight lam σ n k • ⟪f, b k⟫_ℝ • b k), ih,
      Lp.coeFn_smul (nuWeight lam σ n k) (⟪f, b k⟫_ℝ • b k),
      Lp.coeFn_smul ⟪f, b k⟫_ℝ (b k), hφ_ae k] with x hx1 hx2 hx3 hx4 hx5
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx1 hx3 hx4
    rw [hx1, hx2, hx3, hx4, hx5, shrinkOpFun_def, shrinkOpFun_def, Finset.sum_range_succ, mul_assoc]

/-- Inner product of `shrinkOp` with a basis element `b j`. -/
theorem inner_shrinkOp_basis (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (lam : ℕ → ℝ) (σ : ℝ)
    (n m : ℕ) (f : Lp ℝ 2 μ) (j : ℕ) :
    ⟪shrinkOp b lam σ n m f, b j⟫_ℝ = if j < m then nuWeight lam σ n j * ⟪f, b j⟫_ℝ else 0 := by
  rw [shrinkOp_def, sum_inner]
  have horth : ∀ k : ℕ, ⟪nuWeight lam σ n k • ⟪f, b k⟫_ℝ • b k, b j⟫_ℝ =
      if k = j then nuWeight lam σ n k * ⟪f, b k⟫_ℝ else 0 := fun k ↦ by
    rw [inner_smul_left, inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real,
      orthonormal_iff_ite.mp b.orthonormal k j]
    split_ifs <;> ring
  simp_rw [horth]
  split_ifs with h
  · rw [Finset.sum_eq_single j (fun k _ hk ↦ by simp [hk])
      (fun habs ↦ absurd (Finset.mem_range.mpr h) habs)]
    simp
  · refine Finset.sum_eq_zero fun k hk ↦ ?_
    simp [show k ≠ j from fun e ↦ h (e ▸ Finset.mem_range.mp hk)]

/-- Exact bias identity (Appendix A.6, line 768): $\|f_0 - F f_0\|^2 = B_n$. -/
theorem norm_sq_sub_shrinkOp_eq_biasTerm (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (lam : ℕ → ℝ) (σ : ℝ)
    (n m : ℕ) (f₀ : Lp ℝ 2 μ) :
    ‖f₀ - shrinkOp b lam σ n m f₀‖ ^ 2 = biasTerm b lam σ n m f₀ := by
  rw [norm_sq_eq_tsum_inner_sq b, biasTerm_def]
  have hterm : ∀ j : ℕ, ⟪f₀ - shrinkOp b lam σ n m f₀, b j⟫_ℝ ^ 2 =
      (if j < m then (1 - nuWeight lam σ n j) ^ 2 * ⟪f₀, b j⟫_ℝ ^ 2 else 0) +
        (if m ≤ j then ⟪f₀, b j⟫_ℝ ^ 2 else 0) := fun j ↦ by
    rw [inner_sub_left, inner_shrinkOp_basis]
    by_cases h : j < m
    · simp only [h, not_le.mpr h, ↓reduceIte, add_zero]; ring
    · simp [h, not_lt.mp h]
  simp_rw [hterm]
  rw [Summable.tsum_add
    (summable_of_ne_finset_zero (s := Finset.range m) fun j hj ↦ by simp_all)
    (Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
      (fun j ↦ by split_ifs <;> [exact le_rfl; exact sq_nonneg _]) (summable_inner_sq b f₀))]
  congr 1; rw [tsum_eq_sum (s := Finset.range m) fun j hj ↦ by simp_all]
  exact Finset.sum_congr rfl fun j hj ↦ by simp [Finset.mem_range.mp hj]

/-- Squared $L^2$ norm of `shrinkOp`: $\|F f_0\|^2 = \sum_{j < m} \nu_j^2
\langle f_0, \varphi_j\rangle^2$. -/
theorem norm_sq_shrinkOp_eq (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (lam : ℕ → ℝ) (σ : ℝ)
    (n m : ℕ) (f₀ : Lp ℝ 2 μ) :
    ‖shrinkOp b lam σ n m f₀‖ ^ 2 =
      ∑ j ∈ Finset.range m, (nuWeight lam σ n j) ^ 2 * ⟪f₀, b j⟫_ℝ ^ 2 := by
  rw [norm_sq_eq_tsum_inner_sq b]
  have hterm : ∀ j : ℕ, ⟪shrinkOp b lam σ n m f₀, b j⟫_ℝ ^ 2 =
      if j < m then (nuWeight lam σ n j) ^ 2 * ⟪f₀, b j⟫_ℝ ^ 2 else 0 := fun j ↦ by
    rw [inner_shrinkOp_basis]; split_ifs <;> [ring; simp]
  simp_rw [hterm]; rw [tsum_eq_sum (s := Finset.range m) fun j hj ↦ by simp_all]
  exact Finset.sum_congr rfl fun j hj ↦ by simp [Finset.mem_range.mp hj]

/-- Contraction bound $\|F f_0\|^2 \le \|f_0\|^2$ (Appendix A.6, line 852). -/
theorem norm_sq_shrinkOp_le (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) {lam : ℕ → ℝ}
    (hlam : ∀ j, 0 ≤ lam j) (σ : ℝ) (n m : ℕ) (f₀ : Lp ℝ 2 μ) :
    ‖shrinkOp b lam σ n m f₀‖ ^ 2 ≤ ‖f₀‖ ^ 2 := by
  rw [norm_sq_shrinkOp_eq, norm_sq_eq_tsum_inner_sq b]
  refine (Finset.sum_le_sum fun j _ ↦ mul_le_of_le_one_left (sq_nonneg _)
    (by nlinarith [nuWeight_nonneg hlam σ n j, nuWeight_le_one hlam σ n j])).trans
    ((summable_inner_sq b f₀).sum_le_tsum (Finset.range m) fun _ _ ↦ sq_nonneg _)

/-- Sharper shrinkage bound $\|F f_0\|^2 \le \nu_0^2 \|f_0\|^2$ when `lam` is antitone. -/
theorem norm_sq_shrinkOp_le_nuWeight_zero_sq (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) {lam : ℕ → ℝ}
    (hlam_anti : Antitone lam) (hlam_nn : ∀ j, 0 ≤ lam j) {σ : ℝ} (hσ : 0 < σ)
    (n m : ℕ) (f₀ : Lp ℝ 2 μ) :
    ‖shrinkOp b lam σ n m f₀‖ ^ 2 ≤ (nuWeight lam σ n 0) ^ 2 * ‖f₀‖ ^ 2 := by
  rw [norm_sq_shrinkOp_eq, norm_sq_eq_tsum_inner_sq b]
  calc ∑ j ∈ Finset.range m, (nuWeight lam σ n j) ^ 2 * ⟪f₀, b j⟫_ℝ ^ 2
      ≤ ∑ j ∈ Finset.range m, (nuWeight lam σ n 0) ^ 2 * ⟪f₀, b j⟫_ℝ ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (nuWeight_nonneg hlam_nn σ n j)
            (nuWeight_le_nuWeight_zero hlam_anti hlam_nn hσ n j) 2) (sq_nonneg _)
    _ = (nuWeight lam σ n 0) ^ 2 * ∑ j ∈ Finset.range m, ⟪f₀, b j⟫_ℝ ^ 2 := (Finset.mul_sum ..).symm
    _ ≤ (nuWeight lam σ n 0) ^ 2 * ∑' j : ℕ, ⟪f₀, b j⟫_ℝ ^ 2 := mul_le_mul_of_nonneg_left
        ((summable_inner_sq b f₀).sum_le_tsum (Finset.range m) fun _ _ ↦ sq_nonneg _) (sq_nonneg _)

/-- The shrinkage residual satisfies $\|f_0 - F f_0\|^2 \le \|f_0\|^2$. -/
theorem norm_sq_sub_shrinkOp_le (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) {lam : ℕ → ℝ}
    (hlam : ∀ j, 0 ≤ lam j) (σ : ℝ) (n m : ℕ) (f₀ : Lp ℝ 2 μ) :
    ‖f₀ - shrinkOp b lam σ n m f₀‖ ^ 2 ≤ ‖f₀‖ ^ 2 := by
  rw [norm_sq_eq_tsum_inner_sq b (f₀ - shrinkOp b lam σ n m f₀), norm_sq_eq_tsum_inner_sq b f₀]
  refine (summable_inner_sq b _).tsum_le_tsum (fun j ↦ ?_) (summable_inner_sq b f₀)
  rw [inner_sub_left, inner_shrinkOp_basis]; split_ifs
  · have hsq : (1 - nuWeight lam σ n j) ^ 2 ≤ 1 := by
      nlinarith [nuWeight_nonneg hlam σ n j, nuWeight_le_one hlam σ n j]
    have heq : (⟪f₀, b j⟫_ℝ - nuWeight lam σ n j * ⟪f₀, b j⟫_ℝ) ^ 2 =
        (1 - nuWeight lam σ n j) ^ 2 * ⟪f₀, b j⟫_ℝ ^ 2 := by ring
    rw [heq]; exact mul_le_of_le_one_left (sq_nonneg _) hsq
  · simp

end ShrinkageOperator

section ScoreEquationsAndDecomposition

variable {X : Type*}

/-- Score equation for the variational posterior mean coefficients (eq. `e:scoreu`, line 777),
valid for all nonnegative $\lambda_j \ge 0$ without inverting $\Lambda$. -/
theorem scoreEq_varPostMeanCoeff {lam : ℕ → ℝ} (hlam : ∀ j, 0 ≤ lam j) {σ : ℝ} (hσ : 0 < σ)
    (φ : ℕ → X → ℝ) {n : ℕ} (m : ℕ) (x : Fin n → X) (y : Fin n → ℝ) (j : Fin m) :
    let Φ := designMatrix φ m x
    let θ := varPostMeanCoeff lam σ φ m x y
    σ ^ 2 * θ j + lam j.1 * ((Φᵀ *ᵥ (Φ *ᵥ θ)) j) = lam j.1 * ((Φᵀ *ᵥ y) j) := by
  intro Φ θ
  let D : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal fun k : Fin m ↦ Real.sqrt (lam k.1)
  let A : Matrix (Fin m) (Fin m) ℝ := 1 + σ⁻¹ ^ 2 • (D * (Φᵀ * Φ) * D)
  let w : Fin m → ℝ := D *ᵥ (Φᵀ *ᵥ y)
  let v : Fin m → ℝ := σ⁻¹ ^ 2 • (A⁻¹ *ᵥ w)
  have hA_mul : A * A⁻¹ = 1 := A.mul_nonsing_inv
    (isUnit_iff_ne_zero.mpr (posDef_one_add_scaled_gram lam σ φ m x).det_pos.ne')
  have hθ_eq : θ = D *ᵥ v := by
    simp only [θ, v, w, varPostMeanCoeff_def, varCovMatrix_def, D, A, Φ, Matrix.mulVec_smul,
      Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hAv : A *ᵥ v = σ⁻¹ ^ 2 • w := by
    simp only [v, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hA_mul, Matrix.one_mulVec]
  have hDD : D * D = Matrix.diagonal fun k : Fin m ↦ lam k.1 := by
    rw [Matrix.diagonal_mul_diagonal]; congr 1; ext k; exact Real.mul_self_sqrt (hlam k.1)
  have hexp : A *ᵥ v = v + σ⁻¹ ^ 2 • (D *ᵥ (Φᵀ *ᵥ (Φ *ᵥ (D *ᵥ v)))) := by
    simp only [A, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
  have hDAv_lhs : D *ᵥ (A *ᵥ v) = θ + σ⁻¹ ^ 2 • ((D * D) *ᵥ (Φᵀ *ᵥ (Φ *ᵥ θ))) := by
    have hstep : D *ᵥ (σ⁻¹ ^ 2 • (D *ᵥ (Φᵀ *ᵥ (Φ *ᵥ (D *ᵥ v))))) =
        σ⁻¹ ^ 2 • ((D * D) *ᵥ (Φᵀ *ᵥ (Φ *ᵥ θ))) := by
      rw [← hθ_eq, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
    rw [hexp, Matrix.mulVec_add, hstep, ← hθ_eq]
  have hDAv_rhs : D *ᵥ (A *ᵥ v) = σ⁻¹ ^ 2 • ((D * D) *ᵥ (Φᵀ *ᵥ y)) := by
    rw [hAv, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
  have hcoord := congrFun (hDAv_lhs.symm.trans hDAv_rhs) j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hDD, Matrix.mulVec_diagonal] at hcoord
  calc σ ^ 2 * θ j + lam j.1 * (Φᵀ *ᵥ (Φ *ᵥ θ)) j
      = σ ^ 2 * (θ j + σ⁻¹ ^ 2 * (lam j.1 * (Φᵀ *ᵥ (Φ *ᵥ θ)) j)) := by field_simp [hσ.ne']
    _ = σ ^ 2 * (σ⁻¹ ^ 2 * (lam j.1 * (Φᵀ *ᵥ y) j)) := by rw [hcoord]
    _ = lam j.1 * (Φᵀ *ᵥ y) j := by field_simp [hσ.ne']

variable [MeasurableSpace X] {μ : Measure X}

/-- Empirical score operator $\hat{S}_n$ on $L^2(\mathcal{X}, \mu)$ (Appendix A.6, line 782),
evaluating functions in $\mathbb{H}_m$ through their spectral basis coordinates. -/
noncomputable def empScoreOp (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (lam : ℕ → ℝ) (σ : ℝ)
    (φ : ℕ → X → ℝ) {n : ℕ} (m : ℕ) (x : Fin n → X) (y : Fin n → ℝ) (g : Lp ℝ 2 μ) :
    Lp ℝ 2 μ :=
  (∑ j ∈ Finset.range m,
      (((n : ℝ)⁻¹ * ∑ i : Fin n,
          (y i - ∑ k ∈ Finset.range m, ⟪g, b k⟫_ℝ * φ k (x i)) * φ j (x i)) * lam j) • b j) -
    (σ ^ 2 / (n : ℝ)) • g

lemma empScoreOp_def (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (lam : ℕ → ℝ) (σ : ℝ)
    (φ : ℕ → X → ℝ) {n : ℕ} (m : ℕ) (x : Fin n → X) (y : Fin n → ℝ) (g : Lp ℝ 2 μ) :
    empScoreOp b lam σ φ m x y g =
      (∑ j ∈ Finset.range m,
          (((n : ℝ)⁻¹ * ∑ i : Fin n,
              (y i - ∑ k ∈ Finset.range m, ⟪g, b k⟫_ℝ * φ k (x i)) * φ j (x i)) * lam j) •
            b j) -
        (σ ^ 2 / (n : ℝ)) • g := by rfl

/-- Population score operator $S_n$ on $L^2(\mathcal{X}, \mu)$ (Appendix A.6, line 784). -/
noncomputable def popScoreOp (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (lam : ℕ → ℝ) (σ : ℝ)
    (n m : ℕ) (f₀ g : Lp ℝ 2 μ) : Lp ℝ 2 μ :=
  (∑ j ∈ Finset.range m, (⟪f₀ - g, b j⟫_ℝ * lam j) • b j) - (σ ^ 2 / (n : ℝ)) • g

lemma popScoreOp_def (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (lam : ℕ → ℝ) (σ : ℝ)
    (n m : ℕ) (f₀ g : Lp ℝ 2 μ) :
    popScoreOp b lam σ n m f₀ g =
      (∑ j ∈ Finset.range m, (⟪f₀ - g, b j⟫_ℝ * lam j) • b j) - (σ ^ 2 / (n : ℝ)) • g := by rfl

/-- The variational posterior mean is a root of the empirical score operator:
$\hat{S}_n(\hat{f}_m^{\mathrm{v}}) = 0$ (Appendix A.6, line 783). -/
theorem empScoreOp_varPostMean_eq_zero (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) {lam : ℕ → ℝ}
    (hlam : ∀ j, 0 ≤ lam j) {σ : ℝ} (hσ : 0 < σ) (φ : ℕ → X → ℝ)
    {n : ℕ} (m : ℕ) (x : Fin n → X) (y : Fin n → ℝ) :
    empScoreOp b lam σ φ m x y (varPostMean b lam σ φ m x y) = 0 := by
  let Φ := designMatrix φ m x
  let θ := varPostMeanCoeff lam σ φ m x y
  have heval : ∀ i : Fin n,
      (∑ k ∈ Finset.range m, ⟪varPostMean b lam σ φ m x y, b k⟫_ℝ * φ k (x i)) =
        (Φ *ᵥ θ) i := fun i ↦ by
    rw [← Fin.sum_univ_eq_sum_range _ m]
    simp only [Φ, θ, Matrix.mulVec, dotProduct, designMatrix_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [inner_varPostMean_basis, dite_eq_left k.2, mul_comm]
  rw [empScoreOp_def, sub_eq_zero]
  conv_rhs => rw [varPostMean_def]
  rw [Finset.smul_sum, ← Fin.sum_univ_eq_sum_range _ m]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_smul]; congr 1
  have hsum_eq :
      ∑ i : Fin n,
        (y i - ∑ k ∈ Finset.range m, ⟪varPostMean b lam σ φ m x y, b k⟫_ℝ * φ k (x i)) *
          φ j.1 (x i) =
      (Φᵀ *ᵥ y) j - (Φᵀ *ᵥ (Φ *ᵥ θ)) j := by
    simp_rw [heval, sub_mul, Finset.sum_sub_distrib]
    congr 1 <;>
    · simp only [Φ, Matrix.mulVec, dotProduct, Matrix.transpose_apply, designMatrix_apply]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hsum_eq]
  have hsc := scoreEq_varPostMeanCoeff hlam hσ φ m x y j
  dsimp only [Φ, θ] at hsc ⊢
  calc (n : ℝ)⁻¹ * ((Φᵀ *ᵥ y) j - (Φᵀ *ᵥ (Φ *ᵥ θ)) j) * lam j.1
      = (n : ℝ)⁻¹ * (lam j.1 * (Φᵀ *ᵥ y) j - lam j.1 * (Φᵀ *ᵥ (Φ *ᵥ θ)) j) := by ring
    _ = (n : ℝ)⁻¹ * (σ ^ 2 * θ j) := by congr 1; linarith
    _ = σ ^ 2 / (n : ℝ) * θ j := by ring

/-- The population shrinkage function $F f_0$ is a root of the population score operator:
$S_n(F f_0) = 0$ (Appendix A.6, line 784). -/
theorem popScoreOp_shrinkOp_eq_zero (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) {lam : ℕ → ℝ}
    (hlam : ∀ j, 0 ≤ lam j) {σ : ℝ} (hσ : 0 < σ) {n : ℕ} (hn : 0 < n) (m : ℕ)
    (f₀ : Lp ℝ 2 μ) :
    popScoreOp b lam σ n m f₀ (shrinkOp b lam σ n m f₀) = 0 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [popScoreOp_def, sub_eq_zero]
  conv_rhs => rw [shrinkOp_def]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [smul_smul, smul_smul]; congr 1
  rw [inner_sub_left, inner_shrinkOp_basis, ite_eq_left (Finset.mem_range.mp hj)]
  have hden : 0 < σ ^ 2 + (n : ℝ) * lam j :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos hσ) (mul_nonneg hn_pos.le (hlam j))
  have h2 : (1 - nuWeight lam σ n j) * lam j = σ ^ 2 / (n : ℝ) * nuWeight lam σ n j := by
    rw [one_sub_nuWeight hlam hσ n j, nuWeight_def]; field_simp [hn_pos.ne', hden.ne']
  calc (⟪f₀, b j⟫_ℝ - nuWeight lam σ n j * ⟪f₀, b j⟫_ℝ) * lam j
      = ((1 - nuWeight lam σ n j) * lam j) * ⟪f₀, b j⟫_ℝ := by ring
    _ = σ ^ 2 / (n : ℝ) * nuWeight lam σ n j * ⟪f₀, b j⟫_ℝ := by rw [h2]

/-- Exact coordinate decomposition of $\Delta f_0 = \hat{f}_m^{\mathrm{v}} - F f_0$
(Appendix A.6, lines 786--819), valid for all nonnegative $\lambda_j \ge 0$ without dividing by
$\lambda_j$ or $\nu_j$. -/
theorem inner_varPostMean_sub_shrinkOp_eq (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) {lam : ℕ → ℝ}
    (hlam : ∀ j, 0 ≤ lam j) {σ : ℝ} (hσ : 0 < σ) (φ : ℕ → X → ℝ)
    {n : ℕ} (hn : 0 < n) (m : ℕ) (f₀ : Lp ℝ 2 μ) (x : Fin n → X) (y : Fin n → ℝ)
    (j : Fin m) :
    ⟪varPostMean b lam σ φ m x y - shrinkOp b lam σ n m f₀, b j.1⟫_ℝ =
      nuWeight lam σ n j.1 *
        ((n : ℝ)⁻¹ * (∑ i : Fin n, (y i - shrinkOpFun b lam σ φ n m f₀ (x i)) * φ j.1 (x i)) -
          ⟪f₀ - shrinkOp b lam σ n m f₀, b j.1⟫_ℝ) -
      nuWeight lam σ n j.1 *
        ∑ k : Fin m,
          ⟪varPostMean b lam σ φ m x y - shrinkOp b lam σ n m f₀, b k.1⟫_ℝ *
            gramErr φ m x j k := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hden : 0 < σ ^ 2 + (n : ℝ) * lam j.1 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos hσ) (mul_nonneg hn_pos.le (hlam j.1))
  let Φ := designMatrix φ m x
  let θ := varPostMeanCoeff lam σ φ m x y
  let c : Fin m → ℝ := fun k ↦ ⟪f₀, b k.1⟫_ℝ
  let ν : Fin m → ℝ := fun k ↦ nuWeight lam σ n k.1
  let δ : Fin m → ℝ := fun k ↦ θ k - ν k * c k
  let S₁ : ℝ := ∑ i : Fin n, (y i - shrinkOpFun b lam σ φ n m f₀ (x i)) * φ j.1 (x i)
  let S₂ : ℝ := ∑ i : Fin n,
    (varPostMeanFun lam σ φ m x y (x i) - shrinkOpFun b lam σ φ n m f₀ (x i)) * φ j.1 (x i)
  have hδ : ∀ k : Fin m,
      ⟪varPostMean b lam σ φ m x y - shrinkOp b lam σ n m f₀, b k.1⟫_ℝ = δ k := fun k ↦ by
    rw [inner_sub_left, inner_varPostMean_basis, dite_eq_left k.2, inner_shrinkOp_basis,
      ite_eq_left k.2]
  have hsub_f₀ : ⟪f₀ - shrinkOp b lam σ n m f₀, b j.1⟫_ℝ = c j - ν j * c j := by
    rw [inner_sub_left, inner_shrinkOp_basis, ite_eq_left j.2]
  have hsum_gram : ∑ k : Fin m, δ k * gramErr φ m x j k = (n : ℝ)⁻¹ * S₂ - δ j := by
    have hsplit : ∀ k : Fin m, δ k * gramErr φ m x j k =
        (n : ℝ)⁻¹ * (∑ i : Fin n, (δ k * φ k.1 (x i)) * φ j.1 (x i)) -
          if j = k then δ k else 0 := fun k ↦ by
      rw [gramErr_apply, mul_sub]; congr 1
      · rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      · split_ifs <;> ring
    simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum]; congr 1
    · congr 1; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_mul, varPostMeanFun_def, shrinkOpFun_def,
        ← Fin.sum_univ_eq_sum_range _ m, ← Finset.sum_sub_distrib]
      congr 1; exact Finset.sum_congr rfl fun k _ ↦ by simp only [δ, ν, c, θ]; ring
    · rw [Finset.sum_eq_single j (fun k _ hk ↦ by simp [Ne.symm hk])
        (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
  have hdiff_sum : S₁ - S₂ = (Φᵀ *ᵥ y) j - (Φᵀ *ᵥ (Φ *ᵥ θ)) j := by
    have hΦy : (Φᵀ *ᵥ y) j = ∑ i : Fin n, y i * φ j.1 (x i) := by
      simp only [Φ, Matrix.mulVec, dotProduct, Matrix.transpose_apply, designMatrix_apply]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    have hΦθ : (Φᵀ *ᵥ (Φ *ᵥ θ)) j =
        ∑ i : Fin n, varPostMeanFun lam σ φ m x y (x i) * φ j.1 (x i) := by
      simp only [Φ, Matrix.mulVec, dotProduct, Matrix.transpose_apply, designMatrix_apply,
        varPostMeanFun_def]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_comm]; congr 1; exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    rw [hΦy, hΦθ, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  simp_rw [hδ]; rw [hsub_f₀, hsum_gram]
  change δ j = ν j * ((n : ℝ)⁻¹ * S₁ - (c j - ν j * c j)) - ν j * ((n : ℝ)⁻¹ * S₂ - δ j)
  have hnu_mul : (σ ^ 2 + (n : ℝ) * lam j.1) * ν j = (n : ℝ) * lam j.1 := by
    simp only [ν, nuWeight_def]; exact mul_div_cancel₀ _ hden.ne'
  refine mul_left_cancel₀ hden.ne' ?_
  have hmul_rhs : (σ ^ 2 + (n : ℝ) * lam j.1) *
        (ν j * ((n : ℝ)⁻¹ * S₁ - (c j - ν j * c j)) - ν j * ((n : ℝ)⁻¹ * S₂ - δ j)) =
      lam j.1 * ((Φᵀ *ᵥ y) j - (Φᵀ *ᵥ (Φ *ᵥ θ)) j) + (n : ℝ) * lam j.1 * (θ j - c j) := by
    have h1 : (σ ^ 2 + (n : ℝ) * lam j.1) *
          (ν j * ((n : ℝ)⁻¹ * S₁ - (c j - ν j * c j)) - ν j * ((n : ℝ)⁻¹ * S₂ - δ j)) =
        ((σ ^ 2 + (n : ℝ) * lam j.1) * ν j) * ((n : ℝ)⁻¹ * (S₁ - S₂) + (θ j - c j)) := by
      simp only [δ]; ring
    rw [h1, hnu_mul, hdiff_sum]; field_simp [hn_pos.ne']
  have hmul_lhs : (σ ^ 2 + (n : ℝ) * lam j.1) * δ j =
      σ ^ 2 * θ j + (n : ℝ) * lam j.1 * (θ j - c j) := by
    calc (σ ^ 2 + (n : ℝ) * lam j.1) * (θ j - ν j * c j)
        = σ ^ 2 * θ j + (n : ℝ) * lam j.1 * θ j - ((σ ^ 2 + (n : ℝ) * lam j.1) * ν j) * c j := by
            ring
      _ = _ := by rw [hnu_mul]; ring
  rw [hmul_lhs, hmul_rhs]
  have hsc := scoreEq_varPostMeanCoeff hlam hσ φ m x y j; dsimp only [Φ, θ] at hsc ⊢; linarith

/-- Squared $L^2$ norm of $\Delta f_0 = \hat{f}_m^{\mathrm{v}} - F f_0$ equals the sum of its
first `m` squared basis coordinates. -/
theorem norm_sq_varPostMean_sub_shrinkOp_eq (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (lam : ℕ → ℝ)
    (σ : ℝ) (φ : ℕ → X → ℝ) {n : ℕ} (m : ℕ) (f₀ : Lp ℝ 2 μ) (x : Fin n → X) (y : Fin n → ℝ) :
    ‖varPostMean b lam σ φ m x y - shrinkOp b lam σ n m f₀‖ ^ 2 =
      ∑ j : Fin m, ⟪varPostMean b lam σ φ m x y - shrinkOp b lam σ n m f₀, b j.1⟫_ℝ ^ 2 := by
  rw [norm_sq_eq_tsum_inner_sq b, tsum_eq_sum (s := Finset.range m) fun j hj ↦ by
      have hnot : ¬ j < m := by simpa using hj
      rw [inner_sub_left, inner_varPostMean_basis, dite_eq_right hnot, inner_shrinkOp_basis,
        ite_eq_right hnot, sub_self, zero_pow (by norm_num)],
    ← Fin.sum_univ_eq_sum_range _ m]

/-- First squared residual term $\|F T^{-1} \hat{S}_n(F f_0)\|^2$ appearing in eqs. (788) and (806)
of `variationalUQ.tex`. -/
noncomputable def empScoreResidualSq (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (lam : ℕ → ℝ) (σ : ℝ)
    (φ : ℕ → X → ℝ) {n : ℕ} (m : ℕ) (f₀ : Lp ℝ 2 μ) (x : Fin n → X) (y : Fin n → ℝ) : ℝ :=
  ∑ j : Fin m, (nuWeight lam σ n j.1) ^ 2 *
    ((n : ℝ)⁻¹ * (∑ i : Fin n, (y i - shrinkOpFun b lam σ φ n m f₀ (x i)) * φ j.1 (x i)) -
      ⟪f₀ - shrinkOp b lam σ n m f₀, b j.1⟫_ℝ) ^ 2

lemma empScoreResidualSq_def (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (lam : ℕ → ℝ) (σ : ℝ)
    (φ : ℕ → X → ℝ) {n : ℕ} (m : ℕ) (f₀ : Lp ℝ 2 μ) (x : Fin n → X) (y : Fin n → ℝ) :
    empScoreResidualSq b lam σ φ m f₀ x y =
      ∑ j : Fin m, (nuWeight lam σ n j.1) ^ 2 *
        ((n : ℝ)⁻¹ * (∑ i : Fin n, (y i - shrinkOpFun b lam σ φ n m f₀ (x i)) * φ j.1 (x i)) -
          ⟪f₀ - shrinkOp b lam σ n m f₀, b j.1⟫_ℝ) ^ 2 := by rfl

/-- Pointwise decomposition bound for $\|\Delta f_0\|^2$ combining display (788) and
Cauchy--Schwarz (`e:deltaleftbound`, line 829). -/
theorem norm_sq_varPostMean_sub_shrinkOp_le_decomp (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ))
    {lam : ℕ → ℝ} (hlam : ∀ j, 0 ≤ lam j) {σ : ℝ} (hσ : 0 < σ) (φ : ℕ → X → ℝ)
    {n : ℕ} (hn : 0 < n) (m : ℕ) (f₀ : Lp ℝ 2 μ) (x : Fin n → X) (y : Fin n → ℝ) :
    ‖varPostMean b lam σ φ m x y - shrinkOp b lam σ n m f₀‖ ^ 2 ≤
      2 * empScoreResidualSq b lam σ φ m f₀ x y +
        2 * ∑ j : Fin m, (nuWeight lam σ n j.1) ^ 2 *
          ‖varPostMean b lam σ φ m x y - shrinkOp b lam σ n m f₀‖ ^ 2 *
          (∑ k : Fin m, (gramErr φ m x j k) ^ 2) := by
  let Δ := varPostMean b lam σ φ m x y - shrinkOp b lam σ n m f₀
  conv_lhs => rw [norm_sq_varPostMean_sub_shrinkOp_eq]
  rw [empScoreResidualSq_def, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [inner_varPostMean_sub_shrinkOp_eq b hlam hσ φ hn m f₀ x y j]
  let r : ℝ := (n : ℝ)⁻¹ * (∑ i : Fin n, (y i - shrinkOpFun b lam σ φ n m f₀ (x i)) * φ j.1 (x i)) -
    ⟪f₀ - shrinkOp b lam σ n m f₀, b j.1⟫_ℝ
  let s : ℝ := ∑ k : Fin m, ⟪Δ, b k.1⟫_ℝ * gramErr φ m x j k
  change (nuWeight lam σ n j.1 * r - nuWeight lam σ n j.1 * s) ^ 2 ≤
    2 * ((nuWeight lam σ n j.1) ^ 2 * r ^ 2) +
      2 * ((nuWeight lam σ n j.1) ^ 2 * ‖Δ‖ ^ 2 * ∑ k : Fin m, (gramErr φ m x j k) ^ 2)
  have h1 : (nuWeight lam σ n j.1 * r - nuWeight lam σ n j.1 * s) ^ 2 ≤
      2 * ((nuWeight lam σ n j.1) ^ 2 * r ^ 2) + 2 * (nuWeight lam σ n j.1 * s) ^ 2 := by
    nlinarith [sq_nonneg (nuWeight lam σ n j.1 * r + nuWeight lam σ n j.1 * s)]
  have hcs : s ^ 2 ≤ ‖Δ‖ ^ 2 * ∑ k : Fin m, (gramErr φ m x j k) ^ 2 := by
    rw [norm_sq_varPostMean_sub_shrinkOp_eq]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun k : Fin m ↦ ⟪Δ, b k.1⟫_ℝ) (fun k : Fin m ↦ gramErr φ m x j k)
  have h2 := mul_le_mul_of_nonneg_left hcs (sq_nonneg (nuWeight lam σ n j.1))
  rw [← mul_assoc, ← mul_pow] at h2; linarith

end ScoreEquationsAndDecomposition

section ScoreResidualVariance

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

private lemma sq_le_of_abs_le {a b : ℝ} (h : |a| ≤ b) : a ^ 2 ≤ b ^ 2 := by
  rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2

private lemma integrable_sq_of_bound {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [IsFiniteMeasure ν] {f : Y → ℝ} {C : ℝ} (hf : Measurable f) (hb : ∀ y, |f y| ≤ C) :
    Integrable (fun y ↦ (f y) ^ 2) ν :=
  Integrable.of_bound (hf.pow_const 2).aestronglyMeasurable (C ^ 2) (ae_of_all _ fun y ↦ by
    rw [Real.norm_of_nonneg (sq_nonneg _)]; exact sq_le_of_abs_le (hb y))

private lemma integral_sq_gaussianReal_zero (σ : ℝ) :
    ∫ t : ℝ, t ^ 2 ∂(gaussianReal 0 (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0)) = σ ^ 2 := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hvar := variance_id_gaussianReal (μ := 0) (v := v)
  rw [variance_eq_integral measurable_id.aemeasurable] at hvar
  simp only [id_eq] at hvar
  rw [show (∫ x : ℝ, x ∂gaussianReal 0 v) = 0 from integral_id_gaussianReal] at hvar
  simp only [sub_zero] at hvar
  exact hvar.trans (NNReal.coe_mk (σ ^ 2) (sq_nonneg σ))

private lemma integrable_sq_gaussianReal_zero (σ : ℝ) :
    Integrable (fun t : ℝ ↦ t ^ 2) (gaussianReal 0 (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0)) :=
  (memLp_id_gaussianReal (μ := 0) (v := (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0)) 2).integrable_sq

private lemma integrable_id_gaussianReal_zero (σ : ℝ) :
    Integrable (fun t : ℝ ↦ t) (gaussianReal 0 (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0)) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have := ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 v
  exact (memLp_id_gaussianReal (μ := 0) (v := v) 1).integrable le_rfl

private lemma integral_weighted_iid_sum_sq {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [IsProbabilityMeasure ν] {n : ℕ} (c : Fin n → ℝ) {h : Y → ℝ}
    (hh_meas : Measurable h) (hh_sq : Integrable (fun y ↦ (h y) ^ 2) ν)
    (hh_zero : ∫ y, h y ∂ν = 0) :
    ∫ z : Fin n → Y, (∑ i : Fin n, c i * h (z i)) ^ 2 ∂(Measure.pi fun _ : Fin n ↦ ν) =
      (∑ i : Fin n, (c i) ^ 2) * ∫ y, (h y) ^ 2 ∂ν := by
  let P : Measure (Fin n → Y) := Measure.pi fun _ : Fin n ↦ ν
  have hexp : ∀ z : Fin n → Y, (∑ i : Fin n, c i * h (z i)) ^ 2 =
      ∑ i : Fin n, ∑ k : Fin n, (c i * c k) * (h (z i) * h (z k)) := fun z ↦ by
    rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hint_pair : ∀ i k : Fin n,
      Integrable (fun z : Fin n → Y ↦ (c i * c k) * (h (z i) * h (z k))) P := fun i k ↦ by
    refine Integrable.const_mul ?_ _
    refine (((integrable_comp_eval (μ := fun _ : Fin n ↦ ν) (i := i) hh_sq).fun_add
      (integrable_comp_eval (μ := fun _ : Fin n ↦ ν) (i := k) hh_sq)).div_const 2).mono'
      ((hh_meas.comp (measurable_pi_apply i)).mul
        (hh_meas.comp (measurable_pi_apply k))).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith [sq_nonneg (h (z i) - h (z k)), sq_nonneg (h (z i) + h (z k))]
  simp_rw [hexp]
  rw [integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun k _ ↦ hint_pair i k, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun k _ ↦ hint_pair i k]
  have hindep : iIndepFun (fun i (z : Fin n → Y) ↦ h (z i)) P :=
    iIndepFun_pi (μ := fun _ : Fin n ↦ ν) (X := fun _ y ↦ h y) fun _ ↦ hh_meas.aemeasurable
  have hterm : ∀ k : Fin n, ∫ z : Fin n → Y, (c i * c k) * (h (z i) * h (z k)) ∂P =
      if k = i then (c i) ^ 2 * ∫ y, (h y) ^ 2 ∂ν else 0 := fun k ↦ by
    rw [integral_const_mul]
    by_cases hki : k = i
    · subst hki; simp only [↓reduceIte, ← sq]
      rw [integral_comp_eval (μ := fun _ : Fin n ↦ ν) (f := fun y ↦ (h y) ^ 2)
        (hh_meas.pow_const 2).aestronglyMeasurable]
    · simp only [hki, ↓reduceIte]
      rw [(hindep.indepFun (Ne.symm hki)).integral_fun_mul_eq_mul_integral
        (hh_meas.comp (measurable_pi_apply i)).aestronglyMeasurable
        (hh_meas.comp (measurable_pi_apply k)).aestronglyMeasurable,
        integral_comp_eval (μ := fun _ : Fin n ↦ ν) hh_meas.aestronglyMeasurable,
        hh_zero, zero_mul, mul_zero]
  simp_rw [hterm]
  rw [Finset.sum_eq_single i (fun k _ hk ↦ by simp [hk]) (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp

private lemma integrable_noise_coord_sq (σ : ℝ) {n : ℕ} (i : Fin n) :
    Integrable (fun ε : Fin n → ℝ ↦ (ε i) ^ 2) (noiseMeasure σ n) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩; rw [noiseMeasure_def]
  exact integrable_comp_eval (μ := fun _ : Fin n ↦ gaussianReal 0 v) (i := i)
    (integrable_sq_gaussianReal_zero σ)

private lemma integral_noise_coord_sq (σ : ℝ) {n : ℕ} (i : Fin n) :
    ∫ ε : Fin n → ℝ, (ε i) ^ 2 ∂(noiseMeasure σ n) = σ ^ 2 := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  rw [noiseMeasure_def, integral_comp_eval (μ := fun _ : Fin n ↦ gaussianReal 0 v)
    (f := fun t : ℝ ↦ t ^ 2) (measurable_id.pow_const 2).aestronglyMeasurable]
  exact integral_sq_gaussianReal_zero σ

private lemma integral_noise_coord (σ : ℝ) {n : ℕ} (i : Fin n) :
    ∫ ε : Fin n → ℝ, ε i ∂(noiseMeasure σ n) = 0 := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  rw [noiseMeasure_def, integral_comp_eval (μ := fun _ : Fin n ↦ gaussianReal 0 v)
    (f := fun t : ℝ ↦ t) measurable_id.aestronglyMeasurable]
  exact integral_id_gaussianReal

private lemma integrable_dataMeasure_of_snd_bound [IsProbabilityMeasure μ] (σ : ℝ) {n : ℕ}
    {F : (Fin n → X) × (Fin n → ℝ) → ℝ} (hF_meas : Measurable F) {A B : ℝ}
    (hbound : ∀ p : (Fin n → X) × (Fin n → ℝ), |F p| ≤ A + B * ∑ i : Fin n, (p.2 i) ^ 2) :
    Integrable F (dataMeasure μ σ n) := by
  have hdom : Integrable (fun p : (Fin n → X) × (Fin n → ℝ) ↦
      A + B * ∑ i : Fin n, (p.2 i) ^ 2) (dataMeasure μ σ n) := by
    rw [dataMeasure_def]
    exact (integrable_const A).fun_add ((integrable_finsetSum Finset.univ fun i _ ↦
      (integrable_noise_coord_sq σ i).comp_snd (designMeasure μ n)).const_mul B)
  exact hdom.mono' hF_meas.aestronglyMeasurable
    (ae_of_all _ fun p ↦ by rw [Real.norm_eq_abs]; exact hbound p)

omit [MeasurableSpace X] in
private lemma sum_phi_sq_le {φ : ℕ → X → ℝ} {Cφ : ℝ} (hφ_bdd : ∀ j x, |φ j x| ≤ Cφ)
    {n : ℕ} (j : ℕ) (x : Fin n → X) :
    ∑ i : Fin n, (φ j (x i)) ^ 2 ≤ (n : ℝ) * Cφ ^ 2 :=
  calc ∑ i : Fin n, (φ j (x i)) ^ 2
      ≤ ∑ _ : Fin n, Cφ ^ 2 := Finset.sum_le_sum fun i _ ↦ sq_le_of_abs_le (hφ_bdd j (x i))
    _ = (n : ℝ) * Cφ ^ 2 := by simp

omit [MeasurableSpace X] in
private lemma sum_phi_mul_noise_sq_le {φ : ℕ → X → ℝ} {Cφ : ℝ}
    (hφ_bdd : ∀ j x, |φ j x| ≤ Cφ) {n : ℕ} (hn : 0 < n) (j : ℕ)
    (x : Fin n → X) (ε : Fin n → ℝ) :
    ((n : ℝ)⁻¹ * ∑ i : Fin n, φ j (x i) * ε i) ^ 2 ≤
      (n : ℝ)⁻¹ * Cφ ^ 2 * ∑ i : Fin n, (ε i) ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [mul_pow]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i : Fin n ↦ φ j (x i)) ε
  calc ((n : ℝ)⁻¹) ^ 2 * (∑ i : Fin n, φ j (x i) * ε i) ^ 2
      ≤ ((n : ℝ)⁻¹) ^ 2 * (((n : ℝ) * Cφ ^ 2) * ∑ i : Fin n, (ε i) ^ 2) :=
        mul_le_mul_of_nonneg_left (hcs.trans (mul_le_mul_of_nonneg_right (sum_phi_sq_le hφ_bdd j x)
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))) (sq_nonneg _)
    _ = (n : ℝ)⁻¹ * Cφ ^ 2 * ∑ i : Fin n, (ε i) ^ 2 := by field_simp [hn_pos.ne']

private lemma abs_f0_sub_shrinkOpFun_le (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (lam : ℕ → ℝ) (σ : ℝ)
    {φ : ℕ → X → ℝ} {Cφ : ℝ} (hφ_bdd : ∀ j x, |φ j x| ≤ Cφ)
    {f₀ : X → ℝ} {M₀ : ℝ} (hf₀_bdd : ∀ x, |f₀ x| ≤ M₀) (n m : ℕ) (f₀_L2 : Lp ℝ 2 μ) (u : X) :
    |f₀ u - shrinkOpFun b lam σ φ n m f₀_L2 u| ≤
      max M₀ 0 + Cφ * ∑ k ∈ Finset.range m, |nuWeight lam σ n k * ⟪f₀_L2, b k⟫_ℝ| := by
  have h2 : |shrinkOpFun b lam σ φ n m f₀_L2 u| ≤
      Cφ * ∑ k ∈ Finset.range m, |nuWeight lam σ n k * ⟪f₀_L2, b k⟫_ℝ| := by
    rw [shrinkOpFun_def, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [abs_mul, mul_comm Cφ]; exact mul_le_mul_of_nonneg_left (hφ_bdd k u) (abs_nonneg _)
  exact (abs_sub _ _).trans (add_le_add ((hf₀_bdd u).trans (le_max_left M₀ 0)) h2)

omit [MeasurableSpace X] in
private lemma scoreResidual_split {f₀ g : X → ℝ} {φj : X → ℝ} {n : ℕ} (hn : 0 < n) (μj : ℝ)
    (x : Fin n → X) (ε : Fin n → ℝ) :
    (n : ℝ)⁻¹ * (∑ i : Fin n, (f₀ (x i) + ε i - g (x i)) * φj (x i)) - μj =
      ((n : ℝ)⁻¹ * ∑ i : Fin n, ((f₀ (x i) - g (x i)) * φj (x i) - μj)) +
        ((n : ℝ)⁻¹ * ∑ i : Fin n, φj (x i) * ε i) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have hsum : ∑ i : Fin n, (f₀ (x i) + ε i - g (x i)) * φj (x i) =
      (∑ i : Fin n, (f₀ (x i) - g (x i)) * φj (x i)) + ∑ i : Fin n, φj (x i) * ε i := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum]; field_simp [hn_pos.ne']; ring

omit [MeasurableSpace X] in
private lemma abs_avg_le_of_bdd {h : X → ℝ} {M : ℝ} (hM : ∀ u, |h u| ≤ M)
    {n : ℕ} (hn : 0 < n) (x : Fin n → X) :
    |(n : ℝ)⁻¹ * ∑ i : Fin n, h (x i)| ≤ M := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [abs_mul, abs_inv, abs_of_pos hn_pos]
  calc (n : ℝ)⁻¹ * |∑ i : Fin n, h (x i)|
      ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, |h (x i)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (n : ℝ)⁻¹ * ∑ _ : Fin n, M :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hM (x i)) (by positivity)
    _ = M := by simp; field_simp [hn_pos.ne']

private lemma integrable_empScoreResidualSq_term [IsProbabilityMeasure μ]
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (lam : ℕ → ℝ) (σ : ℝ) {φ : ℕ → X → ℝ} {Cφ : ℝ}
    (hφ_meas : ∀ j, Measurable (φ j)) (hφ_bdd : ∀ j x, |φ j x| ≤ Cφ)
    {f₀ : X → ℝ} {M₀ : ℝ} (hf₀_meas : Measurable f₀) (hf₀_bdd : ∀ x, |f₀ x| ≤ M₀)
    (f₀_L2 : Lp ℝ 2 μ) {n : ℕ} (hn : 0 < n) (m : ℕ) (j : Fin m) :
    Integrable (fun p : (Fin n → X) × (Fin n → ℝ) ↦
      (nuWeight lam σ n j.1) ^ 2 *
        ((n : ℝ)⁻¹ * (∑ i : Fin n, (f₀ (p.1 i) + p.2 i -
              shrinkOpFun b lam σ φ n m f₀_L2 (p.1 i)) * φ j.1 (p.1 i)) -
          ⟪f₀_L2 - shrinkOp b lam σ n m f₀_L2, b j.1⟫_ℝ) ^ 2) (dataMeasure μ σ n) := by
  have hsh_meas : Measurable (shrinkOpFun b lam σ φ n m f₀_L2) :=
    Finset.measurable_sum (Finset.range m) fun k _ ↦ (hφ_meas k).const_mul _
  let Mg : ℝ := max M₀ 0 + Cφ * ∑ k ∈ Finset.range m, |nuWeight lam σ n k * ⟪f₀_L2, b k⟫_ℝ|
  let μj : ℝ := ⟪f₀_L2 - shrinkOp b lam σ n m f₀_L2, b j.1⟫_ℝ
  have hmeas : Measurable (fun p : (Fin n → X) × (Fin n → ℝ) ↦
      (nuWeight lam σ n j.1) ^ 2 *
        ((n : ℝ)⁻¹ * (∑ i : Fin n, (f₀ (p.1 i) + p.2 i -
              shrinkOpFun b lam σ φ n m f₀_L2 (p.1 i)) * φ j.1 (p.1 i)) - μj) ^ 2) :=
    ((((Finset.measurable_sum Finset.univ fun i _ ↦
      (((hf₀_meas.comp ((measurable_pi_apply i).comp measurable_fst)).add
        ((measurable_pi_apply i).comp measurable_snd)).sub
        (hsh_meas.comp ((measurable_pi_apply i).comp measurable_fst))).mul
        ((hφ_meas j.1).comp ((measurable_pi_apply i).comp measurable_fst))).const_mul _).sub_const
      μj).pow_const 2).const_mul _
  refine integrable_dataMeasure_of_snd_bound σ hmeas
    (A := 2 * (nuWeight lam σ n j.1) ^ 2 * (Mg * Cφ + |μj|) ^ 2)
    (B := 2 * (nuWeight lam σ n j.1) ^ 2 * ((n : ℝ)⁻¹ * Cφ ^ 2)) fun p ↦ ?_
  rw [abs_of_nonneg (by positivity),
    scoreResidual_split (g := shrinkOpFun b lam σ φ n m f₀_L2) hn μj p.1 p.2]
  have hh_bdd : ∀ u, |(f₀ u - shrinkOpFun b lam σ φ n m f₀_L2 u) * φ j.1 u - μj| ≤
      Mg * Cφ + |μj| := fun u ↦ by
    have hg := abs_f0_sub_shrinkOpFun_le b lam σ hφ_bdd hf₀_bdd n m f₀_L2 u
    have hm := mul_le_mul hg (hφ_bdd j.1 u) (abs_nonneg _) (le_trans (abs_nonneg _) hg)
    exact (abs_sub _ _).trans (add_le_add_left (by rwa [← abs_mul] at hm) _)
  have ha_sq := sq_le_of_abs_le (abs_avg_le_of_bdd hh_bdd hn p.1)
  have hb_sq := sum_phi_mul_noise_sq_le hφ_bdd hn j.1 p.1 p.2
  have hcomb : ∀ a c : ℝ, (a + c) ^ 2 ≤ 2 * a ^ 2 + 2 * c ^ 2 := fun a c ↦ by
    nlinarith [sq_nonneg (a - c)]
  have h1 := mul_le_mul_of_nonneg_left ((hcomb _ _).trans (add_le_add
    (mul_le_mul_of_nonneg_left ha_sq zero_le_two) (mul_le_mul_of_nonneg_left hb_sq zero_le_two)))
    (sq_nonneg (nuWeight lam σ n j.1))
  linarith

/-- Expectation bound for the empirical score residual term `empScoreResidualSq` under
`dataMeasure μ σ n` (Appendix A.6, lines 797--809):
$\mathrm{E}_0 \|F T^{-1} \hat{S}_n(F f_0)\|^2 \le (C_\varphi^2 \|f_0\|^2 + \sigma^2) W_n$. -/
theorem integral_empScoreResidualSq_le [IsProbabilityMeasure μ]
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) {lam : ℕ → ℝ} (hlam : ∀ j, 0 ≤ lam j)
    (σ : ℝ) {φ : ℕ → X → ℝ} {Cφ : ℝ} (hφ_meas : ∀ j, Measurable (φ j))
    (hφ_ae : ∀ j, (b j : X → ℝ) =ᵐ[μ] φ j) (hφ_bdd : ∀ j x, |φ j x| ≤ Cφ)
    {f₀ : X → ℝ} {M₀ : ℝ} (hf₀_meas : Measurable f₀) (hf₀_bdd : ∀ x, |f₀ x| ≤ M₀)
    (f₀_L2 : Lp ℝ 2 μ) (hf₀_ae : (f₀_L2 : X → ℝ) =ᵐ[μ] f₀) (n m : ℕ) :
    ∫ p, empScoreResidualSq b lam σ φ m f₀_L2 p.1 (fun i ↦ f₀ (p.1 i) + p.2 i)
        ∂(dataMeasure μ σ n) ≤
      (Cφ ^ 2 * ‖f₀_L2‖ ^ 2 + σ ^ 2) * varTerm lam σ n m := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hzero : ∀ p : (Fin 0 → X) × (Fin 0 → ℝ),
        empScoreResidualSq b lam σ φ m f₀_L2 p.1 (fun i ↦ f₀ (p.1 i) + p.2 i) = 0 := fun p ↦ by
      rw [empScoreResidualSq_def]; exact Finset.sum_eq_zero fun j _ ↦ by simp [nuWeight_def]
    simp [hzero, varTerm_def]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let g : X → ℝ := fun u ↦ f₀ u - shrinkOpFun b lam σ φ n m f₀_L2 u
  have hg_meas : Measurable g :=
    hf₀_meas.sub (Finset.measurable_sum (Finset.range m) fun k _ ↦ (hφ_meas k).const_mul _)
  let Mg : ℝ := max M₀ 0 + Cφ * ∑ k ∈ Finset.range m, |nuWeight lam σ n k * ⟪f₀_L2, b k⟫_ℝ|
  have hg_bdd : ∀ u : X, |g u| ≤ Mg := abs_f0_sub_shrinkOpFun_le b lam σ hφ_bdd hf₀_bdd n m f₀_L2
  have hg_ae : (f₀_L2 - shrinkOp b lam σ n m f₀_L2 : Lp ℝ 2 μ) =ᵐ[μ] g := by
    filter_upwards [Lp.coeFn_sub f₀_L2 (shrinkOp b lam σ n m f₀_L2), hf₀_ae,
      shrinkOp_ae_eq_shrinkOpFun b lam σ hφ_ae n m f₀_L2] with u hu1 hu2 hu3
    simp only [g, Pi.sub_apply] at hu1 ⊢; rw [hu1, hu2, hu3]
  have hg_sq_int : ∫ u, (g u) ^ 2 ∂μ = ‖f₀_L2 - shrinkOp b lam σ n m f₀_L2‖ ^ 2 := by
    have hcongr : (fun u ↦ (g u) ^ 2) =ᵐ[μ] fun u ↦
        ((f₀_L2 - shrinkOp b lam σ n m f₀_L2 : Lp ℝ 2 μ) : X → ℝ) u ^ 2 := by
      filter_upwards [hg_ae] with u hu; rw [hu]
    rw [integral_congr_ae hcongr, ← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    exact integral_congr_ae (ae_of_all _ fun u ↦ by simp [sq])
  have hterm_bound : ∀ j : Fin m,
      ∫ p, ((n : ℝ)⁻¹ * (∑ i : Fin n, (f₀ (p.1 i) + p.2 i -
            shrinkOpFun b lam σ φ n m f₀_L2 (p.1 i)) * φ j.1 (p.1 i)) -
          ⟪f₀_L2 - shrinkOp b lam σ n m f₀_L2, b j.1⟫_ℝ) ^ 2 ∂(dataMeasure μ σ n) ≤
        (n : ℝ)⁻¹ * (Cφ ^ 2 * ‖f₀_L2‖ ^ 2 + σ ^ 2) := fun j ↦ by
    let μj : ℝ := ⟪f₀_L2 - shrinkOp b lam σ n m f₀_L2, b j.1⟫_ℝ
    let h : X → ℝ := fun u ↦ g u * φ j.1 u - μj
    have hh_meas : Measurable h := (hg_meas.mul (hφ_meas j.1)).sub_const μj
    have hgφ_bdd : ∀ u, |g u * φ j.1 u| ≤ Mg * Cφ := fun u ↦ by
      rw [abs_mul]
      exact mul_le_mul (hg_bdd u) (hφ_bdd j.1 u) (abs_nonneg _) (le_trans (abs_nonneg _) (hg_bdd u))
    have hh_bdd : ∀ u, |h u| ≤ Mg * Cφ + |μj| := fun u ↦
      (abs_sub _ _).trans (add_le_add_left (hgφ_bdd u) _)
    have hh_sq_int : Integrable (fun u ↦ (h u) ^ 2) μ := integrable_sq_of_bound hh_meas hh_bdd
    have hmean_gφ : ∫ u, g u * φ j.1 u ∂μ = μj := by
      have hcongr : (fun u ↦ g u * φ j.1 u) =ᵐ[μ] fun u ↦
          ((f₀_L2 - shrinkOp b lam σ n m f₀_L2 : Lp ℝ 2 μ) : X → ℝ) u * (b j.1 : X → ℝ) u := by
        filter_upwards [hg_ae, hφ_ae j.1] with u hu1 hu2; rw [hu1, hu2]
      dsimp only [μj]; rw [integral_congr_ae hcongr, MeasureTheory.L2.inner_def]
      exact integral_congr_ae (ae_of_all _ fun u ↦ by simp [mul_comm])
    have hgφ_int : Integrable (fun u ↦ g u * φ j.1 u) μ :=
      Integrable.of_bound (hg_meas.mul (hφ_meas j.1)).aestronglyMeasurable (Mg * Cφ)
        (ae_of_all _ fun u ↦ by rw [Real.norm_eq_abs]; exact hgφ_bdd u)
    have hh_zero : ∫ u, h u ∂μ = 0 := by
      rw [integral_sub hgφ_int (integrable_const μj), hmean_gφ, integral_const, probReal_univ,
        one_smul, sub_self]
    have hh_var_le : ∫ u, (h u) ^ 2 ∂μ ≤ Cφ ^ 2 * ‖f₀_L2‖ ^ 2 := by
      have hgφ_sq_int : Integrable (fun u ↦ (g u * φ j.1 u) ^ 2) μ :=
        integrable_sq_of_bound (hg_meas.mul (hφ_meas j.1)) hgφ_bdd
      have hgsq_int : Integrable (fun u ↦ (g u) ^ 2) μ := integrable_sq_of_bound hg_meas hg_bdd
      have hexp : ∫ u, (h u) ^ 2 ∂μ = (∫ u, (g u * φ j.1 u) ^ 2 ∂μ) - μj ^ 2 := by
        have hfun : (fun u ↦ (h u) ^ 2) =
            fun u ↦ ((g u * φ j.1 u) ^ 2 - (2 * μj) * (g u * φ j.1 u)) + μj ^ 2 := by
          ext u; simp only [h]; ring
        rw [hfun, integral_add (hgφ_sq_int.sub' (hgφ_int.const_mul _)) (integrable_const _),
          integral_sub hgφ_sq_int (hgφ_int.const_mul _), integral_const_mul, hmean_gφ,
          integral_const, probReal_univ, one_smul]; ring
      have hle1 : ∫ u, (g u * φ j.1 u) ^ 2 ∂μ ≤ Cφ ^ 2 * ∫ u, (g u) ^ 2 ∂μ := by
        rw [← integral_const_mul]
        refine integral_mono hgφ_sq_int (hgsq_int.const_mul (Cφ ^ 2)) fun u ↦ ?_
        calc (g u * φ j.1 u) ^ 2 = (φ j.1 u) ^ 2 * (g u) ^ 2 := by ring
          _ ≤ Cφ ^ 2 * (g u) ^ 2 :=
              mul_le_mul_of_nonneg_right (sq_le_of_abs_le (hφ_bdd j.1 u)) (sq_nonneg _)
      have hle3 := mul_le_mul_of_nonneg_left (norm_sq_sub_shrinkOp_le b hlam σ n m f₀_L2)
        (sq_nonneg Cφ)
      rw [hexp, hg_sq_int] at *; linarith [sq_nonneg μj]
    let A : (Fin n → X) → ℝ := fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, h (x i)
    let B : (Fin n → X) → (Fin n → ℝ) → ℝ :=
      fun x ε ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, φ j.1 (x i) * ε i
    have hsplit_eq : ∀ p : (Fin n → X) × (Fin n → ℝ),
        ((n : ℝ)⁻¹ * (∑ i : Fin n, (f₀ (p.1 i) + p.2 i -
              shrinkOpFun b lam σ φ n m f₀_L2 (p.1 i)) * φ j.1 (p.1 i)) -
            ⟪f₀_L2 - shrinkOp b lam σ n m f₀_L2, b j.1⟫_ℝ) ^ 2 =
          (A p.1) ^ 2 + 2 * A p.1 * B p.1 p.2 + (B p.1 p.2) ^ 2 := fun p ↦ by
      rw [scoreResidual_split (g := shrinkOpFun b lam σ φ n m f₀_L2) hn μj p.1 p.2]; ring
    have hA_meas : Measurable A :=
      (Finset.measurable_sum Finset.univ fun i _ ↦ hh_meas.comp (measurable_pi_apply i)).const_mul _
    have hB_meas : Measurable (fun p : (Fin n → X) × (Fin n → ℝ) ↦ B p.1 p.2) :=
      (Finset.measurable_sum Finset.univ fun i _ ↦
        ((hφ_meas j.1).comp ((measurable_pi_apply i).comp measurable_fst)).mul
          ((measurable_pi_apply i).comp measurable_snd)).const_mul _
    have hA_sq_int : Integrable (fun p : (Fin n → X) × (Fin n → ℝ) ↦ (A p.1) ^ 2)
        (dataMeasure μ σ n) :=
      integrable_dataMeasure_of_snd_bound σ ((hA_meas.comp measurable_fst).pow_const 2)
        (A := (Mg * Cφ + |μj|) ^ 2) (B := 0) fun p ↦ by
          rw [abs_of_nonneg (sq_nonneg _), zero_mul, add_zero]
          exact sq_le_of_abs_le (abs_avg_le_of_bdd hh_bdd hn p.1)
    have hB_sq_int : Integrable (fun p : (Fin n → X) × (Fin n → ℝ) ↦ (B p.1 p.2) ^ 2)
        (dataMeasure μ σ n) :=
      integrable_dataMeasure_of_snd_bound σ (hB_meas.pow_const 2)
        (A := 0) (B := (n : ℝ)⁻¹ * Cφ ^ 2) fun p ↦ by
          rw [abs_of_nonneg (sq_nonneg _), zero_add]
          exact sum_phi_mul_noise_sq_le hφ_bdd hn j.1 p.1 p.2
    have hAB_int : Integrable (fun p : (Fin n → X) × (Fin n → ℝ) ↦ 2 * A p.1 * B p.1 p.2)
        (dataMeasure μ σ n) :=
      integrable_dataMeasure_of_snd_bound σ
        (((hA_meas.comp measurable_fst).const_mul 2).mul hB_meas)
        (A := (Mg * Cφ + |μj|) ^ 2) (B := (n : ℝ)⁻¹ * Cφ ^ 2) fun p ↦ by
          have habs : |2 * A p.1 * B p.1 p.2| ≤ (A p.1) ^ 2 + (B p.1 p.2) ^ 2 := by
            rw [abs_le]
            constructor <;> nlinarith [sq_nonneg (A p.1 - B p.1 p.2), sq_nonneg (A p.1 + B p.1 p.2)]
          have h1 := sq_le_of_abs_le (abs_avg_le_of_bdd hh_bdd hn p.1)
          linarith [sum_phi_mul_noise_sq_le hφ_bdd hn j.1 p.1 p.2]
    simp_rw [hsplit_eq]
    rw [integral_add (hA_sq_int.fun_add hAB_int) hB_sq_int, integral_add hA_sq_int hAB_int]
    have hI_A : ∫ p, (A p.1) ^ 2 ∂(dataMeasure μ σ n) ≤ (n : ℝ)⁻¹ * (Cφ ^ 2 * ‖f₀_L2‖ ^ 2) := by
      rw [dataMeasure_def, integral_prod _ (dataMeasure_def μ σ n ▸ hA_sq_int)]
      simp only [integral_const, probReal_univ, one_smul, A, mul_pow]
      rw [integral_const_mul, designMeasure_def]
      have hvar := integral_weighted_iid_sum_sq (ν := μ) (fun _ : Fin n ↦ (1 : ℝ))
        hh_meas hh_sq_int hh_zero
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one] at hvar
      rw [hvar]
      calc ((n : ℝ)⁻¹) ^ 2 * ((n : ℝ) * ∫ u, (h u) ^ 2 ∂μ)
          = (n : ℝ)⁻¹ * ∫ u, (h u) ^ 2 ∂μ := by field_simp [hn_pos.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left hh_var_le (by positivity)
    have hI_AB : ∫ p, 2 * A p.1 * B p.1 p.2 ∂(dataMeasure μ σ n) = 0 := by
      let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
      rw [dataMeasure_def, integral_prod _ (dataMeasure_def μ σ n ▸ hAB_int)]
      refine integral_eq_zero_of_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only; rw [Pi.zero_apply, integral_const_mul]
      have hB_zero : ∫ ε, B x ε ∂(noiseMeasure σ n) = 0 := by
        simp only [B]; rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ ?_]
        · simp_rw [integral_const_mul, integral_noise_coord]; simp
        · rw [noiseMeasure_def]
          exact (integrable_comp_eval (μ := fun _ : Fin n ↦ gaussianReal 0 v) (i := i)
            (integrable_id_gaussianReal_zero σ)).const_mul _
      rw [hB_zero, mul_zero]
    have hI_B : ∫ p, (B p.1 p.2) ^ 2 ∂(dataMeasure μ σ n) = (n : ℝ)⁻¹ * σ ^ 2 := by
      let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
      rw [dataMeasure_def, integral_prod _ (dataMeasure_def μ σ n ▸ hB_sq_int)]
      have hinner : ∀ x : Fin n → X, ∫ ε, (B x ε) ^ 2 ∂(noiseMeasure σ n) =
          ((n : ℝ)⁻¹) ^ 2 * ((∑ i : Fin n, (φ j.1 (x i)) ^ 2) * σ ^ 2) := fun x ↦ by
        simp only [B, mul_pow]; rw [integral_const_mul, noiseMeasure_def]
        have hvar := integral_weighted_iid_sum_sq (ν := gaussianReal 0 v)
          (fun i : Fin n ↦ φ j.1 (x i)) measurable_id (integrable_sq_gaussianReal_zero σ)
          integral_id_gaussianReal
        simp only [id_eq, v] at hvar
        rw [integral_sq_gaussianReal_zero] at hvar; exact congrArg (((n : ℝ)⁻¹) ^ 2 * ·) hvar
      simp_rw [hinner]; rw [integral_const_mul, integral_mul_const, designMeasure_def]
      rw [integral_finsetSum Finset.univ fun i _ ↦
        integrable_sq_of_bound (f := fun x : Fin n → X ↦ φ j.1 (x i))
          ((hφ_meas j.1).comp (measurable_pi_apply i)) fun x ↦ hφ_bdd j.1 (x i)]
      have heach : ∀ i : Fin n,
          ∫ x : Fin n → X, (φ j.1 (x i)) ^ 2 ∂(Measure.pi fun _ : Fin n ↦ μ) = 1 := fun i ↦ by
        rw [integral_comp_eval (μ := fun _ : Fin n ↦ μ)
          ((hφ_meas j.1).pow_const 2).aestronglyMeasurable]
        simpa [sq] using integral_phi_mul_phi b hφ_ae j.1 j.1
      simp_rw [heach]; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]; field_simp [hn_pos.ne']
    linarith
  simp_rw [empScoreResidualSq_def]
  rw [integral_finsetSum Finset.univ fun j _ ↦
    integrable_empScoreResidualSq_term b lam σ hφ_meas hφ_bdd hf₀_meas hf₀_bdd f₀_L2 hn m j]
  calc ∑ j : Fin m, ∫ p, (nuWeight lam σ n j.1) ^ 2 * _ ∂(dataMeasure μ σ n)
      = ∑ j : Fin m, (nuWeight lam σ n j.1) ^ 2 *
          ∫ p, ((n : ℝ)⁻¹ * (∑ i : Fin n, (f₀ (p.1 i) + p.2 i -
                shrinkOpFun b lam σ φ n m f₀_L2 (p.1 i)) * φ j.1 (p.1 i)) -
              ⟪f₀_L2 - shrinkOp b lam σ n m f₀_L2, b j.1⟫_ℝ) ^ 2 ∂(dataMeasure μ σ n) :=
        Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
    _ ≤ ∑ j : Fin m, (nuWeight lam σ n j.1) ^ 2 * ((n : ℝ)⁻¹ * (Cφ ^ 2 * ‖f₀_L2‖ ^ 2 + σ ^ 2)) :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hterm_bound j) (sq_nonneg _)
    _ = (Cφ ^ 2 * ‖f₀_L2‖ ^ 2 + σ ^ 2) * varTerm lam σ n m := by
        rw [← Finset.sum_mul, varTerm_def, ← Fin.sum_univ_eq_sum_range _ m]; ring

end ScoreResidualVariance

section DeterministicMeanNormBound

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

private lemma norm_sq_varPostMean_le_of_bound (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) {lam : ℕ → ℝ}
    (hlam_nn : ∀ j, 0 ≤ lam j) (σ : ℝ) {φ : ℕ → X → ℝ} {Cφ : ℝ}
    (hφ_bdd : ∀ j x, |φ j x| ≤ Cφ) {n : ℕ} (m : ℕ) {L : ℝ} (hL_nn : 0 ≤ L)
    (hL : ∀ j : Fin m, lam j.1 ≤ L) (x : Fin n → X) (y : Fin n → ℝ) :
    ‖varPostMean b lam σ φ m x y‖ ^ 2 ≤
      (L / σ ^ 2) ^ 2 * Cφ ^ 2 * (m : ℝ) * (n : ℝ) * ∑ i : Fin n, (y i) ^ 2 := by
  let D : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal fun j : Fin m ↦ Real.sqrt (lam j.1)
  let Φ := designMatrix φ m x
  let A : Matrix (Fin m) (Fin m) ℝ := 1 + σ⁻¹ ^ 2 • (D * (Φᵀ * Φ) * D)
  let w : Fin m → ℝ := D *ᵥ (Φᵀ *ᵥ y)
  let v : Fin m → ℝ := σ⁻¹ ^ 2 • (A⁻¹ *ᵥ w)
  have hA_mul : A * A⁻¹ = 1 := A.mul_nonsing_inv
    (isUnit_iff_ne_zero.mpr (posDef_one_add_scaled_gram lam σ φ m x).det_pos.ne')
  have hθ : varPostMeanCoeff lam σ φ m x y = D *ᵥ v := by
    simp only [v, w, varPostMeanCoeff_def, varCovMatrix_def, D, A, Φ, Matrix.mulVec_smul,
      Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hAv : A *ᵥ v = σ⁻¹ ^ 2 • w := by
    simp only [v, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hA_mul, Matrix.one_mulVec]
  have hv_nn : 0 ≤ v ⬝ᵥ v := by simpa using dotProduct_self_star_nonneg v
  have hv_le_quad : v ⬝ᵥ v ≤ v ⬝ᵥ (A *ᵥ v) := by
    have hDGD : (D * (Φᵀ * Φ) * D).PosSemidef := by
      have hmul := (Matrix.posSemidef_conjTranspose_mul_self Φ).mul_mul_conjTranspose_same D
      rwa [Matrix.diagonal_conjTranspose] at hmul
    have hquad_nn : 0 ≤ v ⬝ᵥ ((σ⁻¹ ^ 2 • (D * (Φᵀ * Φ) * D)) *ᵥ v) := by
      simpa using (hDGD.smul (sq_nonneg σ⁻¹)).dotProduct_mulVec_nonneg v
    dsimp only [A]; rw [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add]; linarith
  have hv_le_w : v ⬝ᵥ v ≤ (σ⁻¹ ^ 2) ^ 2 * (w ⬝ᵥ w) := by
    have h1 : v ⬝ᵥ v ≤ σ⁻¹ ^ 2 * (v ⬝ᵥ w) := by
      simpa [hAv, dotProduct_smul, smul_eq_mul] using hv_le_quad
    have hcs : (v ⬝ᵥ w) ^ 2 ≤ (v ⬝ᵥ v) * (w ⬝ᵥ w) := by
      simpa [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v w
    have hsq : (v ⬝ᵥ v) ^ 2 ≤ ((σ⁻¹ ^ 2) ^ 2 * (w ⬝ᵥ w)) * (v ⬝ᵥ v) :=
      ((by rw [← mul_pow]; exact pow_le_pow_left₀ hv_nn h1 2 :
          (v ⬝ᵥ v) ^ 2 ≤ (σ⁻¹ ^ 2) ^ 2 * (v ⬝ᵥ w) ^ 2).trans
        ((mul_le_mul_of_nonneg_left hcs (sq_nonneg _)).trans_eq (by ring)))
    rcases eq_or_lt_of_le hv_nn with hzero | hpos
    · rw [← hzero]; exact mul_nonneg (sq_nonneg _) (by simpa using dotProduct_self_star_nonneg w)
    · exact le_of_mul_le_mul_right (by simpa [sq] using hsq) hpos
  have hw_le : w ⬝ᵥ w ≤ L * ∑ j : Fin m, ((Φᵀ *ᵥ y) j) ^ 2 := by
    simp only [dotProduct, w, D, Matrix.mulVec_diagonal, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    calc (Real.sqrt (lam j.1) * (Φᵀ *ᵥ y) j) * (Real.sqrt (lam j.1) * (Φᵀ *ᵥ y) j)
        = (Real.sqrt (lam j.1) * Real.sqrt (lam j.1)) * ((Φᵀ *ᵥ y) j) ^ 2 := by ring
      _ = lam j.1 * ((Φᵀ *ᵥ y) j) ^ 2 := by rw [Real.mul_self_sqrt (hlam_nn j.1)]
      _ ≤ L * ((Φᵀ *ᵥ y) j) ^ 2 := mul_le_mul_of_nonneg_right (hL j) (sq_nonneg _)
  have hΦy_le : ∑ j : Fin m, ((Φᵀ *ᵥ y) j) ^ 2 ≤
      Cφ ^ 2 * (m : ℝ) * (n : ℝ) * ∑ i : Fin n, (y i) ^ 2 := by
    calc ∑ j : Fin m, ((Φᵀ *ᵥ y) j) ^ 2
        ≤ ∑ _ : Fin m, ((n : ℝ) * Cφ ^ 2 * ∑ i : Fin n, (y i) ^ 2) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hcs : ((Φᵀ *ᵥ y) j) ^ 2 ≤
              (∑ i : Fin n, (φ j.1 (x i)) ^ 2) * ∑ i : Fin n, (y i) ^ 2 := by
            simpa [Φ, Matrix.mulVec, dotProduct, Matrix.transpose_apply, designMatrix_apply]
              using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i : Fin n ↦ φ j.1 (x i)) y
          exact hcs.trans (mul_le_mul_of_nonneg_right (sum_phi_sq_le hφ_bdd j.1 x)
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      _ = Cφ ^ 2 * (m : ℝ) * (n : ℝ) * ∑ i : Fin n, (y i) ^ 2 := by simp; ring
  rw [norm_sq_varPostMean, hθ]
  have hnorm_le : ∑ j : Fin m, ((D *ᵥ v) j) ^ 2 ≤ L * (v ⬝ᵥ v) := by
    simp only [D, Matrix.mulVec_diagonal, dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    calc (Real.sqrt (lam j.1) * v j) ^ 2 = (Real.sqrt (lam j.1) ^ 2) * (v j * v j) := by ring
      _ = lam j.1 * (v j * v j) := by rw [Real.sq_sqrt (hlam_nn j.1)]
      _ ≤ L * (v j * v j) := mul_le_mul_of_nonneg_right (hL j) (mul_self_nonneg _)
  have hcoef : L * ((σ⁻¹ ^ 2) ^ 2 * L) = (L / σ ^ 2) ^ 2 := by rw [div_eq_mul_inv, inv_pow]; ring
  calc ∑ j : Fin m, ((D *ᵥ v) j) ^ 2
      ≤ L * ((σ⁻¹ ^ 2) ^ 2 * (L * ∑ j : Fin m, ((Φᵀ *ᵥ y) j) ^ 2)) :=
        hnorm_le.trans (mul_le_mul_of_nonneg_left
          (hv_le_w.trans (mul_le_mul_of_nonneg_left hw_le (sq_nonneg _))) hL_nn)
    _ = (L / σ ^ 2) ^ 2 * ∑ j : Fin m, ((Φᵀ *ᵥ y) j) ^ 2 := by rw [← hcoef]; ring
    _ ≤ (L / σ ^ 2) ^ 2 * Cφ ^ 2 * (m : ℝ) * (n : ℝ) * ∑ i : Fin n, (y i) ^ 2 := by
        simpa [mul_assoc] using mul_le_mul_of_nonneg_left hΦy_le (sq_nonneg (L / σ ^ 2))

/-- Purely algebraic deterministic bound on the squared $L^2$ norm of `varPostMean`
(Appendix A.6, line 848):
$\|\hat{f}_m^{\mathrm{v}}\|^2 \le (\lambda_0 / \sigma^2)^2 C_\varphi^2 m n \sum_i y_i^2$. -/
theorem norm_sq_varPostMean_le (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) {lam : ℕ → ℝ}
    (hlam_anti : Antitone lam) (hlam_nn : ∀ j, 0 ≤ lam j) (σ : ℝ)
    {φ : ℕ → X → ℝ} {Cφ : ℝ} (hφ_bdd : ∀ j x, |φ j x| ≤ Cφ)
    {n : ℕ} (m : ℕ) (x : Fin n → X) (y : Fin n → ℝ) :
    ‖varPostMean b lam σ φ m x y‖ ^ 2 ≤
      (lam 0 / σ ^ 2) ^ 2 * Cφ ^ 2 * (m : ℝ) * (n : ℝ) * ∑ i : Fin n, (y i) ^ 2 :=
  norm_sq_varPostMean_le_of_bound b hlam_nn σ hφ_bdd m (hlam_nn 0)
    (fun j ↦ hlam_anti (Nat.zero_le j.1)) x y

/-- Deterministic norm bound on `varPostMean` factored through `(nuWeight lam σ n 0) ^ 2`. -/
theorem norm_sq_varPostMean_le_nuWeight_zero_sq (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) {lam : ℕ → ℝ}
    (hlam_anti : Antitone lam) (hlam_nn : ∀ j, 0 ≤ lam j) {σ : ℝ} (hσ : 0 < σ)
    {φ : ℕ → X → ℝ} {Cφ : ℝ} (hφ_bdd : ∀ j x, |φ j x| ≤ Cφ)
    {n : ℕ} (hn : 0 < n) (m : ℕ) (x : Fin n → X) (y : Fin n → ℝ) :
    ‖varPostMean b lam σ φ m x y‖ ^ 2 ≤
      (nuWeight lam σ n 0) ^ 2 * ((σ ^ 2 + (n : ℝ) * lam 0) / ((n : ℝ) * σ ^ 2)) ^ 2 *
        Cφ ^ 2 * (m : ℝ) * (n : ℝ) * ∑ i : Fin n, (y i) ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hden : 0 < σ ^ 2 + (n : ℝ) * lam 0 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos hσ) (mul_nonneg hn_pos.le (hlam_nn 0))
  have hlam0 : lam 0 / σ ^ 2 =
      nuWeight lam σ n 0 * ((σ ^ 2 + (n : ℝ) * lam 0) / ((n : ℝ) * σ ^ 2)) := by
    rw [nuWeight_def, div_mul_div_cancel₀ hden.ne', mul_div_mul_left _ _ hn_pos.ne']
  have h := norm_sq_varPostMean_le b hlam_anti hlam_nn σ hφ_bdd m x y
  rw [hlam0, mul_pow] at h; linarith

end DeterministicMeanNormBound

section MeasurabilityAndIntegrability

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

omit [MeasurableSpace X] in
private lemma sum_add_sq_le_two_mul {f₀ : X → ℝ} {M : ℝ} (hM : ∀ x, |f₀ x| ≤ M)
    {n : ℕ} (x : Fin n → X) (ε : Fin n → ℝ) :
    ∑ i : Fin n, (f₀ (x i) + ε i) ^ 2 ≤ 2 * ((n : ℝ) * M ^ 2 + ∑ i : Fin n, (ε i) ^ 2) :=
  calc ∑ i : Fin n, (f₀ (x i) + ε i) ^ 2
      ≤ ∑ i : Fin n, (2 * M ^ 2 + 2 * (ε i) ^ 2) := Finset.sum_le_sum fun i _ ↦ by
        nlinarith [sq_le_of_abs_le (hM (x i)), sq_nonneg (f₀ (x i) - ε i)]
    _ = 2 * ((n : ℝ) * M ^ 2 + ∑ i : Fin n, (ε i) ^ 2) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.mul_sum]; ring

/-- The variational posterior mean coefficient map `(x, y) ↦ varPostMeanCoeff lam σ φ m x y`
is measurable whenever every `φ j` is measurable. -/
theorem measurable_varPostMeanCoeff (lam : ℕ → ℝ) (σ : ℝ) {φ : ℕ → X → ℝ}
    (hφ_meas : ∀ j, Measurable (φ j)) (n m : ℕ) :
    Measurable (fun ω : (Fin n → X) × (Fin n → ℝ) ↦ varPostMeanCoeff lam σ φ m ω.1 ω.2) := by
  refine measurable_pi_iff.mpr fun j ↦ ?_
  have heq : (fun ω : (Fin n → X) × (Fin n → ℝ) ↦ varPostMeanCoeff lam σ φ m ω.1 ω.2 j) =
      fun ω ↦ σ⁻¹ ^ 2 * ∑ k : Fin m,
        varCovMatrix lam σ φ m ω.1 j k * ∑ i : Fin n, φ k.1 (ω.1 i) * ω.2 i := by
    ext ω
    simp only [varPostMeanCoeff_def, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, designMatrix_apply]
  rw [heq]
  refine (Finset.measurable_sum Finset.univ fun k _ ↦ ?_).const_mul _
  exact ((measurable_pi_apply k).comp ((measurable_pi_apply j).comp
      ((measurable_varCovMatrix lam σ hφ_meas n m).comp measurable_fst))).mul
    (Finset.measurable_sum Finset.univ fun i _ ↦
      ((hφ_meas k.1).comp ((measurable_pi_apply i).comp measurable_fst)).mul
        ((measurable_pi_apply i).comp measurable_snd))

/-- The variational posterior mean `(x, y) ↦ varPostMean b lam σ φ m x y` is measurable as a
map into `Lp ℝ 2 μ`. -/
theorem measurable_varPostMean [MeasurableSpace (Lp ℝ 2 μ)] [BorelSpace (Lp ℝ 2 μ)]
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (lam : ℕ → ℝ) (σ : ℝ) {φ : ℕ → X → ℝ}
    (hφ_meas : ∀ j, Measurable (φ j)) (n m : ℕ) :
    Measurable (fun ω : (Fin n → X) × (Fin n → ℝ) ↦ varPostMean b lam σ φ m ω.1 ω.2) := by
  have heq : (fun ω : (Fin n → X) × (Fin n → ℝ) ↦ varPostMean b lam σ φ m ω.1 ω.2) =
      fun ω ↦ headEmbedCLM b m (WithLp.toLp 2 (varPostMeanCoeff lam σ φ m ω.1 ω.2)) := by
    ext ω; simp [varPostMean_def, headEmbedCLM_apply]
  rw [heq]
  exact (headEmbedCLM b m).continuous.measurable.comp
    ((PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).measurable.comp
      (measurable_varPostMeanCoeff lam σ hφ_meas n m))

private lemma measurable_norm_sq_varPostMean_sub (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ))
    (lam : ℕ → ℝ) (σ : ℝ) {φ : ℕ → X → ℝ} (hφ_meas : ∀ j, Measurable (φ j))
    (n m : ℕ) (g : Lp ℝ 2 μ) :
    Measurable (fun ω : (Fin n → X) × (Fin n → ℝ) ↦
      ‖varPostMean b lam σ φ m ω.1 ω.2 - g‖ ^ 2) := by
  have heq : (fun ω : (Fin n → X) × (Fin n → ℝ) ↦ ‖varPostMean b lam σ φ m ω.1 ω.2 - g‖ ^ 2) =
      fun ω ↦ (∑ j : Fin m, (varPostMeanCoeff lam σ φ m ω.1 ω.2 j - ⟪g, b j.1⟫_ℝ) ^ 2) +
        ∑' j : ℕ, if m ≤ j then ⟪g, b j⟫_ℝ ^ 2 else 0 := by
    ext ω; rw [norm_sq_eq_tsum_inner_sq b]
    have hterm : ∀ j : ℕ, ⟪varPostMean b lam σ φ m ω.1 ω.2 - g, b j⟫_ℝ ^ 2 =
        (if h : j < m then (varPostMeanCoeff lam σ φ m ω.1 ω.2 ⟨j, h⟩ - ⟪g, b j⟫_ℝ) ^ 2
          else 0) + (if m ≤ j then ⟪g, b j⟫_ℝ ^ 2 else 0) := fun j ↦ by
      rw [inner_sub_left, inner_varPostMean_basis]
      by_cases h : j < m <;> [simp [h, not_le.mpr h]; simp [h, not_lt.mp h]]
    simp_rw [hterm]
    rw [Summable.tsum_add
      (summable_of_ne_finset_zero (s := Finset.range m) fun j hj ↦
        dite_eq_right (by simpa using hj))
      (Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
        (fun j ↦ by split_ifs <;> [exact le_rfl; exact sq_nonneg _]) (summable_inner_sq b g))]
    congr 1
    rw [tsum_eq_sum (s := Finset.range m) fun j hj ↦ dite_eq_right (by simpa using hj),
      ← Fin.sum_univ_eq_sum_range _ m]
    exact Finset.sum_congr rfl fun j _ ↦ by simp
  rw [heq]
  exact (Finset.measurable_sum Finset.univ fun j _ ↦
    (((measurable_pi_apply j).comp
      (measurable_varPostMeanCoeff lam σ hφ_meas n m)).sub_const _).pow_const 2).add_const _

private lemma integrable_norm_sq_varPostMean_sub_dataMeasure [IsProbabilityMeasure μ]
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) {lam : ℕ → ℝ} (hlam : ∀ j, 0 ≤ lam j)
    (σ : ℝ) {φ : ℕ → X → ℝ} {Cφ : ℝ} (hφ_meas : ∀ j, Measurable (φ j))
    (hφ_bdd : ∀ j x, |φ j x| ≤ Cφ) {f₀ : X → ℝ} {M₀ : ℝ} (hf₀_meas : Measurable f₀)
    (hf₀_bdd : ∀ x, |f₀ x| ≤ M₀) (n m : ℕ) (g : Lp ℝ 2 μ) :
    Integrable (fun p : (Fin n → X) × (Fin n → ℝ) ↦
      ‖varPostMean b lam σ φ m p.1 (fun i ↦ f₀ (p.1 i) + p.2 i) - g‖ ^ 2)
      (dataMeasure μ σ n) := by
  let M : ℝ := max M₀ 0
  have hM_ge : ∀ x, |f₀ x| ≤ M := fun x ↦ (hf₀_bdd x).trans (le_max_left M₀ 0)
  let L : ℝ := ∑ k : Fin m, lam k.1
  let K : ℝ := (L / σ ^ 2) ^ 2 * Cφ ^ 2 * (m : ℝ) * (n : ℝ)
  have hmeas : Measurable (fun p : (Fin n → X) × (Fin n → ℝ) ↦
      ‖varPostMean b lam σ φ m p.1 (fun i ↦ f₀ (p.1 i) + p.2 i) - g‖ ^ 2) := by
    simpa [Function.comp_def, obsMap_apply] using
      (measurable_norm_sq_varPostMean_sub b lam σ hφ_meas n m g).comp (measurable_obsMap hf₀_meas n)
  refine integrable_dataMeasure_of_snd_bound σ hmeas
    (A := 2 * ‖g‖ ^ 2 + 4 * K * (n : ℝ) * M ^ 2) (B := 4 * K) fun p ↦ ?_
  rw [abs_of_nonneg (sq_nonneg _)]
  have htri := norm_sub_sq_le_two_mul (varPostMean b lam σ φ m p.1 (fun i ↦ f₀ (p.1 i) + p.2 i)) g
  have hnorm : ‖varPostMean b lam σ φ m p.1 (fun i ↦ f₀ (p.1 i) + p.2 i)‖ ^ 2 ≤
      K * ∑ i : Fin n, (f₀ (p.1 i) + p.2 i) ^ 2 :=
    norm_sq_varPostMean_le_of_bound b hlam σ hφ_bdd m
      (Finset.sum_nonneg fun (k : Fin m) _ ↦ hlam k.1)
      (fun j ↦ Finset.single_le_sum (f := fun k : Fin m ↦ lam k.1) (fun k _ ↦ hlam k.1)
        (Finset.mem_univ j)) p.1 (fun i ↦ f₀ (p.1 i) + p.2 i)
  have hbound := hnorm.trans (mul_le_mul_of_nonneg_left (sum_add_sq_le_two_mul hM_ge p.1 p.2)
    (by positivity : 0 ≤ K))
  linarith

/-- The squared $L^2$ error $\|\hat{f}_m^{\mathrm{v}} - g\|^2$ is integrable under
`obsMeasure μ σ f₀ n` for any $g \in L^2(\mathcal{X}, \mu)$. -/
theorem integrable_norm_sq_varPostMean_sub [IsProbabilityMeasure μ]
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) {lam : ℕ → ℝ} (hlam : ∀ j, 0 ≤ lam j)
    (σ : ℝ) {φ : ℕ → X → ℝ} {Cφ : ℝ} (hφ_meas : ∀ j, Measurable (φ j))
    (hφ_bdd : ∀ j x, |φ j x| ≤ Cφ) {f₀ : X → ℝ} {M₀ : ℝ} (hf₀_meas : Measurable f₀)
    (hf₀_bdd : ∀ x, |f₀ x| ≤ M₀) (n m : ℕ) (g : Lp ℝ 2 μ) :
    Integrable (fun ω : (Fin n → X) × (Fin n → ℝ) ↦
      ‖varPostMean b lam σ φ m ω.1 ω.2 - g‖ ^ 2) (obsMeasure μ σ f₀ n) := by
  rw [obsMeasure_def]
  refine (integrable_map_measure
    (measurable_norm_sq_varPostMean_sub b lam σ hφ_meas n m g).aestronglyMeasurable
    (measurable_obsMap hf₀_meas n).aemeasurable).mpr ?_
  simpa [Function.comp_def, obsMap_apply] using
    integrable_norm_sq_varPostMean_sub_dataMeasure b hlam σ hφ_meas hφ_bdd hf₀_meas hf₀_bdd n m g

/-- The squared $L^2$ deviation $\|\hat{f}_m^{\mathrm{v}} - F f_0\|^2$ is integrable under
`obsMeasure μ σ f₀ n`. -/
theorem integrable_norm_sq_varPostMean_sub_shrinkOp [IsProbabilityMeasure μ]
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) {lam : ℕ → ℝ} (hlam : ∀ j, 0 ≤ lam j)
    (σ : ℝ) {φ : ℕ → X → ℝ} {Cφ : ℝ} (hφ_meas : ∀ j, Measurable (φ j))
    (hφ_bdd : ∀ j x, |φ j x| ≤ Cφ) {f₀ : X → ℝ} {M₀ : ℝ} (hf₀_meas : Measurable f₀)
    (hf₀_bdd : ∀ x, |f₀ x| ≤ M₀) (n m : ℕ) (f₀_L2 : Lp ℝ 2 μ) :
    Integrable (fun ω : (Fin n → X) × (Fin n → ℝ) ↦
      ‖varPostMean b lam σ φ m ω.1 ω.2 - shrinkOp b lam σ n m f₀_L2‖ ^ 2)
      (obsMeasure μ σ f₀ n) :=
  integrable_norm_sq_varPostMean_sub b hlam σ hφ_meas hφ_bdd hf₀_meas hf₀_bdd n m
    (shrinkOp b lam σ n m f₀_L2)

end MeasurabilityAndIntegrability

section MainLossBounds

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

omit [MeasurableSpace X] in
private lemma abs_gramErr_le {φ : ℕ → X → ℝ} {Cφ : ℝ} (hφ_bdd : ∀ j x, |φ j x| ≤ Cφ)
    {n : ℕ} (hn : 0 < n) (m : ℕ) (x : Fin n → X) (j k : Fin m) :
    |gramErr φ m x j k| ≤ Cφ ^ 2 + 1 := by
  have hCφ_nn : 0 ≤ Cφ := le_trans (abs_nonneg _) (hφ_bdd 0 (x ⟨0, hn⟩))
  rw [gramErr_apply]
  have hprod : ∀ u : X, |φ j.1 u * φ k.1 u| ≤ Cφ ^ 2 := fun u ↦ by
    rw [abs_mul, sq]; exact mul_le_mul (hφ_bdd j.1 u) (hφ_bdd k.1 u) (abs_nonneg _) hCφ_nn
  exact (abs_sub _ _).trans
    (add_le_add (abs_avg_le_of_bdd hprod hn x) (by split_ifs <;> norm_num))

private lemma badEvent_setIntegral_bound [IsProbabilityMeasure μ]
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) {φ : ℕ → X → ℝ} {Cφ : ℝ}
    (hCφ : 0 < Cφ) (hφ_meas : ∀ j, Measurable (φ j))
    (hφ_ae : ∀ j, (b j : X → ℝ) =ᵐ[μ] φ j) (hφ_bdd : ∀ j x, |φ j x| ≤ Cφ)
    {f₀ : X → ℝ} {M : ℝ} (hf₀_meas : Measurable f₀) (hM_ge : ∀ x, |f₀ x| ≤ M)
    (f₀_L2 : Lp ℝ 2 μ) {lam : ℕ → ℝ} (hlam_anti : Antitone lam) (hlam_nn : ∀ j, 0 ≤ lam j)
    {L σ : ℝ} (hL_ge : lam 0 ≤ L) {n m : ℕ} (hn : 1 ≤ n) (j : Fin m) :
    let B₁ : ℝ := 2 * ‖f₀_L2‖ ^ 2 + 4 * (L / σ ^ 2) ^ 2 * Cφ ^ 2 * (M ^ 2 + σ ^ 2)
    ∫ p in gramBadEventRow φ m n (10 * Cφ ^ 4) j ×ˢ Set.univ,
      ‖varPostMean b lam σ φ m p.1 (fun i ↦ f₀ (p.1 i) + p.2 i) -
        shrinkOp b lam σ n m f₀_L2‖ ^ 2 ∂(dataMeasure μ σ n) ≤
      2 * B₁ * (m : ℝ) ^ 2 * (n : ℝ) ^ 2 * ((n : ℝ) ^ 5)⁻¹ := by
  intro B₁
  have hn_rpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.lt_of_le_of_lt (Nat.zero_le j.1) j.2
  let Ω := gramBadEventRow φ m n (10 * Cφ ^ 4) j
  let g_bad : (Fin n → ℝ) → ℝ := fun ε ↦
    2 * ‖f₀_L2‖ ^ 2 + 4 * (L / σ ^ 2) ^ 2 * Cφ ^ 2 * (m : ℝ) * (n : ℝ) *
      ((n : ℝ) * M ^ 2 + ∑ i : Fin n, (ε i) ^ 2)
  have hsum_int : Integrable (fun ε : Fin n → ℝ ↦ ∑ i : Fin n, (ε i) ^ 2) (noiseMeasure σ n) :=
    integrable_finsetSum Finset.univ fun i _ ↦ integrable_noise_coord_sq σ i
  have hg_bad_int : Integrable g_bad (noiseMeasure σ n) :=
    (integrable_const _).fun_add (((integrable_const _).fun_add hsum_int).const_mul _)
  have hΔ_le_g : ∀ p : (Fin n → X) × (Fin n → ℝ),
      ‖varPostMean b lam σ φ m p.1 (fun i ↦ f₀ (p.1 i) + p.2 i) -
        shrinkOp b lam σ n m f₀_L2‖ ^ 2 ≤ g_bad p.2 := fun p ↦ by
    have htri := norm_sub_sq_le_two_mul
      (varPostMean b lam σ φ m p.1 (fun i ↦ f₀ (p.1 i) + p.2 i)) (shrinkOp b lam σ n m f₀_L2)
    have hsh := norm_sq_shrinkOp_le b hlam_nn σ n m f₀_L2
    have hlam_sq : (lam 0 / σ ^ 2) ^ 2 ≤ (L / σ ^ 2) ^ 2 :=
      pow_le_pow_left₀ (div_nonneg (hlam_nn 0) (sq_nonneg σ))
        (div_le_div_of_nonneg_right hL_ge (sq_nonneg σ)) 2
    have hy_sum := sum_add_sq_le_two_mul hM_ge p.1 p.2
    have hvp' : ‖varPostMean b lam σ φ m p.1 (fun i ↦ f₀ (p.1 i) + p.2 i)‖ ^ 2 ≤
        2 * (L / σ ^ 2) ^ 2 * Cφ ^ 2 * (m : ℝ) * (n : ℝ) *
          ((n : ℝ) * M ^ 2 + ∑ i : Fin n, (p.2 i) ^ 2) :=
      calc _ ≤ (lam 0 / σ ^ 2) ^ 2 * Cφ ^ 2 * (m : ℝ) * (n : ℝ) *
              ∑ i : Fin n, (f₀ (p.1 i) + p.2 i) ^ 2 :=
            norm_sq_varPostMean_le b hlam_anti hlam_nn σ hφ_bdd m p.1 _
        _ ≤ (L / σ ^ 2) ^ 2 * Cφ ^ 2 * (m : ℝ) * (n : ℝ) *
              (2 * ((n : ℝ) * M ^ 2 + ∑ i : Fin n, (p.2 i) ^ 2)) := by gcongr
        _ = _ := by ring
    dsimp only [g_bad]; linarith
  have hset_mono :
      ∫ p in Ω ×ˢ Set.univ, ‖varPostMean b lam σ φ m p.1 (fun i ↦ f₀ (p.1 i) + p.2 i) -
            shrinkOp b lam σ n m f₀_L2‖ ^ 2 ∂(dataMeasure μ σ n) ≤
        (designMeasure μ n).real Ω * ∫ ε, g_bad ε ∂(noiseMeasure σ n) := by
    have h1 := setIntegral_mono_on
      (integrable_norm_sq_varPostMean_sub_dataMeasure b hlam_nn σ hφ_meas hφ_bdd
        hf₀_meas hM_ge n m (shrinkOp b lam σ n m f₀_L2)).integrableOn
      (by rw [dataMeasure_def]; exact (hg_bad_int.comp_snd (designMeasure μ n)).integrableOn)
      ((measurableSet_gramBadEventRow hφ_meas m n (10 * Cφ ^ 4) j).prod MeasurableSet.univ)
      fun p _ ↦ hΔ_le_g p
    have hmul : (fun p : (Fin n → X) × (Fin n → ℝ) ↦ g_bad p.2) = fun p ↦ (1 : ℝ) * g_bad p.2 := by
      ext p; simp
    rw [dataMeasure_def]
    rw [hmul, dataMeasure_def, setIntegral_prod_mul (f := fun _ : Fin n → X ↦ (1 : ℝ)) (g := g_bad)
      Ω Set.univ] at h1
    simpa [smul_eq_mul] using h1
  have hg_bad_integral : ∫ ε, g_bad ε ∂(noiseMeasure σ n) ≤ B₁ * (m : ℝ) * (n : ℝ) ^ 2 := by
    have heval : ∫ ε, g_bad ε ∂(noiseMeasure σ n) = 2 * ‖f₀_L2‖ ^ 2 +
        4 * (L / σ ^ 2) ^ 2 * Cφ ^ 2 * (m : ℝ) * (n : ℝ) ^ 2 * (M ^ 2 + σ ^ 2) := by
      simp only [g_bad]
      rw [integral_add (integrable_const _) (((integrable_const _).fun_add hsum_int).const_mul _),
        integral_const, probReal_univ, one_smul, integral_const_mul,
        integral_add (integrable_const _) hsum_int, integral_const, probReal_univ, one_smul,
        integral_finsetSum Finset.univ fun i _ ↦ integrable_noise_coord_sq σ i]
      simp_rw [integral_noise_coord_sq]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hmn_ge1 : (1 : ℝ) ≤ (m : ℝ) * (n : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hn); nlinarith
    have hterm1 := le_mul_of_one_le_right (by positivity : 0 ≤ 2 * ‖f₀_L2‖ ^ 2) hmn_ge1
    rw [heval]; dsimp only [B₁]; linarith
  have hPΩ : (designMeasure μ n).real Ω ≤ 2 * (m : ℝ) * ((n : ℝ) ^ 5)⁻¹ := by
    have h1 := designMeasure_gramBadEventRow_le b hCφ hφ_meas hφ_ae hφ_bdd m hn
      (C := 10 * Cφ ^ 4) (by positivity) j
    have hexp : -(10 * Cφ ^ 4 / (2 * Cφ ^ 4)) = -5 := by field_simp [hCφ.ne']; ring
    have hrpow : (n : ℝ) ^ (-(10 * Cφ ^ 4 / (2 * Cφ ^ 4))) = ((n : ℝ) ^ 5)⁻¹ := by
      rw [hexp, Real.rpow_neg hn_rpos.le, show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
    rwa [hrpow] at h1
  have hg_bad_nn : 0 ≤ ∫ ε, g_bad ε ∂(noiseMeasure σ n) :=
    integral_nonneg fun ε ↦ add_nonneg (by positivity) (mul_nonneg (by positivity)
      (add_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))
  calc _ ≤ (designMeasure μ n).real Ω * ∫ ε, g_bad ε ∂(noiseMeasure σ n) := hset_mono
    _ ≤ (2 * (m : ℝ) * ((n : ℝ) ^ 5)⁻¹) * (B₁ * (m : ℝ) * (n : ℝ) ^ 2) :=
        mul_le_mul hPΩ hg_bad_integral hg_bad_nn (by positivity)
    _ = 2 * B₁ * (m : ℝ) ^ 2 * (n : ℝ) ^ 2 * ((n : ℝ) ^ 5)⁻¹ := by ring

/-- **Core mean deviation bound** (eq. `e:pzerodelta`, Appendix A.6, line 772), valid for
$n$-dependent antitone uniformly bounded eigenvalues $\lambda_{n,j} \ge 0$:
$\mathrm{E}_0 \|\hat{f}_m^{\mathrm{v}} - F f_0\|^2 \lesssim W_n$. -/
theorem expected_norm_sq_varPostMean_sub_shrinkOp_le [IsProbabilityMeasure μ]
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) {φ : ℕ → X → ℝ} {Cφ : ℝ}
    (hCφ : 0 < Cφ) (hφ_meas : ∀ j, Measurable (φ j))
    (hφ_ae : ∀ j, (b j : X → ℝ) =ᵐ[μ] φ j) (hφ_bdd : ∀ j x, |φ j x| ≤ Cφ)
    {f₀ : X → ℝ} {M₀ : ℝ} (hf₀_meas : Measurable f₀) (hf₀_bdd : ∀ x, |f₀ x| ≤ M₀)
    (f₀_L2 : Lp ℝ 2 μ) (hf₀_ae : (f₀_L2 : X → ℝ) =ᵐ[μ] f₀)
    {m : ℕ → ℕ} {lam : ℕ → ℕ → ℝ} (hlam_anti : ∀ n, Antitone (lam n))
    (hlam_nn : ∀ n j, 0 ≤ lam n j) (hlam_bdd : ∃ L, ∀ n, lam n 0 ≤ L)
    {σ : ℝ} (hσ : 0 < σ)
    (hm_tendsto : Filter.Tendsto (fun n : ℕ ↦ (m n : ℝ) ^ 2 * Real.log n / n)
      Filter.atTop (𝓝 0)) :
    ∃ K > 0, ∀ᶠ n in Filter.atTop,
      ∫ ω, ‖varPostMean b (lam n) σ φ (m n) ω.1 ω.2 -
          shrinkOp b (lam n) σ n (m n) f₀_L2‖ ^ 2 ∂(obsMeasure μ σ f₀ n) ≤
        K * varTerm (lam n) σ n (m n) := by
  obtain ⟨L₀, hL₀⟩ := hlam_bdd
  let L : ℝ := max L₀ 0
  have hL_ge : ∀ n, lam n 0 ≤ L := fun n ↦ (hL₀ n).trans (le_max_left L₀ 0)
  let M : ℝ := max M₀ 0
  have hM_ge : ∀ x, |f₀ x| ≤ M := fun x ↦ (hf₀_bdd x).trans (le_max_left M₀ 0)
  let C : ℝ := 10 * Cφ ^ 4
  have hC_pos : 0 < C := by positivity
  let B₁ : ℝ := 2 * ‖f₀_L2‖ ^ 2 + 4 * (L / σ ^ 2) ^ 2 * Cφ ^ 2 * (M ^ 2 + σ ^ 2)
  let K : ℝ := 4 * (Cφ ^ 2 * ‖f₀_L2‖ ^ 2 + σ ^ 2) + 8 * B₁ * (Cφ ^ 2 + 1) ^ 2
  refine ⟨K, by positivity, ?_⟩
  have hev_small : ∀ᶠ n : ℕ in atTop, 2 * C * ((m n : ℝ) ^ 2 * Real.log n / n) ≤ 1 / 2 :=
    ((by simpa using hm_tendsto.const_mul (2 * C) : Tendsto
      (fun n : ℕ ↦ 2 * C * ((m n : ℝ) ^ 2 * Real.log n / n)) atTop (𝓝 0)).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun _ h ↦ h.le
  have hev_one : ∀ᶠ n : ℕ in atTop, (m n : ℝ) ^ 2 * Real.log n / n ≤ 1 :=
    (hm_tendsto.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))).mono fun _ h ↦ h.le
  filter_upwards [hev_small, hev_one, eventually_ge_atTop 3] with n hsmall hone hge3
  have hn_ge1 : 1 ≤ n := by omega
  have hn_pos : 0 < n := by omega
  have hn_rpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hlog_ge1 : 1 ≤ Real.log (n : ℝ) := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hge3
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hm_sq_le : (m n : ℝ) ^ 2 ≤ (n : ℝ) :=
    (le_mul_of_one_le_right (sq_nonneg _) hlog_ge1).trans ((div_le_one hn_rpos).mp hone)
  have hm_cube_le : (m n : ℝ) ^ 3 ≤ (n : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge1
    rcases le_or_gt (m n : ℝ) 1 with h1 | h1
    · nlinarith [sq_nonneg (m n : ℝ)]
    · have : (m n : ℝ) ≤ (n : ℝ) := by nlinarith
      nlinarith [sq_nonneg (m n : ℝ)]
  let Δ : (Fin n → X) × (Fin n → ℝ) → ℝ := fun p ↦
    ‖varPostMean b (lam n) σ φ (m n) p.1 (fun i ↦ f₀ (p.1 i) + p.2 i) -
      shrinkOp b (lam n) σ n (m n) f₀_L2‖ ^ 2
  have hΔ_int : Integrable Δ (dataMeasure μ σ n) :=
    integrable_norm_sq_varPostMean_sub_dataMeasure b (hlam_nn n) σ hφ_meas hφ_bdd
      hf₀_meas hf₀_bdd n (m n) (shrinkOp b (lam n) σ n (m n) f₀_L2)
  rw [obsMeasure_def, integral_map (measurable_obsMap hf₀_meas n).aemeasurable
    (measurable_norm_sq_varPostMean_sub b (lam n) σ hφ_meas n (m n) _).aestronglyMeasurable]
  simp_rw [obsMap_apply]; change ∫ p, Δ p ∂(dataMeasure μ σ n) ≤ _
  let T1 : (Fin n → X) × (Fin n → ℝ) → ℝ := fun p ↦
    empScoreResidualSq b (lam n) σ φ (m n) f₀_L2 p.1 (fun i ↦ f₀ (p.1 i) + p.2 i)
  have hT1_int : Integrable T1 (dataMeasure μ σ n) := by
    simp_rw [T1, empScoreResidualSq_def]
    exact integrable_finsetSum Finset.univ fun j _ ↦
      integrable_empScoreResidualSq_term b (lam n) σ hφ_meas hφ_bdd hf₀_meas hf₀_bdd f₀_L2 hn_pos
        (m n) j
  let S_bad : Fin (m n) → Set ((Fin n → X) × (Fin n → ℝ)) :=
    fun j ↦ gramBadEventRow φ (m n) n C j ×ˢ Set.univ
  have hS_bad_meas : ∀ j : Fin (m n), MeasurableSet (S_bad j) :=
    fun j ↦ (measurableSet_gramBadEventRow hφ_meas (m n) n C j).prod MeasurableSet.univ
  have hpt : ∀ p : (Fin n → X) × (Fin n → ℝ),
      Δ p ≤ 2 * T1 p + (1 / 2) * Δ p + 2 * (m n : ℝ) * (Cφ ^ 2 + 1) ^ 2 *
          ∑ j : Fin (m n), (nuWeight (lam n) σ n j.1) ^ 2 * (S_bad j).indicator Δ p := fun p ↦ by
    have hdec := norm_sq_varPostMean_sub_shrinkOp_le_decomp b (hlam_nn n) hσ φ hn_pos (m n)
      f₀_L2 p.1 (fun i ↦ f₀ (p.1 i) + p.2 i)
    have hfac_nn : 0 ≤ (m n : ℝ) * (C * Real.log (n : ℝ) / (n : ℝ)) * Δ p :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (div_nonneg (mul_nonneg hC_pos.le (by linarith)) hn_rpos.le)) (sq_nonneg _)
    have hrow : ∀ j : Fin (m n),
        Δ p * (∑ k : Fin (m n), (gramErr φ (m n) p.1 j k) ^ 2) ≤
          ((m n : ℝ) * (C * Real.log (n : ℝ) / (n : ℝ))) * Δ p +
            ((m n : ℝ) * (Cφ ^ 2 + 1) ^ 2) * (S_bad j).indicator Δ p := fun j ↦ by
      by_cases hx : p.1 ∈ gramBadEventRow φ (m n) n C j
      · rw [Set.indicator_of_mem (show p ∈ S_bad j from ⟨hx, Set.mem_univ _⟩)]
        have hgram_sum : ∑ k : Fin (m n), (gramErr φ (m n) p.1 j k) ^ 2 ≤
            (m n : ℝ) * (Cφ ^ 2 + 1) ^ 2 :=
          calc _ ≤ ∑ _ : Fin (m n), (Cφ ^ 2 + 1) ^ 2 := Finset.sum_le_sum fun k _ ↦
                sq_le_of_abs_le (abs_gramErr_le hφ_bdd hn_pos (m n) p.1 j k)
            _ = _ := by simp
        linarith [mul_le_mul_of_nonneg_left hgram_sum (show 0 ≤ Δ p from sq_nonneg _)]
      · rw [Set.indicator_of_notMem (show p ∉ S_bad j from fun h ↦ hx h.1), mul_zero, add_zero]
        have hgram_sum : ∑ k : Fin (m n), (gramErr φ (m n) p.1 j k) ^ 2 ≤
            (m n : ℝ) * (C * Real.log (n : ℝ) / (n : ℝ)) :=
          calc _ ≤ ∑ _ : Fin (m n), (C * Real.log (n : ℝ) / (n : ℝ)) :=
                Finset.sum_le_sum fun k _ ↦ by
                  by_contra hlt; rw [gramBadEventRow_def] at hx; exact hx ⟨k, not_le.mp hlt⟩
            _ = _ := by simp
        linarith [mul_le_mul_of_nonneg_left hgram_sum (show 0 ≤ Δ p from sq_nonneg _)]
    have hnu_sum : ∑ j : Fin (m n), (nuWeight (lam n) σ n j.1) ^ 2 ≤ (m n : ℝ) :=
      calc _ ≤ ∑ _ : Fin (m n), (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
            nlinarith [nuWeight_nonneg (hlam_nn n) σ n j.1, nuWeight_le_one (hlam_nn n) σ n j.1]
        _ = _ := by simp
    have hsum_bd :
        ∑ j : Fin (m n), (nuWeight (lam n) σ n j.1) ^ 2 * Δ p *
            (∑ k : Fin (m n), (gramErr φ (m n) p.1 j k) ^ 2) ≤
          (C * ((m n : ℝ) ^ 2 * Real.log (n : ℝ) / (n : ℝ))) * Δ p +
            (m n : ℝ) * (Cφ ^ 2 + 1) ^ 2 *
              ∑ j : Fin (m n), (nuWeight (lam n) σ n j.1) ^ 2 * (S_bad j).indicator Δ p := by
      calc _ = ∑ j : Fin (m n), (nuWeight (lam n) σ n j.1) ^ 2 *
              (Δ p * (∑ k : Fin (m n), (gramErr φ (m n) p.1 j k) ^ 2)) :=
            Finset.sum_congr rfl fun j _ ↦ by ring
        _ ≤ ∑ j : Fin (m n), (nuWeight (lam n) σ n j.1) ^ 2 *
              (((m n : ℝ) * (C * Real.log (n : ℝ) / (n : ℝ))) * Δ p +
                ((m n : ℝ) * (Cφ ^ 2 + 1) ^ 2) * (S_bad j).indicator Δ p) :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hrow j) (sq_nonneg _)
        _ = (∑ j : Fin (m n), (nuWeight (lam n) σ n j.1) ^ 2) *
              ((m n : ℝ) * (C * Real.log (n : ℝ) / (n : ℝ)) * Δ p) +
            (m n : ℝ) * (Cφ ^ 2 + 1) ^ 2 *
              ∑ j : Fin (m n), (nuWeight (lam n) σ n j.1) ^ 2 * (S_bad j).indicator Δ p := by
            simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.mul_sum]
            congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
        _ ≤ (m n : ℝ) * ((m n : ℝ) * (C * Real.log (n : ℝ) / (n : ℝ)) * Δ p) +
            (m n : ℝ) * (Cφ ^ 2 + 1) ^ 2 *
              ∑ j : Fin (m n), (nuWeight (lam n) σ n j.1) ^ 2 * (S_bad j).indicator Δ p := by gcongr
        _ = _ := by ring
    have hhalf := mul_le_mul_of_nonneg_right
      (show 2 * (C * ((m n : ℝ) ^ 2 * Real.log (n : ℝ) / (n : ℝ))) ≤ 1 / 2 by linarith)
      (show 0 ≤ Δ p from sq_nonneg _)
    have hdec' : Δ p ≤ 2 * T1 p + 2 * ∑ j : Fin (m n), (nuWeight (lam n) σ n j.1) ^ 2 * Δ p *
        (∑ k : Fin (m n), (gramErr φ (m n) p.1 j k) ^ 2) := hdec
    linarith
  have hbad_int_each : ∀ j : Fin (m n),
      Integrable (fun p ↦ (nuWeight (lam n) σ n j.1) ^ 2 * (S_bad j).indicator Δ p)
        (dataMeasure μ σ n) := fun j ↦ (hΔ_int.indicator (hS_bad_meas j)).const_mul _
  have hbad_sum_int : Integrable (fun p ↦ 2 * (m n : ℝ) * (Cφ ^ 2 + 1) ^ 2 *
      ∑ j : Fin (m n), (nuWeight (lam n) σ n j.1) ^ 2 * (S_bad j).indicator Δ p)
      (dataMeasure μ σ n) :=
    (integrable_finsetSum Finset.univ fun j _ ↦ hbad_int_each j).const_mul _
  have hint_le : ∫ p, Δ p ∂(dataMeasure μ σ n) ≤
      2 * (∫ p, T1 p ∂(dataMeasure μ σ n)) + (1 / 2) * (∫ p, Δ p ∂(dataMeasure μ σ n)) +
        2 * (m n : ℝ) * (Cφ ^ 2 + 1) ^ 2 *
          ∑ j : Fin (m n), (nuWeight (lam n) σ n j.1) ^ 2 *
            ∫ p in S_bad j, Δ p ∂(dataMeasure μ σ n) := by
    have hmono := integral_mono hΔ_int
      (((hT1_int.const_mul 2).fun_add (hΔ_int.const_mul (1 / 2))).fun_add hbad_sum_int) hpt
    rw [integral_add ((hT1_int.const_mul 2).fun_add (hΔ_int.const_mul (1 / 2))) hbad_sum_int,
      integral_add (hT1_int.const_mul 2) (hΔ_int.const_mul (1 / 2)),
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_finsetSum Finset.univ fun j _ ↦ hbad_int_each j] at hmono
    rwa [Finset.sum_congr rfl fun j _ ↦ by rw [integral_const_mul, integral_indicator
      (hS_bad_meas j)]] at hmono
  have hT1_le := integral_empScoreResidualSq_le b (hlam_nn n) σ hφ_meas hφ_ae hφ_bdd
    hf₀_meas hf₀_bdd f₀_L2 hf₀_ae n (m n)
  have hbad_total :
      2 * (m n : ℝ) * (Cφ ^ 2 + 1) ^ 2 * ∑ j : Fin (m n), (nuWeight (lam n) σ n j.1) ^ 2 *
            ∫ p in S_bad j, Δ p ∂(dataMeasure μ σ n) ≤
        4 * B₁ * (Cφ ^ 2 + 1) ^ 2 * varTerm (lam n) σ n (m n) := by
    have hsum_nu : ∑ j : Fin (m n), (nuWeight (lam n) σ n j.1) ^ 2 =
        (n : ℝ) * varTerm (lam n) σ n (m n) := by
      rw [varTerm_def, ← Fin.sum_univ_eq_sum_range _ (m n), ← mul_assoc,
        mul_inv_cancel₀ hn_rpos.ne', one_mul]
    have hfac_le : (m n : ℝ) ^ 3 * (n : ℝ) ^ 3 * ((n : ℝ) ^ 5)⁻¹ ≤ 1 :=
      (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hm_cube_le
        (pow_nonneg hn_rpos.le 3)).trans_eq (by ring)) (by positivity)).trans_eq
        (mul_inv_cancel₀ (pow_pos hn_rpos 5).ne')
    calc _ ≤ 2 * (m n : ℝ) * (Cφ ^ 2 + 1) ^ 2 *
            ∑ j : Fin (m n), (nuWeight (lam n) σ n j.1) ^ 2 *
              (2 * B₁ * (m n : ℝ) ^ 2 * (n : ℝ) ^ 2 * ((n : ℝ) ^ 5)⁻¹) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
            (badEvent_setIntegral_bound b hCφ hφ_meas hφ_ae hφ_bdd hf₀_meas hM_ge f₀_L2
              (hlam_anti n) (hlam_nn n) (hL_ge n) hn_ge1 j) (sq_nonneg _)) (by positivity)
      _ = 4 * B₁ * (Cφ ^ 2 + 1) ^ 2 * ((m n : ℝ) ^ 3 * (n : ℝ) ^ 3 * ((n : ℝ) ^ 5)⁻¹) *
            varTerm (lam n) σ n (m n) := by rw [← Finset.sum_mul, hsum_nu]; ring
      _ ≤ 4 * B₁ * (Cφ ^ 2 + 1) ^ 2 * 1 * varTerm (lam n) σ n (m n) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfac_le (by positivity))
            (varTerm_nonneg _ _ _ _)
      _ = _ := by ring
  dsimp only [K]; linarith

/-- **Generalized Lemma `l:loss`** (eq. `e:convRate`) for $n$-dependent antitone uniformly
bounded eigenvalues $\lambda_{n,j} \ge 0$:
$\mathrm{E}_0 \|\hat{f}_m^{\mathrm{v}} - f_0\|^2 \lesssim B_n + W_n$. -/
theorem lemma_loss_general [IsProbabilityMeasure μ]
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) {φ : ℕ → X → ℝ} {Cφ : ℝ}
    (hCφ : 0 < Cφ) (hφ_meas : ∀ j, Measurable (φ j))
    (hφ_ae : ∀ j, (b j : X → ℝ) =ᵐ[μ] φ j) (hφ_bdd : ∀ j x, |φ j x| ≤ Cφ)
    {f₀ : X → ℝ} {M₀ : ℝ} (hf₀_meas : Measurable f₀) (hf₀_bdd : ∀ x, |f₀ x| ≤ M₀)
    (f₀_L2 : Lp ℝ 2 μ) (hf₀_ae : (f₀_L2 : X → ℝ) =ᵐ[μ] f₀)
    {m : ℕ → ℕ} {lam : ℕ → ℕ → ℝ} (hlam_anti : ∀ n, Antitone (lam n))
    (hlam_nn : ∀ n j, 0 ≤ lam n j) (hlam_bdd : ∃ L, ∀ n, lam n 0 ≤ L)
    {σ : ℝ} (hσ : 0 < σ)
    (hm_tendsto : Filter.Tendsto (fun n : ℕ ↦ (m n : ℝ) ^ 2 * Real.log n / n)
      Filter.atTop (𝓝 0)) :
    ∃ K > 0, ∀ᶠ n in Filter.atTop,
      ∫ ω, ‖varPostMean b (lam n) σ φ (m n) ω.1 ω.2 - f₀_L2‖ ^ 2 ∂(obsMeasure μ σ f₀ n) ≤
        K * (biasTerm b (lam n) σ n (m n) f₀_L2 + varTerm (lam n) σ n (m n)) := by
  obtain ⟨K₀, hK₀_pos, hev⟩ :=
    expected_norm_sq_varPostMean_sub_shrinkOp_le b hCφ hφ_meas hφ_ae hφ_bdd hf₀_meas hf₀_bdd
      f₀_L2 hf₀_ae hlam_anti hlam_nn hlam_bdd hσ hm_tendsto
  refine ⟨max (2 * K₀) 2, lt_of_lt_of_le (by norm_num) (le_max_right _ _), ?_⟩
  filter_upwards [hev] with n hdelta
  have : IsProbabilityMeasure (obsMeasure μ σ f₀ n) :=
    isProbabilityMeasure_obsMeasure μ σ hf₀_meas n
  have hint_full := integrable_norm_sq_varPostMean_sub b (hlam_nn n) σ hφ_meas hφ_bdd
    hf₀_meas hf₀_bdd n (m n) f₀_L2
  have hint_delta := integrable_norm_sq_varPostMean_sub_shrinkOp b (hlam_nn n) σ hφ_meas hφ_bdd
    hf₀_meas hf₀_bdd n (m n) f₀_L2
  have hpt : ∀ ω : (Fin n → X) × (Fin n → ℝ),
      ‖varPostMean b (lam n) σ φ (m n) ω.1 ω.2 - f₀_L2‖ ^ 2 ≤
        2 * ‖varPostMean b (lam n) σ φ (m n) ω.1 ω.2 -
            shrinkOp b (lam n) σ n (m n) f₀_L2‖ ^ 2 +
          2 * biasTerm b (lam n) σ n (m n) f₀_L2 := fun ω ↦ by
    have hsplit : varPostMean b (lam n) σ φ (m n) ω.1 ω.2 - f₀_L2 =
        (varPostMean b (lam n) σ φ (m n) ω.1 ω.2 - shrinkOp b (lam n) σ n (m n) f₀_L2) -
          (f₀_L2 - shrinkOp b (lam n) σ n (m n) f₀_L2) := by abel
    rw [hsplit, ← norm_sq_sub_shrinkOp_eq_biasTerm b (lam n) σ n (m n) f₀_L2]
    exact norm_sub_sq_le_two_mul _ _
  have hmono := integral_mono hint_full
    ((hint_delta.const_mul 2).fun_add (integrable_const _)) hpt
  rw [integral_add (hint_delta.const_mul 2) (integrable_const _), integral_const_mul,
    integral_const, probReal_univ, one_smul] at hmono
  have hB_le := mul_le_mul_of_nonneg_right (le_max_right (2 * K₀) 2)
    (biasTerm_nonneg b (lam n) σ n (m n) f₀_L2)
  have hW_le := mul_le_mul_of_nonneg_right (le_max_left (2 * K₀) 2)
    (varTerm_nonneg (lam n) σ n (m n))
  linarith

/-- **Lemma `l:loss`** (Section 3, eqs. `e:convRate`, `def:bias:var`): for any bounded
$f_0 \in L^2(\mathcal{X}, \mu)$ and $m_n^2 \log n / n \to 0$,
$\mathrm{P}_0 \|\hat{f}_m^{\mathrm{v}} - f_0\|^2 \lesssim B_n + W_n$. -/
theorem lemma_loss [IsProbabilityMeasure μ]
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) {φ : ℕ → X → ℝ} {Cφ : ℝ}
    (hCφ : 0 < Cφ) (hφ_meas : ∀ j, Measurable (φ j))
    (hφ_ae : ∀ j, (b j : X → ℝ) =ᵐ[μ] φ j) (hφ_bdd : ∀ j x, |φ j x| ≤ Cφ)
    {f₀ : X → ℝ} {M₀ : ℝ} (hf₀_meas : Measurable f₀) (hf₀_bdd : ∀ x, |f₀ x| ≤ M₀)
    (f₀_L2 : Lp ℝ 2 μ) (hf₀_ae : (f₀_L2 : X → ℝ) =ᵐ[μ] f₀)
    {m : ℕ → ℕ} {lam : ℕ → ℝ} (hlam_anti : Antitone lam) (hlam_nn : ∀ j, 0 ≤ lam j)
    {σ : ℝ} (hσ : 0 < σ)
    (hm_tendsto : Filter.Tendsto (fun n : ℕ ↦ (m n : ℝ) ^ 2 * Real.log n / n)
      Filter.atTop (𝓝 0)) :
    ∃ K > 0, ∀ᶠ n in Filter.atTop,
      ∫ ω, ‖varPostMean b lam σ φ (m n) ω.1 ω.2 - f₀_L2‖ ^ 2 ∂(obsMeasure μ σ f₀ n) ≤
        K * (biasTerm b lam σ n (m n) f₀_L2 + varTerm lam σ n (m n)) :=
  lemma_loss_general b hCφ hφ_meas hφ_ae hφ_bdd hf₀_meas hf₀_bdd f₀_L2 hf₀_ae
    (fun _ ↦ hlam_anti) (fun _ ↦ hlam_nn) ⟨lam 0, fun _ ↦ le_rfl⟩ hσ hm_tendsto

end MainLossBounds

end Papers.arxiv_2212_11031

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksandr Aravkin, James Burke, Aleksei
   Sholokhov, Peng Zheng, "Analysis of Relaxation Methods for Feature Selection in Mixed Effects
   Models", arXiv:2209.10575 (v2), https://arxiv.org/abs/2209.10575. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Order.Filter.Extr
public import Papers.arxiv_2209_10575.GaussianSublevel
public import Papers.arxiv_2209_10575.LogBarrier
public import Papers.arxiv_2209_10575.Model

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Topology.Instances.Matrix

/-!
# Spectral Bounds and Existence of Minimizers for Linear Mixed-Effects Models

Formalization under standard Lean axioms of marginal-covariance eigenvalue bounds, MLE minimizer
existence for unregularized linear mixed-effects (LME) models, level compactness and minimizer
existence for regularized diagonal-covariance LME feature selection, and a real-carrier
counterexample to the `(n + 1) / 2` spectral lower-bound prefactor in Aravkin, Burke, Sholokhov,
and Zheng (`arXiv:2209.10575v2`).

## Main declarations

- `lmeNegLogLik_eq_gaussianQuadLogDet`, `lmeNegLogLik_ge_half_card_mul_log`,
  `lmeDiagNegLogLik_ge_half_card_mul_log`: Gaussian-kernel identity and sharp uniform bound.
- `omegaMinGroup`, `omegaMin`, `omegaMinGroup_le_minEigenvalue_omegaMat`,
  `minEigenvalue_lambda_le_omegaMin_le_minEigenvalue_blockOmega`: groupwise/global eigenvalue chain.
- `isClosed_range_residualVec`, `isClosed_image_blockOmega_posSemidef`, `exists_minOn_lmeNegLogLik`:
  closedness of affine/cone images and unregularized MLE existence.
- `lowerSemicontinuous_regularizedLmeObj`, `isLevelCompact_lmeDiagNegLogLik_add`,
  `exists_finite_minOn_lmeDiagNegLogLik_add`, `exists_minOn_lmeDiagNegLogLik_add`: level compactness
  and global minimizer existence for regularized LME feature selection.
- `not_lmeDiagNegLogLik_ge_half_card_add_one_mul_log`: concrete $(1, 1, 1, 1)$ LME counterexample
  to the `(n + 1) / 2` prefactor in `arXiv:2209.10575v2`.
-/

public section

namespace Papers.arxiv_2209_10575

open Filter Matrix Set
open scoped Topology ComplexOrder Matrix.Norms.L2Operator

/-! ### Block Representation and Uniform Spectral Lower Bounds -/

private lemma dotProduct_blockDiag_mulVec {m : ℕ} {n : Fin m → ℕ}
    (u : (Σ i, Fin (n i)) → ℝ) (M : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (v : (Σ i, Fin (n i)) → ℝ) : dotProduct u (Matrix.blockDiagonal' M *ᵥ v) =
      ∑ i : Fin m, dotProduct (fun j ↦ u ⟨i, j⟩) (M i *ᵥ fun j ↦ v ⟨i, j⟩) := by
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ congrArg (u ⟨i, j⟩ * ·) ?_
  rw [Finset.sum_eq_single i (fun i' _ hi' ↦ Finset.sum_eq_zero fun l _ ↦ by
    rw [Matrix.blockDiagonal'_apply_ne M j l hi'.symm, zero_mul]) (by simp)]
  simp [Matrix.blockDiagonal'_apply_eq]

/-- Representation of $\mathcal{L}_{ML}(\beta, \Gamma)$ via `gaussianQuadLogDet`. -/
theorem lmeNegLogLik_eq_gaussianQuadLogDet {m p q : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (β : EuclideanSpace ℝ (Fin p)) (Γ : Matrix (Fin q) (Fin q) ℝ)
    (hΛ : ∀ i, (Λ i).PosDef) (hΓ : Γ.PosSemidef) : lmeNegLogLik n X Z Y Λ β Γ =
      gaussianQuadLogDet (residualVec n X Y β) (blockOmega n Z Λ Γ) := by
  rw [lmeNegLogLik_eq_block n X Z Y Λ β Γ hΛ hΓ, gaussianQuadLogDet_def]

private lemma blockOmega_zero_eq_blockDiagonal' {m q : ℕ} (n : Fin m → ℕ)
    (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ) :
    blockOmega n Z Λ 0 = Matrix.blockDiagonal' Λ := by
  rw [blockOmega_def]; congr 1; ext i j k; simp [omegaMat_def]

/-- Positive definiteness of `Matrix.blockDiagonal' Λ` when every `Λ i` is positive definite. -/
theorem posDef_blockDiagonal'_of_posDef {m : ℕ} (n : Fin m → ℕ)
    (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ) (hΛ : ∀ i, (Λ i).PosDef) :
    (Matrix.blockDiagonal' Λ).PosDef := by
  rw [← blockOmega_zero_eq_blockDiagonal' n (fun _ ↦ (0 : Matrix _ (Fin 0) ℝ)) Λ]
  exact posDef_blockOmega n _ Λ 0 hΛ Matrix.PosSemidef.zero

private lemma minEigenvalue_lambda_mul_norm_sq_le_blockOmega {m q : ℕ} (n : Fin m → ℕ)
    [Nonempty (Σ i, Fin (n i))] (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ) (Γ : Matrix (Fin q) (Fin q) ℝ)
    (hΛ : ∀ i, (Λ i).PosDef) (hΓ : Γ.PosSemidef) (x : EuclideanSpace ℝ (Σ i, Fin (n i))) :
    minEigenvalue (Matrix.blockDiagonal' Λ)
        (isHermitian_blockDiagonal' n Λ fun i ↦ (hΛ i).isHermitian) * ‖x‖ ^ 2 ≤
      dotProduct x.ofLp (blockOmega n Z Λ Γ *ᵥ x.ofLp) := by
  refine (minEigenvalue_mul_norm_sq_le_dotProduct (Matrix.blockDiagonal' Λ)
    (isHermitian_blockDiagonal' n Λ fun i ↦ (hΛ i).isHermitian) x).trans ?_
  rw [blockOmega_def, dotProduct_blockDiag_mulVec, dotProduct_blockDiag_mulVec]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  let xi : Fin (n i) → ℝ := fun j ↦ x ⟨i, j⟩
  have hdiff : dotProduct xi (omegaMat (Z i) (Λ i) Γ *ᵥ xi) - dotProduct xi (Λ i *ᵥ xi) =
      dotProduct ((Z i)ᵀ *ᵥ xi) (Γ *ᵥ ((Z i)ᵀ *ᵥ xi)) := by
    rw [omegaMat_def, Matrix.add_mulVec, dotProduct_add, add_sub_cancel_right, Matrix.mul_assoc,
      ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_transpose]
  linarith [show 0 ≤ dotProduct ((Z i)ᵀ *ᵥ xi) (Γ *ᵥ ((Z i)ᵀ *ᵥ xi)) by
    simpa only [star_trivial] using hΓ.dotProduct_mulVec_nonneg ((Z i)ᵀ *ᵥ xi)]

section UniformSpectralBounds
variable {m p q : ℕ} [NeZero m] (n : Fin m → ℕ) (hn : ∀ i, 0 < n i)
  (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
  (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)

/-- Sharp uniform spectral lower bound $\frac{n}{2} \ln \mu_{\min}(\Lambda) \le
\mathcal{L}_{ML}(\beta, \Gamma)$. -/
theorem lmeNegLogLik_ge_half_card_mul_log (β : EuclideanSpace ℝ (Fin p))
    (Γ : Matrix (Fin q) (Fin q) ℝ) (hΛ : ∀ i, (Λ i).PosDef) (hΓ : Γ.PosSemidef) :
    let _ : Nonempty (Σ i, Fin (n i)) := ⟨⟨0, ⟨0, hn 0⟩⟩⟩
    (Fintype.card (Σ i, Fin (n i)) : ℝ) / 2 * Real.log (minEigenvalue (Matrix.blockDiagonal' Λ)
      (isHermitian_blockDiagonal' n Λ fun i ↦ (hΛ i).isHermitian)) ≤
      lmeNegLogLik n X Z Y Λ β Γ := by
  let _ : Nonempty (Σ i, Fin (n i)) := ⟨⟨0, ⟨0, hn 0⟩⟩⟩
  have hΩ := posDef_blockOmega n Z Λ Γ hΛ hΓ
  have hle := minEigenvalue_lambda_le_minEigenvalue_blockOmega n hn Z Λ Γ hΛ hΓ
  rw [lmeNegLogLik_eq_gaussianQuadLogDet n X Z Y Λ β Γ hΛ hΓ]
  exact gaussianQuadLogDet_ge_half_card_mul_log hΩ
    (minEigenvalue_pos (posDef_blockDiagonal'_of_posDef n Λ hΛ)) fun x ↦
    (mul_le_mul_of_nonneg_right hle (sq_nonneg ‖x‖)).trans
      (minEigenvalue_mul_norm_sq_le_dotProduct (blockOmega n Z Λ Γ) hΩ.isHermitian x)

/-- Sharp uniform spectral lower bound for $\mathcal{L}(\beta, \gamma)$ on $\mathcal{C}$. -/
theorem lmeDiagNegLogLik_ge_half_card_mul_log (β : EuclideanSpace ℝ (Fin p))
    (γ : EuclideanSpace ℝ (Fin q)) (hΛ : ∀ i, (Λ i).PosDef) (hγ : ∀ j, 0 ≤ γ j) :
    let _ : Nonempty (Σ i, Fin (n i)) := ⟨⟨0, ⟨0, hn 0⟩⟩⟩
    (Fintype.card (Σ i, Fin (n i)) : ℝ) / 2 * Real.log (minEigenvalue (Matrix.blockDiagonal' Λ)
      (isHermitian_blockDiagonal' n Λ fun i ↦ (hΛ i).isHermitian)) ≤
      lmeDiagNegLogLik n X Z Y Λ β γ :=
  lmeNegLogLik_ge_half_card_mul_log n hn X Z Y Λ β (Matrix.diagonal γ) hΛ
    (Matrix.PosSemidef.diagonal hγ)
end UniformSpectralBounds

/-! ### Groupwise and Global Eigenvalue Quantities `omegaMinGroup` and `omegaMin` -/

private lemma le_minEigenvalue_of_quad_le {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (B : Matrix ι ι ℝ) (hB : B.IsHermitian) {c : ℝ}
    (hc : ∀ x : EuclideanSpace ℝ ι, c * ‖x‖ ^ 2 ≤ dotProduct x.ofLp (B *ᵥ x.ofLp)) :
    c ≤ minEigenvalue B hB := by
  obtain ⟨k₀, -, hk₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty hB.eigenvalues
  let v : EuclideanSpace ℝ ι := hB.eigenvectorBasis k₀
  have hv_sq : ‖v‖ ^ 2 = 1 := by rw [hB.eigenvectorBasis.orthonormal.norm_eq_one k₀, one_pow]
  have hv_dot : dotProduct v.ofLp v.ofLp = 1 := by
    rw [← hv_sq, EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]
  have hcv := hc v
  rwa [hv_sq, mul_one, hB.mulVec_eigenvectorBasis k₀, dotProduct_smul, smul_eq_mul, hv_dot,
    mul_one, ← hk₀, ← minEigenvalue_def] at hcv

private lemma minEigenvalue_nonneg_of_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.PosSemidef) : 0 ≤ minEigenvalue A hA.isHermitian :=
  (Finset.le_inf'_iff _ _).mpr fun k _ ↦ hA.eigenvalues_nonneg k

private lemma minEigenvalue_zero {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    minEigenvalue (0 : Matrix ι ι ℝ) Matrix.isHermitian_zero = 0 := by
  refine le_antisymm ?_ (minEigenvalue_nonneg_of_posSemidef Matrix.PosSemidef.zero)
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  simpa using minEigenvalue_mul_norm_sq_le_dotProduct (0 : Matrix ι ι ℝ) Matrix.isHermitian_zero
    (EuclideanSpace.single i₀ 1)

private lemma singularValues_sub_one_sq_mul_norm_sq_le {n q : ℕ}
    (Z : Matrix (Fin n) (Fin q) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (Matrix.toEuclideanLin Z).singularValues (n - 1) ^ 2 * ‖x‖ ^ 2 ≤
      ‖Matrix.toEuclideanLin Zᵀ x‖ ^ 2 := by
  let T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin q) := Matrix.toEuclideanLin Zᵀ
  have hadj : LinearMap.adjoint (Matrix.toEuclideanLin Z) = T := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial]
  have hmem : x ∈ T.rightSingularBasis.spanIndices {i | (i : ℕ) ≤ n - 1} := by
    have huniv : ({i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) |
        (i : ℕ) ≤ n - 1} : Set _) = Set.univ := by
      ext i; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      have hi : (i : ℕ) < n := by simpa using i.isLt
      omega
    rw [huniv, T.rightSingularBasis.spanIndices_eq_span, Set.image_univ,
      ← OrthonormalBasis.coe_toBasis, T.rightSingularBasis.toBasis.span_eq]
    trivial
  rw [← LinearMap.singularValues_adjoint, hadj, ← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg (T.singularValues_nonneg _) (norm_nonneg _))
    (T.singularValues_mul_norm_le_norm_apply hmem) 2

section GroupEigenvalue
variable {n q : ℕ} [Nonempty (Fin n)] [Nonempty (Fin q)]

/-- Groupwise spectral lower-bound quantity $\omega_{\min}^i := \mu_{\min}(\Lambda_i) +
\mu_{\min}(\Gamma) \sigma_{\min}^2(Z_i)$. -/
noncomputable def omegaMinGroup (Z : Matrix (Fin n) (Fin q) ℝ) (Λ : Matrix (Fin n) (Fin n) ℝ)
    (hΛ : Λ.IsHermitian) (Γ : Matrix (Fin q) (Fin q) ℝ) (hΓ : Γ.IsHermitian) : ℝ :=
  minEigenvalue Λ hΛ + minEigenvalue Γ hΓ * (Matrix.toEuclideanLin Z).singularValues (n - 1) ^ 2

/-- Definitional unfolding of `omegaMinGroup`. -/
theorem omegaMinGroup_def (Z : Matrix (Fin n) (Fin q) ℝ) (Λ : Matrix (Fin n) (Fin n) ℝ)
    (hΛ : Λ.IsHermitian) (Γ : Matrix (Fin q) (Fin q) ℝ) (hΓ : Γ.IsHermitian) :
    omegaMinGroup Z Λ hΛ Γ hΓ = minEigenvalue Λ hΛ +
      minEigenvalue Γ hΓ * (Matrix.toEuclideanLin Z).singularValues (n - 1) ^ 2 := by rfl

/-- Evaluation of `omegaMinGroup` at `Z = 0`. -/
@[simp] theorem omegaMinGroup_zero_left (Λ : Matrix (Fin n) (Fin n) ℝ) (hΛ : Λ.IsHermitian)
    (Γ : Matrix (Fin q) (Fin q) ℝ) (hΓ : Γ.IsHermitian) :
    omegaMinGroup 0 Λ hΛ Γ hΓ = minEigenvalue Λ hΛ := by simp [omegaMinGroup_def]

/-- Evaluation of `omegaMinGroup` at `Γ = 0`. -/
@[simp] theorem omegaMinGroup_zero_right (Z : Matrix (Fin n) (Fin q) ℝ)
    (Λ : Matrix (Fin n) (Fin n) ℝ) (hΛ : Λ.IsHermitian) :
    omegaMinGroup Z Λ hΛ 0 Matrix.isHermitian_zero = minEigenvalue Λ hΛ := by
  simp [omegaMinGroup_def, minEigenvalue_zero]

/-- Groupwise lower bound $\mu_{\min}(\Lambda_i) \le \omega_{\min}^i$. -/
theorem minEigenvalue_le_omegaMinGroup (Z : Matrix (Fin n) (Fin q) ℝ)
    (Λ : Matrix (Fin n) (Fin n) ℝ) (hΛ : Λ.IsHermitian)
    {Γ : Matrix (Fin q) (Fin q) ℝ} (hΓ : Γ.PosSemidef) :
    minEigenvalue Λ hΛ ≤ omegaMinGroup Z Λ hΛ Γ hΓ.isHermitian := by
  rw [omegaMinGroup_def]
  exact le_add_of_nonneg_right (mul_nonneg (minEigenvalue_nonneg_of_posSemidef hΓ) (sq_nonneg _))

/-- Groupwise upper bound $\omega_{\min}^i \le \mu_{\min}(\Omega_i(\Gamma))$. -/
theorem omegaMinGroup_le_minEigenvalue_omegaMat (Z : Matrix (Fin n) (Fin q) ℝ)
    {Λ : Matrix (Fin n) (Fin n) ℝ} (hΛ : Λ.PosDef)
    {Γ : Matrix (Fin q) (Fin q) ℝ} (hΓ : Γ.PosSemidef) :
    omegaMinGroup Z Λ hΛ.isHermitian Γ hΓ.isHermitian ≤
      minEigenvalue (omegaMat Z Λ Γ) (posDef_omegaMat Z Λ Γ hΛ hΓ).isHermitian := by
  refine le_minEigenvalue_of_quad_le _ (posDef_omegaMat Z Λ Γ hΛ hΓ).isHermitian fun x ↦ ?_
  let y : EuclideanSpace ℝ (Fin q) := Matrix.toEuclideanLin Zᵀ x
  have h23 : minEigenvalue Γ hΓ.isHermitian *
      (Matrix.toEuclideanLin Z).singularValues (n - 1) ^ 2 * ‖x‖ ^ 2 ≤
      dotProduct y.ofLp (Γ *ᵥ y.ofLp) := by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (singularValues_sub_one_sq_mul_norm_sq_le Z x)
      (minEigenvalue_nonneg_of_posSemidef hΓ)).trans
      (minEigenvalue_mul_norm_sq_le_dotProduct Γ hΓ.isHermitian y)
  have hsplit : dotProduct x.ofLp (omegaMat Z Λ Γ *ᵥ x.ofLp) =
      dotProduct x.ofLp (Λ *ᵥ x.ofLp) + dotProduct y.ofLp (Γ *ᵥ y.ofLp) := by
    change _ = _ + dotProduct (Zᵀ *ᵥ x.ofLp) (Γ *ᵥ (Zᵀ *ᵥ x.ofLp))
    rw [omegaMat_def, Matrix.add_mulVec, dotProduct_add, add_comm, Matrix.mul_assoc,
      ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec x.ofLp Z, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_transpose]
  rw [omegaMinGroup_def, add_mul, hsplit]
  exact add_le_add (minEigenvalue_mul_norm_sq_le_dotProduct Λ hΛ.isHermitian x) h23
end GroupEigenvalue

/-- Minimum eigenvalue of a block-diagonal Hermitian matrix equals the minimum across its blocks. -/
theorem minEigenvalue_blockDiagonal'_eq_inf' {m : ℕ} [NeZero m] (n : Fin m → ℕ)
    (hn : ∀ i, 0 < n i) (M : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (hM : ∀ i, (M i).IsHermitian) :
    let _ : Nonempty (Σ i, Fin (n i)) := ⟨⟨0, ⟨0, hn 0⟩⟩⟩
    minEigenvalue (Matrix.blockDiagonal' M) (isHermitian_blockDiagonal' n M hM) =
      Finset.univ.inf' Finset.univ_nonempty fun i ↦
        let _ : Nonempty (Fin (n i)) := ⟨⟨0, hn i⟩⟩
        minEigenvalue (M i) (hM i) := by
  let _ : Nonempty (Σ i, Fin (n i)) := ⟨⟨0, ⟨0, hn 0⟩⟩⟩
  apply le_antisymm
  · rw [Finset.le_inf'_iff]; intro i₀ _
    let _ : Nonempty (Fin (n i₀)) := ⟨⟨0, hn i₀⟩⟩
    refine le_minEigenvalue_of_quad_le (M i₀) (hM i₀) fun u ↦ ?_
    let x : EuclideanSpace ℝ (Σ i, Fin (n i)) :=
      WithLp.toLp 2 fun ij ↦ if h : ij.1 = i₀ then u (h ▸ ij.2) else 0
    have hx_norm : ‖x‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_sigma,
        Finset.sum_eq_single i₀ (fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦ by simp [x, hi])
          (by simp)]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [x]
    have hx_dot : dotProduct x.ofLp (Matrix.blockDiagonal' M *ᵥ x.ofLp) =
        dotProduct u.ofLp (M i₀ *ᵥ u.ofLp) := by
      rw [dotProduct_blockDiag_mulVec, Finset.sum_eq_single i₀ (fun i _ hi ↦ by
        have hxi : (fun j ↦ x ⟨i, j⟩) = 0 := by ext j; simp [x, hi]
        simp [hxi]) (by simp)]
      have hxi₀ : (fun j ↦ x ⟨i₀, j⟩) = u.ofLp := by ext j; simp [x]
      rw [hxi₀]
    have hle := minEigenvalue_mul_norm_sq_le_dotProduct _ (isHermitian_blockDiagonal' n M hM) x
    rwa [hx_norm, hx_dot] at hle
  · refine le_minEigenvalue_of_quad_le _ (isHermitian_blockDiagonal' n M hM) fun x ↦ ?_
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sigma, Finset.mul_sum, dotProduct_blockDiag_mulVec]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    let _ : Nonempty (Fin (n i)) := ⟨⟨0, hn i⟩⟩
    let xi : EuclideanSpace ℝ (Fin (n i)) := WithLp.toLp 2 fun j ↦ x ⟨i, j⟩
    have hni : ∑ j : Fin (n i), ‖x ⟨i, j⟩‖ ^ 2 = ‖xi‖ ^ 2 := (EuclideanSpace.norm_sq_eq xi).symm
    rw [hni]
    exact (mul_le_mul_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ i)) (sq_nonneg _)).trans
      (minEigenvalue_mul_norm_sq_le_dotProduct (M i) (hM i) xi)

section OmegaMinChain
variable {m q : ℕ} [NeZero m] [NeZero q] (n : Fin m → ℕ) (hn : ∀ i, 0 < n i)
  (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)

/-- Global minimum-eigenvalue lower bound $\omega_{\min} := \min_{i=1,\dots,m} \omega_{\min}^i$. -/
noncomputable def omegaMin (hΛ : ∀ i, (Λ i).IsHermitian)
    (Γ : Matrix (Fin q) (Fin q) ℝ) (hΓ : Γ.IsHermitian) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun i ↦
    let _ : Nonempty (Fin (n i)) := ⟨⟨0, hn i⟩⟩; omegaMinGroup (Z i) (Λ i) (hΛ i) Γ hΓ

/-- Definitional unfolding of `omegaMin`. -/
theorem omegaMin_def (hΛ : ∀ i, (Λ i).IsHermitian)
    (Γ : Matrix (Fin q) (Fin q) ℝ) (hΓ : Γ.IsHermitian) :
    omegaMin n hn Z Λ hΛ Γ hΓ = Finset.univ.inf' Finset.univ_nonempty fun i ↦
      let _ : Nonempty (Fin (n i)) := ⟨⟨0, hn i⟩⟩; omegaMinGroup (Z i) (Λ i) (hΛ i) Γ hΓ := by rfl

/-- Evaluation of `omegaMin` at `Γ = 0`. -/
@[simp] theorem omegaMin_zero_right (hΛ : ∀ i, (Λ i).IsHermitian) :
    let _ : Nonempty (Σ i, Fin (n i)) := ⟨⟨0, ⟨0, hn 0⟩⟩⟩
    omegaMin n hn Z Λ hΛ 0 Matrix.isHermitian_zero =
      minEigenvalue (Matrix.blockDiagonal' Λ) (isHermitian_blockDiagonal' n Λ hΛ) := by
  intro _; rw [minEigenvalue_blockDiagonal'_eq_inf' n hn Λ hΛ, omegaMin_def]; congr 1; funext i
  let _ : Nonempty (Fin (n i)) := ⟨⟨0, hn i⟩⟩; exact omegaMinGroup_zero_right (Z i) (Λ i) (hΛ i)

/-- Lower inequality $\mu_{\min}(\Lambda) \le \omega_{\min}$ for $\Gamma \in \mathbb{S}_+^q$. -/
theorem minEigenvalue_lambda_le_omegaMin (hΛ : ∀ i, (Λ i).IsHermitian)
    {Γ : Matrix (Fin q) (Fin q) ℝ} (hΓ : Γ.PosSemidef) :
    let _ : Nonempty (Σ i, Fin (n i)) := ⟨⟨0, ⟨0, hn 0⟩⟩⟩
    minEigenvalue (Matrix.blockDiagonal' Λ) (isHermitian_blockDiagonal' n Λ hΛ) ≤
      omegaMin n hn Z Λ hΛ Γ hΓ.isHermitian := by
  intro _; rw [minEigenvalue_blockDiagonal'_eq_inf' n hn Λ hΛ, omegaMin_def, Finset.le_inf'_iff]
  intro i _; let _ : Nonempty (Fin (n i)) := ⟨⟨0, hn i⟩⟩
  exact (Finset.inf'_le _ (Finset.mem_univ i)).trans
    (minEigenvalue_le_omegaMinGroup (Z i) (Λ i) (hΛ i) hΓ)

/-- Upper inequality $\omega_{\min} \le \mu_{\min}(\Omega(\Gamma))$. -/
theorem omegaMin_le_minEigenvalue_blockOmega (hΛ : ∀ i, (Λ i).PosDef)
    {Γ : Matrix (Fin q) (Fin q) ℝ} (hΓ : Γ.PosSemidef) :
    let _ : Nonempty (Σ i, Fin (n i)) := ⟨⟨0, ⟨0, hn 0⟩⟩⟩
    omegaMin n hn Z Λ (fun i ↦ (hΛ i).isHermitian) Γ hΓ.isHermitian ≤
      minEigenvalue (blockOmega n Z Λ Γ) (posDef_blockOmega n Z Λ Γ hΛ hΓ).isHermitian := by
  intro _
  have hblk : minEigenvalue (blockOmega n Z Λ Γ) (posDef_blockOmega n Z Λ Γ hΛ hΓ).isHermitian =
      Finset.univ.inf' Finset.univ_nonempty fun i ↦
        let _ : Nonempty (Fin (n i)) := ⟨⟨0, hn i⟩⟩
        minEigenvalue (omegaMat (Z i) (Λ i) Γ)
          (posDef_omegaMat (Z i) (Λ i) Γ (hΛ i) hΓ).isHermitian := by
    simpa [blockOmega_def] using minEigenvalue_blockDiagonal'_eq_inf' n hn
      (fun i ↦ omegaMat (Z i) (Λ i) Γ) fun i ↦ (posDef_omegaMat (Z i) (Λ i) Γ (hΛ i) hΓ).isHermitian
  rw [hblk, omegaMin_def, Finset.le_inf'_iff]; intro i _
  let _ : Nonempty (Fin (n i)) := ⟨⟨0, hn i⟩⟩
  exact (Finset.inf'_le _ (Finset.mem_univ i)).trans
    (omegaMinGroup_le_minEigenvalue_omegaMat (Z i) (hΛ i) hΓ)

/-- Eigenvalue chain $0 < \mu_{\min}(\Lambda) \le \omega_{\min} \le \mu_{\min}(\Omega(\Gamma))$. -/
theorem minEigenvalue_lambda_le_omegaMin_le_minEigenvalue_blockOmega (hΛ : ∀ i, (Λ i).PosDef)
    {Γ : Matrix (Fin q) (Fin q) ℝ} (hΓ : Γ.PosSemidef) :
    let _ : Nonempty (Σ i, Fin (n i)) := ⟨⟨0, ⟨0, hn 0⟩⟩⟩
    0 < minEigenvalue (Matrix.blockDiagonal' Λ)
        (isHermitian_blockDiagonal' n Λ fun i ↦ (hΛ i).isHermitian) ∧
      minEigenvalue (Matrix.blockDiagonal' Λ)
          (isHermitian_blockDiagonal' n Λ fun i ↦ (hΛ i).isHermitian) ≤
        omegaMin n hn Z Λ (fun i ↦ (hΛ i).isHermitian) Γ hΓ.isHermitian ∧
      omegaMin n hn Z Λ (fun i ↦ (hΛ i).isHermitian) Γ hΓ.isHermitian ≤
        minEigenvalue (blockOmega n Z Λ Γ) (posDef_blockOmega n Z Λ Γ hΛ hΓ).isHermitian := by
  let _ : Nonempty (Σ i, Fin (n i)) := ⟨⟨0, ⟨0, hn 0⟩⟩⟩
  exact ⟨minEigenvalue_pos (posDef_blockDiagonal'_of_posDef n Λ hΛ),
    minEigenvalue_lambda_le_omegaMin n hn Z Λ (fun i ↦ (hΛ i).isHermitian) hΓ,
    omegaMin_le_minEigenvalue_blockOmega n hn Z Λ hΛ hΓ⟩
end OmegaMinChain

/-! ### Closedness of Affine Images and Existence of Unregularized MLE Minimizers -/

/-- Closedness of the affine image `Set.range (residualVec n X Y)`. -/
theorem isClosed_range_residualVec {m p : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) :
    IsClosed (Set.range (residualVec n X Y)) := by
  let L : EuclideanSpace ℝ (Fin p) →ₗ[ℝ] EuclideanSpace ℝ (Σ i, Fin (n i)) :=
    { toFun := fun β ↦ WithLp.toLp 2 fun ij ↦ (X ij.1 *ᵥ β.ofLp) ij.2
      map_add' := fun _ _ ↦ by ext ⟨i, j⟩; simp [Matrix.mulVec_add]
      map_smul' := fun _ _ ↦ by ext ⟨i, j⟩; simp [Matrix.mulVec_smul] }
  let y₀ : EuclideanSpace ℝ (Σ i, Fin (n i)) := WithLp.toLp 2 fun ij ↦ Y ij.1 ij.2
  suffices Set.range (residualVec n X Y) =
      (· + y₀) ⁻¹' (LinearMap.range L : Set (EuclideanSpace ℝ (Σ i, Fin (n i)))) by
    rw [this]; exact (Submodule.isClosed_of_finiteDimensional (LinearMap.range L)).preimage
      (continuous_id.add continuous_const)
  ext r; simp only [Set.mem_range, Set.mem_preimage, SetLike.mem_coe, LinearMap.mem_range]
  refine ⟨fun ⟨β, hβ⟩ ↦ ⟨β, ?_⟩, fun ⟨β, hβ⟩ ↦ ⟨β, ?_⟩⟩ <;>
  · ext ⟨i, j⟩; have hij := congrArg (fun v : EuclideanSpace ℝ (Σ i, Fin (n i)) ↦ v ⟨i, j⟩) hβ
    dsimp [L, y₀, residualVec_apply] at hij ⊢; linarith

/-- The positive semidefinite cone `{Γ : Matrix (Fin q) (Fin q) ℝ | Γ.PosSemidef}` is closed. -/
theorem isClosed_posSemidef (q : ℕ) : IsClosed {Γ : Matrix (Fin q) (Fin q) ℝ | Γ.PosSemidef} := by
  suffices {Γ : Matrix (Fin q) (Fin q) ℝ | Γ.PosSemidef} = {Γ | Γ.IsHermitian} ∩
      ⋂ x : Fin q → ℝ, {Γ | 0 ≤ dotProduct x (Γ *ᵥ x)} by
    rw [this]; exact (isClosed_eq (Continuous.matrix_conjTranspose continuous_id)
      continuous_id).inter (isClosed_iInter fun _ ↦ isClosed_le continuous_const
      (Continuous.dotProduct continuous_const
        (Continuous.matrix_mulVec continuous_id continuous_const)))
  ext Γ; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
  exact ⟨fun h ↦ ⟨h.isHermitian, fun x ↦ by simpa using h.dotProduct_mulVec_nonneg x⟩,
    fun ⟨hH, hq⟩ ↦ .of_dotProduct_mulVec_nonneg hH fun x ↦ by simpa using hq x⟩

private lemma trace_posDef_mul_posSemidef_ge {q : ℕ} [NeZero q]
    {H Γ' : Matrix (Fin q) (Fin q) ℝ} (hH : H.PosDef) (hΓ' : Γ'.PosSemidef) :
    minEigenvalue H hH.isHermitian * Γ'.trace ≤ (H * Γ').trace := by
  obtain ⟨U, hU_mem, hΓ'_eq⟩ : ∃ U : Matrix (Fin q) (Fin q) ℝ, U ∈ Matrix.unitaryGroup (Fin q) ℝ ∧
      Γ' = U * Matrix.diagonal hΓ'.isHermitian.eigenvalues * Uᵀ :=
    ⟨hΓ'.isHermitian.eigenvectorUnitary, hΓ'.isHermitian.eigenvectorUnitary.2, by
      simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
        hΓ'.isHermitian.spectral_theorem⟩
  set μ := hΓ'.isHermitian.eigenvalues
  have hU_orth : Uᵀ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.star_mul_self_of_mem hU_mem
  have htr_Γ' : Γ'.trace = ∑ k : Fin q, μ k := by
    rw [hΓ'_eq, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU_orth, Matrix.one_mul,
      Matrix.trace_diagonal]
  have htr_H : (H * Γ').trace = ∑ k : Fin q, (Uᵀ * H * U) k k * μ k := by
    rw [hΓ'_eq, show H * (U * Matrix.diagonal μ * Uᵀ) = (H * U * Matrix.diagonal μ) * Uᵀ by
        simp only [Matrix.mul_assoc], Matrix.trace_mul_comm,
      show Uᵀ * (H * U * Matrix.diagonal μ) = (Uᵀ * H * U) * Matrix.diagonal μ by
        simp only [Matrix.mul_assoc]]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal]
  rw [htr_Γ', Finset.mul_sum, htr_H]; refine Finset.sum_le_sum fun k _ ↦ ?_
  let uk : EuclideanSpace ℝ (Fin q) := WithLp.toLp 2 fun j ↦ U j k
  have huk_norm : ‖uk‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simpa [uk, Matrix.mul_apply, sq] using congrFun (congrFun hU_orth k) k
  have huk_quad : dotProduct uk.ofLp (H *ᵥ uk.ofLp) = (Uᵀ * H * U) k k := by
    simp only [uk, dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      ring
  exact mul_le_mul_of_nonneg_right (by simpa [huk_norm, huk_quad] using
    minEigenvalue_mul_norm_sq_le_dotProduct H hH.isHermitian uk) (hΓ'.eigenvalues_nonneg k)

private lemma exists_projected_posSemidef_trace_bound {m q : ℕ} [NeZero q] (n : Fin m → ℕ)
    (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ) :
    ∃ (P : Matrix (Fin q) (Fin q) ℝ) (c : ℝ), 0 < c ∧ (∀ i, Z i * P = Z i) ∧
      ∀ Γ : Matrix (Fin q) (Fin q) ℝ, Γ.PosSemidef →
        c * (P * Γ * Pᵀ).trace ≤ ∑ i : Fin m, (omegaMat (Z i) (Λ i) Γ - Λ i).trace := by
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin q)) :=
    ⨅ i : Fin m, LinearMap.ker (Matrix.toEuclideanLin (Z i))
  obtain ⟨P, hP_lin⟩ : ∃ P : Matrix (Fin q) (Fin q) ℝ,
      Matrix.toEuclideanLin P = Kᗮ.starProjection.toLinearMap :=
    ⟨Matrix.toEuclideanLin.symm _, Matrix.toEuclideanLin.apply_symm_apply _⟩
  obtain ⟨Q, hQ_lin⟩ : ∃ Q : Matrix (Fin q) (Fin q) ℝ,
      Matrix.toEuclideanLin Q = K.starProjection.toLinearMap :=
    ⟨Matrix.toEuclideanLin.symm _, Matrix.toEuclideanLin.apply_symm_apply _⟩
  have hlin_mul : ∀ {r : ℕ} (A : Matrix (Fin r) (Fin q) ℝ) (u : EuclideanSpace ℝ (Fin q)),
      Matrix.toEuclideanLin (A * P) u = Matrix.toEuclideanLin A (Kᗮ.starProjection u) :=
    fun A u ↦ by
      change _ = Matrix.toEuclideanLin A (Kᗮ.starProjection.toLinearMap u)
      rw [← hP_lin]; exact WithLp.ofLp_injective 2 (Matrix.mulVec_mulVec u.ofLp A P).symm
  have hZP : ∀ i, Z i * P = Z i := fun i ↦ Matrix.toEuclideanLin.injective <|
    LinearMap.ext fun u ↦ by
      have hsum : K.starProjection u + Kᗮ.starProjection u = u :=
        ContinuousLinearMap.ext_iff.mp K.id_eq_sum_starProjection_self_orthogonalComplement.symm u
      conv_rhs => rw [← hsum]
      rw [hlin_mul, map_add, (Submodule.mem_iInf _).mp (K.starProjection_apply_mem u) i, zero_add]
  have hQP : Q * P = 0 := Matrix.toEuclideanLin.injective <| LinearMap.ext fun u ↦ by
    rw [map_zero, LinearMap.zero_apply, hlin_mul, hQ_lin]
    exact LinearMap.mem_ker.mp (K.ker_starProjection.symm ▸ Kᗮ.starProjection_apply_mem u)
  let H : Matrix (Fin q) (Fin q) ℝ := (∑ i : Fin m, (Z i)ᵀ * Z i) + Qᵀ * Q
  have hH_symm : H.IsSymm := by simp [H, Matrix.IsSymm, Matrix.transpose_sum, Matrix.transpose_mul]
  have hH_pos : H.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.isHermitian_iff_isSymm.mpr hH_symm) fun v hv ↦ ?_
    rw [star_trivial, show dotProduct v (H *ᵥ v) =
        (∑ i : Fin m, dotProduct (Z i *ᵥ v) (Z i *ᵥ v)) + dotProduct (Q *ᵥ v) (Q *ᵥ v) by
      dsimp [H]; rw [Matrix.add_mulVec, dotProduct_add, Matrix.sum_mulVec, dotProduct_sum]
      exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose])
        (by rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose])]
    have hnn1 : ∀ i : Fin m, 0 ≤ dotProduct (Z i *ᵥ v) (Z i *ᵥ v) :=
      fun _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    have hnn2 : 0 ≤ dotProduct (Q *ᵥ v) (Q *ᵥ v) := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    by_contra! hle
    have hsum_nn : 0 ≤ ∑ i : Fin m, dotProduct (Z i *ᵥ v) (Z i *ᵥ v) :=
      Finset.sum_nonneg fun i _ ↦ hnn1 i
    have hz0 : ∀ i : Fin m, Z i *ᵥ v = 0 := fun i ↦ dotProduct_self_eq_zero.mp
      (((Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hnn1 i).mp (by linarith)) i (Finset.mem_univ i))
    have hq0 : Q *ᵥ v = 0 := dotProduct_self_eq_zero.mp (by linarith)
    let u : EuclideanSpace ℝ (Fin q) := WithLp.toLp 2 v
    have hu_K : u ∈ K := (Submodule.mem_iInf _).mpr fun i ↦
      LinearMap.mem_ker.mpr (WithLp.ofLp_injective 2 (hz0 i))
    have hQv : K.starProjection u = 0 := by
      change K.starProjection.toLinearMap u = 0; rw [← hQ_lin]; exact WithLp.ofLp_injective 2 hq0
    exact hv (congrArg WithLp.ofLp ((K.starProjection_eq_self_iff.mpr hu_K).symm.trans hQv))
  refine ⟨P, minEigenvalue H hH_pos.isHermitian, minEigenvalue_pos hH_pos, hZP, fun Γ hΓ ↦ ?_⟩
  have hΓ' : (P * Γ * Pᵀ).PosSemidef := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hΓ.mul_mul_conjTranspose_same P
  have htr_AP : ∀ {r : ℕ} (A : Matrix (Fin r) (Fin q) ℝ),
      (Aᵀ * A * (P * Γ * Pᵀ)).trace = ((A * P) * Γ * (A * P)ᵀ).trace := fun A ↦ by
    rw [Matrix.mul_assoc Aᵀ A, Matrix.trace_mul_comm Aᵀ]
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  have hle := trace_posDef_mul_posSemidef_ge hH_pos hΓ'
  rwa [show (H * (P * Γ * Pᵀ)).trace = ∑ i : Fin m, (omegaMat (Z i) (Λ i) Γ - Λ i).trace by
    dsimp [H]; rw [Matrix.add_mul, Matrix.trace_add, Matrix.sum_mul, Matrix.trace_sum, htr_AP Q,
      hQP, Matrix.zero_mul, Matrix.zero_mul, Matrix.trace_zero, add_zero]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [htr_AP (Z i), hZP i, omegaMat_def, add_sub_cancel_right]] at hle

/-- Closedness of `blockOmega n Z Λ '' {Γ : Matrix (Fin q) (Fin q) ℝ | Γ.PosSemidef}`. -/
theorem isClosed_image_blockOmega_posSemidef {m q : ℕ} (n : Fin m → ℕ)
    (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ) :
    IsClosed ((blockOmega n Z Λ) '' {Γ : Matrix (Fin q) (Fin q) ℝ | Γ.PosSemidef}) := by
  rcases Nat.eq_zero_or_pos q with rfl | hq_pos
  · exact (Set.Subsingleton.finite (s := (blockOmega n Z Λ) '' {Γ | Γ.PosSemidef})
      fun _ ⟨Γ₁, _, h₁⟩ _ ⟨Γ₂, _, h₂⟩ ↦
        h₁ ▸ h₂ ▸ congrArg _ (Subsingleton.elim Γ₁ Γ₂)).isCompact.isClosed
  · have : NeZero q := ⟨hq_pos.ne'⟩
    obtain ⟨P, c, hc_pos, hZP, htr_bd⟩ := exists_projected_posSemidef_trace_bound n Z Λ
    refine IsSeqClosed.isClosed fun Mseq M₀ hmem hlim ↦ ?_
    choose Γseq hΓseq_psd hΓseq_eq using hmem
    let Γ' : ℕ → Matrix (Fin q) (Fin q) ℝ := fun k ↦ P * Γseq k * Pᵀ
    have hΓ'_psd : ∀ k, (Γ' k).PosSemidef := fun k ↦ by
      dsimp [Γ']; rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact (hΓseq_psd k).mul_mul_conjTranspose_same P
    have hΓ'_eq : ∀ k, blockOmega n Z Λ (Γ' k) = Mseq k := fun k ↦ by
      rw [← hΓseq_eq k, blockOmega_def, blockOmega_def]; congr 1; funext i; dsimp [Γ']
      rw [omegaMat_def, omegaMat_def, show Z i * (P * Γseq k * Pᵀ) * (Z i)ᵀ =
        (Z i * P) * Γseq k * (Z i * P)ᵀ by simp only [Matrix.transpose_mul, Matrix.mul_assoc],
        hZP i]
    let g : Matrix (Σ i, Fin (n i)) (Σ i, Fin (n i)) ℝ → ℝ :=
      fun M ↦ ∑ i : Fin m, ∑ j : Fin (n i), (M ⟨i, j⟩ ⟨i, j⟩ - Λ i j j)
    have hg_cont : Continuous g := by dsimp [g]; fun_prop
    have hg_eq : ∀ k, g (Mseq k) = ∑ i : Fin m, (omegaMat (Z i) (Λ i) (Γseq k) - Λ i).trace :=
      fun k ↦ by rw [← hΓseq_eq k]; simp [g, blockOmega_def, Matrix.trace, Matrix.diag]
    obtain ⟨B, hB⟩ := (hg_cont.continuousAt.tendsto.comp hlim).isBoundedUnder_le
    obtain ⟨N, hN⟩ := Filter.mem_atTop_sets.mp hB
    let R : ℝ := max 0 (B / c)
    have hbd_tail : ∀ k, Γ' (k + N) ∈ (Metric.closedBall (0 : ℝ) R).matrix := fun k j l ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      have htr_div : (Γ' (k + N)).trace ≤ B / c := (le_div_iff₀' hc_pos).mpr <|
        (htr_bd (Γseq (k + N)) (hΓseq_psd (k + N))).trans
          (hg_eq (k + N) ▸ hN _ (Nat.le_add_left _ _))
      have hnorm_le_tr : ‖Γ' (k + N)‖ ≤ (Γ' (k + N)).trace := by
        let hH := (hΓ'_psd (k + N)).isHermitian
        have : NeZero (Fintype.card (Fin q)) := ⟨by simp [hq_pos.ne']⟩
        let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin q)))
        have hop : ‖Γ' (k + N)‖ = hH.eigenvalues (e 0) := by
          rw [(hΓ'_psd (k + N)).l2_opNorm_eq_eigenvalues₀_zero]
          change hH.eigenvalues₀ 0 = hH.eigenvalues₀ (e.symm (e 0)); rw [Equiv.symm_apply_apply]
        rw [hop, show (Γ' (k + N)).trace = ∑ idx : Fin q, hH.eigenvalues idx by
          simpa using hH.trace_eq_sum_eigenvalues]
        exact Finset.single_le_sum (fun idx _ ↦ (hΓ'_psd (k + N)).eigenvalues_nonneg idx)
          (Finset.mem_univ (e 0))
      exact (Matrix.norm_apply_le_l2_opNorm (Γ' (k + N)) j l).trans
        ((hnorm_le_tr.trans htr_div).trans (le_max_right 0 _))
    obtain ⟨Γbar, -, φ, hφ_mono, hφ_lim⟩ :=
      (isCompact_closedBall (0 : ℝ) R).matrix.tendsto_subseq hbd_tail
    have hΓbar_psd : Γbar.PosSemidef := (isClosed_posSemidef q).mem_of_tendsto hφ_lim
      (Filter.Eventually.of_forall fun k ↦ hΓ'_psd (φ k + N))
    have hcont_Ω : Continuous fun Γ ↦ blockOmega n Z Λ Γ := by fun_prop
    have hΩ_lim2 : Tendsto (fun k ↦ blockOmega n Z Λ (Γ' (φ k + N))) atTop (𝓝 M₀) := by
      simp_rw [hΓ'_eq]
      exact hlim.comp ((Filter.tendsto_add_atTop_nat N).comp hφ_mono.tendsto_atTop)
    exact ⟨Γbar, hΓbar_psd,
      (tendsto_nhds_unique hΩ_lim2 (hcont_Ω.continuousAt.tendsto.comp hφ_lim)).symm⟩

/-- Existence of a global maximum-likelihood minimizer $(\beta^*, \Gamma^*) \in \mathbb{R}^p \times
\mathbb{S}_+^q$ for $\mathcal{L}_{ML}(\beta, \Gamma)$ when every $\Lambda_i \succ 0$. -/
theorem exists_minOn_lmeNegLogLik {m p q : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (hΛ : ∀ i, (Λ i).PosDef) :
    ∃ wStar ∈ {w : EuclideanSpace ℝ (Fin p) × Matrix (Fin q) (Fin q) ℝ | w.2.PosSemidef},
      IsMinOn (fun w ↦ lmeNegLogLik n X Z Y Λ w.1 w.2) {w | w.2.PosSemidef} wStar := by
  by_cases hne : Nonempty (Σ i, Fin (n i))
  · let _ : Nonempty (Σ i, Fin (n i)) := hne
    have hΛblk : (Matrix.blockDiagonal' Λ).PosDef := posDef_blockDiagonal'_of_posDef n Λ hΛ
    let α : ℝ := minEigenvalue (Matrix.blockDiagonal' Λ) hΛblk.isHermitian
    let ρ : ℝ := lmeNegLogLik n X Z Y Λ 0 0
    let K : Set (EuclideanSpace ℝ (Σ i, Fin (n i)) × Matrix (Σ i, Fin (n i)) (Σ i, Fin (n i)) ℝ) :=
      (Set.range (residualVec n X Y) ×ˢ ((blockOmega n Z Λ) '' {Γ | Γ.PosSemidef})) ∩
        gaussianSublevel ρ α
    have hK_compact : IsCompact K := (isCompact_gaussianSublevel ρ α
      (minEigenvalue_pos hΛblk)).inter_left ((isClosed_range_residualVec n X Y).prod
        (isClosed_image_blockOmega_posSemidef n Z Λ))
    have hmem_K : ∀ (β : EuclideanSpace ℝ (Fin p)) (Γ : Matrix (Fin q) (Fin q) ℝ),
        Γ.PosSemidef → lmeNegLogLik n X Z Y Λ β Γ ≤ ρ →
          (residualVec n X Y β, blockOmega n Z Λ Γ) ∈ K := fun β Γ hΓ hle ↦ by
      refine ⟨⟨⟨β, rfl⟩, ⟨Γ, hΓ, rfl⟩⟩, (mem_gaussianSublevel_iff ρ α _).mpr
        ⟨posDef_blockOmega n Z Λ Γ hΛ hΓ, ?_,
          minEigenvalue_lambda_mul_norm_sq_le_blockOmega n Z Λ Γ hΛ hΓ⟩⟩
      rwa [← lmeNegLogLik_eq_gaussianQuadLogDet n X Z Y Λ β Γ hΛ hΓ]
    let p₀ := (residualVec n X Y 0, blockOmega n Z Λ 0)
    have hp₀_mem : p₀ ∈ K := hmem_K 0 0 Matrix.PosSemidef.zero le_rfl
    have hcont_K : ContinuousOn (fun z : EuclideanSpace ℝ (Σ i, Fin (n i)) ×
        Matrix (Σ i, Fin (n i)) (Σ i, Fin (n i)) ℝ ↦ gaussianQuadLogDet z.1 z.2) K :=
      continuousOn_gaussianQuadLogDet.mono fun z hz ↦ (mem_gaussianSublevel_iff ρ α z |>.mp hz.2).1
    obtain ⟨zStar, hzStar_K, hzStar_min⟩ := hK_compact.exists_isMinOn ⟨p₀, hp₀_mem⟩ hcont_K
    obtain ⟨⟨βStar, hrStar⟩, ⟨ΓStar, hΓStar_psd, hΩStar⟩⟩ := hzStar_K.1
    refine ⟨(βStar, ΓStar), hΓStar_psd, fun w hw ↦ ?_⟩
    change lmeNegLogLik n X Z Y Λ βStar ΓStar ≤ lmeNegLogLik n X Z Y Λ w.1 w.2
    have hStar_eq : lmeNegLogLik n X Z Y Λ βStar ΓStar = gaussianQuadLogDet zStar.1 zStar.2 := by
      rw [lmeNegLogLik_eq_gaussianQuadLogDet n X Z Y Λ βStar ΓStar hΛ hΓStar_psd, hrStar, hΩStar]
    by_cases hw_le : lmeNegLogLik n X Z Y Λ w.1 w.2 ≤ ρ
    · rw [hStar_eq, lmeNegLogLik_eq_gaussianQuadLogDet n X Z Y Λ w.1 w.2 hΛ hw]
      exact hzStar_min (hmem_K w.1 w.2 hw hw_le)
    · have hmin0 : gaussianQuadLogDet zStar.1 zStar.2 ≤ ρ := by
        simpa [p₀, ← lmeNegLogLik_eq_gaussianQuadLogDet n X Z Y Λ 0 0 hΛ Matrix.PosSemidef.zero]
          using hzStar_min hp₀_mem
      exact (hStar_eq.trans_le hmin0).trans (le_of_not_ge hw_le)
  · have hzero : ∀ β Γ, lmeNegLogLik n X Z Y Λ β Γ = 0 := fun β Γ ↦ by
      rw [lmeNegLogLik_def]; refine Finset.sum_eq_zero fun i _ ↦ ?_
      have : IsEmpty (Fin (n i)) := ⟨fun j ↦ hne ⟨⟨i, j⟩⟩⟩; simp [dotProduct, Matrix.det_isEmpty]
    refine ⟨(0, 0), Matrix.PosSemidef.zero, fun w _ ↦ ?_⟩
    change lmeNegLogLik n X Z Y Λ 0 0 ≤ lmeNegLogLik n X Z Y Λ w.1 w.2; rw [hzero, hzero]

/-! ### Level Compactness and Minimizer Existence for Regularized Diagonal-Covariance LME -/

section RegularizedExistence
variable {m p q : ℕ} (n : Fin m → ℕ) (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ)
  (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ) (Y : ∀ i, EuclideanSpace ℝ (Fin (n i)))
  (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)

/-- `regularizedLmeObj` never takes the value `⊥` when `R` never takes `⊥`. -/
@[simp] theorem regularizedLmeObj_ne_bot
    {R : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) → EReal}
    (hR_bot : ∀ w, R w ≠ ⊥) (w : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) :
    regularizedLmeObj n X Z Y Λ R w ≠ ⊥ := by
  rw [regularizedLmeObj_def]
  exact EReal.add_ne_bot_iff.mpr ⟨EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, hR_bot w⟩,
    VariationalAnalysis.charIndicator_ne_bot _ _⟩

private lemma regularizedLmeObj_eq_top_of_notMem
    {R : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) → EReal} (hR_bot : ∀ w, R w ≠ ⊥)
    {w : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)} (hw : w ∉ nonnegCone p q) :
    regularizedLmeObj n X Z Y Λ R w = ⊤ := by
  rw [regularizedLmeObj_def, VariationalAnalysis.charIndicator_of_notMem hw]
  exact EReal.add_top_of_ne_bot (EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, hR_bot w⟩)

/-- Lower semicontinuity of `regularizedLmeObj n X Z Y Λ R`. -/
theorem lowerSemicontinuous_regularizedLmeObj (hΛ : ∀ i, (Λ i).PosDef)
    {R : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) → EReal}
    (hR_bot : ∀ w, R w ≠ ⊥) (hR_lsc : LowerSemicontinuous R) :
    LowerSemicontinuous (regularizedLmeObj n X Z Y Λ R) := by
  let Lcone : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) → EReal := fun w ↦
    ((lmeDiagNegLogLik n X Z Y Λ w.1 w.2 : ℝ) : EReal) +
      VariationalAnalysis.charIndicator (nonnegCone p q) w
  have hLcone_bot : ∀ w, Lcone w ≠ ⊥ := fun w ↦
    EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, VariationalAnalysis.charIndicator_ne_bot _ _⟩
  have hLcone_lsc : LowerSemicontinuous Lcone := fun w₀ y hy ↦ by
    induction y with
    | bot => exact Filter.Eventually.of_forall fun w ↦ bot_lt_iff_ne_bot.mpr (hLcone_bot w)
    | top => exact absurd hy not_top_lt
    | coe c =>
      have htop : ∀ {w}, w ∉ nonnegCone p q → (c : EReal) < Lcone w := fun hwc ↦ by
        dsimp [Lcone]; rw [VariationalAnalysis.charIndicator_of_notMem hwc,
          EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]; exact EReal.coe_lt_top c
      by_cases hw₀ : w₀ ∈ nonnegCone p q
      · have hy' : (c : EReal) < Lcone w₀ := hy
        dsimp [Lcone] at hy'
        rw [VariationalAnalysis.charIndicator_of_mem hw₀, add_zero, EReal.coe_lt_coe_iff] at hy'
        refine (eventually_nhdsWithin_iff.mp <| ((continuousOn_lmeDiagNegLogLik n X Z Y Λ hΛ)
          w₀ hw₀).eventually (Ioi_mem_nhds hy')).mono fun w hw ↦ ?_
        by_cases hwc : w ∈ nonnegCone p q
        · dsimp [Lcone]; rw [VariationalAnalysis.charIndicator_of_mem hwc, add_zero]
          exact EReal.coe_lt_coe_iff.mpr (hw hwc)
        · exact htop hwc
      · exact ((isClosed_nonnegCone p q).isOpen_compl.eventually_mem hw₀).mono fun _ ↦ htop
  rw [show regularizedLmeObj n X Z Y Λ R = fun w ↦ Lcone w + R w by
    ext w; dsimp [Lcone]; rw [regularizedLmeObj_def, add_assoc, add_comm (R w), ← add_assoc]]
  exact hLcone_lsc.add' hR_lsc fun w ↦
    EReal.continuousAt_add (.inr (hR_bot w)) (.inl (hLcone_bot w))

/-- Level compactness of `regularizedLmeObj n X Z Y Λ R`. -/
theorem isLevelCompact_lmeDiagNegLogLik_add (hΛ : ∀ i, (Λ i).PosDef)
    {R : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) → EReal}
    (hR_bot : ∀ w, R w ≠ ⊥) (hR_lsc : LowerSemicontinuous R) (hR_lc : IsLevelCompact R) :
    IsLevelCompact (fun w ↦ regularizedLmeObj n X Z Y Λ R w) := by
  have hlsc := lowerSemicontinuous_regularizedLmeObj n X Z Y Λ hΛ hR_bot hR_lsc
  obtain ⟨wMin, -, hwMin⟩ := exists_minOn_lmeNegLogLik n X Z Y Λ hΛ
  set B : ℝ := lmeNegLogLik n X Z Y Λ wMin.1 wMin.2
  refine ⟨fun c ↦ hlsc.isClosed_preimage (c : EReal),
    fun c ↦ (hR_lc.2 (c - B)).subset fun w hw ↦ ?_⟩
  change regularizedLmeObj n X Z Y Λ R w ≤ (c : EReal) at hw
  have hw_cone : w ∈ nonnegCone p q := by
    by_contra hnot; exact EReal.coe_ne_top c (top_le_iff.mp
      (regularizedLmeObj_eq_top_of_notMem n X Z Y Λ hR_bot hnot ▸ hw))
  rw [regularizedLmeObj_def, VariationalAnalysis.charIndicator_of_mem hw_cone, add_zero] at hw
  have hB_le : B ≤ lmeDiagNegLogLik n X Z Y Λ w.1 w.2 := by
    rw [lmeDiagNegLogLik_def]
    exact @hwMin (w.1, Matrix.diagonal w.2.ofLp) (Matrix.PosSemidef.diagonal fun j ↦ hw_cone j)
  have hRw_ne_top : R w ≠ ⊤ := fun htop ↦ EReal.coe_ne_top c <| top_le_iff.mp <| by
    rwa [htop, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)] at hw
  have hRw_coe := EReal.coe_toReal hRw_ne_top (hR_bot w)
  rw [← hRw_coe, ← EReal.coe_add, EReal.coe_le_coe_iff] at hw
  change R w ≤ ((c - B : ℝ) : EReal); rw [← hRw_coe, EReal.coe_le_coe_iff]; linarith

/-- Existence of a finite-valued global minimizer for `regularizedLmeObj n X Z Y Λ R`. -/
theorem exists_finite_minOn_lmeDiagNegLogLik_add (hΛ : ∀ i, (Λ i).PosDef)
    {R : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) → EReal}
    (hR_bot : ∀ w, R w ≠ ⊥) (hR_lsc : LowerSemicontinuous R) (hR_lc : IsLevelCompact R)
    (hR_proper : ∃ w ∈ nonnegCone p q, R w ≠ ⊤) :
    ∃ wStar ∈ nonnegCone p q, regularizedLmeObj n X Z Y Λ R wStar ≠ ⊤ ∧
      IsMinOn (regularizedLmeObj n X Z Y Λ R) Set.univ wStar ∧
      IsMinOn (regularizedLmeObj n X Z Y Λ R) (nonnegCone p q) wStar := by
  obtain ⟨w₀, hw₀_cone, hw₀_top⟩ := hR_proper
  set c₀ : ℝ := lmeDiagNegLogLik n X Z Y Λ w₀.1 w₀.2 + (R w₀).toReal
  have hw₀_val : regularizedLmeObj n X Z Y Λ R w₀ = (c₀ : EReal) := by
    rw [regularizedLmeObj_def, VariationalAnalysis.charIndicator_of_mem hw₀_cone, add_zero,
      ← EReal.coe_toReal hw₀_top (hR_bot w₀), ← EReal.coe_add]
  let S := {w | regularizedLmeObj n X Z Y Λ R w ≤ (c₀ : EReal)}
  have hlc := isLevelCompact_lmeDiagNegLogLik_add n X Z Y Λ hΛ hR_bot hR_lsc hR_lc
  have hlsc := lowerSemicontinuous_regularizedLmeObj n X Z Y Λ hΛ hR_bot hR_lsc
  obtain ⟨wStar, hwStar_S, hwStar_minS⟩ := (hlsc.lowerSemicontinuousOn S).exists_isMinOn
    ⟨w₀, hw₀_val.le⟩ (hlc.isCompact_sublevel c₀)
  have hwStar_ne_top : regularizedLmeObj n X Z Y Λ R wStar ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top c₀) hwStar_S
  have hwStar_cone : wStar ∈ nonnegCone p q := by
    by_contra hnot; exact hwStar_ne_top (regularizedLmeObj_eq_top_of_notMem n X Z Y Λ hR_bot hnot)
  have hwStar_univ : IsMinOn (regularizedLmeObj n X Z Y Λ R) Set.univ wStar := fun w _ ↦ by
    by_cases hw : w ∈ S
    · exact hwStar_minS hw
    · exact hwStar_S.trans
        (not_le.mp (show ¬ regularizedLmeObj n X Z Y Λ R w ≤ (c₀ : EReal) from hw)).le
  exact ⟨wStar, hwStar_cone, hwStar_ne_top, hwStar_univ, hwStar_univ.of_subset (subset_univ _)⟩

/-- Existence of a global minimizer $w^* \in \mathcal{C}$ for `regularizedLmeObj n X Z Y Λ R` on
`Set.univ` and on `nonnegCone p q`. -/
theorem exists_minOn_lmeDiagNegLogLik_add (hΛ : ∀ i, (Λ i).PosDef)
    {R : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) → EReal}
    (hR_bot : ∀ w, R w ≠ ⊥) (hR_lsc : LowerSemicontinuous R) (hR_lc : IsLevelCompact R) :
    ∃ wStar ∈ nonnegCone p q, IsMinOn (regularizedLmeObj n X Z Y Λ R) Set.univ wStar ∧
      IsMinOn (regularizedLmeObj n X Z Y Λ R) (nonnegCone p q) wStar := by
  by_cases hproper : ∃ w ∈ nonnegCone p q, R w ≠ ⊤
  · obtain ⟨wStar, hw_cone, -, hmin_univ, hmin_cone⟩ :=
      exists_finite_minOn_lmeDiagNegLogLik_add n X Z Y Λ hΛ hR_bot hR_lsc hR_lc hproper
    exact ⟨wStar, hw_cone, hmin_univ, hmin_cone⟩
  · push Not at hproper
    have hall_top : ∀ w, regularizedLmeObj n X Z Y Λ R w = ⊤ := fun w ↦ by
      by_cases hw : w ∈ nonnegCone p q
      · rw [regularizedLmeObj_def, hproper w hw, VariationalAnalysis.charIndicator_of_mem hw,
          add_zero, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
      · exact regularizedLmeObj_eq_top_of_notMem n X Z Y Λ hR_bot hw
    have hmin_univ : IsMinOn (regularizedLmeObj n X Z Y Λ R) Set.univ (0, 0) :=
      fun _ _ ↦ by simp [hall_top]
    exact ⟨(0, 0), fun _ ↦ le_rfl, hmin_univ, hmin_univ.of_subset (subset_univ _)⟩
end RegularizedExistence

/-! ### Counterexample to the `(n + 1) / 2` Lower-Bound Prefactor -/

/-- Disproof of the unadjusted $\frac{n + 1}{2} \ln \mu_{\min}(\Lambda)$ lower bound on genuine
linear mixed-effects carriers satisfying all standing model assumptions. -/
theorem not_lmeDiagNegLogLik_ge_half_card_add_one_mul_log :
    ¬ ∀ (m p q : ℕ) [NeZero m] [NeZero p] [NeZero q] (n : Fin m → ℕ) (hn : ∀ i, 0 < n i)
      (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
      (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
      (hΛ : ∀ i, (Λ i).PosDef) (β : EuclideanSpace ℝ (Fin p)) (γ : EuclideanSpace ℝ (Fin q)),
      (β, γ) ∈ nonnegCone p q →
      let _ : Nonempty (Σ i, Fin (n i)) := ⟨⟨0, ⟨0, hn 0⟩⟩⟩
      ((Fintype.card (Σ i, Fin (n i)) : ℝ) + 1) / 2 *
          Real.log (minEigenvalue (Matrix.blockDiagonal' Λ)
            (isHermitian_blockDiagonal' n Λ fun i ↦ (hΛ i).isHermitian)) ≤
        lmeDiagNegLogLik n X Z Y Λ β γ := by
  intro hall
  let n : Fin 1 → ℕ := fun _ ↦ 1
  let Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ := fun _ ↦ Matrix.diagonal fun _ ↦ 2
  have hΛ : ∀ i, (Λ i).PosDef := fun _ ↦ Matrix.PosDef.diagonal fun _ ↦ two_pos
  have hge := hall 1 1 1 n (fun _ ↦ Nat.one_pos) 0 0 0 Λ hΛ 0 0 (fun _ ↦ le_rfl)
  let _ : Nonempty (Σ i, Fin (n i)) := ⟨⟨0, ⟨0, Nat.one_pos⟩⟩⟩
  have hcard : Fintype.card (Σ i, Fin (n i)) = 1 := by simp [n]
  have hval : lmeDiagNegLogLik n (0 : ∀ i, Matrix (Fin (n i)) (Fin 1) ℝ)
      (0 : ∀ i, Matrix (Fin (n i)) (Fin 1) ℝ) (0 : ∀ i, EuclideanSpace ℝ (Fin (n i))) Λ 0 0 =
      (1 / 2 : ℝ) * Real.log 2 := by
    rw [lmeDiagNegLogLik_def, lmeNegLogLik_def]; simp [Λ, n, omegaMat_def, dotProduct]
  have heig : minEigenvalue (Matrix.blockDiagonal' Λ)
      (isHermitian_blockDiagonal' n Λ fun i ↦ (hΛ i).isHermitian) = 2 := by
    apply le_antisymm
    · simpa [EuclideanSpace.norm_sq_eq, Fintype.sum_sigma, Λ, n, dotProduct, Matrix.mulVec] using
        minEigenvalue_mul_norm_sq_le_dotProduct (Matrix.blockDiagonal' Λ)
          (isHermitian_blockDiagonal' n Λ fun i ↦ (hΛ i).isHermitian) (WithLp.toLp 2 1)
    · refine le_minEigenvalue_of_quad_le _
        (isHermitian_blockDiagonal' n Λ fun i ↦ (hΛ i).isHermitian) fun x ↦ ?_
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sigma]
      simp [Λ, n, dotProduct, Matrix.mulVec, Fintype.sum_sigma, sq]; linarith
  dsimp only at hge; rw [hcard, heig, hval] at hge
  linarith [Real.log_pos one_lt_two]

end Papers.arxiv_2209_10575

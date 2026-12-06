module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaojun Dong, Fengyu Le, Meng Zhang,
   Si-Jing Tao, Chao Wang, Yong-Jian Han, Guo-Ping Guo, "Generalization to the Natural Gradient
   Descent", arXiv:2210.02764, https://arxiv.org/abs/2210.02764. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.PullbackNaturalGradient.Euclidean
public import PaperLib.Optimization.NonlinearProgramming.SecondOrder
public import Papers.arxiv_2210_02764.MatrixProductState
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Logic.Equiv.Fin.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Least-Squares MPS Optimization: Reference Manifolds and Pullback Metrics

Formalization of the least-squares objective, three reference manifolds, four pullback metrics,
and $L = 2, D = 2$ open-boundary MPS witnesses from Section 4.1 of
Dong, Le, Zhang, Tao, Wang, Han, and Guo, *Generalization to the Natural Gradient Descent*
(`arXiv:2210.02764`):

1. **Least-Squares Cost**: `lsmCost`, nonnegativity (`lsmCost_nonneg`), and
   exact zero-residual characterization (`lsmCost_eq_zero_iff`).
2. **Reduced-Density-Matrix Reference Space** (Eq. (20), Table 1 Row 1):
   `lsmRefDensity`, `lsmRefCostDensity` with constant Hessian `(2 / L) • 1`
   (`hessianMatrix_lsmRefCostDensity`, `posDef_hessianMatrix_lsmRefCostDensity` via
   `Optimization.hessianMatrix`), pullback metric `lsmMetricD`, and pushforward identity
   `mulVec_neg_inv_lsmMetricD`.
3. **Normalized Hilbert Reference Space** (Eqs. (21)–(22), Table 1 Row 2):
   `lsmRefHilbert`, quartic `lsmRefCostHilbert`, pullback metrics
   `lsmMetricIH1` and `lsmMetricIH2`, and unconditional positive semidefiniteness of
   `lsmHilbertHessian` at zero-residual points (`posSemidef_lsmHilbertHessian_of_eq`, yielding
   `(regHessianMatrix (lsmHilbertHessian ...) ε).PosDef` for all `0 < ε`).
4. **Unnormalized Amplitude Reference Space** (Eq. (23), Table 1 Row 3):
   `lsmRefMPS`, `lsmRefCostMPS`, pullback metric `lsmMetricW`, and pushforward identity
   `mulVec_neg_inv_lsmMetricW`.
-/

public section

noncomputable section

namespace Papers.arxiv_2210_02764

open Optimization.NaturalGradient
open scoped ContDiff Matrix


section LeastSquaresAndPullbackMetrics

/-- Least-squares cost function $L(W)$ measuring fidelity of two-site reduced density matrices
against target data `Dtilde`. -/
@[nolint defsWithUnderscore]
def lsmCost {L : ℕ} (W : SpinConfig L → ℝ)
    (Dtilde : (i : ℕ) → i + 1 < L → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) : ℝ :=
  (1 / (L : ℝ)) * ∑ i : Fin L, if hi : i.1 + 1 < L then
    ∑ p : Fin 2 × Fin 2, ∑ q : Fin 2 × Fin 2,
      (reducedDensityMatrix W i.1 hi p q - Dtilde i.1 hi p q) ^ 2 else 0

/-- Definitional unfolding of `lsmCost`. -/
theorem lsmCost_def {L : ℕ} (W : SpinConfig L → ℝ)
    (Dtilde : (i : ℕ) → i + 1 < L → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) :
    lsmCost W Dtilde = (1 / (L : ℝ)) * ∑ i : Fin L, if hi : i.1 + 1 < L then
      ∑ p : Fin 2 × Fin 2, ∑ q : Fin 2 × Fin 2,
        (reducedDensityMatrix W i.1 hi p q - Dtilde i.1 hi p q) ^ 2 else 0 := by
  rw [lsmCost]

/-- `lsmCost W Dtilde` is always nonnegative. -/
theorem lsmCost_nonneg {L : ℕ} (W : SpinConfig L → ℝ)
    (Dtilde : (i : ℕ) → i + 1 < L → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) :
    0 ≤ lsmCost W Dtilde := by
  rw [lsmCost_def]; refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ ?_); split_ifs
  · exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  · exact le_rfl

/-- `lsmCost W Dtilde = 0` when all two-site reduced density matrices match `Dtilde`. -/
theorem lsmCost_eq_zero_of_eq {L : ℕ} (W : SpinConfig L → ℝ)
    (Dtilde : (i : ℕ) → i + 1 < L → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)
    (h : ∀ i (hi : i + 1 < L), reducedDensityMatrix W i hi = Dtilde i hi) :
    lsmCost W Dtilde = 0 := by
  rw [lsmCost_def]
  have hsum : (∑ i : Fin L, if hi : i.1 + 1 < L then ∑ p : Fin 2 × Fin 2, ∑ q : Fin 2 × Fin 2,
      (reducedDensityMatrix W i.1 hi p q - Dtilde i.1 hi p q) ^ 2 else 0) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_; split_ifs with hi
    · rw [h i.1 hi]; simp
    · rfl
  rw [hsum, mul_zero]

/-- For `0 < L`, `lsmCost W Dtilde = 0` iff all two-site reduced density matrices match `Dtilde`.
-/
theorem lsmCost_eq_zero_iff {L : ℕ} (hL : 0 < L) (W : SpinConfig L → ℝ)
    (Dtilde : (i : ℕ) → i + 1 < L → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) :
    lsmCost W Dtilde = 0 ↔
      ∀ i (hi : i + 1 < L), reducedDensityMatrix W i hi = Dtilde i hi := by
  refine ⟨fun hcost i hi ↦ ?_, lsmCost_eq_zero_of_eq W Dtilde⟩
  rw [lsmCost_def, mul_eq_zero] at hcost; rcases hcost with hinv | hsum
  · exact absurd hinv (one_div_ne_zero (Nat.cast_ne_zero.mpr (by omega)))
  · have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin L)), 0 ≤ if hj : j.1 + 1 < L then
        ∑ p : Fin 2 × Fin 2, ∑ q : Fin 2 × Fin 2,
          (reducedDensityMatrix W j.1 hj p q - Dtilde j.1 hj p q) ^ 2 else 0 := fun j _ ↦ by
      split_ifs
      · exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      · exact le_rfl
    have hterm :=
      (Finset.sum_eq_zero_iff_of_nonneg hnonneg).1 hsum ⟨i, by omega⟩ (Finset.mem_univ _)
    rw [dite_eq_left hi] at hterm
    have hp := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).1 hterm
    ext p q
    have hq := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).1
      (hp p (Finset.mem_univ _)) q (Finset.mem_univ _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hq)

/-! #### Reference Space 1: Reduced Density Matrices (Eq. (20)) -/

/-- Equivalence between `Fin (L - 1) × ((Fin 2 × Fin 2) × (Fin 2 × Fin 2))` and
`Fin ((L - 1) * 16)`. -/
@[nolint defsWithUnderscore]
def densityCoordEquiv (L : ℕ) :
    Fin (L - 1) × ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ≃ Fin ((L - 1) * 16) :=
  let e2 : Fin 2 × Fin 2 ≃ Fin 4 := finProdFinEquiv
  let e16 : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) ≃ Fin 16 :=
    (Equiv.prodCongr e2 e2).trans finProdFinEquiv
  (Equiv.prodCongr (Equiv.refl _) e16).trans finProdFinEquiv

/-- Reference map $f_D : \mathbb{R}^m \to \mathbb{R}^{(L-1) \times 16}$ mapping parameters `x` to
flattened two-site reduced density matrices $(D_{i, i+1}(x))$. -/
@[nolint defsWithUnderscore, expose]
def lsmRefDensity {L m : ℕ} (W : EuclideanSpace ℝ (Fin m) → SpinConfig L → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin ((L - 1) * 16)) :=
  (EuclideanSpace.equiv (Fin ((L - 1) * 16)) ℝ).symm fun α ↦
    let idx := (densityCoordEquiv L).symm α
    reducedDensityMatrix (W x) idx.1.1 (by omega) idx.2.1 idx.2.2

/-- Quadratic reference cost $\bar{L}_D(Y)$ on the reduced-density-matrix reference space. -/
@[nolint defsWithUnderscore]
def lsmRefCostDensity {L : ℕ}
    (Dtilde : (i : ℕ) → i + 1 < L → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)
    (y : EuclideanSpace ℝ (Fin ((L - 1) * 16))) : ℝ :=
  (1 / (L : ℝ)) * ∑ α : Fin ((L - 1) * 16),
    let idx := (densityCoordEquiv L).symm α
    (y α - Dtilde idx.1.1 (by omega) idx.2.1 idx.2.2) ^ 2

private lemma sum_fin_lt_succ_eq_sum_sub_one {L : ℕ} (f : (i : ℕ) → i + 1 < L → ℝ) :
    (∑ i : Fin L, if hi : i.1 + 1 < L then f i.1 hi else 0) =
      ∑ k : Fin (L - 1), f k.1 (by omega) := by
  induction L with
  | zero => simp
  | succ n _ =>
      rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last, lt_self_iff_false,
        ↓reduceDIte, add_zero, Nat.add_one_sub_one]
      exact Finset.sum_congr rfl fun k _ ↦ dite_eq_left (by omega)

private lemma sum_density_coord {L : ℕ}
    (F : (i : ℕ) → i + 1 < L → Fin 2 × Fin 2 → Fin 2 × Fin 2 → ℝ) :
    (∑ k : Fin (L - 1), ∑ p : Fin 2 × Fin 2, ∑ q : Fin 2 × Fin 2, F k.1 (by omega) p q) =
      ∑ α : Fin ((L - 1) * 16),
        let idx := (densityCoordEquiv L).symm α; F idx.1.1 (by omega) idx.2.1 idx.2.2 := by
  have h1 : (∑ k : Fin (L - 1), ∑ p : Fin 2 × Fin 2, ∑ q : Fin 2 × Fin 2, F k.1 (by omega) p q) =
      ∑ k : Fin (L - 1), ∑ pq : (Fin 2 × Fin 2) × (Fin 2 × Fin 2), F k.1 (by omega) pq.1 pq.2 :=
    Finset.sum_congr rfl fun k _ ↦ (Fintype.sum_prod_type (f := fun pq :
      (Fin 2 × Fin 2) × (Fin 2 × Fin 2) ↦ F k.1 (by omega) pq.1 pq.2)).symm
  have h2 : (∑ k : Fin (L - 1), ∑ pq : (Fin 2 × Fin 2) × (Fin 2 × Fin 2),
      F k.1 (by omega) pq.1 pq.2) = ∑ idx : Fin (L - 1) × ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)),
      F idx.1.1 (by omega) idx.2.1 idx.2.2 := (Fintype.sum_prod_type (f := fun idx :
    Fin (L - 1) × ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ↦ F idx.1.1 (by omega) idx.2.1 idx.2.2)).symm
  rw [h1, h2]; exact (Fintype.sum_equiv (densityCoordEquiv L).symm _ _ fun _ ↦ rfl).symm

/-- Factorization `lsmCost (W x) Dtilde = (lsmRefCostDensity Dtilde ∘ lsmRefDensity W) x`. -/
theorem lsmCost_eq_lsmRefCostDensity {L m : ℕ}
    (W : EuclideanSpace ℝ (Fin m) → SpinConfig L → ℝ)
    (Dtilde : (i : ℕ) → i + 1 < L → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    lsmCost (W x) Dtilde = (lsmRefCostDensity Dtilde ∘ lsmRefDensity W) x := by
  rw [Function.comp_apply, lsmCost_def, lsmRefCostDensity]; congr 1
  rw [sum_fin_lt_succ_eq_sum_sub_one
    (fun i hi ↦ ∑ p, ∑ q, (reducedDensityMatrix (W x) i hi p q - Dtilde i hi p q) ^ 2)]
  exact sum_density_coord
    (fun i hi p q ↦ (reducedDensityMatrix (W x) i hi p q - Dtilde i hi p q) ^ 2)

/-- Smoothness (`ContDiff ℝ ∞`) of `lsmRefCostDensity Dtilde`. -/
theorem contDiff_lsmRefCostDensity {L : ℕ}
    (Dtilde : (i : ℕ) → i + 1 < L → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) :
    ContDiff ℝ ∞ (lsmRefCostDensity Dtilde) := by
  unfold lsmRefCostDensity; refine contDiff_const.mul (ContDiff.sum fun α _ ↦ ?_)
  exact ((EuclideanSpace.proj α :
    EuclideanSpace ℝ (Fin ((L - 1) * 16)) →L[ℝ] ℝ).contDiff.sub contDiff_const).pow 2

/-- Constant Hessian identity `Optimization.hessianMatrix (lsmRefCostDensity Dtilde) y =
(2 / L) • 1`. -/
theorem hessianMatrix_lsmRefCostDensity {L : ℕ}
    (Dtilde : (i : ℕ) → i + 1 < L → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)
    (y : EuclideanSpace ℝ (Fin ((L - 1) * 16))) :
    Optimization.hessianMatrix (lsmRefCostDensity Dtilde) y = (2 / (L : ℝ)) • 1 := by
  let n := (L - 1) * 16
  let p : Fin n → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := fun γ ↦ EuclideanSpace.proj γ
  let d : Fin n → ℝ := fun γ ↦
    let idx := (densityCoordEquiv L).symm γ; Dtilde idx.1.1 (by omega) idx.2.1 idx.2.2
  have hf1 : ∀ z : EuclideanSpace ℝ (Fin n), HasFDerivAt (lsmRefCostDensity Dtilde)
      (∑ γ : Fin n, ((2 / (L : ℝ)) * (z γ - d γ)) • p γ) z := fun z ↦ by
    have hsum : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) ↦ ∑ γ : Fin n, (w γ - d γ) ^ 2)
        (∑ γ : Fin n, (2 * (z γ - d γ)) • p γ) z := by
      refine HasFDerivAt.fun_sum fun γ _ ↦ ?_
      have hpow := (hasDerivAt_pow 2 (z γ - d γ)).comp_hasFDerivAt z
        ((p γ).hasFDerivAt.sub_const (d γ))
      have h2 : (↑(2 : ℕ) * (z γ - d γ) ^ (2 - 1) : ℝ) = 2 * (z γ - d γ) := by norm_num
      rwa [h2] at hpow
    have hmul := hsum.const_mul (1 / (L : ℝ))
    unfold lsmRefCostDensity; convert hmul using 1; rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_; rw [smul_smul]; congr 1; ring
  have hfderiv_eq : fderiv ℝ (lsmRefCostDensity Dtilde) = fun z : EuclideanSpace ℝ (Fin n) ↦
      ∑ γ : Fin n, ((2 / (L : ℝ)) * (z γ - d γ)) • p γ := funext fun z ↦ (hf1 z).fderiv
  have hf2 : HasFDerivAt (fderiv ℝ (lsmRefCostDensity Dtilde))
      (∑ γ : Fin n, ((2 / (L : ℝ)) • p γ).smulRight (p γ)) y := by
    rw [hfderiv_eq]; exact HasFDerivAt.fun_sum fun γ _ ↦
      ((p γ).hasFDerivAt.sub_const (d γ) |>.const_mul (2 / (L : ℝ))).smul_const (p γ)
  ext α β; rw [Optimization.hessianMatrix_apply, hf2.fderiv]
  simp only [sum_apply, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
    Matrix.smul_apply, Matrix.one_apply, p]
  have hp_single : ∀ γ δ : Fin n, (EuclideanSpace.proj γ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
      (EuclideanSpace.single δ (1 : ℝ)) = if δ = γ then 1 else 0 := fun γ δ ↦ by
    simp [EuclideanSpace.single, eq_comm]
  simp_rw [hp_single]
  by_cases hαβ : α = β
  · subst hαβ; simp only [↓reduceIte, mul_one]; rw [Finset.sum_eq_single α]
    · simp
    · intro γ _ hγα; rw [ite_eq_right hγα.symm]; simp
    · intro h; exact absurd (Finset.mem_univ α) h
  · simp only [hαβ, ↓reduceIte, mul_zero]; refine Finset.sum_eq_zero fun γ _ ↦ ?_
    by_cases hαγ : α = γ
    · subst hαγ; simp [Ne.symm hαβ]
    · simp [hαγ]

/-- Positive definiteness of `Optimization.hessianMatrix (lsmRefCostDensity Dtilde) y` when
`0 < L`. -/
theorem posDef_hessianMatrix_lsmRefCostDensity {L : ℕ} (hL : 0 < L)
    (Dtilde : (i : ℕ) → i + 1 < L → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)
    (y : EuclideanSpace ℝ (Fin ((L - 1) * 16))) :
    (Optimization.hessianMatrix (lsmRefCostDensity Dtilde) y).PosDef := by
  rw [hessianMatrix_lsmRefCostDensity]; exact Matrix.PosDef.one.smul (by positivity)

/-- Smoothness (`ContDiffAt ℝ ∞`) of `lsmRefDensity W` at any non-null state `x`. -/
theorem contDiffAt_lsmRefDensity {L m : ℕ}
    {W : EuclideanSpace ℝ (Fin m) → SpinConfig L → ℝ}
    (hW_smooth : ∀ s : SpinConfig L, ContDiff ℝ ∞ (fun z ↦ W z s))
    {x : EuclideanSpace ℝ (Fin m)} (hx : stateNormSq (W x) ≠ 0) :
    ContDiffAt ℝ ∞ (lsmRefDensity W) x := by
  have hpi : ContDiffAt ℝ ∞ (fun z : EuclideanSpace ℝ (Fin m) ↦ fun α : Fin ((L - 1) * 16) ↦
      let idx := (densityCoordEquiv L).symm α
      reducedDensityMatrix (W z) idx.1.1 (by omega) idx.2.1 idx.2.2) x := by
    refine contDiffAt_pi.mpr fun α ↦ ?_; simp only [reducedDensityMatrix_apply]
    have hnum : ContDiffAt ℝ ∞ (fun z : EuclideanSpace ℝ (Fin m) ↦ ∑ s : SpinConfig L,
        if s ⟨((densityCoordEquiv L).symm α).1.1, by omega⟩ = ((densityCoordEquiv L).symm α).2.1.1 ∧
          s ⟨((densityCoordEquiv L).symm α).1.1 + 1, by omega⟩ =
            ((densityCoordEquiv L).symm α).2.1.2
        then W z s * W z (replaceTwoSites s ((densityCoordEquiv L).symm α).1.1
          ((densityCoordEquiv L).symm α).2.2.1 ((densityCoordEquiv L).symm α).2.2.2) else 0) x := by
      refine ContDiffAt.sum fun s _ ↦ ?_; split_ifs
      · exact (hW_smooth s).contDiffAt.mul ((hW_smooth _).contDiffAt)
      · exact contDiffAt_const
    have hden : ContDiffAt ℝ ∞ (fun z : EuclideanSpace ℝ (Fin m) ↦ stateNormSq (W z)) x := by
      simp_rw [stateNormSq_def]
      exact ContDiffAt.sum fun s _ ↦ (hW_smooth s).contDiffAt.pow 2
    exact hnum.div hden hx
  exact (EuclideanSpace.equiv (Fin ((L - 1) * 16)) ℝ).symm.contDiff.contDiffAt.comp x hpi

/-- Pullback metric $G^D(x) = J_D(x)^{\mathsf{T}} J_D(x)$ on reduced-density-matrix space. -/
@[nolint defsWithUnderscore]
def lsmMetricD {L m : ℕ} (W : EuclideanSpace ℝ (Fin m) → SpinConfig L → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) : Matrix (Fin m) (Fin m) ℝ :=
  pullbackMetricMatrix (coordJacobianMatrix (lsmRefDensity W) x) 1

/-- Definitional unfolding of `lsmMetricD`. -/
theorem lsmMetricD_def {L m : ℕ} (W : EuclideanSpace ℝ (Fin m) → SpinConfig L → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    lsmMetricD W x = pullbackMetricMatrix (coordJacobianMatrix (lsmRefDensity W) x) 1 := by
  rw [lsmMetricD]

/-- Entrywise coordinate formula for `lsmMetricD`. -/
theorem lsmMetricD_apply {L m : ℕ} (W : EuclideanSpace ℝ (Fin m) → SpinConfig L → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (i j : Fin m) :
    lsmMetricD W x i j = ∑ α : Fin ((L - 1) * 16),
      coordJacobianMatrix (lsmRefDensity W) x α i *
        coordJacobianMatrix (lsmRefDensity W) x α j := by
  rw [lsmMetricD, pullbackMetricMatrix_one_right]
  simp only [Matrix.mul_apply, Matrix.transpose_apply]

/-- Symmetry of `lsmMetricD W x`. -/
theorem isSymm_lsmMetricD {L m : ℕ} (W : EuclideanSpace ℝ (Fin m) → SpinConfig L → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) : (lsmMetricD W x).IsSymm :=
  isSymm_pullbackMetricMatrix _ Matrix.isSymm_one

/-- Positive semidefiniteness of `lsmMetricD W x`. -/
theorem posSemidef_lsmMetricD {L m : ℕ} (W : EuclideanSpace ℝ (Fin m) → SpinConfig L → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) : (lsmMetricD W x).PosSemidef :=
  posSemidef_pullbackMetricMatrix _ Matrix.PosDef.one.posSemidef

/-- Positive definiteness of `lsmMetricD W x` under injective Jacobian. -/
theorem posDef_lsmMetricD {L m : ℕ} (W : EuclideanSpace ℝ (Fin m) → SpinConfig L → ℝ)
    {x : EuclideanSpace ℝ (Fin m)}
    (hJ : Function.Injective (coordJacobianMatrix (lsmRefDensity W) x).mulVecLin) :
    (lsmMetricD W x).PosDef := posDef_pullbackMetricMatrix Matrix.PosDef.one hJ

/-- Pushforward orthogonal projection identity for `lsmMetricD`. -/
theorem mulVec_neg_inv_lsmMetricD {L m : ℕ} (W : EuclideanSpace ℝ (Fin m) → SpinConfig L → ℝ)
    {x : EuclideanSpace ℝ (Fin m)}
    (hJ : Function.Injective (coordJacobianMatrix (lsmRefDensity W) x).mulVecLin)
    (g_Lbar : Fin ((L - 1) * 16) → ℝ) :
    coordJacobianMatrix (lsmRefDensity W) x *ᵥ
        (- (lsmMetricD W x)⁻¹ *ᵥ ((coordJacobianMatrix (lsmRefDensity W) x)ᵀ *ᵥ g_Lbar)) =
      - metricOrthProjMatrix (coordJacobianMatrix (lsmRefDensity W) x) 1 *ᵥ
        ((1 : Matrix (Fin ((L - 1) * 16)) (Fin ((L - 1) * 16)) ℝ)⁻¹ *ᵥ g_Lbar) :=
  mulVec_neg_inv_pullbackMetricMatrix Matrix.PosDef.one hJ g_Lbar

/-! #### Reference Space 2: Normalized Hilbert Space (Eqs. (21)–(22)) -/

/-- Equivalence between `SpinConfig L` (`Fin L → Fin 2`) and `Fin (2 ^ L)`. -/
@[nolint defsWithUnderscore]
def spinConfigEquiv : (L : ℕ) → SpinConfig L ≃ Fin (2 ^ L)
  | 0 =>
      { toFun := fun _ ↦ ⟨0, by norm_num⟩
        invFun := fun _ ↦ Fin.elim0
        left_inv := fun s ↦ by funext i; exact Fin.elim0 i
        right_inv := fun i ↦ by ext; omega }
  | L + 1 =>
      let headTail : SpinConfig (L + 1) ≃ Fin 2 × SpinConfig L :=
        { toFun := fun s ↦ (s 0, fun k ↦ s k.succ)
          invFun := fun p ↦ Fin.cases p.1 p.2
          left_inv := fun s ↦ by funext i; refine Fin.cases rfl (fun _ ↦ rfl) i
          right_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl rfl }
      (headTail.trans (Equiv.prodCongr (Equiv.refl (Fin 2)) (spinConfigEquiv L))).trans
        (finProdFinEquiv.trans (finCongr (by ring)))

/-- Reference map $f_{\mathrm{Hilb}} : \mathbb{R}^m \to \mathbb{R}^{2^L}$ mapping `x` to the
$L^2$-normalized state vector $Y_s(x) = W_s(x) / \sqrt{Z^2(x)}$. -/
@[nolint defsWithUnderscore, expose]
def lsmRefHilbert {L m : ℕ} (W : EuclideanSpace ℝ (Fin m) → SpinConfig L → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin (2 ^ L)) :=
  (EuclideanSpace.equiv (Fin (2 ^ L)) ℝ).symm fun α ↦
    W x ((spinConfigEquiv L).symm α) / Real.sqrt (stateNormSq (W x))

/-- Definitional unfolding of `lsmRefHilbert`. -/
theorem lsmRefHilbert_def {L m : ℕ} (W : EuclideanSpace ℝ (Fin m) → SpinConfig L → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    lsmRefHilbert W x = (EuclideanSpace.equiv (Fin (2 ^ L)) ℝ).symm fun α ↦
      W x ((spinConfigEquiv L).symm α) / Real.sqrt (stateNormSq (W x)) := by rw [lsmRefHilbert]

/-- Unit-norm property $\sum_\alpha Y_\alpha(x)^2 = 1$ of `lsmRefHilbert W x` when
`stateNormSq (W x) ≠ 0`. -/
theorem normSq_lsmRefHilbert {L m : ℕ} {W : EuclideanSpace ℝ (Fin m) → SpinConfig L → ℝ}
    {x : EuclideanSpace ℝ (Fin m)} (hx : stateNormSq (W x) ≠ 0) :
    (∑ α : Fin (2 ^ L), (lsmRefHilbert W x α) ^ 2) = 1 := by
  change (∑ α : Fin (2 ^ L),
    (W x ((spinConfigEquiv L).symm α) / Real.sqrt (stateNormSq (W x))) ^ 2) = 1
  simp_rw [div_pow, Real.sq_sqrt (stateNormSq_nonneg (W x)), ← Finset.sum_div]
  have hsum : (∑ α : Fin (2 ^ L), (W x ((spinConfigEquiv L).symm α)) ^ 2) =
      stateNormSq (W x) := by
    rw [stateNormSq_def]
    exact Fintype.sum_equiv (spinConfigEquiv L).symm _ _ fun _ ↦ rfl
  rw [hsum, div_self hx]

/-- Quartic reference cost $\bar{L}_{\mathrm{Hilb}}(Y)$ on normalized Hilbert space. -/
@[nolint defsWithUnderscore]
def lsmRefCostHilbert {L : ℕ}
    (Dtilde : (i : ℕ) → i + 1 < L → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)
    (y : EuclideanSpace ℝ (Fin (2 ^ L))) : ℝ :=
  let Y : SpinConfig L → ℝ := fun s ↦ y (spinConfigEquiv L s)
  (1 / (L : ℝ)) * ∑ i : Fin L, if hi : i.1 + 1 < L then
    ∑ p : Fin 2 × Fin 2, ∑ q : Fin 2 × Fin 2,
      (unnormReducedDensityMatrix Y i.1 hi p q - Dtilde i.1 hi p q) ^ 2 else 0

/-- Unnormalized RDM of `lsmRefHilbert W x` equals `reducedDensityMatrix (W x)` when
`stateNormSq (W x) ≠ 0`. -/
theorem unnormRdm_lsmRefHilbert_eq {L m : ℕ}
    {W : EuclideanSpace ℝ (Fin m) → SpinConfig L → ℝ}
    {x : EuclideanSpace ℝ (Fin m)} (hx : stateNormSq (W x) ≠ 0) (i : ℕ) (hi : i + 1 < L) :
    unnormReducedDensityMatrix (fun s ↦ lsmRefHilbert W x (spinConfigEquiv L s)) i hi =
      reducedDensityMatrix (W x) i hi := by
  have hZ_pos : 0 < stateNormSq (W x) := lt_of_le_of_ne (stateNormSq_nonneg (W x)) hx.symm
  have hsqrt_ne : Real.sqrt (stateNormSq (W x)) ≠ 0 := (Real.sqrt_pos.mpr hZ_pos).ne'
  have hsqrt_sq : Real.sqrt (stateNormSq (W x)) ^ 2 = stateNormSq (W x) :=
    Real.sq_sqrt hZ_pos.le
  ext p q
  rw [unnormReducedDensityMatrix_apply, reducedDensityMatrix_apply]
  have hterm : ∀ s : SpinConfig L,
      (if s ⟨i, by omega⟩ = p.1 ∧ s ⟨i + 1, hi⟩ = p.2 then
        lsmRefHilbert W x (spinConfigEquiv L s) *
          lsmRefHilbert W x (spinConfigEquiv L (replaceTwoSites s i q.1 q.2))
      else 0) =
      (if s ⟨i, by omega⟩ = p.1 ∧ s ⟨i + 1, hi⟩ = p.2 then
        W x s * W x (replaceTwoSites s i q.1 q.2) else 0) / stateNormSq (W x) := by
    intro s; split_ifs
    · change (W x ((spinConfigEquiv L).symm (spinConfigEquiv L s)) /
          Real.sqrt (stateNormSq (W x))) *
          (W x ((spinConfigEquiv L).symm (spinConfigEquiv L (replaceTwoSites s i q.1 q.2))) /
            Real.sqrt (stateNormSq (W x))) = _
      simp only [Equiv.symm_apply_apply]
      field_simp [hx, hsqrt_ne]
      rw [hsqrt_sq]; ring
    · exact (zero_div _).symm
  simp_rw [hterm, ← Finset.sum_div]

/-- Factorization `lsmCost (W x) Dtilde = (lsmRefCostHilbert Dtilde ∘ lsmRefHilbert W) x` on
non-null states `stateNormSq (W x) ≠ 0`. -/
theorem lsmCost_eq_lsmRefCostHilbert {L m : ℕ}
    {W : EuclideanSpace ℝ (Fin m) → SpinConfig L → ℝ}
    (Dtilde : (i : ℕ) → i + 1 < L → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)
    {x : EuclideanSpace ℝ (Fin m)} (hx : stateNormSq (W x) ≠ 0) :
    lsmCost (W x) Dtilde = (lsmRefCostHilbert Dtilde ∘ lsmRefHilbert W) x := by
  rw [Function.comp_apply, lsmCost_def, lsmRefCostHilbert]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs with hi
  · simp_rw [unnormRdm_lsmRefHilbert_eq hx i.1 hi]
  · rfl

/-- Smoothness (`ContDiff ℝ ∞`) of `lsmRefCostHilbert Dtilde`. -/
theorem contDiff_lsmRefCostHilbert {L : ℕ}
    (Dtilde : (i : ℕ) → i + 1 < L → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) :
    ContDiff ℝ ∞ (lsmRefCostHilbert Dtilde) := by
  unfold lsmRefCostHilbert; refine contDiff_const.mul (ContDiff.sum fun i _ ↦ ?_); split_ifs with hi
  · refine ContDiff.sum fun p _ ↦ ContDiff.sum fun q _ ↦ ?_
    have hunnorm : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin (2 ^ L)) ↦
        unnormReducedDensityMatrix (fun s ↦ y (spinConfigEquiv L s)) i.1 hi p q) := by
      simp only [unnormReducedDensityMatrix_apply]; refine ContDiff.sum fun s _ ↦ ?_; split_ifs
      · exact (EuclideanSpace.proj (spinConfigEquiv L s) :
          EuclideanSpace ℝ (Fin (2 ^ L)) →L[ℝ] ℝ).contDiff.mul
          (EuclideanSpace.proj (spinConfigEquiv L (replaceTwoSites s i.1 q.1 q.2)) :
            EuclideanSpace ℝ (Fin (2 ^ L)) →L[ℝ] ℝ).contDiff
      · exact contDiff_const
    exact (hunnorm.sub contDiff_const).pow 2
  · exact contDiff_const

/-- Smoothness (`ContDiffAt ℝ ∞`) of `lsmRefHilbert W` at any non-null state `x`. -/
theorem contDiffAt_lsmRefHilbert {L m : ℕ}
    {W : EuclideanSpace ℝ (Fin m) → SpinConfig L → ℝ}
    (hW_smooth : ∀ s : SpinConfig L, ContDiff ℝ ∞ (fun z ↦ W z s))
    {x : EuclideanSpace ℝ (Fin m)} (hx : stateNormSq (W x) ≠ 0) :
    ContDiffAt ℝ ∞ (lsmRefHilbert W) x := by
  have hden : ContDiffAt ℝ ∞ (fun z : EuclideanSpace ℝ (Fin m) ↦ stateNormSq (W z)) x := by
    simp_rw [stateNormSq_def]
    exact ContDiffAt.sum fun s _ ↦ (hW_smooth s).contDiffAt.pow 2
  have hsqrt : ContDiffAt ℝ ∞
      (fun z : EuclideanSpace ℝ (Fin m) ↦ Real.sqrt (stateNormSq (W z))) x :=
    hden.sqrt hx
  have hsqrt_ne : Real.sqrt (stateNormSq (W x)) ≠ 0 := Real.sqrt_ne_zero'.mpr
    ((stateNormSq_pos_iff (W x)).mpr ((stateNormSq_eq_zero_iff (W x)).not.mp hx))
  have hpi : ContDiffAt ℝ ∞ (fun z : EuclideanSpace ℝ (Fin m) ↦
      fun α : Fin (2 ^ L) ↦
        W z ((spinConfigEquiv L).symm α) / Real.sqrt (stateNormSq (W z))) x :=
    contDiffAt_pi.mpr fun α ↦ (hW_smooth _).contDiffAt.div hsqrt hsqrt_ne
  exact (EuclideanSpace.equiv (Fin (2 ^ L)) ℝ).symm.contDiff.contDiffAt.comp x hpi

/-- Hessian matrix $H_L(Y)$ of `lsmRefCostHilbert Dtilde` at `y`, defined via
`Optimization.hessianMatrix`. -/
@[nolint defsWithUnderscore]
def lsmHilbertHessian {L : ℕ}
    (Dtilde : (i : ℕ) → i + 1 < L → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)
    (y : EuclideanSpace ℝ (Fin (2 ^ L))) : Matrix (Fin (2 ^ L)) (Fin (2 ^ L)) ℝ :=
  Optimization.hessianMatrix (lsmRefCostHilbert Dtilde) y

/-- Symmetry of `lsmHilbertHessian Dtilde y`. -/
theorem isSymm_lsmHilbertHessian {L : ℕ}
    (Dtilde : (i : ℕ) → i + 1 < L → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)
    (y : EuclideanSpace ℝ (Fin (2 ^ L))) : (lsmHilbertHessian Dtilde y).IsSymm :=
  Optimization.hessianMatrix_isSymm ((contDiff_lsmRefCostHilbert Dtilde).contDiffAt.of_le (by simp))

private lemma fderiv_fderiv_sum_apply {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (F : ι → E → ℝ) (hF : ∀ a ∈ s, ContDiff ℝ ∞ (F a)) (y v : E) :
    fderiv ℝ (fderiv ℝ (fun z ↦ ∑ a ∈ s, F a z)) y v v =
      ∑ a ∈ s, fderiv ℝ (fderiv ℝ (F a)) y v v := by
  have h1 : ∀ z, HasFDerivAt (fun w ↦ ∑ a ∈ s, F a w) (∑ a ∈ s, fderiv ℝ (F a) z) z := fun z ↦
    HasFDerivAt.fun_sum fun a ha ↦ ((hF a ha).differentiable (by simp) z).hasFDerivAt
  have heq : fderiv ℝ (fun w ↦ ∑ a ∈ s, F a w) = fun z ↦ ∑ a ∈ s, fderiv ℝ (F a) z :=
    funext fun z ↦ (h1 z).fderiv
  have h2 : HasFDerivAt (fun z ↦ ∑ a ∈ s, fderiv ℝ (F a) z)
      (∑ a ∈ s, fderiv ℝ (fderiv ℝ (F a)) y) y :=
    HasFDerivAt.fun_sum fun a ha ↦
      ((hF a ha).fderiv_right (m := (1 : ℕ∞ω)) (by simp)).differentiable (by simp) y |>.hasFDerivAt
  rw [heq, h2.fderiv]; simp

private lemma fderiv_fderiv_const_mul_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (y v : E) :
    fderiv ℝ (fderiv ℝ (fun z ↦ c * f z)) y v v = c * fderiv ℝ (fderiv ℝ f) y v v := by
  have h1 : ∀ z, HasFDerivAt (fun w ↦ c * f w) (c • fderiv ℝ f z) z := fun z ↦
    (hf.differentiable (by simp) z).hasFDerivAt.const_mul c
  have heq : fderiv ℝ (fun w ↦ c * f w) = fun z ↦ c • fderiv ℝ f z := funext fun z ↦ (h1 z).fderiv
  have h2 : HasFDerivAt (fun z ↦ c • fderiv ℝ f z) (c • fderiv ℝ (fderiv ℝ f) y) y :=
    ((hf.fderiv_right (m := (1 : ℕ∞ω)) (by simp)).differentiable
      (by simp) y).hasFDerivAt.const_smul c
  rw [heq, h2.fderiv]; simp [smul_eq_mul]

private lemma fderiv_fderiv_sq_sub_eq_of_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} (hg : ContDiff ℝ ∞ g) {c : ℝ} {y : E} (hgy : g y = c) (v : E) :
    fderiv ℝ (fderiv ℝ (fun z ↦ (g z - c) ^ 2)) y v v = 2 * (fderiv ℝ g y v) ^ 2 := by
  have h1 : ∀ z, HasFDerivAt (fun w ↦ (g w - c) ^ 2) ((2 * (g z - c)) • fderiv ℝ g z) z :=
    fun z ↦ by
      have hpow := ((hg.differentiable (by simp) z).hasFDerivAt.sub_const c).pow 2
      simpa [pow_one, mul_smul] using hpow
  have heq : fderiv ℝ (fun w ↦ (g w - c) ^ 2) = fun z ↦ (2 * (g z - c)) • fderiv ℝ g z :=
    funext fun z ↦ (h1 z).fderiv
  have hleft : HasFDerivAt (fun z ↦ 2 * (g z - c)) ((2 : ℝ) • fderiv ℝ g y) y :=
    ((hg.differentiable (by simp) y).hasFDerivAt.sub_const c).const_mul (2 : ℝ)
  have hright : DifferentiableAt ℝ (fderiv ℝ g) y :=
    ((hg.fderiv_right (m := (1 : ℕ∞ω)) (by simp)).differentiable (by simp) y)
  have hsmul := hleft.smul hright.hasFDerivAt
  have hfn : (fun z ↦ (2 * (g z - c)) • fderiv ℝ g z) = (fun z ↦ 2 * (g z - c)) • fderiv ℝ g :=
    rfl
  rw [heq, hfn, hsmul.fderiv]
  simp only [ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
    hgy, sub_self, mul_zero, zero_smul, zero_add]
  ring

private lemma contDiff_unnormRdm_hilbert (L : ℕ) (i : ℕ) (hi : i + 1 < L) (p q : Fin 2 × Fin 2) :
    ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin (2 ^ L)) ↦
      unnormReducedDensityMatrix (fun s ↦ y (spinConfigEquiv L s)) i hi p q) := by
  simp only [unnormReducedDensityMatrix_apply]
  refine ContDiff.sum fun s _ ↦ ?_; split_ifs
  · exact (EuclideanSpace.proj (spinConfigEquiv L s) :
      EuclideanSpace ℝ (Fin (2 ^ L)) →L[ℝ] ℝ).contDiff.mul
      (EuclideanSpace.proj (spinConfigEquiv L (replaceTwoSites s i q.1 q.2)) :
        EuclideanSpace ℝ (Fin (2 ^ L)) →L[ℝ] ℝ).contDiff
  · exact contDiff_const

/-- At any zero-residual Hilbert-space point `y` where all unnormalized two-site reduced density
matrices match `Dtilde`, `lsmHilbertHessian Dtilde y` is positive semidefinite. -/
theorem posSemidef_lsmHilbertHessian_of_eq {L : ℕ}
    (Dtilde : (i : ℕ) → i + 1 < L → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)
    {y : EuclideanSpace ℝ (Fin (2 ^ L))}
    (hy : ∀ i (hi : i + 1 < L),
      unnormReducedDensityMatrix (fun s ↦ y (spinConfigEquiv L s)) i hi = Dtilde i hi) :
    (lsmHilbertHessian Dtilde y).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isSymm_lsmHilbertHessian Dtilde y) ?_
  intro v
  let vE : EuclideanSpace ℝ (Fin (2 ^ L)) := (EuclideanSpace.equiv (Fin (2 ^ L)) ℝ).symm v
  have hvE : vE.ofLp = v := rfl
  change 0 ≤ v ⬝ᵥ (Optimization.hessianMatrix (lsmRefCostHilbert Dtilde) y *ᵥ v)
  rw [← hvE, ← Optimization.fderiv_fderiv_eq_dotProduct_mulVec]
  let F : Fin L → EuclideanSpace ℝ (Fin (2 ^ L)) → ℝ := fun i z ↦
    if hi : i.1 + 1 < L then ∑ p : Fin 2 × Fin 2, ∑ q : Fin 2 × Fin 2,
      (unnormReducedDensityMatrix (fun s ↦ z (spinConfigEquiv L s)) i.1 hi p q -
        Dtilde i.1 hi p q) ^ 2 else 0
  have hF_smooth : ∀ i ∈ (Finset.univ : Finset (Fin L)), ContDiff ℝ ∞ (F i) := fun i _ ↦ by
    dsimp only [F]; split_ifs with hi
    · exact ContDiff.sum fun p _ ↦ ContDiff.sum fun q _ ↦
        ((contDiff_unnormRdm_hilbert L i.1 hi p q).sub contDiff_const).pow 2
    · exact contDiff_const
  have hcost_eq : lsmRefCostHilbert Dtilde = fun z ↦ (1 / (L : ℝ)) * ∑ i : Fin L, F i z := rfl
  rw [hcost_eq, fderiv_fderiv_const_mul_apply (1 / (L : ℝ)) (ContDiff.sum hF_smooth)]
  rw [fderiv_fderiv_sum_apply _ F hF_smooth]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ ?_)
  dsimp only [F]; split_ifs with hi
  · let G : Fin 2 × Fin 2 → EuclideanSpace ℝ (Fin (2 ^ L)) → ℝ := fun p z ↦
      ∑ q : Fin 2 × Fin 2,
        (unnormReducedDensityMatrix (fun s ↦ z (spinConfigEquiv L s)) i.1 hi p q -
          Dtilde i.1 hi p q) ^ 2
    have hG_smooth : ∀ p ∈ (Finset.univ : Finset (Fin 2 × Fin 2)), ContDiff ℝ ∞ (G p) :=
      fun p _ ↦ ContDiff.sum fun q _ ↦
        ((contDiff_unnormRdm_hilbert L i.1 hi p q).sub contDiff_const).pow 2
    rw [fderiv_fderiv_sum_apply _ G hG_smooth]
    refine Finset.sum_nonneg fun p _ ↦ ?_
    let Hpq : Fin 2 × Fin 2 → EuclideanSpace ℝ (Fin (2 ^ L)) → ℝ := fun q z ↦
      (unnormReducedDensityMatrix (fun s ↦ z (spinConfigEquiv L s)) i.1 hi p q -
        Dtilde i.1 hi p q) ^ 2
    have hHpq_smooth : ∀ q ∈ (Finset.univ : Finset (Fin 2 × Fin 2)), ContDiff ℝ ∞ (Hpq q) :=
      fun q _ ↦ ((contDiff_unnormRdm_hilbert L i.1 hi p q).sub contDiff_const).pow 2
    rw [fderiv_fderiv_sum_apply _ Hpq hHpq_smooth]
    refine Finset.sum_nonneg fun q _ ↦ ?_
    have hmatch : unnormReducedDensityMatrix (fun s ↦ y (spinConfigEquiv L s)) i.1 hi p q =
        Dtilde i.1 hi p q := by rw [hy i.1 hi]
    rw [fderiv_fderiv_sq_sub_eq_of_eq (contDiff_unnormRdm_hilbert L i.1 hi p q) hmatch vE]
    positivity
  · simp

/-- Unconditional positive definiteness of
`regHessianMatrix (lsmHilbertHessian Dtilde (lsmRefHilbert W x)) ε` for every `0 < ε` when
`stateNormSq (W x) ≠ 0` and `Dtilde` matches `reducedDensityMatrix (W x)`. -/
theorem posDef_regHessian_lsmHilbert_zero_residual {L m : ℕ}
    (W : EuclideanSpace ℝ (Fin m) → SpinConfig L → ℝ) {x : EuclideanSpace ℝ (Fin m)}
    (hx : stateNormSq (W x) ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    let Dtilde : (i : ℕ) → i + 1 < L → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
      fun i hi ↦ reducedDensityMatrix (W x) i hi
    (regHessianMatrix (lsmHilbertHessian Dtilde (lsmRefHilbert W x)) ε).PosDef := by
  intro Dtilde
  have hy : ∀ i (hi : i + 1 < L),
      unnormReducedDensityMatrix
        (fun s ↦ lsmRefHilbert W x (spinConfigEquiv L s)) i hi = Dtilde i hi :=
    fun i hi ↦ unnormRdm_lsmRefHilbert_eq hx i hi
  exact posDef_regHessianMatrix_of_lower_bound (isSymm_lsmHilbertHessian Dtilde _)
    (fun v ↦ by
      have h := (posSemidef_lsmHilbertHessian_of_eq Dtilde hy).dotProduct_mulVec_nonneg v
      change 0 ≤ v ⬝ᵥ (lsmHilbertHessian Dtilde (lsmRefHilbert W x) *ᵥ v) at h
      rwa [zero_mul])
    (by linarith)

/-- Pullback metric $G^I(x) = J_{\mathrm{Hilb}}(x)^{\mathsf{T}} J_{\mathrm{Hilb}}(x)$ on
normalized Hilbert space. -/
@[nolint defsWithUnderscore]
def lsmMetricIH1 {L m : ℕ} (W : EuclideanSpace ℝ (Fin m) → SpinConfig L → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) : Matrix (Fin m) (Fin m) ℝ :=
  pullbackMetricMatrix (coordJacobianMatrix (lsmRefHilbert W) x) 1

/-- Definitional unfolding of `lsmMetricIH1`. -/
theorem lsmMetricIH1_def {L m : ℕ} (W : EuclideanSpace ℝ (Fin m) → SpinConfig L → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    lsmMetricIH1 W x = pullbackMetricMatrix (coordJacobianMatrix (lsmRefHilbert W) x) 1 := by
  rw [lsmMetricIH1]

/-- Entrywise coordinate formula for `lsmMetricIH1`. -/
theorem lsmMetricIH1_apply {L m : ℕ} (W : EuclideanSpace ℝ (Fin m) → SpinConfig L → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (i j : Fin m) :
    lsmMetricIH1 W x i j = ∑ α : Fin (2 ^ L),
      coordJacobianMatrix (lsmRefHilbert W) x α i *
        coordJacobianMatrix (lsmRefHilbert W) x α j := by
  rw [lsmMetricIH1, pullbackMetricMatrix_one_right]
  simp only [Matrix.mul_apply, Matrix.transpose_apply]

/-- Symmetry of `lsmMetricIH1 W x`. -/
theorem isSymm_lsmMetricIH1 {L m : ℕ} (W : EuclideanSpace ℝ (Fin m) → SpinConfig L → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) : (lsmMetricIH1 W x).IsSymm :=
  isSymm_pullbackMetricMatrix _ Matrix.isSymm_one

/-- Positive semidefiniteness of `lsmMetricIH1 W x`. -/
theorem posSemidef_lsmMetricIH1 {L m : ℕ} (W : EuclideanSpace ℝ (Fin m) → SpinConfig L → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) : (lsmMetricIH1 W x).PosSemidef :=
  posSemidef_pullbackMetricMatrix _ Matrix.PosDef.one.posSemidef

/-- Positive definiteness of `lsmMetricIH1 W x` under injective Jacobian. -/
theorem posDef_lsmMetricIH1 {L m : ℕ} (W : EuclideanSpace ℝ (Fin m) → SpinConfig L → ℝ)
    {x : EuclideanSpace ℝ (Fin m)}
    (hJ : Function.Injective (coordJacobianMatrix (lsmRefHilbert W) x).mulVecLin) :
    (lsmMetricIH1 W x).PosDef := posDef_pullbackMetricMatrix Matrix.PosDef.one hJ

/-- Pushforward orthogonal projection identity for `lsmMetricIH1`. -/
theorem mulVec_neg_inv_lsmMetricIH1 {L m : ℕ} (W : EuclideanSpace ℝ (Fin m) → SpinConfig L → ℝ)
    {x : EuclideanSpace ℝ (Fin m)}
    (hJ : Function.Injective (coordJacobianMatrix (lsmRefHilbert W) x).mulVecLin)
    (g_Lbar : Fin (2 ^ L) → ℝ) :
    coordJacobianMatrix (lsmRefHilbert W) x *ᵥ
        (- (lsmMetricIH1 W x)⁻¹ *ᵥ ((coordJacobianMatrix (lsmRefHilbert W) x)ᵀ *ᵥ g_Lbar)) =
      - metricOrthProjMatrix (coordJacobianMatrix (lsmRefHilbert W) x) 1 *ᵥ
        ((1 : Matrix (Fin (2 ^ L)) (Fin (2 ^ L)) ℝ)⁻¹ *ᵥ g_Lbar) :=
  mulVec_neg_inv_pullbackMetricMatrix Matrix.PosDef.one hJ g_Lbar

/-- Pullback metric $G^H(x)$ from regularized Hessian on normalized Hilbert space. -/
@[nolint defsWithUnderscore]
def lsmMetricIH2 {L m : ℕ} (W : EuclideanSpace ℝ (Fin m) → SpinConfig L → ℝ)
    (Dtilde : (i : ℕ) → i + 1 < L → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)
    (ε : ℝ) (x : EuclideanSpace ℝ (Fin m)) : Matrix (Fin m) (Fin m) ℝ :=
  pullbackMetricMatrix (coordJacobianMatrix (lsmRefHilbert W) x)
    (regHessianMatrix (lsmHilbertHessian Dtilde (lsmRefHilbert W x)) ε)

/-- Definitional unfolding of `lsmMetricIH2`. -/
theorem lsmMetricIH2_def {L m : ℕ} (W : EuclideanSpace ℝ (Fin m) → SpinConfig L → ℝ)
    (Dtilde : (i : ℕ) → i + 1 < L → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)
    (ε : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    lsmMetricIH2 W Dtilde ε x = pullbackMetricMatrix (coordJacobianMatrix (lsmRefHilbert W) x)
      (regHessianMatrix (lsmHilbertHessian Dtilde (lsmRefHilbert W x)) ε) := by
  rw [lsmMetricIH2]

/-- Entrywise coordinate formula for `lsmMetricIH2`. -/
theorem lsmMetricIH2_apply {L m : ℕ} (W : EuclideanSpace ℝ (Fin m) → SpinConfig L → ℝ)
    (Dtilde : (i : ℕ) → i + 1 < L → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)
    (ε : ℝ) (x : EuclideanSpace ℝ (Fin m)) (i j : Fin m) :
    lsmMetricIH2 W Dtilde ε x i j = ∑ α : Fin (2 ^ L), ∑ β : Fin (2 ^ L),
      coordJacobianMatrix (lsmRefHilbert W) x α i *
        (lsmHilbertHessian Dtilde (lsmRefHilbert W x) α β + if α = β then ε else 0) *
        coordJacobianMatrix (lsmRefHilbert W) x β j := by
  simp only [lsmMetricIH2, pullbackMetricMatrix_apply, regHessianMatrix_apply]

/-- Symmetry of `lsmMetricIH2 W Dtilde ε x`. -/
theorem isSymm_lsmMetricIH2 {L m : ℕ} (W : EuclideanSpace ℝ (Fin m) → SpinConfig L → ℝ)
    (Dtilde : (i : ℕ) → i + 1 < L → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)
    (ε : ℝ) (x : EuclideanSpace ℝ (Fin m)) : (lsmMetricIH2 W Dtilde ε x).IsSymm :=
  isSymm_pullbackMetricMatrix _ (isSymm_regHessianMatrix (isSymm_lsmHilbertHessian Dtilde _) ε)

/-- Positive definiteness of `regHessianMatrix (lsmHilbertHessian Dtilde y) ε` under `-lamMin < ε`.
-/
theorem posDef_regHessian_lsmHilbert_of_lower_bound {L : ℕ}
    (Dtilde : (i : ℕ) → i + 1 < L → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)
    (y : EuclideanSpace ℝ (Fin (2 ^ L))) {lamMin ε : ℝ}
    (hlow : ∀ v : Fin (2 ^ L) → ℝ, lamMin * (v ⬝ᵥ v) ≤ v ⬝ᵥ (lsmHilbertHessian Dtilde y *ᵥ v))
    (hε : -lamMin < ε) : (regHessianMatrix (lsmHilbertHessian Dtilde y) ε).PosDef :=
  posDef_regHessianMatrix_of_lower_bound (isSymm_lsmHilbertHessian Dtilde y) hlow hε

/-- Positive definiteness of `regHessianMatrix (lsmHilbertHessian Dtilde y) (|lamMin| + c)` for
`0 < c`. -/
theorem posDef_regHessian_lsmHilbert_abs_add_pos {L : ℕ}
    (Dtilde : (i : ℕ) → i + 1 < L → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)
    (y : EuclideanSpace ℝ (Fin (2 ^ L))) {lamMin c : ℝ}
    (hlow : ∀ v : Fin (2 ^ L) → ℝ, lamMin * (v ⬝ᵥ v) ≤ v ⬝ᵥ (lsmHilbertHessian Dtilde y *ᵥ v))
    (hc : 0 < c) : (regHessianMatrix (lsmHilbertHessian Dtilde y) (|lamMin| + c)).PosDef :=
  posDef_regHessianMatrix_abs_add_pos (isSymm_lsmHilbertHessian Dtilde y) hlow hc

/-- Positive definiteness of `regHessianMatrix (lsmHilbertHessian Dtilde y) ε` from eigenvalues. -/
theorem posDef_regHessian_lsmHilbert_of_eigenvalues {L : ℕ}
    (Dtilde : (i : ℕ) → i + 1 < L → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)
    (y : EuclideanSpace ℝ (Fin (2 ^ L))) {ε : ℝ}
    (hε : ∀ α : Fin (2 ^ L), -(Matrix.IsHermitian.eigenvalues
      ((isSymm_lsmHilbertHessian Dtilde y : (lsmHilbertHessian Dtilde y).IsSymm) :
        (lsmHilbertHessian Dtilde y).IsHermitian) α) < ε) :
    (regHessianMatrix (lsmHilbertHessian Dtilde y) ε).PosDef :=
  posDef_regHessianMatrix_of_eigenvalues (isSymm_lsmHilbertHessian Dtilde y) hε

/-- Positive semidefiniteness of `lsmMetricIH2` from regularized Hessian positive
semidefiniteness. -/
theorem posSemidef_lsmMetricIH2 {L m : ℕ} (W : EuclideanSpace ℝ (Fin m) → SpinConfig L → ℝ)
    (Dtilde : (i : ℕ) → i + 1 < L → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)
    {ε : ℝ} {x : EuclideanSpace ℝ (Fin m)}
    (hG : (regHessianMatrix (lsmHilbertHessian Dtilde (lsmRefHilbert W x)) ε).PosSemidef) :
    (lsmMetricIH2 W Dtilde ε x).PosSemidef := posSemidef_pullbackMetricMatrix _ hG

/-- Positive definiteness of `lsmMetricIH2` under positive-definite Hessian and injective
Jacobian. -/
theorem posDef_lsmMetricIH2 {L m : ℕ} (W : EuclideanSpace ℝ (Fin m) → SpinConfig L → ℝ)
    (Dtilde : (i : ℕ) → i + 1 < L → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)
    {ε : ℝ} {x : EuclideanSpace ℝ (Fin m)}
    (hG : (regHessianMatrix (lsmHilbertHessian Dtilde (lsmRefHilbert W x)) ε).PosDef)
    (hJ : Function.Injective (coordJacobianMatrix (lsmRefHilbert W) x).mulVecLin) :
    (lsmMetricIH2 W Dtilde ε x).PosDef := posDef_pullbackMetricMatrix hG hJ

/-- Pushforward orthogonal projection identity for `lsmMetricIH2`. -/
theorem mulVec_neg_inv_lsmMetricIH2 {L m : ℕ} (W : EuclideanSpace ℝ (Fin m) → SpinConfig L → ℝ)
    (Dtilde : (i : ℕ) → i + 1 < L → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)
    {ε : ℝ} {x : EuclideanSpace ℝ (Fin m)}
    (hG : (regHessianMatrix (lsmHilbertHessian Dtilde (lsmRefHilbert W x)) ε).PosDef)
    (hJ : Function.Injective (coordJacobianMatrix (lsmRefHilbert W) x).mulVecLin)
    (g_Lbar : Fin (2 ^ L) → ℝ) :
    coordJacobianMatrix (lsmRefHilbert W) x *ᵥ
        (- (lsmMetricIH2 W Dtilde ε x)⁻¹ *ᵥ
          ((coordJacobianMatrix (lsmRefHilbert W) x)ᵀ *ᵥ g_Lbar)) =
      - metricOrthProjMatrix (coordJacobianMatrix (lsmRefHilbert W) x)
          (regHessianMatrix (lsmHilbertHessian Dtilde (lsmRefHilbert W x)) ε) *ᵥ
        ((regHessianMatrix (lsmHilbertHessian Dtilde (lsmRefHilbert W x)) ε)⁻¹ *ᵥ g_Lbar) :=
  mulVec_neg_inv_pullbackMetricMatrix hG hJ g_Lbar

/-! #### Reference Space 3: Unnormalized Amplitude Space (Eq. (23)) -/

/-- Reference map $f_W : \mathbb{R}^m \to \mathbb{R}^{2^L}$ mapping `x` to unnormalized amplitudes.
-/
@[nolint defsWithUnderscore, expose]
def lsmRefMPS {L m : ℕ} (W : EuclideanSpace ℝ (Fin m) → SpinConfig L → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin (2 ^ L)) :=
  (EuclideanSpace.equiv (Fin (2 ^ L)) ℝ).symm fun α ↦ W x ((spinConfigEquiv L).symm α)

/-- Elementary rational reference cost $\bar{L}_W(Y) = L(Y)$ on unnormalized amplitude space. -/
@[nolint defsWithUnderscore]
def lsmRefCostMPS {L : ℕ}
    (Dtilde : (i : ℕ) → i + 1 < L → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)
    (y : EuclideanSpace ℝ (Fin (2 ^ L))) : ℝ := lsmCost (fun s ↦ y (spinConfigEquiv L s)) Dtilde

/-- Factorization `lsmCost (W x) Dtilde = (lsmRefCostMPS Dtilde ∘ lsmRefMPS W) x`. -/
theorem lsmCost_eq_lsmRefCostMPS {L m : ℕ} (W : EuclideanSpace ℝ (Fin m) → SpinConfig L → ℝ)
    (Dtilde : (i : ℕ) → i + 1 < L → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    lsmCost (W x) Dtilde = (lsmRefCostMPS Dtilde ∘ lsmRefMPS W) x := by
  simp [lsmRefCostMPS, lsmRefMPS]

/-- Smoothness (`ContDiff ℝ ∞`) of `lsmRefMPS W` whenever `W` is smooth in the parameters. -/
theorem contDiff_lsmRefMPS {L m : ℕ} {W : EuclideanSpace ℝ (Fin m) → SpinConfig L → ℝ}
    (hW_smooth : ∀ s : SpinConfig L, ContDiff ℝ ∞ (fun z ↦ W z s)) : ContDiff ℝ ∞ (lsmRefMPS W) :=
  (EuclideanSpace.equiv (Fin (2 ^ L)) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun _ ↦ hW_smooth _)

/-- Pullback metric $G^W(x) = J_W(x)^{\mathsf{T}} J_W(x)$ on the unnormalized amplitude space. -/
@[nolint defsWithUnderscore]
def lsmMetricW {L m : ℕ} (W : EuclideanSpace ℝ (Fin m) → SpinConfig L → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) : Matrix (Fin m) (Fin m) ℝ :=
  pullbackMetricMatrix (coordJacobianMatrix (lsmRefMPS W) x) 1

/-- Definitional unfolding of `lsmMetricW`. -/
theorem lsmMetricW_def {L m : ℕ} (W : EuclideanSpace ℝ (Fin m) → SpinConfig L → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    lsmMetricW W x = pullbackMetricMatrix (coordJacobianMatrix (lsmRefMPS W) x) 1 := by
  rw [lsmMetricW]

/-- Entrywise coordinate formula for `lsmMetricW`. -/
theorem lsmMetricW_apply {L m : ℕ} (W : EuclideanSpace ℝ (Fin m) → SpinConfig L → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (i j : Fin m) :
    lsmMetricW W x i j = ∑ α : Fin (2 ^ L),
      coordJacobianMatrix (lsmRefMPS W) x α i * coordJacobianMatrix (lsmRefMPS W) x α j := by
  rw [lsmMetricW, pullbackMetricMatrix_one_right]
  simp only [Matrix.mul_apply, Matrix.transpose_apply]

/-- Symmetry of `lsmMetricW W x`. -/
theorem isSymm_lsmMetricW {L m : ℕ} (W : EuclideanSpace ℝ (Fin m) → SpinConfig L → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) : (lsmMetricW W x).IsSymm :=
  isSymm_pullbackMetricMatrix _ Matrix.isSymm_one

/-- Positive semidefiniteness of `lsmMetricW W x`. -/
theorem posSemidef_lsmMetricW {L m : ℕ} (W : EuclideanSpace ℝ (Fin m) → SpinConfig L → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) : (lsmMetricW W x).PosSemidef :=
  posSemidef_pullbackMetricMatrix _ Matrix.PosDef.one.posSemidef

/-- Positive definiteness of `lsmMetricW W x` under injective Jacobian. -/
theorem posDef_lsmMetricW {L m : ℕ} (W : EuclideanSpace ℝ (Fin m) → SpinConfig L → ℝ)
    {x : EuclideanSpace ℝ (Fin m)}
    (hJ : Function.Injective (coordJacobianMatrix (lsmRefMPS W) x).mulVecLin) :
    (lsmMetricW W x).PosDef := posDef_pullbackMetricMatrix Matrix.PosDef.one hJ

/-- Pushforward orthogonal projection identity for `lsmMetricW`. -/
theorem mulVec_neg_inv_lsmMetricW {L m : ℕ} (W : EuclideanSpace ℝ (Fin m) → SpinConfig L → ℝ)
    {x : EuclideanSpace ℝ (Fin m)}
    (hJ : Function.Injective (coordJacobianMatrix (lsmRefMPS W) x).mulVecLin)
    (g_Lbar : Fin (2 ^ L) → ℝ) :
    coordJacobianMatrix (lsmRefMPS W) x *ᵥ
        (- (lsmMetricW W x)⁻¹ *ᵥ ((coordJacobianMatrix (lsmRefMPS W) x)ᵀ *ᵥ g_Lbar)) =
      - metricOrthProjMatrix (coordJacobianMatrix (lsmRefMPS W) x) 1 *ᵥ
        ((1 : Matrix (Fin (2 ^ L)) (Fin (2 ^ L)) ℝ)⁻¹ *ᵥ g_Lbar) :=
  mulVec_neg_inv_pullbackMetricMatrix Matrix.PosDef.one hJ g_Lbar


end LeastSquaresAndPullbackMetrics
end Papers.arxiv_2210_02764
end
end

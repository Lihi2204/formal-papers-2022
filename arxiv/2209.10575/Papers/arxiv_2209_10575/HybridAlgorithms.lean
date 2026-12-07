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

public import PaperLib.Analysis.Variational.MoreauDecomposition
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Papers.arxiv_2209_10575.KktInvertibility
public import Papers.arxiv_2209_10575.LikelihoodDerivatives
public import Papers.arxiv_2209_10575.Model
public import Papers.arxiv_2209_10575.WeakConvexity

import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Hadamard
import Papers.arxiv_2209_10575.SolutionJacobianBounds
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Variable-Metric Gauss-Newton Hessian and Hybrid MSR3 / MSR3-fast Algorithms

Formalization under standard Lean axioms of Section 7 (`\label{sec:hybrid alg}`, L2151–2318) of
Aravkin, Burke, Sholokhov, and Zheng (`arXiv:2209.10575v2`):

- **Gauss-Newton metric**: `lmeGaussNewtonHessian`, exact Hadamard difference
  `hessLmeDiagNegLogLik_eq_lmeGaussNewtonHessian_sub`, `posSemidef_lmeGaussNewtonHessian`,
  `posSemidef_lmeHessNegDefTerm`, and all-`η > 0` KKT invertibility
  (`posDef_lmeGaussNewtonHessian_add_eta`, `isUnit_jacobianKktSystemMap_lmeGaussNewton_iff`,
  `inv_jacobianKktSystemMap_lmeGaussNewton_eq`).
- **Interior-point & MSR3**: `fractionToBoundaryStep`, `centralPathProxNeighborhood`,
  `augmentedReg`, `Msr3State`, `msr3Init`, `msr3InnerStep`, `msr3Run`, `msr3FastStep`,
  `msr3FastRun`, and strict positivity invariants `0 < γ⁺`.
- **Counterexample & witness**: Disproof of the L2262/L2298 unnegated Newton step (`kktNewtonDir`
  vs `kktNewtonDirUnnegated`) in `not_kktResidual_norm_decreases_unnegated_newtonDir`, plus
  nontrivial `m = p = q = 2` witness `exists_gaussNewton_and_msr3_witness`. Documented source
  errata also cover `[dv, dβ, dγ]` ordering (L2199, L2262, L2298), `α` stepsize reuse and
  non-separable `δ_{ℝ₊^q}` prox (L2275, L2307–2308), duplicate `\label{alg:MSR3}` (L494 vs
  L2280), and missing `-v_i / dv_i` dual positivity guard (L2263, L2300).
-/

public section

namespace Papers.arxiv_2209_10575

open Filter Matrix Set
open scoped ComplexOrder Matrix.Norms.L2Operator

local notation:1024 "Euc " n:1024 => EuclideanSpace ℝ (Fin n)

/-! ### Variable-Metric Gauss-Newton Hessian Approximation -/

section GaussNewtonHessian

variable {m p q : ℕ} (n : Fin m → ℕ)
  (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
  (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)

/-- Positive semidefinite Gauss-Newton Hessian approximation
$\sum_{i=1}^m S_i^T [X_i^T;\; -Z_i^T]^T \Omega_i(\gamma)^{-1} [X_i\;\; -Z_i] S_i$
from Section 7 (L2205–2213) of `arXiv:2209.10575v2`. -/
noncomputable def lmeGaussNewtonHessian (β : Euc p) (γ : Euc q) :
    Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ :=
  ∑ i : Fin m,
    (Matrix.fromCols (X i) (-Z i) * lmeHessScale (X i) (Z i) (Y i) (Λ i) β γ)ᵀ *
      (omegaDiag (Z i) (Λ i) γ)⁻¹ *
      (Matrix.fromCols (X i) (-Z i) * lmeHessScale (X i) (Z i) (Y i) (Λ i) β γ)

/-- Definitional unfolding of `lmeGaussNewtonHessian`. -/
theorem lmeGaussNewtonHessian_def (β : Euc p) (γ : Euc q) :
    lmeGaussNewtonHessian n X Z Y Λ β γ = ∑ i : Fin m,
      (Matrix.fromCols (X i) (-Z i) * lmeHessScale (X i) (Z i) (Y i) (Λ i) β γ)ᵀ *
        (omegaDiag (Z i) (Λ i) γ)⁻¹ *
        (Matrix.fromCols (X i) (-Z i) * lmeHessScale (X i) (Z i) (Y i) (Λ i) β γ) := by rfl

/-- Exact relation between `hessLmeDiagNegLogLik` and `lmeGaussNewtonHessian`: dropping the
bottom-right Hadamard block $\sum_{i=1}^m \frac{1}{2} (Z_i^T \Omega_i(\gamma)^{-1} Z_i)^{\circ 2}$
yields the Gauss-Newton approximation. -/
theorem hessLmeDiagNegLogLik_eq_lmeGaussNewtonHessian_sub (β : Euc p) (γ : Euc q)
    (hΛ : ∀ i, (Λ i).IsSymm) :
    hessLmeDiagNegLogLik n X Z Y Λ β γ =
      lmeGaussNewtonHessian n X Z Y Λ β γ -
        Matrix.fromBlocks (0 : Matrix (Fin p) (Fin p) ℝ) 0 0
          (∑ i : Fin m, (1 / 2 : ℝ) • Matrix.hadamard
            ((Z i)ᵀ * (omegaDiag (Z i) (Λ i) γ)⁻¹ * Z i)
            ((Z i)ᵀ * (omegaDiag (Z i) (Λ i) γ)⁻¹ * Z i)) := by
  rw [hessLmeDiagNegLogLik_eq_sum_gram n X Z Y Λ β γ hΛ, Finset.sum_sub_distrib,
    lmeGaussNewtonHessian_def]
  congr 1; ext (_ | _) (_ | _) <;> simp [Matrix.sum_apply]

private lemma posSemidef_sum_matrix {ι α : Type*} (s : Finset ι) (M : ι → Matrix α α ℝ)
    (hM : ∀ i ∈ s, (M i).PosSemidef) : (∑ i ∈ s, M i).PosSemidef := by
  classical
  exact Finset.sum_induction M (fun A ↦ A.PosSemidef) (fun _ _ ha hb ↦ ha.add hb)
    (by simpa using Matrix.PosSemidef.zero) hM

private lemma posSemidef_fromBlocks_zero_br {D : Matrix (Fin q) (Fin q) ℝ} (hD : D.PosSemidef) :
    (Matrix.fromBlocks (0 : Matrix (Fin p) (Fin p) ℝ) 0 0 D).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.fromBlocks_transpose,
      hD.isHermitian.isSymm.eq]; simp only [Matrix.transpose_zero]
  · have hdot : dotProduct v (Matrix.fromBlocks (0 : Matrix (Fin p) (Fin p) ℝ) 0 0 D *ᵥ v) =
        dotProduct (v ∘ Sum.inr) (D *ᵥ (v ∘ Sum.inr)) := by
      simp [dotProduct, Matrix.fromBlocks_mulVec, Fintype.sum_sum_type]
    rw [star_trivial, hdot]; simpa [star_trivial] using hD.dotProduct_mulVec_nonneg (v ∘ Sum.inr)

/-- Positive semidefiniteness of `lmeGaussNewtonHessian` everywhere on `lmePosDefDomain n Z Λ`. -/
theorem posSemidef_lmeGaussNewtonHessian {β : Euc p} {γ : Euc q}
    (hw : (β, γ) ∈ lmePosDefDomain n Z Λ) :
    (lmeGaussNewtonHessian n X Z Y Λ β γ).PosSemidef := by
  rw [lmeGaussNewtonHessian_def]
  refine posSemidef_sum_matrix Finset.univ _ fun i _ ↦ ?_
  have hΩinv := ((mem_lmePosDefDomain_iff n Z Λ _).mp hw i).inv.posSemidef
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using
    hΩinv.conjTranspose_mul_mul_same
      (Matrix.fromCols (X i) (-Z i) * lmeHessScale (X i) (Z i) (Y i) (Λ i) β γ)

/-- Positive semidefiniteness of `lmeGaussNewtonHessian` on `nonnegCone p q` when each `Λ i` is
positive definite. -/
theorem posSemidef_lmeGaussNewtonHessian_of_nonnegCone (hΛ : ∀ i, (Λ i).PosDef)
    {β : Euc p} {γ : Euc q} (hγ : (β, γ) ∈ nonnegCone p q) :
    (lmeGaussNewtonHessian n X Z Y Λ β γ).PosSemidef :=
  posSemidef_lmeGaussNewtonHessian n X Z Y Λ (nonnegCone_subset_lmePosDefDomain n Z Λ hΛ hγ)

/-- Positive semidefiniteness of the dropped Hadamard term (via `Matrix.PosSemidef.hadamard`) and
hence of `lmeGaussNewtonHessian - hessLmeDiagNegLogLik` on `lmePosDefDomain n Z Λ`. -/
theorem posSemidef_lmeHessNegDefTerm {β : Euc p} {γ : Euc q}
    (hw : (β, γ) ∈ lmePosDefDomain n Z Λ) :
    (Matrix.fromBlocks (0 : Matrix (Fin p) (Fin p) ℝ) 0 0
        (∑ i : Fin m, (1 / 2 : ℝ) • Matrix.hadamard
          ((Z i)ᵀ * (omegaDiag (Z i) (Λ i) γ)⁻¹ * Z i)
          ((Z i)ᵀ * (omegaDiag (Z i) (Λ i) γ)⁻¹ * Z i))).PosSemidef ∧
      (lmeGaussNewtonHessian n X Z Y Λ β γ -
        hessLmeDiagNegLogLik n X Z Y Λ β γ).PosSemidef := by
  have hterm : (Matrix.fromBlocks (0 : Matrix (Fin p) (Fin p) ℝ) 0 0
      (∑ i : Fin m, (1 / 2 : ℝ) • Matrix.hadamard
        ((Z i)ᵀ * (omegaDiag (Z i) (Λ i) γ)⁻¹ * Z i)
        ((Z i)ᵀ * (omegaDiag (Z i) (Λ i) γ)⁻¹ * Z i))).PosSemidef := by
    refine posSemidef_fromBlocks_zero_br (posSemidef_sum_matrix Finset.univ _ fun i _ ↦ ?_)
    have hΩinv := ((mem_lmePosDefDomain_iff n Z Λ _).mp hw i).inv.posSemidef
    have hW : ((Z i)ᵀ * (omegaDiag (Z i) (Λ i) γ)⁻¹ * Z i).PosSemidef := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using
        hΩinv.conjTranspose_mul_mul_same (Z i)
    exact (hW.hadamard hW).smul (by norm_num)
  have hsub := hessLmeDiagNegLogLik_eq_lmeGaussNewtonHessian_sub n X Z Y Λ β γ
    (isSymm_lambda_of_mem_lmePosDefDomain n Z Λ hw)
  exact ⟨hterm, by rwa [hsub, sub_sub_cancel]⟩

/-- All-`η > 0` positive definiteness of `lmeGaussNewtonHessian n X Z Y Λ β γ + η • 1` on
`lmePosDefDomain n Z Λ`, without any `weakConvexityBarEta < η` threshold. -/
theorem posDef_lmeGaussNewtonHessian_add_eta {β : Euc p} {γ : Euc q}
    (hw : (β, γ) ∈ lmePosDefDomain n Z Λ) {η : ℝ} (hη : 0 < η) :
    (lmeGaussNewtonHessian n X Z Y Λ β γ + η • 1).PosDef :=
  Matrix.PosDef.posSemidef_add (posSemidef_lmeGaussNewtonHessian n X Z Y Λ hw)
    (Matrix.PosDef.one.smul hη)

/-- Invertibility of the Gauss-Newton KKT Jacobian for every `η > 0` holds if and only if
`StrictComplementarySlackness γ v` holds. -/
theorem isUnit_jacobianKktSystemMap_lmeGaussNewton_iff {β : Euc p} {γ v : Euc q}
    (hw : (β, γ) ∈ lmePosDefDomain n Z Λ) (hγ : ∀ i, 0 ≤ γ i) (hv : ∀ i, 0 ≤ v i)
    {η : ℝ} (hη : 0 < η) :
    IsUnit (jacobianKktSystemMap (lmeGaussNewtonHessian n X Z Y Λ β γ + η • 1) γ v) ↔
      StrictComplementarySlackness γ v :=
  isUnit_jacobianKktSystemMap_iff (posDef_lmeGaussNewtonHessian_add_eta n X Z Y Λ hw hη) hγ hv

/-- Explicit Schur-complement block inverse of the Gauss-Newton KKT Jacobian for every `η > 0`
under `StrictComplementarySlackness γ v`. -/
theorem inv_jacobianKktSystemMap_lmeGaussNewton_eq {β : Euc p} {γ v : Euc q}
    (hw : (β, γ) ∈ lmePosDefDomain n Z Λ) (hγ : ∀ i, 0 ≤ γ i) (hv : ∀ i, 0 ≤ v i)
    {η : ℝ} (hη : 0 < η) (hscs : StrictComplementarySlackness γ v) :
    (jacobianKktSystemMap (lmeGaussNewtonHessian n X Z Y Λ β γ + η • 1) γ v)⁻¹ =
      kktSystemInverseMatrix (lmeGaussNewtonHessian n X Z Y Λ β γ + η • 1) γ v :=
  inv_jacobianKktSystemMap_eq (posDef_lmeGaussNewtonHessian_add_eta n X Z Y Λ hw hη) hγ hv hscs

end GaussNewtonHessian

/-! ### Fraction-to-Boundary Rule, Central Path Neighborhood, and MSR3 Algorithms -/

section HybridInteriorPoint

/-- Fraction-to-boundary primal step size
$\tau \min\left(1, \{-\gamma_i / d\gamma_i : d\gamma_i < 0\}\right)$ from L2263 and L2300 of
`arXiv:2209.10575v2`. -/
noncomputable def fractionToBoundaryStep {q : ℕ} (τ : ℝ) (γ dγ : Euc q) : ℝ := by
  classical
  exact τ * Finset.univ.fold min (1 : ℝ) fun i ↦ if dγ i < 0 then -(γ i / dγ i) else 1

/-- Definitional unfolding of `fractionToBoundaryStep`. -/
theorem fractionToBoundaryStep_def {q : ℕ} (τ : ℝ) (γ dγ : Euc q) :
    fractionToBoundaryStep τ γ dγ =
      τ * Finset.univ.fold min (1 : ℝ) fun i ↦
        @ite ℝ (dγ i < 0) (Classical.propDecidable _) (-(γ i / dγ i)) 1 := by rfl

/-- Strict positivity of `fractionToBoundaryStep τ γ dγ` whenever `0 < τ` and `∀ i, 0 < γ i`. -/
theorem fractionToBoundaryStep_pos {q : ℕ} {τ : ℝ} (hτ : 0 < τ) {γ : Euc q}
    (hγ : ∀ i, 0 < γ i) (dγ : Euc q) : 0 < fractionToBoundaryStep τ γ dγ := by
  classical rw [fractionToBoundaryStep]
  refine mul_pos hτ ((Finset.fold_op_rel_iff_and (r := (· < ·)) (fun {_ _ _} ↦ lt_min_iff)).mpr
    ⟨one_pos, fun i _ ↦ ?_⟩)
  split_ifs with hd
  · exact neg_pos.mpr (div_neg_of_pos_of_neg (hγ i) hd)
  · exact one_pos

/-- Upper bound `fractionToBoundaryStep τ γ dγ ≤ τ` whenever `0 ≤ τ`, `τ ≤ 1`, and
`∀ i, 0 < γ i`. -/
theorem fractionToBoundaryStep_le {q : ℕ} {τ : ℝ} (hτ₀ : 0 ≤ τ) (_ : τ ≤ 1) {γ : Euc q}
    (_ : ∀ i, 0 < γ i) (dγ : Euc q) : fractionToBoundaryStep τ γ dγ ≤ τ := by
  classical rw [fractionToBoundaryStep]
  have h0 : Finset.univ.fold min (1 : ℝ)
      (fun i ↦ if dγ i < 0 then -(γ i / dγ i) else 1) ≤ _ := le_rfl
  have hle := ((Finset.fold_op_rel_iff_and (r := (· ≤ ·)) (fun {_ _ _} ↦ le_min_iff)).mp h0).1
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hle hτ₀

private theorem fractionToBoundaryStep_le_neg {q : ℕ} {τ : ℝ} (hτ₀ : 0 ≤ τ) (γ dγ : Euc q)
    {i : Fin q} (hd : dγ i < 0) :
    fractionToBoundaryStep τ γ dγ ≤ τ * -(γ i / dγ i) := by
  classical rw [fractionToBoundaryStep]
  have h0 : Finset.univ.fold min (1 : ℝ)
      (fun j ↦ if dγ j < 0 then -(γ j / dγ j) else 1) ≤ _ := le_rfl
  have hfold := ((Finset.fold_op_rel_iff_and (r := (· ≤ ·)) (fun {_ _ _} ↦ le_min_iff)).mp h0).2
    i (Finset.mem_univ i)
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hd h] at hfold
  exact mul_le_mul_of_nonneg_left hfold hτ₀

/-- Strictly positive step invariant: for `0 < τ < 1` and `∀ i, 0 < γ i`, the updated variance
vector `γ + fractionToBoundaryStep τ γ dγ • dγ` remains entrywise strictly positive. -/
theorem add_fractionToBoundaryStep_pos {q : ℕ} {τ : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ < 1) {γ : Euc q}
    (hγ : ∀ i, 0 < γ i) (dγ : Euc q) :
    ∀ i, 0 < γ i + fractionToBoundaryStep τ γ dγ * dγ i := fun i ↦ by
  set α := fractionToBoundaryStep τ γ dγ
  have hα_pos : 0 < α := fractionToBoundaryStep_pos hτ₀ hγ dγ
  by_cases hd : dγ i < 0
  · have hratio_pos : 0 < -(γ i / dγ i) := neg_pos.mpr (div_neg_of_pos_of_neg (hγ i) hd)
    have hα_lt : α < -(γ i / dγ i) := (fractionToBoundaryStep_le_neg hτ₀.le γ dγ hd).trans_lt
      (by simpa only [one_mul] using mul_lt_mul_of_pos_right hτ₁ hratio_pos)
    have hmul : α * (-dγ i) < (-(γ i / dγ i)) * (-dγ i) :=
      mul_lt_mul_of_pos_right hα_lt (neg_pos.mpr hd)
    have hid : (-(γ i / dγ i)) * (-dγ i) = γ i := by field_simp [hd.ne]
    rw [hid] at hmul; linarith
  · exact add_pos_of_pos_of_nonneg (hγ i) (mul_nonneg hα_pos.le (not_lt.mp hd))

/-- Central-path proximity neighborhood condition
$\|\gamma \odot v - q^{-1} (\gamma^T v)\mathbf{1}\|_2 \le \frac{1}{2} q^{-1} (v^T \gamma)$
from L2265 and L2302 of `arXiv:2209.10575v2`. -/
noncomputable def centralPathProxNeighborhood {q : ℕ} (γ v : Euc q) : Prop :=
  let mean := (∑ i : Fin q, v i * γ i) / (q : ℝ)
  ‖WithLp.toLp 2 fun i : Fin q ↦ γ i * v i - mean‖ ≤ (1 / 2 : ℝ) * mean

/-- Definitional unfolding of `centralPathProxNeighborhood`. -/
theorem centralPathProxNeighborhood_def {q : ℕ} (γ v : Euc q) :
    centralPathProxNeighborhood γ v ↔
      let mean := (∑ i : Fin q, v i * γ i) / (q : ℝ)
      ‖WithLp.toLp 2 fun i : Fin q ↦ γ i * v i - mean‖ ≤ (1 / 2 : ℝ) * mean := Iff.rfl

/-- Logical characterization of `centralPathProxNeighborhood`. -/
@[simp, grind =]
theorem centralPathProxNeighborhood_iff {q : ℕ} {γ v : Euc q} :
    centralPathProxNeighborhood γ v ↔
      let mean := (∑ i : Fin q, v i * γ i) / (q : ℝ)
      ‖WithLp.toLp 2 fun i : Fin q ↦ γ i * v i - mean‖ ≤ (1 / 2 : ℝ) * mean := Iff.rfl

/-- Every exact central-path pair satisfying `∀ i, v i * γ i = μ` with `0 ≤ μ` lies in
`centralPathProxNeighborhood`. -/
theorem centralPathProxNeighborhood_of_mul_eq {q : ℕ} {γ v : Euc q} {μ : ℝ} (hμ : 0 ≤ μ)
    (hcompl : ∀ i : Fin q, v i * γ i = μ) : centralPathProxNeighborhood γ v := by
  rw [centralPathProxNeighborhood_iff]; dsimp only
  rcases eq_or_ne q 0 with rfl | hq
  · have h0 : ∀ x : Euc 0, x = 0 := fun x ↦ by ext i; exact Fin.elim0 i
    rw [h0 (WithLp.toLp 2 _), norm_zero]; simp
  · have hmean : (∑ i : Fin q, v i * γ i) / (q : ℝ) = μ := by
      simp_rw [hcompl, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [Nat.cast_ne_zero.mpr hq]
    have hvec : (WithLp.toLp 2 fun i : Fin q ↦ γ i * v i - μ) = 0 := by
      ext i; simp [mul_comm (γ i) (v i), hcompl i]
    rw [hmean, hvec, norm_zero]; positivity

/-- State record for `alg:MSR3` and `alg:MSR3-fast` holding primal iterates `(β, γ)`, proximal
anchor iterates `(βTilde, γTilde)`, dual multiplier `v`, barrier `μ`, iteration counters, and
progress flag. -/
@[ext]
structure Msr3State (p q : ℕ) where
  /-- Current inner primal fixed-effects iterate $\beta^+$. -/
  β : Euc p
  /-- Current outer proximal fixed-effects anchor $\tilde\beta^+$. -/
  βTilde : Euc p
  /-- Current inner primal variance iterate $\gamma^+$. -/
  γ : Euc q
  /-- Current outer proximal variance anchor $\tilde\gamma^+$. -/
  γTilde : Euc q
  /-- Current dual KKT multiplier $v^+$. -/
  v : Euc q
  /-- Current homotopy barrier parameter $\mu$. -/
  μ : ℝ
  /-- Inner interior-point iteration counter. -/
  innerIter : ℕ
  /-- Outer proximal-gradient iteration counter. -/
  outerIter : ℕ
  /-- Stopping progress indicator. -/
  progress : Bool

/-- Augmented regularizer $\tilde R(\beta, \gamma) = R(\beta, \gamma) +
\delta_{\mathbb{R}^p \times \mathbb{R}_+^q}(\beta, \gamma)$ on `WithLp 2 (Euc p × Euc q)`. -/
noncomputable def augmentedReg {p q : ℕ} (R : Euc p × Euc q → EReal)
    (w : WithLp 2 (Euc p × Euc q)) : EReal :=
  R w.ofLp + VariationalAnalysis.charIndicator (nonnegCone p q) w.ofLp

/-- Definitional unfolding of `augmentedReg`. -/
theorem augmentedReg_def {p q : ℕ} (R : Euc p × Euc q → EReal) (w : WithLp 2 (Euc p × Euc q)) :
    augmentedReg R w = R w.ofLp + VariationalAnalysis.charIndicator (nonnegCone p q) w.ofLp := by
  rfl

/-- Properness of `augmentedReg R` when `R` avoids `⊥` and is finite at some point of
`nonnegCone p q`. -/
theorem augmentedReg_isProper {p q : ℕ} {R : Euc p × Euc q → EReal}
    (hR_bot : ∀ w, R w ≠ ⊥) (hR_int : ∃ w₀ ∈ nonnegCone p q, R w₀ ≠ ⊤) :
    TauCeti.IsProper (augmentedReg R) := by
  refine TauCeti.isProper_iff.mpr ⟨fun w ↦ EReal.add_ne_bot_iff.mpr
    ⟨hR_bot w.ofLp, VariationalAnalysis.charIndicator_ne_bot _ _⟩, ?_⟩
  obtain ⟨w₀, hw₀_cone, hw₀_top⟩ := hR_int
  exact ⟨WithLp.toLp 2 w₀, by
    rwa [augmentedReg_def, WithLp.ofLp_toLp, VariationalAnalysis.charIndicator_of_mem hw₀_cone,
      add_zero]⟩

/-- Initial state for `alg:MSR3` and `alg:MSR3-fast` (L2252–2253 and L2289–2293). -/
noncomputable def msr3Init {p q : ℕ} (β₀ : Euc p) (γ₀ : Euc q) : Msr3State p q :=
  let v₀ : Euc q := WithLp.toLp 2 fun _ : Fin q ↦ (1 : ℝ)
  { β := β₀, βTilde := β₀, γ := γ₀, γTilde := γ₀, v := v₀,
    μ := (∑ i : Fin q, v₀ i * γ₀ i) / (10 * (q : ℝ)),
    innerIter := 0, outerIter := 0, progress := true }

section Msr3Algorithms

variable {m p q : ℕ} (n : Fin m → ℕ)
  (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
  (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)

/-- Literal (unnegated) Newton direction from L2262 and L2298 of `arXiv:2209.10575v2`,
$(\nabla G_{\eta,\mu})^{-1} G_{\eta,\mu}$ using the Gauss-Newton Jacobian. -/
noncomputable def kktNewtonDirUnnegated (η μ : ℝ) (z : Euc p × Euc q × Euc q)
    (w : Euc p × Euc q) : Euc p × Euc q × Euc q :=
  let H := lmeGaussNewtonHessian n X Z Y Λ z.1 z.2.1 + η • 1
  let J := jacobianKktSystemMap H z.2.1 z.2.2
  let G := kktSystemMap (gradBetaLmeNegLogLik n X Z Y Λ) (gradGammaLmeNegLogLik n X Z Y Λ)
    η μ z w
  (kktTripleEquiv p q).symm (WithLp.toLp 2 (J⁻¹ *ᵥ (kktTripleEquiv p q G).ofLp))

/-- Definitional unfolding of `kktNewtonDirUnnegated`. -/
theorem kktNewtonDirUnnegated_def (η μ : ℝ) (z : Euc p × Euc q × Euc q) (w : Euc p × Euc q) :
    kktNewtonDirUnnegated n X Z Y Λ η μ z w =
      (kktTripleEquiv p q).symm (WithLp.toLp 2
        ((jacobianKktSystemMap (lmeGaussNewtonHessian n X Z Y Λ z.1 z.2.1 + η • 1)
          z.2.1 z.2.2)⁻¹ *ᵥ
          (kktTripleEquiv p q (kktSystemMap (gradBetaLmeNegLogLik n X Z Y Λ)
            (gradGammaLmeNegLogLik n X Z Y Λ) η μ z w)).ofLp)) := by rfl

/-- Repaired Gauss-Newton primal-dual Newton direction
$-(\nabla G_{\eta,\mu})^{-1} G_{\eta,\mu}$ solving $G_{\eta,\mu} + \nabla G_{\eta,\mu}\, dz = 0$
(L2197–2199). -/
noncomputable def kktNewtonDir (η μ : ℝ) (z : Euc p × Euc q × Euc q) (w : Euc p × Euc q) :
    Euc p × Euc q × Euc q := -kktNewtonDirUnnegated n X Z Y Λ η μ z w

/-- Definitional unfolding of `kktNewtonDir`. -/
theorem kktNewtonDir_def (η μ : ℝ) (z : Euc p × Euc q × Euc q) (w : Euc p × Euc q) :
    kktNewtonDir n X Z Y Λ η μ z w = -kktNewtonDirUnnegated n X Z Y Λ η μ z w := by rfl

/-- When the Gauss-Newton KKT Jacobian `J` is invertible, `kktNewtonDir` satisfies the linear
Newton equation `J *ᵥ d = -G`. -/
theorem jacobianKktSystemMap_mulVec_kktNewtonDir (η μ : ℝ) (z : Euc p × Euc q × Euc q)
    (w : Euc p × Euc q) (hJ : IsUnit (jacobianKktSystemMap
      (lmeGaussNewtonHessian n X Z Y Λ z.1 z.2.1 + η • 1) z.2.1 z.2.2)) :
    let J := jacobianKktSystemMap
      (lmeGaussNewtonHessian n X Z Y Λ z.1 z.2.1 + η • 1) z.2.1 z.2.2
    let G := kktSystemMap (gradBetaLmeNegLogLik n X Z Y Λ)
      (gradGammaLmeNegLogLik n X Z Y Λ) η μ z w
    J *ᵥ (kktTripleEquiv p q (kktNewtonDir n X Z Y Λ η μ z w)).ofLp =
      -(kktTripleEquiv p q G).ofLp := by
  intro J G
  have heq : (kktTripleEquiv p q (kktNewtonDir n X Z Y Λ η μ z w)).ofLp =
      -(J⁻¹ *ᵥ (kktTripleEquiv p q G).ofLp) := by
    rw [kktNewtonDir_def, map_neg, kktNewtonDirUnnegated_def,
      ContinuousLinearEquiv.apply_symm_apply]; rfl
  rw [heq, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv J ((Matrix.isUnit_iff_isUnit_det J).mp hJ), Matrix.one_mulVec]

/-- One interior-point Newton step of `alg:MSR3` (L2258–2272) using the Gauss-Newton variable
metric and fraction-to-boundary step size. -/
noncomputable def msr3InnerStep (η τ : ℝ) (s : Msr3State p q) : Msr3State p q := by
  classical exact
    let d := kktNewtonDir n X Z Y Λ η s.μ (s.β, s.γ, s.v) (s.βTilde, s.γTilde)
    let α := fractionToBoundaryStep τ s.γ d.2.1
    let β' := s.β + α • d.1; let γ' := s.γ + α • d.2.1; let v' := s.v + α • d.2.2
    let μ' := if centralPathProxNeighborhood γ' v' then
      (∑ i : Fin q, v' i * γ' i) / (10 * (q : ℝ)) else s.μ
    { s with β := β', γ := γ', v := v', μ := μ', innerIter := s.innerIter + 1 }

/-- Definitional unfolding of `msr3InnerStep`. -/
theorem msr3InnerStep_def (η τ : ℝ) (s : Msr3State p q) :
    msr3InnerStep n X Z Y Λ η τ s =
      let d := kktNewtonDir n X Z Y Λ η s.μ (s.β, s.γ, s.v) (s.βTilde, s.γTilde)
      let α := fractionToBoundaryStep τ s.γ d.2.1
      let β' := s.β + α • d.1; let γ' := s.γ + α • d.2.1; let v' := s.v + α • d.2.2
      let μ' := @ite ℝ (centralPathProxNeighborhood γ' v') (Classical.propDecidable _)
        ((∑ i : Fin q, v' i * γ' i) / (10 * (q : ℝ))) s.μ
      { s with β := β', γ := γ', v := v', μ := μ', innerIter := s.innerIter + 1 } := by rfl

/-- Each inner step of `alg:MSR3` preserves entrywise strict positivity of `γ` whenever
`0 < τ < 1`. -/
theorem msr3InnerStep_gamma_pos (η : ℝ) {τ : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ < 1) {s : Msr3State p q}
    (hγ : ∀ i, 0 < s.γ i) : ∀ i, 0 < (msr3InnerStep n X Z Y Λ η τ s).γ i := fun i ↦ by
  rw [msr3InnerStep_def]; exact add_fractionToBoundaryStep_pos hτ₀ hτ₁ hγ _ i

private noncomputable def msr3InnerLoopAux (η τ tol : ℝ) (maxIter : ℕ) :
    ℕ → Euc p → Euc q → Msr3State p q → Msr3State p q
  | 0, _, _, s => s
  | k + 1, βPrev, γPrev, s => by
    classical
    let res := kktSystemMap (gradBetaLmeNegLogLik n X Z Y Λ)
      (gradGammaLmeNegLogLik n X Z Y Λ) η s.μ (s.β, s.γ, s.v) (s.βTilde, s.γTilde)
    let moved := s.innerIter = 0 ∨ tol ≤ ‖s.β - βPrev‖ ∨ tol ≤ ‖s.γ - γPrev‖
    exact if s.innerIter < maxIter ∧ tol < ‖res‖ ∧ moved then
      msr3InnerLoopAux η τ tol maxIter k s.β s.γ (msr3InnerStep n X Z Y Λ η τ s) else s

private lemma msr3InnerLoopAux_gamma_pos (η : ℝ) {τ : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ < 1) (tol : ℝ)
    (maxIter : ℕ) : ∀ (k : ℕ) (βPrev : Euc p) (γPrev : Euc q) {s : Msr3State p q},
      (∀ i, 0 < s.γ i) →
      ∀ i, 0 < (msr3InnerLoopAux n X Z Y Λ η τ tol maxIter k βPrev γPrev s).γ i
  | 0, _, _, _, hs, i => hs i
  | k + 1, βPrev, γPrev, s, hs, i => by
    classical rw [msr3InnerLoopAux]; split_ifs
    · exact msr3InnerLoopAux_gamma_pos η hτ₀ hτ₁ tol maxIter k s.β s.γ
        (msr3InnerStep_gamma_pos n X Z Y Λ η hτ₀ hτ₁ hs) i
    · exact hs i

private noncomputable def msr3OuterLoopAux (R : Euc p × Euc q → EReal) (η τ tol : ℝ)
    (tProx : NNReal) (maxIter : ℕ) : ℕ → Msr3State p q → Msr3State p q
  | 0, s => s
  | k + 1, s => by
    classical
    exact if s.outerIter < maxIter ∧ s.progress then
      let v₀ : Euc q := WithLp.toLp 2 fun _ : Fin q ↦ (1 : ℝ)
      let μ₀ : ℝ := (∑ i : Fin q, v₀ i * s.γ i) / (10 * (q : ℝ))
      let s₁ := msr3InnerLoopAux n X Z Y Λ η τ tol maxIter maxIter s.β s.γ
        { s with v := v₀, μ := μ₀, innerIter := 0 }
      let wTilde := (TauCeti.proximalMap (augmentedReg R) tProx
        (WithLp.toLp 2 (s₁.β, s₁.γ))).ofLp
      let prog := decide (tol ≤ ‖wTilde.1 - s₁.βTilde‖ ∨ tol ≤ ‖wTilde.2 - s₁.γTilde‖)
      let s₂ : Msr3State p q := { s₁ with
        βTilde := wTilde.1, γTilde := wTilde.2
        outerIter := s₁.outerIter + 1, progress := prog }
      msr3OuterLoopAux R η τ tol tProx maxIter k s₂
    else s

private lemma msr3OuterLoopAux_gamma_pos (R : Euc p × Euc q → EReal) (η : ℝ) {τ : ℝ}
    (hτ₀ : 0 < τ) (hτ₁ : τ < 1) (tol : ℝ) (tProx : NNReal) (maxIter : ℕ) :
    ∀ (k : ℕ) {s : Msr3State p q}, (∀ i, 0 < s.γ i) →
      ∀ i, 0 < (msr3OuterLoopAux n X Z Y Λ R η τ tol tProx maxIter k s).γ i
  | 0, _, hs, i => hs i
  | k + 1, s, hs, i => by
    classical rw [msr3OuterLoopAux]; split_ifs
    · dsimp only
      refine msr3OuterLoopAux_gamma_pos R η hτ₀ hτ₁ tol tProx maxIter k ?_ i
      exact msr3InnerLoopAux_gamma_pos n X Z Y Λ η hτ₀ hτ₁ tol maxIter maxIter s.β s.γ hs
    · exact hs i

/-- Full `alg:MSR3` runner (L2250–2281) combining outer proximal updates on `augmentedReg R`
with inner Gauss-Newton interior-point steps. -/
noncomputable def msr3Run (R : Euc p × Euc q → EReal) (η τ tol : ℝ) (tProx : NNReal)
    (maxIter : ℕ) (β₀ : Euc p) (γ₀ : Euc q) : Msr3State p q :=
  msr3OuterLoopAux n X Z Y Λ R η τ tol tProx maxIter maxIter (msr3Init β₀ γ₀)

/-- `msr3Run` maintains strict positivity of `γ` throughout all outer and inner iterations
whenever `0 < τ < 1` and `∀ i, 0 < γ₀ i`. -/
theorem msr3Run_gamma_pos (R : Euc p × Euc q → EReal) (η : ℝ) {τ : ℝ} (hτ₀ : 0 < τ)
    (hτ₁ : τ < 1) (tol : ℝ) (tProx : NNReal) (maxIter : ℕ) (β₀ : Euc p) {γ₀ : Euc q}
    (hγ₀ : ∀ i, 0 < γ₀ i) :
    ∀ i, 0 < (msr3Run n X Z Y Λ R η τ tol tProx maxIter β₀ γ₀).γ i :=
  msr3OuterLoopAux_gamma_pos n X Z Y Λ R η hτ₀ hτ₁ tol tProx maxIter maxIter hγ₀

/-- Single iteration step of `alg:MSR3-fast` (L2295–2313): computes a repaired Gauss-Newton
step, moves along `fractionToBoundaryStep`, and performs the proximal update and $\mu$ reduction
whenever `(γ⁺, v⁺)` lies in `centralPathProxNeighborhood`. -/
noncomputable def msr3FastStep (R : Euc p × Euc q → EReal) (η τ tol : ℝ) (tProx : NNReal)
    (s : Msr3State p q) : Msr3State p q := by
  classical exact
    let d := kktNewtonDir n X Z Y Λ η s.μ (s.β, s.γ, s.v) (s.βTilde, s.γTilde)
    let α := fractionToBoundaryStep τ s.γ d.2.1
    let β' := s.β + α • d.1; let γ' := s.γ + α • d.2.1; let v' := s.v + α • d.2.2
    if centralPathProxNeighborhood γ' v' then
      let wTilde := (TauCeti.proximalMap (augmentedReg R) tProx
        (WithLp.toLp 2 (β', γ'))).ofLp
      let μ' := (∑ i : Fin q, v' i * γ' i) / (10 * (q : ℝ))
      let prog := decide (tol ≤ ‖β' - s.β‖ ∨ tol ≤ ‖γ' - s.γ‖ ∨
        tol ≤ ‖wTilde.1 - s.βTilde‖ ∨ tol ≤ ‖wTilde.2 - s.γTilde‖)
      { s with
        β := β', γ := γ', v := v', βTilde := wTilde.1, γTilde := wTilde.2,
        μ := μ', innerIter := s.innerIter + 1, progress := prog }
    else { s with β := β', γ := γ', v := v', innerIter := s.innerIter + 1 }

/-- Coordinatewise `.γ` unfolding of `msr3FastStep`. -/
theorem msr3FastStep_def (R : Euc p × Euc q → EReal) (η τ tol : ℝ) (tProx : NNReal)
    (s : Msr3State p q) :
    (msr3FastStep n X Z Y Λ R η τ tol tProx s).γ =
      s.γ + fractionToBoundaryStep τ s.γ
        (kktNewtonDir n X Z Y Λ η s.μ (s.β, s.γ, s.v) (s.βTilde, s.γTilde)).2.1 •
        (kktNewtonDir n X Z Y Λ η s.μ (s.β, s.γ, s.v) (s.βTilde, s.γTilde)).2.1 := by
  dsimp [msr3FastStep]; split_ifs <;> rfl

/-- Each step of `alg:MSR3-fast` preserves entrywise strict positivity of `γ` whenever
`0 < τ < 1`. -/
theorem msr3FastStep_gamma_pos (R : Euc p × Euc q → EReal) (η : ℝ) {τ : ℝ} (hτ₀ : 0 < τ)
    (hτ₁ : τ < 1) (tol : ℝ) (tProx : NNReal) {s : Msr3State p q} (hγ : ∀ i, 0 < s.γ i) :
    ∀ i, 0 < (msr3FastStep n X Z Y Λ R η τ tol tProx s).γ i := fun i ↦ by
  rw [msr3FastStep_def]; exact add_fractionToBoundaryStep_pos hτ₀ hτ₁ hγ _ i

private noncomputable def msr3FastLoopAux (R : Euc p × Euc q → EReal) (η τ tol : ℝ)
    (tProx : NNReal) (maxIter : ℕ) : ℕ → Msr3State p q → Msr3State p q
  | 0, s => s
  | k + 1, s => by
    classical
    let res := kktSystemMap (gradBetaLmeNegLogLik n X Z Y Λ)
      (gradGammaLmeNegLogLik n X Z Y Λ) η s.μ (s.β, s.γ, s.v) (s.βTilde, s.γTilde)
    exact if s.innerIter < maxIter ∧ tol < ‖res‖ ∧ s.progress then
      msr3FastLoopAux R η τ tol tProx maxIter k (msr3FastStep n X Z Y Λ R η τ tol tProx s)
    else s

private lemma msr3FastLoopAux_gamma_pos (R : Euc p × Euc q → EReal) (η : ℝ) {τ : ℝ}
    (hτ₀ : 0 < τ) (hτ₁ : τ < 1) (tol : ℝ) (tProx : NNReal) (maxIter : ℕ) :
    ∀ (k : ℕ) {s : Msr3State p q}, (∀ i, 0 < s.γ i) →
      ∀ i, 0 < (msr3FastLoopAux n X Z Y Λ R η τ tol tProx maxIter k s).γ i
  | 0, _, hs, i => hs i
  | k + 1, s, hs, i => by
    classical rw [msr3FastLoopAux]; split_ifs
    · exact msr3FastLoopAux_gamma_pos R η hτ₀ hτ₁ tol tProx maxIter k
        (msr3FastStep_gamma_pos n X Z Y Λ R η hτ₀ hτ₁ tol tProx hs) i
    · exact hs i

/-- Full `alg:MSR3-fast` runner (L2287–2317). -/
noncomputable def msr3FastRun (R : Euc p × Euc q → EReal) (η τ tol : ℝ) (tProx : NNReal)
    (maxIter : ℕ) (β₀ : Euc p) (γ₀ : Euc q) : Msr3State p q :=
  msr3FastLoopAux n X Z Y Λ R η τ tol tProx maxIter maxIter (msr3Init β₀ γ₀)

/-- `msr3FastRun` preserves strict positivity of `γ` throughout all iterations whenever
`0 < τ < 1` and `∀ i, 0 < γ₀ i`. -/
theorem msr3FastRun_gamma_pos (R : Euc p × Euc q → EReal) (η : ℝ) {τ : ℝ} (hτ₀ : 0 < τ)
    (hτ₁ : τ < 1) (tol : ℝ) (tProx : NNReal) (maxIter : ℕ) (β₀ : Euc p) {γ₀ : Euc q}
    (hγ₀ : ∀ i, 0 < γ₀ i) :
    ∀ i, 0 < (msr3FastRun n X Z Y Λ R η τ tol tProx maxIter β₀ γ₀).γ i :=
  msr3FastLoopAux_gamma_pos n X Z Y Λ R η hτ₀ hτ₁ tol tProx maxIter maxIter hγ₀

end Msr3Algorithms

end HybridInteriorPoint

/-! ### Source Erratum Disproof: Missing Minus Sign on Newton Direction -/

section NewtonSignErratum

private lemma kktTriple_norm_const (r : ℝ) :
    ‖((WithLp.toLp 2 fun _ : Fin 1 ↦ r, (0 : Euc 1), (0 : Euc 1)) :
      Euc 1 × Euc 1 × Euc 1)‖ = |r| := by
  have hsq : ‖(WithLp.toLp 2 fun _ : Fin 1 ↦ r : Euc 1)‖ ^ 2 = |r| ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]; simp [sq_abs]
  have heuc : ‖(WithLp.toLp 2 fun _ : Fin 1 ↦ r : Euc 1)‖ = |r| :=
    le_antisymm (le_of_pow_le_pow_left₀ two_ne_zero (abs_nonneg r) hsq.le)
      (le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq.ge)
  simp only [Prod.norm_def, heuc, norm_zero, max_self, max_eq_left (abs_nonneg r)]

/-- Concrete `(m, p, q, n₁) = (1, 1, 1, 1)` LME counterexample demonstrating the L2262 / L2298
Newton sign erratum: the unnegated direction `d_unneg = (∇G)⁻¹ G` strictly increases the KKT
residual norm (`1.99 > 1` at `α = 0.99` and `2 > 1` at `α = 1`), while the repaired direction
`d_rep = -(∇G)⁻¹ G` strictly decreases it (`0.01 < 1` at `α = 0.99` and `0 < 1` at `α = 1`). -/
theorem kktNewtonDir_counterexample_witness :
    ∃ (n : Fin 1 → ℕ)
      (X : ∀ i, Matrix (Fin (n i)) (Fin 1) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin 1) ℝ)
      (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
      (hΛ : ∀ i, (Λ i).PosDef) (η μ : ℝ)
      (z : Euc 1 × Euc 1 × Euc 1) (w : Euc 1 × Euc 1),
      (∀ i, 0 < n i) ∧ weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η ∧
      0 < μ ∧ (∀ j, 0 < z.2.1 j) ∧ (∀ j, 0 < z.2.2 j) ∧
      IsUnit (jacobianKktSystemMap
        (lmeGaussNewtonHessian n X Z Y Λ z.1 z.2.1 + η • 1) z.2.1 z.2.2) ∧
      let G := kktSystemMap (gradBetaLmeNegLogLik n X Z Y Λ)
        (gradGammaLmeNegLogLik n X Z Y Λ) η μ
      let dUnneg := kktNewtonDirUnnegated n X Z Y Λ η μ z w
      let dRep := kktNewtonDir n X Z Y Λ η μ z w
      let αUnneg := fractionToBoundaryStep (99 / 100) z.2.1 dUnneg.2.1
      let αRep := fractionToBoundaryStep (99 / 100) z.2.1 dRep.2.1
      ‖G z w‖ = 1 ∧ αUnneg = 99 / 100 ∧ αRep = 99 / 100 ∧
      ‖G (z + αUnneg • dUnneg) w‖ = 199 / 100 ∧ ‖G z w‖ < ‖G (z + αUnneg • dUnneg) w‖ ∧
      ‖G (z + dUnneg) w‖ = 2 ∧ ‖G z w‖ < ‖G (z + dUnneg) w‖ ∧
      ‖G (z + αRep • dRep) w‖ = 1 / 100 ∧ ‖G (z + αRep • dRep) w‖ < ‖G z w‖ ∧
      ‖G (z + dRep) w‖ = 0 ∧ ‖G (z + dRep) w‖ < ‖G z w‖ := by
  let n : Fin 1 → ℕ := ![1]
  let X : ∀ i, Matrix (Fin (n i)) (Fin 1) ℝ := fun _ ↦ 0
  let Z : ∀ i, Matrix (Fin (n i)) (Fin 1) ℝ := fun _ ↦ 0
  let Y : ∀ i, EuclideanSpace ℝ (Fin (n i)) := fun _ ↦ 0
  let Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ := fun _ ↦ 1
  have hΛ : ∀ i, (Λ i).PosDef := fun _ ↦ Matrix.PosDef.one
  have hΛ_herm : ∀ i, (Λ i).IsHermitian := fun i ↦ (hΛ i).isHermitian
  let η : ℝ := 1; let μ : ℝ := 1
  let one₁ : Euc 1 := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  let z : Euc 1 × Euc 1 × Euc 1 := (one₁, one₁, one₁); let w : Euc 1 × Euc 1 := (0, 0)
  have hnu0 : nuGroup n Z Λ hΛ_herm 0 = 0 := by
    rw [nuGroup_of_pos n Z Λ hΛ_herm (i := 0) one_pos]
    have hZ0 : Z 0 = 0 := rfl; simp [hZ0]
  have hη : weakConvexityBarEta n Z Λ hΛ_herm < η := by
    rw [weakConvexityBarEta_def, weakConvexityNu_def]
    split_ifs with hm
    · simp [Finset.univ_unique, hnu0, η]
    · exact absurd one_pos hm
  have hγ : ∀ j, 0 < z.2.1 j := fun _ ↦ one_pos
  have hv : ∀ j, 0 < z.2.2 j := fun _ ↦ one_pos
  have hw_dom := nonnegCone_subset_lmePosDefDomain n Z Λ hΛ
    ((mem_nonnegCone_iff (z.1, z.2.1)).mpr fun j ↦ (hγ j).le)
  have hJ_unit : IsUnit (jacobianKktSystemMap
      (lmeGaussNewtonHessian n X Z Y Λ z.1 z.2.1 + η • 1) z.2.1 z.2.2) :=
    (isUnit_jacobianKktSystemMap_lmeGaussNewton_iff n X Z Y Λ hw_dom
      (fun j ↦ (hγ j).le) (fun j ↦ (hv j).le) one_pos).mpr
      (strictComplementarySlackness_iff.mpr fun j ↦ by change 0 < (1 : ℝ) + 1; norm_num)
  have hG_eval : ∀ r : ℝ, kktSystemMap (gradBetaLmeNegLogLik n X Z Y Λ)
      (gradGammaLmeNegLogLik n X Z Y Λ) η μ (WithLp.toLp 2 fun _ ↦ r, one₁, one₁) w =
      (WithLp.toLp 2 fun _ ↦ r, (0 : Euc 1), (0 : Euc 1)) := fun r ↦ by
    ext j <;> simp [kktSystemMap_apply, gradBetaLmeNegLogLik_apply, gradGammaLmeNegLogLik_apply,
      X, Z, η, μ, w, one₁]
  have hGz := hG_eval 1
  have hGN : lmeGaussNewtonHessian n X Z Y Λ z.1 z.2.1 = 0 := by
    have hfc : Matrix.fromCols (X 0) (-Z 0) = 0 := by ext a (b | b) <;> simp [X, Z]
    simp [lmeGaussNewtonHessian_def, hfc]
  let J := jacobianKktSystemMap (lmeGaussNewtonHessian n X Z Y Λ z.1 z.2.1 + η • 1) z.2.1 z.2.2
  have hJinv_mul : J⁻¹ *ᵥ (kktTripleEquiv 1 1 (one₁, (0 : Euc 1), (0 : Euc 1))).ofLp =
      (kktTripleEquiv 1 1 (one₁, (0 : Euc 1), (0 : Euc 1))).ofLp := by
    have hJ_mul : J *ᵥ (kktTripleEquiv 1 1 (one₁, (0 : Euc 1), (0 : Euc 1))).ofLp =
        (kktTripleEquiv 1 1 (one₁, (0 : Euc 1), (0 : Euc 1))).ofLp := by
      dsimp [J]; rw [hGN, zero_add, show η = 1 from rfl, one_smul, jacobianKktSystemMap_def,
        kktTripleEquiv_apply, Matrix.fromBlocks_mulVec]
      simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]; ext ((i | j) | k) <;> simp [one₁]
    conv_lhs => rw [← hJ_mul, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul J ((Matrix.isUnit_iff_isUnit_det J).mp hJ_unit), Matrix.one_mulVec]
  have hdU : kktNewtonDirUnnegated n X Z Y Λ η μ z w = (one₁, (0 : Euc 1), (0 : Euc 1)) := by
    rw [kktNewtonDirUnnegated_def]
    change (kktTripleEquiv 1 1).symm (WithLp.toLp 2 (J⁻¹ *ᵥ (kktTripleEquiv 1 1
      (kktSystemMap (gradBetaLmeNegLogLik n X Z Y Λ)
        (gradGammaLmeNegLogLik n X Z Y Λ) η μ z w)).ofLp)) = _
    rw [hGz, hJinv_mul, WithLp.toLp_ofLp, ContinuousLinearEquiv.symm_apply_apply]
  have hdR : kktNewtonDir n X Z Y Λ η μ z w = -(one₁, (0 : Euc 1), (0 : Euc 1)) := by
    rw [kktNewtonDir_def, hdU]
  have hftb0 : fractionToBoundaryStep (99 / 100) z.2.1 0 = 99 / 100 := by
    simp [fractionToBoundaryStep_def, Finset.univ_unique]
  have hαU : fractionToBoundaryStep (99 / 100) z.2.1
      (kktNewtonDirUnnegated n X Z Y Λ η μ z w).2.1 = 99 / 100 := by rw [hdU]; exact hftb0
  have hαR : fractionToBoundaryStep (99 / 100) z.2.1
      (kktNewtonDir n X Z Y Λ η μ z w).2.1 = 99 / 100 := by rw [hdR]; simpa using hftb0
  have hshift : ∀ c : ℝ, z + c • (one₁, (0 : Euc 1), (0 : Euc 1)) =
      (WithLp.toLp 2 fun _ ↦ 1 + c, one₁, one₁) := fun c ↦ by ext <;> simp [z, one₁]
  have hshift1 : z + (one₁, (0 : Euc 1), (0 : Euc 1)) =
      (WithLp.toLp 2 fun _ ↦ 1 + (1 : ℝ), one₁, one₁) := by
    simpa only [one_smul] using hshift 1
  have hshiftm1 : z + -(one₁, (0 : Euc 1), (0 : Euc 1)) =
      (WithLp.toLp 2 fun _ ↦ 1 + (-1 : ℝ), one₁, one₁) := by
    simpa only [neg_smul, one_smul] using hshift (-1)
  refine ⟨n, X, Z, Y, Λ, hΛ, η, μ, z, w, fun i ↦ by fin_cases i; exact Nat.one_pos, hη, one_pos,
    hγ, hv, hJ_unit, ?_⟩
  dsimp only
  rw [hGz, kktTriple_norm_const, abs_one, hαU, hαR, hdU, hdR, smul_neg, ← neg_smul,
    hshift, hshift, hshift1, hshiftm1, hG_eval, hG_eval, hG_eval, hG_eval,
    kktTriple_norm_const, kktTriple_norm_const, kktTriple_norm_const, kktTriple_norm_const]
  norm_num

/-- Formal disproof of the L2262 / L2298 Newton step sign erratum: the unnegated Newton update
`z + α • d_unnegated` fails to decrease the KKT residual norm for both the fraction-to-boundary
step size (`α = 0.99`) and the unit step (`α = 1`). -/
theorem not_kktResidual_norm_decreases_unnegated_newtonDir :
    (¬ ∀ (m p q : ℕ) [NeZero m] [NeZero p] [NeZero q] (n : Fin m → ℕ), (∀ i, 0 < n i) →
        ∀ (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
        (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
        (hΛ : ∀ i, (Λ i).PosDef) (η μ : ℝ) (z : Euc p × Euc q × Euc q) (w : Euc p × Euc q),
        weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η →
        0 < μ → (∀ j, 0 < z.2.1 j) → (∀ j, 0 < z.2.2 j) →
        let d := kktNewtonDirUnnegated n X Z Y Λ η μ z w
        let α := fractionToBoundaryStep (99 / 100) z.2.1 d.2.1
        ‖kktSystemMap (gradBetaLmeNegLogLik n X Z Y Λ)
            (gradGammaLmeNegLogLik n X Z Y Λ) η μ (z + α • d) w‖ ≤
          ‖kktSystemMap (gradBetaLmeNegLogLik n X Z Y Λ)
            (gradGammaLmeNegLogLik n X Z Y Λ) η μ z w‖) ∧
    (¬ ∀ (m p q : ℕ) [NeZero m] [NeZero p] [NeZero q] (n : Fin m → ℕ), (∀ i, 0 < n i) →
        ∀ (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
        (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
        (hΛ : ∀ i, (Λ i).PosDef) (η μ : ℝ) (z : Euc p × Euc q × Euc q) (w : Euc p × Euc q),
        weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η →
        0 < μ → (∀ j, 0 < z.2.1 j) → (∀ j, 0 < z.2.2 j) →
        let d := kktNewtonDirUnnegated n X Z Y Λ η μ z w
        ‖kktSystemMap (gradBetaLmeNegLogLik n X Z Y Λ)
            (gradGammaLmeNegLogLik n X Z Y Λ) η μ (z + d) w‖ ≤
          ‖kktSystemMap (gradBetaLmeNegLogLik n X Z Y Λ)
            (gradGammaLmeNegLogLik n X Z Y Λ) η μ z w‖) := by
  obtain ⟨n, X, Z, Y, Λ, hΛ, η, μ, z, w, hn, hη, hμ, hγ, hv, _, _, _, _, _, hlt₁, _, hlt₂, _⟩ :=
    kktNewtonDir_counterexample_witness
  exact ⟨fun h ↦ not_le_of_gt hlt₁ (h 1 1 1 n hn X Z Y Λ hΛ η μ z w hη hμ hγ hv),
    fun h ↦ not_le_of_gt hlt₂ (h 1 1 1 n hn X Z Y Λ hΛ η μ z w hη hμ hγ hv)⟩

end NewtonSignErratum

/-! ### Nontrivial (`m = 2, p = 2, q = 2`) Joint Non-Vacuity Witness -/

section Witness

private lemma minEigenvalue_one_fin2_gn :
    minEigenvalue (1 : Matrix (Fin 2) (Fin 2) ℝ) Matrix.isHermitian_one = 1 := by
  apply le_antisymm
  · let e : Euc 2 := EuclideanSpace.single 0 1
    have hn : ‖e‖ ^ 2 = 1 := by simp [e]
    have hd : dotProduct e.ofLp ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ e.ofLp) = 1 := by
      rw [Matrix.one_mulVec, ← hn, EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]
    have hle := minEigenvalue_mul_norm_sq_le_dotProduct _ Matrix.isHermitian_one e
    rwa [hn, mul_one, hd] at hle
  · rw [minEigenvalue_def, Finset.le_inf'_iff]; intro k _
    let h1 : (1 : Matrix (Fin 2) (Fin 2) ℝ).IsHermitian := Matrix.isHermitian_one
    let v : Euc 2 := h1.eigenvectorBasis k
    have hv1 : ‖v‖ = 1 := h1.eigenvectorBasis.orthonormal.norm_eq_one k
    have hmul : v.ofLp = (h1.eigenvalues k) • v.ofLp := by
      simpa [Matrix.one_mulVec] using h1.mulVec_eigenvectorBasis k
    obtain ⟨j, hj⟩ := Function.ne_iff.mp fun h0 ↦ by
      have : v = 0 := WithLp.ofLp_injective 2 h0; rw [this, norm_zero] at hv1; norm_num at hv1
    exact (mul_right_cancel₀ hj (by
      simpa [one_mul, Pi.smul_apply, smul_eq_mul] using congrFun hmul j)).le

/-- Nontrivial (`m = 2, p = 2, q = 2`) joint non-vacuity witness at
`η = 1 / 2 < weakConvexityBarEta = 1`, verifying Gauss-Newton regularized Hessian positive
definiteness, KKT Jacobian invertibility, strict positivity of `fractionToBoundaryStep`, and
strict positivity of `γ⁺` after `msr3InnerStep` and `msr3FastStep`. -/
theorem exists_gaussNewton_and_msr3_witness :
    ∃ (n : Fin 2 → ℕ)
      (X : ∀ i, Matrix (Fin (n i)) (Fin 2) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin 2) ℝ)
      (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
      (hΛ : ∀ i, (Λ i).PosDef) (η τ tol : ℝ) (tProx : NNReal)
      (R : Euc 2 × Euc 2 → EReal) (s : Msr3State 2 2),
      n = ![2, 2] ∧
      0 < η ∧ η < weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) ∧
      0 < τ ∧ τ < 1 ∧ (∀ j, 0 < s.γ j) ∧ (∀ j, 0 < s.v j) ∧
      (lmeGaussNewtonHessian n X Z Y Λ s.β s.γ + η • 1).PosDef ∧
      IsUnit (jacobianKktSystemMap
        (lmeGaussNewtonHessian n X Z Y Λ s.β s.γ + η • 1) s.γ s.v) ∧
      0 < fractionToBoundaryStep τ s.γ
        (kktNewtonDir n X Z Y Λ η s.μ (s.β, s.γ, s.v) (s.βTilde, s.γTilde)).2.1 ∧
      (∀ j, 0 < (msr3InnerStep n X Z Y Λ η τ s).γ j) ∧
      (∀ j, 0 < (msr3FastStep n X Z Y Λ R η τ tol tProx s).γ j) := by
  let n : Fin 2 → ℕ := fun _ ↦ 2
  let X : ∀ i, Matrix (Fin (n i)) (Fin 2) ℝ := fun _ ↦ 1
  let Z : ∀ i, Matrix (Fin (n i)) (Fin 2) ℝ := fun _ ↦ 1
  let Y : ∀ i, EuclideanSpace ℝ (Fin (n i)) := fun _ ↦ 0
  let Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ := fun _ ↦ 1
  have hn : n = ![2, 2] := by ext i; fin_cases i <;> rfl
  have hΛ : ∀ i, (Λ i).PosDef := fun _ ↦ Matrix.PosDef.one
  have hΛ_herm : ∀ i, (Λ i).IsHermitian := fun i ↦ (hΛ i).isHermitian
  have hnorm_one : ∀ i : Fin 2, ‖Z i‖ = 1 := fun i ↦ le_antisymm Matrix.l2_opNorm_one_le
    (by simpa only [show Z i 0 0 = 1 from rfl, norm_one] using
      Matrix.norm_apply_le_l2_opNorm (Z i) 0 0)
  have hnuGroup_eq : ∀ i : Fin 2, nuGroup n Z Λ hΛ_herm i = (1 / 2 : ℝ) := fun i ↦ by
    rw [nuGroup_of_pos n Z Λ hΛ_herm (i := i) Nat.zero_lt_two]
    dsimp [Z, Λ]; rw [minEigenvalue_one_fin2_gn, hnorm_one i]; norm_num
  have hbarEta_eq : weakConvexityBarEta n Z Λ hΛ_herm = 1 := by
    rw [weakConvexityBarEta_def, weakConvexityNu_def]
    split_ifs with hm
    · have hsup : Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩
          (nuGroup n Z Λ hΛ_herm) = (1 / 2 : ℝ) :=
        le_antisymm (Finset.sup'_le _ _ fun i _ ↦ (hnuGroup_eq i).le)
          ((hnuGroup_eq 0) ▸ Finset.le_sup' (nuGroup n Z Λ hΛ_herm) (Finset.mem_univ 0))
      rw [hsup]; norm_num
    · exact absurd Nat.zero_lt_two hm
  let s : Msr3State 2 2 := msr3Init (WithLp.toLp 2 fun _ ↦ (1 : ℝ)) (WithLp.toLp 2 fun _ ↦ 1)
  have hγ : ∀ j, 0 < s.γ j := fun _ ↦ one_pos; have hv : ∀ j, 0 < s.v j := fun _ ↦ one_pos
  have hw_dom := nonnegCone_subset_lmePosDefDomain n Z Λ hΛ
    ((mem_nonnegCone_iff (s.β, s.γ)).mpr fun j ↦ (hγ j).le)
  have hη₀ : (0 : ℝ) < 1 / 2 := by norm_num
  have hη₁ : (1 / 2 : ℝ) < weakConvexityBarEta n Z Λ hΛ_herm := by rw [hbarEta_eq]; norm_num
  have hτ₀ : (0 : ℝ) < 99 / 100 := by norm_num
  have hτ₁ : (99 / 100 : ℝ) < 1 := by norm_num
  refine ⟨n, X, Z, Y, Λ, hΛ, 1 / 2, 99 / 100, 1 / 100, 1, 0, s, hn, hη₀, hη₁, hτ₀, hτ₁,
    hγ, hv, posDef_lmeGaussNewtonHessian_add_eta n X Z Y Λ hw_dom hη₀,
    (isUnit_jacobianKktSystemMap_lmeGaussNewton_iff n X Z Y Λ hw_dom
      (fun j ↦ (hγ j).le) (fun j ↦ (hv j).le) hη₀).mpr
      (strictComplementarySlackness_iff.mpr fun j ↦ add_pos (hv j) (hγ j)),
    fractionToBoundaryStep_pos hτ₀ hγ _,
    msr3InnerStep_gamma_pos n X Z Y Λ (1 / 2) hτ₀ hτ₁ hγ,
    msr3FastStep_gamma_pos n X Z Y Λ 0 (1 / 2) hτ₀ hτ₁ (1 / 100) 1 hγ⟩

end Witness

end Papers.arxiv_2209_10575

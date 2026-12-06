module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Casey Garner, Gilad Lerman, Shuzhong Zhang,
   "Cubic-Regularized Newton for Spectral Constrained Matrix Optimization and its Application to
   Fairness", arXiv:2209.01229 (v1), https://arxiv.org/abs/2209.01229. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_01229.MatrixFunctions
public import Papers.arxiv_2209_01229.MatrixPolynomials
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Order.Filter.Extr

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.Matrix.PosDef

/-!
# Fair Tyler's M-Estimator and Unconstrained Matrix-Function Reformulations

This module formalizes under standard Lean axioms the cones $\mathcal{S}^{p \times p}_{++}$ and
$\mathcal{S}^{p \times p}_{+}$, Tyler's M-estimator (TME) equation and negative log-likelihood,
the multi-subgroup Fair TME model and fairness value, the nonsingular square and global
matrix-exponential reformulations, and an explicit non-degenerate witness dataset in $\mathbb{R}^2$.

## Main declarations

- Cones & TME: `symmPosDefSet`, `symmPosSemidefSet`, `symmInv`, `IsTMESolution`,
  `IsTMESolution.exists_trace_eq_dim`, `tmeObjective`, `matGrad_tmeObjective`,
  `matGrad_tmeObjective_eq_zero_iff_isTMESolution`, `isTMESolution_of_isMinOn_tmeObjective`.
- Fair TME & reformulations: `subgroupTMEObj`, `subgroupTMEMin`, `subgroupTMEError`,
  `IsPerfectlyFairCovMat`, `fairnessValue`, `fairTMEObj`, `hatSubgroupTMEError`,
  `fairTMEUnconSqObj`, `fairTME_uncon_sq_min_iff`, `fairTMEUnconExpObj`,
  `fairTME_uncon_exp_min_iff`, `contDiff_two_fairTMEUnconExpObj`, `fairTMEUnconExpObj_chain_rule`.
- Witnesses: `witnessDataset`, `isPerfectlyFairCovMat_witnessCovId`, `isMinOn_witnessCovOpt0`,
  `isMinOn_witnessCovOpt1`, `not_isPerfectlyFairCovMat_witnessCovOpt0`,
  `fairTME_uncon_sq_singular_totalization_counterexample`.

## Source correspondence

Anchored to `arxiv_main.tex` (`arXiv:2209.01229v1`):
- Sec. 1 & 6.1 (L188, 437–446, Eqs. (19)–(20)): `symmPosDefSet`, `symmPosSemidefSet`,
  `IsTMESolution`, `tmeObjective`, `matGrad_tmeObjective_eq_zero_iff_isTMESolution`,
  `isTMESolution_of_isMinOn_tmeObjective`.
- Sec. 6.1 & 6.2 (L448–504, Eqs. (21)–(23), (26), Def. 7): `subgroupTMEObj`, `subgroupTMEMin`,
  `subgroupTMEError`, `IsPerfectlyFairCovMat`, `fairnessValue`, `fairTMEObj`.
- Sec. 6.1 & App. D (L470–480, 1360–1369, Eqs. (24)–(25)): `hatSubgroupTMEError`,
  `fairTMEUnconSqObj`, `fairTME_uncon_sq_min_iff`, `fairTMEUnconExpObj`,
  `fairTME_uncon_exp_min_iff`, `contDiff_two_fairTMEUnconExpObj`.

## Formalization Notes

- In Section 6.1 (`arxiv_main.tex:470–480`, Equation (24)), the square reformulation minimizes
  over $U \in \mathcal{S}^{p \times p}$ and recovers $R^* = (U^*)^{-2}$. Since $(U^*)^{-2}$ exists
  and $\log\det(U^2)$ is finite only when $U$ is nonsingular (`IsUnit`), and Lean's totalized
  `Real.log 0 = 0` otherwise assigns spurious negative values to singular matrices (see
  `fairTME_uncon_sq_singular_totalization_counterexample`), `fairTME_uncon_sq_min_iff` and
  `fairTME_uncon_exp_exists_min_iff_sq` restrict `fairTMEUnconSqObj` to
  `{U : symmSubmodule p | IsUnit (U : Matrix (Fin p) (Fin p) ℝ)}`.
- Implicit domain non-degeneracy assumptions appear explicitly as binders: `hx : ∀ i, x i ≠ 0` and
  `hn : 0 < n` for TME derivatives/scaling, `[NeZero p]` for trace normalization, `[NeZero r]` for
  `fairnessValue`, and `BddBelow` for $f_j^*$ (`sInf` over $\mathcal{S}^{p \times p}_{++}$).
-/

public section

noncomputable section

open Filter Set Topology
open scoped ContDiff Matrix Matrix.Norms.Frobenius InnerProductSpace

namespace Papers.arxiv_2209_01229

/-! ### Positive Definite and Positive Semidefinite Cones in $\mathcal{S}^{p \times p}$ -/

/-- The positive definite cone $\mathcal{S}^{p \times p}_{++}$ inside $\mathcal{S}^{p \times p}$. -/
@[expose, nolint defsWithUnderscore] def symmPosDefSet (p : ℕ) : Set (symmSubmodule p) :=
  {R : symmSubmodule p | (R : Matrix (Fin p) (Fin p) ℝ).PosDef}

/-- Unfolding identity for `symmPosDefSet`. -/
theorem symmPosDefSet_def (p : ℕ) :
    symmPosDefSet p = {R : symmSubmodule p | (R : Matrix (Fin p) (Fin p) ℝ).PosDef} := rfl

/-- Membership in `symmPosDefSet p` is positive definiteness of the underlying matrix. -/
@[simp, grind =]
theorem mem_symmPosDefSet_iff {p : ℕ} {R : symmSubmodule p} :
    R ∈ symmPosDefSet p ↔ (R : Matrix (Fin p) (Fin p) ℝ).PosDef := Iff.rfl

/-- The positive semidefinite cone $\mathcal{S}^{p \times p}_{+}$ in $\mathcal{S}^{p \times p}$. -/
@[expose, nolint defsWithUnderscore] def symmPosSemidefSet (p : ℕ) : Set (symmSubmodule p) :=
  {R : symmSubmodule p | (R : Matrix (Fin p) (Fin p) ℝ).PosSemidef}

/-- Unfolding identity for `symmPosSemidefSet`. -/
theorem symmPosSemidefSet_def (p : ℕ) :
    symmPosSemidefSet p = {R : symmSubmodule p | (R : Matrix (Fin p) (Fin p) ℝ).PosSemidef} := rfl

/-- Membership in `symmPosSemidefSet p` is positive semidefiniteness of the underlying matrix. -/
@[simp, grind =]
theorem mem_symmPosSemidefSet_iff {p : ℕ} {R : symmSubmodule p} :
    R ∈ symmPosSemidefSet p ↔ (R : Matrix (Fin p) (Fin p) ℝ).PosSemidef := Iff.rfl

/-- Every positive definite symmetric matrix is positive semidefinite. -/
theorem symmPosDefSet_subset_symmPosSemidefSet (p : ℕ) :
    symmPosDefSet p ⊆ symmPosSemidefSet p := fun _ hR ↦ hR.posSemidef

/-- Spectral characterization of $\mathcal{S}^{p \times p}_{++}$: a real symmetric matrix is
positive definite if and only if all of its ordered eigenvalues are strictly positive. -/
theorem mem_symmPosDefSet_iff_symmEigenvalues_pos {p : ℕ} {R : symmSubmodule p} :
    R ∈ symmPosDefSet p ↔ ∀ j : Fin p, 0 < symmEigenvalues R j := by
  have hHerm : (R : Matrix (Fin p) (Fin p) ℝ).IsHermitian :=
    Matrix.isHermitian_iff_isSelfAdjoint.mpr R.2
  rw [mem_symmPosDefSet_iff, hHerm.posDef_iff_eigenvalues_pos]
  change (∀ i, 0 < hHerm.eigenvalues i) ↔ ∀ j : Fin p, symmEigenvalues R j ∈ Set.Ioi (0 : ℝ)
  rw [forall_symmEigenvalues_mem_iff_spectrum_subset, hHerm.spectrum_real_eq_range_eigenvalues,
    Set.range_subset_iff]; rfl

/-- Spectral characterization of $\mathcal{S}^{p \times p}_{+}$: a real symmetric matrix is
positive semidefinite if and only if all of its ordered eigenvalues are nonnegative. -/
theorem mem_symmPosSemidefSet_iff_symmEigenvalues_nonneg {p : ℕ} {R : symmSubmodule p} :
    R ∈ symmPosSemidefSet p ↔ ∀ j : Fin p, 0 ≤ symmEigenvalues R j := by
  have hHerm : (R : Matrix (Fin p) (Fin p) ℝ).IsHermitian :=
    Matrix.isHermitian_iff_isSelfAdjoint.mpr R.2
  rw [mem_symmPosSemidefSet_iff, hHerm.posSemidef_iff_eigenvalues_nonneg]
  change (0 ≤ hHerm.eigenvalues) ↔ ∀ j : Fin p, symmEigenvalues R j ∈ Set.Ici (0 : ℝ)
  rw [Pi.le_def, forall_symmEigenvalues_mem_iff_spectrum_subset,
    hHerm.spectrum_real_eq_range_eigenvalues, Set.range_subset_iff]; rfl

/-- The positive definite cone $\mathcal{S}^{p \times p}_{++}$ is open in
$\mathcal{S}^{p \times p}$. -/
theorem isOpen_symmPosDefSet (p : ℕ) : IsOpen (symmPosDefSet p) := by
  have hopen := (TauCeti.isOpen_setOfPred_re_dotProduct_pos (ι := Fin p) (𝕜 := ℝ)).preimage
    (continuous_subtype_val : Continuous (fun R : symmSubmodule p ↦ (R : Matrix (Fin p) (Fin p) ℝ)))
  convert hopen using 1; ext R
  simp only [mem_symmPosDefSet_iff, Set.mem_preimage, Set.mem_ofPred_eq, star_trivial,
    RCLike.re_to_real]; exact ⟨fun hR x hx ↦ hR.dotProduct_mulVec_pos hx, fun hR ↦
    Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSelfAdjoint.mpr R.2) hR⟩

/-- Every $R \in \mathcal{S}^{p \times p}_{++}$ has strictly positive determinant. -/
theorem det_pos_of_mem_symmPosDefSet {p : ℕ} {R : symmSubmodule p} (hR : R ∈ symmPosDefSet p) :
    0 < (R : Matrix (Fin p) (Fin p) ℝ).det := hR.det_pos

/-- Every $R \in \mathcal{S}^{p \times p}_{++}$ is invertible (`IsUnit`). -/
theorem isUnit_of_mem_symmPosDefSet {p : ℕ} {R : symmSubmodule p} (hR : R ∈ symmPosDefSet p) :
    IsUnit (R : Matrix (Fin p) (Fin p) ℝ) := hR.isUnit

/-- Symmetric matrix inversion $R \mapsto R^{-1}$ on $\mathcal{S}^{p \times p}$. -/
@[expose, nolint defsWithUnderscore] def symmInv {p : ℕ} (R : symmSubmodule p) : symmSubmodule p :=
  ⟨(R : Matrix (Fin p) (Fin p) ℝ)⁻¹, by
    rw [mem_symmSubmodule_iff, Matrix.IsSymm, Matrix.transpose_nonsing_inv,
      (mem_symmSubmodule_iff.mp R.2).eq]⟩

/-- Unfolding identity for `symmInv`. -/
theorem symmInv_def {p : ℕ} (R : symmSubmodule p) :
    (symmInv R : Matrix (Fin p) (Fin p) ℝ) = (R : Matrix (Fin p) (Fin p) ℝ)⁻¹ := rfl

/-- Ambient matrix coercion of `symmInv`. -/
@[simp, grind =]
theorem coe_symmInv {p : ℕ} (R : symmSubmodule p) :
    (symmInv R : Matrix (Fin p) (Fin p) ℝ) = (R : Matrix (Fin p) (Fin p) ℝ)⁻¹ := rfl

/-- Inversion preserves $\mathcal{S}^{p \times p}_{++}$. -/
theorem symmInv_mem_symmPosDefSet {p : ℕ} {R : symmSubmodule p} (hR : R ∈ symmPosDefSet p) :
    symmInv R ∈ symmPosDefSet p := hR.inv

/-- On nonsingular matrices in $\mathcal{S}^{p \times p}$, `symmInv` is an involution. -/
theorem symmInv_symmInv_of_isUnit {p : ℕ} {R : symmSubmodule p}
    (hR : IsUnit (R : Matrix (Fin p) (Fin p) ℝ)) : symmInv (symmInv R) = R := by
  apply Subtype.ext; let _ := hR.invertible; simp [Matrix.inv_inv_of_invertible]

/-- If $R \in \mathcal{S}^{p \times p}_{++}$ and $v \in \mathbb{R}^p$ is nonzero, then
$v^\top R^{-1} v > 0$. -/
theorem dotProduct_inv_mulVec_pos {p : ℕ} {R : symmSubmodule p} (hR : R ∈ symmPosDefSet p)
    {v : Fin p → ℝ} (hv : v ≠ 0) : 0 < v ⬝ᵥ ((R : Matrix (Fin p) (Fin p) ℝ)⁻¹ *ᵥ v) := by
  simpa using hR.inv.dotProduct_mulVec_pos hv

/-! ### Tyler's M-Estimator Fixed-Point Equation and Optimization Problem -/

/-- Solution predicate for Tyler's M-estimator fixed-point equation
$R \in \mathcal{S}^{p \times p}_{++}$ and
$\frac{p}{n} \sum_{i=1}^{n} \frac{x_i x_i^\top}{x_i^\top R^{-1} x_i} - R = 0$. -/
@[expose, nolint defsWithUnderscore]
def IsTMESolution {p n : ℕ} (x : Fin n → Fin p → ℝ) (R : symmSubmodule p) : Prop :=
  R ∈ symmPosDefSet p ∧ ((p : ℝ) / (n : ℝ)) •
    (∑ i : Fin n, (x i ⬝ᵥ ((R : Matrix (Fin p) (Fin p) ℝ)⁻¹ *ᵥ x i))⁻¹ •
      Matrix.vecMulVec (x i) (x i)) - (R : Matrix (Fin p) (Fin p) ℝ) = 0

/-- Unfolding identity for `IsTMESolution`. -/
theorem isTMESolution_def {p n : ℕ} (x : Fin n → Fin p → ℝ) (R : symmSubmodule p) :
    IsTMESolution x R = (R ∈ symmPosDefSet p ∧ ((p : ℝ) / (n : ℝ)) •
      (∑ i : Fin n, (x i ⬝ᵥ ((R : Matrix (Fin p) (Fin p) ℝ)⁻¹ *ᵥ x i))⁻¹ •
        Matrix.vecMulVec (x i) (x i)) - (R : Matrix (Fin p) (Fin p) ℝ) = 0) := rfl

/-- Logical characterization of `IsTMESolution`. -/
@[simp, grind =]
theorem isTMESolution_iff {p n : ℕ} {x : Fin n → Fin p → ℝ} {R : symmSubmodule p} :
    IsTMESolution x R ↔ R ∈ symmPosDefSet p ∧ ((p : ℝ) / (n : ℝ)) •
      (∑ i : Fin n, (x i ⬝ᵥ ((R : Matrix (Fin p) (Fin p) ℝ)⁻¹ *ᵥ x i))⁻¹ •
        Matrix.vecMulVec (x i) (x i)) - (R : Matrix (Fin p) (Fin p) ℝ) = 0 := Iff.rfl

private lemma nonsing_inv_smul_pos {p : ℕ} {c : ℝ} (hc : 0 < c) (A : Matrix (Fin p) (Fin p) ℝ) :
    (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  by_cases hA : IsUnit A
  · refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc.ne', one_smul,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hA)]
  · have hA_det : ¬ IsUnit A.det := fun hd ↦ hA ((Matrix.isUnit_iff_isUnit_det A).mpr hd)
    have hcA_det : ¬ IsUnit (c • A).det := by
      rw [Matrix.det_smul]; exact fun h ↦ hA_det (isUnit_of_mul_isUnit_right h)
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hcA_det,
      Matrix.nonsing_inv_apply_not_isUnit _ hA_det, smul_zero]

/-- Positive scalar invariance of Tyler's M-estimator equation: if $R$ solves the TME fixed-point
equation and $c > 0$, then $c R$ also solves the TME fixed-point equation. -/
theorem IsTMESolution.smul {p n : ℕ} {x : Fin n → Fin p → ℝ} {R : symmSubmodule p}
    {c : ℝ} (hc : 0 < c) (hsol : IsTMESolution x R) : IsTMESolution x (c • R) := by
  rcases hsol with ⟨hR, heq⟩; refine ⟨hR.smul hc, ?_⟩
  rw [Submodule.coe_smul, nonsing_inv_smul_pos hc]
  have hterm : ∀ i : Fin n,
      (x i ⬝ᵥ ((c⁻¹ • (R : Matrix (Fin p) (Fin p) ℝ)⁻¹) *ᵥ x i))⁻¹ • Matrix.vecMulVec (x i) (x i) =
        c • ((x i ⬝ᵥ ((R : Matrix (Fin p) (Fin p) ℝ)⁻¹ *ᵥ x i))⁻¹ •
          Matrix.vecMulVec (x i) (x i)) := fun i ↦ by
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, mul_inv, inv_inv, mul_smul]
  simp_rw [hterm, ← Finset.smul_sum]
  rw [smul_comm ((p : ℝ) / (n : ℝ)) c, ← smul_sub, sub_eq_zero.mp heq, sub_self, smul_zero]

/-- Trace normalization of Tyler's M-estimator solutions: for $p > 0$, every TME solution $R$
admits a positive scalar rescaling $c R$ satisfying $\mathrm{Tr}(c R) = p$. -/
theorem IsTMESolution.exists_trace_eq_dim {p n : ℕ} [NeZero p] {x : Fin n → Fin p → ℝ}
    {R : symmSubmodule p} (hsol : IsTMESolution x R) :
    ∃ c : ℝ, 0 < c ∧ IsTMESolution x (c • R) ∧
      ((c • R : symmSubmodule p) : Matrix (Fin p) (Fin p) ℝ).trace = p := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  have _ : Nonempty (Fin p) := ⟨⟨0, NeZero.pos p⟩⟩
  have htr_pos : 0 < (R : Matrix (Fin p) (Fin p) ℝ).trace := hsol.1.trace_pos
  refine ⟨(p : ℝ) / (R : Matrix (Fin p) (Fin p) ℝ).trace, div_pos hp_pos htr_pos,
    hsol.smul (div_pos hp_pos htr_pos), ?_⟩
  rw [Submodule.coe_smul, Matrix.trace_smul, smul_eq_mul, div_mul_cancel₀ _ htr_pos.ne']

/-- Objective function of the Tyler's M-estimator optimization problem:
$f(R) = \frac{p}{n} \sum_{i=1}^{n} \log(x_i^\top R^{-1} x_i) + \log \det R$. -/
@[expose, nolint defsWithUnderscore]
def tmeObjective {p n : ℕ} (x : Fin n → Fin p → ℝ) (R : symmSubmodule p) : ℝ :=
  ((p : ℝ) / (n : ℝ)) *
      (∑ i : Fin n, Real.log (x i ⬝ᵥ ((R : Matrix (Fin p) (Fin p) ℝ)⁻¹ *ᵥ x i))) +
    Real.log (R : Matrix (Fin p) (Fin p) ℝ).det

/-- Unfolding identity for `tmeObjective`. -/
theorem tmeObjective_def {p n : ℕ} (x : Fin n → Fin p → ℝ) (R : symmSubmodule p) :
    tmeObjective x R = ((p : ℝ) / (n : ℝ)) *
      (∑ i : Fin n, Real.log (x i ⬝ᵥ ((R : Matrix (Fin p) (Fin p) ℝ)⁻¹ *ᵥ x i))) +
      Real.log (R : Matrix (Fin p) (Fin p) ℝ).det := rfl

/-- Scale invariance of `tmeObjective` on $\mathcal{S}^{p \times p}_{++}$: for $n > 0$, nonzero
samples $x_i \neq 0$, $R \in \mathcal{S}^{p \times p}_{++}$, and $c > 0$, $f(c R) = f(R)$. -/
theorem tmeObjective_smul {p n : ℕ} {x : Fin n → Fin p → ℝ} (hn : 0 < n)
    (hx : ∀ i : Fin n, x i ≠ 0) {R : symmSubmodule p} (hR : R ∈ symmPosDefSet p)
    {c : ℝ} (hc : 0 < c) : tmeObjective x (c • R) = tmeObjective x R := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [tmeObjective_def, tmeObjective_def, Submodule.coe_smul, nonsing_inv_smul_pos hc,
    Matrix.det_smul, Fintype.card_fin]
  have hlog_det : Real.log (c ^ p * (R : Matrix (Fin p) (Fin p) ℝ).det) =
      (p : ℝ) * Real.log c + Real.log (R : Matrix (Fin p) (Fin p) ℝ).det := by
    rw [Real.log_mul (pow_pos hc p).ne' hR.det_pos.ne', Real.log_pow]
  have hlog_quad : ∀ i : Fin n,
      Real.log (x i ⬝ᵥ ((c⁻¹ • (R : Matrix (Fin p) (Fin p) ℝ)⁻¹) *ᵥ x i)) =
        -Real.log c + Real.log (x i ⬝ᵥ ((R : Matrix (Fin p) (Fin p) ℝ)⁻¹ *ᵥ x i)) := fun i ↦ by
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      Real.log_mul (inv_pos.mpr hc).ne' (dotProduct_inv_mulVec_pos hR (hx i)).ne', Real.log_inv]
  simp_rw [hlog_quad, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]; rw [hlog_det]; field_simp [hn_ne]; ring

/-! ### Private Smoothness and Derivative Helpers on $\mathcal{S}^{p \times p}_{++}$ -/

private lemma contDiff_entry_symm {p : ℕ} (i j : Fin p) {k : WithTop ℕ∞} :
    ContDiff ℝ k (fun R : symmSubmodule p ↦ (R : Matrix (Fin p) (Fin p) ℝ) i j) := by
  let proj_i := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p ↦ Fin p → ℝ) i
  let proj_j := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p ↦ ℝ) j
  exact (proj_j.comp (proj_i.comp (symmSubmodule p).subtypeL)).contDiff

private lemma contDiff_finset_prod {p : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → symmSubmodule p → ℝ) {k : WithTop ℕ∞} (hf : ∀ i ∈ s, ContDiff ℝ k (f i)) :
    ContDiff ℝ k (fun R : symmSubmodule p ↦ ∏ i ∈ s, f i R) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contDiff_const
  | insert a s ha ih =>
    rw [show (fun R : symmSubmodule p ↦ ∏ i ∈ insert a s, f i R) =
      fun R ↦ f a R * ∏ i ∈ s, f i R from funext fun _ ↦ Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma contDiff_det_symm {p : ℕ} {k : WithTop ℕ∞} :
    ContDiff ℝ k (fun R : symmSubmodule p ↦ (R : Matrix (Fin p) (Fin p) ℝ).det) := by
  rw [show (fun R : symmSubmodule p ↦ (R : Matrix (Fin p) (Fin p) ℝ).det) =
    fun R : symmSubmodule p ↦ ∑ σ : Equiv.Perm (Fin p),
      Equiv.Perm.sign σ • ∏ i : Fin p, (R : Matrix (Fin p) (Fin p) ℝ) (σ i) i from
    funext fun _ ↦ Matrix.det_apply _]
  refine ContDiff.sum fun σ _ ↦ ?_
  simpa only [Units.smul_def, zsmul_eq_mul] using contDiff_const.mul
    (contDiff_finset_prod Finset.univ (fun i (R : symmSubmodule p) ↦
      (R : Matrix (Fin p) (Fin p) ℝ) (σ i) i) fun i _ ↦ contDiff_entry_symm (σ i) i)

private lemma contDiff_adjugate_entry_symm {p : ℕ} (i j : Fin p) {k : WithTop ℕ∞} :
    ContDiff ℝ k (fun R : symmSubmodule p ↦ (R : Matrix (Fin p) (Fin p) ℝ).adjugate i j) := by
  rw [show (fun R : symmSubmodule p ↦ (R : Matrix (Fin p) (Fin p) ℝ).adjugate i j) =
    fun R : symmSubmodule p ↦ ∑ σ : Equiv.Perm (Fin p), Equiv.Perm.sign σ •
      ∏ r : Fin p, ((R : Matrix (Fin p) (Fin p) ℝ).updateRow j (Pi.single i 1)) (σ r) r by
    ext R; rw [Matrix.adjugate_apply, Matrix.det_apply]]
  refine ContDiff.sum fun σ _ ↦ ?_
  have hprod := contDiff_finset_prod (k := k) Finset.univ
    (fun r (R : symmSubmodule p) ↦
      ((R : Matrix (Fin p) (Fin p) ℝ).updateRow j (Pi.single i 1)) (σ r) r) fun r _ ↦ by
    by_cases h : σ r = j <;> simp only [Matrix.updateRow_apply, h, ↓reduceIte]
    · exact contDiff_const
    · exact contDiff_entry_symm (σ r) r
  simpa only [Units.smul_def, zsmul_eq_mul] using contDiff_const.mul hprod

private lemma contDiffAt_inv_entry_of_isUnit {p : ℕ} {R : symmSubmodule p}
    (hR : IsUnit (R : Matrix (Fin p) (Fin p) ℝ)) (i j : Fin p) {k : WithTop ℕ∞} :
    ContDiffAt ℝ k (fun Y : symmSubmodule p ↦ (Y : Matrix (Fin p) (Fin p) ℝ)⁻¹ i j) R := by
  have hdet_ne : (R : Matrix (Fin p) (Fin p) ℝ).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp hR).ne_zero
  have hopen : IsOpen {Y : symmSubmodule p | (Y : Matrix (Fin p) (Fin p) ℝ).det ≠ 0} :=
    isOpen_ne.preimage (contDiff_det_symm (k := 0) |> contDiff_zero.mp)
  have heq : (fun Y : symmSubmodule p ↦ (Y : Matrix (Fin p) (Fin p) ℝ)⁻¹ i j) =ᶠ[𝓝 R]
      fun Y ↦ ((Y : Matrix (Fin p) (Fin p) ℝ).det)⁻¹ *
        (Y : Matrix (Fin p) (Fin p) ℝ).adjugate i j := by
    filter_upwards [hopen.mem_nhds hdet_ne] with Y _
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  exact (((contDiff_det_symm.contDiffAt).inv hdet_ne).mul
    (contDiff_adjugate_entry_symm i j).contDiffAt).congr_of_eventuallyEq heq

private lemma contDiffAt_quadForm_inv_of_isUnit {p : ℕ} {R : symmSubmodule p}
    (hR : IsUnit (R : Matrix (Fin p) (Fin p) ℝ)) (v : Fin p → ℝ) {k : WithTop ℕ∞} :
    ContDiffAt ℝ k
      (fun Y : symmSubmodule p ↦ v ⬝ᵥ ((Y : Matrix (Fin p) (Fin p) ℝ)⁻¹ *ᵥ v)) R := by
  rw [show (fun Y : symmSubmodule p ↦ v ⬝ᵥ ((Y : Matrix (Fin p) (Fin p) ℝ)⁻¹ *ᵥ v)) =
    fun Y : symmSubmodule p ↦
      ∑ i : Fin p, v i * ∑ j : Fin p, (Y : Matrix (Fin p) (Fin p) ℝ)⁻¹ i j * v j by
    ext Y; simp [dotProduct, Matrix.mulVec]]
  exact ContDiffAt.sum fun i _ ↦ contDiffAt_const.mul
    (ContDiffAt.sum fun j _ ↦ (contDiffAt_inv_entry_of_isUnit hR i j).mul contDiffAt_const)

/-- `tmeObjective x` is $C^k$ at every $R \in \mathcal{S}^{p \times p}_{++}$ when all data points
$x_i$ are nonzero. -/
theorem contDiffAt_tmeObjective {p n : ℕ} {x : Fin n → Fin p → ℝ}
    (hx : ∀ i : Fin n, x i ≠ 0) {R : symmSubmodule p} (hR : R ∈ symmPosDefSet p)
    {k : WithTop ℕ∞} : ContDiffAt ℝ k (tmeObjective x) R := by
  rw [funext (tmeObjective_def x)]
  refine (contDiffAt_const.mul (ContDiffAt.sum fun i _ ↦ ?_)).add
    ((contDiff_det_symm.contDiffAt).log hR.det_pos.ne')
  exact (contDiffAt_quadForm_inv_of_isUnit hR.isUnit (x i)).log
    (dotProduct_inv_mulVec_pos hR (hx i)).ne'

/-- `tmeObjective x` is Fréchet differentiable at every $R \in \mathcal{S}^{p \times p}_{++}$ when
all data points $x_i$ are nonzero. -/
theorem differentiableAt_tmeObjective {p n : ℕ} {x : Fin n → Fin p → ℝ}
    (hx : ∀ i : Fin n, x i ≠ 0) {R : symmSubmodule p} (hR : R ∈ symmPosDefSet p) :
    DifferentiableAt ℝ (tmeObjective x) R :=
  (contDiffAt_tmeObjective (k := 1) hx hR).differentiableAt one_ne_zero

private lemma hasDerivAt_inv_entry_line_zero {p : ℕ} {R : symmSubmodule p}
    (hR : IsUnit (R : Matrix (Fin p) (Fin p) ℝ)) (H : symmSubmodule p) (i j : Fin p) :
    HasDerivAt (fun t : ℝ ↦ ((R : Matrix (Fin p) (Fin p) ℝ) +
        t • (H : Matrix (Fin p) (Fin p) ℝ))⁻¹ i j)
      (-((R : Matrix (Fin p) (Fin p) ℝ)⁻¹ * (H : Matrix (Fin p) (Fin p) ℝ) *
        (R : Matrix (Fin p) (Fin p) ℝ)⁻¹) i j) 0 := by
  let Rm : Matrix (Fin p) (Fin p) ℝ := R
  let Hm : Matrix (Fin p) (Fin p) ℝ := H
  let γ : ℝ → symmSubmodule p := fun t ↦ R + t • H
  have hγ : ContDiff ℝ 1 γ := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hγ0 : γ 0 = R := by simp [γ]
  have hd_entry : ∀ a b : Fin p,
      DifferentiableAt ℝ (fun t : ℝ ↦ (γ t : Matrix (Fin p) (Fin p) ℝ)⁻¹ a b) 0 := fun a b ↦
    ((hγ0 ▸ contDiffAt_inv_entry_of_isUnit (k := 1) hR a b).comp 0 hγ.contDiffAt).differentiableAt
      one_ne_zero
  let D : Matrix (Fin p) (Fin p) ℝ :=
    Matrix.of fun a b ↦ deriv (fun t : ℝ ↦ (γ t : Matrix (Fin p) (Fin p) ℝ)⁻¹ a b) 0
  have hD_has : ∀ a b : Fin p,
      HasDerivAt (fun t : ℝ ↦ (γ t : Matrix (Fin p) (Fin p) ℝ)⁻¹ a b) (D a b) 0 :=
    fun a b ↦ (hd_entry a b).hasDerivAt
  have hlin_entry : ∀ a b : Fin p,
      HasDerivAt (fun t : ℝ ↦ (γ t : Matrix (Fin p) (Fin p) ℝ) a b) (Hm a b) 0 := fun a b ↦ by
    change HasDerivAt (fun t : ℝ ↦ Rm a b + t * Hm a b) (Hm a b) 0
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (Hm a b)).const_add (Rm a b)
  have hdet_ne : Rm.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp hR).ne_zero
  have hopen : IsOpen {t : ℝ | (γ t : Matrix (Fin p) (Fin p) ℝ).det ≠ 0} :=
    isOpen_ne.preimage ((contDiff_det_symm (k := 0) |> contDiff_zero.mp).comp hγ.continuous)
  have hzero_mat : Hm * Rm⁻¹ + Rm * D = 0 := by
    ext a b
    have hprod_eq : (fun t : ℝ ↦ ((γ t : Matrix (Fin p) (Fin p) ℝ) *
        (γ t : Matrix (Fin p) (Fin p) ℝ)⁻¹) a b) =ᶠ[𝓝 0]
        fun _ ↦ (1 : Matrix (Fin p) (Fin p) ℝ) a b := by
      filter_upwards [hopen.mem_nhds (by simpa [hγ0] using hdet_ne)] with t ht
      rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ht)]
    have hprod_deriv :=
      (hasDerivAt_const (0 : ℝ) ((1 : Matrix (Fin p) (Fin p) ℝ) a b)).congr_of_eventuallyEq
        hprod_eq
    have hprod_rule : HasDerivAt (fun t : ℝ ↦ ((γ t : Matrix (Fin p) (Fin p) ℝ) *
        (γ t : Matrix (Fin p) (Fin p) ℝ)⁻¹) a b) ((Hm * Rm⁻¹ + Rm * D) a b) 0 := by
      simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
      convert HasDerivAt.sum fun l (_ : l ∈ Finset.univ) ↦ (hlin_entry a l).mul (hD_has l b) using 1
      · ext t; simp
      · exact Finset.sum_congr rfl fun l _ ↦ by simp [hγ0, D, Rm, Hm]
    exact hprod_rule.unique hprod_deriv
  have hD_eq : D = -(Rm⁻¹ * Hm * Rm⁻¹) := by
    have hRD : Rm * D = -(Hm * Rm⁻¹) := eq_neg_of_add_eq_zero_right hzero_mat
    have hinvR := Matrix.nonsing_inv_mul Rm ((Matrix.isUnit_iff_isUnit_det _).mp hR)
    calc
      D = (Rm⁻¹ * Rm) * D := by rw [hinvR, Matrix.one_mul]
      _ = -(Rm⁻¹ * Hm * Rm⁻¹) := by rw [Matrix.mul_assoc, hRD, mul_neg, Matrix.mul_assoc]
  simpa [γ, hD_eq, Rm, Hm] using hD_has i j

private lemma hasDerivAt_finset_prod_one_add_mul {p : ℕ} (μ : Fin p → ℝ) :
    HasDerivAt (fun t : ℝ ↦ ∏ j : Fin p, (1 + t * μ j)) (∑ j : Fin p, μ j) 0 := by
  suffices ∀ s : Finset (Fin p),
      HasDerivAt (fun t : ℝ ↦ ∏ j ∈ s, (1 + t * μ j)) (∑ j ∈ s, μ j) 0 from this Finset.univ
  intro s; induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const (0 : ℝ) (1 : ℝ)
  | insert a s ha ih =>
    have hd_a : HasDerivAt (fun t : ℝ ↦ 1 + t * μ a) (μ a) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (μ a)).const_add (1 : ℝ)
    rw [show (fun t : ℝ ↦ ∏ j ∈ insert a s, (1 + t * μ j)) =
      fun t : ℝ ↦ (1 + t * μ a) * ∏ j ∈ s, (1 + t * μ j) from funext fun _ ↦ Finset.prod_insert ha,
      Finset.sum_insert ha]; exact (hd_a.mul ih).congr_deriv (by simp)

private lemma invSqrt_symmPosDef_props {p : ℕ} {R : symmSubmodule p} (hR : R ∈ symmPosDefSet p) :
    let S : symmSubmodule p := matrixFun (fun u ↦ (Real.sqrt u)⁻¹) R
    S ∈ symmPosDefSet p ∧
      (S : Matrix (Fin p) (Fin p) ℝ) * (R : Matrix (Fin p) (Fin p) ℝ) *
          (S : Matrix (Fin p) (Fin p) ℝ) = 1 ∧
      (S : Matrix (Fin p) (Fin p) ℝ) * (S : Matrix (Fin p) (Fin p) ℝ) =
        (R : Matrix (Fin p) (Fin p) ℝ)⁻¹ := by
  intro S; let Rm : Matrix (Fin p) (Fin p) ℝ := R; let Sm : Matrix (Fin p) (Fin p) ℝ := S
  obtain ⟨Q, hQ, hR_diag⟩ := exists_orthogonal_conj_symmEigenvalues R
  have hpos := mem_symmPosDefSet_iff_symmEigenvalues_pos.mp hR
  let d : Fin p → ℝ := (fun u ↦ (Real.sqrt u)⁻¹) ∘ symmEigenvalues R
  have hS_diag : Sm = Q * Matrix.diagonal d * Qᵀ :=
    matrixFun_eq_orthogonal_conj_diagonal _ R hQ (symmEigenvalues R) hR_diag
  obtain ⟨hQtQ, hQQ⟩ : Qᵀ * Q = 1 ∧ Q * Qᵀ = 1 := Unitary.mem_iff.mp hQ
  have hS_pd : S ∈ symmPosDefSet p := by
    rw [mem_symmPosDefSet_iff_symmEigenvalues_pos]; intro j
    rcases symmEigenvalues_matrixFun_mem_image (fun u ↦ (Real.sqrt u)⁻¹) R j with ⟨_, ⟨i, rfl⟩, h⟩
    rw [← h]; exact inv_pos.mpr (Real.sqrt_pos.mpr (hpos i))
  have hSRS : Sm * Rm * Sm = 1 := by
    have hmid :
        Matrix.diagonal d * Matrix.diagonal (symmEigenvalues R) * Matrix.diagonal d = 1 := by
      rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]; ext i j; by_cases hij : i = j
      · subst hij; simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, d, Function.comp_apply]
        have hsq : Real.sqrt (symmEigenvalues R i) ≠ 0 := (Real.sqrt_pos.mpr (hpos i)).ne'
        calc
          (Real.sqrt (symmEigenvalues R i))⁻¹ * symmEigenvalues R i *
              (Real.sqrt (symmEigenvalues R i))⁻¹ =
            (Real.sqrt (symmEigenvalues R i) * Real.sqrt (symmEigenvalues R i)) *
              ((Real.sqrt (symmEigenvalues R i))⁻¹ * (Real.sqrt (symmEigenvalues R i))⁻¹) := by
            rw [Real.mul_self_sqrt (hpos i).le]; ring
          _ = 1 := by field_simp [hsq]
      · simp [hij]
    calc
      Sm * Rm * Sm = Q * (Matrix.diagonal d * ((Qᵀ * Q) * (Matrix.diagonal (symmEigenvalues R) *
          ((Qᵀ * Q) * (Matrix.diagonal d * Qᵀ))))) := by
        rw [hS_diag]; dsimp [Rm]; rw [hR_diag]; simp only [Matrix.mul_assoc]
      _ = Q * (Matrix.diagonal d * Matrix.diagonal (symmEigenvalues R) * Matrix.diagonal d) * Qᵀ :=
        by rw [hQtQ]; simp only [Matrix.one_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hmid, Matrix.mul_one, hQQ]
  refine ⟨hS_pd, hSRS, (Matrix.inv_eq_right_inv ?_).symm⟩
  rcases hS_pd.isUnit with ⟨uS, huS⟩
  dsimp [Sm, Rm] at hSRS ⊢; rw [← huS] at hSRS ⊢
  calc
    (R : Matrix (Fin p) (Fin p) ℝ) * ((uS : Matrix (Fin p) (Fin p) ℝ) * uS) =
        ((uS⁻¹ : (Matrix (Fin p) (Fin p) ℝ)ˣ) : Matrix (Fin p) (Fin p) ℝ) *
          ((uS : Matrix (Fin p) (Fin p) ℝ) * (R : Matrix (Fin p) (Fin p) ℝ) * uS) * uS := by
      simp [Matrix.mul_assoc]
    _ = 1 := by rw [hSRS, Matrix.mul_one, Units.inv_mul]

private lemma hasDerivAt_log_det_symmPosDef {p : ℕ} {R : symmSubmodule p}
    (hR : R ∈ symmPosDefSet p) (H : symmSubmodule p) :
    HasDerivAt (fun t : ℝ ↦
        Real.log ((R : Matrix (Fin p) (Fin p) ℝ) + t • (H : Matrix (Fin p) (Fin p) ℝ)).det)
      (((R : Matrix (Fin p) (Fin p) ℝ)⁻¹ * (H : Matrix (Fin p) (Fin p) ℝ)).trace) 0 := by
  let Rm : Matrix (Fin p) (Fin p) ℝ := R; let Hm : Matrix (Fin p) (Fin p) ℝ := H
  obtain ⟨_, hSRS, hS2⟩ := invSqrt_symmPosDef_props hR
  set S : Matrix (Fin p) (Fin p) ℝ :=
    (matrixFun (fun u ↦ (Real.sqrt u)⁻¹) R : Matrix (Fin p) (Fin p) ℝ)
  have hS_symm : Sᵀ = S := mem_symmSubmodule_iff.mp (matrixFun _ R).2
  let W : symmSubmodule p := ⟨S * Hm * S, by
    rw [mem_symmSubmodule_iff, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, hS_symm,
      (mem_symmSubmodule_iff.mp H.2).eq, Matrix.mul_assoc]⟩
  obtain ⟨U, hU, hW_diag⟩ := exists_orthogonal_conj_symmEigenvalues W
  have hUtU : Uᵀ * U = 1 := (Unitary.mem_iff.mp hU).1
  have hUU : U * Uᵀ = 1 := (Unitary.mem_iff.mp hU).2
  have hdetS2 : S.det * S.det * Rm.det = 1 := by
    simpa [Matrix.det_mul, mul_comm, mul_left_comm, mul_assoc] using congrArg Matrix.det hSRS
  have hdet_line : ∀ t : ℝ, (Rm + t • Hm).det =
      Rm.det * ∏ j : Fin p, (1 + t * symmEigenvalues W j) := fun t ↦ by
    have h11 : (1 : Matrix (Fin p) (Fin p) ℝ) =
        U * Matrix.diagonal (fun _ ↦ (1 : ℝ)) * Uᵀ := by simp [hUU]
    have hconj_t : S * (Rm + t • Hm) * S =
        U * Matrix.diagonal (fun j ↦ 1 + t * symmEigenvalues W j) * Uᵀ := by
      rw [Matrix.mul_add, Matrix.add_mul, hSRS, Matrix.mul_smul, Matrix.smul_mul]
      change (1 : Matrix (Fin p) (Fin p) ℝ) + t • (W : Matrix (Fin p) (Fin p) ℝ) = _
      rw [hW_diag, h11, ← Matrix.smul_mul, ← Matrix.mul_smul, ← add_mul, ← mul_add]
      congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
    have hdet_conj := congrArg Matrix.det hconj_t
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, mul_right_comm _ _ Uᵀ.det,
      ← Matrix.det_mul U Uᵀ, hUU, Matrix.det_one, one_mul, Matrix.det_diagonal] at hdet_conj
    calc
      (Rm + t • Hm).det = (S.det * S.det * Rm.det) * (Rm + t • Hm).det := by rw [hdetS2, one_mul]
      _ = Rm.det * (S.det * (Rm + t • Hm).det * S.det) := by ring
      _ = Rm.det * ∏ j : Fin p, (1 + t * symmEigenvalues W j) := by rw [hdet_conj]
  have htr_eq : ∑ j : Fin p, symmEigenvalues W j = (Rm⁻¹ * Hm).trace := by
    have hW_tr : (S * Hm * S).trace = ∑ j : Fin p, symmEigenvalues W j := by
      change (W : Matrix (Fin p) (Fin p) ℝ).trace = _
      rw [hW_diag, Matrix.trace_mul_cycle, hUtU, Matrix.one_mul, Matrix.trace_diagonal]
    rw [← hW_tr, Matrix.trace_mul_comm (S * Hm) S, ← Matrix.mul_assoc, hS2]
  have hd_det : HasDerivAt (fun t : ℝ ↦ (Rm + t • Hm).det) (Rm.det * (Rm⁻¹ * Hm).trace) 0 := by
    simp_rw [hdet_line]; rw [← htr_eq]
    exact (hasDerivAt_finset_prod_one_add_mul (symmEigenvalues W)).const_mul _
  simpa [Rm, Hm, mul_div_cancel_left₀ _ hR.det_pos.ne'] using
    hd_det.log (by simpa [Rm] using hR.det_pos.ne')

private lemma dotProduct_mul_symm_eq_trace_vecMulVec {p : ℕ} (v : Fin p → ℝ)
    {M : Matrix (Fin p) (Fin p) ℝ} (hM : Mᵀ = M) :
    v ⬝ᵥ (M *ᵥ v) = (Matrix.vecMulVec v v * M).trace := by
  simp only [dotProduct, Matrix.mulVec, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.vecMulVec_apply]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show M j i = M i j from congrFun (congrFun hM i) j]; ring

/-- Directional derivative of `tmeObjective x` at $R \in \mathcal{S}^{p \times p}_{++}$ along any
symmetric direction $H \in \mathcal{S}^{p \times p}$. -/
theorem matDirDeriv_tmeObjective {p n : ℕ} {x : Fin n → Fin p → ℝ}
    (hx : ∀ i : Fin n, x i ≠ 0) {R : symmSubmodule p} (hR : R ∈ symmPosDefSet p)
    (H : symmSubmodule p) :
    matDirDeriv (tmeObjective x) R H =
      -(((p : ℝ) / (n : ℝ)) * ∑ i : Fin n,
          (x i ⬝ᵥ (((R : Matrix (Fin p) (Fin p) ℝ)⁻¹ * (H : Matrix (Fin p) (Fin p) ℝ) *
              (R : Matrix (Fin p) (Fin p) ℝ)⁻¹) *ᵥ x i)) /
            (x i ⬝ᵥ ((R : Matrix (Fin p) (Fin p) ℝ)⁻¹ *ᵥ x i))) +
        ((R : Matrix (Fin p) (Fin p) ℝ)⁻¹ * (H : Matrix (Fin p) (Fin p) ℝ)).trace := by
  let Rm : Matrix (Fin p) (Fin p) ℝ := R; let Hm : Matrix (Fin p) (Fin p) ℝ := H
  have hd_quad : ∀ i : Fin n, HasDerivAt
      (fun t : ℝ ↦ Real.log (x i ⬝ᵥ ((Rm + t • Hm)⁻¹ *ᵥ x i)))
      (-(x i ⬝ᵥ ((Rm⁻¹ * Hm * Rm⁻¹) *ᵥ x i)) / (x i ⬝ᵥ (Rm⁻¹ *ᵥ x i))) 0 := fun i ↦ by
    have hqf : HasDerivAt (fun t : ℝ ↦ x i ⬝ᵥ ((Rm + t • Hm)⁻¹ *ᵥ x i))
        (-(x i ⬝ᵥ ((Rm⁻¹ * Hm * Rm⁻¹) *ᵥ x i))) 0 := by
      have hinner : ∀ j : Fin p, HasDerivAt
          (fun t : ℝ ↦ ∑ k : Fin p, ((Rm + t • Hm)⁻¹ j k) * x i k)
          (∑ k : Fin p, (-(Rm⁻¹ * Hm * Rm⁻¹) j k) * x i k) 0 := fun j ↦ by
        convert HasDerivAt.sum fun k (_ : k ∈ Finset.univ) ↦
          (hasDerivAt_inv_entry_line_zero hR.isUnit H j k).mul_const (x i k) using 1
        ext t; simp [Rm, Hm]
      convert HasDerivAt.sum fun j (_ : j ∈ Finset.univ) ↦ (hinner j).const_mul (x i j) using 1
      · ext t; simp [dotProduct, Matrix.mulVec]
      · simp [dotProduct, Matrix.mulVec, Finset.sum_neg_distrib]
    simpa only [zero_smul, add_zero] using
      hqf.log (by simpa [Rm] using (dotProduct_inv_mulVec_pos hR (hx i)).ne')
  have hd_sum : HasDerivAt (fun t : ℝ ↦ ∑ i : Fin n, Real.log (x i ⬝ᵥ ((Rm + t • Hm)⁻¹ *ᵥ x i)))
      (∑ i : Fin n, -(x i ⬝ᵥ ((Rm⁻¹ * Hm * Rm⁻¹) *ᵥ x i)) / (x i ⬝ᵥ (Rm⁻¹ *ᵥ x i))) 0 := by
    convert HasDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦ hd_quad i using 1; ext t; simp
  have hd_tot : HasDerivAt (fun t : ℝ ↦ tmeObjective x (R + t • H))
      (((p : ℝ) / (n : ℝ)) *
          (∑ i : Fin n, -(x i ⬝ᵥ ((Rm⁻¹ * Hm * Rm⁻¹) *ᵥ x i)) / (x i ⬝ᵥ (Rm⁻¹ *ᵥ x i))) +
        (Rm⁻¹ * Hm).trace) 0 := by
    convert (hd_sum.const_mul ((p : ℝ) / (n : ℝ))).add (hasDerivAt_log_det_symmPosDef hR H) using 1
    ext t; simp [tmeObjective_def, Rm, Hm]
  rw [matDirDeriv_def, hd_tot.deriv]; congr 1; simp [neg_div, Finset.sum_neg_distrib, Rm, Hm]

/-- Explicit matrix gradient of `tmeObjective x` at $R \in \mathcal{S}^{p \times p}_{++}$:
$\nabla f(R) = R^{-1} - \frac{p}{n} \sum_{i=1}^{n}
\frac{R^{-1} x_i x_i^\top R^{-1}}{x_i^\top R^{-1} x_i}$. -/
theorem matGrad_tmeObjective {p n : ℕ} {x : Fin n → Fin p → ℝ}
    (hx : ∀ i : Fin n, x i ≠ 0) {R : symmSubmodule p} (hR : R ∈ symmPosDefSet p) :
    (matGrad (tmeObjective x) R : Matrix (Fin p) (Fin p) ℝ) =
      (R : Matrix (Fin p) (Fin p) ℝ)⁻¹ - ((p : ℝ) / (n : ℝ)) • ∑ i : Fin n,
        (x i ⬝ᵥ ((R : Matrix (Fin p) (Fin p) ℝ)⁻¹ *ᵥ x i))⁻¹ •
          ((R : Matrix (Fin p) (Fin p) ℝ)⁻¹ * Matrix.vecMulVec (x i) (x i) *
            (R : Matrix (Fin p) (Fin p) ℝ)⁻¹) := by
  let Rm : Matrix (Fin p) (Fin p) ℝ := R
  have hR_inv_symm : (Rm⁻¹)ᵀ = Rm⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, (mem_symmSubmodule_iff.mp R.2).eq]
  have hv_symm : ∀ i : Fin n, (Matrix.vecMulVec (x i) (x i))ᵀ = Matrix.vecMulVec (x i) (x i) :=
    fun i ↦ by ext r s; simp [Matrix.vecMulVec_apply, mul_comm]
  let G_mat : Matrix (Fin p) (Fin p) ℝ := Rm⁻¹ - ((p : ℝ) / (n : ℝ)) •
    ∑ i : Fin n, (x i ⬝ᵥ (Rm⁻¹ *ᵥ x i))⁻¹ • (Rm⁻¹ * Matrix.vecMulVec (x i) (x i) * Rm⁻¹)
  have hG_symm : G_mat ∈ symmSubmodule p := by
    rw [mem_symmSubmodule_iff, Matrix.IsSymm]
    simp only [G_mat, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_sum,
      Matrix.transpose_mul, hR_inv_symm, hv_symm, Matrix.mul_assoc]
  suffices matGrad (tmeObjective x) R = ⟨G_mat, hG_symm⟩ by exact congrArg Subtype.val this
  refine ext_inner_right ℝ fun H ↦ ?_; let Hm : Matrix (Fin p) (Fin p) ℝ := H
  rw [← matDirDeriv_eq_inner_matGrad (differentiableAt_tmeObjective hx hR) H,
    matDirDeriv_tmeObjective hx hR H, submodule_inner_eq_trace]
  change -(((p : ℝ) / (n : ℝ)) * _) + _ = (G_matᵀ * Hm).trace
  rw [(mem_symmSubmodule_iff.mp hG_symm).eq]
  have htrace_G : (G_mat * Hm).trace = (Rm⁻¹ * Hm).trace -
      ((p : ℝ) / (n : ℝ)) * ∑ i : Fin n, (x i ⬝ᵥ (Rm⁻¹ *ᵥ x i))⁻¹ *
        (Rm⁻¹ * Matrix.vecMulVec (x i) (x i) * Rm⁻¹ * Hm).trace := by
    dsimp only [G_mat]
    rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
      Matrix.sum_mul, Matrix.trace_sum]
    congr 2; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  rw [htrace_G]
  have hterm : ∀ i : Fin n, (x i ⬝ᵥ ((Rm⁻¹ * Hm * Rm⁻¹) *ᵥ x i)) / (x i ⬝ᵥ (Rm⁻¹ *ᵥ x i)) =
      (x i ⬝ᵥ (Rm⁻¹ *ᵥ x i))⁻¹ * (Rm⁻¹ * Matrix.vecMulVec (x i) (x i) * Rm⁻¹ * Hm).trace :=
    fun i ↦ by
      have hM_symm : (Rm⁻¹ * Hm * Rm⁻¹)ᵀ = Rm⁻¹ * Hm * Rm⁻¹ := by
        simp [Matrix.transpose_mul, hR_inv_symm, (mem_symmSubmodule_iff.mp H.2).eq,
          Matrix.mul_assoc, Hm]
      rw [div_eq_inv_mul, dotProduct_mul_symm_eq_trace_vecMulVec (x i) hM_symm]; congr 1
      simpa only [Matrix.mul_assoc] using
        (Matrix.trace_mul_comm Rm⁻¹ (Matrix.vecMulVec (x i) (x i) * Rm⁻¹ * Hm)).symm
  change -(((p : ℝ) / (n : ℝ)) *
      ∑ i : Fin n, (x i ⬝ᵥ ((Rm⁻¹ * Hm * Rm⁻¹) *ᵥ x i)) / (x i ⬝ᵥ (Rm⁻¹ *ᵥ x i))) +
    (Rm⁻¹ * Hm).trace = _
  simp_rw [hterm]; ring

/-- First-order optimality equivalence for Tyler's M-estimator on $\mathcal{S}^{p \times p}_{++}$:
for nonzero data points $x_i \neq 0$ and $R \in \mathcal{S}^{p \times p}_{++}$,
$\nabla f(R) = 0$ if and only if $R$ solves the TME fixed-point equation. -/
theorem matGrad_tmeObjective_eq_zero_iff_isTMESolution {p n : ℕ} {x : Fin n → Fin p → ℝ}
    (hx : ∀ i : Fin n, x i ≠ 0) {R : symmSubmodule p} (hR : R ∈ symmPosDefSet p) :
    matGrad (tmeObjective x) R = 0 ↔ IsTMESolution x R := by
  let Rm : Matrix (Fin p) (Fin p) ℝ := R
  rw [← Subtype.coe_inj, Submodule.coe_zero, matGrad_tmeObjective hx hR, isTMESolution_iff]
  have hdet : IsUnit Rm.det := (Matrix.isUnit_iff_isUnit_det _).mp hR.isUnit
  have hmul_inv := Matrix.mul_nonsing_inv Rm hdet
  have hinv_mul := Matrix.nonsing_inv_mul Rm hdet
  set S : Matrix (Fin p) (Fin p) ℝ :=
    ((p : ℝ) / (n : ℝ)) • ∑ i : Fin n, (x i ⬝ᵥ (Rm⁻¹ *ᵥ x i))⁻¹ • Matrix.vecMulVec (x i) (x i)
  have hfactor : Rm⁻¹ - ((p : ℝ) / (n : ℝ)) •
      ∑ i : Fin n, (x i ⬝ᵥ (Rm⁻¹ *ᵥ x i))⁻¹ • (Rm⁻¹ * Matrix.vecMulVec (x i) (x i) * Rm⁻¹) =
      Rm⁻¹ * (Rm - S) * Rm⁻¹ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, hinv_mul, Matrix.one_mul]; congr 1
    simp only [S, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul,
      Matrix.mul_assoc]
  change Rm⁻¹ - _ = 0 ↔ R ∈ symmPosDefSet p ∧ S - Rm = 0
  rw [hfactor]
  constructor
  · intro h0; refine ⟨hR, ?_⟩
    have h1 := congrArg (fun M ↦ Rm * M * Rm) h0
    have h2 : Rm * (Rm⁻¹ * (Rm - S) * Rm⁻¹) * Rm = Rm - S := by
      calc
        Rm * (Rm⁻¹ * (Rm - S) * Rm⁻¹) * Rm = (Rm * Rm⁻¹) * (Rm - S) * (Rm⁻¹ * Rm) := by
          simp [Matrix.mul_assoc]
        _ = Rm - S := by rw [hmul_inv, hinv_mul]; simp
    simp only [Matrix.mul_zero, Matrix.zero_mul, h2, sub_eq_zero] at h1
    exact sub_eq_zero.mpr h1.symm
  · rintro ⟨_, hS⟩; rw [show Rm - S = 0 from sub_eq_zero.mpr (sub_eq_zero.mp hS).symm]; simp

/-- Every minimizer $R \in \mathcal{S}^{p \times p}_{++}$ of `tmeObjective x` on
$\mathcal{S}^{p \times p}_{++}$ solves the Tyler's M-estimator fixed-point equation. -/
theorem isTMESolution_of_isMinOn_tmeObjective {p n : ℕ} {x : Fin n → Fin p → ℝ}
    (hx : ∀ i : Fin n, x i ≠ 0) {R : symmSubmodule p} (hR : R ∈ symmPosDefSet p)
    (hmin : IsMinOn (tmeObjective x) (symmPosDefSet p) R) : IsTMESolution x R := by
  rw [← matGrad_tmeObjective_eq_zero_iff_isTMESolution hx hR]
  have hfderiv : fderiv ℝ (tmeObjective x) R = 0 :=
    (hmin.isLocalMin ((isOpen_symmPosDefSet p).mem_nhds hR)).fderiv_eq_zero
  refine ext_inner_right ℝ fun H ↦ ?_
  rw [inner_zero_left, ← matDirDeriv_eq_inner_matGrad (differentiableAt_tmeObjective hx hR) H,
    matDirDeriv_eq_fderiv (differentiableAt_tmeObjective hx hR) H, hfderiv, zero_apply]

/-! ### Fair TME Model, Perfectly Fair Covariance Matrices, and Fairness Value -/

/-- Individual $j$-th subgroup Tyler's M-estimator objective
$f_j(R) := \frac{p}{n_j} \sum_{i=1}^{n_j} \log((x_i^j)^\top R^{-1} x_i^j) + \log \det R$. -/
@[expose, nolint defsWithUnderscore]
def subgroupTMEObj {p r : ℕ} {m : Fin r → ℕ} (x : ∀ j : Fin r, Fin (m j) → Fin p → ℝ)
    (j : Fin r) (R : symmSubmodule p) : ℝ := tmeObjective (x j) R

/-- Unfolding identity for `subgroupTMEObj`. -/
theorem subgroupTMEObj_def {p r : ℕ} {m : Fin r → ℕ} (x : ∀ j : Fin r, Fin (m j) → Fin p → ℝ)
    (j : Fin r) (R : symmSubmodule p) : subgroupTMEObj x j R = tmeObjective (x j) R := rfl

/-- Optimal $j$-th subgroup TME value
$f_j^* := \inf \{ f_j(R) \mid R \in \mathcal{S}^{p \times p}_{++} \}$. -/
@[expose, nolint defsWithUnderscore]
def subgroupTMEMin {p r : ℕ} {m : Fin r → ℕ} (x : ∀ j : Fin r, Fin (m j) → Fin p → ℝ)
    (j : Fin r) : ℝ := sInf (subgroupTMEObj x j '' symmPosDefSet p)

/-- Unfolding identity for `subgroupTMEMin`. -/
theorem subgroupTMEMin_def {p r : ℕ} {m : Fin r → ℕ} (x : ∀ j : Fin r, Fin (m j) → Fin p → ℝ)
    (j : Fin r) : subgroupTMEMin x j = sInf (subgroupTMEObj x j '' symmPosDefSet p) := rfl

/-- Subgroup TME error $\mathcal{E}_j(R) := f_j(R) - f_j^*$ for subgroup $j$. -/
@[expose, nolint defsWithUnderscore]
def subgroupTMEError {p r : ℕ} {m : Fin r → ℕ} (x : ∀ j : Fin r, Fin (m j) → Fin p → ℝ)
    (j : Fin r) (R : symmSubmodule p) : ℝ := subgroupTMEObj x j R - subgroupTMEMin x j

/-- Unfolding identity for `subgroupTMEError`. -/
theorem subgroupTMEError_def {p r : ℕ} {m : Fin r → ℕ} (x : ∀ j : Fin r, Fin (m j) → Fin p → ℝ)
    (j : Fin r) (R : symmSubmodule p) :
    subgroupTMEError x j R = subgroupTMEObj x j R - subgroupTMEMin x j := rfl

/-- Nonnegativity of `subgroupTMEError`: when $f_j$ is bounded below on
$\mathcal{S}^{p \times p}_{++}$ and $R \in \mathcal{S}^{p \times p}_{++}$,
$\mathcal{E}_j(R) \ge 0$. -/
theorem subgroupTMEError_nonneg {p r : ℕ} {m : Fin r → ℕ}
    {x : ∀ j : Fin r, Fin (m j) → Fin p → ℝ} {j : Fin r} {R : symmSubmodule p}
    (hR : R ∈ symmPosDefSet p) (hbdd : BddBelow (subgroupTMEObj x j '' symmPosDefSet p)) :
    0 ≤ subgroupTMEError x j R := sub_nonneg.mpr (csInf_le hbdd ⟨R, hR, rfl⟩)

/-- For $R \in \mathcal{S}^{p \times p}_{++}$ with $f_j$ bounded below on
$\mathcal{S}^{p \times p}_{++}$, the subgroup TME error $\mathcal{E}_j(R)$ vanishes if and only if
$R$ minimizes $f_j$ on $\mathcal{S}^{p \times p}_{++}$. -/
theorem subgroupTMEError_eq_zero_iff_isMinOn {p r : ℕ} {m : Fin r → ℕ}
    {x : ∀ j : Fin r, Fin (m j) → Fin p → ℝ} {j : Fin r} {R : symmSubmodule p}
    (hR : R ∈ symmPosDefSet p) (hbdd : BddBelow (subgroupTMEObj x j '' symmPosDefSet p)) :
    subgroupTMEError x j R = 0 ↔ IsMinOn (subgroupTMEObj x j) (symmPosDefSet p) R := by
  rw [subgroupTMEError_def, sub_eq_zero, subgroupTMEMin_def]
  refine ⟨fun heq Y hY ↦ ?_, fun hmin ↦ le_antisymm
    (le_csInf ⟨_, R, hR, rfl⟩ fun _ ⟨Y, hY, hy⟩ ↦ hy ▸ hmin hY) (csInf_le hbdd ⟨R, hR, rfl⟩)⟩
  change subgroupTMEObj x j R ≤ subgroupTMEObj x j Y; rw [heq]; exact csInf_le hbdd ⟨Y, hY, rfl⟩

/-- A positive definite matrix $R_f \in \mathcal{S}^{p \times p}_{++}$ is a perfectly fair
covariance matrix for the multi-subgroup dataset $x$ if all subgroup TME errors coincide:
$\mathcal{E}_i(R_f) = \mathcal{E}_j(R_f)$ for all $i, j$. -/
@[expose, nolint defsWithUnderscore] def IsPerfectlyFairCovMat {p r : ℕ} {m : Fin r → ℕ}
    (x : ∀ j : Fin r, Fin (m j) → Fin p → ℝ) (R_f : symmSubmodule p) : Prop :=
  R_f ∈ symmPosDefSet p ∧ ∀ i j : Fin r, subgroupTMEError x i R_f = subgroupTMEError x j R_f

/-- Unfolding identity for `IsPerfectlyFairCovMat`. -/
theorem isPerfectlyFairCovMat_def {p r : ℕ} {m : Fin r → ℕ}
    (x : ∀ j : Fin r, Fin (m j) → Fin p → ℝ) (R_f : symmSubmodule p) :
    IsPerfectlyFairCovMat x R_f = (R_f ∈ symmPosDefSet p ∧
      ∀ i j : Fin r, subgroupTMEError x i R_f = subgroupTMEError x j R_f) := rfl

/-- Logical characterization of `IsPerfectlyFairCovMat`. -/
@[simp, grind =]
theorem isPerfectlyFairCovMat_iff {p r : ℕ} {m : Fin r → ℕ}
    {x : ∀ j : Fin r, Fin (m j) → Fin p → ℝ} {R_f : symmSubmodule p} :
    IsPerfectlyFairCovMat x R_f ↔ R_f ∈ symmPosDefSet p ∧
      ∀ i j : Fin r, subgroupTMEError x i R_f = subgroupTMEError x j R_f := Iff.rfl

/-- Fairness value $\max_{i, j} |\mathcal{E}_i(R) - \mathcal{E}_j(R)|$ across $r > 0$ subgroups. -/
@[expose, nolint defsWithUnderscore] def fairnessValue {p r : ℕ} [NeZero r] {m : Fin r → ℕ}
    (x : ∀ j : Fin r, Fin (m j) → Fin p → ℝ) (R : symmSubmodule p) : ℝ :=
  (Finset.univ : Finset (Fin r × Fin r)).sup' Finset.univ_nonempty
    (fun ij ↦ |subgroupTMEError x ij.1 R - subgroupTMEError x ij.2 R|)

/-- Unfolding identity for `fairnessValue`. -/
theorem fairnessValue_def {p r : ℕ} [NeZero r] {m : Fin r → ℕ}
    (x : ∀ j : Fin r, Fin (m j) → Fin p → ℝ) (R : symmSubmodule p) :
    fairnessValue x R = (Finset.univ : Finset (Fin r × Fin r)).sup' Finset.univ_nonempty
      (fun ij ↦ |subgroupTMEError x ij.1 R - subgroupTMEError x ij.2 R|) := rfl

/-- Nonnegativity of `fairnessValue`. -/
theorem fairnessValue_nonneg {p r : ℕ} [NeZero r] {m : Fin r → ℕ}
    (x : ∀ j : Fin r, Fin (m j) → Fin p → ℝ) (R : symmSubmodule p) :
    0 ≤ fairnessValue x R := by
  let i₀ : Fin r := ⟨0, NeZero.pos r⟩
  exact le_trans (abs_nonneg _) (Finset.le_sup' (fun ij : Fin r × Fin r ↦
    |subgroupTMEError x ij.1 R - subgroupTMEError x ij.2 R|) (Finset.mem_univ (i₀, i₀)))

/-- A positive definite matrix $R_f \in \mathcal{S}^{p \times p}_{++}$ is perfectly fair if and
only if its fairness value is zero. -/
theorem isPerfectlyFairCovMat_iff_fairnessValue_eq_zero {p r : ℕ} [NeZero r] {m : Fin r → ℕ}
    {x : ∀ j : Fin r, Fin (m j) → Fin p → ℝ} {R_f : symmSubmodule p}
    (hR : R_f ∈ symmPosDefSet p) :
    IsPerfectlyFairCovMat x R_f ↔ fairnessValue x R_f = 0 := by
  rw [isPerfectlyFairCovMat_iff]
  constructor
  · rintro ⟨_, hfair⟩; refine le_antisymm ?_ (fairnessValue_nonneg x R_f)
    rw [fairnessValue_def, Finset.sup'_le_iff]; rintro ⟨i, j⟩ _; simp [hfair i j]
  · intro hfv; refine ⟨hR, fun i j ↦ sub_eq_zero.mp (abs_nonpos_iff.mp ?_)⟩
    rw [← hfv, fairnessValue_def]; exact Finset.le_sup' (fun ij : Fin r × Fin r ↦
      |subgroupTMEError x ij.1 R_f - subgroupTMEError x ij.2 R_f|) (Finset.mem_univ (i, j))

/-- Objective function of the Fair TME optimization problem:
$\mu_1 \sum_{j=1}^{r} \mathcal{E}_j(R) +
\frac{\mu_2}{2} \sum_{1 \le i < j \le r} (\mathcal{E}_i(R) - \mathcal{E}_j(R))^2$. -/
@[expose, nolint defsWithUnderscore] def fairTMEObj {p r : ℕ} (μ₁ μ₂ : ℝ) {m : Fin r → ℕ}
    (x : ∀ j : Fin r, Fin (m j) → Fin p → ℝ) (R : symmSubmodule p) : ℝ :=
  μ₁ * (∑ j : Fin r, subgroupTMEError x j R) + (μ₂ / 2) *
    ∑ ij ∈ (Finset.univ ×ˢ Finset.univ).filter (fun ij : Fin r × Fin r ↦ ij.1 < ij.2),
      (subgroupTMEError x ij.1 R - subgroupTMEError x ij.2 R) ^ 2

/-- Unfolding identity for `fairTMEObj`. -/
theorem fairTMEObj_def {p r : ℕ} (μ₁ μ₂ : ℝ) {m : Fin r → ℕ}
    (x : ∀ j : Fin r, Fin (m j) → Fin p → ℝ) (R : symmSubmodule p) :
    fairTMEObj μ₁ μ₂ x R = μ₁ * (∑ j : Fin r, subgroupTMEError x j R) + (μ₂ / 2) *
      ∑ ij ∈ (Finset.univ ×ˢ Finset.univ).filter (fun ij : Fin r × Fin r ↦ ij.1 < ij.2),
        (subgroupTMEError x ij.1 R - subgroupTMEError x ij.2 R) ^ 2 := rfl

/-- Nonnegativity of `fairTMEObj` on $\mathcal{S}^{p \times p}_{++}$ for $\mu_1, \mu_2 \ge 0$ when
every subgroup TME objective is bounded below on $\mathcal{S}^{p \times p}_{++}$. -/
theorem fairTMEObj_nonneg {p r : ℕ} {μ₁ μ₂ : ℝ} (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂)
    {m : Fin r → ℕ} {x : ∀ j : Fin r, Fin (m j) → Fin p → ℝ}
    (hbdd : ∀ j : Fin r, BddBelow (subgroupTMEObj x j '' symmPosDefSet p))
    {R : symmSubmodule p} (hR : R ∈ symmPosDefSet p) : 0 ≤ fairTMEObj μ₁ μ₂ x R :=
  add_nonneg (mul_nonneg hμ₁ (Finset.sum_nonneg fun j _ ↦ subgroupTMEError_nonneg hR (hbdd j)))
    (mul_nonneg (div_nonneg hμ₂ zero_le_two) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- Zero-objective optimality characterization for `fairTMEObj`: when $\mu_1 > 0$, $\mu_2 > 0$,
and all subgroup TME objectives are bounded below on $\mathcal{S}^{p \times p}_{++}$, a matrix
$R^* \in \mathcal{S}^{p \times p}_{++}$ achieves `fairTMEObj μ₁ μ₂ x R^* = 0` if and only if
$R^*$ is perfectly fair and simultaneously minimizes every subgroup TME objective on
$\mathcal{S}^{p \times p}_{++}$. -/
theorem fairTMEObj_eq_zero_iff {p r : ℕ} {μ₁ μ₂ : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    {m : Fin r → ℕ} {x : ∀ j : Fin r, Fin (m j) → Fin p → ℝ}
    (hbdd : ∀ j : Fin r, BddBelow (subgroupTMEObj x j '' symmPosDefSet p))
    {R_star : symmSubmodule p} (hR : R_star ∈ symmPosDefSet p) :
    fairTMEObj μ₁ μ₂ x R_star = 0 ↔ IsPerfectlyFairCovMat x R_star ∧
      ∀ j : Fin r, IsMinOn (subgroupTMEObj x j) (symmPosDefSet p) R_star := by
  rw [fairTMEObj_def]
  have h1_nn : 0 ≤ μ₁ * ∑ j : Fin r, subgroupTMEError x j R_star :=
    mul_nonneg hμ₁.le (Finset.sum_nonneg fun j _ ↦ subgroupTMEError_nonneg hR (hbdd j))
  have h2_nn : 0 ≤ (μ₂ / 2) *
      ∑ ij ∈ (Finset.univ ×ˢ Finset.univ).filter (fun ij : Fin r × Fin r ↦ ij.1 < ij.2),
        (subgroupTMEError x ij.1 R_star - subgroupTMEError x ij.2 R_star) ^ 2 :=
    mul_nonneg (div_nonneg hμ₂.le zero_le_two) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  constructor
  · intro h0
    have hsum_err : ∑ j : Fin r, subgroupTMEError x j R_star = 0 :=
      (mul_eq_zero.mp (by linarith : μ₁ * ∑ j, subgroupTMEError x j R_star = 0)).resolve_left
        hμ₁.ne'
    have herr0 : ∀ j : Fin r, subgroupTMEError x j R_star = 0 := fun j ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ subgroupTMEError_nonneg hR (hbdd k)).mp
        hsum_err j (Finset.mem_univ j); exact ⟨⟨hR, fun i j ↦ by rw [herr0 i, herr0 j]⟩,
      fun j ↦ (subgroupTMEError_eq_zero_iff_isMinOn hR (hbdd j)).mp (herr0 j)⟩
  · rintro ⟨_, hmin⟩
    have herr0 : ∀ j : Fin r, subgroupTMEError x j R_star = 0 := fun j ↦
      (subgroupTMEError_eq_zero_iff_isMinOn hR (hbdd j)).mpr (hmin j); simp [herr0]

/-! ### Unconstrained Square and Matrix-Exponential Fair TME Reformulations -/

/-- Inverse-variable subgroup TME error
$\hat{\mathcal{E}}_j(Z) := \frac{p}{n_j} \sum_{i=1}^{n_j} \log((x_i^j)^\top Z x_i^j)
- \log \det Z - f_j^*$. -/
@[expose, nolint defsWithUnderscore] def hatSubgroupTMEError {p r : ℕ} {m : Fin r → ℕ}
    (x : ∀ j : Fin r, Fin (m j) → Fin p → ℝ) (j : Fin r) (Z : symmSubmodule p) : ℝ :=
  ((p : ℝ) / (m j : ℝ)) *
    (∑ i : Fin (m j), Real.log (x j i ⬝ᵥ ((Z : Matrix (Fin p) (Fin p) ℝ) *ᵥ x j i))) -
    Real.log (Z : Matrix (Fin p) (Fin p) ℝ).det - subgroupTMEMin x j

/-- Unfolding identity for `hatSubgroupTMEError`. -/
theorem hatSubgroupTMEError_def {p r : ℕ} {m : Fin r → ℕ}
    (x : ∀ j : Fin r, Fin (m j) → Fin p → ℝ) (j : Fin r) (Z : symmSubmodule p) :
    hatSubgroupTMEError x j Z = ((p : ℝ) / (m j : ℝ)) *
      (∑ i : Fin (m j), Real.log (x j i ⬝ᵥ ((Z : Matrix (Fin p) (Fin p) ℝ) *ᵥ x j i))) -
      Real.log (Z : Matrix (Fin p) (Fin p) ℝ).det - subgroupTMEMin x j := rfl

/-- Unconstrained square reformulation objective
$\mu_1 \sum_{j=1}^{r} \hat{\mathcal{E}}_j(U^2) + \frac{\mu_2}{2}
\sum_{1 \le i < j \le r} (\hat{\mathcal{E}}_i(U^2) - \hat{\mathcal{E}}_j(U^2))^2$. -/
@[expose, nolint defsWithUnderscore] def fairTMEUnconSqObj {p r : ℕ} (μ₁ μ₂ : ℝ) {m : Fin r → ℕ}
    (x : ∀ j : Fin r, Fin (m j) → Fin p → ℝ) (U : symmSubmodule p) : ℝ :=
  μ₁ * (∑ j : Fin r, hatSubgroupTMEError x j (symmMatPow 2 U)) + (μ₂ / 2) *
    ∑ ij ∈ (Finset.univ ×ˢ Finset.univ).filter (fun ij : Fin r × Fin r ↦ ij.1 < ij.2),
      (hatSubgroupTMEError x ij.1 (symmMatPow 2 U) -
        hatSubgroupTMEError x ij.2 (symmMatPow 2 U)) ^ 2

/-- Unfolding identity for `fairTMEUnconSqObj`. -/
theorem fairTMEUnconSqObj_def {p r : ℕ} (μ₁ μ₂ : ℝ) {m : Fin r → ℕ}
    (x : ∀ j : Fin r, Fin (m j) → Fin p → ℝ) (U : symmSubmodule p) :
    fairTMEUnconSqObj μ₁ μ₂ x U = μ₁ * (∑ j : Fin r, hatSubgroupTMEError x j (symmMatPow 2 U)) +
      (μ₂ / 2) *
        ∑ ij ∈ (Finset.univ ×ˢ Finset.univ).filter (fun ij : Fin r × Fin r ↦ ij.1 < ij.2),
          (hatSubgroupTMEError x ij.1 (symmMatPow 2 U) -
            hatSubgroupTMEError x ij.2 (symmMatPow 2 U)) ^ 2 := rfl

/-- For every $U \in \mathcal{S}^{p \times p}$, $U^2 \in \mathcal{S}^{p \times p}_{+}$. -/
theorem symmMatPow_two_mem_symmPosSemidefSet {p : ℕ} (U : symmSubmodule p) :
    symmMatPow 2 U ∈ symmPosSemidefSet p := by
  rw [mem_symmPosSemidefSet_iff, coe_symmMatPow, sq]
  have hpos := Matrix.posSemidef_conjTranspose_mul_self (U : Matrix (Fin p) (Fin p) ℝ)
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial, (mem_symmSubmodule_iff.mp U.2).eq] at hpos

/-- For $U \in \mathcal{S}^{p \times p}$, $U^2 \in \mathcal{S}^{p \times p}_{++}$ if and only if
$U$ is nonsingular (`IsUnit`). -/
theorem symmMatPow_two_mem_symmPosDefSet_iff_isUnit {p : ℕ} {U : symmSubmodule p} :
    symmMatPow 2 U ∈ symmPosDefSet p ↔ IsUnit (U : Matrix (Fin p) (Fin p) ℝ) := by
  rw [mem_symmPosDefSet_iff, (symmMatPow_two_mem_symmPosSemidefSet U).posDef_iff_isUnit,
    coe_symmMatPow, Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det, Matrix.det_pow,
    isUnit_pow_iff (by decide : 2 ≠ 0)]

/-- Change-of-variable identity $\hat{\mathcal{E}}_j(R^{-1}) = \mathcal{E}_j(R)$ for all
$R \in \mathcal{S}^{p \times p}_{++}$. -/
theorem hatSubgroupTMEError_symmInv {p r : ℕ} {m : Fin r → ℕ}
    (x : ∀ j : Fin r, Fin (m j) → Fin p → ℝ) (j : Fin r) {R : symmSubmodule p}
    (hR : R ∈ symmPosDefSet p) :
    hatSubgroupTMEError x j (symmInv R) = subgroupTMEError x j R := by
  have hmul : (R : Matrix (Fin p) (Fin p) ℝ).det * ((R : Matrix (Fin p) (Fin p) ℝ)⁻¹).det = 1 := by
    rw [← Matrix.det_mul, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hR.isUnit),
      Matrix.det_one]
  rw [hatSubgroupTMEError_def, subgroupTMEError_def, subgroupTMEObj_def, tmeObjective_def,
    coe_symmInv, eq_inv_of_mul_eq_one_right hmul, Real.log_inv]; ring

/-- On nonsingular symmetric matrices $U \in \mathcal{S}^{p \times p}$, the square reformulation
objective agrees with `fairTMEObj` evaluated at $U^{-2} = (U^2)^{-1}$. -/
theorem fairTMEUnconSqObj_eq_fairTMEObj_inv_sq {p r : ℕ} (μ₁ μ₂ : ℝ) {m : Fin r → ℕ}
    (x : ∀ j : Fin r, Fin (m j) → Fin p → ℝ) {U : symmSubmodule p}
    (hU : IsUnit (U : Matrix (Fin p) (Fin p) ℝ)) :
    fairTMEUnconSqObj μ₁ μ₂ x U = fairTMEObj μ₁ μ₂ x (symmInv (symmMatPow 2 U)) := by
  have hU2_pd : symmMatPow 2 U ∈ symmPosDefSet p :=
    symmMatPow_two_mem_symmPosDefSet_iff_isUnit.mpr hU
  have hR_pd : symmInv (symmMatPow 2 U) ∈ symmPosDefSet p := symmInv_mem_symmPosDefSet hU2_pd
  have hinv_inv : symmInv (symmInv (symmMatPow 2 U)) = symmMatPow 2 U :=
    symmInv_symmInv_of_isUnit hU2_pd.isUnit
  have herr : ∀ j : Fin r, hatSubgroupTMEError x j (symmMatPow 2 U) =
      subgroupTMEError x j (symmInv (symmMatPow 2 U)) := fun j ↦ by
    rw [← hinv_inv, hatSubgroupTMEError_symmInv x j hR_pd, hinv_inv]
  simp only [fairTMEUnconSqObj_def, fairTMEObj_def, herr]

/-- Every $R \in \mathcal{S}^{p \times p}_{++}$ arises as $(U^2)^{-1}$ for an explicit positive
definite (hence nonsingular) symmetric matrix $U = R^{-1/2} \in \mathcal{S}^{p \times p}_{++}$. -/
theorem exists_isUnit_symmInv_symmMatPow_two_eq {p : ℕ} {R : symmSubmodule p}
    (hR : R ∈ symmPosDefSet p) :
    ∃ U ∈ symmPosDefSet p, IsUnit (U : Matrix (Fin p) (Fin p) ℝ) ∧
      symmInv (symmMatPow 2 U) = R := by
  obtain ⟨hS_pd, _, hS2⟩ := invSqrt_symmPosDef_props hR
  refine ⟨matrixFun (fun u ↦ (Real.sqrt u)⁻¹) R, hS_pd, hS_pd.isUnit, ?_⟩
  have hpow : symmMatPow 2 (matrixFun (fun u ↦ (Real.sqrt u)⁻¹) R) = symmInv R := by
    apply Subtype.ext; rw [coe_symmMatPow, sq, coe_symmInv, hS2]
  rw [hpow, symmInv_symmInv_of_isUnit hR.isUnit]

/-- Bidirectional minimization equivalence between the nonsingular square reformulation
`fairTMEUnconSqObj` and `fairTMEObj` on $\mathcal{S}^{p \times p}_{++}$ via
$R^* = (U^*)^{-2} = \mathrm{symmInv}(\mathrm{symmMatPow}\;2\;U^*)$. -/
theorem fairTME_uncon_sq_min_iff {p r : ℕ} (μ₁ μ₂ : ℝ) {m : Fin r → ℕ}
    (x : ∀ j : Fin r, Fin (m j) → Fin p → ℝ) {U_star : symmSubmodule p}
    (hU : IsUnit (U_star : Matrix (Fin p) (Fin p) ℝ)) :
    IsMinOn (fairTMEUnconSqObj μ₁ μ₂ x)
        {U : symmSubmodule p | IsUnit (U : Matrix (Fin p) (Fin p) ℝ)} U_star ↔
      IsMinOn (fairTMEObj μ₁ μ₂ x) (symmPosDefSet p) (symmInv (symmMatPow 2 U_star)) := by
  constructor
  · intro hmin R hR
    obtain ⟨U, _, hU_unit, rfl⟩ := exists_isUnit_symmInv_symmMatPow_two_eq hR
    change fairTMEObj μ₁ μ₂ x (symmInv (symmMatPow 2 U_star)) ≤
      fairTMEObj μ₁ μ₂ x (symmInv (symmMatPow 2 U))
    rw [← fairTMEUnconSqObj_eq_fairTMEObj_inv_sq μ₁ μ₂ x hU,
      ← fairTMEUnconSqObj_eq_fairTMEObj_inv_sq μ₁ μ₂ x hU_unit]; exact hmin hU_unit
  · intro hmin U hU'
    change fairTMEUnconSqObj μ₁ μ₂ x U_star ≤ fairTMEUnconSqObj μ₁ μ₂ x U
    rw [fairTMEUnconSqObj_eq_fairTMEObj_inv_sq μ₁ μ₂ x hU,
      fairTMEUnconSqObj_eq_fairTMEObj_inv_sq μ₁ μ₂ x hU']
    exact hmin (symmInv_mem_symmPosDefSet (symmMatPow_two_mem_symmPosDefSet_iff_isUnit.mpr hU'))

/-- Unconstrained matrix-exponential Fair TME objective
$R \mapsto \mathrm{fairTMEObj}\;\mu_1\;\mu_2\;x\;(e^R)$ on $\mathcal{S}^{p \times p}$. -/
@[expose, nolint defsWithUnderscore] def fairTMEUnconExpObj {p r : ℕ} (μ₁ μ₂ : ℝ) {m : Fin r → ℕ}
    (x : ∀ j : Fin r, Fin (m j) → Fin p → ℝ) (R : symmSubmodule p) : ℝ :=
  fairTMEObj μ₁ μ₂ x (matrixFun Real.exp R)

/-- Unfolding identity for `fairTMEUnconExpObj`. -/
theorem fairTMEUnconExpObj_def {p r : ℕ} (μ₁ μ₂ : ℝ) {m : Fin r → ℕ}
    (x : ∀ j : Fin r, Fin (m j) → Fin p → ℝ) (R : symmSubmodule p) :
    fairTMEUnconExpObj μ₁ μ₂ x R = fairTMEObj μ₁ μ₂ x (matrixFun Real.exp R) := rfl

/-- For every $R \in \mathcal{S}^{p \times p}$, the matrix exponential $e^R$ belongs to
$\mathcal{S}^{p \times p}_{++}$. -/
theorem matrixFun_exp_mem_symmPosDefSet {p : ℕ} (R : symmSubmodule p) :
    matrixFun Real.exp R ∈ symmPosDefSet p :=
  mem_symmPosDefSet_iff_symmEigenvalues_pos.mpr
    (symmEigenvalues_matrixFun_mem_of_forall (I := Set.Ioi 0) Real.exp_pos R)

/-- On $\mathcal{S}^{p \times p}$, `matrixFun Real.log` is a left inverse to
`matrixFun Real.exp`. -/
@[simp, grind =]
theorem matrixFun_log_matrixFun_exp {p : ℕ} (R : symmSubmodule p) :
    matrixFun Real.log (matrixFun Real.exp R) = R := by
  obtain ⟨Q, hQ, hR⟩ := exists_orthogonal_conj_symmEigenvalues R
  have hexp := matrixFun_eq_orthogonal_conj_diagonal Real.exp R hQ (symmEigenvalues R) hR
  have hlog := matrixFun_eq_orthogonal_conj_diagonal Real.log (matrixFun Real.exp R) hQ
    (Real.exp ∘ symmEigenvalues R) hexp
  apply Subtype.ext
  rw [hlog, show Real.log ∘ (Real.exp ∘ symmEigenvalues R) = symmEigenvalues R by
    ext j; simp [Real.log_exp], ← hR]

/-- On $\mathcal{S}^{p \times p}_{++}$, `matrixFun Real.exp` is a right inverse to
`matrixFun Real.log`. -/
theorem matrixFun_exp_matrixFun_log {p : ℕ} {S : symmSubmodule p} (hS : S ∈ symmPosDefSet p) :
    matrixFun Real.exp (matrixFun Real.log S) = S := by
  obtain ⟨Q, hQ, hS_diag⟩ := exists_orthogonal_conj_symmEigenvalues S
  have hpos := mem_symmPosDefSet_iff_symmEigenvalues_pos.mp hS
  have hlog := matrixFun_eq_orthogonal_conj_diagonal Real.log S hQ (symmEigenvalues S) hS_diag
  have hexp := matrixFun_eq_orthogonal_conj_diagonal Real.exp (matrixFun Real.log S) hQ
    (Real.log ∘ symmEigenvalues S) hlog
  apply Subtype.ext
  rw [hexp, show Real.exp ∘ (Real.log ∘ symmEigenvalues S) = symmEigenvalues S by
    ext j; exact Real.exp_log (hpos j), ← hS_diag]

/-- The symmetric matrix exponential `matrixFun Real.exp` maps $\mathcal{S}^{p \times p}$
bijectively onto $\mathcal{S}^{p \times p}_{++}$. -/
theorem bijOn_matrixFun_exp (p : ℕ) :
    Set.BijOn (matrixFun (n := p) Real.exp) Set.univ (symmPosDefSet p) :=
  ⟨fun R _ ↦ matrixFun_exp_mem_symmPosDefSet R,
    fun _ _ _ _ heq ↦ by simpa using congrArg (matrixFun Real.log) heq,
    fun S hS ↦ ⟨matrixFun Real.log S, Set.mem_univ _, matrixFun_exp_matrixFun_log hS⟩⟩

/-- Exact global minimization equivalence between `fairTMEUnconExpObj` over all of
$\mathcal{S}^{p \times p}$ and `fairTMEObj` over $\mathcal{S}^{p \times p}_{++}$. -/
theorem fairTME_uncon_exp_min_iff {p r : ℕ} (μ₁ μ₂ : ℝ) {m : Fin r → ℕ}
    (x : ∀ j : Fin r, Fin (m j) → Fin p → ℝ) (R_star : symmSubmodule p) :
    IsMinOn (fairTMEUnconExpObj μ₁ μ₂ x) Set.univ R_star ↔
      IsMinOn (fairTMEObj μ₁ μ₂ x) (symmPosDefSet p) (matrixFun Real.exp R_star) := by
  constructor
  · intro hmin S hS
    have hle : fairTMEUnconExpObj μ₁ μ₂ x R_star ≤
        fairTMEUnconExpObj μ₁ μ₂ x (matrixFun Real.log S) := hmin (Set.mem_univ _)
    rw [fairTMEUnconExpObj_def, fairTMEUnconExpObj_def, matrixFun_exp_matrixFun_log hS] at hle
    exact hle
  · exact fun hmin R _ ↦ hmin (matrixFun_exp_mem_symmPosDefSet R)

/-- Global minimization existence equivalence between `fairTMEUnconExpObj` on
$\mathcal{S}^{p \times p}$ and `fairTMEUnconSqObj` on nonsingular matrices in
$\mathcal{S}^{p \times p}$. -/
theorem fairTME_uncon_exp_exists_min_iff_sq {p r : ℕ} (μ₁ μ₂ : ℝ) {m : Fin r → ℕ}
    (x : ∀ j : Fin r, Fin (m j) → Fin p → ℝ) :
    (∃ R_exp : symmSubmodule p, IsMinOn (fairTMEUnconExpObj μ₁ μ₂ x) Set.univ R_exp) ↔
      (∃ U_sq : symmSubmodule p, IsUnit (U_sq : Matrix (Fin p) (Fin p) ℝ) ∧
        IsMinOn (fairTMEUnconSqObj μ₁ μ₂ x)
          {U : symmSubmodule p | IsUnit (U : Matrix (Fin p) (Fin p) ℝ)} U_sq) := by
  constructor
  · rintro ⟨R_exp, hmin⟩
    obtain ⟨U_sq, _, hU_unit, hU_eq⟩ :=
      exists_isUnit_symmInv_symmMatPow_two_eq (matrixFun_exp_mem_symmPosDefSet R_exp)
    refine ⟨U_sq, hU_unit, (fairTME_uncon_sq_min_iff μ₁ μ₂ x hU_unit).mpr ?_⟩
    rwa [hU_eq, ← fairTME_uncon_exp_min_iff]
  · rintro ⟨U_sq, hU_unit, hmin_sq⟩
    have hpd : symmInv (symmMatPow 2 U_sq) ∈ symmPosDefSet p :=
      symmInv_mem_symmPosDefSet (symmMatPow_two_mem_symmPosDefSet_iff_isUnit.mpr hU_unit)
    refine ⟨matrixFun Real.log (symmInv (symmMatPow 2 U_sq)), ?_⟩
    rw [fairTME_uncon_exp_min_iff, matrixFun_exp_matrixFun_log hpd]
    exact (fairTME_uncon_sq_min_iff μ₁ μ₂ x hU_unit).mp hmin_sq

/-- `fairTMEObj μ₁ μ₂ x` is $C^k$ at every $R \in \mathcal{S}^{p \times p}_{++}$ when all subgroup
data points $x_j^i$ are nonzero. -/
theorem contDiffAt_fairTMEObj {p r : ℕ} (μ₁ μ₂ : ℝ) {m : Fin r → ℕ}
    {x : ∀ j : Fin r, Fin (m j) → Fin p → ℝ} (hx : ∀ (j : Fin r) (i : Fin (m j)), x j i ≠ 0)
    {R : symmSubmodule p} (hR : R ∈ symmPosDefSet p) {k : WithTop ℕ∞} :
    ContDiffAt ℝ k (fairTMEObj μ₁ μ₂ x) R := by
  have herr : ∀ j : Fin r, ContDiffAt ℝ k (subgroupTMEError x j) R := fun j ↦
    (contDiffAt_tmeObjective (hx j) hR).sub contDiffAt_const
  rw [funext (fairTMEObj_def μ₁ μ₂ x)]
  exact (contDiffAt_const.mul (ContDiffAt.sum fun j _ ↦ herr j)).add
    (contDiffAt_const.mul (ContDiffAt.sum fun ij _ ↦ ((herr ij.1).sub (herr ij.2)).pow 2))

/-- Global $C^2$ smoothness of `fairTMEUnconExpObj` on $\mathcal{S}^{p \times p}$. -/
theorem contDiff_two_fairTMEUnconExpObj {p r : ℕ} (μ₁ μ₂ : ℝ) {m : Fin r → ℕ}
    {x : ∀ j : Fin r, Fin (m j) → Fin p → ℝ} (hx : ∀ (j : Fin r) (i : Fin (m j)), x j i ≠ 0) :
    ContDiff ℝ 2 (fairTMEUnconExpObj μ₁ μ₂ x) :=
  contDiff_iff_contDiffAt.mpr fun R ↦
    (contDiffAt_fairTMEObj μ₁ μ₂ hx (matrixFun_exp_mem_symmPosDefSet R)).comp R
      (contDiff_two_matrixFun Real.contDiff_exp).contDiffAt

private lemma matDirDeriv_congr_eventuallyEq {p : ℕ} {F₁ F₂ : symmSubmodule p → ℝ}
    {Y : symmSubmodule p} (heq : F₁ =ᶠ[𝓝 Y] F₂) (K : symmSubmodule p) :
    matDirDeriv F₁ Y K = matDirDeriv F₂ Y K := by
  rw [matDirDeriv_def, matDirDeriv_def]
  have hcont : ContinuousAt (fun t : ℝ ↦ Y + t • K) 0 := by fun_prop
  exact (heq.comp_tendsto (by simpa using hcont.tendsto :
    Tendsto (fun t : ℝ ↦ Y + t • K) (𝓝 0) (𝓝 Y))).deriv_eq

private lemma matDirDeriv2_congr_eventuallyEq {p : ℕ} {F₁ F₂ : symmSubmodule p → ℝ}
    {Y : symmSubmodule p} (heq : F₁ =ᶠ[𝓝 Y] F₂) (K₁ K₂ : symmSubmodule p) :
    matDirDeriv2 F₁ Y K₁ K₂ = matDirDeriv2 F₂ Y K₁ K₂ := by
  have hgrad_eq : matGrad F₁ =ᶠ[𝓝 Y] matGrad F₂ := by
    obtain ⟨U, hU_sub, hU_open, hYU⟩ := mem_nhds_iff.mp heq
    filter_upwards [hU_open.mem_nhds hYU] with Z hZ; simp only [matGrad_def, gradient]
    rw [(Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU_open.mem_nhds hZ, hU_sub⟩ :
      F₁ =ᶠ[𝓝 Z] F₂).fderiv_eq]
  rw [matDirDeriv2_def, matDirDeriv2_def, matHessian_def, matHessian_def]
  have hcont : ContinuousAt (fun t : ℝ ↦ Y + t • K₁) 0 := by fun_prop
  have hline : (fun t : ℝ ↦ matGrad F₁ (Y + t • K₁)) =ᶠ[𝓝 0]
      fun t : ℝ ↦ matGrad F₂ (Y + t • K₁) :=
    hgrad_eq.comp_tendsto (by simpa using hcont.tendsto)
  rw [hline.deriv_eq]

private lemma exists_global_c2_eq_near_posDef {p r : ℕ} (μ₁ μ₂ : ℝ) {m : Fin r → ℕ}
    {x : ∀ j : Fin r, Fin (m j) → Fin p → ℝ} (hx : ∀ (j : Fin r) (i : Fin (m j)), x j i ≠ 0)
    {Y : symmSubmodule p} (hY : Y ∈ symmPosDefSet p) :
    ∃ F_loc : symmSubmodule p → ℝ, ContDiff ℝ 2 F_loc ∧ F_loc =ᶠ[𝓝 Y] fairTMEObj μ₁ μ₂ x := by
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp (isOpen_symmPosDefSet p) Y hY
  let χ : ContDiffBump Y := ⟨δ / 3, 2 * δ / 3, by positivity, by linarith⟩
  let F_loc : symmSubmodule p → ℝ := fun Z ↦ χ Z * fairTMEObj μ₁ μ₂ x Z
  refine ⟨F_loc, contDiff_iff_contDiffAt.mpr fun Z ↦ ?_, ?_⟩
  · by_cases hZ : Z ∈ symmPosDefSet p
    · exact χ.contDiffAt.mul (contDiffAt_fairTMEObj μ₁ μ₂ hx hZ)
    · have hdist : 2 * δ / 3 < dist Z Y := by
        by_contra hle; push Not at hle; exact hZ (hball (Metric.mem_ball.mpr (by linarith)))
      have hopen : IsOpen {W : symmSubmodule p | 2 * δ / 3 < dist W Y} :=
        isOpen_lt continuous_const (continuous_id.dist continuous_const)
      have hzero : F_loc =ᶠ[𝓝 Z] 0 := by
        filter_upwards [hopen.mem_nhds hdist] with W hW
        change χ W * fairTMEObj μ₁ μ₂ x W = 0; rw [χ.zero_of_le_dist (le_of_lt hW), zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq hzero
  · filter_upwards [χ.eventuallyEq_one] with Z hZ; simp [F_loc, hZ]

/-- First- and second-order directional derivative chain rule for `fairTMEUnconExpObj`, deduced
via `chain_rule_first_and_second_order` and `primary_matrix_func_deriv`. -/
theorem fairTMEUnconExpObj_chain_rule {p r : ℕ} (μ₁ μ₂ : ℝ) {m : Fin r → ℕ}
    {x : ∀ j : Fin r, Fin (m j) → Fin p → ℝ} (hx : ∀ (j : Fin r) (i : Fin (m j)), x j i ≠ 0)
    (R H : symmSubmodule p) {Q : Matrix (Fin p) (Fin p) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin p) ℝ) (lam : Fin p → ℝ)
    (hR : (R : Matrix (Fin p) (Fin p) ℝ) = Q * Matrix.diagonal lam * Qᵀ) :
    matDirDeriv (fairTMEUnconExpObj μ₁ μ₂ x) R H =
        matDirDeriv (fairTMEObj μ₁ μ₂ x) (matrixFun Real.exp R)
          (matDirDeriv (matrixFun Real.exp) R H) ∧
      matDirDeriv2 (fairTMEUnconExpObj μ₁ μ₂ x) R H H =
        matDirDeriv2 (fairTMEObj μ₁ μ₂ x) (matrixFun Real.exp R)
            (matDirDeriv (matrixFun Real.exp) R H) (matDirDeriv (matrixFun Real.exp) R H) +
          matDirDeriv (fairTMEObj μ₁ μ₂ x) (matrixFun Real.exp R)
            (vecDirDeriv2 (matrixFun Real.exp) R H) ∧
      ((matDirDeriv (matrixFun Real.exp) R H : symmSubmodule p) : Matrix (Fin p) (Fin p) ℝ) =
        Q * diagFirstDeriv Real.exp lam (Qᵀ * (H : Matrix (Fin p) (Fin p) ℝ) * Q) * Qᵀ ∧
      ((vecDirDeriv2 (matrixFun Real.exp) R H : symmSubmodule p) : Matrix (Fin p) (Fin p) ℝ) =
        (2 : ℝ) •
          (Q * diagSecondDeriv Real.exp lam (Qᵀ * (H : Matrix (Fin p) (Fin p) ℝ) * Q) * Qᵀ) := by
  let G : symmSubmodule p → symmSubmodule p := matrixFun Real.exp
  have hG : ContDiff ℝ 2 G := contDiff_two_matrixFun Real.contDiff_exp
  obtain ⟨F_loc, hF_loc, heq_Y⟩ :=
    exists_global_c2_eq_near_posDef μ₁ μ₂ hx (matrixFun_exp_mem_symmPosDefSet R)
  have heq_R : (F_loc ∘ G) =ᶠ[𝓝 R] fairTMEUnconExpObj μ₁ μ₂ x :=
    heq_Y.comp_tendsto (hG.continuous.continuousAt (x := R))
  obtain ⟨hcr1, hcr2⟩ := chain_rule_first_and_second_order hF_loc hG R H
  obtain ⟨hpm1, hpm2⟩ := primary_matrix_func_deriv Real.contDiff_exp R H hQ lam hR
  exact ⟨by rw [← matDirDeriv_congr_eventuallyEq heq_R H, hcr1,
      matDirDeriv_congr_eventuallyEq heq_Y (matDirDeriv G R H)],
    by rw [← matDirDeriv2_congr_eventuallyEq heq_R H H, hcr2,
      matDirDeriv2_congr_eventuallyEq heq_Y (matDirDeriv G R H) (matDirDeriv G R H),
      matDirDeriv_congr_eventuallyEq heq_Y (vecDirDeriv2 G R H)], hpm1, hpm2⟩

/-! ### Concrete Non-Degenerate Two-Subgroup Fair TME Witness in $\mathbb{R}^2$ -/

/-- Explicit centered two-subgroup dataset in $\mathbb{R}^2$ ($p = 2$, $r = 2$, $n_1 = n_2 = 3$):
subgroup $0$ has samples $(1, 0), (-1/2, 1), (-1/2, -1)$ and subgroup $1$ has samples
$(0, 1), (1, -1/2), (-1, -1/2)$. -/
@[expose, nolint defsWithUnderscore] def witnessDataset : ∀ _ : Fin 2, Fin 3 → Fin 2 → ℝ
  | 0 => ![![1, 0], ![-1 / 2, 1], ![-1 / 2, -1]]
  | 1 => ![![0, 1], ![1, -1 / 2], ![-1, -1 / 2]]

/-- Unfolding identity for `witnessDataset` on subgroup $0$. -/
theorem witnessDataset_zero_def :
    witnessDataset 0 = ![![1, 0], ![-1 / 2, 1], ![-1 / 2, -1]] := rfl

/-- Unfolding identity for `witnessDataset` on subgroup $1$. -/
theorem witnessDataset_one_def :
    witnessDataset 1 = ![![0, 1], ![1, -1 / 2], ![-1, -1 / 2]] := rfl

/-- Both subgroups of `witnessDataset` are centered ($\sum_{i=1}^3 x_i^j = 0$). -/
theorem witnessDataset_centered (j : Fin 2) : ∑ i : Fin 3, witnessDataset j i = 0 := by
  ext k; fin_cases j <;> fin_cases k <;> norm_num [witnessDataset, Fin.sum_univ_three]

/-- Every sample point in `witnessDataset` is nonzero. -/
theorem witnessDataset_ne_zero : ∀ (j : Fin 2) (i : Fin 3), witnessDataset j i ≠ 0
  | 0, 0 => fun h ↦ by have := congrFun h 0; norm_num [witnessDataset] at this
  | 0, 1 => fun h ↦ by have := congrFun h 1; norm_num [witnessDataset] at this
  | 0, 2 => fun h ↦ by have := congrFun h 1; norm_num [witnessDataset] at this
  | 1, 0 => fun h ↦ by have := congrFun h 1; norm_num [witnessDataset] at this
  | 1, 1 => fun h ↦ by have := congrFun h 0; norm_num [witnessDataset] at this
  | 1, 2 => fun h ↦ by have := congrFun h 0; norm_num [witnessDataset] at this

/-- Identity covariance matrix $I_2 \in \mathcal{S}^{2 \times 2}$. -/
@[nolint defsWithUnderscore]
def witnessCovId : symmSubmodule 2 := ⟨1, by simp [mem_symmSubmodule_iff]⟩

/-- Subgroup-$0$ optimal covariance matrix $\mathrm{Diag}(1, 4/3) \in \mathcal{S}^{2 \times 2}$. -/
@[nolint defsWithUnderscore] def witnessCovOpt0 : symmSubmodule 2 :=
  ⟨Matrix.diagonal ![1, 4 / 3], by simp [mem_symmSubmodule_iff]⟩

/-- Subgroup-$1$ optimal covariance matrix $\mathrm{Diag}(4/3, 1) \in \mathcal{S}^{2 \times 2}$. -/
@[nolint defsWithUnderscore] def witnessCovOpt1 : symmSubmodule 2 :=
  ⟨Matrix.diagonal ![4 / 3, 1], by simp [mem_symmSubmodule_iff]⟩

/-- `witnessCovId` belongs to $\mathcal{S}^{2 \times 2}_{++}$. -/
theorem witnessCovId_mem_symmPosDefSet : witnessCovId ∈ symmPosDefSet 2 := Matrix.PosDef.one

/-- `witnessCovOpt0` belongs to $\mathcal{S}^{2 \times 2}_{++}$. -/
theorem witnessCovOpt0_mem_symmPosDefSet : witnessCovOpt0 ∈ symmPosDefSet 2 :=
  Matrix.posDef_diagonal_iff.mpr (Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩)

/-- `witnessCovOpt1` belongs to $\mathcal{S}^{2 \times 2}_{++}$. -/
theorem witnessCovOpt1_mem_symmPosDefSet : witnessCovOpt1 ∈ symmPosDefSet 2 :=
  Matrix.posDef_diagonal_iff.mpr (Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩)

private lemma schur_cubic_nonneg {p₁ p₂ p₃ : ℝ} (h1 : 0 ≤ p₁) (h2 : 0 ≤ p₂) (h3 : 0 ≤ p₃) :
    (p₁ + p₂ + p₃) * (2 * (p₁ * p₂ + p₂ * p₃ + p₃ * p₁) - (p₁ ^ 2 + p₂ ^ 2 + p₃ ^ 2)) ≤
      9 * p₁ * p₂ * p₃ := by
  have sorted : ∀ {x y z : ℝ}, 0 ≤ x → x ≤ y → y ≤ z →
      0 ≤ x * (y - x) * (z - x) + (z - y) ^ 2 * (z + y - x) := fun hx hxy _ ↦
    add_nonneg (mul_nonneg (mul_nonneg hx (sub_nonneg.mpr hxy)) (by linarith))
      (mul_nonneg (sq_nonneg _) (by linarith))
  suffices 0 ≤ 9 * p₁ * p₂ * p₃ -
      (p₁ + p₂ + p₃) * (2 * (p₁ * p₂ + p₂ * p₃ + p₃ * p₁) - (p₁ ^ 2 + p₂ ^ 2 + p₃ ^ 2)) by linarith
  rcases le_total p₁ p₂ with h12 | h21 <;> rcases le_total p₂ p₃ with h23 | h32 <;>
    rcases le_total p₁ p₃ with h13 | h31
  · linarith [sorted h1 h12 h23]
  · obtain ⟨rfl, rfl⟩ : p₁ = p₂ ∧ p₂ = p₃ := ⟨by linarith, by linarith⟩; linarith
  · linarith [sorted h1 h13 h32]
  · linarith [sorted h3 h31 h12]
  · linarith [sorted h2 h21 h13]
  · linarith [sorted h2 h23 h31]
  · obtain ⟨rfl, rfl⟩ : p₁ = p₂ ∧ p₂ = p₃ := ⟨by linarith, by linarith⟩; linarith
  · linarith [sorted h3 h32 h21]

private lemma cubic_amgm_nonneg {p₁ p₂ p₃ : ℝ} (h1 : 0 ≤ p₁) (h2 : 0 ≤ p₂) (h3 : 0 ≤ p₃) :
    27 * (p₁ * p₂ * p₃) ≤ (p₁ + p₂ + p₃) ^ 3 := by
  let s := p₁ + p₂ + p₃; let d := s / 3
  have hd : 0 ≤ d := by positivity
  have h12 : 4 * (p₁ * p₂) ≤ (p₁ + p₂) ^ 2 := by nlinarith [sq_nonneg (p₁ - p₂)]
  have h3d : 4 * (p₃ * d) ≤ (p₃ + d) ^ 2 := by nlinarith [sq_nonneg (p₃ - d)]
  have hmid : 16 * (p₁ * p₂ * p₃ * d) ≤ ((p₁ + p₂) * (p₃ + d)) ^ 2 := by
    nlinarith [mul_le_mul h12 h3d (by positivity) (sq_nonneg _)]
  have hout : 4 * ((p₁ + p₂) * (p₃ + d)) ≤ (p₁ + p₂ + p₃ + d) ^ 2 := by
    nlinarith [sq_nonneg ((p₁ + p₂) - (p₃ + d))]
  have hout2 : 16 * ((p₁ + p₂) * (p₃ + d)) ^ 2 ≤ (p₁ + p₂ + p₃ + d) ^ 4 := by
    nlinarith [mul_le_mul hout hout (by positivity) (sq_nonneg _)]
  have htot : 256 * (p₁ * p₂ * p₃ * (s / 3)) ≤ (4 * s / 3) ^ 4 := by
    calc
      256 * (p₁ * p₂ * p₃ * (s / 3)) = 16 * (16 * (p₁ * p₂ * p₃ * d)) := by dsimp [d]; ring
      _ ≤ 16 * ((p₁ + p₂) * (p₃ + d)) ^ 2 := by linarith
      _ ≤ (p₁ + p₂ + p₃ + d) ^ 4 := hout2
      _ = (4 * s / 3) ^ 4 := by rw [show p₁ + p₂ + p₃ + d = 4 * s / 3 by dsimp [s, d]; ring]
  rcases eq_or_lt_of_le (add_nonneg (add_nonneg h1 h2) h3) with hs0 | hs_pos
  · have hp1 : p₁ = 0 := by linarith
    rw [hp1]; simp only [zero_mul, mul_zero, zero_add, ge_iff_le]; positivity
  · have htot' : (256 / 3 * (p₁ * p₂ * p₃)) * s ≤ (256 / 81 * s ^ 3) * s := by linarith
    have hdiv := le_of_mul_le_mul_right htot' hs_pos; dsimp [s] at hdiv; linarith

private lemma log_four_thirds_le_subgroupTMEObj_zero {R : symmSubmodule 2}
    (hR : R ∈ symmPosDefSet 2) : Real.log (4 / 3) ≤ subgroupTMEObj witnessDataset 0 R := by
  set A : Matrix (Fin 2) (Fin 2) ℝ := (R : Matrix (Fin 2) (Fin 2) ℝ)⁻¹
  have hA : A.PosDef := hR.inv
  have hAsymm : A 1 0 = A 0 1 := by
    have hT : Aᵀ = A := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.isHermitian.eq
    exact congrFun (congrFun hT 0) 1
  let a := A 0 0; let b := A 0 1; let d := A 1 1
  have hp1_pos := dotProduct_inv_mulVec_pos hR (witnessDataset_ne_zero 0 0)
  have hp2_pos := dotProduct_inv_mulVec_pos hR (witnessDataset_ne_zero 0 1)
  have hp3_pos := dotProduct_inv_mulVec_pos hR (witnessDataset_ne_zero 0 2)
  let p₁ := witnessDataset 0 0 ⬝ᵥ (A *ᵥ witnessDataset 0 0)
  let p₂ := witnessDataset 0 1 ⬝ᵥ (A *ᵥ witnessDataset 0 1)
  let p₃ := witnessDataset 0 2 ⬝ᵥ (A *ᵥ witnessDataset 0 2)
  have hp1_eq : p₁ = a := by
    simp [p₁, a, witnessDataset, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  have hp2_eq : p₂ = a / 4 - b + d := by
    simp [p₂, a, b, d, witnessDataset, dotProduct, Matrix.mulVec, Fin.sum_univ_two, hAsymm]; ring
  have hp3_eq : p₃ = a / 4 + b + d := by
    simp [p₃, a, b, d, witnessDataset, dotProduct, Matrix.mulVec, Fin.sum_univ_two, hAsymm]; ring
  have hAdet_eq : A.det = a * d - b ^ 2 := by rw [Matrix.det_fin_two, hAsymm]; dsimp [a, b, d]; ring
  have hAdet_pos : 0 < a * d - b ^ 2 := hAdet_eq ▸ hA.det_pos
  let Δ := 4 * (a * d - b ^ 2)
  have hΔ_eq : Δ = 2 * (p₁ * p₂ + p₂ * p₃ + p₃ * p₁) - (p₁ ^ 2 + p₂ ^ 2 + p₃ ^ 2) := by
    rw [hp1_eq, hp2_eq, hp3_eq]; dsimp [Δ]; ring
  have hschur := hΔ_eq ▸ schur_cubic_nonneg hp1_pos.le hp2_pos.le hp3_pos.le
  have hamgm := cubic_amgm_nonneg hp1_pos.le hp2_pos.le hp3_pos.le
  have hcube := pow_le_pow_left₀ (by dsimp [Δ]; positivity) hschur 3
  have hineq_pow : ((4 / 3 : ℝ) * (a * d - b ^ 2)) ^ 3 ≤ (p₁ * p₂ * p₃) ^ 2 := by
    have hpi_pos : 0 < p₁ * p₂ * p₃ := mul_pos (mul_pos hp1_pos hp2_pos) hp3_pos
    have hstep1 := mul_le_mul_of_nonneg_right hamgm (by dsimp [Δ]; positivity : 0 ≤ Δ ^ 3)
    have hstep2 : 27 * (p₁ * p₂ * p₃) * Δ ^ 3 ≤ 729 * (p₁ * p₂ * p₃) ^ 3 := by
      linarith [show (p₁ + p₂ + p₃) ^ 3 * Δ ^ 3 = ((p₁ + p₂ + p₃) * Δ) ^ 3 by ring,
        show (9 * p₁ * p₂ * p₃) ^ 3 = 729 * (p₁ * p₂ * p₃) ^ 3 by ring]
    have hstep3 : Δ ^ 3 ≤ 27 * (p₁ * p₂ * p₃) ^ 2 :=
      le_of_mul_le_mul_left (by linarith) (by positivity : 0 < 27 * (p₁ * p₂ * p₃))
    dsimp [Δ] at hstep3; linarith
  have hlog_ineq := Real.log_le_log (by positivity) hineq_pow
  rw [Real.log_pow, Real.log_pow, Real.log_mul (by norm_num) hAdet_pos.ne',
    Real.log_mul (mul_pos hp1_pos hp2_pos).ne' hp3_pos.ne',
    Real.log_mul hp1_pos.ne' hp2_pos.ne'] at hlog_ineq
  have hRdet_inv : (R : Matrix (Fin 2) (Fin 2) ℝ).det = (A.det)⁻¹ := eq_inv_of_mul_eq_one_left (by
    rw [← Matrix.det_mul,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hR.isUnit), Matrix.det_one])
  rw [subgroupTMEObj_def, tmeObjective_def, Fin.sum_univ_three, hRdet_inv, hAdet_eq, Real.log_inv]
  change Real.log (4 / 3) ≤ ((2 : ℕ) : ℝ) / ((3 : ℕ) : ℝ) *
    (Real.log p₁ + Real.log p₂ + Real.log p₃) + -Real.log (a * d - b ^ 2)
  change ((3 : ℕ) : ℝ) * (Real.log (4 / 3) + Real.log (a * d - b ^ 2)) ≤
    ((2 : ℕ) : ℝ) * (Real.log p₁ + Real.log p₂ + Real.log p₃) at hlog_ineq
  rw [Nat.cast_ofNat, Nat.cast_ofNat] at hlog_ineq ⊢; linarith

private def swapPermMat : Matrix (Fin 2) (Fin 2) ℝ := fun i j ↦ if i = j then 0 else 1

private lemma swapPermMat_props :
    swapPermMatᵀ = swapPermMat ∧ swapPermMat * swapPermMat = 1 ∧ swapPermMat.det = -1 ∧
      ∀ v : Fin 2 → ℝ, v ᵥ* swapPermMat = swapPermMat *ᵥ v := by
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> rfl,
    by ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [swapPermMat, Matrix.mul_apply, Fin.sum_univ_two],
    by norm_num [swapPermMat, Matrix.det_fin_two], fun v ↦ ?_⟩
  ext k; fin_cases k <;> simp [swapPermMat, Matrix.vecMul, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two]

private def swapSymm (R : symmSubmodule 2) : symmSubmodule 2 :=
  ⟨swapPermMat * (R : Matrix (Fin 2) (Fin 2) ℝ) * swapPermMat, by
    rw [mem_symmSubmodule_iff, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
      swapPermMat_props.1, (mem_symmSubmodule_iff.mp R.2).eq, Matrix.mul_assoc]⟩

private lemma swapSymm_mem_symmPosDefSet {R : symmSubmodule 2} (hR : R ∈ symmPosDefSet 2) :
    swapSymm R ∈ symmPosDefSet 2 := by
  obtain ⟨_, hP2, _, hvM⟩ := swapPermMat_props
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSelfAdjoint.mpr (swapSymm R).2) fun v hv ↦ ?_
  have hPv_ne : swapPermMat *ᵥ v ≠ 0 := fun h0 ↦ hv (by
    simpa [Matrix.mulVec_mulVec, hP2] using congrArg (swapPermMat *ᵥ ·) h0)
  have hqf : v ⬝ᵥ (((swapSymm R : symmSubmodule 2) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v) =
      (swapPermMat *ᵥ v) ⬝ᵥ ((R : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ (swapPermMat *ᵥ v)) := by
    change v ⬝ᵥ ((swapPermMat * (R : Matrix (Fin 2) (Fin 2) ℝ) * swapPermMat) *ᵥ v) = _
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hvM]
  simpa [star_trivial, hqf] using hR.dotProduct_mulVec_pos hPv_ne

private lemma subgroupTMEObj_one_eq_zero_swapSymm {R : symmSubmodule 2}
    (hR : R ∈ symmPosDefSet 2) :
    subgroupTMEObj witnessDataset 1 R = subgroupTMEObj witnessDataset 0 (swapSymm R) := by
  obtain ⟨_, hP2, hPdet, hvM⟩ := swapPermMat_props
  have Rm_unit := (Matrix.isUnit_iff_isUnit_det _).mp hR.isUnit
  have hinv : ((swapSymm R : symmSubmodule 2) : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ =
      swapPermMat * (R : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ * swapPermMat := Matrix.inv_eq_right_inv (by
    calc
      (swapPermMat * (R : Matrix (Fin 2) (Fin 2) ℝ) * swapPermMat) *
          (swapPermMat * (R : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ * swapPermMat)
        = swapPermMat * ((R : Matrix (Fin 2) (Fin 2) ℝ) * (swapPermMat * swapPermMat) *
            (R : Matrix (Fin 2) (Fin 2) ℝ)⁻¹) * swapPermMat := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hP2, Matrix.mul_one, Matrix.mul_nonsing_inv _ Rm_unit, Matrix.mul_one, hP2])
  have hdet : ((swapSymm R : symmSubmodule 2) : Matrix (Fin 2) (Fin 2) ℝ).det =
      (R : Matrix (Fin 2) (Fin 2) ℝ).det := by
    change (swapPermMat * (R : Matrix (Fin 2) (Fin 2) ℝ) * swapPermMat).det = _
    rw [Matrix.det_mul, Matrix.det_mul, hPdet]; ring
  have hvec : ∀ i : Fin 3, swapPermMat *ᵥ witnessDataset 0 i = witnessDataset 1 i := fun i ↦ by
    ext k; fin_cases i <;> fin_cases k <;>
      simp [swapPermMat, witnessDataset, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hqf : ∀ i : Fin 3, witnessDataset 0 i ⬝ᵥ
      ((((swapSymm R : symmSubmodule 2) : Matrix (Fin 2) (Fin 2) ℝ)⁻¹) *ᵥ witnessDataset 0 i) =
      witnessDataset 1 i ⬝ᵥ ((R : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ *ᵥ witnessDataset 1 i) := fun i ↦ by
    rw [hinv, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hvM,
      hvec i]
  simp only [subgroupTMEObj_def, tmeObjective_def, hqf, hdet]

private lemma diag_two_inv {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) :
    (Matrix.diagonal ![α, β])⁻¹ = Matrix.diagonal ![α⁻¹, β⁻¹] := Matrix.inv_eq_right_inv (by
  rw [Matrix.diagonal_mul_diagonal]; ext i j; fin_cases i <;> fin_cases j <;> simp [hα, hβ])

private lemma swapSymm_witnessCovOpt1 : swapSymm witnessCovOpt1 = witnessCovOpt0 := by
  apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [swapSymm, swapPermMat, witnessCovOpt0, witnessCovOpt1, Matrix.mul_apply,
      Fin.sum_univ_two]

/-- Both subgroup TME objectives for `witnessDataset` are bounded below by $\log(4/3)$. -/
theorem bddBelow_witnessDataset (j : Fin 2) :
    BddBelow (subgroupTMEObj witnessDataset j '' symmPosDefSet 2) := by
  refine ⟨Real.log (4 / 3), ?_⟩; rintro _ ⟨R, hR, rfl⟩
  rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl
  · exact log_four_thirds_le_subgroupTMEObj_zero hR
  · rw [subgroupTMEObj_one_eq_zero_swapSymm hR]
    exact log_four_thirds_le_subgroupTMEObj_zero (swapSymm_mem_symmPosDefSet hR)

/-- Evaluation $f_0(\mathrm{Diag}(1, 4/3)) = \log(4/3)$ for `witnessDataset`. -/
theorem subgroupTMEObj_zero_witnessCovOpt0 :
    subgroupTMEObj witnessDataset 0 witnessCovOpt0 = Real.log (4 / 3) := by
  have hinv : (witnessCovOpt0 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ = Matrix.diagonal ![1⁻¹, (4 / 3)⁻¹] :=
    diag_two_inv (by norm_num) (by norm_num)
  have hdet : (witnessCovOpt0 : Matrix (Fin 2) (Fin 2) ℝ).det = 4 / 3 := by
    simp [witnessCovOpt0, Matrix.det_diagonal, Fin.prod_univ_two]
  rw [subgroupTMEObj_def, tmeObjective_def, hinv, hdet, Fin.sum_univ_three]
  have hq : ∀ i : Fin 3,
      witnessDataset 0 i ⬝ᵥ (Matrix.diagonal ![1⁻¹, (4 / 3 : ℝ)⁻¹] *ᵥ witnessDataset 0 i) = 1 :=
    fun i ↦ by
      fin_cases i <;> norm_num [witnessDataset, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  rw [hq 0, hq 1, hq 2]; simp

/-- `witnessCovOpt0` globally minimizes subgroup $0$'s TME objective on
$\mathcal{S}^{2 \times 2}_{++}$. -/
theorem isMinOn_witnessCovOpt0 :
    IsMinOn (subgroupTMEObj witnessDataset 0) (symmPosDefSet 2) witnessCovOpt0 := fun _ hR ↦ by
  change subgroupTMEObj witnessDataset 0 witnessCovOpt0 ≤ _
  rw [subgroupTMEObj_zero_witnessCovOpt0]; exact log_four_thirds_le_subgroupTMEObj_zero hR

/-- `witnessCovOpt1` globally minimizes subgroup $1$'s TME objective on
$\mathcal{S}^{2 \times 2}_{++}$. -/
theorem isMinOn_witnessCovOpt1 :
    IsMinOn (subgroupTMEObj witnessDataset 1) (symmPosDefSet 2) witnessCovOpt1 := fun R hR ↦ by
  change subgroupTMEObj witnessDataset 1 witnessCovOpt1 ≤ _
  rw [subgroupTMEObj_one_eq_zero_swapSymm witnessCovOpt1_mem_symmPosDefSet, swapSymm_witnessCovOpt1,
    subgroupTMEObj_zero_witnessCovOpt0, subgroupTMEObj_one_eq_zero_swapSymm hR]
  exact log_four_thirds_le_subgroupTMEObj_zero (swapSymm_mem_symmPosDefSet hR)

/-- Exact optimal TME value $f_j^* = \log(4/3)$ for both subgroups $j \in \{0, 1\}$. -/
theorem subgroupTMEMin_witnessDataset (j : Fin 2) :
    subgroupTMEMin witnessDataset j = Real.log (4 / 3) := by
  rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl
  · have herr := (subgroupTMEError_eq_zero_iff_isMinOn witnessCovOpt0_mem_symmPosDefSet
      (bddBelow_witnessDataset 0)).mpr isMinOn_witnessCovOpt0
    linarith [subgroupTMEError_def witnessDataset 0 witnessCovOpt0,
      subgroupTMEObj_zero_witnessCovOpt0]
  · have hval1 : subgroupTMEObj witnessDataset 1 witnessCovOpt1 = Real.log (4 / 3) := by
      rw [subgroupTMEObj_one_eq_zero_swapSymm witnessCovOpt1_mem_symmPosDefSet,
        swapSymm_witnessCovOpt1, subgroupTMEObj_zero_witnessCovOpt0]
    have herr := (subgroupTMEError_eq_zero_iff_isMinOn witnessCovOpt1_mem_symmPosDefSet
      (bddBelow_witnessDataset 1)).mpr isMinOn_witnessCovOpt1
    linarith [subgroupTMEError_def witnessDataset 1 witnessCovOpt1]

/-- The identity covariance matrix `witnessCovId` ($I_2$) is perfectly fair for `witnessDataset`. -/
theorem isPerfectlyFairCovMat_witnessCovId :
    IsPerfectlyFairCovMat witnessDataset witnessCovId ∧
      fairnessValue witnessDataset witnessCovId = 0 := by
  have hswap : swapSymm witnessCovId = witnessCovId := by
    apply Subtype.ext; change swapPermMat * 1 * swapPermMat = 1
    rw [Matrix.mul_one, swapPermMat_props.2.1]
  have hobj : subgroupTMEObj witnessDataset 1 witnessCovId =
      subgroupTMEObj witnessDataset 0 witnessCovId := by
    rw [subgroupTMEObj_one_eq_zero_swapSymm witnessCovId_mem_symmPosDefSet, hswap]
  have herr : subgroupTMEError witnessDataset 0 witnessCovId =
      subgroupTMEError witnessDataset 1 witnessCovId := by
    simp only [subgroupTMEError_def, hobj, subgroupTMEMin_witnessDataset]
  have hfair : IsPerfectlyFairCovMat witnessDataset witnessCovId :=
    ⟨witnessCovId_mem_symmPosDefSet, fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [herr]⟩
  exact ⟨hfair,
    (isPerfectlyFairCovMat_iff_fairnessValue_eq_zero witnessCovId_mem_symmPosDefSet).mp hfair⟩

/-- Subgroup $0$'s individual TME minimizer `witnessCovOpt0` is strictly unfair across subgroups. -/
theorem not_isPerfectlyFairCovMat_witnessCovOpt0 :
    0 < fairnessValue witnessDataset witnessCovOpt0 ∧
      ¬ IsPerfectlyFairCovMat witnessDataset witnessCovOpt0 := by
  have herr0 : subgroupTMEError witnessDataset 0 witnessCovOpt0 = 0 :=
    (subgroupTMEError_eq_zero_iff_isMinOn witnessCovOpt0_mem_symmPosDefSet
      (bddBelow_witnessDataset 0)).mpr isMinOn_witnessCovOpt0
  have hinv : (witnessCovOpt0 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ = Matrix.diagonal ![1⁻¹, (4 / 3)⁻¹] :=
    diag_two_inv (by norm_num) (by norm_num)
  have hdet : (witnessCovOpt0 : Matrix (Fin 2) (Fin 2) ℝ).det = 4 / 3 := by
    simp [witnessCovOpt0, Matrix.det_diagonal, Fin.prod_univ_two]
  have hq0 : witnessDataset 1 0 ⬝ᵥ (Matrix.diagonal ![1⁻¹, (4 / 3 : ℝ)⁻¹] *ᵥ witnessDataset 1 0) =
      3 / 4 := by norm_num [witnessDataset, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  have hq : ∀ k : Fin 3, k ≠ 0 →
      witnessDataset 1 k ⬝ᵥ (Matrix.diagonal ![1⁻¹, (4 / 3 : ℝ)⁻¹] *ᵥ witnessDataset 1 k) =
        19 / 16 := fun k hk ↦ by
    fin_cases k <;> simp at hk <;>
      norm_num [witnessDataset, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  have herr1_pos : 0 < subgroupTMEError witnessDataset 1 witnessCovOpt0 := by
    rw [subgroupTMEError_def, subgroupTMEObj_def, tmeObjective_def, hinv, hdet,
      subgroupTMEMin_witnessDataset, Fin.sum_univ_three, hq0, hq 1 (by decide), hq 2 (by decide),
      add_sub_cancel_right]
    rw [← Real.log_mul (by norm_num) (by norm_num), ← Real.log_mul (by norm_num) (by norm_num)]
    exact mul_pos (by norm_num) (Real.log_pos (by norm_num))
  have hfv_pos : 0 < fairnessValue witnessDataset witnessCovOpt0 := by
    have hle := Finset.le_sup' (s := (Finset.univ : Finset (Fin 2 × Fin 2)))
      (f := fun ij ↦ |subgroupTMEError witnessDataset ij.1 witnessCovOpt0 -
        subgroupTMEError witnessDataset ij.2 witnessCovOpt0|) (Finset.mem_univ (1, 0))
    rw [← fairnessValue_def, herr0, sub_zero, abs_of_pos herr1_pos] at hle
    exact lt_of_lt_of_le herr1_pos hle
  exact ⟨hfv_pos, fun hfair ↦ hfv_pos.ne'
    ((isPerfectlyFairCovMat_iff_fairnessValue_eq_zero witnessCovOpt0_mem_symmPosDefSet).mp hfair)⟩

/-- Singular totalization counterexample for `fairTMEUnconSqObj`: on `witnessDataset` with
$(\mu_1, \mu_2) = (1, 0)$, Lean's `Real.log 0 = 0` yields `fairTMEUnconSqObj 1 0 witnessDataset 0 =
-2 * Real.log (4 / 3) < 0`, whereas every nonsingular `U` gives a nonnegative value, so no
`IsUnit U` globally minimizes `fairTMEUnconSqObj 1 0 witnessDataset` over `Set.univ`. -/
theorem fairTME_uncon_sq_singular_totalization_counterexample :
    fairTMEUnconSqObj 1 0 witnessDataset 0 = -2 * Real.log (4 / 3) ∧
      fairTMEUnconSqObj 1 0 witnessDataset 0 < 0 ∧
      (∀ U : symmSubmodule 2, IsUnit (U : Matrix (Fin 2) (Fin 2) ℝ) →
        0 ≤ fairTMEUnconSqObj 1 0 witnessDataset U) ∧
      (∀ U : symmSubmodule 2, IsUnit (U : Matrix (Fin 2) (Fin 2) ℝ) →
        ¬ IsMinOn (fairTMEUnconSqObj 1 0 witnessDataset) Set.univ U) := by
  have hzero : fairTMEUnconSqObj 1 0 witnessDataset 0 = -2 * Real.log (4 / 3) := by
    have hhat : ∀ j : Fin 2, hatSubgroupTMEError witnessDataset j
        (symmMatPow 2 (0 : symmSubmodule 2)) = -Real.log (4 / 3) := fun j ↦ by
      rw [hatSubgroupTMEError_def, coe_symmMatPow, Submodule.coe_zero, sq, Matrix.zero_mul,
        Matrix.det_zero, Real.log_zero, subgroupTMEMin_witnessDataset]
      simp
    simp only [fairTMEUnconSqObj_def, hhat, Fin.sum_univ_two, zero_div, zero_mul, add_zero,
      one_mul]; ring
  have hnonneg : ∀ U : symmSubmodule 2, IsUnit (U : Matrix (Fin 2) (Fin 2) ℝ) →
      0 ≤ fairTMEUnconSqObj 1 0 witnessDataset U := fun U hU ↦ by
    rw [fairTMEUnconSqObj_eq_fairTMEObj_inv_sq 1 0 witnessDataset hU]
    exact fairTMEObj_nonneg zero_le_one le_rfl bddBelow_witnessDataset
      (symmInv_mem_symmPosDefSet (symmMatPow_two_mem_symmPosDefSet_iff_isUnit.mpr hU))
  refine ⟨hzero, by rw [hzero]; linarith [Real.log_pos (by norm_num : (1 : ℝ) < 4 / 3)], hnonneg,
    fun U hU hmin ↦ by
      have h1 : (0 : ℝ) ≤ -2 * Real.log (4 / 3) :=
        hzero ▸ (hnonneg U hU).trans (hmin (Set.mem_univ (0 : symmSubmodule 2)))
      linarith [Real.log_pos (by norm_num : (1 : ℝ) < 4 / 3)]⟩

end Papers.arxiv_2209_01229
end
end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mitchell Black, Ehsan Arabi, Dimitra
   Panagou, "Fixed-Time Parameter Adaptation for Safe Control Synthesis", arXiv:2204.10453 (v2),
   https://arxiv.org/abs/2204.10453. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.ControlBarrier
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.ODE.NagumoViability
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.MetricSpace.Bounded
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.SingularValues

/-!
# Mathematical Preliminaries, Set Invariance, and Identifiability

This module formalizes under standard Lean axioms the linear-algebraic notation, uncertain
control-affine system model, set-invariance and control barrier function (CBF) preliminaries, and
parameter identifiability / persistence-of-excitation concepts from Section 2 of Black, Arabi, and
Panagou, *Fixed-Time Parameter Adaptation for Safe Control Synthesis* (`arXiv:2204.10453v1`).

## Main declarations

- **Norms, spectrum, subspaces, and quadratic energy**: `supNorm`, `onesVec`, `lambdaMin`,
  `lambdaMax`, `lambdaMin_inv_of_posDef`, `lambdaMax_inv_of_posDef`, `nullSpace`, `rowSpace`,
  `rowProj`, `nullProj`, `maxSingularValue`, `minNonzeroSingularValue`,
  `minNonzeroSingularValue_mul_norm_le`, `subspaceEnergy`,
  `norm_sq_div_two_lambdaMax_le_subspaceEnergy`, `subspaceEnergy_le_norm_sq_div_two_lambdaMin`,
  `hasDerivWithinAt_subspaceEnergy_neg_proj`, `subspaceEnergy_starProjection_le_half_inner_inv`.
- **Uncertain system, invariance, CBFs, and identifiability**: `lieDeriv`, `lieDerivMat`,
  `lieDerivCol`, `uncertainField`, `omegaSet`, `paramCoset`, `paramError`,
  `exists_mem_paramCoset_not_mem_omegaSet`, `safeSet`, `safeBoundary`, `safeInterior`,
  `nagumo_controlled_forward_invariance_only_if`, `nagumo_controlled_forward_invariance_iff`,
  `nagumo_sufficiency_counterexample`, `IsExtendedClassK`, `IsControlBarrierFunction`,
  `paramSetDiam`, `HasNonincreasingSupError`, `supNorm_paramError_le_paramSetDiam`,
  `shrunkenBarrier`, `shrunkenSafeSet`, `shrunkenSafeBoundary`, `shrunkenSafeInterior`,
  `IsRaCBFOn`, `IsShrunkenBoundaryViable`, `shrunkenSafeSet_subset_safeSet`,
  `IsIdentifiableAt`, `IsUnidentifiableAt`, `IsPersistentlyExcited`,
  `isUnidentifiableAt_of_nontrivial_nullSpace`,
  `not_isPersistentlyExcited_transpose_of_common_nullVec`.

## Source correspondence

- Source file: `root.tex`, Section `\label{sec: math prelim}`:
  - Notation and `\eqref{uncertain system}`–`\eqref{error dynamics}` (lines 179–203): `supNorm`,
    `onesVec`, `lambdaMin`, `lambdaMax`, `minNonzeroSingularValue`, `maxSingularValue`, `rowSpace`,
    `nullSpace`, `lieDeriv`, `uncertainField`, `omegaSet`, `paramCoset`, `paramError`.
  - `\eqref{set}`–`\label{rmk.safe_sets}` (lines 214–291): `safeSet`, `safeBoundary`,
    `safeInterior`, `nagumo_controlled_forward_invariance_iff`, `IsExtendedClassK`,
    `IsControlBarrierFunction`, `HasNonincreasingSupError`, `paramSetDiam`, `shrunkenBarrier`,
    `shrunkenSafeSet`, `IsRaCBFOn`, `IsShrunkenBoundaryViable`,
    `shrunkenSafeSet_subset_safeSet`.
  - `\label{Def PE}` and Section 2.3 (lines 373–400): `IsIdentifiableAt`, `IsUnidentifiableAt`,
    `IsPersistentlyExcited`, `isUnidentifiableAt_of_nontrivial_nullSpace`,
    `not_isPersistentlyExcited_transpose_of_common_nullVec`.

## Formalization notes

1. **Admissible-set membership in `\eqref{set: Omega}`** (`arXiv:2204.10453v1`, Section 2, line
   202): $\tilde{\theta} \in \mathcal{N}(\Delta(x))$ yields $\hat{\theta} \in \theta^* +
   \mathcal{N}(\Delta(x))$, whereas $\hat{\theta} \in \Omega(x, \theta^*)$ additionally requires
   $\hat{\theta} \in \Theta$ (`mem_omegaSet_of_mem_paramCoset_of_mem`,
   `exists_mem_paramCoset_not_mem_omegaSet`).
2. **Regular-value hypothesis in Nagumo's theorem** (`arXiv:2204.10453v1`, Section 2.1, Lemma 1,
   `\eqref{eq: controlled forward invariance}`): sufficiency requires $\mathrm{d}h(x) \ne 0$ when
   $h(x) = 0$ (`nagumo_controlled_forward_invariance_iff`, `nagumo_sufficiency_counterexample`).
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set Topology
open scoped Matrix NNReal
namespace Papers.arxiv_2204_10453

/-- Finite-dimensional real Euclidean space $\mathbb{R}^d$. -/
abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ## 1. Euclidean and Supremum Norms, All-Ones Vector -/

section Norms
variable {p : ℕ}

/-- Supremum ($\ell_\infty$) norm $\|v\|_\infty$ of $v \in \mathbb{R}^p$. -/
noncomputable def supNorm (v : Euc p) : ℝ := ‖v.ofLp‖
theorem supNorm_def (v : Euc p) : supNorm v = ‖v.ofLp‖ := rfl
@[simp, grind =] theorem supNorm_zero : supNorm (0 : Euc p) = 0 := by simp [supNorm]
theorem supNorm_nonneg (v : Euc p) : 0 ≤ supNorm v := norm_nonneg v.ofLp
@[simp, grind =] theorem supNorm_neg (v : Euc p) : supNorm (-v) = supNorm v := by simp [supNorm]

theorem supNorm_smul (c : ℝ) (v : Euc p) : supNorm (c • v) = |c| * supNorm v := by
  rw [supNorm, WithLp.ofLp_smul, norm_smul, Real.norm_eq_abs, supNorm]
theorem abs_ofLp_le_supNorm (v : Euc p) (i : Fin p) : |v.ofLp i| ≤ supNorm v := by
  rw [supNorm, ← Real.norm_eq_abs]; exact norm_le_pi_norm v.ofLp i
theorem supNorm_le_iff {v : Euc p} {b : ℝ} (hb : 0 ≤ b) :
    supNorm v ≤ b ↔ ∀ i : Fin p, |v.ofLp i| ≤ b := by
  rw [supNorm, pi_norm_le_iff_of_nonneg hb]; simp_rw [Real.norm_eq_abs]
theorem supNorm_le_norm (v : Euc p) : supNorm v ≤ ‖v‖ := by
  rw [supNorm_le_iff (norm_nonneg v)]; intro i
  rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg v), sq_abs, EuclideanSpace.norm_sq_eq]
  simpa only [Real.norm_eq_abs, sq_abs] using
    Finset.single_le_sum (fun j _ ↦ sq_nonneg (v.ofLp j)) (Finset.mem_univ i)

/-- The Euclidean norm on $\mathbb{R}^p$ is at most $\sqrt{p}\,\|v\|_\infty$. -/
theorem norm_le_sqrt_card_mul_supNorm (v : Euc p) : ‖v‖ ≤ Real.sqrt p * supNorm v := by
  refine (sq_le_sq₀ (norm_nonneg v)
    (mul_nonneg (Real.sqrt_nonneg _) (supNorm_nonneg v))).mp ?_
  rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg p)]
  calc ∑ i : Fin p, ‖v.ofLp i‖ ^ 2
      ≤ ∑ _ : Fin p, supNorm v ^ 2 := Finset.sum_le_sum fun i _ ↦ by
        rw [Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_ofLp_le_supNorm v i) 2
    _ = (p : ℝ) * supNorm v ^ 2 := by simp
theorem supNorm_triangle (u v : Euc p) : supNorm (u + v) ≤ supNorm u + supNorm v :=
  norm_add_le u.ofLp v.ofLp
theorem supNorm_sub_comm (u v : Euc p) : supNorm (u - v) = supNorm (v - u) :=
  norm_sub_rev u.ofLp v.ofLp

/-- All-ones vector $\mathbf{1}_{p \times 1} \in \mathbb{R}^p$. -/
def onesVec (p : ℕ) : Euc p := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
theorem onesVec_def (p : ℕ) : onesVec p = WithLp.toLp 2 (fun _ ↦ (1 : ℝ)) := rfl
@[simp, grind =] theorem onesVec_ofLp_apply (i : Fin p) : (onesVec p).ofLp i = 1 := rfl

@[simp, grind =] theorem supNorm_onesVec [NeZero p] : supNorm (onesVec p) = 1 := by
  refine le_antisymm ((supNorm_le_iff zero_le_one).mpr fun _ ↦ by simp) ?_
  simpa using abs_ofLp_le_supNorm (onesVec p) (0 : Fin p)
@[simp, grind =] theorem supNorm_smul_onesVec [NeZero p] (c : ℝ) : supNorm (c • onesVec p) = |c| :=
  by rw [supNorm_smul, supNorm_onesVec, mul_one]

end Norms

/-! ## 2. Minimum and Maximum Eigenvalues of Symmetric and Positive-Definite Matrices -/

section Eigenvalues
variable {p : ℕ}

/-- Minimum eigenvalue $\lambda_{\min}(M)$ of a real symmetric matrix $M$ ($p \ge 1$). -/
noncomputable def lambdaMin [NeZero p] {M : Matrix (Fin p) (Fin p) ℝ} (hM : M.IsHermitian) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty hM.eigenvalues
theorem lambdaMin_def [NeZero p] {M : Matrix (Fin p) (Fin p) ℝ} (hM : M.IsHermitian) :
    lambdaMin hM = Finset.univ.inf' Finset.univ_nonempty hM.eigenvalues := rfl

/-- Maximum eigenvalue $\lambda_{\max}(M)$ of a real symmetric matrix $M$ ($p \ge 1$). -/
noncomputable def lambdaMax [NeZero p] {M : Matrix (Fin p) (Fin p) ℝ} (hM : M.IsHermitian) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty hM.eigenvalues
theorem lambdaMax_def [NeZero p] {M : Matrix (Fin p) (Fin p) ℝ} (hM : M.IsHermitian) :
    lambdaMax hM = Finset.univ.sup' Finset.univ_nonempty hM.eigenvalues := rfl

theorem lambdaMin_le_eigenvalues [NeZero p] {M : Matrix (Fin p) (Fin p) ℝ}
    (hM : M.IsHermitian) (i : Fin p) : lambdaMin hM ≤ hM.eigenvalues i :=
  Finset.inf'_le hM.eigenvalues (Finset.mem_univ i)
theorem eigenvalues_le_lambdaMax [NeZero p] {M : Matrix (Fin p) (Fin p) ℝ}
    (hM : M.IsHermitian) (i : Fin p) : hM.eigenvalues i ≤ lambdaMax hM :=
  Finset.le_sup' hM.eigenvalues (Finset.mem_univ i)
theorem lambdaMin_le_lambdaMax [NeZero p] {M : Matrix (Fin p) (Fin p) ℝ} (hM : M.IsHermitian) :
    lambdaMin hM ≤ lambdaMax hM :=
  (lambdaMin_le_eigenvalues hM 0).trans (eigenvalues_le_lambdaMax hM 0)

private lemma toEuclideanLin_eigenvectorBasis {M : Matrix (Fin p) (Fin p) ℝ}
    (hM : M.IsHermitian) (i : Fin p) :
    M.toEuclideanLin (hM.eigenvectorBasis i) = hM.eigenvalues i • hM.eigenvectorBasis i := by
  apply WithLp.ofLp_injective 2
  simpa only [Matrix.toLpLin_apply, WithLp.ofLp_smul] using hM.mulVec_eigenvectorBasis i
private lemma inner_eq_dotProduct (x y : Euc p) : inner ℝ x y = x.ofLp ⬝ᵥ y.ofLp := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
private lemma inner_toEuclideanLin_eq_dotProduct (M : Matrix (Fin p) (Fin p) ℝ) (x y : Euc p) :
    inner ℝ x (M.toEuclideanLin y) = x.ofLp ⬝ᵥ (M *ᵥ y.ofLp) := Matrix.inner_toEuclideanCLM M x y

/-- Lower Rayleigh–Ritz inequality $\lambda_{\min}(M)\,\|x\|^2 \le \langle x, M x \rangle$. -/
theorem lambdaMin_mul_norm_sq_le_inner [NeZero p] {M : Matrix (Fin p) (Fin p) ℝ}
    (hM : M.IsHermitian) (x : Euc p) : lambdaMin hM * ‖x‖ ^ 2 ≤ inner ℝ x (M.toEuclideanLin x) := by
  have hx : x ∈ hM.eigenvectorBasis.spanIndices Set.univ := by simp
  simpa only [RCLike.re_to_real, real_inner_comm] using
    LinearMap.le_re_inner_of_eigenbasis M.toEuclideanLin hM.eigenvectorBasis
      (toEuclideanLin_eigenvectorBasis hM) (fun i _ ↦ lambdaMin_le_eigenvalues hM i) hx

/-- Upper Rayleigh–Ritz inequality $\langle x, M x \rangle \le \lambda_{\max}(M)\,\|x\|^2$. -/
theorem inner_le_lambdaMax_mul_norm_sq [NeZero p] {M : Matrix (Fin p) (Fin p) ℝ}
    (hM : M.IsHermitian) (x : Euc p) : inner ℝ x (M.toEuclideanLin x) ≤ lambdaMax hM * ‖x‖ ^ 2 := by
  have hx : x ∈ hM.eigenvectorBasis.spanIndices Set.univ := by simp
  simpa only [RCLike.re_to_real, real_inner_comm] using
    LinearMap.re_inner_le_of_eigenbasis M.toEuclideanLin hM.eigenvectorBasis
      (toEuclideanLin_eigenvectorBasis hM) (fun i _ ↦ eigenvalues_le_lambdaMax hM i) hx

private lemma le_lambdaMin_of_forall_inner [NeZero p] {M : Matrix (Fin p) (Fin p) ℝ}
    (hM : M.IsHermitian) {c : ℝ} (hc : ∀ x : Euc p, c * ‖x‖ ^ 2 ≤ inner ℝ x (M.toEuclideanLin x)) :
    c ≤ lambdaMin hM := by
  rw [lambdaMin, Finset.le_inf'_iff]; intro i _
  have hv := hc (hM.eigenvectorBasis i)
  rwa [toEuclideanLin_eigenvectorBasis hM i, inner_smul_right, real_inner_self_eq_norm_sq,
    hM.eigenvectorBasis.orthonormal.1 i, one_pow, mul_one, mul_one] at hv
private lemma lambdaMax_le_of_forall_inner [NeZero p] {M : Matrix (Fin p) (Fin p) ℝ}
    (hM : M.IsHermitian) {c : ℝ} (hc : ∀ x : Euc p, inner ℝ x (M.toEuclideanLin x) ≤ c * ‖x‖ ^ 2) :
    lambdaMax hM ≤ c := by
  rw [lambdaMax, Finset.sup'_le_iff]; intro i _
  have hv := hc (hM.eigenvectorBasis i)
  rwa [toEuclideanLin_eigenvectorBasis hM i, inner_smul_right, real_inner_self_eq_norm_sq,
    hM.eigenvectorBasis.orthonormal.1 i, one_pow, mul_one, mul_one] at hv

theorem lambdaMin_pos_of_posDef [NeZero p] {M : Matrix (Fin p) (Fin p) ℝ} (hM : M.PosDef) :
    0 < lambdaMin hM.isHermitian :=
  (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hM.eigenvalues_pos i
theorem lambdaMax_pos_of_posDef [NeZero p] {M : Matrix (Fin p) (Fin p) ℝ} (hM : M.PosDef) :
    0 < lambdaMax hM.isHermitian :=
  (lambdaMin_pos_of_posDef hM).trans_le (lambdaMin_le_lambdaMax hM.isHermitian)

private lemma inv_toEuclideanLin_comp {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosDef) (x : Euc p) :
    Γ⁻¹.toEuclideanLin (Γ.toEuclideanLin x) = x := by
  apply WithLp.ofLp_injective 2
  have hdet : IsUnit Γ.det := (Matrix.isUnit_iff_isUnit_det Γ).mp hΓ.isUnit
  simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet]

private lemma toEuclideanLin_inv_comp {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosDef) (x : Euc p) :
    Γ.toEuclideanLin (Γ⁻¹.toEuclideanLin x) = x := by
  apply WithLp.ofLp_injective 2
  have hdet : IsUnit Γ.det := (Matrix.isUnit_iff_isUnit_det Γ).mp hΓ.isUnit
  simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet]

private lemma inv_toEuclideanLin_eigenvectorBasis {Γ : Matrix (Fin p) (Fin p) ℝ}
    (hΓ : Γ.PosDef) (i : Fin p) :
    Γ⁻¹.toEuclideanLin (hΓ.isHermitian.eigenvectorBasis i) =
      (hΓ.isHermitian.eigenvalues i)⁻¹ • hΓ.isHermitian.eigenvectorBasis i := by
  have hpos : hΓ.isHermitian.eigenvalues i ≠ 0 := (hΓ.eigenvalues_pos i).ne'
  have h := congrArg Γ⁻¹.toEuclideanLin (toEuclideanLin_eigenvectorBasis hΓ.isHermitian i)
  rw [inv_toEuclideanLin_comp hΓ, map_smul] at h
  calc Γ⁻¹.toEuclideanLin (hΓ.isHermitian.eigenvectorBasis i)
      = (hΓ.isHermitian.eigenvalues i)⁻¹ • (hΓ.isHermitian.eigenvalues i •
          Γ⁻¹.toEuclideanLin (hΓ.isHermitian.eigenvectorBasis i)) := by
        rw [smul_smul, inv_mul_cancel₀ hpos, one_smul]
    _ = (hΓ.isHermitian.eigenvalues i)⁻¹ • hΓ.isHermitian.eigenvectorBasis i := by rw [← h]

/-- $\lambda_{\min}(\Gamma^{-1}) = \lambda_{\max}(\Gamma)^{-1}$ for $\Gamma \succ 0$. -/
theorem lambdaMin_inv_of_posDef [NeZero p] {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosDef) :
    lambdaMin hΓ.inv.isHermitian = (lambdaMax hΓ.isHermitian)⁻¹ := by
  refine le_antisymm ?_ (le_lambdaMin_of_forall_inner hΓ.inv.isHermitian fun x ↦ ?_)
  · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty hΓ.isHermitian.eigenvalues
    have hv := lambdaMin_mul_norm_sq_le_inner hΓ.inv.isHermitian
      (hΓ.isHermitian.eigenvectorBasis i)
    rwa [inv_toEuclideanLin_eigenvectorBasis hΓ i, inner_smul_right, real_inner_self_eq_norm_sq,
      hΓ.isHermitian.eigenvectorBasis.orthonormal.1 i, one_pow, mul_one, mul_one, ← hi,
      ← lambdaMax_def] at hv
  · have hx : x ∈ hΓ.isHermitian.eigenvectorBasis.spanIndices Set.univ := by simp
    simpa only [RCLike.re_to_real, real_inner_comm] using
      LinearMap.le_re_inner_of_eigenbasis Γ⁻¹.toEuclideanLin hΓ.isHermitian.eigenvectorBasis
        (inv_toEuclideanLin_eigenvectorBasis hΓ) (c := (lambdaMax hΓ.isHermitian)⁻¹)
        (fun i _ ↦ inv_anti₀ (hΓ.eigenvalues_pos i) (eigenvalues_le_lambdaMax hΓ.isHermitian i)) hx

/-- $\lambda_{\max}(\Gamma^{-1}) = \lambda_{\min}(\Gamma)^{-1}$ for $\Gamma \succ 0$. -/
theorem lambdaMax_inv_of_posDef [NeZero p] {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosDef) :
    lambdaMax hΓ.inv.isHermitian = (lambdaMin hΓ.isHermitian)⁻¹ := by
  refine le_antisymm (lambdaMax_le_of_forall_inner hΓ.inv.isHermitian fun x ↦ ?_) ?_
  · have hx : x ∈ hΓ.isHermitian.eigenvectorBasis.spanIndices Set.univ := by simp
    simpa only [RCLike.re_to_real, real_inner_comm] using
      LinearMap.re_inner_le_of_eigenbasis Γ⁻¹.toEuclideanLin hΓ.isHermitian.eigenvectorBasis
        (inv_toEuclideanLin_eigenvectorBasis hΓ) (c := (lambdaMin hΓ.isHermitian)⁻¹)
        (fun i _ ↦ inv_anti₀ (lambdaMin_pos_of_posDef hΓ)
          (lambdaMin_le_eigenvalues hΓ.isHermitian i)) hx
  · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty hΓ.isHermitian.eigenvalues
    have hv := inner_le_lambdaMax_mul_norm_sq hΓ.inv.isHermitian
      (hΓ.isHermitian.eigenvectorBasis i)
    rwa [inv_toEuclideanLin_eigenvectorBasis hΓ i, inner_smul_right, real_inner_self_eq_norm_sq,
      hΓ.isHermitian.eigenvectorBasis.orthonormal.1 i, one_pow, mul_one, mul_one, ← hi,
      ← lambdaMin_def] at hv

private lemma toEuclideanLin_diagonal_single (d : Fin p → ℝ) (i : Fin p) :
    (Matrix.diagonal d).toEuclideanLin (EuclideanSpace.single i 1) =
      d i • EuclideanSpace.single i 1 := by
  apply WithLp.ofLp_injective 2; ext j
  simp [Matrix.toLpLin_apply, PiLp.ofLp_single, mul_ite]

private lemma norm_euclidean_single_one (i : Fin p) : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
  simpa only [EuclideanSpace.basisFun_apply] using
    (EuclideanSpace.basisFun (Fin p) ℝ).orthonormal.1 i

/-- Minimum eigenvalue of a real diagonal matrix equals the minimum diagonal entry. -/
theorem lambdaMin_diagonal [NeZero p] (d : Fin p → ℝ)
    (hd : (Matrix.diagonal d).IsHermitian := Matrix.isHermitian_diagonal d) :
    lambdaMin hd = Finset.univ.inf' Finset.univ_nonempty d := by
  refine le_antisymm ?_ (le_lambdaMin_of_forall_inner hd fun x ↦ ?_)
  · rw [Finset.le_inf'_iff]; intro i _
    have hv := lambdaMin_mul_norm_sq_le_inner hd (EuclideanSpace.single i 1)
    rwa [toEuclideanLin_diagonal_single, inner_smul_right, real_inner_self_eq_norm_sq,
      norm_euclidean_single_one, one_pow, mul_one, mul_one] at hv
  · rw [inner_toEuclideanLin_eq_dotProduct, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    simp only [Matrix.mulVec_diagonal, dotProduct, Real.norm_eq_abs, sq_abs]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    calc Finset.univ.inf' Finset.univ_nonempty d * x.ofLp i ^ 2
        ≤ d i * x.ofLp i ^ 2 :=
          mul_le_mul_of_nonneg_right (Finset.inf'_le d (Finset.mem_univ i)) (sq_nonneg _)
      _ = x.ofLp i * (d i * x.ofLp i) := by ring

/-- Maximum eigenvalue of a real diagonal matrix equals the maximum diagonal entry. -/
theorem lambdaMax_diagonal [NeZero p] (d : Fin p → ℝ)
    (hd : (Matrix.diagonal d).IsHermitian := Matrix.isHermitian_diagonal d) :
    lambdaMax hd = Finset.univ.sup' Finset.univ_nonempty d := by
  refine le_antisymm (lambdaMax_le_of_forall_inner hd fun x ↦ ?_) ?_
  · rw [inner_toEuclideanLin_eq_dotProduct, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    simp only [Matrix.mulVec_diagonal, dotProduct, Real.norm_eq_abs, sq_abs]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    calc x.ofLp i * (d i * x.ofLp i) = d i * x.ofLp i ^ 2 := by ring
      _ ≤ Finset.univ.sup' Finset.univ_nonempty d * x.ofLp i ^ 2 :=
          mul_le_mul_of_nonneg_right (Finset.le_sup' d (Finset.mem_univ i)) (sq_nonneg _)
  · rw [Finset.sup'_le_iff]; intro i _
    have hv := inner_le_lambdaMax_mul_norm_sq hd (EuclideanSpace.single i 1)
    rwa [toEuclideanLin_diagonal_single, inner_smul_right, real_inner_self_eq_norm_sq,
      norm_euclidean_single_one, one_pow, mul_one, mul_one] at hv

/-- Quadratic form of `(Matrix.diagonal d)⁻¹` on `c • onesVec p` equals `c ^ 2` times its trace. -/
theorem inner_smul_onesVec_inv_diagonal_eq_trace (d : Fin p → ℝ) (c : ℝ) :
    inner ℝ (c • onesVec p) ((Matrix.diagonal d)⁻¹.toEuclideanLin (c • onesVec p)) =
      c ^ 2 * Matrix.trace (Matrix.diagonal d)⁻¹ := by
  by_cases hdet : IsUnit (Matrix.diagonal d).det
  · have hd_ne : ∀ i, d i ≠ 0 := by
      rw [Matrix.det_diagonal, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff] at hdet
      exact fun i ↦ hdet i (Finset.mem_univ i)
    have hinv : (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun i ↦ (d i)⁻¹) := by
      refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.diagonal_mul_diagonal]
      convert Matrix.diagonal_one (n := Fin p) (α := ℝ) with i
      exact mul_inv_cancel₀ (hd_ne i)
    rw [hinv, inner_toEuclideanLin_eq_dotProduct]
    simp only [Matrix.trace_diagonal, dotProduct, Matrix.mulVec_diagonal, WithLp.ofLp_smul,
      Pi.smul_apply, onesVec_ofLp_apply, smul_eq_mul, mul_one, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · rw [Matrix.nonsing_inv_apply_not_isUnit _ hdet]; simp

end Eigenvalues

/-! ## 3. Rowspace, Nullspace, Singular Values, and Subspace Positive-Definite Energy -/

section SubspacesAndSingularValues
variable {q p : ℕ}

/-- Nullspace $\mathcal{N}(M) \subseteq \mathbb{R}^p$ of $M \in \mathbb{R}^{q \times p}$. -/
noncomputable def nullSpace (M : Matrix (Fin q) (Fin p) ℝ) : Submodule ℝ (Euc p) :=
  LinearMap.ker M.toEuclideanLin
theorem nullSpace_def (M : Matrix (Fin q) (Fin p) ℝ) :
    nullSpace M = LinearMap.ker M.toEuclideanLin := rfl

/-- Rowspace $\mathrm{row}(M) = \mathcal{N}(M)^\perp \subseteq \mathbb{R}^p$. -/
noncomputable def rowSpace (M : Matrix (Fin q) (Fin p) ℝ) : Submodule ℝ (Euc p) := (nullSpace M)ᗮ
theorem rowSpace_def (M : Matrix (Fin q) (Fin p) ℝ) : rowSpace M = (nullSpace M)ᗮ := rfl
@[simp, grind =] theorem mem_nullSpace_iff {M : Matrix (Fin q) (Fin p) ℝ} {x : Euc p} :
    x ∈ nullSpace M ↔ M.toEuclideanLin x = 0 := Iff.rfl

/-- The rowspace $\mathcal{N}(M)^\perp$ coincides with the column range of $M^\top$. -/
theorem rowSpace_eq_range_transpose (M : Matrix (Fin q) (Fin p) ℝ) :
    rowSpace M = LinearMap.range Mᵀ.toEuclideanLin := by
  have hct : Mᴴ = Mᵀ := by ext i j; simp
  have hadj : Mᵀ.toEuclideanLin = LinearMap.adjoint M.toEuclideanLin := by
    rw [← hct, Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  have horth : (LinearMap.range Mᵀ.toEuclideanLin)ᗮ = nullSpace M := by
    ext x; rw [hadj, Submodule.mem_orthogonal, mem_nullSpace_iff]
    refine ⟨fun hx ↦ inner_self_eq_zero (𝕜 := ℝ).mp ?_, ?_⟩
    · have h := hx (LinearMap.adjoint M.toEuclideanLin (M.toEuclideanLin x))
        ⟨M.toEuclideanLin x, rfl⟩
      rwa [LinearMap.adjoint_inner_left] at h
    · rintro hx _ ⟨y, rfl⟩; rw [LinearMap.adjoint_inner_left, hx, inner_zero_right]
  rw [rowSpace, ← horth, Submodule.orthogonal_orthogonal]

/-- Orthogonal projection $P_{\mathrm{row}(M)}$ onto `rowSpace M`. -/
noncomputable def rowProj (M : Matrix (Fin q) (Fin p) ℝ) : Euc p →L[ℝ] Euc p :=
  Submodule.starProjection (rowSpace M)
theorem rowProj_def (M : Matrix (Fin q) (Fin p) ℝ) :
    rowProj M = Submodule.starProjection (rowSpace M) := rfl

/-- Orthogonal projection $P_{\mathcal{N}(M)}$ onto `nullSpace M`. -/
noncomputable def nullProj (M : Matrix (Fin q) (Fin p) ℝ) : Euc p →L[ℝ] Euc p :=
  Submodule.starProjection (nullSpace M)
theorem nullProj_def (M : Matrix (Fin q) (Fin p) ℝ) :
    nullProj M = Submodule.starProjection (nullSpace M) := rfl

/-- Orthogonal decomposition $P_{\mathrm{row}(M)} x + P_{\mathcal{N}(M)} x = x$. -/
theorem rowProj_add_nullProj (M : Matrix (Fin q) (Fin p) ℝ) (x : Euc p) :
    rowProj M x + nullProj M x = x := by
  change (nullSpace M)ᗮ.starProjection x + (nullSpace M).starProjection x = x
  rw [Submodule.starProjection_orthogonal_val, sub_add_cancel]

@[simp] theorem rowProj_mem (M : Matrix (Fin q) (Fin p) ℝ) (x : Euc p) :
    rowProj M x ∈ rowSpace M := Submodule.starProjection_apply_mem _ _
theorem nullProj_mem (M : Matrix (Fin q) (Fin p) ℝ) (x : Euc p) :
    nullProj M x ∈ nullSpace M := Submodule.starProjection_apply_mem _ _
@[simp, grind =] theorem inner_rowProj_nullProj (M : Matrix (Fin q) (Fin p) ℝ) (x : Euc p) :
    inner ℝ (rowProj M x) (nullProj M x) = 0 := by
  rw [real_inner_comm]
  exact (Submodule.mem_orthogonal (nullSpace M) (rowProj M x)).mp
    (rowProj_mem M x) (nullProj M x) (nullProj_mem M x)
@[simp, grind =] theorem toEuclideanLin_nullProj (M : Matrix (Fin q) (Fin p) ℝ) (x : Euc p) :
    M.toEuclideanLin (nullProj M x) = 0 := nullProj_mem M x
@[simp, grind =] theorem toEuclideanLin_rowProj (M : Matrix (Fin q) (Fin p) ℝ) (x : Euc p) :
    M.toEuclideanLin (rowProj M x) = M.toEuclideanLin x := by
  conv_rhs => rw [← rowProj_add_nullProj M x]; rw [map_add, toEuclideanLin_nullProj, add_zero]
@[simp, grind =] theorem rowProj_eq_zero_iff_mem_nullSpace {M : Matrix (Fin q) (Fin p) ℝ}
    {x : Euc p} : rowProj M x = 0 ↔ x ∈ nullSpace M := by
  change (nullSpace M)ᗮ.starProjection x = 0 ↔ x ∈ nullSpace M
  rw [Submodule.starProjection_orthogonal_val, sub_eq_zero, eq_comm,
    Submodule.starProjection_eq_self_iff]
theorem rowSpace_eq_of_nullSpace_eq {q₁ q₂ : ℕ} {M₁ : Matrix (Fin q₁) (Fin p) ℝ}
    {M₂ : Matrix (Fin q₂) (Fin p) ℝ} (h : nullSpace M₁ = nullSpace M₂) :
    rowSpace M₁ = rowSpace M₂ := by simp only [rowSpace, h]
theorem rowProj_eq_of_nullSpace_eq {q₁ q₂ : ℕ} {M₁ : Matrix (Fin q₁) (Fin p) ℝ}
    {M₂ : Matrix (Fin q₂) (Fin p) ℝ} (h : nullSpace M₁ = nullSpace M₂) :
    rowProj M₁ = rowProj M₂ := by simp only [rowProj, rowSpace_eq_of_nullSpace_eq h]

/-- Largest singular value $\sigma_{\max}(M)$ of $M \in \mathbb{R}^{q \times p}$. -/
noncomputable def maxSingularValue (M : Matrix (Fin q) (Fin p) ℝ) : ℝ :=
  M.toEuclideanLin.singularValues 0
theorem maxSingularValue_def (M : Matrix (Fin q) (Fin p) ℝ) :
    maxSingularValue M = M.toEuclideanLin.singularValues 0 := rfl

/-- Minimum nonzero singular value $\underline{\sigma}(M)$ ($0$ when $M = 0$). -/
noncomputable def minNonzeroSingularValue (M : Matrix (Fin q) (Fin p) ℝ) : ℝ :=
  if M = 0 then 0
  else M.toEuclideanLin.singularValues (Module.finrank ℝ (LinearMap.range M.toEuclideanLin) - 1)
theorem minNonzeroSingularValue_def (M : Matrix (Fin q) (Fin p) ℝ) :
    minNonzeroSingularValue M = if M = 0 then 0 else
      M.toEuclideanLin.singularValues (Module.finrank ℝ (LinearMap.range M.toEuclideanLin) - 1) :=
  rfl
theorem minNonzeroSingularValue_nonneg (M : Matrix (Fin q) (Fin p) ℝ) :
    0 ≤ minNonzeroSingularValue M := by
  rw [minNonzeroSingularValue]; split_ifs
  · exact le_rfl
  · exact M.toEuclideanLin.singularValues_nonneg _
theorem maxSingularValue_nonneg (M : Matrix (Fin q) (Fin p) ℝ) : 0 ≤ maxSingularValue M :=
  M.toEuclideanLin.singularValues_nonneg 0

theorem minNonzeroSingularValue_pos_of_ne_zero {M : Matrix (Fin q) (Fin p) ℝ} (hM : M ≠ 0) :
    0 < minNonzeroSingularValue M := by
  rw [minNonzeroSingularValue]; split_ifs with h0
  · exact absurd h0 hM
  · have hlin : M.toEuclideanLin ≠ 0 :=
      (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin q) (n := Fin p)).map_ne_zero_iff.mpr hM
    have hr_ne : Module.finrank ℝ (LinearMap.range M.toEuclideanLin) ≠ 0 := by
      rwa [ne_eq, Submodule.finrank_eq_zero, LinearMap.range_eq_bot]
    exact M.toEuclideanLin.singularValues_pos_iff_lt_finrank_range.mpr
      (Nat.sub_lt (by omega) zero_lt_one)

theorem minNonzeroSingularValue_le_maxSingularValue (M : Matrix (Fin q) (Fin p) ℝ) :
    minNonzeroSingularValue M ≤ maxSingularValue M := by
  rw [minNonzeroSingularValue, maxSingularValue]; split_ifs
  · exact M.toEuclideanLin.singularValues_nonneg 0
  · exact M.toEuclideanLin.singularValues_antitone (Nat.zero_le _)

/-- On `rowSpace M`, `M` stretches norms by at least `minNonzeroSingularValue M`. -/
theorem minNonzeroSingularValue_mul_norm_le {M : Matrix (Fin q) (Fin p) ℝ} {w : Euc p}
    (hw : w ∈ rowSpace M) : minNonzeroSingularValue M * ‖w‖ ≤ ‖M.toEuclideanLin w‖ := by
  rw [minNonzeroSingularValue]; split_ifs with hM
  · simp
  · set A := M.toEuclideanLin
    set r := Module.finrank ℝ (LinearMap.range A)
    have hlin : A ≠ 0 :=
      (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin q) (n := Fin p)).map_ne_zero_iff.mpr hM
    have hr_pos : 0 < r := Nat.pos_of_ne_zero <| by
      rwa [ne_eq, Submodule.finrank_eq_zero, LinearMap.range_eq_bot]
    refine A.singularValues_mul_norm_le_norm_apply ?_
    rw [OrthonormalBasis.mem_spanIndices_iff]; intro i hi
    have hri : r ≤ (i : ℕ) := by simp only [Set.mem_ofPred_eq, not_le] at hi; omega
    have hker : A.rightSingularBasis i ∈ nullSpace M := by
      rw [mem_nullSpace_iff]
      exact A.apply_rightSingularBasis_eq_zero_iff.mpr
        (A.singularValues_eq_zero_iff_le_finrank_range.mpr hri)
    rw [OrthonormalBasis.repr_apply_apply]
    exact (Submodule.mem_orthogonal (nullSpace M) w).mp hw _ hker

/-- Operator-norm upper bound `‖M x‖ ≤ maxSingularValue M * ‖x‖`. -/
theorem norm_toEuclideanLin_le_maxSingularValue (M : Matrix (Fin q) (Fin p) ℝ) (x : Euc p) :
    ‖M.toEuclideanLin x‖ ≤ maxSingularValue M * ‖x‖ :=
  M.toEuclideanLin.norm_apply_le_singularValues_mul_norm <| by
    rw [OrthonormalBasis.mem_spanIndices_iff]; intro i hi; exact absurd (Nat.zero_le (i : ℕ)) hi

/-- Compression $\Gamma_R = P_R \circ \Gamma|_R : R \to R$ of $\Gamma$ to $R$. -/
noncomputable def subspacePosOp (Γ : Matrix (Fin p) (Fin p) ℝ) (R : Submodule ℝ (Euc p)) :
    R →L[ℝ] R := R.orthogonalProjectionOnto ∘L Matrix.toEuclideanCLM (𝕜 := ℝ) Γ ∘L R.subtypeL

private lemma inner_subspacePosOp_eq (Γ : Matrix (Fin p) (Fin p) ℝ)
    (R : Submodule ℝ (Euc p)) (u v : R) :
    inner ℝ u (subspacePosOp Γ R v) = inner ℝ (u : Euc p) (Γ.toEuclideanLin v) := by
  change inner ℝ (u : Euc p) (R.starProjection (Γ.toEuclideanLin v)) = _
  have horth := R.starProjection_inner_eq_zero (Γ.toEuclideanLin v) u u.2
  rw [inner_sub_left, sub_eq_zero] at horth
  rw [real_inner_comm, ← horth, real_inner_comm]

private lemma isSymmetric_subspacePosOp {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosDef)
    (R : Submodule ℝ (Euc p)) : (subspacePosOp Γ R : R →ₗ[ℝ] R).IsSymmetric := fun u v ↦ by
  have hsymm := Matrix.isSymmetric_toEuclideanLin_iff.mpr hΓ.isHermitian
  change inner ℝ (subspacePosOp Γ R u) v = inner ℝ u (subspacePosOp Γ R v)
  rw [real_inner_comm, inner_subspacePosOp_eq, inner_subspacePosOp_eq, real_inner_comm]
  exact hsymm u v

private lemma eq_zero_of_dotProduct_posDef_zero {Γ : Matrix (Fin p) (Fin p) ℝ}
    (hΓ : Γ.PosDef) {x : Fin p → ℝ} (hx : x ⬝ᵥ (Γ *ᵥ x) = 0) : x = 0 := by
  by_contra hne; have hpos := hΓ.re_dotProduct_pos hne; simp [hx] at hpos

private lemma injective_subspacePosOp {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosDef)
    (R : Submodule ℝ (Euc p)) : Function.Injective (subspacePosOp Γ R) := by
  refine LinearMap.ker_eq_bot.mp (Submodule.eq_bot_iff _ |>.mpr fun u hu ↦ ?_)
  have h0 : inner ℝ u (subspacePosOp Γ R u) = 0 := by
    change inner ℝ u ((subspacePosOp Γ R : R →ₗ[ℝ] R) u) = 0
    rw [LinearMap.mem_ker.mp hu, inner_zero_right]
  rw [inner_subspacePosOp_eq, inner_toEuclideanLin_eq_dotProduct] at h0
  exact Subtype.ext (WithLp.ofLp_injective 2 (eq_zero_of_dotProduct_posDef_zero hΓ h0))

/-- Continuous linear equivalence $\Gamma_R : R \simeq_L R$ induced by $\Gamma \succ 0$ on $R$. -/
noncomputable def subspacePosEquiv {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosDef)
    (R : Submodule ℝ (Euc p)) : R ≃L[ℝ] R :=
  (LinearEquiv.ofBijective (subspacePosOp Γ R).toLinearMap (by
    exact ⟨injective_subspacePosOp hΓ R,
      LinearMap.injective_iff_surjective.mp
        (injective_subspacePosOp hΓ R)⟩)).toContinuousLinearEquiv

private lemma subspacePosOp_symm {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosDef)
    (R : Submodule ℝ (Euc p)) (u : R) :
    subspacePosOp Γ R ((subspacePosEquiv hΓ R).symm u) = u :=
  (subspacePosEquiv hΓ R).apply_symm_apply u

private lemma subspacePosEquiv_symm_apply_op {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosDef)
    (R : Submodule ℝ (Euc p)) (u : R) :
    (subspacePosEquiv hΓ R).symm (subspacePosOp Γ R u) = u :=
  (subspacePosEquiv hΓ R).symm_apply_apply u

/-- Subspace quadratic Lyapunov energy
$V_R(w) = \frac{1}{2}\langle P_R w, \Gamma_R^{-1} P_R w \rangle$ for $\Gamma \succ 0$ and
$R \subseteq \mathbb{R}^p$. -/
noncomputable def subspaceEnergy {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosDef)
    (R : Submodule ℝ (Euc p)) (w : Euc p) : ℝ :=
  (1 / 2 : ℝ) * inner ℝ (R.orthogonalProjectionOnto w)
    ((subspacePosEquiv hΓ R).symm (R.orthogonalProjectionOnto w))
theorem subspaceEnergy_def {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosDef)
    (R : Submodule ℝ (Euc p)) (w : Euc p) :
    subspaceEnergy hΓ R w = (1 / 2 : ℝ) * inner ℝ (R.orthogonalProjectionOnto w)
      ((subspacePosEquiv hΓ R).symm (R.orthogonalProjectionOnto w)) := rfl

@[simp, grind =]
theorem subspaceEnergy_zero {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosDef)
    (R : Submodule ℝ (Euc p)) : subspaceEnergy hΓ R 0 = 0 := by simp [subspaceEnergy]

theorem subspaceEnergy_nonneg {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosDef)
    (R : Submodule ℝ (Euc p)) (w : Euc p) : 0 ≤ subspaceEnergy hΓ R w := by
  rw [subspaceEnergy_def]
  set u : R := R.orthogonalProjectionOnto w
  set v : R := (subspacePosEquiv hΓ R).symm u
  have huv : inner ℝ u v = (v : Euc p).ofLp ⬝ᵥ (Γ *ᵥ (v : Euc p).ofLp) := by
    conv_lhs => rw [← subspacePosOp_symm hΓ R u]
    rw [real_inner_comm, inner_subspacePosOp_eq, inner_toEuclideanLin_eq_dotProduct]
  rw [huv]
  exact mul_nonneg (by positivity)
    (by simpa using hΓ.posSemidef.dotProduct_mulVec_nonneg (v : Euc p).ofLp)

theorem subspaceEnergy_eq_zero_iff_of_mem {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosDef)
    (R : Submodule ℝ (Euc p)) {w : Euc p} (hw : w ∈ R) : subspaceEnergy hΓ R w = 0 ↔ w = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ by simp [h]⟩
  rw [subspaceEnergy_def] at h0
  set u : R := R.orthogonalProjectionOnto w
  set v : R := (subspacePosEquiv hΓ R).symm u
  have hv0 : (v : Euc p).ofLp ⬝ᵥ (Γ *ᵥ (v : Euc p).ofLp) = 0 := by
    rw [← inner_toEuclideanLin_eq_dotProduct, ← inner_subspacePosOp_eq, subspacePosOp_symm,
      real_inner_comm]; linarith
  have hv_zero : v = 0 :=
    Subtype.ext (WithLp.ofLp_injective 2 (eq_zero_of_dotProduct_posDef_zero hΓ hv0))
  have hu_zero : u = 0 := by
    calc u = subspacePosOp Γ R v := (subspacePosOp_symm hΓ R u).symm
      _ = 0 := by rw [hv_zero, map_zero]
  have hproj : (u : Euc p) = w := Submodule.starProjection_eq_self_iff.mpr hw
  rw [hu_zero, ZeroMemClass.coe_zero] at hproj; exact hproj.symm

/-- Lower quadratic bound $\|w\|^2 / (2\,\lambda_{\max}(\Gamma)) \le V_R(w)$ for $w \in R$. -/
theorem norm_sq_div_two_lambdaMax_le_subspaceEnergy [NeZero p] {Γ : Matrix (Fin p) (Fin p) ℝ}
    (hΓ : Γ.PosDef) (R : Submodule ℝ (Euc p)) {w : Euc p} (hw : w ∈ R) :
    ‖w‖ ^ 2 / (2 * lambdaMax hΓ.isHermitian) ≤ subspaceEnergy hΓ R w := by
  have hmax_pos : 0 < lambdaMax hΓ.isHermitian := lambdaMax_pos_of_posDef hΓ
  rw [subspaceEnergy_def]
  set u : R := R.orthogonalProjectionOnto w
  set v : R := (subspacePosEquiv hΓ R).symm u
  have hu_norm : ‖u‖ = ‖w‖ := by
    change ‖R.starProjection w‖ = ‖w‖; rw [Submodule.starProjection_eq_self_iff.mpr hw]
  have hsymm := isSymmetric_subspacePosOp hΓ R
  set b := hsymm.eigenvectorBasis rfl
  have hb_eig : ∀ i, (subspacePosOp Γ R : R →ₗ[ℝ] R) (b i) =
      hsymm.eigenvalues rfl i • b i := hsymm.apply_eigenvectorBasis rfl
  have hbi_eq : ∀ i, inner ℝ (b i : Euc p) (Γ.toEuclideanLin (b i)) =
      hsymm.eigenvalues rfl i := fun i ↦ by
    rw [← inner_subspacePosOp_eq]
    change inner ℝ (b i) ((subspacePosOp Γ R : R →ₗ[ℝ] R) (b i)) = _
    rw [hb_eig i, inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, mul_one]
  have hμ_nonneg : ∀ i, 0 ≤ hsymm.eigenvalues rfl i := fun i ↦
    (mul_nonneg (lambdaMin_pos_of_posDef hΓ).le (sq_nonneg _)).trans
      (hbi_eq i ▸ lambdaMin_mul_norm_sq_le_inner hΓ.isHermitian (b i : Euc p))
  have hμ_le : ∀ i, hsymm.eigenvalues rfl i ≤ lambdaMax hΓ.isHermitian := fun i ↦ by
    have h1 := inner_le_lambdaMax_mul_norm_sq hΓ.isHermitian (b i : Euc p)
    have hnorm : ‖(b i : Euc p)‖ = 1 := b.orthonormal.1 i
    rwa [hbi_eq i, hnorm, one_pow, mul_one] at h1
  have hsq : ‖u‖ ^ 2 ≤ lambdaMax hΓ.isHermitian * inner ℝ u v := by
    have huv : u = (subspacePosOp Γ R : R →ₗ[ℝ] R) v := (subspacePosOp_symm hΓ R u).symm
    rw [huv, LinearMap.sq_norm_apply_eq_sum_of_eigenbasis _ b hb_eig v]
    have hsum2 := LinearMap.re_inner_apply_self_eq_sum_of_eigenbasis _ b hb_eig v
    simp only [RCLike.re_to_real] at hsum2
    rw [hsum2, Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
    have hle : hsymm.eigenvalues rfl i ^ 2 ≤
        lambdaMax hΓ.isHermitian * hsymm.eigenvalues rfl i := by
      rw [sq, mul_comm (lambdaMax hΓ.isHermitian)]
      exact mul_le_mul_of_nonneg_left (hμ_le i) (hμ_nonneg i)
    calc hsymm.eigenvalues rfl i ^ 2 * ‖b.repr v i‖ ^ 2
        ≤ (lambdaMax hΓ.isHermitian * hsymm.eigenvalues rfl i) * ‖b.repr v i‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hle (sq_nonneg _)
      _ = lambdaMax hΓ.isHermitian * (hsymm.eigenvalues rfl i * ‖b.repr v i‖ ^ 2) :=
          mul_assoc _ _ _
  rw [← hu_norm, div_le_iff₀ (by positivity)]; linarith

/-- Upper quadratic bound $V_R(w) \le \|w\|^2 / (2\,\lambda_{\min}(\Gamma))$ for $w \in R$. -/
theorem subspaceEnergy_le_norm_sq_div_two_lambdaMin [NeZero p] {Γ : Matrix (Fin p) (Fin p) ℝ}
    (hΓ : Γ.PosDef) (R : Submodule ℝ (Euc p)) {w : Euc p} (hw : w ∈ R) :
    subspaceEnergy hΓ R w ≤ ‖w‖ ^ 2 / (2 * lambdaMin hΓ.isHermitian) := by
  have hmin_pos : 0 < lambdaMin hΓ.isHermitian := lambdaMin_pos_of_posDef hΓ
  rw [subspaceEnergy_def]
  set u : R := R.orthogonalProjectionOnto w
  set v : R := (subspacePosEquiv hΓ R).symm u
  have hu_norm : ‖u‖ = ‖w‖ := by
    change ‖R.starProjection w‖ = ‖w‖; rw [Submodule.starProjection_eq_self_iff.mpr hw]
  have hcoerc : lambdaMin hΓ.isHermitian * ‖v‖ ^ 2 ≤ inner ℝ v u := by
    rw [(subspacePosOp_symm hΓ R u).symm, inner_subspacePosOp_eq]
    exact lambdaMin_mul_norm_sq_le_inner hΓ.isHermitian (v : Euc p)
  have hv_le : lambdaMin hΓ.isHermitian * ‖v‖ ≤ ‖u‖ := by
    rcases eq_or_ne ‖v‖ 0 with hv0 | hv_ne
    · simp [hv0]
    · have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv_ne)
      nlinarith [hcoerc, real_inner_le_norm v u]
  have hinner_le : lambdaMin hΓ.isHermitian * inner ℝ u v ≤ ‖u‖ ^ 2 := by
    calc lambdaMin hΓ.isHermitian * inner ℝ u v
        ≤ lambdaMin hΓ.isHermitian * (‖u‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_left (real_inner_le_norm u v) hmin_pos.le
      _ = ‖u‖ * (lambdaMin hΓ.isHermitian * ‖v‖) := by ring
      _ ≤ ‖u‖ * ‖u‖ := mul_le_mul_of_nonneg_left hv_le (norm_nonneg u)
      _ = ‖u‖ ^ 2 := (sq ‖u‖).symm
  rw [← hu_norm, le_div_iff₀ (by positivity)]; linarith

private lemma isSymmetric_subspacePosEquiv_symm {Γ : Matrix (Fin p) (Fin p) ℝ}
    (hΓ : Γ.PosDef) (R : Submodule ℝ (Euc p)) (u₁ u₂ : R) :
    inner ℝ u₁ ((subspacePosEquiv hΓ R).symm u₂) =
      inner ℝ ((subspacePosEquiv hΓ R).symm u₁) u₂ := by
  set v₁ := (subspacePosEquiv hΓ R).symm u₁
  set v₂ := (subspacePosEquiv hΓ R).symm u₂
  rw [(subspacePosOp_symm hΓ R u₁).symm, (subspacePosOp_symm hΓ R u₂).symm]
  exact isSymmetric_subspacePosOp hΓ R v₁ v₂

/-- Chain rule for `subspaceEnergy` along $\dot{w} = -P_R(\Gamma z)$ when $w(t), z \in R$:
$\frac{\mathrm{d}}{\mathrm{d}\tau} V_R(w(\tau))\big|_{\tau = t} = -\langle w(t), z \rangle$. -/
theorem hasDerivWithinAt_subspaceEnergy_neg_proj {Γ : Matrix (Fin p) (Fin p) ℝ}
    (hΓ : Γ.PosDef) (R : Submodule ℝ (Euc p)) {w : ℝ → Euc p} {z : Euc p} {s : Set ℝ} {t : ℝ}
    (hw : w t ∈ R) (hz : z ∈ R)
    (hderiv : HasDerivWithinAt w (-Submodule.starProjection R (Γ.toEuclideanLin z)) s t) :
    HasDerivWithinAt (fun τ ↦ subspaceEnergy hΓ R (w τ)) (-inner ℝ (w t) z) s t := by
  let P : Euc p →L[ℝ] R := R.orthogonalProjectionOnto
  let Q : Euc p →L[ℝ] R := (subspacePosEquiv hΓ R).symm.toContinuousLinearMap ∘L P
  have hP := P.hasFDerivAt.comp_hasDerivWithinAt t hderiv
  have hQ := Q.hasFDerivAt.comp_hasDerivWithinAt t hderiv
  refine ((hP.inner ℝ hQ).const_mul (1 / 2 : ℝ)).congr_deriv ?_
  have hPz : P (Submodule.starProjection R (Γ.toEuclideanLin z)) = subspacePosOp Γ R ⟨z, hz⟩ := by
    apply Subtype.ext
    change R.starProjection (R.starProjection (Γ.toEuclideanLin z)) =
      R.starProjection (Γ.toEuclideanLin z)
    exact Submodule.starProjection_eq_self_iff.mpr (R.starProjection_apply_mem _)
  have hQz : Q (-Submodule.starProjection R (Γ.toEuclideanLin z)) = -⟨z, hz⟩ := by
    change (subspacePosEquiv hΓ R).symm (P (-Submodule.starProjection R (Γ.toEuclideanLin z))) = _
    rw [map_neg, map_neg, hPz, subspacePosEquiv_symm_apply_op]
  have hsym : inner ℝ (P (-Submodule.starProjection R (Γ.toEuclideanLin z))) (Q (w t)) =
      inner ℝ (P (w t)) (Q (-Submodule.starProjection R (Γ.toEuclideanLin z))) := by
    change inner ℝ (P (-Submodule.starProjection R (Γ.toEuclideanLin z)))
        ((subspacePosEquiv hΓ R).symm (P (w t))) =
      inner ℝ (P (w t))
        ((subspacePosEquiv hΓ R).symm (P (-Submodule.starProjection R (Γ.toEuclideanLin z))))
    rw [isSymmetric_subspacePosEquiv_symm hΓ R, real_inner_comm]
  dsimp only [Function.comp_apply]
  rw [hsym, hQz, inner_neg_right]
  have hwt : (P (w t) : Euc p) = w t := Submodule.starProjection_eq_self_iff.mpr hw
  have hval : inner ℝ (P (w t)) (⟨z, hz⟩ : R) = inner ℝ (w t) z := by
    change inner ℝ (P (w t) : Euc p) z = inner ℝ (w t) z; rw [hwt]
  rw [hval]; ring

/-- When $R$ is $\Gamma$-invariant, `subspaceEnergy` on $R$ agrees with the ambient inverse
quadratic form $\frac{1}{2}\langle w, \Gamma^{-1} w \rangle$. -/
theorem subspaceEnergy_eq_half_inner_inv_of_mapsTo {Γ : Matrix (Fin p) (Fin p) ℝ}
    (hΓ : Γ.PosDef) {R : Submodule ℝ (Euc p)} (hmaps : ∀ u ∈ R, Γ.toEuclideanLin u ∈ R)
    {w : Euc p} (hw : w ∈ R) :
    subspaceEnergy hΓ R w = (1 / 2 : ℝ) * inner ℝ w (Γ⁻¹.toEuclideanLin w) := by
  let L : R →ₗ[ℝ] R :=
    { toFun := fun u ↦ ⟨Γ.toEuclideanLin (u : Euc p), hmaps u u.2⟩
      map_add' := fun u v ↦ Subtype.ext (map_add Γ.toEuclideanLin (u : Euc p) v)
      map_smul' := fun c u ↦ Subtype.ext (map_smul Γ.toEuclideanLin c (u : Euc p)) }
  have hLinj : Function.Injective L := fun u v huv ↦ by
    have h0 := congrArg (fun q : R ↦ (q : Euc p).ofLp) huv
    exact Subtype.ext (WithLp.ofLp_injective 2 (hΓ.mulVec_injective h0))
  obtain ⟨v, hv⟩ := LinearMap.injective_iff_surjective.mp hLinj ⟨w, hw⟩
  have hΓv : Γ.toEuclideanLin v = w := congrArg Subtype.val hv
  have hvinv : (v : Euc p) = Γ⁻¹.toEuclideanLin w := by rw [← hΓv, inv_toEuclideanLin_comp hΓ]
  have hop : subspacePosOp Γ R v = R.orthogonalProjectionOnto w := by
    apply Subtype.ext
    change R.starProjection (Γ.toEuclideanLin v) = R.starProjection w
    rw [hΓv]
  have hsymm : (subspacePosEquiv hΓ R).symm (R.orthogonalProjectionOnto w) = v := by
    rw [← hop, subspacePosEquiv_symm_apply_op]
  rw [subspaceEnergy_def, hsymm]; congr 1
  change inner ℝ (R.starProjection w) (v : Euc p) = _
  rw [Submodule.starProjection_eq_self_iff.mpr hw, hvinv]

/-- Schur-complement / $\Gamma$-Cauchy–Schwarz inequality: for every ambient vector
$z \in \mathbb{R}^p$, $V_R(P_R z) \le \frac{1}{2}\langle z, \Gamma^{-1} z \rangle$. -/
theorem subspaceEnergy_starProjection_le_half_inner_inv {Γ : Matrix (Fin p) (Fin p) ℝ}
    (hΓ : Γ.PosDef) (R : Submodule ℝ (Euc p)) (z : Euc p) :
    subspaceEnergy hΓ R (Submodule.starProjection R z) ≤
      (1 / 2 : ℝ) * inner ℝ z (Γ⁻¹.toEuclideanLin z) := by
  set u : R := R.orthogonalProjectionOnto (R.starProjection z)
  set v : R := (subspacePosEquiv hΓ R).symm u
  have hu_coe : (u : Euc p) = R.starProjection z :=
    Submodule.starProjection_eq_self_iff.mpr (R.starProjection_apply_mem z)
  have hv_eq : inner ℝ (v : Euc p) (Γ.toEuclideanLin v) = inner ℝ (v : Euc p) z := by
    rw [← inner_subspacePosOp_eq, subspacePosOp_symm]
    change inner ℝ (v : Euc p) (u : Euc p) = _; rw [hu_coe]
    have horth := R.starProjection_inner_eq_zero z v v.2
    rw [inner_sub_left, sub_eq_zero] at horth
    rw [real_inner_comm, ← horth, real_inner_comm]
  have hcs := hΓ.star_dotProduct_mulVec_mul_le (v : Euc p).ofLp (Γ⁻¹.toEuclideanLin z).ofLp
  have hmul : Γ *ᵥ (Γ⁻¹.toEuclideanLin z).ofLp = z.ofLp :=
    congrArg WithLp.ofLp (toEuclideanLin_inv_comp hΓ z)
  have hterm1 : star (v : Euc p).ofLp ⬝ᵥ (Γ *ᵥ (Γ⁻¹.toEuclideanLin z).ofLp) =
      inner ℝ (v : Euc p) z := by rw [star_trivial, hmul, ← inner_eq_dotProduct]
  have hterm2 : star (v : Euc p).ofLp ⬝ᵥ (Γ *ᵥ (v : Euc p).ofLp) =
      inner ℝ (v : Euc p) (Γ.toEuclideanLin v) := by
    rw [star_trivial, ← inner_toEuclideanLin_eq_dotProduct]
  have hterm3 : star (Γ⁻¹.toEuclideanLin z).ofLp ⬝ᵥ (Γ *ᵥ (Γ⁻¹.toEuclideanLin z).ofLp) =
      inner ℝ z (Γ⁻¹.toEuclideanLin z) := by
    rw [star_trivial, hmul, dotProduct_comm, ← inner_eq_dotProduct]
  rw [hterm1, star_trivial, ← hv_eq, hterm2, hterm3] at hcs
  have hle : inner ℝ (v : Euc p) (Γ.toEuclideanLin v) ≤ inner ℝ z (Γ⁻¹.toEuclideanLin z) := by
    have hnonneg : 0 ≤ inner ℝ (v : Euc p) (Γ.toEuclideanLin v) := by
      rw [inner_toEuclideanLin_eq_dotProduct]
      simpa using hΓ.posSemidef.dotProduct_mulVec_nonneg (v : Euc p).ofLp
    rcases eq_or_lt_of_le hnonneg with h0 | hpos
    · rw [← h0, inner_toEuclideanLin_eq_dotProduct]
      simpa using hΓ.inv.posSemidef.dotProduct_mulVec_nonneg z.ofLp
    · exact le_of_mul_le_mul_left hcs hpos
  have huv : inner ℝ u v = inner ℝ (v : Euc p) (Γ.toEuclideanLin v) := by
    conv_lhs => rw [← subspacePosOp_symm hΓ R u]
    rw [real_inner_comm, inner_subspacePosOp_eq]
  rw [subspaceEnergy_def]; change (1 / 2 : ℝ) * inner ℝ u v ≤ _; linarith

end SubspacesAndSingularValues

/-! ## 4. Lie Derivatives and Uncertain Control-Affine System Model -/

section UncertainModel
variable {n m p : ℕ}

/-- Lie derivative $L_f V(x) = \mathrm{d}V(x)(f(x))$ along $f : \mathbb{R}^n \to \mathbb{R}^n$. -/
noncomputable def lieDeriv (V : Euc n → ℝ) (f : Euc n → Euc n) (x : Euc n) : ℝ :=
  fderiv ℝ V x (f x)
theorem lieDeriv_def (V : Euc n → ℝ) (f : Euc n → Euc n) (x : Euc n) :
    lieDeriv V f x = fderiv ℝ V x (f x) := rfl

/-- Matrix-field Lie derivative $L_G V(x) v = \mathrm{d}V(x)(G(x) v)$ for $v \in \mathbb{R}^k$. -/
noncomputable def lieDerivMat {k : ℕ} (V : Euc n → ℝ) (G : Euc n → Matrix (Fin n) (Fin k) ℝ)
    (x : Euc n) (v : Euc k) : ℝ := fderiv ℝ V x ((G x).toEuclideanLin v)
theorem lieDerivMat_def {k : ℕ} (V : Euc n → ℝ) (G : Euc n → Matrix (Fin n) (Fin k) ℝ)
    (x : Euc n) (v : Euc k) : lieDerivMat V G x v = fderiv ℝ V x ((G x).toEuclideanLin v) := rfl

/-- $i$-th column component $(L_\Delta V(x))_i$ of the Lie derivative along $\Delta$. -/
noncomputable def lieDerivCol (V : Euc n → ℝ) (Δ : Euc n → Matrix (Fin n) (Fin p) ℝ)
    (x : Euc n) (i : Fin p) : ℝ := fderiv ℝ V x ((Δ x).toEuclideanLin (EuclideanSpace.single i 1))
theorem lieDerivCol_def (V : Euc n → ℝ) (Δ : Euc n → Matrix (Fin n) (Fin p) ℝ)
    (x : Euc n) (i : Fin p) :
    lieDerivCol V Δ x i = fderiv ℝ V x ((Δ x).toEuclideanLin (EuclideanSpace.single i 1)) := rfl

@[simp, grind =] theorem lieDerivMat_zero_right {k : ℕ} (V : Euc n → ℝ)
    (G : Euc n → Matrix (Fin n) (Fin k) ℝ) (x : Euc n) : lieDerivMat V G x 0 = 0 := by
  simp [lieDerivMat]

/-- Column expansion $L_\Delta V(x)\,\theta = \sum_{i=1}^p (L_\Delta V(x))_i\,\theta_i$. -/
theorem lieDerivMat_eq_sum_lieDerivCol (V : Euc n → ℝ) (Δ : Euc n → Matrix (Fin n) (Fin p) ℝ)
    (x : Euc n) (θ : Euc p) :
    lieDerivMat V Δ x θ = ∑ i : Fin p, lieDerivCol V Δ x i * θ.ofLp i := by
  have hθ : θ = ∑ i : Fin p, θ.ofLp i • EuclideanSpace.single i 1 := by
    simpa only [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using
      ((EuclideanSpace.basisFun (Fin p) ℝ).sum_repr θ).symm
  conv_lhs => rw [lieDerivMat, hθ]
  simp only [map_sum, map_smul, smul_eq_mul, lieDerivCol]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Uncertain vector field $\Sigma(x, u, \theta^*) = f(x) + g(x) u + \Delta(x)\theta^*$. -/
noncomputable def uncertainField (f : Euc n → Euc n) (g : Euc n → Matrix (Fin n) (Fin m) ℝ)
    (Δ : Euc n → Matrix (Fin n) (Fin p) ℝ) (u : Euc m) (θStar : Euc p) (x : Euc n) : Euc n :=
  f x + (g x).toEuclideanLin u + (Δ x).toEuclideanLin θStar
theorem uncertainField_def (f : Euc n → Euc n) (g : Euc n → Matrix (Fin n) (Fin m) ℝ)
    (Δ : Euc n → Matrix (Fin n) (Fin p) ℝ) (u : Euc m) (θStar : Euc p) (x : Euc n) :
    uncertainField f g Δ u θStar x = f x + (g x).toEuclideanLin u + (Δ x).toEuclideanLin θStar :=
  rfl
@[simp, grind =] theorem fderiv_uncertainField (h : Euc n → ℝ) (f : Euc n → Euc n)
    (g : Euc n → Matrix (Fin n) (Fin m) ℝ) (Δ : Euc n → Matrix (Fin n) (Fin p) ℝ)
    (u : Euc m) (θStar : Euc p) (x : Euc n) :
    fderiv ℝ h x (uncertainField f g Δ u θStar x) =
      lieDeriv h f x + lieDerivMat h g x u + lieDerivMat h Δ x θStar := by
  simp [uncertainField, lieDeriv, lieDerivMat]

/-- Disturbance-equivalent admissible parameter set $\Omega(x, \theta^*)$. -/
def omegaSet (Δ : Euc n → Matrix (Fin n) (Fin p) ℝ) (Θ : Set (Euc p)) (x : Euc n)
    (θStar : Euc p) : Set (Euc p) := {θ ∈ Θ | θ - θStar ∈ nullSpace (Δ x)}
theorem omegaSet_def (Δ : Euc n → Matrix (Fin n) (Fin p) ℝ) (Θ : Set (Euc p)) (x : Euc n)
    (θStar : Euc p) : omegaSet Δ Θ x θStar = {θ ∈ Θ | θ - θStar ∈ nullSpace (Δ x)} := rfl
@[simp, grind =] theorem mem_omegaSet_iff {Δ : Euc n → Matrix (Fin n) (Fin p) ℝ} {Θ : Set (Euc p)}
    {x : Euc n} {θStar θ : Euc p} :
    θ ∈ omegaSet Δ Θ x θStar ↔ θ ∈ Θ ∧ θ - θStar ∈ nullSpace (Δ x) := Iff.rfl

/-- Unconstrained disturbance-equivalent affine coset $\theta^* + \mathcal{N}(\Delta(x))$. -/
def paramCoset (Δ : Euc n → Matrix (Fin n) (Fin p) ℝ) (x : Euc n) (θStar : Euc p) : Set (Euc p) :=
  {θ | θ - θStar ∈ nullSpace (Δ x)}
theorem paramCoset_def (Δ : Euc n → Matrix (Fin n) (Fin p) ℝ) (x : Euc n) (θStar : Euc p) :
    paramCoset Δ x θStar = {θ | θ - θStar ∈ nullSpace (Δ x)} := rfl
@[simp, grind =] theorem mem_paramCoset_iff {Δ : Euc n → Matrix (Fin n) (Fin p) ℝ} {x : Euc n}
    {θStar θ : Euc p} : θ ∈ paramCoset Δ x θStar ↔ θ - θStar ∈ nullSpace (Δ x) := Iff.rfl
theorem mem_paramCoset_iff_eq_disturbance {Δ : Euc n → Matrix (Fin n) (Fin p) ℝ} {x : Euc n}
    {θStar θ : Euc p} :
    θ ∈ paramCoset Δ x θStar ↔ (Δ x).toEuclideanLin θ = (Δ x).toEuclideanLin θStar := by
  rw [mem_paramCoset_iff, mem_nullSpace_iff, map_sub, sub_eq_zero]

/-- Parameter estimation error $\tilde{\theta} = \theta^* - \hat{\theta}$. -/
def paramError (θStar θHat : Euc p) : Euc p := θStar - θHat
theorem paramError_def (θStar θHat : Euc p) : paramError θStar θHat = θStar - θHat := rfl
theorem hasDerivWithinAt_paramError (θStar : Euc p) {θHat : ℝ → Euc p} {d : Euc p}
    {s : Set ℝ} {t : ℝ} (h : HasDerivWithinAt θHat d s t) :
    HasDerivWithinAt (fun τ ↦ paramError θStar (θHat τ)) (-d) s t := by
  have hd := (hasDerivWithinAt_const t s θStar).sub h; rw [zero_sub] at hd; exact hd
theorem hasDerivAt_paramError (θStar : Euc p) {θHat : ℝ → Euc p} {d : Euc p} {t : ℝ}
    (h : HasDerivAt θHat d t) : HasDerivAt (fun τ ↦ paramError θStar (θHat τ)) (-d) t := by
  have hd := (hasDerivAt_const t θStar).sub h; rw [zero_sub] at hd; exact hd
theorem mem_omegaSet_of_mem_paramCoset_of_mem {Δ : Euc n → Matrix (Fin n) (Fin p) ℝ}
    {Θ : Set (Euc p)} {x : Euc n} {θStar θHat : Euc p}
    (hcoset : θHat ∈ paramCoset Δ x θStar) (hΘ : θHat ∈ Θ) : θHat ∈ omegaSet Δ Θ x θStar :=
  ⟨hΘ, hcoset⟩

/-- Counterexample showing that $\tilde{\theta} \in \mathcal{N}(\Delta(x))$ does not imply
$\hat{\theta} \in \Omega(x, \theta^*)$ without $\hat{\theta} \in \Theta$, even when
$\Theta \subset \mathbb{R}^2$ is the compact convex $\ell_1$-diamond polytope and
$\theta^* \in \Theta$. -/
theorem exists_mem_paramCoset_not_mem_omegaSet :
    ∃ (Δ : Euc 2 → Matrix (Fin 2) (Fin 2) ℝ) (Θ : Set (Euc 2)) (V : Finset (Euc 2))
      (x θStar θHat : Euc 2),
      Continuous Δ ∧ V.Nonempty ∧ Θ = convexHull ℝ (V : Set (Euc 2)) ∧
      IsCompact Θ ∧ Convex ℝ Θ ∧ θStar ∈ Θ ∧ paramError θStar θHat ∈ nullSpace (Δ x) ∧
      θHat ∈ paramCoset Δ x θStar ∧ θHat ∉ omegaSet Δ Θ x θStar := by
  classical
  let e0 : Euc 2 := EuclideanSpace.single 0 1
  let e1 : Euc 2 := EuclideanSpace.single 1 1
  let V : Finset (Euc 2) := {e0, -e0, e1, -e1}
  let Θ : Set (Euc 2) := convexHull ℝ (V : Set (Euc 2))
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
  let Δ : Euc 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ M
  let θStar : Euc 2 := e0
  let θHat : Euc 2 := e0 + e1
  have hsum_le : ∀ θ ∈ Θ, |θ.ofLp 0| + |θ.ofLp 1| ≤ 1 := by
    have hsub : Θ ⊆ {θ : Euc 2 | |θ.ofLp 0| + |θ.ofLp 1| ≤ 1} := by
      refine convexHull_min (fun v hv ↦ ?_) (fun u hu v hv a b ha hb _ ↦ ?_)
      · simp only [V, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl <;> simp [e0, e1]
      · simp only [Set.mem_ofPred_eq, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul] at hu hv ⊢
        have h0 := abs_add_le (a * u.ofLp 0) (b * v.ofLp 0)
        have h1 := abs_add_le (a * u.ofLp 1) (b * v.ofLp 1)
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] at h0 h1; nlinarith
    exact fun θ hθ ↦ hsub hθ
  have hnot_Θ : θHat ∉ Θ := fun hmem ↦ by
    have hle := hsum_le θHat hmem; simp [θHat, e0, e1] at hle; linarith
  have herr_null : paramError θStar θHat ∈ nullSpace (Δ 0) := by
    rw [mem_nullSpace_iff]; apply WithLp.ofLp_injective 2; ext i
    fin_cases i <;>
      simp [Δ, M, paramError, θStar, θHat, e0, e1, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
  have hcoset : θHat ∈ paramCoset Δ 0 θStar := by
    rw [mem_paramCoset_iff, show θHat - θStar = -paramError θStar θHat by simp [paramError]]
    exact (nullSpace (Δ 0)).neg_mem herr_null
  exact ⟨Δ, Θ, V, 0, θStar, θHat, continuous_const, ⟨e0, by simp [V]⟩, rfl,
    V.finite_toSet.isCompact_convexHull (𝕜 := ℝ), convex_convexHull ℝ _,
    subset_convexHull ℝ _ (by simp [V, θStar]), herr_null, hcoset, fun hω ↦ hnot_Θ hω.1⟩

end UncertainModel

/-! ## 5. Set Invariance, Nagumo's Theorem, CBFs, and Shrunken Safe Sets -/

section SetInvariance
variable {n m p : ℕ}

/-- Superlevel safe set $S = \{x \in \mathbb{R}^n : h(x) \ge 0\}$. -/
def safeSet (h : Euc n → ℝ) : Set (Euc n) := {x | 0 ≤ h x}
theorem safeSet_def (h : Euc n → ℝ) : safeSet h = {x | 0 ≤ h x} := rfl

/-- Zero-level boundary set $\{x \in \mathbb{R}^n : h(x) = 0\}$. -/
def safeBoundary (h : Euc n → ℝ) : Set (Euc n) := {x | h x = 0}
theorem safeBoundary_def (h : Euc n → ℝ) : safeBoundary h = {x | h x = 0} := rfl

/-- Strict superlevel set $\{x \in \mathbb{R}^n : h(x) > 0\}$. -/
def safeInterior (h : Euc n → ℝ) : Set (Euc n) := {x | 0 < h x}
theorem safeInterior_def (h : Euc n → ℝ) : safeInterior h = {x | 0 < h x} := rfl

@[simp, grind =] theorem mem_safeSet_iff {h : Euc n → ℝ} {x : Euc n} :
    x ∈ safeSet h ↔ 0 ≤ h x := Iff.rfl
@[simp, grind =] theorem mem_safeBoundary_iff {h : Euc n → ℝ} {x : Euc n} :
    x ∈ safeBoundary h ↔ h x = 0 := Iff.rfl
@[simp, grind =] theorem mem_safeInterior_iff {h : Euc n → ℝ} {x : Euc n} :
    x ∈ safeInterior h ↔ 0 < h x := Iff.rfl

theorem isClosed_safeSet {h : Euc n → ℝ} (hh : Continuous h) : IsClosed (safeSet h) :=
  isClosed_Ici.preimage hh

private lemma hasDerivAt_ray (x w : Euc n) (t : ℝ) : HasDerivAt (fun s : ℝ ↦ x + s • w) w t := by
  have hd := (hasDerivAt_const t x).add ((hasDerivAt_id t).smul_const w)
  rw [one_smul, zero_add] at hd; exact hd

/-- When $h \in C^1$ and $0$ is a regular value of $h$, `safeInterior h = interior (safeSet h)`. -/
theorem safeInterior_eq_interior_of_regular {h : Euc n → ℝ} (hh : ContDiff ℝ 1 h)
    (hreg : ∀ x, h x = 0 → fderiv ℝ h x ≠ 0) : safeInterior h = interior (safeSet h) := by
  refine Subset.antisymm
    (interior_maximal (fun _ (hx : 0 < h _) ↦ hx.le) (isOpen_Ioi.preimage hh.continuous))
    fun x hx ↦ ?_
  have hx_nonneg : 0 ≤ h x := interior_subset hx
  rcases eq_or_lt_of_le hx_nonneg with hx0 | hx_pos
  · exfalso
    obtain ⟨u, hu⟩ : ∃ u, fderiv ℝ h x u ≠ 0 := by
      by_contra hall; push Not at hall; exact hreg x hx0.symm (ContinuousLinearMap.ext hall)
    let w : Euc n := if fderiv ℝ h x u < 0 then u else -u
    have hw_neg : fderiv ℝ h x w < 0 := by
      dsimp only [w]; split_ifs with hlt
      · exact hlt
      · rw [map_neg, neg_lt_zero]; exact lt_of_le_of_ne (not_lt.mp hlt) hu.symm
    have hhx : HasFDerivAt h (fderiv ℝ h x) (x + (0 : ℝ) • w) := by
      rw [zero_smul, add_zero]; exact (hh.differentiable one_ne_zero x).hasFDerivAt
    have hderiv : HasDerivAt (fun t : ℝ ↦ h (x + t • w)) (fderiv ℝ h x w) 0 :=
      hhx.comp_hasDerivAt 0 (hasDerivAt_ray x w 0)
    have hslope := (hasDerivAt_iff_tendsto_slope.mp hderiv).mono_left
      (nhdsWithin_mono 0 (show Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ from fun _ ht ↦ ne_of_gt ht))
    have hev_safe : ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • w ∈ safeSet h := by
      have hcont : Continuous (fun t : ℝ ↦ x + t • w) :=
        continuous_const.add (continuous_id.smul continuous_const)
      exact mem_nhdsWithin_of_mem_nhds
        (hcont.continuousAt.preimage_mem_nhds (by simpa using mem_interior_iff_mem_nhds.mp hx))
    have hev_all : ∀ᶠ t : ℝ in 𝓝[>] 0,
        0 < t ∧ x + t • w ∈ safeSet h ∧ slope (fun s ↦ h (x + s • w)) 0 t < 0 := by
      filter_upwards [self_mem_nhdsWithin, hev_safe, hslope.eventually (Iio_mem_nhds hw_neg)]
        with t h1 h2 h3
      exact ⟨h1, h2, h3⟩
    obtain ⟨t, ht_pos, ht_safe, ht_lt⟩ := hev_all.exists
    have hge : 0 ≤ slope (fun s ↦ h (x + s • w)) 0 t := by
      rw [slope_def_field, zero_smul, add_zero, ← hx0, sub_zero, sub_zero]
      exact div_nonneg ht_safe ht_pos.le
    linarith
  · exact hx_pos

/-- When $h \in C^1$ and $0$ is a regular value of $h$, `safeBoundary h = frontier (safeSet h)`. -/
theorem safeBoundary_eq_frontier_of_regular {h : Euc n → ℝ} (hh : ContDiff ℝ 1 h)
    (hreg : ∀ x, h x = 0 → fderiv ℝ h x ≠ 0) : safeBoundary h = frontier (safeSet h) := by
  rw [frontier, (isClosed_safeSet hh.continuous).closure_eq,
    ← safeInterior_eq_interior_of_regular hh hreg]
  ext x
  simp only [mem_safeBoundary_iff, Set.mem_sdiff, mem_safeSet_iff, mem_safeInterior_iff, not_lt]
  exact ⟨fun hx ↦ ⟨hx.symm.le, hx.le⟩, fun hx ↦ le_antisymm hx.2 hx.1⟩

private lemma nonneg_fderiv_of_mem_tangentConeAt_safeSet {h : Euc n → ℝ} {x v : Euc n}
    (hh : DifferentiableAt ℝ h x) (hx0 : h x = 0)
    (hv : v ∈ tangentConeAt ℝ≥0 (safeSet h) x) : 0 ≤ fderiv ℝ h x v := by
  obtain ⟨t, y, ht_pos, ht0, hyS, hlim⟩ := ODE.mem_tangentConeAt_nnreal_iff_seq.mp hv
  have hy_sub : Tendsto (fun k ↦ y k - x) atTop (𝓝 0) := by
    have hprod := ht0.smul hlim; rw [zero_smul] at hprod
    exact hprod.congr fun k ↦ by rw [smul_smul, mul_inv_cancel₀ (ht_pos k).ne', one_smul]
  have hyx : Tendsto y atTop (𝓝 x) := by
    have hadd := hy_sub.add_const x; rw [zero_add] at hadd
    exact hadd.congr fun k ↦ sub_add_cancel (y k) x
  set L := fderiv ℝ h x
  have hlittle : Tendsto (fun k ↦ ‖y k - x‖⁻¹ * ‖h (y k) - h x - L (y k - x)‖) atTop (𝓝 0) :=
    (hasFDerivAt_iff_tendsto.mp hh.hasFDerivAt).comp hyx
  have herr : Tendsto (fun k ↦ (t k)⁻¹ * (h (y k) - h x) - L ((t k)⁻¹ • (y k - x)))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun k ↦ ?_)
      (by simpa only [zero_mul] using hlittle.mul hlim.norm)
    have htk : 0 < t k := ht_pos k
    have hrew : (t k)⁻¹ * (h (y k) - h x) - L ((t k)⁻¹ • (y k - x)) =
        (t k)⁻¹ * (h (y k) - h x - L (y k - x)) := by rw [map_smul, smul_eq_mul]; ring
    rw [hrew, norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr htk.le)]
    rcases eq_or_ne (‖y k - x‖) 0 with hd0 | hd_ne
    · simp [sub_eq_zero.mp (norm_eq_zero.mp hd0)]
    · refine le_of_eq ?_
      calc (t k)⁻¹ * ‖h (y k) - h x - L (y k - x)‖
          = (‖y k - x‖⁻¹ * ‖h (y k) - h x - L (y k - x)‖) * ((t k)⁻¹ * ‖y k - x‖) := by
            field_simp [hd_ne, htk.ne']
        _ = (‖y k - x‖⁻¹ * ‖h (y k) - h x - L (y k - x)‖) * ‖(t k)⁻¹ • (y k - x)‖ := by
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr htk.le)]
  have hquot : Tendsto (fun k ↦ (t k)⁻¹ * (h (y k) - h x)) atTop (𝓝 (L v)) := by
    have hsum := herr.add ((L.continuous.tendsto v).comp hlim)
    rw [zero_add] at hsum; exact hsum.congr fun _ ↦ sub_add_cancel _ _
  exact ge_of_tendsto' hquot fun k ↦
    mul_nonneg (inv_nonneg.mpr (ht_pos k).le) (by rw [hx0, sub_zero]; exact hyS k)

private lemma mem_tangentConeAt_safeSet_iff_of_regular {h : Euc n → ℝ} {x v : Euc n}
    (hh : DifferentiableAt ℝ h x) (hx0 : h x = 0) (hreg : fderiv ℝ h x ≠ 0) :
    v ∈ tangentConeAt ℝ≥0 (safeSet h) x ↔ 0 ≤ fderiv ℝ h x v := by
  refine ⟨nonneg_fderiv_of_mem_tangentConeAt_safeSet hh hx0, fun hv ↦ ?_⟩
  obtain ⟨u, hu⟩ : ∃ u, fderiv ℝ h x u ≠ 0 := by
    by_contra hall; push Not at hall; exact hreg (ContinuousLinearMap.ext hall)
  let w : Euc n := if 0 < fderiv ℝ h x u then u else -u
  have hw_pos : 0 < fderiv ℝ h x w := by
    dsimp only [w]; split_ifs with hgt
    · exact hgt
    · rw [map_neg, Left.neg_pos_iff]; exact lt_of_le_of_ne (not_lt.mp hgt) hu
  have hpert : ∀ ε : ℝ, 0 < ε → v + ε • w ∈ tangentConeAt ℝ≥0 (safeSet h) x := fun ε hε ↦ by
    set v' := v + ε • w
    have hv'_pos : 0 < fderiv ℝ h x v' := by rw [map_add, map_smul, smul_eq_mul]; nlinarith
    have hγ_deriv : HasDerivAt (fun s : ℝ ↦ x + s • v') v' 0 := hasDerivAt_ray x v' 0
    have hhx : HasFDerivAt h (fderiv ℝ h x) (x + (0 : ℝ) • v') := by
      rw [zero_smul, add_zero]; exact hh.hasFDerivAt
    have hhγ_deriv : HasDerivAt (fun s : ℝ ↦ h (x + s • v')) (fderiv ℝ h x v') 0 :=
      hhx.comp_hasDerivAt 0 hγ_deriv
    have hslope := (hasDerivAt_iff_tendsto_slope.mp hhγ_deriv).mono_left
      (nhdsWithin_mono 0 (show Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ from fun _ ht ↦ ne_of_gt ht))
    have hev_gt : ∀ᶠ s : ℝ in 𝓝[>] 0, x + s • v' ∈ safeSet h := by
      filter_upwards [self_mem_nhdsWithin, hslope.eventually (Ioi_mem_nhds hv'_pos)] with s hs hpos
      have hs' : 0 < s := hs
      rw [slope_def_field, zero_smul, add_zero, hx0, sub_zero, sub_zero,
        div_pos_iff_of_pos_right hs'] at hpos
      exact hpos.le
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp hev_gt
    have hev_ge : ∀ᶠ s : ℝ in 𝓝[≥] 0, x + s • v' ∈ safeSet h := by
      refine Metric.mem_nhdsWithin_iff.mpr ⟨δ, hδ, fun s hs ↦ ?_⟩
      rcases eq_or_lt_of_le hs.2 with rfl | hs_pos
      · simp [hx0]
      · exact hball ⟨hs.1, hs_pos⟩
    exact ODE.hasDerivWithinAt_mem_tangentConeAt (by simp) hγ_deriv.hasDerivWithinAt hev_ge
  have hlim : Tendsto (fun k : ℕ ↦ v + ((1 : ℝ) / (k + 1 : ℝ)) • w) atTop (𝓝 v) := by
    have ht := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const w).const_add v
    rw [zero_smul, add_zero] at ht; exact ht
  exact (ODE.isClosed_tangentConeAt (safeSet h) x).mem_of_tendsto hlim
    (Eventually.of_forall fun _ ↦ hpert _ (by positivity))

/-- Necessity direction of Nagumo's theorem for the controlled uncertain system: if `safeSet h` is
forward-invariant and every boundary state admits a global forward solution, then the closed-loop
Lie derivative of $h$ is nonnegative at every $x \in \mathrm{safeBoundary}\;h$. -/
theorem nagumo_controlled_forward_invariance_only_if
    {f : Euc n → Euc n} {g : Euc n → Matrix (Fin n) (Fin m) ℝ}
    {Δ : Euc n → Matrix (Fin n) (Fin p) ℝ} {u : Euc n → Euc m}
    {θStar : Euc p} {h : Euc n → ℝ} (hh : Differentiable ℝ h)
    (hsol : ∀ x₀ ∈ safeBoundary h, ∃ x : ℝ → Euc n,
      ODE.IsGlobalForwardODESol (fun y ↦ uncertainField f g Δ (u y) θStar y) Set.univ x₀ x)
    (hinv : ODE.IsForwardInvariant (fun y ↦ uncertainField f g Δ (u y) θStar y) (safeSet h)) :
    ∀ x ∈ safeBoundary h, 0 ≤ lieDeriv h f x + lieDerivMat h g x (u x) + lieDerivMat h Δ x θStar :=
  fun x₀ hx₀ ↦ by
    obtain ⟨x, hx⟩ := hsol x₀ hx₀
    have hev : ∀ᶠ t : ℝ in 𝓝[≥] 0, x t ∈ safeSet h := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact hinv x₀ hx₀.symm.le x hx t ht
    have hd0 : HasDerivWithinAt x (uncertainField f g Δ (u x₀) θStar x₀) (Ici 0) 0 := by
      simpa only [hx.apply_zero] using hx.hasDerivWithinAt le_rfl
    simpa only [fderiv_uncertainField] using nonneg_fderiv_of_mem_tangentConeAt_safeSet (hh x₀) hx₀
      (ODE.hasDerivWithinAt_mem_tangentConeAt hx.apply_zero hd0 hev)

/-- **Nagumo's forward-invariance theorem** for the controlled uncertain system under the
regular-value condition $\mathrm{d}h(x) \ne 0$ on $\{x : h(x) = 0\}$. -/
theorem nagumo_controlled_forward_invariance_iff
    {f : Euc n → Euc n} {g : Euc n → Matrix (Fin n) (Fin m) ℝ}
    {Δ : Euc n → Matrix (Fin n) (Fin p) ℝ} {u : Euc n → Euc m}
    {θStar : Euc p} {h : Euc n → ℝ} (hh : ContDiff ℝ 1 h)
    (hreg : ∀ x, h x = 0 → fderiv ℝ h x ≠ 0) {L : ℝ≥0}
    (hLip : LipschitzWith L (fun y ↦ uncertainField f g Δ (u y) θStar y)) :
    ODE.IsForwardInvariant (fun y ↦ uncertainField f g Δ (u y) θStar y) (safeSet h) ↔
      ∀ x ∈ safeBoundary h,
        0 ≤ lieDeriv h f x + lieDerivMat h g x (u x) + lieDerivMat h Δ x θStar := by
  set F : Euc n → Euc n := fun y ↦ uncertainField f g Δ (u y) θStar y
  constructor
  · refine nagumo_controlled_forward_invariance_only_if (hh.differentiable one_ne_zero)
      fun x₀ _ ↦ ?_
    obtain ⟨x, hx⟩ := ODE.exists_isGlobalODESolutionIci (f := fun _ ↦ F) (L := fun _ ↦ (L : ℝ))
      continuousOn_const (fun _ ↦ continuousOn_const)
      (fun _ _ y₁ y₂ ↦ by simpa only [dist_eq_norm] using hLip.dist_le_mul y₁ y₂) x₀
    exact ⟨x, ODE.isGlobalForwardODESol_univ_iff.mpr hx⟩
  · intro hbdry x₀ hx₀ x hx T hT
    have htan_bdry : ∀ y ∈ frontier (safeSet h), F y ∈ tangentConeAt ℝ≥0 (safeSet h) y := by
      rw [← safeBoundary_eq_frontier_of_regular hh hreg]; intro y hy
      rw [mem_tangentConeAt_safeSet_iff_of_regular (hh.differentiable one_ne_zero y) hy (hreg y hy)]
      simpa only [F, fderiv_uncertainField] using hbdry y hy
    have htan := (ODE.forall_mem_tangentConeAt_iff_frontier (isClosed_safeSet hh.continuous) F).mpr
      htan_bdry
    let γ : ℝ → Euc n := fun t ↦ if 0 ≤ t then x t else x₀ + t • F x₀
    have hγ0 : γ 0 ∈ safeSet h := by simpa [γ, hx.apply_zero] using hx₀
    have hγ_deriv : ∀ t ∈ Icc 0 T, HasDerivAt γ (F (γ t)) t := fun t ht ↦ by
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · have hright : HasDerivWithinAt γ (F (γ 0)) (Ici 0) 0 := by
          have hd : HasDerivWithinAt x (F (γ 0)) (Ici 0) 0 := by
            simpa only [γ, le_rfl, ↓reduceIte] using hx.hasDerivWithinAt le_rfl
          exact hd.congr (fun s (hs : 0 ≤ s) ↦ by simp [γ, hs]) (by simp [γ])
        have hleft : HasDerivWithinAt γ (F (γ 0)) (Iic 0) 0 := by
          have hlin := (hasDerivAt_ray x₀ (F x₀) 0).hasDerivWithinAt (s := Iic 0)
          have hγ0_eq : F (γ 0) = F x₀ := by simp [γ, hx.apply_zero]
          rw [← hγ0_eq] at hlin
          refine hlin.congr (fun s (hs : s ≤ 0) ↦ ?_) (by simp [γ, hx.apply_zero])
          rcases eq_or_lt_of_le hs with rfl | hs_neg
          · simp [γ, hx.apply_zero]
          · simp [γ, hx.apply_zero, not_le.mpr hs_neg]
        have hunion := hright.union hleft
        have huniv : Ici (0 : ℝ) ∪ Iic 0 = Set.univ :=
          Set.ext fun s ↦ ⟨fun _ ↦ trivial, fun _ ↦ le_or_gt 0 s |>.imp id le_of_lt⟩
        rwa [huniv, hasDerivWithinAt_univ] at hunion
      · have heq : γ =ᶠ[𝓝 t] x := by
          filter_upwards [Ioi_mem_nhds ht_pos] with s (hs : 0 < s); simp [γ, hs.le]
        have hγt : γ t = x t := by simp [γ, ht_pos.le]
        rw [hγt]; exact (hx.hasDerivAt ht_pos).congr_of_eventuallyEq heq
    simpa [γ, hT] using ODE.nagumo_viability (isClosed_safeSet hh.continuous) hLip htan hγ0
      hγ_deriv T ⟨hT, le_rfl⟩

/-- Counterexample to the sufficiency direction of Nagumo's theorem without regularity: on
$\mathbb{R}^1$ with $h(x) = x_0^3$ and $\dot{x} = -1$, $\{h = 0\} = \mathrm{frontier}(S)$,
$\{h > 0\} = \mathrm{interior}(S)$, global trajectories exist uniquely, and the boundary Lie
derivative vanishes, yet `safeSet h` is not forward-invariant. -/
theorem nagumo_sufficiency_counterexample :
    ∃ (f : Euc 1 → Euc 1) (g Δ : Euc 1 → Matrix (Fin 1) (Fin 1) ℝ) (u : Euc 1 → Euc 1)
      (θStar : Euc 1) (h : Euc 1 → ℝ),
      ContDiff ℝ 1 h ∧ LipschitzWith 0 (fun y ↦ uncertainField f g Δ (u y) θStar y) ∧
      safeBoundary h = frontier (safeSet h) ∧ safeInterior h = interior (safeSet h) ∧
      (∀ x₀ : Euc 1, ∃ x : ℝ → Euc 1,
        ODE.IsGlobalForwardODESol (fun y ↦ uncertainField f g Δ (u y) θStar y) Set.univ x₀ x ∧
        ∀ y, ODE.IsGlobalForwardODESol (fun z ↦ uncertainField f g Δ (u z) θStar z) Set.univ x₀ y →
          Set.EqOn y x (Ici 0)) ∧
      (∀ x ∈ safeBoundary h,
        0 ≤ lieDeriv h f x + lieDerivMat h g x (u x) + lieDerivMat h Δ x θStar) ∧
      ¬ ODE.IsForwardInvariant (fun y ↦ uncertainField f g Δ (u y) θStar y) (safeSet h) := by
  let coord : Euc 1 →L[ℝ] ℝ := EuclideanSpace.proj 0
  let h : Euc 1 → ℝ := fun x ↦ (coord x) ^ 3
  let f : Euc 1 → Euc 1 := fun _ ↦ -onesVec 1
  let zM : Euc 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 0
  let u : Euc 1 → Euc 1 := fun _ ↦ 0
  have hF_eq : (fun y ↦ uncertainField f zM zM (u y) 0 y) = fun _ ↦ -onesVec 1 := by
    ext y i; simp [uncertainField, f, zM, u]
  have hLip : LipschitzWith 0 (fun y ↦ uncertainField f zM zM (u y) 0 y) := by
    rw [hF_eq]; exact LipschitzWith.const (-onesVec 1)
  let hlin : Euc 1 → ℝ := fun x ↦ coord x
  have hhlin_reg : ∀ x, hlin x = 0 → fderiv ℝ hlin x ≠ 0 := fun x _ h0 ↦ by
    have h1 : fderiv ℝ hlin x (onesVec 1) = 1 := by
      change (fderiv ℝ (⇑coord) x) (onesVec 1) = 1; rw [coord.fderiv]; simp [coord]
    simp [h0] at h1
  have hset_eq : safeSet h = safeSet hlin := by
    ext x; simp only [mem_safeSet_iff, h, hlin]; refine ⟨fun hx ↦ ?_, fun hx ↦ pow_nonneg hx 3⟩
    by_contra hneg; push Not at hneg; linarith [Odd.pow_neg (by decide : Odd 3) hneg]
  have hbdry_eq : safeBoundary h = safeBoundary hlin := by
    ext x; simp only [mem_safeBoundary_iff, h, hlin, pow_eq_zero_iff (by decide : 3 ≠ 0)]
  have hint_eq : safeInterior h = safeInterior hlin := by
    ext x; simp only [mem_safeInterior_iff, h, hlin]; refine ⟨fun hx ↦ ?_, fun hx ↦ pow_pos hx 3⟩
    by_contra hnonpos; push Not at hnonpos; linarith [Odd.pow_nonpos (by decide : Odd 3) hnonpos]
  have hsol : ∀ x₀ : Euc 1, ∃ x : ℝ → Euc 1,
      ODE.IsGlobalForwardODESol (fun y ↦ uncertainField f zM zM (u y) 0 y) Set.univ x₀ x ∧
      ∀ y, ODE.IsGlobalForwardODESol (fun z ↦ uncertainField f zM zM (u z) 0 z) Set.univ x₀ y →
        Set.EqOn y x (Ici 0) := fun x₀ ↦ by
    let x : ℝ → Euc 1 := fun t ↦ x₀ + t • (-onesVec 1)
    have hx_sol : ODE.IsGlobalForwardODESol (fun y ↦ uncertainField f zM zM (u y) 0 y)
        Set.univ x₀ x := ⟨by simp [x], fun _ _ ↦ trivial,
          fun t _ ↦ by rw [hF_eq]; exact (hasDerivAt_ray x₀ (-onesVec 1) t).hasDerivWithinAt⟩
    refine ⟨x, hx_sol, fun y hy t ht ↦ ?_⟩
    exact ODE.eqOn_of_isGlobalODESolutionIci (f := fun _ y ↦ uncertainField f zM zM (u y) 0 y)
      (L := fun _ ↦ (0 : ℝ)) continuousOn_const
      (fun _ _ z₁ z₂ ↦ by simpa only [dist_eq_norm, NNReal.coe_zero] using hLip.dist_le_mul z₁ z₂)
      hy.to_isGlobalODESolutionIci hx_sol.to_isGlobalODESolutionIci ht
  have hlie_bdry : ∀ x ∈ safeBoundary h,
      0 ≤ lieDeriv h f x + lieDerivMat h zM x (u x) + lieDerivMat h zM x 0 := fun x hx ↦ by
    have hx0 : coord x = 0 := by rwa [hbdry_eq, mem_safeBoundary_iff] at hx
    have hfd := (coord.hasFDerivAt (x := x)).pow 3
    change HasFDerivAt h _ x at hfd; simp [lieDeriv, lieDerivMat, zM, u, hfd.fderiv, hx0]
  have hnot_inv :
      ¬ ODE.IsForwardInvariant (fun y ↦ uncertainField f zM zM (u y) 0 y) (safeSet h) := by
    intro hinv
    let x : ℝ → Euc 1 := fun t ↦ 0 + t • (-onesVec 1)
    have hx_sol : ODE.IsGlobalForwardODESol (fun y ↦ uncertainField f zM zM (u y) 0 y)
        Set.univ 0 x := ⟨by simp [x], fun _ _ ↦ trivial,
          fun t _ ↦ by rw [hF_eq]; exact (hasDerivAt_ray 0 (-onesVec 1) t).hasDerivWithinAt⟩
    have hmem := hinv 0 (by simp [safeSet, h, coord]) x hx_sol 1 zero_le_one
    have hcoord : coord (x 1) = -1 := by simp [coord, x]
    have hval : h (x 1) = -1 := by dsimp only [h]; rw [hcoord]; norm_num
    rw [mem_safeSet_iff, hval] at hmem; linarith
  exact ⟨f, zM, zM, u, 0, h, coord.contDiff.pow 3, hLip,
    by rw [hbdry_eq, hset_eq]; exact safeBoundary_eq_frontier_of_regular coord.contDiff hhlin_reg,
    by rw [hint_eq, hset_eq]; exact safeInterior_eq_interior_of_regular coord.contDiff hhlin_reg,
    hsol, hlie_bdry, hnot_inv⟩

/-- Extended class $\mathcal{K}$ function $\alpha : \mathbb{R} \to \mathbb{R}$. -/
def IsExtendedClassK (α : ℝ → ℝ) : Prop := Continuous α ∧ α 0 = 0 ∧ StrictMono α
theorem isExtendedClassK_def (α : ℝ → ℝ) :
    IsExtendedClassK α = (Continuous α ∧ α 0 = 0 ∧ StrictMono α) := rfl
@[simp, grind =] theorem isExtendedClassK_iff {α : ℝ → ℝ} :
    IsExtendedClassK α ↔ Continuous α ∧ α 0 = 0 ∧ StrictMono α := Iff.rfl

theorem IsExtendedClassK.isClassK {α : ℝ → ℝ} (hα : IsExtendedClassK α) : ODE.IsClassK α :=
  ⟨hα.1.continuousOn, hα.2.1, hα.2.2.strictMonoOn (Ici 0)⟩

/-- Control barrier function (CBF) predicate on $D \subseteq \mathbb{R}^n$. -/
def IsControlBarrierFunction (f : Euc n → Euc n) (g : Euc n → Matrix (Fin n) (Fin m) ℝ)
    (Δ : Euc n → Matrix (Fin n) (Fin p) ℝ) (θStar : Euc p) (U : Set (Euc m)) (D : Set (Euc n))
    (h : Euc n → ℝ) : Prop :=
  ContDiff ℝ 1 h ∧ safeSet h ⊆ D ∧ ∃ α : ℝ → ℝ, IsExtendedClassK α ∧
    ∀ x ∈ D, ((-α (h x) : ℝ) : EReal) ≤
      ⨆ u ∈ U, ((lieDeriv h f x + lieDerivMat h Δ x θStar + lieDerivMat h g x u : ℝ) : EReal)
theorem isControlBarrierFunction_def (f : Euc n → Euc n) (g : Euc n → Matrix (Fin n) (Fin m) ℝ)
    (Δ : Euc n → Matrix (Fin n) (Fin p) ℝ) (θStar : Euc p) (U : Set (Euc m)) (D : Set (Euc n))
    (h : Euc n → ℝ) : IsControlBarrierFunction f g Δ θStar U D h = (ContDiff ℝ 1 h ∧ safeSet h ⊆ D ∧
      ∃ α : ℝ → ℝ, IsExtendedClassK α ∧ ∀ x ∈ D, ((-α (h x) : ℝ) : EReal) ≤
        ⨆ u ∈ U, ((lieDeriv h f x + lieDerivMat h Δ x θStar + lieDerivMat h g x u : ℝ) : EReal)) :=
  rfl
@[simp, grind =] theorem isControlBarrierFunction_iff {f : Euc n → Euc n}
    {g : Euc n → Matrix (Fin n) (Fin m) ℝ} {Δ : Euc n → Matrix (Fin n) (Fin p) ℝ} {θStar : Euc p}
    {U : Set (Euc m)} {D : Set (Euc n)} {h : Euc n → ℝ} :
    IsControlBarrierFunction f g Δ θStar U D h ↔ ContDiff ℝ 1 h ∧ safeSet h ⊆ D ∧
      ∃ α : ℝ → ℝ, IsExtendedClassK α ∧ ∀ x ∈ D, ((-α (h x) : ℝ) : EReal) ≤
        ⨆ u ∈ U, ((lieDeriv h f x + lieDerivMat h Δ x θStar + lieDerivMat h g x u : ℝ) : EReal) :=
  Iff.rfl

theorem isControlBarrierFunction_of_exists_control {f : Euc n → Euc n}
    {g : Euc n → Matrix (Fin n) (Fin m) ℝ} {Δ : Euc n → Matrix (Fin n) (Fin p) ℝ}
    {θStar : Euc p} {U : Set (Euc m)} {D : Set (Euc n)} {h : Euc n → ℝ} {α : ℝ → ℝ}
    (hh : ContDiff ℝ 1 h) (hsub : safeSet h ⊆ D) (hα : IsExtendedClassK α)
    (hu : ∀ x ∈ D, ∃ u ∈ U,
      -α (h x) ≤ lieDeriv h f x + lieDerivMat h Δ x θStar + lieDerivMat h g x u) :
    IsControlBarrierFunction f g Δ θStar U D h := by
  refine ⟨hh, hsub, α, hα, fun x hx ↦ ?_⟩
  obtain ⟨u, huU, hle⟩ := hu x hx
  exact le_biSup (fun v ↦ ((lieDeriv h f x + lieDerivMat h Δ x θStar +
    lieDerivMat h g x v : ℝ) : EReal)) huU |>.trans' (EReal.coe_le_coe_iff.mpr hle)

/-- Supremum-norm diameter $\vartheta$ of $\Theta$. -/
noncomputable def paramSetDiam (Θ : Set (Euc p)) : ℝ :=
  sSup {r : ℝ | ∃ θ₁ ∈ Θ, ∃ θ₂ ∈ Θ, r = supNorm (θ₁ - θ₂)}
theorem paramSetDiam_def (Θ : Set (Euc p)) :
    paramSetDiam Θ = sSup {r : ℝ | ∃ θ₁ ∈ Θ, ∃ θ₂ ∈ Θ, r = supNorm (θ₁ - θ₂)} := rfl
theorem paramSetDiam_nonneg (Θ : Set (Euc p)) : 0 ≤ paramSetDiam Θ := by
  refine Real.sSup_nonneg ?_; rintro _ ⟨_, _, _, _, rfl⟩; exact supNorm_nonneg _

/-- Monotonically non-increasing supremum parameter estimation error on $[0, \infty)$. -/
def HasNonincreasingSupError (θStar : Euc p) (θHat : ℝ → Euc p) : Prop :=
  AntitoneOn (fun t ↦ supNorm (paramError θStar (θHat t))) (Ici 0)
theorem hasNonincreasingSupError_def (θStar : Euc p) (θHat : ℝ → Euc p) :
    HasNonincreasingSupError θStar θHat =
      AntitoneOn (fun t ↦ supNorm (paramError θStar (θHat t))) (Ici 0) := rfl
@[simp, grind =] theorem hasNonincreasingSupError_iff {θStar : Euc p} {θHat : ℝ → Euc p} :
    HasNonincreasingSupError θStar θHat ↔
      AntitoneOn (fun t ↦ supNorm (paramError θStar (θHat t))) (Ici 0) := Iff.rfl
theorem hasNonincreasingSupError_const (θStar θ₀ : Euc p) :
    HasNonincreasingSupError θStar (fun _ ↦ θ₀) := fun _ _ _ _ _ ↦ le_rfl

/-- Under `HasNonincreasingSupError`, bounded $\Theta$ with $\theta^*, \hat{\theta}(0) \in \Theta$
implies $\|\tilde{\theta}(t)\|_\infty \le \mathrm{paramSetDiam}\;\Theta$ for $t \ge 0$. -/
theorem supNorm_paramError_le_paramSetDiam {Θ : Set (Euc p)} (hΘ : Bornology.IsBounded Θ)
    {θStar : Euc p} (hθStar : θStar ∈ Θ) {θHat : ℝ → Euc p} (hθHat0 : θHat 0 ∈ Θ)
    (herr : HasNonincreasingSupError θStar θHat) {t : ℝ} (ht : 0 ≤ t) :
    supNorm (paramError θStar (θHat t)) ≤ paramSetDiam Θ := by
  refine (herr le_rfl ht ht).trans (le_csSup ?_ ⟨θStar, hθStar, θHat 0, hθHat0, rfl⟩)
  obtain ⟨R, hR⟩ := hΘ.subset_closedBall (0 : Euc p)
  refine ⟨R + R, fun _ ⟨θ₁, h₁, θ₂, h₂, hr⟩ ↦ hr ▸ ?_⟩
  have hn1 : ‖θ₁‖ ≤ R := by simpa only [mem_closedBall_zero_iff] using hR h₁
  have hn2 : ‖θ₂‖ ≤ R := by simpa only [mem_closedBall_zero_iff] using hR h₂
  exact (supNorm_le_norm _).trans ((norm_sub_le θ₁ θ₂).trans (add_le_add hn1 hn2))

/-- Shrunken barrier $h_r(x, \vartheta) = h(x) - \frac{1}{2}\vartheta^\top \Gamma^{-1}\vartheta$. -/
noncomputable def shrunkenBarrier (h : Euc n → ℝ) (Γ : Matrix (Fin p) (Fin p) ℝ)
    (x : Euc n) (ϑ : Euc p) : ℝ := h x - (1 / 2 : ℝ) * inner ℝ ϑ (Γ⁻¹.toEuclideanLin ϑ)
theorem shrunkenBarrier_def (h : Euc n → ℝ) (Γ : Matrix (Fin p) (Fin p) ℝ)
    (x : Euc n) (ϑ : Euc p) :
    shrunkenBarrier h Γ x ϑ = h x - (1 / 2 : ℝ) * inner ℝ ϑ (Γ⁻¹.toEuclideanLin ϑ) := rfl

/-- Shrunken safe set $S_r = \{x : h(x) \ge \frac{1}{2}\vartheta^\top \Gamma^{-1}\vartheta\}$. -/
noncomputable def shrunkenSafeSet (h : Euc n → ℝ) (Γ : Matrix (Fin p) (Fin p) ℝ) (ϑ : Euc p) :
    Set (Euc n) := {x | (1 / 2 : ℝ) * inner ℝ ϑ (Γ⁻¹.toEuclideanLin ϑ) ≤ h x}
theorem shrunkenSafeSet_def (h : Euc n → ℝ) (Γ : Matrix (Fin p) (Fin p) ℝ) (ϑ : Euc p) :
    shrunkenSafeSet h Γ ϑ = {x | (1 / 2 : ℝ) * inner ℝ ϑ (Γ⁻¹.toEuclideanLin ϑ) ≤ h x} := rfl

/-- Shrunken safe boundary where $h(x) = \frac{1}{2}\vartheta^\top \Gamma^{-1}\vartheta$. -/
noncomputable def shrunkenSafeBoundary (h : Euc n → ℝ) (Γ : Matrix (Fin p) (Fin p) ℝ) (ϑ : Euc p) :
    Set (Euc n) := {x | h x = (1 / 2 : ℝ) * inner ℝ ϑ (Γ⁻¹.toEuclideanLin ϑ)}
theorem shrunkenSafeBoundary_def (h : Euc n → ℝ) (Γ : Matrix (Fin p) (Fin p) ℝ) (ϑ : Euc p) :
    shrunkenSafeBoundary h Γ ϑ = {x | h x = (1 / 2 : ℝ) * inner ℝ ϑ (Γ⁻¹.toEuclideanLin ϑ)} := rfl

/-- Shrunken safe interior where $h(x) > \frac{1}{2}\vartheta^\top \Gamma^{-1}\vartheta$. -/
noncomputable def shrunkenSafeInterior (h : Euc n → ℝ) (Γ : Matrix (Fin p) (Fin p) ℝ) (ϑ : Euc p) :
    Set (Euc n) := {x | (1 / 2 : ℝ) * inner ℝ ϑ (Γ⁻¹.toEuclideanLin ϑ) < h x}
theorem shrunkenSafeInterior_def (h : Euc n → ℝ) (Γ : Matrix (Fin p) (Fin p) ℝ) (ϑ : Euc p) :
    shrunkenSafeInterior h Γ ϑ = {x | (1 / 2 : ℝ) * inner ℝ ϑ (Γ⁻¹.toEuclideanLin ϑ) < h x} := rfl

@[simp, grind =] theorem mem_shrunkenSafeSet_iff {h : Euc n → ℝ} {Γ : Matrix (Fin p) (Fin p) ℝ}
    {ϑ : Euc p} {x : Euc n} :
    x ∈ shrunkenSafeSet h Γ ϑ ↔ (1 / 2 : ℝ) * inner ℝ ϑ (Γ⁻¹.toEuclideanLin ϑ) ≤ h x := Iff.rfl
@[simp, grind =] theorem mem_shrunkenSafeBoundary_iff {h : Euc n → ℝ} {Γ : Matrix (Fin p) (Fin p) ℝ}
    {ϑ : Euc p} {x : Euc n} :
    x ∈ shrunkenSafeBoundary h Γ ϑ ↔ h x = (1 / 2 : ℝ) * inner ℝ ϑ (Γ⁻¹.toEuclideanLin ϑ) := Iff.rfl
@[simp, grind =] theorem mem_shrunkenSafeInterior_iff {h : Euc n → ℝ} {Γ : Matrix (Fin p) (Fin p) ℝ}
    {ϑ : Euc p} {x : Euc n} :
    x ∈ shrunkenSafeInterior h Γ ϑ ↔ (1 / 2 : ℝ) * inner ℝ ϑ (Γ⁻¹.toEuclideanLin ϑ) < h x := Iff.rfl
theorem shrunkenSafeSet_eq_safeSet_shrunkenBarrier (h : Euc n → ℝ)
    (Γ : Matrix (Fin p) (Fin p) ℝ) (ϑ : Euc p) :
    shrunkenSafeSet h Γ ϑ = safeSet (fun x ↦ shrunkenBarrier h Γ x ϑ) := by
  ext x; simp [shrunkenBarrier, sub_nonneg]
@[simp] theorem lieDeriv_shrunkenBarrier (h : Euc n → ℝ) (Γ : Matrix (Fin p) (Fin p) ℝ) (ϑ : Euc p)
    (f : Euc n → Euc n) (x : Euc n) :
    lieDeriv (fun y ↦ shrunkenBarrier h Γ y ϑ) f x = lieDeriv h f x := by
  simp only [lieDeriv, shrunkenBarrier, fderiv_sub_const]
@[simp] theorem lieDerivMat_shrunkenBarrier {k : ℕ} (h : Euc n → ℝ) (Γ : Matrix (Fin p) (Fin p) ℝ)
    (ϑ : Euc p) (G : Euc n → Matrix (Fin n) (Fin k) ℝ) (x : Euc n) (v : Euc k) :
    lieDerivMat (fun y ↦ shrunkenBarrier h Γ y ϑ) G x v = lieDerivMat h G x v := by
  simp only [lieDerivMat, shrunkenBarrier, fderiv_sub_const]

/-- Robust-adaptive CBF (raCBF) condition on $D$ for `shrunkenBarrier h Γ · ϑ`. -/
def IsRaCBFOn (f : Euc n → Euc n) (g : Euc n → Matrix (Fin n) (Fin m) ℝ)
    (Δ : Euc n → Matrix (Fin n) (Fin p) ℝ) (θStar : Euc p) (U : Set (Euc m)) (D : Set (Euc n))
    (h : Euc n → ℝ) (Γ : Matrix (Fin p) (Fin p) ℝ) (ϑ ϑDot : Euc p) : Prop :=
  ContDiff ℝ 1 h ∧ shrunkenSafeSet h Γ ϑ ⊆ D ∧ ∃ α : ℝ → ℝ, IsExtendedClassK α ∧
    ∀ x ∈ D,
      ((-(α (shrunkenBarrier h Γ x ϑ)) + inner ℝ ϑ (Γ⁻¹.toEuclideanLin ϑDot) : ℝ) : EReal) ≤
        ⨆ u ∈ U, ((lieDeriv h f x + lieDerivMat h Δ x θStar + lieDerivMat h g x u : ℝ) : EReal)
theorem isRaCBFOn_def (f : Euc n → Euc n) (g : Euc n → Matrix (Fin n) (Fin m) ℝ)
    (Δ : Euc n → Matrix (Fin n) (Fin p) ℝ) (θStar : Euc p) (U : Set (Euc m)) (D : Set (Euc n))
    (h : Euc n → ℝ) (Γ : Matrix (Fin p) (Fin p) ℝ) (ϑ ϑDot : Euc p) :
    IsRaCBFOn f g Δ θStar U D h Γ ϑ ϑDot = (ContDiff ℝ 1 h ∧ shrunkenSafeSet h Γ ϑ ⊆ D ∧
      ∃ α : ℝ → ℝ, IsExtendedClassK α ∧ ∀ x ∈ D,
        ((-(α (shrunkenBarrier h Γ x ϑ)) + inner ℝ ϑ (Γ⁻¹.toEuclideanLin ϑDot) : ℝ) : EReal) ≤
          ⨆ u ∈ U, ((lieDeriv h f x + lieDerivMat h Δ x θStar +
            lieDerivMat h g x u : ℝ) : EReal)) := rfl
@[simp, grind =] theorem isRaCBFOn_iff {f : Euc n → Euc n} {g : Euc n → Matrix (Fin n) (Fin m) ℝ}
    {Δ : Euc n → Matrix (Fin n) (Fin p) ℝ} {θStar : Euc p} {U : Set (Euc m)} {D : Set (Euc n)}
    {h : Euc n → ℝ} {Γ : Matrix (Fin p) (Fin p) ℝ} {ϑ ϑDot : Euc p} :
    IsRaCBFOn f g Δ θStar U D h Γ ϑ ϑDot ↔ ContDiff ℝ 1 h ∧ shrunkenSafeSet h Γ ϑ ⊆ D ∧
      ∃ α : ℝ → ℝ, IsExtendedClassK α ∧ ∀ x ∈ D,
        ((-(α (shrunkenBarrier h Γ x ϑ)) + inner ℝ ϑ (Γ⁻¹.toEuclideanLin ϑDot) : ℝ) : EReal) ≤
          ⨆ u ∈ U, ((lieDeriv h f x + lieDerivMat h Δ x θStar +
            lieDerivMat h g x u : ℝ) : EReal) := Iff.rfl

/-- Boundary control viability assumption on $\partial S_r$. -/
def IsShrunkenBoundaryViable (f : Euc n → Euc n) (g : Euc n → Matrix (Fin n) (Fin m) ℝ)
    (Δ : Euc n → Matrix (Fin n) (Fin p) ℝ) (θStar : Euc p) (U : Set (Euc m)) (h : Euc n → ℝ)
    (Γ : Matrix (Fin p) (Fin p) ℝ) (ϑ ϑDot : Euc p) : Prop :=
  ∀ x ∈ shrunkenSafeBoundary h Γ ϑ, ∃ u ∈ U,
    0 ≤ lieDeriv h f x + lieDerivMat h Δ x θStar + lieDerivMat h g x u -
      inner ℝ ϑ (Γ⁻¹.toEuclideanLin ϑDot)
theorem isShrunkenBoundaryViable_def (f : Euc n → Euc n)
    (g : Euc n → Matrix (Fin n) (Fin m) ℝ) (Δ : Euc n → Matrix (Fin n) (Fin p) ℝ)
    (θStar : Euc p) (U : Set (Euc m)) (h : Euc n → ℝ) (Γ : Matrix (Fin p) (Fin p) ℝ)
    (ϑ ϑDot : Euc p) : IsShrunkenBoundaryViable f g Δ θStar U h Γ ϑ ϑDot =
      (∀ x ∈ shrunkenSafeBoundary h Γ ϑ, ∃ u ∈ U,
        0 ≤ lieDeriv h f x + lieDerivMat h Δ x θStar + lieDerivMat h g x u -
          inner ℝ ϑ (Γ⁻¹.toEuclideanLin ϑDot)) := rfl
@[simp, grind =] theorem isShrunkenBoundaryViable_iff {f : Euc n → Euc n}
    {g : Euc n → Matrix (Fin n) (Fin m) ℝ} {Δ : Euc n → Matrix (Fin n) (Fin p) ℝ}
    {θStar : Euc p} {U : Set (Euc m)} {h : Euc n → ℝ} {Γ : Matrix (Fin p) (Fin p) ℝ}
    {ϑ ϑDot : Euc p} : IsShrunkenBoundaryViable f g Δ θStar U h Γ ϑ ϑDot ↔
      ∀ x ∈ shrunkenSafeBoundary h Γ ϑ, ∃ u ∈ U,
        0 ≤ lieDeriv h f x + lieDerivMat h Δ x θStar + lieDerivMat h g x u -
          inner ℝ ϑ (Γ⁻¹.toEuclideanLin ϑDot) := Iff.rfl

/-- Since $\Gamma \succ 0$ implies $\Gamma^{-1} \succ 0$, we have $S_r \subseteq S$. -/
theorem shrunkenSafeSet_subset_safeSet (h : Euc n → ℝ) {Γ : Matrix (Fin p) (Fin p) ℝ}
    (hΓ : Γ.PosDef) (ϑ : Euc p) : shrunkenSafeSet h Γ ϑ ⊆ safeSet h := fun _ hx ↦ by
  have hnonneg : 0 ≤ inner ℝ ϑ (Γ⁻¹.toEuclideanLin ϑ) := by
    rw [inner_toEuclideanLin_eq_dotProduct]
    simpa using hΓ.inv.posSemidef.dotProduct_mulVec_nonneg ϑ.ofLp
  exact (mul_nonneg (by positivity) hnonneg).trans hx

theorem mem_safeSet_of_mem_shrunkenSafeSet {h : Euc n → ℝ} {Γ : Matrix (Fin p) (Fin p) ℝ}
    (hΓ : Γ.PosDef) {x : ℝ → Euc n} {ϑ : ℝ → Euc p} {t : ℝ}
    (hx : x t ∈ shrunkenSafeSet h Γ (ϑ t)) : x t ∈ safeSet h :=
  shrunkenSafeSet_subset_safeSet h hΓ (ϑ t) hx

end SetInvariance

/-! ## 6. Identifiability and Persistence of Excitation -/

section IdentifiabilityAndPE
variable {n m p r : ℕ}

/-- Pointwise parameter identifiability at $(x, u, \theta^*)$. -/
def IsIdentifiableAt (f : Euc n → Euc n) (g : Euc n → Matrix (Fin n) (Fin m) ℝ)
    (Δ : Euc n → Matrix (Fin n) (Fin p) ℝ) (x : Euc n) (u : Euc m) (θStar : Euc p) : Prop :=
  ∀ θ : Euc p, uncertainField f g Δ u θ x = uncertainField f g Δ u θStar x → θ = θStar
theorem isIdentifiableAt_def (f : Euc n → Euc n) (g : Euc n → Matrix (Fin n) (Fin m) ℝ)
    (Δ : Euc n → Matrix (Fin n) (Fin p) ℝ) (x : Euc n) (u : Euc m) (θStar : Euc p) :
    IsIdentifiableAt f g Δ x u θStar =
      (∀ θ : Euc p, uncertainField f g Δ u θ x = uncertainField f g Δ u θStar x → θ = θStar) := rfl

/-- Pointwise parameter unidentifiability at $(x, u, \theta^*)$. -/
def IsUnidentifiableAt (f : Euc n → Euc n) (g : Euc n → Matrix (Fin n) (Fin m) ℝ)
    (Δ : Euc n → Matrix (Fin n) (Fin p) ℝ) (x : Euc n) (u : Euc m) (θStar : Euc p) : Prop :=
  ¬ IsIdentifiableAt f g Δ x u θStar
theorem isUnidentifiableAt_def (f : Euc n → Euc n) (g : Euc n → Matrix (Fin n) (Fin m) ℝ)
    (Δ : Euc n → Matrix (Fin n) (Fin p) ℝ) (x : Euc n) (u : Euc m) (θStar : Euc p) :
    IsUnidentifiableAt f g Δ x u θStar = ¬ IsIdentifiableAt f g Δ x u θStar := rfl

@[simp, grind =] theorem isIdentifiableAt_iff {f : Euc n → Euc n}
    {g : Euc n → Matrix (Fin n) (Fin m) ℝ} {Δ : Euc n → Matrix (Fin n) (Fin p) ℝ}
    {x : Euc n} {u : Euc m} {θStar : Euc p} : IsIdentifiableAt f g Δ x u θStar ↔
      ∀ θ : Euc p, uncertainField f g Δ u θ x = uncertainField f g Δ u θStar x → θ = θStar :=
  Iff.rfl
@[simp, grind =] theorem isUnidentifiableAt_iff {f : Euc n → Euc n}
    {g : Euc n → Matrix (Fin n) (Fin m) ℝ} {Δ : Euc n → Matrix (Fin n) (Fin p) ℝ}
    {x : Euc n} {u : Euc m} {θStar : Euc p} :
    IsUnidentifiableAt f g Δ x u θStar ↔ ¬ IsIdentifiableAt f g Δ x u θStar := Iff.rfl

theorem isIdentifiableAt_iff_nullSpace_eq_bot (f : Euc n → Euc n)
    (g : Euc n → Matrix (Fin n) (Fin m) ℝ) (Δ : Euc n → Matrix (Fin n) (Fin p) ℝ)
    (x : Euc n) (u : Euc m) (θStar : Euc p) :
    IsIdentifiableAt f g Δ x u θStar ↔ nullSpace (Δ x) = ⊥ := by
  rw [isIdentifiableAt_iff, Submodule.eq_bot_iff]; constructor
  · intro hid w hw
    have heq : uncertainField f g Δ u (θStar + w) x = uncertainField f g Δ u θStar x := by
      simp [uncertainField, mem_nullSpace_iff.mp hw]
    simpa using congrArg (· - θStar) (hid (θStar + w) heq)
  · intro hbot θ heq
    have hsub : θ - θStar ∈ nullSpace (Δ x) := by
      rw [mem_nullSpace_iff, map_sub, sub_eq_zero]
      exact add_left_cancel (by simpa only [uncertainField] using heq)
    exact sub_eq_zero.mp (hbot (θ - θStar) hsub)

/-- Nontrivial regressor nullspace $\mathcal{N}(\Delta(x)) \ne \{0\}$ implies unidentifiability. -/
theorem isUnidentifiableAt_of_nontrivial_nullSpace {f : Euc n → Euc n}
    {g : Euc n → Matrix (Fin n) (Fin m) ℝ} {Δ : Euc n → Matrix (Fin n) (Fin p) ℝ}
    {x : Euc n} {u : Euc m} {θStar : Euc p} (hnull : nullSpace (Δ x) ≠ ⊥) :
    IsUnidentifiableAt f g Δ x u θStar :=
  mt (isIdentifiableAt_iff_nullSpace_eq_bot f g Δ x u θStar).mp hnull

/-- Persistence of excitation (PE) of $\phi : \mathbb{R} \to \mathbb{R}^{p \times r}$. -/
def IsPersistentlyExcited (φ : ℝ → Matrix (Fin p) (Fin r) ℝ) : Prop :=
  ∃ T > 0, ∃ ε₁ > 0, ∃ ε₂ > 0, ∀ t ≥ 0, ∀ w : Euc p,
    IntervalIntegrable (fun s ↦ ‖(φ s)ᵀ.toEuclideanLin w‖ ^ 2) volume t (t + T) ∧
    ε₁ * ‖w‖ ^ 2 ≤ ∫ s in t..(t + T), ‖(φ s)ᵀ.toEuclideanLin w‖ ^ 2 ∧
    ∫ s in t..(t + T), ‖(φ s)ᵀ.toEuclideanLin w‖ ^ 2 ≤ ε₂ * ‖w‖ ^ 2
theorem isPersistentlyExcited_def (φ : ℝ → Matrix (Fin p) (Fin r) ℝ) :
    IsPersistentlyExcited φ = (∃ T > 0, ∃ ε₁ > 0, ∃ ε₂ > 0, ∀ t ≥ 0, ∀ w : Euc p,
      IntervalIntegrable (fun s ↦ ‖(φ s)ᵀ.toEuclideanLin w‖ ^ 2) volume t (t + T) ∧
      ε₁ * ‖w‖ ^ 2 ≤ ∫ s in t..(t + T), ‖(φ s)ᵀ.toEuclideanLin w‖ ^ 2 ∧
      ∫ s in t..(t + T), ‖(φ s)ᵀ.toEuclideanLin w‖ ^ 2 ≤ ε₂ * ‖w‖ ^ 2) := rfl
@[simp, grind =] theorem isPersistentlyExcited_iff {φ : ℝ → Matrix (Fin p) (Fin r) ℝ} :
    IsPersistentlyExcited φ ↔ ∃ T > 0, ∃ ε₁ > 0, ∃ ε₂ > 0, ∀ t ≥ 0, ∀ w : Euc p,
      IntervalIntegrable (fun s ↦ ‖(φ s)ᵀ.toEuclideanLin w‖ ^ 2) volume t (t + T) ∧
      ε₁ * ‖w‖ ^ 2 ≤ ∫ s in t..(t + T), ‖(φ s)ᵀ.toEuclideanLin w‖ ^ 2 ∧
      ∫ s in t..(t + T), ‖(φ s)ᵀ.toEuclideanLin w‖ ^ 2 ≤ ε₂ * ‖w‖ ^ 2 := Iff.rfl

theorem norm_transpose_toEuclideanLin_sq (M : Matrix (Fin p) (Fin r) ℝ) (w : Euc p) :
    ‖Mᵀ.toEuclideanLin w‖ ^ 2 = inner ℝ w ((M * Mᵀ).toEuclideanLin w) := by
  have hct : Mᵀᴴ = M := by ext i j; simp
  have hadj : M.toEuclideanLin = LinearMap.adjoint Mᵀ.toEuclideanLin := by
    simpa only [hct] using (Matrix.toEuclideanLin_conjTranspose_eq_adjoint Mᵀ)
  rw [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_right, ← hadj]
  congr 1; apply WithLp.ofLp_injective 2; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

/-- If $w \ne 0$ lies in $\mathcal{N}(\Delta(x(r)))$ for all $r \ge 0$, then
$r \mapsto \Delta(x(r))^\top$ is not persistently excited. -/
theorem not_isPersistentlyExcited_transpose_of_common_nullVec
    {Δ : Euc n → Matrix (Fin n) (Fin p) ℝ} {x : ℝ → Euc n} {w : Euc p}
    (hw_ne : w ≠ 0) (hw_null : ∀ r ≥ 0, w ∈ nullSpace (Δ (x r))) :
    ¬ IsPersistentlyExcited (fun r ↦ (Δ (x r))ᵀ) := by
  rintro ⟨T, hT, ε₁, hε₁, _, _, hpe⟩
  have hlow := (hpe 0 le_rfl w).2.1
  have hint_zero : ∫ r in (0 : ℝ)..(0 + T), ‖((Δ (x r))ᵀ)ᵀ.toEuclideanLin w‖ ^ 2 = 0 := by
    have hcongr : Set.EqOn (fun r ↦ ‖((Δ (x r))ᵀ)ᵀ.toEuclideanLin w‖ ^ 2)
        (fun _ ↦ (0 : ℝ)) (Set.uIcc 0 (0 + T)) := fun r hr ↦ by
      rw [Set.uIcc_of_le (by linarith : (0 : ℝ) ≤ 0 + T)] at hr; dsimp only
      rw [Matrix.transpose_transpose, mem_nullSpace_iff.mp (hw_null r hr.1), norm_zero, sq,
        mul_zero]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
  rw [hint_zero] at hlow; linarith [mul_pos hε₁ (pow_pos (norm_pos_iff.mpr hw_ne) 2)]

/-- Non-vacuity witness: the constant identity matrix signal is persistently excited. -/
theorem isPersistentlyExcited_const_one (p : ℕ) :
    IsPersistentlyExcited (fun _ : ℝ ↦ (1 : Matrix (Fin p) (Fin p) ℝ)) := by
  refine ⟨1, zero_lt_one, 1, zero_lt_one, 1, zero_lt_one, fun t _ w ↦ ?_⟩
  have hid : (fun _ : ℝ ↦ ‖(1 : Matrix (Fin p) (Fin p) ℝ)ᵀ.toEuclideanLin w‖ ^ 2) =
      fun _ ↦ ‖w‖ ^ 2 := by ext _; congr 2; apply WithLp.ofLp_injective 2; simp
  rw [hid, intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul]
  exact ⟨intervalIntegrable_const, le_rfl, le_rfl⟩

end IdentifiabilityAndPE

end Papers.arxiv_2204_10453

module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Nicolò Dal Fabbro, Subhrakanti Dey,
Michele Rossi, and Luca Schenato, "SHED: A Newton-type algorithm for federated learning
based on incremental Hessian eigenvector sharing", arXiv:2202.05800 (v2),
https://arxiv.org/abs/2202.05800.
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2202_05800.LeastSquares

import PaperLib.Analysis.Matrix.Loewner.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Federated Least Squares (SHED-LS) Convergence and Weighted Generalization

Formalization of federated least-squares optimization via SHED-LS, weighted-average heterogeneous
sample-size extensions, and a non-diagonal, non-commuting two-agent intended-domain witness
(`arXiv:2202.05800v2`, `section_2.tex` and `section_3.tex`):

1. **Federated SHED-LS and weighted generalization**: `fedLSLocalApprox`, `fedLSGlobalApprox`,
`fedLSGlobalApprox_posDef`,
   `fedLSGlobalApprox_descent_dir`, `fedLSRhoBar`, `fedLSMinEigBar`, `fedLSContraction`,
   `fedWeightedAvgMatrix`, `fedWeightedContraction`, `norm_ntUpdate_quadCost_fedWeightedLS_le`,
   `fedWeighted_lsAgentCost_eq`, `norm_ntUpdate_quadCost_fedLS_le`, `shedLSEEPCount`,
   `shedLSTrajectory`, `norm_shedLSTrajectory_sub_succ_le`, `norm_shedLSTrajectory_sub_le`,
   `shedLSContraction_antitone`, `ntUpdate_quadCost_fedLS_eq_of_ge`, and
   `shedLSTrajectory_eq_of_ge`.
2. **Non-diagonal, non-commuting `M = 2, n = 2` witness**: `witnessAltMat2D`, `witnessFedPair`,
   `witnessFedPair_posDef`, `witnessFedPair_noncomm`, `witnessFedPair_contractions`, and
   `witnessFedPair_shedLSTrajectory_exact`.

## Main declarations

* `fedLSLocalApprox`, `fedLSGlobalApprox`, `fedLSGlobalApprox_posDef`,
  `fedLSGlobalApprox_descent_dir`, `fedLSRhoBar`, `fedLSMinEigBar`, `fedLSContraction`,
  `fedLSContraction_nonneg_and_lt_one`, `fedLSContraction_antitone`,
  `fedLSContraction_eq_zero_of_ge`, `norm_ntUpdate_quadCost_fedLS_le`,
  `ntUpdate_quadCost_fedLS_eq_of_ge`.
* `shedLSEEPCount`, `shedLSEEPCount_mono`, `shedLSTrajectory`,
  `norm_shedLSTrajectory_sub_succ_le`, `norm_shedLSTrajectory_sub_le`,
  `shedLSContraction_antitone`, `shedLSTrajectory_eq_of_ge`.
* `fedWeightedAvgMatrix`, `fedWeightedAvgMatrix_uniform`, `fedWeightedContraction`,
  `fedWeightedContraction_nonneg_and_lt_one`, `fedWeightedContraction_antitone`,
  `fedWeightedContraction_eq_zero_of_ge`, `norm_ntUpdate_quadCost_fedWeightedLS_le`,
  `fedWeighted_lsAgentCost_eq`.
* `witnessAltMat2D`, `witnessAltMat2D_posDef`, `witnessFedPair`, `witnessFedPair_posDef`,
  `witnessFedPair_noncomm`, `witnessFedPair_contractions`,
  `witnessFedPair_shedLSTrajectory_exact`.

## Source correspondence

* `section_3.tex`:
  `fedLSLocalApprox`, `fedLSGlobalApprox`, `fedLSGlobalApprox_posDef`,
  `fedLSGlobalApprox_descent_dir`, `fedLSRhoBar`, `fedLSMinEigBar`, `fedLSContraction`,
  `shedLSEEPCount`, `shedLSTrajectory`, `norm_ntUpdate_quadCost_fedLS_le`,
  `norm_shedLSTrajectory_sub_succ_le`, `norm_shedLSTrajectory_sub_le`,
  `shedLSContraction_antitone`, `shedLSTrajectory_eq_of_ge`.
* `section_2.tex` and `section_3.tex` (heterogeneous dataset weights $p_i = N_i / N$):
  `fedWeightedAvgMatrix`, `fedWeightedContraction`, `norm_ntUpdate_quadCost_fedWeightedLS_le`,
  `fedWeighted_lsAgentCost_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2202_05800

open InnerProductSpace Matrix Optimization Unitary
open scoped MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace

/-! ### Federated Least Squares (SHED-LS) and Weighted Generalization -/

section FederatedLS

private lemma l2_opNorm_inv_le_of_smul_one_le {n : ℕ} [NeZero n] {B : Matrix (Fin n) (Fin n) ℝ}
    {r : ℝ} (hr : 0 < r) (hB : r • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ B) : ‖B⁻¹‖ ≤ r⁻¹ := by
  have hB_pos : B.PosDef := by
    simpa only [add_sub_cancel] using
      (Matrix.PosDef.one.smul hr).add_posSemidef (Matrix.le_iff.mp hB)
  have hinv_le : B⁻¹ ≤ r⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    have hle := (Matrix.PosDef.one.smul hr).inv_le_inv hB
    have hinv_r :
        (r • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ = r⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      let _ : Invertible r := invertibleOfNonzero hr.ne'
      rw [Matrix.inv_smul _ r (by simp), inv_one, invOf_eq_inv]
    rwa [hinv_r] at hle
  have hBinv_pos : B⁻¹.PosDef := hB_pos.inv
  rw [hBinv_pos.posSemidef.l2_opNorm_eq_eigenvalues₀_zero]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  let v : EuclideanSpace ℝ (Fin n) :=
    hBinv_pos.isHermitian.eigenvectorBasis (e ⟨0, Fintype.card_pos⟩)
  have hv_norm : v.ofLp ⬝ᵥ v.ofLp = 1 := by
    simp only [dotProduct, ← sq, ← EuclideanSpace.real_norm_sq_eq]
    rw [show ‖v‖ = 1 from
      hBinv_pos.isHermitian.eigenvectorBasis.norm_eq_one (e ⟨0, Fintype.card_pos⟩), one_pow]
  have hmul : B⁻¹ *ᵥ v.ofLp =
      hBinv_pos.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ • v.ofLp := by
    have hm := hBinv_pos.isHermitian.mulVec_eigenvectorBasis (e ⟨0, Fintype.card_pos⟩)
    rwa [Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq] at hm
  have hnn := (Matrix.le_iff.mp hinv_le).dotProduct_mulVec_nonneg v.ofLp
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg, hmul, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_smul, dotProduct_smul, hv_norm, smul_eq_mul, smul_eq_mul,
    mul_one, mul_one] at hnn
  exact hnn

/-- Agent `i`'s local SHED-LS Hessian approximation retaining the top `q i` eigenpairs and
replacing the remaining tail eigenvalues by `lsRhoStar (H i) (hH i) (q i)`. -/
@[expose]
noncomputable def fedLSLocalApprox {M n : ℕ} [NeZero n]
    (H : Fin M → Matrix (Fin n) (Fin n) ℝ) (hH : ∀ i, (H i).PosDef)
    (q : Fin M → ℕ) (i : Fin M) : Matrix (Fin n) (Fin n) ℝ :=
  spectralTruncApprox (H i) (hH i) (lsRhoStar (H i) (hH i) (q i)) (q i)

/-- Definitional expansion of `fedLSLocalApprox`. -/
theorem fedLSLocalApprox_def {M n : ℕ} [NeZero n]
    (H : Fin M → Matrix (Fin n) (Fin n) ℝ) (hH : ∀ i, (H i).PosDef)
    (q : Fin M → ℕ) (i : Fin M) :
    fedLSLocalApprox H hH q i =
      spectralTruncApprox (H i) (hH i) (lsRhoStar (H i) (hH i) (q i)) (q i) := rfl

private lemma fedLSLocalApprox_posDef {M n : ℕ} [NeZero n]
    (H : Fin M → Matrix (Fin n) (Fin n) ℝ) (hH : ∀ i, (H i).PosDef)
    (q : Fin M → ℕ) (i : Fin M) : (fedLSLocalApprox H hH q i).PosDef :=
  spectralTruncApprox_posDef (H i) (hH i) (lsRhoStar_pos (H i) (hH i) (q i)) (q i)

private lemma lsRhoStar_smul_le_fedLSLocalApprox {M n : ℕ} [NeZero n]
    (H : Fin M → Matrix (Fin n) (Fin n) ℝ) (hH : ∀ i, (H i).PosDef)
    (q : Fin M → ℕ) (i : Fin M) :
    lsRhoStar (H i) (hH i) (q i) • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ fedLSLocalApprox H hH q i :=
  smul_le_spectralTruncApprox_of_head (H i) (hH i) _ (q i) fun _ hk ↦
    (lsRhoStar_le_lsTailEig (H i) (hH i) (q i)).trans
      (lsTailEig_le_eigenvalues₀_of_lt (H i) (hH i) hk)

private lemma l2_opNorm_fedLSLocalApprox_sub {M n : ℕ} [NeZero n]
    (H : Fin M → Matrix (Fin n) (Fin n) ℝ) (hH : ∀ i, (H i).PosDef)
    (q : Fin M → ℕ) (i : Fin M) :
    ‖fedLSLocalApprox H hH q i - H i‖ = lsRhoStar (H i) (hH i) (q i) - lsMinEig (H i) (hH i) := by
  by_cases hqi : q i < n
  · refine l2_opNorm_spectralTruncApprox_sub (H i) (hH i) _ hqi ?_
    simp only [lsRhoStar_def, lsTailEig_def, lsMinEig_def, min_eq_left (Nat.le_sub_one_of_lt hqi),
      le_rfl]
  · have hge : n ≤ q i := Nat.le_of_not_lt hqi
    rw [fedLSLocalApprox_def, l2_opNorm_spectralTruncApprox_sub_of_le (H i) (hH i) _ hge,
      lsRhoStar_of_le (H i) (hH i) (le_trans (Nat.sub_le n 1) hge), sub_self]

/-- Aggregated global SHED-LS Hessian approximation equal to the arithmetic average of the local
approximations `fedLSLocalApprox H hH q`. -/
@[expose]
noncomputable def fedLSGlobalApprox {M n : ℕ} [NeZero n]
    (H : Fin M → Matrix (Fin n) (Fin n) ℝ) (hH : ∀ i, (H i).PosDef)
    (q : Fin M → ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fedAvgMatrix (fedLSLocalApprox H hH q)

/-- Definitional expansion of `fedLSGlobalApprox`. -/
theorem fedLSGlobalApprox_def {M n : ℕ} [NeZero n]
    (H : Fin M → Matrix (Fin n) (Fin n) ℝ) (hH : ∀ i, (H i).PosDef)
    (q : Fin M → ℕ) :
    fedLSGlobalApprox H hH q = fedAvgMatrix (fedLSLocalApprox H hH q) := rfl

/-- `fedLSGlobalApprox H hH q` is positive definite. -/
theorem fedLSGlobalApprox_posDef {M n : ℕ} [NeZero M] [NeZero n]
    (H : Fin M → Matrix (Fin n) (Fin n) ℝ) (hH : ∀ i, (H i).PosDef)
    (q : Fin M → ℕ) : (fedLSGlobalApprox H hH q).PosDef :=
  fedAvgMatrix_posDef (fedLSLocalApprox_posDef H hH q)

/-- Strict descent direction property for the global SHED-LS search direction when `θ ≠ θStar`. -/
theorem fedLSGlobalApprox_descent_dir {M n : ℕ} [NeZero M] [NeZero n]
    (H : Fin M → Matrix (Fin n) (Fin n) ℝ) (hH : ∀ i, (H i).PosDef)
    (q : Fin M → ℕ) {θ θStar : EuclideanSpace ℝ (Fin n)} (fStar : ℝ) (hne : θ ≠ θStar) :
    (-((fedLSGlobalApprox H hH q)⁻¹ *ᵥ
        (gradient (quadCost (fedAvgMatrix H) θStar fStar) θ).ofLp)) ⬝ᵥ
      (gradient (quadCost (fedAvgMatrix H) θStar fStar) θ).ofLp < 0 := by
  have hH_avg := fedAvgMatrix_posDef hH
  have hgrad :=
    gradient_quadCost (Matrix.isHermitian_iff_isSymm.mp hH_avg.isHermitian) θStar fStar θ
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hH_avg.isUnit
  have hg_ne : (gradient (quadCost (fedAvgMatrix H) θStar fStar) θ).ofLp ≠ 0 := by
    rw [hgrad, WithLp.ofLp_toLp]; intro h0
    have hmul := congrArg ((fedAvgMatrix H)⁻¹ *ᵥ ·) h0
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec,
      Matrix.mulVec_zero] at hmul
    exact hne (sub_eq_zero.mp ((WithLp.ofLp_eq_zero _).mp hmul))
  have hpos : 0 < (gradient (quadCost (fedAvgMatrix H) θStar fStar) θ).ofLp ⬝ᵥ
      ((fedLSGlobalApprox H hH q)⁻¹ *ᵥ
        (gradient (quadCost (fedAvgMatrix H) θStar fStar) θ).ofLp) := by
    simpa only [star_trivial] using
      (fedLSGlobalApprox_posDef H hH q).inv.dotProduct_mulVec_pos hg_ne
  rw [neg_dotProduct, dotProduct_comm]; linarith

/-- Arithmetic average $\bar{\rho}(\mathbf{q}) = \frac{1}{M} \sum_{i=1}^M \rho_i^*(q_i)$ of the
local optimal tail parameters. -/
@[expose]
noncomputable def fedLSRhoBar {M n : ℕ} [NeZero n]
    (H : Fin M → Matrix (Fin n) (Fin n) ℝ) (hH : ∀ i, (H i).PosDef) (q : Fin M → ℕ) : ℝ :=
  (M : ℝ)⁻¹ * ∑ i : Fin M, lsRhoStar (H i) (hH i) (q i)

/-- Definitional expansion of `fedLSRhoBar`. -/
theorem fedLSRhoBar_def {M n : ℕ} [NeZero n]
    (H : Fin M → Matrix (Fin n) (Fin n) ℝ) (hH : ∀ i, (H i).PosDef) (q : Fin M → ℕ) :
    fedLSRhoBar H hH q = (M : ℝ)⁻¹ * ∑ i : Fin M, lsRhoStar (H i) (hH i) (q i) := rfl

/-- Arithmetic average $\bar{\lambda}_n = \frac{1}{M} \sum_{i=1}^M \lambda_n^{(i)}$ of the
smallest local eigenvalues. -/
@[expose]
noncomputable def fedLSMinEigBar {M n : ℕ} [NeZero n]
    (H : Fin M → Matrix (Fin n) (Fin n) ℝ) (hH : ∀ i, (H i).PosDef) : ℝ :=
  (M : ℝ)⁻¹ * ∑ i : Fin M, lsMinEig (H i) (hH i)

/-- Definitional expansion of `fedLSMinEigBar`. -/
theorem fedLSMinEigBar_def {M n : ℕ} [NeZero n]
    (H : Fin M → Matrix (Fin n) (Fin n) ℝ) (hH : ∀ i, (H i).PosDef) :
    fedLSMinEigBar H hH = (M : ℝ)⁻¹ * ∑ i : Fin M, lsMinEig (H i) (hH i) := rfl

/-- Uniform SHED-LS contraction factor
$c(\mathbf{q}) = 1 - \bar{\lambda}_n / \bar{\rho}(\mathbf{q})$. -/
@[expose]
noncomputable def fedLSContraction {M n : ℕ} [NeZero n]
    (H : Fin M → Matrix (Fin n) (Fin n) ℝ) (hH : ∀ i, (H i).PosDef) (q : Fin M → ℕ) : ℝ :=
  1 - fedLSMinEigBar H hH / fedLSRhoBar H hH q

/-- Definitional expansion of `fedLSContraction`. -/
theorem fedLSContraction_def {M n : ℕ} [NeZero n]
    (H : Fin M → Matrix (Fin n) (Fin n) ℝ) (hH : ∀ i, (H i).PosDef) (q : Fin M → ℕ) :
    fedLSContraction H hH q = 1 - fedLSMinEigBar H hH / fedLSRhoBar H hH q := rfl

/-- Weighted federated matrix average $\sum_{i=1}^M p_i A_i$. -/
@[expose]
noncomputable def fedWeightedAvgMatrix {M n : ℕ} (p : Fin M → ℝ)
    (A : Fin M → Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  ∑ i : Fin M, p i • A i

/-- Definitional expansion of `fedWeightedAvgMatrix`. -/
theorem fedWeightedAvgMatrix_def {M n : ℕ} (p : Fin M → ℝ)
    (A : Fin M → Matrix (Fin n) (Fin n) ℝ) :
    fedWeightedAvgMatrix p A = ∑ i : Fin M, p i • A i := rfl

/-- Entrywise evaluation of `fedWeightedAvgMatrix p A`. -/
@[simp, grind =]
theorem fedWeightedAvgMatrix_apply {M n : ℕ} (p : Fin M → ℝ)
    (A : Fin M → Matrix (Fin n) (Fin n) ℝ) (j k : Fin n) :
    fedWeightedAvgMatrix p A j k = ∑ i : Fin M, p i * A i j k := by
  simp [fedWeightedAvgMatrix_def, Matrix.sum_apply]

/-- Weighted average with uniform weights `fun _ ↦ (M : ℝ)⁻¹` equals `fedAvgMatrix`. -/
theorem fedWeightedAvgMatrix_uniform {M n : ℕ} (A : Fin M → Matrix (Fin n) (Fin n) ℝ) :
    fedWeightedAvgMatrix (fun _ : Fin M ↦ (M : ℝ)⁻¹) A = fedAvgMatrix A := by
  rw [fedWeightedAvgMatrix_def, fedAvgMatrix_def, ← Finset.smul_sum]

/-- Weighted SHED-LS contraction rate $1 - \bar{\lambda}_{n,p} / \bar{\rho}_p(\mathbf{q})$. -/
@[expose]
noncomputable def fedWeightedContraction {M n : ℕ} [NeZero n] (p : Fin M → ℝ)
    (H : Fin M → Matrix (Fin n) (Fin n) ℝ) (hH : ∀ i, (H i).PosDef) (q : Fin M → ℕ) : ℝ :=
  1 - (∑ i : Fin M, p i * lsMinEig (H i) (hH i)) /
    (∑ i : Fin M, p i * lsRhoStar (H i) (hH i) (q i))

/-- Definitional expansion of `fedWeightedContraction`. -/
theorem fedWeightedContraction_def {M n : ℕ} [NeZero n] (p : Fin M → ℝ)
    (H : Fin M → Matrix (Fin n) (Fin n) ℝ) (hH : ∀ i, (H i).PosDef) (q : Fin M → ℕ) :
    fedWeightedContraction p H hH q =
      1 - (∑ i : Fin M, p i * lsMinEig (H i) (hH i)) /
        (∑ i : Fin M, p i * lsRhoStar (H i) (hH i) (q i)) := rfl

private lemma fedWeighted_sums_bounds {M n : ℕ} [NeZero M] [NeZero n] {p : Fin M → ℝ}
    (hp : ∀ i : Fin M, 0 < p i) (H : Fin M → Matrix (Fin n) (Fin n) ℝ)
    (hH : ∀ i, (H i).PosDef) (q : Fin M → ℕ) :
    0 < ∑ i : Fin M, p i * lsMinEig (H i) (hH i) ∧
      ∑ i : Fin M, p i * lsMinEig (H i) (hH i) ≤
        ∑ i : Fin M, p i * lsRhoStar (H i) (hH i) (q i) ∧
      0 < ∑ i : Fin M, p i * lsRhoStar (H i) (hH i) (q i) := by
  have hmin : 0 < ∑ i : Fin M, p i * lsMinEig (H i) (hH i) :=
    Finset.sum_pos (fun i _ ↦ mul_pos (hp i) (lsMinEig_pos (H i) (hH i))) Finset.univ_nonempty
  have hle : ∑ i : Fin M, p i * lsMinEig (H i) (hH i) ≤
      ∑ i : Fin M, p i * lsRhoStar (H i) (hH i) (q i) :=
    Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left (lsMinEig_le_lsRhoStar (H i) (hH i) (q i)) (hp i).le
  exact ⟨hmin, hle, lt_of_lt_of_le hmin hle⟩

/-- Weighted SHED-LS contraction lies in `[0, 1)`. -/
theorem fedWeightedContraction_nonneg_and_lt_one {M n : ℕ} [NeZero M] [NeZero n]
    {p : Fin M → ℝ} (hp : ∀ i : Fin M, 0 < p i)
    (H : Fin M → Matrix (Fin n) (Fin n) ℝ) (hH : ∀ i, (H i).PosDef) (q : Fin M → ℕ) :
    0 ≤ fedWeightedContraction p H hH q ∧ fedWeightedContraction p H hH q < 1 := by
  obtain ⟨hmin, hle, hrho⟩ := fedWeighted_sums_bounds hp H hH q
  rw [fedWeightedContraction_def]
  exact ⟨sub_nonneg.mpr ((div_le_one hrho).mpr hle), sub_lt_self 1 (div_pos hmin hrho)⟩

/-- Monotonicity of `fedWeightedContraction` in `q`. -/
theorem fedWeightedContraction_antitone {M n : ℕ} [NeZero M] [NeZero n] {p : Fin M → ℝ}
    (hp : ∀ i : Fin M, 0 < p i) (H : Fin M → Matrix (Fin n) (Fin n) ℝ)
    (hH : ∀ i, (H i).PosDef) {q₁ q₂ : Fin M → ℕ} (hq : ∀ i, q₁ i ≤ q₂ i) :
    fedWeightedContraction p H hH q₂ ≤ fedWeightedContraction p H hH q₁ := by
  obtain ⟨hmin, _, hrho₂⟩ := fedWeighted_sums_bounds hp H hH q₂
  have hrho_le : ∑ i : Fin M, p i * lsRhoStar (H i) (hH i) (q₂ i) ≤
      ∑ i : Fin M, p i * lsRhoStar (H i) (hH i) (q₁ i) :=
    Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left (lsRhoStar_antitone (H i) (hH i) (hq i)) (hp i).le
  have hdiv := div_le_div_of_nonneg_left hmin.le hrho₂ hrho_le
  rw [fedWeightedContraction_def, fedWeightedContraction_def]; linarith

/-- Finite-step vanishing of `fedWeightedContraction` when `∀ i, n - 1 ≤ q i`. -/
theorem fedWeightedContraction_eq_zero_of_ge {M n : ℕ} [NeZero M] [NeZero n] {p : Fin M → ℝ}
    (hp : ∀ i : Fin M, 0 < p i) (H : Fin M → Matrix (Fin n) (Fin n) ℝ)
    (hH : ∀ i, (H i).PosDef) {q : Fin M → ℕ} (hq : ∀ i, n - 1 ≤ q i) :
    fedWeightedContraction p H hH q = 0 := by
  obtain ⟨hmin, _, _⟩ := fedWeighted_sums_bounds hp H hH q
  have hrho_eq : ∑ i : Fin M, p i * lsRhoStar (H i) (hH i) (q i) =
      ∑ i : Fin M, p i * lsMinEig (H i) (hH i) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [lsRhoStar_of_le (H i) (hH i) (hq i)]
  rw [fedWeightedContraction_def, hrho_eq, div_self hmin.ne', sub_self]

/-- Weighted federated SHED-LS one-step contraction bound. -/
theorem norm_ntUpdate_quadCost_fedWeightedLS_le {M n : ℕ} [NeZero M] [NeZero n]
    {p : Fin M → ℝ} (hp : ∀ i : Fin M, 0 < p i)
    (H : Fin M → Matrix (Fin n) (Fin n) ℝ) (hH : ∀ i, (H i).PosDef)
    (q : Fin M → ℕ) (θ θStar : EuclideanSpace ℝ (Fin n)) (fStar : ℝ) :
    ‖ntUpdate (quadCost (fedWeightedAvgMatrix p H) θStar fStar)
        (fedWeightedAvgMatrix p (fedLSLocalApprox H hH q)) 1 θ - θStar‖ ≤
      fedWeightedContraction p H hH q * ‖θ - θStar‖ := by
  let Hhat := fedWeightedAvgMatrix p (fedLSLocalApprox H hH q)
  let Hbar := fedWeightedAvgMatrix p H
  have hHbar_pos : Hbar.PosDef :=
    Matrix.PosDef.finset_sum Finset.univ_nonempty fun i _ ↦ (hH i).smul (hp i)
  have hHhat_pos : Hhat.PosDef :=
    Matrix.PosDef.finset_sum Finset.univ_nonempty fun i _ ↦
      (fedLSLocalApprox_posDef H hH q i).smul (hp i)
  have hdet : IsUnit Hhat.det := (Matrix.isUnit_iff_isUnit_det Hhat).mp hHhat_pos.isUnit
  obtain ⟨_, _, hrho⟩ := fedWeighted_sums_bounds hp H hH q
  have hloew : (∑ i : Fin M, p i * lsRhoStar (H i) (hH i) (q i)) •
      (1 : Matrix (Fin n) (Fin n) ℝ) ≤ Hhat := by
    rw [Finset.sum_smul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← smul_smul]
    exact smul_le_smul_of_nonneg_left (lsRhoStar_smul_le_fedLSLocalApprox H hH q i) (hp i).le
  have hinv_le := l2_opNorm_inv_le_of_smul_one_le hrho hloew
  have hdiff_le : ‖Hhat - Hbar‖ ≤
      ∑ i : Fin M, p i * lsRhoStar (H i) (hH i) (q i) -
        ∑ i : Fin M, p i * lsMinEig (H i) (hH i) := by
    have hsub_eq : Hhat - Hbar = ∑ i : Fin M, p i • (fedLSLocalApprox H hH q i - H i) := by
      simp only [Hhat, Hbar, fedWeightedAvgMatrix_def, ← Finset.sum_sub_distrib, smul_sub]
    rw [hsub_eq]
    calc ‖∑ i : Fin M, p i • (fedLSLocalApprox H hH q i - H i)‖
        ≤ ∑ i : Fin M, ‖p i • (fedLSLocalApprox H hH q i - H i)‖ := norm_sum_le Finset.univ _
      _ = ∑ i : Fin M, p i * (lsRhoStar (H i) (hH i) (q i) - lsMinEig (H i) (hH i)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [norm_smul, Real.norm_of_nonneg (hp i).le, l2_opNorm_fedLSLocalApprox_sub]
      _ = _ := by simp only [mul_sub, Finset.sum_sub_distrib]
  have hop :
      ‖(1 : Matrix (Fin n) (Fin n) ℝ) - Hhat⁻¹ * Hbar‖ ≤ fedWeightedContraction p H hH q := by
    calc ‖(1 : Matrix (Fin n) (Fin n) ℝ) - Hhat⁻¹ * Hbar‖
        = ‖Hhat⁻¹ * (Hhat - Hbar)‖ := by rw [Matrix.mul_sub, Matrix.nonsing_inv_mul Hhat hdet]
      _ ≤ ‖Hhat⁻¹‖ * ‖Hhat - Hbar‖ := norm_mul_le _ _
      _ ≤ (∑ i : Fin M, p i * lsRhoStar (H i) (hH i) (q i))⁻¹ *
            (∑ i : Fin M, p i * lsRhoStar (H i) (hH i) (q i) -
              ∑ i : Fin M, p i * lsMinEig (H i) (hH i)) :=
          mul_le_mul hinv_le hdiff_le (norm_nonneg _) (inv_nonneg.mpr hrho.le)
      _ = fedWeightedContraction p H hH q := by
          rw [fedWeightedContraction_def]; field_simp [hrho.ne']
  have hstep := norm_ntUpdate_quadratic_sub_le _ Hhat Hbar 1 θ θStar
    (gradient_quadCost (Matrix.isHermitian_iff_isSymm.mp hHbar_pos.isHermitian) θStar fStar θ)
  rw [one_smul] at hstep
  exact hstep.trans (mul_le_mul_of_nonneg_right hop (norm_nonneg _))

/-- Weighted average of local empirical least-squares costs with `p_i = N_i / ∑ j, N_j` equals the
global empirical least-squares cost. -/
theorem fedWeighted_lsAgentCost_eq {M n : ℕ} {N : Fin M → ℕ} (hN : ∀ i, 0 < N i)
    (X : ∀ i : Fin M, Matrix (Fin n) (Fin (N i)) ℝ) (y : ∀ i : Fin M, Fin (N i) → ℝ)
    (μ : ℝ) (θ : EuclideanSpace ℝ (Fin n)) (hsum_pos : (0 : ℝ) < ∑ j : Fin M, (N j : ℝ)) :
    let p : Fin M → ℝ := fun i ↦ (N i : ℝ) / ∑ j : Fin M, (N j : ℝ)
    ∑ i : Fin M, p i * lsAgentCost (X i) (y i) μ θ =
      (1 / (2 * ∑ j : Fin M, (N j : ℝ))) *
          ∑ i : Fin M, ∑ k : Fin (N i), (((X i)ᵀ *ᵥ θ.ofLp) k - y i k) ^ 2 +
        (μ / 2) * ‖θ‖ ^ 2 := by
  intro p
  have hp_sum : ∑ i : Fin M, p i = 1 := by rw [← Finset.sum_div, div_self hsum_pos.ne']
  have hterm : ∀ i : Fin M,
      p i * lsAgentCost (X i) (y i) μ θ =
        (1 / (2 * ∑ j : Fin M, (N j : ℝ))) *
            ∑ k : Fin (N i), (((X i)ᵀ *ᵥ θ.ofLp) k - y i k) ^ 2 +
          p i * ((μ / 2) * ‖θ‖ ^ 2) := fun i ↦ by
    have hNi_ne : (N i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hN i).ne'
    rw [lsAgentCost_def, mul_add, ← mul_assoc]; congr 2
    dsimp [p]; field_simp [hNi_ne, hsum_pos.ne']
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hp_sum, one_mul]

/-- Uniform SHED-LS contraction rate lies in `[0, 1)`. -/
theorem fedLSContraction_nonneg_and_lt_one {M n : ℕ} [NeZero M] [NeZero n]
    (H : Fin M → Matrix (Fin n) (Fin n) ℝ) (hH : ∀ i, (H i).PosDef) (q : Fin M → ℕ) :
    0 ≤ fedLSContraction H hH q ∧ fedLSContraction H hH q < 1 := by
  have hp : ∀ _ : Fin M, 0 < (M : ℝ)⁻¹ := fun _ ↦ inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos M))
  simpa only [fedWeightedContraction_def, ← Finset.mul_sum, fedLSContraction_def,
    fedLSMinEigBar_def, fedLSRhoBar_def] using fedWeightedContraction_nonneg_and_lt_one hp H hH q

/-- Monotonicity of `fedLSContraction` in `q`. -/
theorem fedLSContraction_antitone {M n : ℕ} [NeZero M] [NeZero n]
    (H : Fin M → Matrix (Fin n) (Fin n) ℝ) (hH : ∀ i, (H i).PosDef)
    {q₁ q₂ : Fin M → ℕ} (hq : ∀ i, q₁ i ≤ q₂ i) :
    fedLSContraction H hH q₂ ≤ fedLSContraction H hH q₁ := by
  have hp : ∀ _ : Fin M, 0 < (M : ℝ)⁻¹ := fun _ ↦ inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos M))
  simpa only [fedWeightedContraction_def, ← Finset.mul_sum, fedLSContraction_def,
    fedLSMinEigBar_def, fedLSRhoBar_def] using fedWeightedContraction_antitone hp H hH hq

/-- Finite-step vanishing of `fedLSContraction` when `∀ i, n - 1 ≤ q i`. -/
theorem fedLSContraction_eq_zero_of_ge {M n : ℕ} [NeZero M] [NeZero n]
    (H : Fin M → Matrix (Fin n) (Fin n) ℝ) (hH : ∀ i, (H i).PosDef)
    {q : Fin M → ℕ} (hq : ∀ i, n - 1 ≤ q i) : fedLSContraction H hH q = 0 := by
  have hp : ∀ _ : Fin M, 0 < (M : ℝ)⁻¹ := fun _ ↦ inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos M))
  simpa only [fedWeightedContraction_def, ← Finset.mul_sum, fedLSContraction_def,
    fedLSMinEigBar_def, fedLSRhoBar_def] using fedWeightedContraction_eq_zero_of_ge hp H hH hq

/-- One-step SHED-LS contraction bound in Euclidean norm. -/
theorem norm_ntUpdate_quadCost_fedLS_le {M n : ℕ} [NeZero M] [NeZero n]
    (H : Fin M → Matrix (Fin n) (Fin n) ℝ) (hH : ∀ i, (H i).PosDef)
    (q : Fin M → ℕ) (θ θStar : EuclideanSpace ℝ (Fin n)) (fStar : ℝ) :
    ‖ntUpdate (quadCost (fedAvgMatrix H) θStar fStar) (fedLSGlobalApprox H hH q) 1 θ - θStar‖ ≤
      fedLSContraction H hH q * ‖θ - θStar‖ := by
  have hp : ∀ _ : Fin M, 0 < (M : ℝ)⁻¹ := fun _ ↦ inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos M))
  simpa only [fedWeightedAvgMatrix_uniform, fedWeightedContraction_def, ← Finset.mul_sum,
    fedLSContraction_def, fedLSMinEigBar_def, fedLSRhoBar_def, fedLSGlobalApprox_def] using
    norm_ntUpdate_quadCost_fedWeightedLS_le hp H hH q θ θStar fStar

/-- Exact one-step convergence of SHED-LS to `θStar` when `∀ i, n - 1 ≤ q i`. -/
theorem ntUpdate_quadCost_fedLS_eq_of_ge {M n : ℕ} [NeZero M] [NeZero n]
    (H : Fin M → Matrix (Fin n) (Fin n) ℝ) (hH : ∀ i, (H i).PosDef)
    {q : Fin M → ℕ} (hq : ∀ i, n - 1 ≤ q i) (θ θStar : EuclideanSpace ℝ (Fin n)) (fStar : ℝ) :
    ntUpdate (quadCost (fedAvgMatrix H) θStar fStar) (fedLSGlobalApprox H hH q) 1 θ = θStar := by
  have hbound := norm_ntUpdate_quadCost_fedLS_le H hH q θ θStar fStar
  rw [fedLSContraction_eq_zero_of_ge H hH hq, zero_mul] at hbound
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hbound)

/-- Cumulative shared eigenpair count sequence $q_t^{(i)}$ generated from per-round increments
`d`. -/
@[expose]
def shedLSEEPCount {M : ℕ} (d : ℕ → Fin M → ℕ) : ℕ → Fin M → ℕ
  | 0 => d 0
  | t + 1 => fun i ↦ shedLSEEPCount d t i + d (t + 1) i

/-- Initial value of `shedLSEEPCount d` at `t = 0`. -/
@[simp, grind =]
theorem shedLSEEPCount_zero {M : ℕ} (d : ℕ → Fin M → ℕ) : shedLSEEPCount d 0 = d 0 := rfl

/-- Step recurrence of `shedLSEEPCount d` at `t + 1`. -/
@[simp, grind =]
theorem shedLSEEPCount_succ {M : ℕ} (d : ℕ → Fin M → ℕ) (t : ℕ) (i : Fin M) :
    shedLSEEPCount d (t + 1) i = shedLSEEPCount d t i + d (t + 1) i := rfl

/-- Cumulative eigenpair counts in `shedLSEEPCount d` are nondecreasing in `t`. -/
theorem shedLSEEPCount_mono {M : ℕ} (d : ℕ → Fin M → ℕ) {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂)
    (i : Fin M) : shedLSEEPCount d t₁ i ≤ shedLSEEPCount d t₂ i := by
  induction ht with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (Nat.le_add_right _ _)

/-- Parameter iterate sequence generated by federated SHED-LS starting from `θ₀`. -/
@[expose]
noncomputable def shedLSTrajectory {M n : ℕ} [NeZero n]
    (H : Fin M → Matrix (Fin n) (Fin n) ℝ) (hH : ∀ i, (H i).PosDef)
    (θStar : EuclideanSpace ℝ (Fin n)) (fStar : ℝ)
    (d : ℕ → Fin M → ℕ) (θ₀ : EuclideanSpace ℝ (Fin n)) : ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => θ₀
  | t + 1 =>
    ntUpdate (quadCost (fedAvgMatrix H) θStar fStar)
      (fedLSGlobalApprox H hH (shedLSEEPCount d t)) 1
      (shedLSTrajectory H hH θStar fStar d θ₀ t)

/-- Initial iterate of `shedLSTrajectory` at `t = 0`. -/
@[simp, grind =]
theorem shedLSTrajectory_zero {M n : ℕ} [NeZero n]
    (H : Fin M → Matrix (Fin n) (Fin n) ℝ) (hH : ∀ i, (H i).PosDef)
    (θStar : EuclideanSpace ℝ (Fin n)) (fStar : ℝ)
    (d : ℕ → Fin M → ℕ) (θ₀ : EuclideanSpace ℝ (Fin n)) :
    shedLSTrajectory H hH θStar fStar d θ₀ 0 = θ₀ := rfl

/-- One-step update recurrence of `shedLSTrajectory` at `t + 1`. -/
@[simp, grind =]
theorem shedLSTrajectory_succ {M n : ℕ} [NeZero n]
    (H : Fin M → Matrix (Fin n) (Fin n) ℝ) (hH : ∀ i, (H i).PosDef)
    (θStar : EuclideanSpace ℝ (Fin n)) (fStar : ℝ)
    (d : ℕ → Fin M → ℕ) (θ₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    shedLSTrajectory H hH θStar fStar d θ₀ (t + 1) =
      ntUpdate (quadCost (fedAvgMatrix H) θStar fStar)
        (fedLSGlobalApprox H hH (shedLSEEPCount d t)) 1
        (shedLSTrajectory H hH θStar fStar d θ₀ t) := rfl

/-- One-step Euclidean error contraction along `shedLSTrajectory`. -/
theorem norm_shedLSTrajectory_sub_succ_le {M n : ℕ} [NeZero M] [NeZero n]
    (H : Fin M → Matrix (Fin n) (Fin n) ℝ) (hH : ∀ i, (H i).PosDef)
    (θStar : EuclideanSpace ℝ (Fin n)) (fStar : ℝ)
    (d : ℕ → Fin M → ℕ) (θ₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    ‖shedLSTrajectory H hH θStar fStar d θ₀ (t + 1) - θStar‖ ≤
      fedLSContraction H hH (shedLSEEPCount d t) *
        ‖shedLSTrajectory H hH θStar fStar d θ₀ t - θStar‖ :=
  norm_ntUpdate_quadCost_fedLS_le H hH (shedLSEEPCount d t)
    (shedLSTrajectory H hH θStar fStar d θ₀ t) θStar fStar

/-- Multi-step product contraction bound along `shedLSTrajectory`. -/
theorem norm_shedLSTrajectory_sub_le {M n : ℕ} [NeZero M] [NeZero n]
    (H : Fin M → Matrix (Fin n) (Fin n) ℝ) (hH : ∀ i, (H i).PosDef)
    (θStar : EuclideanSpace ℝ (Fin n)) (fStar : ℝ)
    (d : ℕ → Fin M → ℕ) (θ₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    ‖shedLSTrajectory H hH θStar fStar d θ₀ t - θStar‖ ≤
      (∏ k ∈ Finset.range t, fedLSContraction H hH (shedLSEEPCount d k)) * ‖θ₀ - θStar‖ := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.prod_range_succ, mul_comm _ (fedLSContraction H hH (shedLSEEPCount d t)),
      mul_assoc]
    have hc := (fedLSContraction_nonneg_and_lt_one H hH (shedLSEEPCount d t)).1
    exact (norm_shedLSTrajectory_sub_succ_le H hH θStar fStar d θ₀ t).trans
      (mul_le_mul_of_nonneg_left ih hc)

/-- Monotonicity of SHED-LS contraction factors along `shedLSEEPCount`. -/
theorem shedLSContraction_antitone {M n : ℕ} [NeZero M] [NeZero n]
    (H : Fin M → Matrix (Fin n) (Fin n) ℝ) (hH : ∀ i, (H i).PosDef)
    (d : ℕ → Fin M → ℕ) {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) :
    fedLSContraction H hH (shedLSEEPCount d t₂) ≤ fedLSContraction H hH (shedLSEEPCount d t₁) :=
  fedLSContraction_antitone H hH (fun i ↦ shedLSEEPCount_mono d ht i)

/-- Finite-step exact convergence of `shedLSTrajectory` once every agent shares at least `n - 1`
eigenpairs. -/
theorem shedLSTrajectory_eq_of_ge {M n : ℕ} [NeZero M] [NeZero n]
    (H : Fin M → Matrix (Fin n) (Fin n) ℝ) (hH : ∀ i, (H i).PosDef)
    (θStar : EuclideanSpace ℝ (Fin n)) (fStar : ℝ)
    (d : ℕ → Fin M → ℕ) (θ₀ : EuclideanSpace ℝ (Fin n)) {t' : ℕ}
    (ht' : ∀ i : Fin M, n - 1 ≤ shedLSEEPCount d t' i) :
    fedLSContraction H hH (shedLSEEPCount d t') = 0 ∧
      ∀ t : ℕ, t' < t → shedLSTrajectory H hH θStar fStar d θ₀ t = θStar := by
  refine ⟨fedLSContraction_eq_zero_of_ge H hH ht', fun t ht ↦ ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, t = t' + 1 + k := ⟨t - t' - 1, by omega⟩
  induction k with
  | zero =>
    rw [add_zero, shedLSTrajectory_succ]
    exact ntUpdate_quadCost_fedLS_eq_of_ge H hH ht' _ _ _
  | succ k _ =>
    rw [← add_assoc, shedLSTrajectory_succ]
    exact ntUpdate_quadCost_fedLS_eq_of_ge H hH
      (fun i ↦ (ht' i).trans (shedLSEEPCount_mono d (by omega) i)) _ _ _

end FederatedLS

/-! ### Non-Diagonal M = 2, n = 2 Federated SHED-LS Witness -/

section FederatedWitness

/-- Second non-diagonal SPD `2 × 2` witness `[[2, 1], [1, 2]]` with eigenvalues `3` and `1`. -/
@[expose]
def witnessAltMat2D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]

/-- Definitional expansion of `witnessAltMat2D`. -/
theorem witnessAltMat2D_def : witnessAltMat2D = Matrix.of ![![2, 1], ![1, 2]] := rfl

/-- Entrywise evaluation of `witnessAltMat2D`. -/
@[simp, grind =]
theorem witnessAltMat2D_apply (i j : Fin 2) :
    witnessAltMat2D i j = (![![2, 1], ![1, 2]] : Fin 2 → Fin 2 → ℝ) i j := rfl

/-- `witnessAltMat2D` is positive definite. -/
theorem witnessAltMat2D_posDef : witnessAltMat2D.PosDef := by
  have hsym : witnessAltMat2D.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr <| by
    ext i j; fin_cases i <;> fin_cases j <;> simp [witnessAltMat2D_apply]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsym fun x hx ↦ ?_
  have hquad : star x ⬝ᵥ (witnessAltMat2D *ᵥ x) = (x 0 + x 1) ^ 2 + x 0 ^ 2 + x 1 ^ 2 := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, witnessAltMat2D_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Fin.isValue]
    ring
  rw [hquad]; by_contra! hle
  have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0), sq_nonneg (x 1)]
  have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0), sq_nonneg (x 1)]
  exact hx (funext fun i ↦ by fin_cases i <;> simp [hx0, hx1])

private lemma witnessAltMat2D_eigenvalues₀_pair :
    witnessAltMat2D_posDef.isHermitian.eigenvalues₀ ⟨0, by simp⟩ = 3 ∧
      witnessAltMat2D_posDef.isHermitian.eigenvalues₀ ⟨1, by simp⟩ = 1 := by
  let hW := witnessAltMat2D_posDef.isHermitian
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 2)))
  let k₀ : Fin (Fintype.card (Fin 2)) := ⟨0, by simp⟩
  let k₁ : Fin (Fintype.card (Fin 2)) := ⟨1, by simp⟩
  have huniv : (Finset.univ : Finset (Fin 2)) = {e k₀, e k₁} := by
    ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rw [← e.apply_symm_apply j]
    rcases e.symm j with ⟨v, hv⟩
    have hv2 : v < 2 := (Fintype.card_fin 2).symm ▸ hv
    obtain rfl | rfl : v = 0 ∨ v = 1 := by omega
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hne : e k₀ ≠ e k₁ := fun h ↦ by
    have h' := congrArg (fun x : Fin (Fintype.card (Fin 2)) ↦ (x : ℕ)) (e.injective h)
    simp [k₀, k₁] at h'
  have htr : hW.eigenvalues₀ k₀ + hW.eigenvalues₀ k₁ = 4 := by
    have ht := hW.trace_eq_sum_eigenvalues
    rw [huniv, Finset.sum_pair hne, Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq,
      Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq] at ht
    exact ht.symm.trans (by norm_num [Matrix.trace, Fin.sum_univ_two, witnessAltMat2D_apply])
  have hdet : hW.eigenvalues₀ k₀ * hW.eigenvalues₀ k₁ = 3 := by
    have hd := hW.det_eq_prod_eigenvalues
    rw [huniv, Finset.prod_pair hne, Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq,
      Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq] at hd
    exact hd.symm.trans (by norm_num [Matrix.det_fin_two, witnessAltMat2D_apply])
  have hanti := hW.eigenvalues₀_antitone (show k₀ ≤ k₁ by rw [Fin.le_def]; simp [k₀, k₁])
  rcases mul_eq_zero.mp
      (show (hW.eigenvalues₀ k₀ - 3) * (hW.eigenvalues₀ k₀ - 1) = 0 by nlinarith)
    with h3 | h1
  · exact ⟨sub_eq_zero.mp h3, by linarith [sub_eq_zero.mp h3]⟩
  · exfalso; linarith [sub_eq_zero.mp h1]

/-- Non-diagonal, non-commuting two-agent (`M = 2, n = 2`) federated SPD matrix pair. -/
@[expose]
def witnessFedPair : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![witnessMat2D, witnessAltMat2D]

/-- Definitional expansion of `witnessFedPair`. -/
theorem witnessFedPair_def : witnessFedPair = ![witnessMat2D, witnessAltMat2D] := rfl

/-- Both matrices in `witnessFedPair` are positive definite. -/
theorem witnessFedPair_posDef (i : Fin 2) : (witnessFedPair i).PosDef := by
  fin_cases i
  · exact witnessMat2D_posDef
  · exact witnessAltMat2D_posDef

/-- The two local Hessians in `witnessFedPair` do not commute. -/
theorem witnessFedPair_noncomm :
    witnessFedPair 0 * witnessFedPair 1 ≠ witnessFedPair 1 * witnessFedPair 0 := by
  intro h; have h01 := congrFun (congrFun h 0) 1
  norm_num [witnessFedPair_def, witnessMat2D_apply, witnessAltMat2D_apply, Matrix.mul_apply,
    Fin.sum_univ_two] at h01

/-- Explicit SHED-LS contraction rates for `witnessFedPair`: `7 / 11`, `5 / 9`, and `0`. -/
theorem witnessFedPair_contractions :
    fedLSContraction witnessFedPair witnessFedPair_posDef ![0, 0] = 7 / 11 ∧
      fedLSContraction witnessFedPair witnessFedPair_posDef ![0, 1] = 5 / 9 ∧
      fedLSContraction witnessFedPair witnessFedPair_posDef ![1, 1] = 0 := by
  have hmin0 : lsMinEig (witnessFedPair 0) (witnessFedPair_posDef 0) = 1 :=
    witnessMat2D_eigenvalues₀_one
  have hmin1 : lsMinEig (witnessFedPair 1) (witnessFedPair_posDef 1) = 1 :=
    witnessAltMat2D_eigenvalues₀_pair.2
  have hrho0 : lsRhoStar (witnessFedPair 0) (witnessFedPair_posDef 0) 0 = 7 / 2 := by
    rw [lsRhoStar_def, lsTailEig_def, lsMinEig_def]; simp only [Nat.min_eq_left (Nat.zero_le _)]
    have h0 : (witnessFedPair_posDef 0).isHermitian.eigenvalues₀ ⟨0, by simp⟩ = 6 :=
      witnessMat2D_eigenvalues₀_zero
    have h1 : (witnessFedPair_posDef 0).isHermitian.eigenvalues₀ ⟨1, by simp⟩ = 1 :=
      witnessMat2D_eigenvalues₀_one
    rw [h0, h1]; norm_num
  have hrho1 : lsRhoStar (witnessFedPair 1) (witnessFedPair_posDef 1) 0 = 2 := by
    rw [lsRhoStar_def, lsTailEig_def, lsMinEig_def]; simp only [Nat.min_eq_left (Nat.zero_le _)]
    have h0 : (witnessFedPair_posDef 1).isHermitian.eigenvalues₀ ⟨0, by simp⟩ = 3 :=
      witnessAltMat2D_eigenvalues₀_pair.1
    have h1 : (witnessFedPair_posDef 1).isHermitian.eigenvalues₀ ⟨1, by simp⟩ = 1 :=
      witnessAltMat2D_eigenvalues₀_pair.2
    rw [h0, h1]; norm_num
  have hrho1' : lsRhoStar (witnessFedPair 1) (witnessFedPair_posDef 1) 1 = 1 :=
    (lsRhoStar_of_le (witnessFedPair 1) (witnessFedPair_posDef 1) le_rfl).trans hmin1
  refine ⟨?_, ?_, fedLSContraction_eq_zero_of_ge _ _ (fun i ↦ by fin_cases i <;> simp)⟩
  · simp only [fedLSContraction_def, fedLSMinEigBar_def, fedLSRhoBar_def, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hmin0, hmin1, hrho0,
      hrho1]
    norm_num
  · simp only [fedLSContraction_def, fedLSMinEigBar_def, fedLSRhoBar_def, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hmin0, hmin1, hrho0,
      hrho1']
    norm_num

/-- Intended-domain finite-step `shedLSTrajectory` convergence on `witnessFedPair`. -/
theorem witnessFedPair_shedLSTrajectory_exact
    (θStar θ₀ : EuclideanSpace ℝ (Fin 2)) (fStar : ℝ) :
    let d : ℕ → Fin 2 → ℕ := fun t ↦ if t = 0 then ![0, 0] else if t = 1 then ![0, 1] else ![1, 0]
    ‖shedLSTrajectory witnessFedPair witnessFedPair_posDef θStar fStar d θ₀ 1 - θStar‖ ≤
        (7 / 11 : ℝ) * ‖θ₀ - θStar‖ ∧
      ‖shedLSTrajectory witnessFedPair witnessFedPair_posDef θStar fStar d θ₀ 2 - θStar‖ ≤
        (35 / 99 : ℝ) * ‖θ₀ - θStar‖ ∧
      shedLSTrajectory witnessFedPair witnessFedPair_posDef θStar fStar d θ₀ 3 = θStar := by
  intro d
  have hd0 : shedLSEEPCount d 0 = ![0, 0] := by ext i; fin_cases i <;> simp [d]
  have hd1 : shedLSEEPCount d 1 = ![0, 1] := by
    ext i; fin_cases i <;> simp [shedLSEEPCount_succ, hd0, d]
  have hd2 : shedLSEEPCount d 2 = ![1, 1] := by
    ext i; fin_cases i <;> simp [shedLSEEPCount_succ, d]
  have hstep1 :
      ‖shedLSTrajectory witnessFedPair witnessFedPair_posDef θStar fStar d θ₀ 1 - θStar‖ ≤
        (7 / 11 : ℝ) * ‖θ₀ - θStar‖ := by
    have h :=
      norm_shedLSTrajectory_sub_succ_le witnessFedPair witnessFedPair_posDef θStar fStar d θ₀ 0
    rwa [hd0, witnessFedPair_contractions.1, shedLSTrajectory_zero] at h
  have hstep2 :
      ‖shedLSTrajectory witnessFedPair witnessFedPair_posDef θStar fStar d θ₀ 2 - θStar‖ ≤
        (35 / 99 : ℝ) * ‖θ₀ - θStar‖ := by
    have h :=
      norm_shedLSTrajectory_sub_succ_le witnessFedPair witnessFedPair_posDef θStar fStar d θ₀ 1
    rw [hd1, witnessFedPair_contractions.2.1] at h
    calc ‖shedLSTrajectory witnessFedPair witnessFedPair_posDef θStar fStar d θ₀ 2 - θStar‖
        ≤ (5 / 9 : ℝ) *
            ‖shedLSTrajectory witnessFedPair witnessFedPair_posDef θStar fStar d θ₀ 1 -
              θStar‖ := h
      _ ≤ (5 / 9 : ℝ) * ((7 / 11 : ℝ) * ‖θ₀ - θStar‖) :=
          mul_le_mul_of_nonneg_left hstep1 (by norm_num)
      _ = (35 / 99 : ℝ) * ‖θ₀ - θStar‖ := by ring
  exact ⟨hstep1, hstep2,
    (shedLSTrajectory_eq_of_ge witnessFedPair witnessFedPair_posDef θStar fStar d θ₀ (t' := 2)
      (fun i ↦ by rw [hd2]; fin_cases i <;> simp)).2 3 (by decide)⟩

end FederatedWitness

end Papers.arxiv_2202_05800

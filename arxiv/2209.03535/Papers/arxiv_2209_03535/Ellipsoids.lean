module

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Taewan Kim, Purnanand Elango, and Behcet Acikmese, "Joint Synthesis of Trajectory and Controlled
Invariant Funnel for Discrete-time Systems with Locally Lipschitz Nonlinearities",
arXiv:2209.03535v3, https://arxiv.org/abs/2209.03535v3.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import Papers.arxiv_2209_03535.Defs

import PaperLib.Optimization.Conic.EllipsoidContainment
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Ellipsoidal Calculus, Funnel Invariance, and Local Lipschitz Bounds (`arXiv:2209.03535`)

Foundational geometric, Schur-complement, closed-loop invariance, and local Lipschitz results on
canonical `EuclideanSpace ℝ (Fin d)` and `Matrix (Fin d) (Fin d) ℝ` carriers for Taewan Kim,
Purnanand Elango, and Behcet Acikmese, *Joint Synthesis of Trajectory and Controlled Invariant
Funnel for Discrete-time Systems with Locally Lipschitz Nonlinearities* (`arXiv:2209.03535`).

## Source correspondence

Anchored to `wileyNJD-AMA.tex` (`arXiv:2209.03535v3`; compatible with `root.tex` `v1/v2`):
- Section 2 (`\eqref{eq:nonlinear}`–`\eqref{eq:boundary_details}`, Definition 1): ellipsoid scaling,
  Loewner monotonicity, Schur-complement propagation, radius bounds, and closed-loop safety.
- Section 3.1 (`\eqref{eq:lin_dynamics}`–`\eqref{eq:traj_update}`): halfspace support-function
  equivalences and `IsTrajUpdateFeasible.shiftedEllipsoid_subset_polytope`.
- Section 3.2.1 & 3.2.3 (`\eqref{eq:converted_model}`–`\eqref{eq:funnelopt_initial}`): Lure
  difference step, compact uncertainty sets, `locallyLipschitz_of_isConvertedModel`, and
  `schur_inputBound_iff`.
-/

public section

noncomputable section

namespace Papers.arxiv_2209_03535

open Set Metric
open scoped Matrix MatrixOrder InnerProductSpace Pointwise

/-! ### 1. Ellipsoidal Calculus, Schur Complements, and Halfspace Containment -/

section Ellipsoids

variable {n m : ℕ}

private lemma dotProduct_mul_mulVec {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ)
    (S : Matrix (Fin p) (Fin p) ℝ) (v : Fin q → ℝ) :
    (M *ᵥ v) ⬝ᵥ S *ᵥ (M *ᵥ v) = v ⬝ᵥ (Mᵀ * S * M) *ᵥ v := by
  calc (M *ᵥ v) ⬝ᵥ S *ᵥ (M *ᵥ v)
      = (v ᵥ* Mᵀ) ⬝ᵥ (S * M) *ᵥ v := by rw [Matrix.vecMul_transpose, Matrix.mulVec_mulVec]
    _ = v ⬝ᵥ Mᵀ *ᵥ (S * M) *ᵥ v := by rw [← Matrix.dotProduct_mulVec]
    _ = v ⬝ᵥ (Mᵀ * S * M) *ᵥ v := by simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- For positive `β`, scaling the shape matrix `Q` by `β` yields `scaledEllipsoid Q β`:
$\mathcal{E}_{\beta Q} = \{\eta \mid \eta^\top Q^{-1} \eta \le \beta\}$. -/
theorem stateEllipsoid_smul_eq_scaledEllipsoid {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef)
    {β : ℝ} (hβ : 0 < β) :
    stateEllipsoid (β • Q) = scaledEllipsoid Q β := by
  have hQinv : (β • Q)⁻¹ = β⁻¹ • Q⁻¹ := by
    let _ : Invertible β := invertibleOfNonzero hβ.ne'
    have hdet : IsUnit Q.det := isUnit_iff_ne_zero.mpr hQ.det_pos.ne'
    rw [Matrix.inv_smul Q β hdet, invOf_eq_inv]
  ext η
  rw [mem_stateEllipsoid_iff_dotProduct, mem_scaledEllipsoid_iff_dotProduct, hQinv,
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, inv_mul_le_iff₀ hβ, mul_one]

/-- Monotonicity of `scaledEllipsoid` in the support value `β`. -/
theorem scaledEllipsoid_mono {Q : Matrix (Fin n) (Fin n) ℝ} {β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂) :
    scaledEllipsoid Q β₁ ⊆ scaledEllipsoid Q β₂ := by
  intro η hη
  rw [mem_scaledEllipsoid_iff] at hη ⊢
  exact hη.trans hβ

/-- Loewner monotonicity of shifted ellipsoids (boundary inclusions `Q_0 ≥ Q_i`, `Q_N ≤ Q_f`). -/
theorem boundaryEllipsoid_subset_of_loewner (c : EuclideanSpace ℝ (Fin n))
    {Q₁ Q₂ : Matrix (Fin n) (Fin n) ℝ} (hQ₁ : Q₁.PosDef) (hle : Q₁ ≤ Q₂) :
    shiftedEllipsoid c Q₁ ⊆ shiftedEllipsoid c Q₂ := by
  rw [shiftedEllipsoid_eq_quadraticEllipsoid, shiftedEllipsoid_eq_quadraticEllipsoid]
  exact Matrix.quadraticEllipsoid_mono c hQ₁ hle

/-- **Schur-complement propagation of state ellipsoids under linear feedback**:
if `Q.PosDef`, `(K * Q * Kᵀ).PosDef`, and `η ∈ stateEllipsoid Q`, then
`K.toEuclideanLin η ∈ inputEllipsoid K Q` (i.e., `ξ = K η ∈ E_{K Q Kᵀ}`). -/
theorem mem_inputEllipsoid_of_mem_stateEllipsoid {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef)
    {K : Matrix (Fin m) (Fin n) ℝ} (hKQK : (K * Q * Kᵀ).PosDef)
    {η : EuclideanSpace ℝ (Fin n)} (hη : η ∈ stateEllipsoid Q) :
    K.toEuclideanLin η ∈ inputEllipsoid K Q := by
  rw [mem_stateEllipsoid_iff_dotProduct] at hη
  rw [mem_inputEllipsoid_iff, Matrix.inner_toEuclideanLin_eq_dotProduct]
  have hQsymm : Qᵀ = Q := hQ.isHermitian
  have hblk : Matrix.fromBlocks (-Q) (Q * Kᵀ) (Q * Kᵀ)ᵀ (-(K * Q * Kᵀ)) ≤ 0 := by
    rw [Matrix.fromBlocks_le_zero_iff_of_posDef₁₁ hQ (Q * Kᵀ) (-(K * Q * Kᵀ))]
    have hmul : (Q * Kᵀ)ᵀ * Q⁻¹ * (Q * Kᵀ) = K * Q * Kᵀ := by
      let _ : Invertible Q := hQ.isUnit.invertible
      calc (Q * Kᵀ)ᵀ * Q⁻¹ * (Q * Kᵀ)
          = K * Qᵀ * (Q⁻¹ * Q) * Kᵀ := by simp [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = K * Q * Kᵀ := by rw [hQsymm, Matrix.inv_mul_of_invertible, Matrix.mul_one]
    rw [hmul, neg_add_cancel]
  rw [Matrix.fromBlocks_le_zero_iff_of_posDef₂₂ (-Q) (Q * Kᵀ) hKQK] at hblk
  have hle : Q * Kᵀ * (K * Q * Kᵀ)⁻¹ * (Q * Kᵀ)ᵀ ≤ Q := by
    have hsub : -Q + Q * Kᵀ * (K * Q * Kᵀ)⁻¹ * (Q * Kᵀ)ᵀ ≤ 0 := hblk
    rw [Matrix.le_iff] at hsub ⊢
    convert hsub using 1
    abel
  have hcong : Q⁻¹ᵀ * (Q * Kᵀ * (K * Q * Kᵀ)⁻¹ * (Q * Kᵀ)ᵀ - Q) * Q⁻¹ ≤ 0 := by
    have hsub0 : Q * Kᵀ * (K * Q * Kᵀ)⁻¹ * (Q * Kᵀ)ᵀ - Q ≤ 0 := by
      rw [Matrix.le_iff, zero_sub, neg_sub]
      exact Matrix.le_iff.mp hle
    exact Matrix.transpose_mul_mul_le_zero_of_le_zero hsub0 Q⁻¹
  have hsimp :
      Q⁻¹ᵀ * (Q * Kᵀ * (K * Q * Kᵀ)⁻¹ * (Q * Kᵀ)ᵀ - Q) * Q⁻¹ =
        Kᵀ * (K * Q * Kᵀ)⁻¹ * K - Q⁻¹ := by
    let _ : Invertible Q := hQ.isUnit.invertible
    have hQinv_symm : (Q⁻¹)ᵀ = Q⁻¹ := hQ.inv.isHermitian
    rw [hQinv_symm, Matrix.mul_sub, Matrix.sub_mul]
    congr 1
    · calc Q⁻¹ * (Q * Kᵀ * (K * Q * Kᵀ)⁻¹ * (Q * Kᵀ)ᵀ) * Q⁻¹
          = (Q⁻¹ * Q) * Kᵀ * (K * Q * Kᵀ)⁻¹ * (K * (Qᵀ * Q⁻¹)) := by
              simp [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = Kᵀ * (K * Q * Kᵀ)⁻¹ * K := by
              rw [hQsymm, Matrix.inv_mul_of_invertible, Matrix.mul_inv_of_invertible,
                Matrix.one_mul, Matrix.mul_one]
    · rw [Matrix.inv_mul_of_invertible, Matrix.one_mul]
  rw [hsimp] at hcong
  have hquad := Matrix.dotProduct_mulVec_nonpos_of_le_zero hcong η.ofLp
  rw [Matrix.sub_mulVec, dotProduct_sub] at hquad
  have hvec :
      (K.toEuclideanLin η).ofLp ⬝ᵥ (K * Q * Kᵀ)⁻¹ *ᵥ (K.toEuclideanLin η).ofLp =
        η.ofLp ⬝ᵥ (Kᵀ * (K * Q * Kᵀ)⁻¹ * K) *ᵥ η.ofLp :=
    dotProduct_mul_mulVec K (K * Q * Kᵀ)⁻¹ η.ofLp
  linarith

/-- When `Q.PosDef` and `(K * Q * Kᵀ).PosDef`, the input ellipsoid `inputEllipsoid K Q` equals
the exact linear image `K.toEuclideanLin '' stateEllipsoid Q`. -/
theorem inputEllipsoid_eq_image_stateEllipsoid {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef)
    {K : Matrix (Fin m) (Fin n) ℝ} (hKQK : (K * Q * Kᵀ).PosDef) :
    inputEllipsoid K Q = K.toEuclideanLin '' stateEllipsoid Q := by
  ext ξ
  constructor
  · intro hξ
    rw [mem_inputEllipsoid_iff, Matrix.inner_toEuclideanLin_eq_dotProduct] at hξ
    let _ : Invertible (K * Q * Kᵀ) := hKQK.isUnit.invertible
    let _ : Invertible Q := hQ.isUnit.invertible
    let M := Q * Kᵀ * (K * Q * Kᵀ)⁻¹
    let η : EuclideanSpace ℝ (Fin n) := M.toEuclideanLin ξ
    refine ⟨η, ?_, ?_⟩
    · rw [mem_stateEllipsoid_iff_dotProduct]
      have hmul : Mᵀ * Q⁻¹ * M = (K * Q * Kᵀ)⁻¹ := by
        have hKQKinv_symm : ((K * Q * Kᵀ)⁻¹)ᵀ = (K * Q * Kᵀ)⁻¹ := hKQK.inv.isHermitian
        have hQsymm : Qᵀ = Q := hQ.isHermitian
        calc Mᵀ * Q⁻¹ * M
            = ((K * Q * Kᵀ)⁻¹)ᵀ * (K * Qᵀ) * (Q⁻¹ * Q) * Kᵀ * (K * Q * Kᵀ)⁻¹ := by
                simp only [M, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
          _ = (K * Q * Kᵀ)⁻¹ * ((K * Q * Kᵀ) * (K * Q * Kᵀ)⁻¹) := by
                rw [hKQKinv_symm, hQsymm, Matrix.inv_mul_of_invertible]
                simp only [Matrix.mul_one, Matrix.mul_assoc]
          _ = (K * Q * Kᵀ)⁻¹ := by
                rw [Matrix.mul_inv_of_invertible (K * Q * Kᵀ), Matrix.mul_one]
      have hη : η.ofLp ⬝ᵥ Q⁻¹ *ᵥ η.ofLp = ξ.ofLp ⬝ᵥ (K * Q * Kᵀ)⁻¹ *ᵥ ξ.ofLp := by
        change (M *ᵥ ξ.ofLp) ⬝ᵥ Q⁻¹ *ᵥ (M *ᵥ ξ.ofLp) = _
        rw [dotProduct_mul_mulVec M Q⁻¹ ξ.ofLp, hmul]
      rwa [hη]
    · rw [← Matrix.mul_toEuclideanLin_apply]
      have hK : K * M = 1 := by
        calc K * M = (K * Q * Kᵀ) * (K * Q * Kᵀ)⁻¹ := by simp only [M, Matrix.mul_assoc]
          _ = 1 := Matrix.mul_inv_of_invertible (K * Q * Kᵀ)
      rw [hK, Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]
  · rintro ⟨η, hη, rfl⟩
    exact mem_inputEllipsoid_of_mem_stateEllipsoid hQ hKQK hη

/-- Diameter / radius bound for state ellipsoids (`eq:main_minimizeQ`): if `Q.PosDef`,
`Q ≤ ν • 1`, `0 ≤ ν`, and `η ∈ stateEllipsoid Q`, then `‖η‖ ^ 2 ≤ ν`. -/
theorem norm_sq_le_of_mem_stateEllipsoid {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef)
    {ν : ℝ} (hν : 0 ≤ ν) (hle : Q ≤ ν • (1 : Matrix (Fin n) (Fin n) ℝ))
    {η : EuclideanSpace ℝ (Fin n)} (hη : η ∈ stateEllipsoid Q) :
    ‖η‖ ^ 2 ≤ ν := by
  by_cases h0 : η = 0
  · subst h0; simpa using hν
  · have hQpos : 0 < ⟪η, Q.toEuclideanLin η⟫_ℝ := by
      rw [Matrix.inner_toEuclideanLin_eq_dotProduct]
      simpa only [star_trivial] using
        hQ.dotProduct_mulVec_pos (fun h ↦ h0 (PiLp.ext (congrFun h)))
    have hnorm : η.ofLp ⬝ᵥ η.ofLp = ‖η‖ ^ 2 := (euclidean_norm_sq_eq_dotProduct η).symm
    have hle_quad : ⟪η, Q.toEuclideanLin η⟫_ℝ ≤ ν * ‖η‖ ^ 2 := by
      have hsub : 0 ≤ η.ofLp ⬝ᵥ (ν • (1 : Matrix (Fin n) (Fin n) ℝ) - Q) *ᵥ η.ofLp := by
        simpa only [star_trivial] using (Matrix.le_iff.mp hle).dotProduct_mulVec_nonneg η.ofLp
      rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_smul, smul_eq_mul, ← Matrix.inner_toEuclideanLin_eq_dotProduct, hnorm] at hsub
      linarith
    have hnorm_pos : 0 < ‖η‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h0)
    have hν_pos : 0 < ν := by nlinarith
    have hinv_le : (ν • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ ≤ Q⁻¹ := hQ.inv_le_inv hle
    have hinv_eq : (ν • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ = ν⁻¹ • 1 := by
      let _ : Invertible ν := invertibleOfNonzero hν_pos.ne'
      rw [Matrix.inv_smul _ ν (by simp), inv_one, invOf_eq_inv]
    rw [hinv_eq] at hinv_le
    have hdiff_inv : 0 ≤ η.ofLp ⬝ᵥ (Q⁻¹ - ν⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ η.ofLp := by
      simpa only [star_trivial] using (Matrix.le_iff.mp hinv_le).dotProduct_mulVec_nonneg η.ofLp
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul, hnorm] at hdiff_inv
    have hη_le := mem_stateEllipsoid_iff_dotProduct.mp hη
    have hmul_le : ν⁻¹ * ‖η‖ ^ 2 ≤ 1 := by linarith
    exact (inv_mul_le_iff₀ hν_pos).mp hmul_le |>.trans_eq (mul_one ν)

/-- **Schur-complement equivalence for the input-ellipsoid SDP constraint** (`eq:funnelopt_minK` vs
`eq:main_minimizeK`): for positive definite `Q : Matrix (Fin n) (Fin n) ℝ`, `K`, and `μ : ℝ`, the
block LMI `fromBlocks (μ • 1) (K * Q) (K * Q)ᵀ Q ≥ 0` holds iff `K * Q * Kᵀ ≤ μ • 1`. -/
theorem schur_inputBound_iff {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef)
    (K : Matrix (Fin m) (Fin n) ℝ) (μ : ℝ) :
    (Matrix.fromBlocks (μ • (1 : Matrix (Fin m) (Fin m) ℝ)) (K * Q) (K * Q)ᵀ Q).PosSemidef ↔
      K * Q * Kᵀ ≤ μ • (1 : Matrix (Fin m) (Fin m) ℝ) := by
  let _ : Invertible Q := hQ.isUnit.invertible
  have hQsymm : Qᵀ = Q := hQ.isHermitian
  have hT : (K * Q)ᵀ = (K * Q)ᴴ := (Matrix.conjTranspose_eq_transpose_of_trivial _).symm
  rw [hT, hQ.fromBlocks₂₂ (μ • (1 : Matrix (Fin m) (Fin m) ℝ)) (K * Q), Matrix.le_iff]
  have hmul : K * Q * Q⁻¹ * (K * Q)ᴴ = K * Q * Kᵀ := by
    calc K * Q * Q⁻¹ * (K * Q)ᴴ
        = K * (Q * Q⁻¹) * (Qᵀ * Kᵀ) := by
            rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul]
            simp [Matrix.mul_assoc]
      _ = K * Q * Kᵀ := by
            rw [Matrix.mul_inv_of_invertible, hQsymm, Matrix.mul_one, Matrix.mul_assoc]
  rw [hmul]

/-- **Ellipsoid-in-halfspace support function characterization** (`eq:lin_feasibility`):
for a positive definite matrix `Q`, center `c`, normal `a`, and threshold `b`, the shifted
ellipsoid `{c} ⊕ E_Q` is contained in the halfspace `{x | ⟪a, x⟫_ℝ ≤ b}` if and only if
`√⟪a, Q.toEuclideanLin a⟫_ℝ + ⟪a, c⟫_ℝ ≤ b`. -/
theorem ellipsoid_subset_halfspace_iff {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef)
    (c a : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    shiftedEllipsoid c Q ⊆ {x | ⟪a, x⟫_ℝ ≤ b} ↔
      Real.sqrt ⟪a, Q.toEuclideanLin a⟫_ℝ + ⟪a, c⟫_ℝ ≤ b := by
  rw [shiftedEllipsoid_eq_quadraticEllipsoid]
  have hquad := Matrix.quadraticEllipsoid_centered_subset_halfspace_iff c hQ a.ofLp b
  have ha : WithLp.toLp 2 a.ofLp = a := rfl
  have hac : a.ofLp ⬝ᵥ c.ofLp = ⟪a, c⟫_ℝ := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [ha, ← Matrix.inner_toEuclideanLin_eq_dotProduct, hac, add_comm] at hquad
  exact hquad

/-- Symmetric square-root form of `ellipsoid_subset_halfspace_iff`: for any matrix `R` satisfying
`Rᵀ * R = Q`, `{c} ⊕ E_Q ⊆ {x | ⟪a, x⟫_ℝ ≤ b}` if and only if
`‖R.toEuclideanLin a‖ + ⟪a, c⟫_ℝ ≤ b`. -/
theorem ellipsoid_subset_halfspace_iff_factor {Q R : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef)
    (hR : Rᵀ * R = Q) (c a : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    shiftedEllipsoid c Q ⊆ {x | ⟪a, x⟫_ℝ ≤ b} ↔
      ‖R.toEuclideanLin a‖ + ⟪a, c⟫_ℝ ≤ b := by
  rw [ellipsoid_subset_halfspace_iff hQ, ← hR, Matrix.inner_transpose_mul_self_toEuclideanLin,
    Real.sqrt_sq (norm_nonneg _)]

/-- **Singular-safe input-ellipsoid halfspace support characterization** (`eq:lin_feasibility`):
for any positive definite `Q` and arbitrary feedback matrix `K : Matrix (Fin m) (Fin n) ℝ`, the
shifted linear-image ellipsoid `{c} + K '' E_Q` lies in `{u | ⟪a, u⟫_ℝ ≤ b}` if and only if
`√⟪a, (K * Q * Kᵀ).toEuclideanLin a⟫_ℝ + ⟪a, c⟫_ℝ ≤ b`. -/
theorem image_stateEllipsoid_subset_halfspace_iff {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef)
    (K : Matrix (Fin m) (Fin n) ℝ) (c a : EuclideanSpace ℝ (Fin m)) (b : ℝ) :
    ({c} + K.toEuclideanLin '' stateEllipsoid Q) ⊆ {u | ⟪a, u⟫_ℝ ≤ b} ↔
      Real.sqrt ⟪a, (K * Q * Kᵀ).toEuclideanLin a⟫_ℝ + ⟪a, c⟫_ℝ ≤ b := by
  have hsub_iff :
      ({c} + K.toEuclideanLin '' stateEllipsoid Q) ⊆ {u | ⟪a, u⟫_ℝ ≤ b} ↔
        shiftedEllipsoid 0 Q ⊆ {η | ⟪Kᵀ.toEuclideanLin a, η⟫_ℝ ≤ b - ⟪a, c⟫_ℝ} := by
    constructor
    · intro h η hη
      have hη' : η ∈ stateEllipsoid Q := by
        simpa [mem_shiftedEllipsoid_iff, mem_stateEllipsoid_iff] using hη
      have hle : ⟪a, c + K.toEuclideanLin η⟫_ℝ ≤ b :=
        h (Set.add_mem_add (Set.mem_singleton c) ⟨η, hη', rfl⟩)
      rw [inner_add_right, Matrix.inner_toEuclideanLin_eq_inner_transpose] at hle
      change ⟪Kᵀ.toEuclideanLin a, η⟫_ℝ ≤ b - ⟪a, c⟫_ℝ
      linarith
    · rintro h u ⟨c', hc', ξ, ⟨η, hη, rfl⟩, rfl⟩
      rw [Set.mem_singleton_iff] at hc'
      have hle : ⟪Kᵀ.toEuclideanLin a, η⟫_ℝ ≤ b - ⟪a, c⟫_ℝ :=
        h (by simpa [mem_shiftedEllipsoid_iff, mem_stateEllipsoid_iff] using hη)
      rw [← Matrix.inner_toEuclideanLin_eq_inner_transpose] at hle
      change ⟪a, c' + K.toEuclideanLin η⟫_ℝ ≤ b
      rw [hc', inner_add_right]
      linarith
  have hquad :
      ⟪Kᵀ.toEuclideanLin a, Q.toEuclideanLin (Kᵀ.toEuclideanLin a)⟫_ℝ =
        ⟪a, (K * Q * Kᵀ).toEuclideanLin a⟫_ℝ := by
    calc ⟪Kᵀ.toEuclideanLin a, Q.toEuclideanLin (Kᵀ.toEuclideanLin a)⟫_ℝ
        = ⟪a, K.toEuclideanLin (Q.toEuclideanLin (Kᵀ.toEuclideanLin a))⟫_ℝ :=
            (Matrix.inner_toEuclideanLin_eq_inner_transpose K a _).symm
      _ = ⟪a, (K * Q * Kᵀ).toEuclideanLin a⟫_ℝ := by
            simp only [← Matrix.mul_toEuclideanLin_apply, Matrix.mul_assoc]
  rw [hsub_iff, ellipsoid_subset_halfspace_iff hQ, inner_zero_right, add_zero, hquad,
    le_sub_iff_add_le]

end Ellipsoids

/-! ### 2. Closed-Loop Difference Dynamics, Invariance, and Safety -/

section QuadraticCIF

variable {nx nu nw : ℕ}

private lemma mem_shiftedEllipsoid_sub {d : ℕ} {x c : EuclideanSpace ℝ (Fin d)}
    {Q : Matrix (Fin d) (Fin d) ℝ} :
    x ∈ shiftedEllipsoid c Q ↔ x - c ∈ stateEllipsoid Q := by
  rw [mem_shiftedEllipsoid_iff, mem_stateEllipsoid_iff]

/-- Difference dynamics identity (`eq:closed_loop_general`): for a nominal trajectory `(xBar, uBar)`
and closed-loop trajectory `(x, u)`, the difference state `η k = x k - xBar k` satisfies
`η (k + 1) = f k (x k) (u k) (w k) - f k (xBar k) (uBar k) 0`. -/
theorem closedLoop_diff_dynamics {N : ℕ}
    {f : Fin N → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) →
      EuclideanSpace ℝ (Fin nw) → EuclideanSpace ℝ (Fin nx)}
    {xBar : Fin (N + 1) → EuclideanSpace ℝ (Fin nx)}
    {uBar : Fin N → EuclideanSpace ℝ (Fin nu)}
    {K : Fin N → Matrix (Fin nu) (Fin nx) ℝ}
    {w : Fin N → EuclideanSpace ℝ (Fin nw)}
    {x : Fin (N + 1) → EuclideanSpace ℝ (Fin nx)}
    {u : Fin N → EuclideanSpace ℝ (Fin nu)}
    (hnom : IsNominalTrajectory N f xBar uBar)
    (hcl : IsClosedLoopTrajectory N f xBar uBar K w x u) (k : Fin N) :
    x k.succ - xBar k.succ = f k (x k.castSucc) (u k) (w k) - f k (xBar k.castSucc) (uBar k) 0 := by
  rw [isClosedLoopTrajectory_def] at hcl
  rw [isNominalTrajectory_def] at hnom
  rw [hcl.2.2 k, hnom k]

/-- **State invariance implies full state-and-input quadratic CIF invariance**: if `(Q k).PosDef`
and `(K k * Q k.castSucc * (K k)ᵀ).PosDef` for all `k`, and state invariance holds for every
closed-loop trajectory, then input-ellipsoid invariance follows automatically from the Schur
complement (`mem_inputEllipsoid_of_mem_stateEllipsoid`). -/
theorem isQuadraticCIFInvariant_of_state_invariant {N : ℕ}
    {f : Fin N → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) →
      EuclideanSpace ℝ (Fin nw) → EuclideanSpace ℝ (Fin nx)}
    {xBar : Fin (N + 1) → EuclideanSpace ℝ (Fin nx)}
    {uBar : Fin N → EuclideanSpace ℝ (Fin nu)}
    {Q : Fin (N + 1) → Matrix (Fin nx) (Fin nx) ℝ}
    {K : Fin N → Matrix (Fin nu) (Fin nx) ℝ}
    (hQ : ∀ k : Fin (N + 1), (Q k).PosDef)
    (hKQK : ∀ k : Fin N, (K k * Q k.castSucc * (K k)ᵀ).PosDef)
    (hstate : ∀ (w : Fin N → EuclideanSpace ℝ (Fin nw))
      (x : Fin (N + 1) → EuclideanSpace ℝ (Fin nx))
      (u : Fin N → EuclideanSpace ℝ (Fin nu)),
      IsClosedLoopTrajectory N f xBar uBar K w x u →
      x 0 - xBar 0 ∈ stateEllipsoid (Q 0) →
      ∀ k : Fin (N + 1), x k - xBar k ∈ stateEllipsoid (Q k)) :
    IsQuadraticCIFInvariant N f xBar uBar Q K := by
  rw [isQuadraticCIFInvariant_def]
  intro w x u hcl hx0
  have hs := hstate w x u hcl hx0
  refine ⟨hs, fun k ↦ ?_⟩
  rw [isClosedLoopTrajectory_def] at hcl
  have hu : u k - uBar k = (K k).toEuclideanLin (x k.castSucc - xBar k.castSucc) := by
    rw [hcl.2.1 k, add_sub_cancel_left]
  rw [hu]
  exact mem_inputEllipsoid_of_mem_stateEllipsoid (hQ k.castSucc) (hKQK k) (hs k.castSucc)

/-- **End-to-end closed-loop safety and terminal-set guarantee** (Section 2, eqs.
`\eqref{eq:funnel_invariant}`–`\eqref{eq:boundary_details}`): if `(Q, K)` is a quadratic CIF
around `(xBar, uBar)` satisfying `X₀ ⊆ {xBar 0} ⊕ E_{Q 0}` and `{xBar N} ⊕ E_{Q N} ⊆ X_N`,
then every closed-loop trajectory `(x, u)` propagated from `x 0 ∈ X₀` under `‖w k‖ ≤ 1` remains
in `X` at all nodes, applies feasible controls `u k ∈ U`, and terminates in `X_N`. -/
theorem closedLoop_feasible_and_terminal_of_isQuadraticCIF {N : ℕ}
    {f : Fin N → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) →
      EuclideanSpace ℝ (Fin nw) → EuclideanSpace ℝ (Fin nx)}
    {xBar : Fin (N + 1) → EuclideanSpace ℝ (Fin nx)}
    {uBar : Fin N → EuclideanSpace ℝ (Fin nu)}
    {Q : Fin (N + 1) → Matrix (Fin nx) (Fin nx) ℝ}
    {K : Fin N → Matrix (Fin nu) (Fin nx) ℝ}
    {X X₀ XN : Set (EuclideanSpace ℝ (Fin nx))}
    {U : Set (EuclideanSpace ℝ (Fin nu))}
    (hcif : IsQuadraticCIF N f xBar uBar Q K X U)
    (hinit : X₀ ⊆ shiftedEllipsoid (xBar 0) (Q 0))
    (hfinal : shiftedEllipsoid (xBar (Fin.last N)) (Q (Fin.last N)) ⊆ XN)
    {w : Fin N → EuclideanSpace ℝ (Fin nw)}
    {x : Fin (N + 1) → EuclideanSpace ℝ (Fin nx)}
    {u : Fin N → EuclideanSpace ℝ (Fin nu)}
    (hcl : IsClosedLoopTrajectory N f xBar uBar K w x u)
    (hx0 : x 0 ∈ X₀) :
    (∀ k : Fin (N + 1), x k ∈ X) ∧
    (∀ k : Fin N, u k ∈ U) ∧
    x (Fin.last N) ∈ XN := by
  rw [isQuadraticCIF_def, isQuadraticCIFInvariant_def, isQuadraticCIFFeasible_def] at hcif
  obtain ⟨hstate, hinput⟩ := hcif.2.2.1 w x u hcl (mem_shiftedEllipsoid_sub.mp (hinit hx0))
  refine ⟨fun k ↦ hcif.2.2.2.1 k (mem_shiftedEllipsoid_sub.mpr (hstate k)),
    fun k ↦ hcif.2.2.2.2 k ?_,
    hfinal (mem_shiftedEllipsoid_sub.mpr (hstate (Fin.last N)))⟩
  rw [mem_shiftedEllipsoid_iff]
  exact mem_inputEllipsoid_iff.mp (hinput k)

/-- **Singular-safe closed-loop safety and terminal-set guarantee**: even when
`K_k Q_k K_kᵀ` is rank-deficient or singular, if state invariance holds and the linear-image
input sets `{uBar k} + K_k '' stateEllipsoid (Q k)` lie in `U`, then every closed-loop trajectory
starting in `X₀` remains feasible for `(X, U)` and terminates in `X_N`. -/
theorem closedLoop_feasible_and_terminal_of_state_invariant {N : ℕ}
    {f : Fin N → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) →
      EuclideanSpace ℝ (Fin nw) → EuclideanSpace ℝ (Fin nx)}
    {xBar : Fin (N + 1) → EuclideanSpace ℝ (Fin nx)}
    {uBar : Fin N → EuclideanSpace ℝ (Fin nu)}
    {Q : Fin (N + 1) → Matrix (Fin nx) (Fin nx) ℝ}
    {K : Fin N → Matrix (Fin nu) (Fin nx) ℝ}
    {X X₀ XN : Set (EuclideanSpace ℝ (Fin nx))}
    {U : Set (EuclideanSpace ℝ (Fin nu))}
    (hstate : ∀ (w : Fin N → EuclideanSpace ℝ (Fin nw))
      (x : Fin (N + 1) → EuclideanSpace ℝ (Fin nx))
      (u : Fin N → EuclideanSpace ℝ (Fin nu)),
      IsClosedLoopTrajectory N f xBar uBar K w x u →
      x 0 - xBar 0 ∈ stateEllipsoid (Q 0) →
      ∀ k : Fin (N + 1), x k - xBar k ∈ stateEllipsoid (Q k))
    (hX : ∀ k : Fin (N + 1), shiftedEllipsoid (xBar k) (Q k) ⊆ X)
    (hU : ∀ k : Fin N, {uBar k} + (K k).toEuclideanLin '' stateEllipsoid (Q k.castSucc) ⊆ U)
    (hinit : X₀ ⊆ shiftedEllipsoid (xBar 0) (Q 0))
    (hfinal : shiftedEllipsoid (xBar (Fin.last N)) (Q (Fin.last N)) ⊆ XN)
    {w : Fin N → EuclideanSpace ℝ (Fin nw)}
    {x : Fin (N + 1) → EuclideanSpace ℝ (Fin nx)}
    {u : Fin N → EuclideanSpace ℝ (Fin nu)}
    (hcl : IsClosedLoopTrajectory N f xBar uBar K w x u)
    (hx0 : x 0 ∈ X₀) :
    (∀ k : Fin (N + 1), x k ∈ X) ∧
    (∀ k : Fin N, u k ∈ U) ∧
    x (Fin.last N) ∈ XN := by
  have hs := hstate w x u hcl (mem_shiftedEllipsoid_sub.mp (hinit hx0))
  rw [isClosedLoopTrajectory_def] at hcl
  refine ⟨fun k ↦ hX k (mem_shiftedEllipsoid_sub.mpr (hs k)), fun k ↦ hU k ?_,
    hfinal (mem_shiftedEllipsoid_sub.mpr (hs (Fin.last N)))⟩
  rw [hcl.2.1 k]
  exact Set.add_mem_add (Set.mem_singleton (uBar k)) (Set.mem_image_of_mem _ (hs k.castSucc))

/-- Any feasible solution `(x, u, v)` of `IsTrajUpdateFeasible` guarantees that the reference
state ellipsoids `{x k} ⊕ E_{QHat k}` and linear-image input ellipsoids
`{u k} + KHat k '' E_{QHat k}` lie inside the linearized polytopes `P_k^x` and `P_k^u`
(Section 3.1, eq. `\eqref{eq:lin_feasibility}`). -/
theorem IsTrajUpdateFeasible.shiftedEllipsoid_subset_polytope {N mx mu : ℕ}
    {Abar : Fin N → Matrix (Fin nx) (Fin nx) ℝ}
    {Bbar : Fin N → Matrix (Fin nx) (Fin nu) ℝ}
    {zbar : Fin N → EuclideanSpace ℝ (Fin nx)}
    {QHat : Fin (N + 1) → Matrix (Fin nx) (Fin nx) ℝ}
    {KHat : Fin N → Matrix (Fin nu) (Fin nx) ℝ}
    {ax : Fin N → Fin mx → EuclideanSpace ℝ (Fin nx)} {bx : Fin N → Fin mx → ℝ}
    {au : Fin N → Fin mu → EuclideanSpace ℝ (Fin nu)} {bu : Fin N → Fin mu → ℝ}
    {xi xf : EuclideanSpace ℝ (Fin nx)}
    {x : Fin (N + 1) → EuclideanSpace ℝ (Fin nx)}
    {u : Fin N → EuclideanSpace ℝ (Fin nu)}
    {v : Fin N → EuclideanSpace ℝ (Fin nx)}
    (hQ : ∀ k : Fin N, (QHat k.castSucc).PosDef)
    (hfeas : IsTrajUpdateFeasible N mx mu Abar Bbar zbar QHat KHat ax bx au bu xi xf x u v) :
    (∀ (k : Fin N) (i : Fin mx),
      shiftedEllipsoid (x k.castSucc) (QHat k.castSucc) ⊆ {z | ⟪ax k i, z⟫_ℝ ≤ bx k i}) ∧
    (∀ (k : Fin N) (j : Fin mu),
      ({u k} + (KHat k).toEuclideanLin '' stateEllipsoid (QHat k.castSucc)) ⊆
        {z | ⟪au k j, z⟫_ℝ ≤ bu k j}) := by
  rw [isTrajUpdateFeasible_def] at hfeas
  exact ⟨fun k i ↦ (ellipsoid_subset_halfspace_iff (hQ k) (x k.castSucc) (ax k i) (bx k i)).mpr
      (hfeas.2.1 k i),
    fun k j ↦ (image_stateEllipsoid_subset_halfspace_iff (hQ k) (KHat k) (u k) (au k j)
      (bu k j)).mpr (hfeas.2.2.1 k j)⟩

/-- First-order linearization identity (`eq:lin_dynamics`, Section 3.1): setting
`zbar k = f k (xHat k) (uHat k) 0 - Abar k (xHat k) - Bbar k (uHat k)` ensures exact agreement
at `(xHat k, uHat k, 0)` and expresses `Abar k x + Bbar k u + zbar k` as the first-order
Taylor expansion around `(xHat k, uHat k)`. -/
theorem linearizedModel_apply_eq {N : ℕ}
    {f : Fin N → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) →
      EuclideanSpace ℝ (Fin nw) → EuclideanSpace ℝ (Fin nx)}
    {Abar : Fin N → Matrix (Fin nx) (Fin nx) ℝ}
    {Bbar : Fin N → Matrix (Fin nx) (Fin nu) ℝ}
    {zbar : Fin N → EuclideanSpace ℝ (Fin nx)}
    {xHat : Fin (N + 1) → EuclideanSpace ℝ (Fin nx)}
    {uHat : Fin N → EuclideanSpace ℝ (Fin nu)}
    {k : Fin N}
    (hz : zbar k = f k (xHat k.castSucc) (uHat k) 0 -
      (Abar k).toEuclideanLin (xHat k.castSucc) - (Bbar k).toEuclideanLin (uHat k)) :
    ((Abar k).toEuclideanLin (xHat k.castSucc) + (Bbar k).toEuclideanLin (uHat k) + zbar k =
      f k (xHat k.castSucc) (uHat k) 0) ∧
    (∀ (x : EuclideanSpace ℝ (Fin nx)) (u : EuclideanSpace ℝ (Fin nu)),
      (Abar k).toEuclideanLin x + (Bbar k).toEuclideanLin u + zbar k =
        f k (xHat k.castSucc) (uHat k) 0 + (Abar k).toEuclideanLin (x - xHat k.castSucc) +
          (Bbar k).toEuclideanLin (u - uHat k)) := by
  refine ⟨?_, fun x u ↦ ?_⟩
  · rw [hz]; abel
  · rw [hz, map_sub, map_sub]; abel

private lemma norm_sub_sq_convex_comb {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (x₁ x₂ x₀ : E) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ‖(a • x₁ + b • x₂) - x₀‖ ^ 2 ≤ a * ‖x₁ - x₀‖ ^ 2 + b * ‖x₂ - x₀‖ ^ 2 := by
  have hsub : (a • x₁ + b • x₂) - x₀ = a • (x₁ - x₀) + b • (x₂ - x₀) := by
    calc (a • x₁ + b • x₂) - x₀ = (a • x₁ + b • x₂) - (a + b) • x₀ := by rw [hab, one_smul]
      _ = a • (x₁ - x₀) + b • (x₂ - x₀) := by rw [add_smul, smul_sub, smul_sub]; abel
  have hnorm : ‖(a • x₁ + b • x₂) - x₀‖ ≤ a * ‖x₁ - x₀‖ + b * ‖x₂ - x₀‖ := by
    rw [hsub]
    exact (norm_add_le _ _).trans_eq
      (by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖x₁ - x₀‖ - ‖x₂ - x₀‖))]

private lemma l1_norm_convex_comb {n : ℕ} (v₁ v₂ : EuclideanSpace ℝ (Fin n)) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∑ i : Fin n, |(a • v₁ + b • v₂).ofLp i| ≤
      a * (∑ i : Fin n, |v₁.ofLp i|) + b * (∑ i : Fin n, |v₂.ofLp i|) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  change |a * v₁.ofLp i + b * v₂.ofLp i| ≤ _
  simpa only [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using
    abs_add_le (a * v₁.ofLp i) (b * v₂.ofLp i)

/-- Joint convexity of the SOCP nominal trajectory update objective (`eq:n_cost`, Section 3.1):
for `0 ≤ wv`, `0 ≤ wtr`, and jointly convex stage cost `Jt`, `trajUpdateCost` is jointly convex
in `(x, u, v)`. -/
theorem convexOn_trajUpdateCost (N : ℕ)
    (Jt : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) → ℝ)
    (wv wtr : ℝ)
    (xHat : Fin (N + 1) → EuclideanSpace ℝ (Fin nx))
    (uHat : Fin N → EuclideanSpace ℝ (Fin nu))
    (hwv : 0 ≤ wv) (hwtr : 0 ≤ wtr)
    (hJt : ConvexOn ℝ Set.univ
      (fun p : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu) ↦ Jt p.1 p.2)) :
    ConvexOn ℝ Set.univ
      (fun z : (Fin (N + 1) → EuclideanSpace ℝ (Fin nx)) ×
          (Fin N → EuclideanSpace ℝ (Fin nu)) × (Fin N → EuclideanSpace ℝ (Fin nx)) ↦
        trajUpdateCost N Jt wv wtr xHat uHat z.1 z.2.1 z.2.2) := by
  refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
  let stage := fun (z : (Fin (N + 1) → EuclideanSpace ℝ (Fin nx)) ×
      (Fin N → EuclideanSpace ℝ (Fin nu)) × (Fin N → EuclideanSpace ℝ (Fin nx))) (k : Fin N) ↦
    Jt (z.1 k.castSucc) (z.2.1 k) + wv * ∑ i : Fin nx, |(z.2.2 k).ofLp i| +
      wtr * (‖z.1 k.castSucc - xHat k.castSucc‖ ^ 2 + ‖z.2.1 k - uHat k‖ ^ 2)
  have hterm : ∀ k : Fin N, stage (a • z₁ + b • z₂) k ≤ a * stage z₁ k + b * stage z₂ k := by
    intro k
    have h1 : Jt ((a • z₁ + b • z₂).1 k.castSucc) ((a • z₁ + b • z₂).2.1 k) ≤
        a * Jt (z₁.1 k.castSucc) (z₁.2.1 k) + b * Jt (z₂.1 k.castSucc) (z₂.2.1 k) :=
      hJt.2 (Set.mem_univ (z₁.1 k.castSucc, z₁.2.1 k))
        (Set.mem_univ (z₂.1 k.castSucc, z₂.2.1 k)) ha hb hab
    have h2 : wv * ∑ i : Fin nx, |((a • z₁ + b • z₂).2.2 k).ofLp i| ≤
        wv * (a * ∑ i : Fin nx, |(z₁.2.2 k).ofLp i| + b * ∑ i : Fin nx, |(z₂.2.2 k).ofLp i|) :=
      mul_le_mul_of_nonneg_left (l1_norm_convex_comb (z₁.2.2 k) (z₂.2.2 k) ha hb) hwv
    have h3x := norm_sub_sq_convex_comb
      (z₁.1 k.castSucc) (z₂.1 k.castSucc) (xHat k.castSucc) ha hb hab
    have h3u := norm_sub_sq_convex_comb (z₁.2.1 k) (z₂.2.1 k) (uHat k) ha hb hab
    have h3 : wtr * (‖(a • z₁ + b • z₂).1 k.castSucc - xHat k.castSucc‖ ^ 2 +
          ‖(a • z₁ + b • z₂).2.1 k - uHat k‖ ^ 2) ≤
        wtr * ((a * ‖z₁.1 k.castSucc - xHat k.castSucc‖ ^ 2 +
            b * ‖z₂.1 k.castSucc - xHat k.castSucc‖ ^ 2) +
          (a * ‖z₁.2.1 k - uHat k‖ ^ 2 + b * ‖z₂.2.1 k - uHat k‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left (add_le_add h3x h3u) hwtr
    dsimp only [stage]; linarith
  simp only [trajUpdateCost_def, smul_eq_mul]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ ↦ hterm k

end QuadraticCIF

/-! ### 3. Converted Lure Model, Compact Argument Set, and Local Lipschitz Constants -/

section LocalLipschitz

variable {nx nu nw nq np : ℕ}

/-- Exact closed-loop difference dynamics step (`eq:diff_closedloop`) derived from
`IsConvertedModel`, `IsNominalTrajectory`, and `IsClosedLoopTrajectory`. -/
theorem convertedModel_diff_step {N : ℕ}
    {f : Fin N → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) →
      EuclideanSpace ℝ (Fin nw) → EuclideanSpace ℝ (Fin nx)}
    {A : Fin N → Matrix (Fin nx) (Fin nx) ℝ} {B : Fin N → Matrix (Fin nx) (Fin nu) ℝ}
    {E : Fin N → Matrix (Fin nx) (Fin np) ℝ} {F : Fin N → Matrix (Fin nx) (Fin nw) ℝ}
    {C : Fin N → Matrix (Fin nq) (Fin nx) ℝ} {D : Fin N → Matrix (Fin nq) (Fin nu) ℝ}
    {G : Fin N → Matrix (Fin nq) (Fin nw) ℝ}
    {φ : Fin N → EuclideanSpace ℝ (Fin nq) → EuclideanSpace ℝ (Fin np)}
    (hconv : IsConvertedModel N f A B E F C D G φ)
    {xBar : Fin (N + 1) → EuclideanSpace ℝ (Fin nx)}
    {uBar : Fin N → EuclideanSpace ℝ (Fin nu)}
    (hnom : IsNominalTrajectory N f xBar uBar)
    {K : Fin N → Matrix (Fin nu) (Fin nx) ℝ}
    {w : Fin N → EuclideanSpace ℝ (Fin nw)}
    {x : Fin (N + 1) → EuclideanSpace ℝ (Fin nx)}
    {u : Fin N → EuclideanSpace ℝ (Fin nu)}
    (hcl : IsClosedLoopTrajectory N f xBar uBar K w x u) (k : Fin N) :
    let η := x k.castSucc - xBar k.castSucc
    let qBar := (C k).toEuclideanLin (xBar k.castSucc) + (D k).toEuclideanLin (uBar k)
    let δq := (C k + D k * K k).toEuclideanLin η + (G k).toEuclideanLin (w k)
    x k.succ - xBar k.succ =
      (A k + B k * K k).toEuclideanLin η + (F k).toEuclideanLin (w k) +
        (E k).toEuclideanLin (φ k (qBar + δq) - φ k qBar) := by
  intro η qBar δq
  have hu : u k = uBar k + (K k).toEuclideanLin η := by
    rw [isClosedLoopTrajectory_def] at hcl
    exact hcl.2.1 k
  have hx : x k.castSucc = xBar k.castSucc + η := (add_sub_cancel (xBar k.castSucc) _).symm
  have hq :
      (C k).toEuclideanLin (x k.castSucc) + (D k).toEuclideanLin (u k) +
          (G k).toEuclideanLin (w k) = qBar + δq := by
    rw [hx, hu]
    simp only [map_add, Matrix.mul_toEuclideanLin_apply, LinearMap.add_apply, qBar, δq]
    abel
  have hqBar0 :
      (C k).toEuclideanLin (xBar k.castSucc) + (D k).toEuclideanLin (uBar k) +
          (G k).toEuclideanLin 0 = qBar := by
    simp only [map_zero, add_zero, qBar]
  rw [isConvertedModel_def] at hconv
  rw [closedLoop_diff_dynamics hnom hcl k, hconv k, hconv k, hq, hqBar0, hx, hu]
  simp only [map_add, map_sub, map_zero, add_zero, Matrix.mul_toEuclideanLin_apply,
    LinearMap.add_apply]
  abel

/-- Any perturbation `Ccl η + G w` with `η ∈ stateEllipsoid Q` and `‖w‖ ≤ 1` belongs to
`deltaUncertaintySet Ccl G Q`. -/
theorem mem_deltaUncertaintySet {Ccl : Matrix (Fin nq) (Fin nx) ℝ}
    {G : Matrix (Fin nq) (Fin nw) ℝ} {Q : Matrix (Fin nx) (Fin nx) ℝ}
    {η : EuclideanSpace ℝ (Fin nx)} {w : EuclideanSpace ℝ (Fin nw)}
    (hη : η ∈ stateEllipsoid Q) (hw : ‖w‖ ≤ 1) :
    Ccl.toEuclideanLin η + G.toEuclideanLin w ∈ deltaUncertaintySet Ccl G Q := by
  rw [deltaUncertaintySet_def]
  refine Set.add_mem_add (Set.mem_image_of_mem _ hη) (Set.mem_image_of_mem _ ?_)
  simpa [Metric.mem_closedBall, dist_zero_right] using hw

/-- The nominal argument `qBar` always lies in `compactUncertaintySet qBar Ccl G Q`. -/
theorem center_mem_compactUncertaintySet (qBar : EuclideanSpace ℝ (Fin nq))
    (Ccl : Matrix (Fin nq) (Fin nx) ℝ) (G : Matrix (Fin nq) (Fin nw) ℝ)
    (Q : Matrix (Fin nx) (Fin nx) ℝ) :
    qBar ∈ compactUncertaintySet qBar Ccl G Q := by
  have h0 : (0 : EuclideanSpace ℝ (Fin nq)) ∈ deltaUncertaintySet Ccl G Q := by
    have hη0 : (0 : EuclideanSpace ℝ (Fin nx)) ∈ stateEllipsoid Q := by simp
    have hw0 : ‖(0 : EuclideanSpace ℝ (Fin nw))‖ ≤ 1 := by simp
    simpa using mem_deltaUncertaintySet (Ccl := Ccl) (G := G) hη0 hw0
  simpa [compactUncertaintySet_def] using Set.add_mem_add (Set.mem_singleton qBar) h0

/-- Any perturbed argument `qBar + Ccl η + G w` with `η ∈ stateEllipsoid Q` and `‖w‖ ≤ 1` lies in
`compactUncertaintySet qBar Ccl G Q`. -/
theorem add_mem_compactUncertaintySet (qBar : EuclideanSpace ℝ (Fin nq))
    {Ccl : Matrix (Fin nq) (Fin nx) ℝ} {G : Matrix (Fin nq) (Fin nw) ℝ}
    {Q : Matrix (Fin nx) (Fin nx) ℝ} {η : EuclideanSpace ℝ (Fin nx)}
    {w : EuclideanSpace ℝ (Fin nw)} (hη : η ∈ stateEllipsoid Q) (hw : ‖w‖ ≤ 1) :
    qBar + (Ccl.toEuclideanLin η + G.toEuclideanLin w) ∈ compactUncertaintySet qBar Ccl G Q := by
  rw [compactUncertaintySet_def]
  exact Set.add_mem_add (Set.mem_singleton qBar) (mem_deltaUncertaintySet hη hw)

/-- When `Q` is positive definite, `deltaUncertaintySet Ccl G Q` is compact. -/
theorem isCompact_deltaUncertaintySet (Ccl : Matrix (Fin nq) (Fin nx) ℝ)
    (G : Matrix (Fin nq) (Fin nw) ℝ) {Q : Matrix (Fin nx) (Fin nx) ℝ} (hQ : Q.PosDef) :
    IsCompact (deltaUncertaintySet Ccl G Q) := by
  have h1 : IsCompact (Ccl.toEuclideanLin '' stateEllipsoid Q) := by
    rw [stateEllipsoid_def]
    exact (Matrix.isCompact_quadraticEllipsoid 0 hQ).image
      (LinearMap.continuous_of_finiteDimensional Ccl.toEuclideanLin)
  have h2 : IsCompact (G.toEuclideanLin '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin nw)) 1) :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin nw)) 1).image
      (LinearMap.continuous_of_finiteDimensional G.toEuclideanLin)
  rw [deltaUncertaintySet_def]
  exact h1.add h2

/-- When `Q` is positive definite, `compactUncertaintySet qBar Ccl G Q` is compact. -/
theorem isCompact_compactUncertaintySet (qBar : EuclideanSpace ℝ (Fin nq))
    (Ccl : Matrix (Fin nq) (Fin nx) ℝ) (G : Matrix (Fin nq) (Fin nw) ℝ)
    {Q : Matrix (Fin nx) (Fin nx) ℝ} (hQ : Q.PosDef) :
    IsCompact (compactUncertaintySet qBar Ccl G Q) := by
  rw [compactUncertaintySet_def]
  exact isCompact_singleton.add (isCompact_deltaUncertaintySet Ccl G hQ)

/-- **Existence of a local Lipschitz constant on `compactUncertaintySet`** (Section 3.2.1):
if `φ : ℝ^{nq} → ℝ^{np}` is locally Lipschitz and `Q` is positive definite, then there exists
`γ : ℝ` with `0 ≤ γ` such that `‖φ q - φ qBar‖ ≤ γ * ‖q - qBar‖` for every
`q ∈ compactUncertaintySet qBar Ccl G Q`. -/
theorem exists_localLipschitz_bound_on_uncertaintySet
    {φ : EuclideanSpace ℝ (Fin nq) → EuclideanSpace ℝ (Fin np)}
    (hφ : LocallyLipschitz φ) (qBar : EuclideanSpace ℝ (Fin nq))
    (Ccl : Matrix (Fin nq) (Fin nx) ℝ) (G : Matrix (Fin nq) (Fin nw) ℝ)
    {Q : Matrix (Fin nx) (Fin nx) ℝ} (hQ : Q.PosDef) :
    ∃ γ : ℝ, 0 ≤ γ ∧ ∀ q ∈ compactUncertaintySet qBar Ccl G Q,
      ‖φ q - φ qBar‖ ≤ γ * ‖q - qBar‖ := by
  have hcomp := isCompact_compactUncertaintySet qBar Ccl G hQ
  obtain ⟨K, hK⟩ := hφ.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hcomp
  refine ⟨(K : ℝ), K.coe_nonneg, fun q hq ↦ ?_⟩
  have hdist := hK.dist_le_mul q hq qBar (center_mem_compactUncertaintySet qBar Ccl G Q)
  simpa only [dist_eq_norm] using hdist

/-- **Inheritance of local Lipschitz continuity in the converted Lure model** (Section 3.2.1,
line 308): if `f_k(x, u, w) = A_k x + B_k u + F_k w + E_k φ_k(C_k x + D_k u + G_k w)` is locally
Lipschitz, `E_k` is injective, and `(x, u, w) ↦ C_k x + D_k u + G_k w` is surjective, then `φ_k`
is locally Lipschitz. -/
theorem locallyLipschitz_of_isConvertedModel {N : ℕ}
    {f : Fin N → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) →
      EuclideanSpace ℝ (Fin nw) → EuclideanSpace ℝ (Fin nx)}
    {A : Fin N → Matrix (Fin nx) (Fin nx) ℝ} {B : Fin N → Matrix (Fin nx) (Fin nu) ℝ}
    {E : Fin N → Matrix (Fin nx) (Fin np) ℝ} {F : Fin N → Matrix (Fin nx) (Fin nw) ℝ}
    {C : Fin N → Matrix (Fin nq) (Fin nx) ℝ} {D : Fin N → Matrix (Fin nq) (Fin nu) ℝ}
    {G : Fin N → Matrix (Fin nq) (Fin nw) ℝ}
    {φ : Fin N → EuclideanSpace ℝ (Fin nq) → EuclideanSpace ℝ (Fin np)}
    (k : Fin N) (hconv : IsConvertedModel N f A B E F C D G φ)
    (hf : LocallyLipschitz (fun z : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu) ×
      EuclideanSpace ℝ (Fin nw) ↦ f k z.1 z.2.1 z.2.2))
    (hE : Function.Injective (E k).toEuclideanLin)
    (hCDG : Function.Surjective (fun z : EuclideanSpace ℝ (Fin nx) ×
      EuclideanSpace ℝ (Fin nu) × EuclideanSpace ℝ (Fin nw) ↦
      (C k).toEuclideanLin z.1 + (D k).toEuclideanLin z.2.1 + (G k).toEuclideanLin z.2.2)) :
    LocallyLipschitz (φ k) := by
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective (E k).toEuclideanLin
    (LinearMap.ker_eq_bot.mpr hE)
  let M : (EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu) ×
      EuclideanSpace ℝ (Fin nw)) →ₗ[ℝ] EuclideanSpace ℝ (Fin nq) :=
    ⟨⟨fun z ↦ (C k).toEuclideanLin z.1 + (D k).toEuclideanLin z.2.1 + (G k).toEuclideanLin z.2.2,
      fun z₁ z₂ ↦ by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel⟩,
     fun r z ↦ by simp only [Prod.smul_fst, Prod.smul_snd, map_smul, RingHom.id_apply, smul_add]⟩
  obtain ⟨R, hR⟩ := LinearMap.exists_rightInverse_of_surjective M (LinearMap.range_eq_top.mpr hCDG)
  let ABF : (EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu) ×
      EuclideanSpace ℝ (Fin nw)) →ₗ[ℝ] EuclideanSpace ℝ (Fin nx) :=
    ⟨⟨fun z ↦ (A k).toEuclideanLin z.1 + (B k).toEuclideanLin z.2.1 + (F k).toEuclideanLin z.2.2,
      fun z₁ z₂ ↦ by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel⟩,
     fun r z ↦ by simp only [Prod.smul_fst, Prod.smul_snd, map_smul, RingHom.id_apply, smul_add]⟩
  have hsub : LocallyLipschitz (fun z ↦ f k z.1 z.2.1 z.2.2 - ABF.toContinuousLinearMap z) :=
    hf.sub ABF.toContinuousLinearMap.lipschitzWith.locallyLipschitz
  have hcomp : LocallyLipschitz (L.toContinuousLinearMap ∘
      (fun z ↦ f k z.1 z.2.1 z.2.2 - ABF.toContinuousLinearMap z) ∘
      R.toContinuousLinearMap) :=
    L.toContinuousLinearMap.lipschitzWith.locallyLipschitz.comp
      (hsub.comp R.toContinuousLinearMap.lipschitzWith.locallyLipschitz)
  have hfun : (L.toContinuousLinearMap ∘
      (fun z ↦ f k z.1 z.2.1 z.2.2 - ABF.toContinuousLinearMap z) ∘
      R.toContinuousLinearMap) = φ k := by
    funext q
    simp only [Function.comp_apply, LinearMap.coe_toContinuousLinearMap']
    have hRq : M (R q) = q := LinearMap.congr_fun hR q
    have hconv_q :=
      (isConvertedModel_def N f A B E F C D G φ).mp hconv k (R q).1 (R q).2.1 (R q).2.2
    have hM_eq : (C k).toEuclideanLin (R q).1 + (D k).toEuclideanLin (R q).2.1 +
        (G k).toEuclideanLin (R q).2.2 = q := hRq
    have hABF_eq : ABF (R q) = (A k).toEuclideanLin (R q).1 + (B k).toEuclideanLin (R q).2.1 +
        (F k).toEuclideanLin (R q).2.2 := rfl
    rw [hconv_q, hM_eq, ← hABF_eq, add_sub_cancel_left]
    exact LinearMap.congr_fun hL (φ k q)
  rwa [hfun] at hcomp

end LocalLipschitz

/-! ### 4. Concave Quadratic Obstacle Linearization and Ellipsoid Avoidance -/

section ObstacleAvoidance

/-- Concave quadratic obstacle upper bound (Sections 3.1 & 4): for `P.PosSemidef` and center
`c`, `1 - ⟪x - c, P (x - c)⟫_ℝ` is bounded above by its linearization around `xHat`. -/
theorem ellipsoid_obstacle_value_le_linearized {d : ℕ}
    {P : Matrix (Fin d) (Fin d) ℝ} (hP : P.PosSemidef)
    (c xHat x : EuclideanSpace ℝ (Fin d)) :
    1 - ⟪x - c, P.toEuclideanLin (x - c)⟫_ℝ ≤
      (1 - ⟪xHat - c, P.toEuclideanLin (xHat - c)⟫_ℝ) -
        2 * ⟪P.toEuclideanLin (xHat - c), x - xHat⟫_ℝ := by
  set u := xHat - c; set v := x - xHat
  have hx : x - c = u + v := by simp only [u, v]; abel
  have hPsymm : Pᵀ = P := hP.isHermitian
  have hexpand : ⟪x - c, P.toEuclideanLin (x - c)⟫_ℝ =
      ⟪u, P.toEuclideanLin u⟫_ℝ + 2 * ⟪P.toEuclideanLin u, v⟫_ℝ + ⟪v, P.toEuclideanLin v⟫_ℝ := by
    rw [hx, map_add, inner_add_left, inner_add_right, inner_add_right,
      Matrix.inner_toEuclideanLin_eq_inner_transpose P u v, hPsymm]
    have hcomm : ⟪v, P.toEuclideanLin u⟫_ℝ = ⟪P.toEuclideanLin u, v⟫_ℝ := real_inner_comm _ _
    rw [hcomm]; ring
  have hnonneg : 0 ≤ ⟪v, P.toEuclideanLin v⟫_ℝ := by
    rw [Matrix.inner_toEuclideanLin_eq_dotProduct]
    simpa only [star_trivial] using hP.dotProduct_mulVec_nonneg v.ofLp
  linarith

/-- Linearized halfspace inner-approximation of a quadratic obstacle complement (Sections 3.1 & 4):
for `P.PosSemidef`, center `c`, and linearization point `xHat`, `{x | ⟪a, x⟫_ℝ ≤ b}` lies in
`{x | 1 ≤ ⟪x - c, P (x - c)⟫_ℝ}`. -/
theorem ellipsoid_obstacle_linearized_subset {d : ℕ}
    {P : Matrix (Fin d) (Fin d) ℝ} (hP : P.PosSemidef)
    (c xHat : EuclideanSpace ℝ (Fin d)) :
    let a := (-2 : ℝ) • P.toEuclideanLin (xHat - c)
    let b := ⟪a, xHat⟫_ℝ - (1 - ⟪xHat - c, P.toEuclideanLin (xHat - c)⟫_ℝ)
    {x | ⟪a, x⟫_ℝ ≤ b} ⊆ {x | 1 ≤ ⟪x - c, P.toEuclideanLin (x - c)⟫_ℝ} := by
  intro a b x hx
  rw [Set.mem_ofPred_eq] at hx ⊢
  have hval := ellipsoid_obstacle_value_le_linearized hP c xHat x
  have ha : ⟪a, x⟫_ℝ - ⟪a, xHat⟫_ℝ = -2 * ⟪P.toEuclideanLin (xHat - c), x - xHat⟫_ℝ := by
    rw [← inner_sub_right]; simp only [a, inner_smul_left, conj_trivial]
  change ⟪a, x⟫_ℝ ≤ ⟪a, xHat⟫_ℝ - (1 - ⟪xHat - c, P.toEuclideanLin (xHat - c)⟫_ℝ) at hx
  linarith

/-- Support-function sufficient condition for a shifted ellipsoid `{xBar} ⊕ E_Q` to avoid a
quadratic obstacle `{x | ⟪x - c, P (x - c)⟫_ℝ < 1}` (Sections 3.1 & 4). -/
theorem shiftedEllipsoid_avoid_obstacle_of_support {d : ℕ}
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosDef)
    {P : Matrix (Fin d) (Fin d) ℝ} (hP : P.PosSemidef)
    (xBar c xHat : EuclideanSpace ℝ (Fin d)) :
    let a := (-2 : ℝ) • P.toEuclideanLin (xHat - c)
    let b := ⟪a, xHat⟫_ℝ - (1 - ⟪xHat - c, P.toEuclideanLin (xHat - c)⟫_ℝ)
    Real.sqrt ⟪a, Q.toEuclideanLin a⟫_ℝ + ⟪a, xBar⟫_ℝ ≤ b →
    ∀ x ∈ shiftedEllipsoid xBar Q, 1 ≤ ⟪x - c, P.toEuclideanLin (x - c)⟫_ℝ := by
  intro a b hsupp x hx
  exact ellipsoid_obstacle_linearized_subset hP c xHat
    ((ellipsoid_subset_halfspace_iff hQ xBar a b).mpr hsupp hx)

end ObstacleAvoidance

end Papers.arxiv_2209_03535

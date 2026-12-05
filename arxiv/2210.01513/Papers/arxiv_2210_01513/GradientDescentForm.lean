module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter L. Bartlett, Philip M. Long, Olivier
   Bousquet, "The Dynamics of Sharpness-Aware Minimization: Bouncing Across Ravines and Drifting
   Towards Wide Minima", arXiv:2210.01513 (v2), https://arxiv.org/abs/2210.01513. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2210_01513.OneStep
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix

/-!
# Alternating-Sign Potential Formulation and Breakaway Bound
Subsection 3.3 (`paper.tex:704-928`) of `arXiv:2210.01513v2`: `u_t = (-1)^t w_t` as GD on
`J(u) = (1/2) uᵀ C u - ‖Λ u‖`, Lemma `\label{l:u}`, Remark (`paper.tex:757-766`), and Lemma
`\label{l:breakaway2}` (`paper.tex:860-874`).
Errata: (1) `\label{l:u}`: rank-1 stationary Hessian term is `(λ_i²/β_i) uhat uhatᵀ`, not
`e_i e_iᵀ` (`hessian_samPotential_degenerate_counterexample`); (2) Remark: negative-eigenvalue
bound needs `λ_1²` (`remark_neg_eigenvalue_without_lam_sq_counterexample`);
(3) `\label{l:breakaway2}` yields constant `4`, not `3`
(`breakaway_potential_gap_gt_three_counterexample`). -/
public section
namespace Papers.arxiv_2210_01513
open scoped InnerProductSpace Topology
section PotentialDefs
variable {d : ℕ}
private lemma norm_single_eq (i : Fin d) (c : ℝ) :
    ‖(EuclideanSpace.single i c : EuclideanSpace ℝ (Fin d))‖ = |c| :=
  (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp <| by
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single i (fun j _ hj ↦ by
      simp [EuclideanSpace.single, Ne.symm hj]) (by simp)]; simp [EuclideanSpace.single]

/-- Diagonal entries `C_i = (2 - η λ_i) / (η ρ)` of the quadratic part of `samPotential`. -/
noncomputable def samPotentialDiag (lam : Fin d → ℝ) (η ρ : ℝ) (i : Fin d) : ℝ :=
  (2 - η * lam i) / (η * ρ)
/-- Definitional expansion of `samPotentialDiag`. -/
theorem samPotentialDiag_def (lam : Fin d → ℝ) (η ρ : ℝ) (i : Fin d) : samPotentialDiag lam η ρ i =
    (2 - η * lam i) / (η * ρ) := by rw [samPotentialDiag]
/-- Algebraic identity `(2 - η λ_i) / (η ρ) = λ_i² / β_i`. -/
theorem samPotentialDiag_eq_div_samBeta {lam : Fin d → ℝ} {η ρ : ℝ} {i : Fin d} (hηρ : η * ρ ≠ 0)
    (h2 : 2 - η * lam i ≠ 0) (hlam : lam i ≠ 0) : samPotentialDiag lam η ρ i = (lam i) ^ 2 / samBeta
    lam η ρ i := by
  have hb : samBeta lam η ρ i ≠ 0 :=
    samBeta_def lam η ρ i ▸ div_ne_zero (mul_ne_zero hηρ (pow_ne_zero 2 hlam)) h2
  rw [samPotentialDiag_def, div_eq_div_iff hηρ hb, samBeta_def, mul_div_cancel₀ _ h2]; ring
/-- Diagonal operator `C = (1 / (η ρ)) (2 I - η Λ)` appearing in `samPotential`. -/
noncomputable def samPotentialOp (lam : Fin d → ℝ) (η ρ : ℝ) : EuclideanSpace ℝ (Fin d) →L[ℝ]
    EuclideanSpace ℝ (Fin d) := diagCLM (samPotentialDiag lam η ρ)
/-- Definitional expansion of `samPotentialOp`. -/
theorem samPotentialOp_def (lam : Fin d → ℝ) (η ρ : ℝ) : samPotentialOp lam η ρ = diagCLM
    (samPotentialDiag lam η ρ) := by rw [samPotentialOp]
@[simp] theorem samPotentialOp_apply (lam : Fin d → ℝ) (η ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (i :
    Fin d) : samPotentialOp lam η ρ u i = samPotentialDiag lam η ρ i * u i := by
  rw [samPotentialOp_def, diagCLM_apply]
/-- Operator identity `C = (η ρ)⁻¹ • (2 I - η Λ)`. -/
theorem samPotentialOp_eq_inv_smul (lam : Fin d → ℝ) (η ρ : ℝ) : samPotentialOp lam η ρ = (η * ρ)⁻¹
    • ((2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) - η • diagCLM lam) := by
  ext u i; simp [samPotentialOp_apply, samPotentialDiag_def]; ring
/-- Non-convex potential `J(u) = (1 / 2) ⟪u, C u⟫ - ‖Λ u‖` for `u_t = (-1)^t w_t`. -/
noncomputable def samPotential (lam : Fin d → ℝ) (η ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2 : ℝ) * ⟪u, samPotentialOp lam η ρ u⟫_ℝ - ‖diagCLM lam u‖
/-- Definitional expansion of `samPotential`. -/
theorem samPotential_def (lam : Fin d → ℝ) (η ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) : samPotential
    lam η ρ u = (1 / 2 : ℝ) * ⟪u, samPotentialOp lam η ρ u⟫_ℝ - ‖diagCLM lam u‖ := by
  rw [samPotential]
@[simp] theorem samPotential_zero (lam : Fin d → ℝ) (η ρ : ℝ) : samPotential lam η ρ 0 = 0 := by
  simp [samPotential]
@[simp] theorem samPotential_neg (lam : Fin d → ℝ) (η ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    samPotential lam η ρ (-u) = samPotential lam η ρ u := by simp [samPotential]
/-- Coordinate sum representation `J(u) = (1 / 2) ∑ i, λ_i² u_i² / β_i - √(∑ i, λ_i² u_i²)`. -/
theorem samPotential_eq_sum {lam : Fin d → ℝ} {η ρ : ℝ} (hηρ : η * ρ ≠ 0) (h2 : ∀ i, 2 - η * lam i ≠
    0) (hlam : ∀ i, lam i ≠ 0) (u : EuclideanSpace ℝ (Fin d)) : samPotential lam η ρ u = (1 / 2 : ℝ)
    * ∑ i : Fin d, (lam i) ^ 2 * (u i) ^ 2 / samBeta lam η ρ i - Real.sqrt (∑ i : Fin d, (lam i) ^ 2
    * (u i) ^ 2) := by
  rw [samPotential_def, samPotentialOp_def, inner_diagCLM_right, ← norm_diagCLM_sq,
    Real.sqrt_sq (norm_nonneg _)]; congr 2; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [samPotentialDiag_eq_div_samBeta hηρ (h2 i) (hlam i)]; ring
/-- Orthogonal projection `I - (‖v‖²)⁻¹ v vᵀ` onto `vᗮ` (agreeing with `I` at `v = 0`). -/
noncomputable def orthProjPerp (v : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) →L[ℝ]
    EuclideanSpace ℝ (Fin d) := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) -
      (‖v‖ ^ 2)⁻¹ • ContinuousLinearMap.smulRight (innerSL ℝ v) v
/-- Definitional expansion of `orthProjPerp`. -/
theorem orthProjPerp_def (v : EuclideanSpace ℝ (Fin d)) : orthProjPerp v = ContinuousLinearMap.id ℝ
    (EuclideanSpace ℝ (Fin d)) - (‖v‖ ^ 2)⁻¹ • ContinuousLinearMap.smulRight (innerSL ℝ v) v := by
  rw [orthProjPerp]
@[simp] theorem orthProjPerp_apply (v x : EuclideanSpace ℝ (Fin d)) : orthProjPerp v x = x - (‖v‖ ^
    2)⁻¹ • ⟪v, x⟫_ℝ • v := by simp [orthProjPerp_def, smul_smul]
/-- `orthProjPerp v` maps `v` to `0` whenever `v ≠ 0`. -/
theorem orthProjPerp_self {v : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0) : orthProjPerp v v = 0 := by
  rw [orthProjPerp_apply, real_inner_self_eq_norm_sq, smul_smul,
    inv_mul_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)), one_smul, sub_self]
/-- `orthProjPerp v x` is orthogonal to `v` for all `v` and `x`. -/
theorem inner_orthProjPerp_self (v x : EuclideanSpace ℝ (Fin d)) : ⟪v, orthProjPerp v x⟫_ℝ = 0 := by
  by_cases hv : v = 0; · simp [hv]
  · rw [orthProjPerp_apply, inner_sub_right, inner_smul_right, inner_smul_right,
      real_inner_self_eq_norm_sq]; field_simp [pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)]; ring
/-- Positive semidefiniteness `0 ≤ ⟪x, orthProjPerp v x⟫` for all `v` and `x`. -/
theorem inner_orthProjPerp_nonneg (v x : EuclideanSpace ℝ (Fin d)) : 0 ≤ ⟪x, orthProjPerp v x⟫_ℝ :=
  by
  by_cases hv : v = 0; · subst hv; simp [orthProjPerp_apply]
  · rw [orthProjPerp_apply, inner_sub_right, inner_smul_right, inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_comm v x, ← sq, sub_nonneg,
      inv_mul_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hv))]
    simpa [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm v x) 2
/-- Alternating-sign trajectory `u_t = (-1)^t w_t`. -/
noncomputable def samAltSeq (w : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) : EuclideanSpace ℝ (Fin d) :=
  ((-1 : ℝ) ^ t) • w t
/-- Definitional expansion of `samAltSeq`. -/
theorem samAltSeq_def (w : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) : samAltSeq w t = ((-1 : ℝ) ^ t) •
    w t := by rw [samAltSeq]
@[simp] theorem samAltSeq_zero (w : ℕ → EuclideanSpace ℝ (Fin d)) : samAltSeq w 0 = w 0 := by
  simp [samAltSeq]
@[simp] theorem samAltSeq_apply (w : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) (i : Fin d) : samAltSeq w
    t i = (-1 : ℝ) ^ t * w t i := by simp [samAltSeq]
@[simp] theorem norm_samAltSeq (w : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    ‖samAltSeq w t‖ = ‖w t‖ := by rw [samAltSeq_def, norm_smul, Real.norm_eq_abs, abs_pow]; norm_num
@[simp] theorem norm_diagCLM_samAltSeq (lam : Fin d → ℝ) (w : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ)
    : ‖diagCLM lam (samAltSeq w t)‖ = ‖diagCLM lam (w t)‖ := by
  rw [samAltSeq_def, map_smul, norm_smul, Real.norm_eq_abs, abs_pow]; norm_num
@[simp] theorem samAltSeq_eq_zero_iff (w : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) : samAltSeq w t = 0
    ↔ w t = 0 := by
  rw [samAltSeq_def, smul_eq_zero]; simp [pow_ne_zero t (by norm_num : (-1 : ℝ) ≠ 0)]
end PotentialDefs
section PotentialCalculus
variable {d : ℕ}
private lemma samPotential_single_zero [NeZero d] (lam : Fin d → ℝ) (η ρ t : ℝ) : samPotential lam
    η ρ (t • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin d))) = (1 / 2 : ℝ) *
    samPotentialDiag lam η ρ 0 * t ^ 2 - |t| * |lam 0| := by
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single 0 1
  rw [samPotential_def, (diagCLM lam).map_smul t e, norm_smul, Real.norm_eq_abs, diagCLM_single,
    mul_one, norm_single_eq, samPotentialOp_def, inner_diagCLM_right, Finset.sum_eq_single 0
      (fun j _ hj ↦ by dsimp only [e]; simp [EuclideanSpace.single, Ne.symm hj]) (by simp)]
  dsimp only [e]; simp [EuclideanSpace.single]; ring
/-- `samPotential lam η ρ` is not differentiable at `0` whenever `d ≥ 1` and `λ_1 ≠ 0`. -/
theorem not_differentiableAt_samPotential_zero [NeZero d] {lam : Fin d → ℝ} (hlam0 : lam 0 ≠ 0) (η ρ
    : ℝ) : ¬ DifferentiableAt ℝ (samPotential lam η ρ) 0 := by
  intro hd; let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single 0 1
  have hc : HasDerivAt (fun t : ℝ ↦ samPotential lam η ρ (t • e)) (fderiv ℝ (samPotential lam η ρ)
      0 e) 0 := by
    simpa [Function.comp_def, one_smul] using ((by simpa [zero_smul] using hd.hasFDerivAt :
      HasFDerivAt (samPotential lam η ρ) (fderiv ℝ (samPotential lam η ρ) 0) ((0 : ℝ) •
      e)).comp_hasDerivAt (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).smul_const e))
  have hq : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * samPotentialDiag lam η ρ 0 * t ^ 2) 0 0 := by
    simpa using (hasDerivAt_pow 2 (0 : ℝ)).const_mul ((1 / 2 : ℝ) * samPotentialDiag lam η ρ 0)
  have h1 : fderiv ℝ (samPotential lam η ρ) 0 e = -|lam 0| :=
    (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ hc.hasDerivWithinAt <|
      ((hq.sub ((hasDerivAt_id 0).mul_const |lam 0|)).congr_deriv (by simp)).hasDerivWithinAt.congr
        (s := Set.Ici 0) (fun t ht ↦ by rw [samPotential_single_zero, abs_of_nonneg ht]; rfl)
        (by simp)
  have h2 : fderiv ℝ (samPotential lam η ρ) 0 e = |lam 0| :=
    (uniqueDiffWithinAt_Iic (0 : ℝ)).eq_deriv _ hc.hasDerivWithinAt <|
      ((hq.add ((hasDerivAt_id 0).mul_const |lam 0|)).congr_deriv (by simp)).hasDerivWithinAt.congr
        (s := Set.Iic 0) (fun t ht ↦ by rw [samPotential_single_zero, abs_of_nonpos ht]; simp)
        (by simp)
  linarith [abs_pos.mpr hlam0]
private lemma hasGradientAt_norm_diagCLM {lam : Fin d → ℝ} (hlam : ∀ i, lam i ≠ 0) {u :
    EuclideanSpace ℝ (Fin d)} (hu : u ≠ 0) : HasGradientAt (fun x : EuclideanSpace ℝ (Fin d) ↦
    ‖diagCLM lam x‖) (‖diagCLM lam u‖⁻¹ • diagCLM (fun i ↦ (lam i) ^ 2) u) u := by
  have hnv := norm_pos_iff.mpr ((diagCLM_eq_zero_iff hlam u).not.mpr hu)
  have hquad : HasGradientAt (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖diagCLM lam x‖ ^ 2)
      ((2 : ℝ) • diagCLM (fun i ↦ (lam i) ^ 2) u) u := by
    rw [hasGradientAt_iff_hasFDerivAt, show (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖diagCLM lam x‖ ^ 2)
      = fun x ↦ (2 : ℝ) * quadLoss (fun i ↦ (lam i) ^ 2) x by
        ext x; rw [norm_diagCLM_sq, quadLoss_eq_sum]; ring]
    exact ((hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_quadLoss _ u)).const_mul 2).congr_fderiv
      (by ext x; simp [smul_apply])
  have hcomp := HasDerivAt.comp_hasGradientAt (g := fun x ↦ ‖diagCLM lam x‖ ^ 2) (x := u)
    (Real.hasDerivAt_sqrt (pow_ne_zero 2 hnv.ne')) hquad
  simp only [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] at hcomp
  convert hcomp using 1; rw [smul_smul]; congr 1; field_simp [hnv.ne']
/-- Exact gradient `∇ J(u) = C u - ‖Λ u‖⁻¹ Λ² u` of `samPotential` at every `u ≠ 0`. -/
theorem hasGradientAt_samPotential {lam : Fin d → ℝ} (hlam : ∀ i, lam i ≠ 0) (η ρ : ℝ) {u :
    EuclideanSpace ℝ (Fin d)} (hu : u ≠ 0) : HasGradientAt (samPotential lam η ρ) (samPotentialOp
    lam η ρ u - ‖diagCLM lam u‖⁻¹ • diagCLM (fun i ↦ (lam i) ^ 2) u) u := by
  rw [hasGradientAt_iff_hasFDerivAt, show samPotential lam η ρ = fun x ↦ quadLoss
    (samPotentialDiag lam η ρ) x - ‖diagCLM lam x‖ by ext x; rw [samPotential_def, quadLoss_def,
      samPotentialOp_def]]
  exact ((hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_quadLoss _ u)).sub
    (hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_norm_diagCLM hlam hu))).congr_fderiv
      (by ext x; simp [samPotentialOp_def])
/-- Formula `gradient (samPotential lam η ρ) u = C u - ‖Λ u‖⁻¹ Λ² u` for `u ≠ 0`. -/
theorem gradient_samPotential {lam : Fin d → ℝ} (hlam : ∀ i, lam i ≠ 0) (η ρ : ℝ) {u :
    EuclideanSpace ℝ (Fin d)} (hu : u ≠ 0) : gradient (samPotential lam η ρ) u = samPotentialOp lam
    η ρ u - ‖diagCLM lam u‖⁻¹ • diagCLM (fun i ↦ (lam i) ^ 2) u :=
  (hasGradientAt_samPotential hlam η ρ hu).gradient
/-- Coordinate formula for `gradient (samPotential lam η ρ) u` at `u ≠ 0`. -/
theorem gradient_samPotential_apply {lam : Fin d → ℝ} (hlam : ∀ i, lam i ≠ 0) (η ρ : ℝ) {u :
    EuclideanSpace ℝ (Fin d)} (hu : u ≠ 0) (i : Fin d) : gradient (samPotential lam η ρ) u i =
    (samPotentialDiag lam η ρ i - (lam i) ^ 2 / ‖diagCLM lam u‖) * u i := by
  rw [gradient_samPotential hlam η ρ hu]; simp [samPotentialOp_apply]; ring
private lemma inner_diagCLM_sq_eq (lam : Fin d → ℝ) (u x : EuclideanSpace ℝ (Fin d)) :
    ⟪diagCLM (fun j ↦ (lam j) ^ 2) u, x⟫_ℝ = ⟪diagCLM lam u, diagCLM lam x⟫_ℝ := by
  rw [inner_diagCLM_left, inner_diagCLM_left]
  exact Finset.sum_congr rfl fun j _ ↦ by simp only [diagCLM_apply]; ring
/-- Exact Hessian operator `∇² J(u) = C - ‖Λ u‖⁻¹ Λ P_⊥ Λ` of `samPotential` at `u ≠ 0`. -/
theorem hessianOperator_samPotential {lam : Fin d → ℝ} (hlam : ∀ i, lam i ≠ 0) (η ρ : ℝ) {u :
    EuclideanSpace ℝ (Fin d)} (hu : u ≠ 0) : TauCeti.hessianOperator (samPotential lam η ρ) u =
    samPotentialOp lam η ρ - ‖diagCLM lam u‖⁻¹ • ((diagCLM lam).comp ((orthProjPerp (diagCLM lam
    u)).comp (diagCLM lam))) := by
  rw [← TauCeti.fderiv_gradient]
  have hinv_fd : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖diagCLM lam x‖⁻¹)
      (-(‖diagCLM lam u‖ ^ 2)⁻¹ • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
        (‖diagCLM lam u‖⁻¹ • diagCLM (fun i ↦ (lam i) ^ 2) u)) u :=
    ((hasDerivAt_inv (norm_ne_zero_iff.mpr ((diagCLM_eq_zero_iff hlam u).not.mpr
      hu))).comp_hasFDerivAt u (hasGradientAt_iff_hasFDerivAt.mp
        (hasGradientAt_norm_diagCLM hlam hu))).congr_fderiv (by ext x; simp [smul_apply])
  rw [((((samPotentialOp lam η ρ).hasFDerivAt (x := u)).sub
    (hinv_fd.smul (diagCLM (fun i ↦ (lam i) ^ 2)).hasFDerivAt)).congr_of_eventuallyEq
      ((eventually_ne_nhds hu).mono fun x hx ↦ gradient_samPotential hlam η ρ hx)).fderiv]
  ext x i; simp [orthProjPerp_apply, inner_diagCLM_sq_eq]; ring
/-- Quadratic-form upper bound `⟪x, ∇² J(u) x⟫ ≤ ⟪x, C x⟫` at `u ≠ 0`. -/
theorem inner_hessianOperator_samPotential_le {lam : Fin d → ℝ} (hlam : ∀ i, lam i ≠ 0) (η ρ : ℝ) {u
    : EuclideanSpace ℝ (Fin d)} (hu : u ≠ 0) (x : EuclideanSpace ℝ (Fin d)) : ⟪x,
    TauCeti.hessianOperator (samPotential lam η ρ) u x⟫_ℝ ≤ ⟪x, samPotentialOp lam η ρ x⟫_ℝ := by
  rw [hessianOperator_samPotential hlam η ρ hu, sub_apply, smul_apply, inner_sub_right,
    inner_smul_right, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    show ⟪x, diagCLM lam (orthProjPerp (diagCLM lam u) (diagCLM lam x))⟫_ℝ = ⟪diagCLM lam x,
      orthProjPerp (diagCLM lam u) (diagCLM lam x)⟫_ℝ by
      rw [inner_diagCLM_left, inner_diagCLM_right]]
  linarith [mul_nonneg (inv_nonneg.mpr (norm_nonneg (diagCLM lam u)))
    (inner_orthProjPerp_nonneg (diagCLM lam u) (diagCLM lam x))]
/-- Self-adjointness of `TauCeti.hessianOperator (samPotential lam η ρ) u` for `u ≠ 0`. -/
theorem inner_hessianOperator_samPotential_comm {lam : Fin d → ℝ} (hlam : ∀ i, lam i ≠ 0) (η ρ : ℝ)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ≠ 0) (x y : EuclideanSpace ℝ (Fin d)) :
    ⟪TauCeti.hessianOperator (samPotential lam η ρ) u x, y⟫_ℝ = ⟪x, TauCeti.hessianOperator
    (samPotential lam η ρ) u y⟫_ℝ := by
  rw [hessianOperator_samPotential hlam η ρ hu]
  simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply, orthProjPerp_apply, map_sub,
    map_smul, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real]
  have hd : ∀ a b : EuclideanSpace ℝ (Fin d), ⟪diagCLM lam (diagCLM lam a), b⟫_ℝ =
      ⟪diagCLM lam a, diagCLM lam b⟫_ℝ := fun a b ↦ by
    rw [inner_diagCLM_left, inner_diagCLM_left]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [diagCLM_apply]; ring
  have hd' : ∀ a b : EuclideanSpace ℝ (Fin d), ⟪a, diagCLM lam (diagCLM lam b)⟫_ℝ =
      ⟪diagCLM lam a, diagCLM lam b⟫_ℝ := fun a b ↦ by rw [real_inner_comm, hd b a, real_inner_comm]
  rw [show ⟪samPotentialOp lam η ρ x, y⟫_ℝ = ⟪x, samPotentialOp lam η ρ y⟫_ℝ by
    rw [samPotentialOp_def, inner_diagCLM_left, inner_diagCLM_right], hd x y, hd' x y, hd u y,
    hd' x u, real_inner_comm (diagCLM lam x) (diagCLM lam u)]; ring
/-- `hessianMatrix (samPotential lam η ρ) u` is Hermitian (symmetric) at every `u ≠ 0`. -/
theorem isHermitian_hessianMatrix_samPotential {lam : Fin d → ℝ} (hlam : ∀ i, lam i ≠ 0) (η ρ : ℝ)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ≠ 0) :
    (hessianMatrix (samPotential lam η ρ) u).IsHermitian := by
  ext i j; simp only [Matrix.conjTranspose_apply, star_trivial]
  have h : ∀ a b : Fin d, hessianMatrix (samPotential lam η ρ) u a b = ⟪TauCeti.hessianOperator
      (samPotential lam η ρ) u (EuclideanSpace.single b 1), EuclideanSpace.single a 1⟫_ℝ :=
    fun a b ↦ by rw [hessianMatrix_apply, ← TauCeti.inner_hessianOperator_left]
  rw [h j i, h i j, inner_hessianOperator_samPotential_comm hlam η ρ hu, real_inner_comm]
private lemma samAltSeq_step_eq_gd_iff {lam : Fin d → ℝ} (hlam : ∀ i, lam i ≠ 0) {η ρ : ℝ} (hηρ : η
    * ρ ≠ 0) {w₀ w₁ : EuclideanSpace ℝ (Fin d)} (hw₀ : w₀ ≠ 0) (t : ℕ) : (∀ i : Fin d, w₁ i = -η *
    ρ * (lam i) ^ 2 * (w₀ i / ‖diagCLM lam w₀‖) + (1 - η * lam i) * w₀ i) ↔ ((-1 : ℝ) ^ (t + 1))
    • w₁ = ((-1 : ℝ) ^ t) • w₀ - (η * ρ) • gradient (samPotential lam η ρ) (((-1 : ℝ) ^ t) • w₀)
    := by
  have hut := smul_ne_zero (pow_ne_zero t (by norm_num : (-1 : ℝ) ≠ 0)) hw₀
  have hnorm : ‖diagCLM lam (((-1 : ℝ) ^ t) • w₀)‖ = ‖diagCLM lam w₀‖ := by
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_pow]; norm_num
  have hη := left_ne_zero_of_mul hηρ; have hρ := right_ne_zero_of_mul hηρ; constructor
  · intro hrec; ext i; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      gradient_samPotential_apply hlam η ρ hut i, hnorm, samPotentialDiag_def, hrec i, pow_succ]
    field_simp [hη, hρ]; ring
  · intro hgd i; have hi := congr_arg (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) hgd
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, gradient_samPotential_apply hlam η ρ
      hut i, hnorm, samPotentialDiag_def, pow_succ] at hi
    exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero t (by norm_num : (-1 : ℝ) ≠ 0))
      (by norm_num : (-1 : ℝ) ≠ 0)) (by rw [hi]; field_simp [hη, hρ]; ring)
/-- Quadratic SAM recurrence is equivalent to `u_{t+1} = u_t - (η ρ) ∇ J(u_t)` (`w t ≠ 0`). -/
theorem samSeq_quadLoss_iff_alt_gd {lam : Fin d → ℝ} (hlam : ∀ i, lam i ≠ 0) {η ρ : ℝ} (hη : η ≠ 0)
    (hρ : ρ ≠ 0) {w : ℕ → EuclideanSpace ℝ (Fin d)} (hw : ∀ t, w t ≠ 0) : (∀ t (i : Fin d), w (t +
    1) i = -η * ρ * (lam i) ^ 2 * (w t i / ‖diagCLM lam (w t)‖) + (1 - η * lam i) * w t i) ↔ (∀ t,
    samAltSeq w (t + 1) = samAltSeq w t - (η * ρ) • gradient (samPotential lam η ρ) (samAltSeq w t))
    := ⟨fun h t ↦ (samAltSeq_step_eq_gd_iff hlam (mul_ne_zero hη hρ) (hw t) t).mp (h t),
  fun h t ↦ (samAltSeq_step_eq_gd_iff hlam (mul_ne_zero hη hρ) (hw t) t).mpr (h t)⟩
/-- Specialization of the gradient-descent recurrence to `w_t = samIter (quadLoss lam) η ρ w₀ t`. -/
theorem samAltSeq_samIter_succ_eq_gd {lam : Fin d → ℝ} (hlam : ∀ i, lam i ≠ 0) {η ρ : ℝ} (hη : η ≠
    0) (hρ : ρ ≠ 0) (w₀ : EuclideanSpace ℝ (Fin d)) {t : ℕ} (hw : samIter (quadLoss lam) η ρ w₀ t ≠
    0) : samAltSeq (samIter (quadLoss lam) η ρ w₀) (t + 1) = samAltSeq (samIter (quadLoss lam) η ρ
    w₀) t - (η * ρ) • gradient (samPotential lam η ρ) (samAltSeq (samIter (quadLoss lam) η ρ w₀) t)
    := (samAltSeq_step_eq_gd_iff hlam (mul_ne_zero hη hρ) hw t).mp
  (fun i ↦ by rw [samIter_succ, samStep_quadLoss_apply]; ring)
/-- A vector `u` lies in `span {e_j : λ_j = λ_i}` iff `u j = 0` whenever `λ_j ≠ λ_i`. -/
theorem mem_span_single_lam_eq_iff (lam : Fin d → ℝ) (i : Fin d) (u : EuclideanSpace ℝ (Fin d)) : u
    ∈ Submodule.span ℝ {x : EuclideanSpace ℝ (Fin d) | ∃ j : Fin d, lam j = lam i ∧ x =
    EuclideanSpace.single j 1} ↔ ∀ j : Fin d, lam j ≠ lam i → u j = 0 := by
  refine ⟨fun hu ↦ (Submodule.span_le.mpr (by
      rintro x ⟨j, hj, rfl⟩ k hk; simp [EuclideanSpace.single, show j ≠ k from fun h ↦ hk (h ▸ hj)])
    : _ ≤ ({ carrier := {x | ∀ j : Fin d, lam j ≠ lam i → x j = 0}
             add_mem' := fun ha hb j hj ↦ by simp [ha j hj, hb j hj];
             zero_mem' := fun _ _ ↦ rfl
             smul_mem' := fun _ _ ha j hj ↦ by simp [ha j hj] } :
      Submodule ℝ (EuclideanSpace ℝ (Fin d)))) hu, fun hu ↦ ?_⟩
  rw [← (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr u]; refine Submodule.sum_mem _ fun j _ ↦ ?_
  simp only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]
  by_cases hj : lam j = lam i
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩)
  · rw [show u.ofLp j = 0 from hu j hj, zero_smul]; exact Submodule.zero_mem _
private lemma diagCLM_eq_smul_of_support_lam {lam : Fin d → ℝ} {i : Fin d} {u : EuclideanSpace ℝ
    (Fin d)} (hu : ∀ j : Fin d, lam j ≠ lam i → u j = 0) : diagCLM lam u = (lam i) • u := by
  ext j; rw [diagCLM_apply, PiLp.smul_apply, smul_eq_mul]
  by_cases hj : lam j = lam i <;> [rw [hj]; rw [hu j hj, mul_zero, mul_zero]]
private lemma norm_diagCLM_of_support_lam {lam : Fin d → ℝ} (hlam_pos : ∀ k, 0 < lam k)
    {η ρ : ℝ} {i : Fin d} {u : EuclideanSpace ℝ (Fin d)} (hnu : ‖u‖ = samBeta lam η ρ i / lam i)
    (hsupp : ∀ j : Fin d, lam j ≠ lam i → u j = 0) : ‖diagCLM lam u‖ = samBeta lam η ρ i := by
  rw [diagCLM_eq_smul_of_support_lam hsupp, norm_smul, Real.norm_eq_abs, abs_of_pos (hlam_pos i),
    hnu, mul_div_cancel₀ _ (hlam_pos i).ne']
private lemma samBeta_div_lam_inj [NeZero d] {lam : Fin d → ℝ} (hlam_anti : Antitone lam) (hlam_pos
    : ∀ k, 0 < lam k) {η ρ : ℝ} (hρ : 0 < ρ) (hη_pos : 0 < η) (hη_lt : η < 1 / (2 * lam 0)) {i k :
    Fin d} (heq : samBeta lam η ρ i / lam i = samBeta lam η ρ k / lam k) : lam i = lam k := by
  have hrew : ∀ j : Fin d, samBeta lam η ρ j / lam j = η * ρ * lam j / (2 - η * lam j) :=
    fun j ↦ by rw [samBeta_def]; field_simp [(hlam_pos j).ne']
  rw [hrew i, hrew k, div_eq_div_iff (two_sub_eta_lam_pos hlam_anti hη_pos hη_lt (hlam_pos 0) i).ne'
    (two_sub_eta_lam_pos hlam_anti hη_pos hη_lt (hlam_pos 0) k).ne'] at heq
  exact sub_eq_zero.mp ((mul_eq_zero.mp (show 2 * η * ρ * (lam i - lam k) = 0 by linarith))
    |>.resolve_left (by positivity))
/-- Coordinate characterization of nonzero stationary points of `samPotential`. -/
theorem gradient_samPotential_eq_zero_iff_coord [NeZero d] {lam : Fin d → ℝ} (hlam_anti : Antitone
    lam) (hlam_pos : ∀ k, 0 < lam k) {η ρ : ℝ} (hρ : 0 < ρ) (hη_pos : 0 < η) (hη_lt : η < 1 / (2 *
    lam 0)) {u : EuclideanSpace ℝ (Fin d)} (hu : u ≠ 0) : gradient (samPotential lam η ρ) u = 0 ↔ ∃
    i : Fin d, ‖u‖ = samBeta lam η ρ i / lam i ∧ ∀ j : Fin d, lam j ≠ lam i → u j = 0 := by
  have hlam_ne : ∀ k, lam k ≠ 0 := fun k ↦ (hlam_pos k).ne'; have hηρ := (mul_pos hη_pos hρ).ne'
  have hnv := norm_pos_iff.mpr ((diagCLM_eq_zero_iff hlam_ne u).not.mpr hu); constructor
  · intro hgrad; obtain ⟨i, hui⟩ : ∃ i : Fin d, u i ≠ 0 :=
      by_contra fun hall ↦ hu (by ext j; exact not_not.mp fun hj ↦ hall ⟨j, hj⟩)
    have hcoord : ∀ j : Fin d, u j ≠ 0 → ‖diagCLM lam u‖ = samBeta lam η ρ j := fun j huj ↦ by
      have hj := congr_arg (fun x : EuclideanSpace ℝ (Fin d) ↦ x j) hgrad
      rw [gradient_samPotential_apply hlam_ne η ρ hu j, PiLp.zero_apply,
        samPotentialDiag_eq_div_samBeta hηρ (two_sub_eta_lam_pos hlam_anti hη_pos hη_lt (hlam_pos 0)
          j).ne' (hlam_ne j)] at hj
      have heq := sub_eq_zero.mp ((mul_eq_zero.mp hj).resolve_right huj)
      rw [div_eq_div_iff (samBeta_pos hlam_anti hρ hη_pos hη_lt (hlam_pos j)).ne' hnv.ne'] at heq
      exact mul_left_cancel₀ (pow_ne_zero 2 (hlam_ne j)) heq
    have hsupp : ∀ j : Fin d, lam j ≠ lam i → u j = 0 := fun j hj ↦ by_contra fun huj ↦
      hj ((samBeta_eq_iff hlam_anti (fun k ↦ (hlam_pos k).le) (hlam_pos 0) hρ hη_pos hη_lt j i).mp
        ((hcoord j huj).symm.trans (hcoord i hui)))
    have hnv_i := hcoord i hui
    rw [diagCLM_eq_smul_of_support_lam hsupp, norm_smul, Real.norm_eq_abs,
      abs_of_pos (hlam_pos i)] at hnv_i
    exact ⟨i, eq_div_of_mul_eq (hlam_ne i) (by linarith), hsupp⟩
  · rintro ⟨i, hnorm_u, hsupp⟩; ext j; rw [gradient_samPotential_apply hlam_ne η ρ hu j,
      PiLp.zero_apply]; by_cases hj : lam j = lam i
    · rw [samPotentialDiag_eq_div_samBeta hηρ (two_sub_eta_lam_pos hlam_anti hη_pos hη_lt
        (hlam_pos 0) j).ne' (hlam_ne j), norm_diagCLM_of_support_lam hlam_pos hnorm_u hsupp,
        show samBeta lam η ρ j = samBeta lam η ρ i by simp [samBeta_def, hj], sub_self, zero_mul]
    · rw [hsupp j hj, mul_zero]
/-- Characterization of nonzero stationary points of `samPotential` via eigenspaces. -/
theorem gradient_samPotential_eq_zero_iff [NeZero d] {lam : Fin d → ℝ} (hlam_anti : Antitone lam)
    (hlam_pos : ∀ k, 0 < lam k) {η ρ : ℝ} (hρ : 0 < ρ) (hη_pos : 0 < η) (hη_lt : η < 1 / (2 * lam
    0)) {u : EuclideanSpace ℝ (Fin d)} (hu : u ≠ 0) : gradient (samPotential lam η ρ) u = 0 ↔ ∃ i :
    Fin d, ‖u‖ = samBeta lam η ρ i / lam i ∧ u ∈ Submodule.span ℝ {x : EuclideanSpace ℝ (Fin d) | ∃
    j : Fin d, lam j = lam i ∧ x = EuclideanSpace.single j 1} := by
  rw [gradient_samPotential_eq_zero_iff_coord hlam_anti hlam_pos hρ hη_pos hη_lt hu]
  exact exists_congr fun i ↦ and_congr_right fun _ ↦ (mem_span_single_lam_eq_iff lam i u).symm
/-- Unconditional characterization of genuine stationary points `HasGradientAt J 0 u`. -/
theorem hasGradientAt_samPotential_zero_iff [NeZero d] {lam : Fin d → ℝ} (hlam_anti : Antitone lam)
    (hlam_pos : ∀ k, 0 < lam k) {η ρ : ℝ} (hρ : 0 < ρ) (hη_pos : 0 < η) (hη_lt : η < 1 / (2 * lam
    0)) (u : EuclideanSpace ℝ (Fin d)) : HasGradientAt (samPotential lam η ρ) 0 u ↔ ∃ i : Fin d, ‖u‖
    = samBeta lam η ρ i / lam i ∧ u ∈ Submodule.span ℝ {x : EuclideanSpace ℝ (Fin d) | ∃ j : Fin d,
    lam j = lam i ∧ x = EuclideanSpace.single j 1} := by
  refine ⟨fun hg ↦ (gradient_samPotential_eq_zero_iff hlam_anti hlam_pos hρ hη_pos hη_lt (fun h0 ↦
    not_differentiableAt_samPotential_zero (hlam_pos 0).ne' η ρ (h0 ▸ hg.differentiableAt))).mp
    hg.gradient, fun ⟨i, hnorm, hmem⟩ ↦ ?_⟩
  have hbi := div_pos (samBeta_pos hlam_anti hρ hη_pos hη_lt (hlam_pos i)) (hlam_pos i)
  have hu : u ≠ 0 := fun h0 ↦ by simp [h0] at hnorm; linarith
  have hga := hasGradientAt_samPotential (fun k ↦ (hlam_pos k).ne') η ρ hu
  rwa [← hga.gradient, (gradient_samPotential_eq_zero_iff hlam_anti hlam_pos hρ hη_pos hη_lt
    hu).mpr ⟨i, hnorm, hmem⟩] at hga
private lemma samPotential_add_sub_le {lam : Fin d → ℝ} (hlam : ∀ i, lam i ≠ 0) (η ρ : ℝ) {u :
    EuclideanSpace ℝ (Fin d)} (hu : u ≠ 0) (δ : EuclideanSpace ℝ (Fin d)) : samPotential lam η ρ (u
    + δ) - samPotential lam η ρ u ≤ ⟪gradient (samPotential lam η ρ) u, δ⟫_ℝ + (1 / 2 : ℝ) * ⟪δ,
    samPotentialOp lam η ρ δ⟫_ℝ := by
  have hnv := norm_pos_iff.mpr ((diagCLM_eq_zero_iff hlam u).not.mpr hu)
  have hquad : (1 / 2 : ℝ) * ⟪u + δ, samPotentialOp lam η ρ (u + δ)⟫_ℝ - (1 / 2 : ℝ) * ⟪u,
      samPotentialOp lam η ρ u⟫_ℝ = ⟪samPotentialOp lam η ρ u, δ⟫_ℝ + (1 / 2 : ℝ) * ⟪δ,
      samPotentialOp lam η ρ δ⟫_ℝ := by
    rw [samPotentialOp_def, inner_diagCLM_right, inner_diagCLM_right, inner_diagCLM_left,
      inner_diagCLM_right, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [PiLp.add_apply]; ring
  have h2 : ‖diagCLM lam u‖⁻¹ * ⟪diagCLM lam u, diagCLM lam (u + δ)⟫_ℝ ≤ ‖diagCLM lam (u + δ)‖ := by
    rw [inv_mul_eq_div, div_le_iff₀ hnv, mul_comm]; exact real_inner_le_norm _ _
  have h3 : ‖diagCLM lam u‖⁻¹ * ⟪diagCLM lam u, diagCLM lam (u + δ)⟫_ℝ =
      ‖diagCLM lam u‖ + ⟪‖diagCLM lam u‖⁻¹ • diagCLM (fun i ↦ (lam i) ^ 2) u, δ⟫_ℝ := by
    rw [map_add, inner_add_right, real_inner_self_eq_norm_sq, inner_smul_left,
      RCLike.conj_to_real, ← inner_diagCLM_sq_eq]; field_simp [hnv.ne']
  rw [samPotential_def, samPotential_def, gradient_samPotential hlam η ρ hu, inner_sub_left]
  linarith
/-- Sufficient decrease of `samPotential` along `u_t = (-1)^t w_t` for quadratic SAM. -/
theorem samPotential_succ_sub_le [NeZero d] {lam : Fin d → ℝ} (hlam_anti : Antitone lam) (hlam_pos :
    ∀ i, 0 < lam i) {η ρ : ℝ} (hρ : 0 < ρ) (hη_pos : 0 < η) (hη_lt : η < 1 / (2 * lam 0)) (w₀ :
    EuclideanSpace ℝ (Fin d)) (t : ℕ) : samPotential lam η ρ (samAltSeq (samIter (quadLoss lam) η ρ
    w₀) (t + 1)) - samPotential lam η ρ (samAltSeq (samIter (quadLoss lam) η ρ w₀) t) ≤ -(1 / (2 *
    ρ)) * ∑ i : Fin d, (samAltSeq (samIter (quadLoss lam) η ρ w₀) t i) ^ 2 * (1 - samBeta lam η ρ i
    / ‖diagCLM lam (samAltSeq (samIter (quadLoss lam) η ρ w₀) t)‖) ^ 2 * (2 - η * lam i) ^ 2 * lam i
    := by
  set w := samIter (quadLoss lam) η ρ w₀ with hw_def; by_cases hwt : w t = 0
  · have hwt1 : w (t + 1) = 0 := by rw [hw_def, samIter_succ, ← hw_def, hwt]; simp
    rw [(samAltSeq_eq_zero_iff w t).mpr hwt, (samAltSeq_eq_zero_iff w (t + 1)).mpr hwt1]; simp
  · have hlam_ne : ∀ i, lam i ≠ 0 := fun i ↦ (hlam_pos i).ne'
    have hut : samAltSeq w t ≠ 0 := (samAltSeq_eq_zero_iff w t).not.mpr hwt
    let g := gradient (samPotential lam η ρ) (samAltSeq w t)
    have hstep := samPotential_add_sub_le hlam_ne η ρ hut (-(η * ρ) • g)
    rw [← show samAltSeq w (t + 1) = samAltSeq w t + (-(η * ρ) • g) by
      rw [hw_def, samAltSeq_samIter_succ_eq_gd hlam_ne hη_pos.ne' hρ.ne' w₀ hwt, sub_eq_add_neg,
        neg_smul]] at hstep
    have h1 : ⟪g, -(η * ρ) • g⟫_ℝ = ∑ i : Fin d, -(η * ρ) * (g i) ^ 2 := by
      rw [inner_smul_right, real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]
    have h2 : (1 / 2 : ℝ) * ⟪-(η * ρ) • g, samPotentialOp lam η ρ (-(η * ρ) • g)⟫_ℝ =
        ∑ i : Fin d, (1 / 2 : ℝ) * (η * ρ) ^ 2 * samPotentialDiag lam η ρ i * (g i) ^ 2 := by
      rw [samPotentialOp_def, inner_diagCLM_right, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by simp only [PiLp.smul_apply, smul_eq_mul]; ring
    refine hstep.trans_eq ?_; rw [h1, h2, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show g i = _ from gradient_samPotential_apply hlam_ne η ρ hut i, samPotentialDiag_def,
      samBeta_def]
    field_simp [hη_pos.ne', hρ.ne', (two_sub_eta_lam_pos hlam_anti hη_pos hη_lt (hlam_pos 0) i).ne',
      norm_ne_zero_iff.mpr ((diagCLM_eq_zero_iff hlam_ne (samAltSeq w t)).not.mpr hut)]; ring
/-- `samPotential` is nonincreasing along the alternating-sign quadratic SAM trajectory. -/
theorem samPotential_samAltSeq_antitone [NeZero d] {lam : Fin d → ℝ} (hlam_anti : Antitone lam)
    (hlam_pos : ∀ i, 0 < lam i) {η ρ : ℝ} (hρ : 0 < ρ) (hη_pos : 0 < η) (hη_lt : η < 1 / (2 * lam
    0)) (w₀ : EuclideanSpace ℝ (Fin d)) : Antitone (fun t ↦ samPotential lam η ρ (samAltSeq (samIter
    (quadLoss lam) η ρ w₀) t)) := antitone_nat_of_succ_le fun t ↦ by
  have hnn : 0 ≤ ∑ i : Fin d, (samAltSeq (samIter (quadLoss lam) η ρ w₀) t i) ^ 2 * (1 - samBeta
      lam η ρ i / ‖diagCLM lam (samAltSeq (samIter (quadLoss lam) η ρ w₀) t)‖) ^ 2 * (2 - η * lam
      i) ^ 2 * lam i := Finset.sum_nonneg fun i _ ↦ by have := (hlam_pos i).le; positivity
  linarith [samPotential_succ_sub_le hlam_anti hlam_pos hρ hη_pos hη_lt w₀ t,
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity : (0 : ℝ) ≤ 1 / (2 * ρ))) hnn]
end PotentialCalculus
section StationaryHessian
variable {d : ℕ}
private lemma norm_smul_unit_eq {uhat : EuclideanSpace ℝ (Fin d)} (huhat : ‖uhat‖ = 1) {c : ℝ}
    (hc : 0 < c) : ‖c • uhat‖ = c ∧ c • uhat ≠ 0 :=
  have hn : ‖c • uhat‖ = c := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc, huhat, mul_one]
  ⟨hn, fun h0 ↦ by simp [h0] at hn; linarith⟩
private lemma stationary_uhat_support [NeZero d] {lam : Fin d → ℝ} (hlam_anti : Antitone lam)
    (hlam_pos : ∀ k, 0 < lam k) {η ρ : ℝ} (hρ : 0 < ρ) (hη_pos : 0 < η) (hη_lt : η < 1 / (2 * lam
    0)) {i : Fin d} {uhat : EuclideanSpace ℝ (Fin d)} (huhat : ‖uhat‖ = 1) (hgrad : gradient
    (samPotential lam η ρ) ((samBeta lam η ρ i / lam i) • uhat) = 0) : ∀ j : Fin d, lam j ≠ lam i →
    uhat j = 0 := by
  have hc := div_pos (samBeta_pos hlam_anti hρ hη_pos hη_lt (hlam_pos i)) (hlam_pos i)
  obtain ⟨k, hnk, hsupp⟩ := (gradient_samPotential_eq_zero_iff_coord hlam_anti hlam_pos hρ hη_pos
    hη_lt (norm_smul_unit_eq huhat hc).2).mp hgrad
  have hlik := samBeta_div_lam_inj hlam_anti hlam_pos hρ hη_pos hη_lt
    ((norm_smul_unit_eq huhat hc).1.symm.trans hnk)
  exact fun j hj ↦ (mul_eq_zero.mp (show (samBeta lam η ρ i / lam i) * uhat j = 0 by
    simpa [smul_eq_mul] using hsupp j (by rwa [← hlik]))).resolve_left hc.ne'
/-- Hessian operator of `samPotential` at a stationary point `(β_i / λ_i) • uhat`, `‖uhat‖ = 1`. -/
theorem hessianOperator_samPotential_stationary [NeZero d] {lam : Fin d → ℝ} (hlam_anti : Antitone
    lam) (hlam_pos : ∀ k, 0 < lam k) {η ρ : ℝ} (hρ : 0 < ρ) (hη_pos : 0 < η) (hη_lt : η < 1 / (2 *
    lam 0)) {i : Fin d} {uhat : EuclideanSpace ℝ (Fin d)} (huhat : ‖uhat‖ = 1) (hgrad : gradient
    (samPotential lam η ρ) ((samBeta lam η ρ i / lam i) • uhat) = 0) : TauCeti.hessianOperator
    (samPotential lam η ρ) ((samBeta lam η ρ i / lam i) • uhat) = diagCLM (fun j ↦ if samBeta lam η
    ρ j = samBeta lam η ρ i then 0 else (lam j) ^ 2 * (1 / samBeta lam η ρ j - 1 / samBeta lam η ρ
    i)) + ((lam i) ^ 2 / samBeta lam η ρ i) • ContinuousLinearMap.smulRight (innerSL ℝ uhat) uhat
    := by
  have hlam_ne : ∀ k, lam k ≠ 0 := fun k ↦ (hlam_pos k).ne'
  have hbi := samBeta_pos hlam_anti hρ hη_pos hη_lt (hlam_pos i)
  have hsupp := stationary_uhat_support hlam_anti hlam_pos hρ hη_pos hη_lt huhat hgrad
  have hdiag := diagCLM_eq_smul_of_support_lam hsupp; have hnbu := (norm_smul_unit_eq huhat hbi).1
  rw [hessianOperator_samPotential hlam_ne η ρ (norm_smul_unit_eq huhat (div_pos hbi
    (hlam_pos i))).2, show diagCLM lam ((samBeta lam η ρ i / lam i) • uhat) = (samBeta lam η ρ i) •
      uhat by rw [map_smul, hdiag, smul_smul, div_mul_cancel₀ _ (hlam_ne i)], hnbu]
  have hin : ∀ x, ⟪(samBeta lam η ρ i) • uhat, diagCLM lam x⟫_ℝ = samBeta lam η ρ i * lam i *
      ⟪uhat, x⟫_ℝ := fun x ↦ by rw [inner_smul_left, RCLike.conj_to_real, inner_diagCLM_right,
        ← inner_diagCLM_left, hdiag, inner_smul_left, RCLike.conj_to_real, mul_assoc]
  ext x j; simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, orthProjPerp_apply, hnbu, hin,
    map_sub, map_smul, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, samPotentialOp_apply,
    diagCLM_apply, smul_eq_mul, samPotentialDiag_eq_div_samBeta (mul_pos hη_pos hρ).ne'
      (two_sub_eta_lam_pos hlam_anti hη_pos hη_lt (hlam_pos 0) j).ne' (hlam_ne j)]
  split_ifs with hbj
  · rw [hbj, (samBeta_eq_iff hlam_anti (fun k ↦ (hlam_pos k).le) (hlam_pos 0) hρ hη_pos hη_lt
      j i).mp hbj]; field_simp [hbi.ne']; ring
  · rw [hsupp j (fun h ↦ hbj (by simp [samBeta_def, h]))]; ring
private noncomputable def statEig (lam : Fin d → ℝ) (η ρ : ℝ) (i j : Fin d) : ℝ :=
  if j = i then (lam i) ^ 2 / samBeta lam η ρ i else if samBeta lam η ρ j = samBeta lam η ρ i
  then 0 else (lam j) ^ 2 * (1 / samBeta lam η ρ j - 1 / samBeta lam η ρ i)
private lemma stationary_eigenvalues_multiset_eq [NeZero d] {lam : Fin d → ℝ} (hlam_anti : Antitone
    lam) (hlam_pos : ∀ k, 0 < lam k) {η ρ : ℝ} (hρ : 0 < ρ) (hη_pos : 0 < η) (hη_lt : η < 1 / (2 *
    lam 0)) {i : Fin d} {uhat : EuclideanSpace ℝ (Fin d)} (huhat : ‖uhat‖ = 1) (hgrad : gradient
    (samPotential lam η ρ) ((samBeta lam η ρ i / lam i) • uhat) = 0) (hH : (hessianMatrix
    (samPotential lam η ρ) ((samBeta lam η ρ i / lam i) • uhat)).IsHermitian) :
    Multiset.map hH.eigenvalues Finset.univ.val =
      Multiset.map (statEig lam η ρ i) Finset.univ.val := by
  classical
  let β := samBeta lam η ρ
  have hsupp : ∀ j : Fin d, β j ≠ β i → uhat j = 0 := fun j hbj ↦ stationary_uhat_support
    hlam_anti hlam_pos hρ hη_pos hη_lt huhat hgrad j (fun h ↦ hbj (by simp [β, samBeta_def, h]))
  let s : Set (Fin d) := {j : Fin d | j = i ∨ β j ≠ β i}
  let v : Fin d → EuclideanSpace ℝ (Fin d) := fun j ↦ if j = i then uhat else
    EuclideanSpace.single j 1
  have hv_orth : Orthonormal ℝ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]; rintro ⟨a, ha⟩ ⟨b, hb⟩
    simp only [Set.domRestrict_apply, Subtype.mk.injEq, v]; by_cases hab : a = b
    · subst hab; simp only [↓reduceIte]; split_ifs <;>
        [rw [real_inner_self_eq_norm_sq, huhat, one_pow]; simp]
    · simp only [hab, ↓reduceIte]; by_cases hai : a = i
      · subst hai; simp [Ne.symm hab, EuclideanSpace.inner_single_right,
          hsupp b (hb.resolve_left (Ne.symm hab))]
      · by_cases hbi : b = i
        · subst hbi; simp [hai, EuclideanSpace.inner_single_left, hsupp a (ha.resolve_left hai)]
        · simp [hai, hbi, EuclideanSpace.inner_single_left, hab]
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (ι := Fin d)
    (E := EuclideanSpace ℝ (Fin d)) finrank_euclideanSpace hv_orth
  have hbi_eq : b i = uhat := by simpa [v] using hb i (Or.inl rfl)
  set H := TauCeti.hessianOperator (samPotential lam η ρ) ((β i / lam i) • uhat)
  have heig : ∀ j : Fin d, H (b j) = statEig lam η ρ i j • b j := fun j ↦ by
    rw [show H = _ from hessianOperator_samPotential_stationary hlam_anti hlam_pos hρ hη_pos hη_lt
      huhat hgrad]; by_cases hji : j = i
    · subst hji; rw [hbi_eq]; ext k; simp only [add_apply, smul_apply,
        ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq, huhat,
        one_pow, one_smul, PiLp.add_apply, PiLp.smul_apply, diagCLM_apply, smul_eq_mul, statEig,
        ↓reduceIte]; split_ifs with hbk <;> [ring; (rw [hsupp k hbk]; ring)]
    · by_cases hbj : β j = β i
      · have horth : ⟪uhat, b j⟫_ℝ = 0 := by
          simpa [hbi_eq, Ne.symm hji] using orthonormal_iff_ite.mp b.orthonormal i j
        ext k; simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
          innerSL_apply_apply, horth, zero_smul, smul_zero, add_zero, diagCLM_apply, statEig, hji,
          show samBeta lam η ρ j = samBeta lam η ρ i from hbj, ↓reduceIte, PiLp.zero_apply]
        split_ifs with hbk; · ring
        · have hin := orthonormal_iff_ite.mp b.orthonormal k j
          rw [show b k = EuclideanSpace.single k 1 by
            simpa [v, show k ≠ i from fun h ↦ hbk (h ▸ rfl)] using hb k (Or.inr hbk),
            EuclideanSpace.inner_single_left] at hin
          rw [show (b j) k = 0 by simpa [show k ≠ j from fun h ↦ hbk (h ▸ hbj)] using hin, mul_zero]
      · rw [show b j = EuclideanSpace.single j 1 by simpa [v, hji] using hb j (Or.inr hbj)]
        ext k; simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
          innerSL_apply_apply, show ⟪uhat, EuclideanSpace.single j 1⟫_ℝ = 0 by
            simp [EuclideanSpace.inner_single_right, hsupp j hbj], zero_smul, smul_zero, add_zero,
          PiLp.smul_apply, diagCLM_apply, smul_eq_mul, statEig, hji, show samBeta lam η ρ j ≠
            samBeta lam η ρ i from hbj, ↓reduceIte, EuclideanSpace.single, PiLp.single_apply]
        split_ifs with hkj <;> simp_all
  have hmat : LinearMap.toMatrix b.toBasis b.toBasis H.toLinearMap =
      Matrix.diagonal (statEig lam η ρ i) := by
    ext k j; rw [LinearMap.toMatrix_apply, b.coe_toBasis, ContinuousLinearMap.coe_coe, heig j,
      map_smul, ← b.coe_toBasis, b.toBasis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
      Finsupp.single_apply, Matrix.diagonal_apply]
    by_cases hkj : k = j <;> [(subst hkj; simp); simp [hkj, Ne.symm hkj]]
  rw [← (by simpa using hH.roots_charpoly_eq_eigenvalues : (hessianMatrix (samPotential lam η ρ)
      ((β i / lam i) • uhat)).charpoly.roots = Multiset.map hH.eigenvalues Finset.univ.val),
    show (hessianMatrix (samPotential lam η ρ) ((β i / lam i) • uhat)).charpoly = ∏ j : Fin d,
      (Polynomial.X - Polynomial.C (statEig lam η ρ i j)) by rw [hessianMatrix_def,
        LinearMap.charpoly_toMatrix, ← LinearMap.charpoly_toMatrix H.toLinearMap b.toBasis, hmat,
        Matrix.charpoly_diagonal], Polynomial.roots_prod] <;>
    simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
private lemma card_eigenvalues_stationary_eq_filter [NeZero d] {lam : Fin d → ℝ} (hlam_anti :
    Antitone lam) (hlam_pos : ∀ k, 0 < lam k) {η ρ : ℝ} (hρ : 0 < ρ) (hη_pos : 0 < η) (hη_lt : η < 1
    / (2 * lam 0)) {i : Fin d} {uhat : EuclideanSpace ℝ (Fin d)} (huhat : ‖uhat‖ = 1) (hgrad :
    gradient (samPotential lam η ρ) ((samBeta lam η ρ i / lam i) • uhat) = 0) (hH : (hessianMatrix
    (samPotential lam η ρ) ((samBeta lam η ρ i / lam i) • uhat)).IsHermitian) (P : ℝ → Prop)
    [DecidablePred P] : Fintype.card {k : Fin d // P (hH.eigenvalues k)} = (Finset.univ.filter fun
    j : Fin d ↦ P (statEig lam η ρ i j)).card := by
  have hc := congr_arg (Multiset.countP P) (stationary_eigenvalues_multiset_eq hlam_anti hlam_pos hρ
    hη_pos hη_lt huhat hgrad hH); simp only [Multiset.countP_map] at hc
  rwa [Fintype.card_subtype, Finset.card_def, Finset.filter_val, Finset.card_def, Finset.filter_val]
/-- Number of positive eigenvalues of `hessianMatrix (samPotential lam η ρ)` at `(β_i/λ_i)•uhat`. -/
theorem card_pos_eigenvalues_hessianMatrix_samPotential_stationary [NeZero d] {lam : Fin d → ℝ}
    (hlam_anti : Antitone lam) (hlam_pos : ∀ k, 0 < lam k) {η ρ : ℝ} (hρ : 0 < ρ) (hη_pos : 0 < η)
    (hη_lt : η < 1 / (2 * lam 0)) {i : Fin d} {uhat : EuclideanSpace ℝ (Fin d)} (huhat : ‖uhat‖ = 1)
    (hgrad : gradient (samPotential lam η ρ) ((samBeta lam η ρ i / lam i) • uhat) = 0) (hH :
    (hessianMatrix (samPotential lam η ρ) ((samBeta lam η ρ i / lam i) • uhat)).IsHermitian) :
    Fintype.card {k : Fin d // 0 < hH.eigenvalues k} = (Finset.univ.filter fun j : Fin d ↦ samBeta
    lam η ρ j < samBeta lam η ρ i).card + 1 := by
  classical
  rw [card_eigenvalues_stationary_eq_filter hlam_anti hlam_pos hρ hη_pos hη_lt huhat hgrad hH
    (fun r ↦ 0 < r), ← Finset.card_insert_of_notMem (by simp : i ∉ Finset.univ.filter
      fun j : Fin d ↦ samBeta lam η ρ j < samBeta lam η ρ i)]
  have hbi := samBeta_pos hlam_anti hρ hη_pos hη_lt (hlam_pos i); congr 1; ext j
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_univ, true_and]; by_cases hji : j = i
  · subst hji; simp [statEig, div_pos (sq_pos_of_pos (hlam_pos j)) hbi]
  · by_cases hbj : samBeta lam η ρ j = samBeta lam η ρ i; · simp [statEig, hji, hbj]
    · have hb := samBeta_pos hlam_anti hρ hη_pos hη_lt (hlam_pos j)
      rw [statEig, ite_eq_right hji, ite_eq_right hbj, mul_pos_iff_of_pos_left
        (sq_pos_of_pos (hlam_pos j)), sub_pos, one_div_lt_one_div hbi hb, eq_false hji, false_or]
/-- Number of negative eigenvalues of `hessianMatrix (samPotential lam η ρ)` at `(β_i/λ_i)•uhat`. -/
theorem card_neg_eigenvalues_hessianMatrix_samPotential_stationary [NeZero d] {lam : Fin d → ℝ}
    (hlam_anti : Antitone lam) (hlam_pos : ∀ k, 0 < lam k) {η ρ : ℝ} (hρ : 0 < ρ) (hη_pos : 0 < η)
    (hη_lt : η < 1 / (2 * lam 0)) {i : Fin d} {uhat : EuclideanSpace ℝ (Fin d)} (huhat : ‖uhat‖ = 1)
    (hgrad : gradient (samPotential lam η ρ) ((samBeta lam η ρ i / lam i) • uhat) = 0) (hH :
    (hessianMatrix (samPotential lam η ρ) ((samBeta lam η ρ i / lam i) • uhat)).IsHermitian) :
    Fintype.card {k : Fin d // hH.eigenvalues k < 0} = (Finset.univ.filter fun j : Fin d ↦ samBeta
    lam η ρ i < samBeta lam η ρ j).card := by
  classical
  rw [card_eigenvalues_stationary_eq_filter hlam_anti hlam_pos hρ hη_pos hη_lt huhat hgrad hH
    (fun r ↦ r < 0)]
  have hbi := samBeta_pos hlam_anti hρ hη_pos hη_lt (hlam_pos i); congr 1; ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]; by_cases hji : j = i
  · subst hji; simp [statEig, not_lt_of_gt (div_pos (sq_pos_of_pos (hlam_pos j)) hbi)]
  · by_cases hbj : samBeta lam η ρ j = samBeta lam η ρ i; · simp [statEig, hji, hbj]
    · have hb := samBeta_pos hlam_anti hρ hη_pos hη_lt (hlam_pos j)
      have hsq := sq_pos_of_pos (hlam_pos j); rw [statEig, ite_eq_right hji, ite_eq_right hbj]
      exact ⟨fun h ↦ (one_div_lt_one_div hb hbi).mp (sub_neg.mp (by nlinarith)),
        fun h ↦ mul_neg_of_pos_of_neg hsq (sub_neg.mpr ((one_div_lt_one_div hb hbi).mpr h))⟩
/-- Number of zero eigenvalues of `hessianMatrix (samPotential lam η ρ)` at `(β_i / λ_i) • uhat`. -/
theorem card_zero_eigenvalues_hessianMatrix_samPotential_stationary [NeZero d] {lam : Fin d → ℝ}
    (hlam_anti : Antitone lam) (hlam_pos : ∀ k, 0 < lam k) {η ρ : ℝ} (hρ : 0 < ρ) (hη_pos : 0 < η)
    (hη_lt : η < 1 / (2 * lam 0)) {i : Fin d} {uhat : EuclideanSpace ℝ (Fin d)} (huhat : ‖uhat‖ = 1)
    (hgrad : gradient (samPotential lam η ρ) ((samBeta lam η ρ i / lam i) • uhat) = 0) (hH :
    (hessianMatrix (samPotential lam η ρ) ((samBeta lam η ρ i / lam i) • uhat)).IsHermitian) :
    Fintype.card {k : Fin d // hH.eigenvalues k = 0} = (Finset.univ.filter fun j : Fin d ↦ samBeta
    lam η ρ j = samBeta lam η ρ i).card - 1 := by
  classical
  rw [card_eigenvalues_stationary_eq_filter hlam_anti hlam_pos hρ hη_pos hη_lt huhat hgrad hH
    (fun r ↦ r = 0), ← Finset.card_erase_of_mem (Finset.mem_filter.mpr
      ⟨Finset.mem_univ i, rfl⟩ : i ∈ Finset.univ.filter fun j : Fin d ↦ samBeta lam η ρ j =
        samBeta lam η ρ i)]
  have hbi := samBeta_pos hlam_anti hρ hη_pos hη_lt (hlam_pos i); congr 1; ext j
  simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, statEig]
  by_cases hji : j = i
  · subst hji; simp [ne_of_gt (div_pos (sq_pos_of_pos (hlam_pos j)) hbi)]
  · by_cases hbj : samBeta lam η ρ j = samBeta lam η ρ i <;>
      simp [hji, hbj, ne_of_gt (hlam_pos j), sub_eq_zero, one_div]
private lemma fin2_antitone {a b : ℝ} (hab : b ≤ a) : Antitone ![a, b] := fun i j hij ↦ by
  fin_cases i <;> fin_cases j
  · exact le_rfl
  · exact hab
  · exact absurd hij (by decide)
  · exact le_rfl
private lemma fin2_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : ∀ j : Fin 2, 0 < ![a, b] j :=
  fun j ↦ by fin_cases j <;> simpa
/-- Counterexample refuting `(λ_i² / β_i) e_i e_iᵀ` at degenerate `λ = (2, 2)`, `η = 1/10`. -/
theorem hessian_samPotential_degenerate_counterexample : ∃ (lam : Fin 2 → ℝ) (η ρ : ℝ) (uhat :
    EuclideanSpace ℝ (Fin 2)), Antitone lam ∧ (∀ j, 0 < lam j) ∧ 0 < ρ ∧ 0 < η ∧ η < 1 / (2 * lam 0)
    ∧ ‖uhat‖ = 1 ∧ gradient (samPotential lam η ρ) ((samBeta lam η ρ 0 / lam 0) • uhat) = 0 ∧
    TauCeti.hessianOperator (samPotential lam η ρ) ((samBeta lam η ρ 0 / lam 0) • uhat) ≠ diagCLM
    (fun j ↦ if samBeta lam η ρ j = samBeta lam η ρ 0 then 0 else (lam j) ^ 2 * (1 / samBeta lam η ρ
    j - 1 / samBeta lam η ρ 0)) + ((lam 0) ^ 2 / samBeta lam η ρ 0) • ContinuousLinearMap.smulRight
    (innerSL ℝ (EuclideanSpace.single 0 1)) (EuclideanSpace.single 0 1) := by
  let lam : Fin 2 → ℝ := ![2, 2]; let η : ℝ := 1 / 10; let ρ : ℝ := 1
  let uhat : EuclideanSpace ℝ (Fin 2) := (1 / Real.sqrt 2) • (EuclideanSpace.single 0 1 +
    EuclideanSpace.single 1 1)
  have hanti := fin2_antitone (by norm_num : (2 : ℝ) ≤ 2)
  have hpos := fin2_pos (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 2)
  have hη_lt : η < 1 / (2 * lam 0) := by simp [lam, η]; norm_num
  have huhat : ‖uhat‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp <| by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [uhat, EuclideanSpace.single, Real.norm_eq_abs, sq_abs]; norm_num
  have hc_pos := div_pos (samBeta_pos hanti one_pos (by norm_num) hη_lt (hpos 0)) (hpos 0)
  have hgrad : gradient (samPotential lam η ρ) ((samBeta lam η ρ 0 / lam 0) • uhat) = 0 :=
    (gradient_samPotential_eq_zero_iff_coord hanti hpos one_pos (by norm_num) hη_lt
      (norm_smul_unit_eq huhat hc_pos).2).mpr ⟨0, (norm_smul_unit_eq huhat hc_pos).1,
        fun j hj ↦ by exfalso; fin_cases j <;> simp at hj⟩
  refine ⟨lam, η, ρ, uhat, hanti, hpos, one_pos, by norm_num, hη_lt, huhat, hgrad, fun heq ↦ ?_⟩
  rw [hessianOperator_samPotential_stationary hanti hpos one_pos (by norm_num) hη_lt huhat hgrad]
    at heq
  have happ := congr_arg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) ↦
    L (EuclideanSpace.single 1 1) 1) heq
  have hb01 : samBeta lam η ρ 0 = 2 / 9 ∧ samBeta lam η ρ 1 = 2 / 9 := by
    rw [samBeta_def, samBeta_def]; simp [lam, η, ρ]; norm_num
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    EuclideanSpace.inner_single_right, PiLp.add_apply, PiLp.smul_apply, diagCLM_apply, smul_eq_mul,
    RCLike.conj_to_real] at happ
  rw [hb01.1, hb01.2] at happ; simp only [↓reduceIte, uhat, lam, PiLp.smul_apply, PiLp.add_apply,
    EuclideanSpace.single, PiLp.single_apply, smul_eq_mul, Matrix.cons_val_zero] at happ
  norm_num at happ
end StationaryHessian
section MinimaRemark
variable {d : ℕ}
/-- Global minimum set `M = {u : ‖u‖ = β_1 / λ_1 ∧ u ∈ span {e_j : λ_j = λ_1}}`. -/
noncomputable def samMinimaSet [NeZero d] (lam : Fin d → ℝ) (η ρ : ℝ) : Set (EuclideanSpace ℝ
    (Fin d)) := {u : EuclideanSpace ℝ (Fin d) | ‖u‖ = samBeta lam η ρ 0 / lam 0 ∧ u ∈
    Submodule.span ℝ {x : EuclideanSpace ℝ (Fin d) | ∃ j : Fin d, lam j = lam 0 ∧ x =
    EuclideanSpace.single j 1}}
/-- Definitional expansion of `samMinimaSet`. -/
theorem samMinimaSet_def [NeZero d] (lam : Fin d → ℝ) (η ρ : ℝ) : samMinimaSet lam η ρ = {u :
    EuclideanSpace ℝ (Fin d) | ‖u‖ = samBeta lam η ρ 0 / lam 0 ∧ u ∈ Submodule.span ℝ {x :
    EuclideanSpace ℝ (Fin d) | ∃ j : Fin d, lam j = lam 0 ∧ x = EuclideanSpace.single j 1}} := by
  rw [samMinimaSet]
/-- Coordinate membership criterion for `samMinimaSet`. -/
theorem mem_samMinimaSet_iff [NeZero d] (lam : Fin d → ℝ) (η ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    u ∈ samMinimaSet lam η ρ ↔ ‖u‖ = samBeta lam η ρ 0 / lam 0 ∧ ∀ j : Fin d, lam j ≠ lam 0 → u j =
    0 := by rw [samMinimaSet_def, Set.mem_ofPred_eq, mem_span_single_lam_eq_iff]
private lemma stationary_unit_repr [NeZero d] {lam : Fin d → ℝ} (hlam_anti : Antitone lam)
    (hlam_pos : ∀ k, 0 < lam k) {η ρ : ℝ} (hρ : 0 < ρ) (hη_pos : 0 < η) (hη_lt : η < 1 / (2 * lam
    0)) {u : EuclideanSpace ℝ (Fin d)} {i : Fin d} (hnu : ‖u‖ = samBeta lam η ρ i / lam i) (hgrad :
    gradient (samPotential lam η ρ) u = 0) : let uhat : EuclideanSpace ℝ (Fin d) := (lam i / samBeta
    lam η ρ i) • u; (samBeta lam η ρ i / lam i) • uhat = u ∧ ‖uhat‖ = 1 ∧ gradient (samPotential
    lam η ρ) ((samBeta lam η ρ i / lam i) • uhat) = 0 := by
  have hbi := samBeta_pos hlam_anti hρ hη_pos hη_lt (hlam_pos i)
  have heq : (samBeta lam η ρ i / lam i) • ((lam i / samBeta lam η ρ i) • u) = u := by
    simp [smul_smul, div_mul_div_cancel₀ (hlam_pos i).ne', div_self hbi.ne']
  exact ⟨heq, by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (hlam_pos i) hbi), hnu,
    div_mul_div_cancel₀ hbi.ne', div_self (hlam_pos i).ne'], by rwa [heq]⟩
private lemma samPotential_add_half_samBeta_eq [NeZero d] {lam : Fin d → ℝ} (hlam_anti : Antitone
    lam) (hlam_pos : ∀ i, 0 < lam i) {η ρ : ℝ} (hρ : 0 < ρ) (hη_pos : 0 < η) (hη_lt : η < 1 / (2 *
    lam 0)) (u : EuclideanSpace ℝ (Fin d)) : samPotential lam η ρ u + samBeta lam η ρ 0 / 2 = (1 / 2
    : ℝ) * ∑ i : Fin d, (lam i) ^ 2 * (u i) ^ 2 * (1 / samBeta lam η ρ i - 1 / samBeta lam η ρ 0) +
    (‖diagCLM lam u‖ - samBeta lam η ρ 0) ^ 2 / (2 * samBeta lam η ρ 0) := by
  have hb0 := samBeta_pos hlam_anti hρ hη_pos hη_lt (hlam_pos 0)
  rw [samPotential_eq_sum (mul_pos hη_pos hρ).ne' (fun i ↦ (two_sub_eta_lam_pos hlam_anti hη_pos
    hη_lt (hlam_pos 0) i).ne') (fun i ↦ (hlam_pos i).ne') u, ← norm_diagCLM_sq,
    Real.sqrt_sq (norm_nonneg _), show (‖diagCLM lam u‖ - samBeta lam η ρ 0) ^ 2 / (2 * samBeta lam
      η ρ 0) = ‖diagCLM lam u‖ ^ 2 / (2 * samBeta lam η ρ 0) - ‖diagCLM lam u‖ + samBeta lam η ρ 0
      / 2 by field_simp [hb0.ne']; ring, norm_diagCLM_sq, div_eq_mul_inv (∑ i : Fin d, _),
    Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, show ∑ i : Fin d, (1 / 2 : ℝ) * ((lam i) ^ 2 *
      (u i) ^ 2 / samBeta lam η ρ i) = (∑ i : Fin d, (1 / 2 : ℝ) * ((lam i) ^ 2 * (u i) ^ 2 *
        (1 / samBeta lam η ρ i - 1 / samBeta lam η ρ 0))) + ∑ i : Fin d, (lam i) ^ 2 * (u i) ^ 2 *
        (2 * samBeta lam η ρ 0)⁻¹ by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by
        field_simp [hb0.ne']; ring]; ring
/-- Global minimum value `-(β_1 / 2)` of `samPotential` and characterization of its minimizers. -/
theorem min_samPotential_eq_neg_half_samBeta [NeZero d] {lam : Fin d → ℝ} (hlam_anti : Antitone lam)
    (hlam_pos : ∀ i, 0 < lam i) {η ρ : ℝ} (hρ : 0 < ρ) (hη_pos : 0 < η) (hη_lt : η < 1 / (2 * lam
    0)) : (∀ u : EuclideanSpace ℝ (Fin d), -(samBeta lam η ρ 0 / 2) ≤ samPotential lam η ρ u) ∧ (∀ u
    : EuclideanSpace ℝ (Fin d), samPotential lam η ρ u = -(samBeta lam η ρ 0 / 2) ↔ (‖u‖ = samBeta
    lam η ρ 0 / lam 0 ∧ ∀ j : Fin d, lam j ≠ lam 0 → u j = 0)) := by
  let β := samBeta lam η ρ; have hlam_nn : ∀ i, 0 ≤ lam i := fun i ↦ (hlam_pos i).le
  have hb0 := samBeta_pos hlam_anti hρ hη_pos hη_lt (hlam_pos 0)
  have hterm : ∀ (u : EuclideanSpace ℝ (Fin d)) (i : Fin d), 0 ≤ (lam i) ^ 2 * (u i) ^ 2 * (1 / β i
      - 1 / β 0) := fun u i ↦ mul_nonneg (by positivity) (sub_nonneg.mpr (one_div_le_one_div_of_le
    (samBeta_pos hlam_anti hρ hη_pos hη_lt (hlam_pos i))
    (samBeta_antitone hlam_anti hlam_nn (hlam_pos 0) hρ hη_pos hη_lt (Fin.zero_le i))))
  have hS : ∀ u : EuclideanSpace ℝ (Fin d), 0 ≤ (1 / 2 : ℝ) * ∑ i : Fin d, (lam i) ^ 2 * (u i) ^ 2
      * (1 / β i - 1 / β 0) := fun u ↦ mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦
    hterm u i)
  have hQ : ∀ u : EuclideanSpace ℝ (Fin d), 0 ≤ (‖diagCLM lam u‖ - β 0) ^ 2 / (2 * β 0) :=
    fun _ ↦ by positivity
  have hid := samPotential_add_half_samBeta_eq hlam_anti hlam_pos hρ hη_pos hη_lt
  refine ⟨fun u ↦ by linarith [hid u, hS u, hQ u], fun u ↦ ⟨fun heq ↦ ?_, fun ⟨hnu, hs⟩ ↦ ?_⟩⟩
  · have hboth := (add_eq_zero_iff_of_nonneg (hS u) (hQ u)).mp (by linarith [hid u])
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hterm u i).mp (by linarith [hboth.1])
    have hsupp : ∀ j : Fin d, lam j ≠ lam 0 → u j = 0 := fun j hj ↦ sq_eq_zero_iff.mp
      ((mul_eq_zero.mp ((mul_eq_zero.mp (hall j (Finset.mem_univ j))).resolve_right (sub_pos.mpr
        ((one_div_lt_one_div hb0 (samBeta_pos hlam_anti hρ hη_pos hη_lt (hlam_pos j))).mpr
          ((samBeta_lt_iff hlam_anti hlam_nn (hlam_pos 0) hρ hη_pos hη_lt j 0).mpr
            (lt_of_le_of_ne (hlam_anti (Fin.zero_le j)) hj)))).ne')).resolve_left
        (pow_ne_zero 2 (hlam_pos j).ne'))
    have hnv : ‖diagCLM lam u‖ = β 0 := sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((div_eq_zero_iff.mp hboth.2).resolve_right (by positivity)))
    rw [diagCLM_eq_smul_of_support_lam hsupp, norm_smul, Real.norm_eq_abs, abs_of_pos (hlam_pos 0)]
      at hnv; exact ⟨eq_div_of_mul_eq (hlam_pos 0).ne' (by linarith), hsupp⟩
  · have hS0 : (1 / 2 : ℝ) * ∑ i : Fin d, (lam i) ^ 2 * (u i) ^ 2 * (1 / β i - 1 / β 0) = 0 :=
      mul_eq_zero_of_right _ (Finset.sum_eq_zero fun j _ ↦ by
        by_cases hj : lam j = lam 0 <;> [rw [show β j = β 0 by simp [β, samBeta_def, hj]];
          rw [hs j hj]] <;> ring)
    linarith [hid u, show (‖diagCLM lam u‖ - β 0) ^ 2 / (2 * β 0) = 0 by
      simp [β, norm_diagCLM_of_support_lam hlam_pos hnu hs]]
private lemma rayleigh_single_zero_stationary [NeZero d] {lam : Fin d → ℝ} (hlam_anti : Antitone
    lam) (hlam_pos : ∀ k, 0 < lam k) {η ρ : ℝ} (hρ : 0 < ρ) (hη_pos : 0 < η) (hη_lt : η < 1 / (2 *
    lam 0)) {u : EuclideanSpace ℝ (Fin d)} {i : Fin d} (hnu : ‖u‖ = samBeta lam η ρ i / lam i)
    (hsupp : ∀ j : Fin d, lam j ≠ lam i → u j = 0) (hgrad : gradient (samPotential lam η ρ) u = 0)
    (hli : lam i ≠ lam 0) : ⟪EuclideanSpace.single 0 1, TauCeti.hessianOperator (samPotential lam η
    ρ) u (EuclideanSpace.single 0 1)⟫_ℝ = (lam 0) ^ 2 * (1 / samBeta lam η ρ 0 - 1 / samBeta lam η ρ
    i) ∧ (lam 0) ^ 2 * (1 / samBeta lam η ρ 0 - 1 / samBeta lam η ρ i) < 0 := by
  have hb0 := samBeta_pos hlam_anti hρ hη_pos hη_lt (hlam_pos 0)
  have hbi := samBeta_pos hlam_anti hρ hη_pos hη_lt (hlam_pos i)
  obtain ⟨huhat_eq, huhat_norm, hgrad'⟩ :=
    stationary_unit_repr hlam_anti hlam_pos hρ hη_pos hη_lt hnu hgrad
  have hH := hessianOperator_samPotential_stationary hlam_anti hlam_pos hρ hη_pos hη_lt huhat_norm
    hgrad'; rw [huhat_eq] at hH
  have hbi_lt := (samBeta_lt_iff hlam_anti (fun k ↦ (hlam_pos k).le) (hlam_pos 0) hρ hη_pos
    hη_lt i 0).mpr (lt_of_le_of_ne (hlam_anti (Fin.zero_le i)) hli)
  refine ⟨?_, mul_neg_of_pos_of_neg (sq_pos_of_pos (hlam_pos 0))
    (sub_neg.mpr ((one_div_lt_one_div hb0 hbi).mpr hbi_lt))⟩
  rw [hH]; simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, EuclideanSpace.inner_single_right,
    show ((lam i / samBeta lam η ρ i) • u) 0 = 0 by simp [hsupp 0 (Ne.symm hli)], starRingEnd_apply,
    star_zero, zero_smul, smul_zero, add_zero, diagCLM_single, one_mul, mul_one, hbi_lt.ne',
    ↓reduceIte, EuclideanSpace.single, PiLp.single_apply, star_one]
/-- Nonzero stationary points with PSD Hessian coincide with `samMinimaSet`. -/
theorem stationary_psd_hessian_samPotential_iff [NeZero d] {lam : Fin d → ℝ} (hlam_anti : Antitone
    lam) (hlam_pos : ∀ i, 0 < lam i) {η ρ : ℝ} (hρ : 0 < ρ) (hη_pos : 0 < η) (hη_lt : η < 1 / (2 *
    lam 0)) {u : EuclideanSpace ℝ (Fin d)} (hu : u ≠ 0) : (gradient (samPotential lam η ρ) u = 0 ∧ ∀
    x, 0 ≤ ⟪x, TauCeti.hessianOperator (samPotential lam η ρ) u x⟫_ℝ) ↔ u ∈ samMinimaSet lam η ρ :=
  by
  have hlam_nn : ∀ i, 0 ≤ lam i := fun i ↦ (hlam_pos i).le; rw [mem_samMinimaSet_iff]; constructor
  · rintro ⟨hgrad, hpsd⟩; obtain ⟨i, hnu, hsupp⟩ := (gradient_samPotential_eq_zero_iff_coord
      hlam_anti hlam_pos hρ hη_pos hη_lt hu).mp hgrad; by_cases hli : lam i = lam 0
    · exact ⟨by rwa [← hli, ← show samBeta lam η ρ i = samBeta lam η ρ 0 by
        simp [samBeta_def, hli]], fun j hj ↦ hsupp j (by rwa [hli])⟩
    · obtain ⟨_, _⟩ := rayleigh_single_zero_stationary hlam_anti hlam_pos hρ hη_pos hη_lt hnu hsupp
        hgrad hli; linarith [hpsd (EuclideanSpace.single 0 1)]
  · rintro ⟨hnu, hsupp⟩
    have hgrad := (gradient_samPotential_eq_zero_iff_coord hlam_anti hlam_pos hρ hη_pos hη_lt
      hu).mpr ⟨0, hnu, hsupp⟩
    obtain ⟨huhat_eq, huhat_norm, hgrad'⟩ :=
      stationary_unit_repr hlam_anti hlam_pos hρ hη_pos hη_lt hnu hgrad
    have hH := hessianOperator_samPotential_stationary hlam_anti hlam_pos hρ hη_pos hη_lt huhat_norm
      hgrad'; rw [huhat_eq] at hH; refine ⟨hgrad, fun x ↦ ?_⟩
    rw [hH, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      inner_add_right, inner_smul_right, inner_smul_right, real_inner_comm x _, ← sq,
      inner_diagCLM_right]
    have hs_nn : 0 ≤ ∑ j : Fin d, (if samBeta lam η ρ j = samBeta lam η ρ 0 then 0 else (lam j) ^ 2
        * (1 / samBeta lam η ρ j - 1 / samBeta lam η ρ 0)) * x j * x j :=
      Finset.sum_nonneg fun j _ ↦ by
        split_ifs
        · simp
        · rw [mul_assoc]; exact mul_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr
            (one_div_le_one_div_of_le (samBeta_pos hlam_anti hρ hη_pos hη_lt (hlam_pos j))
              (samBeta_antitone hlam_anti hlam_nn (hlam_pos 0) hρ hη_pos hη_lt (Fin.zero_le j)))))
            (mul_self_nonneg _)
    have hb0 := samBeta_pos hlam_anti hρ hη_pos hη_lt (hlam_pos 0)
    linarith [show 0 ≤ (lam 0) ^ 2 / samBeta lam η ρ 0 * ⟪x, (lam 0 / samBeta lam η ρ 0) • u⟫_ℝ ^ 2
      by positivity]
private lemma not_isLocalMin_at_zero [NeZero d] {lam : Fin d → ℝ} (hlam0 : 0 < lam 0) {η ρ r : ℝ}
    (hr : 0 < r) (hball : ∀ y : EuclideanSpace ℝ (Fin d), dist y 0 < r → samPotential lam η ρ 0 ≤
    samPotential lam η ρ y) : False := by
  let c := samPotentialDiag lam η ρ 0; let t := min (r / 2) (lam 0 / (|c| + 1))
  have ht : 0 < t := lt_min (by linarith) (div_pos hlam0 (by positivity))
  have hge := hball (t • EuclideanSpace.single 0 1) (by
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht, norm_single_eq, abs_one,
      mul_one]; exact (min_le_left _ _).trans_lt (by linarith))
  rw [samPotential_zero, samPotential_single_zero, abs_of_pos ht, abs_of_pos hlam0] at hge
  have hlt3 : |c| * (lam 0 / (|c| + 1)) < lam 0 := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith [abs_nonneg c]
  have := mul_le_mul_of_nonneg_left (min_le_right (r / 2) (lam 0 / (|c| + 1))) (abs_nonneg c)
  nlinarith [le_abs_self c, abs_nonneg c]
private lemma not_isLocalMin_nonmin_stationary [NeZero d] {lam : Fin d → ℝ} (hlam_anti : Antitone
    lam) (hlam_pos : ∀ i, 0 < lam i) {η ρ r : ℝ} (hρ : 0 < ρ) (hη_pos : 0 < η) (hη_lt : η < 1 / (2 *
    lam 0)) (hr : 0 < r) {u : EuclideanSpace ℝ (Fin d)} {i : Fin d} (hnu : ‖u‖ = samBeta lam η ρ i /
    lam i) (hsupp : ∀ j, lam j ≠ lam i → u j = 0) (hli : lam i ≠ lam 0) (hball : ∀ y :
    EuclideanSpace ℝ (Fin d), dist y u < r → samPotential lam η ρ u ≤ samPotential lam η ρ y) :
    False := by
  let β := samBeta lam η ρ; let e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single 0 1
  have hlam0 := hlam_pos 0; have hb0 := samBeta_pos hlam_anti hρ hη_pos hη_lt hlam0
  have hbi := samBeta_pos hlam_anti hρ hη_pos hη_lt (hlam_pos i)
  have hbi_lt := (samBeta_lt_iff hlam_anti (fun k ↦ (hlam_pos k).le) hlam0 hρ hη_pos hη_lt i
    0).mpr (lt_of_le_of_ne (hlam_anti (Fin.zero_le i)) hli)
  have hu0 : u 0 = 0 := hsupp 0 (Ne.symm hli)
  have hnv_u := norm_diagCLM_of_support_lam hlam_pos hnu hsupp
  let t := min (r / 2) ((β 0 - β i) / (2 * lam 0))
  have ht : 0 < t := lt_min (by linarith) (div_pos (sub_pos.mpr hbi_lt) (mul_pos two_pos hlam0))
  have hge := hball (u + t • e0) (by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht,
      norm_single_eq, abs_one, mul_one]; exact (min_le_left _ _).trans_lt (by linarith))
  let s := lam 0 * t; have hs_pos : 0 < s := mul_pos hlam0 ht
  have hs_lt : s < β 0 - β i := by
    have hm := mul_le_mul_of_nonneg_left (min_le_right (r / 2) ((β 0 - β i) / (2 * lam 0))) hlam0.le
    rw [show lam 0 * ((β 0 - β i) / (2 * lam 0)) = (β 0 - β i) / 2 by field_simp [hlam0.ne']] at hm
    linarith [sub_pos.mpr hbi_lt]
  have hq : (1 / 2 : ℝ) * ⟪u + t • e0, samPotentialOp lam η ρ (u + t • e0)⟫_ℝ - (1 / 2 : ℝ) * ⟪u,
      samPotentialOp lam η ρ u⟫_ℝ = s ^ 2 / (2 * β 0) := by
    rw [samPotentialOp_def, inner_diagCLM_right, inner_diagCLM_right, ← mul_sub,
      ← Finset.sum_sub_distrib, Finset.sum_eq_single 0 (fun j _ hj ↦ by simp [e0,
        EuclideanSpace.single, Ne.symm hj]) (by simp)]
    simp [β, hu0, e0, EuclideanSpace.single, samPotentialDiag_eq_div_samBeta (mul_pos hη_pos hρ).ne'
      (two_sub_eta_lam_pos hlam_anti hη_pos hη_lt hlam0 0).ne' hlam0.ne']; dsimp [s]; ring
  have hn : ‖diagCLM lam (u + t • e0)‖ ^ 2 = (β i) ^ 2 + s ^ 2 := by
    rw [norm_diagCLM_sq, ← show ∑ j : Fin d, (lam j) ^ 2 * (u j) ^ 2 = (β i) ^ 2 from by
        rw [← norm_diagCLM_sq, hnv_u], ← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib,
      Finset.sum_eq_single 0 (fun j _ hj ↦ by simp [e0, EuclideanSpace.single, Ne.symm hj])
        (by simp)]; simp [hu0, e0, EuclideanSpace.single]; dsimp [s]; ring
  set R := ‖diagCLM lam (u + t • e0)‖
  have hR_lt : R < β i + s := (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mp (by rw [hn]; nlinarith)
  have hR_gt : β i < R := (sq_lt_sq₀ hbi.le (norm_nonneg _)).mp (by rw [hn]; nlinarith)
  have hdiv : s ^ 2 / (2 * β 0) < R - β i := (div_lt_iff₀ (by positivity : 0 < 2 * β 0)).mpr <|
    (show (R - β i) * (R + β i) = s ^ 2 by nlinarith).symm ▸ mul_lt_mul_of_pos_left (by linarith)
      (sub_pos.mpr hR_gt)
  rw [samPotential_def, samPotential_def, hnv_u] at hge; linarith
/-- Local minima of `samPotential` coincide with `samMinimaSet` (no spurious local minima). -/
theorem isLocalMin_samPotential_iff [NeZero d] {lam : Fin d → ℝ} (hlam_anti : Antitone lam)
    (hlam_pos : ∀ i, 0 < lam i) {η ρ : ℝ} (hρ : 0 < ρ) (hη_pos : 0 < η) (hη_lt : η < 1 / (2 * lam
    0)) (u : EuclideanSpace ℝ (Fin d)) : IsLocalMin (samPotential lam η ρ) u ↔ u ∈ samMinimaSet lam
    η ρ := by
  have hmin := min_samPotential_eq_neg_half_samBeta hlam_anti hlam_pos hρ hη_pos hη_lt
  refine ⟨fun hlmin ↦ ?_, fun huM ↦ Filter.Eventually.of_forall fun y ↦ by
    linarith [hmin.1 y, (hmin.2 u).mpr ((mem_samMinimaSet_iff lam η ρ u).mp huM)]⟩
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp hlmin
  obtain ⟨i, hnu, hsupp⟩ := (gradient_samPotential_eq_zero_iff_coord hlam_anti hlam_pos hρ hη_pos
    hη_lt (fun h0 ↦ not_isLocalMin_at_zero (hlam_pos 0) hr_pos (h0 ▸ hr))).mp
    (TauCeti.gradient_eq_zero_iff.mpr hlmin.fderiv_eq_zero)
  rw [mem_samMinimaSet_iff]; by_cases hli : lam i = lam 0
  · exact ⟨by rwa [← hli, ← show samBeta lam η ρ i = samBeta lam η ρ 0 by simp [samBeta_def, hli]],
      fun j hj ↦ hsupp j (by rwa [hli])⟩
  · exact False.elim (not_isLocalMin_nonmin_stationary hlam_anti hlam_pos hρ hη_pos hη_lt hr_pos hnu
      hsupp hli hr)
/-- When `d ≥ 2` and `λ_1 > λ_2`, `samMinimaSet` reduces to `{±(β_1 / λ_1) e_1}`. -/
theorem samMinimaSet_eq_pair_of_lt [NeZero d] {lam : Fin d → ℝ} (hd : 2 ≤ d) (hlam_anti : Antitone
    lam) (hlam_pos : ∀ i, 0 < lam i) (hlam_gap : lam ⟨1, by omega⟩ < lam 0) {η ρ : ℝ} (hρ : 0 < ρ)
    (hη_pos : 0 < η) (hη_lt : η < 1 / (2 * lam 0)) :
    samMinimaSet lam η ρ = {-(samBeta lam η ρ 0 / lam 0) • EuclideanSpace.single 0 1,
      (samBeta lam η ρ 0 / lam 0) • EuclideanSpace.single 0 1} := by
  have hc_pos := div_pos (samBeta_pos hlam_anti hρ hη_pos hη_lt (hlam_pos 0)) (hlam_pos 0)
  ext u; rw [mem_samMinimaSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]; constructor
  · rintro ⟨hnu, hsupp⟩; have hu_eq : u = (u 0) • EuclideanSpace.single 0 1 := by
      ext j; by_cases hj : j = 0; · subst hj; simp [EuclideanSpace.single]
      · simp [EuclideanSpace.single, Ne.symm hj, hsupp j (ne_of_lt ((hlam_anti (Fin.le_def.mpr
          (Nat.one_le_iff_ne_zero.mpr (Fin.val_ne_of_ne hj)))).trans_lt hlam_gap))]
    rw [hu_eq, norm_smul, Real.norm_eq_abs, norm_single_eq, abs_one, mul_one] at hnu
    rcases (abs_eq hc_pos.le).mp hnu with hpos | hneg <;> [right; left] <;> [rw [hu_eq, hpos];
      rw [hu_eq, hneg, neg_smul]]
  · rintro (rfl | rfl) <;> refine ⟨?_, fun j hj ↦ by
        simp [EuclideanSpace.single, show (0 : Fin d) ≠ j from fun h ↦ hj (h ▸ rfl)]⟩
    · rw [neg_smul, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos, norm_single_eq,
        abs_one, mul_one]
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos, norm_single_eq, abs_one, mul_one]
private lemma nonmin_stationary_index [NeZero d] {lam : Fin d → ℝ} (hd : 2 ≤ d) (hlam_anti :
    Antitone lam) (hlam_pos : ∀ k, 0 < lam k) (hlam_gap : lam ⟨1, by omega⟩ < lam 0) {η ρ : ℝ} (hρ :
    0 < ρ) (hη_pos : 0 < η) (hη_lt : η < 1 / (2 * lam 0)) {u : EuclideanSpace ℝ (Fin d)} (hu : u ≠
    0) (hgrad : gradient (samPotential lam η ρ) u = 0) (huM : u ∉ samMinimaSet lam η ρ) : ∃ i : Fin
    d, ‖u‖ = samBeta lam η ρ i / lam i ∧ (∀ j : Fin d, lam j ≠ lam i → u j = 0) ∧ lam i ≠ lam 0 ∧ i
    ≠ 0 ∧ samBeta lam η ρ i ≤ samBeta lam η ρ ⟨1, by omega⟩ ∧ samBeta lam η ρ ⟨1, by omega⟩ <
    samBeta lam η ρ 0 := by
  obtain ⟨i, hnu, hsupp⟩ := (gradient_samPotential_eq_zero_iff_coord hlam_anti hlam_pos hρ hη_pos
    hη_lt hu).mp hgrad
  have hli_ne : lam i ≠ lam 0 := fun hli ↦ huM ((mem_samMinimaSet_iff lam η ρ u).mpr
    ⟨by rwa [← hli, ← show samBeta lam η ρ i = samBeta lam η ρ 0 by simp [samBeta_def, hli]],
      fun j hj ↦ hsupp j (by rwa [hli])⟩)
  have hi_ne0 : i ≠ 0 := fun h ↦ hli_ne (h ▸ rfl); have hlam_nn : ∀ k, 0 ≤ lam k := fun k ↦
    (hlam_pos k).le
  exact ⟨i, hnu, hsupp, hli_ne, hi_ne0, samBeta_antitone hlam_anti hlam_nn (hlam_pos 0) hρ hη_pos
    hη_lt (Fin.le_def.mpr (Nat.one_le_iff_ne_zero.mpr (Fin.val_ne_of_ne hi_ne0))),
    (samBeta_lt_iff hlam_anti hlam_nn (hlam_pos 0) hρ hη_pos hη_lt ⟨1, by omega⟩ 0).mpr hlam_gap⟩
/-- At non-minimal stationary `u` (`d ≥ 2`, `λ_1 > λ_2`), `e_1` has Hessian Rayleigh quotient
`≤ λ_1² (1 / β_1 - 1 / β_2) < 0`. -/
theorem exists_unit_rayleigh_hessian_samPotential_le [NeZero d] {lam : Fin d → ℝ} (hd : 2 ≤ d)
    (hlam_anti : Antitone lam) (hlam_pos : ∀ k, 0 < lam k) (hlam_gap : lam ⟨1, by omega⟩ < lam 0) {η
    ρ : ℝ} (hρ : 0 < ρ) (hη_pos : 0 < η) (hη_lt : η < 1 / (2 * lam 0)) {u : EuclideanSpace ℝ (Fin
    d)} (hu : u ≠ 0) (hgrad : gradient (samPotential lam η ρ) u = 0) (huM : u ∉ samMinimaSet lam η
    ρ) : ‖(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin d))‖ = 1 ∧ ∃ i : Fin d,
    ⟪EuclideanSpace.single 0 1, TauCeti.hessianOperator (samPotential lam η ρ) u
    (EuclideanSpace.single 0 1)⟫_ℝ = (lam 0) ^ 2 * (1 / samBeta lam η ρ 0 - 1 / samBeta lam η ρ i) ∧
    (lam 0) ^ 2 * (1 / samBeta lam η ρ 0 - 1 / samBeta lam η ρ i) ≤ (lam 0) ^ 2 * (1 / samBeta lam η
    ρ 0 - 1 / samBeta lam η ρ ⟨1, by omega⟩) ∧ (lam 0) ^ 2 * (1 / samBeta lam η ρ 0 - 1 / samBeta
    lam η ρ ⟨1, by omega⟩) < 0 := by
  obtain ⟨i, hnu, hsupp, hli_ne, _, hbi_le_b1, hb1_lt_b0⟩ :=
    nonmin_stationary_index hd hlam_anti hlam_pos hlam_gap hρ hη_pos hη_lt hu hgrad huM
  refine ⟨by rw [norm_single_eq, abs_one], i,
    (rayleigh_single_zero_stationary hlam_anti hlam_pos hρ hη_pos hη_lt hnu hsupp hgrad hli_ne).1,
    mul_le_mul_of_nonneg_left (sub_le_sub_left (one_div_le_one_div_of_le
      (samBeta_pos hlam_anti hρ hη_pos hη_lt (hlam_pos i)) hbi_le_b1) _) (sq_nonneg _),
    mul_neg_of_pos_of_neg (sq_pos_of_pos (hlam_pos 0)) (sub_neg.mpr ((one_div_lt_one_div
      (samBeta_pos hlam_anti hρ hη_pos hη_lt (hlam_pos 0))
      (samBeta_pos hlam_anti hρ hη_pos hη_lt (hlam_pos ⟨1, by omega⟩))).mpr hb1_lt_b0))⟩
/-- Eigenvalue negative-curvature bound at non-minimal stationary points (`d ≥ 2`, `λ_1 > λ_2`). -/
theorem exists_neg_eigenvalue_hessianMatrix_samPotential_le [NeZero d] {lam : Fin d → ℝ} (hd : 2 ≤
    d) (hlam_anti : Antitone lam) (hlam_pos : ∀ k, 0 < lam k) (hlam_gap : lam ⟨1, by omega⟩ < lam 0)
    {η ρ : ℝ} (hρ : 0 < ρ) (hη_pos : 0 < η) (hη_lt : η < 1 / (2 * lam 0)) {u : EuclideanSpace ℝ (Fin
    d)} (hu : u ≠ 0) (hgrad : gradient (samPotential lam η ρ) u = 0) (huM : u ∉ samMinimaSet lam η
    ρ) (hH : (hessianMatrix (samPotential lam η ρ) u).IsHermitian) : ∃ k : Fin d, hH.eigenvalues k ≤
    (lam 0) ^ 2 * (1 / samBeta lam η ρ 0 - 1 / samBeta lam η ρ ⟨1, by omega⟩) ∧ (lam 0) ^ 2 * (1 /
    samBeta lam η ρ 0 - 1 / samBeta lam η ρ ⟨1, by omega⟩) < 0 := by
  obtain ⟨i, hnu, _, _, hi_ne0, hbi_le_b1, hb1_lt_b0⟩ :=
    nonmin_stationary_index hd hlam_anti hlam_pos hlam_gap hρ hη_pos hη_lt hu hgrad huM
  obtain ⟨huhat_eq, huhat_norm, hgrad'⟩ :=
    stationary_unit_repr hlam_anti hlam_pos hρ hη_pos hη_lt hnu hgrad
  have hH' : (hessianMatrix (samPotential lam η ρ) ((samBeta lam η ρ i / lam i) • ((lam i / samBeta
    lam η ρ i) • u))).IsHermitian := by rwa [huhat_eq]
  classical
  obtain ⟨k, _, hk⟩ := Multiset.mem_map.mp ((stationary_eigenvalues_multiset_eq
    hlam_anti hlam_pos hρ hη_pos hη_lt huhat_norm hgrad' hH').symm ▸ Multiset.mem_map_of_mem
    (statEig lam η ρ i) (Finset.mem_univ (0 : Fin d)))
  refine ⟨k, ?_, mul_neg_of_pos_of_neg (sq_pos_of_pos (hlam_pos 0)) (sub_neg.mpr
    ((one_div_lt_one_div (samBeta_pos hlam_anti hρ hη_pos hη_lt (hlam_pos 0))
      (samBeta_pos hlam_anti hρ hη_pos hη_lt (hlam_pos ⟨1, by omega⟩))).mpr hb1_lt_b0))⟩
  rw [show hH.eigenvalues k = hH'.eigenvalues k by congr 1; rw [huhat_eq], hk]
  simp only [statEig, Ne.symm hi_ne0, ↓reduceIte, (hbi_le_b1.trans_lt hb1_lt_b0).ne']
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left (one_div_le_one_div_of_le
    (samBeta_pos hlam_anti hρ hη_pos hη_lt (hlam_pos i)) hbi_le_b1) _) (sq_nonneg _)
/-- Counterexample showing `λ_1²` is needed: at `λ = (1/2, 1/4)`, `η = 1/10`, `ρ = 1`, all
eigenvalues of `∇² J((β_2/λ_2) e_2)` exceed `1/β_1 - 1/β_2`. -/
theorem remark_neg_eigenvalue_without_lam_sq_counterexample : ∃ (lam : Fin 2 → ℝ) (η ρ : ℝ) (u :
    EuclideanSpace ℝ (Fin 2)) (hH : (hessianMatrix (samPotential lam η ρ) u).IsHermitian), Antitone
    lam ∧ lam 1 < lam 0 ∧ (∀ j, 0 < lam j) ∧ 0 < ρ ∧ 0 < η ∧ η < 1 / (2 * lam 0) ∧ u ≠ 0 ∧ gradient
    (samPotential lam η ρ) u = 0 ∧ u ∉ samMinimaSet lam η ρ ∧ ∀ k : Fin 2, 1 / samBeta lam η ρ 0 - 1
    / samBeta lam η ρ 1 < hH.eigenvalues k := by
  let lam : Fin 2 → ℝ := ![1 / 2, 1 / 4]; let η : ℝ := 1 / 10; let ρ : ℝ := 1
  let uhat : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let u : EuclideanSpace ℝ (Fin 2) := (samBeta lam η ρ 1 / lam 1) • uhat
  have hanti := fin2_antitone (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)
  have hpos := fin2_pos (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 4)
  have hgap : lam 1 < lam 0 := by simp [lam]; norm_num
  have hη_lt : η < 1 / (2 * lam 0) := by simp [lam, η]; norm_num
  have huhat : ‖uhat‖ = 1 := by rw [norm_single_eq, abs_one]
  have hc_pos := div_pos (samBeta_pos hanti one_pos (by norm_num) hη_lt (hpos 1)) (hpos 1)
  have ⟨hnu, hu_ne⟩ := norm_smul_unit_eq huhat hc_pos
  have hgrad : gradient (samPotential lam η ρ) u = 0 :=
    (gradient_samPotential_eq_zero_iff_coord hanti hpos one_pos (by norm_num) hη_lt hu_ne).mpr ⟨1,
      hnu, fun j hj ↦ by fin_cases j <;> [simp [uhat, EuclideanSpace.single]; exact absurd rfl hj]⟩
  have huM : u ∉ samMinimaSet lam η ρ := by
    rw [mem_samMinimaSet_iff]; rintro ⟨_, hsupp⟩; have h1 := hsupp 1 hgap.ne
    simp only [u, uhat, PiLp.smul_apply, EuclideanSpace.single, PiLp.single_apply, ↓reduceIte,
      smul_eq_mul, mul_one] at h1; linarith [hc_pos]
  have hH := isHermitian_hessianMatrix_samPotential (fun j ↦ (hpos j).ne') η ρ hu_ne
  refine ⟨lam, η, ρ, u, hH, hanti, hgap, hpos, one_pos, by norm_num, hη_lt, hu_ne, hgrad, huM,
    fun k ↦ ?_⟩; classical
  obtain ⟨j, _, hj_eq⟩ := Multiset.mem_map.mp ((stationary_eigenvalues_multiset_eq hanti hpos
    one_pos (by norm_num) hη_lt huhat hgrad hH) ▸ Multiset.mem_map_of_mem _ (Finset.mem_univ k))
  have hb01 : samBeta lam η ρ 0 = 1 / 78 ∧ samBeta lam η ρ 1 = 1 / 316 := by
    rw [samBeta_def, samBeta_def]; simp [lam, η, ρ]; norm_num
  rw [← hj_eq]; rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
  · dsimp only [statEig]
    rw [ite_eq_right (by decide), ite_eq_right (by rw [hb01.1, hb01.2]; norm_num), hb01.1, hb01.2]
    simp only [Matrix.cons_val_zero]; norm_num
  · have hj' : j' = 0 := Subsingleton.elim _ _; subst hj'
    dsimp only [statEig]; rw [ite_eq_left (by decide), hb01.1, hb01.2]
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]; norm_num
end MinimaRemark
section BreakawayBound
variable {d : ℕ}
/-- Supremum `max_{‖Λ w‖ ≤ b, s ∈ {-1, 1}} J(s w)` of `samPotential` on `{w : ‖Λ w‖ ≤ b}`. -/
noncomputable def maxBallPotential [NeZero d] (lam : Fin d → ℝ) (η ρ : ℝ) : ℝ :=
  sSup {y : ℝ | ∃ (w : EuclideanSpace ℝ (Fin d)) (s : ℝ),
    ‖diagCLM lam w‖ ≤ samBallRadius lam η ρ ∧ (s = -1 ∨ s = 1) ∧ samPotential lam η ρ (s • w) = y}
/-- Definitional expansion of `maxBallPotential`. -/
theorem maxBallPotential_def [NeZero d] (lam : Fin d → ℝ) (η ρ : ℝ) : maxBallPotential lam η ρ =
    sSup {y : ℝ | ∃ (w : EuclideanSpace ℝ (Fin d)) (s : ℝ), ‖diagCLM lam w‖ ≤ samBallRadius lam η ρ
    ∧ (s = -1 ∨ s = 1) ∧ samPotential lam η ρ (s • w) = y} := by rw [maxBallPotential]
/-- Global infimum `min_u J(u)` of `samPotential`. -/
noncomputable def minPotential (lam : Fin d → ℝ) (η ρ : ℝ) : ℝ :=
  sInf (Set.range (samPotential lam η ρ))
/-- Definitional expansion of `minPotential`. -/
theorem minPotential_def (lam : Fin d → ℝ) (η ρ : ℝ) : minPotential lam η ρ = sInf (Set.range
    (samPotential lam η ρ)) := by rw [minPotential]
/-- Evaluation `minPotential lam η ρ = -(β_1 / 2)`. -/
theorem minPotential_eq [NeZero d] {lam : Fin d → ℝ} (hlam_anti : Antitone lam) (hlam_pos : ∀ i, 0 <
    lam i) {η ρ : ℝ} (hρ : 0 < ρ) (hη_pos : 0 < η) (hη_lt : η < 1 / (2 * lam 0)) : minPotential lam
    η ρ = -(samBeta lam η ρ 0 / 2) := by
  rw [minPotential_def]; have hmin := min_samPotential_eq_neg_half_samBeta hlam_anti hlam_pos hρ
    hη_pos hη_lt
  refine IsLeast.csInf_eq ⟨⟨(samBeta lam η ρ 0 / lam 0) • EuclideanSpace.single 0 1,
    (hmin.2 _).mpr ⟨by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (samBeta_pos hlam_anti
      hρ hη_pos hη_lt (hlam_pos 0)) (hlam_pos 0)), norm_single_eq, abs_one, mul_one], fun j hj ↦ by
      simp [EuclideanSpace.single, show (0 : Fin d) ≠ j from fun h ↦ hj (h ▸ rfl)]⟩⟩,
    fun y ⟨u, hu⟩ ↦ hu ▸ hmin.1 u⟩
private lemma isGreatest_maxBallPotential_set [NeZero d] {lam : Fin d → ℝ} (hlam_anti : Antitone
    lam) (hlam_pos : ∀ i, 0 < lam i) {η ρ : ℝ} (hρ : 0 < ρ) (hη_pos : 0 < η) (hη_lt : η < 1 / (2 *
    lam 0)) : IsGreatest {y : ℝ | ∃ (w : EuclideanSpace ℝ (Fin d)) (s : ℝ), ‖diagCLM lam w‖ ≤
    samBallRadius lam η ρ ∧ (s = -1 ∨ s = 1) ∧ samPotential lam η ρ (s • w) = y} (max 0
    ((samBallRadius lam η ρ) ^ 2 / (2 * samBeta lam η ρ ⟨d - 1, Nat.sub_lt (NeZero.pos d)
    Nat.one_pos⟩) - samBallRadius lam η ρ)) := by
  let β := samBeta lam η ρ; let b := samBallRadius lam η ρ
  let last : Fin d := ⟨d - 1, Nat.sub_lt (NeZero.pos d) Nat.one_pos⟩
  have hlam_ne : ∀ i, lam i ≠ 0 := fun i ↦ (hlam_pos i).ne'; have hηρ := (mul_pos hη_pos hρ).ne'
  have h2 : ∀ i, 2 - η * lam i ≠ 0 := fun i ↦
    (two_sub_eta_lam_pos hlam_anti hη_pos hη_lt (hlam_pos 0) i).ne'
  have hb_pos := samBallRadius_pos (hlam_pos 0) hρ hη_pos
  have hbl_pos := samBeta_pos hlam_anti hρ hη_pos hη_lt (hlam_pos last); refine ⟨?_, ?_⟩
  · rcases le_total (b ^ 2 / (2 * β last) - b) 0 with hle | hge
    · exact (max_eq_left hle).symm ▸ ⟨0, 1, by simpa [b] using hb_pos.le, Or.inr rfl, by simp⟩
    · rw [max_eq_right hge]
      let w : EuclideanSpace ℝ (Fin d) := (b / lam last) • EuclideanSpace.single last 1
      have hw : ‖diagCLM lam w‖ = b := by
        rw [show diagCLM lam w = EuclideanSpace.single last b by ext j; simp only [w, diagCLM_apply,
          PiLp.smul_apply, EuclideanSpace.single, PiLp.single_apply, smul_eq_mul]; split_ifs with hj
          <;> [(subst hj; field_simp [hlam_ne last]); ring], norm_single_eq, abs_of_pos hb_pos]
      refine ⟨w, 1, hw.le, Or.inr rfl, ?_⟩
      rw [one_smul, samPotential_eq_sum hηρ h2 hlam_ne w, ← norm_diagCLM_sq, Real.sqrt_sq
        (norm_nonneg _), hw, Finset.sum_eq_single last (fun j _ hj ↦ by simp [w,
          EuclideanSpace.single, Ne.symm hj]) (by simp)]
      simp [β, w, EuclideanSpace.single]; field_simp [hlam_ne last, hbl_pos.ne']
  · rintro y ⟨w, s, hw_le, hs, rfl⟩
    rw [show samPotential lam η ρ (s • w) = samPotential lam η ρ w by rcases hs with rfl | rfl <;>
      simp, samPotential_eq_sum hηρ h2 hlam_ne w, ← norm_diagCLM_sq, Real.sqrt_sq (norm_nonneg _)]
    set z := ‖diagCLM lam w‖
    have hsum : ∑ i : Fin d, (lam i) ^ 2 * (w i) ^ 2 / β i ≤ z ^ 2 / β last := by
      rw [show z ^ 2 = ∑ i : Fin d, (lam i) ^ 2 * (w i) ^ 2 from norm_diagCLM_sq lam w,
        Finset.sum_div]
      exact Finset.sum_le_sum fun i _ ↦ div_le_div_of_nonneg_left (by positivity) hbl_pos
        (samBeta_antitone hlam_anti (fun k ↦ (hlam_pos k).le) (hlam_pos 0) hρ hη_pos hη_lt
          (Fin.le_def.mpr (Nat.le_sub_one_of_lt i.isLt)))
    have hq : (1 / 2 : ℝ) * ∑ i : Fin d, (lam i) ^ 2 * (w i) ^ 2 / β i - z ≤
        z * (z / (2 * β last) - 1) := by
      have h1 := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 1 / 2)
      have h2 : (1 / 2 : ℝ) * (z ^ 2 / β last) - z = z * (z / (2 * β last) - 1) := by ring
      linarith
    refine hq.trans ?_; by_cases hz : z / (2 * β last) - 1 ≤ 0
    · exact (mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) hz).trans (le_max_left _ _)
    · push Not at hz; exact ((mul_le_mul hw_le (by gcongr : z / (2 * β last) - 1 ≤ b / (2 * β last)
        - 1) hz.le hb_pos.le).trans_eq (by ring)).trans (le_max_right _ _)
/-- Exact evaluation `maxBallPotential = max 0 (b² / (2 β_d) - b)`. -/
theorem maxBallPotential_eq [NeZero d] {lam : Fin d → ℝ} (hlam_anti : Antitone lam) (hlam_pos : ∀ i,
    0 < lam i) {η ρ : ℝ} (hρ : 0 < ρ) (hη_pos : 0 < η) (hη_lt : η < 1 / (2 * lam 0)) :
    maxBallPotential lam η ρ = max 0 ((samBallRadius lam η ρ) ^ 2 / (2 * samBeta lam η ρ ⟨d - 1,
    Nat.sub_lt (NeZero.pos d) Nat.one_pos⟩) - samBallRadius lam η ρ) := maxBallPotential_def lam η ρ
  ▸ (isGreatest_maxBallPotential_set hlam_anti hlam_pos hρ hη_pos hη_lt).csSup_eq
/-- Potential-gap bound `maxBallPotential - minPotential ≤ 2 β_1² / β_d`. -/
theorem maxBallPotential_sub_minPotential_le [NeZero d] {lam : Fin d → ℝ} (hlam_anti : Antitone lam)
    (hlam_pos : ∀ i, 0 < lam i) {η ρ : ℝ} (hρ : 0 < ρ) (hη_pos : 0 < η) (hη_lt : η < 1 / (2 * lam
    0)) : maxBallPotential lam η ρ - minPotential lam η ρ ≤ 2 * (samBeta lam η ρ 0) ^ 2 / samBeta
    lam η ρ ⟨d - 1, Nat.sub_lt (NeZero.pos d) Nat.one_pos⟩ := by
  let last : Fin d := ⟨d - 1, Nat.sub_lt (NeZero.pos d) Nat.one_pos⟩
  have hb0 := samBeta_pos hlam_anti hρ hη_pos hη_lt (hlam_pos 0)
  have hbl := samBeta_pos hlam_anti hρ hη_pos hη_lt (hlam_pos last)
  have hbl_le_b0 := samBeta_antitone hlam_anti (fun i ↦ (hlam_pos i).le) (hlam_pos 0) hρ hη_pos
    hη_lt (Fin.zero_le last)
  have hb_lt : samBallRadius lam η ρ < 2 * samBeta lam η ρ 0 := by
    rw [samBallRadius_eq_mul_samBeta ρ (two_sub_eta_lam_pos hlam_anti hη_pos hη_lt (hlam_pos 0)
      0).ne']; nlinarith [mul_pos hη_pos (hlam_pos 0)]
  rw [maxBallPotential_eq hlam_anti hlam_pos hρ hη_pos hη_lt,
    minPotential_eq hlam_anti hlam_pos hρ hη_pos hη_lt]
  rcases le_total ((samBallRadius lam η ρ) ^ 2 / (2 * samBeta lam η ρ last) - samBallRadius lam η ρ)
      0 with hle | hge
  · rw [max_eq_left hle, zero_sub, neg_neg, div_le_div_iff₀ (by norm_num) hbl]; nlinarith
  · rw [max_eq_right hge]
    have := samBeta_zero_lt_samBallRadius hlam_anti (hlam_pos 0) hρ hη_pos hη_lt
    have hsq : (samBallRadius lam η ρ) ^ 2 ≤ 4 * (samBeta lam η ρ 0) ^ 2 := by
      nlinarith [samBallRadius_pos (hlam_pos 0) hρ hη_pos]
    linarith [(div_le_div_iff₀ (by positivity) hbl).mpr (by nlinarith : (samBallRadius lam η ρ) ^ 2
      * samBeta lam η ρ last ≤ 2 * (samBeta lam η ρ 0) ^ 2 * (2 * samBeta lam η ρ last))]
private lemma samPotential_succ_sub_le_of_norm_ge [NeZero d] {lam : Fin d → ℝ} (hlam_anti : Antitone
    lam) (hlam_pos : ∀ i, 0 < lam i) {η ρ ε : ℝ} (hρ : 0 < ρ) (hη_pos : 0 < η) (hη_lt : η < 1 / (2 *
    lam 0)) (hε : 0 < ε) (w₀ : EuclideanSpace ℝ (Fin d)) {t : ℕ} (hvt : (1 + ε) * samBeta lam η ρ 0
    ≤ ‖diagCLM lam (samIter (quadLoss lam) η ρ w₀ t)‖) : samPotential lam η ρ (samAltSeq (samIter
    (quadLoss lam) η ρ w₀) (t + 1)) - samPotential lam η ρ (samAltSeq (samIter (quadLoss lam) η ρ
    w₀) t) ≤ -(η * ε ^ 2 * lam 0 * samBeta lam η ρ 0 / 2) := by
  let β := samBeta lam η ρ; have hb0 := samBeta_pos hlam_anti hρ hη_pos hη_lt (hlam_pos 0)
  have hlam0 := hlam_pos 0; have h1e : 0 < 1 + ε := by linarith
  set w := samIter (quadLoss lam) η ρ w₀; set v := diagCLM lam (w t)
  have hstep := samPotential_succ_sub_le hlam_anti hlam_pos hρ hη_pos hη_lt w₀ t
  rw [norm_diagCLM_samAltSeq] at hstep
  have hterm : ∀ i : Fin d, η * (ε / (1 + ε)) ^ 2 * (lam 0 / (2 * β 0)) * (v i) ^ 2 ≤ (1 / (2 *
      ρ)) * ((samAltSeq w t i) ^ 2 * (1 - β i / ‖v‖) ^ 2 * (2 - η * lam i) ^ 2 * lam i) := by
    intro i; have hbi := samBeta_pos hlam_anti hρ hη_pos hη_lt (hlam_pos i)
    have hd2i := two_sub_eta_lam_pos hlam_anti hη_pos hη_lt hlam0 i
    have hvi : (samAltSeq w t i) ^ 2 = (v i) ^ 2 / (lam i) ^ 2 := by
      rw [samAltSeq_apply, mul_pow,
        show ((-1 : ℝ) ^ t) ^ 2 = 1 by rw [← pow_mul, mul_comm, pow_mul]; norm_num,
        one_mul, diagCLM_apply]
      field_simp [(hlam_pos i).ne']
    have hrat : lam 0 / β 0 ≤ lam i / β i := by
      have hr : ∀ j, 0 < 2 - η * lam j → lam j / β j = (2 - η * lam j) / (η * ρ * lam j) :=
        fun j hj ↦ by rw [show β j = _ from samBeta_def lam η ρ j]; field_simp [(hlam_pos j).ne',
          hη_pos.ne', hρ.ne', hj.ne']
      rw [hr 0 (two_sub_eta_lam_pos hlam_anti hη_pos hη_lt hlam0 0), hr i hd2i, div_le_div_iff₀
        (mul_pos (mul_pos hη_pos hρ) hlam0) (mul_pos (mul_pos hη_pos hρ) (hlam_pos i))]
      nlinarith [hlam_anti (Fin.zero_le i), mul_pos hη_pos hρ]
    have hfr : β i / ‖v‖ ≤ 1 / (1 + ε) := (div_le_div₀ hb0.le (samBeta_antitone hlam_anti
      (fun k ↦ (hlam_pos k).le) hlam0 hρ hη_pos hη_lt (Fin.zero_le i)) (mul_pos h1e hb0)
      hvt).trans_eq (by field_simp [hb0.ne'])
    have heq : 1 - 1 / (1 + ε) = ε / (1 + ε) := by field_simp [h1e.ne']; ring
    have hsq : (ε / (1 + ε)) ^ 2 ≤ (1 - β i / ‖v‖) ^ 2 :=
      heq ▸ pow_le_pow_left₀ (by rw [heq]; positivity) (by linarith) 2
    have hfac := hrat.trans (le_mul_of_one_le_left (div_nonneg (hlam_pos i).le hbi.le)
      (by linarith [eta_mul_lam_lt_half hlam_anti hη_pos hη_lt hlam0 i] : 1 ≤ 2 - η * lam i))
    rw [hvi, show (1 / (2 * ρ)) * (((v i) ^ 2 / (lam i) ^ 2) * (1 - β i / ‖v‖) ^ 2 * (2 - η * lam
      i) ^ 2 * lam i) = (η / 2) * (v i) ^ 2 * ((1 - β i / ‖v‖) ^ 2 * ((2 - η * lam i) * (lam i /
      β i))) by rw [show β i = _ from samBeta_def lam η ρ i]; field_simp [hρ.ne', (hlam_pos i).ne',
      hd2i.ne', hη_pos.ne']]
    exact (show η * (ε / (1 + ε)) ^ 2 * (lam 0 / (2 * β 0)) * (v i) ^ 2 = (η / 2) * (v i) ^ 2 *
      ((ε / (1 + ε)) ^ 2 * (lam 0 / β 0)) by ring).trans_le (mul_le_mul_of_nonneg_left (mul_le_mul
      hsq hfac (div_nonneg hlam0.le hb0.le) (by positivity)) (by positivity))
  have hsum : η * (ε / (1 + ε)) ^ 2 * (lam 0 / (2 * β 0)) * ‖v‖ ^ 2 ≤ (1 / (2 * ρ)) * ∑ i : Fin d,
      (samAltSeq w t i) ^ 2 * (1 - β i / ‖v‖) ^ 2 * (2 - η * lam i) ^ 2 * lam i := by
    rw [show ‖v‖ ^ 2 = ∑ i : Fin d, (v i) ^ 2 by rw [EuclideanSpace.norm_sq_eq]; simp
      [Real.norm_eq_abs, sq_abs], Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_le_sum fun i
      _ ↦ hterm i
  have hcon : η * ε ^ 2 * lam 0 * β 0 / 2 ≤ η * (ε / (1 + ε)) ^ 2 * (lam 0 / (2 * β 0)) * ‖v‖ ^ 2
      := (show η * ε ^ 2 * lam 0 * β 0 / 2 = η * (ε / (1 + ε)) ^ 2 * (lam 0 / (2 * β 0)) * ((1 + ε)
      * β 0) ^ 2 by field_simp [h1e.ne', hb0.ne']).trans_le (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hvt 2) (by positivity))
  linarith
private lemma sum_Icc_sub_succ (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) : ∑ t ∈ Finset.Icc a b, (f t - f
    (t + 1)) = f a - f (b + 1) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ k hak ih => rw [Finset.sum_Icc_succ_top (Nat.le_succ_of_le hak), ih]; ring
/-- Finite-horizon visit bound for `‖v_t‖ ≥ (1 + ε) β_1` after entering `{v : ‖v‖ ≤ b}`. -/
theorem card_filter_Icc_norm_ge_one_add_mul_samBeta_le [NeZero d] {lam : Fin d → ℝ} (hlam_anti :
    Antitone lam) (hlam_pos : ∀ i, 0 < lam i) {η ρ ε : ℝ} (hρ : 0 < ρ) (hη_pos : 0 < η) (hη_lt : η <
    1 / (2 * lam 0)) (hε : 0 < ε) {v₀ : EuclideanSpace ℝ (Fin d)} {T₀ : ℕ} (hv₀ : ‖samGradIter lam η
    ρ v₀ T₀‖ ≤ samBallRadius lam η ρ) (N : ℕ) : (((Finset.Icc T₀ N).filter fun t ↦ (1 + ε) * samBeta
    lam η ρ 0 ≤ ‖samGradIter lam η ρ v₀ t‖).card : ℝ) ≤ (2 / (η * ε ^ 2 * lam 0 * samBeta lam η ρ
    0)) * (maxBallPotential lam η ρ - minPotential lam η ρ) ∧ (2 / (η * ε ^ 2 * lam 0 * samBeta lam
    η ρ 0)) * (maxBallPotential lam η ρ - minPotential lam η ρ) ≤ 4 * samBeta lam η ρ 0 / (η * ε ^ 2
    * lam 0 * samBeta lam η ρ ⟨d - 1, Nat.sub_lt (NeZero.pos d) Nat.one_pos⟩) := by
  let last : Fin d := ⟨d - 1, Nat.sub_lt (NeZero.pos d) Nat.one_pos⟩
  have hb0 := samBeta_pos hlam_anti hρ hη_pos hη_lt (hlam_pos 0); have hlam0 := hlam_pos 0
  have hbl := samBeta_pos hlam_anti hρ hη_pos hη_lt (hlam_pos last)
  have hden : 0 < η * ε ^ 2 * lam 0 * samBeta lam η ρ 0 := by positivity
  refine ⟨?_, (mul_le_mul_of_nonneg_left (maxBallPotential_sub_minPotential_le hlam_anti hlam_pos hρ
    hη_pos hη_lt) (div_nonneg two_pos.le hden.le)).trans_eq (by
      change (2 / (η * ε ^ 2 * lam 0 * samBeta lam η ρ 0)) * (2 * (samBeta lam η ρ 0) ^ 2 / samBeta
        lam η ρ last) = 4 * samBeta lam η ρ 0 / (η * ε ^ 2 * lam 0 * samBeta lam η ρ last)
      field_simp [hη_pos.ne', hε.ne', hlam0.ne', hb0.ne', hbl.ne']; ring)⟩
  let w₀ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i ↦ v₀ i / lam i
  have hconj : ∀ t, diagCLM lam (samIter (quadLoss lam) η ρ w₀ t) = samGradIter lam η ρ v₀ t :=
    fun t ↦ by rw [diagCLM_samIter_quadLoss]; congr 1; ext i; rw [diagCLM_apply]; exact
      mul_div_cancel₀ (v₀ i) (hlam_pos i).ne'
  let Jt : ℕ → ℝ := fun t ↦ samPotential lam η ρ (samAltSeq (samIter (quadLoss lam) η ρ w₀) t)
  have hJt := samPotential_samAltSeq_antitone hlam_anti hlam_pos hρ hη_pos hη_lt w₀
  by_cases hTN : T₀ ≤ N
  · let S := (Finset.Icc T₀ N).filter fun t ↦
      (1 + ε) * samBeta lam η ρ 0 ≤ ‖samGradIter lam η ρ v₀ t‖
    have hsum_S : (S.card : ℝ) * (η * ε ^ 2 * lam 0 * samBeta lam η ρ 0 / 2) ≤ ∑ t ∈ S, (Jt t - Jt
        (t + 1)) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]; refine Finset.sum_le_sum fun t ht ↦ ?_
      have := samPotential_succ_sub_le_of_norm_ge hlam_anti hlam_pos hρ hη_pos hη_lt hε w₀
        (hconj t ▸ (Finset.mem_filter.mp ht).2); dsimp only [Jt]; linarith
    have hsum_Icc : ∑ t ∈ S, (Jt t - Jt (t + 1)) ≤ ∑ t ∈ Finset.Icc T₀ N, (Jt t - Jt (t + 1)) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun t _ _ ↦ sub_nonneg.mpr
        (hJt (Nat.le_succ t))
    have htele := sum_Icc_sub_succ Jt hTN
    have hJT0 : Jt T₀ ≤ maxBallPotential lam η ρ := by
      rw [maxBallPotential_eq hlam_anti hlam_pos hρ hη_pos hη_lt]
      exact (isGreatest_maxBallPotential_set hlam_anti hlam_pos hρ hη_pos hη_lt).2 ⟨samIter
        (quadLoss lam) η ρ w₀ T₀, (-1 : ℝ) ^ T₀, by rwa [hconj T₀],
        (neg_one_pow_eq_or ℝ T₀).symm, rfl⟩
    have hJN : minPotential lam η ρ ≤ Jt (N + 1) := by
      rw [minPotential_eq hlam_anti hlam_pos hρ hη_pos hη_lt]
      exact (min_samPotential_eq_neg_half_samBeta hlam_anti hlam_pos hρ hη_pos hη_lt).1 _
    calc (S.card : ℝ) ≤ (maxBallPotential lam η ρ - minPotential lam η ρ) / (η * ε ^ 2 * lam 0 *
          samBeta lam η ρ 0 / 2) := (le_div_iff₀ (div_pos hden two_pos)).mpr (by linarith)
      _ = (2 / (η * ε ^ 2 * lam 0 * samBeta lam η ρ 0)) * (maxBallPotential lam η ρ - minPotential
          lam η ρ) := by field_simp [hη_pos.ne', hε.ne', hlam0.ne', hb0.ne']
  · rw [Finset.Icc_eq_empty_of_lt (lt_of_not_ge hTN), Finset.filter_empty, Finset.card_empty,
      Nat.cast_zero, maxBallPotential_eq hlam_anti hlam_pos hρ hη_pos hη_lt,
      minPotential_eq hlam_anti hlam_pos hρ hη_pos hη_lt]
    exact mul_nonneg (by positivity) (by linarith [le_max_left (0 : ℝ) ((samBallRadius lam η ρ) ^ 2
      / (2 * samBeta lam η ρ last) - samBallRadius lam η ρ)])
private lemma subset_Icc_filter_of_subset {T₀ : ℕ} {P : ℕ → Prop} [DecidablePred P] {F : Finset ℕ}
    (hF : ∀ t ∈ F, T₀ ≤ t ∧ P t) : F ⊆ (Finset.Icc T₀ (F.sup id + T₀)).filter P := fun t ht ↦
  Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(hF t ht).1, by
    have := Finset.le_sup (f := id) ht; dsimp at this; omega⟩, (hF t ht).2⟩
/-- Finiteness of the set of post-`T₀` steps with `‖v_t‖ ≥ (1 + ε) β_1` once `‖v_{T₀}‖ ≤ b`. -/
theorem finite_norm_ge_one_add_mul_samBeta [NeZero d] {lam : Fin d → ℝ} (hlam_anti : Antitone lam)
    (hlam_pos : ∀ i, 0 < lam i) {η ρ ε : ℝ} (hρ : 0 < ρ) (hη_pos : 0 < η) (hη_lt : η < 1 / (2 * lam
    0)) (hε : 0 < ε) {v₀ : EuclideanSpace ℝ (Fin d)} {T₀ : ℕ} (hv₀ : ‖samGradIter lam η ρ v₀ T₀‖ ≤
    samBallRadius lam η ρ) : {t : ℕ | T₀ ≤ t ∧ (1 + ε) * samBeta lam η ρ 0 ≤ ‖samGradIter lam η ρ v₀
    t‖}.Finite := by
  by_contra hinf; obtain ⟨K, hBK⟩ := exists_nat_gt ((2 / (η * ε ^ 2 * lam 0 * samBeta lam η ρ 0))
    * (maxBallPotential lam η ρ - minPotential lam η ρ))
  obtain ⟨F, hFA, hFcard⟩ := Set.Infinite.exists_subset_card_eq hinf K
  have : (K : ℝ) ≤ (((Finset.Icc T₀ (F.sup id + T₀)).filter fun t ↦ (1 + ε) * samBeta lam η ρ 0 ≤
      ‖samGradIter lam η ρ v₀ t‖).card : ℝ) := by
    exact_mod_cast hFcard ▸ Finset.card_le_card (subset_Icc_filter_of_subset fun t ht ↦ hFA ht)
  linarith [(card_filter_Icc_norm_ge_one_add_mul_samBeta_le hlam_anti hlam_pos hρ hη_pos hη_lt hε
    hv₀ (F.sup id + T₀)).1]
/-- Infinite-horizon `Set.ncard` bound for post-`T₀` steps with `‖v_t‖ ≥ (1 + ε) β_1`. -/
theorem ncard_norm_ge_one_add_mul_samBeta_le [NeZero d] {lam : Fin d → ℝ} (hlam_anti : Antitone lam)
    (hlam_pos : ∀ i, 0 < lam i) {η ρ ε : ℝ} (hρ : 0 < ρ) (hη_pos : 0 < η) (hη_lt : η < 1 / (2 * lam
    0)) (hε : 0 < ε) {v₀ : EuclideanSpace ℝ (Fin d)} {T₀ : ℕ} (hv₀ : ‖samGradIter lam η ρ v₀ T₀‖ ≤
    samBallRadius lam η ρ) : ({t : ℕ | T₀ ≤ t ∧ (1 + ε) * samBeta lam η ρ 0 ≤ ‖samGradIter lam η ρ
    v₀ t‖}.ncard : ℝ) ≤ (2 / (η * ε ^ 2 * lam 0 * samBeta lam η ρ 0)) * (maxBallPotential lam η ρ -
    minPotential lam η ρ) ∧ (2 / (η * ε ^ 2 * lam 0 * samBeta lam η ρ 0)) * (maxBallPotential lam η
    ρ - minPotential lam η ρ) ≤ 4 * samBeta lam η ρ 0 / (η * ε ^ 2 * lam 0 * samBeta lam η ρ ⟨d - 1,
    Nat.sub_lt (NeZero.pos d) Nat.one_pos⟩) := by
  have hfin := finite_norm_ge_one_add_mul_samBeta hlam_anti hlam_pos hρ hη_pos hη_lt hε hv₀
  let F := hfin.toFinset
  have hbound := card_filter_Icc_norm_ge_one_add_mul_samBeta_le hlam_anti hlam_pos hρ hη_pos hη_lt
    hε hv₀ (F.sup id + T₀); refine ⟨?_, hbound.2⟩; rw [Set.ncard_eq_toFinset_card _ hfin]
  have hsub := subset_Icc_filter_of_subset (T₀ := T₀) (P := fun t ↦ (1 + ε) * samBeta lam η ρ 0 ≤
    ‖samGradIter lam η ρ v₀ t‖) (fun t ht ↦ hfin.mem_toFinset.mp ht)
  exact (show (F.card : ℝ) ≤ (((Finset.Icc T₀ (F.sup id + T₀)).filter fun t ↦ (1 + ε) * samBeta lam
    η ρ 0 ≤ ‖samGradIter lam η ρ v₀ t‖).card : ℝ) by exact_mod_cast Finset.card_le_card hsub).trans
    hbound.1
/-- Counterexample refuting constant `3`: at `λ = (1, 1/10)`, `η = 1/20`, `ρ = 1`, the gap bound
exceeds `3 β_1 / (η ε² λ_1 β_2)` for all `ε > 0`. -/
theorem breakaway_potential_gap_gt_three_counterexample : ∃ (lam : Fin 2 → ℝ) (η ρ : ℝ), Antitone
    lam ∧ lam 1 < lam 0 ∧ (∀ i, 0 < lam i) ∧ 0 < ρ ∧ 0 < η ∧ η < 1 / (2 * lam 0) ∧ ∀ ε : ℝ, 0 < ε →
    3 * samBeta lam η ρ 0 / (η * ε ^ 2 * lam 0 * samBeta lam η ρ 1) < (2 / (η * ε ^ 2 * lam 0 *
    samBeta lam η ρ 0)) * (maxBallPotential lam η ρ - minPotential lam η ρ) := by
  let lam : Fin 2 → ℝ := ![1, 1 / 10]; let η : ℝ := 1 / 20; let ρ : ℝ := 1
  have hanti := fin2_antitone (by norm_num : (1 / 10 : ℝ) ≤ 1)
  have hpos := fin2_pos one_pos (by norm_num : (0 : ℝ) < 1 / 10)
  have hη_lt : η < 1 / (2 * lam 0) := by simp [lam, η]; norm_num
  refine ⟨lam, η, ρ, hanti, by simp [lam]; norm_num, hpos, one_pos, by norm_num, hη_lt,
    fun ε hε ↦ ?_⟩
  rw [maxBallPotential_eq hanti hpos one_pos (by norm_num) hη_lt,
    minPotential_eq hanti hpos one_pos (by norm_num) hη_lt]
  have hb01 : samBeta lam η ρ 0 = 1 / 39 ∧ samBeta lam η ρ 1 = 1 / 3990 := by
    rw [samBeta_def, samBeta_def]; simp [lam, η, ρ]; norm_num
  have hrad : samBallRadius lam η ρ = 1 / 20 := by rw [samBallRadius_def]; simp [lam, η, ρ]
  rw [show (⟨2 - 1, Nat.sub_lt (NeZero.pos 2) Nat.one_pos⟩ : Fin 2) = 1 from rfl, hb01.1, hb01.2,
    hrad, show lam 0 = 1 from rfl, show η = 1 / 20 from rfl, show max (0 : ℝ) ((1 / 20 : ℝ) ^ 2 / (2
    * (1 / 3990)) - 1 / 20) = 79 / 16 by norm_num]
  have heps2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  rw [show 3 * (1 / 39 : ℝ) / (1 / 20 * ε ^ 2 * 1 * (1 / 3990)) = (79800 / 13) / ε ^ 2 by
      field_simp [heps2.ne']; ring,
    show (2 / (1 / 20 * ε ^ 2 * 1 * (1 / 39))) * (79 / 16 - -(1 / 39 / 2)) = (30890 / 4) / ε ^ 2 by
      field_simp [heps2.ne']; ring]
  exact div_lt_div_of_pos_right (by norm_num) heps2
end BreakawayBound
end Papers.arxiv_2210_01513

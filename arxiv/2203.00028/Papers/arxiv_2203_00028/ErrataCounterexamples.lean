module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamed Sadeghi, Sebastian Banert, Pontus
   Giselsson, "DWIFOB: A Dynamically Weighted Inertial Forward-Backward Algorithm for Monotone
   Inclusions", arXiv:2203.00028 (v1), https://arxiv.org/abs/2203.00028. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_00028.DWIFOBAndAnderson
public import Papers.arxiv_2203_00028.PrimalDualDWIFOB

/-!
# Counterexamples for Source Statement Discrepancies in `arXiv:2203.00028v1`

Formal counterexamples on genuine Hilbert-space carriers demonstrating two statement discrepancies
in `ms.tex` (`arXiv:2203.00028v1`):

1. **Remark 1 (, `ms.tex:337`)**: The printed inverse multi-secant condition
   $G_n \Delta \mathscr{Y}_n = \Delta \mathscr{R}_n$ has $\Delta \mathscr{Y}_n$ and
   $\Delta \mathscr{R}_n$ swapped; for $T(y) = \tfrac{1}{2} y$ on $\mathbb{R}^1$ with
   $y_0 = 0, y_1 = 2$, $G_0 \Delta \mathscr{Y}_0 = [4] \ne [1] = \Delta \mathscr{R}_0$, whereas
   $G_0 \Delta \mathscr{R}_0 = \Delta \mathscr{Y}_0$.
2. **Section 4 (`ms.tex:430`) & Corollary 2 (, `ms.tex:476`)**:
   $\mathcal{C}(x, \mu) = (Cx, 0)$ is not $(1/\beta)$-cocoercive with respect to $\|\cdot\|_M$ in
   general when $L \ne 0$; on $\mathcal{H} = \mathcal{K} = \mathbb{R}$ with $A = B = 0$,
   $L = C = \mathrm{id}_{\mathbb{R}}$, $\beta = 1$, and $\tau = \sigma = \tfrac{1}{2}$,
   $\mathcal{C}$ fails $1$-cocoercivity with respect to $\|\cdot\|_M$ while satisfying the sharp
   repaired $(1 - \sigma\tau\|L\|^2)/\beta = 3/4$-cocoercivity bound.

## Main declarations

- `exists_counterexample_rem_QN_AA_multisecant`: concrete nonexpansive Anderson acceleration
  instance refuting $G_n \Delta \mathscr{Y}_n = \Delta \mathscr{R}_n$.
- `exists_counterexample_pdOperatorC_cocoercivity`: concrete Condat-Vũ primal-dual instance
  satisfying `PrimalDualAssumptions` with $\sigma\tau\|L\|^2 < 1$ where $\mathcal{C}$ is not
  $(1/\beta)$-cocoercive with respect to $\|\cdot\|_M$.

## Source correspondence

- `ms.tex` (`arXiv:2203.00028v1`):
  - Remark 1 (, `ms.tex:337`): `exists_counterexample_rem_QN_AA_multisecant`.
  - Section 4 (`ms.tex:430`), Corollary 2 (, `ms.tex:476`):
    `exists_counterexample_pdOperatorC_cocoercivity`.
-/

public section

open MonotoneOperator
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2203_00028

/-! ### Counterexample 1: Swapped Multi-Secant Condition in Remark 1 (`ms.tex:337`) -/

section MultiSecantCounterexample

/-- Concrete nonexpansive fixed-point instance on $\mathbb{R}^1$ ($T(y) = \tfrac{1}{2} y$,
$y_0 = 0, y_1 = 2$) where $\Delta \mathscr{R}_0^T \Delta \mathscr{R}_0$ is invertible and
$G_0 = I + (\Delta \mathscr{Y}_0 - \Delta \mathscr{R}_0)
(\Delta \mathscr{R}_0^T \Delta \mathscr{R}_0)^{-1} \Delta \mathscr{R}_0^T$ satisfies
$G_0 \Delta \mathscr{R}_0 = \Delta \mathscr{Y}_0$ while failing the printed condition
$G_0 \Delta \mathscr{Y}_0 = \Delta \mathscr{R}_0$ in `ms.tex:337`. -/
theorem exists_counterexample_rem_QN_AA_multisecant :
    ∃ (T : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (y x r : Fin 2 → EuclideanSpace ℝ (Fin 1))
      (ΔY ΔR : Matrix (Fin 1) (Fin 1) ℝ),
      LipschitzWith 1 T ∧
      (∀ i : Fin 2, x i = T (y i)) ∧
      (∀ i : Fin 2, r i = y i - x i) ∧
      (∀ i : Fin 1, ΔY.col i = (y i.succ - y i.castSucc).ofLp) ∧
      (∀ i : Fin 1, ΔR.col i = (r i.succ - r i.castSucc).ofLp) ∧
      IsUnit (ΔRᵀ * ΔR).det ∧
      andersonQuasiNewtonOp ΔY ΔR * ΔR = ΔY ∧
      andersonQuasiNewtonOp ΔY ΔR * ΔY ≠ ΔR := by
  let T : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun v ↦ ((1 / 2 : ℝ) • v)
  let y : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
    ![WithLp.toLp 2 (fun _ : Fin 1 ↦ (0 : ℝ)), WithLp.toLp 2 (fun _ : Fin 1 ↦ (2 : ℝ))]
  let x : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun i ↦ T (y i)
  let r : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun i ↦ y i - x i
  let ΔY : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ 2
  let ΔR : Matrix (Fin 1) (Fin 1) ℝ := 1
  have hT : LipschitzWith 1 T := by
    refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul,
      Real.norm_of_nonneg (by norm_num)]
    linarith [norm_nonneg (u - v)]
  have hΔY : ∀ i : Fin 1, ΔY.col i = (y i.succ - y i.castSucc).ofLp := by
    intro i; fin_cases i; ext j; fin_cases j
    change ΔY 0 0 = (y 1).ofLp 0 - (y 0).ofLp 0
    simp [ΔY, y]
  have hΔR : ∀ i : Fin 1, ΔR.col i = (r i.succ - r i.castSucc).ofLp := by
    intro i; fin_cases i; ext j; fin_cases j
    change ΔR 0 0 = (r 1).ofLp 0 - (r 0).ofLp 0
    simp [ΔR, r, x, T, y]
    norm_num
  have hgram_one : ΔRᵀ * ΔR = 1 := by
    simp [ΔR]
  have hdet : (ΔRᵀ * ΔR).det = 1 := by
    rw [hgram_one, Matrix.det_one]
  have hInv : IsUnit (ΔRᵀ * ΔR).det := by
    rw [hdet]; exact isUnit_one
  have htrue : andersonQuasiNewtonOp ΔY ΔR * ΔR = ΔY :=
    anderson_multisecant_identity ΔY ΔR hInv
  have hfalse : andersonQuasiNewtonOp ΔY ΔR * ΔY ≠ ΔR := by
    intro heq
    have hmul : (andersonQuasiNewtonOp ΔY ΔR * ΔY) 0 0 = ΔR 0 0 :=
      congrFun (congrFun heq 0) 0
    have hG_inv : (ΔRᵀ * ΔR)⁻¹ = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      calc (ΔRᵀ * ΔR)⁻¹ = (ΔRᵀ * ΔR)⁻¹ * (ΔRᵀ * ΔR) := by rw [hgram_one, Matrix.mul_one]
        _ = 1 := Matrix.nonsing_inv_mul _ hInv
    rw [andersonQuasiNewtonOp_apply, hG_inv, Matrix.mul_one, Matrix.add_mul, Matrix.one_mul,
      Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_one, Matrix.mul_apply, Fin.sum_univ_one,
      Matrix.sub_apply, Matrix.transpose_apply] at hmul
    simp only [ΔY, ΔR, Matrix.one_apply_eq] at hmul
    norm_num at hmul
  exact ⟨T, y, x, r, ΔY, ΔR, hT, fun _ ↦ rfl, fun _ ↦ rfl, hΔY, hΔR, hInv, htrue, hfalse⟩

end MultiSecantCounterexample

/-! ### Counterexample 2: Cocoercivity Constant of $\mathcal{C}$ in Section 4 (`ms.tex:430`) -/

section PrimalDualCocoercivityCounterexample

/-- Concrete Condat-Vũ primal-dual instance on $\mathcal{H} = \mathcal{K} = \mathbb{R}$ with
$A = B = 0$, $L = C = \mathrm{id}_{\mathbb{R}}$, $\beta = 1$, and $\tau = \sigma = \tfrac{1}{2}$
($\sigma\tau\|L\|^2 = \tfrac{1}{4} < 1$) satisfying all standing assumptions of
`PrimalDualAssumptions`, for which $\mathcal{C}(x, \mu) = (Cx, 0)$ is **not**
$(1/\beta)$-cocoercive with respect to $\|\cdot\|_M$ (violating `ms.tex:430`), whereas it is
$(1 - \sigma\tau\|L\|^2)/\beta = \tfrac{3}{4}$-cocoercive. -/
theorem exists_counterexample_pdOperatorC_cocoercivity :
    ∃ (A : ℝ → Set ℝ) (B : ℝ → Set ℝ) (L : ℝ →L[ℝ] ℝ) (C : ℝ → ℝ)
      (β τ σ lMin lMax : ℝ) (hM : IsMetricOperator (pdMetricOp L τ σ) lMin lMax),
      0 < τ ∧ 0 < σ ∧ σ * τ * ‖L‖ ^ 2 < 1 ∧
      PrimalDualAssumptions A B L C β ∧
      ¬ IsMetricCocoercive hM (1 / β) (pdOperatorC C) ∧
      IsMetricCocoercive hM (β / (1 - σ * τ * ‖L‖ ^ 2)) (pdOperatorC C) := by
  let A : ℝ → Set ℝ := ofFun (fun _ : ℝ ↦ (0 : ℝ))
  let B : ℝ → Set ℝ := ofFun (fun _ : ℝ ↦ (0 : ℝ))
  let L : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
  let C : ℝ → ℝ := fun x ↦ x
  let β : ℝ := 1
  let τ : ℝ := 1 / 2
  let σ : ℝ := 1 / 2
  have hL_norm : ‖L‖ = 1 := ContinuousLinearMap.norm_id
  have hτ : 0 < τ := by norm_num [τ]
  have hσ : 0 < σ := by norm_num [σ]
  have hstep : σ * τ * ‖L‖ ^ 2 < 1 := by rw [hL_norm]; norm_num [τ, σ]
  have hC_coco : ∀ x y : ℝ, (1 / β) * ‖C x - C y‖ ^ 2 ≤ ⟪C x - C y, x - y⟫_ℝ := by
    intro x y
    simp only [β, C, one_div, inv_one, one_mul, real_inner_self_eq_norm_sq, le_rfl]
  have hzero : (0 : ℝ) ∈ zeroSet (opAdd A (opAdd (fun x ↦ L.adjoint '' B (L x)) (ofFun C))) := by
    rw [mem_zeroSet_iff, mem_opAdd_iff]
    refine ⟨0, mem_ofFun_iff.mpr rfl, 0, mem_opAdd_iff.mpr ⟨0, ?_, 0, mem_ofFun_iff.mpr rfl,
      add_zero 0⟩, add_zero 0⟩
    exact ⟨0, mem_ofFun_iff.mpr rfl, by simp [L]⟩
  have hAssump : PrimalDualAssumptions A B L C β :=
    ⟨isMaximalMonotone_zero, isMaximalMonotone_zero, by norm_num [β], hC_coco, ⟨0, hzero⟩⟩
  let hM := isMetricOperator_pdMetricOp L hτ hσ hstep
  have hnot : ¬ IsMetricCocoercive hM (1 / β) (pdOperatorC C) := by
    intro hcoco
    rw [isMetricCocoercive_iff] at hcoco
    let z₁ : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (1, 0)
    let z₂ : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (0, 0)
    have hpt := hcoco.2 z₁ z₂
    let w : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 ((4 / 3 : ℝ), (2 / 3 : ℝ))
    have hMw : pdMetricOp L τ σ w = pdOperatorC C z₁ - pdOperatorC C z₂ := by
      apply WithLp.ofLp_injective
      ext <;> simp [pdOperatorC_apply, w, z₁, z₂, L, C, τ, σ, ContinuousLinearMap.adjoint_id] <;>
        norm_num
    have hinv_w : hM.toContinuousLinearEquiv.symm (pdOperatorC C z₁ - pdOperatorC C z₂) = w := by
      rw [← hMw]
      exact hM.toContinuousLinearEquiv.symm_apply_apply w
    rw [metricInvNormSq_apply, hinv_w] at hpt
    simp only [β, div_one, z₁, z₂, w, pdOperatorC_apply, C, WithLp.ofLp_sub, Prod.fst_sub,
      Prod.snd_sub, sub_zero, WithLp.prod_inner_apply, RCLike.inner_apply, conj_trivial] at hpt
    norm_num at hpt
  have hrep : IsMetricCocoercive hM (β / (1 - σ * τ * ‖L‖ ^ 2)) (pdOperatorC C) :=
    isMetricCocoercive_pdOperatorC L hτ hσ hstep hAssump.beta_pos hC_coco
  exact ⟨A, B, L, C, β, τ, σ, _, _, hM, hτ, hσ, hstep, hAssump, hnot, hrep⟩

end PrimalDualCocoercivityCounterexample

end Papers.arxiv_2203_00028

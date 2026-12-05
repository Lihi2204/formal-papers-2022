module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Demyan Yarmoshik, Alexander Rogozin, Oleg.
   O. Khamisov, Pavel Dvurechensky, Alexander Gasnikov, "Decentralized convex optimization under
   affine constraints for power systems control", arXiv:2203.16686 (v1),
   https://arxiv.org/abs/2203.16686. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_16686.PowerFlow
public import Papers.arxiv_2203_16686.Witnesses

import Mathlib.Analysis.InnerProductSpace.Dual
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Section 7 Residual Counterexamples and Joint Ergodic Convergence Witnesses

Counterexamples for Section 7 (`main.tex:724-727`) and joint non-vacuity ergodic convergence
witnesses for `arXiv:2203.16686v1`.

## Main declarations

- **Section 7 residual-bound counterexamples (`main.tex:724-727`)**:
  - `section7_residual_inversion_counterexample`: refutes placing `min_k σ_min^+(A^{k⊤}, C^{k⊤})`
    in the numerator of the coupled residual bound (`main.tex:724`) without dividing by
    `maxGradNormBx`, and separates `min_k σ_min^+(A^{k⊤}, C^{k⊤})` from `σ_min^+((Aᵀ, Cᵀ))`.
  - `section7_lambdaMinPos_inversion_counterexample`: refutes placing `λ_min^+(W)` in the
    numerator of the dual-consensus residual bound (`main.tex:726`) without dividing by `M_y`.
- **Joint ergodic convergence witnesses (`Section 7` and `Section 8`)**:
  - `threeBusDCOPF_ergodic_convergence_witness`: executes
    `decentralized_ergodic_convergence_rates_centered`, the repaired residual rates, and
    `primalObj_sub_distPrimalObj_le_const` jointly on `threeBusDCOPF` for every `N ≥ 1`.
  - `fullFeatures_ergodic_convergence_witness`: executes all six primal-dual blocks with
    simultaneously positive `n, nShared, m, h, mShared, hShared`, smooth quadratic objectives,
    strictly interior KKT saddle point, and all four repaired residual and per-agent shared
    violation rates for every `N ≥ 1`.

## Source correspondence

- Section 7 (`main.tex:689-728`) and Section 8 (`main.tex:738-775`) of
  `main.tex` (`arXiv:2203.16686v1`).

## Formalization Notes

Refutes the unnormalized `σ_min^+` / `λ_min^+` residual expressions (which omit the
`maxGradNormBx` and `boundGradY` denominators) and `min_k` local singular-value substitution in
`main.tex:724-727`.
-/

public section

open Module InnerProductSpace
open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2203_16686

/-! ### 1. Section 7 Unnormalized Residual and `min_k` Singular-Value Counterexamples -/

section ResidualCounterexamples

private lemma minPosSingularValue_fin1_sum2 (c : ℝ) :
    1 ≤ (Matrix.of (fun (_ : Fin 1) (r : Fin 2 ⊕ Fin 0) ↦
      Sum.elim (fun i ↦ if i = 0 then (1 : ℝ) else c) isEmptyElim r)).minPosSingularValue := by
  let M : Matrix (Fin 1) (Fin 2 ⊕ Fin 0) ℝ :=
    Matrix.of (fun _ r ↦ Sum.elim (fun i ↦ if i = 0 then (1 : ℝ) else c) isEmptyElim r)
  have hM_ne : M.toEuclideanLin.toContinuousLinearMap ≠ 0 := fun h0 ↦ by
    let e₀ : EuclideanSpace ℝ (Fin 2 ⊕ Fin 0) := WithLp.toLp 2 (Sum.elim ![1, 0] isEmptyElim)
    have h0' := congr_fun (congrArg WithLp.ofLp (ContinuousLinearMap.ext_iff.mp h0 e₀)) 0
    simp [M, e₀, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Fin.sum_univ_two] at h0'
  obtain ⟨v, hv_ker, hv_norm, hv_app⟩ :=
    M.toEuclideanLin.toContinuousLinearMap.exists_norm_eq_one_mem_ker_orthogonal_norm_apply_eq hM_ne
  rw [← Matrix.minPosSingularValue_eq_smallestNonzeroSingularValue] at hv_app
  let kvec : EuclideanSpace ℝ (Fin 2 ⊕ Fin 0) := WithLp.toLp 2 (Sum.elim ![-c, 1] isEmptyElim)
  have hk_mem : kvec ∈ LinearMap.ker M.toEuclideanLin := by
    rw [LinearMap.mem_ker]; ext i; fin_cases i
    simp [M, kvec, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Fin.sum_univ_two]
  have hv_eq : v (.inl 1) = c * v (.inl 0) := by
    rw [Submodule.mem_orthogonal] at hv_ker
    have horth := hv_ker kvec hk_mem
    simp [PiLp.inner_apply, Fintype.sum_sum_type, Fin.sum_univ_two, kvec] at horth
    linarith
  have hv_sq : (1 + c ^ 2) * v (.inl 0) ^ 2 = 1 := by
    have h1 : ‖v‖ ^ 2 = 1 := by rw [hv_norm, one_pow]
    rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_zero, add_zero,
      hv_eq] at h1
    simp only [Real.norm_eq_abs, sq_abs] at h1
    linarith
  have hMv_sq : 1 ≤ ‖M.toEuclideanLin v‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]
    simp only [Real.norm_eq_abs, sq_abs, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_zero, add_zero, M, Matrix.of_apply,
      Sum.elim_inl, ↓reduceIte, Fin.one_eq_zero_iff, Nat.succ_ne_self, one_mul, hv_eq]
    have hsq_id : (v (.inl 0) + c * (c * v (.inl 0))) ^ 2 = (1 + c ^ 2) ^ 2 * v (.inl 0) ^ 2 := by
      ring
    rw [hsq_id]
    nlinarith [hv_sq, sq_nonneg c]
  have hMv : 1 ≤ ‖M.toEuclideanLin.toContinuousLinearMap v‖ := by
    rw [LinearMap.coe_toContinuousLinearMap', ← Real.sqrt_sq (norm_nonneg _)]
    exact Real.one_le_sqrt.mpr hMv_sq
  exact hv_app ▸ hMv

/-- **Source-discrepancy counterexamples (`main.tex:724-725`)**:
1. On `l = 2` agents with `f^k(x) = (1/10000) x`, `A^k = 1`, `b^k = ![1]`, and `X^k = [-2, 2]`,
   all standing assumptions hold with interior distributed saddle point `(bx* = 1, bz* = 0,
   by* = -1/10000)`, yet the literal unnormalized formula from `main.tex:724` (omitting the
   `maxGradNormBx` denominator) fails at `N = 1` starting from `x₀ = 0`, whereas the repaired
   `maxGradNormBx`-divided bound holds.
2. Separation of `min_k σ_min^+(A^{k⊤}, C^{k⊤})` from `σ_min^+((Aᵀ, Cᵀ))`: with
   `A⁰ = ![![1], ![0]]` and `A¹ = ![![1], ![1/100]]`, every local `σ_min^+(A^{k⊤}) ≥ 1` while
   `σ_min^+(Aᵀ) < 1/100`. -/
theorem section7_residual_inversion_counterexample :
    (∃ (G : SimpleGraph (Fin 2)) (W : Matrix (Fin 2) (Fin 2) ℝ) (P : DistributedProgram 2)
      (gX : ∀ k, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → EuclideanSpace ℝ (Fin (P.n k)))
      (gTx : ∀ k, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P)
      (L : Fin 2 → ℝ) (bxStar : PrivateSpace P) (txStar : SharedSpace P)
      (bzStar byStar : DistDualSpace 2 P.m P.h)
      (tbyStar : DistDualSpace 2 P.mShared P.hShared) (tbzStar : SharedCopies P),
      let r_tbx : ℝ := 1 / 10000
      let r_ty : ℝ := 1 / 10000
      let r_tz : ℝ := 1 / 10000
      P.nShared = 0 ∧ P.mShared = 0 ∧ P.hShared = 0 ∧
      G.Connected ∧ IsCommMatrix G W ∧ HasSmoothConvexObj P gX gTx L ∧
      IsDistSaddlePoint P W bxStar (constSharedCopies P txStar) bzStar byStar tbyStar tbzStar ∧
      (0 : PrivateSpace P) ∈ privateBoxSet P ∧ constSharedCopies P 0 ∈ sharedCopiesBox P ∧
      0 < stackedPrivateRadius P ∧ 0 < consRadiusZ P W ∧ 0 < dualRadiusY P gX ∧
      ‖bzStar‖ ≤ consRadiusZ P W ∧ ‖byStar‖ ≤ dualRadiusY P gX ∧
      ‖tbyStar‖ ≤ r_ty ∧ ‖tbzStar‖ ≤ r_tz ∧
      let r_x := stackedPrivateRadius P
      let r_z := consRadiusZ P W
      let r_y := dualRadiusY P gX
      let L_ζ := opWeightedLipschitz P W L r_x r_tbx r_z r_y r_ty r_tz
      let avg := ballAlgWeightedAvg P W gX gTx L r_x r_tbx r_z r_y r_ty r_tz
        (2 * r_z) (2 * r_y) (2 * r_ty) (2 * r_tz) 0 (constSharedCopies P 0) 1
      let avg_u := Optimization.sumLeftPiLp avg
      0 < L_ζ ∧
      (∀ k : Fin 2, 17 * Real.sqrt 2 * L_ζ / 1 *
        ((localConMatrix P k)ᵀ).minPosSingularValue < ‖coupledViolation P (avg_u 0)‖) ∧
      ‖coupledViolation P (avg_u 0)‖ ≤
        9 * ((coupledConMatrix P)ᵀ).minPosSingularValue * L_ζ /
          (2 * maxGradNormBx P gX * (1 : ℕ))) ∧
    (∃ (P : DistributedProgram 2),
      (∀ k : Fin 2, 1 ≤ ((localConMatrix P k)ᵀ).minPosSingularValue) ∧
      ((coupledConMatrix P)ᵀ).minPosSingularValue < 1 / 100) := by
  refine ⟨?_, ?_⟩
  · let G : SimpleGraph (Fin 2) := ⊤
    have hG : G.Connected := connected_top le_rfl
    let W : Matrix (Fin 2) (Fin 2) ℝ := G.lapMatrix ℝ
    have hW : IsCommMatrix G W := connected_lapMatrix_isCommMatrix hG
    have hW_lam : W.lambdaMinPos = 2 := topLapMatrix_lambdaMinPos le_rfl
    have hW_norm : ‖W‖ = 2 := topLapMatrix_l2_opNorm le_rfl
    let ε : ℝ := 1 / 10000
    have hε_pos : 0 < ε := by norm_num [ε]
    let P : DistributedProgram 2 :=
      { n := fun _ ↦ 1, nShared := 0, m := 1, h := 0, mShared := 0, hShared := 0
        f := fun _ x _ ↦ ε * x 0
        A := fun _ ↦ 1, b := fun _ _ ↦ 1, C := fun _ ↦ 0, d := fun _ ↦ isEmptyElim
        ATilde := 0, bTilde := isEmptyElim, CTilde := 0, dTilde := isEmptyElim
        xLo := fun _ _ ↦ -2, xHi := fun _ _ ↦ 2
        xTildeLo := isEmptyElim, xTildeHi := isEmptyElim }
    let gX : ∀ k, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P →
        EuclideanSpace ℝ (Fin (P.n k)) :=
      fun _ _ _ ↦ WithLp.toLp 2 ![ε]
    let gTx : ∀ k, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P :=
      fun _ _ _ ↦ 0
    let L : Fin 2 → ℝ := fun _ ↦ 0
    let c0 : ∀ k, WithLp 2 (EuclideanSpace ℝ (Fin (P.n k)) × SharedSpace P) := fun _ ↦ 0
    let lin0 : ∀ k, WithLp 2 (EuclideanSpace ℝ (Fin (P.n k)) × SharedSpace P) :=
      fun _ ↦ WithLp.toLp 2 (WithLp.toLp 2 ![ε], 0)
    have hObj : HasSmoothConvexObj P gX gTx L :=
      hasSmoothConvexObj_quad_shift P le_rfl c0 lin0 (fun _ ↦ 0)
        (fun k x tx ↦ by simp [P, lin0, WithLp.prod_inner_apply, PiLp.inner_apply]; ring)
        gX (fun _ _ _ ↦ by simp [gX, lin0]) gTx (fun _ _ _ ↦ by simp [gTx, lin0])
    let bxStar : PrivateSpace P := WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 ![1]
    let yStar : EuclideanSpace ℝ (Fin P.m ⊕ Fin P.h) :=
      WithLp.toLp 2 (Sum.elim ![-ε] isEmptyElim)
    let byStar : DistDualSpace 2 P.m P.h := constDistDual 2 yStar
    have hres_star (k : Fin 2) : localResidual P k (bxStar k) = 0 := by
      ext (i | j)
      · fin_cases i
        change (localResidual P k (bxStar k)) (.inl 0) = 0
        rw [localResidual_inl, localEqResidual_def]
        simp [P, bxStar]
      · exact isEmptyElim j
    have hsp : IsDistSaddlePoint P W bxStar (constSharedCopies P 0) 0 byStar 0 0 := by
      refine ⟨⟨fun _ i ↦ by fin_cases i; exact ⟨by norm_num [P, bxStar], by norm_num [P, bxStar]⟩,
          fun _ i ↦ isEmptyElim i, Set.mem_univ _⟩,
        ⟨fun _ j ↦ isEmptyElim j, fun _ j ↦ isEmptyElim j, Set.mem_univ _⟩,
        fun ⟨bx', tbx', bz'⟩ _ ⟨by', tby', tbz'⟩ _ ↦ ?_⟩
      have hs0 (tx : SharedSpace P) : sharedResidual P tx = 0 := Subsingleton.elim _ _
      have hconst0 : constSharedCopies P (0 : SharedSpace P) = 0 := Subsingleton.elim _ _
      have hL1 : distLagrangian P W (bxStar, constSharedCopies P 0, 0) (by', tby', tbz') =
          2 * ε := by
        rw [distLagrangian_def, hconst0, commAction_zero, inner_zero_left, inner_zero_right,
          add_zero, add_zero, Fin.sum_univ_two]
        simp only [hres_star, inner_zero_right, add_zero, PiLp.zero_apply, hs0, P, bxStar,
          Matrix.cons_val_zero]
        ring
      have hlr (k : Fin 2) : (localResidual P k (bx' k)) (.inl 0) = bx' k 0 - 1 := by
        rw [localResidual_inl, localEqResidual_def]; simp [P]
      have hy_in (k : Fin 2) : ⟪byStar k, localResidual P k (bx' k)⟫_ℝ = -ε * (bx' k 0 - 1) := by
        rw [PiLp.inner_apply, Fintype.sum_sum_type]
        have hP0 : (Finset.univ : Finset (Fin P.h)) = ∅ := rfl
        have hP1 : (Finset.univ : Finset (Fin P.m)) = {0} := by ext i; fin_cases i; simp
        simp only [byStar, constDistDual_apply, RCLike.inner_apply, conj_trivial, hP0, hP1,
          Finset.sum_empty, Finset.sum_singleton, add_zero, yStar, Sum.elim_inl,
          Matrix.cons_val_zero, hlr k]
        ring
      have hL2 : distLagrangian P W (bx', tbx', bz') (byStar, 0, 0) = 2 * ε := by
        rw [distLagrangian_def, commAction_constDistDual hW, inner_zero_right, add_zero,
          Fin.sum_univ_two]
        simp_rw [hs0, inner_zero_right, inner_zero_left, add_zero, hy_in]
        simp only [P]; ring
      linarith
    have hrx : stackedPrivateRadius P = Real.sqrt 2 * 2 :=
      stacked_private_radius_eq_of_uniform P (by norm_num) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
        (fun _ _ ↦ rfl)
    have hmax_bx : maxGradNormBx P gX = Real.sqrt 2 * ε := by
      refine le_antisymm ?_ ?_
      · rw [maxGradNormBx_def]
        refine csSup_le ⟨_, ⟨(0, 0), ⟨fun _ _ ↦ ⟨by norm_num, by norm_num⟩,
          fun i ↦ isEmptyElim i⟩, rfl⟩⟩ ?_
        rintro _ ⟨⟨bx, tx⟩, _, rfl⟩
        rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hε_pos.le), mul_pow,
          Real.sq_sqrt (by norm_num), PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
        have hterm (k : Fin 2) : ‖gX k (bx k) tx‖ ^ 2 = ε ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2]; simp [gX]
        rw [hterm 0]; ring_nf; exact le_rfl
      · have hnorm : ‖WithLp.toLp 2 (fun k ↦ gX k ((0 : PrivateSpace P) k) 0)‖ =
            Real.sqrt 2 * ε := by
          rw [← sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hε_pos.le), mul_pow,
            Real.sq_sqrt (by norm_num), PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
          have hterm (k : Fin 2) : ‖gX k ((0 : PrivateSpace P) k) 0‖ ^ 2 = ε ^ 2 := by
            rw [PiLp.norm_sq_eq_of_L2]; simp [gX]
          rw [hterm 0]; ring
        exact hnorm ▸ norm_gradBx_le_maxGradNormBx hObj (bx := 0) (tx := 0)
          (fun _ _ ↦ ⟨by norm_num, by norm_num⟩) (fun i ↦ isEmptyElim i)
    have hσ_c : ((coupledConMatrix P)ᵀ).minPosSingularValue = Real.sqrt 2 := by
      let M := (coupledConMatrix P)ᵀ
      have hM_ne : M.toEuclideanLin.toContinuousLinearMap ≠ 0 := fun h0 ↦ by
        let e₀ : EuclideanSpace ℝ (Fin P.m ⊕ Fin P.h) :=
          WithLp.toLp 2 (Sum.elim ![1] isEmptyElim)
        have h0' := congr_fun (congrArg WithLp.ofLp (ContinuousLinearMap.ext_iff.mp h0 e₀)) ⟨0, 0⟩
        simp only [LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply, Matrix.mulVec,
          dotProduct, Fintype.sum_sum_type, zero_apply, PiLp.zero_apply, M, Matrix.transpose_apply,
          coupledConMatrix_apply, localConMatrix_inl, e₀] at h0'
        simp [P] at h0'
      obtain ⟨w, -, hw_norm, hw_app⟩ :=
        M.toEuclideanLin.toContinuousLinearMap.exists_norm_eq_one_mem_ker_orthogonal_norm_apply_eq
          hM_ne
      rw [← Matrix.minPosSingularValue_eq_smallestNonzeroSingularValue] at hw_app
      have hw_sq : w (.inl 0) ^ 2 = 1 := by
        have h1 : ‖w‖ ^ 2 = 1 := by rw [hw_norm, one_pow]
        rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_zero,
          add_zero] at h1
        simpa [Real.norm_eq_abs, sq_abs] using h1
      have hMw : ‖M.toEuclideanLin w‖ = Real.sqrt 2 := by
        rw [← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num),
          PiLp.norm_sq_eq_of_L2, Fintype.sum_sigma, Fin.sum_univ_two]
        have hterm (k : Fin 2) : ∑ j : Fin (P.n k), ‖(M.toEuclideanLin w) ⟨k, j⟩‖ ^ 2 = 1 := by
          rw [Fin.sum_univ_one]
          have heval : (M.toEuclideanLin w) ⟨k, 0⟩ = w (.inl 0) := by
            simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, M,
              Matrix.transpose_apply, coupledConMatrix_apply, localConMatrix_inl]
            simp [P]
          rw [heval, Real.norm_eq_abs, sq_abs, hw_sq]
        rw [hterm 0, hterm 1]; norm_num
      exact hw_app.symm.trans hMw
    have hry : dualRadiusY P gX = Real.sqrt 2 * ε := by
      rw [dualRadiusY_def, hmax_bx, hσ_c, Nat.cast_ofNat]
      field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
    have hm_norm (k : Fin 2) : ‖(localConMatrix P k)ᵀ‖ = 1 := by
      classical
      simpa only [Real.sqrt_one] using l2_opNorm_transpose_fin_one_col (localConMatrix P k)
        zero_le_one (by
          ext i j; fin_cases i; fin_cases j
          rw [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_zero,
            add_zero, Matrix.conjTranspose_apply, star_trivial]
          change localConMatrix P k (.inl 0) 0 * localConMatrix P k (.inl 0) 0 = 1
          rw [localConMatrix_inl]; simp [P])
    have hloc_σ (k : Fin 2) : ((localConMatrix P k)ᵀ).minPosSingularValue = 1 := by
      let M := (localConMatrix P k)ᵀ
      have hM_ne : M.toEuclideanLin.toContinuousLinearMap ≠ 0 := fun h0 ↦ by
        let e₀ : EuclideanSpace ℝ (Fin P.m ⊕ Fin P.h) :=
          WithLp.toLp 2 (Sum.elim ![1] isEmptyElim)
        have h0' := congr_fun (congrArg WithLp.ofLp (ContinuousLinearMap.ext_iff.mp h0 e₀)) 0
        simp only [LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply, Matrix.mulVec,
          dotProduct, Fintype.sum_sum_type, zero_apply, PiLp.zero_apply, M, Matrix.transpose_apply,
          e₀] at h0'
        simp_rw [localConMatrix_inl] at h0'
        simp [P] at h0'
      obtain ⟨w, -, hw_norm, hw_app⟩ :=
        M.toEuclideanLin.toContinuousLinearMap.exists_norm_eq_one_mem_ker_orthogonal_norm_apply_eq
          hM_ne
      rw [← Matrix.minPosSingularValue_eq_smallestNonzeroSingularValue] at hw_app
      have hw_sq : w (.inl 0) ^ 2 = 1 := by
        have h1 : ‖w‖ ^ 2 = 1 := by rw [hw_norm, one_pow]
        rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_zero,
          add_zero] at h1
        simpa [Real.norm_eq_abs, sq_abs] using h1
      have hMw : ‖M.toEuclideanLin w‖ = 1 := by
        rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, PiLp.norm_sq_eq_of_L2,
          Fin.sum_univ_one]
        have heval : (M.toEuclideanLin w) 0 = w (.inl 0) := by
          simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, M,
            Matrix.transpose_apply]
          simp_rw [localConMatrix_inl]
          simp [P]
        rw [heval, Real.norm_eq_abs, sq_abs, hw_sq]
      exact hw_app.symm.trans hMw
    have hMy : boundGradY P = 3 := by
      have hrk (k : Fin 2) : privateRadius P k = 2 :=
        box_radius_eq_of_symm P k (by norm_num) rfl (fun _ ↦ rfl) (fun _ ↦ rfl)
      have hrhs (k : Fin 2) : ‖localConRhs P k‖ = 1 := by
        rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type,
          Fin.sum_univ_one, Fin.sum_univ_zero, add_zero, localConRhs_def]
        simp [P]
      refine le_antisymm ?_ ?_
      · rw [boundGradY_def]
        refine csSup_le ⟨_, ⟨0, rfl⟩⟩ ?_
        rintro _ ⟨k, rfl⟩; dsimp only; rw [hm_norm k, hrk k, hrhs k]; norm_num
      · have h0 := le_boundGradY P 0; rw [hm_norm 0, hrk 0, hrhs 0] at h0; linarith
    have hrz : consRadiusZ P W = 3 := by
      rw [consRadiusZ_def, hMy, hW_lam, Nat.cast_ofNat,
        show Real.sqrt (2 * 2) = 2 by
          rw [show (2 * 2 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      norm_num
    have hLxy : smoothLxy P = 1 := by
      have hsh : ‖(sharedConMatrix P)ᵀ‖ = 0 := by
        have h0 : (sharedConMatrix P)ᵀ = 0 := Subsingleton.elim _ _
        rw [h0, norm_zero]
      have hsup : sSup (Set.range fun k : Fin 2 ↦ ‖(localConMatrix P k)ᵀ‖) = 1 := by
        refine le_antisymm (csSup_le ⟨_, ⟨0, rfl⟩⟩ fun _ ⟨k, hk⟩ ↦ hk ▸ (hm_norm k).le) ?_
        exact hm_norm 0 ▸ le_csSup (Set.finite_range _).bddAbove ⟨0, rfl⟩
      rw [smoothLxy_def, hsup, hsh, max_eq_left zero_le_one]
    have hby_le : ‖byStar‖ ≤ dualRadiusY P gX := by
      rw [hry, ← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hε_pos.le), mul_pow,
        Real.sq_sqrt (by norm_num), PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      have hk (k : Fin 2) : ‖byStar k‖ ^ 2 = ε ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_zero,
          add_zero]
        simp [byStar, yStar]
      rw [hk 0, hk 1]; ring_nf; exact le_rfl
    let r_x := stackedPrivateRadius P
    let r_z := consRadiusZ P W
    let r_y := dualRadiusY P gX
    let L_ζ := opWeightedLipschitz P W L r_x ε r_z r_y ε ε
    have hr_x : 0 < r_x := by change 0 < stackedPrivateRadius P; rw [hrx]; positivity
    have hr_z : 0 < r_z := by change 0 < consRadiusZ P W; rw [hrz]; norm_num
    have hr_y : 0 < r_y := by change 0 < dualRadiusY P gX; rw [hry]; positivity
    have hLxx : smoothLxx L = 0 := by
      refine le_antisymm ?_ (smoothLxx_nonneg fun _ ↦ le_rfl)
      rw [smoothLxx_def]; exact csSup_le ⟨_, ⟨0, rfl⟩⟩ fun _ ⟨_, hk⟩ ↦ hk ▸ le_rfl
    have hL_pos : 0 < L_ζ := by
      dsimp only [L_ζ]
      rw [opWeightedLipschitz_def, hLxx, mul_zero]
      have hterm : 0 < r_y * r_z * ‖W‖ := by rw [hW_norm]; positivity
      have h1 : 0 ≤ Real.sqrt 2 * Real.sqrt (r_x ^ 2 + ε ^ 2) *
          Real.sqrt (r_y ^ 2 + ε ^ 2) * smoothLxy P :=
        mul_nonneg (by positivity) (smoothLxy_nonneg P)
      have h2 : 0 ≤ ε * ε * ‖W‖ := by positivity
      exact mul_pos two_pos (lt_max_of_lt_right (by linarith))
    have hL_le : L_ζ ≤ 52 * ε := by
      have hrt2 : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      have hx_le : Real.sqrt (r_x ^ 2 + ε ^ 2) ≤ 3 := by
        rw [Real.sqrt_le_left (by positivity)]
        dsimp only [r_x]; rw [hrx, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num [ε]
      have hy_le : Real.sqrt (r_y ^ 2 + ε ^ 2) ≤ 2 * ε := by
        rw [Real.sqrt_le_left (by positivity)]
        dsimp only [r_y]; rw [hry, mul_pow, Real.sq_sqrt (by norm_num)]; nlinarith [hε_pos]
      have hprod1 : Real.sqrt 2 * Real.sqrt (r_x ^ 2 + ε ^ 2) * Real.sqrt (r_y ^ 2 + ε ^ 2) ≤
          12 * ε := by
        have h1 : Real.sqrt 2 * Real.sqrt (r_x ^ 2 + ε ^ 2) ≤ 2 * 3 :=
          mul_le_mul hrt2.le hx_le (Real.sqrt_nonneg _) zero_le_two
        have h2 := mul_le_mul h1 hy_le (Real.sqrt_nonneg _) (by norm_num)
        linarith
      have hr_y_le : r_y ≤ 2 * ε := by dsimp only [r_y]; rw [hry]; nlinarith [hrt2, hε_pos]
      dsimp only [L_ζ]
      rw [opWeightedLipschitz_def, hLxx, mul_zero, hLxy, mul_one, hW_norm, max_eq_right (by
        have := hrx; have := hry; have := hrz; positivity)]
      have h1 : ε * ε * 2 ≤ 2 * ε := by nlinarith [show ε ≤ 1 by norm_num [ε]]
      have h2 : r_y * r_z * 2 ≤ 12 * ε := by dsimp only [r_z]; rw [hrz]; nlinarith
      linarith
    let avg := ballAlgWeightedAvg P W gX gTx L r_x ε r_z r_y ε ε
      (2 * r_z) (2 * r_y) (2 * ε) (2 * ε) 0 (constSharedCopies P 0) 1
    let avg_u := Optimization.sumLeftPiLp avg
    have hbx0_mem : (0 : PrivateSpace P) ∈ privateBoxSet P := fun _ _ ↦ by
      change (-2 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 2; norm_num
    have havg0 : avg_u 0 = Optimization.metricProj (privateBoxSet P)
        (0 - ((1 / L_ζ) / r_x⁻¹ ^ 2) •
          (distSaddleOp P W gX gTx (decentralizedInit P 0 (constSharedCopies P 0)) (.inl 0))) := by
      have hev := ballAlgWeightedAvg_one_apply (r_x := r_x) (r_tbx := ε) (r_z := r_z)
        (r_y := r_y) (r_ty := ε) (r_tz := ε) (Rhat_z := 2 * r_z) (Rhat_y := 2 * r_y)
        (Rhat_ty := 2 * ε) (Rhat_tz := 2 * ε) W gX gTx L hr_x hε_pos hr_z hr_y hε_pos hε_pos
        (by positivity) (by positivity) (by positivity) (by positivity)
        hbx0_mem (tbx₀ := constSharedCopies P 0) (fun _ i ↦ isEmptyElim i) (.inl 0)
      change avg (.inl 0) = _
      dsimp only [avg]
      rw [hev]
      simp [L_ζ, saddleBlockWeights_inl_zero, ballAlgPrimalBlocks_zero, decentralizedInit_def]
    have hu_neg (k : Fin 2) : avg_u 0 k 0 ≤ 0 := by
      have hxlo : ∀ j i, P.xLo j i ≤ P.xHi j i := fun _ _ ↦ by
        change (-2 : ℝ) ≤ 2; norm_num
      rw [havg0, privateBoxSet_def, Optimization.metricProj_productSet
        (fun j ↦ nonempty_privateBox_iff.mpr (hxlo j)) (isClosed_privateBox P)
        (convex_privateBox P), metricProj_privateBox (hxlo k)]
      change max (P.xLo k 0) (min (P.xHi k 0) _) ≤ 0
      rw [show P.xLo k 0 = -2 from rfl, show P.xHi k 0 = 2 from rfl]
      have hgrad : (distSaddleOp P W gX gTx (decentralizedInit P 0 (constSharedCopies P 0))
          (.inl 0)) k 0 = ε := by
        rw [distSaddleOp_inl_zero_apply]
        simp [decentralizedInit_def, gX]
      have hstep_le : ((0 : PrivateSpace P) - ((1 / L_ζ) / r_x⁻¹ ^ 2) •
          (distSaddleOp P W gX gTx (decentralizedInit P 0 (constSharedCopies P 0))
            (.inl 0))) k 0 ≤ 0 := by
        change 0 - ((1 / L_ζ) / r_x⁻¹ ^ 2) *
          (distSaddleOp P W gX gTx (decentralizedInit P 0 (constSharedCopies P 0))
            (.inl 0) k 0) ≤ 0
        rw [hgrad]
        have hc : 0 ≤ (1 / L_ζ) / r_x⁻¹ ^ 2 := by positivity
        nlinarith [hε_pos]
      refine max_le (by norm_num) (min_le_of_right_le hstep_le)
    have hviol_ge : 2 ≤ ‖coupledViolation P (avg_u 0)‖ := by
      have hres : coupledEqResidual P (avg_u 0) 0 ≤ -2 := by
        rw [coupledEqResidual_def, Finset.sum_apply, Fin.sum_univ_two]
        have h0 : localEqResidual P 0 (avg_u 0 0) 0 = avg_u 0 0 0 - 1 := by
          rw [localEqResidual_def]; simp [P]
        have h1 : localEqResidual P 1 (avg_u 0 1) 0 = avg_u 0 1 0 - 1 := by
          rw [localEqResidual_def]; simp [P]
        rw [h0, h1]; linarith [hu_neg 0, hu_neg 1]
      have hsq : 4 ≤ ‖coupledViolation P (avg_u 0)‖ ^ 2 := by
        rw [coupledViolation_norm_sq_eq, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]
        have hsq0 : 4 ≤ ‖coupledEqResidual P (avg_u 0) 0‖ ^ 2 := by
          rw [Real.norm_eq_abs, sq_abs]
          nlinarith [hres]
        linarith [sq_nonneg ‖posPartVec (coupledIneqResidual P (avg_u 0))‖]
      nlinarith [norm_nonneg (coupledViolation P (avg_u 0))]
    have hlit_lt (k : Fin 2) : 17 * Real.sqrt 2 * L_ζ / 1 *
        ((localConMatrix P k)ᵀ).minPosSingularValue < ‖coupledViolation P (avg_u 0)‖ := by
      rw [hloc_σ k, div_one, mul_one]
      have hrt2 : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      have h1 : 17 * Real.sqrt 2 * L_ζ ≤ 17 * 2 * (52 * ε) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hrt2.le (by norm_num)) hL_le hL_pos.le (by norm_num)
      have h2 : 17 * 2 * (52 * ε) < 2 := by norm_num [ε]
      linarith
    have hrep : ‖coupledViolation P (avg_u 0)‖ ≤
        9 * ((coupledConMatrix P)ᵀ).minPosSingularValue * L_ζ /
          (2 * maxGradNormBx P gX * (1 : ℕ)) := by
      have hx_init : ‖(0 : PrivateSpace P) - bxStar‖ ≤ r_x := by
        rw [zero_sub, norm_neg]
        exact norm_le_stackedPrivateRadius hsp.1.1
      have hrates := decentralized_ergodic_convergence_rates_centered (r_x := r_x) (r_tbx := ε)
        (r_z := r_z) (r_y := r_y) (r_ty := ε) (r_tz := ε) hW hObj hr_x hε_pos hr_z hr_y hε_pos
        hε_pos hsp (by simpa using hr_z.le) hby_le (by simp [hε_pos.le]) (by simp [hε_pos.le])
        hbx0_mem hsp.1.2.1 hx_init (by simp [hε_pos.le]) hL_pos zero_lt_one
      exact coupledViolation_bound_of_dualRadiusY gX (by rw [hmax_bx]; positivity)
        (by rw [hσ_c]; positivity) zero_lt_one hrates.2.1
    refine ⟨G, W, P, gX, gTx, L, bxStar, 0, 0, byStar, 0, 0, rfl, rfl, rfl,
      hG, hW, hObj, hsp, hbx0_mem, hsp.1.2.1,
      hr_x, hr_z, hr_y, by simpa using hr_z.le, hby_le,
      by simp, by simp, hL_pos, hlit_lt, hrep⟩
  · let P : DistributedProgram 2 :=
      { n := fun _ ↦ 1, nShared := 0, m := 2, h := 0, mShared := 0, hShared := 0
        f := fun _ _ _ ↦ 0
        A := fun k ↦ if k = 0 then Matrix.of ![![1], ![0]] else Matrix.of ![![1], ![1 / 100]]
        b := fun _ _ ↦ 0, C := fun _ ↦ 0, d := fun _ ↦ isEmptyElim
        ATilde := 0, bTilde := isEmptyElim, CTilde := 0, dTilde := isEmptyElim
        xLo := fun _ _ ↦ -1, xHi := fun _ _ ↦ 1
        xTildeLo := isEmptyElim, xTildeHi := isEmptyElim }
    refine ⟨P, fun k ↦ ?_, ?_⟩
    · fin_cases k <;> dsimp only
      · change 1 ≤ ((localConMatrix P 0)ᵀ).minPosSingularValue
        have heq : (localConMatrix P 0)ᵀ =
            Matrix.of (fun (_ : Fin (P.n 0)) (r : Fin P.m ⊕ Fin P.h) ↦
              Sum.elim (fun i ↦ if i = 0 then (1 : ℝ) else 0) isEmptyElim r) := by
          ext i (a | b)
          · fin_cases i; fin_cases a <;>
              (dsimp only; rw [Matrix.transpose_apply, localConMatrix_inl]; simp [P])
          · exact isEmptyElim b
        rw [heq]; exact minPosSingularValue_fin1_sum2 0
      · change 1 ≤ ((localConMatrix P 1)ᵀ).minPosSingularValue
        have heq : (localConMatrix P 1)ᵀ =
            Matrix.of (fun (_ : Fin (P.n 1)) (r : Fin P.m ⊕ Fin P.h) ↦
              Sum.elim (fun i ↦ if i = 0 then (1 : ℝ) else 1 / 100) isEmptyElim r) := by
          ext i (a | b)
          · fin_cases i; fin_cases a <;>
              (dsimp only; rw [Matrix.transpose_apply, localConMatrix_inl]; simp [P])
          · exact isEmptyElim b
        rw [heq]; exact minPosSingularValue_fin1_sum2 (1 / 100)
    · let M := (coupledConMatrix P)ᵀ
      let v : EuclideanSpace ℝ (Fin P.m ⊕ Fin P.h) :=
        WithLp.toLp 2 (Sum.elim ![1, -100] isEmptyElim)
      have hv_orth : v ∈ (LinearMap.ker M.toEuclideanLin)ᗮ := by
        rw [Submodule.mem_orthogonal]
        intro z hz
        rw [LinearMap.mem_ker] at hz
        have h0 := congr_fun (congrArg WithLp.ofLp hz) ⟨0, 0⟩
        have h1 := congr_fun (congrArg WithLp.ofLp hz) ⟨1, 0⟩
        simp only [M, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
          Matrix.transpose_apply, coupledConMatrix_apply, PiLp.zero_apply] at h0 h1
        simp_rw [localConMatrix_inl, localConMatrix_inr] at h0 h1
        dsimp only [P] at h0 h1
        have hz0 : z (.inl 0) = 0 := by simpa [Fin.sum_univ_two] using h0
        have hz1 : z (.inl 1) = 0 := by simpa [Fin.sum_univ_two, hz0] using h1
        rw [PiLp.inner_apply, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_zero, add_zero]
        simp [hz0, hz1]
      have hMv : ‖M.toEuclideanLin v‖ = 1 := by
        rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, PiLp.norm_sq_eq_of_L2, Fintype.sum_sigma,
          Fin.sum_univ_two]
        have h0 : ∑ j : Fin (P.n 0), ‖(M.toEuclideanLin v) ⟨0, j⟩‖ ^ 2 = 1 := by
          rw [Fin.sum_univ_one]
          have hev : (M.toEuclideanLin v) ⟨0, 0⟩ = 1 := by
            simp only [M, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
              Matrix.transpose_apply, coupledConMatrix_apply, v]
            simp_rw [localConMatrix_inl, localConMatrix_inr]
            dsimp only [P]; simp [Fin.sum_univ_two]
          rw [hev, Real.norm_eq_abs]; norm_num
        have h1 : ∑ j : Fin (P.n 1), ‖(M.toEuclideanLin v) ⟨1, j⟩‖ ^ 2 = 0 := by
          rw [Fin.sum_univ_one]
          have hev : (M.toEuclideanLin v) ⟨1, 0⟩ = 0 := by
            simp only [M, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
              Matrix.transpose_apply, coupledConMatrix_apply, v]
            simp_rw [localConMatrix_inl, localConMatrix_inr]
            dsimp only [P]; simp [Fin.sum_univ_two]
          rw [hev, norm_zero, zero_pow (by norm_num)]
        rw [h0, h1]; norm_num
      have hv_norm : 100 < ‖v‖ := by
        rw [← sq_lt_sq₀ (by norm_num) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
          Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_zero, add_zero]
        simp [v]
      have hM_pos : 0 < M.minPosSingularValue := by
        rw [Matrix.minPosSingularValue_pos_iff]
        intro h0
        have h00 := congr_fun₂ h0 ⟨0, 0⟩ (.inl 0)
        dsimp only [M] at h00
        rw [Matrix.transpose_apply, coupledConMatrix_apply, localConMatrix_inl] at h00
        simp [P] at h00
      obtain ⟨-, -, -, hnorm_le⟩ := Matrix.norm_le_of_toEuclideanLin_eq_of_mem_orthogonal_ker
        (rfl : M.toEuclideanLin v = M.toEuclideanLin v) hv_orth
      have hmul : M.minPosSingularValue * ‖v‖ ≤ 1 := by
        rw [hMv] at hnorm_le
        exact (le_inv_mul_iff₀ hM_pos).mp hnorm_le
      nlinarith [mul_lt_mul_of_pos_left hv_norm hM_pos]

/-- **Source-discrepancy counterexample (`main.tex:726`)**: on `l = 2` agents with `G = ⊤`,
`W = G.lapMatrix ℝ`, `f^k(x) = x`, `A^k = 1`, `b^0 = ![1/10000]`, `b^1 = ![-1/10000]`,
`X^k = [-1/10000, 1/10000]`, all standing assumptions hold with interior saddle point
`(bx* = 0, by* = -1, bz* = ±1/20000)`, yet the literal unnormalized `λ_min^+(W)` dual-consensus
bound `(17 √2 L_ζ / 2) λ_min^+(W)` at `N = 1` starting from `bx₀ = 0` (omitting `2 √l * boundGradY`
in the denominator) strictly underestimates `‖commAction W (avg_v 0)‖`, whereas the repaired
`boundGradY`-divided bound holds. -/
theorem section7_lambdaMinPos_inversion_counterexample :
    ∃ (G : SimpleGraph (Fin 2)) (W : Matrix (Fin 2) (Fin 2) ℝ) (P : DistributedProgram 2)
      (gX : ∀ k, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → EuclideanSpace ℝ (Fin (P.n k)))
      (gTx : ∀ k, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P)
      (L : Fin 2 → ℝ) (bxStar : PrivateSpace P) (txStar : SharedSpace P)
      (bzStar byStar : DistDualSpace 2 P.m P.h)
      (tbyStar : DistDualSpace 2 P.mShared P.hShared) (tbzStar : SharedCopies P),
      let δ : ℝ := 1 / 10000
      P.nShared = 0 ∧ P.mShared = 0 ∧ P.hShared = 0 ∧
      G.Connected ∧ IsCommMatrix G W ∧ HasSmoothConvexObj P gX gTx L ∧
      IsDistSaddlePoint P W bxStar (constSharedCopies P txStar) bzStar byStar tbyStar tbzStar ∧
      (0 : PrivateSpace P) ∈ privateBoxSet P ∧ constSharedCopies P 0 ∈ sharedCopiesBox P ∧
      0 < stackedPrivateRadius P ∧ 0 < consRadiusZ P W ∧ 0 < dualRadiusY P gX ∧
      ‖bzStar‖ ≤ consRadiusZ P W ∧ ‖byStar‖ ≤ dualRadiusY P gX ∧
      ‖tbyStar‖ ≤ δ ∧ ‖tbzStar‖ ≤ δ ∧
      let r_x := stackedPrivateRadius P
      let r_z := consRadiusZ P W
      let r_y := dualRadiusY P gX
      let L_ζ := opWeightedLipschitz P W L r_x δ r_z r_y δ δ
      let avg := ballAlgWeightedAvg P W gX gTx L r_x δ r_z r_y δ δ
        (2 * r_z) (2 * r_y) (2 * δ) (2 * δ) 0 (constSharedCopies P 0) 1
      let avg_v := Optimization.sumRightPiLp avg
      0 < L_ζ ∧
      17 * Real.sqrt 2 * L_ζ / (2 * 1) * W.lambdaMinPos < ‖commAction W (avg_v 0)‖ ∧
      ‖commAction W (avg_v 0)‖ ≤
        9 * W.lambdaMinPos * L_ζ / (2 * Real.sqrt (2 * 2) * boundGradY P * (1 : ℕ)) := by
  let G : SimpleGraph (Fin 2) := ⊤
  have hG : G.Connected := connected_top le_rfl
  let W : Matrix (Fin 2) (Fin 2) ℝ := G.lapMatrix ℝ
  have hW : IsCommMatrix G W := connected_lapMatrix_isCommMatrix hG
  have hW_lam : W.lambdaMinPos = 2 := topLapMatrix_lambdaMinPos le_rfl
  have hW_norm : ‖W‖ = 2 := topLapMatrix_l2_opNorm le_rfl
  let δ : ℝ := 1 / 10000
  have hδ_pos : 0 < δ := by norm_num [δ]
  let P : DistributedProgram 2 :=
    { n := fun _ ↦ 1, nShared := 0, m := 1, h := 0, mShared := 0, hShared := 0
      f := fun _ x _ ↦ x 0
      A := fun _ ↦ 1
      b := fun k _ ↦ if k = 0 then δ else -δ
      C := fun _ ↦ 0, d := fun _ ↦ isEmptyElim
      ATilde := 0, bTilde := isEmptyElim, CTilde := 0, dTilde := isEmptyElim
      xLo := fun _ _ ↦ -δ, xHi := fun _ _ ↦ δ
      xTildeLo := isEmptyElim, xTildeHi := isEmptyElim }
  let gX : ∀ k, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P →
      EuclideanSpace ℝ (Fin (P.n k)) :=
    fun _ _ _ ↦ WithLp.toLp 2 ![1]
  let gTx : ∀ k, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P :=
    fun _ _ _ ↦ 0
  let L : Fin 2 → ℝ := fun _ ↦ 0
  let c0 : ∀ k, WithLp 2 (EuclideanSpace ℝ (Fin (P.n k)) × SharedSpace P) := fun _ ↦ 0
  let lin0 : ∀ k, WithLp 2 (EuclideanSpace ℝ (Fin (P.n k)) × SharedSpace P) :=
    fun _ ↦ WithLp.toLp 2 (WithLp.toLp 2 ![1], 0)
  have hObj : HasSmoothConvexObj P gX gTx L :=
    hasSmoothConvexObj_quad_shift P le_rfl c0 lin0 (fun _ ↦ 0)
      (fun k x tx ↦ by simp [P, lin0, WithLp.prod_inner_apply, PiLp.inner_apply])
      gX (fun _ _ _ ↦ by simp [gX, lin0]) gTx (fun _ _ _ ↦ by simp [gTx, lin0])
  let yStar : EuclideanSpace ℝ (Fin P.m ⊕ Fin P.h) :=
    WithLp.toLp 2 (Sum.elim ![-1] isEmptyElim)
  let byStar : DistDualSpace 2 P.m P.h := constDistDual 2 yStar
  let bzStar : DistDualSpace 2 P.m P.h :=
    WithLp.toLp 2 fun k ↦ WithLp.toLp 2 (Sum.elim (if k = 0 then ![δ / 2] else ![-(δ / 2)])
      isEmptyElim)
  have hres0 (k : Fin 2) : localResidual P k (0 : EuclideanSpace ℝ (Fin 1)) =
      WithLp.toLp 2 (Sum.elim (if k = 0 then ![-δ] else ![δ]) isEmptyElim) := by
    ext (i | j)
    · fin_cases i
      change (localResidual P k 0) (.inl 0) = _
      rw [localResidual_inl, localEqResidual_def]
      fin_cases k <;> simp [P]
    · exact isEmptyElim j
  have hcomm_bz : commAction W bzStar = WithLp.toLp 2
      (fun k ↦ WithLp.toLp 2 (Sum.elim (if k = 0 then ![δ] else ![-δ]) isEmptyElim)) := by
    ext k (i | j)
    · fin_cases i
      rw [commAction_apply_apply]
      change (W *ᵥ fun j ↦ bzStar j (.inl 0)) k = _
      rw [topLapMatrix_mulVec]
      fin_cases k <;> simp [Fin.sum_univ_two, bzStar] <;> ring
    · exact isEmptyElim j
  have hsp : IsDistSaddlePoint P W 0 (constSharedCopies P 0) bzStar byStar 0 0 := by
    refine ⟨⟨fun _ _ ↦ ⟨by change -δ ≤ 0; linarith, by change 0 ≤ δ; linarith⟩,
        fun _ i ↦ isEmptyElim i, Set.mem_univ _⟩,
      ⟨fun _ j ↦ isEmptyElim j, fun _ j ↦ isEmptyElim j, Set.mem_univ _⟩,
      fun ⟨bx', tbx', bz'⟩ _ ⟨by', tby', tbz'⟩ _ ↦ ?_⟩
    have hts : constSharedCopies P (0 : SharedSpace P) = 0 := Subsingleton.elim _ _
    have hs0 (tx : SharedSpace P) : sharedResidual P tx = 0 := Subsingleton.elim _ _
    have hL1 : distLagrangian P W (0, constSharedCopies P 0, bzStar) (by', tby', tbz') = 0 := by
      have hcomm_eq : ⟪bzStar, commAction W by'⟫_ℝ = ⟪commAction W bzStar, by'⟫_ℝ :=
        inner_commAction_comm hW.isSymm bzStar by'
      have hr_in (k : Fin 2) : ⟪by' k, localResidual P k 0⟫_ℝ =
          (if k = 0 then -δ else δ) * by' k (.inl 0) := by
        rw [hres0 k, PiLp.inner_apply, Fintype.sum_sum_type]
        simp only [P, Fin.sum_univ_one, Fin.sum_univ_zero, add_zero, RCLike.inner_apply,
          conj_trivial, Sum.elim_inl]
        fin_cases k <;> simp
      have hc_in : ⟪commAction W bzStar, by'⟫_ℝ = δ * by' 0 (.inl 0) - δ * by' 1 (.inl 0) := by
        rw [hcomm_bz, PiLp.inner_apply, Fin.sum_univ_two]
        simp [PiLp.inner_apply, Fintype.sum_sum_type, P, RCLike.inner_apply, conj_trivial]
        ring
      have hf0 (k : Fin 2) : P.f k 0 0 = 0 := by simp [P]
      rw [distLagrangian_def, hts, commAction_zero, inner_zero_right, add_zero, hcomm_eq, hc_in,
        Fin.sum_univ_two]
      simp_rw [PiLp.zero_apply, hs0, inner_zero_right, add_zero, hr_in, hf0]
      simp only [↓reduceIte, Fin.one_eq_zero_iff, Nat.succ_ne_self]
      ring
    have hL2 : distLagrangian P W (bx', tbx', bz') (byStar, 0, 0) = 0 := by
      have hlr (k : Fin 2) :
          (localResidual P k (bx' k)) (.inl 0) = bx' k 0 - if k = 0 then δ else -δ := by
        rw [localResidual_inl, localEqResidual_def]; fin_cases k <;> simp [P]
      have hy_in (k : Fin 2) : ⟪byStar k, localResidual P k (bx' k)⟫_ℝ =
          -(bx' k 0 - if k = 0 then δ else -δ) := by
        rw [PiLp.inner_apply, Fintype.sum_sum_type]
        have hP0 : (Finset.univ : Finset (Fin P.h)) = ∅ := rfl
        have hP1 : (Finset.univ : Finset (Fin P.m)) = {0} := by ext i; fin_cases i; simp
        simp only [byStar, constDistDual_apply, RCLike.inner_apply, conj_trivial, hP0, hP1,
          Finset.sum_empty, Finset.sum_singleton, add_zero, yStar, Sum.elim_inl,
          Matrix.cons_val_zero, hlr k]
        ring
      have hf (k : Fin 2) : P.f k (bx' k) (tbx' k) = bx' k 0 := rfl
      rw [distLagrangian_def, commAction_constDistDual hW, inner_zero_right, add_zero,
        Fin.sum_univ_two]
      simp_rw [hs0, inner_zero_right, inner_zero_left, add_zero, hy_in, hf]
      simp only [↓reduceIte, Fin.one_eq_zero_iff, Nat.succ_ne_self]
      ring
    linarith
  have hrx : stackedPrivateRadius P = Real.sqrt 2 * δ :=
    stacked_private_radius_eq_of_uniform P hδ_pos.le (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  have hmax_bx : maxGradNormBx P gX = Real.sqrt 2 := by
    refine le_antisymm ?_ ?_
    · rw [maxGradNormBx_def]
      refine csSup_le ⟨_, ⟨(0, (0 : SharedSpace P)), ⟨hsp.1.1, fun i ↦ isEmptyElim i⟩, rfl⟩⟩ ?_
      rintro _ ⟨⟨bx, tx⟩, _, rfl⟩
      rw [← sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num),
        PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      have hterm (k : Fin 2) : ‖gX k (bx k) tx‖ ^ 2 = 1 := by
        rw [PiLp.norm_sq_eq_of_L2]; simp [gX]
      rw [hterm 0]; norm_num
    · have hnorm : ‖WithLp.toLp 2 (fun k ↦ gX k ((0 : PrivateSpace P) k) 0)‖ = Real.sqrt 2 := by
        rw [← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num),
          PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
        have hterm (k : Fin 2) : ‖gX k ((0 : PrivateSpace P) k) 0‖ ^ 2 = 1 := by
          rw [PiLp.norm_sq_eq_of_L2]; simp [gX]
        rw [hterm 0]; norm_num
      exact hnorm ▸ norm_gradBx_le_maxGradNormBx hObj (bx := 0) (tx := 0) hsp.1.1
        (fun i ↦ isEmptyElim i)
  have hσ_c : ((coupledConMatrix P)ᵀ).minPosSingularValue = Real.sqrt 2 := by
    let M := (coupledConMatrix P)ᵀ
    have hM_ne : M.toEuclideanLin.toContinuousLinearMap ≠ 0 := fun h0 ↦ by
      let e₀ : EuclideanSpace ℝ (Fin P.m ⊕ Fin P.h) :=
        WithLp.toLp 2 (Sum.elim ![1] isEmptyElim)
      have h0' := congr_fun (congrArg WithLp.ofLp (ContinuousLinearMap.ext_iff.mp h0 e₀)) ⟨0, 0⟩
      simp only [LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply, Matrix.mulVec,
        dotProduct, Fintype.sum_sum_type, zero_apply, PiLp.zero_apply, M, Matrix.transpose_apply,
        coupledConMatrix_apply, localConMatrix_inl, e₀] at h0'
      simp [P] at h0'
    obtain ⟨w, -, hw_norm, hw_app⟩ :=
      M.toEuclideanLin.toContinuousLinearMap.exists_norm_eq_one_mem_ker_orthogonal_norm_apply_eq
        hM_ne
    rw [← Matrix.minPosSingularValue_eq_smallestNonzeroSingularValue] at hw_app
    have hw_sq : w (.inl 0) ^ 2 = 1 := by
      have h1 : ‖w‖ ^ 2 = 1 := by rw [hw_norm, one_pow]
      rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_zero,
        add_zero] at h1
      simpa [Real.norm_eq_abs, sq_abs] using h1
    have hMw : ‖M.toEuclideanLin w‖ = Real.sqrt 2 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num),
        PiLp.norm_sq_eq_of_L2, Fintype.sum_sigma, Fin.sum_univ_two]
      have hterm (k : Fin 2) : ∑ j : Fin (P.n k), ‖(M.toEuclideanLin w) ⟨k, j⟩‖ ^ 2 = 1 := by
        rw [Fin.sum_univ_one]
        have heval : (M.toEuclideanLin w) ⟨k, 0⟩ = w (.inl 0) := by
          simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, M,
            Matrix.transpose_apply, coupledConMatrix_apply, localConMatrix_inl]
          simp [P]
        rw [heval, Real.norm_eq_abs, sq_abs, hw_sq]
      rw [hterm 0, hterm 1]; norm_num
    exact hw_app.symm.trans hMw
  have hry : dualRadiusY P gX = Real.sqrt 2 := by
    rw [dualRadiusY_def, hmax_bx, hσ_c, Nat.cast_ofNat, mul_div_cancel_right₀ _
      (Real.sqrt_ne_zero'.mpr (by norm_num))]
  have hm_norm (k : Fin 2) : ‖(localConMatrix P k)ᵀ‖ = 1 := by
    classical
    simpa only [Real.sqrt_one] using l2_opNorm_transpose_fin_one_col (localConMatrix P k)
      zero_le_one (by
        ext i j; fin_cases i; fin_cases j
        rw [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_zero, add_zero,
          Matrix.conjTranspose_apply, star_trivial]
        change localConMatrix P k (.inl 0) 0 * localConMatrix P k (.inl 0) 0 = 1
        rw [localConMatrix_inl]; simp [P])
  have hMy : boundGradY P = 2 * δ := by
    have hrk (k : Fin 2) : privateRadius P k = δ :=
      box_radius_eq_of_symm P k hδ_pos.le rfl (fun _ ↦ rfl) (fun _ ↦ rfl)
    have hrhs (k : Fin 2) : ‖localConRhs P k‖ = δ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) hδ_pos.le, PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type,
        Fin.sum_univ_one, Fin.sum_univ_zero, add_zero, localConRhs_def]
      fin_cases k <;> simp [P]
    refine le_antisymm ?_ ?_
    · rw [boundGradY_def]
      refine csSup_le ⟨_, ⟨0, rfl⟩⟩ ?_
      rintro _ ⟨k, rfl⟩; dsimp only; rw [hm_norm k, hrk k, hrhs k]; ring_nf; exact le_rfl
    · have h0 := le_boundGradY P 0; rw [hm_norm 0, hrk 0, hrhs 0] at h0; linarith
  have hrz : consRadiusZ P W = 2 * δ := by
    rw [consRadiusZ_def, hMy, hW_lam, Nat.cast_ofNat,
      show Real.sqrt (2 * 2) = 2 by
        rw [show (2 * 2 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    ring
  have hbz_le : ‖bzStar‖ ≤ consRadiusZ P W := by
    rw [hrz, ← sq_le_sq₀ (norm_nonneg _) (by positivity), PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    have hk (k : Fin 2) : ‖bzStar k‖ ^ 2 = (δ / 2) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_zero,
        add_zero]
      fin_cases k <;> simp [bzStar, Real.norm_eq_abs, abs_of_pos hδ_pos]
    rw [hk 0, hk 1]; nlinarith [sq_nonneg δ]
  have hby_le : ‖byStar‖ ≤ dualRadiusY P gX := by
    rw [hry, ← sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num),
      PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    have hk (k : Fin 2) : ‖byStar k‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_zero,
        add_zero]
      simp [byStar, yStar]
    rw [hk 0, hk 1]; norm_num
  have hLxy : smoothLxy P = 1 := by
    have hsh : ‖(sharedConMatrix P)ᵀ‖ = 0 := by
      have h0 : (sharedConMatrix P)ᵀ = 0 := Subsingleton.elim _ _
      rw [h0, norm_zero]
    have hsup : sSup (Set.range fun k : Fin 2 ↦ ‖(localConMatrix P k)ᵀ‖) = 1 := by
      refine le_antisymm (csSup_le ⟨_, ⟨0, rfl⟩⟩ fun _ ⟨k, hk⟩ ↦ hk ▸ (hm_norm k).le) ?_
      exact hm_norm 0 ▸ le_csSup (Set.finite_range _).bddAbove ⟨0, rfl⟩
    rw [smoothLxy_def, hsup, hsh, max_eq_left zero_le_one]
  have hLxx : smoothLxx L = 0 := by
    refine le_antisymm ?_ (smoothLxx_nonneg fun _ ↦ le_rfl)
    rw [smoothLxx_def]; exact csSup_le ⟨_, ⟨0, rfl⟩⟩ fun _ ⟨_, hk⟩ ↦ hk ▸ le_rfl
  let r_x := stackedPrivateRadius P
  let r_z := consRadiusZ P W
  let r_y := dualRadiusY P gX
  let L_ζ := opWeightedLipschitz P W L r_x δ r_z r_y δ δ
  have hr_x : 0 < r_x := by change 0 < stackedPrivateRadius P; rw [hrx]; positivity
  have hr_z : 0 < r_z := by change 0 < consRadiusZ P W; rw [hrz]; positivity
  have hr_y : 0 < r_y := by change 0 < dualRadiusY P gX; rw [hry]; positivity
  have hL_ge : 8 * Real.sqrt 2 * δ ≤ L_ζ := by
    have hle : r_y * r_z * ‖W‖ ≤ Real.sqrt 2 * Real.sqrt (r_x ^ 2 + δ ^ 2) *
          Real.sqrt (r_y ^ 2 + δ ^ 2) * smoothLxy P + δ * δ * ‖W‖ + r_y * r_z * ‖W‖ := by
        have h1 : 0 ≤ Real.sqrt 2 * Real.sqrt (r_x ^ 2 + δ ^ 2) *
            Real.sqrt (r_y ^ 2 + δ ^ 2) * smoothLxy P :=
          mul_nonneg (by positivity) (smoothLxy_nonneg P)
        have h2 : 0 ≤ δ * δ * ‖W‖ := by positivity
        linarith
    have hterm : r_y * r_z * ‖W‖ = 4 * Real.sqrt 2 * δ := by
      dsimp only [r_y, r_z]; rw [hry, hrz, hW_norm]; ring
    dsimp only [L_ζ]; rw [opWeightedLipschitz_def, hLxx, mul_zero]
    exact (by linarith [hterm] : 8 * Real.sqrt 2 * δ ≤ 2 * (r_y * r_z * ‖W‖)).trans
      (mul_le_mul_of_nonneg_left (hle.trans (le_max_right _ _)) zero_le_two)
  have hL_pos : 0 < L_ζ := lt_of_lt_of_le (by positivity) hL_ge
  have hL_le : L_ζ ≤ 36 * δ := by
    have hrt2 : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hx_le : Real.sqrt (r_x ^ 2 + δ ^ 2) ≤ 2 * δ := by
      rw [Real.sqrt_le_left (by positivity)]
      dsimp only [r_x]; rw [hrx, mul_pow, Real.sq_sqrt (by norm_num)]; nlinarith [sq_nonneg δ]
    have hy_le : Real.sqrt (r_y ^ 2 + δ ^ 2) ≤ 2 := by
      rw [Real.sqrt_le_left (by positivity)]
      dsimp only [r_y]; rw [hry, Real.sq_sqrt (by norm_num)]; norm_num [δ]
    have hprod1 : Real.sqrt 2 * Real.sqrt (r_x ^ 2 + δ ^ 2) * Real.sqrt (r_y ^ 2 + δ ^ 2) ≤
        8 * δ := by
      have h1 : Real.sqrt 2 * Real.sqrt (r_x ^ 2 + δ ^ 2) ≤ 2 * (2 * δ) :=
        mul_le_mul hrt2.le hx_le (Real.sqrt_nonneg _) zero_le_two
      have h2 := mul_le_mul h1 hy_le (Real.sqrt_nonneg _) (by positivity)
      linarith
    have h2 : δ * δ * 2 ≤ 2 * δ := by nlinarith [show δ ≤ 1 by norm_num [δ]]
    have h3 : r_y * r_z * 2 ≤ 8 * δ := by dsimp only [r_y, r_z]; rw [hry, hrz]; nlinarith [hrt2]
    dsimp only [L_ζ]
    rw [opWeightedLipschitz_def, hLxx, mul_zero, hLxy, mul_one, hW_norm,
      max_eq_right (by positivity)]
    linarith
  let avg := ballAlgWeightedAvg P W gX gTx L r_x δ r_z r_y δ δ
    (2 * r_z) (2 * r_y) (2 * δ) (2 * δ) 0 (constSharedCopies P 0) 1
  let avg_v := Optimization.sumRightPiLp avg
  have havg_v0 : avg_v 0 = (r_y ^ 2 / L_ζ) •
      WithLp.toLp 2 (fun k : Fin 2 ↦ localResidual P k (0 : EuclideanSpace ℝ (Fin 1))) := by
    let raw : DistDualSpace 2 P.m P.h :=
      (r_y ^ 2 / L_ζ) • WithLp.toLp 2 (fun k : Fin 2 ↦ localResidual P k 0)
    have hres_n : ‖WithLp.toLp 2 (fun k : Fin 2 ↦ localResidual P k 0)‖ = Real.sqrt 2 * δ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), mul_pow, Real.sq_sqrt (by norm_num),
        PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      have hk (k : Fin 2) : ‖localResidual P k 0‖ ^ 2 = δ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_zero,
          add_zero, hres0 k]
        fin_cases k <;> simp [Real.norm_eq_abs, sq_abs]
      rw [hk 0, hk 1]; ring
    have hnorm_raw : ‖raw‖ ≤ 2 * r_y := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), hres_n]
      have hdiv_le : r_y ^ 2 / L_ζ ≤ 2 / (8 * Real.sqrt 2 * δ) := by
        rw [div_le_div_iff₀ hL_pos (by positivity)]
        have hsq : r_y ^ 2 = 2 := by dsimp [r_y]; rw [hry, Real.sq_sqrt (by norm_num)]
        nlinarith [hL_ge]
      calc (r_y ^ 2 / L_ζ) * (Real.sqrt 2 * δ)
          ≤ (2 / (8 * Real.sqrt 2 * δ)) * (Real.sqrt 2 * δ) :=
            mul_le_mul_of_nonneg_right hdiv_le (by positivity)
        _ = 1 / 4 := by field_simp [hδ_pos.ne']; norm_num
        _ ≤ 2 * r_y := by
            dsimp [r_y]; rw [hry]
            have h14 : (1 : ℝ) < Real.sqrt 2 := by
              rw [← sq_lt_sq₀ zero_le_one (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num)]
              norm_num
            linarith
    have hraw_mem : raw ∈ ballAlgDualBlocks P (2 * r_y) (2 * δ) (2 * δ) 0 := by
      rw [ballAlgDualBlocks_zero]; exact ⟨fun _ j ↦ isEmptyElim j, by simpa using hnorm_raw⟩
    have heval := ballAlgWeightedAvg_one_apply (r_x := r_x) (r_tbx := δ) (r_z := r_z)
      (r_y := r_y) (r_ty := δ) (r_tz := δ) (Rhat_z := 2 * r_z) (Rhat_y := 2 * r_y)
      (Rhat_ty := 2 * δ) (Rhat_tz := 2 * δ) W gX gTx L hr_x hδ_pos hr_z hr_y hδ_pos hδ_pos
      (by positivity) (by positivity) (by positivity) (by positivity)
      hsp.1.1 (tbx₀ := constSharedCopies P 0) (fun _ i ↦ isEmptyElim i) (.inr 0)
    change avg (.inr 0) = _
    dsimp only [avg]
    rw [heval]
    have hstep : decentralizedInit P 0 (constSharedCopies P 0) (.inr 0) -
          ((1 / L_ζ) / saddleBlockWeights r_x δ r_z r_y δ δ (.inr 0)) •
            distSaddleOp P W gX gTx (decentralizedInit P 0 (constSharedCopies P 0)) (.inr 0) =
        raw := by
      have hcoef : 1 / L_ζ / (r_y⁻¹ ^ 2) = r_y ^ 2 / L_ζ := by
        have hry0 : r_y ≠ 0 := hr_y.ne'; field_simp [hry0]
      refine PiLp.ext fun k ↦ ?_
      rw [decentralizedInit_def, PiLp.sub_apply, mkSaddleState_inr_zero, PiLp.zero_apply, zero_sub,
        PiLp.smul_apply, saddleBlockWeights_inr_zero, distSaddleOp_inr_zero_apply,
        mkSaddleState_inl_zero, mkSaddleState_inl_two, commAction_zero]
      simp_rw [PiLp.zero_apply]; rw [add_zero, smul_neg, neg_neg, hcoef]; rfl
    rw [hstep, Optimization.metricProj_eq_self hraw_mem]
  have hcomm_norm : Real.sqrt 2 / 9 ≤ ‖commAction W (avg_v 0)‖ := by
    have hcomm_eq : commAction W (avg_v 0) = (2 : ℝ) • avg_v 0 := by
      ext k (i | j)
      · fin_cases i
        rw [havg_v0, commAction_apply_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul]
        change (W *ᵥ fun j ↦ (r_y ^ 2 / L_ζ) * (localResidual P j 0) (.inl 0)) k =
          2 * ((r_y ^ 2 / L_ζ) * (localResidual P k 0) (.inl 0))
        rw [topLapMatrix_mulVec]
        have hsum : ∑ j : Fin 2, (r_y ^ 2 / L_ζ) * (localResidual P j 0) (.inl 0) = 0 := by
          rw [Fin.sum_univ_two, hres0 0, hres0 1]; simp
        rw [hsum, sub_zero, Nat.cast_ofNat]
      · exact isEmptyElim j
    have hnorm_v0 : ‖avg_v 0‖ = (r_y ^ 2 / L_ζ) * (Real.sqrt 2 * δ) := by
      rw [havg_v0, norm_smul, Real.norm_of_nonneg (by positivity)]
      congr 1
      rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), mul_pow, Real.sq_sqrt (by norm_num),
        PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      have hk (k : Fin 2) : ‖localResidual P k 0‖ ^ 2 = δ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_zero,
          add_zero, hres0 k]
        fin_cases k <;> simp [Real.norm_eq_abs, sq_abs]
      rw [hk 0, hk 1]; ring
    rw [hcomm_eq, norm_smul, Real.norm_of_nonneg (by norm_num), hnorm_v0]
    have hry2 : r_y ^ 2 = 2 := by dsimp only [r_y]; rw [hry, Real.sq_sqrt (by norm_num)]
    rw [hry2]
    calc Real.sqrt 2 / 9 = 2 * ((2 / (36 * δ)) * (Real.sqrt 2 * δ)) := by
          field_simp [hδ_pos.ne']; ring
      _ ≤ 2 * ((2 / L_ζ) * (Real.sqrt 2 * δ)) := by
          gcongr
  have hlit_lt : 17 * Real.sqrt 2 * L_ζ / (2 * 1) * W.lambdaMinPos <
      ‖commAction W (avg_v 0)‖ := by
    have hrt2 : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hnum : 17 * Real.sqrt 2 * L_ζ / (2 * 1) * W.lambdaMinPos ≤ 17 * 2 * (36 * δ) := by
      rw [hW_lam]
      calc 17 * Real.sqrt 2 * L_ζ / (2 * 1) * 2
          = 17 * Real.sqrt 2 * L_ζ := by ring
        _ ≤ 17 * 2 * (36 * δ) := by gcongr
    have hgap : (17 * 2 * (36 * δ)) ^ 2 < (Real.sqrt 2 / 9) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num [δ]
    have hlt := lt_of_pow_lt_pow_left₀ 2 (by positivity) hgap
    linarith
  have hrep : ‖commAction W (avg_v 0)‖ ≤
      9 * W.lambdaMinPos * L_ζ / (2 * Real.sqrt (2 * 2) * boundGradY P * (1 : ℕ)) := by
    have hx_init : ‖(0 : PrivateSpace P) - 0‖ ≤ r_x := by simp [hr_x.le]
    have hrates := decentralized_ergodic_convergence_rates_centered (r_x := r_x) (r_tbx := δ)
      (r_z := r_z) (r_y := r_y) (r_ty := δ) (r_tz := δ) hW hObj hr_x hδ_pos hr_z hr_y hδ_pos
      hδ_pos hsp hbz_le hby_le (by simp [hδ_pos.le]) (by simp [hδ_pos.le])
      hsp.1.1 hsp.1.2.1 hx_init (by simp [hδ_pos.le]) hL_pos zero_lt_one
    exact commAction_by_bound_of_consRadiusZ W (by rw [hMy]; positivity) (by rw [hW_lam]; norm_num)
      zero_lt_one hrates.2.2.2.1
  exact ⟨G, W, P, gX, gTx, L, 0, 0, bzStar, byStar, 0, 0, rfl, rfl, rfl,
    hG, hW, hObj, hsp, hsp.1.1, hsp.1.2.1,
    hr_x, hr_z, hr_y, hbz_le, hby_le,
    by simp, by simp, hL_pos, hlit_lt, hrep⟩

end ResidualCounterexamples

/-! ### 2. Joint Non-Vacuity Ergodic Convergence Witnesses -/

section ErgodicConvergenceWitnesses

private lemma threeBusDCOPF_boundGradY_pos :
    0 < boundGradY threeBusDCOPF.toDistributedProgram := by
  let P := threeBusDCOPF.toDistributedProgram
  by_contra hle
  push Not at hle
  have hnorm_pos (k : Fin 3) : 0 < ‖(localConMatrix P k)ᵀ‖ :=
    norm_pos_iff.mpr (Matrix.minPosSingularValue_pos_iff.mp
      (minPosSingularValue_localConMatrix_transpose_pos threeBusDCOPF k))
  have hpr_zero (k : Fin 3) : privateRadius P k = 0 := by
    have hk := le_boundGradY P k
    have hmul0 : ‖(localConMatrix P k)ᵀ‖ * privateRadius P k ≤ 0 := by
      linarith [norm_nonneg (localConRhs P k)]
    have hmul_ge0 : 0 ≤ ‖(localConMatrix P k)ᵀ‖ * privateRadius P k :=
      mul_nonneg (hnorm_pos k).le (privateRadius_nonneg P k)
    exact (mul_eq_zero.mp (le_antisymm hmul0 hmul_ge0)).resolve_left (hnorm_pos k).ne'
  have hstacked_le : stackedPrivateRadius P ≤ 0 := by
    rw [stackedPrivateRadius_def]
    refine csSup_le ⟨_, ⟨0, zero_mem_privateBoxSet_threeBusDCOPF, rfl⟩⟩ ?_
    rintro _ ⟨bx, hbx, rfl⟩
    rw [← sq_le_sq₀ (norm_nonneg _) le_rfl, zero_pow two_ne_zero, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_nonpos fun k _ ↦ ?_
    have hkn : ‖bx k‖ ≤ 0 := (norm_le_privateRadius (hbx k)).trans_eq (hpr_zero k)
    rw [le_antisymm hkn (norm_nonneg _), zero_pow two_ne_zero]
  linarith [stackedPrivateRadius_threeBusDCOPF_pos]

/-- Joint ergodic convergence witness on the three-bus connected DC-OPF network `threeBusDCOPF`
with `G = ⊤` and `W = G.lapMatrix ℝ`: for every `N ≥ 1`, `ballAlgWeightedAvg` satisfies the
repaired `O(1/N)` objective upper/lower suboptimality bounds, the repaired `maxGradNormBx`-divided
coupled constraint violation bound, and the repaired `boundGradY`-divided dual-consensus bound. -/
theorem threeBusDCOPF_ergodic_convergence_witness :
    let G : SimpleGraph (Fin 3) := ⊤
    let W : Matrix (Fin 3) (Fin 3) ℝ := G.lapMatrix ℝ
    let P := threeBusDCOPF.toDistributedProgram
    let r_x := stackedPrivateRadius P
    let r_z := consRadiusZ P W
    let r_y := dualRadiusY P threeBusDCOPF.gradX
    let L := threeBusDCOPF.lipCost
    let L_ζ := opWeightedLipschitz P W L r_x 1 r_z r_y 1 1
    ∃ (bzStar : DistDualSpace 3 P.m P.h) (tbzStar : SharedCopies P),
      G.Connected ∧ IsCommMatrix G W ∧ HasSmoothConvexObj P threeBusDCOPF.gradX
        threeBusDCOPF.gradTx L ∧
      IsDistSaddlePoint P W threeBusBxStar 0 bzStar (constDistDual 3 threeBusYStar) 0 tbzStar ∧
      0 < r_x ∧ 0 < r_z ∧ 0 < r_y ∧
      ‖bzStar‖ ≤ r_z ∧ ‖constDistDual 3 threeBusYStar‖ ≤ r_y ∧
      0 < L_ζ ∧
      ∀ N : ℕ, 0 < N →
        let avg := ballAlgWeightedAvg P W threeBusDCOPF.gradX threeBusDCOPF.gradTx L
          r_x 1 r_z r_y 1 1 (2 * r_z) (2 * r_y) 2 2 0 0 N
        let avg_u := Optimization.sumLeftPiLp avg
        let avg_v := Optimization.sumRightPiLp avg
        avg_u ∈ algPrimalSet P ∧
        distPrimalObj P (avg_u 0) (avg_u 1) - primalObj P threeBusBxStar 0 ≤
          3 * L_ζ / (2 * (N : ℝ)) ∧
        ‖coupledViolation P (avg_u 0)‖ ≤
          9 * ((coupledConMatrix P)ᵀ).minPosSingularValue * L_ζ /
            (2 * maxGradNormBx P threeBusDCOPF.gradX * (N : ℝ)) ∧
        ‖commAction W (avg_v 0)‖ ≤
          9 * W.lambdaMinPos * L_ζ /
            (2 * Real.sqrt (2 * 3) * boundGradY P * (N : ℝ)) ∧
        primalObj P threeBusBxStar 0 - distPrimalObj P (avg_u 0) (avg_u 1) ≤
          ‖threeBusYStar‖ * ‖coupledViolation P (avg_u 0)‖ +
            ‖tbzStar‖ * ‖commAction W (avg_u 1)‖ := by
  intro G W P r_x r_z r_y L L_ζ
  have hG : G.Connected := connected_top (by norm_num)
  have hW : IsCommMatrix G W := connected_lapMatrix_isCommMatrix hG
  have hW_lam : W.lambdaMinPos = 3 := topLapMatrix_lambdaMinPos (by norm_num)
  have hObj := hasSmoothConvexObj_dcOPF threeBusDCOPF_hasSmoothConvexCost
  have hr_x : 0 < r_x := stackedPrivateRadius_threeBusDCOPF_pos
  have hr_y : 0 < r_y := dualRadiusY_threeBusDCOPF_pos
  have hr_z : 0 < r_z := by
    change 0 < consRadiusZ P W
    rw [consRadiusZ_def]
    exact div_pos (mul_pos (Real.sqrt_pos.mpr (by norm_num)) threeBusDCOPF_boundGradY_pos)
      (by rw [hW_lam]; norm_num)
  obtain ⟨bzStar, tbzStar, hsp, hbz_le, hby_le, -, htbz_le, -, -, -⟩ :=
    exists_ballAlg_distSaddlePoint_of_interior hW hObj isCentralSaddlePoint_threeBusDCOPF
      threeBusBxStar_mem_interior_privateBoxSet (zero_mem_interior_sharedBox_dcOPF threeBusDCOPF)
      threeBusYStar_mem_orthogonal_ker_coupledConMatrix (Submodule.zero_mem _)
  have hconst0 : constSharedCopies P (0 : SharedSpace P) = 0 := Subsingleton.elim _ _
  have htby0 : constDistDual 3
      (((3 : ℕ) : ℝ)⁻¹ • (0 : EuclideanSpace ℝ (Fin P.mShared ⊕ Fin P.hShared))) = 0 :=
    Subsingleton.elim _ _
  rw [htby0] at hsp
  have hW_norm : ‖W‖ = 3 := topLapMatrix_l2_opNorm (by norm_num)
  have hL_pos : 0 < L_ζ := by
    dsimp only [L_ζ]
    rw [opWeightedLipschitz_def]
    have h1 : 0 ≤ Real.sqrt 2 * Real.sqrt (r_x ^ 2 + 1 ^ 2) *
        Real.sqrt (r_y ^ 2 + 1 ^ 2) * smoothLxy P :=
      mul_nonneg (by positivity) (smoothLxy_nonneg P)
    have h2 : 0 < (1 : ℝ) * 1 * ‖W‖ := by rw [hW_norm]; norm_num
    have h3 : 0 ≤ r_y * r_z * ‖W‖ := by positivity
    exact mul_pos two_pos (lt_max_of_lt_right (by linarith))
  have hx_init : ‖(0 : PrivateSpace P) - threeBusBxStar‖ ≤ r_x := by
    rw [zero_sub, norm_neg]
    exact norm_le_stackedPrivateRadius (interior_subset threeBusBxStar_mem_interior_privateBoxSet)
  have hmax_bx_pos : 0 < maxGradNormBx P threeBusDCOPF.gradX := by
    by_contra hle
    push Not at hle
    have h0 : maxGradNormBx P threeBusDCOPF.gradX = 0 :=
      le_antisymm hle (maxGradNormBx_nonneg P threeBusDCOPF.gradX)
    have hr0 : dualRadiusY P threeBusDCOPF.gradX = 0 := by
      rw [dualRadiusY_def, h0, mul_zero, zero_div]
    linarith [dualRadiusY_threeBusDCOPF_pos]
  have hcons_tz0 : consRadiusTildeZ P W threeBusDCOPF.gradTx = 0 := by
    have hm0 : maxLocalGradNormTx P threeBusDCOPF.gradTx = 0 := by
      refine le_antisymm ?_ (maxLocalGradNormTx_nonneg P threeBusDCOPF.gradTx)
      rw [maxLocalGradNormTx_def]
      refine csSup_le ⟨_, ⟨0, 0, zero_mem_privateBoxSet_threeBusDCOPF 0, 0,
        fun i ↦ Fin.elim0 i, rfl⟩⟩ fun _ ⟨_, _, _, _, _, hr⟩ ↦ ?_
      rw [hr, DCOptimalPowerFlow.gradTx_apply, norm_zero]
    have hm1 : maxGradNormTx P threeBusDCOPF.gradTx = 0 := by
      refine le_antisymm ?_ (maxGradNormTx_nonneg P threeBusDCOPF.gradTx)
      rw [maxGradNormTx_def]
      refine csSup_le ⟨_, ⟨(0, 0), ⟨zero_mem_privateBoxSet_threeBusDCOPF,
        fun i ↦ Fin.elim0 i⟩, rfl⟩⟩ fun _ ⟨_, _, hr⟩ ↦ ?_
      rw [← hr]; simp [DCOptimalPowerFlow.gradTx_apply]
    simp [consRadiusTildeZ_def, boundGradTx_def, hm0, dualRadiusTildeY_def, hm1]
  refine ⟨bzStar, tbzStar, hG, hW, hObj, hconst0 ▸ hsp, hr_x, hr_z, hr_y, hbz_le, hby_le,
    hL_pos, fun N hN ↦ ?_⟩
  have hrates := decentralized_ergodic_convergence_rates_centered (r_x := r_x) (r_tbx := 1)
    (r_z := r_z) (r_y := r_y) (r_ty := 1) (r_tz := 1) hW hObj hr_x zero_lt_one hr_z hr_y
    zero_lt_one zero_lt_one hsp hbz_le hby_le (by simp) (by rw [hcons_tz0] at htbz_le; linarith)
    zero_mem_privateBoxSet_threeBusDCOPF (tbx₀ := constSharedCopies P 0)
    (fun _ i ↦ Fin.elim0 i) hx_init
    (by rw [sub_self, norm_zero]; exact zero_le_one)
    hL_pos hN
  rw [show (2 : ℝ) * 1 = 2 by norm_num] at hrates
  have hmem := (decentralized_ergodic_convergence_rates (r_x := r_x) (r_tbx := 1)
    (r_z := r_z) (r_y := r_y) (r_ty := 1) (r_tz := 1) (Rhat_z := 2 * r_z) (Rhat_y := 2 * r_y)
    (Rhat_ty := 2) (Rhat_tz := 2) hW hObj hr_x zero_lt_one hr_z hr_y zero_lt_one zero_lt_one
    (by linarith) (by linarith) (by norm_num) (by norm_num) hsp hbz_le hby_le (by simp)
    (by rw [hcons_tz0] at htbz_le; linarith)
    zero_mem_privateBoxSet_threeBusDCOPF (tbx₀ := constSharedCopies P 0)
    (fun _ i ↦ Fin.elim0 i) hL_pos hN).1
  have hmem_alg : Optimization.sumLeftPiLp (ballAlgWeightedAvg P W threeBusDCOPF.gradX
      threeBusDCOPF.gradTx L r_x 1 r_z r_y 1 1 (2 * r_z) (2 * r_y) 2 2 0
      (constSharedCopies P 0) N) ∈ algPrimalSet P :=
    ballAlgPrimalSet_subset_algPrimalSet P _ hmem
  have htby0' : constDistDual 3 (0 : EuclideanSpace ℝ (Fin P.mShared ⊕ Fin P.hShared)) = 0 :=
    Subsingleton.elim _ _
  have hsub := primalObj_sub_distPrimalObj_le_const (tyStar := 0) hW
    (by simpa [htby0'] using hsp) hmem_alg
  simp only [norm_zero, zero_mul, add_zero] at hsub
  rw [← hconst0]
  refine ⟨hmem_alg, hrates.1, ?_, ?_, hsub⟩
  · exact coupledViolation_bound_of_dualRadiusY threeBusDCOPF.gradX hmax_bx_pos
      (minPosSingularValue_coupledConMatrix_transpose_pos threeBusDCOPF) hN hrates.2.1
  · exact commAction_by_bound_of_consRadiusZ W threeBusDCOPF_boundGradY_pos
      (by rw [hW_lam]; norm_num) hN hrates.2.2.2.1

/-- Joint full-features ergodic convergence witness on a two-agent smooth quadratic program with
simultaneously positive `n, nShared, m, h, mShared, hShared`, active equality constraints, strictly
slack inequality constraints, strictly interior KKT saddle point, and strictly positive canonical
Section 6 radii `(r_x, r_tbx, r_z, r_y, r_ty, r_tz)`, firing `canonicalOpWeightedLipschitz`,
`decentralized_ergodic_convergence_rates_centered`, all four repaired residual rates,
`norm_sharedViolation_apply_le`, and `primalObj_sub_distPrimalObj_le_const` for every `N ≥ 1`. -/
theorem fullFeatures_ergodic_convergence_witness :
    ∃ (G : SimpleGraph (Fin 2)) (W : Matrix (Fin 2) (Fin 2) ℝ) (P : DistributedProgram 2)
      (gX : ∀ k, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → EuclideanSpace ℝ (Fin (P.n k)))
      (gTx : ∀ k, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P)
      (L : Fin 2 → ℝ) (bxStar : PrivateSpace P) (txStar : SharedSpace P)
      (bzStar byStar : DistDualSpace 2 P.m P.h)
      (yStar : EuclideanSpace ℝ (Fin P.m ⊕ Fin P.h))
      (tyStar : EuclideanSpace ℝ (Fin P.mShared ⊕ Fin P.hShared))
      (tbzStar : SharedCopies P),
      (∀ k, 0 < P.n k) ∧ 0 < P.nShared ∧ 0 < P.m ∧ 0 < P.h ∧ 0 < P.mShared ∧ 0 < P.hShared ∧
      G.Connected ∧ IsCommMatrix G W ∧ HasSmoothConvexObj P gX gTx L ∧
      (∀ k, 0 < L k) ∧
      byStar = constDistDual 2 yStar ∧
      IsDistSaddlePoint P W bxStar (constSharedCopies P txStar) bzStar
        byStar (constDistDual 2 ((2 : ℝ)⁻¹ • tyStar)) tbzStar ∧
      (0 : PrivateSpace P) ∈ privateBoxSet P ∧ (0 : SharedCopies P) ∈ sharedCopiesBox P ∧
      0 < stackedPrivateRadius P ∧ 0 < sharedCopiesRadius P ∧
      0 < consRadiusZ P W ∧ 0 < dualRadiusY P gX ∧
      0 < dualRadiusTildeY P gTx ∧ 0 < consRadiusTildeZ P W gTx ∧
      ‖bzStar‖ ≤ consRadiusZ P W ∧ ‖byStar‖ ≤ dualRadiusY P gX ∧
      ‖constDistDual 2 ((2 : ℝ)⁻¹ • tyStar)‖ ≤ dualRadiusTildeY P gTx ∧
      ‖tbzStar‖ ≤ consRadiusTildeZ P W gTx ∧
      0 < canonicalOpWeightedLipschitz P W gX gTx L ∧
      ∀ N : ℕ, 0 < N →
        let r_x := stackedPrivateRadius P
        let r_tbx := sharedCopiesRadius P
        let r_z := consRadiusZ P W
        let r_y := dualRadiusY P gX
        let r_ty := dualRadiusTildeY P gTx
        let r_tz := consRadiusTildeZ P W gTx
        let L_ζ := canonicalOpWeightedLipschitz P W gX gTx L
        let avg := ballAlgWeightedAvg P W gX gTx L r_x r_tbx r_z r_y r_ty r_tz
          (2 * r_z) (2 * r_y) (2 * r_ty) (2 * r_tz) 0 0 N
        let avg_u := Optimization.sumLeftPiLp avg
        let avg_v := Optimization.sumRightPiLp avg
        avg_u ∈ algPrimalSet P ∧
        distPrimalObj P (avg_u 0) (avg_u 1) - primalObj P bxStar txStar ≤
          3 * L_ζ / (2 * (N : ℝ)) ∧
        ‖coupledViolation P (avg_u 0)‖ ≤
          9 * ((coupledConMatrix P)ᵀ).minPosSingularValue * L_ζ /
            (2 * maxGradNormBx P gX * (N : ℝ)) ∧
        ‖sharedViolation P ((2 : ℝ)⁻¹ • ∑ k : Fin 2, avg_u 1 k)‖ ≤
          9 * ((sharedConMatrix P)ᵀ).minPosSingularValue * L_ζ /
            (2 * (2 : ℝ) * maxGradNormTx P gTx * (N : ℝ)) ∧
        ‖commAction W (avg_v 0)‖ ≤
          9 * W.lambdaMinPos * L_ζ /
            (2 * Real.sqrt (2 * 2) * boundGradY P * (N : ℝ)) ∧
        ‖commAction W (avg_u 1)‖ ≤
          9 * W.lambdaMinPos * L_ζ /
            (2 * Real.sqrt (2 * 2) * boundGradTx P gTx * (N : ℝ)) ∧
        (∀ k : Fin 2, ‖sharedViolation P (avg_u 1 k)‖ ≤
          9 * ((sharedConMatrix P)ᵀ).minPosSingularValue * L_ζ /
            (2 * (2 : ℝ) * maxGradNormTx P gTx * (N : ℝ)) +
            ‖sharedConMatrix P‖ * (9 * L_ζ / (2 * Real.sqrt (2 * 2) * boundGradTx P gTx *
              (N : ℝ)))) ∧
        primalObj P bxStar txStar - distPrimalObj P (avg_u 0) (avg_u 1) ≤
          ‖yStar‖ * ‖coupledViolation P (avg_u 0)‖ +
            ‖tyStar‖ * ‖sharedViolation P ((2 : ℝ)⁻¹ • ∑ k : Fin 2, avg_u 1 k)‖ +
            ‖tbzStar‖ * ‖commAction W (avg_u 1)‖ := by
  let G : SimpleGraph (Fin 2) := ⊤
  have hG : G.Connected := connected_top le_rfl
  let W : Matrix (Fin 2) (Fin 2) ℝ := G.lapMatrix ℝ
  have hW : IsCommMatrix G W := connected_lapMatrix_isCommMatrix hG
  have hW_lam : W.lambdaMinPos = 2 := topLapMatrix_lambdaMinPos le_rfl
  let P : DistributedProgram 2 :=
    { n := fun _ ↦ 2, nShared := 2, m := 1, h := 1, mShared := 1, hShared := 1
      f := fun _ x tx ↦ (1 / 2 : ℝ) * ((x 0 ^ 2 + x 1 ^ 2) + (tx 0 ^ 2 + tx 1 ^ 2))
      A := fun _ ↦ Matrix.of ![![1, 0]], b := fun _ _ ↦ 1
      C := fun _ ↦ Matrix.of ![![0, 1]], d := fun _ _ ↦ 1
      ATilde := Matrix.of ![![1, 0]], bTilde := ![1]
      CTilde := Matrix.of ![![0, 1]], dTilde := ![1]
      xLo := fun _ _ ↦ -2, xHi := fun _ _ ↦ 2
      xTildeLo := fun _ ↦ -2, xTildeHi := fun _ ↦ 2 }
  let gX : ∀ k, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P →
      EuclideanSpace ℝ (Fin (P.n k)) :=
    fun _ x _ ↦ x
  let gTx : ∀ k, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P :=
    fun _ _ tx ↦ tx
  let L : Fin 2 → ℝ := fun _ ↦ 1
  have hObj : HasSmoothConvexObj P gX gTx L :=
    hasSmoothConvexObj_quad_shift P zero_le_one (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
      (fun k x tx ↦ by
        rw [sub_zero, inner_zero_left, add_zero, add_zero, WithLp.prod_norm_sq_eq_of_L2,
          PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_two]
        simp [P, Real.norm_eq_abs, sq_abs])
      gX (fun _ x _ ↦ by simp [gX]) gTx (fun _ _ tx ↦ by simp [gTx])
  let bxStar : PrivateSpace P := WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 ![1, 0]
  let txStar : SharedSpace P := WithLp.toLp 2 ![1, 0]
  let yStar : EuclideanSpace ℝ (Fin P.m ⊕ Fin P.h) := WithLp.toLp 2 (Sum.elim ![-1] ![0])
  let tyStar : EuclideanSpace ℝ (Fin P.mShared ⊕ Fin P.hShared) :=
    WithLp.toLp 2 (Sum.elim ![-2] ![0])
  have hbx_mem : bxStar ∈ privateBoxSet P := fun _ i ↦ by
    fin_cases i <;> exact ⟨by change (-2 : ℝ) ≤ _; norm_num [bxStar],
      by change _ ≤ (2 : ℝ); norm_num [bxStar]⟩
  have htx_mem : txStar ∈ sharedBox P := fun i ↦ by
    fin_cases i <;> exact ⟨by change (-2 : ℝ) ≤ _; norm_num [txStar],
      by change _ ≤ (2 : ℝ); norm_num [txStar]⟩
  have hbx_int : bxStar ∈ interior (privateBoxSet P) := by
    rw [mem_interior]
    refine ⟨Metric.ball bxStar (1 / 2), fun bx hbx k i ↦ ?_, Metric.isOpen_ball,
      Metric.mem_ball_self (by norm_num)⟩
    rw [Metric.mem_ball, dist_eq_norm] at hbx
    have hi : |bx k i - bxStar k i| < 1 / 2 :=
      ((PiLp.norm_apply_le (bx k - bxStar k) i).trans (PiLp.norm_apply_le (bx - bxStar) k)).trans_lt
        hbx
    have hlt := abs_lt.mp hi
    fin_cases i <;> dsimp [bxStar] at hlt ⊢ <;>
      exact ⟨by change (-2 : ℝ) ≤ _; linarith, by change _ ≤ (2 : ℝ); linarith⟩
  have htx_int : txStar ∈ interior (sharedBox P) := by
    rw [mem_interior]
    refine ⟨Metric.ball txStar (1 / 2), fun tx htx i ↦ ?_, Metric.isOpen_ball,
      Metric.mem_ball_self (by norm_num)⟩
    rw [Metric.mem_ball, dist_eq_norm] at htx
    have hi : |tx i - txStar i| < 1 / 2 :=
      (PiLp.norm_apply_le (tx - txStar) i).trans_lt htx
    have hlt := abs_lt.mp hi
    fin_cases i <;> dsimp [txStar] at hlt ⊢ <;>
      exact ⟨by change (-2 : ℝ) ≤ _; linarith, by change _ ≤ (2 : ℝ); linarith⟩
  have hsp_c : IsCentralSaddlePoint P bxStar txStar yStar tyStar := by
    refine ⟨⟨hbx_mem, htx_mem⟩, ⟨fun j ↦ by fin_cases j; simp [yStar],
      fun j ↦ by fin_cases j; simp [tyStar]⟩, fun ⟨bx', tbx'⟩ hp' ⟨y', ty'⟩ hd' ↦ ?_⟩
    have hc_res0 : coupledResidual P bxStar = WithLp.toLp 2 (Sum.elim ![0] ![-2]) := by
      ext (i | j)
      · fin_cases i
        rw [coupledResidual_inl, coupledEqResidual_def, Finset.sum_apply, Fin.sum_univ_two]
        simp [localEqResidual_def, P, bxStar]
      · fin_cases j
        rw [coupledResidual_inr, coupledIneqResidual_def, Finset.sum_apply, Fin.sum_univ_two]
        simp [localIneqResidual_def, P, bxStar]; norm_num
    have hs_res0 : sharedResidual P txStar = WithLp.toLp 2 (Sum.elim ![0] ![-1]) := by
      ext (i | j)
      · fin_cases i
        rw [sharedResidual_inl, sharedEqResidual_def]; simp [P, txStar]
      · fin_cases j
        rw [sharedResidual_inr, sharedIneqResidual_def]; simp [P, txStar]
    have hy_in : ⟪y', coupledResidual P bxStar⟫_ℝ ≤ 0 := by
      rw [hc_res0, PiLp.inner_apply, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_one]
      simp only [RCLike.inner_apply, conj_trivial, Sum.elim_inl, Sum.elim_inr,
        Matrix.cons_val_fin_one]
      nlinarith [hd'.1 0]
    have hty_in : ⟪ty', sharedResidual P txStar⟫_ℝ ≤ 0 := by
      rw [hs_res0, PiLp.inner_apply, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_one]
      simp only [RCLike.inner_apply, conj_trivial, Sum.elim_inl, Sum.elim_inr,
        Matrix.cons_val_fin_one]
      nlinarith [hd'.2 0]
    have hval0 : primalObj P bxStar txStar = 2 := by
      rw [primalObj_def, Fin.sum_univ_two]; simp [P, bxStar, txStar]; norm_num
    have hmax : centralLagrangian P (bxStar, txStar) (y', ty') ≤ 2 := by
      rw [centralLagrangian_def]; linarith
    have hc_in' : ⟪yStar, coupledResidual P bx'⟫_ℝ = -(bx' 0 0 - 1 + (bx' 1 0 - 1)) := by
      rw [PiLp.inner_apply, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_one]
      simp only [RCLike.inner_apply, conj_trivial, yStar, Sum.elim_inl, Sum.elim_inr,
        Matrix.cons_val_fin_one]
      rw [coupledResidual_inl, coupledEqResidual_def, Finset.sum_apply, Fin.sum_univ_two]
      simp [localEqResidual_def, P, Matrix.vecHead]
    have hs_in' : ⟪tyStar, sharedResidual P tbx'⟫_ℝ = -2 * (tbx' 0 - 1) := by
      rw [PiLp.inner_apply, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_one]
      simp only [RCLike.inner_apply, conj_trivial, tyStar, Sum.elim_inl, Sum.elim_inr,
        Matrix.cons_val_fin_one]
      rw [sharedResidual_inl, sharedEqResidual_def]; simp [P, Matrix.vecHead]; ring
    have hmin : 2 ≤ centralLagrangian P (bx', tbx') (yStar, tyStar) := by
      rw [centralLagrangian_def, hc_in', hs_in', primalObj_def, Fin.sum_univ_two]
      simp only [P]
      nlinarith [sq_nonneg (bx' 0 0 - 1), sq_nonneg (bx' 1 0 - 1), sq_nonneg (bx' 0 1),
        sq_nonneg (bx' 1 1), sq_nonneg (tbx' 0 - 1), sq_nonneg (tbx' 1)]
    exact hmax.trans hmin
  have hy_orth : yStar ∈ (LinearMap.ker (coupledConMatrix P)ᵀ.toEuclideanLin)ᗮ := by
    rw [Submodule.mem_orthogonal]; intro z hz; rw [LinearMap.mem_ker] at hz
    have h0 := congr_fun (congrArg WithLp.ofLp hz) ⟨0, 0⟩
    have h1 := congr_fun (congrArg WithLp.ofLp hz) ⟨0, 1⟩
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Matrix.transpose_apply, coupledConMatrix_apply, PiLp.zero_apply] at h0 h1
    simp_rw [localConMatrix_inl, localConMatrix_inr] at h0 h1
    dsimp only [P] at h0 h1
    have hz0 : z (.inl 0) = 0 := by simpa using h0
    have hz1 : z (.inr 0) = 0 := by simpa using h1
    rw [PiLp.inner_apply, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_one]
    simp [hz0, hz1]
  have hty_orth : tyStar ∈ (LinearMap.ker (sharedConMatrix P)ᵀ.toEuclideanLin)ᗮ := by
    rw [Submodule.mem_orthogonal]; intro z hz; rw [LinearMap.mem_ker] at hz
    have h0 := congr_fun (congrArg WithLp.ofLp hz) 0
    have h1 := congr_fun (congrArg WithLp.ofLp hz) 1
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Matrix.transpose_apply, PiLp.zero_apply] at h0 h1
    simp_rw [sharedConMatrix_inl, sharedConMatrix_inr] at h0 h1
    dsimp only [P] at h0 h1
    have hz0 : z (.inl 0) = 0 := by simpa using h0
    have hz1 : z (.inr 0) = 0 := by simpa using h1
    rw [PiLp.inner_apply, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_one]
    simp [hz0, hz1]
  obtain ⟨bzStar, tbzStar, hsp_d, hbz_le, hby_le, htby_le, htbz_le, -, -, -⟩ :=
    exists_ballAlg_distSaddlePoint_of_interior hW hObj hsp_c hbx_int htx_int hy_orth hty_orth
  have hrx_pos : 0 < stackedPrivateRadius P := by
    have hpos : 0 < ‖bxStar‖ := norm_pos_iff.mpr fun h0 ↦ by
      have h00 := congr_fun (congrArg WithLp.ofLp (congr_fun (congrArg WithLp.ofLp h0) 0)) 0
      simp [bxStar] at h00
    exact hpos.trans_le (norm_le_stackedPrivateRadius hbx_mem)
  have htbx_pos : 0 < sharedCopiesRadius P := by
    have hpos : 0 < ‖constSharedCopies P txStar‖ := norm_pos_iff.mpr fun h0 ↦ by
      have h00 := congr_fun (congrArg WithLp.ofLp (congr_fun (congrArg WithLp.ofLp h0) 0)) 0
      simp [txStar] at h00
    exact hpos.trans_le (norm_le_sharedCopiesRadius fun _ ↦ htx_mem)
  have hσ_c_pos : 0 < ((coupledConMatrix P)ᵀ).minPosSingularValue := by
    rw [Matrix.minPosSingularValue_pos_iff]
    intro h0
    have h00 := congr_fun₂ h0 ⟨0, 0⟩ (.inl 0)
    rw [Matrix.transpose_apply, coupledConMatrix_apply, localConMatrix_inl] at h00
    simp [P] at h00
  have hσ_s_pos : 0 < ((sharedConMatrix P)ᵀ).minPosSingularValue := by
    rw [Matrix.minPosSingularValue_pos_iff]
    intro h0
    have h00 := congr_fun₂ h0 0 (.inl 0)
    rw [Matrix.transpose_apply, sharedConMatrix_inl] at h00
    simp [P] at h00
  have hmax_bx_pos : 0 < maxGradNormBx P gX := by
    have hpos : 0 < ‖WithLp.toLp 2 (fun k ↦ gX k (bxStar k) txStar)‖ := norm_pos_iff.mpr fun h0 ↦ by
      have h00 := congr_fun (congrArg WithLp.ofLp (congr_fun (congrArg WithLp.ofLp h0) 0)) 0
      simp [gX, bxStar] at h00
    exact hpos.trans_le (norm_gradBx_le_maxGradNormBx hObj hbx_mem htx_mem)
  have hmax_tx_pos : 0 < maxGradNormTx P gTx := by
    have hpos : 0 < ‖∑ k : Fin 2, gTx k (bxStar k) txStar‖ := norm_pos_iff.mpr fun h0 ↦ by
      have h00 := congr_fun (congrArg WithLp.ofLp h0) 0
      simp [gTx, txStar] at h00
    exact hpos.trans_le (norm_sum_gradTx_le_maxGradNormTx hObj hbx_mem htx_mem)
  have hMy_pos : 0 < boundGradY P := by
    have hrhs : 0 < ‖localConRhs P 0‖ := norm_pos_iff.mpr fun h0 ↦ by
      have h00 := congr_fun (congrArg WithLp.ofLp h0) (.inl 0)
      change localConRhs P 0 (.inl 0) = 0 at h00
      rw [localConRhs_def] at h00
      simp [P] at h00
    have hle := le_boundGradY P 0
    linarith [mul_nonneg (norm_nonneg (localConMatrix P 0)ᵀ) (privateRadius_nonneg P 0)]
  have hMtx_pos : 0 < boundGradTx P gTx := by
    have hpos : 0 < maxLocalGradNormTx P gTx := by
      have h0 : 0 < ‖gTx 0 (bxStar 0) txStar‖ := norm_pos_iff.mpr fun h0 ↦ by
        have h00 := congr_fun (congrArg WithLp.ofLp h0) 0
        simp [gTx, txStar] at h00
      exact h0.trans_le (norm_gTx_le_maxLocalGradNormTx hObj (hbx_mem 0) htx_mem)
    rw [boundGradTx_def]
    linarith [mul_nonneg (norm_nonneg (sharedConMatrix P)ᵀ) (dualRadiusTildeY_nonneg P gTx)]
  have hry_pos : 0 < dualRadiusY P gX := by
    rw [dualRadiusY_def]; exact div_pos (mul_pos (Real.sqrt_pos.mpr (by norm_num)) hmax_bx_pos)
      hσ_c_pos
  have hrty_pos : 0 < dualRadiusTildeY P gTx := by
    rw [dualRadiusTildeY_def]; exact div_pos (mul_pos (Real.sqrt_pos.mpr (by norm_num)) hmax_tx_pos)
      hσ_s_pos
  have hrz_pos : 0 < consRadiusZ P W := by
    rw [consRadiusZ_def]
    exact div_pos (mul_pos (Real.sqrt_pos.mpr (by norm_num)) hMy_pos) (by rw [hW_lam]; norm_num)
  have hrtz_pos : 0 < consRadiusTildeZ P W gTx := by
    rw [consRadiusTildeZ_def]
    exact div_pos (mul_pos (Real.sqrt_pos.mpr (by norm_num)) hMtx_pos) (by rw [hW_lam]; norm_num)
  have hLxx : smoothLxx L = 1 := by
    refine le_antisymm ?_ (le_smoothLxx L 0)
    rw [smoothLxx_def]; exact csSup_le ⟨_, ⟨0, rfl⟩⟩ fun _ ⟨_, hk⟩ ↦ hk ▸ le_rfl
  have hL_pos : 0 < canonicalOpWeightedLipschitz P W gX gTx L := by
    rw [canonicalOpWeightedLipschitz_eq, hLxx, mul_one]
    have h1 : 0 < primalCombinedRadius P ^ 2 := by
      rw [primalCombinedRadius_def, Real.sq_sqrt (by positivity)]; positivity
    exact mul_pos two_pos (lt_max_of_lt_left h1)
  have hbx0_mem : (0 : PrivateSpace P) ∈ privateBoxSet P := fun _ i ↦ by
    fin_cases i <;> exact ⟨by change (-2 : ℝ) ≤ 0; norm_num, by change (0 : ℝ) ≤ 2; norm_num⟩
  have htbx0_mem : (0 : SharedCopies P) ∈ sharedCopiesBox P := fun _ i ↦ by
    fin_cases i <;> exact ⟨by change (-2 : ℝ) ≤ 0; norm_num, by change (0 : ℝ) ≤ 2; norm_num⟩
  have hx_init : ‖(0 : PrivateSpace P) - bxStar‖ ≤ stackedPrivateRadius P := by
    rw [zero_sub, norm_neg]; exact norm_le_stackedPrivateRadius hbx_mem
  have htx_init : ‖(0 : SharedCopies P) - constSharedCopies P txStar‖ ≤ sharedCopiesRadius P := by
    rw [zero_sub, norm_neg]; exact norm_le_sharedCopiesRadius fun _ ↦ htx_mem
  refine ⟨G, W, P, gX, gTx, L, bxStar, txStar, bzStar, constDistDual 2 yStar, yStar, tyStar,
    tbzStar, fun _ ↦ by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    hG, hW, hObj, fun _ ↦ zero_lt_one, rfl, hsp_d, hbx0_mem, htbx0_mem,
    hrx_pos, htbx_pos, hrz_pos, hry_pos, hrty_pos, hrtz_pos,
    hbz_le, hby_le, htby_le, htbz_le, hL_pos, fun N hN ↦ ?_⟩
  let r_x := stackedPrivateRadius P
  let r_tbx := sharedCopiesRadius P
  let r_z := consRadiusZ P W
  let r_y := dualRadiusY P gX
  let r_ty := dualRadiusTildeY P gTx
  let r_tz := consRadiusTildeZ P W gTx
  have hL_pos_op : 0 < opWeightedLipschitz P W L r_x r_tbx r_z r_y r_ty r_tz := by
    rwa [← canonicalOpWeightedLipschitz_def]
  have hrates := decentralized_ergodic_convergence_rates_centered (r_x := r_x) (r_tbx := r_tbx)
    (r_z := r_z) (r_y := r_y) (r_ty := r_ty) (r_tz := r_tz) hW hObj hrx_pos htbx_pos hrz_pos
    hry_pos hrty_pos hrtz_pos hsp_d hbz_le hby_le htby_le htbz_le hbx0_mem htbx0_mem hx_init
    htx_init hL_pos_op hN
  have hmem := (decentralized_ergodic_convergence_rates (r_x := r_x) (r_tbx := r_tbx)
    (r_z := r_z) (r_y := r_y) (r_ty := r_ty) (r_tz := r_tz) (Rhat_z := 2 * r_z)
    (Rhat_y := 2 * r_y) (Rhat_ty := 2 * r_ty) (Rhat_tz := 2 * r_tz) hW hObj hrx_pos htbx_pos
    hrz_pos hry_pos hrty_pos hrtz_pos (by linarith) (by linarith) (by linarith) (by linarith)
    hsp_d hbz_le hby_le htby_le htbz_le hbx0_mem htbx0_mem hL_pos_op hN).1
  have hmem_alg : Optimization.sumLeftPiLp (ballAlgWeightedAvg P W gX gTx L r_x r_tbx r_z r_y r_ty
      r_tz (2 * r_z) (2 * r_y) (2 * r_ty) (2 * r_tz) 0 0 N) ∈ algPrimalSet P :=
    ballAlgPrimalSet_subset_algPrimalSet P _ hmem
  have hb_coup := coupledViolation_bound_of_dualRadiusY gX hmax_bx_pos hσ_c_pos hN hrates.2.1
  have hb_sh := sharedViolation_bound_of_dualRadiusTildeY gTx hmax_tx_pos hσ_s_pos hN hrates.2.2.1
  have hb_cz := commAction_by_bound_of_consRadiusZ W hMy_pos (by rw [hW_lam]; norm_num) hN
    hrates.2.2.2.1
  have hb_ctz := commAction_tbx_bound_of_consRadiusTildeZ W gTx hMtx_pos (by rw [hW_lam]; norm_num)
    hN hrates.2.2.2.2
  have hobj_ub := hrates.1
  rw [← canonicalOpWeightedLipschitz_def] at hobj_ub hb_coup hb_sh hb_cz hb_ctz
  rw [Nat.cast_ofNat] at hb_sh hb_cz hb_ctz
  refine ⟨hmem_alg, hobj_ub, hb_coup, hb_sh, hb_cz, hb_ctz, fun k ↦ ?_,
    primalObj_sub_distPrimalObj_le_const hW hsp_d hmem_alg⟩
  have hloc := norm_sharedViolation_apply_le hW (by rw [hW_lam]; norm_num) P
    (Optimization.sumLeftPiLp (ballAlgWeightedAvg P W gX gTx L r_x r_tbx r_z r_y r_ty r_tz
      (2 * r_z) (2 * r_y) (2 * r_ty) (2 * r_tz) 0 0 N) 1) k
  rw [Nat.cast_ofNat] at hloc
  have hctz_div : ‖commAction W (Optimization.sumLeftPiLp (ballAlgWeightedAvg P W gX gTx L r_x
      r_tbx r_z r_y r_ty r_tz (2 * r_z) (2 * r_y) (2 * r_ty) (2 * r_tz) 0 0 N) 1)‖ /
      W.lambdaMinPos ≤
      9 * canonicalOpWeightedLipschitz P W gX gTx L /
        (2 * Real.sqrt (2 * 2) * boundGradTx P gTx * (N : ℝ)) := by
    have hlam_pos : 0 < W.lambdaMinPos := by rw [hW_lam]; norm_num
    rw [div_le_iff₀ hlam_pos]
    refine hb_ctz.trans_eq ?_
    rw [hW_lam]
    have hsq2 : Real.sqrt (2 * 2) = 2 := by
      rw [show (2 * 2 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsq2]; ring
  exact hloc.trans (add_le_add hb_sh (mul_le_mul_of_nonneg_left hctz_div (norm_nonneg _)))

end ErgodicConvergenceWitnesses

end Papers.arxiv_2203_16686

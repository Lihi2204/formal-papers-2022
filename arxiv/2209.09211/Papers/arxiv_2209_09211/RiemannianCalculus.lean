module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Can Yaras, Peng Wang, Zhihui Zhu, Laura
   Balzano, Qing Qu, "Neural Collapse with Normalized Features: A Geometric Analysis over the
   Riemannian Manifold", arXiv:2209.09211 (v2), https://arxiv.org/abs/2209.09211. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_09211.CrossEntropyCalculus
public import Papers.arxiv_2209_09211.Defs
public import Papers.arxiv_2209_09211.RiemannianGradient
public import TauCeti.Geometry.Manifold.Morse.Hessian

import TauCeti.Geometry.Manifold.MFDeriv.ContinuousLinearMap
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.CriticalHessian
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Immersion
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Prod
import TauCeti.Geometry.Manifold.VectorField.Prod

/-!
# Riemannian Hessian on the UFM Product Oblique Manifold (`arXiv:2209.09211v2`)

This module derives the full bilinear and quadratic Riemannian Hessian formulas for
`ceManifoldObjective d K n τ` on `UFMManifold d K n = OB(d, K) × OB(d, K * n)` using the
Levi-Civita connection of height vector fields and bridges `TauCeti.Manifold.hessian` to
`TauCeti.criticalHessian` at critical points.

## Main declarations

- `Papers.arxiv_2209_09211.hessian_ceManifoldObjective`: full symmetric bilinear Riemannian
  Hessian formula on `UFMManifold d K n`.
- `Papers.arxiv_2209_09211.hessian_ceManifoldObjective_self`: quadratic-form specialization
  along a single tangent vector `Δ : TangentSpace (ufmModel d K n) p`.
- `Papers.arxiv_2209_09211.criticalHessian_ceManifoldObjective_eq_hessian`: equality of
  `TauCeti.criticalHessian` and `TauCeti.Manifold.hessian` at critical points.

## Source correspondence

- `Sections_revised_main/formulation.tex`, lines 82–93 (`\label{eq:euc-hessian}`,
  `\label{eq:bilinear Hess}`): `hessian_ceManifoldObjective`, `hessian_ceManifoldObjective_self`.
- `Sections_revised_main/appendix.tex`, lines 79–143 (`\label{app:hessderivation}`) and lines
  490–495 (`\label{eq:bilinear Hess alpha beta}`): `hessian_ceManifoldObjective`,
  `hessian_ceManifoldObjective_self`, `criticalHessian_ceManifoldObjective_eq_hessian`.
-/

public section

noncomputable section

namespace Papers.arxiv_2209_09211

open Bundle Manifold
open scoped BigOperators ContDiff InnerProductSpace Manifold Matrix TauCeti

private def projSubPiBilin {d m : ℕ} (Z : Matrix (Fin d) (Fin m) ℝ) :
    (Fin d → Fin m → ℝ) →L[ℝ] (Fin d → Fin m → ℝ) →L[ℝ] (Fin d → Fin m → ℝ) :=
  toAmbientBilinCLM (fun M₁ M₂ r j ↦ M₁ r j * ∑ i : Fin d, M₂ i j * Z i j)
    (fun A₁ A₂ B ↦ by ext r j; simp [add_mul])
    (fun c A B ↦ by ext r j; simp [mul_assoc])
    (fun A B₁ B₂ ↦ by ext r j; simp [add_mul, Finset.sum_add_distrib, mul_add])
    (fun c A B ↦ by ext r j; simp [mul_assoc, ← Finset.mul_sum, mul_left_comm])

private theorem projSubPiBilin_apply {d m : ℕ} (Z : Matrix (Fin d) (Fin m) ℝ)
    (M₁ M₂ : Fin d → Fin m → ℝ) (r : Fin d) (j : Fin m) :
    projSubPiBilin Z M₁ M₂ r j = M₁ r j * ∑ i : Fin d, M₂ i j * Z i j := by
  simp [projSubPiBilin]

private theorem leviCivitaConnection_heightField_eq_zero {d m : ℕ} {X : ObliqueSpace d m}
    {Z : Matrix (Fin d) (Fin m) ℝ} (hZ : IsObliqueTangentMatrix (pointMatrix X) Z)
    (A : Matrix (Fin d) (Fin m) ℝ) :
    CovariantDerivative.leviCivitaConnection (obliqueSpaceModel d m) (ObliqueSpace d m)
      (heightField Z) X (heightField A X) = 0 := by
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [(CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection
        (I := obliqueSpaceModel d m)).inner_apply_eq_inner_mvfderiv
      (Optimization.contMDiff_coe_obliqueManifold (EuclideanSpace ℝ (Fin d)) (Fin m) (r := 2) X)
      Optimization.inner_tangentSpace_obliqueManifold
      (mdifferentiableAt_heightField A X) (mdifferentiableAt_heightField Z X),
    inner_zero_left]
  let invL := (ambientObliqueCLE d m).symm.toContinuousLinearMap
  have hfn :
      (fun Y : ObliqueSpace d m ↦
        mvfderiv (obliqueSpaceModel d m) ((↑) : ObliqueSpace d m → _) Y (heightField Z Y)) =
        invL ∘ ((fun _ : ObliqueSpace d m ↦ fun r j ↦ Z r j) -
          fun Y : ObliqueSpace d m ↦ projSubPiBilin Z (pointPi Y) (pointPi Y)) := by
    funext Y
    have hmat :
        invL ((fun r j ↦ Z r j) - projSubPiBilin Z (pointPi Y) (pointPi Y)) =
          Matrix.toObliqueAmbient (tangentMatrix (heightField Z Y)) := by
      rw [tangentMatrix_heightField]
      ext j r
      rw [Matrix.ofLp_toObliqueAmbient, Matrix.frameCol_apply]
      change ((ambientObliqueCLE d m).symm
        ((fun r j ↦ Z r j) - projSubPiBilin Z (pointPi Y) (pointPi Y))).ofLp j r = _
      rw [ambientObliqueCLE_symm_apply]
      simp [projSubPiBilin_apply, pointPi_apply, Matrix.mul_apply, Matrix.ddiag_def,
        Matrix.diagonal_apply]
    exact (toObliqueAmbient_tangentMatrix (heightField Z Y)).symm.trans hmat.symm
  have hP : MDifferentiableAt (obliqueSpaceModel d m) 𝓘(ℝ, Fin d → Fin m → ℝ) pointPi X :=
    (contMDiff_pointPi d m (r := 1) X).mdifferentiableAt one_ne_zero
  have hQ : MDifferentiableAt (obliqueSpaceModel d m) 𝓘(ℝ, Fin d → Fin m → ℝ)
      (fun Y : ObliqueSpace d m ↦ projSubPiBilin Z (pointPi Y) (pointPi Y)) X :=
    (((projSubPiBilin Z).isBoundedBilinearMap.contDiff.contMDiff.comp
      ((contMDiff_pointPi d m (r := 1)).prodMk_space
        (contMDiff_pointPi d m (r := 1)))) X).mdifferentiableAt one_ne_zero
  have hZ0 : ∀ j : Fin m, ∑ i : Fin d, pointMatrix X i j * Z i j = 0 := by
    intro j
    rw [isObliqueTangentMatrix_def] at hZ
    simpa [Matrix.diag_apply, Matrix.mul_apply] using congrFun hZ j
  have hmv :
      mvfderiv (obliqueSpaceModel d m)
        (fun Y : ObliqueSpace d m ↦
          mvfderiv (obliqueSpaceModel d m) ((↑) : ObliqueSpace d m → _) Y (heightField Z Y))
        X (heightField A X) =
        Matrix.toObliqueAmbient
          (-(pointMatrix X * Matrix.ddiag ((tangentMatrix (heightField A X))ᵀ * Z))) := by
    rw [hfn, invL.mvfderiv_comp_apply (mdifferentiableAt_const.sub hQ),
      mvfderiv_sub mdifferentiableAt_const hQ, mvfderiv_const, sub_apply, zero_apply,
      mvfderiv_ambient_bilin_comp (projSubPiBilin Z) hP hP, mvfderiv_pointPi_apply]
    ext j r
    rw [Matrix.ofLp_toObliqueAmbient, Matrix.frameCol_apply]
    change ((ambientObliqueCLE d m).symm
      (0 - (projSubPiBilin Z (pointPi X) (tangentPi (heightField A X)) +
        projSubPiBilin Z (tangentPi (heightField A X)) (pointPi X)))).ofLp j r = _
    rw [ambientObliqueCLE_symm_apply]
    simp only [projSubPiBilin_apply, pointPi_apply, tangentPi_apply, Pi.zero_apply, Pi.sub_apply,
      Pi.add_apply, Matrix.neg_apply, Matrix.mul_apply, Matrix.ddiag_def, Matrix.diagonal_apply,
      Matrix.transpose_apply, Matrix.diag_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, zero_sub]
    rw [hZ0 j, mul_zero, add_zero]
  rw [hmv, ← toObliqueAmbient_tangentMatrix, Matrix.inner_toObliqueAmbient,
    Matrix.transpose_neg, Matrix.neg_mul, Matrix.trace_neg, neg_eq_zero,
    Matrix.transpose_mul, Matrix.ddiag_def, Matrix.diagonal_transpose, Matrix.mul_assoc,
    Matrix.trace]
  have hdiag : ((pointMatrix X)ᵀ * tangentMatrix w).diag = 0 := by
    rw [← isObliqueTangentMatrix_def]; exact tangentMatrix_isObliqueTangentMatrix w
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hw0 : ((pointMatrix X)ᵀ * tangentMatrix w) j j = 0 := congrFun hdiag j
  simp [Matrix.diagonal_mul, hw0]

private def frameColPiCLM (d m : ℕ) (j : Fin m) :
    (Fin d → Fin m → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ Matrix.frameCol (Matrix.of M) j
      map_add' := fun _ _ ↦ by ext r; simp [Matrix.frameCol_apply]
      map_smul' := fun _ _ ↦ by ext r; simp [Matrix.frameCol_apply] }

private theorem frameColPiCLM_apply (d m : ℕ) (j : Fin m) (M : Fin d → Fin m → ℝ) :
    frameColPiCLM d m j M = Matrix.frameCol (Matrix.of M) j := rfl

private def matrixEntryPiCLM (I J : Type*) (i : I) (j : J) :
    (I → J → ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) j).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ J → ℝ) i)

private theorem matrixEntryPiCLM_apply {I J : Type*}
    (i : I) (j : J) (M : I → J → ℝ) : matrixEntryPiCLM I J i j M = M i j := rfl

private theorem trace_mul_ddiag {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ) :
    (A * Matrix.ddiag B).trace = ∑ j : Fin m, A j j * B j j := by
  rw [Matrix.ddiag_def, Matrix.trace]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [Matrix.mul_diagonal]

private theorem mvfderiv_const_mul_sum_of_eq_zero {ι : Type*} [Fintype ι] {d K n : ℕ} (τ : ℝ)
    {s a : ι → UFMManifold d K n → ℝ} {p : UFMManifold d K n}
    (hs : ∀ i, MDifferentiableAt (ufmModel d K n) 𝓘(ℝ) (s i) p)
    (ha : ∀ i, MDifferentiableAt (ufmModel d K n) 𝓘(ℝ) (a i) p)
    (hs0 : ∀ i, s i p = 0) (Δ : TangentSpace (ufmModel d K n) p) :
    MDifferentiableAt (ufmModel d K n) 𝓘(ℝ) (fun q ↦ τ * ∑ i : ι, s i q * a i q) p ∧
      mvfderiv (ufmModel d K n) (fun q ↦ τ * ∑ i : ι, s i q * a i q) p Δ =
        τ * ∑ i : ι, a i p * mvfderiv (ufmModel d K n) (s i) p Δ := by
  have hterm (i : ι) : MDifferentiableAt (ufmModel d K n) 𝓘(ℝ) (fun q ↦ s i q * a i q) p :=
    (hs i).mul (ha i)
  have hsum : MDifferentiableAt (ufmModel d K n) 𝓘(ℝ) (fun q ↦ ∑ i : ι, s i q * a i q) p := by
    have hfn : (fun q ↦ ∑ i : ι, s i q * a i q) = ∑ i : ι, fun q ↦ s i q * a i q := by
      ext q; simp
    rw [hfn]
    exact (HasMFDerivAt.sum fun i _ ↦ (hterm i).hasMFDerivAt).mdifferentiableAt
  refine ⟨mdifferentiableAt_const.mul hsum, ?_⟩
  have hconst_fn :
      (fun q ↦ τ * ∑ i : ι, s i q * a i q) = fun q ↦ (τ : ℝ) • ∑ i : ι, s i q * a i q := rfl
  rw [hconst_fn, mvfderiv_fun_smul mdifferentiableAt_const hsum]
  simp only [smul_apply, mvfderiv_const, ContinuousLinearMap.zero_smulRight, add_zero, smul_eq_mul]
  rw [TauCeti.mvfderiv_fun_sum (fun i _ ↦ hterm i)]
  simp only [FunLike.coe_sum, Finset.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mvfderiv_fun_mul (hs i) (ha i), add_apply, smul_apply, smul_apply, hs0 i, zero_smul,
    zero_add, smul_eq_mul]

/-- Full symmetric bilinear Riemannian Hessian formula for `ceManifoldObjective d K n τ` on
`UFMManifold d K n` along any pair of tangent vectors `Δ₁, Δ₂`. -/
theorem hessian_ceManifoldObjective {d K n : ℕ} (τ : ℝ) (p : UFMManifold d K n)
    (Δ₁ Δ₂ : TangentSpace (ufmModel d K n) p) :
    let W := pointMatrix p.1
    let H := pointMatrix p.2
    let M := τ • (Wᵀ * H)
    let G := logitGradMatrix K n M
    let ΔW₁ := ufmTangentW Δ₁
    let ΔH₁ := ufmTangentH Δ₁
    let ΔW₂ := ufmTangentW Δ₂
    let ΔH₂ := ufmTangentH Δ₂
    TauCeti.Manifold.hessian (ufmModel d K n) (ceManifoldObjective d K n τ) p Δ₁ Δ₂ =
      logitHessianBilin K n M (τ • (Wᵀ * ΔH₁ + ΔW₁ᵀ * H)) (τ • (Wᵀ * ΔH₂ + ΔW₂ᵀ * H)) +
        τ * (Gᵀ * (ΔW₁ᵀ * ΔH₂ + ΔW₂ᵀ * ΔH₁)).trace -
        τ * ∑ k : Fin K, alphaVec τ W H k * ⟪Matrix.frameCol ΔW₁ k, Matrix.frameCol ΔW₂ k⟫_ℝ -
        τ * ∑ idx : Fin (K * n),
          betaVec τ W H idx * ⟪Matrix.frameCol ΔH₁ idx, Matrix.frameCol ΔH₂ idx⟫_ℝ := by
  intro W H M G ΔW₁ ΔH₁ ΔW₂ ΔH₂
  let VF₁ := TauCeti.Manifold.prodVectorField (heightField ΔW₁) (heightField ΔH₁)
  let VF₂ := TauCeti.Manifold.prodVectorField (heightField ΔW₂) (heightField ΔH₂)
  have hVF₁_p : VF₁ p = Δ₁ := by
    apply (TauCeti.Manifold.tangentSpaceProdEquiv p).injective
    rw [TauCeti.Manifold.tangentSpaceProdEquiv_prodVectorField]
    exact Prod.ext
      (by dsimp only [ΔW₁]; rw [ufmTangentW_def, heightField_tangentMatrix])
      (by dsimp only [ΔH₁]; rw [ufmTangentH_def, heightField_tangentMatrix])
  have hVF₂_p : VF₂ p = Δ₂ := by
    apply (TauCeti.Manifold.tangentSpaceProdEquiv p).injective
    rw [TauCeti.Manifold.tangentSpaceProdEquiv_prodVectorField]
    exact Prod.ext
      (by dsimp only [ΔW₂]; rw [ufmTangentW_def, heightField_tangentMatrix])
      (by dsimp only [ΔH₂]; rw [ufmTangentH_def, heightField_tangentMatrix])
  have hVF₂_md : MDifferentiableAt (ufmModel d K n) (ufmModel d K n).tangent
      (fun q ↦ (⟨q, VF₂ q⟩ : TangentBundle (ufmModel d K n) (UFMManifold d K n))) p :=
    TauCeti.Manifold.mdifferentiableAt_prodVectorField
      (mdifferentiableAt_heightField ΔW₂ p.1) (mdifferentiableAt_heightField ΔH₂ p.2)
  have hLC : CovariantDerivative.leviCivitaConnection (ufmModel d K n) (UFMManifold d K n)
      VF₂ p (VF₁ p) = 0 := by
    rw [TauCeti.Manifold.leviCivitaConnection_prodVectorField
      (mdifferentiableAt_heightField ΔW₂ p.1) (mdifferentiableAt_heightField ΔH₂ p.2)]
    apply (TauCeti.Manifold.tangentSpaceProdEquiv p).injective
    rw [TauCeti.Manifold.tangentSpaceProdEquiv_prodVectorField, map_zero, Prod.mk_eq_zero,
      leviCivitaConnection_heightField_eq_zero (ufmTangentW_isObliqueTangentMatrix Δ₂) ΔW₁,
      leviCivitaConnection_heightField_eq_zero (ufmTangentH_isObliqueTangentMatrix Δ₂) ΔH₁]
    exact ⟨rfl, rfl⟩
  have hhess := TauCeti.Manifold.hessian_apply_eq_mvfderiv_sub p
    (contMDiff_ceManifoldObjective (τ := τ) (r := 2) p) VF₁ VF₂ hVF₂_md
  rw [hLC, map_zero, sub_zero, hVF₁_p, hVF₂_p] at hhess
  let Mq : UFMManifold d K n → (Fin K → Fin (K * n) → ℝ) :=
    fun q ↦ logitPairPiBilin d K n τ (pointPi q.1) (pointPi q.2)
  let Vq : UFMManifold d K n → (Fin K → Fin (K * n) → ℝ) :=
    fun q ↦ logitPairPiBilin d K n τ (pointPi q.1) (fun r idx ↦ ΔH₂ r idx) +
      logitPairPiBilin d K n τ (fun r k ↦ ΔW₂ r k) (pointPi q.2)
  have hident :
      (fun q : UFMManifold d K n ↦
        mvfderiv (ufmModel d K n) (ceManifoldObjective d K n τ) q (VF₂ q)) =
        fun q : UFMManifold d K n ↦
          fderiv ℝ (logitObjectivePi K n) (Mq q) (Vq q) -
            τ * ∑ k : Fin K,
              ⟪Matrix.frameCol (pointMatrix q.1) k, Matrix.frameCol ΔW₂ k⟫_ℝ *
                alphaVec τ (pointMatrix q.1) (pointMatrix q.2) k -
            τ * ∑ idx : Fin (K * n),
              ⟪Matrix.frameCol (pointMatrix q.2) idx, Matrix.frameCol ΔH₂ idx⟫_ℝ *
                betaVec τ (pointMatrix q.1) (pointMatrix q.2) idx := by
    funext q
    set Wq := pointMatrix q.1; set Hq := pointMatrix q.2
    set Gq := logitGradMatrix K n (τ • (Wqᵀ * Hq))
    have hMq_eq : Matrix.of (Mq q) = τ • (Wqᵀ * Hq) :=
      matrix_of_logitPairPiBilin_pointPi τ q.1 q.2
    have hVq_eq : Matrix.of (Vq q) = τ • (Wqᵀ * ΔH₂ + ΔW₂ᵀ * Hq) := by
      ext ℓ idx
      simp [Wq, Hq, Vq, pointPi_apply, Matrix.mul_apply, mul_add]
    have huW : ufmTangentW (VF₂ q) = ΔW₂ - Wq * Matrix.ddiag (Wqᵀ * ΔW₂) := by
      rw [ufmTangentW_def, TauCeti.Manifold.tangentSpaceProdEquiv_prodVectorField,
        tangentMatrix_heightField]
    have huH : ufmTangentH (VF₂ q) = ΔH₂ - Hq * Matrix.ddiag (Hqᵀ * ΔH₂) := by
      rw [ufmTangentH_def, TauCeti.Manifold.tangentSpaceProdEquiv_prodVectorField,
        tangentMatrix_heightField]
    have hlead : fderiv ℝ (logitObjectivePi K n) (Mq q) (Vq q) =
        τ * ((Hq * Gqᵀ)ᵀ * ΔW₂).trace + τ * ((Wq * Gq)ᵀ * ΔH₂).trace := by
      rw [fderiv_logitObjectivePi_apply, hMq_eq, hVq_eq]
      exact trace_logit_chain τ Wq ΔW₂ Hq ΔH₂ Gq
    have hradW : (((Hq * Gqᵀ)ᵀ * Wq) * Matrix.ddiag (Wqᵀ * ΔW₂)).trace =
        ∑ k : Fin K, ⟪Matrix.frameCol Wq k, Matrix.frameCol ΔW₂ k⟫_ℝ * alphaVec τ Wq Hq k := by
      rw [trace_mul_ddiag]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have ha : ((Hq * Gqᵀ)ᵀ * Wq) k k = alphaVec τ Wq Hq k := by
        have ht : ((Hq * Gqᵀ)ᵀ * Wq)ᵀ = Wqᵀ * Hq * Gqᵀ := by
          rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
        rw [alphaVec_def, Matrix.diag_apply, ← ht, Matrix.transpose_apply]
      have hb : (Wqᵀ * ΔW₂) k k = ⟪Matrix.frameCol Wq k, Matrix.frameCol ΔW₂ k⟫_ℝ := by
        simp [Matrix.mul_apply, Matrix.frameCol_apply, PiLp.inner_apply, RCLike.inner_apply,
          conj_trivial, mul_comm]
      rw [ha, hb, mul_comm]
    have hradH : (((Wq * Gq)ᵀ * Hq) * Matrix.ddiag (Hqᵀ * ΔH₂)).trace =
        ∑ idx : Fin (K * n),
          ⟪Matrix.frameCol Hq idx, Matrix.frameCol ΔH₂ idx⟫_ℝ * betaVec τ Wq Hq idx := by
      rw [trace_mul_ddiag]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      have ha : ((Wq * Gq)ᵀ * Hq) idx idx = betaVec τ Wq Hq idx := by
        have ht : ((Wq * Gq)ᵀ * Hq)ᵀ = Hqᵀ * Wq * Gq := by
          rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
        rw [betaVec_def, Matrix.diag_apply, ← ht, Matrix.transpose_apply]
      have hb : (Hqᵀ * ΔH₂) idx idx = ⟪Matrix.frameCol Hq idx, Matrix.frameCol ΔH₂ idx⟫_ℝ := by
        simp [Matrix.mul_apply, Matrix.frameCol_apply, PiLp.inner_apply, RCLike.inner_apply,
          conj_trivial, mul_comm]
      rw [ha, hb, mul_comm]
    rw [mvfderiv_ceManifoldObjective_apply, huW, huH, hlead, Matrix.mul_sub, Matrix.trace_sub,
      Matrix.mul_sub, Matrix.trace_sub, ← Matrix.mul_assoc (Hq * Gqᵀ)ᵀ,
      ← Matrix.mul_assoc (Wq * Gq)ᵀ, hradW, hradH]
    ring
  have hWq_sm := contMDiff_ufm_pointPi_fst d K n (r := ∞)
  have hHq_sm := contMDiff_ufm_pointPi_snd d K n (r := ∞)
  have hWq_md := mdifferentiableAt_ufm_pointPi_fst p
  have hHq_md := mdifferentiableAt_ufm_pointPi_snd p
  have hMq_sm : ContMDiff (ufmModel d K n) 𝓘(ℝ, Fin K → Fin (K * n) → ℝ) ∞ Mq :=
    (logitPairPiBilin d K n τ).isBoundedBilinearMap.contDiff.contMDiff.comp
      (hWq_sm.prodMk_space hHq_sm)
  have hMq_md : MDifferentiableAt (ufmModel d K n) 𝓘(ℝ, Fin K → Fin (K * n) → ℝ) Mq p :=
    (hMq_sm p).mdifferentiableAt (by simp)
  have hVq1_md : MDifferentiableAt (ufmModel d K n) 𝓘(ℝ, Fin K → Fin (K * n) → ℝ)
      (fun q ↦ logitPairPiBilin d K n τ (pointPi q.1) (fun r idx ↦ ΔH₂ r idx)) p :=
    (((logitPairPiBilin d K n τ).isBoundedBilinearMap.contDiff.contMDiff.comp
      (hWq_sm.prodMk_space contMDiff_const)) p).mdifferentiableAt (by simp)
  have hVq2_md : MDifferentiableAt (ufmModel d K n) 𝓘(ℝ, Fin K → Fin (K * n) → ℝ)
      (fun q ↦ logitPairPiBilin d K n τ (fun r k ↦ ΔW₂ r k) (pointPi q.2)) p :=
    (((logitPairPiBilin d K n τ).isBoundedBilinearMap.contDiff.contMDiff.comp
      (contMDiff_const.prodMk_space hHq_sm)) p).mdifferentiableAt (by simp)
  have hVq_md : MDifferentiableAt (ufmModel d K n) 𝓘(ℝ, Fin K → Fin (K * n) → ℝ) Vq p :=
    hVq1_md.add hVq2_md
  have hDg_diff : DifferentiableAt ℝ (fderiv ℝ (logitObjectivePi K n)) (Mq p) :=
    (((contDiff_logitObjectivePi K n (r := 2)).contDiffAt).fderiv_right
      (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hDg_md : MDifferentiableAt (ufmModel d K n)
      𝓘(ℝ, (Fin K → Fin (K * n) → ℝ) →L[ℝ] ℝ)
      (fun q ↦ fderiv ℝ (logitObjectivePi K n) (Mq q)) p :=
    hDg_diff.mdifferentiableAt.comp p hMq_md
  have hpiece1_md : MDifferentiableAt (ufmModel d K n) 𝓘(ℝ)
      (fun q ↦ fderiv ℝ (logitObjectivePi K n) (Mq q) (Vq q)) p :=
    hDg_md.clm_apply hVq_md
  have hpiece1_val :
      mvfderiv (ufmModel d K n) (fun q ↦ fderiv ℝ (logitObjectivePi K n) (Mq q) (Vq q)) p Δ₁ =
        logitHessianBilin K n M (τ • (Wᵀ * ΔH₁ + ΔW₁ᵀ * H)) (τ • (Wᵀ * ΔH₂ + ΔW₂ᵀ * H)) +
          τ * (Gᵀ * (ΔW₁ᵀ * ΔH₂ + ΔW₂ᵀ * ΔH₁)).trace := by
    have hmvMq : mvfderiv (ufmModel d K n) Mq p Δ₁ =
        (fun ℓ idx ↦ (τ • (Wᵀ * ΔH₁ + ΔW₁ᵀ * H)) ℓ idx) := by
      have hm := mvfderiv_ambient_bilin_comp (logitPairPiBilin d K n τ) hWq_md hHq_md Δ₁
      rw [mvfderiv_ufm_pointPi_fst, mvfderiv_ufm_pointPi_snd] at hm
      exact hm.trans (by
        ext ℓ idx
        simp [W, H, ΔW₁, ΔH₁, pointPi_apply, Matrix.mul_apply, mul_add])
    have hmvVq : mvfderiv (ufmModel d K n) Vq p Δ₁ =
        (fun ℓ idx ↦ (τ • (ΔW₁ᵀ * ΔH₂ + ΔW₂ᵀ * ΔH₁)) ℓ idx) := by
      have hV1 := mvfderiv_ambient_bilin_comp (logitPairPiBilin d K n τ) hWq_md
        (mdifferentiableAt_const (c := (fun r idx ↦ ΔH₂ r idx))) Δ₁
      have hV2 := mvfderiv_ambient_bilin_comp (logitPairPiBilin d K n τ)
        (mdifferentiableAt_const (c := (fun r k ↦ ΔW₂ r k))) hHq_md Δ₁
      rw [mvfderiv_fun_add hVq1_md hVq2_md]
      simp only [add_apply, hV1, hV2, mvfderiv_const, zero_apply, map_zero, zero_add, add_zero,
        mvfderiv_ufm_pointPi_fst, mvfderiv_ufm_pointPi_snd]
      ext ℓ idx
      simp [ΔW₁, ΔH₁, Matrix.mul_apply, mul_add]
    let evalBilin := ContinuousLinearMap.id ℝ ((Fin K → Fin (K * n) → ℝ) →L[ℝ] ℝ)
    have hclm := mvfderiv_ambient_bilin_comp evalBilin hDg_md hVq_md Δ₁
    have hDg_mv : mvfderiv (ufmModel d K n)
        (fun q ↦ fderiv ℝ (logitObjectivePi K n) (Mq q)) p Δ₁ =
        fderiv ℝ (fderiv ℝ (logitObjectivePi K n)) (Mq p)
          (fun ℓ idx ↦ (τ • (Wᵀ * ΔH₁ + ΔW₁ᵀ * H)) ℓ idx) := by
      change mvfderiv (ufmModel d K n) (fderiv ℝ (logitObjectivePi K n) ∘ Mq) p Δ₁ = _
      rw [TauCeti.mvfderiv_comp_apply_of_differentiableAt hDg_diff hMq_md Δ₁, hmvMq]
    have hVq_p : Vq p = (fun ℓ idx ↦ (τ • (Wᵀ * ΔH₂ + ΔW₂ᵀ * H)) ℓ idx) := by
      ext ℓ idx
      simp [W, H, Vq, pointPi_apply, Matrix.mul_apply, mul_add]
    change mvfderiv (ufmModel d K n) (fun q ↦ evalBilin (fderiv ℝ (logitObjectivePi K n) (Mq q))
      (Vq q)) p Δ₁ = _
    rw [hclm]
    simp only [evalBilin, ContinuousLinearMap.id_apply, hDg_mv, hmvVq, hVq_p,
      fderiv_fderiv_logitObjectivePi_apply, fderiv_logitObjectivePi_apply]
    have hMq_p : Matrix.of (Mq p) = M := matrix_of_logitPairPiBilin_pointPi τ p.1 p.2
    rw [hMq_p, add_comm]
    have htr : (Gᵀ * (τ • (ΔW₁ᵀ * ΔH₂ + ΔW₂ᵀ * ΔH₁))).trace =
        τ * (Gᵀ * (ΔW₁ᵀ * ΔH₂ + ΔW₂ᵀ * ΔH₁)).trace := by
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    rw [← htr]
    rfl
  have halpha_md (k : Fin K) : MDifferentiableAt (ufmModel d K n) 𝓘(ℝ)
      (fun q : UFMManifold d K n ↦ alphaVec τ (pointMatrix q.1) (pointMatrix q.2) k) p := by
    have hfn : (fun q : UFMManifold d K n ↦ alphaVec τ (pointMatrix q.1) (pointMatrix q.2) k) =
        fun q ↦ ∑ idx : Fin (K * n), ∑ r : Fin d,
          matrixEntryPiCLM _ _ r k (pointPi q.1) *
            matrixEntryPiCLM _ _ r idx (pointPi q.2) *
            logitGradMatrix K n (Matrix.of (Mq q)) k idx := by
      funext q
      rw [show Matrix.of (Mq q) = τ • ((pointMatrix q.1)ᵀ * pointMatrix q.2) from
        matrix_of_logitPairPiBilin_pointPi τ q.1 q.2]
      simp only [alphaVec_def, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
        matrixEntryPiCLM_apply, pointPi_apply]
      exact Finset.sum_congr rfl fun idx _ ↦ Finset.sum_mul _ _ _
    have hsm : ContMDiff (ufmModel d K n) 𝓘(ℝ) ∞
        (fun q : UFMManifold d K n ↦ ∑ idx : Fin (K * n), ∑ r : Fin d,
          matrixEntryPiCLM _ _ r k (pointPi q.1) *
            matrixEntryPiCLM _ _ r idx (pointPi q.2) *
            logitGradMatrix K n (Matrix.of (Mq q)) k idx) :=
      ContMDiff.sum fun idx _ ↦ ContMDiff.sum fun r _ ↦
        (((matrixEntryPiCLM _ _ r k).contDiff.contMDiff.comp hWq_sm).mul
          ((matrixEntryPiCLM _ _ r idx).contDiff.contMDiff.comp hHq_sm)).mul
          ((contDiff_logitGradMatrix_pi_apply K n k idx).contMDiff.comp hMq_sm)
    rw [hfn]
    exact (hsm p).mdifferentiableAt (by simp)
  have hbeta_md (idx : Fin (K * n)) : MDifferentiableAt (ufmModel d K n) 𝓘(ℝ)
      (fun q : UFMManifold d K n ↦ betaVec τ (pointMatrix q.1) (pointMatrix q.2) idx) p := by
    have hfn : (fun q : UFMManifold d K n ↦ betaVec τ (pointMatrix q.1) (pointMatrix q.2) idx) =
        fun q ↦ ∑ k : Fin K, ∑ r : Fin d,
          matrixEntryPiCLM _ _ r idx (pointPi q.2) *
            matrixEntryPiCLM _ _ r k (pointPi q.1) *
            logitGradMatrix K n (Matrix.of (Mq q)) k idx := by
      funext q
      rw [show Matrix.of (Mq q) = τ • ((pointMatrix q.1)ᵀ * pointMatrix q.2) from
        matrix_of_logitPairPiBilin_pointPi τ q.1 q.2]
      simp only [betaVec_def, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
        matrixEntryPiCLM_apply, pointPi_apply]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_mul _ _ _
    have hsm : ContMDiff (ufmModel d K n) 𝓘(ℝ) ∞
        (fun q : UFMManifold d K n ↦ ∑ k : Fin K, ∑ r : Fin d,
          matrixEntryPiCLM _ _ r idx (pointPi q.2) *
            matrixEntryPiCLM _ _ r k (pointPi q.1) *
            logitGradMatrix K n (Matrix.of (Mq q)) k idx) :=
      ContMDiff.sum fun k _ ↦ ContMDiff.sum fun r _ ↦
        (((matrixEntryPiCLM _ _ r idx).contDiff.contMDiff.comp hHq_sm).mul
          ((matrixEntryPiCLM _ _ r k).contDiff.contMDiff.comp hWq_sm)).mul
          ((contDiff_logitGradMatrix_pi_apply K n k idx).contMDiff.comp hMq_sm)
    rw [hfn]
    exact (hsm p).mdifferentiableAt (by simp)
  have hscW (k : Fin K) :
      MDifferentiableAt (ufmModel d K n) 𝓘(ℝ)
        (fun q ↦ ⟪Matrix.frameCol (pointMatrix q.1) k, Matrix.frameCol ΔW₂ k⟫_ℝ) p ∧
      mvfderiv (ufmModel d K n)
        (fun q ↦ ⟪Matrix.frameCol (pointMatrix q.1) k, Matrix.frameCol ΔW₂ k⟫_ℝ) p Δ₁ =
        ⟪Matrix.frameCol ΔW₁ k, Matrix.frameCol ΔW₂ k⟫_ℝ := by
    let L := (innerSL ℝ (Matrix.frameCol ΔW₂ k)).comp (frameColPiCLM d K k)
    have hmat_of (q : ObliqueSpace d K) : Matrix.of (pointPi q) = pointMatrix q := by
      ext r j; simp
    have hfn : (fun q : UFMManifold d K n ↦
        ⟪Matrix.frameCol (pointMatrix q.1) k, Matrix.frameCol ΔW₂ k⟫_ℝ) =
        L ∘ fun q : UFMManifold d K n ↦ pointPi q.1 := by
      funext q
      simp [L, frameColPiCLM_apply, hmat_of, real_inner_comm]
    rw [hfn]
    refine ⟨L.mdifferentiableAt.comp p hWq_md, ?_⟩
    have hmat_eq : Matrix.of (fun r k ↦ ufmTangentW Δ₁ r k) = ΔW₁ := by ext r j; rfl
    rw [L.mvfderiv_comp_apply hWq_md Δ₁, mvfderiv_ufm_pointPi_fst]
    simp [L, frameColPiCLM_apply, hmat_eq, real_inner_comm]
  have hscH (idx : Fin (K * n)) :
      MDifferentiableAt (ufmModel d K n) 𝓘(ℝ)
        (fun q ↦ ⟪Matrix.frameCol (pointMatrix q.2) idx, Matrix.frameCol ΔH₂ idx⟫_ℝ) p ∧
      mvfderiv (ufmModel d K n)
        (fun q ↦ ⟪Matrix.frameCol (pointMatrix q.2) idx, Matrix.frameCol ΔH₂ idx⟫_ℝ) p Δ₁ =
        ⟪Matrix.frameCol ΔH₁ idx, Matrix.frameCol ΔH₂ idx⟫_ℝ := by
    let L := (innerSL ℝ (Matrix.frameCol ΔH₂ idx)).comp (frameColPiCLM d (K * n) idx)
    have hmat_of (q : ObliqueSpace d (K * n)) : Matrix.of (pointPi q) = pointMatrix q := by
      ext r j; simp
    have hfn : (fun q : UFMManifold d K n ↦
        ⟪Matrix.frameCol (pointMatrix q.2) idx, Matrix.frameCol ΔH₂ idx⟫_ℝ) =
        L ∘ fun q : UFMManifold d K n ↦ pointPi q.2 := by
      funext q
      simp [L, frameColPiCLM_apply, hmat_of, real_inner_comm]
    rw [hfn]
    refine ⟨L.mdifferentiableAt.comp p hHq_md, ?_⟩
    have hmat_eq : Matrix.of (fun r idx ↦ ufmTangentH Δ₁ r idx) = ΔH₁ := by ext r j; rfl
    rw [L.mvfderiv_comp_apply hHq_md Δ₁, mvfderiv_ufm_pointPi_snd]
    simp [L, frameColPiCLM_apply, hmat_eq, real_inner_comm]
  obtain ⟨hpiece2_md, hpiece2_val⟩ := mvfderiv_const_mul_sum_of_eq_zero τ
    (fun k ↦ (hscW k).1) halpha_md
    (fun k ↦ isObliqueTangentMatrix_iff.1 (ufmTangentW_isObliqueTangentMatrix Δ₂) k) Δ₁
  obtain ⟨hpiece3_md, hpiece3_val⟩ := mvfderiv_const_mul_sum_of_eq_zero τ
    (fun idx ↦ (hscH idx).1) hbeta_md
    (fun idx ↦ isObliqueTangentMatrix_iff.1 (ufmTangentH_isObliqueTangentMatrix Δ₂) idx) Δ₁
  simp_rw [(hscW _).2] at hpiece2_val
  simp_rw [(hscH _).2] at hpiece3_val
  have hpiece12_md :
      MDifferentiableAt (ufmModel d K n) 𝓘(ℝ)
        (fun q : UFMManifold d K n ↦
          fderiv ℝ (logitObjectivePi K n) (Mq q) (Vq q) -
            τ * ∑ k : Fin K,
              ⟪Matrix.frameCol (pointMatrix q.1) k, Matrix.frameCol ΔW₂ k⟫_ℝ *
                alphaVec τ (pointMatrix q.1) (pointMatrix q.2) k) p :=
    hpiece1_md.sub hpiece2_md
  rw [hhess, hident, mvfderiv_fun_sub hpiece12_md hpiece3_md,
    mvfderiv_fun_sub hpiece1_md hpiece2_md, sub_apply, sub_apply,
    hpiece1_val, hpiece2_val, hpiece3_val]

/-- Quadratic-form specialization of `hessian_ceManifoldObjective` along a single tangent vector
`Δ : TangentSpace (ufmModel d K n) p`. -/
theorem hessian_ceManifoldObjective_self {d K n : ℕ} (τ : ℝ) (p : UFMManifold d K n)
    (Δ : TangentSpace (ufmModel d K n) p) :
    let W := pointMatrix p.1
    let H := pointMatrix p.2
    let M := τ • (Wᵀ * H)
    let G := logitGradMatrix K n M
    let ΔW := ufmTangentW Δ
    let ΔH := ufmTangentH Δ
    TauCeti.Manifold.hessian (ufmModel d K n) (ceManifoldObjective d K n τ) p Δ Δ =
      logitHessianBilin K n M (τ • (Wᵀ * ΔH + ΔWᵀ * H)) (τ • (Wᵀ * ΔH + ΔWᵀ * H)) +
        2 * τ * (Gᵀ * (ΔWᵀ * ΔH)).trace -
        τ * ∑ k : Fin K, alphaVec τ W H k * ‖Matrix.frameCol ΔW k‖ ^ 2 -
        τ * ∑ idx : Fin (K * n), betaVec τ W H idx * ‖Matrix.frameCol ΔH idx‖ ^ 2 := by
  intro W H M G ΔW ΔH
  rw [hessian_ceManifoldObjective τ p Δ Δ]
  have htr : τ * (Gᵀ * (ΔWᵀ * ΔH + ΔWᵀ * ΔH)).trace = 2 * τ * (Gᵀ * (ΔWᵀ * ΔH)).trace := by
    rw [Matrix.mul_add, Matrix.trace_add]; ring
  simp_rw [real_inner_self_eq_norm_sq]
  linarith

/-- At any critical point `p` of `ceManifoldObjective d K n τ`, `TauCeti.criticalHessian` agrees
with the Riemannian Hessian `TauCeti.Manifold.hessian`. -/
theorem criticalHessian_ceManifoldObjective_eq_hessian {d K n : ℕ} {τ : ℝ}
    {p : UFMManifold d K n}
    (hp : p ∈ TauCeti.criticalPoints (ufmModel d K n) (ceManifoldObjective d K n τ))
    (Δ₁ Δ₂ : TangentSpace (ufmModel d K n) p) :
    TauCeti.criticalHessian (ufmModel d K n) (ceManifoldObjective d K n τ) p Δ₁ Δ₂ =
      TauCeti.Manifold.hessian (ufmModel d K n) (ceManifoldObjective d K n τ) p Δ₁ Δ₂ :=
  (TauCeti.Manifold.hessian_eq_criticalHessian
    (contMDiff_ceManifoldObjective (τ := τ) (r := 2) p)
    (TauCeti.mem_criticalPoints.mp hp) Δ₁ Δ₂).symm

end Papers.arxiv_2209_09211

end

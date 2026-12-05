module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Dmitry Mineev, Evgeny Bobrov, and Viktor
Kuznetsov, "On the Interference Cancellation by Reduced Channel Zero Forcing Class of Precodings
in Massive MIMO Systems", arXiv:2202.00340 (v1), https://arxiv.org/abs/2202.00340. Original
paper copyright (c) 2022 Dmitry Mineev, Evgeny Bobrov, and Viktor Kuznetsov, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Topology.Instances.Matrix

import PaperLib.Analysis.Matrix.Cholesky
import PaperLib.LinearAlgebra.Matrix.Woodbury
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import TauCeti.Analysis.InnerProductSpace.GramSchmidtOrtho
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Topology.Instances.Matrix

/-!
# Self-Adjoint Operator Splitting, Generalized LSE Limit, and QR-MLD Detection

Formalizes Section 4 (`\label{sec:detection_options}`) of
*On the Interference Cancellation by Reduced Channel Zero Forcing Class of Precodings in Massive
MIMO Systems* (`arXiv:2202.00340v1`), establishing:
1. Self-adjoint operator splitting (`F + λ • G`) for complementary-range symmetric operators and
   Hermitian matrices, proving $\lambda$-independence of `(F + λ • G)⁻¹` on $\mathrm{im}(F)$ and
   of `Aᴴ * (F + λ • G)⁻¹` when $\mathrm{im}(A) \le \mathrm{im}(F)$ (`Proposition 1` &
   `Proposition 2`).
2. The generalized Least-Squares Estimation (LSE) detector $Aᴴ (A Aᴴ + \lambda R)⁻¹$, its exact
   Woodbury-type push-through identity $(Aᴴ R⁻¹ A + \lambda I)⁻¹ Aᴴ R⁻¹$, positive-definite
   invertibility near $\lambda = 0$ and for $\lambda > 0$, and its $\lambda \to 0$ limit
   $(Aᴴ R⁻¹ A)⁻¹ Aᴴ R⁻¹$ (`Proposition 3`).
3. Thin QR factorization via Gram–Schmidt orthonormalization, combined Cholesky + thin QR
   factorization $L⁻¹ A = Q_{\mathrm{mat}} R_{\mathrm{mat}}$, equality of the QR-MLD linear part
   $R_{\mathrm{mat}}⁻¹ Q_{\mathrm{mat}}ᴴ L⁻¹$ with the generalized LSE limit (`Proposition 4`),
   the diagonal-plus-strictly-upper decomposition $R_{\mathrm{mat}} = R_d + R_u$, recursive
   back-substitution, and symbol-wise discretized QR-MLD detection.

## Main declarations

- `Papers.arxiv_2202_00340.disjoint_ker_of_isSymmetric_of_sup_range_eq_top`,
  `Papers.arxiv_2202_00340.sup_ker_eq_top_of_isSymmetric_of_disjoint_range`,
  `Papers.arxiv_2202_00340.bijective_add_smul_of_isSymmetric`,
  `Papers.arxiv_2202_00340.hermitianSplitEquiv`,
  `Papers.arxiv_2202_00340.hermitianSplitRestrict`,
  `Papers.arxiv_2202_00340.hermitianSplitEquiv_symm_mem_range`:
  operator-level self-adjoint splitting (`Proposition 1`).
- `Papers.arxiv_2202_00340.hermitianMatrix_add_smul_isUnit`,
  `Papers.arxiv_2202_00340.hermitianMatrix_add_smul_inv_mulVec_eq_of_mem_range`,
  `Papers.arxiv_2202_00340.hermitianMatrix_conjTranspose_mul_add_smul_inv_eq_of_mem_range`:
  Hermitian matrix specialization (`Proposition 1` & `Proposition 2`).
- `Papers.arxiv_2202_00340.generalizedLseDetector`,
  `Papers.arxiv_2202_00340.generalizedLseDetector_eq_inv_mul_conjTranspose_mul_inv`,
  `Papers.arxiv_2202_00340.posDef_conjTranspose_mul_inv_mul`,
  `Papers.arxiv_2202_00340.exists_open_nhds_zero_isUnit_glse`,
  `Papers.arxiv_2202_00340.tendsto_generalizedLseDetector_nhdsWithin_ne`,
  `Papers.arxiv_2202_00340.tendsto_generalizedLseDetector_nhdsWithin_Ioi`:
  generalized LSE push-through identity, positive-definite invertibility, and $\lambda \to 0$
  limit (`Proposition 3`).
- `Papers.arxiv_2202_00340.exists_thin_qr_of_injective`,
  `Papers.arxiv_2202_00340.exists_cholesky_and_thin_qr`,
  `Papers.arxiv_2202_00340.exists_lowerTriangular_cholesky_and_thin_qr`,
  `qrMldLinearPart`, `qrMldLinearPart_eq_glse_limit`,
  `Papers.arxiv_2202_00340.diagMatrixPart`, `Papers.arxiv_2202_00340.strictUpperMatrixPart`,
  `Papers.arxiv_2202_00340.eq_diagMatrixPart_add_strictUpperMatrixPart`,
  `Papers.arxiv_2202_00340.inv_diagMatrixPart_mul_strictUpperMatrixPart_apply_of_not_lt`,
  `Papers.arxiv_2202_00340.qrMld_pre_backSubst_eq`,
  `Papers.arxiv_2202_00340.qrMldDetect`, `Papers.arxiv_2202_00340.backSubst`,
  `Papers.arxiv_2202_00340.qrMldDetect_id_eq_backSubst`,
  `Papers.arxiv_2202_00340.backSubst_mulVec`, `Papers.arxiv_2202_00340.backSubst_eq_inv_mulVec`,
  `Papers.arxiv_2202_00340.backSubst_qrMld_eq_linearPart`,
  `Papers.arxiv_2202_00340.qrMldDetect_noiseless_eq_linearPart`:
  Cholesky + thin QR factorization, QR-MLD linear part equivalence (`Proposition 4`),
  upper-triangular splitting, and recursive back-substitution / discretized QR-MLD.

## Source correspondence

- `main.tex`, Section `\label{sec:detection_options}`:
  - Proposition 1 (`\label{prop:hermitian}`):
    `Papers.arxiv_2202_00340.disjoint_ker_of_isSymmetric_of_sup_range_eq_top`,
    `Papers.arxiv_2202_00340.sup_ker_eq_top_of_isSymmetric_of_disjoint_range`,
    `Papers.arxiv_2202_00340.bijective_add_smul_of_isSymmetric`,
    `Papers.arxiv_2202_00340.hermitianSplitEquiv`,
    `Papers.arxiv_2202_00340.hermitianSplitRestrict`,
    `Papers.arxiv_2202_00340.hermitianSplitEquiv_symm_mem_range`,
    `Papers.arxiv_2202_00340.hermitianMatrix_add_smul_isUnit`,
    `Papers.arxiv_2202_00340.hermitianMatrix_add_smul_inv_mulVec_eq_of_mem_range`,
    `Papers.arxiv_2202_00340.hermitianMatrix_conjTranspose_mul_add_smul_inv_eq_of_mem_range`.
  - Proposition 2 (noiseless generalized LSE independence):
    `Papers.arxiv_2202_00340.generalizedLseDetector_eq_of_isHermitian_of_compl_range`.
  - Proposition 3 (`\label{prop:generalized_lse}`):
    `Papers.arxiv_2202_00340.generalizedLseDetector`,
    `Papers.arxiv_2202_00340.generalizedLseDetector_eq_inv_mul_conjTranspose_mul_inv`,
    `Papers.arxiv_2202_00340.tendsto_generalizedLseDetector_nhdsWithin_ne`,
    `Papers.arxiv_2202_00340.tendsto_generalizedLseDetector_nhdsWithin_Ioi`.
  - QR-MLD decomposition, back-substitution, and Proposition 4:
    `Papers.arxiv_2202_00340.exists_thin_qr_of_injective`,
    `Papers.arxiv_2202_00340.exists_cholesky_and_thin_qr`,
    `Papers.arxiv_2202_00340.exists_lowerTriangular_cholesky_and_thin_qr`,
    `Papers.arxiv_2202_00340.qrMldLinearPart`,
    `Papers.arxiv_2202_00340.qrMldLinearPart_eq_glse_limit`,
    `Papers.arxiv_2202_00340.diagMatrixPart`, `Papers.arxiv_2202_00340.strictUpperMatrixPart`,
    `Papers.arxiv_2202_00340.inv_diagMatrixPart_mul_strictUpperMatrixPart_apply_of_not_lt`,
    `Papers.arxiv_2202_00340.qrMld_pre_backSubst_eq`, `Papers.arxiv_2202_00340.qrMldDetect`,
    `Papers.arxiv_2202_00340.backSubst`, `Papers.arxiv_2202_00340.qrMldDetect_id_eq_backSubst`,
    `Papers.arxiv_2202_00340.backSubst_mulVec`, `Papers.arxiv_2202_00340.backSubst_eq_inv_mulVec`,
    `Papers.arxiv_2202_00340.backSubst_qrMld_eq_linearPart`,
    `Papers.arxiv_2202_00340.qrMldDetect_noiseless_eq_linearPart`.
-/

@[expose] public section

open scoped Matrix InnerProductSpace Topology ComplexOrder

namespace Papers.arxiv_2202_00340

/-! ### 1. Self-Adjoint Operator Splitting (Proposition 1) -/

section OperatorSplitting

variable {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]

/-- If two self-adjoint operators `F, G : V →ₗ[𝕜] V` have spanning ranges `range F ⊔ range G = ⊤`,
then their kernels have trivial intersection `Disjoint (ker F) (ker G)`. -/
theorem disjoint_ker_of_isSymmetric_of_sup_range_eq_top
    {F G : V →ₗ[𝕜] V} (hF : LinearMap.IsSymmetric F) (hG : LinearMap.IsSymmetric G)
    (hsup : LinearMap.range F ⊔ LinearMap.range G = ⊤) :
    Disjoint (LinearMap.ker F) (LinearMap.ker G) := by
  rw [disjoint_iff, ← hF.orthogonal_range, ← hG.orthogonal_range, Submodule.inf_orthogonal,
    hsup, Submodule.top_orthogonal_eq_bot]

variable [FiniteDimensional 𝕜 V]

/-- If two self-adjoint operators `F, G : V →ₗ[𝕜] V` on a finite-dimensional inner product space
have disjoint ranges `Disjoint (range F) (range G)`, then their kernels span `V`:
`ker F ⊔ ker G = ⊤`. -/
theorem sup_ker_eq_top_of_isSymmetric_of_disjoint_range
    {F G : V →ₗ[𝕜] V} (hF : LinearMap.IsSymmetric F) (hG : LinearMap.IsSymmetric G)
    (hdisj : Disjoint (LinearMap.range F) (LinearMap.range G)) :
    LinearMap.ker F ⊔ LinearMap.ker G = ⊤ := by
  have h1 := Submodule.finrank_add_finrank_orthogonal (LinearMap.range F)
  have h2 := Submodule.finrank_add_finrank_orthogonal (LinearMap.range G)
  have h12 := Submodule.finrank_add_finrank_orthogonal (LinearMap.range F ⊔ LinearMap.range G)
  have hsum_r := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range F) (LinearMap.range G)
  have hsum_k :=
    Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range F)ᗮ (LinearMap.range G)ᗮ
  rw [disjoint_iff.mp hdisj, finrank_bot, add_zero] at hsum_r
  rw [Submodule.inf_orthogonal] at hsum_k
  rw [← hF.orthogonal_range, ← hG.orthogonal_range]
  apply Submodule.eq_top_of_finrank_eq
  omega

/-- For self-adjoint operators `F, G : V →ₗ[𝕜] V` with complementary ranges and any `lam ≠ 0`,
the linear combination `F + lam • G` is bijective. -/
theorem bijective_add_smul_of_isSymmetric
    {F G : V →ₗ[𝕜] V} (hF : LinearMap.IsSymmetric F) (hG : LinearMap.IsSymmetric G)
    (hdisj : Disjoint (LinearMap.range F) (LinearMap.range G))
    (hsup : LinearMap.range F ⊔ LinearMap.range G = ⊤)
    {lam : 𝕜} (hlam : lam ≠ 0) :
    Function.Bijective (F + lam • G) := by
  have hinj : Function.Injective (F + lam • G) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.smul_apply] at hx
    have hFG : F x = G (-(lam • x)) := by
      rw [map_neg, map_smul, eq_neg_iff_add_eq_zero]
      exact hx
    have hmemF : F x ∈ LinearMap.range F := LinearMap.mem_range_self F x
    have hmemG : F x ∈ LinearMap.range G := ⟨-(lam • x), hFG.symm⟩
    have hFx : F x = 0 := Submodule.disjoint_def.mp hdisj (F x) hmemF hmemG
    have hGx : G x = 0 := by
      have hlamG : lam • G x = 0 := by simpa [hFx] using hx
      exact (smul_eq_zero.mp hlamG).resolve_left hlam
    exact Submodule.disjoint_def.mp
      (disjoint_ker_of_isSymmetric_of_sup_range_eq_top hF hG hsup) x hFx hGx
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- The linear automorphism `F + lam • G : V ≃ₗ[𝕜] V` associated to complementary-range
self-adjoint operators `F, G` and `lam ≠ 0`. -/
noncomputable def hermitianSplitEquiv (F G : V →ₗ[𝕜] V)
    (hF : LinearMap.IsSymmetric F) (hG : LinearMap.IsSymmetric G)
    (hdisj : Disjoint (LinearMap.range F) (LinearMap.range G))
    (hsup : LinearMap.range F ⊔ LinearMap.range G = ⊤)
    {lam : 𝕜} (hlam : lam ≠ 0) : V ≃ₗ[𝕜] V :=
  LinearEquiv.ofBijective (F + lam • G)
    (bijective_add_smul_of_isSymmetric hF hG hdisj hsup hlam)

/-- Definitional characterization of `Papers.arxiv_2202_00340.hermitianSplitEquiv`. -/
theorem hermitianSplitEquiv_def (F G : V →ₗ[𝕜] V)
    (hF : LinearMap.IsSymmetric F) (hG : LinearMap.IsSymmetric G)
    (hdisj : Disjoint (LinearMap.range F) (LinearMap.range G))
    (hsup : LinearMap.range F ⊔ LinearMap.range G = ⊤)
    {lam : 𝕜} (hlam : lam ≠ 0) :
    hermitianSplitEquiv F G hF hG hdisj hsup hlam =
      LinearEquiv.ofBijective (F + lam • G)
        (bijective_add_smul_of_isSymmetric hF hG hdisj hsup hlam) := rfl

/-- Evaluation of `Papers.arxiv_2202_00340.hermitianSplitEquiv`. -/
@[simp, grind =]
theorem hermitianSplitEquiv_apply (F G : V →ₗ[𝕜] V)
    (hF : LinearMap.IsSymmetric F) (hG : LinearMap.IsSymmetric G)
    (hdisj : Disjoint (LinearMap.range F) (LinearMap.range G))
    (hsup : LinearMap.range F ⊔ LinearMap.range G = ⊤)
    {lam : 𝕜} (hlam : lam ≠ 0) (x : V) :
    hermitianSplitEquiv F G hF hG hdisj hsup hlam x = F x + lam • G x := rfl

/-- The canonical $\lambda$-independent isomorphism `ker G ≃ₗ[𝕜] range F` sending
`x ↦ ⟨F x, LinearMap.mem_range_self F x⟩`. -/
noncomputable def hermitianSplitRestrict (F G : V →ₗ[𝕜] V)
    (hF : LinearMap.IsSymmetric F) (hG : LinearMap.IsSymmetric G)
    (hdisj : Disjoint (LinearMap.range F) (LinearMap.range G))
    (hsup : LinearMap.range F ⊔ LinearMap.range G = ⊤) :
    LinearMap.ker G ≃ₗ[𝕜] LinearMap.range F :=
  LinearEquiv.ofBijective
    { toFun := fun x ↦ ⟨F x.1, LinearMap.mem_range_self F x.1⟩
      map_add' := fun x y ↦ Subtype.ext (map_add F x.1 y.1)
      map_smul' := fun c x ↦ Subtype.ext (map_smul F c x.1) } <| by
    refine ⟨fun x y hxy ↦ Subtype.ext ?_, fun ⟨y, x, hx⟩ ↦ ?_⟩
    · have hFxy : F (x.1 - y.1) = 0 := by
        rw [map_sub, sub_eq_zero]
        exact congrArg Subtype.val hxy
      have hGxy : G (x.1 - y.1) = 0 := by
        rw [map_sub, LinearMap.mem_ker.mp x.2, LinearMap.mem_ker.mp y.2, sub_self]
      exact sub_eq_zero.mp (Submodule.disjoint_def.mp
        (disjoint_ker_of_isSymmetric_of_sup_range_eq_top hF hG hsup) (x.1 - y.1) hFxy hGxy)
    · have hxker : x ∈ LinearMap.ker F ⊔ LinearMap.ker G := by
        rw [sup_ker_eq_top_of_isSymmetric_of_disjoint_range hF hG hdisj]
        exact Submodule.mem_top
      obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hxker
      refine ⟨⟨v, hv⟩, Subtype.ext ?_⟩
      change F v = y
      rw [← hx, ← huv, map_add, LinearMap.mem_ker.mp hu, zero_add]

/-- Evaluation of `Papers.arxiv_2202_00340.hermitianSplitRestrict` in the ambient space `V`. -/
@[simp, grind =]
theorem hermitianSplitRestrict_apply (F G : V →ₗ[𝕜] V)
    (hF : LinearMap.IsSymmetric F) (hG : LinearMap.IsSymmetric G)
    (hdisj : Disjoint (LinearMap.range F) (LinearMap.range G))
    (hsup : LinearMap.range F ⊔ LinearMap.range G = ⊤) (x : LinearMap.ker G) :
    ((hermitianSplitRestrict F G hF hG hdisj hsup x : LinearMap.range F) : V) = F x.1 := by
  rw [hermitianSplitRestrict, LinearEquiv.ofBijective_apply]
  rfl

/-- **Proposition 1 (`\label{prop:hermitian}`)**: on `LinearMap.range F`, the inverse of
`F + lam • G` coincides with the $\lambda$-independent inverse of `hermitianSplitRestrict`, hence
does not depend on `lam ≠ 0`. -/
theorem hermitianSplitEquiv_symm_mem_range (F G : V →ₗ[𝕜] V)
    (hF : LinearMap.IsSymmetric F) (hG : LinearMap.IsSymmetric G)
    (hdisj : Disjoint (LinearMap.range F) (LinearMap.range G))
    (hsup : LinearMap.range F ⊔ LinearMap.range G = ⊤)
    {y : V} (hy : y ∈ LinearMap.range F) {lam : 𝕜} (hlam : lam ≠ 0) :
    ((hermitianSplitEquiv F G hF hG hdisj hsup hlam).symm y : V) =
      ((hermitianSplitRestrict F G hF hG hdisj hsup).symm ⟨y, hy⟩ : V) := by
  set z : LinearMap.ker G := (hermitianSplitRestrict F G hF hG hdisj hsup).symm ⟨y, hy⟩
  have hFz : F z.1 = y := by
    have hz := congrArg Subtype.val
      ((hermitianSplitRestrict F G hF hG hdisj hsup).apply_symm_apply ⟨y, hy⟩)
    simpa only [hermitianSplitRestrict_apply] using hz
  have hGz : G z.1 = 0 := LinearMap.mem_ker.mp z.2
  have heq : (hermitianSplitEquiv F G hF hG hdisj hsup hlam) z.1 = y := by
    rw [hermitianSplitEquiv_apply, hFz, hGz, smul_zero, add_zero]
  exact (hermitianSplitEquiv F G hF hG hdisj hsup hlam).symm_apply_eq.mpr heq.symm

end OperatorSplitting

section MatrixSplitting

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

omit [Fintype n] [DecidableEq n] in
private lemma range_toEuclideanLin_eq_map {m : Type*} [Fintype m] [DecidableEq m]
    (M : Matrix n m 𝕜) :
    LinearMap.range M.toEuclideanLin =
      (LinearMap.range M.mulVecLin).map (WithLp.linearEquiv 2 𝕜 (n → 𝕜)).symm.toLinearMap := by
  have hcomp : M.toEuclideanLin =
      (WithLp.linearEquiv 2 𝕜 (n → 𝕜)).symm.toLinearMap ∘ₗ
        M.mulVecLin ∘ₗ (WithLp.linearEquiv 2 𝕜 (m → 𝕜)).toLinearMap := rfl
  rw [hcomp, LinearMap.range_comp, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]

private lemma disjoint_range_toEuclideanLin {F G : Matrix n n 𝕜}
    (hdisj : Disjoint (LinearMap.range F.mulVecLin) (LinearMap.range G.mulVecLin)) :
    Disjoint (LinearMap.range F.toEuclideanLin) (LinearMap.range G.toEuclideanLin) := by
  rw [range_toEuclideanLin_eq_map, range_toEuclideanLin_eq_map, disjoint_iff]
  rw [← Submodule.map_inf _ (WithLp.linearEquiv 2 𝕜 (n → 𝕜)).symm.injective,
    disjoint_iff.mp hdisj, Submodule.map_bot]

private lemma sup_range_toEuclideanLin_eq_top {F G : Matrix n n 𝕜}
    (hsup : LinearMap.range F.mulVecLin ⊔ LinearMap.range G.mulVecLin = ⊤) :
    LinearMap.range F.toEuclideanLin ⊔ LinearMap.range G.toEuclideanLin = ⊤ := by
  rw [range_toEuclideanLin_eq_map, range_toEuclideanLin_eq_map, ← Submodule.map_sup, hsup,
    Submodule.map_top, LinearEquiv.range]

/-- For Hermitian matrices `F, G : Matrix n n 𝕜` with complementary ranges and any `lam ≠ 0`,
`F + lam • G` has unit determinant. -/
theorem hermitianMatrix_add_smul_isUnit {F G : Matrix n n 𝕜}
    (hF : F.IsHermitian) (hG : G.IsHermitian)
    (hdisj : Disjoint (LinearMap.range F.mulVecLin) (LinearMap.range G.mulVecLin))
    (hsup : LinearMap.range F.mulVecLin ⊔ LinearMap.range G.mulVecLin = ⊤)
    {lam : 𝕜} (hlam : lam ≠ 0) :
    IsUnit (F + lam • G).det := by
  have hbij := bijective_add_smul_of_isSymmetric
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hF)
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hG)
    (disjoint_range_toEuclideanLin hdisj)
    (sup_range_toEuclideanLin_eq_top hsup) hlam
  have hlin : (F + lam • G).toEuclideanLin = F.toEuclideanLin + lam • G.toEuclideanLin := by
    rw [map_add, map_smul]
  have hinj : Function.Injective (F + lam • G).mulVec := by
    intro x y hxy
    have hxy' : (F + lam • G).toEuclideanLin (WithLp.toLp 2 x) =
        (F + lam • G).toEuclideanLin (WithLp.toLp 2 y) := by
      ext i
      exact congrFun hxy i
    rw [hlin] at hxy'
    have heq := hbij.1 hxy'
    ext i
    exact congrFun (congrArg WithLp.ofLp heq) i
  exact (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp hinj)

/-- For Hermitian matrices `F, G : Matrix n n 𝕜` with complementary ranges and
`y ∈ range F.mulVecLin`, `(F + lam • G)⁻¹ *ᵥ y` does not depend on `lam ≠ 0`. -/
theorem hermitianMatrix_add_smul_inv_mulVec_eq_of_mem_range {F G : Matrix n n 𝕜}
    (hF : F.IsHermitian) (hG : G.IsHermitian)
    (hdisj : Disjoint (LinearMap.range F.mulVecLin) (LinearMap.range G.mulVecLin))
    (hsup : LinearMap.range F.mulVecLin ⊔ LinearMap.range G.mulVecLin = ⊤)
    {y : n → 𝕜} (hy : y ∈ LinearMap.range F.mulVecLin)
    {lam₁ lam₂ : 𝕜} (hlam₁ : lam₁ ≠ 0) (hlam₂ : lam₂ ≠ 0) :
    (F + lam₁ • G)⁻¹ *ᵥ y = (F + lam₂ • G)⁻¹ *ᵥ y := by
  have hFs := Matrix.isSymmetric_toEuclideanLin_iff.mpr hF
  have hGs := Matrix.isSymmetric_toEuclideanLin_iff.mpr hG
  have hd := disjoint_range_toEuclideanLin hdisj
  have hs := sup_range_toEuclideanLin_eq_top hsup
  have hy' : WithLp.toLp 2 y ∈ LinearMap.range F.toEuclideanLin := by
    obtain ⟨x, rfl⟩ := hy
    exact ⟨WithLp.toLp 2 x, rfl⟩
  have hsymm := (hermitianSplitEquiv_symm_mem_range
    F.toEuclideanLin G.toEuclideanLin hFs hGs hd hs hy' hlam₁).trans
    (hermitianSplitEquiv_symm_mem_range
      F.toEuclideanLin G.toEuclideanLin hFs hGs hd hs hy' hlam₂).symm
  have hmul : ∀ {lam : 𝕜} (hlam : lam ≠ 0),
      (F + lam • G)⁻¹ *ᵥ y =
        ((hermitianSplitEquiv F.toEuclideanLin G.toEuclideanLin hFs hGs hd hs hlam).symm
          (WithLp.toLp 2 y)).ofLp := by
    intro lam hlam
    set e := hermitianSplitEquiv F.toEuclideanLin G.toEuclideanLin hFs hGs hd hs hlam
    have happ : (F + lam • G) *ᵥ (e.symm (WithLp.toLp 2 y)).ofLp = y := by
      have h1 := e.apply_symm_apply (WithLp.toLp 2 y)
      ext i
      have hi := congrArg (fun v : EuclideanSpace 𝕜 n ↦ v.ofLp i) h1
      simpa only [e, hermitianSplitEquiv_apply, LinearMap.add_apply, LinearMap.smul_apply,
        PiLp.add_apply, PiLp.smul_apply, Matrix.toLpLin_apply, Matrix.add_mulVec,
        Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hi
    have hdet := hermitianMatrix_add_smul_isUnit hF hG hdisj hsup hlam
    calc (F + lam • G)⁻¹ *ᵥ y
        = (F + lam • G)⁻¹ *ᵥ ((F + lam • G) *ᵥ (e.symm (WithLp.toLp 2 y)).ofLp) := by
          rw [happ]
      _ = (e.symm (WithLp.toLp 2 y)).ofLp := by
          rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  rw [hmul hlam₁, hmul hlam₂, hsymm]

/-- For Hermitian matrices `F, G : Matrix n n 𝕜` with complementary ranges and any
`A : Matrix n p 𝕜` whose column space lies in `range F.mulVecLin`, `Aᴴ * (F + lam • G)⁻¹` is
independent of `lam ≠ 0`. -/
theorem hermitianMatrix_conjTranspose_mul_add_smul_inv_eq_of_mem_range
    {p : Type*} [Fintype p] {F G : Matrix n n 𝕜}
    (hF : F.IsHermitian) (hG : G.IsHermitian)
    (hdisj : Disjoint (LinearMap.range F.mulVecLin) (LinearMap.range G.mulVecLin))
    (hsup : LinearMap.range F.mulVecLin ⊔ LinearMap.range G.mulVecLin = ⊤)
    (A : Matrix n p 𝕜) (hAF : LinearMap.range A.mulVecLin ≤ LinearMap.range F.mulVecLin)
    {lam₁ lam₂ : 𝕜} (hlam₁ : lam₁ ≠ 0) (hlam₂ : lam₂ ≠ 0) :
    Aᴴ * (F + lam₁ • G)⁻¹ = Aᴴ * (F + lam₂ • G)⁻¹ := by
  classical
  have hslam₁ : star lam₁ ≠ 0 := star_ne_zero.mpr hlam₁
  have hslam₂ : star lam₂ ≠ 0 := star_ne_zero.mpr hlam₂
  have hleft : (F + star lam₁ • G)⁻¹ * A = (F + star lam₂ • G)⁻¹ * A := by
    ext i j
    have hy : A *ᵥ Pi.single j 1 ∈ LinearMap.range F.mulVecLin :=
      hAF (LinearMap.mem_range_self A.mulVecLin (Pi.single j 1))
    have hvec := congrFun
      (hermitianMatrix_add_smul_inv_mulVec_eq_of_mem_range hF hG hdisj hsup hy hslam₁ hslam₂) i
    have hcol : ∀ M : Matrix n n 𝕜, (M *ᵥ (A *ᵥ Pi.single j 1)) i = (M * A) i j := by
      intro M
      rw [Matrix.mulVec_mulVec]
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rwa [hcol, hcol] at hvec
  have hconj : ∀ lam : 𝕜, ((F + lam • G)⁻¹)ᴴ = (F + star lam • G)⁻¹ := by
    intro lam
    rw [Matrix.conjTranspose_nonsing_inv, Matrix.conjTranspose_add,
      Matrix.conjTranspose_smul, hF.eq, hG.eq]
  have hdag := congrArg Matrix.conjTranspose hleft
  simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hconj,
    star_star] using hdag

end MatrixSplitting

/-! ### 2. Generalized LSE Detector and Limit (Propositions 2 & 3) -/

section GeneralizedLSE

/-- The generalized Least-Squares Estimation (LSE) detector $Aᴴ (A Aᴴ + \lambda R)⁻¹$. -/
noncomputable def generalizedLseDetector {𝕜 Q P : Type*} [CommRing 𝕜] [StarRing 𝕜]
    [Fintype Q] [DecidableEq Q] [Fintype P]
    (A : Matrix Q P 𝕜) (R : Matrix Q Q 𝕜) (lam : 𝕜) : Matrix P Q 𝕜 :=
  Aᴴ * (A * Aᴴ + lam • R)⁻¹

/-- Definitional characterization of `Papers.arxiv_2202_00340.generalizedLseDetector`. -/
theorem generalizedLseDetector_def {𝕜 Q P : Type*} [CommRing 𝕜] [StarRing 𝕜]
    [Fintype Q] [DecidableEq Q] [Fintype P]
    (A : Matrix Q P 𝕜) (R : Matrix Q Q 𝕜) (lam : 𝕜) :
    generalizedLseDetector A R lam = Aᴴ * (A * Aᴴ + lam • R)⁻¹ := rfl

/-- Entrywise evaluation of `Papers.arxiv_2202_00340.generalizedLseDetector`. -/
@[simp, grind =]
theorem generalizedLseDetector_apply {𝕜 Q P : Type*} [CommRing 𝕜] [StarRing 𝕜]
    [Fintype Q] [DecidableEq Q] [Fintype P]
    (A : Matrix Q P 𝕜) (R : Matrix Q Q 𝕜) (lam : 𝕜) (i : P) (j : Q) :
    generalizedLseDetector A R lam i j = (Aᴴ * (A * Aᴴ + lam • R)⁻¹) i j := rfl

/-- **Proposition 2 (noiseless generalized LSE independence)**: when `R` is Hermitian with range
complementary to the column space of `A`, `generalizedLseDetector A R lam` does not depend on
`lam ≠ 0`. -/
theorem generalizedLseDetector_eq_of_isHermitian_of_compl_range
    {𝕜 Q P : Type*} [RCLike 𝕜] [Fintype Q] [DecidableEq Q] [Fintype P]
    (A : Matrix Q P 𝕜) {R : Matrix Q Q 𝕜} (hR : R.IsHermitian)
    (hdisj : Disjoint (LinearMap.range A.mulVecLin) (LinearMap.range R.mulVecLin))
    (hsup : LinearMap.range A.mulVecLin ⊔ LinearMap.range R.mulVecLin = ⊤)
    {lam₁ lam₂ : 𝕜} (hlam₁ : lam₁ ≠ 0) (hlam₂ : lam₂ ≠ 0) :
    generalizedLseDetector A R lam₁ = generalizedLseDetector A R lam₂ := by
  classical
  have hAA : (A * Aᴴ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hrange : LinearMap.range (A * Aᴴ).mulVecLin = LinearMap.range A.mulVecLin := by
    apply le_antisymm
    · rw [Matrix.mulVecLin_mul]
      exact LinearMap.range_comp_le_range Aᴴ.mulVecLin A.mulVecLin
    · rintro _ ⟨x, rfl⟩
      have hx' : A.toEuclideanLin (WithLp.toLp 2 x) ∈ LinearMap.range A.toEuclideanLin :=
        LinearMap.mem_range_self _ _
      rw [← LinearMap.range_self_comp_adjoint A.toEuclideanLin,
        ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint] at hx'
      obtain ⟨z, hz⟩ := hx'
      rw [LinearMap.comp_apply] at hz
      refine ⟨z.ofLp, ?_⟩
      ext i
      have hzi := congrArg (fun v : EuclideanSpace 𝕜 Q ↦ v.ofLp i) hz
      simpa only [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, Matrix.mulVecLin_apply] using hzi
  rw [generalizedLseDetector_def, generalizedLseDetector_def]
  exact hermitianMatrix_conjTranspose_mul_add_smul_inv_eq_of_mem_range
    hAA hR (hrange.symm ▸ hdisj) (hrange.symm ▸ hsup) A hrange.ge hlam₁ hlam₂

/-- Exact algebraic push-through identity for the generalized LSE detector:
`Aᴴ * (A * Aᴴ + lam • R)⁻¹ = (Aᴴ * R⁻¹ * A + lam • 1)⁻¹ * Aᴴ * R⁻¹`. -/
theorem generalizedLseDetector_eq_inv_mul_conjTranspose_mul_inv
    {𝕜 Q P : Type*} [CommRing 𝕜] [StarRing 𝕜]
    [Fintype Q] [DecidableEq Q] [Fintype P] [DecidableEq P]
    (A : Matrix Q P 𝕜) (R : Matrix Q Q 𝕜) (lam : 𝕜)
    (hR : IsUnit R.det) (hM : IsUnit (A * Aᴴ + lam • R).det)
    (hC : IsUnit (Aᴴ * R⁻¹ * A + lam • 1).det) :
    generalizedLseDetector A R lam = (Aᴴ * R⁻¹ * A + lam • 1)⁻¹ * Aᴴ * R⁻¹ := by
  rw [generalizedLseDetector_def]
  set M : Matrix Q Q 𝕜 := A * Aᴴ + lam • R
  set C : Matrix P P 𝕜 := Aᴴ * R⁻¹ * A + lam • 1
  set X : Matrix P Q 𝕜 := Aᴴ * M⁻¹
  set Y : Matrix P Q 𝕜 := C⁻¹ * Aᴴ * R⁻¹
  have hCXM : C * X * M = C * Y * M := by
    have hLHS : C * X * M = Aᴴ * R⁻¹ * (A * Aᴴ) + lam • Aᴴ := by
      calc C * X * M
          = C * Aᴴ * (M⁻¹ * M) := by simp only [X, Matrix.mul_assoc]
        _ = (Aᴴ * R⁻¹ * A + lam • 1) * Aᴴ := by
            rw [Matrix.nonsing_inv_mul M hM, Matrix.mul_one]
        _ = Aᴴ * R⁻¹ * (A * Aᴴ) + lam • Aᴴ := by
            rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul]; simp only [Matrix.mul_assoc]
    have hRHS : C * Y * M = Aᴴ * R⁻¹ * (A * Aᴴ) + lam • Aᴴ := by
      calc C * Y * M
          = (C * C⁻¹) * Aᴴ * R⁻¹ * (A * Aᴴ + lam • R) := by
            simp only [Y, M, Matrix.mul_assoc]
        _ = Aᴴ * R⁻¹ * (A * Aᴴ + lam • R) := by
            rw [Matrix.mul_nonsing_inv C hC, Matrix.one_mul]
        _ = Aᴴ * R⁻¹ * (A * Aᴴ) + lam • (Aᴴ * (R⁻¹ * R)) := by
            rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_assoc]; simp only [Matrix.mul_assoc]
        _ = Aᴴ * R⁻¹ * (A * Aᴴ) + lam • Aᴴ := by
            rw [Matrix.nonsing_inv_mul R hR, Matrix.mul_one]
    exact hLHS.trans hRHS.symm
  calc X = (1 : Matrix P P 𝕜) * X * (1 : Matrix Q Q 𝕜) := by
        rw [Matrix.one_mul, Matrix.mul_one]
    _ = (C⁻¹ * C) * X * (M * M⁻¹) := by
        rw [Matrix.nonsing_inv_mul C hC, Matrix.mul_nonsing_inv M hM]
    _ = C⁻¹ * (C * X * M) * M⁻¹ := by simp only [Matrix.mul_assoc]
    _ = C⁻¹ * (C * Y * M) * M⁻¹ := by rw [hCXM]
    _ = (C⁻¹ * C) * Y * (M * M⁻¹) := by simp only [Matrix.mul_assoc]
    _ = (1 : Matrix P P 𝕜) * Y * (1 : Matrix Q Q 𝕜) := by
        rw [Matrix.nonsing_inv_mul C hC, Matrix.mul_nonsing_inv M hM]
    _ = Y := by rw [Matrix.one_mul, Matrix.mul_one]

section PosDefGLSE

variable {𝕜 Q P : Type*} [RCLike 𝕜] [Fintype Q] [DecidableEq Q] [Fintype P] [DecidableEq P]

private lemma ofReal_pos_rclike {t : ℝ} (ht : 0 < t) : (0 : 𝕜) < (t : 𝕜) := by
  rw [RCLike.pos_iff]
  exact ⟨by simpa [RCLike.ofReal_re] using ht, by simp⟩

omit [DecidableEq P] in
/-- When `R` is positive definite and `A.mulVec` is injective, the weighted Gram matrix
`Aᴴ * R⁻¹ * A` is positive definite. -/
theorem posDef_conjTranspose_mul_inv_mul {R : Matrix Q Q 𝕜} (hR : R.PosDef)
    {A : Matrix Q P 𝕜} (hA : Function.Injective A.mulVec) :
    (Aᴴ * R⁻¹ * A).PosDef :=
  hR.inv.conjTranspose_mul_mul_same hA

/-- For any positive real `t > 0`, `Aᴴ * R⁻¹ * A + (t : 𝕜) • 1` has unit determinant when
`R.PosDef` and `Function.Injective A.mulVec`. -/
theorem isUnit_det_conjTranspose_mul_inv_mul_add_pos_real
    {R : Matrix Q Q 𝕜} (hR : R.PosDef) {A : Matrix Q P 𝕜} (hA : Function.Injective A.mulVec)
    {t : ℝ} (ht : 0 < t) :
    IsUnit (Aᴴ * R⁻¹ * A + (t : 𝕜) • (1 : Matrix P P 𝕜)).det := by
  have hpos : (Aᴴ * R⁻¹ * A + (t : 𝕜) • (1 : Matrix P P 𝕜)).PosDef :=
    (posDef_conjTranspose_mul_inv_mul hR hA).add
      ((Matrix.PosDef.one (n := P) (R := 𝕜)).smul (ofReal_pos_rclike ht))
  exact (Matrix.isUnit_iff_isUnit_det _).mp hpos.isUnit

omit [DecidableEq P] in
/-- For any positive real `t > 0`, `A * Aᴴ + (t : 𝕜) • R` has unit determinant when `R.PosDef`. -/
theorem isUnit_det_self_mul_conjTranspose_add_pos_real
    {R : Matrix Q Q 𝕜} (hR : R.PosDef) (A : Matrix Q P 𝕜) {t : ℝ} (ht : 0 < t) :
    IsUnit (A * Aᴴ + (t : 𝕜) • R).det := by
  have hpos : (A * Aᴴ + (t : 𝕜) • R).PosDef :=
    (hR.smul (ofReal_pos_rclike ht)).posSemidef_add (Matrix.posSemidef_self_mul_conjTranspose A)
  exact (Matrix.isUnit_iff_isUnit_det _).mp hpos.isUnit

/-- For any `lam ≠ 0` and invertible `R`, `A * Aᴴ + lam • R` is invertible if and only if
`Aᴴ * R⁻¹ * A + lam • 1` is invertible. -/
theorem isUnit_det_add_smul_iff_of_ne_zero
    (A : Matrix Q P 𝕜) {R : Matrix Q Q 𝕜} (hR : IsUnit R.det) {lam : 𝕜} (hlam : lam ≠ 0) :
    IsUnit (A * Aᴴ + lam • R).det ↔ IsUnit (Aᴴ * R⁻¹ * A + lam • (1 : Matrix P P 𝕜)).det := by
  have hRU : IsUnit R := (Matrix.isUnit_iff_isUnit_det R).mpr hR
  have hlamRU : IsUnit (lam • R) := by
    refine ⟨⟨lam • R, lam⁻¹ • R⁻¹, ?_, ?_⟩, rfl⟩
    · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hlam, one_smul,
        Matrix.mul_nonsing_inv R hR]
    · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hlam, one_smul,
        Matrix.nonsing_inv_mul R hR]
  have hlamRinv : (lam • R)⁻¹ = lam⁻¹ • R⁻¹ := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hlam, one_smul,
      Matrix.mul_nonsing_inv R hR]
  have hrew : A * Aᴴ + lam • R = lam • R + (1 : 𝕜) • (A * Aᴴ) := by
    rw [one_smul, add_comm]
  rw [← Matrix.isUnit_iff_isUnit_det, hrew,
    Matrix.isUnit_add_smul_mul_iff A Aᴴ one_ne_zero hlamRU, inv_one, one_smul, hlamRinv,
    Matrix.mul_smul, Matrix.smul_mul, ← Matrix.isUnit_iff_isUnit_det]
  have hscale : (1 : Matrix P P 𝕜) + lam⁻¹ • (Aᴴ * R⁻¹ * A) =
      lam⁻¹ • (Aᴴ * R⁻¹ * A + lam • (1 : Matrix P P 𝕜)) := by
    rw [smul_add, smul_smul, inv_mul_cancel₀ hlam, one_smul, add_comm]
  rw [hscale]
  have hinvU : IsUnit (lam⁻¹ • (1 : Matrix P P 𝕜)) := by
    refine ⟨⟨lam⁻¹ • 1, lam • 1, ?_, ?_⟩, rfl⟩
    · simp [smul_smul, hlam]
    · simp [smul_smul, hlam]
  have hmul : lam⁻¹ • (Aᴴ * R⁻¹ * A + lam • (1 : Matrix P P 𝕜)) =
      (lam⁻¹ • (1 : Matrix P P 𝕜)) * (Aᴴ * R⁻¹ * A + lam • (1 : Matrix P P 𝕜)) := by
    rw [Matrix.smul_mul, Matrix.one_mul]
  rw [hmul, IsUnit.mul_iff]
  exact and_iff_right hinvU

/-- When `R.PosDef` and `Function.Injective A.mulVec`, there is an open neighborhood `U` of
`0 : 𝕜` on which `Aᴴ * R⁻¹ * A + lam • 1` is invertible everywhere and `A * Aᴴ + lam • R` is
invertible for all `lam ∈ U` with `lam ≠ 0`. -/
theorem exists_open_nhds_zero_isUnit_glse
    {R : Matrix Q Q 𝕜} (hR : R.PosDef) {A : Matrix Q P 𝕜} (hA : Function.Injective A.mulVec) :
    ∃ U : Set 𝕜, IsOpen U ∧ (0 : 𝕜) ∈ U ∧
      (∀ lam ∈ U, IsUnit (Aᴴ * R⁻¹ * A + lam • (1 : Matrix P P 𝕜)).det) ∧
      (∀ lam ∈ U, lam ≠ 0 → IsUnit (A * Aᴴ + lam • R).det) := by
  let U : Set 𝕜 := {lam : 𝕜 | IsUnit (Aᴴ * R⁻¹ * A + lam • (1 : Matrix P P 𝕜)).det}
  have hcont : Continuous fun lam : 𝕜 ↦ (Aᴴ * R⁻¹ * A + lam • (1 : Matrix P P 𝕜)).det := by
    refine Continuous.matrix_det ?_
    exact continuous_const.add (continuous_id.smul continuous_const)
  have hUopen : IsOpen U := by
    have hUeq : U = {lam : 𝕜 | (Aᴴ * R⁻¹ * A + lam • (1 : Matrix P P 𝕜)).det ≠ 0} := by
      ext lam
      simp [U, isUnit_iff_ne_zero]
    rw [hUeq]
    exact isOpen_ne.preimage hcont
  have h0U : (0 : 𝕜) ∈ U := by
    change IsUnit (Aᴴ * R⁻¹ * A + (0 : 𝕜) • (1 : Matrix P P 𝕜)).det
    rw [zero_smul, add_zero]
    exact (Matrix.isUnit_iff_isUnit_det _).mp (posDef_conjTranspose_mul_inv_mul hR hA).isUnit
  have hRdet : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR.isUnit
  exact ⟨U, hUopen, h0U, fun _ hlam ↦ hlam,
    fun lam hlam hne ↦ (isUnit_det_add_smul_iff_of_ne_zero A hRdet hne).mpr hlam⟩

/-- **Proposition 3 (`\label{prop:generalized_lse}`, punctured neighborhood limit)**:
when `R.PosDef` and `Function.Injective A.mulVec`, the generalized LSE detector converges as
`lam → 0` (`lam ≠ 0`) to `(Aᴴ * R⁻¹ * A)⁻¹ * Aᴴ * R⁻¹`. -/
theorem tendsto_generalizedLseDetector_nhdsWithin_ne
    {R : Matrix Q Q 𝕜} (hR : R.PosDef) {A : Matrix Q P 𝕜} (hA : Function.Injective A.mulVec) :
    Filter.Tendsto (generalizedLseDetector A R) (nhdsWithin (0 : 𝕜) {(0 : 𝕜)}ᶜ)
      (nhds ((Aᴴ * R⁻¹ * A)⁻¹ * Aᴴ * R⁻¹)) := by
  obtain ⟨U, hUopen, h0U, hCU, hMU⟩ := exists_open_nhds_zero_isUnit_glse hR hA
  have hRdet : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR.isUnit
  have hev : generalizedLseDetector A R =ᶠ[nhdsWithin (0 : 𝕜) {(0 : 𝕜)}ᶜ]
      fun lam : 𝕜 ↦ (Aᴴ * R⁻¹ * A + lam • (1 : Matrix P P 𝕜))⁻¹ * Aᴴ * R⁻¹ := by
    have hU_nhds : U ∈ nhdsWithin (0 : 𝕜) {(0 : 𝕜)}ᶜ :=
      mem_nhdsWithin_of_mem_nhds (hUopen.mem_nhds h0U)
    filter_upwards [hU_nhds, self_mem_nhdsWithin] with lam hlamU hlamne
    have hne : lam ≠ 0 := by simpa using hlamne
    exact generalizedLseDetector_eq_inv_mul_conjTranspose_mul_inv A R lam hRdet
      (hMU lam hlamU hne) (hCU lam hlamU)
  have hdet0 : (Aᴴ * R⁻¹ * A + (0 : 𝕜) • (1 : Matrix P P 𝕜)).det ≠ 0 := by
    rw [zero_smul, add_zero]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp
      (posDef_conjTranspose_mul_inv_mul hR hA).isUnit).ne_zero
  have hcont_fam : Continuous fun lam : 𝕜 ↦ Aᴴ * R⁻¹ * A + lam • (1 : Matrix P P 𝕜) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hcont_inv : ContinuousAt
      (fun lam : 𝕜 ↦ (Aᴴ * R⁻¹ * A + lam • (1 : Matrix P P 𝕜))⁻¹) 0 :=
    ContinuousAt.matrix_inv hcont_fam.continuousAt hdet0
  have hcont_rhs : ContinuousAt
      (fun lam : 𝕜 ↦ (Aᴴ * R⁻¹ * A + lam • (1 : Matrix P P 𝕜))⁻¹ * Aᴴ * R⁻¹) 0 :=
    ((continuous_id.matrix_mul continuous_const).matrix_mul
      continuous_const).continuousAt.comp hcont_inv
  have htend : Filter.Tendsto
      (fun lam : 𝕜 ↦ (Aᴴ * R⁻¹ * A + lam • (1 : Matrix P P 𝕜))⁻¹ * Aᴴ * R⁻¹)
      (nhdsWithin (0 : 𝕜) {(0 : 𝕜)}ᶜ)
      (nhds ((Aᴴ * R⁻¹ * A)⁻¹ * Aᴴ * R⁻¹)) := by
    have h0 := hcont_rhs.tendsto
    simp only [zero_smul, add_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  exact htend.congr' hev.symm

/-- **Proposition 3 (`\label{prop:generalized_lse}`, positive real limit)**:
for positive real `t > 0`, `generalizedLseDetector A R (t : 𝕜)` converges as `t → 0⁺` to
`(Aᴴ * R⁻¹ * A)⁻¹ * Aᴴ * R⁻¹`. -/
theorem tendsto_generalizedLseDetector_nhdsWithin_Ioi
    {R : Matrix Q Q 𝕜} (hR : R.PosDef) {A : Matrix Q P 𝕜} (hA : Function.Injective A.mulVec) :
    Filter.Tendsto (fun t : ℝ ↦ generalizedLseDetector A R (t : 𝕜))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((Aᴴ * R⁻¹ * A)⁻¹ * Aᴴ * R⁻¹)) := by
  have hmap : Filter.Tendsto (fun t : ℝ ↦ (t : 𝕜))
      (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin (0 : 𝕜) {(0 : 𝕜)}ᶜ) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa only [RCLike.ofReal_zero] using
        (RCLike.continuous_ofReal.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact Set.mem_compl_singleton_iff.mpr (RCLike.ofReal_ne_zero.mpr (Set.mem_Ioi.mp ht).ne')
  exact (tendsto_generalizedLseDetector_nhdsWithin_ne hR hA).comp hmap

end PosDefGLSE

end GeneralizedLSE

/-! ### 3. Cholesky + Thin QR Decomposition, Back-Substitution, and QR-MLD (Proposition 4) -/

section ThinQRAndCholesky

/-- **Thin QR decomposition**: any matrix `M : Matrix Q P 𝕜` with injective `M.mulVec` factors as
`M = Q_mat * R_mat` with `Q_matᴴ * Q_mat = 1`, `R_mat` upper triangular, and strictly positive
real diagonal entries `0 < RCLike.re (R_mat i i)` and `RCLike.im (R_mat i i) = 0`. -/
theorem exists_thin_qr_of_injective
    {𝕜 Q P : Type*} [RCLike 𝕜] [Fintype Q]
    [Fintype P] [DecidableEq P] [LinearOrder P]
    (M : Matrix Q P 𝕜) (hM : Function.Injective M.mulVec) :
    ∃ (Q_mat : Matrix Q P 𝕜) (R_mat : Matrix P P 𝕜),
      Q_matᴴ * Q_mat = 1 ∧
      R_mat.IsUpperTriangular ∧
      (∀ i, 0 < RCLike.re (R_mat i i) ∧ RCLike.im (R_mat i i) = 0) ∧
      IsUnit R_mat.det ∧
      M = Q_mat * R_mat := by
  classical
  let : LocallyFiniteOrderBot P :=
    LocallyFiniteOrderBot.ofIic' P (fun a ↦ Finset.univ.filter (· ≤ a)) (by simp)
  let f : P → EuclideanSpace 𝕜 Q := fun j ↦ WithLp.toLp 2 (fun k ↦ M k j)
  have hsingle : ∀ (k : Q) (v : EuclideanSpace 𝕜 Q),
      ⟪EuclideanSpace.single k (1 : 𝕜), v⟫_𝕜 = v k := by
    intro k v
    rw [PiLp.inner_apply, Finset.sum_eq_single k]
    · simp
    · intro b _ hbk
      simp [EuclideanSpace.single, hbk]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  have hli : LinearIndependent 𝕜 f := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0 : M *ᵥ c = 0 := by
      ext k
      have hk := congrArg (fun v : EuclideanSpace 𝕜 Q ↦ ⟪EuclideanSpace.single k (1 : 𝕜), v⟫_𝕜) hc
      rw [inner_sum, hsingle] at hk
      simpa only [inner_smul_right, hsingle, inner_zero_right, PiLp.zero_apply, Pi.zero_apply,
        PiLp.smul_apply, smul_eq_mul, f, Matrix.mulVec, dotProduct, mul_comm] using hk
    have hceq : c = 0 := hM (h0.trans (Matrix.mulVec_zero M).symm)
    intro i
    exact congrFun hceq i
  let u : P → EuclideanSpace 𝕜 Q := InnerProductSpace.gramSchmidtNormed 𝕜 f
  have hu : Orthonormal 𝕜 u := InnerProductSpace.gramSchmidtNormed_orthonormal hli
  let Q_mat : Matrix Q P 𝕜 := Matrix.of fun k i ↦ (u i).ofLp k
  let R_mat : Matrix P P 𝕜 := Matrix.of fun i j ↦ ⟪u i, f j⟫_𝕜
  have hRtri : R_mat.IsUpperTriangular := by
    intro i j hij
    have hji : j < i := hij
    simp only [R_mat, Matrix.of_apply, u, InnerProductSpace.gramSchmidtNormed, inner_smul_left,
      InnerProductSpace.gramSchmidt_inv_triangular 𝕜 f hji, mul_zero]
  have hdiag : ∀ i, 0 < RCLike.re (R_mat i i) ∧ RCLike.im (R_mat i i) = 0 := by
    intro i
    have hri : R_mat i i = (‖InnerProductSpace.gramSchmidt 𝕜 f i‖ : 𝕜) := by
      simp only [R_mat, Matrix.of_apply, u, InnerProductSpace.inner_gramSchmidtNormed_eq_norm]
    have hne : InnerProductSpace.gramSchmidt 𝕜 f i ≠ 0 :=
      InnerProductSpace.gramSchmidt_ne_zero i hli
    rw [hri, RCLike.ofReal_re, RCLike.ofReal_im]
    exact ⟨norm_pos_iff.mpr hne, rfl⟩
  have hRdet : IsUnit R_mat.det := by
    rw [Matrix.det_of_isUpperTriangular hRtri, isUnit_iff_ne_zero]
    refine Finset.prod_ne_zero_iff.mpr fun i _ h0 ↦ ?_
    have hre := congrArg RCLike.re h0
    simp only [map_zero] at hre
    exact (hdiag i).1.ne' hre
  refine ⟨Q_mat, R_mat, ?_, hRtri, hdiag, hRdet, ?_⟩
  · ext i j
    have hinner : (Q_matᴴ * Q_mat) i j = ⟪u i, u j⟫_𝕜 := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, PiLp.inner_apply, Q_mat,
        Matrix.of_apply, RCLike.inner_apply, RCLike.star_def, mul_comm]
    rw [hinner]
    by_cases hij : i = j
    · subst hij
      rw [Matrix.one_apply_eq, orthonormal_iff_ite.mp hu i i]
      simp
    · rw [Matrix.one_apply_ne hij, orthonormal_iff_ite.mp hu i j]
      simp [hij]
  · ext k j
    have hexp := congrArg (fun v : EuclideanSpace 𝕜 Q ↦ ⟪EuclideanSpace.single k (1 : 𝕜), v⟫_𝕜)
      (InnerProductSpace.gramSchmidt_sum_univ_eq (𝕜 := 𝕜) f j)
    rw [inner_sum, hsingle] at hexp
    simpa only [inner_smul_right, hsingle, PiLp.smul_apply, smul_eq_mul, f, Matrix.mul_apply,
      Q_mat, R_mat, Matrix.of_apply, u, mul_comm] using hexp.symm

/-- **Cholesky + Thin QR decomposition**: given `R.PosDef` and `Function.Injective A.mulVec`, there
exist `L : Matrix Q Q 𝕜`, `Q_mat : Matrix Q P 𝕜`, and `R_mat : Matrix P P 𝕜` such that
`L * Lᴴ = R`, `IsUnit L.det`, `Q_matᴴ * Q_mat = 1`, `R_mat.IsUpperTriangular`, `IsUnit R_mat.det`,
and `L⁻¹ * A = Q_mat * R_mat`. -/
theorem exists_cholesky_and_thin_qr
    {𝕜 Q P : Type*} [RCLike 𝕜] [Fintype Q] [DecidableEq Q]
    [Fintype P] [DecidableEq P] [LinearOrder P]
    (R : Matrix Q Q 𝕜) (hR : R.PosDef)
    (A : Matrix Q P 𝕜) (hA : Function.Injective A.mulVec) :
    ∃ (L : Matrix Q Q 𝕜) (Q_mat : Matrix Q P 𝕜) (R_mat : Matrix P P 𝕜),
      L * Lᴴ = R ∧
      IsUnit L.det ∧
      Q_matᴴ * Q_mat = 1 ∧
      R_mat.IsUpperTriangular ∧
      IsUnit R_mat.det ∧
      L⁻¹ * A = Q_mat * R_mat := by
  let e : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
  let R' : Matrix (Fin (Fintype.card Q)) (Fin (Fintype.card Q)) 𝕜 := R.submatrix e.symm e.symm
  have hR' : R'.PosDef := hR.submatrix e.symm.injective
  obtain ⟨L', _, _, hL'gram⟩ := hR'.posSemidef.exists_isLowerTriangular_mul_conjTranspose_self
  let L : Matrix Q Q 𝕜 := L'.submatrix e e
  have hLL : L * Lᴴ = R := by
    ext i j
    simp only [L, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply]
    rw [Equiv.sum_comp e (fun k ↦ L' (e i) k * star (L' (e j) k))]
    have hij := congrFun (congrFun hL'gram (e i)) (e j)
    simpa only [R', Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply,
      Equiv.symm_apply_apply] using hij.symm
  have hLdet : IsUnit L.det := by
    have hdet : L.det * star L.det = R.det := by
      rw [← Matrix.det_conjTranspose, ← Matrix.det_mul, hLL]
    have hRdet : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR.isUnit
    exact isUnit_of_mul_isUnit_left (hdet.symm ▸ hRdet)
  have hLAinj : Function.Injective (L⁻¹ * A).mulVec := by
    intro x y hxy
    have h1 := congrArg (L *ᵥ ·) hxy
    simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv L hLdet,
      Matrix.one_mul] at h1
    exact hA h1
  obtain ⟨Q_mat, R_mat, hQ, hRtri, _, hRdet, hQR⟩ := exists_thin_qr_of_injective (L⁻¹ * A) hLAinj
  exact ⟨L, Q_mat, R_mat, hLL, hLdet, hQ, hRtri, hRdet, hQR⟩

/-- **Lower-triangular Cholesky + Thin QR decomposition**: when `Q` is linearly ordered, `L` can
additionally be chosen lower triangular (`L.IsLowerTriangular`). -/
theorem exists_lowerTriangular_cholesky_and_thin_qr
    {𝕜 Q P : Type*} [RCLike 𝕜] [Fintype Q] [DecidableEq Q] [LinearOrder Q]
    [Fintype P] [DecidableEq P] [LinearOrder P]
    (R : Matrix Q Q 𝕜) (hR : R.PosDef)
    (A : Matrix Q P 𝕜) (hA : Function.Injective A.mulVec) :
    ∃ (L : Matrix Q Q 𝕜) (Q_mat : Matrix Q P 𝕜) (R_mat : Matrix P P 𝕜),
      L.IsLowerTriangular ∧
      L * Lᴴ = R ∧
      IsUnit L.det ∧
      Q_matᴴ * Q_mat = 1 ∧
      R_mat.IsUpperTriangular ∧
      IsUnit R_mat.det ∧
      L⁻¹ * A = Q_mat * R_mat := by
  obtain ⟨L, hLtri, _, hLL⟩ := hR.posSemidef.exists_isLowerTriangular_mul_conjTranspose_self
  have hLdet : IsUnit L.det := by
    have hdet : L.det * star L.det = R.det := by
      rw [← Matrix.det_conjTranspose, ← Matrix.det_mul, hLL.symm]
    have hRdet : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR.isUnit
    exact isUnit_of_mul_isUnit_left (hdet.symm ▸ hRdet)
  have hLAinj : Function.Injective (L⁻¹ * A).mulVec := by
    intro x y hxy
    have h1 := congrArg (L *ᵥ ·) hxy
    simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv L hLdet,
      Matrix.one_mul] at h1
    exact hA h1
  obtain ⟨Q_mat, R_mat, hQ, hRtri, _, hRdet, hQR⟩ := exists_thin_qr_of_injective (L⁻¹ * A) hLAinj
  exact ⟨L, Q_mat, R_mat, hLtri, hLL.symm, hLdet, hQ, hRtri, hRdet, hQR⟩

/-- The linear part $R_{\mathrm{mat}}⁻¹ Q_{\mathrm{mat}}ᴴ L⁻¹$ of the QR-MLD detector. -/
noncomputable def qrMldLinearPart {𝕜 Q P : Type*} [CommRing 𝕜] [StarRing 𝕜]
    [Fintype Q] [DecidableEq Q] [Fintype P] [DecidableEq P]
    (L : Matrix Q Q 𝕜) (Q_mat : Matrix Q P 𝕜) (R_mat : Matrix P P 𝕜) : Matrix P Q 𝕜 :=
  R_mat⁻¹ * Q_matᴴ * L⁻¹

/-- Definitional characterization of `Papers.arxiv_2202_00340.qrMldLinearPart`. -/
theorem qrMldLinearPart_def {𝕜 Q P : Type*} [CommRing 𝕜] [StarRing 𝕜]
    [Fintype Q] [DecidableEq Q] [Fintype P] [DecidableEq P]
    (L : Matrix Q Q 𝕜) (Q_mat : Matrix Q P 𝕜) (R_mat : Matrix P P 𝕜) :
    qrMldLinearPart L Q_mat R_mat = R_mat⁻¹ * Q_matᴴ * L⁻¹ := rfl

/-- **Proposition 4 (`\label{prop:generalized_lse}` sequel)**: for any Cholesky factor `L`
(`L * Lᴴ = R`, `IsUnit L.det`) and thin QR factorization `L⁻¹ * A = Q_mat * R_mat`
(`Q_matᴴ * Q_mat = 1`, `IsUnit R_mat.det`), the linear part of the QR-MLD detector equals the
generalized LSE limit `(Aᴴ * R⁻¹ * A)⁻¹ * Aᴴ * R⁻¹`. -/
theorem qrMldLinearPart_eq_glse_limit
    {𝕜 Q P : Type*} [CommRing 𝕜] [StarRing 𝕜]
    [Fintype Q] [DecidableEq Q] [Fintype P] [DecidableEq P]
    {A : Matrix Q P 𝕜} {R : Matrix Q Q 𝕜}
    {L : Matrix Q Q 𝕜} {Q_mat : Matrix Q P 𝕜} {R_mat : Matrix P P 𝕜}
    (hLL : L * Lᴴ = R) (hL : IsUnit L.det)
    (hQ : Q_matᴴ * Q_mat = 1) (hRmat : IsUnit R_mat.det)
    (hQR : L⁻¹ * A = Q_mat * R_mat) :
    qrMldLinearPart L Q_mat R_mat = (Aᴴ * R⁻¹ * A)⁻¹ * Aᴴ * R⁻¹ := by
  have hA : A = L * Q_mat * R_mat := by
    calc A = (L * L⁻¹) * A := by rw [Matrix.mul_nonsing_inv L hL, Matrix.one_mul]
      _ = L * (L⁻¹ * A) := Matrix.mul_assoc L L⁻¹ A
      _ = L * (Q_mat * R_mat) := by rw [hQR]
      _ = L * Q_mat * R_mat := (Matrix.mul_assoc L Q_mat R_mat).symm
  have hLdag : IsUnit Lᴴ.det := by
    rw [Matrix.det_conjTranspose]
    exact hL.star
  have hRinv : R⁻¹ = Lᴴ⁻¹ * L⁻¹ := by
    rw [← hLL]
    apply Matrix.inv_eq_right_inv
    calc (L * Lᴴ) * (Lᴴ⁻¹ * L⁻¹)
        = L * (Lᴴ * Lᴴ⁻¹) * L⁻¹ := by simp only [Matrix.mul_assoc]
      _ = L * L⁻¹ := by rw [Matrix.mul_nonsing_inv Lᴴ hLdag, Matrix.mul_one]
      _ = 1 := Matrix.mul_nonsing_inv L hL
  have hAdag : Aᴴ = R_matᴴ * Q_matᴴ * Lᴴ := by
    rw [hA, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hGram : Aᴴ * R⁻¹ * A = R_matᴴ * R_mat := by
    calc Aᴴ * R⁻¹ * A
        = (R_matᴴ * Q_matᴴ * Lᴴ) * (Lᴴ⁻¹ * L⁻¹) * (L * Q_mat * R_mat) := by
          rw [hAdag, hRinv, hA]
      _ = R_matᴴ * Q_matᴴ * (Lᴴ * Lᴴ⁻¹) * (L⁻¹ * L) * Q_mat * R_mat := by
          simp only [Matrix.mul_assoc]
      _ = R_matᴴ * (Q_matᴴ * Q_mat) * R_mat := by
          rw [Matrix.mul_nonsing_inv Lᴴ hLdag, Matrix.nonsing_inv_mul L hL]
          simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = R_matᴴ * R_mat := by rw [hQ, Matrix.mul_one]
  have hRmatdag : IsUnit R_matᴴ.det := by
    rw [Matrix.det_conjTranspose]
    exact hRmat.star
  have hGramInv : (Aᴴ * R⁻¹ * A)⁻¹ = R_mat⁻¹ * R_matᴴ⁻¹ := by
    rw [hGram]
    apply Matrix.inv_eq_right_inv
    calc (R_matᴴ * R_mat) * (R_mat⁻¹ * R_matᴴ⁻¹)
        = R_matᴴ * (R_mat * R_mat⁻¹) * R_matᴴ⁻¹ := by simp only [Matrix.mul_assoc]
      _ = R_matᴴ * R_matᴴ⁻¹ := by rw [Matrix.mul_nonsing_inv R_mat hRmat, Matrix.mul_one]
      _ = 1 := Matrix.mul_nonsing_inv R_matᴴ hRmatdag
  calc qrMldLinearPart L Q_mat R_mat
      = R_mat⁻¹ * Q_matᴴ * L⁻¹ := rfl
    _ = R_mat⁻¹ * (R_matᴴ⁻¹ * R_matᴴ) * Q_matᴴ * (Lᴴ * Lᴴ⁻¹) * L⁻¹ := by
        rw [Matrix.nonsing_inv_mul R_matᴴ hRmatdag, Matrix.mul_nonsing_inv Lᴴ hLdag]
        simp only [Matrix.mul_one]
    _ = (R_mat⁻¹ * R_matᴴ⁻¹) * (R_matᴴ * Q_matᴴ * Lᴴ) * (Lᴴ⁻¹ * L⁻¹) := by
        simp only [Matrix.mul_assoc]
    _ = (Aᴴ * R⁻¹ * A)⁻¹ * Aᴴ * R⁻¹ := by rw [hGramInv, hAdag, hRinv]

end ThinQRAndCholesky

section TriangularSplitAndBackSubst

/-- The diagonal matrix part `R_d` extracted from a square matrix `M`. -/
def diagMatrixPart {n R : Type*} [DecidableEq n] [Zero R] (M : Matrix n n R) :
    Matrix n n R :=
  Matrix.diagonal (Matrix.diag M)

/-- Definitional characterization of `Papers.arxiv_2202_00340.diagMatrixPart`. -/
theorem diagMatrixPart_def {n R : Type*} [DecidableEq n] [Zero R] (M : Matrix n n R) :
    diagMatrixPart M = Matrix.diagonal (Matrix.diag M) := rfl

/-- Diagonal entry of `Papers.arxiv_2202_00340.diagMatrixPart`. -/
@[simp, grind =]
theorem diagMatrixPart_apply_eq {n R : Type*} [DecidableEq n] [Zero R] (M : Matrix n n R) (i : n) :
    diagMatrixPart M i i = M i i :=
  Matrix.diagonal_apply_eq _ i

/-- Off-diagonal entry of `Papers.arxiv_2202_00340.diagMatrixPart`. -/
@[simp, grind =]
theorem diagMatrixPart_apply_ne {n R : Type*} [DecidableEq n] [Zero R] (M : Matrix n n R)
    {i j : n} (hij : i ≠ j) :
    diagMatrixPart M i j = 0 :=
  Matrix.diagonal_apply_ne _ hij

/-- The strictly upper-triangular part `R_u` extracted from a square matrix `M`. -/
noncomputable def strictUpperMatrixPart {n R : Type*} [LT n] [Zero R] (M : Matrix n n R) :
    Matrix n n R := by
  classical
  exact Matrix.of fun i j ↦ if i < j then M i j else 0

/-- Entry of `Papers.arxiv_2202_00340.strictUpperMatrixPart` strictly above the diagonal. -/
@[simp, grind =]
theorem strictUpperMatrixPart_apply_of_lt {n R : Type*} [LT n] [Zero R] (M : Matrix n n R)
    {i j : n} (hij : i < j) :
    strictUpperMatrixPart M i j = M i j := by
  classical
  change (if i < j then M i j else 0) = M i j
  simp [hij]

/-- Entry of `Papers.arxiv_2202_00340.strictUpperMatrixPart` on or below the diagonal. -/
@[simp, grind =]
theorem strictUpperMatrixPart_apply_of_not_lt {n R : Type*} [LT n] [Zero R] (M : Matrix n n R)
    {i j : n} (hij : ¬ i < j) :
    strictUpperMatrixPart M i j = 0 := by
  classical
  change (if i < j then M i j else 0) = 0
  simp [hij]

/-- Any upper-triangular matrix decomposes as the sum `R = R_d + R_u` of its diagonal part and
its strictly upper-triangular part. -/
theorem eq_diagMatrixPart_add_strictUpperMatrixPart {n R : Type*}
    [LinearOrder n] [DecidableEq n] [AddZeroClass R]
    {R_mat : Matrix n n R} (hR : R_mat.IsUpperTriangular) :
    R_mat = diagMatrixPart R_mat + strictUpperMatrixPart R_mat := by
  ext i j
  rw [Matrix.add_apply]
  rcases lt_trichotomy i j with hij | rfl | hij
  · rw [diagMatrixPart_apply_ne R_mat hij.ne, strictUpperMatrixPart_apply_of_lt R_mat hij,
      zero_add]
  · rw [diagMatrixPart_apply_eq R_mat i, strictUpperMatrixPart_apply_of_not_lt R_mat (lt_irrefl i),
      add_zero]
  · rw [hR hij, diagMatrixPart_apply_ne R_mat hij.ne',
      strictUpperMatrixPart_apply_of_not_lt R_mat (not_lt_of_gt hij), add_zero]

/-- If `R_mat` is upper triangular with unit determinant over a field, then its diagonal part
`diagMatrixPart R_mat` also has unit determinant. -/
theorem isUnit_diagMatrixPart_det_of_isUpperTriangular {𝕜 n : Type*}
    [Field 𝕜] [Fintype n] [LinearOrder n] [DecidableEq n]
    {R_mat : Matrix n n 𝕜} (hR : R_mat.IsUpperTriangular) (hdet : IsUnit R_mat.det) :
    IsUnit (diagMatrixPart R_mat).det := by
  rw [diagMatrixPart_def, Matrix.det_diagonal]
  simpa only [Matrix.diag_apply, ← Matrix.det_of_isUpperTriangular hR] using hdet

/-- The product `(diagMatrixPart R_mat)⁻¹ * strictUpperMatrixPart R_mat` vanishes on and below
the diagonal (`¬ i < j`), so it is strictly upper triangular. -/
theorem inv_diagMatrixPart_mul_strictUpperMatrixPart_apply_of_not_lt {𝕜 n : Type*}
    [CommRing 𝕜] [Fintype n] [LinearOrder n] [DecidableEq n]
    (R_mat : Matrix n n 𝕜) {i j : n} (hij : ¬ i < j) :
    ((diagMatrixPart R_mat)⁻¹ * strictUpperMatrixPart R_mat) i j = 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · rw [strictUpperMatrixPart_apply_of_not_lt R_mat hij, mul_zero]
  · intro k _ hki
    rw [diagMatrixPart_def, Matrix.inv_diagonal, Matrix.diagonal_apply_ne _ hki.symm, zero_mul]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Pre-back-substitution QR-MLD identity:
`R_d⁻¹ Qᴴ L⁻¹ (L Q R s + L n'') = s + (R_d⁻¹ R_u) s + R_d⁻¹ (Qᴴ n'')`. -/
theorem qrMld_pre_backSubst_eq
    {𝕜 Q P : Type*} [Field 𝕜] [StarRing 𝕜]
    [Fintype Q] [DecidableEq Q] [Fintype P] [DecidableEq P] [LinearOrder P]
    {L : Matrix Q Q 𝕜} {Q_mat : Matrix Q P 𝕜} {R_mat : Matrix P P 𝕜}
    (hL : IsUnit L.det) (hQ : Q_matᴴ * Q_mat = 1)
    (hRmat : R_mat.IsUpperTriangular) (hRdet : IsUnit R_mat.det)
    (s : P → 𝕜) (n'' : Q → 𝕜) :
    ((diagMatrixPart R_mat)⁻¹ * Q_matᴴ * L⁻¹) *ᵥ
        ((L * Q_mat * R_mat) *ᵥ s + L *ᵥ n'') =
      s + ((diagMatrixPart R_mat)⁻¹ * strictUpperMatrixPart R_mat) *ᵥ s +
        (diagMatrixPart R_mat)⁻¹ *ᵥ (Q_matᴴ *ᵥ n'') := by
  have hDdet : IsUnit (diagMatrixPart R_mat).det :=
    isUnit_diagMatrixPart_det_of_isUpperTriangular hRmat hRdet
  have hsig : (L * Q_mat * R_mat) *ᵥ s + L *ᵥ n'' = L *ᵥ ((Q_mat * R_mat) *ᵥ s + n'') := by
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hcancelL : ((diagMatrixPart R_mat)⁻¹ * Q_matᴴ * L⁻¹) *ᵥ
      ((L * Q_mat * R_mat) *ᵥ s + L *ᵥ n'') =
      ((diagMatrixPart R_mat)⁻¹ * Q_matᴴ) *ᵥ ((Q_mat * R_mat) *ᵥ s + n'') := by
    rw [hsig, Matrix.mulVec_mulVec, Matrix.mul_assoc ((diagMatrixPart R_mat)⁻¹ * Q_matᴴ) L⁻¹ L,
      Matrix.nonsing_inv_mul L hL, Matrix.mul_one]
  have hterm1 : ((diagMatrixPart R_mat)⁻¹ * Q_matᴴ) *ᵥ ((Q_mat * R_mat) *ᵥ s) =
      s + ((diagMatrixPart R_mat)⁻¹ * strictUpperMatrixPart R_mat) *ᵥ s := by
    have h1 : ((diagMatrixPart R_mat)⁻¹ * Q_matᴴ) *ᵥ ((Q_mat * R_mat) *ᵥ s) =
        ((diagMatrixPart R_mat)⁻¹ * R_mat) *ᵥ s := by
      rw [Matrix.mulVec_mulVec]
      congr 1
      calc (diagMatrixPart R_mat)⁻¹ * Q_matᴴ * (Q_mat * R_mat)
          = (diagMatrixPart R_mat)⁻¹ * (Q_matᴴ * Q_mat) * R_mat := by
            simp only [Matrix.mul_assoc]
        _ = (diagMatrixPart R_mat)⁻¹ * R_mat := by rw [hQ, Matrix.mul_one]
    calc ((diagMatrixPart R_mat)⁻¹ * Q_matᴴ) *ᵥ ((Q_mat * R_mat) *ᵥ s)
        = ((diagMatrixPart R_mat)⁻¹ * R_mat) *ᵥ s := h1
      _ = ((diagMatrixPart R_mat)⁻¹ *
            (diagMatrixPart R_mat + strictUpperMatrixPart R_mat)) *ᵥ s := by
          conv_lhs => enter [1, 2]; rw [eq_diagMatrixPart_add_strictUpperMatrixPart hRmat]
      _ = ((diagMatrixPart R_mat)⁻¹ * diagMatrixPart R_mat +
            (diagMatrixPart R_mat)⁻¹ * strictUpperMatrixPart R_mat) *ᵥ s := by
          rw [Matrix.mul_add]
      _ = s + ((diagMatrixPart R_mat)⁻¹ * strictUpperMatrixPart R_mat) *ᵥ s := by
          rw [Matrix.nonsing_inv_mul _ hDdet, Matrix.add_mulVec, Matrix.one_mulVec]
  have hterm2 : ((diagMatrixPart R_mat)⁻¹ * Q_matᴴ) *ᵥ n'' =
      (diagMatrixPart R_mat)⁻¹ *ᵥ (Q_matᴴ *ᵥ n'') :=
    (Matrix.mulVec_mulVec _ _ _).symm
  rw [hcancelL, Matrix.mulVec_add, hterm1, hterm2]

/-- Discretized QR-MLD detector applying symbol-wise slicing `slice : 𝕜 → 𝕜` via downward
back-substitution from index `p - 1` down to `0`. -/
def qrMldDetect {𝕜 : Type*} [Field 𝕜] {p : ℕ}
    (R_mat : Matrix (Fin p) (Fin p) 𝕜) (slice : 𝕜 → 𝕜) (z : Fin p → 𝕜) (i : Fin p) : 𝕜 :=
  slice
    ((z i -
        ∑ j : Fin p, if _ : i < j then R_mat i j * qrMldDetect R_mat slice z j else 0) /
      R_mat i i)
termination_by p - 1 - i.val
decreasing_by
  have _hi : i.val < p := i.isLt
  have _hj : j.val < p := j.isLt
  have _hij : i.val < j.val := by assumption
  omega

/-- Downward recurrence equation satisfied by `qrMldDetect` at each index `i : Fin p`. -/
theorem qrMldDetect_apply {𝕜 : Type*} [Field 𝕜] {p : ℕ}
    (R_mat : Matrix (Fin p) (Fin p) 𝕜) (slice : 𝕜 → 𝕜) (z : Fin p → 𝕜) (i : Fin p) :
    qrMldDetect R_mat slice z i =
      slice ((z i - ∑ j : Fin p, if i < j then R_mat i j * qrMldDetect R_mat slice z j else 0) /
        R_mat i i) := by
  rw [qrMldDetect]
  simp only [dite_eq_ite]

/-- Recursive upper-triangular back-substitution solving `R_mat *ᵥ x = z` by downward induction
from index `p - 1` down to `0`. -/
def backSubst {𝕜 : Type*} [Field 𝕜] {p : ℕ}
    (R_mat : Matrix (Fin p) (Fin p) 𝕜) (z : Fin p → 𝕜) : Fin p → 𝕜 :=
  qrMldDetect R_mat id z

/-- Definitional characterization of `Papers.arxiv_2202_00340.backSubst`. -/
theorem backSubst_def {𝕜 : Type*} [Field 𝕜] {p : ℕ}
    (R_mat : Matrix (Fin p) (Fin p) 𝕜) (z : Fin p → 𝕜) :
    backSubst R_mat z = qrMldDetect R_mat id z := rfl

/-- Downward recurrence equation satisfied by `backSubst` at each index `i : Fin p`. -/
theorem backSubst_apply {𝕜 : Type*} [Field 𝕜] {p : ℕ}
    (R_mat : Matrix (Fin p) (Fin p) 𝕜) (z : Fin p → 𝕜) (i : Fin p) :
    backSubst R_mat z i =
      (z i - ∑ j : Fin p, if i < j then R_mat i j * backSubst R_mat z j else 0) / R_mat i i := by
  rw [backSubst_def, qrMldDetect_apply, id_eq]

/-- With the identity slicer `id`, discretized QR-MLD reduces identically to linear
back-substitution. -/
theorem qrMldDetect_id_eq_backSubst {𝕜 : Type*} [Field 𝕜] {p : ℕ}
    (R_mat : Matrix (Fin p) (Fin p) 𝕜) (z : Fin p → 𝕜) :
    qrMldDetect R_mat id z = backSubst R_mat z := rfl

/-- Symbol-by-symbol exact recovery of discretized QR-MLD when the slicer fixes each coordinate of
`x` and `R_mat` is upper triangular with nonzero diagonal entries. -/
theorem qrMldDetect_mulVec_of_slice_eq {𝕜 : Type*} [Field 𝕜] {p : ℕ}
    {R_mat : Matrix (Fin p) (Fin p) 𝕜} (hR : R_mat.IsUpperTriangular)
    (hdiag : ∀ i, R_mat i i ≠ 0) {slice : 𝕜 → 𝕜} {x : Fin p → 𝕜}
    (hslice : ∀ i, slice (x i) = x i) :
    qrMldDetect R_mat slice (R_mat *ᵥ x) = x := by
  suffices hmain : ∀ k : ℕ, ∀ i : Fin p, p - 1 - i.val ≤ k →
      qrMldDetect R_mat slice (R_mat *ᵥ x) i = x i by
    ext i
    exact hmain (p - 1 - i.val) i le_rfl
  intro k
  induction k with
  | zero =>
    intro i hik
    rw [qrMldDetect_apply]
    have hno : ∀ j : Fin p, ¬ i < j := by
      intro j hij
      have _hi : i.val < p := i.isLt
      have _hj : j.val < p := j.isLt
      have _hij : i.val < j.val := hij
      omega
    have hsum0 : (∑ j : Fin p,
        if i < j then R_mat i j * qrMldDetect R_mat slice (R_mat *ᵥ x) j else 0) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by simp [hno j]
    have hmul : (R_mat *ᵥ x) i = R_mat i i * x i := by
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single i]
      · intro j _ hji
        rcases lt_trichotomy i j with hij | rfl | hij
        · exact absurd hij (hno j)
        · exact absurd rfl hji
        · rw [hR hij, zero_mul]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    rw [hsum0, sub_zero, hmul, mul_div_cancel_left₀ (x i) (hdiag i), hslice i]
  | succ k ih =>
    intro i hik
    rw [qrMldDetect_apply]
    have hsum : (∑ j : Fin p,
        if i < j then R_mat i j * qrMldDetect R_mat slice (R_mat *ᵥ x) j else 0) =
        ∑ j : Fin p, if i < j then R_mat i j * x j else 0 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with hij
      · have _hi : i.val < p := i.isLt
        have _hj : j.val < p := j.isLt
        have _hij : i.val < j.val := hij
        rw [ih j (by omega)]
      · rfl
    have hmul : (R_mat *ᵥ x) i =
        R_mat i i * x i + ∑ j : Fin p, if i < j then R_mat i j * x j else 0 := by
      rw [Matrix.mulVec, dotProduct]
      have hsplit : ∀ j : Fin p, R_mat i j * x j =
          (if j = i then R_mat i i * x i else 0) +
            (if i < j then R_mat i j * x j else 0) := by
        intro j
        rcases lt_trichotomy i j with hij | rfl | hij
        · simp [hij.ne', hij]
        · simp
        · simp [hij.ne, not_lt_of_gt hij, hR hij]
      rw [Finset.sum_congr rfl fun j _ ↦ hsplit j, Finset.sum_add_distrib, Finset.sum_eq_single i]
      · simp only [ite_true]
      · intro j _ hji
        simp only [hji, ite_false]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    rw [hsum, hmul, add_sub_cancel_right, mul_div_cancel_left₀ (x i) (hdiag i), hslice i]

/-- Recursive back-substitution is a left inverse to upper-triangular matrix multiplication when
all diagonal entries are nonzero: `backSubst R_mat (R_mat *ᵥ x) = x`. -/
theorem backSubst_mulVec {𝕜 : Type*} [Field 𝕜] {p : ℕ}
    {R_mat : Matrix (Fin p) (Fin p) 𝕜} (hR : R_mat.IsUpperTriangular)
    (hdiag : ∀ i, R_mat i i ≠ 0) (x : Fin p → 𝕜) :
    backSubst R_mat (R_mat *ᵥ x) = x :=
  qrMldDetect_mulVec_of_slice_eq hR hdiag fun _ ↦ rfl

/-- When `R_mat` is upper triangular with unit determinant over a field, recursive
back-substitution agrees with multiplication by `R_mat⁻¹`. -/
theorem backSubst_eq_inv_mulVec {𝕜 : Type*} [Field 𝕜] {p : ℕ}
    {R_mat : Matrix (Fin p) (Fin p) 𝕜} (hR : R_mat.IsUpperTriangular)
    (hdet : IsUnit R_mat.det) (z : Fin p → 𝕜) :
    backSubst R_mat z = R_mat⁻¹ *ᵥ z := by
  have hdiag : ∀ i, R_mat i i ≠ 0 := by
    have hprod : ∏ i : Fin p, R_mat i i ≠ 0 := by
      rw [← Matrix.det_of_isUpperTriangular hR]
      exact hdet.ne_zero
    exact fun i ↦ Finset.prod_ne_zero_iff.mp hprod i (Finset.mem_univ i)
  have hz : R_mat *ᵥ (R_mat⁻¹ *ᵥ z) = z := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv R_mat hdet, Matrix.one_mulVec]
  calc backSubst R_mat z
      = backSubst R_mat (R_mat *ᵥ (R_mat⁻¹ *ᵥ z)) := by rw [hz]
    _ = R_mat⁻¹ *ᵥ z := backSubst_mulVec hR hdiag (R_mat⁻¹ *ᵥ z)

/-- Recursive back-substitution applied to `Q_matᴴ *ᵥ (L⁻¹ *ᵥ y)` equals the action of the
QR-MLD linear part `(qrMldLinearPart L Q_mat R_mat) *ᵥ y`. -/
theorem backSubst_qrMld_eq_linearPart {𝕜 Q : Type*} [Field 𝕜] [StarRing 𝕜]
    [Fintype Q] [DecidableEq Q] {p : ℕ}
    (L : Matrix Q Q 𝕜) (Q_mat : Matrix Q (Fin p) 𝕜)
    {R_mat : Matrix (Fin p) (Fin p) 𝕜} (hR : R_mat.IsUpperTriangular)
    (hdet : IsUnit R_mat.det) (y : Q → 𝕜) :
    backSubst R_mat (Q_matᴴ *ᵥ (L⁻¹ *ᵥ y)) = (qrMldLinearPart L Q_mat R_mat) *ᵥ y := by
  rw [backSubst_eq_inv_mulVec hR hdet, qrMldLinearPart_def, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- In the noiseless regime `y = A *ᵥ s`, discretized QR-MLD with any slicer fixing `s` agrees
with the QR-MLD linear part applied to `A *ᵥ s`. -/
theorem qrMldDetect_noiseless_eq_linearPart {𝕜 Q : Type*} [Field 𝕜] [StarRing 𝕜]
    [Fintype Q] [DecidableEq Q] {p : ℕ}
    {A : Matrix Q (Fin p) 𝕜} {L : Matrix Q Q 𝕜} {Q_mat : Matrix Q (Fin p) 𝕜}
    {R_mat : Matrix (Fin p) (Fin p) 𝕜}
    (hQ : Q_matᴴ * Q_mat = 1)
    (hRtri : R_mat.IsUpperTriangular) (hRdet : IsUnit R_mat.det)
    (hQR : L⁻¹ * A = Q_mat * R_mat)
    {slice : 𝕜 → 𝕜} {s : Fin p → 𝕜} (hslice : ∀ i, slice (s i) = s i) :
    qrMldDetect R_mat slice (Q_matᴴ *ᵥ (L⁻¹ *ᵥ (A *ᵥ s))) =
      (qrMldLinearPart L Q_mat R_mat) *ᵥ (A *ᵥ s) := by
  have hdiag : ∀ i, R_mat i i ≠ 0 := by
    have hprod : ∏ i : Fin p, R_mat i i ≠ 0 := by
      rw [← Matrix.det_of_isUpperTriangular hRtri]
      exact hRdet.ne_zero
    exact fun i ↦ Finset.prod_ne_zero_iff.mp hprod i (Finset.mem_univ i)
  have hz : Q_matᴴ *ᵥ (L⁻¹ *ᵥ (A *ᵥ s)) = R_mat *ᵥ s := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc Q_matᴴ L⁻¹ A, hQR,
      ← Matrix.mul_assoc, hQ, Matrix.one_mul]
  rw [← backSubst_qrMld_eq_linearPart L Q_mat hRtri hRdet, hz,
    qrMldDetect_mulVec_of_slice_eq hRtri hdiag hslice, backSubst_mulVec hRtri hdiag]

end TriangularSplitAndBackSubst

/-! ### 4. Non-Vacuity Witness on Complex Matrices -/

section Witness

/-- Concrete complex `2 × 1` / `2 × 2` MIMO witness demonstrating joint inhabitation of the
Hermitian splitting hypotheses (`F, G : Matrix (Fin 2) (Fin 2) ℂ` non-diagonal orthogonal rank-one
Hermitian projectors) and the positive-definite generalized LSE / Cholesky + thin QR hypotheses
(`A : Matrix (Fin 2) (Fin 1) ℂ`, `R : Matrix (Fin 2) (Fin 2) ℂ`). -/
theorem exists_complex_hermitianSplitting_and_glse_witness :
    ∃ (F G R : Matrix (Fin 2) (Fin 2) ℂ) (A : Matrix (Fin 2) (Fin 1) ℂ),
      F.IsHermitian ∧ G.IsHermitian ∧
      Disjoint (LinearMap.range F.mulVecLin) (LinearMap.range G.mulVecLin) ∧
      LinearMap.range F.mulVecLin ⊔ LinearMap.range G.mulVecLin = ⊤ ∧
      R.PosDef ∧ Function.Injective A.mulVec := by
  let F : Matrix (Fin 2) (Fin 2) ℂ :=
    (1 / 2 : ℂ) • Matrix.of ![![1, Complex.I], ![-Complex.I, 1]]
  let G : Matrix (Fin 2) (Fin 2) ℂ :=
    (1 / 2 : ℂ) • Matrix.of ![![1, -Complex.I], ![Complex.I, 1]]
  let R : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![2, 3]
  let A : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![1], ![Complex.I]]
  have hFG_add : F + G = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [F, G, Matrix.of_apply] <;> norm_num
  have hFF : F * F = F := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [F, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply] <;>
      ring_nf <;> simp only [Complex.I_sq] <;> norm_num
  have hFG : F * G = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [F, G, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply] <;>
      ring_nf <;> simp only [Complex.I_sq] <;> norm_num
  refine ⟨F, G, R, A, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [F]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [G]
  · rw [disjoint_iff, Submodule.eq_bot_iff]
    rintro y ⟨⟨u, rfl⟩, ⟨v, hv⟩⟩
    have h1 : F *ᵥ (G *ᵥ v) = F *ᵥ (F *ᵥ u) := congrArg (F *ᵥ ·) hv
    rw [Matrix.mulVec_mulVec, hFG, Matrix.zero_mulVec,
      Matrix.mulVec_mulVec, hFF] at h1
    exact h1.symm
  · rw [eq_top_iff]
    intro y _
    refine Submodule.mem_sup.mpr ⟨F *ᵥ y, LinearMap.mem_range_self _ y,
      G *ᵥ y, LinearMap.mem_range_self _ y, ?_⟩
    rw [← Matrix.add_mulVec, hFG_add, Matrix.one_mulVec]
  · refine Matrix.PosDef.diagonal fun i ↦ ?_
    rw [RCLike.pos_iff]
    fin_cases i <;> simp
  · intro x y hxy
    have h0 := congrFun hxy 0
    simp only [A, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply,
      Matrix.cons_val_zero, one_mul] at h0
    ext i
    fin_cases i
    exact h0

end Witness

end Papers.arxiv_2202_00340

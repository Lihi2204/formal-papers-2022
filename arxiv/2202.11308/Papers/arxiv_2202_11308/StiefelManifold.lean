module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jian-Guo Liu, Zibu Liu, "Convergence of
   Oja's online principal component flow", arXiv:2202.11308, https://arxiv.org/abs/2202.11308.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Papers.arxiv_2202_11308.Defs
public import Papers.arxiv_2202_11308.WielandtHoffman
public import TauCeti.Geometry.Manifold.Instances.Stiefel
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Induced

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Basic

/-!
# Riemannian Geometry of the Stiefel Manifold `O(n)`

Formalization of Appendix 6.1 (Lemmas 6.1, 6.2, and 6.3) of Jian-Guo Liu and Zibu Liu,
*Convergence of Oja's online principal component flow* (`arXiv:2202.11308`), bridging
`Matrix.orthogonalGroup (Fin n) ℝ` and `TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) n`.

## Source correspondence

- Bridge: `colFrameToMatrix`, `colFramePiLpToMatrix`, `orthogonalGroupHomeomorphStiefel`.
- Lemma 6.1 (, `\eqref{eq:tangent}`, `\eqref{eq:normal}`):
  `stiefelEuclidean_isManifold`, `stiefelEuclidean_compactSpace`, `isCompact_orthogonalGroup`,
  `finrank_stiefelEuclideanModel`, `stiefelEuclideanMetric`, `stiefelTangentToPiLp`,
  `stiefelTangentToMatrix`, `stiefelTangentSubspace`, `stiefelNormalSubspace`,
  `mem_range_stiefelTangentToMatrix_iff`, `mem_normalSpace_iff`,
  `mem_orthogonal_range_stiefelTangentToPiLp_iff`, `stiefelTangentProj`, `stiefelNormalProj`.
- Lemma 6.2 (`\eqref{eq:grad}`, `\eqref{eq:Brockett}`): `stiefelTangentToMatrix_mgradient`,
  `stiefelTangentProj_gradient_weightedRayleighQuotient`,
  `stiefelTangentToMatrix_mgradient_weightedRayleighQuotient`.
- Lemma 6.3 (, `\eqref{eq:LBO}`): `matrixPartial`, `matrixSecondPartial`,
  `stiefelCoordGrad`, `stiefelCoordDiv`, `stiefelLaplaceBeltrami`,
  `stiefelCoordDiv_eq_sum_orthonormalBasis`, `stiefelCoordDiv_eq_sum_orthonormal`,
  `stiefelLaplaceBeltrami_eq`.

## Formalization Notes

None (the informal display following  drops an overall `1 / 2` factor, while
`\eqref{eq:LBO}` retains the exact `1 / 2` factor).
-/

public section

noncomputable section

open Bundle Function Manifold Matrix Module Set TauCeti
open scoped ContDiff InnerProductSpace Matrix Matrix.Norms.Frobenius Topology

namespace Papers.arxiv_2202_11308

section StiefelBridge

/-- Continuous linear equivalence sending `v : Fin n → EuclideanSpace ℝ (Fin n)` to the `n × n`
matrix whose `j`-th column is `v j`. -/
def colFrameToMatrix (n : ℕ) :
    (Fin n → EuclideanSpace ℝ (Fin n)) ≃L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  let e : (Fin n → EuclideanSpace ℝ (Fin n)) ≃ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    { toFun := fun v ↦ Matrix.of fun i j ↦ (v j).ofLp i
      invFun := fun M j ↦ WithLp.toLp 2 (M.col j)
      left_inv := fun _ ↦ by ext j i; rfl
      right_inv := fun _ ↦ by ext i j; rfl
      map_add' := fun _ _ ↦ by ext i j; simp
      map_smul' := fun _ _ ↦ by ext i j; simp }
  { toLinearEquiv := e
    continuous_toFun := LinearMap.continuous_of_finiteDimensional e.toLinearMap
    continuous_invFun := LinearMap.continuous_of_finiteDimensional e.symm.toLinearMap }

theorem colFrameToMatrix_def (n : ℕ) (v : Fin n → EuclideanSpace ℝ (Fin n)) :
    colFrameToMatrix n v = Matrix.of fun i j ↦ (v j).ofLp i := by rfl

@[simp]
theorem colFrameToMatrix_apply (n : ℕ) (v : Fin n → EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    colFrameToMatrix n v i j = (v j).ofLp i := by rfl

@[simp]
theorem colFrameToMatrix_symm_apply (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :
    (colFrameToMatrix n).symm M j = WithLp.toLp 2 (M.col j) := by rfl

/-- `(colFrameToMatrix n u)ᵀ * colFrameToMatrix n v` computes the Gram matrix `⟪u i, v j⟫_ℝ`. -/
theorem transpose_colFrameToMatrix_mul (n : ℕ) (u v : Fin n → EuclideanSpace ℝ (Fin n))
    (i j : Fin n) : ((colFrameToMatrix n u)ᵀ * colFrameToMatrix n v) i j = ⟪u i, v j⟫_ℝ := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, colFrameToMatrix_apply]
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]; simp [dotProduct]

/-- `colFrameToMatrix n` identifies the Frobenius inner product with columnwise inner products. -/
theorem frobenius_inner_colFrameToMatrix (n : ℕ) (u v : Fin n → EuclideanSpace ℝ (Fin n)) :
    ⟪colFrameToMatrix n u, colFrameToMatrix n v⟫_ℝ = ∑ j : Fin n, ⟪u j, v j⟫_ℝ := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]; simp [dotProduct]

/-- Linear isometry equivalence between `PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin n))`
and `Matrix (Fin n) (Fin n) ℝ` equipped with the Frobenius inner product. -/
def colFramePiLpToMatrix (n : ℕ) :
    PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin n)) ≃ₗᵢ[ℝ] Matrix (Fin n) (Fin n) ℝ where
  toLinearEquiv :=
    (WithLp.linearEquiv 2 ℝ (Fin n → EuclideanSpace ℝ (Fin n))).trans
      (colFrameToMatrix n).toLinearEquiv
  norm_map' u := by
    rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner]
    congr 1; change ⟪colFrameToMatrix n u.ofLp, colFrameToMatrix n u.ofLp⟫_ℝ = ⟪u, u⟫_ℝ
    rw [frobenius_inner_colFrameToMatrix, PiLp.inner_apply]

@[simp]
theorem colFramePiLpToMatrix_apply (n : ℕ)
    (u : PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin n))) :
    colFramePiLpToMatrix n u = colFrameToMatrix n u.ofLp := by rfl

@[simp]
theorem colFramePiLpToMatrix_symm_apply (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) :
    (colFramePiLpToMatrix n).symm M = WithLp.toLp 2 ((colFrameToMatrix n).symm M) := by rfl

/-- `colFramePiLpToMatrix n` preserves the inner product into the Frobenius inner product. -/
theorem frobenius_inner_colFramePiLpToMatrix (n : ℕ)
    (u v : PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin n))) :
    ⟪colFramePiLpToMatrix n u, colFramePiLpToMatrix n v⟫_ℝ = ⟪u, v⟫_ℝ := by
  rw [colFramePiLpToMatrix_apply, colFramePiLpToMatrix_apply, frobenius_inner_colFrameToMatrix,
    PiLp.inner_apply]

/-- `colFrameToMatrix n v ∈ O(n)` iff `v ∈ TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) n`. -/
theorem mem_orthogonalGroup_colFrameToMatrix_iff {n : ℕ}
    (v : Fin n → EuclideanSpace ℝ (Fin n)) :
    colFrameToMatrix n v ∈ Matrix.orthogonalGroup (Fin n) ℝ ↔
      v ∈ TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) n := by
  rw [Matrix.mem_orthogonalGroup_iff', TauCeti.mem_stiefel_iff, orthonormal_iff_ite]
  refine ⟨fun h i j ↦ ?_, fun h ↦ ?_⟩
  · simpa [transpose_colFrameToMatrix_mul, Matrix.one_apply] using congr_fun (congr_fun h i) j
  · ext i j; simpa [transpose_colFrameToMatrix_mul, Matrix.one_apply] using h i j

/-- `(colFrameToMatrix n).symm Q ∈ TauCeti.stiefel` iff `Q ∈ O(n)`. -/
theorem mem_stiefel_colFrameToMatrix_symm_iff {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    (colFrameToMatrix n).symm Q ∈ TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) n ↔
      Q ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  simpa only [(colFrameToMatrix n).apply_symm_apply] using
    (mem_orthogonalGroup_colFrameToMatrix_iff ((colFrameToMatrix n).symm Q)).symm

/-- Canonical homeomorphism `Matrix.orthogonalGroup (Fin n) ℝ ≃ₜ TauCeti.stiefel`. -/
def orthogonalGroupHomeomorphStiefel (n : ℕ) :
    Matrix.orthogonalGroup (Fin n) ℝ ≃ₜ TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) n where
  toFun Q := ⟨(colFrameToMatrix n).symm Q.1, (mem_stiefel_colFrameToMatrix_symm_iff Q.1).mpr Q.2⟩
  invFun v := ⟨colFrameToMatrix n v.1, (mem_orthogonalGroup_colFrameToMatrix_iff v.1).mpr v.2⟩
  left_inv Q := Subtype.ext ((colFrameToMatrix n).apply_symm_apply Q.1)
  right_inv v := Subtype.ext ((colFrameToMatrix n).symm_apply_apply v.1)
  continuous_toFun :=
    ((colFrameToMatrix n).symm.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((colFrameToMatrix n).continuous.comp continuous_subtype_val).subtype_mk _

@[simp]
theorem orthogonalGroupHomeomorphStiefel_coe_apply (n : ℕ)
    (Q : Matrix.orthogonalGroup (Fin n) ℝ) :
    ((orthogonalGroupHomeomorphStiefel n Q : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) n) :
      Fin n → EuclideanSpace ℝ (Fin n)) = (colFrameToMatrix n).symm Q.1 := by rfl

@[simp]
theorem orthogonalGroupHomeomorphStiefel_symm_coe_apply (n : ℕ)
    (v : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) n) :
    (((orthogonalGroupHomeomorphStiefel n).symm v : Matrix.orthogonalGroup (Fin n) ℝ) :
      Matrix (Fin n) (Fin n) ℝ) = colFrameToMatrix n v.1 := by rfl

end StiefelBridge

section Lemma61

/-- Model space with corners for `TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) n`. -/
abbrev stiefelModel (n : ℕ) :=
  𝓘(ℝ, Fin (n * Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - (n + 1).choose 2) → ℝ)

/-- `TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) n` is a `C^r` manifold for every `r : ℕ∞ω`. -/
theorem stiefelEuclidean_isManifold (n : ℕ) (r : ℕ∞ω) :
    IsManifold (stiefelModel n) r (TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) n) :=
  TauCeti.stiefel.instIsManifold (EuclideanSpace ℝ (Fin n)) n r

/-- `TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) n` is a compact topological space. -/
theorem stiefelEuclidean_compactSpace (n : ℕ) :
    CompactSpace (TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) n) :=
  TauCeti.stiefel.instCompactSpace (EuclideanSpace ℝ (Fin n)) n

/-- `Matrix.orthogonalGroup (Fin n) ℝ` is compact in `Matrix (Fin n) (Fin n) ℝ` (Lemma 6.1). -/
theorem isCompact_orthogonalGroup (n : ℕ) :
    IsCompact (Matrix.orthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ)) := by
  have himg : (Matrix.orthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ)) =
      colFrameToMatrix n '' TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) n := by
    ext Q; simp only [SetLike.mem_coe, Set.mem_image]
    exact ⟨fun hQ ↦ ⟨_, (mem_stiefel_colFrameToMatrix_symm_iff Q).mpr hQ,
      (colFrameToMatrix n).apply_symm_apply Q⟩,
      fun ⟨v, hv, h⟩ ↦ h ▸ (mem_orthogonalGroup_colFrameToMatrix_iff v).mpr hv⟩
  rw [himg]
  exact (TauCeti.isCompact_stiefel (EuclideanSpace ℝ (Fin n)) n).image
    (colFrameToMatrix n).continuous

/-- Dimension of the Stiefel manifold `O(n)` equals `n * (n - 1) / 2` (Lemma 6.1). -/
theorem finrank_stiefelEuclideanModel (n : ℕ) :
    Module.finrank ℝ
        (Fin (n * Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - (n + 1).choose 2) → ℝ) =
      n * (n - 1) / 2 := by
  rw [Module.finrank_fin_fun, finrank_euclideanSpace_fin, Nat.choose_two_right,
    Nat.add_sub_cancel]
  rcases n with _ | m
  · simp
  · rcases (mul_comm m (m + 1) ▸ Nat.even_mul_succ_self m) with ⟨k, hk⟩
    have hdiv : (m + 1 + 1) * (m + 1) / 2 = k + (m + 1) := by
      rw [show (m + 1 + 1) * (m + 1) = 2 * k + 2 * (m + 1) by linarith]; omega
    rw [hdiv, show (m + 1) * (m + 1) = 2 * k + (m + 1) by linarith, Nat.add_sub_cancel, hk]
    omega

private def toPiLpCLM (n : ℕ) :
    (Fin n → EuclideanSpace ℝ (Fin n)) →L[ℝ]
      PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin n)) :=
  (WithLp.linearEquiv 2 ℝ (Fin n → EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearEquiv

private theorem contMDiff_stiefelToPiLp (n : ℕ) {r : ℕ∞ω} :
    ContMDiff (stiefelModel n) 𝓘(ℝ, PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin n))) r
      (toPiLpCLM n ∘ (Subtype.val :
        TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) n → Fin n → EuclideanSpace ℝ (Fin n))) :=
  (toPiLpCLM n).contDiff.contMDiff.comp
    (TauCeti.contMDiff_coe_stiefel (EuclideanSpace ℝ (Fin n)) n)

private theorem mvfderiv_stiefelToPiLp_apply (n : ℕ)
    (v : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) n) (t : TangentSpace (stiefelModel n) v) :
    mvfderiv (stiefelModel n) (toPiLpCLM n ∘ Subtype.val) v t =
      toPiLpCLM n (mvfderiv (stiefelModel n) Subtype.val v t) :=
  ContinuousLinearMap.mvfderiv_comp_apply (toPiLpCLM n)
    ((TauCeti.contMDiff_coe_stiefel (EuclideanSpace ℝ (Fin n)) n (r := 1)).mdifferentiableAt
      one_ne_zero) t

private theorem injective_mvfderiv_stiefelToPiLp (n : ℕ)
    (v : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) n) :
    Injective (mvfderiv (stiefelModel n) (toPiLpCLM n ∘ Subtype.val) v) := by
  intro t₁ t₂ h; simp only [mvfderiv_stiefelToPiLp_apply] at h
  exact (TauCeti.injective_mvfderiv_iff.mpr (TauCeti.injective_mfderiv_coe_stiefel v))
    ((WithLp.linearEquiv 2 ℝ (Fin n → EuclideanSpace ℝ (Fin n))).symm.injective h)

/-- Euclidean (Frobenius) Riemannian metric `g_e` on `TauCeti.stiefel`, induced by the
`PiLp 2` embedding isometric to `Matrix (Fin n) (Fin n) ℝ`. -/
def stiefelEuclideanMetric (n : ℕ) :
    Bundle.ContMDiffRiemannianMetric (stiefelModel n) ∞
      (Fin (n * Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - (n + 1).choose 2) → ℝ)
      (fun v : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) n ↦ TangentSpace (stiefelModel n) v) :=
  TauCeti.inducedRiemannianMetric
    (toPiLpCLM n ∘ Subtype.val) (contMDiff_stiefelToPiLp n) (injective_mvfderiv_stiefelToPiLp n)

@[simp]
theorem stiefelEuclideanMetric_inner (n : ℕ)
    (v : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) n)
    (t₁ t₂ : TangentSpace (stiefelModel n) v) :
    (stiefelEuclideanMetric n).inner v t₁ t₂ =
      ⟪colFrameToMatrix n (mvfderiv (stiefelModel n) Subtype.val v t₁),
        colFrameToMatrix n (mvfderiv (stiefelModel n) Subtype.val v t₂)⟫_ℝ := by
  rw [stiefelEuclideanMetric, TauCeti.inducedRiemannianMetric_inner,
    mvfderiv_stiefelToPiLp_apply, mvfderiv_stiefelToPiLp_apply,
    frobenius_inner_colFrameToMatrix, PiLp.inner_apply]; rfl

/-- Isometric linear embedding of `TangentSpace (stiefelModel n) v` into `PiLp 2`. -/
def stiefelTangentToPiLp (n : ℕ) (v : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) n) :
    let _ : RiemannianBundle (fun w : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) n ↦
        TangentSpace (stiefelModel n) w) := ⟨(stiefelEuclideanMetric n).toRiemannianMetric⟩
    TangentSpace (stiefelModel n) v →ₗᵢ[ℝ] PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin n)) :=
  let _ : RiemannianBundle (fun w : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) n ↦
      TangentSpace (stiefelModel n) w) := ⟨(stiefelEuclideanMetric n).toRiemannianMetric⟩
  { toLinearMap :=
      (toPiLpCLM n).toLinearMap.comp (mvfderiv (stiefelModel n) Subtype.val v).toLinearMap
    norm_map' := fun t ↦ by
      rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner]; congr 1
      change ⟪toPiLpCLM n _, toPiLpCLM n _⟫_ℝ = (stiefelEuclideanMetric n).inner v t t
      rw [stiefelEuclideanMetric_inner, frobenius_inner_colFrameToMatrix, PiLp.inner_apply]; rfl }

@[simp]
theorem stiefelTangentToPiLp_apply (n : ℕ)
    (v : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) n) (t : TangentSpace (stiefelModel n) v) :
    stiefelTangentToPiLp n v t = WithLp.toLp 2 (mvfderiv (stiefelModel n) Subtype.val v t) := by
  rfl

/-- Isometric linear embedding of `TangentSpace (stiefelModel n) v` into
`Matrix (Fin n) (Fin n) ℝ` equipped with the Frobenius norm and inner product. -/
def stiefelTangentToMatrix (n : ℕ) (v : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) n) :
    let _ : RiemannianBundle (fun w : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) n ↦
        TangentSpace (stiefelModel n) w) := ⟨(stiefelEuclideanMetric n).toRiemannianMetric⟩
    TangentSpace (stiefelModel n) v →ₗᵢ[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  let _ : RiemannianBundle (fun w : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) n ↦
      TangentSpace (stiefelModel n) w) := ⟨(stiefelEuclideanMetric n).toRiemannianMetric⟩
  (colFramePiLpToMatrix n).toLinearIsometry.comp (stiefelTangentToPiLp n v)

@[simp]
theorem stiefelTangentToMatrix_apply (n : ℕ)
    (v : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) n) (t : TangentSpace (stiefelModel n) v) :
    stiefelTangentToMatrix n v t =
      colFrameToMatrix n (mvfderiv (stiefelModel n) Subtype.val v t) := by rfl

/-- Inner product preservation for `stiefelTangentToMatrix n v`. -/
theorem frobenius_inner_stiefelTangentToMatrix (n : ℕ)
    (v : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) n)
    (t₁ t₂ : TangentSpace (stiefelModel n) v) :
    let _ : RiemannianBundle (fun w : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) n ↦
        TangentSpace (stiefelModel n) w) := ⟨(stiefelEuclideanMetric n).toRiemannianMetric⟩
    ⟪stiefelTangentToMatrix n v t₁, stiefelTangentToMatrix n v t₂⟫_ℝ = ⟪t₁, t₂⟫_ℝ := by
  let _ : RiemannianBundle _ := ⟨(stiefelEuclideanMetric n).toRiemannianMetric⟩
  rw [stiefelTangentToMatrix_apply, stiefelTangentToMatrix_apply, ← stiefelEuclideanMetric_inner]
  exact ((stiefelEuclideanMetric n).inner_riemannianBundle v t₁ t₂).symm

/-- Tangent subspace `{M : Matrix (Fin n) (Fin n) ℝ | Qᵀ * M + Mᵀ * Q = 0}` at `Q`. -/
def stiefelTangentSubspace {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) where
  carrier := {M | Qᵀ * M + Mᵀ * Q = 0}
  add_mem' {A B} hA hB := by
    simp only [Set.mem_ofPred_eq, Matrix.mul_add, Matrix.transpose_add, Matrix.add_mul] at hA hB ⊢
    rw [add_add_add_comm, hA, hB, add_zero]
  zero_mem' := by simp
  smul_mem' c A hA := by
    simp only [Set.mem_ofPred_eq, Matrix.mul_smul, Matrix.transpose_smul, Matrix.smul_mul] at hA ⊢
    rw [← smul_add, hA, smul_zero]

theorem stiefelTangentSubspace_def {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    (stiefelTangentSubspace Q : Set (Matrix (Fin n) (Fin n) ℝ)) =
      {M | Qᵀ * M + Mᵀ * Q = 0} := by rfl

@[simp]
theorem mem_stiefelTangentSubspace_iff {n : ℕ} (Q M : Matrix (Fin n) (Fin n) ℝ) :
    M ∈ stiefelTangentSubspace Q ↔ Qᵀ * M + Mᵀ * Q = 0 := by rfl

/-- Tangent subspace of `Q` transported to `PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin n))`. -/
def stiefelTangentPiLpSubspace {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    Submodule ℝ (PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin n))) :=
  (stiefelTangentSubspace Q).comap (colFramePiLpToMatrix n).toLinearMap

@[simp]
theorem mem_stiefelTangentPiLpSubspace_iff {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (w : PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin n))) :
    w ∈ stiefelTangentPiLpSubspace Q ↔ colFramePiLpToMatrix n w ∈ stiefelTangentSubspace Q := by
  rfl

/-- Equation `\eqref{eq:tangent}`: for `Q ∈ O(n)`, `Qᵀ * M + Mᵀ * Q = 0` iff
`M = Q * Ω` for some skew-symmetric matrix `Ω` (`Ω + Ωᵀ = 0`). -/
theorem mem_stiefelTangentSubspace_iff_exists_skew {n : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) :
    M ∈ stiefelTangentSubspace Q ↔
      ∃ Ω : Matrix (Fin n) (Fin n) ℝ, Ω + Ωᵀ = 0 ∧ M = Q * Ω := by
  rw [mem_stiefelTangentSubspace_iff]
  refine ⟨fun hM ↦ ⟨Qᵀ * M, ?_, ?_⟩, fun ⟨Ω, hΩ, h⟩ ↦ ?_⟩
  · simpa only [Matrix.transpose_mul, Matrix.transpose_transpose] using hM
  · rw [← Matrix.mul_assoc, (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hQ, Matrix.one_mul]
  · rw [h, Matrix.transpose_mul, ← Matrix.mul_assoc Qᵀ Q, Matrix.mul_assoc Ωᵀ Qᵀ Q,
      (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hQ, Matrix.one_mul, Matrix.mul_one, hΩ]

private theorem range_mvfderiv_coe_stiefel (n : ℕ)
    (v : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) n) :
    LinearMap.range (mvfderiv (stiefelModel n) Subtype.val v).toLinearMap =
      (TauCeti.gramSym2Deriv (EuclideanSpace ℝ (Fin n)) n v.1).ker := by
  have h := TauCeti.range_mfderiv_coe_stiefel v
  ext a; simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, LinearMap.mem_ker]
  refine ⟨fun ⟨t, ht⟩ ↦ ?_, fun ha ↦ ?_⟩
  · rw [← ht, mvfderiv_apply_eq_mfderiv_apply]
    exact TauCeti.gramSym2Deriv_mfderiv_coe_stiefel v t
  · have ha' : a ∈ (TauCeti.gramSym2Deriv (EuclideanSpace ℝ (Fin n)) n v.1).ker := ha
    rw [← h] at ha'; rcases ha' with ⟨t, rfl⟩
    exact ⟨t, mvfderiv_apply_eq_mfderiv_apply _ _ _⟩

/-- Under `stiefelTangentToMatrix n v`, the tangent space at `v` maps onto
`stiefelTangentSubspace (colFrameToMatrix n v.1)`. -/
theorem range_stiefelTangentToMatrix (n : ℕ)
    (v : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) n) :
    let _ : RiemannianBundle (fun w : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) n ↦
        TangentSpace (stiefelModel n) w) := ⟨(stiefelEuclideanMetric n).toRiemannianMetric⟩
    LinearMap.range (stiefelTangentToMatrix n v).toLinearMap =
      stiefelTangentSubspace (colFrameToMatrix n v.1) := by
  let _ : RiemannianBundle _ := ⟨(stiefelEuclideanMetric n).toRiemannianMetric⟩
  ext M; simp only [LinearMap.mem_range, LinearIsometry.coe_toLinearMap,
    stiefelTangentToMatrix_apply, mem_stiefelTangentSubspace_iff]
  have himg : (∃ t, colFrameToMatrix n (mvfderiv (stiefelModel n) Subtype.val v t) = M) ↔
      (colFrameToMatrix n).symm M ∈
        LinearMap.range (mvfderiv (stiefelModel n) Subtype.val v).toLinearMap := by
    refine ⟨fun ⟨t, h⟩ ↦ ⟨t, h ▸ (colFrameToMatrix n).symm_apply_apply _⟩, fun ⟨t, ht⟩ ↦ ⟨t, ?_⟩⟩
    exact (congrArg (colFrameToMatrix n) ht).trans ((colFrameToMatrix n).apply_symm_apply M)
  rw [himg, range_mvfderiv_coe_stiefel, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  have hgram (i j : Fin n) :
      TauCeti.gramSym2Deriv (EuclideanSpace ℝ (Fin n)) n v.1 ((colFrameToMatrix n).symm M)
          s(i, j) =
        ((colFrameToMatrix n v.1)ᵀ * M) i j + (Mᵀ * colFrameToMatrix n v.1) i j := by
    rw [TauCeti.gramSym2Deriv_apply_mk, ← transpose_colFrameToMatrix_mul,
      ← transpose_colFrameToMatrix_mul, (colFrameToMatrix n).apply_symm_apply]
  refine ⟨fun hker ↦ ?_, fun hM ↦ ?_⟩
  · ext i j
    simpa only [Matrix.add_apply, Matrix.zero_apply, Pi.zero_apply, hgram] using
      congr_fun hker s(i, j)
  · ext s; induction s using Sym2.ind with | _ i j => ?_
    simpa only [Matrix.add_apply, Matrix.zero_apply, Pi.zero_apply, hgram] using
      congr_fun (congr_fun hM i) j

/-- Under `stiefelTangentToPiLp n v`, the tangent space at `v` maps onto
`stiefelTangentPiLpSubspace (colFrameToMatrix n v.1)`. -/
theorem range_stiefelTangentToPiLp (n : ℕ)
    (v : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) n) :
    let _ : RiemannianBundle (fun w : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) n ↦
        TangentSpace (stiefelModel n) w) := ⟨(stiefelEuclideanMetric n).toRiemannianMetric⟩
    LinearMap.range (stiefelTangentToPiLp n v).toLinearMap =
      stiefelTangentPiLpSubspace (colFrameToMatrix n v.1) := by
  let _ : RiemannianBundle _ := ⟨(stiefelEuclideanMetric n).toRiemannianMetric⟩
  ext w; rw [mem_stiefelTangentPiLpSubspace_iff, ← range_stiefelTangentToMatrix n v]
  simp only [LinearMap.mem_range, LinearIsometry.coe_toLinearMap, stiefelTangentToPiLp_apply,
    stiefelTangentToMatrix_apply, colFramePiLpToMatrix_apply]
  refine ⟨fun ⟨t, h⟩ ↦ ⟨t, h ▸ rfl⟩, fun ⟨t, ht⟩ ↦ ⟨t, ?_⟩⟩
  have hinj := (colFrameToMatrix n).injective ht
  ext j i; exact congr_arg (fun f : Fin n → EuclideanSpace ℝ (Fin n) ↦ (f j).ofLp i) hinj

/-- Equation `\eqref{eq:tangent}` for `TauCeti.stiefel`. -/
theorem mem_range_stiefelTangentToMatrix_iff {n : ℕ}
    (v : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) n) (M : Matrix (Fin n) (Fin n) ℝ) :
    let _ : RiemannianBundle (fun w : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) n ↦
        TangentSpace (stiefelModel n) w) := ⟨(stiefelEuclideanMetric n).toRiemannianMetric⟩
    M ∈ LinearMap.range (stiefelTangentToMatrix n v).toLinearMap ↔
      ∃ Ω : Matrix (Fin n) (Fin n) ℝ, Ω + Ωᵀ = 0 ∧ M = colFrameToMatrix n v.1 * Ω := by
  let _ : RiemannianBundle _ := ⟨(stiefelEuclideanMetric n).toRiemannianMetric⟩
  rw [range_stiefelTangentToMatrix]
  exact mem_stiefelTangentSubspace_iff_exists_skew
    ((mem_orthogonalGroup_colFrameToMatrix_iff v.1).mpr v.2) M

/-- Ambient orthogonal projection onto `T_Q O(n)`: `\frac{1}{2}(M - Q Mᵀ Q)`. -/
def stiefelTangentProj {n : ℕ} (Q M : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 / 2 : ℝ) • (M - Q * Mᵀ * Q)

theorem stiefelTangentProj_def {n : ℕ} (Q M : Matrix (Fin n) (Fin n) ℝ) :
    stiefelTangentProj Q M = (1 / 2 : ℝ) • (M - Q * Mᵀ * Q) := by rfl

/-- Ambient orthogonal projection onto `T_Q O(n)^⊥`: `\frac{1}{2}(M + Q Mᵀ Q)`. -/
def stiefelNormalProj {n : ℕ} (Q M : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 / 2 : ℝ) • (M + Q * Mᵀ * Q)

theorem stiefelNormalProj_def {n : ℕ} (Q M : Matrix (Fin n) (Fin n) ℝ) :
    stiefelNormalProj Q M = (1 / 2 : ℝ) • (M + Q * Mᵀ * Q) := by rfl

/-- Decomposition `M = \mathcal{P}_{T_Q O(n)}(M) + \mathcal{P}_{T_Q O(n)^⊥}(M)`. -/
theorem stiefelTangentProj_add_stiefelNormalProj {n : ℕ} (Q M : Matrix (Fin n) (Fin n) ℝ) :
    stiefelTangentProj Q M + stiefelNormalProj Q M = M := by
  ext i j
  simp only [stiefelTangentProj_def, stiefelNormalProj_def, Matrix.add_apply, Matrix.smul_apply,
    Matrix.sub_apply, smul_eq_mul]; ring

/-- For `Q ∈ O(n)`, `stiefelTangentProj Q M` belongs to `stiefelTangentSubspace Q`. -/
theorem stiefelTangentProj_mem_stiefelTangentSubspace {n : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) :
    stiefelTangentProj Q M ∈ stiefelTangentSubspace Q := by
  rw [mem_stiefelTangentSubspace_iff_exists_skew hQ]
  refine ⟨(1 / 2 : ℝ) • (Qᵀ * M - Mᵀ * Q), ?_, ?_⟩
  · simp only [Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_mul,
      Matrix.transpose_transpose, ← smul_add, sub_add_sub_cancel', sub_self, smul_zero]
  · rw [stiefelTangentProj_def, Matrix.mul_smul, Matrix.mul_sub]
    simp only [← Matrix.mul_assoc, (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hQ,
      Matrix.one_mul]

private theorem inner_skew_symm_eq_zero {n : ℕ} {Ω₁ Ω₂ : Matrix (Fin n) (Fin n) ℝ}
    (h₁ : Ω₁ + Ω₁ᵀ = 0) (h₂ : Ω₂ᵀ = Ω₂) : ⟪Ω₁, Ω₂⟫_ℝ = 0 := by
  have hΩ₁ : Ω₁ᵀ = -Ω₁ := eq_neg_of_add_eq_zero_right h₁
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial]
  have h1 : (Ω₁ᵀ * Ω₂).trace = -(Ω₁ * Ω₂).trace := by rw [hΩ₁, Matrix.neg_mul, Matrix.trace_neg]
  have h2 : (Ω₁ᵀ * Ω₂).trace = (Ω₁ * Ω₂).trace := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose, h₂]
    exact Matrix.trace_mul_comm Ω₂ Ω₁
  linarith

private theorem inner_mul_symm_eq_zero {n : ℕ}
    {Q Ω : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hΩ : Ωᵀ = Ω) {T : Matrix (Fin n) (Fin n) ℝ} (hT : T ∈ stiefelTangentSubspace Q) :
    ⟪T, Q * Ω⟫_ℝ = 0 := by
  rcases (mem_stiefelTangentSubspace_iff_exists_skew hQ T).mp hT with ⟨S, hS, rfl⟩
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, Matrix.mul_assoc Sᵀ Qᵀ,
    ← Matrix.mul_assoc Qᵀ Q, (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hQ, Matrix.one_mul,
    ← Matrix.conjTranspose_eq_transpose_of_trivial (A := S),
    ← Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
  exact inner_skew_symm_eq_zero hS hΩ

private theorem stiefelNormalProj_eq_mul_symm {n : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) :
    stiefelNormalProj Q M = Q * ((1 / 2 : ℝ) • (Qᵀ * M + Mᵀ * Q)) := by
  rw [stiefelNormalProj_def, Matrix.mul_smul, Matrix.mul_add]
  simp only [← Matrix.mul_assoc, (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hQ, Matrix.one_mul]

private theorem isSymm_half_symmPart {n : ℕ} (Q M : Matrix (Fin n) (Fin n) ℝ) :
    ((1 / 2 : ℝ) • (Qᵀ * M + Mᵀ * Q))ᵀ = (1 / 2 : ℝ) • (Qᵀ * M + Mᵀ * Q) := by
  simp only [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_mul,
    Matrix.transpose_transpose, add_comm]

/-- Normal subspace `{M : Matrix (Fin n) (Fin n) ℝ | Qᵀ * M = Mᵀ * Q}` at `Q`. -/
def stiefelNormalSubspace {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) where
  carrier := {M | Qᵀ * M = Mᵀ * Q}
  add_mem' {A B} hA hB := by
    simp only [Set.mem_ofPred_eq, Matrix.mul_add, Matrix.transpose_add, Matrix.add_mul] at hA hB ⊢
    rw [hA, hB]
  zero_mem' := by simp
  smul_mem' c A hA := by
    simp only [Set.mem_ofPred_eq, Matrix.mul_smul, Matrix.transpose_smul, Matrix.smul_mul] at hA ⊢
    rw [hA]

@[simp]
theorem mem_stiefelNormalSubspace_iff {n : ℕ} (Q M : Matrix (Fin n) (Fin n) ℝ) :
    M ∈ stiefelNormalSubspace Q ↔ Qᵀ * M = Mᵀ * Q := by rfl

/-- Equation `\eqref{eq:normal}`: for `Q ∈ O(n)`, `M` is orthogonal to
`stiefelTangentSubspace Q` iff `M = Q * Ω` for some symmetric `Ω`. -/
theorem forall_inner_stiefelTangentSubspace_eq_zero_iff {n : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) :
    (∀ T ∈ stiefelTangentSubspace Q, ⟪M, T⟫_ℝ = 0) ↔
      ∃ Ω : Matrix (Fin n) (Fin n) ℝ, Ωᵀ = Ω ∧ M = Q * Ω := by
  refine ⟨fun hM ↦ ?_, fun ⟨Ω, hΩ, h⟩ T hT ↦ h ▸
    (real_inner_comm (Q * Ω) T ▸ inner_mul_symm_eq_zero hQ hΩ hT)⟩
  have htan := stiefelTangentProj_mem_stiefelTangentSubspace hQ M
  have hsym := isSymm_half_symmPart Q M
  have hnorm_eq := stiefelNormalProj_eq_mul_symm hQ M
  have hsplit := stiefelTangentProj_add_stiefelNormalProj Q M
  have hself : ⟪stiefelTangentProj Q M, stiefelTangentProj Q M⟫_ℝ = 0 := by
    have h1 : ⟪stiefelTangentProj Q M, M⟫_ℝ = 0 := real_inner_comm _ M ▸ hM _ htan
    have h2 : ⟪stiefelTangentProj Q M, stiefelNormalProj Q M⟫_ℝ = 0 :=
      hnorm_eq ▸ inner_mul_symm_eq_zero hQ hsym htan
    have h1' : ⟪stiefelTangentProj Q M, stiefelTangentProj Q M⟫_ℝ +
        ⟪stiefelTangentProj Q M, stiefelNormalProj Q M⟫_ℝ = 0 := by
      rw [← inner_add_right, hsplit]; exact h1
    linarith
  rw [inner_self_eq_zero.mp hself, zero_add] at hsplit
  exact ⟨(1 / 2 : ℝ) • (Qᵀ * M + Mᵀ * Q), hsym, hsplit.symm.trans hnorm_eq⟩

/-- Equation `\eqref{eq:normal}` for `TauCeti.stiefel`. -/
theorem mem_normalSpace_iff {n : ℕ} (v : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) n)
    (M : Matrix (Fin n) (Fin n) ℝ) :
    let _ : RiemannianBundle (fun w : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) n ↦
        TangentSpace (stiefelModel n) w) := ⟨(stiefelEuclideanMetric n).toRiemannianMetric⟩
    (∀ T ∈ LinearMap.range (stiefelTangentToMatrix n v).toLinearMap, ⟪M, T⟫_ℝ = 0) ↔
      ∃ Ω : Matrix (Fin n) (Fin n) ℝ, Ωᵀ = Ω ∧ M = colFrameToMatrix n v.1 * Ω := by
  let _ : RiemannianBundle _ := ⟨(stiefelEuclideanMetric n).toRiemannianMetric⟩
  rw [range_stiefelTangentToMatrix]
  exact forall_inner_stiefelTangentSubspace_eq_zero_iff
    ((mem_orthogonalGroup_colFrameToMatrix_iff v.1).mpr v.2) M

/-- Submodule orthogonal complement (`ᗮ`) version of `\eqref{eq:normal}` in `PiLp 2`. -/
theorem mem_orthogonal_range_stiefelTangentToPiLp_iff {n : ℕ}
    (v : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) n)
    (w : PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin n))) :
    let _ : RiemannianBundle (fun u : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) n ↦
        TangentSpace (stiefelModel n) u) := ⟨(stiefelEuclideanMetric n).toRiemannianMetric⟩
    w ∈ (LinearMap.range (stiefelTangentToPiLp n v).toLinearMap)ᗮ ↔
      ∃ Ω : Matrix (Fin n) (Fin n) ℝ, Ωᵀ = Ω ∧
        colFramePiLpToMatrix n w = colFrameToMatrix n v.1 * Ω := by
  let _ : RiemannianBundle _ := ⟨(stiefelEuclideanMetric n).toRiemannianMetric⟩
  have hmn : (∀ T ∈ LinearMap.range (stiefelTangentToMatrix n v).toLinearMap,
        ⟪colFramePiLpToMatrix n w, T⟫_ℝ = 0) ↔
      ∃ Ω : Matrix (Fin n) (Fin n) ℝ, Ωᵀ = Ω ∧
        colFramePiLpToMatrix n w = colFrameToMatrix n v.1 * Ω :=
    mem_normalSpace_iff v (colFramePiLpToMatrix n w)
  rw [Submodule.mem_orthogonal, ← hmn]
  have hi (t : TangentSpace (stiefelModel n) v) :
      ⟪colFramePiLpToMatrix n w, stiefelTangentToMatrix n v t⟫_ℝ =
        ⟪w, stiefelTangentToPiLp n v t⟫_ℝ :=
    frobenius_inner_colFramePiLpToMatrix n w (stiefelTangentToPiLp n v t)
  refine ⟨fun hw _ hT ↦ ?_, fun hM _ hT ↦ ?_⟩
  · rcases hT with ⟨t, rfl⟩
    change ⟪colFramePiLpToMatrix n w, stiefelTangentToMatrix n v t⟫_ℝ = 0
    rw [hi t, real_inner_comm]; exact hw _ (LinearMap.mem_range_self _ t)
  · rcases hT with ⟨t, rfl⟩
    change ⟪stiefelTangentToPiLp n v t, w⟫_ℝ = 0
    rw [real_inner_comm, ← hi t]; exact hM _ (LinearMap.mem_range_self _ t)

/-- For `Q ∈ O(n)`, `stiefelNormalProj Q M` belongs to `stiefelNormalSubspace Q`. -/
theorem stiefelNormalProj_mem_stiefelNormalSubspace {n : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) :
    stiefelNormalProj Q M ∈ stiefelNormalSubspace Q := by
  rw [mem_stiefelNormalSubspace_iff, stiefelNormalProj_def, Matrix.mul_smul, Matrix.mul_add,
    Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.smul_mul, Matrix.add_mul]
  have hQtQ : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hQ
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Qᵀ Q, hQtQ, Matrix.one_mul, Matrix.mul_one, add_comm]

/-- Orthogonality of the tangent and normal projections for `Q ∈ O(n)`. -/
theorem frobenius_inner_stiefelTangentProj_stiefelNormalProj {n : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (M N : Matrix (Fin n) (Fin n) ℝ) :
    ⟪stiefelTangentProj Q M, stiefelNormalProj Q N⟫_ℝ = 0 :=
  (stiefelNormalProj_eq_mul_symm hQ N) ▸ inner_mul_symm_eq_zero hQ (isSymm_half_symmPart Q N)
    (stiefelTangentProj_mem_stiefelTangentSubspace hQ M)

private theorem orthogonal_conj_mul {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    Q * (Qᵀ * (M * Qᵀ)) * Q = M := by
  rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Q Qᵀ,
    (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hQ, Matrix.one_mul, Matrix.mul_assoc M,
    (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hQ, Matrix.mul_one]

/-- Idempotence of `stiefelTangentProj Q` for `Q ∈ O(n)`. -/
theorem stiefelTangentProj_idem {n : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) :
    stiefelTangentProj Q (stiefelTangentProj Q M) = stiefelTangentProj Q M := by
  rw [stiefelTangentProj_def, stiefelTangentProj_def, Matrix.transpose_smul,
    Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, orthogonal_conj_mul hQ]
  ext i j; simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]; ring

/-- Idempotence of `stiefelNormalProj Q` for `Q ∈ O(n)`. -/
theorem stiefelNormalProj_idem {n : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) :
    stiefelNormalProj Q (stiefelNormalProj Q M) = stiefelNormalProj Q M := by
  rw [stiefelNormalProj_def, stiefelNormalProj_def, Matrix.transpose_smul,
    Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, orthogonal_conj_mul hQ]
  ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; ring

/-- Projection property `⟪stiefelTangentProj Q M, T⟫_ℝ = ⟪M, T⟫_ℝ` for
`T ∈ stiefelTangentSubspace Q` when `Q ∈ O(n)`. -/
theorem frobenius_inner_stiefelTangentProj_left {n : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : T ∈ stiefelTangentSubspace Q) :
    ⟪stiefelTangentProj Q M, T⟫_ℝ = ⟪M, T⟫_ℝ := by
  have horth : ⟪stiefelNormalProj Q M, T⟫_ℝ = 0 := by
    rw [stiefelNormalProj_eq_mul_symm hQ M, real_inner_comm]
    exact inner_mul_symm_eq_zero hQ (isSymm_half_symmPart Q M) hT
  conv_rhs => rw [← stiefelTangentProj_add_stiefelNormalProj Q M, inner_add_left, horth, add_zero]

end Lemma61

section GradientBridge

private theorem frobenius_inner_single_right {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (r c : Fin n) : ⟪M, Matrix.single r c (1 : ℝ)⟫_ℝ = M r c := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul]; simp [Matrix.single_apply, ite_and]

private theorem matrix_hasGradientAt_of_fderiv_aux {n : ℕ}
    [τ : TopologicalSpace (Matrix (Fin n) (Fin n) ℝ)]
    (hτ : τ = (Matrix.frobeniusNormedAddCommGroup (m := Fin n) (n := Fin n)
      (α := ℝ)).toSeminormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace)
    {φ : Matrix (Fin n) (Fin n) ℝ → ℝ} {Q G : Matrix (Fin n) (Fin n) ℝ}
    (h : DifferentiableAt ℝ φ Q) (hG : ∀ H, ⟪G, H⟫_ℝ = fderiv ℝ φ Q H) :
    HasGradientAt φ G Q := by
  subst hτ
  rw [hasGradientAt_iff_isLittleO_nhds_zero]
  simpa only [← hG] using (@hasFDerivAt_iff_isLittleO_nhds_zero ℝ _ (Matrix (Fin n) (Fin n) ℝ)
    Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace ℝ _ _
    φ (fderiv ℝ φ Q) Q).mp h.hasFDerivAt

private theorem inner_gradient_left_matrix {n : ℕ} (φ : Matrix (Fin n) (Fin n) ℝ → ℝ)
    (Q M : Matrix (Fin n) (Fin n) ℝ) : ⟪gradient φ Q, M⟫_ℝ = fderiv ℝ φ Q M := by
  by_cases hφ : DifferentiableAt ℝ φ Q
  · set G : Matrix (Fin n) (Fin n) ℝ :=
      ∑ i, ∑ j, (fderiv ℝ φ Q (Matrix.single i j (1 : ℝ))) • Matrix.single i j (1 : ℝ)
    have hG_apply (H : Matrix (Fin n) (Fin n) ℝ) : ⟪G, H⟫_ℝ = fderiv ℝ φ Q H := by
      have hsum : H = ∑ i, ∑ j, (H i j) • Matrix.single i j (1 : ℝ) := by
        ext r c; simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
      calc ⟪G, H⟫_ℝ = ∑ i, ∑ j, H i j * fderiv ℝ φ Q (Matrix.single i j 1) := by
            rw [Matrix.frobenius_real_inner_eq_sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            simp [G, Matrix.sum_apply, Matrix.single_apply, ite_and, mul_comm]
        _ = fderiv ℝ φ Q H := by conv_rhs => rw [hsum]; simp only [map_sum, map_smul, smul_eq_mul]
    rw [(matrix_hasGradientAt_of_fderiv_aux (TopologicalSpace.ext rfl) hφ hG_apply).gradient]
    exact hG_apply M
  · rw [fderiv_zero_of_not_differentiableAt hφ, zero_apply]
    have hnd : ¬ @DifferentiableAt ℝ _ (Matrix (Fin n) (Fin n) ℝ)
        Matrix.frobeniusNormedAddCommGroup.toAddCommGroup
        Matrix.frobeniusInnerProductSpace.toNormedSpace.toModule _ ℝ _ _ _ φ Q := by
      intro hd
      have ho : (fun H ↦ φ (Q + H) - φ Q - frobeniusInnerCLM (gradient φ Q) H) =o[𝓝 0]
          fun H ↦ H := by
        convert hasGradientAt_iff_isLittleO_nhds_zero.mp hd.hasGradientAt using 2
        · exact TopologicalSpace.ext rfl
        · simp [frobeniusInnerCLM_apply]
      exact hφ ((@hasFDerivAt_iff_isLittleO_nhds_zero ℝ _ (Matrix (Fin n) (Fin n) ℝ)
        Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace ℝ _ _
        φ (frobeniusInnerCLM (gradient φ Q)) Q).mpr ho).differentiableAt
    rw [@gradient_eq_zero_of_not_differentiableAt ℝ (Matrix (Fin n) (Fin n) ℝ) _ _ _ _ φ Q hnd,
      inner_zero_left]

private theorem fderiv_matrix_comp_piLp_aux {n : ℕ}
    [τ : TopologicalSpace (Matrix (Fin n) (Fin n) ℝ)]
    (hτ : τ = (Matrix.frobeniusNormedAddCommGroup (m := Fin n) (n := Fin n)
      (α := ℝ)).toSeminormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace)
    {φ : Matrix (Fin n) (Fin n) ℝ → ℝ}
    {x : PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin n))}
    (hφ : DifferentiableAt ℝ φ (colFramePiLpToMatrix n x))
    (u : PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin n))) :
    fderiv ℝ (φ ∘ colFramePiLpToMatrix n) x u =
      fderiv ℝ φ (colFramePiLpToMatrix n x) (colFramePiLpToMatrix n u) := by
  subst hτ
  have h1 := hφ.hasFDerivAt.comp x (colFramePiLpToMatrix n).toContinuousLinearMap.hasFDerivAt
  exact (congrFun (congrArg DFunLike.coe h1.fderiv) u).trans
    (ContinuousLinearMap.comp_apply _ _ _)

private theorem fderiv_matrix_comp_piLp {n : ℕ} {φ : Matrix (Fin n) (Fin n) ℝ → ℝ}
    {x : PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin n))}
    (hφ : DifferentiableAt ℝ φ (colFramePiLpToMatrix n x))
    (u : PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin n))) :
    fderiv ℝ (φ ∘ colFramePiLpToMatrix n) x u =
      fderiv ℝ φ (colFramePiLpToMatrix n x) (colFramePiLpToMatrix n u) :=
  fderiv_matrix_comp_piLp_aux (TopologicalSpace.ext rfl) hφ u

end GradientBridge

section Lemma62

/-- Lemma 6.2: for `φ : Matrix (Fin n) (Fin n) ℝ → ℝ` differentiable at
`Q = colFrameToMatrix n v.1`, the Riemannian gradient pushes forward under
`stiefelTangentToMatrix` to `stiefelTangentProj Q (gradient φ Q)`. -/
theorem stiefelTangentToMatrix_mgradient {n : ℕ} {φ : Matrix (Fin n) (Fin n) ℝ → ℝ}
    (v : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) n)
    (hφ : DifferentiableAt ℝ φ (colFrameToMatrix n v.1)) :
    let _ : RiemannianBundle (fun w : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) n ↦
        TangentSpace (stiefelModel n) w) := ⟨(stiefelEuclideanMetric n).toRiemannianMetric⟩
    stiefelTangentToMatrix n v
        (TauCeti.Manifold.mgradient (stiefelModel n) (φ ∘ colFrameToMatrix n ∘ Subtype.val) v) =
      stiefelTangentProj (colFrameToMatrix n v.1) (gradient φ (colFrameToMatrix n v.1)) := by
  let _ : RiemannianBundle _ := ⟨(stiefelEuclideanMetric n).toRiemannianMetric⟩
  set f : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) n →
      PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin n)) := toPiLpCLM n ∘ Subtype.val
  set Q := colFrameToMatrix n v.1
  set gvec := TauCeti.Manifold.mgradient (stiefelModel n)
    (φ ∘ colFrameToMatrix n ∘ Subtype.val) v
  set lhs := stiefelTangentToMatrix n v gvec
  set rhs := stiefelTangentProj Q (gradient φ Q)
  have hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
    (mem_orthogonalGroup_colFrameToMatrix_iff v.1).mpr v.2
  have hdiff_sub : lhs - rhs ∈ stiefelTangentSubspace Q := by
    refine (stiefelTangentSubspace Q).sub_mem ?_
      (stiefelTangentProj_mem_stiefelTangentSubspace hQ _)
    rw [← range_stiefelTangentToMatrix n v]; exact LinearMap.mem_range_self _ gvec
  rw [← range_stiefelTangentToMatrix n v] at hdiff_sub
  rcases hdiff_sub with ⟨t, ht⟩
  have hf_mdiff : MDifferentiableAt (stiefelModel n)
      𝓘(ℝ, PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin n))) f v :=
    (contMDiff_stiefelToPiLp n (r := 1)).mdifferentiableAt one_ne_zero
  have hφ' : DifferentiableAt ℝ (φ ∘ colFramePiLpToMatrix n) (f v) :=
    hφ.comp (f v) (colFramePiLpToMatrix n).toContinuousLinearEquiv.differentiableAt
  have hcomp_eq : φ ∘ colFrameToMatrix n ∘ Subtype.val = (φ ∘ colFramePiLpToMatrix n) ∘ f := rfl
  have hinner_lhs : ⟪lhs, stiefelTangentToMatrix n v t⟫_ℝ =
      mvfderiv (stiefelModel n) ((φ ∘ colFramePiLpToMatrix n) ∘ f) v t := by
    change ⟪stiefelTangentToMatrix n v gvec, stiefelTangentToMatrix n v t⟫_ℝ = _
    rw [frobenius_inner_stiefelTangentToMatrix n v gvec t, ← hcomp_eq]
    exact TauCeti.Manifold.inner_mgradient t
  have hinner_rhs : ⟪rhs, stiefelTangentToMatrix n v t⟫_ℝ =
      mvfderiv (stiefelModel n) ((φ ∘ colFramePiLpToMatrix n) ∘ f) v t := by
    have ht_mem : stiefelTangentToMatrix n v t ∈ stiefelTangentSubspace Q := by
      rw [← range_stiefelTangentToMatrix n v]; exact LinearMap.mem_range_self _ t
    have htan_eq : stiefelTangentToMatrix n v t =
        colFramePiLpToMatrix n (mvfderiv (stiefelModel n) f v t) := by
      rw [mvfderiv_stiefelToPiLp_apply]; rfl
    have hL : DifferentiableAt ℝ φ (colFramePiLpToMatrix n (f v)) := hφ
    calc ⟪rhs, stiefelTangentToMatrix n v t⟫_ℝ
        = ⟪gradient φ Q, stiefelTangentToMatrix n v t⟫_ℝ :=
          frobenius_inner_stiefelTangentProj_left hQ _ ht_mem
      _ = fderiv ℝ φ Q (stiefelTangentToMatrix n v t) := inner_gradient_left_matrix φ Q _
      _ = fderiv ℝ (φ ∘ colFramePiLpToMatrix n) (f v) (mvfderiv (stiefelModel n) f v t) := by
          change fderiv ℝ φ (colFramePiLpToMatrix n (f v)) _ = _
          rw [htan_eq, ← fderiv_matrix_comp_piLp hL]
      _ = mvfderiv (stiefelModel n) ((φ ∘ colFramePiLpToMatrix n) ∘ f) v t :=
          (TauCeti.mvfderiv_comp_apply_of_differentiableAt hφ' hf_mdiff t).symm
  have hself : ⟪lhs - rhs, lhs - rhs⟫_ℝ = 0 := by
    have ht' : stiefelTangentToMatrix n v t = lhs - rhs := ht
    rw [inner_sub_left, ← ht', hinner_lhs, hinner_rhs, sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hself)

/-- For symmetric `A, N`, the ambient tangent projection of the Frobenius gradient of
`weightedRayleighQuotient A N` is `brockettField A N Q` (`\eqref{eq:Brockett}`). -/
theorem stiefelTangentProj_gradient_weightedRayleighQuotient {n : ℕ}
    {A N : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) (hN : N.IsSymm)
    (Q : Matrix (Fin n) (Fin n) ℝ) :
    stiefelTangentProj Q (gradient (weightedRayleighQuotient A N) Q) = brockettField A N Q := by
  rw [gradient_weightedRayleighQuotient hA hN Q, stiefelTangentProj_def, brockettField_def]
  ext i j
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.transpose_smul, Matrix.transpose_mul,
    hA.eq, hN.eq, Matrix.mul_smul, Matrix.smul_mul, smul_eq_mul, Matrix.mul_assoc]; ring

/-- On `TauCeti.stiefel`, the Riemannian gradient of `weightedRayleighQuotient A N` pushes
forward under `stiefelTangentToMatrix` to `brockettField A N (colFrameToMatrix n v.1)`. -/
theorem stiefelTangentToMatrix_mgradient_weightedRayleighQuotient {n : ℕ}
    {A N : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) (hN : N.IsSymm)
    (v : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) n) :
    let _ : RiemannianBundle (fun w : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) n ↦
        TangentSpace (stiefelModel n) w) := ⟨(stiefelEuclideanMetric n).toRiemannianMetric⟩
    stiefelTangentToMatrix n v
        (TauCeti.Manifold.mgradient (stiefelModel n)
          (weightedRayleighQuotient A N ∘ colFrameToMatrix n ∘ Subtype.val) v) =
      brockettField A N (colFrameToMatrix n v.1) := by
  dsimp only
  rw [stiefelTangentToMatrix_mgradient v
    ((hasFDerivAt_weightedRayleighQuotient hA hN (colFrameToMatrix n v.1)).differentiableAt),
    stiefelTangentProj_gradient_weightedRayleighQuotient hA hN]

end Lemma62

section Lemma63

/-- Partial derivative `\partial_{q_{ij}} \varphi(Q)` in `Matrix (Fin n) (Fin n) ℝ`. -/
def matrixPartial {n : ℕ} (φ : Matrix (Fin n) (Fin n) ℝ → ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) : ℝ :=
  fderiv ℝ φ Q (Matrix.single i j (1 : ℝ))

theorem matrixPartial_def {n : ℕ} (φ : Matrix (Fin n) (Fin n) ℝ → ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    matrixPartial φ Q i j = fderiv ℝ φ Q (Matrix.single i j (1 : ℝ)) := by rfl

/-- Second partial derivative `\partial_{q_{lk}} \partial_{q_{ij}} \varphi(Q)`. -/
def matrixSecondPartial {n : ℕ} (φ : Matrix (Fin n) (Fin n) ℝ → ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (i j l k : Fin n) : ℝ :=
  fderiv ℝ (fun X ↦ matrixPartial φ X i j) Q (Matrix.single l k (1 : ℝ))

theorem matrixSecondPartial_def {n : ℕ} (φ : Matrix (Fin n) (Fin n) ℝ → ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (i j l k : Fin n) :
    matrixSecondPartial φ Q i j l k =
      fderiv ℝ (fun X ↦ matrixPartial φ X i j) Q (Matrix.single l k (1 : ℝ)) := by rfl

private theorem gradient_apply_eq_matrixPartial {n : ℕ} (φ : Matrix (Fin n) (Fin n) ℝ → ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    gradient φ Q i j = matrixPartial φ Q i j := by
  rw [← frobenius_inner_single_right (gradient φ Q) i j,
    inner_gradient_left_matrix, matrixPartial_def]

/-- Global-coordinate Riemannian gradient `\nabla_{g_e} \varphi(Q)` (Lemma 6.3). -/
def stiefelCoordGrad {n : ℕ} (φ : Matrix (Fin n) (Fin n) ℝ → ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  stiefelTangentProj Q (gradient φ Q)

theorem stiefelCoordGrad_def {n : ℕ} (φ : Matrix (Fin n) (Fin n) ℝ → ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) :
    stiefelCoordGrad φ Q = stiefelTangentProj Q (gradient φ Q) := by rfl

/-- Coordinate formula for `\nabla_{g_e} \varphi` (Lemma 6.3):
`(\nabla_{g_e}\varphi)_{ij} = \frac{1}{2}(\partial_{q_{ij}}\varphi -
\sum_{k,l} q_{ik} q_{lj} \partial_{q_{lk}}\varphi)`. -/
theorem stiefelCoordGrad_apply {n : ℕ} (φ : Matrix (Fin n) (Fin n) ℝ → ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    stiefelCoordGrad φ Q i j =
      (1 / 2 : ℝ) * (matrixPartial φ Q i j -
        ∑ k : Fin n, ∑ l : Fin n, Q i k * Q l j * matrixPartial φ Q l k) := by
  rw [stiefelCoordGrad_def, stiefelTangentProj_def]
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
    smul_eq_mul, gradient_apply_eq_matrixPartial]
  congr 2; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

/-- Global-coordinate Riemannian divergence `\nabla_{g_e} \cdot H(Q)` (Lemma 6.3). -/
def stiefelCoordDiv {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, stiefelCoordGrad (fun X ↦ H X i j) Q i j

theorem stiefelCoordDiv_def {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) :
    stiefelCoordDiv H Q =
      ∑ i : Fin n, ∑ j : Fin n, stiefelCoordGrad (fun X ↦ H X i j) Q i j := by rfl

/-- Global-coordinate Laplace–Beltrami operator `\Delta_{g_e} \varphi(Q)` (Lemma 6.3). -/
def stiefelLaplaceBeltrami {n : ℕ} (φ : Matrix (Fin n) (Fin n) ℝ → ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  stiefelCoordDiv (stiefelCoordGrad φ) Q

theorem stiefelLaplaceBeltrami_def {n : ℕ} (φ : Matrix (Fin n) (Fin n) ℝ → ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) :
    stiefelLaplaceBeltrami φ Q = stiefelCoordDiv (stiefelCoordGrad φ) Q := by rfl

private theorem frobenius_inner_stiefelTangentProj_symm {n : ℕ}
    (Q A B : Matrix (Fin n) (Fin n) ℝ) :
    ⟪stiefelTangentProj Q A, B⟫_ℝ = ⟪A, stiefelTangentProj Q B⟫_ℝ := by
  rw [stiefelTangentProj_def, stiefelTangentProj_def,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
    Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
  congr 2
  calc ((Qᵀ * (A * Qᵀ)) * B).trace
      = (A * (Qᵀ * B) * Qᵀ).trace := by
        rw [Matrix.mul_assoc Qᵀ, Matrix.mul_assoc A, Matrix.trace_mul_comm Qᵀ]
    _ = (Q * Bᵀ * Q * Aᵀ).trace := by
        rw [← Matrix.trace_transpose]
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    _ = (Aᵀ * (Q * Bᵀ * Q)).trace := Matrix.trace_mul_comm _ Aᵀ

private theorem stiefelTangentProj_eq_piLp_starProjection {n : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) :
    stiefelTangentProj Q M = colFramePiLpToMatrix n
      ((stiefelTangentPiLpSubspace Q).starProjection ((colFramePiLpToMatrix n).symm M)) := by
  have hmem : (colFramePiLpToMatrix n).symm (stiefelTangentProj Q M) ∈
      stiefelTangentPiLpSubspace Q := by
    rw [mem_stiefelTangentPiLpSubspace_iff, (colFramePiLpToMatrix n).apply_symm_apply]
    exact stiefelTangentProj_mem_stiefelTangentSubspace hQ M
  have horth : (colFramePiLpToMatrix n).symm M -
      (colFramePiLpToMatrix n).symm (stiefelTangentProj Q M) ∈
      (stiefelTangentPiLpSubspace Q)ᗮ := by
    rw [Submodule.mem_orthogonal]; intro u hu; rw [mem_stiefelTangentPiLpSubspace_iff] at hu
    rw [← map_sub, sub_eq_of_eq_add' (stiefelTangentProj_add_stiefelNormalProj Q M).symm,
      ← frobenius_inner_colFramePiLpToMatrix n, (colFramePiLpToMatrix n).apply_symm_apply,
      stiefelNormalProj_eq_mul_symm hQ M]
    exact inner_mul_symm_eq_zero hQ (isSymm_half_symmPart Q M) hu
  rw [Submodule.eq_starProjection_of_mem_orthogonal hmem horth,
    (colFramePiLpToMatrix n).apply_symm_apply]

private theorem matrix_fderiv_entry_aux {n : ℕ}
    [τ : TopologicalSpace (Matrix (Fin n) (Fin n) ℝ)]
    (hτ : τ = (Matrix.frobeniusNormedAddCommGroup (m := Fin n) (n := Fin n)
      (α := ℝ)).toSeminormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace)
    {H : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    {Q M : Matrix (Fin n) (Fin n) ℝ} (hH : DifferentiableAt ℝ H Q) (i j : Fin n) :
    fderiv ℝ (fun X ↦ H X i j) Q M = fderiv ℝ H Q M i j := by
  subst hτ
  let Lm : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun X ↦ X i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let L : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
    { toLinearMap := Lm, cont := LinearMap.continuous_of_finiteDimensional Lm }
  exact (congrFun (congrArg DFunLike.coe (L.hasFDerivAt.comp Q hH.hasFDerivAt).fderiv) M).trans
    (ContinuousLinearMap.comp_apply _ _ _)

private theorem matrix_fderiv_entry {n : ℕ}
    {H : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    {Q M : Matrix (Fin n) (Fin n) ℝ} (hH : DifferentiableAt ℝ H Q) (i j : Fin n) :
    fderiv ℝ (fun X ↦ H X i j) Q M = fderiv ℝ H Q M i j :=
  matrix_fderiv_entry_aux (TopologicalSpace.ext rfl) hH i j

private theorem fin_sum_pull2 {n : ℕ} (f : Fin n → Fin n → Fin n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, f i j k) =
      ∑ j : Fin n, ∑ k : Fin n, ∑ i : Fin n, f i j k := by
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private theorem fin_sum_pull4 {n : ℕ} (f : Fin n → Fin n → Fin n → Fin n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, f i j k l) =
      ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, ∑ i : Fin n, f i j k l := by
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ fin_sum_pull2 _

/-- Lemma 6.3(a) (`OrthonormalBasis` form on `stiefelTangentPiLpSubspace Q`). -/
theorem stiefelCoordDiv_eq_sum_orthonormalBasis {n : ℕ} {ι : Type*} [Fintype ι]
    {H : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hH : DifferentiableAt ℝ H Q)
    (b : OrthonormalBasis ι ℝ (stiefelTangentPiLpSubspace Q)) :
    stiefelCoordDiv H Q =
      ∑ α : ι,
        ⟪fderiv ℝ H Q (colFramePiLpToMatrix n (b α :
            PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin n)))),
          colFramePiLpToMatrix n (b α :
            PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin n)))⟫_ℝ := by
  let v : ι → Matrix (Fin n) (Fin n) ℝ :=
    fun α ↦ colFramePiLpToMatrix n (b α : PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin n)))
  have hterm (i j : Fin n) :
      stiefelCoordGrad (fun X ↦ H X i j) Q i j = ∑ α : ι, v α i j * fderiv ℝ H Q (v α) i j := by
    have hproj_single : stiefelTangentProj Q (Matrix.single i j (1 : ℝ)) =
        ∑ α : ι, v α i j • v α := by
      rw [stiefelTangentProj_eq_piLp_starProjection hQ, b.starProjection_eq_sum_rankOne]
      simp only [FunLike.coe_sum, Finset.sum_apply, InnerProductSpace.rankOne_apply,
        map_sum, map_smul]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      have hc : ⟪(b α : PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin n))),
            (colFramePiLpToMatrix n).symm (Matrix.single i j (1 : ℝ))⟫_ℝ = v α i j := by
        rw [← frobenius_inner_colFramePiLpToMatrix n, (colFramePiLpToMatrix n).apply_symm_apply]
        exact frobenius_inner_single_right (v α) i j
      rw [hc]
    calc stiefelCoordGrad (fun X ↦ H X i j) Q i j
        = ⟪stiefelTangentProj Q (gradient (fun X ↦ H X i j) Q), Matrix.single i j 1⟫_ℝ :=
          (frobenius_inner_single_right _ i j).symm
      _ = fderiv ℝ (fun X ↦ H X i j) Q (stiefelTangentProj Q (Matrix.single i j 1)) := by
          rw [frobenius_inner_stiefelTangentProj_symm, inner_gradient_left_matrix]
      _ = ∑ α : ι, v α i j * fderiv ℝ H Q (v α) i j := by
          rw [matrix_fderiv_entry hH i j, hproj_single, map_sum]
          simp only [Matrix.sum_apply, map_smul, Matrix.smul_apply, smul_eq_mul]
  rw [stiefelCoordDiv_def]; simp_rw [hterm]
  calc (∑ i, ∑ j, ∑ α, v α i j * fderiv ℝ H Q (v α) i j)
      = ∑ α, ∑ i, ∑ j, fderiv ℝ H Q (v α) i j * v α i j := by
        rw [Finset.sum_comm, Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
        refine Finset.sum_congr rfl fun α _ ↦ ?_; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    _ = ∑ α, ⟪fderiv ℝ H Q (v α), v α⟫_ℝ :=
        Finset.sum_congr rfl fun α _ ↦ (Matrix.frobenius_real_inner_eq_sum_mul _ _).symm

/-- Lemma 6.3(a) (matrix orthonormal family form). -/
theorem stiefelCoordDiv_eq_sum_orthonormal {n : ℕ} {ι : Type*} [Fintype ι]
    {H : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hH : DifferentiableAt ℝ H Q) {v : ι → Matrix (Fin n) (Fin n) ℝ}
    (hv : Orthonormal ℝ v)
    (hspan : Submodule.span ℝ (Set.range v) = stiefelTangentSubspace Q) :
    stiefelCoordDiv H Q = ∑ α : ι, ⟪fderiv ℝ H Q (v α), v α⟫_ℝ := by
  classical
  let u : ι → stiefelTangentPiLpSubspace Q := fun α ↦ ⟨(colFramePiLpToMatrix n).symm (v α), by
    rw [mem_stiefelTangentPiLpSubspace_iff, (colFramePiLpToMatrix n).apply_symm_apply, ← hspan]
    exact Submodule.subset_span ⟨α, rfl⟩⟩
  have hu_orth : Orthonormal ℝ u := by
    rw [orthonormal_iff_ite]; intro α β
    change ⟪(colFramePiLpToMatrix n).symm (v α), (colFramePiLpToMatrix n).symm (v β)⟫_ℝ = _
    rw [← frobenius_inner_colFramePiLpToMatrix n, (colFramePiLpToMatrix n).apply_symm_apply,
      (colFramePiLpToMatrix n).apply_symm_apply]; exact (orthonormal_iff_ite.mp hv) α β
  have hu_span : ⊤ ≤ Submodule.span ℝ (Set.range u) := by
    intro x _
    have hx : colFramePiLpToMatrix n x.1 ∈ Submodule.span ℝ (Set.range v) := by
      rw [hspan]; exact (mem_stiefelTangentPiLpSubspace_iff Q x.1).mp x.2
    rcases (Submodule.mem_span_range_iff_exists_fun ℝ).mp hx with ⟨c, hc⟩
    refine (Submodule.mem_span_range_iff_exists_fun ℝ).mpr ⟨c, Subtype.ext ?_⟩
    simpa only [map_sum, map_smul, (colFramePiLpToMatrix n).symm_apply_apply,
      Submodule.coe_sum, Submodule.coe_smul_of_tower] using
      congr_arg (colFramePiLpToMatrix n).symm hc
  let b := OrthonormalBasis.mk hu_orth hu_span
  have hv_eq (α : ι) : colFramePiLpToMatrix n
      (b α : PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin n))) = v α := by
    simp only [b, OrthonormalBasis.coe_mk]; exact (colFramePiLpToMatrix n).apply_symm_apply (v α)
  simpa only [hv_eq] using stiefelCoordDiv_eq_sum_orthonormalBasis hQ hH b

private theorem abstract_snd_fderiv_comm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → ℝ} {Q : E} (hφ : ContDiffAt ℝ 2 φ Q) (u v : E) :
    fderiv ℝ (fun X ↦ fderiv ℝ φ X u) Q v = fderiv ℝ (fun X ↦ fderiv ℝ φ X v) Q u := by
  have hfd := (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hval (a b : E) : fderiv ℝ (fun X ↦ fderiv ℝ φ X a) Q b = fderiv ℝ (fderiv ℝ φ) Q b a := by
    simpa [add_apply, ContinuousLinearMap.comp_apply, zero_apply, map_zero,
      ContinuousLinearMap.flip_apply, zero_add] using congrFun
        (congrArg DFunLike.coe (hfd.hasFDerivAt.clm_apply (hasFDerivAt_const a Q)).fderiv) b
  rw [hval, hval]; exact (hφ.isSymmSndFDerivAt (by simp)).eq _ _

private theorem fderiv_top_congr {E : Type*} [AddCommGroup E] [Module ℝ E]
    (τ₁ τ₂ : TopologicalSpace E) (hτ : τ₁ = τ₂) (g : E → ℝ) (Q v : E) :
    (let _ := τ₁; fderiv ℝ g Q v) = (let _ := τ₂; fderiv ℝ g Q v) := by cases hτ; rfl

private theorem matrixSecondPartial_comm {n : ℕ}
    {φ : Matrix (Fin n) (Fin n) ℝ → ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hφ : ContDiffAt ℝ 2 φ Q) (i j l k : Fin n) :
    matrixSecondPartial φ Q i j l k = matrixSecondPartial φ Q l k i j := by
  have hτ : (Matrix.frobeniusNormedAddCommGroup (m := Fin n) (n := Fin n)
      (α := ℝ)).toSeminormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
      instTopologicalSpaceMatrix := TopologicalSpace.ext rfl
  rw [matrixSecondPartial_def, matrixSecondPartial_def]; simp only [matrixPartial_def]
  rw [← fderiv_top_congr _ _ hτ _ Q _, ← fderiv_top_congr _ _ hτ _ Q _]
  exact @abstract_snd_fderiv_comm (Matrix (Fin n) (Fin n) ℝ)
    Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace φ Q hφ _ _

private theorem abstract_stiefelCoordGrad_fderiv {n : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (entry : Fin n → Fin n → (E →L[ℝ] ℝ)) (basis : Fin n → Fin n → E)
    (hbasis : ∀ i j r s, entry i j (basis r s) = if i = r ∧ j = s then (1 : ℝ) else 0)
    (φ : E → ℝ) (Q : E) (val : Fin n → Fin n → ℝ) (hval : ∀ i j, entry i j Q = val i j)
    (hφ : ContDiffAt ℝ 2 φ Q) (i j r s : Fin n) :
    fderiv ℝ (fun X ↦ (1 / 2 : ℝ) * (fderiv ℝ φ X (basis i j) -
        ∑ a : Fin n, ∑ b : Fin n,
          entry i a X * entry b j X * fderiv ℝ φ X (basis b a))) Q (basis r s) =
      (1 / 2 : ℝ) * (fderiv ℝ (fun X ↦ fderiv ℝ φ X (basis i j)) Q (basis r s) -
        (if i = r then ∑ b : Fin n, val b j * fderiv ℝ φ Q (basis b s) else 0) -
        (if j = s then ∑ a : Fin n, val i a * fderiv ℝ φ Q (basis r a) else 0) -
        ∑ a : Fin n, ∑ b : Fin n, val i a * val b j *
          fderiv ℝ (fun X ↦ fderiv ℝ φ X (basis b a)) Q (basis r s)) := by
  have hp_diff (a b : Fin n) : DifferentiableAt ℝ (fun X ↦ fderiv ℝ φ X (basis a b)) Q :=
    ((hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const _)
  have hsum := HasFDerivAt.fun_sum fun a (_ : a ∈ Finset.univ) ↦
    HasFDerivAt.fun_sum fun b (_ : b ∈ Finset.univ) ↦
      ((entry i a).hasFDerivAt.mul (entry b j).hasFDerivAt).mul (hp_diff b a).hasFDerivAt
  have hfull := ((hp_diff i j).hasFDerivAt.fun_sub hsum).const_mul (1 / 2 : ℝ)
  have hfn : (fun X ↦ (1 / 2 : ℝ) * (fderiv ℝ φ X (basis i j) -
      ∑ a, ∑ b, entry i a X * entry b j X * fderiv ℝ φ X (basis b a))) =
      fun y ↦ (1 / 2 : ℝ) * (fderiv ℝ φ y (basis i j) - ∑ c, ∑ d,
        (⇑(entry i c) * ⇑(entry d j) * fun X ↦ fderiv ℝ φ X (basis d c)) y) := rfl
  rw [hfn, congrFun (congrArg DFunLike.coe hfull.fderiv) (basis r s)]
  simp only [FunLike.coe_smul, FunLike.coe_sub, FunLike.coe_sum, Pi.smul_apply, Pi.sub_apply,
    Finset.sum_apply, smul_eq_mul]
  have heval (a b : Fin n) :
      ((⇑(entry i a) * ⇑(entry b j)) Q • fderiv ℝ (fun X ↦ fderiv ℝ φ X (basis b a)) Q +
        fderiv ℝ φ Q (basis b a) • (entry i a Q • entry b j + entry b j Q • entry i a))
          (basis r s) =
        ((if i = r ∧ a = s then (1 : ℝ) else 0) * val b j +
          val i a * (if b = r ∧ j = s then (1 : ℝ) else 0)) * fderiv ℝ φ Q (basis b a) +
          val i a * val b j * fderiv ℝ (fun X ↦ fderiv ℝ φ X (basis b a)) Q (basis r s) := by
    simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Pi.mul_apply,
      hbasis, hval]; ring
  have ht1 : (∑ a, ∑ b, (if i = r ∧ a = s then (1 : ℝ) else 0) * val b j *
      fderiv ℝ φ Q (basis b a)) =
      if i = r then ∑ b, val b j * fderiv ℝ φ Q (basis b s) else 0 := by
    by_cases hir : i = r <;> simp [hir, Finset.sum_ite_eq']
  have ht2 : (∑ a, ∑ b, val i a * (if b = r ∧ j = s then (1 : ℝ) else 0) *
      fderiv ℝ φ Q (basis b a)) =
      if j = s then ∑ a, val i a * fderiv ℝ φ Q (basis r a) else 0 := by
    by_cases hjs : j = s <;> simp [hjs, Finset.sum_ite_eq']
  simp_rw [heval, add_mul, Finset.sum_add_distrib]; rw [ht1, ht2]; ring

private theorem matrixPartial_stiefelCoordGrad {n : ℕ}
    {φ : Matrix (Fin n) (Fin n) ℝ → ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hφ : ContDiffAt ℝ 2 φ Q) (i j r s : Fin n) :
    matrixPartial (fun X ↦ stiefelCoordGrad φ X i j) Q r s =
      (1 / 2 : ℝ) * (matrixSecondPartial φ Q i j r s -
        (if i = r then ∑ b : Fin n, Q b j * matrixPartial φ Q b s else 0) -
        (if j = s then ∑ a : Fin n, Q i a * matrixPartial φ Q r a else 0) -
        ∑ a : Fin n, ∑ b : Fin n, Q i a * Q b j * matrixSecondPartial φ Q b a r s) := by
  let τf : TopologicalSpace (Matrix (Fin n) (Fin n) ℝ) :=
    (Matrix.frobeniusNormedAddCommGroup (m := Fin n) (n := Fin n)
      (α := ℝ)).toSeminormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  have hτ : instTopologicalSpaceMatrix = τf := TopologicalSpace.ext rfl
  have hp (a b : Fin n) (X : Matrix (Fin n) (Fin n) ℝ) :
      matrixPartial φ X a b = (let _ := τf; fderiv ℝ φ X (Matrix.single a b (1 : ℝ))) := by
    rw [matrixPartial_def]; exact fderiv_top_congr _ _ hτ φ X _
  have hfun : (fun X ↦ stiefelCoordGrad φ X i j) =
      fun X ↦ (1 / 2 : ℝ) * ((let _ := τf; fderiv ℝ φ X (Matrix.single i j (1 : ℝ))) -
        ∑ a, ∑ b, matrixEntryCLM i a X * matrixEntryCLM b j X *
          (let _ := τf; fderiv ℝ φ X (Matrix.single b a (1 : ℝ)))) := by
    funext X; simp only [stiefelCoordGrad_apply, matrixEntryCLM_apply, hp]
  have hbasis (a b c d : Fin n) :
      matrixEntryCLM a b (Matrix.single c d (1 : ℝ)) =
        if a = c ∧ b = d then (1 : ℝ) else 0 := by
    simp only [matrixEntryCLM_apply, Matrix.single_apply]
    by_cases h1 : a = c <;> by_cases h2 : b = d <;> simp [h1, h2, eq_comm]
  have h2 (a b : Fin n) :
      (let _ := τf; fderiv ℝ (fun X ↦ (let _ := τf; fderiv ℝ φ X (Matrix.single a b (1 : ℝ)))) Q
          (Matrix.single r s (1 : ℝ))) = matrixSecondPartial φ Q a b r s := by
    rw [matrixSecondPartial_def]; simp_rw [← hp a b]; exact (fderiv_top_congr _ _ hτ _ Q _).symm
  rw [matrixPartial_def, fderiv_top_congr _ _ hτ, hfun]
  have habs := @abstract_stiefelCoordGrad_fderiv n (Matrix (Fin n) (Fin n) ℝ)
    Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace
    matrixEntryCLM (fun a b ↦ Matrix.single a b (1 : ℝ)) hbasis φ Q (fun a b ↦ Q a b)
    (fun a b ↦ matrixEntryCLM_apply a b Q) hφ i j r s
  refine Eq.trans habs ?_; simp only [h2]; simp only [← hp]

/-- Lemma 6.3 (, equation `\eqref{eq:LBO}`): for `C^2` `φ` and `Q ∈ O(n)`,
`\Delta_{g_e}\varphi(Q) = \frac{1}{2}(\sum_{i,j} \partial_{q_{ij}}^2 \varphi -
(n - 1) \sum_{i,j} q_{ij}\partial_{q_{ij}}\varphi -
\sum_{i,j,k,l} q_{ik} q_{lj} \partial_{q_{ij}}\partial_{q_{lk}}\varphi)`. -/
theorem stiefelLaplaceBeltrami_eq {n : ℕ}
    {φ : Matrix (Fin n) (Fin n) ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    stiefelLaplaceBeltrami φ Q =
      (1 / 2 : ℝ) * (∑ i : Fin n, ∑ j : Fin n, matrixSecondPartial φ Q i j i j -
        ((n : ℝ) - 1) * ∑ i : Fin n, ∑ j : Fin n, Q i j * matrixPartial φ Q i j -
        ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          Q i k * Q l j * matrixSecondPartial φ Q i j l k) := by
  have hφQ : ContDiffAt ℝ 2 φ Q := hφ.contDiffAt
  have hQQt (i b : Fin n) : ∑ j : Fin n, Q i j * Q b j = if i = b then 1 else 0 := by
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using
      congr_fun (congr_fun ((Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hQ) i) b
  have hQtQ (j a : Fin n) : ∑ i : Fin n, Q i j * Q i a = if j = a then 1 else 0 := by
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using
      congr_fun (congr_fun ((Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hQ) j) a
  let S2 : ℝ := ∑ i, ∑ j, matrixSecondPartial φ Q i j i j
  let S1 : ℝ := ∑ i, ∑ j, Q i j * matrixPartial φ Q i j
  let Sc : ℝ := ∑ i, ∑ j, ∑ k, ∑ l, Q i k * Q l j * matrixSecondPartial φ Q i j l k
  have hdiag : (∑ i, ∑ j, matrixPartial (fun X ↦ stiefelCoordGrad φ X i j) Q i j) =
      (1 / 2 : ℝ) * (S2 - 2 * (n : ℝ) * S1 - Sc) := by
    simp_rw [matrixPartial_stiefelCoordGrad hφQ, ← Finset.mul_sum]
    simp only [↓reduceIte, Finset.sum_sub_distrib]; congr 1
    have ha : (∑ _i : Fin n, ∑ j, ∑ b, Q b j * matrixPartial φ Q b j) = (n : ℝ) * S1 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      congr 1; exact Finset.sum_comm
    have hb : (∑ i, ∑ _j : Fin n, ∑ a, Q i a * matrixPartial φ Q i a) = (n : ℝ) * S1 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum]; rfl
    have hc : (∑ i, ∑ j, ∑ a, ∑ b, Q i a * Q b j * matrixSecondPartial φ Q b a i j) = Sc :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl
        fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by rw [matrixSecondPartial_comm hφQ b a i j]
    rw [ha, hb, hc]; ring
  have hcross : (∑ i, ∑ j, ∑ k, ∑ l,
      Q i k * Q l j * matrixPartial (fun X ↦ stiefelCoordGrad φ X i j) Q l k) =
      (1 / 2 : ℝ) * (Sc - 2 * S1 - S2) := by
    simp_rw [matrixPartial_stiefelCoordGrad hφQ]
    have hpull (i j k l : Fin n) :
        Q i k * Q l j * ((1 / 2 : ℝ) * (matrixSecondPartial φ Q i j l k -
          (if i = l then ∑ b, Q b j * matrixPartial φ Q b k else 0) -
          (if j = k then ∑ a, Q i a * matrixPartial φ Q l a else 0) -
          ∑ a, ∑ b, Q i a * Q b j * matrixSecondPartial φ Q b a l k)) =
        (1 / 2 : ℝ) * (Q i k * Q l j * matrixSecondPartial φ Q i j l k -
          (if i = l then ∑ b, Q i k * (Q l j * Q b j) * matrixPartial φ Q b k else 0) -
          (if j = k then ∑ a, Q l j * (Q i k * Q i a) * matrixPartial φ Q l a else 0) -
          ∑ a, ∑ b, (Q i k * Q i a) * (Q l j * Q b j) * matrixSecondPartial φ Q b a l k) := by
      rw [mul_left_comm]; congr 1; simp only [mul_sub]
      refine congrArg₂ (· - ·) (congrArg₂ (· - ·) (congrArg₂ (· - ·) rfl ?_) ?_) ?_
      · split_ifs <;> [rw [Finset.mul_sum]; exact mul_zero _]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      · split_ifs <;> [rw [Finset.mul_sum]; exact mul_zero _]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      · simp_rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hpull, ← Finset.mul_sum, Finset.sum_sub_distrib]; congr 1
    have ht1 : (∑ i, ∑ j, ∑ k, ∑ l,
        if i = l then ∑ b, Q i k * (Q l j * Q b j) * matrixPartial φ Q b k else 0) = S1 := by
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [fin_sum_pull2]; simp_rw [← Finset.sum_mul]
      have hmid (k b : Fin n) : (∑ j, Q i k * (Q i j * Q b j)) = if i = b then Q i k else 0 := by
        rw [← Finset.mul_sum, hQQt]; split_ifs <;> ring
      simp_rw [hmid]
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have ht2 : (∑ i, ∑ j, ∑ k, ∑ l,
        if j = k then ∑ a, Q l j * (Q i k * Q i a) * matrixPartial φ Q l a else 0) = S1 := by
      have hk (i j : Fin n) : (∑ k, ∑ l, if j = k then
            ∑ a, Q l j * (Q i k * Q i a) * matrixPartial φ Q l a else 0) =
          ∑ l, ∑ a, Q l j * (Q i j * Q i a) * matrixPartial φ Q l a := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ by simp
      simp_rw [hk]; rw [fin_sum_pull4]; simp_rw [← Finset.sum_mul]
      have hmid (l j a : Fin n) :
          (∑ i, Q l j * (Q i j * Q i a)) = if j = a then Q l j else 0 := by
        rw [← Finset.mul_sum, hQtQ]; split_ifs <;> ring
      simp_rw [hmid]; simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte]; exact Finset.sum_comm
    have ht3 : (∑ i, ∑ j, ∑ k, ∑ l, ∑ a, ∑ b,
        (Q i k * Q i a) * (Q l j * Q b j) * matrixSecondPartial φ Q b a l k) = S2 := by
      have hs1 : (∑ i, ∑ j, ∑ k, ∑ l, ∑ a, ∑ b,
            (Q i k * Q i a) * (Q l j * Q b j) * matrixSecondPartial φ Q b a l k) =
          ∑ j, ∑ k, ∑ l, ∑ a, ∑ b, ∑ i,
            (Q i k * Q i a) * (Q l j * Q b j) * matrixSecondPartial φ Q b a l k := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [fin_sum_pull4]
        refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      have hi (j k l a b : Fin n) :
          (∑ i, (Q i k * Q i a) * (Q l j * Q b j) * matrixSecondPartial φ Q b a l k) =
            if k = a then Q l j * Q b j * matrixSecondPartial φ Q b a l k else 0 := by
        simp_rw [← Finset.sum_mul, hQtQ]; split_ifs <;> ring
      have ha (j k l : Fin n) : (∑ a, ∑ b,
            if k = a then Q l j * Q b j * matrixSecondPartial φ Q b a l k else 0) =
          ∑ b, Q l j * Q b j * matrixSecondPartial φ Q b k l k := by
        rw [Finset.sum_comm]; simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      have hj (k l b : Fin n) : (∑ j, Q l j * Q b j * matrixSecondPartial φ Q b k l k) =
          if l = b then matrixSecondPartial φ Q b k l k else 0 := by
        simp_rw [← Finset.sum_mul, hQQt]; split_ifs <;> ring
      rw [hs1]; simp_rw [hi, ha]; rw [fin_sum_pull4]; simp_rw [hj]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; exact Finset.sum_comm
    rw [ht1, ht2, ht3]; ring
  have hsplit : stiefelLaplaceBeltrami φ Q =
      (1 / 2 : ℝ) * ((∑ i, ∑ j, matrixPartial (fun X ↦ stiefelCoordGrad φ X i j) Q i j) -
        ∑ i, ∑ j, ∑ k, ∑ l,
          Q i k * Q l j * matrixPartial (fun X ↦ stiefelCoordGrad φ X i j) Q l k) := by
    rw [stiefelLaplaceBeltrami_def, stiefelCoordDiv_def]
    simp_rw [stiefelCoordGrad_apply, ← Finset.mul_sum]; simp_rw [Finset.sum_sub_distrib]
  rw [hsplit, hdiag, hcross]; ring

end Lemma63

end Papers.arxiv_2202_11308

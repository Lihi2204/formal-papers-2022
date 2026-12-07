module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Rogozin, Demyan Yarmoshik, Ksenia
   Kopylova, Alexander Gasnikov, "Decentralized Strongly-Convex Optimization with Affine
   Constraints: Primal and Dual Approaches", arXiv:2207.04555, https://arxiv.org/abs/2207.04555,
   DOI: https://doi.org/10.1007/978-3-031-22990-9_7. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.AffinelyConstrained.DualFastGradient
public import Papers.arxiv_2207_04555.ProblemFormulation
public import Papers.arxiv_2207_04555.ChebyshevPrecond

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Locally Dual Approach via Orthonormal Null-Space Parametrization

Orthonormal null-space parametrization `E : ℝ^{d_t} →L[ℝ] ℝ^d` of `\ker B`
(`d_t = d - \mathrm{rank}(B)`), block-diagonal lifted null-space operator `\mathbf{E}`, reduced
local objectives `h_i(t) = f_i(E t)` with improved conditioning `L_t / \mu_t \le L / \mu`,
equivalence between the affinely constrained conjugate `F^*_{[\mathbf{B}\mathbf{x}=0]}` and the
unconstrained conjugate `H^*` of `H(\mathbf{t}) = \sum_{i=1}^m h_i(t_i)`, and complexity bounds
for the Locally Dual Fast Gradient Method and its Chebyshev-accelerated variant
(`arXiv:2207.04555`, Section 6).

## Main declarations

* Null-space basis & lifted operators: `Papers.arxiv_2207_04555.nullDim`,
  `Papers.arxiv_2207_04555.nullDim_eq_sub_finrank_range`,
  `Papers.arxiv_2207_04555.nullSpaceBasisCLM`, `Papers.arxiv_2207_04555.nullSpaceBasisAdjCLM`,
  `Papers.arxiv_2207_04555.nullSpaceBasisCLM_isometry`,
  `Papers.arxiv_2207_04555.inner_nullSpaceBasisCLM`,
  `Papers.arxiv_2207_04555.range_nullSpaceBasisCLM`,
  `Papers.arxiv_2207_04555.nullSpaceBasisCLM_mem_ker`,
  `Papers.arxiv_2207_04555.liftedNullSpaceCLM`, `Papers.arxiv_2207_04555.liftedNullSpaceAdjCLM`,
  `Papers.arxiv_2207_04555.liftedNullSpaceCLM_isometry`,
  `Papers.arxiv_2207_04555.inner_liftedNullSpaceCLM`,
  `Papers.arxiv_2207_04555.range_liftedNullSpaceCLM`,
  `Papers.arxiv_2207_04555.commMatrix_liftedNullSpaceCLM`.
* Reduced objectives & conditioning: `Papers.arxiv_2207_04555.reducedLocalObj`,
  `Papers.arxiv_2207_04555.reducedLocalGrad`, `Papers.arxiv_2207_04555.reducedLiftedObj`,
  `Papers.arxiv_2207_04555.reducedLiftedGrad`,
  `Papers.arxiv_2207_04555.reducedLiftedObj_eq_sum`,
  `Papers.arxiv_2207_04555.reducedLocalObj_strongConvexOn`,
  `Papers.arxiv_2207_04555.reducedLocalObj_hasLipschitzGrad`,
  `Papers.arxiv_2207_04555.reduced_cond_le`,
  `Papers.arxiv_2207_04555.hessian_reduced_quadratic_bounds`,
  `Papers.arxiv_2207_04555.locallyDual_problem_equiv_initial`.
* Constrained conjugate & Locally Dual FGM:
  `Papers.arxiv_2207_04555.locallyDual_constrainedConj_eq`,
  `Papers.arxiv_2207_04555.locallyDualObj`, `Papers.arxiv_2207_04555.locallyDualGrad`,
  `Papers.arxiv_2207_04555.locallyDualIter`, `Papers.arxiv_2207_04555.locallyDualPrimal`,
  `Papers.arxiv_2207_04555.locallyDualObj_hasLipschitzGrad`,
  `Papers.arxiv_2207_04555.locallyDualObj_strongConvexOn`,
  `Papers.arxiv_2207_04555.exists_isMinOn_locallyDualObj`,
  `Papers.arxiv_2207_04555.isMinOn_locallyDualObj_unique`,
  `Papers.arxiv_2207_04555.locallyDual_complexity`,
  `Papers.arxiv_2207_04555.chebyshevMixingMatrix`,
  `Papers.arxiv_2207_04555.chebyshevLocallyDual_complexity`.

## Source correspondence

* `main.tex` (Section 6, lines 296–376).

## Formalization Notes

None.
-/

public section

open Matrix SimpleGraph Set
open scoped InnerProductSpace Kronecker

namespace Papers.arxiv_2207_04555

private lemma ofLp_toEuclideanLin_apply {m n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    (M.toEuclideanLin x).ofLp = M *ᵥ x.ofLp := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin]

/-! ### 1. Orthonormal Null-Space Basis `E` and Lifted Operator `\mathbf{E}` -/

section NullSpaceBasis

/-- Reduced dimension `d_t = \dim(\ker B) = d - \mathrm{rank}(B)` (`main.tex:343`). -/
noncomputable def nullDim {p d : ℕ} (B : Matrix (Fin p) (Fin d) ℝ) : ℕ :=
  Module.finrank ℝ (LinearMap.ker B.toEuclideanLin)

theorem nullDim_def {p d : ℕ} (B : Matrix (Fin p) (Fin d) ℝ) :
    nullDim B = Module.finrank ℝ (LinearMap.ker B.toEuclideanLin) := by rfl

/-- Dimension formula `d_t = d - \mathrm{rank}(B)` (`main.tex:343`). -/
theorem nullDim_eq_sub_finrank_range {p d : ℕ} (B : Matrix (Fin p) (Fin d) ℝ) :
    nullDim B = d - Module.finrank ℝ (LinearMap.range B.toEuclideanLin) := by
  have h := LinearMap.finrank_range_add_finrank_ker B.toEuclideanLin
  rw [finrank_euclideanSpace_fin] at h; rw [nullDim_def]; omega

/-- Isometric embedding `E : ℝ^{d_t} →L[ℝ] ℝ^d` whose columns form an orthonormal basis of
`\ker B` (`main.tex:319`). -/
noncomputable def nullSpaceBasisCLM {p d : ℕ} (B : Matrix (Fin p) (Fin d) ℝ) :
    EuclideanSpace ℝ (Fin (nullDim B)) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (LinearMap.ker B.toEuclideanLin).subtypeL.comp
    (stdOrthonormalBasis ℝ (LinearMap.ker B.toEuclideanLin)).repr.symm.toContinuousLinearMap

/-- Hilbert adjoint `E^\top : ℝ^d →L[ℝ] ℝ^{d_t}` of `nullSpaceBasisCLM B`. -/
noncomputable def nullSpaceBasisAdjCLM {p d : ℕ} (B : Matrix (Fin p) (Fin d) ℝ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin (nullDim B)) :=
  (stdOrthonormalBasis ℝ (LinearMap.ker B.toEuclideanLin)).repr.toContinuousLinearMap.comp
    (Submodule.orthogonalProjectionOnto (𝕜 := ℝ) (LinearMap.ker B.toEuclideanLin))

/-- `nullSpaceBasisCLM B` is a linear isometry (`‖E t‖ = ‖t‖`). -/
theorem nullSpaceBasisCLM_isometry {p d : ℕ} (B : Matrix (Fin p) (Fin d) ℝ)
    (t : EuclideanSpace ℝ (Fin (nullDim B))) :
    ‖nullSpaceBasisCLM B t‖ = ‖t‖ := by
  let b := stdOrthonormalBasis ℝ (LinearMap.ker B.toEuclideanLin)
  let t' : EuclideanSpace ℝ (Fin (Module.finrank ℝ (LinearMap.ker B.toEuclideanLin))) := t
  change ‖(b.repr.symm t' : EuclideanSpace ℝ (Fin d))‖ = ‖t'‖
  rw [Submodule.norm_coe, b.repr.symm.norm_map]

/-- Hilbert adjoint identity `⟪E t, x⟫_ℝ = ⟪t, E^\top x⟫_ℝ`. -/
theorem inner_nullSpaceBasisCLM {p d : ℕ} (B : Matrix (Fin p) (Fin d) ℝ)
    (t : EuclideanSpace ℝ (Fin (nullDim B))) (x : EuclideanSpace ℝ (Fin d)) :
    ⟪nullSpaceBasisCLM B t, x⟫_ℝ = ⟪t, nullSpaceBasisAdjCLM B x⟫_ℝ := by
  let K := LinearMap.ker B.toEuclideanLin
  let b := stdOrthonormalBasis ℝ K
  let t' : EuclideanSpace ℝ (Fin (Module.finrank ℝ K)) := t
  let u : K := b.repr.symm t'
  let px : K := Submodule.orthogonalProjectionOnto (𝕜 := ℝ) K x
  change ⟪(u : EuclideanSpace ℝ (Fin d)), x⟫_ℝ = ⟪t', b.repr px⟫_ℝ
  have horth : ⟪(u : EuclideanSpace ℝ (Fin d)), x - (px : EuclideanSpace ℝ (Fin d))⟫_ℝ = 0 := by
    rw [real_inner_comm, Submodule.coe_orthogonalProjectionOnto_apply (𝕜 := ℝ) K x]
    have hstar : ⟪x - K.starProjection x, (u : EuclideanSpace ℝ (Fin d))⟫_ℝ = 0 :=
      Submodule.starProjection_inner_eq_zero x u u.2
    exact hstar
  have hsub : ⟪(u : EuclideanSpace ℝ (Fin d)), x - (px : EuclideanSpace ℝ (Fin d))⟫_ℝ =
      ⟪(u : EuclideanSpace ℝ (Fin d)), x⟫_ℝ -
        ⟪(u : EuclideanSpace ℝ (Fin d)), (px : EuclideanSpace ℝ (Fin d))⟫_ℝ :=
    inner_sub_right _ _ _
  have hcoe : ⟪(u : EuclideanSpace ℝ (Fin d)), (px : EuclideanSpace ℝ (Fin d))⟫_ℝ = ⟪u, px⟫_ℝ := rfl
  have hproj : ⟪(u : EuclideanSpace ℝ (Fin d)), x⟫_ℝ = ⟪u, px⟫_ℝ := by linarith
  rw [hproj, ← b.repr.inner_map_map u, b.repr.apply_symm_apply]

/-- Left inverse property `E^\top (E t) = t`. -/
@[simp] theorem nullSpaceBasisAdjCLM_comp_self {p d : ℕ} (B : Matrix (Fin p) (Fin d) ℝ)
    (t : EuclideanSpace ℝ (Fin (nullDim B))) :
    nullSpaceBasisAdjCLM B (nullSpaceBasisCLM B t) = t := by
  let K := LinearMap.ker B.toEuclideanLin
  let b := stdOrthonormalBasis ℝ K
  let t' : EuclideanSpace ℝ (Fin (Module.finrank ℝ K)) := t
  let u : K := b.repr.symm t'
  change b.repr (Submodule.orthogonalProjectionOnto (𝕜 := ℝ) K (u : EuclideanSpace ℝ (Fin d))) = t'
  have hp : Submodule.orthogonalProjectionOnto (𝕜 := ℝ) K (u : EuclideanSpace ℝ (Fin d)) = u := by
    ext1; rw [Submodule.coe_orthogonalProjectionOnto_apply (𝕜 := ℝ)]
    exact Submodule.eq_starProjection_of_mem_of_inner_eq_zero (𝕜 := ℝ) u.2 (fun _ _ ↦ by simp)
  rw [hp, b.repr.apply_symm_apply]

/-- Range characterization `\mathrm{range}(E) = \ker B` (`main.tex:319`). -/
theorem range_nullSpaceBasisCLM {p d : ℕ} (B : Matrix (Fin p) (Fin d) ℝ) :
    Set.range (nullSpaceBasisCLM B) =
      (LinearMap.ker B.toEuclideanLin : Set (EuclideanSpace ℝ (Fin d))) := by
  let K := LinearMap.ker B.toEuclideanLin
  let b := stdOrthonormalBasis ℝ K
  ext x; simp only [Set.mem_range, SetLike.mem_coe]
  refine ⟨fun ⟨t, ht⟩ ↦ ht ▸ (b.repr.symm t).2, fun hx ↦ ⟨b.repr ⟨x, hx⟩, ?_⟩⟩
  change ((b.repr.symm (b.repr ⟨x, hx⟩) : K) : EuclideanSpace ℝ (Fin d)) = x; simp

/-- Every image vector `E t` lies in `\ker B` (`B (E t) = 0`). -/
@[simp] theorem nullSpaceBasisCLM_mem_ker {p d : ℕ} (B : Matrix (Fin p) (Fin d) ℝ)
    (t : EuclideanSpace ℝ (Fin (nullDim B))) :
    B.toEuclideanLin (nullSpaceBasisCLM B t) = 0 :=
  ((stdOrthonormalBasis ℝ (LinearMap.ker B.toEuclideanLin)).repr.symm t).2

/-- Block-diagonal lifted null-space operator `\mathbf{E} = I_m \otimes E` (`main.tex:336`). -/
noncomputable def liftedNullSpaceCLM (m : ℕ) {p d : ℕ} (B : Matrix (Fin p) (Fin d) ℝ) :
    StackedVec m (nullDim B) →L[ℝ] StackedVec m d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun t ↦ stackVec fun i ↦ nullSpaceBasisCLM B (unstackVec t i)
      map_add' := fun s t ↦ by
        ext ⟨i, j⟩
        change (nullSpaceBasisCLM B (unstackVec (s + t) i)).ofLp j =
          (nullSpaceBasisCLM B (unstackVec s i)).ofLp j +
            (nullSpaceBasisCLM B (unstackVec t i)).ofLp j
        rw [unstackVec_add, map_add]; rfl
      map_smul' := fun c t ↦ by
        ext ⟨i, j⟩
        change (nullSpaceBasisCLM B (unstackVec (c • t) i)).ofLp j =
          c * (nullSpaceBasisCLM B (unstackVec t i)).ofLp j
        rw [unstackVec_smul, map_smul]; rfl }

/-- Hilbert adjoint `\mathbf{E}^\top = I_m \otimes E^\top` of `liftedNullSpaceCLM m B`. -/
noncomputable def liftedNullSpaceAdjCLM (m : ℕ) {p d : ℕ} (B : Matrix (Fin p) (Fin d) ℝ) :
    StackedVec m d →L[ℝ] StackedVec m (nullDim B) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ stackVec fun i ↦ nullSpaceBasisAdjCLM B (unstackVec x i)
      map_add' := fun x y ↦ by
        ext ⟨i, j⟩
        change (nullSpaceBasisAdjCLM B (unstackVec (x + y) i)).ofLp j =
          (nullSpaceBasisAdjCLM B (unstackVec x i)).ofLp j +
            (nullSpaceBasisAdjCLM B (unstackVec y i)).ofLp j
        rw [unstackVec_add, map_add]; rfl
      map_smul' := fun c x ↦ by
        ext ⟨i, j⟩
        change (nullSpaceBasisAdjCLM B (unstackVec (c • x) i)).ofLp j =
          c * (nullSpaceBasisAdjCLM B (unstackVec x i)).ofLp j
        rw [unstackVec_smul, map_smul]; rfl }

@[simp] theorem unstackVec_liftedNullSpaceCLM (m : ℕ) {p d : ℕ} (B : Matrix (Fin p) (Fin d) ℝ)
    (t : StackedVec m (nullDim B)) (i : Fin m) :
    unstackVec (liftedNullSpaceCLM m B t) i = nullSpaceBasisCLM B (unstackVec t i) := by
  ext j; simp [liftedNullSpaceCLM]

@[simp] theorem unstackVec_liftedNullSpaceAdjCLM (m : ℕ) {p d : ℕ} (B : Matrix (Fin p) (Fin d) ℝ)
    (x : StackedVec m d) (i : Fin m) :
    unstackVec (liftedNullSpaceAdjCLM m B x) i = nullSpaceBasisAdjCLM B (unstackVec x i) := by
  ext j; simp [liftedNullSpaceAdjCLM]

theorem liftedNullSpaceCLM_apply (m : ℕ) {p d : ℕ} (B : Matrix (Fin p) (Fin d) ℝ)
    (t : StackedVec m (nullDim B)) :
    liftedNullSpaceCLM m B t = stackVec fun i ↦ nullSpaceBasisCLM B (unstackVec t i) := by
  ext ⟨i, j⟩; rfl

theorem liftedNullSpaceAdjCLM_apply (m : ℕ) {p d : ℕ} (B : Matrix (Fin p) (Fin d) ℝ)
    (x : StackedVec m d) :
    liftedNullSpaceAdjCLM m B x = stackVec fun i ↦ nullSpaceBasisAdjCLM B (unstackVec x i) := by
  ext ⟨i, j⟩; rfl

/-- `liftedNullSpaceCLM m B` is a linear isometry (`‖\mathbf{E} \mathbf{t}‖ = ‖\mathbf{t}‖`). -/
theorem liftedNullSpaceCLM_isometry (m : ℕ) {p d : ℕ} (B : Matrix (Fin p) (Fin d) ℝ)
    (t : StackedVec m (nullDim B)) :
    ‖liftedNullSpaceCLM m B t‖ = ‖t‖ := by
  have hsq : ‖liftedNullSpaceCLM m B t‖ ^ 2 = ‖t‖ ^ 2 := by
    rw [norm_sq_eq_sum_unstackVec, norm_sq_eq_sum_unstackVec]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [unstackVec_liftedNullSpaceCLM, nullSpaceBasisCLM_isometry]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq

/-- Hilbert adjoint identity `⟪\mathbf{E} \mathbf{t}, \mathbf{x}⟫_ℝ =
⟪\mathbf{t}, \mathbf{E}^\top \mathbf{x}⟫_ℝ`. -/
theorem inner_liftedNullSpaceCLM (m : ℕ) {p d : ℕ} (B : Matrix (Fin p) (Fin d) ℝ)
    (t : StackedVec m (nullDim B)) (x : StackedVec m d) :
    ⟪liftedNullSpaceCLM m B t, x⟫_ℝ = ⟪t, liftedNullSpaceAdjCLM m B x⟫_ℝ := by
  rw [inner_eq_sum_unstackVec, inner_eq_sum_unstackVec]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [unstackVec_liftedNullSpaceCLM, unstackVec_liftedNullSpaceAdjCLM, inner_nullSpaceBasisCLM]

/-- Left inverse property `\mathbf{E}^\top (\mathbf{E} \mathbf{t}) = \mathbf{t}`. -/
@[simp] theorem liftedNullSpaceAdjCLM_comp_self (m : ℕ) {p d : ℕ} (B : Matrix (Fin p) (Fin d) ℝ)
    (t : StackedVec m (nullDim B)) :
    liftedNullSpaceAdjCLM m B (liftedNullSpaceCLM m B t) = t := by
  rw [← stackVec_unstackVec (liftedNullSpaceAdjCLM m B _), ← stackVec_unstackVec t]
  congr 1; funext i; simp

/-- Range characterization `\mathrm{range}(\mathbf{E}) =
\{\mathbf{x} \mid \mathbf{B}\mathbf{x} = 0\}`. -/
theorem range_liftedNullSpaceCLM (m : ℕ) {p d : ℕ} (B : Matrix (Fin p) (Fin d) ℝ) :
    Set.range (liftedNullSpaceCLM m B) =
      {x : StackedVec m d | (constraintMatrix m B).toEuclideanLin x = 0} := by
  ext x
  simp only [Set.mem_range, Set.mem_ofPred_eq, constraintMatrix_toEuclideanLin_eq_zero_iff]
  constructor
  · rintro ⟨t, rfl⟩ i
    rw [unstackVec_liftedNullSpaceCLM, nullSpaceBasisCLM_mem_ker]
  · intro hall
    have hex : ∀ i : Fin m, ∃ ti : EuclideanSpace ℝ (Fin (nullDim B)),
        nullSpaceBasisCLM B ti = unstackVec x i := fun i ↦ by
      have hmem : unstackVec x i ∈
          (LinearMap.ker B.toEuclideanLin : Set (EuclideanSpace ℝ (Fin d))) := hall i
      rwa [← range_nullSpaceBasisCLM B] at hmem
    choose t ht using hex
    refine ⟨stackVec t, ?_⟩
    rw [← stackVec_unstackVec (liftedNullSpaceCLM m B (stackVec t)), ← stackVec_unstackVec x]
    congr 1; funext i; simp [ht i]

/-- Intertwining of consensus operators: `\mathbf{W}_d (\mathbf{E} \mathbf{t}) =
\mathbf{E} (\mathbf{W}_t \mathbf{t})` (`main.tex:326`). -/
theorem commMatrix_liftedNullSpaceCLM {m p d : ℕ} (W : Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin p) (Fin d) ℝ) (t : StackedVec m (nullDim B)) :
    (commMatrix W d).toEuclideanLin (liftedNullSpaceCLM m B t) =
      liftedNullSpaceCLM m B ((commMatrix W (nullDim B)).toEuclideanLin t) := by
  rw [← stackVec_unstackVec ((commMatrix W d).toEuclideanLin _)]
  conv_rhs => rw [← stackVec_unstackVec (liftedNullSpaceCLM m B _)]
  congr 1; funext i
  rw [unstackVec_commMatrix_toEuclideanLin, unstackVec_liftedNullSpaceCLM,
    unstackVec_commMatrix_toEuclideanLin, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [unstackVec_liftedNullSpaceCLM, map_smul]

end NullSpaceBasis

/-! ### 2. Reduced Local Objectives `h_i(t) = f_i(E t)` and Improved Conditioning -/

section ReducedObjectives

/-- Reduced local objective `h_i(t) = f_i(E t)` on `\mathbb{R}^{d_t}` (`main.tex:320`). -/
noncomputable def reducedLocalObj {m p d : ℕ} (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (B : Matrix (Fin p) (Fin d) ℝ) (i : Fin m) :
    EuclideanSpace ℝ (Fin (nullDim B)) → ℝ :=
  Optimization.reducedObj (f i) (nullSpaceBasisCLM B)

theorem reducedLocalObj_def {m p d : ℕ} (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (B : Matrix (Fin p) (Fin d) ℝ) (i : Fin m) :
    reducedLocalObj f B i = Optimization.reducedObj (f i) (nullSpaceBasisCLM B) := by rfl

/-- Reduced local gradient `\nabla h_i(t) = E^\top \nabla f_i(E t)`. -/
noncomputable def reducedLocalGrad {m p d : ℕ}
    (g : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (B : Matrix (Fin p) (Fin d) ℝ) (i : Fin m)
    (t : EuclideanSpace ℝ (Fin (nullDim B))) : EuclideanSpace ℝ (Fin (nullDim B)) :=
  nullSpaceBasisAdjCLM B (g i (nullSpaceBasisCLM B t))

theorem reducedLocalGrad_def {m p d : ℕ}
    (g : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (B : Matrix (Fin p) (Fin d) ℝ) (i : Fin m)
    (t : EuclideanSpace ℝ (Fin (nullDim B))) :
    reducedLocalGrad g B i t = nullSpaceBasisAdjCLM B (g i (nullSpaceBasisCLM B t)) := by rfl

/-- Reduced global objective `H(\mathbf{t}) = F(\mathbf{E}\mathbf{t})` (`main.tex:322`). -/
noncomputable def reducedLiftedObj {m p d : ℕ} (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (B : Matrix (Fin p) (Fin d) ℝ) : StackedVec m (nullDim B) → ℝ :=
  Optimization.reducedObj (liftedObj f) (liftedNullSpaceCLM m B)

/-- Reduced global gradient `\nabla H(\mathbf{t}) =
\mathbf{E}^\top \nabla F(\mathbf{E}\mathbf{t})`. -/
noncomputable def reducedLiftedGrad {m p d : ℕ}
    (g : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (B : Matrix (Fin p) (Fin d) ℝ) (t : StackedVec m (nullDim B)) : StackedVec m (nullDim B) :=
  liftedNullSpaceAdjCLM m B (liftedGrad g (liftedNullSpaceCLM m B t))

/-- Separable decomposition `H(\mathbf{t}) = \sum_{i=1}^m h_i(t_i)` (`main.tex:322`). -/
theorem reducedLiftedObj_eq_sum {m p d : ℕ} (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (B : Matrix (Fin p) (Fin d) ℝ) (t : StackedVec m (nullDim B)) :
    reducedLiftedObj f B t = ∑ i : Fin m, reducedLocalObj f B i (unstackVec t i) := by
  simp [reducedLiftedObj, liftedObj_def, reducedLocalObj]

/-- Separable gradient decomposition `\nabla H(\mathbf{t}) =
\mathrm{col}(\nabla h_1(t_1), \dots, \nabla h_m(t_m))`. -/
theorem reducedLiftedGrad_eq_liftedGrad {m p d : ℕ}
    (g : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (B : Matrix (Fin p) (Fin d) ℝ) :
    reducedLiftedGrad g B = liftedGrad (reducedLocalGrad g B) := by
  funext t
  rw [← stackVec_unstackVec (reducedLiftedGrad g B t), liftedGrad_def]
  congr 1

/-- `h_i(t) = f_i(E t)` preserves `\mu`-strong convexity (`main.tex:340–341`). -/
theorem reducedLocalObj_strongConvexOn {m p d : ℕ} {μ : ℝ}
    {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} (B : Matrix (Fin p) (Fin d) ℝ) (i : Fin m)
    (hconv : StrongConvexOn Set.univ μ (f i)) :
    StrongConvexOn Set.univ μ (reducedLocalObj f B i) :=
  Optimization.strongConvexOn_reducedObj (nullSpaceBasisCLM_isometry B) hconv

/-- `h_i(t) = f_i(E t)` preserves `L`-Lipschitz smoothness (`main.tex:340–341`). -/
theorem reducedLocalObj_hasLipschitzGrad {m p d : ℕ} {L : ℝ}
    {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (B : Matrix (Fin p) (Fin d) ℝ) (i : Fin m)
    (hsmooth : TauCeti.HasLipschitzGrad L (f i) (g i)) :
    TauCeti.HasLipschitzGrad L (reducedLocalObj f B i) (reducedLocalGrad g B i) :=
  Optimization.hasLipschitzGrad_reducedObj (nullSpaceBasisCLM_isometry B)
    (inner_nullSpaceBasisCLM B) hsmooth

/-- Reduced global objective `H(\mathbf{t})` is `\mu_t`-strongly convex when each `h_i` is. -/
theorem reducedLiftedObj_strongConvexOn {m p d : ℕ} {μt : ℝ}
    {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {B : Matrix (Fin p) (Fin d) ℝ}
    (hconv : ∀ i : Fin m, StrongConvexOn Set.univ μt (reducedLocalObj f B i)) :
    StrongConvexOn Set.univ μt (reducedLiftedObj f B) := by
  rw [show reducedLiftedObj f B = liftedObj (reducedLocalObj f B) from
    funext (reducedLiftedObj_eq_sum f B)]
  exact liftedObj_strongConvexOn hconv

/-- Reduced global objective `H(\mathbf{t})` is `L_t`-smooth when each `(h_i, \nabla h_i)` is. -/
theorem reducedLiftedObj_hasLipschitzGrad {m p d : ℕ} {Lt : ℝ} (hLt : 0 ≤ Lt)
    {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {B : Matrix (Fin p) (Fin d) ℝ}
    (hsmooth : ∀ i : Fin m,
      TauCeti.HasLipschitzGrad Lt (reducedLocalObj f B i) (reducedLocalGrad g B i)) :
    TauCeti.HasLipschitzGrad Lt (reducedLiftedObj f B) (reducedLiftedGrad g B) := by
  rw [show reducedLiftedObj f B = liftedObj (reducedLocalObj f B) from
    funext (reducedLiftedObj_eq_sum f B), reducedLiftedGrad_eq_liftedGrad]
  exact liftedObj_hasLipschitzGrad hLt hsmooth

/-- Improved conditioning `L_t / \mu_t \le L / \mu` from `\mu \le \mu_t` and `L_t \le L`
(`main.tex:340–341`). -/
theorem reduced_cond_le {μ L μt Lt : ℝ} (hμ : 0 < μ) (hμ_le : μ ≤ μt) (hLt_le : Lt ≤ L)
    (hμtLt : μt ≤ Lt) :
    Lt / μt ≤ L / μ := by
  have hμt : 0 < μt := hμ.trans_le hμ_le
  have hL_nn : 0 ≤ L := ((hμt.trans_le hμtLt).trans_le hLt_le).le
  exact (div_le_div_of_nonneg_right hLt_le hμt.le).trans (div_le_div_of_nonneg_left hL_nn hμ hμ_le)

/-- Quadratic form sandwich on `\ker B`:
`\mu \|w\|^2 \le \langle E w, H (E w) \rangle \le L \|w\|^2` (`main.tex:342–344`). -/
theorem hessian_reduced_quadratic_bounds {p d : ℕ} (B : Matrix (Fin p) (Fin d) ℝ)
    (H : Matrix (Fin d) (Fin d) ℝ) {μ L : ℝ}
    (hquad : ∀ v : EuclideanSpace ℝ (Fin d),
      μ * ‖v‖ ^ 2 ≤ ⟪v, H.toEuclideanLin v⟫_ℝ ∧ ⟪v, H.toEuclideanLin v⟫_ℝ ≤ L * ‖v‖ ^ 2)
    (w : EuclideanSpace ℝ (Fin (nullDim B))) :
    μ * ‖w‖ ^ 2 ≤ ⟪nullSpaceBasisCLM B w, H.toEuclideanLin (nullSpaceBasisCLM B w)⟫_ℝ ∧
      ⟪nullSpaceBasisCLM B w, H.toEuclideanLin (nullSpaceBasisCLM B w)⟫_ℝ ≤ L * ‖w‖ ^ 2 := by
  have h := hquad (nullSpaceBasisCLM B w)
  rwa [nullSpaceBasisCLM_isometry] at h

/-- Symmetry of the reduced Hessian operator `w \mapsto E^\top H (E w)` (`main.tex:343`). -/
theorem isSymmetric_reducedHessian {p d : ℕ} (B : Matrix (Fin p) (Fin d) ℝ)
    {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsSymm) :
    LinearMap.IsSymmetric
      ((nullSpaceBasisAdjCLM B).toLinearMap.comp
        (H.toEuclideanLin.comp (nullSpaceBasisCLM B).toLinearMap)) := by
  intro u v
  simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
  calc ⟪nullSpaceBasisAdjCLM B (H.toEuclideanLin (nullSpaceBasisCLM B u)), v⟫_ℝ
      = ⟪v, nullSpaceBasisAdjCLM B (H.toEuclideanLin (nullSpaceBasisCLM B u))⟫_ℝ :=
          real_inner_comm v (nullSpaceBasisAdjCLM B (H.toEuclideanLin (nullSpaceBasisCLM B u)))
    _ = ⟪nullSpaceBasisCLM B v, H.toEuclideanLin (nullSpaceBasisCLM B u)⟫_ℝ :=
          (inner_nullSpaceBasisCLM B v (H.toEuclideanLin (nullSpaceBasisCLM B u))).symm
    _ = ⟪H.toEuclideanLin (nullSpaceBasisCLM B v), nullSpaceBasisCLM B u⟫_ℝ :=
          (isSymmetric_toEuclideanLin_iff.mpr hH (nullSpaceBasisCLM B v)
            (nullSpaceBasisCLM B u)).symm
    _ = ⟪nullSpaceBasisCLM B u, H.toEuclideanLin (nullSpaceBasisCLM B v)⟫_ℝ :=
          real_inner_comm (nullSpaceBasisCLM B u) (H.toEuclideanLin (nullSpaceBasisCLM B v))
    _ = ⟪u, nullSpaceBasisAdjCLM B (H.toEuclideanLin (nullSpaceBasisCLM B v))⟫_ℝ :=
          inner_nullSpaceBasisCLM B u (H.toEuclideanLin (nullSpaceBasisCLM B v))

/-- Equivalence between the reduced consensus problem (`main.tex:324–327`) and the
original problem (Eq. (1)). -/
theorem locallyDual_problem_equiv_initial {m p d : ℕ} (hm : 0 < m) {G : SimpleGraph (Fin m)}
    {W : Matrix (Fin m) (Fin m) ℝ} (hW : IsMixingMatrix G W) (B : Matrix (Fin p) (Fin d) ℝ)
    (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (t : StackedVec m (nullDim B)) :
    ((commMatrix W (nullDim B)).toEuclideanLin t = 0 ∧
      IsMinOn (reducedLiftedObj f B)
        {s : StackedVec m (nullDim B) | (commMatrix W (nullDim B)).toEuclideanLin s = 0} t) ↔
    ∃ x₀ : EuclideanSpace ℝ (Fin d),
      liftedNullSpaceCLM m B t = stackVec (fun _ ↦ x₀) ∧
      B.toEuclideanLin x₀ = 0 ∧
      IsMinOn (fun u : EuclideanSpace ℝ (Fin d) ↦ ∑ i : Fin m, f i u)
        {u : EuclideanSpace ℝ (Fin d) | B.toEuclideanLin u = 0} x₀ := by
  rw [← lifted_problem_equiv_initial hm hW B f (liftedNullSpaceCLM m B t)]
  have hcons : (constraintMatrix m B).toEuclideanLin (liftedNullSpaceCLM m B t) = 0 := by
    change liftedNullSpaceCLM m B t ∈
      {x : StackedVec m d | (constraintMatrix m B).toEuclideanLin x = 0}
    rw [← range_liftedNullSpaceCLM m B]; exact ⟨t, rfl⟩
  have hcomm_iff : ∀ s : StackedVec m (nullDim B),
      (commMatrix W d).toEuclideanLin (liftedNullSpaceCLM m B s) = 0 ↔
        (commMatrix W (nullDim B)).toEuclideanLin s = 0 := fun s ↦ by
    rw [commMatrix_liftedNullSpaceCLM]
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, map_zero]⟩
    simpa [liftedNullSpaceAdjCLM_comp_self] using congrArg (liftedNullSpaceAdjCLM m B) h
  refine ⟨fun ⟨ht_comm, ht_min⟩ ↦ ⟨(hcomm_iff t).2 ht_comm, hcons, fun z ⟨hz_comm, hz_cons⟩ ↦ ?_⟩,
    fun ⟨hx_comm, _, hx_min⟩ ↦ ⟨(hcomm_iff t).1 hx_comm, fun s hs_comm ↦ ?_⟩⟩
  · have hz_mem : z ∈ Set.range (liftedNullSpaceCLM m B) := by
      rw [range_liftedNullSpaceCLM m B]; exact hz_cons
    obtain ⟨s, rfl⟩ := hz_mem
    exact ht_min ((hcomm_iff s).1 hz_comm)
  · refine hx_min ⟨(hcomm_iff s).2 hs_comm, ?_⟩
    change liftedNullSpaceCLM m B s ∈
      {x : StackedVec m d | (constraintMatrix m B).toEuclideanLin x = 0}
    rw [← range_liftedNullSpaceCLM m B]; exact ⟨s, rfl⟩

end ReducedObjectives

/-! ### 3. Constrained Conjugate Identity and Locally Dual FGM (`main.tex:312–316`, `329–376`) -/

section LocallyDualFGM

/-- Affinely constrained conjugate identity `F^*_{[\mathbf{B}\mathbf{x}=0]}(\mathbf{E}\mathbf{z}) =
H^*(\mathbf{z})` (`main.tex:316`, `361`). -/
theorem locallyDual_constrainedConj_eq {m p d : ℕ}
    (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (B : Matrix (Fin p) (Fin d) ℝ)
    (z : StackedVec m (nullDim B)) :
    Optimization.constrainedConjReal (liftedObj f)
        {x : StackedVec m d | (constraintMatrix m B).toEuclideanLin x = 0}
        (liftedNullSpaceCLM m B z) =
      Optimization.fenchelConjReal (reducedLiftedObj f B) z := by
  rw [← range_liftedNullSpaceCLM m B]
  exact (Optimization.fenchelConjReal_reducedObj_eq_constrainedConjReal_range (liftedObj f)
    (liftedNullSpaceCLM_isometry m B) (inner_liftedNullSpaceCLM m B) z).symm

/-- Locally dual objective `\Phi_{\mathrm{loc}}(\mathbf{z}) = H^*(\mathbf{W}_t^\top \mathbf{z})`
(`main.tex:331`). -/
noncomputable def locallyDualObj {m p d : ℕ} (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (B : Matrix (Fin p) (Fin d) ℝ) (W : Matrix (Fin m) (Fin m) ℝ)
    (z : StackedVec m (nullDim B)) : ℝ :=
  Optimization.compositeDualObj (reducedLiftedObj f B)
    (commMatrix W (nullDim B)).toEuclideanLin.toContinuousLinearMap z

theorem locallyDualObj_def {m p d : ℕ} (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (B : Matrix (Fin p) (Fin d) ℝ) (W : Matrix (Fin m) (Fin m) ℝ)
    (z : StackedVec m (nullDim B)) :
    locallyDualObj f B W z = Optimization.compositeDualObj (reducedLiftedObj f B)
      (commMatrix W (nullDim B)).toEuclideanLin.toContinuousLinearMap z := by rfl

/-- Locally dual gradient `\nabla \Phi_{\mathrm{loc}}(\mathbf{z}) =
\mathbf{W}_t \arg\max_{\mathbf{t}} \{\langle \mathbf{W}_t^\top \mathbf{z}, \mathbf{t} \rangle -
F(\mathbf{E}\mathbf{t})\}` (`main.tex:334–337`). -/
noncomputable def locallyDualGrad {m p d : ℕ} (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (B : Matrix (Fin p) (Fin d) ℝ) (W : Matrix (Fin m) (Fin m) ℝ)
    (z : StackedVec m (nullDim B)) : StackedVec m (nullDim B) :=
  let _ := g
  Optimization.compositeDualGrad (reducedLiftedObj f B)
    (commMatrix W (nullDim B)).toEuclideanLin.toContinuousLinearMap
    (commMatrix W (nullDim B)).toEuclideanLin.toContinuousLinearMap z

theorem locallyDualGrad_def {m p d : ℕ} (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (B : Matrix (Fin p) (Fin d) ℝ) (W : Matrix (Fin m) (Fin m) ℝ)
    (z : StackedVec m (nullDim B)) :
    locallyDualGrad f g B W z = Optimization.compositeDualGrad (reducedLiftedObj f B)
      (commMatrix W (nullDim B)).toEuclideanLin.toContinuousLinearMap
      (commMatrix W (nullDim B)).toEuclideanLin.toContinuousLinearMap z := by rfl

/-- `k`-th dual iterate `\mathbf{z}^k` of Locally Dual FGM initialized at `0`. -/
noncomputable def locallyDualIter {m p d : ℕ} (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (B : Matrix (Fin p) (Fin d) ℝ) (W : Matrix (Fin m) (Fin m) ℝ)
    (η β : ℝ) (k : ℕ) : StackedVec m (nullDim B) :=
  (Optimization.dualFGMIter η β (locallyDualGrad f g B W) 0 k).cur

theorem locallyDualIter_def {m p d : ℕ} (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (B : Matrix (Fin p) (Fin d) ℝ) (W : Matrix (Fin m) (Fin m) ℝ)
    (η β : ℝ) (k : ℕ) :
    locallyDualIter f g B W η β k =
      (Optimization.dualFGMIter η β (locallyDualGrad f g B W) 0 k).cur := by rfl

/-- Primal recovery `\mathbf{x}(\mathbf{z}) = \mathbf{E} \nabla H^*(\mathbf{W}_t^\top \mathbf{z})`
at dual variable `\mathbf{z}`. -/
noncomputable def locallyDualPrimal {m p d : ℕ} (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (B : Matrix (Fin p) (Fin d) ℝ) (W : Matrix (Fin m) (Fin m) ℝ)
    (z : StackedVec m (nullDim B)) : StackedVec m d :=
  liftedNullSpaceCLM m B (Optimization.dualPrimalMap (reducedLiftedObj f B)
    ((commMatrix W (nullDim B)).toEuclideanLin z))

theorem locallyDualPrimal_def {m p d : ℕ} (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (B : Matrix (Fin p) (Fin d) ℝ) (W : Matrix (Fin m) (Fin m) ℝ)
    (z : StackedVec m (nullDim B)) :
    locallyDualPrimal f B W z = liftedNullSpaceCLM m B (Optimization.dualPrimalMap
      (reducedLiftedObj f B) ((commMatrix W (nullDim B)).toEuclideanLin z)) := by rfl

private lemma isSymm_commMatrix {m : ℕ} {W : Matrix (Fin m) (Fin m) ℝ} (hW : W.IsSymm) (k : ℕ) :
    (commMatrix W k).IsSymm := by
  rw [commMatrix_def, IsSymm, ← kroneckerMap_transpose, transpose_one, hW]

private lemma inner_commMatrix_toEuclideanLin {m : ℕ} {W : Matrix (Fin m) (Fin m) ℝ}
    (hW : W.IsSymm) (k : ℕ) (x y : StackedVec m k) :
    ⟪(commMatrix W k).toEuclideanLin x, y⟫_ℝ = ⟪x, (commMatrix W k).toEuclideanLin y⟫_ℝ :=
  isSymmetric_toEuclideanLin_iff.mpr (isSymm_commMatrix hW k) x y

private def colSlice {m k : ℕ} (z : StackedVec m k) (j : Fin k) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i : Fin m ↦ z.ofLp (i, j)

private lemma norm_sq_eq_sum_colSlice {m k : ℕ} (z : StackedVec m k) :
    ‖z‖ ^ 2 = ∑ j : Fin k, ‖colSlice z j‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [EuclideanSpace.norm_sq_eq]; rfl

private lemma colSlice_commMatrix {m k : ℕ} (W : Matrix (Fin m) (Fin m) ℝ)
    (z : StackedVec m k) (j : Fin k) :
    colSlice ((commMatrix W k).toEuclideanLin z) j = W.toEuclideanLin (colSlice z j) := by
  ext i
  have hi := congrFun (congrArg WithLp.ofLp (unstackVec_commMatrix_toEuclideanLin W z i)) j
  have h1 : (colSlice ((commMatrix W k).toEuclideanLin z) j).ofLp i =
      (∑ r : Fin m, W i r • unstackVec z r).ofLp j := hi
  rw [h1, ofLp_toEuclideanLin_apply]
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, mulVec, dotProduct]
  rfl

private lemma norm_commMatrix_toEuclideanLin_sq_le {m : ℕ} {W : Matrix (Fin m) (Fin m) ℝ}
    (hW : W.PosSemidef) (k : ℕ) (z : StackedVec m k) :
    ‖(commMatrix W k).toEuclideanLin z‖ ^ 2 ≤
      symmMaxEig W hW.isHermitian.isSymm ^ 2 * ‖z‖ ^ 2 := by
  rw [norm_sq_eq_sum_colSlice, norm_sq_eq_sum_colSlice, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦ by
    rw [colSlice_commMatrix]; exact norm_toEuclideanLin_sq_le_symmMaxEig_sq hW (colSlice z j)

private lemma symmMinPosEig_sq_mul_norm_sq_le_of_mem_range_commMatrix {m : ℕ}
    {W : Matrix (Fin m) (Fin m) ℝ} (hW : W.PosSemidef) (k : ℕ) {y : StackedVec m k}
    (hy : y ∈ LinearMap.range (commMatrix W k).toEuclideanLin) :
    symmMinPosEig W hW.isHermitian.isSymm ^ 2 * ‖y‖ ^ 2 ≤
      ‖(commMatrix W k).toEuclideanLin y‖ ^ 2 := by
  obtain ⟨x, rfl⟩ := hy
  rw [norm_sq_eq_sum_colSlice, norm_sq_eq_sum_colSlice, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦ by
    rw [colSlice_commMatrix W ((commMatrix W k).toEuclideanLin x) j, colSlice_commMatrix W x j]
    exact symmMinPosEig_sq_mul_norm_sq_le_of_mem_range hW ⟨colSlice x j, rfl⟩

/-- `B`-independent smoothness `(\lambda_{\max}(W)^2 / \mu_t)` of `locallyDualObj f B W` on
`Set.univ` (`main.tex:361`). -/
theorem locallyDualObj_hasLipschitzGrad {m p d : ℕ} {μt Lt : ℝ} (hμt : 0 < μt) (hμtLt : μt ≤ Lt)
    {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (B : Matrix (Fin p) (Fin d) ℝ) {W : Matrix (Fin m) (Fin m) ℝ} (hW : W.PosSemidef)
    (hconv : ∀ i : Fin m, StrongConvexOn Set.univ μt (reducedLocalObj f B i))
    (hsmooth : ∀ i : Fin m,
      TauCeti.HasLipschitzGrad Lt (reducedLocalObj f B i) (reducedLocalGrad g B i)) :
    TauCeti.HasLipschitzGrad (symmMaxEig W hW.isHermitian.isSymm ^ 2 / μt)
      (locallyDualObj f B W) (locallyDualGrad f g B W) :=
  Optimization.hasLipschitzGrad_compositeDualObj hμt (sq_nonneg _)
    (reducedLiftedObj_strongConvexOn hconv)
    (reducedLiftedObj_hasLipschitzGrad (hμt.trans_le hμtLt).le hsmooth)
    (inner_commMatrix_toEuclideanLin hW.isHermitian.isSymm (nullDim B))
    (norm_commMatrix_toEuclideanLin_sq_le hW (nullDim B))

/-- `B`-independent restricted strong convexity `(\lambda_{\min}^+(W)^2 / L_t)` of
`locallyDualObj f B W` on `\mathrm{range}(\mathbf{W}_t)` (`main.tex:361`). -/
theorem locallyDualObj_strongConvexOn {m p d : ℕ} {μt Lt : ℝ} (hμt : 0 < μt) (hμtLt : μt ≤ Lt)
    {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (B : Matrix (Fin p) (Fin d) ℝ) {W : Matrix (Fin m) (Fin m) ℝ} (hW : W.PosSemidef)
    (hconv : ∀ i : Fin m, StrongConvexOn Set.univ μt (reducedLocalObj f B i))
    (hsmooth : ∀ i : Fin m,
      TauCeti.HasLipschitzGrad Lt (reducedLocalObj f B i) (reducedLocalGrad g B i)) :
    StrongConvexOn
      (LinearMap.range (commMatrix W (nullDim B)).toEuclideanLin :
        Set (StackedVec m (nullDim B)))
      (symmMinPosEig W hW.isHermitian.isSymm ^ 2 / Lt)
      (locallyDualObj f B W) :=
  Optimization.strongConvexOn_compositeDualObj hμt hμtLt
    (reducedLiftedObj_strongConvexOn hconv)
    (reducedLiftedObj_hasLipschitzGrad (hμt.trans_le hμtLt).le hsmooth)
    fun _ hy ↦ symmMinPosEig_sq_mul_norm_sq_le_of_mem_range_commMatrix hW (nullDim B) hy

/-- Existence of a dual minimizer `z^* \in \mathrm{range}(\mathbf{W}_t)`. -/
theorem exists_isMinOn_locallyDualObj {m p d : ℕ} (hm : 2 ≤ m)
    {G : SimpleGraph (Fin m)} {W : Matrix (Fin m) (Fin m) ℝ} (hW : IsMixingMatrix G W)
    {μt Lt : ℝ} (hμt : 0 < μt) (hμtLt : μt ≤ Lt)
    {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (B : Matrix (Fin p) (Fin d) ℝ)
    (hconv : ∀ i : Fin m, StrongConvexOn Set.univ μt (reducedLocalObj f B i))
    (hsmooth : ∀ i : Fin m,
      TauCeti.HasLipschitzGrad Lt (reducedLocalObj f B i) (reducedLocalGrad g B i)) :
    ∃ zStar : StackedVec m (nullDim B),
      zStar ∈ LinearMap.range (commMatrix W (nullDim B)).toEuclideanLin ∧
      IsMinOn (locallyDualObj f B W)
        (LinearMap.range (commMatrix W (nullDim B)).toEuclideanLin : Set _) zStar := by
  have hwMin := symmMinPosEig_pos_of_ne_zero hW.1 (isMixingMatrix_ne_zero_and_ker hm hW).1
  have hμALA : symmMinPosEig W hW.1.isHermitian.isSymm ^ 2 ≤
      symmMaxEig W hW.1.isHermitian.isSymm ^ 2 := by
    nlinarith [symmMinPosEig_le_symmMaxEig hW.1]
  let WT := (commMatrix W (nullDim B)).toEuclideanLin.toContinuousLinearMap
  let S : Submodule ℝ (StackedVec m (nullDim B)) := LinearMap.range WT.toLinearMap
  have hadj : ∀ x y, ⟪WT x, y⟫_ℝ = ⟪x, WT y⟫_ℝ :=
    inner_commMatrix_toEuclideanLin hW.1.isHermitian.isSymm (nullDim B)
  have hLA : ∀ x, ‖WT x‖ ^ 2 ≤ symmMaxEig W hW.1.isHermitian.isSymm ^ 2 * ‖x‖ ^ 2 :=
    norm_commMatrix_toEuclideanLin_sq_le hW.1 (nullDim B)
  have hSclosed : IsClosed (S : Set (StackedVec m (nullDim B))) := S.isClosed_of_finiteDimensional
  have hμA : ∀ y ∈ S, symmMinPosEig W hW.1.isHermitian.isSymm ^ 2 * ‖y‖ ^ 2 ≤ ‖WT y‖ ^ 2 :=
    fun _ hy ↦ symmMinPosEig_sq_mul_norm_sq_le_of_mem_range_commMatrix hW.1 (nullDim B) hy
  obtain ⟨zStar, hzStar, _⟩ :=
    Optimization.existsUnique_isMinOn_compositeDualObj (A := WT) hμt hμtLt
    (sq_pos_of_pos hwMin) hμALA (reducedLiftedObj_strongConvexOn hconv)
    (reducedLiftedObj_hasLipschitzGrad (hμt.trans_le hμtLt).le hsmooth)
    hadj hLA hSclosed hμA
  exact ⟨zStar, hzStar⟩

/-- Uniqueness of the dual minimizer in `\mathrm{range}(\mathbf{W}_t)`. -/
theorem isMinOn_locallyDualObj_unique {m p d : ℕ} (hm : 2 ≤ m)
    {G : SimpleGraph (Fin m)} {W : Matrix (Fin m) (Fin m) ℝ} (hW : IsMixingMatrix G W)
    {μt Lt : ℝ} (hμt : 0 < μt) (hμtLt : μt ≤ Lt)
    {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (B : Matrix (Fin p) (Fin d) ℝ)
    (hconv : ∀ i : Fin m, StrongConvexOn Set.univ μt (reducedLocalObj f B i))
    (hsmooth : ∀ i : Fin m,
      TauCeti.HasLipschitzGrad Lt (reducedLocalObj f B i) (reducedLocalGrad g B i))
    {z₁ z₂ : StackedVec m (nullDim B)}
    (hz₁S : z₁ ∈ LinearMap.range (commMatrix W (nullDim B)).toEuclideanLin)
    (hz₁Min : IsMinOn (locallyDualObj f B W)
      (LinearMap.range (commMatrix W (nullDim B)).toEuclideanLin : Set _) z₁)
    (hz₂S : z₂ ∈ LinearMap.range (commMatrix W (nullDim B)).toEuclideanLin)
    (hz₂Min : IsMinOn (locallyDualObj f B W)
      (LinearMap.range (commMatrix W (nullDim B)).toEuclideanLin : Set _) z₂) :
    z₁ = z₂ := by
  have hwMin := symmMinPosEig_pos_of_ne_zero hW.1 (isMixingMatrix_ne_zero_and_ker hm hW).1
  have hμALA : symmMinPosEig W hW.1.isHermitian.isSymm ^ 2 ≤
      symmMaxEig W hW.1.isHermitian.isSymm ^ 2 := by
    nlinarith [symmMinPosEig_le_symmMaxEig hW.1]
  let WT := (commMatrix W (nullDim B)).toEuclideanLin.toContinuousLinearMap
  let S : Submodule ℝ (StackedVec m (nullDim B)) := LinearMap.range WT.toLinearMap
  have hadj : ∀ x y, ⟪WT x, y⟫_ℝ = ⟪x, WT y⟫_ℝ :=
    inner_commMatrix_toEuclideanLin hW.1.isHermitian.isSymm (nullDim B)
  have hLA : ∀ x, ‖WT x‖ ^ 2 ≤ symmMaxEig W hW.1.isHermitian.isSymm ^ 2 * ‖x‖ ^ 2 :=
    norm_commMatrix_toEuclideanLin_sq_le hW.1 (nullDim B)
  have hSclosed : IsClosed (S : Set (StackedVec m (nullDim B))) := S.isClosed_of_finiteDimensional
  have hμA : ∀ y ∈ S, symmMinPosEig W hW.1.isHermitian.isSymm ^ 2 * ‖y‖ ^ 2 ≤ ‖WT y‖ ^ 2 :=
    fun _ hy ↦ symmMinPosEig_sq_mul_norm_sq_le_of_mem_range_commMatrix hW.1 (nullDim B) hy
  obtain ⟨_, _, huniq⟩ := Optimization.existsUnique_isMinOn_compositeDualObj (A := WT) hμt hμtLt
    (sq_pos_of_pos hwMin) hμALA (reducedLiftedObj_strongConvexOn hconv)
    (reducedLiftedObj_hasLipschitzGrad (hμt.trans_le hμtLt).le hsmooth)
    hadj hLA hSclosed hμA
  exact (huniq z₁ ⟨hz₁S, hz₁Min⟩).trans (huniq z₂ ⟨hz₂S, hz₂Min⟩).symm

private lemma one_sub_pow_mul_le_of_le_log {q δ Δ₀ : ℝ} {N : ℕ} (hq0 : 0 < q) (hq1 : q < 1)
    (hδ : 0 < δ) (hΔ₀ : 0 < Δ₀) (hN : (1 / q) * Real.log (Δ₀ / δ) ≤ (N : ℝ)) :
    (1 - q) ^ N * Δ₀ ≤ δ := by
  have hlog : Real.log (Δ₀ / δ) ≤ q * (N : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hN hq0.le
    rwa [← mul_assoc, mul_one_div_cancel hq0.ne', one_mul] at hmul
  have hexp_le : Real.exp (-(q * (N : ℝ))) ≤ δ / Δ₀ := by
    calc Real.exp (-(q * (N : ℝ))) ≤ Real.exp (-Real.log (Δ₀ / δ)) :=
          Real.exp_le_exp.2 (neg_le_neg hlog)
      _ = (Δ₀ / δ)⁻¹ := by rw [Real.exp_neg, Real.exp_log (div_pos hΔ₀ hδ)]
      _ = δ / Δ₀ := inv_div _ _
  have hpow : (1 - q) ^ N ≤ Real.exp (-(q * (N : ℝ))) := by
    calc (1 - q) ^ N ≤ (Real.exp (-q)) ^ N :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-q)]) N
      _ = Real.exp (-(q * (N : ℝ))) := by rw [← Real.exp_nat_mul]; ring_nf
  calc (1 - q) ^ N * Δ₀ ≤ (δ / Δ₀) * Δ₀ := mul_le_mul_of_nonneg_right (hpow.trans hexp_le) hΔ₀.le
    _ = δ := div_mul_cancel₀ δ hΔ₀.ne'

private lemma compositeDual_selfAdj_bounds
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    {F : X → ℝ} {g : X → X} (AT : X →L[ℝ] X) (hadj : ∀ x y, ⟪AT x, y⟫_ℝ = ⟪x, AT y⟫_ℝ)
    {μt Lt μA LA Rz εGrad εObj Δ₀ : ℝ} (hμt : 0 < μt) (hμtLt : μt ≤ Lt)
    (hμA_pos : 0 < μA) (hμALA : μA ≤ LA)
    (hLA : ∀ x : X, ‖AT x‖ ^ 2 ≤ LA * ‖x‖ ^ 2)
    (hμA : ∀ y ∈ LinearMap.range AT.toLinearMap, μA * ‖y‖ ^ 2 ≤ ‖AT y‖ ^ 2)
    (hconv : StrongConvexOn Set.univ μt F) (hsmooth : TauCeti.HasLipschitzGrad Lt F g)
    (hRz : 0 < Rz) (hεGrad : 0 < εGrad) (hεObj : 0 < εObj) (hΔ₀ : 0 < Δ₀)
    {zStar : X} (hzStarS : zStar ∈ LinearMap.range AT.toLinearMap)
    (hzStarMin : IsMinOn (Optimization.compositeDualObj F AT)
      (LinearMap.range AT.toLinearMap : Set X) zStar)
    (hzStar_le : ‖zStar‖ ≤ Rz)
    (hinit_le : (2 * (LA / μt) + μA / Lt) / 2 * ‖zStar‖ ^ 2 ≤ Δ₀)
    {N : ℕ}
    (hN : (1 / Real.sqrt ((μA / Lt) / (2 * (LA / μt)))) *
      Real.log (Δ₀ / min (((μA / Lt) / 2) * Rz ^ 2)
        ((min (εObj / (2 * Rz)) εGrad) ^ 2 / (2 * (LA / μt)))) ≤ (N : ℝ)) :
    let q := Real.sqrt ((μA / Lt) / (2 * (LA / μt)))
    let zN := (Optimization.dualFGMIter (1 / (2 * (LA / μt))) ((1 - q) / (1 + q))
      (Optimization.compositeDualGrad F AT AT) 0 N).cur
    let xN := Optimization.dualPrimalMap F (AT zN)
    let xStar := Optimization.dualPrimalMap F (AT zStar)
    Optimization.compositeDualObj F AT zN - Optimization.compositeDualObj F AT zStar ≤
        min (((μA / Lt) / 2) * Rz ^ 2)
          ((min (εObj / (2 * Rz)) εGrad) ^ 2 / (2 * (LA / μt))) ∧
      F xN - F xStar ≤ εObj ∧ ‖AT xN‖ ≤ εGrad := by
  intro q zN xN xStar
  have hLA0 : 0 ≤ LA := hμA_pos.le.trans hμALA
  let S : Submodule ℝ X := LinearMap.range AT.toLinearMap
  obtain ⟨hμΦ_pos, hμΦMΦ, hqIoo, _⟩ := Optimization.adjointDual_rate_bounds hμt hμtLt hμA_pos hμALA
  have hMΦ_pos : 0 < 2 * (LA / μt) := hμΦ_pos.trans hμΦMΦ
  have hL_le_M : LA / μt ≤ 2 * (LA / μt) := by
    have hnn : 0 ≤ LA / μt := div_nonneg hLA0 hμt.le; linarith
  have hd_sm := (Optimization.hasLipschitzGrad_compositeDualObj hμt hLA0 hconv hsmooth
    hadj hLA).mono hL_le_M
  have hd_sc := Optimization.strongConvexOn_compositeDualObj hμt hμtLt hconv hsmooth hμA
  have hgrad0 := Optimization.compositeDualGrad_eq_zero_of_isMinOn hμt hLA0 hconv hsmooth
    hadj hLA le_rfl hzStarS hzStarMin
  have hgap : Optimization.compositeDualObj F AT zN - Optimization.compositeDualObj F AT zStar ≤
      min (((μA / Lt) / 2) * Rz ^ 2)
        ((min (εObj / (2 * Rz)) εGrad) ^ 2 / (2 * (LA / μt))) := by
    have h1 := Optimization.dualFGMIter_sub_le_norm_sq hμΦ_pos hμΦMΦ hd_sm hd_sc
      (fun y _ ↦ ⟨Optimization.dualPrimalMap F (AT y), rfl⟩) hzStarS hgrad0 S.zero_mem N
    have h0norm : ‖(0 : X) - zStar‖ ^ 2 = ‖zStar‖ ^ 2 := by simp
    rw [h0norm] at h1
    exact h1.trans ((mul_le_mul_of_nonneg_left hinit_le
      (pow_nonneg (sub_nonneg.2 hqIoo.2.le) N)).trans
      (one_sub_pow_mul_le_of_le_log hqIoo.1 hqIoo.2
        (lt_min (by positivity) (by positivity)) hΔ₀ hN))
  have hzN_le : ‖zN‖ ≤ 2 * Rz :=
    Optimization.norm_dualFGMIter_cur_le_two_mul hμΦ_pos hd_sm hd_sc
      (fun y _ ↦ ⟨Optimization.dualPrimalMap F (AT y), rfl⟩)
      hzStarS hgrad0 S.zero_mem hRz.le hzStar_le (hgap.trans (min_le_left _ _))
  have hgrad_sq : ‖Optimization.compositeDualGrad F AT AT zN‖ ^ 2 ≤
      (2 * (LA / μt)) *
        (Optimization.compositeDualObj F AT zN - Optimization.compositeDualObj F AT zStar) :=
    Optimization.norm_compositeDualGrad_sq_le_two_mul_sub hμt hLA0 hconv hsmooth hadj hLA
      (Optimization.isMinOn_univ_compositeDualObj hμt hμtLt hLA0 hconv hsmooth
        hadj hLA hgrad0) zN
  have hgrad_le : ‖Optimization.compositeDualGrad F AT AT zN‖ ≤ min (εObj / (2 * Rz)) εGrad := by
    have hsq1 : (2 * (LA / μt)) *
        (Optimization.compositeDualObj F AT zN - Optimization.compositeDualObj F AT zStar) ≤
        (min (εObj / (2 * Rz)) εGrad) ^ 2 := by
      have h2 := mul_le_mul_of_nonneg_left (hgap.trans (min_le_right _ _)) hMΦ_pos.le
      rwa [mul_div_cancel₀ _ hMΦ_pos.ne'] at h2
    exact (sq_le_sq₀ (norm_nonneg _) (le_min (by positivity) hεGrad.le)).1 (hgrad_sq.trans hsq1)
  exact ⟨hgap,
    Optimization.sub_primal_le_of_norm_compositeDualGrad_le_div_two hμt hconv hsmooth
      hadj hgrad0 hRz hzN_le (hgrad_le.trans (min_le_left _ _)),
    hgrad_le.trans (min_le_right _ _)⟩

/-- **Complexity of Locally Dual FGM (`main.tex:363–369`)**: with
`O(\sqrt{L_t/\mu_t} \chi(W) \log(1/\varepsilon))` dual-oracle calls and communication rounds
(independent of the spectrum of `B`), Locally Dual FGM yields
`\mathbf{x}^N = \mathbf{E}\mathbf{t}^N` with `F(\mathbf{x}^N) - F(\mathbf{x}^*) \le \varepsilon`,
`\|\mathbf{W}\mathbf{x}^N\| \le \varepsilon`, and `\mathbf{B}\mathbf{x}^N = 0`. -/
theorem locallyDual_complexity {m p d : ℕ} (hm : 2 ≤ m) {G : SimpleGraph (Fin m)}
    {W : Matrix (Fin m) (Fin m) ℝ} (hW : IsMixingMatrix G W)
    {μt Lt Rz ε Δ₀ : ℝ} (hμt : 0 < μt) (hμtLt : μt ≤ Lt)
    {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (B : Matrix (Fin p) (Fin d) ℝ)
    (hconv : ∀ i : Fin m, StrongConvexOn Set.univ μt (reducedLocalObj f B i))
    (hsmooth : ∀ i : Fin m,
      TauCeti.HasLipschitzGrad Lt (reducedLocalObj f B i) (reducedLocalGrad g B i))
    (hRz : 0 < Rz) (hε : 0 < ε) (hΔ₀ : 0 < Δ₀)
    {zStar : StackedVec m (nullDim B)}
    (hzStarS : zStar ∈ LinearMap.range (commMatrix W (nullDim B)).toEuclideanLin)
    (hzStarMin : IsMinOn (locallyDualObj f B W)
      (LinearMap.range (commMatrix W (nullDim B)).toEuclideanLin : Set _) zStar)
    (hzStar_le : ‖zStar‖ ≤ Rz) :
    let wMax := symmMaxEig W hW.1.isHermitian.isSymm
    let wMin := symmMinPosEig W hW.1.isHermitian.isSymm
    let MΦ := 2 * (wMax ^ 2 / μt)
    let μΦ := wMin ^ 2 / Lt
    let q := Real.sqrt (μΦ / MΦ)
    let β := (1 - q) / (1 + q)
    let η := 1 / MΦ
    let δ := min ((μΦ / 2) * Rz ^ 2) ((min (ε / (2 * Rz)) ε) ^ 2 / MΦ)
    1 / q = Real.sqrt 2 * Real.sqrt (Lt / μt) * symmPosCond W hW.1.isHermitian.isSymm ∧
      ((MΦ + μΦ) / 2 * ‖zStar‖ ^ 2 ≤ Δ₀ →
        ∀ {N : ℕ},
          Real.sqrt 2 * Real.sqrt (Lt / μt) * symmPosCond W hW.1.isHermitian.isSymm *
            Real.log (Δ₀ / δ) ≤ (N : ℝ) →
          locallyDualObj f B W (locallyDualIter f g B W η β N) -
              locallyDualObj f B W zStar ≤ δ ∧
            liftedObj f (locallyDualPrimal f B W (locallyDualIter f g B W η β N)) -
              liftedObj f (locallyDualPrimal f B W zStar) ≤ ε ∧
            ‖(commMatrix W d).toEuclideanLin
              (locallyDualPrimal f B W (locallyDualIter f g B W η β N))‖ ≤ ε ∧
            (constraintMatrix m B).toEuclideanLin
              (locallyDualPrimal f B W (locallyDualIter f g B W η β N)) = 0) := by
  intro wMax wMin MΦ μΦ q β η δ
  have hW0 : W ≠ 0 := (isMixingMatrix_ne_zero_and_ker hm hW).1
  have hwMin_pos : 0 < wMin := symmMinPosEig_pos_of_ne_zero hW.1 hW0
  have hwMax_pos : 0 < wMax := hwMin_pos.trans_le (symmMinPosEig_le_symmMaxEig hW.1)
  have hLt : 0 < Lt := hμt.trans_le hμtLt
  have hμALA : wMin ^ 2 ≤ wMax ^ 2 := by nlinarith [symmMinPosEig_le_symmMaxEig hW.1]
  have hinv_q : 1 / q = Real.sqrt 2 * Real.sqrt (Lt / μt) *
      symmPosCond W hW.1.isHermitian.isSymm := by
    have hdiv : μΦ / MΦ = 1 / (2 * (Lt / μt) * (wMax / wMin) ^ 2) := by
      dsimp only [μΦ, MΦ]
      have := hμt.ne'; have := hLt.ne'; have := hwMin_pos.ne'; have := hwMax_pos.ne'
      field_simp
    have hsqrt : q = 1 / (Real.sqrt 2 * Real.sqrt (Lt / μt) * (wMax / wMin)) := by
      dsimp only [q]
      rw [hdiv, Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_mul (by positivity),
        Real.sqrt_mul zero_le_two, Real.sqrt_sq (div_nonneg hwMax_pos.le hwMin_pos.le)]
    rw [hsqrt, one_div_one_div, symmPosCond_def]
  refine ⟨hinv_q, fun hinit_le {N} hN ↦ ?_⟩
  let WT := (commMatrix W (nullDim B)).toEuclideanLin.toContinuousLinearMap
  have hN_ge : (1 / q) * Real.log (Δ₀ / δ) ≤ (N : ℝ) := by rwa [← hinv_q] at hN
  obtain ⟨h1, h2, h3⟩ := compositeDual_selfAdj_bounds WT
    (inner_commMatrix_toEuclideanLin hW.1.isHermitian.isSymm (nullDim B)) hμt hμtLt
    (sq_pos_of_pos hwMin_pos) hμALA (norm_commMatrix_toEuclideanLin_sq_le hW.1 (nullDim B))
    (fun _ hy ↦ symmMinPosEig_sq_mul_norm_sq_le_of_mem_range_commMatrix hW.1 (nullDim B) hy)
    (reducedLiftedObj_strongConvexOn hconv) (reducedLiftedObj_hasLipschitzGrad hLt.le hsmooth)
    hRz hε hε hΔ₀ hzStarS hzStarMin hzStar_le hinit_le hN_ge
  refine ⟨h1, h2, ?_, ?_⟩
  · change ‖(commMatrix W d).toEuclideanLin
      (liftedNullSpaceCLM m B (Optimization.dualPrimalMap (reducedLiftedObj f B)
        (WT (locallyDualIter f g B W η β N))))‖ ≤ ε
    rw [commMatrix_liftedNullSpaceCLM, liftedNullSpaceCLM_isometry]; exact h3
  · change locallyDualPrimal f B W (locallyDualIter f g B W η β N) ∈
      {x : StackedVec m d | (constraintMatrix m B).toEuclideanLin x = 0}
    rw [← range_liftedNullSpaceCLM m B]; exact ⟨_, rfl⟩

/-! ### 4. Chebyshev-Accelerated Locally Dual FGM (`main.tex:370–376`) -/

/-- Chebyshev-preconditioned mixing matrix `P_K(W)` (`main.tex:223`, `370`). -/
noncomputable def chebyshevMixingMatrix {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ)
    (hW : W.IsSymm) (K : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Polynomial.aeval W (chebyshevFilterPoly (symmMinPosEig W hW) (symmMaxEig W hW) K)

theorem chebyshevMixingMatrix_def {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ)
    (hW : W.IsSymm) (K : ℕ) :
    chebyshevMixingMatrix W hW K =
      Polynomial.aeval W (chebyshevFilterPoly (symmMinPosEig W hW) (symmMaxEig W hW) K) := by rfl

private lemma norm_toEuclideanLin_le_two_mul_of_same_ker {m : ℕ}
    {W PW : Matrix (Fin m) (Fin m) ℝ} (hW : W.PosSemidef) (hPW : PW.PosSemidef)
    (hker : ∀ v : EuclideanSpace ℝ (Fin m), PW.toEuclideanLin v = 0 ↔ W.toEuclideanLin v = 0)
    (hPW_min : 1 / 2 ≤ symmMinPosEig PW hPW.isHermitian.isSymm)
    (v : EuclideanSpace ℝ (Fin m)) :
    ‖W.toEuclideanLin v‖ ≤ 2 * symmMaxEig W hW.isHermitian.isSymm * ‖PW.toEuclideanLin v‖ := by
  let hHPW := isHermitian_iff_isSymm.mpr hPW.isHermitian.isSymm
  let b := hHPW.eigenvectorBasis
  let c : EuclideanSpace ℝ (Fin m) :=
    WithLp.toLp 2 fun i : Fin m ↦ if hHPW.eigenvalues i = 0 then 0 else (b.repr v).ofLp i
  let v₁ : EuclideanSpace ℝ (Fin m) := b.repr.symm c
  have hWv : W.toEuclideanLin v = W.toEuclideanLin v₁ := by
    have hv : v = (∑ i : Fin m, if hHPW.eigenvalues i = 0 then (b.repr v).ofLp i • b i else 0) +
        ∑ i : Fin m, c.ofLp i • b i := by
      conv_lhs => rw [← b.sum_repr v]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [c]; split_ifs <;> simp
    have hv₁ : v₁ = ∑ i : Fin m, c.ofLp i • b i := by
      rw [← b.sum_repr v₁]; congr 1; funext i; simp [v₁]
    rw [hv, hv₁, map_add, map_sum]
    have h0 : ∑ i : Fin m,
        W.toEuclideanLin (if hHPW.eigenvalues i = 0 then (b.repr v).ofLp i • b i else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      split_ifs with heig
      · rw [map_smul]
        have hPbi : PW.toEuclideanLin (b i) = 0 := by
          ext j; simpa [heig] using congrFun (hHPW.mulVec_eigenvectorBasis i) j
        rw [(hker (b i)).1 hPbi, smul_zero]
      · exact map_zero _
    rw [h0, zero_add]
  have hv₁_sq : ‖v₁‖ ^ 2 ≤ 4 * ‖PW.toEuclideanLin v‖ ^ 2 := by
    have hv₁_norm : ‖v₁‖ ^ 2 = ∑ i : Fin m, (c.ofLp i) ^ 2 := by
      rw [b.repr.symm.norm_map, EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]
    have hPW_norm : ‖PW.toEuclideanLin v‖ ^ 2 =
        ∑ i : Fin m, (hHPW.eigenvalues i * (b.repr v).ofLp i) ^ 2 := by
      rw [← b.repr.norm_map, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsym := isSymmetric_toEuclideanLin_iff.mpr hPW.isHermitian.isSymm
      have hrep : (b.repr (PW.toEuclideanLin v)).ofLp i =
          hHPW.eigenvalues i * (b.repr v).ofLp i := by
        calc (b.repr (PW.toEuclideanLin v)).ofLp i
            = ⟪b i, PW.toEuclideanLin v⟫_ℝ := b.repr_apply_apply _ i
          _ = ⟪PW.toEuclideanLin (b i), v⟫_ℝ := (hsym (b i) v).symm
          _ = ⟪hHPW.eigenvalues i • b i, v⟫_ℝ := by
              congr 1; ext j; exact congrFun (hHPW.mulVec_eigenvectorBasis i) j
          _ = hHPW.eigenvalues i * (b.repr v).ofLp i := by
              rw [real_inner_smul_left, b.repr_apply_apply]
      rw [hrep, Real.norm_eq_abs, sq_abs]
    rw [hv₁_norm, hPW_norm, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    dsimp only [c]
    split_ifs with heig
    · rw [heig]; norm_num
    · have heig_pos : 0 < hHPW.eigenvalues i :=
        lt_of_le_of_ne (hHPW.posSemidef_iff_eigenvalues_nonneg.mp hPW i) (Ne.symm heig)
      have hge : 1 / 2 ≤ hHPW.eigenvalues i := by
        rw [symmMinPosEig_def] at hPW_min
        exact hPW_min.trans (csInf_le ⟨0, fun _ h ↦ h.1.le⟩ ⟨heig_pos, i, rfl⟩)
      have hcoef : (1 : ℝ) ≤ 4 * hHPW.eigenvalues i ^ 2 := by nlinarith
      nlinarith [sq_nonneg ((b.repr v).ofLp i)]
  have hwMax_nn : 0 ≤ symmMaxEig W hW.isHermitian.isSymm :=
    (symmMinPosEig_le_symmMaxEig hW).trans'
      (by rw [symmMinPosEig_def]; exact Real.sInf_nonneg fun _ h ↦ h.1.le)
  have hv₁_le : ‖v₁‖ ≤ 2 * ‖PW.toEuclideanLin v‖ :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 (by linarith)
  have hW_le : ‖W.toEuclideanLin v₁‖ ≤ symmMaxEig W hW.isHermitian.isSymm * ‖v₁‖ :=
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hwMax_nn (norm_nonneg _))).1
      ((norm_toEuclideanLin_sq_le_symmMaxEig_sq hW v₁).trans_eq (by ring))
  rw [hWv]
  calc ‖W.toEuclideanLin v₁‖ ≤ symmMaxEig W hW.isHermitian.isSymm * ‖v₁‖ := hW_le
    _ ≤ symmMaxEig W hW.isHermitian.isSymm * (2 * ‖PW.toEuclideanLin v‖) :=
        mul_le_mul_of_nonneg_left hv₁_le hwMax_nn
    _ = 2 * symmMaxEig W hW.isHermitian.isSymm * ‖PW.toEuclideanLin v‖ := by ring

private lemma norm_commMatrix_le_two_mul_of_same_ker {m k : ℕ}
    {W PW : Matrix (Fin m) (Fin m) ℝ} (hW : W.PosSemidef) (hPW : PW.PosSemidef)
    (hker : ∀ v : EuclideanSpace ℝ (Fin m), PW.toEuclideanLin v = 0 ↔ W.toEuclideanLin v = 0)
    (hPW_min : 1 / 2 ≤ symmMinPosEig PW hPW.isHermitian.isSymm) (t : StackedVec m k) :
    ‖(commMatrix W k).toEuclideanLin t‖ ≤
      2 * symmMaxEig W hW.isHermitian.isSymm * ‖(commMatrix PW k).toEuclideanLin t‖ := by
  have hwMax_nn : 0 ≤ symmMaxEig W hW.isHermitian.isSymm :=
    (symmMinPosEig_le_symmMaxEig hW).trans'
      (by rw [symmMinPosEig_def]; exact Real.sInf_nonneg fun _ h ↦ h.1.le)
  have hsq : ‖(commMatrix W k).toEuclideanLin t‖ ^ 2 ≤
      (2 * symmMaxEig W hW.isHermitian.isSymm * ‖(commMatrix PW k).toEuclideanLin t‖) ^ 2 := by
    rw [norm_sq_eq_sum_colSlice, mul_pow, norm_sq_eq_sum_colSlice, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [colSlice_commMatrix, colSlice_commMatrix]
    have h1 := norm_toEuclideanLin_le_two_mul_of_same_ker hW hPW hker hPW_min (colSlice t j)
    exact ((sq_le_sq₀ (norm_nonneg _) (by positivity)).2 h1).trans_eq (by ring)
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq

/-- **Chebyshev-accelerated Locally Dual FGM complexity (`main.tex:370–376`)**: using the
Chebyshev filter polynomial `P_K(W)` of degree `K = \max(1, \lceil \sqrt{\chi(W)} \rceil)`,
Locally Dual FGM requires `N = O(\sqrt{L_t/\mu_t} \log(1/\varepsilon))` local dual-oracle calls
at each node and `N \cdot K` communication rounds. -/
theorem chebyshevLocallyDual_complexity {m p d : ℕ} (hm : 2 ≤ m) {G : SimpleGraph (Fin m)}
    {W : Matrix (Fin m) (Fin m) ℝ} (hW : IsMixingMatrix G W)
    {μt Lt Rz ε Δ₀ : ℝ} (hμt : 0 < μt) (hμtLt : μt ≤ Lt)
    {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (B : Matrix (Fin p) (Fin d) ℝ)
    (hconv : ∀ i : Fin m, StrongConvexOn Set.univ μt (reducedLocalObj f B i))
    (hsmooth : ∀ i : Fin m,
      TauCeti.HasLipschitzGrad Lt (reducedLocalObj f B i) (reducedLocalGrad g B i))
    (hRz : 0 < Rz) (hε : 0 < ε) (hΔ₀ : 0 < Δ₀) :
    let wMax := symmMaxEig W hW.1.isHermitian.isSymm
    let wMin := symmMinPosEig W hW.1.isHermitian.isSymm
    let K := max 1 ⌈Real.sqrt (symmPosCond W hW.1.isHermitian.isSymm)⌉₊
    let PW := chebyshevMixingMatrix W hW.1.isHermitian.isSymm K
    let MΦ := 2 * ((9 / 4 : ℝ) / μt)
    let μΦ := (1 / 4 : ℝ) / Lt
    let q := Real.sqrt (μΦ / MΦ)
    let β := (1 - q) / (1 + q)
    let η := 1 / MΦ
    let δ := min ((μΦ / 2) * Rz ^ 2) ((min (ε / (2 * Rz)) (ε / (2 * wMax))) ^ 2 / MΦ)
    (chebyshevFilterPoly wMin wMax K).natDegree ≤ K ∧
      1 / q = 3 * Real.sqrt 2 * Real.sqrt (Lt / μt) ∧
      ∀ {zStar : StackedVec m (nullDim B)},
        zStar ∈ LinearMap.range (commMatrix PW (nullDim B)).toEuclideanLin →
        IsMinOn (locallyDualObj f B PW)
          (LinearMap.range (commMatrix PW (nullDim B)).toEuclideanLin : Set _) zStar →
        ‖zStar‖ ≤ Rz →
        (MΦ + μΦ) / 2 * ‖zStar‖ ^ 2 ≤ Δ₀ →
        ∀ {N : ℕ},
          3 * Real.sqrt 2 * Real.sqrt (Lt / μt) * Real.log (Δ₀ / δ) ≤ (N : ℝ) →
          locallyDualObj f B PW (locallyDualIter f g B PW η β N) -
              locallyDualObj f B PW zStar ≤ δ ∧
            liftedObj f (locallyDualPrimal f B PW (locallyDualIter f g B PW η β N)) -
              liftedObj f (locallyDualPrimal f B PW zStar) ≤ ε ∧
            ‖(commMatrix W d).toEuclideanLin
              (locallyDualPrimal f B PW (locallyDualIter f g B PW η β N))‖ ≤ ε ∧
            (constraintMatrix m B).toEuclideanLin
              (locallyDualPrimal f B PW (locallyDualIter f g B PW η β N)) = 0 := by
  intro wMax wMin K PW MΦ μΦ q β η δ
  have hW0 : W ≠ 0 := (isMixingMatrix_ne_zero_and_ker hm hW).1
  have hwMin_pos : 0 < wMin := symmMinPosEig_pos_of_ne_zero hW.1 hW0
  have hwMax_pos : 0 < wMax := hwMin_pos.trans_le (symmMinPosEig_le_symmMaxEig hW.1)
  have hLt : 0 < Lt := hμt.trans_le hμtLt
  have hK1 : 1 ≤ K := le_max_left 1 _
  have hK_sqrt : Real.sqrt (symmPosCond W hW.1.isHermitian.isSymm) ≤ (K : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.2 (le_max_right 1 _))
  have hspec := chebyshevFilterPoly_cond_le_three hW.1 hW0 hK1 hK_sqrt
  have hPW_psd : PW.PosSemidef := hspec.1
  have hPW_ker : ∀ v, PW.toEuclideanLin v = 0 ↔ W.toEuclideanLin v = 0 := hspec.2.1
  have hPW_min : 1 / 2 ≤ symmMinPosEig PW hPW_psd.isHermitian.isSymm := hspec.2.2.1
  have hPW_max : symmMaxEig PW hPW_psd.isHermitian.isSymm ≤ 3 / 2 := hspec.2.2.2
  have hinv_q : 1 / q = 3 * Real.sqrt 2 * Real.sqrt (Lt / μt) := by
    have hdiv : μΦ / MΦ = 1 / (18 * (Lt / μt)) := by
      dsimp only [μΦ, MΦ]; have := hμt.ne'; have := hLt.ne'; field_simp; ring
    have h18 : Real.sqrt 18 = 3 * Real.sqrt 2 := by
      rw [show (18 : ℝ) = 3 ^ 2 * 2 by norm_num, Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by norm_num)]
    have hsqrt : q = 1 / (3 * Real.sqrt 2 * Real.sqrt (Lt / μt)) := by
      dsimp only [q]
      rw [hdiv, Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_mul (by positivity), h18]
    rw [hsqrt, one_div_one_div]
  refine ⟨chebyshevFilterPoly_natDegree_le wMin wMax hK1, hinv_q,
    fun {zStar} hzStarS hzStarMin hzStar_le hinit_le {N} hN ↦ ?_⟩
  let PWT := (commMatrix PW (nullDim B)).toEuclideanLin.toContinuousLinearMap
  have hLA : ∀ x : StackedVec m (nullDim B), ‖PWT x‖ ^ 2 ≤ (9 / 4 : ℝ) * ‖x‖ ^ 2 := fun x ↦ by
    have hPW_max_nn : 0 ≤ symmMaxEig PW hPW_psd.isHermitian.isSymm :=
      (symmMinPosEig_le_symmMaxEig hPW_psd).trans' (by linarith)
    have hsq : symmMaxEig PW hPW_psd.isHermitian.isSymm ^ 2 ≤ 9 / 4 := by nlinarith
    exact (norm_commMatrix_toEuclideanLin_sq_le hPW_psd (nullDim B) x).trans
      (mul_le_mul_of_nonneg_right hsq (sq_nonneg _))
  have hμA : ∀ y ∈ LinearMap.range PWT.toLinearMap, (1 / 4 : ℝ) * ‖y‖ ^ 2 ≤ ‖PWT y‖ ^ 2 :=
    fun y hy ↦ by
      have hsq : (1 / 4 : ℝ) ≤ symmMinPosEig PW hPW_psd.isHermitian.isSymm ^ 2 := by nlinarith
      exact (mul_le_mul_of_nonneg_right hsq (sq_nonneg _)).trans
        (symmMinPosEig_sq_mul_norm_sq_le_of_mem_range_commMatrix hPW_psd (nullDim B) hy)
  have hN_ge : (1 / q) * Real.log (Δ₀ / δ) ≤ (N : ℝ) := by rwa [← hinv_q] at hN
  obtain ⟨h1, h2, h3⟩ := compositeDual_selfAdj_bounds PWT
    (inner_commMatrix_toEuclideanLin hPW_psd.isHermitian.isSymm (nullDim B)) hμt hμtLt
    (by norm_num) (by norm_num) hLA hμA (reducedLiftedObj_strongConvexOn hconv)
    (reducedLiftedObj_hasLipschitzGrad hLt.le hsmooth) hRz
    (div_pos hε (mul_pos two_pos hwMax_pos)) hε hΔ₀ hzStarS hzStarMin hzStar_le hinit_le hN_ge
  refine ⟨h1, h2, ?_, ?_⟩
  · change ‖(commMatrix W d).toEuclideanLin
      (liftedNullSpaceCLM m B (Optimization.dualPrimalMap (reducedLiftedObj f B)
        (PWT (locallyDualIter f g B PW η β N))))‖ ≤ ε
    rw [commMatrix_liftedNullSpaceCLM, liftedNullSpaceCLM_isometry]
    calc ‖(commMatrix W (nullDim B)).toEuclideanLin _‖
        ≤ 2 * wMax * ‖PWT _‖ :=
          norm_commMatrix_le_two_mul_of_same_ker (k := nullDim B) hW.1 hPW_psd hPW_ker hPW_min _
      _ ≤ 2 * wMax * (ε / (2 * wMax)) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  · change locallyDualPrimal f B PW (locallyDualIter f g B PW η β N) ∈
      {x : StackedVec m d | (constraintMatrix m B).toEuclideanLin x = 0}
    rw [← range_liftedNullSpaceCLM m B]; exact ⟨_, rfl⟩

end LocallyDualFGM

end Papers.arxiv_2207_04555

end

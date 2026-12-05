module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Randall Balestriero, Yann LeCun,
   "Contrastive and Non-Contrastive Self-Supervised Learning Recover Global and Local Spectral
   Embedding Methods", arXiv:2205.11508 (v1), https://arxiv.org/abs/2205.11508. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_11508.DownstreamSSL
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# VICReg Downstream Optimality and Regime Counterexamples

This module formalizes constructive VICReg downstream zero-error optimality across centered PSD,
`c`-regular PSD, and `PosDef` full-rank relation matrices, together with genuine-carrier
counterexamples for `G.rank > K`, full-rank non-collapsed VICReg embeddings, and centered unbiased
linear probes from Randall Balestriero and Yann LeCun, *Contrastive and Non-Contrastive
Self-Supervised Learning Recover Global and Local Spectral Embedding Methods*
(`arXiv:2205.11508v1`). All declarations in this module are proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2205.11508».exists_vicreg_downstream_optimal_iff`,
  `Papers.«arxiv-2205.11508».exists_vicreg_regular_downstream_optimal_iff`,
  `Papers.«arxiv-2205.11508».exists_vicreg_posDef_range_eq`: constructive VICReg downstream range
  recovery and zero-error linear/affine probe characterizations.
* `Papers.«arxiv-2205.11508».downstream_ssl_rank_gt_K_counterexample`,
  `Papers.«arxiv-2205.11508».downstream_vicreg_fullrank_and_uncentered_counterexample`: regime
  counterexamples for `G.rank > K`, non-collapsed VICReg outside `range G`, and affine bias.

## Source correspondence

* `content/downstream.tex`: `\label{sec:same_coin}`, `\label{thm:optimal}`.
* `content/proof.tex`: `\label{proof:optimal_vicreg}`.

## Formalization notes

See `Papers/arxiv-2205.11508/README.md` (`## Formalization Notes`) for verified notes on
full-rank non-collapsed VICReg embeddings solving tasks outside `range G` and centered embeddings
requiring an affine bias term on constant targets.
-/

public section

namespace Papers.arxiv_2205_11508

open Matrix BigOperators
open scoped Matrix.Norms.Frobenius InnerProductSpace MatrixOrder

/-- For symmetric column-centered `G`, `degreeMatrix G = 0`. -/
theorem degreeMatrix_eq_zero_of_isColumnCentered {N : ℕ} {G : Matrix (Fin N) (Fin N) ℝ}
    (hGsymm : G.IsSymm) (hGcent : IsColumnCentered G) : degreeMatrix G = 0 := by
  ext i j; rw [degreeMatrix_def, Matrix.diagonal_apply, Matrix.zero_apply]
  split_ifs with hij
  · rw [hij, degreeVec_apply]
    simpa only [← hGsymm.apply] using (isColumnCentered_iff G).mp hGcent j
  · rfl

/-- Regularity `degreeMatrix G = c • 1` on PSD `G` implies `G` commutes with `centeringMatrix N`
and `centeringMatrix N * G` is positive semidefinite. -/
theorem regular_comm_centeringMatrix {N : ℕ} (hN : 0 < N) {c : ℝ}
    {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.PosSemidef) (hdeg : degreeMatrix G = c • 1) :
    onesMatrix N * G = c • onesMatrix N ∧ centeringMatrix N * G = G * centeringMatrix N ∧
      (centeringMatrix N * G).PosSemidef := by
  have hGsymm : G.IsSymm := hG.isHermitian.isSymm
  have hGones : G * onesMatrix N = c • onesMatrix N := by
    ext i j; have hdi := congrArg (fun M : Matrix (Fin N) (Fin N) ℝ ↦ M i i) hdeg
    simp only [degreeMatrix_def, Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one, degreeVec_apply] at hdi
    simpa [Matrix.mul_apply] using hdi
  have honesG : onesMatrix N * G = c • onesMatrix N := by
    rw [← hGsymm.eq, ← onesMatrix_transpose N, ← Matrix.transpose_mul, hGones,
      Matrix.transpose_smul, onesMatrix_transpose]
  have hcomm : centeringMatrix N * G = G * centeringMatrix N := by
    simp only [centeringMatrix_def, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, honesG, hGones]
  have hEq : centeringMatrix N * G = centeringMatrix N * G * (centeringMatrix N)ᴴ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, centeringMatrix_transpose, Matrix.mul_assoc,
      ← hcomm, ← Matrix.mul_assoc, centeringMatrix_mul_self hN]
  exact ⟨honesG, hcomm, hEq ▸ hG.mul_mul_conjTranspose_same (centeringMatrix N)⟩

/-- Every eigenvector of `vicregSpectralMatrix α γ G` with nonzero eigenvalue is fixed by
`centeringMatrix N`. -/
theorem centeringMatrix_mulVec_eigenvector {N : ℕ} (hN : 0 < N) (α γ : ℝ)
    {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm) (k : Fin N)
    (hk : vicregEigenvalues α γ hG k ≠ 0) :
    centeringMatrix N *ᵥ (vicregEigenvectorBasis α γ hG k).ofLp =
      (vicregEigenvectorBasis α γ hG k).ofLp := by
  have hcent := vicregSpectralMatrix_eigenvector_centered hN α γ hG
    (vicregSpectralMatrix_mulVec_eigenvectorBasis α γ hG k) hk
  ext i; rw [centeringMatrix_def, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    onesMatrix_apply, one_mul, hcent, mul_zero, sub_zero]

/-- Courant–Fischer lower bound on the top `r` eigenvalues of `vicregSpectralMatrix α γ G` from a
Rayleigh lower bound on an `r`-dimensional subspace. -/
theorem vicregEigenvalues_le_of_subspace {N r : ℕ} (α γ : ℝ)
    {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm) (hr : r ≤ N)
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin N))) (hdim : r ≤ Module.finrank ℝ S) {lb : ℝ}
    (hray : ∀ v ∈ S, ‖v‖ = 1 → lb ≤ ⟪(vicregSpectralMatrix α γ G).toEuclideanLin v, v⟫_ℝ)
    (i : Fin r) : lb ≤ vicregEigenvalues α γ hG (Fin.castLE hr i) := by
  have hT : (vicregSpectralMatrix α γ G).toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr
      (Matrix.isHermitian_iff_isSymm.mpr (vicregSpectralMatrix_isSymm α γ hG))
  obtain ⟨v, hv, hv1, hvle⟩ := hT.exists_unit_vector_re_inner_le_eigenvalue_of_le_finrank
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := N)) (Fin.castLE hr i) S
    (Nat.lt_of_lt_of_le i.2 hdim)
  rw [RCLike.re_to_real] at hvle; rw [vicregEigenvalues_def]
  exact (hray v hv hv1).trans hvle

private lemma vicregEigenvalues_lt_of_subspace {N r : ℕ} (α γ : ℝ)
    {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm) (hr : r ≤ N)
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin N))) (hdim : r ≤ Module.finrank ℝ S) {lb : ℝ}
    (hray : ∀ v ∈ S, ‖v‖ = 1 → lb < ⟪(vicregSpectralMatrix α γ G).toEuclideanLin v, v⟫_ℝ)
    (i : Fin r) : lb < vicregEigenvalues α γ hG (Fin.castLE hr i) := by
  have hT : (vicregSpectralMatrix α γ G).toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr
      (Matrix.isHermitian_iff_isSymm.mpr (vicregSpectralMatrix_isSymm α γ hG))
  obtain ⟨v, hv, hv1, hvle⟩ := hT.exists_unit_vector_re_inner_le_eigenvalue_of_le_finrank
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := N)) (Fin.castLE hr i) S
    (Nat.lt_of_lt_of_le i.2 hdim)
  rw [RCLike.re_to_real] at hvle; rw [vicregEigenvalues_def]
  exact (hray v hv hv1).trans_le hvle

/-- Whenever the top `r ≤ K` VICReg eigenvalues are strictly positive, the corresponding
eigenvectors lie in `range (vicregOptimalRepr α γ hG hKN)` and its finrank is at least `r`. -/
theorem finrank_le_range_vicregOptimalRepr_of_pos {N K r : ℕ} (hN : 0 < N) (α γ : ℝ)
    {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm) (hrK : r ≤ K) (hKN : K ≤ N)
    (hpos : ∀ i : Fin r, 0 < vicregEigenvalues α γ hG (Fin.castLE (hrK.trans hKN) i)) :
    Submodule.span ℝ (Set.range fun i : Fin r ↦
      vicregEigenvectorBasis α γ hG (Fin.castLE (hrK.trans hKN) i)) ≤
        LinearMap.range (vicregOptimalRepr α γ hG hKN).toEuclideanLin ∧
      r ≤ Module.finrank ℝ (LinearMap.range (vicregOptimalRepr α γ hG hKN).toEuclideanLin) := by
  let Zstar := vicregOptimalRepr α γ hG hKN
  have hcol : ∀ i : Fin r,
      vicregEigenvectorBasis α γ hG (Fin.castLE (hrK.trans hKN) i) ∈
        LinearMap.range Zstar.toEuclideanLin := fun i ↦ by
    let k : Fin K := Fin.castLE hrK i
    let c : ℝ := Real.sqrt ((N : ℝ) * max 0 (vicregEigenvalues α γ hG (Fin.castLE hKN k)))
    have hc_pos : 0 < c := Real.sqrt_pos.mpr
      (mul_pos (Nat.cast_pos.mpr hN) (lt_max_of_lt_right (hpos i)))
    let e_k : EuclideanSpace ℝ (Fin K) := WithLp.toLp 2 (Pi.single k (1 : ℝ))
    refine ⟨c⁻¹ • e_k, ?_⟩; rw [map_smul]; ext m
    have hmul : (Zstar.toEuclideanLin e_k).ofLp m = Zstar m k := by
      simp [e_k, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    rw [PiLp.smul_apply, hmul, smul_eq_mul]; dsimp only [Zstar]; rw [vicregOptimalRepr_apply]
    change c⁻¹ * (c * (vicregEigenvectorBasis α γ hG (Fin.castLE hKN k)).ofLp m) = _
    rw [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul]; rfl
  have hspan : Submodule.span ℝ (Set.range fun i : Fin r ↦
      vicregEigenvectorBasis α γ hG (Fin.castLE (hrK.trans hKN) i)) ≤
      LinearMap.range Zstar.toEuclideanLin :=
    Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hcol i)
  have horth : Orthonormal ℝ (fun i : Fin r ↦
      vicregEigenvectorBasis α γ hG (Fin.castLE (hrK.trans hKN) i)) :=
    (vicregEigenvectorBasis α γ hG).orthonormal.comp _ (Fin.castLE_injective (hrK.trans hKN))
  have hfin : r = Module.finrank ℝ (Submodule.span ℝ (Set.range fun i : Fin r ↦
      vicregEigenvectorBasis α γ hG (Fin.castLE (hrK.trans hKN) i))) := by
    rw [finrank_span_eq_card horth.linearIndependent, Fintype.card_fin]
  exact ⟨hspan, hfin ▸ Submodule.finrank_mono hspan⟩

private lemma range_vicregOptimalRepr_le_of_eig_mem {N K : ℕ} (α γ : ℝ)
    {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm) (hKN : K ≤ N)
    {S : Submodule ℝ (EuclideanSpace ℝ (Fin N))}
    (hmem : ∀ k : Fin K, vicregEigenvectorBasis α γ hG (Fin.castLE hKN k) ∈ S) :
    LinearMap.range (vicregOptimalRepr α γ hG hKN).toEuclideanLin ≤ S := by
  rintro _ ⟨x, rfl⟩
  have hx : x = ∑ k : Fin K, x.ofLp k • WithLp.toLp 2 (Pi.single k (1 : ℝ)) := by
    ext m; simp [Finset.sum_apply, Pi.single_apply]
  rw [hx, map_sum]; refine Submodule.sum_mem _ fun k _ ↦ ?_; rw [map_smul]
  have hcol : (vicregOptimalRepr α γ hG hKN).toEuclideanLin (WithLp.toLp 2 (Pi.single k (1 : ℝ))) =
      Real.sqrt ((N : ℝ) * max 0 (vicregEigenvalues α γ hG (Fin.castLE hKN k))) •
        vicregEigenvectorBasis α γ hG (Fin.castLE hKN k) := by
    ext m; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  rw [hcol]; exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (hmem k))

private lemma norm_toEuclideanLin_apply_le {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : ‖A.toEuclideanLin x‖ ≤ ‖A‖ * ‖x‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)), mul_pow,
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, frobenius_norm_sq_entries]
  simp_rw [Real.norm_eq_abs, sq_abs, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
    dotProduct, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simpa only [Finset.sum_mul] using
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ A i j) (fun j ↦ x.ofLp j))

private lemma inner_pos_of_mem_range_posSemidef {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.PosSemidef) {u : EuclideanSpace ℝ (Fin N)} (hu : ‖A.toEuclideanLin u‖ = 1) :
    0 < ⟪A.toEuclideanLin u, A.toEuclideanLin (A.toEuclideanLin u)⟫_ℝ := by
  let v := A.toEuclideanLin u; let S := CFC.sqrt A
  have hS_adj : S.toEuclideanLin = Sᵀ.toEuclideanLin.adjoint := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
  have heq : A.toEuclideanLin v = S.toEuclideanLin (Sᵀ.toEuclideanLin v) := by
    conv_lhs => rw [← hA.sqrt_mul_transpose_sqrt]
    simp [S, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
  have hinner : ⟪v, A.toEuclideanLin v⟫_ℝ = ‖Sᵀ.toEuclideanLin v‖ ^ 2 := by
    rw [heq, hS_adj, LinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
  rw [hinner]; refine sq_pos_iff.mpr fun hS0 ↦ ?_
  have hAx0 : A.toEuclideanLin v = 0 := by rw [heq, norm_eq_zero.mp hS0, map_zero]
  have hnorm0 : ‖v‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq]; change ⟪A.toEuclideanLin u, v⟫_ℝ = 0
    rw [(Matrix.isSymmetric_toEuclideanLin_iff.mpr hA.isHermitian) u v, hAx0, inner_zero_right]
  rw [hu, one_pow] at hnorm0; exact one_ne_zero hnorm0

private lemma range_le_centeringMatrix_mul_iff_of_isColumnCentered {N C : ℕ}
    {G : Matrix (Fin N) (Fin N) ℝ} (hcomm : centeringMatrix N * G = G * centeringMatrix N)
    {B : Matrix (Fin N) (Fin C) ℝ} (hB : IsColumnCentered B) :
    LinearMap.range B.toEuclideanLin ≤ LinearMap.range (centeringMatrix N * G).toEuclideanLin ↔
      LinearMap.range B.toEuclideanLin ≤ LinearMap.range G.toEuclideanLin := by
  constructor
  · intro h; rintro _ ⟨x, rfl⟩; obtain ⟨u, hu⟩ := h (LinearMap.mem_range.mpr ⟨x, rfl⟩)
    exact ⟨(centeringMatrix N).toEuclideanLin u,
      by rw [← hu, hcomm]; simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]⟩
  · intro h; rintro _ ⟨x, rfl⟩; obtain ⟨u, hu⟩ := h (LinearMap.mem_range.mpr ⟨x, rfl⟩)
    refine ⟨u, ?_⟩
    calc (centeringMatrix N * G).toEuclideanLin u
        = (centeringMatrix N).toEuclideanLin (G.toEuclideanLin u) := by
          simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
      _ = (centeringMatrix N * B).toEuclideanLin x := by
          rw [hu]; simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
      _ = B.toEuclideanLin x := by rw [centeringMatrix_mul_eq_self_of_isColumnCentered hB]

/-! ### 1. Constructive VICReg Downstream Optimality -/

/-- **VICReg Downstream Zero-Error Equivalence (Centered PSD Case)**: for `0 < N`, `0 < α`,
`0 < γ`, and any column-centered positive-semidefinite matrix `G` with `G.rank = K ≤ N`,
`vicregOptimalRepr α γ hG.isHermitian.isSymm hKN` globally minimizes `vicregQuadLoss α α γ G`,
recovers `LinearMap.range Zstar.toEuclideanLin = LinearMap.range G.toEuclideanLin`, and solves
every linear probe task `Y` with zero error iff `range Y ≤ range G`. -/
theorem exists_vicreg_downstream_optimal_iff {N K : ℕ} (hN : 0 < N)
    {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ)
    {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.PosSemidef) (hGcent : IsColumnCentered G)
    (hrank : G.rank = K) (hKN : K ≤ N) :
    let Zstar := vicregOptimalRepr α γ hG.isHermitian.isSymm hKN
    (∀ Z : Matrix (Fin N) (Fin K) ℝ,
      vicregQuadLoss α α γ G Zstar ≤ vicregQuadLoss α α γ G Z) ∧
      LinearMap.range Zstar.toEuclideanLin = LinearMap.range G.toEuclideanLin ∧
      ∀ (C : ℕ) (Y : Matrix (Fin N) (Fin C) ℝ),
        (∃ W : Matrix (Fin K) (Fin C) ℝ, ‖Y - Zstar * W‖ ^ 2 = 0) ↔
          LinearMap.range Y.toEuclideanLin ≤ LinearMap.range G.toEuclideanLin := by
  intro Zstar; have hGsymm : G.IsSymm := hG.isHermitian.isSymm
  have honesG : onesMatrix N * G = 0 := by
    ext i j; simp [Matrix.mul_apply, (isColumnCentered_iff G).mp hGcent j]
  have hMG : centeringMatrix N * G = G := by
    rw [centeringMatrix_def, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, honesG, smul_zero,
      sub_zero]
  have hspec : vicregSpectralMatrix α γ G = centeringMatrix N + (γ / α) • G := by
    rw [vicregSpectralMatrix_def, graphLaplacian_def,
      degreeMatrix_eq_zero_of_isColumnCentered hGsymm hGcent, zero_sub, smul_neg, sub_neg_eq_add]
  let A := vicregSpectralMatrix α γ G
  have heig_gt_one : ∀ k : Fin K, 1 < vicregEigenvalues α γ hGsymm (Fin.castLE hKN k) :=
    vicregEigenvalues_lt_of_subspace α γ hGsymm hKN (LinearMap.range G.toEuclideanLin)
      (by rw [← Matrix.rank_eq_finrank_range_toEuclideanLin, hrank]) fun v ⟨u, hu⟩ hv1 ↦ by
        have hMx : (centeringMatrix N).toEuclideanLin v = v := by
          rw [← hu]
          calc (centeringMatrix N).toEuclideanLin (G.toEuclideanLin u)
              = (centeringMatrix N * G).toEuclideanLin u := by
                simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
            _ = G.toEuclideanLin u := by rw [hMG]
        have hGv : 0 < ⟪G.toEuclideanLin v, v⟫_ℝ := by
          rw [real_inner_comm, ← hu]; exact inner_pos_of_mem_range_posSemidef hG (hu.symm ▸ hv1)
        have hTeq : A.toEuclideanLin v =
            (centeringMatrix N).toEuclideanLin v + (γ / α) • G.toEuclideanLin v := by
          simp [A, hspec, map_add, map_smul]
        rw [hTeq, hMx, inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq, hv1, one_pow,
          starRingEnd_apply, star_trivial]
        nlinarith [div_pos hγ hα]
  have hle : LinearMap.range Zstar.toEuclideanLin ≤ LinearMap.range G.toEuclideanLin :=
    range_vicregOptimalRepr_le_of_eig_mem α γ hGsymm hKN fun k ↦ by
      set lamk := vicregEigenvalues α γ hGsymm (Fin.castLE hKN k)
      set vk := vicregEigenvectorBasis α γ hGsymm (Fin.castLE hKN k)
      have hlam : 1 < lamk := heig_gt_one k
      have heig := vicregSpectralMatrix_mulVec_eigenvectorBasis α γ hGsymm (Fin.castLE hKN k)
      have hMvk := centeringMatrix_mulVec_eigenvector hN α γ hGsymm (Fin.castLE hKN k) (by linarith)
      rw [hspec, Matrix.add_mulVec, Matrix.smul_mulVec, hMvk] at heig
      refine ⟨((γ / α) * (lamk - 1)⁻¹) • vk, ?_⟩; rw [map_smul]; ext i
      have hi := congrFun heig i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
      simp only [PiLp.smul_apply, smul_eq_mul, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
      calc (γ / α) * (lamk - 1)⁻¹ * (G *ᵥ vk.ofLp) i
          = (lamk - 1)⁻¹ * (γ / α * (G *ᵥ vk.ofLp) i) := by ring
        _ = (lamk - 1)⁻¹ * ((lamk - 1) * vk.ofLp i) := by rw [show γ / α * (G *ᵥ vk.ofLp) i =
              (lamk - 1) * vk.ofLp i by linarith]
        _ = vk.ofLp i := by rw [← mul_assoc, inv_mul_cancel₀ (by linarith), one_mul]
  have hfin := (finrank_le_range_vicregOptimalRepr_of_pos hN α γ hGsymm le_rfl hKN
    (fun k ↦ by linarith [heig_gt_one k])).2
  have hrange : LinearMap.range Zstar.toEuclideanLin = LinearMap.range G.toEuclideanLin :=
    Submodule.eq_of_le_of_finrank_le hle
      (by rw [← Matrix.rank_eq_finrank_range_toEuclideanLin, hrank]; exact hfin)
  exact ⟨isGlobalMin_vicregOptimalRepr hN hα γ hGsymm hKN, hrange,
    fun _ Y ↦ ssl_downstream_optimal_iff_of_range_eq Y hrange⟩

/-- **VICReg Downstream Zero-Error Equivalence (`c`-Regular PSD Case)**: for `0 < N`, `0 < γ`,
`0 < c`, and any positive-semidefinite matrix `G` with constant degree `degreeMatrix G = c • 1`
and `(centeringMatrix N * G).rank = K ≤ N`, setting `α = γ * c` makes
`Zstar = vicregOptimalRepr α γ hG.isHermitian.isSymm hKN` globally minimize
`vicregQuadLoss α α γ G`, recover `LinearMap.range Zstar.toEuclideanLin =
LinearMap.range (centeringMatrix N * G).toEuclideanLin`, solve every column-centered task `Y` with
zero linear-probe error iff `range Y ≤ range G`, and solve any task `Y` with zero affine-probe
error iff `range (centeringMatrix N * Y) ≤ range G`. -/
theorem exists_vicreg_regular_downstream_optimal_iff {N K : ℕ} (hN : 0 < N)
    {γ c : ℝ} (hγ : 0 < γ) (hc : 0 < c) {G : Matrix (Fin N) (Fin N) ℝ}
    (hG : G.PosSemidef) (hdeg : degreeMatrix G = c • 1)
    (hrank : (centeringMatrix N * G).rank = K) (hKN : K ≤ N) :
    let α : ℝ := γ * c
    let Zstar := vicregOptimalRepr α γ hG.isHermitian.isSymm hKN
    0 < α ∧
      (∀ Z : Matrix (Fin N) (Fin K) ℝ,
        vicregQuadLoss α α γ G Zstar ≤ vicregQuadLoss α α γ G Z) ∧
      LinearMap.range Zstar.toEuclideanLin =
        LinearMap.range (centeringMatrix N * G).toEuclideanLin ∧
      (∀ (C : ℕ) (Y : Matrix (Fin N) (Fin C) ℝ), IsColumnCentered Y →
        ((∃ W : Matrix (Fin K) (Fin C) ℝ, ‖Y - Zstar * W‖ ^ 2 = 0) ↔
          LinearMap.range Y.toEuclideanLin ≤ LinearMap.range G.toEuclideanLin)) ∧
      ∀ (C : ℕ) (Y : Matrix (Fin N) (Fin C) ℝ),
        (∃ (W : Matrix (Fin K) (Fin C) ℝ) (b : Fin C → ℝ), affineProbeLoss Y Zstar W b = 0) ↔
          LinearMap.range (centeringMatrix N * Y).toEuclideanLin ≤
            LinearMap.range G.toEuclideanLin := by
  intro α Zstar; have hα : 0 < α := mul_pos hγ hc
  have hGsymm : G.IsSymm := hG.isHermitian.isSymm
  rcases regular_comm_centeringMatrix hN hG hdeg with ⟨honesG, hcomm, hMG_psd⟩
  have hspec : vicregSpectralMatrix α γ G = c⁻¹ • (centeringMatrix N * G) := by
    have hγα : γ / α = c⁻¹ := by dsimp only [α]; field_simp [hγ.ne', hc.ne']
    rw [vicregSpectralMatrix_def, graphLaplacian_def, hdeg, hγα, centeringMatrix_def,
      Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, honesG]
    ext i j; simp [sub_eq_add_neg]; field_simp [hc.ne']; ring
  let A := vicregSpectralMatrix α γ G
  have hA_psd : A.PosSemidef := by dsimp [A]; rw [hspec]; exact hMG_psd.smul (inv_pos.mpr hc).le
  have hA_rank : A.rank = K := by
    dsimp [A]; rw [hspec, Matrix.rank_smul_of_mem_nonZeroDivisors _
      (mem_nonZeroDivisors_iff_ne_zero.mpr (inv_ne_zero hc.ne')), hrank]
  have heig_pos : ∀ k : Fin K, 0 < vicregEigenvalues α γ hGsymm (Fin.castLE hKN k) :=
    vicregEigenvalues_lt_of_subspace α γ hGsymm hKN (LinearMap.range A.toEuclideanLin)
      (by rw [← Matrix.rank_eq_finrank_range_toEuclideanLin, hA_rank]) fun v ⟨u, hu⟩ hv1 ↦ by
        rw [real_inner_comm, ← hu]; exact inner_pos_of_mem_range_posSemidef hA_psd (hu.symm ▸ hv1)
  have hA_range : LinearMap.range A.toEuclideanLin =
      LinearMap.range (centeringMatrix N * G).toEuclideanLin := by
    ext v; simp only [LinearMap.mem_range, A, hspec]
    exact ⟨fun ⟨u, hu⟩ ↦ ⟨c⁻¹ • u, by simpa [map_smul] using hu⟩, fun ⟨u, hu⟩ ↦ ⟨c • u,
      by rw [← hu]; simp [map_smul, smul_smul, mul_inv_cancel₀ hc.ne']⟩⟩
  have hle : LinearMap.range Zstar.toEuclideanLin ≤
      LinearMap.range (centeringMatrix N * G).toEuclideanLin := by
    rw [← hA_range]; refine range_vicregOptimalRepr_le_of_eig_mem α γ hGsymm hKN fun k ↦ ?_
    set lamk := vicregEigenvalues α γ hGsymm (Fin.castLE hKN k)
    have heig := vicregSpectralMatrix_mulVec_eigenvectorBasis α γ hGsymm (Fin.castLE hKN k)
    refine ⟨lamk⁻¹ • vicregEigenvectorBasis α γ hGsymm (Fin.castLE hKN k), ?_⟩
    rw [map_smul]; ext i; have hi := congrFun heig i
    simp only [PiLp.smul_apply, smul_eq_mul, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Pi.smul_apply] at hi ⊢
    change lamk⁻¹ * (A *ᵥ (vicregEigenvectorBasis α γ hGsymm (Fin.castLE hKN k)).ofLp) i = _
    rw [hi, ← mul_assoc, inv_mul_cancel₀ (heig_pos k).ne', one_mul]
  have hfin := (finrank_le_range_vicregOptimalRepr_of_pos hN α γ hGsymm le_rfl hKN heig_pos).2
  have hrange : LinearMap.range Zstar.toEuclideanLin =
      LinearMap.range (centeringMatrix N * G).toEuclideanLin :=
    Submodule.eq_of_le_of_finrank_le hle
      (by rw [← Matrix.rank_eq_finrank_range_toEuclideanLin, hrank]; exact hfin)
  refine ⟨hα, isGlobalMin_vicregOptimalRepr hN hα γ hGsymm hKN, hrange,
    fun C Y hYcent ↦ (ssl_downstream_optimal_iff_of_range_eq Y hrange).trans
      (range_le_centeringMatrix_mul_iff_of_isColumnCentered hcomm hYcent), fun C Y ↦ ?_⟩
  rw [exists_affineProbeLoss_eq_zero_iff hN Y
    (isColumnCentered_vicregOptimalRepr hN α γ hGsymm hKN), hrange]
  exact range_le_centeringMatrix_mul_iff_of_isColumnCentered hcomm <| by
    rw [isColumnCentered_iff]; intro c
    have hm : onesMatrix N * (centeringMatrix N * Y) = 0 := by
      rw [← Matrix.mul_assoc, onesMatrix_mul_centeringMatrix hN, Matrix.zero_mul]
    simpa [Matrix.mul_apply] using congrArg (fun M : Matrix (Fin N) (Fin C) ℝ ↦ M ⟨0, hN⟩ c) hm

/-- **VICReg Centered Downstream Range Recovery (`PosDef` Full-Rank Case)**: for `0 < N`,
positive-definite `G`, `N - 1 ≤ K ≤ N`, and `0 < γ`, setting `α = 2 * γ * (‖graphLaplacian G‖ + 1)`
makes `Zstar = vicregOptimalRepr α γ hG.isHermitian.isSymm hKN` globally minimize
`vicregQuadLoss α α γ G` with `LinearMap.range Zstar.toEuclideanLin = LinearMap.range
(centeringMatrix N).toEuclideanLin`; thus `Zstar` achieves zero linear-probe error on every
column-centered task `Y` (matching `range Y ≤ range G = ⊤`) and zero affine-probe error on every
task `Y`. -/
theorem exists_vicreg_posDef_range_eq {N K : ℕ} (hN : 0 < N)
    {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.PosDef) (hKN1 : N - 1 ≤ K) (hKN : K ≤ N)
    {γ : ℝ} (hγ : 0 < γ) :
    let α : ℝ := 2 * γ * (‖graphLaplacian G‖ + 1)
    let Zstar := vicregOptimalRepr α γ hG.isHermitian.isSymm hKN
    0 < α ∧
      (∀ Z : Matrix (Fin N) (Fin K) ℝ,
        vicregQuadLoss α α γ G Zstar ≤ vicregQuadLoss α α γ G Z) ∧
      LinearMap.range Zstar.toEuclideanLin =
        LinearMap.range (centeringMatrix N).toEuclideanLin ∧
      (∀ (C : ℕ) (Y : Matrix (Fin N) (Fin C) ℝ), IsColumnCentered Y →
        ((∃ W : Matrix (Fin K) (Fin C) ℝ, ‖Y - Zstar * W‖ ^ 2 = 0) ↔
          LinearMap.range Y.toEuclideanLin ≤ LinearMap.range G.toEuclideanLin)) ∧
      ∀ (C : ℕ) (Y : Matrix (Fin N) (Fin C) ℝ),
        ∃ (W : Matrix (Fin K) (Fin C) ℝ) (b : Fin C → ℝ), affineProbeLoss Y Zstar W b = 0 := by
  intro α Zstar
  have hα : 0 < α := mul_pos (mul_pos (by norm_num) hγ)
    (add_pos_of_nonneg_of_pos (norm_nonneg _) one_pos)
  have hGsymm : G.IsSymm := hG.isHermitian.isSymm
  let onesV : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  have hker : LinearMap.ker (centeringMatrix N).toEuclideanLin = Submodule.span ℝ {onesV} := by
    apply le_antisymm
    · intro x hx; rw [LinearMap.mem_ker] at hx
      refine Submodule.mem_span_singleton.mpr ⟨(N : ℝ)⁻¹ * ∑ j : Fin N, x.ofLp j, ?_⟩; ext i
      have hi := congrArg (fun v : EuclideanSpace ℝ (Fin N) ↦ v.ofLp i) hx
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, centeringMatrix_def,
        Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, onesMatrix_apply, Matrix.mulVec, dotProduct, one_mul, PiLp.zero_apply] at hi
      simp only [onesV, PiLp.smul_apply, smul_eq_mul, mul_one]; linarith
    · refine Submodule.span_le.mpr ?_; rintro _ rfl; rw [SetLike.mem_coe, LinearMap.mem_ker]
      ext i; have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      simp [onesV, Matrix.toEuclideanLin, Matrix.toLpLin_apply, centeringMatrix_def,
        Matrix.mulVec, dotProduct, hNr]
  have hVdim : Module.finrank ℝ (LinearMap.range (centeringMatrix N).toEuclideanLin) = N - 1 := by
    have hrk := LinearMap.finrank_range_add_finrank_ker (centeringMatrix N).toEuclideanLin
    have hne : onesV ≠ 0 := fun h ↦ by
      simpa [onesV] using congrArg (fun v : EuclideanSpace ℝ (Fin N) ↦ v.ofLp ⟨0, hN⟩) h
    rw [finrank_euclideanSpace_fin, hker, finrank_span_singleton hne] at hrk; omega
  have heig_pos : ∀ i : Fin (N - 1),
      0 < vicregEigenvalues α γ hGsymm (Fin.castLE (hKN1.trans hKN) i) :=
    vicregEigenvalues_lt_of_subspace α γ hGsymm (hKN1.trans hKN)
      (LinearMap.range (centeringMatrix N).toEuclideanLin) hVdim.symm.le fun v ⟨u, hu⟩ hv1 ↦ by
        have hMx : (centeringMatrix N).toEuclideanLin v = v := by
          rw [← hu]
          calc (centeringMatrix N).toEuclideanLin ((centeringMatrix N).toEuclideanLin u)
              = (centeringMatrix N * centeringMatrix N).toEuclideanLin u := by
                simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
            _ = (centeringMatrix N).toEuclideanLin u := by rw [centeringMatrix_mul_self hN]
        have hLinner : ⟪(graphLaplacian G).toEuclideanLin v, v⟫_ℝ ≤ ‖graphLaplacian G‖ := by
          have hb := norm_toEuclideanLin_apply_le (graphLaplacian G) v; rw [hv1, mul_one] at hb
          calc ⟪(graphLaplacian G).toEuclideanLin v, v⟫_ℝ
              ≤ ‖(graphLaplacian G).toEuclideanLin v‖ * ‖v‖ := real_inner_le_norm _ _
            _ ≤ ‖graphLaplacian G‖ * 1 := by
                rw [hv1]; exact mul_le_mul_of_nonneg_right hb zero_le_one
            _ = ‖graphLaplacian G‖ := mul_one _
        have hγα : (γ / α) * ‖graphLaplacian G‖ ≤ (2 : ℝ)⁻¹ := by
          have hpd : 0 < ‖graphLaplacian G‖ + 1 := add_pos_of_nonneg_of_pos (norm_nonneg _) one_pos
          calc (γ / α) * ‖graphLaplacian G‖
              = (2 : ℝ)⁻¹ * (‖graphLaplacian G‖ / (‖graphLaplacian G‖ + 1)) := by
                dsimp only [α]; field_simp [hγ.ne', hpd.ne']
            _ ≤ (2 : ℝ)⁻¹ * 1 :=
              mul_le_mul_of_nonneg_left ((div_le_one hpd).mpr (by linarith)) (by norm_num)
            _ = (2 : ℝ)⁻¹ := mul_one _
        have hTeq : (vicregSpectralMatrix α γ G).toEuclideanLin v =
            (centeringMatrix N).toEuclideanLin v -
              (γ / α) • (graphLaplacian G).toEuclideanLin v := by
          simp [vicregSpectralMatrix_def, map_sub, map_smul]
        rw [hTeq, hMx, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, hv1, one_pow,
          starRingEnd_apply, star_trivial]
        nlinarith [mul_le_mul_of_nonneg_left hLinner (div_nonneg hγ.le hα.le)]
  have hZ_le : LinearMap.range Zstar.toEuclideanLin ≤
      LinearMap.range (centeringMatrix N).toEuclideanLin := by
    have hMZ : centeringMatrix N * Zstar = Zstar :=
      centeringMatrix_mul_eq_self_of_isColumnCentered
        (isColumnCentered_vicregOptimalRepr hN α γ hGsymm hKN)
    rw [← hMZ]; exact range_le_of_mul_eq rfl
  have hfin := (finrank_le_range_vicregOptimalRepr_of_pos hN α γ hGsymm hKN1 hKN heig_pos).2
  have hrange : LinearMap.range Zstar.toEuclideanLin =
      LinearMap.range (centeringMatrix N).toEuclideanLin :=
    Submodule.eq_of_le_of_finrank_le hZ_le (by rw [hVdim]; exact hfin)
  have hGtop : LinearMap.range G.toEuclideanLin = ⊤ :=
    range_toEuclideanLin_eq_top_of_isUnit_det (isUnit_iff_ne_zero.mpr hG.det_pos.ne')
  refine ⟨hα, isGlobalMin_vicregOptimalRepr hN hα γ hGsymm hKN, hrange, fun C Y hYcent ↦ ?_,
    fun C Y ↦ (exists_affineProbeLoss_eq_zero_iff hN Y
      (isColumnCentered_vicregOptimalRepr hN α γ hGsymm hKN)).mpr
      (by rw [hrange]; exact range_le_of_mul_eq rfl)⟩
  have hY_le_Z : LinearMap.range Y.toEuclideanLin ≤ LinearMap.range Zstar.toEuclideanLin := by
    rw [hrange, ← centeringMatrix_mul_eq_self_of_isColumnCentered hYcent]
    exact range_le_of_mul_eq rfl
  have hequiv : (∃ W : Matrix (Fin K) (Fin C) ℝ, ‖Y - Zstar * W‖ ^ 2 = 0) ↔
      ∃ W : Matrix (Fin K) (Fin C) ℝ, linearProbeLoss Y Zstar W = 0 :=
    exists_congr fun W ↦ by
      rw [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero, linearProbeLoss_eq_zero_iff_sub]
  rw [hequiv, exists_linearProbeLoss_eq_zero_iff, hGtop]; exact ⟨fun _ ↦ le_top, fun _ ↦ hY_le_Z⟩

/-! ### 2. Regime Counterexamples (`G.rank > K`, Full-Rank VICReg, Affine Bias) -/

/-- **Counterexample for `G.rank > K` (`N = 3, K = 1, C = 1`)**: for `G = diag(2, 1, 0)` of rank
`2 > 1 = K` and target `Y` with column `![0, 1, 0]`, `LinearMap.range Y.toEuclideanLin ≤
LinearMap.range G.toEuclideanLin` holds, yet the optimal rank-`1` SimCLR / MDS factor `Zstar`
with column `![√2, 0, 0]` satisfies `mdsLoss G Zstar ≤ mdsLoss G Z` for all `Z : Matrix (Fin 3)
(Fin 1) ℝ` while `‖Y - Zstar * W‖ ^ 2 ≥ 1 > 0` for every linear probe `W`. -/
theorem downstream_ssl_rank_gt_K_counterexample :
    let G : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![(2 : ℝ), 1, 0]
    let Y : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun i _ ↦ ![(0 : ℝ), 1, 0] i
    let Zstar : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun i _ ↦ ![Real.sqrt 2, 0, 0] i
    G.PosSemidef ∧ G.rank = 2 ∧
      (∀ Z : Matrix (Fin 3) (Fin 1) ℝ, mdsLoss G Zstar ≤ mdsLoss G Z) ∧
      LinearMap.range Y.toEuclideanLin ≤ LinearMap.range G.toEuclideanLin ∧
      ∀ W : Matrix (Fin 1) (Fin 1) ℝ, 1 ≤ ‖Y - Zstar * W‖ ^ 2 := by
  intro G Y Zstar
  have hGpsd : G.PosSemidef := Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hGrank : G.rank = 2 := by
    rw [Matrix.rank_diagonal, Fintype.card_subtype]
    have hf : (Finset.univ.filter fun i : Fin 3 ↦ ![(2 : ℝ), 1, 0] i ≠ 0) = {0, 1} := by
      ext i; fin_cases i <;> simp
    rw [hf]; decide
  have hmds : ∀ Z : Matrix (Fin 3) (Fin 1) ℝ, mdsLoss G Zstar ≤ mdsLoss G Z := fun Z ↦ by
    rw [mdsLoss_def, mdsLoss_def]
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hZstar_loss : ‖G - Zstar * Zstarᵀ‖ ^ 2 = 1 := by
      rw [frobenius_norm_sq_entries, show G - Zstar * Zstarᵀ = Matrix.diagonal ![(0 : ℝ), 1, 0] by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [G, Zstar, Matrix.mul_apply, Function.swap, hsq2],
        Fin.sum_univ_three]
      simp [Matrix.diagonal_apply]
    rw [hZstar_loss]
    have hZ_rank : (Z * Zᵀ).rank ≤ 1 :=
      (Matrix.rank_mul_le_left Z Zᵀ).trans ((Matrix.rank_le_width Z).trans (by simp))
    have hey := Matrix.sum_sq_singularValues_le_frobenius_norm_sub_sq_of_rank_le G hZ_rank
    let D_G : Matrix.FullSVD 3 3 := ⟨1, ![(2 : ℝ), 1, 0], 1⟩
    have hDG : D_G.IsFullSVD G := by
      rw [Matrix.FullSVD.isFullSVD_iff]
      refine ⟨by simp [D_G], by simp [D_G], fun i ↦ by fin_cases i <;> norm_num [D_G],
        fun i j hij ↦ by fin_cases i <;> fin_cases j <;>
          first | exact absurd hij (by decide) | simp [D_G],
        by ext i j; fin_cases i <;> fin_cases j <;>
          simp [D_G, G, Matrix.FullSVD.eval_def, Matrix.FullSVD.sigmaMatrix_apply]⟩
    have hs1 := hDG.singularValues_eq ⟨1, by decide⟩; simp only [D_G] at hs1
    let idx1 : Fin (min (Fintype.card (Fin 3)) (Fintype.card (Fin 3))) := ⟨1, by decide⟩
    have h1 : (toEuclideanLin G).singularValues idx1 = 1 := by
      simpa [idx1] using hs1.symm
    have hsum_ge : 1 ≤ ∑ j ∈ Finset.univ.filter
        (fun j : Fin (min (Fintype.card (Fin 3)) (Fintype.card (Fin 3))) ↦ 1 ≤ (j : ℕ)),
        ((toEuclideanLin G).singularValues j) ^ 2 :=
      le_trans (by rw [h1, one_pow])
        (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ idx1, by decide⟩))
    exact hsum_ge.trans hey
  have hrange : LinearMap.range Y.toEuclideanLin ≤ LinearMap.range G.toEuclideanLin :=
    range_le_of_mul_eq (B := Y) (by
      ext i j; fin_cases i <;> fin_cases j <;> simp [G, Y, Matrix.mul_apply, Fin.sum_univ_three])
  have herr : ∀ W : Matrix (Fin 1) (Fin 1) ℝ, 1 ≤ ‖Y - Zstar * W‖ ^ 2 := fun W ↦ by
    rw [frobenius_norm_sq_entries, Fin.sum_univ_three]
    have hrow1 : (Y - Zstar * W) 1 0 = 1 := by simp [Y, Zstar, Matrix.mul_apply]
    simp only [Fin.sum_univ_one]; rw [hrow1]
    nlinarith [sq_nonneg ((Y - Zstar * W) 0 0), sq_nonneg ((Y - Zstar * W) 2 0)]
  exact ⟨hGpsd, hGrank, hmds, hrange, herr⟩

/-- **Full-Rank Non-Collapsed VICReg & Uncentered Bias Counterexample (`N = 4, K = 2, C = 1`)**:
(1) For the rank-`2` positive-semidefinite block relation `G` (and `normalizedSupervisedRelation
![0, 0, 1, 1]`), the centered unit-covariance top-`2` VICReg embedding `Zstar` of
`vicregSpectralMatrix 4 1 G` achieves zero linear-probe loss on `Y_within` (`![1, -1, 0, 0]`) even
though `Y_within` lies outside `range G` and `range (normalizedSupervisedRelation ![0, 0, 1, 1])`;
and (2) For `Y_ones` (`![1, 1, 1, 1]`, `range Y_ones ≤ range G`), EVERY column-centered `Z` incurs
unbiased error `‖Y_ones - Z * W‖ ^ 2 ≥ 4 > 0` while achieving `affineProbeLoss Y_ones Z 0 ![1]
= 0`. -/
theorem downstream_vicreg_fullrank_and_uncentered_counterexample :
    let y : Fin 4 → Fin 2 := ![0, 0, 1, 1]
    let G : Matrix (Fin 4) (Fin 4) ℝ :=
      !![(2 : ℝ)⁻¹, 2⁻¹, 0, 0; 2⁻¹, 2⁻¹, 0, 0; 0, 0, 2⁻¹, 2⁻¹; 0, 0, 2⁻¹, 2⁻¹]
    let Zstar : Matrix (Fin 4) (Fin 2) ℝ := !![1, Real.sqrt 2; 1, -Real.sqrt 2; -1, 0; -1, 0]
    let Y_within : Matrix (Fin 4) (Fin 1) ℝ := Matrix.of fun i _ ↦ ![(1 : ℝ), -1, 0, 0] i
    let Y_ones : Matrix (Fin 4) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
    G.PosSemidef ∧ IsColumnCentered Zstar ∧ empiricalCov Zstar = 1 ∧
      vicregSpectralMatrix 4 1 G * Zstar = Zstar * Matrix.diagonal ![(1 : ℝ), 3 / 4] ∧
      (∃ W : Matrix (Fin 2) (Fin 1) ℝ, linearProbeLoss Y_within Zstar W = 0) ∧
      ¬(LinearMap.range Y_within.toEuclideanLin ≤ LinearMap.range G.toEuclideanLin) ∧
      ¬(LinearMap.range Y_within.toEuclideanLin ≤
        LinearMap.range (normalizedSupervisedRelation y).toEuclideanLin) ∧
      LinearMap.range Y_ones.toEuclideanLin ≤ LinearMap.range G.toEuclideanLin ∧
      (∀ (Z : Matrix (Fin 4) (Fin 2) ℝ) (W : Matrix (Fin 2) (Fin 1) ℝ),
        IsColumnCentered Z → 4 ≤ ‖Y_ones - Z * W‖ ^ 2) ∧
      ∀ Z : Matrix (Fin 4) (Fin 2) ℝ,
        affineProbeLoss Y_ones Z (0 : Matrix (Fin 2) (Fin 1) ℝ) ![(1 : ℝ)] = 0 := by
  intro y G Zstar Y_within Y_ones
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hGpsd : G.PosSemidef := by
    let B : Matrix (Fin 4) (Fin 2) ℝ :=
      !![(Real.sqrt 2)⁻¹, 0; (Real.sqrt 2)⁻¹, 0; 0, (Real.sqrt 2)⁻¹; 0, (Real.sqrt 2)⁻¹]
    have hBB : B * Bᴴ = G := by
      have hsq : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by rw [← mul_inv, hsq2]
      ext i j; fin_cases i <;> fin_cases j <;> simp [B, G, Matrix.mul_apply, Fin.sum_univ_two, hsq]
    exact hBB ▸ Matrix.posSemidef_self_mul_conjTranspose B
  have hZcent : IsColumnCentered Zstar := by
    rw [isColumnCentered_iff]; intro k; fin_cases k <;> simp [Zstar, Fin.sum_univ_four]
  have hZcov : empiricalCov Zstar = 1 := by
    rw [empiricalCov_def, Matrix.mul_assoc, centeringMatrix_mul_eq_self_of_isColumnCentered hZcent]
    ext k1 k2; fin_cases k1 <;> fin_cases k2 <;>
      simp [Zstar, Matrix.mul_apply, Fin.sum_univ_four, hsq2] <;> ring
  have hZspec : vicregSpectralMatrix 4 1 G * Zstar = Zstar * Matrix.diagonal ![(1 : ℝ), 3 / 4] := by
    have hdeg : degreeMatrix G = 1 := by
      rw [degreeMatrix_def]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [degreeVec_apply, G, Fin.sum_univ_four] <;> norm_num
    rw [vicregSpectralMatrix_def, graphLaplacian_def, hdeg, Matrix.sub_mul,
      centeringMatrix_mul_eq_self_of_isColumnCentered hZcent]
    ext i k; fin_cases i <;> fin_cases k <;> simp [Zstar, G, Matrix.mul_apply,
      Fin.sum_univ_four] <;> ring
  have hWithinZero : ∃ W : Matrix (Fin 2) (Fin 1) ℝ, linearProbeLoss Y_within Zstar W = 0 :=
    ⟨Matrix.of fun k _ ↦ ![(0 : ℝ), (Real.sqrt 2)⁻¹] k,
      (linearProbeLoss_eq_zero_iff_sub _ _ _).mpr (by
        ext i c; fin_cases i <;> fin_cases c <;> simp [Zstar, Y_within, Matrix.mul_apply,
          Fin.sum_univ_two])⟩
  have hWithinNotG : ¬(LinearMap.range Y_within.toEuclideanLin ≤
      LinearMap.range G.toEuclideanLin) := fun hle ↦ by
    obtain ⟨u, hu⟩ := hle ⟨WithLp.toLp 2 (fun _ ↦ 1), rfl⟩
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v.ofLp 0) hu
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v.ofLp 1) hu
    norm_num [Y_within, G, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four] at h0 h1; linarith
  have hWithinNotNorm : ¬(LinearMap.range Y_within.toEuclideanLin ≤
      LinearMap.range (normalizedSupervisedRelation y).toEuclideanLin) := fun hle ↦ by
    obtain ⟨u, hu⟩ := hle ⟨WithLp.toLp 2 (fun _ ↦ 1), rfl⟩
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v.ofLp 0) hu
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v.ofLp 1) hu
    have hcc0 : classCount y 0 = 2 := by rw [classCount_def]; decide
    simp only [Y_within, normalizedSupervisedRelation_apply, y, hcc0, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four, Fin.sum_univ_one, Matrix.of_apply] at h0 h1
    norm_num at h0 h1; linarith
  have hOnesInG : LinearMap.range Y_ones.toEuclideanLin ≤ LinearMap.range G.toEuclideanLin :=
    range_le_of_mul_eq (B := Y_ones) (by
      ext i c; fin_cases i <;> fin_cases c <;> simp [G, Y_ones, Matrix.mul_apply,
        Fin.sum_univ_four] <;> norm_num)
  have hOnesErr : ∀ (Z : Matrix (Fin 4) (Fin 2) ℝ) (W : Matrix (Fin 2) (Fin 1) ℝ),
      IsColumnCentered Z → 4 ≤ ‖Y_ones - Z * W‖ ^ 2 := fun Z W hZc ↦ by
    rw [isColumnCentered_iff] at hZc
    have hsum0 : ∑ i : Fin 4, (Z * W) i 0 = 0 := by
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Finset.sum_add_distrib, ← Finset.sum_mul]
      rw [hZc 0, hZc 1]; ring
    rw [frobenius_norm_sq_entries, Fin.sum_univ_four]
    simp only [Fin.sum_univ_one, Matrix.sub_apply, Y_ones, Matrix.of_apply]
    rw [Fin.sum_univ_four] at hsum0
    nlinarith [sq_nonneg ((Z * W) 0 0), sq_nonneg ((Z * W) 1 0),
      sq_nonneg ((Z * W) 2 0), sq_nonneg ((Z * W) 3 0)]
  have hAffineZero : ∀ Z : Matrix (Fin 4) (Fin 2) ℝ,
      affineProbeLoss Y_ones Z (0 : Matrix (Fin 2) (Fin 1) ℝ) ![(1 : ℝ)] = 0 := fun Z ↦ by
    rw [affineProbeLoss_def, show Y_ones - Z * (0 : Matrix (Fin 2) (Fin 1) ℝ) -
        rowConstMatrix 4 ![(1 : ℝ)] = 0 by
      ext i c; fin_cases i <;> fin_cases c <;> simp [Y_ones]]
    simp
  exact ⟨hGpsd, hZcent, hZcov, hZspec, hWithinZero, hWithinNotG, hWithinNotNorm, hOnesInG,
    hOnesErr, hAffineZero⟩

end Papers.arxiv_2205_11508
